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
v n17
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
* 2 196
+ 201 10
= 4 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 200 207
imp 208 6
v n21
= 12 210
imp 211 6
all 212
imp 213 6
imp 214 111
all 215
all 216
s 13
+ 218 2
v n19
s 220
* 221 30
s 222
= 219 223
imp 224 6
all 225
imp 226 6
* 2 223
+ 228 13
= 10 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 227 234
imp 235 6
imp 236 6
imp 217 237
imp 238 6
imp 239 6
imp 70 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
v n13
s 249
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 4
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 4
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 218 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 248 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 209 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 194
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
= 12 331
imp 665 6
all 666
imp 667 6
imp 668 111
all 669
all 670
s 20
+ 672 2
* 341 30
s 674
= 673 675
imp 676 6
all 677
imp 678 6
* 2 675
+ 680 20
= 10 681
imp 682 6
all 683
imp 684 6
imp 685 6
imp 679 686
imp 687 6
imp 688 6
imp 671 689
imp 690 6
imp 691 6
imp 70 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
= 12 259
imp 701 6
all 702
imp 703 6
imp 704 111
all 705
all 706
s 177
s 708
* 709 30
s 710
= 219 711
imp 712 6
all 713
imp 714 6
* 2 711
+ 716 13
= 10 717
imp 718 6
all 719
imp 720 6
imp 721 6
imp 715 722
imp 723 6
imp 724 6
imp 707 725
imp 726 6
imp 727 6
imp 70 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
= 0 51
imp 737 288
= 147 33
imp 739 6
all 740
imp 741 6
= 32 40
imp 743 6
all 744
imp 745 6
* 33 0
+ 747 2
= 748 40
imp 749 6
imp 746 750
imp 751 6
imp 752 6
all 753
imp 754 6
imp 742 755
imp 756 6
imp 738 757
imp 758 6
= 673 20
imp 760 6
all 761
imp 762 6
imp 763 289
+ 20 2
= 765 20
imp 766 6
all 767
imp 768 6
+ 71 0
= 770 71
= 12 377
imp 772 6
all 773
imp 774 6
imp 775 111
all 776
all 777
* 250 30
s 779
= 116 780
imp 781 6
all 782
imp 783 6
* 2 780
+ 785 40
= 10 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 784 791
imp 792 6
imp 793 6
imp 778 794
imp 795 6
imp 796 6
imp 70 797
imp 798 6
imp 799 6
all 800
imp 801 6
imp 802 6
all 803
imp 804 6
= 161 780
imp 806 6
all 807
imp 808 6
+ 785 33
= 10 810
imp 811 6
all 812
imp 813 6
imp 814 6
imp 809 815
imp 816 6
imp 817 6
imp 778 818
imp 819 6
imp 820 6
imp 70 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 826 6
all 827
imp 828 6
* 50 40
= 830 10
imp 831 6
imp 439 832
imp 833 6
imp 834 6
imp 829 835
imp 836 6
imp 837 6
imp 805 838
imp 839 6
imp 840 6
imp 771 841
imp 842 6
imp 843 6
all 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 769 855
imp 856 6
imp 764 857
imp 858 6
* 672 71
s 860
= 32 861
imp 862 6
all 863
imp 864 6
* 2 861
+ 866 30
= 258 867
imp 868 6
all 869
imp 870 6
imp 871 6
imp 865 872
imp 873 6
* 10 30
* 875 2
= 40 876
imp 877 6
imp 874 878
imp 879 6
imp 880 6
imp 859 881
imp 882 6
imp 883 6
imp 759 884
imp 885 6
imp 886 6
imp 736 887
imp 888 6
imp 889 6
imp 700 890
imp 891 6
imp 892 6
all 893
imp 894 6
imp 895 6
all 896
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 664 907
imp 649 908
all 909
all 910
* 11 20
s 912
= 32 913
imp 914 6
all 915
imp 916 6
* 2 913
+ 918 30
= 117 919
imp 920 6
all 921
imp 922 6
imp 923 6
imp 917 924
imp 925 6
* 672 117
s 927
= 32 928
imp 929 6
all 930
imp 931 6
* 2 928
+ 933 30
= 177 934
imp 935 6
all 936
imp 937 6
imp 938 6
imp 932 939
imp 940 6
imp 941 878
imp 942 6
imp 943 6
imp 859 944
imp 945 6
imp 946 6
imp 759 947
imp 948 6
imp 949 6
imp 736 950
imp 951 6
imp 952 6
imp 700 953
imp 954 6
imp 955 6
all 956
imp 957 6
imp 958 6
all 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 926 970
imp 649 971
all 972
all 973
v n18
= 12 975
imp 976 6
all 977
imp 978 6
imp 979 111
all 980
all 981
+ 378 2
s 194
* 984 30
s 985
= 983 986
imp 987 6
all 988
imp 989 6
* 2 986
+ 991 377
= 10 992
imp 993 6
all 994
imp 995 6
imp 996 6
imp 990 997
imp 998 6
imp 999 6
imp 982 1000
imp 1001 6
imp 1002 6
imp 70 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
+ 0 2
= 1012 4
imp 1013 6
all 1014
imp 1015 6
* 115 30
s 1017
= 161 1018
imp 1019 6
all 1020
imp 1021 6
* 2 1018
+ 1023 33
= 10 1024
imp 1025 6
all 1026
imp 1027 6
imp 1028 6
imp 1022 1029
imp 1030 6
= 32 13
imp 1032 6
all 1033
imp 1034 6
* 115 4
s 1036
= 12 1037
imp 1038 6
all 1039
imp 1040 6
* 2 1037
+ 1042 10
= 975 1043
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
imp 1041 1048
imp 1049 6
+ 72 2
= 1051 40
imp 1052 6
all 1053
imp 1054 6
imp 1055 319
+ 40 2
= 1057 71
imp 1058 6
all 1059
imp 1060 6
+ 117 0
= 1062 249
= 116 986
imp 1064 6
all 1065
imp 1066 6
+ 991 40
= 10 1068
imp 1069 6
all 1070
imp 1071 6
imp 1072 6
imp 1067 1073
imp 1074 6
imp 1075 6
imp 982 1076
imp 1077 6
imp 1078 6
imp 70 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
all 1085
imp 1086 6
= 12 249
imp 1088 6
all 1089
imp 1090 6
imp 1091 111
all 1092
all 1093
* 259 30
s 1095
= 161 1096
imp 1097 6
all 1098
imp 1099 6
* 2 1096
+ 1101 33
= 10 1102
imp 1103 6
all 1104
imp 1105 6
imp 1106 6
imp 1100 1107
imp 1108 6
imp 1109 6
imp 1094 1110
imp 1111 6
imp 1112 6
imp 70 1113
imp 1114 6
imp 1115 6
all 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 445
imp 1122 6
imp 1123 6
imp 1087 1124
imp 1125 6
imp 1126 6
imp 1063 1127
imp 1128 6
imp 1129 6
all 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 6
all 1139
imp 1140 6
imp 1061 1141
imp 1142 6
imp 1056 1143
imp 1144 6
= 10 50
imp 1146 6
imp 1145 1147
imp 1148 6
imp 1149 6
imp 1050 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 528
imp 1159 6
imp 1160 6
imp 193 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 6
all 1167
imp 1168 6
imp 1035 1169
all 1170
imp 1171 6
imp 1031 1172
imp 1173 6
imp 1174 6
imp 159 1175
imp 1176 6
imp 1177 6
all 1178
imp 1179 6
imp 1180 6
all 1181
imp 1182 6
= 3 1018
imp 1184 6
all 1185
imp 1186 6
+ 1023 0
= 10 1188
imp 1189 6
all 1190
imp 1191 6
imp 1192 6
imp 1187 1193
imp 1194 6
* 115 377
s 1196
= 12 1197
imp 1198 6
all 1199
imp 1200 6
* 2 1197
+ 1202 10
= 194 1203
imp 1204 6
all 1205
imp 1206 6
imp 1207 6
imp 1201 1208
imp 1209 6
imp 1210 1150
imp 1211 6
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 528
imp 1219 6
imp 1220 6
imp 193 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 6
all 1227
imp 1228 6
imp 1035 1229
all 1230
imp 1231 6
imp 1195 1232
imp 1233 6
imp 1234 6
imp 159 1235
imp 1236 6
imp 1237 6
all 1238
imp 1239 6
imp 1240 6
all 1241
imp 1242 6
* 10 377
+ 2 1244
= 30 1245
imp 1243 1246
imp 1183 1247
imp 1016 1248
all 1249
all 1250
all 1251
imp 1252 6
imp 1011 1253
imp 1254 6
imp 1255 6
imp 974 1256
imp 1257 6
imp 1258 6
imp 911 1259
imp 1260 6
imp 1261 6
imp 645 1262
imp 1263 6
imp 1264 6
all 1265
imp 1266 6
imp 1267 6
all 1268
imp 1269 6
imp 1270 6
all 1271
imp 1272 6
imp 1273 6
all 1274
imp 1275 6
= 12 326
imp 1277 6
all 1278
imp 1279 6
* 160 20
s 1281
= 12 1282
imp 1283 6
all 1284
imp 1285 6
* 2 1282
+ 1287 10
= 117 1288
imp 1289 6
all 1290
imp 1291 6
imp 1292 6
imp 1286 1293
imp 1294 6
* 160 40
s 1296
= 32 1297
imp 1298 6
all 1299
imp 1300 6
* 2 1297
+ 1302 30
= 13 1303
imp 1304 6
all 1305
imp 1306 6
imp 1307 6
imp 1301 1308
imp 1309 6
+ 2 2
= 33 1311
imp 1312 6
all 1313
imp 1314 6
= 10 30
imp 1315 1316
imp 1315 6
= 10 2
imp 1318 1319
imp 1320 6
imp 1317 1321
imp 1322 6
imp 1323 6
imp 1310 1324
imp 1325 6
imp 1326 6
imp 1295 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 664 1335
imp 1280 1336
all 1337
all 1338
= 12 1297
imp 1340 6
all 1341
imp 1342 6
+ 1302 10
= 13 1344
imp 1345 6
all 1346
imp 1347 6
imp 1348 6
imp 1343 1349
imp 1350 6
= 32 1282
imp 1352 6
all 1353
imp 1354 6
+ 1287 30
= 117 1356
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
imp 1355 1361
imp 1362 6
imp 1363 1324
imp 1364 6
imp 1365 6
imp 1351 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 1371 6
all 1372
imp 1373 6
imp 926 1374
imp 1280 1375
all 1376
all 1377
= 1012 249
imp 1379 6
all 1380
imp 1381 6
= 10 53
+ 2 258
= 30 1384
imp 1383 1385
imp 1383 6
= 30 2
imp 1387 1388
imp 1389 6
imp 1386 1390
imp 1391 6
imp 1243 1392
imp 1183 1393
imp 1382 1394
all 1395
all 1396
all 1397
imp 1398 6
imp 1378 1399
imp 1400 6
imp 1401 6
imp 1339 1402
imp 1403 6
imp 1404 6
imp 1276 1405
imp 1406 6
imp 1407 6
all 1408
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
all 1420
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
imp 1431 6
all 1432
imp 1433 6
all 1434
= 1012 115
imp 1436 6
all 1437
imp 1438 6
imp 1031 1232
imp 1440 6
imp 1441 6
imp 159 1442
imp 1443 6
imp 1444 6
all 1445
imp 1446 6
imp 1447 6
all 1448
imp 1449 6
* 115 249
s 1451
= 12 1452
imp 1453 6
all 1454
imp 1455 6
* 2 1452
+ 1457 10
= 566 1458
imp 1459 6
all 1460
imp 1461 6
imp 1462 6
imp 1456 1463
imp 1464 6
imp 1465 1150
imp 1466 6
imp 1467 6
all 1468
imp 1469 6
imp 1470 6
all 1471
imp 1472 6
imp 1473 528
imp 1474 6
imp 1475 6
imp 193 1476
imp 1477 6
imp 1478 6
all 1479
imp 1480 6
imp 1481 6
all 1482
imp 1483 6
imp 1035 1484
all 1485
imp 1486 6
imp 1195 1487
imp 1488 6
imp 1489 6
imp 159 1490
imp 1491 6
imp 1492 6
all 1493
imp 1494 6
imp 1495 6
all 1496
imp 1497 6
+ 2 0
= 30 1499
imp 1383 1500
imp 1501 1390
imp 1502 6
imp 1498 1503
imp 1450 1504
imp 1439 1505
all 1506
all 1507
all 1508
s 72
* 1510 30
s 1511
= 673 1512
imp 1513 6
all 1514
imp 1515 6
* 2 1512
+ 1517 20
= 10 1518
imp 1519 6
all 1520
imp 1521 6
imp 1522 6
imp 1516 1523
imp 1524 6
= 32 259
imp 1526 6
all 1527
imp 1528 6
= 765 312
imp 1530 6
all 1531
imp 1532 6
+ 13 0
= 1534 984
imp 1533 1535
+ 312 2
= 1537 20
imp 1538 6
all 1539
imp 1540 6
imp 1541 737
imp 1542 6
imp 1536 1543
imp 1544 6
* 672 328
s 1546
= 3 1547
imp 1548 6
all 1549
imp 1550 6
* 2 1547
+ 1552 0
= 210 1553
imp 1554 6
all 1555
imp 1556 6
imp 1557 6
imp 1551 1558
imp 1559 6
= 314 20
imp 1561 6
all 1562
imp 1563 6
imp 1564 289
= 770 329
imp 369 838
imp 1567 6
imp 1568 6
imp 1566 1569
imp 1570 6
imp 1571 6
all 1572
imp 1573 6
imp 1574 6
all 1575
imp 1576 6
imp 1577 6
all 1578
imp 1579 6
imp 1580 6
all 1581
imp 1582 6
imp 1533 1583
imp 1584 6
imp 1565 1585
imp 1586 6
* 30 220
s 1588
+ 1589 2
= 1590 97
imp 1591 6
all 1592
imp 1593 6
+ 102 1588
= 33 1595
imp 1596 6
all 1597
imp 1598 6
imp 1599 6
imp 1594 1600
imp 1601 6
imp 91 1602
imp 409 1603
all 1604
all 1605
imp 1606 428
imp 1607 6
imp 1608 6
imp 70 1609
imp 1610 6
imp 1611 6
all 1612
imp 1613 6
imp 1614 6
all 1615
imp 1616 6
= 33 876
imp 1618 6
imp 1617 1619
imp 1620 6
imp 1621 6
imp 1587 1622
imp 1623 6
imp 1624 6
imp 1560 1625
imp 1626 6
imp 1627 6
imp 1545 1628
imp 1629 6
imp 1630 6
all 1631
imp 1632 6
imp 1633 6
all 1634
imp 1635 6
imp 1636 6
all 1637
imp 1638 6
imp 1639 6
all 1640
imp 1641 6
imp 1642 528
imp 1643 6
imp 1644 6
imp 193 1645
imp 1646 6
imp 1647 6
all 1648
imp 1649 6
imp 1650 6
all 1651
imp 1652 6
imp 1529 1653
all 1654
imp 1655 6
imp 1525 1656
imp 1657 6
imp 1658 6
imp 159 1659
imp 1660 6
imp 1661 6
all 1662
imp 1663 6
imp 1664 6
all 1665
imp 1666 6
= 219 1512
imp 1668 6
all 1669
imp 1670 6
+ 1517 13
= 10 1672
imp 1673 6
all 1674
imp 1675 6
imp 1676 6
imp 1671 1677
imp 1678 6
* 672 975
s 1680
= 3 1681
imp 1682 6
all 1683
imp 1684 6
* 2 1681
+ 1686 0
= 220 1687
imp 1688 6
all 1689
imp 1690 6
imp 1691 6
imp 1685 1692
imp 1693 6
imp 1694 1625
imp 1695 6
imp 1696 6
imp 1545 1697
imp 1698 6
imp 1699 6
all 1700
imp 1701 6
imp 1702 6
all 1703
imp 1704 6
imp 1705 6
all 1706
imp 1707 6
imp 1708 6
all 1709
imp 1710 6
imp 1711 528
imp 1712 6
imp 1713 6
imp 193 1714
imp 1715 6
imp 1716 6
all 1717
imp 1718 6
imp 1719 6
all 1720
imp 1721 6
imp 1529 1722
all 1723
imp 1724 6
imp 1679 1725
imp 1726 6
imp 1727 6
imp 159 1728
imp 1729 6
imp 1730 6
all 1731
imp 1732 6
imp 1733 6
all 1734
imp 1735 6
= 116 1512
imp 1737 6
all 1738
imp 1739 6
+ 1517 40
= 10 1741
imp 1742 6
all 1743
imp 1744 6
imp 1745 6
imp 1740 1746
imp 1747 6
* 30 221
s 1749
+ 1750 2
= 1751 97
imp 1752 6
all 1753
imp 1754 6
+ 102 1749
= 33 1756
imp 1757 6
all 1758
imp 1759 6
imp 1760 6
imp 1755 1761
imp 1762 6
imp 91 1763
imp 409 1764
all 1765
all 1766
imp 1767 428
imp 1768 6
imp 1769 6
imp 70 1770
imp 1771 6
imp 1772 6
all 1773
imp 1774 6
imp 1775 6
all 1776
imp 1777 6
imp 1778 1619
imp 1779 6
imp 1780 6
imp 1587 1781
imp 1782 6
imp 1783 6
imp 1560 1784
imp 1785 6
imp 1786 6
imp 1545 1787
imp 1788 6
imp 1789 6
all 1790
imp 1791 6
imp 1792 6
all 1793
imp 1794 6
imp 1795 6
all 1796
imp 1797 6
imp 1798 6
all 1799
imp 1800 6
imp 1801 528
imp 1802 6
imp 1803 6
imp 193 1804
imp 1805 6
imp 1806 6
all 1807
imp 1808 6
imp 1809 6
all 1810
imp 1811 6
imp 1529 1812
all 1813
imp 1814 6
imp 1748 1815
imp 1816 6
imp 1817 6
imp 159 1818
imp 1819 6
imp 1820 6
all 1821
imp 1822 6
imp 1823 6
all 1824
imp 1825 6
= 161 1512
imp 1827 6
all 1828
imp 1829 6
+ 1517 33
= 10 1831
imp 1832 6
all 1833
imp 1834 6
imp 1835 6
imp 1830 1836
imp 1837 6
imp 1694 1784
imp 1839 6
imp 1840 6
imp 1545 1841
imp 1842 6
imp 1843 6
all 1844
imp 1845 6
imp 1846 6
all 1847
imp 1848 6
imp 1849 6
all 1850
imp 1851 6
imp 1852 6
all 1853
imp 1854 6
imp 1855 528
imp 1856 6
imp 1857 6
imp 193 1858
imp 1859 6
imp 1860 6
all 1861
imp 1862 6
imp 1863 6
all 1864
imp 1865 6
imp 1529 1866
all 1867
imp 1868 6
imp 1838 1869
imp 1870 6
imp 1871 6
imp 159 1872
imp 1873 6
imp 1874 6
all 1875
imp 1876 6
imp 1877 6
all 1878
imp 1879 6
* 30 71
s 1881
+ 1882 2
= 1883 97
imp 1884 6
all 1885
imp 1886 6
+ 102 1881
= 33 1888
imp 1889 6
all 1890
imp 1891 6
imp 1892 6
imp 1887 1893
imp 1894 6
imp 91 1895
imp 1280 1896
all 1897
all 1898
* 72 30
s 1900
= 3 1901
imp 1902 6
all 1903
imp 1904 6
* 2 1901
+ 1906 0
= 10 1907
imp 1908 6
all 1909
imp 1910 6
imp 1911 6
imp 1905 1912
imp 1913 6
imp 1914 6
imp 1899 1915
imp 1916 6
imp 1917 6
imp 70 1918
imp 1919 6
imp 1920 6
all 1921
imp 1922 6
imp 1923 6
all 1924
imp 1925 6
+ 10 0
+ 30 33
* 672 13
* 1929 2
+ 1928 1930
= 1927 1931
imp 1926 1932
imp 1880 1933
imp 1826 1934
imp 1736 1935
imp 1667 1936
all 1937
all 1938
all 1939
all 1940
all 1941
all 1942
imp 1509 1943
all 1944
all 1945
all 1946
all 1947
all 1948
all 1949
= 32 708
imp 1951 6
all 1952
imp 1953 6
= 765 378
imp 1955 6
all 1956
imp 1957 6
s 566
= 1534 1959
imp 1958 1960
= 983 20
imp 1962 6
all 1963
imp 1964 6
imp 1965 737
imp 1966 6
imp 1961 1967
imp 1968 6
s 378
+ 1970 2
= 1971 20
imp 1972 6
all 1973
imp 1974 6
imp 1975 289
s 975
= 770 1977
= 12 341
imp 1979 6
all 1980
imp 1981 6
imp 1982 111
all 1983
all 1984
s 210
s 1986
* 1987 30
s 1988
= 116 1989
imp 1990 6
all 1991
imp 1992 6
* 2 1989
+ 1994 40
= 10 1995
imp 1996 6
all 1997
imp 1998 6
imp 1999 6
imp 1993 2000
imp 2001 6
imp 2002 6
imp 1985 2003
imp 2004 6
imp 2005 6
imp 70 2006
imp 2007 6
imp 2008 6
all 2009
imp 2010 6
imp 2011 6
all 2012
imp 2013 6
imp 2014 838
imp 2015 6
imp 2016 6
imp 1978 2017
imp 2018 6
imp 2019 6
all 2020
imp 2021 6
imp 2022 6
all 2023
imp 2024 6
imp 2025 6
all 2026
imp 2027 6
imp 2028 6
all 2029
imp 2030 6
imp 1958 2031
imp 2032 6
imp 1976 2033
imp 2034 6
* 30 4
s 2036
+ 2037 2
= 2038 97
imp 2039 6
all 2040
imp 2041 6
+ 102 2036
= 33 2043
imp 2044 6
all 2045
imp 2046 6
imp 2047 6
imp 2042 2048
imp 2049 6
imp 91 2050
imp 409 2051
all 2052
all 2053
imp 2054 428
imp 2055 6
imp 2056 6
imp 70 2057
imp 2058 6
imp 2059 6
all 2060
imp 2061 6
imp 2062 6
all 2063
imp 2064 6
imp 2065 1619
imp 2066 6
imp 2067 6
imp 2035 2068
imp 2069 6
imp 2070 6
imp 1694 2071
imp 2072 6
imp 2073 6
imp 1969 2074
imp 2075 6
imp 2076 6
all 2077
imp 2078 6
imp 2079 6
all 2080
imp 2081 6
imp 2082 6
all 2083
imp 2084 6
imp 2085 6
all 2086
imp 2087 6
imp 2088 528
imp 2089 6
imp 2090 6
imp 193 2091
imp 2092 6
imp 2093 6
all 2094
imp 2095 6
imp 2096 6
all 2097
imp 2098 6
imp 1954 2099
all 2100
imp 2101 6
imp 134 2102
imp 2103 6
imp 2104 6
imp 159 2105
imp 2106 6
imp 2107 6
all 2108
imp 2109 6
imp 2110 6
all 2111
imp 2112 6
= 161 121
imp 2114 6
all 2115
imp 2116 6
+ 126 33
= 10 2118
imp 2119 6
all 2120
imp 2121 6
imp 2122 6
imp 2117 2123
imp 2124 6
* 672 194
s 2126
= 3 2127
imp 2128 6
all 2129
imp 2130 6
* 2 2127
+ 2132 0
= 4 2133
imp 2134 6
all 2135
imp 2136 6
imp 2137 6
imp 2131 2138
imp 2139 6
imp 2140 2071
imp 2141 6
imp 2142 6
imp 1969 2143
imp 2144 6
imp 2145 6
all 2146
imp 2147 6
imp 2148 6
all 2149
imp 2150 6
imp 2151 6
all 2152
imp 2153 6
imp 2154 6
all 2155
imp 2156 6
imp 2157 528
imp 2158 6
imp 2159 6
imp 193 2160
imp 2161 6
imp 2162 6
all 2163
imp 2164 6
imp 2165 6
all 2166
imp 2167 6
imp 1954 2168
all 2169
imp 2170 6
imp 2125 2171
imp 2172 6
imp 2173 6
imp 159 2174
imp 2175 6
imp 2176 6
all 2177
imp 2178 6
imp 2179 6
all 2180
imp 2181 6
= 32 20
imp 2183 6
all 2184
imp 2185 6
* 30 20
s 2187
+ 2188 2
= 2189 97
imp 2190 6
all 2191
imp 2192 6
+ 102 2187
= 33 2194
imp 2195 6
all 2196
imp 2197 6
imp 2198 6
imp 2193 2199
imp 2200 6
imp 91 2201
imp 775 2202
all 2203
all 2204
= 3 780
imp 2206 6
all 2207
imp 2208 6
+ 785 0
= 10 2210
imp 2211 6
all 2212
imp 2213 6
imp 2214 6
imp 2209 2215
imp 2216 6
imp 2217 6
imp 2205 2218
imp 2219 6
imp 2220 6
imp 70 2221
imp 2222 6
imp 2223 6
all 2224
imp 2225 6
imp 2226 6
all 2227
imp 2228 6
imp 2229 528
imp 2230 6
imp 2231 6
imp 193 2232
imp 2233 6
imp 2234 6
all 2235
imp 2236 6
imp 2237 6
all 2238
imp 2239 6
imp 2186 2240
all 2241
imp 2242 6
imp 427 2243
imp 2244 6
imp 2245 6
imp 159 2246
imp 2247 6
imp 2248 6
all 2249
imp 2250 6
imp 2251 6
all 2252
imp 2253 6
* 115 33
* 2255 2
+ 30 2256
= 10 2257
imp 2254 2258
imp 2182 2259
imp 2113 2260
all 2261
all 2262
all 2263
all 2264
imp 1943 2265
all 2266
all 2267
all 2268
all 2269
all 2270
all 2271
* 160 30
s 2273
= 3 2274
imp 2275 6
all 2276
imp 2277 6
* 2 2274
+ 2279 0
= 10 2280
imp 2281 6
all 2282
imp 2283 6
imp 2284 6
imp 2278 2285
imp 2286 6
= 765 249
imp 2288 6
all 2289
imp 2290 6
= 1534 326
imp 2291 2292
+ 249 2
= 2294 20
imp 2295 6
all 2296
imp 2297 6
imp 2298 737
imp 2299 6
imp 2293 2300
imp 2301 6
* 672 566
s 2303
= 3 2304
imp 2305 6
all 2306
imp 2307 6
* 2 2304
+ 2309 0
= 377 2310
imp 2311 6
all 2312
imp 2313 6
imp 2314 6
imp 2308 2315
imp 2316 6
+ 250 2
= 2318 20
imp 2319 6
all 2320
imp 2321 6
imp 2322 289
= 770 194
= 116 223
imp 2325 6
all 2326
imp 2327 6
+ 228 40
= 10 2329
imp 2330 6
all 2331
imp 2332 6
imp 2333 6
imp 2328 2334
imp 2335 6
imp 2336 6
imp 217 2337
imp 2338 6
imp 2339 6
imp 70 2340
imp 2341 6
imp 2342 6
all 2343
imp 2344 6
imp 2345 6
all 2346
imp 2347 6
imp 2348 838
imp 2349 6
imp 2350 6
imp 2324 2351
imp 2352 6
imp 2353 6
all 2354
imp 2355 6
imp 2356 6
all 2357
imp 2358 6
imp 2359 6
all 2360
imp 2361 6
imp 2362 6
all 2363
imp 2364 6
imp 2291 2365
imp 2366 6
imp 2323 2367
imp 2368 6
* 30 194
s 2370
+ 2371 2
= 2372 97
imp 2373 6
all 2374
imp 2375 6
+ 102 2370
= 33 2377
imp 2378 6
all 2379
imp 2380 6
imp 2381 6
imp 2376 2382
imp 2383 6
imp 91 2384
imp 409 2385
all 2386
all 2387
imp 2388 428
imp 2389 6
imp 2390 6
imp 70 2391
imp 2392 6
imp 2393 6
all 2394
imp 2395 6
imp 2396 6
all 2397
imp 2398 6
imp 2399 1619
imp 2400 6
imp 2401 6
imp 2369 2402
imp 2403 6
imp 2404 6
imp 2317 2405
imp 2406 6
imp 2407 6
imp 2302 2408
imp 2409 6
imp 2410 6
all 2411
imp 2412 6
imp 2413 6
all 2414
imp 2415 6
imp 2416 6
all 2417
imp 2418 6
imp 2419 6
all 2420
imp 2421 6
imp 2422 528
imp 2423 6
imp 2424 6
imp 193 2425
imp 2426 6
imp 2427 6
all 2428
imp 2429 6
imp 2430 6
all 2431
imp 2432 6
imp 746 2433
all 2434
imp 2435 6
imp 2287 2436
imp 2437 6
imp 2438 6
imp 159 2439
imp 2440 6
imp 2441 6
all 2442
imp 2443 6
imp 2444 6
all 2445
imp 2446 6
imp 2447 6
all 2448
imp 2449 6
all 2450
all 2451
all 2452
all 2453
all 2454
imp 1280 2202
all 2456
all 2457
imp 2458 1915
imp 2459 6
imp 2460 6
imp 70 2461
imp 2462 6
imp 2463 6
all 2464
imp 2465 6
imp 2466 6
all 2467
imp 2468 6
imp 2469 528
imp 2470 6
imp 2471 6
imp 193 2472
imp 2473 6
imp 2474 6
all 2475
imp 2476 6
imp 2477 6
all 2478
imp 2479 6
imp 746 2480
all 2481
imp 2482 6
imp 2287 2483
imp 2484 6
imp 2485 6
imp 159 2486
imp 2487 6
imp 2488 6
all 2489
imp 2490 6
imp 2491 6
all 2492
imp 2493 6
imp 2494 6
all 2495
imp 2496 6
all 2497
all 2498
= 3 312
imp 2500 6
all 2501
imp 2502 6
imp 2503 641
all 2504
all 2505
all 2506
= 12 984
imp 2508 6
all 2509
imp 2510 6
= 673 344
imp 2512 6
all 2513
imp 2514 6
+ 349 20
= 10 2516
imp 2517 6
all 2518
imp 2519 6
imp 2520 6
imp 2515 2521
imp 2522 6
imp 2523 6
imp 339 2524
imp 2525 6
imp 2526 6
imp 70 2527
imp 2528 6
imp 2529 6
all 2530
imp 2531 6
imp 2532 6
all 2533
imp 2534 6
imp 2535 890
imp 2536 6
imp 2537 6
all 2538
imp 2539 6
imp 2540 6
all 2541
imp 2542 6
imp 2543 6
all 2544
imp 2545 6
imp 2546 6
all 2547
imp 2548 6
imp 2549 6
all 2550
imp 2551 6
imp 664 2552
imp 2511 2553
all 2554
all 2555
imp 2535 953
imp 2557 6
imp 2558 6
all 2559
imp 2560 6
imp 2561 6
all 2562
imp 2563 6
imp 2564 6
all 2565
imp 2566 6
imp 2567 6
all 2568
imp 2569 6
imp 2570 6
all 2571
imp 2572 6
imp 926 2573
imp 2511 2574
all 2575
all 2576
= 12 1977
imp 2578 6
all 2579
imp 2580 6
imp 2581 111
all 2582
all 2583
s 984
* 2585 30
s 2586
= 983 2587
imp 2588 6
all 2589
imp 2590 6
* 2 2587
+ 2592 377
= 10 2593
imp 2594 6
all 2595
imp 2596 6
imp 2597 6
imp 2591 2598
imp 2599 6
imp 2600 6
imp 2584 2601
imp 2602 6
imp 2603 6
imp 70 2604
imp 2605 6
imp 2606 6
all 2607
imp 2608 6
imp 2609 6
all 2610
imp 2611 6
= 1012 312
imp 2613 6
all 2614
imp 2615 6
imp 2616 1248
all 2617
all 2618
all 2619
imp 2620 6
imp 2612 2621
imp 2622 6
imp 2623 6
imp 2577 2624
imp 2625 6
imp 2626 6
imp 2556 2627
imp 2628 6
imp 2629 6
imp 2507 2630
imp 2631 6
imp 2632 6
all 2633
imp 2634 6
imp 2635 6
all 2636
imp 2637 6
imp 2638 6
all 2639
imp 2640 6
imp 2641 6
all 2642
imp 2643 6
s 326
= 12 2645
imp 2646 6
all 2647
imp 2648 6
imp 2649 1336
all 2650
all 2651
imp 2649 1375
all 2653
all 2654
= 1012 250
imp 2656 6
all 2657
imp 2658 6
imp 2659 1394
all 2660
all 2661
all 2662
imp 2663 6
imp 2655 2664
imp 2665 6
imp 2666 6
imp 2652 2667
imp 2668 6
imp 2669 6
imp 2644 2670
imp 2671 6
imp 2672 6
all 2673
imp 2674 6
imp 2675 6
all 2676
imp 2677 6
imp 2678 6
all 2679
imp 2680 6
imp 2681 6
all 2682
imp 2683 6
s 2645
* 2685 30
s 2686
= 116 2687
imp 2688 6
all 2689
imp 2690 6
* 2 2687
+ 2692 40
= 10 2693
imp 2694 6
all 2695
imp 2696 6
imp 2697 6
imp 2691 2698
imp 2699 6
= 32 250
imp 2701 6
all 2702
imp 2703 6
= 765 221
imp 2705 6
all 2706
imp 2707 6
= 1534 1977
imp 2708 2709
+ 221 2
= 2711 20
imp 2712 6
all 2713
imp 2714 6
imp 2715 737
imp 2716 6
imp 2710 2717
imp 2718 6
s 221
+ 2720 2
= 2721 20
imp 2722 6
all 2723
imp 2724 6
imp 2725 289
v n22
s 2727
= 770 2728
v n27
s 2730
= 12 2731
imp 2732 6
all 2733
imp 2734 6
imp 2735 111
all 2736
all 2737
s 332
* 2739 30
s 2740
= 116 2741
imp 2742 6
all 2743
imp 2744 6
* 2 2741
+ 2746 40
= 10 2747
imp 2748 6
all 2749
imp 2750 6
imp 2751 6
imp 2745 2752
imp 2753 6
imp 2754 6
imp 2738 2755
imp 2756 6
imp 2757 6
imp 70 2758
imp 2759 6
imp 2760 6
all 2761
imp 2762 6
imp 2763 6
all 2764
imp 2765 6
imp 2766 838
imp 2767 6
imp 2768 6
imp 2729 2769
imp 2770 6
imp 2771 6
all 2772
imp 2773 6
imp 2774 6
all 2775
imp 2776 6
imp 2777 6
all 2778
imp 2779 6
imp 2780 6
all 2781
imp 2782 6
imp 2708 2783
imp 2784 6
imp 2726 2785
imp 2786 6
imp 2787 2068
imp 2788 6
imp 2789 6
imp 2140 2790
imp 2791 6
imp 2792 6
imp 2719 2793
imp 2794 6
imp 2795 6
all 2796
imp 2797 6
imp 2798 6
all 2799
imp 2800 6
imp 2801 6
all 2802
imp 2803 6
imp 2804 6
all 2805
imp 2806 6
imp 2807 528
imp 2808 6
imp 2809 6
imp 193 2810
imp 2811 6
imp 2812 6
all 2813
imp 2814 6
imp 2815 6
all 2816
imp 2817 6
imp 2704 2818
all 2819
imp 2820 6
imp 2700 2821
imp 2822 6
imp 2823 6
imp 159 2824
imp 2825 6
imp 2826 6
all 2827
imp 2828 6
imp 2829 6
all 2830
imp 2831 6
= 161 2687
imp 2833 6
all 2834
imp 2835 6
+ 2692 33
= 10 2837
imp 2838 6
all 2839
imp 2840 6
imp 2841 6
imp 2836 2842
imp 2843 6
imp 2317 2790
imp 2845 6
imp 2846 6
imp 2719 2847
imp 2848 6
imp 2849 6
all 2850
imp 2851 6
imp 2852 6
all 2853
imp 2854 6
imp 2855 6
all 2856
imp 2857 6
imp 2858 6
all 2859
imp 2860 6
imp 2861 528
imp 2862 6
imp 2863 6
imp 193 2864
imp 2865 6
imp 2866 6
all 2867
imp 2868 6
imp 2869 6
all 2870
imp 2871 6
imp 2704 2872
all 2873
imp 2874 6
imp 2844 2875
imp 2876 6
imp 2877 6
imp 159 2878
imp 2879 6
imp 2880 6
all 2881
imp 2882 6
imp 2883 6
all 2884
imp 2885 6
= 12 220
imp 2887 6
all 2888
imp 2889 6
imp 2890 2202
all 2891
all 2892
* 312 30
s 2894
= 3 2895
imp 2896 6
all 2897
imp 2898 6
* 2 2895
+ 2900 0
= 10 2901
imp 2902 6
all 2903
imp 2904 6
imp 2905 6
imp 2899 2906
imp 2907 6
imp 2908 6
imp 2893 2909
imp 2910 6
imp 2911 6
imp 70 2912
imp 2913 6
imp 2914 6
all 2915
imp 2916 6
imp 2917 6
all 2918
imp 2919 6
imp 2920 528
imp 2921 6
imp 2922 6
imp 193 2923
imp 2924 6
imp 2925 6
all 2926
imp 2927 6
imp 2928 6
all 2929
imp 2930 6
imp 2186 2931
all 2932
imp 2933 6
imp 427 2934
imp 2935 6
imp 2936 6
imp 159 2937
imp 2938 6
imp 2939 6
all 2940
imp 2941 6
imp 2942 6
all 2943
imp 2944 6
* 708 117
* 2946 2
+ 30 2947
= 10 2948
imp 2949 6
imp 2945 2950
imp 2951 6
imp 2952 6
imp 2886 2953
imp 2954 6
imp 2955 6
imp 2832 2956
imp 2957 6
imp 2958 6
all 2959
imp 2960 6
imp 2961 6
all 2962
imp 2963 6
imp 2964 6
all 2965
imp 2966 6
all 2967
imp 2968 6
imp 2684 2969
imp 2970 6
imp 2971 6
all 2972
imp 2973 6
imp 2974 6
all 2975
imp 2976 6
imp 2977 6
all 2978
imp 2979 6
imp 2980 6
all 2981
imp 2982 6
imp 2983 6
all 2984
imp 2985 6
all 2986
imp 2499 2987
imp 2455 2988
imp 2272 2989
imp 1950 2990
imp 1435 2991"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n17
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
* 2 196
+ 201 10
= 4 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 200 207
imp 208 6
v n21
= 12 210
imp 211 6
all 212
imp 213 6
imp 214 111
all 215
all 216
s 13
+ 218 2
v n19
s 220
* 221 30
s 222
= 219 223
imp 224 6
all 225
imp 226 6
* 2 223
+ 228 13
= 10 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 227 234
imp 235 6
imp 236 6
imp 217 237
imp 238 6
imp 239 6
imp 70 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
v n13
s 249
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 4
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 4
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 218 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 248 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 209 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 194
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
= 12 331
imp 665 6
all 666
imp 667 6
imp 668 111
all 669
all 670
s 20
+ 672 2
* 341 30
s 674
= 673 675
imp 676 6
all 677
imp 678 6
* 2 675
+ 680 20
= 10 681
imp 682 6
all 683
imp 684 6
imp 685 6
imp 679 686
imp 687 6
imp 688 6
imp 671 689
imp 690 6
imp 691 6
imp 70 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
= 12 259
imp 701 6
all 702
imp 703 6
imp 704 111
all 705
all 706
s 177
s 708
* 709 30
s 710
= 219 711
imp 712 6
all 713
imp 714 6
* 2 711
+ 716 13
= 10 717
imp 718 6
all 719
imp 720 6
imp 721 6
imp 715 722
imp 723 6
imp 724 6
imp 707 725
imp 726 6
imp 727 6
imp 70 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
= 0 51
imp 737 288
= 147 33
imp 739 6
all 740
imp 741 6
= 32 40
imp 743 6
all 744
imp 745 6
* 33 0
+ 747 2
= 748 40
imp 749 6
imp 746 750
imp 751 6
imp 752 6
all 753
imp 754 6
imp 742 755
imp 756 6
imp 738 757
imp 758 6
= 673 20
imp 760 6
all 761
imp 762 6
imp 763 289
+ 20 2
= 765 20
imp 766 6
all 767
imp 768 6
+ 71 0
= 770 71
= 12 377
imp 772 6
all 773
imp 774 6
imp 775 111
all 776
all 777
* 250 30
s 779
= 116 780
imp 781 6
all 782
imp 783 6
* 2 780
+ 785 40
= 10 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 784 791
imp 792 6
imp 793 6
imp 778 794
imp 795 6
imp 796 6
imp 70 797
imp 798 6
imp 799 6
all 800
imp 801 6
imp 802 6
all 803
imp 804 6
= 161 780
imp 806 6
all 807
imp 808 6
+ 785 33
= 10 810
imp 811 6
all 812
imp 813 6
imp 814 6
imp 809 815
imp 816 6
imp 817 6
imp 778 818
imp 819 6
imp 820 6
imp 70 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 826 6
all 827
imp 828 6
* 50 40
= 830 10
imp 831 6
imp 439 832
imp 833 6
imp 834 6
imp 829 835
imp 836 6
imp 837 6
imp 805 838
imp 839 6
imp 840 6
imp 771 841
imp 842 6
imp 843 6
all 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 769 855
imp 856 6
imp 764 857
imp 858 6
* 672 71
s 860
= 32 861
imp 862 6
all 863
imp 864 6
* 2 861
+ 866 30
= 258 867
imp 868 6
all 869
imp 870 6
imp 871 6
imp 865 872
imp 873 6
* 10 30
* 875 2
= 40 876
imp 877 6
imp 874 878
imp 879 6
imp 880 6
imp 859 881
imp 882 6
imp 883 6
imp 759 884
imp 885 6
imp 886 6
imp 736 887
imp 888 6
imp 889 6
imp 700 890
imp 891 6
imp 892 6
all 893
imp 894 6
imp 895 6
all 896
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 664 907
imp 649 908
all 909
all 910
* 11 20
s 912
= 32 913
imp 914 6
all 915
imp 916 6
* 2 913
+ 918 30
= 117 919
imp 920 6
all 921
imp 922 6
imp 923 6
imp 917 924
imp 925 6
* 672 117
s 927
= 32 928
imp 929 6
all 930
imp 931 6
* 2 928
+ 933 30
= 177 934
imp 935 6
all 936
imp 937 6
imp 938 6
imp 932 939
imp 940 6
imp 941 878
imp 942 6
imp 943 6
imp 859 944
imp 945 6
imp 946 6
imp 759 947
imp 948 6
imp 949 6
imp 736 950
imp 951 6
imp 952 6
imp 700 953
imp 954 6
imp 955 6
all 956
imp 957 6
imp 958 6
all 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 926 970
imp 649 971
all 972
all 973
v n18
= 12 975
imp 976 6
all 977
imp 978 6
imp 979 111
all 980
all 981
+ 378 2
s 194
* 984 30
s 985
= 983 986
imp 987 6
all 988
imp 989 6
* 2 986
+ 991 377
= 10 992
imp 993 6
all 994
imp 995 6
imp 996 6
imp 990 997
imp 998 6
imp 999 6
imp 982 1000
imp 1001 6
imp 1002 6
imp 70 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
+ 0 2
= 1012 4
imp 1013 6
all 1014
imp 1015 6
* 115 30
s 1017
= 161 1018
imp 1019 6
all 1020
imp 1021 6
* 2 1018
+ 1023 33
= 10 1024
imp 1025 6
all 1026
imp 1027 6
imp 1028 6
imp 1022 1029
imp 1030 6
= 32 13
imp 1032 6
all 1033
imp 1034 6
* 115 4
s 1036
= 12 1037
imp 1038 6
all 1039
imp 1040 6
* 2 1037
+ 1042 10
= 975 1043
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
imp 1041 1048
imp 1049 6
+ 72 2
= 1051 40
imp 1052 6
all 1053
imp 1054 6
imp 1055 319
+ 40 2
= 1057 71
imp 1058 6
all 1059
imp 1060 6
+ 117 0
= 1062 249
= 116 986
imp 1064 6
all 1065
imp 1066 6
+ 991 40
= 10 1068
imp 1069 6
all 1070
imp 1071 6
imp 1072 6
imp 1067 1073
imp 1074 6
imp 1075 6
imp 982 1076
imp 1077 6
imp 1078 6
imp 70 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
all 1085
imp 1086 6
= 12 249
imp 1088 6
all 1089
imp 1090 6
imp 1091 111
all 1092
all 1093
* 259 30
s 1095
= 161 1096
imp 1097 6
all 1098
imp 1099 6
* 2 1096
+ 1101 33
= 10 1102
imp 1103 6
all 1104
imp 1105 6
imp 1106 6
imp 1100 1107
imp 1108 6
imp 1109 6
imp 1094 1110
imp 1111 6
imp 1112 6
imp 70 1113
imp 1114 6
imp 1115 6
all 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 445
imp 1122 6
imp 1123 6
imp 1087 1124
imp 1125 6
imp 1126 6
imp 1063 1127
imp 1128 6
imp 1129 6
all 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 6
all 1139
imp 1140 6
imp 1061 1141
imp 1142 6
imp 1056 1143
imp 1144 6
= 10 50
imp 1146 6
imp 1145 1147
imp 1148 6
imp 1149 6
imp 1050 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 528
imp 1159 6
imp 1160 6
imp 193 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 6
all 1167
imp 1168 6
imp 1035 1169
all 1170
imp 1171 6
imp 1031 1172
imp 1173 6
imp 1174 6
imp 159 1175
imp 1176 6
imp 1177 6
all 1178
imp 1179 6
imp 1180 6
all 1181
imp 1182 6
= 3 1018
imp 1184 6
all 1185
imp 1186 6
+ 1023 0
= 10 1188
imp 1189 6
all 1190
imp 1191 6
imp 1192 6
imp 1187 1193
imp 1194 6
* 115 377
s 1196
= 12 1197
imp 1198 6
all 1199
imp 1200 6
* 2 1197
+ 1202 10
= 194 1203
imp 1204 6
all 1205
imp 1206 6
imp 1207 6
imp 1201 1208
imp 1209 6
imp 1210 1150
imp 1211 6
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 528
imp 1219 6
imp 1220 6
imp 193 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 6
all 1227
imp 1228 6
imp 1035 1229
all 1230
imp 1231 6
imp 1195 1232
imp 1233 6
imp 1234 6
imp 159 1235
imp 1236 6
imp 1237 6
all 1238
imp 1239 6
imp 1240 6
all 1241
imp 1242 6
* 10 377
+ 2 1244
= 30 1245
imp 1243 1246
imp 1183 1247
imp 1016 1248
all 1249
all 1250
all 1251
imp 1252 6
imp 1011 1253
imp 1254 6
imp 1255 6
imp 974 1256
imp 1257 6
imp 1258 6
imp 911 1259
imp 1260 6
imp 1261 6
imp 645 1262
imp 1263 6
imp 1264 6
all 1265
imp 1266 6
imp 1267 6
all 1268
imp 1269 6
imp 1270 6
all 1271
imp 1272 6
imp 1273 6
all 1274
imp 1275 6
= 12 326
imp 1277 6
all 1278
imp 1279 6
* 160 20
s 1281
= 12 1282
imp 1283 6
all 1284
imp 1285 6
* 2 1282
+ 1287 10
= 117 1288
imp 1289 6
all 1290
imp 1291 6
imp 1292 6
imp 1286 1293
imp 1294 6
* 160 40
s 1296
= 32 1297
imp 1298 6
all 1299
imp 1300 6
* 2 1297
+ 1302 30
= 13 1303
imp 1304 6
all 1305
imp 1306 6
imp 1307 6
imp 1301 1308
imp 1309 6
+ 2 2
= 33 1311
imp 1312 6
all 1313
imp 1314 6
= 10 30
imp 1315 1316
imp 1315 6
= 10 2
imp 1318 1319
imp 1320 6
imp 1317 1321
imp 1322 6
imp 1323 6
imp 1310 1324
imp 1325 6
imp 1326 6
imp 1295 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 664 1335
imp 1280 1336
all 1337
all 1338
= 12 1297
imp 1340 6
all 1341
imp 1342 6
+ 1302 10
= 13 1344
imp 1345 6
all 1346
imp 1347 6
imp 1348 6
imp 1343 1349
imp 1350 6
= 32 1282
imp 1352 6
all 1353
imp 1354 6
+ 1287 30
= 117 1356
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
imp 1355 1361
imp 1362 6
imp 1363 1324
imp 1364 6
imp 1365 6
imp 1351 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 1371 6
all 1372
imp 1373 6
imp 926 1374
imp 1280 1375
all 1376
all 1377
= 1012 249
imp 1379 6
all 1380
imp 1381 6
= 10 53
+ 2 258
= 30 1384
imp 1383 1385
imp 1383 6
= 30 2
imp 1387 1388
imp 1389 6
imp 1386 1390
imp 1391 6
imp 1243 1392
imp 1183 1393
imp 1382 1394
all 1395
all 1396
all 1397
imp 1398 6
imp 1378 1399
imp 1400 6
imp 1401 6
imp 1339 1402
imp 1403 6
imp 1404 6
imp 1276 1405
imp 1406 6
imp 1407 6
all 1408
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
all 1420
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
imp 1431 6
all 1432
imp 1433 6
all 1434
imp 1435 1435
* 160 30
s 1437
= 3 1438
imp 1439 6
all 1440
imp 1441 6
* 2 1438
+ 1443 0
= 10 1444
imp 1445 6
all 1446
imp 1447 6
imp 1448 6
imp 1442 1449
imp 1450 6
= 765 249
imp 1452 6
all 1453
imp 1454 6
+ 13 0
= 1456 326
imp 1455 1457
+ 249 2
= 1459 20
imp 1460 6
all 1461
imp 1462 6
imp 1463 737
imp 1464 6
imp 1458 1465
imp 1466 6
* 672 566
s 1468
= 3 1469
imp 1470 6
all 1471
imp 1472 6
* 2 1469
+ 1474 0
= 377 1475
imp 1476 6
all 1477
imp 1478 6
imp 1479 6
imp 1473 1480
imp 1481 6
+ 250 2
= 1483 20
imp 1484 6
all 1485
imp 1486 6
imp 1487 289
= 770 194
= 116 223
imp 1490 6
all 1491
imp 1492 6
+ 228 40
= 10 1494
imp 1495 6
all 1496
imp 1497 6
imp 1498 6
imp 1493 1499
imp 1500 6
imp 1501 6
imp 217 1502
imp 1503 6
imp 1504 6
imp 70 1505
imp 1506 6
imp 1507 6
all 1508
imp 1509 6
imp 1510 6
all 1511
imp 1512 6
imp 1513 838
imp 1514 6
imp 1515 6
imp 1489 1516
imp 1517 6
imp 1518 6
all 1519
imp 1520 6
imp 1521 6
all 1522
imp 1523 6
imp 1524 6
all 1525
imp 1526 6
imp 1527 6
all 1528
imp 1529 6
imp 1455 1530
imp 1531 6
imp 1488 1532
imp 1533 6
* 30 194
s 1535
+ 1536 2
= 1537 97
imp 1538 6
all 1539
imp 1540 6
+ 102 1535
= 33 1542
imp 1543 6
all 1544
imp 1545 6
imp 1546 6
imp 1541 1547
imp 1548 6
imp 91 1549
imp 409 1550
all 1551
all 1552
imp 1553 428
imp 1554 6
imp 1555 6
imp 70 1556
imp 1557 6
imp 1558 6
all 1559
imp 1560 6
imp 1561 6
all 1562
imp 1563 6
= 33 876
imp 1565 6
imp 1564 1566
imp 1567 6
imp 1568 6
imp 1534 1569
imp 1570 6
imp 1571 6
imp 1482 1572
imp 1573 6
imp 1574 6
imp 1467 1575
imp 1576 6
imp 1577 6
all 1578
imp 1579 6
imp 1580 6
all 1581
imp 1582 6
imp 1583 6
all 1584
imp 1585 6
imp 1586 6
all 1587
imp 1588 6
imp 1589 528
imp 1590 6
imp 1591 6
imp 193 1592
imp 1593 6
imp 1594 6
all 1595
imp 1596 6
imp 1597 6
all 1598
imp 1599 6
imp 746 1600
all 1601
imp 1602 6
imp 1451 1603
imp 1604 6
imp 1605 6
imp 159 1606
imp 1607 6
imp 1608 6
all 1609
imp 1610 6
imp 1611 6
all 1612
imp 1613 6
imp 1614 6
all 1615
imp 1616 6
all 1617
all 1618
all 1619
all 1620
all 1621
imp 1622 1622
* 30 20
s 1624
+ 1625 2
= 1626 97
imp 1627 6
all 1628
imp 1629 6
+ 102 1624
= 33 1631
imp 1632 6
all 1633
imp 1634 6
imp 1635 6
imp 1630 1636
imp 1637 6
imp 91 1638
imp 1280 1639
all 1640
all 1641
* 72 30
s 1643
= 3 1644
imp 1645 6
all 1646
imp 1647 6
* 2 1644
+ 1649 0
= 10 1650
imp 1651 6
all 1652
imp 1653 6
imp 1654 6
imp 1648 1655
imp 1656 6
imp 1657 6
imp 1642 1658
imp 1659 6
imp 1660 6
imp 70 1661
imp 1662 6
imp 1663 6
all 1664
imp 1665 6
imp 1666 6
all 1667
imp 1668 6
imp 1669 528
imp 1670 6
imp 1671 6
imp 193 1672
imp 1673 6
imp 1674 6
all 1675
imp 1676 6
imp 1677 6
all 1678
imp 1679 6
imp 746 1680
all 1681
imp 1682 6
imp 1451 1683
imp 1684 6
imp 1685 6
imp 159 1686
imp 1687 6
imp 1688 6
all 1689
imp 1690 6
imp 1691 6
all 1692
imp 1693 6
imp 1694 6
all 1695
imp 1696 6
all 1697
all 1698
imp 1699 1699
s 72
* 1701 30
s 1702
= 673 1703
imp 1704 6
all 1705
imp 1706 6
* 2 1703
+ 1708 20
= 10 1709
imp 1710 6
all 1711
imp 1712 6
imp 1713 6
imp 1707 1714
imp 1715 6
= 32 259
imp 1717 6
all 1718
imp 1719 6
= 765 312
imp 1721 6
all 1722
imp 1723 6
= 1456 984
imp 1724 1725
+ 312 2
= 1727 20
imp 1728 6
all 1729
imp 1730 6
imp 1731 737
imp 1732 6
imp 1726 1733
imp 1734 6
* 672 328
s 1736
= 3 1737
imp 1738 6
all 1739
imp 1740 6
* 2 1737
+ 1742 0
= 210 1743
imp 1744 6
all 1745
imp 1746 6
imp 1747 6
imp 1741 1748
imp 1749 6
= 314 20
imp 1751 6
all 1752
imp 1753 6
imp 1754 289
= 770 329
imp 369 838
imp 1757 6
imp 1758 6
imp 1756 1759
imp 1760 6
imp 1761 6
all 1762
imp 1763 6
imp 1764 6
all 1765
imp 1766 6
imp 1767 6
all 1768
imp 1769 6
imp 1770 6
all 1771
imp 1772 6
imp 1724 1773
imp 1774 6
imp 1755 1775
imp 1776 6
* 30 220
s 1778
+ 1779 2
= 1780 97
imp 1781 6
all 1782
imp 1783 6
+ 102 1778
= 33 1785
imp 1786 6
all 1787
imp 1788 6
imp 1789 6
imp 1784 1790
imp 1791 6
imp 91 1792
imp 409 1793
all 1794
all 1795
imp 1796 428
imp 1797 6
imp 1798 6
imp 70 1799
imp 1800 6
imp 1801 6
all 1802
imp 1803 6
imp 1804 6
all 1805
imp 1806 6
imp 1807 1566
imp 1808 6
imp 1809 6
imp 1777 1810
imp 1811 6
imp 1812 6
imp 1750 1813
imp 1814 6
imp 1815 6
imp 1735 1816
imp 1817 6
imp 1818 6
all 1819
imp 1820 6
imp 1821 6
all 1822
imp 1823 6
imp 1824 6
all 1825
imp 1826 6
imp 1827 6
all 1828
imp 1829 6
imp 1830 528
imp 1831 6
imp 1832 6
imp 193 1833
imp 1834 6
imp 1835 6
all 1836
imp 1837 6
imp 1838 6
all 1839
imp 1840 6
imp 1720 1841
all 1842
imp 1843 6
imp 1716 1844
imp 1845 6
imp 1846 6
imp 159 1847
imp 1848 6
imp 1849 6
all 1850
imp 1851 6
imp 1852 6
all 1853
imp 1854 6
= 219 1703
imp 1856 6
all 1857
imp 1858 6
+ 1708 13
= 10 1860
imp 1861 6
all 1862
imp 1863 6
imp 1864 6
imp 1859 1865
imp 1866 6
* 672 975
s 1868
= 3 1869
imp 1870 6
all 1871
imp 1872 6
* 2 1869
+ 1874 0
= 220 1875
imp 1876 6
all 1877
imp 1878 6
imp 1879 6
imp 1873 1880
imp 1881 6
imp 1882 1813
imp 1883 6
imp 1884 6
imp 1735 1885
imp 1886 6
imp 1887 6
all 1888
imp 1889 6
imp 1890 6
all 1891
imp 1892 6
imp 1893 6
all 1894
imp 1895 6
imp 1896 6
all 1897
imp 1898 6
imp 1899 528
imp 1900 6
imp 1901 6
imp 193 1902
imp 1903 6
imp 1904 6
all 1905
imp 1906 6
imp 1907 6
all 1908
imp 1909 6
imp 1720 1910
all 1911
imp 1912 6
imp 1867 1913
imp 1914 6
imp 1915 6
imp 159 1916
imp 1917 6
imp 1918 6
all 1919
imp 1920 6
imp 1921 6
all 1922
imp 1923 6
= 116 1703
imp 1925 6
all 1926
imp 1927 6
+ 1708 40
= 10 1929
imp 1930 6
all 1931
imp 1932 6
imp 1933 6
imp 1928 1934
imp 1935 6
* 30 221
s 1937
+ 1938 2
= 1939 97
imp 1940 6
all 1941
imp 1942 6
+ 102 1937
= 33 1944
imp 1945 6
all 1946
imp 1947 6
imp 1948 6
imp 1943 1949
imp 1950 6
imp 91 1951
imp 409 1952
all 1953
all 1954
imp 1955 428
imp 1956 6
imp 1957 6
imp 70 1958
imp 1959 6
imp 1960 6
all 1961
imp 1962 6
imp 1963 6
all 1964
imp 1965 6
imp 1966 1566
imp 1967 6
imp 1968 6
imp 1777 1969
imp 1970 6
imp 1971 6
imp 1750 1972
imp 1973 6
imp 1974 6
imp 1735 1975
imp 1976 6
imp 1977 6
all 1978
imp 1979 6
imp 1980 6
all 1981
imp 1982 6
imp 1983 6
all 1984
imp 1985 6
imp 1986 6
all 1987
imp 1988 6
imp 1989 528
imp 1990 6
imp 1991 6
imp 193 1992
imp 1993 6
imp 1994 6
all 1995
imp 1996 6
imp 1997 6
all 1998
imp 1999 6
imp 1720 2000
all 2001
imp 2002 6
imp 1936 2003
imp 2004 6
imp 2005 6
imp 159 2006
imp 2007 6
imp 2008 6
all 2009
imp 2010 6
imp 2011 6
all 2012
imp 2013 6
= 161 1703
imp 2015 6
all 2016
imp 2017 6
+ 1708 33
= 10 2019
imp 2020 6
all 2021
imp 2022 6
imp 2023 6
imp 2018 2024
imp 2025 6
imp 1882 1972
imp 2027 6
imp 2028 6
imp 1735 2029
imp 2030 6
imp 2031 6
all 2032
imp 2033 6
imp 2034 6
all 2035
imp 2036 6
imp 2037 6
all 2038
imp 2039 6
imp 2040 6
all 2041
imp 2042 6
imp 2043 528
imp 2044 6
imp 2045 6
imp 193 2046
imp 2047 6
imp 2048 6
all 2049
imp 2050 6
imp 2051 6
all 2052
imp 2053 6
imp 1720 2054
all 2055
imp 2056 6
imp 2026 2057
imp 2058 6
imp 2059 6
imp 159 2060
imp 2061 6
imp 2062 6
all 2063
imp 2064 6
imp 2065 6
all 2066
imp 2067 6
* 30 71
s 2069
+ 2070 2
= 2071 97
imp 2072 6
all 2073
imp 2074 6
+ 102 2069
= 33 2076
imp 2077 6
all 2078
imp 2079 6
imp 2080 6
imp 2075 2081
imp 2082 6
imp 91 2083
imp 1280 2084
all 2085
all 2086
imp 2087 1658
imp 2088 6
imp 2089 6
imp 70 2090
imp 2091 6
imp 2092 6
all 2093
imp 2094 6
imp 2095 6
all 2096
imp 2097 6
+ 10 0
+ 30 33
* 672 13
* 2101 2
+ 2100 2102
= 2099 2103
imp 2098 2104
imp 2068 2105
imp 2014 2106
imp 1924 2107
imp 1855 2108
all 2109
all 2110
all 2111
all 2112
all 2113
all 2114
= 32 708
imp 2116 6
all 2117
imp 2118 6
= 765 378
imp 2120 6
all 2121
imp 2122 6
s 566
= 1456 2124
imp 2123 2125
= 983 20
imp 2127 6
all 2128
imp 2129 6
imp 2130 737
imp 2131 6
imp 2126 2132
imp 2133 6
s 378
+ 2135 2
= 2136 20
imp 2137 6
all 2138
imp 2139 6
imp 2140 289
s 975
= 770 2142
= 12 341
imp 2144 6
all 2145
imp 2146 6
imp 2147 111
all 2148
all 2149
s 210
s 2151
* 2152 30
s 2153
= 116 2154
imp 2155 6
all 2156
imp 2157 6
* 2 2154
+ 2159 40
= 10 2160
imp 2161 6
all 2162
imp 2163 6
imp 2164 6
imp 2158 2165
imp 2166 6
imp 2167 6
imp 2150 2168
imp 2169 6
imp 2170 6
imp 70 2171
imp 2172 6
imp 2173 6
all 2174
imp 2175 6
imp 2176 6
all 2177
imp 2178 6
imp 2179 838
imp 2180 6
imp 2181 6
imp 2143 2182
imp 2183 6
imp 2184 6
all 2185
imp 2186 6
imp 2187 6
all 2188
imp 2189 6
imp 2190 6
all 2191
imp 2192 6
imp 2193 6
all 2194
imp 2195 6
imp 2123 2196
imp 2197 6
imp 2141 2198
imp 2199 6
* 30 4
s 2201
+ 2202 2
= 2203 97
imp 2204 6
all 2205
imp 2206 6
+ 102 2201
= 33 2208
imp 2209 6
all 2210
imp 2211 6
imp 2212 6
imp 2207 2213
imp 2214 6
imp 91 2215
imp 409 2216
all 2217
all 2218
imp 2219 428
imp 2220 6
imp 2221 6
imp 70 2222
imp 2223 6
imp 2224 6
all 2225
imp 2226 6
imp 2227 6
all 2228
imp 2229 6
imp 2230 1566
imp 2231 6
imp 2232 6
imp 2200 2233
imp 2234 6
imp 2235 6
imp 1882 2236
imp 2237 6
imp 2238 6
imp 2134 2239
imp 2240 6
imp 2241 6
all 2242
imp 2243 6
imp 2244 6
all 2245
imp 2246 6
imp 2247 6
all 2248
imp 2249 6
imp 2250 6
all 2251
imp 2252 6
imp 2253 528
imp 2254 6
imp 2255 6
imp 193 2256
imp 2257 6
imp 2258 6
all 2259
imp 2260 6
imp 2261 6
all 2262
imp 2263 6
imp 2119 2264
all 2265
imp 2266 6
imp 134 2267
imp 2268 6
imp 2269 6
imp 159 2270
imp 2271 6
imp 2272 6
all 2273
imp 2274 6
imp 2275 6
all 2276
imp 2277 6
= 161 121
imp 2279 6
all 2280
imp 2281 6
+ 126 33
= 10 2283
imp 2284 6
all 2285
imp 2286 6
imp 2287 6
imp 2282 2288
imp 2289 6
* 672 194
s 2291
= 3 2292
imp 2293 6
all 2294
imp 2295 6
* 2 2292
+ 2297 0
= 4 2298
imp 2299 6
all 2300
imp 2301 6
imp 2302 6
imp 2296 2303
imp 2304 6
imp 2305 2236
imp 2306 6
imp 2307 6
imp 2134 2308
imp 2309 6
imp 2310 6
all 2311
imp 2312 6
imp 2313 6
all 2314
imp 2315 6
imp 2316 6
all 2317
imp 2318 6
imp 2319 6
all 2320
imp 2321 6
imp 2322 528
imp 2323 6
imp 2324 6
imp 193 2325
imp 2326 6
imp 2327 6
all 2328
imp 2329 6
imp 2330 6
all 2331
imp 2332 6
imp 2119 2333
all 2334
imp 2335 6
imp 2290 2336
imp 2337 6
imp 2338 6
imp 159 2339
imp 2340 6
imp 2341 6
all 2342
imp 2343 6
imp 2344 6
all 2345
imp 2346 6
= 32 20
imp 2348 6
all 2349
imp 2350 6
imp 775 1639
all 2352
all 2353
= 3 780
imp 2355 6
all 2356
imp 2357 6
+ 785 0
= 10 2359
imp 2360 6
all 2361
imp 2362 6
imp 2363 6
imp 2358 2364
imp 2365 6
imp 2366 6
imp 2354 2367
imp 2368 6
imp 2369 6
imp 70 2370
imp 2371 6
imp 2372 6
all 2373
imp 2374 6
imp 2375 6
all 2376
imp 2377 6
imp 2378 528
imp 2379 6
imp 2380 6
imp 193 2381
imp 2382 6
imp 2383 6
all 2384
imp 2385 6
imp 2386 6
all 2387
imp 2388 6
imp 2351 2389
all 2390
imp 2391 6
imp 427 2392
imp 2393 6
imp 2394 6
imp 159 2395
imp 2396 6
imp 2397 6
all 2398
imp 2399 6
imp 2400 6
all 2401
imp 2402 6
* 115 33
* 2404 2
+ 30 2405
= 10 2406
imp 2403 2407
imp 2347 2408
imp 2278 2409
all 2410
all 2411
all 2412
all 2413
imp 2115 2414
all 2415
all 2416
all 2417
all 2418
all 2419
all 2420
imp 2421 2421
= 1012 115
imp 2423 6
all 2424
imp 2425 6
imp 1031 1232
imp 2427 6
imp 2428 6
imp 159 2429
imp 2430 6
imp 2431 6
all 2432
imp 2433 6
imp 2434 6
all 2435
imp 2436 6
* 115 249
s 2438
= 12 2439
imp 2440 6
all 2441
imp 2442 6
* 2 2439
+ 2444 10
= 566 2445
imp 2446 6
all 2447
imp 2448 6
imp 2449 6
imp 2443 2450
imp 2451 6
imp 2452 1150
imp 2453 6
imp 2454 6
all 2455
imp 2456 6
imp 2457 6
all 2458
imp 2459 6
imp 2460 528
imp 2461 6
imp 2462 6
imp 193 2463
imp 2464 6
imp 2465 6
all 2466
imp 2467 6
imp 2468 6
all 2469
imp 2470 6
imp 1035 2471
all 2472
imp 2473 6
imp 1195 2474
imp 2475 6
imp 2476 6
imp 159 2477
imp 2478 6
imp 2479 6
all 2480
imp 2481 6
imp 2482 6
all 2483
imp 2484 6
+ 2 0
= 30 2486
imp 1383 2487
imp 2488 1390
imp 2489 6
imp 2485 2490
imp 2437 2491
imp 2426 2492
all 2493
all 2494
all 2495
imp 2496 2115
all 2497
all 2498
all 2499
all 2500
all 2501
all 2502
imp 2503 2503
= 1012 177
imp 2505 6
all 2506
imp 2507 6
imp 1031 2474
imp 2509 6
imp 2510 6
imp 159 2511
imp 2512 6
imp 2513 6
all 2514
imp 2515 6
imp 2516 6
all 2517
imp 2518 6
* 115 258
s 2520
= 12 2521
imp 2522 6
all 2523
imp 2524 6
* 2 2521
+ 2526 10
= 326 2527
imp 2528 6
all 2529
imp 2530 6
imp 2531 6
imp 2525 2532
imp 2533 6
imp 2534 1150
imp 2535 6
imp 2536 6
all 2537
imp 2538 6
imp 2539 6
all 2540
imp 2541 6
imp 2542 528
imp 2543 6
imp 2544 6
imp 193 2545
imp 2546 6
imp 2547 6
all 2548
imp 2549 6
imp 2550 6
all 2551
imp 2552 6
imp 1035 2553
all 2554
imp 2555 6
imp 1195 2556
imp 2557 6
imp 2558 6
imp 159 2559
imp 2560 6
imp 2561 6
all 2562
imp 2563 6
imp 2564 6
all 2565
imp 2566 6
+ 2 20
= 30 2568
imp 1383 2569
imp 2570 1390
imp 2571 6
imp 2567 2572
imp 2519 2573
imp 2508 2574
all 2575
all 2576
all 2577
imp 1419 2578
all 2579
all 2580
all 2581
all 2582
all 2583
all 2584
= 3 312
imp 2586 6
all 2587
imp 2588 6
imp 2589 641
all 2590
all 2591
all 2592
= 12 984
imp 2594 6
all 2595
imp 2596 6
= 673 344
imp 2598 6
all 2599
imp 2600 6
+ 349 20
= 10 2602
imp 2603 6
all 2604
imp 2605 6
imp 2606 6
imp 2601 2607
imp 2608 6
imp 2609 6
imp 339 2610
imp 2611 6
imp 2612 6
imp 70 2613
imp 2614 6
imp 2615 6
all 2616
imp 2617 6
imp 2618 6
all 2619
imp 2620 6
imp 2621 890
imp 2622 6
imp 2623 6
all 2624
imp 2625 6
imp 2626 6
all 2627
imp 2628 6
imp 2629 6
all 2630
imp 2631 6
imp 2632 6
all 2633
imp 2634 6
imp 2635 6
all 2636
imp 2637 6
imp 664 2638
imp 2597 2639
all 2640
all 2641
imp 2621 953
imp 2643 6
imp 2644 6
all 2645
imp 2646 6
imp 2647 6
all 2648
imp 2649 6
imp 2650 6
all 2651
imp 2652 6
imp 2653 6
all 2654
imp 2655 6
imp 2656 6
all 2657
imp 2658 6
imp 926 2659
imp 2597 2660
all 2661
all 2662
= 12 2142
imp 2664 6
all 2665
imp 2666 6
imp 2667 111
all 2668
all 2669
s 984
* 2671 30
s 2672
= 983 2673
imp 2674 6
all 2675
imp 2676 6
* 2 2673
+ 2678 377
= 10 2679
imp 2680 6
all 2681
imp 2682 6
imp 2683 6
imp 2677 2684
imp 2685 6
imp 2686 6
imp 2670 2687
imp 2688 6
imp 2689 6
imp 70 2690
imp 2691 6
imp 2692 6
all 2693
imp 2694 6
imp 2695 6
all 2696
imp 2697 6
= 1012 312
imp 2699 6
all 2700
imp 2701 6
imp 2702 1248
all 2703
all 2704
all 2705
imp 2706 6
imp 2698 2707
imp 2708 6
imp 2709 6
imp 2663 2710
imp 2711 6
imp 2712 6
imp 2642 2713
imp 2714 6
imp 2715 6
imp 2593 2716
imp 2717 6
imp 2718 6
all 2719
imp 2720 6
imp 2721 6
all 2722
imp 2723 6
imp 2724 6
all 2725
imp 2726 6
imp 2727 6
all 2728
imp 2729 6
s 326
= 12 2731
imp 2732 6
all 2733
imp 2734 6
imp 2735 1336
all 2736
all 2737
imp 2735 1375
all 2739
all 2740
= 1012 250
imp 2742 6
all 2743
imp 2744 6
imp 2745 1394
all 2746
all 2747
all 2748
imp 2749 6
imp 2741 2750
imp 2751 6
imp 2752 6
imp 2738 2753
imp 2754 6
imp 2755 6
imp 2730 2756
imp 2757 6
imp 2758 6
all 2759
imp 2760 6
imp 2761 6
all 2762
imp 2763 6
imp 2764 6
all 2765
imp 2766 6
imp 2767 6
all 2768
imp 2769 6
imp 2770 6
all 2771
imp 2772 6
imp 2773 6
all 2774
imp 2775 6
imp 2776 6
all 2777
imp 2778 6
imp 2779 6
all 2780
imp 2781 6
imp 2782 6
all 2783
s 2
hyp
mp 1435 2786 2786
spec 1434 2785 2787
= 3 2142
imp 2789 6
all 2790
imp 2791 6
imp 2792 641
all 2793
all 2794
all 2795
= 12 312
imp 2797 6
all 2798
imp 2799 6
v n26
s 2801
= 12 2802
imp 2803 6
all 2804
imp 2805 6
imp 2806 111
all 2807
all 2808
v n24
s 2810
s 2811
* 2812 30
s 2813
= 673 2814
imp 2815 6
all 2816
imp 2817 6
* 2 2814
+ 2819 20
= 10 2820
imp 2821 6
all 2822
imp 2823 6
imp 2824 6
imp 2818 2825
imp 2826 6
imp 2827 6
imp 2809 2828
imp 2829 6
imp 2830 6
imp 70 2831
imp 2832 6
imp 2833 6
all 2834
imp 2835 6
imp 2836 6
all 2837
imp 2838 6
imp 2839 890
imp 2840 6
imp 2841 6
all 2842
imp 2843 6
imp 2844 6
all 2845
imp 2846 6
imp 2847 6
all 2848
imp 2849 6
imp 2850 6
all 2851
imp 2852 6
imp 2853 6
all 2854
imp 2855 6
imp 664 2856
imp 2800 2857
all 2858
all 2859
imp 2839 953
imp 2861 6
imp 2862 6
all 2863
imp 2864 6
imp 2865 6
all 2866
imp 2867 6
imp 2868 6
all 2869
imp 2870 6
imp 2871 6
all 2872
imp 2873 6
imp 2874 6
all 2875
imp 2876 6
imp 926 2877
imp 2800 2878
all 2879
all 2880
= 12 221
imp 2882 6
all 2883
imp 2884 6
imp 2885 111
all 2886
all 2887
* 313 30
s 2889
= 983 2890
imp 2891 6
all 2892
imp 2893 6
* 2 2890
+ 2895 377
= 10 2896
imp 2897 6
all 2898
imp 2899 6
imp 2900 6
imp 2894 2901
imp 2902 6
imp 2903 6
imp 2888 2904
imp 2905 6
imp 2906 6
imp 70 2907
imp 2908 6
imp 2909 6
all 2910
imp 2911 6
imp 2912 6
all 2913
imp 2914 6
= 1012 2142
imp 2916 6
all 2917
imp 2918 6
imp 2919 1248
all 2920
all 2921
all 2922
imp 2923 6
imp 2915 2924
imp 2925 6
imp 2926 6
imp 2881 2927
imp 2928 6
imp 2929 6
imp 2860 2930
imp 2931 6
imp 2932 6
imp 2796 2933
imp 2934 6
imp 2935 6
all 2936
imp 2937 6
imp 2938 6
all 2939
imp 2940 6
imp 2941 6
all 2942
imp 2943 6
imp 2944 6
all 2945
imp 2946 6
imp 254 1336
all 2948
all 2949
imp 254 1375
all 2951
all 2952
= 1012 2124
imp 2954 6
all 2955
imp 2956 6
imp 2957 1394
all 2958
all 2959
all 2960
imp 2961 6
imp 2953 2962
imp 2963 6
imp 2964 6
imp 2950 2965
imp 2966 6
imp 2967 6
imp 2947 2968
imp 2969 6
imp 2970 6
all 2971
imp 2972 6
imp 2973 6
all 2974
imp 2975 6
imp 2976 6
all 2977
imp 2978 6
imp 2979 6
all 2980
imp 2981 6
s 250
* 2983 30
s 2984
= 116 2985
imp 2986 6
all 2987
imp 2988 6
* 2 2985
+ 2990 40
= 10 2991
imp 2992 6
all 2993
imp 2994 6
imp 2995 6
imp 2989 2996
imp 2997 6
= 32 2124
imp 2999 6
all 3000
imp 3001 6
= 765 329
imp 3003 6
all 3004
imp 3005 6
= 1456 221
imp 3006 3007
+ 329 2
= 3009 20
imp 3010 6
all 3011
imp 3012 6
imp 3013 737
imp 3014 6
imp 3008 3015
imp 3016 6
s 329
+ 3018 2
= 3019 20
imp 3020 6
all 3021
imp 3022 6
imp 3023 289
= 770 341
v n28
s 3026
= 12 3027
imp 3028 6
all 3029
imp 3030 6
imp 3031 111
all 3032
all 3033
s 2802
* 3035 30
s 3036
= 116 3037
imp 3038 6
all 3039
imp 3040 6
* 2 3037
+ 3042 40
= 10 3043
imp 3044 6
all 3045
imp 3046 6
imp 3047 6
imp 3041 3048
imp 3049 6
imp 3050 6
imp 3034 3051
imp 3052 6
imp 3053 6
imp 70 3054
imp 3055 6
imp 3056 6
all 3057
imp 3058 6
imp 3059 6
all 3060
imp 3061 6
imp 3062 838
imp 3063 6
imp 3064 6
imp 3025 3065
imp 3066 6
imp 3067 6
all 3068
imp 3069 6
imp 3070 6
all 3071
imp 3072 6
imp 3073 6
all 3074
imp 3075 6
imp 3076 6
all 3077
imp 3078 6
imp 3006 3079
imp 3080 6
imp 3024 3081
imp 3082 6
imp 3083 2233
imp 3084 6
imp 3085 6
imp 2305 3086
imp 3087 6
imp 3088 6
imp 3017 3089
imp 3090 6
imp 3091 6
all 3092
imp 3093 6
imp 3094 6
all 3095
imp 3096 6
imp 3097 6
all 3098
imp 3099 6
imp 3100 6
all 3101
imp 3102 6
imp 3103 528
imp 3104 6
imp 3105 6
imp 193 3106
imp 3107 6
imp 3108 6
all 3109
imp 3110 6
imp 3111 6
all 3112
imp 3113 6
imp 3002 3114
all 3115
imp 3116 6
imp 2998 3117
imp 3118 6
imp 3119 6
imp 159 3120
imp 3121 6
imp 3122 6
all 3123
imp 3124 6
imp 3125 6
all 3126
imp 3127 6
= 161 2985
imp 3129 6
all 3130
imp 3131 6
+ 2990 33
= 10 3133
imp 3134 6
all 3135
imp 3136 6
imp 3137 6
imp 3132 3138
imp 3139 6
imp 1482 3086
imp 3141 6
imp 3142 6
imp 3017 3143
imp 3144 6
imp 3145 6
all 3146
imp 3147 6
imp 3148 6
all 3149
imp 3150 6
imp 3151 6
all 3152
imp 3153 6
imp 3154 6
all 3155
imp 3156 6
imp 3157 528
imp 3158 6
imp 3159 6
imp 193 3160
imp 3161 6
imp 3162 6
all 3163
imp 3164 6
imp 3165 6
all 3166
imp 3167 6
imp 3002 3168
all 3169
imp 3170 6
imp 3140 3171
imp 3172 6
imp 3173 6
imp 159 3174
imp 3175 6
imp 3176 6
all 3177
imp 3178 6
imp 3179 6
all 3180
imp 3181 6
= 12 328
imp 3183 6
all 3184
imp 3185 6
imp 3186 1639
all 3187
all 3188
* 2142 30
s 3190
= 3 3191
imp 3192 6
all 3193
imp 3194 6
* 2 3191
+ 3196 0
= 10 3197
imp 3198 6
all 3199
imp 3200 6
imp 3201 6
imp 3195 3202
imp 3203 6
imp 3204 6
imp 3189 3205
imp 3206 6
imp 3207 6
imp 70 3208
imp 3209 6
imp 3210 6
all 3211
imp 3212 6
imp 3213 6
all 3214
imp 3215 6
imp 3216 528
imp 3217 6
imp 3218 6
imp 193 3219
imp 3220 6
imp 3221 6
all 3222
imp 3223 6
imp 3224 6
all 3225
imp 3226 6
imp 2351 3227
all 3228
imp 3229 6
imp 427 3230
imp 3231 6
imp 3232 6
imp 159 3233
imp 3234 6
imp 3235 6
all 3236
imp 3237 6
imp 3238 6
all 3239
imp 3240 6
* 72 117
* 3242 2
+ 30 3243
= 10 3244
imp 3245 6
imp 3241 3246
imp 3247 6
imp 3248 6
imp 3182 3249
imp 3250 6
imp 3251 6
imp 3128 3252
imp 3253 6
imp 3254 6
all 3255
imp 3256 6
imp 3257 6
all 3258
imp 3259 6
imp 3260 6
all 3261
imp 3262 6
all 3263
imp 3264 6
imp 2982 3265
imp 3266 6
imp 3267 6
all 3268
imp 3269 6
imp 3270 6
all 3271
imp 3272 6
imp 3273 6
all 3274
imp 3275 6
imp 3276 6
all 3277
imp 3278 6
imp 3279 6
all 3280
imp 3281 6
= 3 221
imp 3283 6
all 3284
imp 3285 6
imp 3286 641
all 3287
all 3288
all 3289
v n27
s 3291
= 12 3292
imp 3293 6
all 3294
imp 3295 6
imp 3296 111
all 3297
all 3298
s 332
* 3300 30
s 3301
= 673 3302
imp 3303 6
all 3304
imp 3305 6
* 2 3302
+ 3307 20
= 10 3308
imp 3309 6
all 3310
imp 3311 6
imp 3312 6
imp 3306 3313
imp 3314 6
imp 3315 6
imp 3299 3316
imp 3317 6
imp 3318 6
imp 70 3319
imp 3320 6
imp 3321 6
all 3322
imp 3323 6
imp 3324 6
all 3325
imp 3326 6
imp 3327 890
imp 3328 6
imp 3329 6
all 3330
imp 3331 6
imp 3332 6
all 3333
imp 3334 6
imp 3335 6
all 3336
imp 3337 6
imp 3338 6
all 3339
imp 3340 6
imp 3341 6
all 3342
imp 3343 6
imp 664 3344
imp 2667 3345
all 3346
all 3347
imp 3327 953
imp 3349 6
imp 3350 6
all 3351
imp 3352 6
imp 3353 6
all 3354
imp 3355 6
imp 3356 6
all 3357
imp 3358 6
imp 3359 6
all 3360
imp 3361 6
imp 3362 6
all 3363
imp 3364 6
imp 926 3365
imp 2667 3366
all 3367
all 3368
= 12 329
imp 3370 6
all 3371
imp 3372 6
imp 3373 111
all 3374
all 3375
s 2142
* 3377 30
s 3378
= 983 3379
imp 3380 6
all 3381
imp 3382 6
* 2 3379
+ 3384 377
= 10 3385
imp 3386 6
all 3387
imp 3388 6
imp 3389 6
imp 3383 3390
imp 3391 6
imp 3392 6
imp 3376 3393
imp 3394 6
imp 3395 6
imp 70 3396
imp 3397 6
imp 3398 6
all 3399
imp 3400 6
imp 3401 6
all 3402
imp 3403 6
= 1012 221
imp 3405 6
all 3406
imp 3407 6
imp 3408 1248
all 3409
all 3410
all 3411
imp 3412 6
imp 3404 3413
imp 3414 6
imp 3415 6
imp 3369 3416
imp 3417 6
imp 3418 6
imp 3348 3419
imp 3420 6
imp 3421 6
imp 3290 3422
imp 3423 6
imp 3424 6
all 3425
imp 3426 6
imp 3427 6
all 3428
imp 3429 6
imp 3430 6
all 3431
imp 3432 6
imp 3433 6
all 3434
imp 3435 6
= 12 2124
imp 3437 6
all 3438
imp 3439 6
imp 3440 1336
all 3441
all 3442
imp 3440 1375
all 3444
all 3445
= 1012 378
imp 3447 6
all 3448
imp 3449 6
imp 3450 1394
all 3451
all 3452
all 3453
imp 3454 6
imp 3446 3455
imp 3456 6
imp 3457 6
imp 3443 3458
imp 3459 6
imp 3460 6
imp 3436 3461
imp 3462 6
imp 3463 6
all 3464
imp 3465 6
imp 3466 6
all 3467
imp 3468 6
imp 3469 6
all 3470
imp 3471 6
imp 3472 6
all 3473
imp 3474 6
s 2124
* 3476 30
s 3477
= 116 3478
imp 3479 6
all 3480
imp 3481 6
* 2 3478
+ 3483 40
= 10 3484
imp 3485 6
all 3486
imp 3487 6
imp 3488 6
imp 3482 3489
imp 3490 6
= 32 378
imp 3492 6
all 3493
imp 3494 6
= 765 2151
imp 3496 6
all 3497
imp 3498 6
= 1456 329
imp 3499 3500
+ 2151 2
= 3502 20
imp 3503 6
all 3504
imp 3505 6
imp 3506 737
imp 3507 6
imp 3501 3508
imp 3509 6
+ 2152 2
= 3511 20
imp 3512 6
all 3513
imp 3514 6
imp 3515 289
= 770 2811
v n29
s 3518
= 12 3519
imp 3520 6
all 3521
imp 3522 6
imp 3523 111
all 3524
all 3525
s 3292
* 3527 30
s 3528
= 116 3529
imp 3530 6
all 3531
imp 3532 6
* 2 3529
+ 3534 40
= 10 3535
imp 3536 6
all 3537
imp 3538 6
imp 3539 6
imp 3533 3540
imp 3541 6
imp 3542 6
imp 3526 3543
imp 3544 6
imp 3545 6
imp 70 3546
imp 3547 6
imp 3548 6
all 3549
imp 3550 6
imp 3551 6
all 3552
imp 3553 6
imp 3554 838
imp 3555 6
imp 3556 6
imp 3517 3557
imp 3558 6
imp 3559 6
all 3560
imp 3561 6
imp 3562 6
all 3563
imp 3564 6
imp 3565 6
all 3566
imp 3567 6
imp 3568 6
all 3569
imp 3570 6
imp 3499 3571
imp 3572 6
imp 3516 3573
imp 3574 6
imp 3575 2233
imp 3576 6
imp 3577 6
imp 2305 3578
imp 3579 6
imp 3580 6
imp 3510 3581
imp 3582 6
imp 3583 6
all 3584
imp 3585 6
imp 3586 6
all 3587
imp 3588 6
imp 3589 6
all 3590
imp 3591 6
imp 3592 6
all 3593
imp 3594 6
imp 3595 528
imp 3596 6
imp 3597 6
imp 193 3598
imp 3599 6
imp 3600 6
all 3601
imp 3602 6
imp 3603 6
all 3604
imp 3605 6
imp 3495 3606
all 3607
imp 3608 6
imp 3491 3609
imp 3610 6
imp 3611 6
imp 159 3612
imp 3613 6
imp 3614 6
all 3615
imp 3616 6
imp 3617 6
all 3618
imp 3619 6
= 161 3478
imp 3621 6
all 3622
imp 3623 6
+ 3483 33
= 10 3625
imp 3626 6
all 3627
imp 3628 6
imp 3629 6
imp 3624 3630
imp 3631 6
imp 1482 3578
imp 3633 6
imp 3634 6
imp 3510 3635
imp 3636 6
imp 3637 6
all 3638
imp 3639 6
imp 3640 6
all 3641
imp 3642 6
imp 3643 6
all 3644
imp 3645 6
imp 3646 6
all 3647
imp 3648 6
imp 3649 528
imp 3650 6
imp 3651 6
imp 193 3652
imp 3653 6
imp 3654 6
all 3655
imp 3656 6
imp 3657 6
all 3658
imp 3659 6
imp 3495 3660
all 3661
imp 3662 6
imp 3632 3663
imp 3664 6
imp 3665 6
imp 159 3666
imp 3667 6
imp 3668 6
all 3669
imp 3670 6
imp 3671 6
all 3672
imp 3673 6
imp 214 1639
all 3675
all 3676
= 3 223
imp 3678 6
all 3679
imp 3680 6
+ 228 0
= 10 3682
imp 3683 6
all 3684
imp 3685 6
imp 3686 6
imp 3681 3687
imp 3688 6
imp 3689 6
imp 3677 3690
imp 3691 6
imp 3692 6
imp 70 3693
imp 3694 6
imp 3695 6
all 3696
imp 3697 6
imp 3698 6
all 3699
imp 3700 6
imp 3701 528
imp 3702 6
imp 3703 6
imp 193 3704
imp 3705 6
imp 3706 6
all 3707
imp 3708 6
imp 3709 6
all 3710
imp 3711 6
imp 2351 3712
all 3713
imp 3714 6
imp 427 3715
imp 3716 6
imp 3717 6
imp 159 3718
imp 3719 6
imp 3720 6
all 3721
imp 3722 6
imp 3723 6
all 3724
imp 3725 6
* 259 117
* 3727 2
+ 30 3728
= 10 3729
imp 3730 6
imp 3726 3731
imp 3732 6
imp 3733 6
imp 3674 3734
imp 3735 6
imp 3736 6
imp 3620 3737
imp 3738 6
imp 3739 6
all 3740
imp 3741 6
imp 3742 6
all 3743
imp 3744 6
imp 3745 6
all 3746
imp 3747 6
all 3748
imp 3749 6
imp 3475 3750
imp 3751 6
imp 3752 6
all 3753
imp 3754 6
imp 3755 6
all 3756
imp 3757 6
imp 3758 6
all 3759
imp 3760 6
imp 3761 6
all 3762
imp 3763 6
imp 3764 6
all 3765
imp 3766 6
= 3 329
imp 3768 6
all 3769
imp 3770 6
imp 3771 641
all 3772
all 3773
all 3774
= 673 3037
imp 3776 6
all 3777
imp 3778 6
+ 3042 20
= 10 3780
imp 3781 6
all 3782
imp 3783 6
imp 3784 6
imp 3779 3785
imp 3786 6
imp 3787 6
imp 3034 3788
imp 3789 6
imp 3790 6
imp 70 3791
imp 3792 6
imp 3793 6
all 3794
imp 3795 6
imp 3796 6
all 3797
imp 3798 6
imp 3799 890
imp 3800 6
imp 3801 6
all 3802
imp 3803 6
imp 3804 6
all 3805
imp 3806 6
imp 3807 6
all 3808
imp 3809 6
imp 3810 6
all 3811
imp 3812 6
imp 3813 6
all 3814
imp 3815 6
imp 664 3816
imp 2885 3817
all 3818
all 3819
imp 3799 953
imp 3821 6
imp 3822 6
all 3823
imp 3824 6
imp 3825 6
all 3826
imp 3827 6
imp 3828 6
all 3829
imp 3830 6
imp 3831 6
all 3832
imp 3833 6
imp 3834 6
all 3835
imp 3836 6
imp 926 3837
imp 2885 3838
all 3839
all 3840
= 12 2151
imp 3842 6
all 3843
imp 3844 6
imp 3845 111
all 3846
all 3847
s 221
* 3849 30
s 3850
= 983 3851
imp 3852 6
all 3853
imp 3854 6
* 2 3851
+ 3856 377
= 10 3857
imp 3858 6
all 3859
imp 3860 6
imp 3861 6
imp 3855 3862
imp 3863 6
imp 3864 6
imp 3848 3865
imp 3866 6
imp 3867 6
imp 70 3868
imp 3869 6
imp 3870 6
all 3871
imp 3872 6
imp 3873 6
all 3874
imp 3875 6
= 1012 329
imp 3877 6
all 3878
imp 3879 6
imp 3880 1248
all 3881
all 3882
all 3883
imp 3884 6
imp 3876 3885
imp 3886 6
imp 3887 6
imp 3841 3888
imp 3889 6
imp 3890 6
imp 3820 3891
imp 3892 6
imp 3893 6
imp 3775 3894
imp 3895 6
imp 3896 6
all 3897
imp 3898 6
imp 3899 6
all 3900
imp 3901 6
imp 3902 6
all 3903
imp 3904 6
imp 3905 6
all 3906
imp 3907 6
= 12 378
imp 3909 6
all 3910
imp 3911 6
imp 3912 1336
all 3913
all 3914
imp 3912 1375
all 3916
all 3917
= 1012 984
imp 3919 6
all 3920
imp 3921 6
imp 3922 1394
all 3923
all 3924
all 3925
imp 3926 6
imp 3918 3927
imp 3928 6
imp 3929 6
imp 3915 3930
imp 3931 6
imp 3932 6
imp 3908 3933
imp 3934 6
imp 3935 6
all 3936
imp 3937 6
imp 3938 6
all 3939
imp 3940 6
imp 3941 6
all 3942
imp 3943 6
imp 3944 6
all 3945
imp 3946 6
* 2135 30
s 3948
= 116 3949
imp 3950 6
all 3951
imp 3952 6
* 2 3949
+ 3954 40
= 10 3955
imp 3956 6
all 3957
imp 3958 6
imp 3959 6
imp 3953 3960
imp 3961 6
= 32 984
imp 3963 6
all 3964
imp 3965 6
v n22
s 3967
= 765 3968
imp 3969 6
all 3970
imp 3971 6
= 1456 2151
imp 3972 3973
+ 3968 2
= 3975 20
imp 3976 6
all 3977
imp 3978 6
imp 3979 737
imp 3980 6
imp 3974 3981
imp 3982 6
s 3968
+ 3984 2
= 3985 20
imp 3986 6
all 3987
imp 3988 6
imp 3989 289
= 770 332
v n30
s 3992
= 12 3993
imp 3994 6
all 3995
imp 3996 6
imp 3997 111
all 3998
all 3999
s 3027
* 4001 30
s 4002
= 116 4003
imp 4004 6
all 4005
imp 4006 6
* 2 4003
+ 4008 40
= 10 4009
imp 4010 6
all 4011
imp 4012 6
imp 4013 6
imp 4007 4014
imp 4015 6
imp 4016 6
imp 4000 4017
imp 4018 6
imp 4019 6
imp 70 4020
imp 4021 6
imp 4022 6
all 4023
imp 4024 6
imp 4025 6
all 4026
imp 4027 6
imp 4028 838
imp 4029 6
imp 4030 6
imp 3991 4031
imp 4032 6
imp 4033 6
all 4034
imp 4035 6
imp 4036 6
all 4037
imp 4038 6
imp 4039 6
all 4040
imp 4041 6
imp 4042 6
all 4043
imp 4044 6
imp 3972 4045
imp 4046 6
imp 3990 4047
imp 4048 6
imp 4049 2233
imp 4050 6
imp 4051 6
imp 2305 4052
imp 4053 6
imp 4054 6
imp 3983 4055
imp 4056 6
imp 4057 6
all 4058
imp 4059 6
imp 4060 6
all 4061
imp 4062 6
imp 4063 6
all 4064
imp 4065 6
imp 4066 6
all 4067
imp 4068 6
imp 4069 528
imp 4070 6
imp 4071 6
imp 193 4072
imp 4073 6
imp 4074 6
all 4075
imp 4076 6
imp 4077 6
all 4078
imp 4079 6
imp 3966 4080
all 4081
imp 4082 6
imp 3962 4083
imp 4084 6
imp 4085 6
imp 159 4086
imp 4087 6
imp 4088 6
all 4089
imp 4090 6
imp 4091 6
all 4092
imp 4093 6
= 161 3949
imp 4095 6
all 4096
imp 4097 6
+ 3954 33
= 10 4099
imp 4100 6
all 4101
imp 4102 6
imp 4103 6
imp 4098 4104
imp 4105 6
imp 1482 4052
imp 4107 6
imp 4108 6
imp 3983 4109
imp 4110 6
imp 4111 6
all 4112
imp 4113 6
imp 4114 6
all 4115
imp 4116 6
imp 4117 6
all 4118
imp 4119 6
imp 4120 6
all 4121
imp 4122 6
imp 4123 528
imp 4124 6
imp 4125 6
imp 193 4126
imp 4127 6
imp 4128 6
all 4129
imp 4130 6
imp 4131 6
all 4132
imp 4133 6
imp 3966 4134
all 4135
imp 4136 6
imp 4106 4137
imp 4138 6
imp 4139 6
imp 159 4140
imp 4141 6
imp 4142 6
all 4143
imp 4144 6
imp 4145 6
all 4146
imp 4147 6
= 12 3967
imp 4149 6
all 4150
imp 4151 6
imp 4152 1639
all 4153
all 4154
* 329 30
s 4156
= 3 4157
imp 4158 6
all 4159
imp 4160 6
* 2 4157
+ 4162 0
= 10 4163
imp 4164 6
all 4165
imp 4166 6
imp 4167 6
imp 4161 4168
imp 4169 6
imp 4170 6
imp 4155 4171
imp 4172 6
imp 4173 6
imp 70 4174
imp 4175 6
imp 4176 6
all 4177
imp 4178 6
imp 4179 6
all 4180
imp 4181 6
imp 4182 528
imp 4183 6
imp 4184 6
imp 193 4185
imp 4186 6
imp 4187 6
all 4188
imp 4189 6
imp 4190 6
all 4191
imp 4192 6
imp 2351 4193
all 4194
imp 4195 6
imp 427 4196
imp 4197 6
imp 4198 6
imp 159 4199
imp 4200 6
imp 4201 6
all 4202
imp 4203 6
imp 4204 6
all 4205
imp 4206 6
* 2731 117
* 4208 2
+ 30 4209
= 10 4210
imp 4211 6
imp 4207 4212
imp 4213 6
imp 4214 6
imp 4148 4215
imp 4216 6
imp 4217 6
imp 4094 4218
imp 4219 6
imp 4220 6
all 4221
imp 4222 6
imp 4223 6
all 4224
imp 4225 6
imp 4226 6
all 4227
imp 4228 6
all 4229
imp 4230 6
imp 3947 4231
imp 4232 6
imp 4233 6
all 4234
imp 4235 6
imp 4236 6
all 4237
imp 4238 6
imp 4239 6
all 4240
imp 4241 6
imp 4242 6
all 4243
imp 4244 6
imp 4245 6
all 4246
imp 4247 6
= 3 2151
imp 4249 6
all 4250
imp 4251 6
imp 4252 641
all 4253
all 4254
all 4255
= 673 3529
imp 4257 6
all 4258
imp 4259 6
+ 3534 20
= 10 4261
imp 4262 6
all 4263
imp 4264 6
imp 4265 6
imp 4260 4266
imp 4267 6
imp 4268 6
imp 3526 4269
imp 4270 6
imp 4271 6
imp 70 4272
imp 4273 6
imp 4274 6
all 4275
imp 4276 6
imp 4277 6
all 4278
imp 4279 6
imp 4280 890
imp 4281 6
imp 4282 6
all 4283
imp 4284 6
imp 4285 6
all 4286
imp 4287 6
imp 4288 6
all 4289
imp 4290 6
imp 4291 6
all 4292
imp 4293 6
imp 4294 6
all 4295
imp 4296 6
imp 664 4297
imp 3373 4298
all 4299
all 4300
imp 4280 953
imp 4302 6
imp 4303 6
all 4304
imp 4305 6
imp 4306 6
all 4307
imp 4308 6
imp 4309 6
all 4310
imp 4311 6
imp 4312 6
all 4313
imp 4314 6
imp 4315 6
all 4316
imp 4317 6
imp 926 4318
imp 3373 4319
all 4320
all 4321
= 12 3968
imp 4323 6
all 4324
imp 4325 6
imp 4326 111
all 4327
all 4328
* 3018 30
s 4330
= 983 4331
imp 4332 6
all 4333
imp 4334 6
* 2 4331
+ 4336 377
= 10 4337
imp 4338 6
all 4339
imp 4340 6
imp 4341 6
imp 4335 4342
imp 4343 6
imp 4344 6
imp 4329 4345
imp 4346 6
imp 4347 6
imp 70 4348
imp 4349 6
imp 4350 6
all 4351
imp 4352 6
imp 4353 6
all 4354
imp 4355 6
= 1012 2151
imp 4357 6
all 4358
imp 4359 6
imp 4360 1248
all 4361
all 4362
all 4363
imp 4364 6
imp 4356 4365
imp 4366 6
imp 4367 6
imp 4322 4368
imp 4369 6
imp 4370 6
imp 4301 4371
imp 4372 6
imp 4373 6
imp 4256 4374
imp 4375 6
imp 4376 6
all 4377
imp 4378 6
imp 4379 6
all 4380
imp 4381 6
imp 4382 6
all 4383
imp 4384 6
imp 4385 6
all 4386
imp 4387 6
imp 2597 1336
all 4389
all 4390
imp 2597 1375
all 4392
all 4393
imp 2702 1394
all 4395
all 4396
all 4397
imp 4398 6
imp 4394 4399
imp 4400 6
imp 4401 6
imp 4391 4402
imp 4403 6
imp 4404 6
imp 4388 4405
imp 4406 6
imp 4407 6
all 4408
imp 4409 6
imp 4410 6
all 4411
imp 4412 6
imp 4413 6
all 4414
imp 4415 6
imp 4416 6
all 4417
imp 4418 6
= 116 2673
imp 4420 6
all 4421
imp 4422 6
+ 2678 40
= 10 4424
imp 4425 6
all 4426
imp 4427 6
imp 4428 6
imp 4423 4429
imp 4430 6
= 32 312
imp 4432 6
all 4433
imp 4434 6
= 765 341
imp 4436 6
all 4437
imp 4438 6
= 1456 3968
imp 4439 4440
+ 341 2
= 4442 20
imp 4443 6
all 4444
imp 4445 6
imp 4446 737
imp 4447 6
imp 4441 4448
imp 4449 6
+ 342 2
= 4451 20
imp 4452 6
all 4453
imp 4454 6
imp 4455 289
= 770 2802
v n31
s 4458
= 12 4459
imp 4460 6
all 4461
imp 4462 6
imp 4463 111
all 4464
all 4465
s 3519
* 4467 30
s 4468
= 116 4469
imp 4470 6
all 4471
imp 4472 6
* 2 4469
+ 4474 40
= 10 4475
imp 4476 6
all 4477
imp 4478 6
imp 4479 6
imp 4473 4480
imp 4481 6
imp 4482 6
imp 4466 4483
imp 4484 6
imp 4485 6
imp 70 4486
imp 4487 6
imp 4488 6
all 4489
imp 4490 6
imp 4491 6
all 4492
imp 4493 6
imp 4494 838
imp 4495 6
imp 4496 6
imp 4457 4497
imp 4498 6
imp 4499 6
all 4500
imp 4501 6
imp 4502 6
all 4503
imp 4504 6
imp 4505 6
all 4506
imp 4507 6
imp 4508 6
all 4509
imp 4510 6
imp 4439 4511
imp 4512 6
imp 4456 4513
imp 4514 6
imp 4515 2233
imp 4516 6
imp 4517 6
imp 2305 4518
imp 4519 6
imp 4520 6
imp 4450 4521
imp 4522 6
imp 4523 6
all 4524
imp 4525 6
imp 4526 6
all 4527
imp 4528 6
imp 4529 6
all 4530
imp 4531 6
imp 4532 6
all 4533
imp 4534 6
imp 4535 528
imp 4536 6
imp 4537 6
imp 193 4538
imp 4539 6
imp 4540 6
all 4541
imp 4542 6
imp 4543 6
all 4544
imp 4545 6
imp 4435 4546
all 4547
imp 4548 6
imp 4431 4549
imp 4550 6
imp 4551 6
imp 159 4552
imp 4553 6
imp 4554 6
all 4555
imp 4556 6
imp 4557 6
all 4558
imp 4559 6
= 161 2673
imp 4561 6
all 4562
imp 4563 6
+ 2678 33
= 10 4565
imp 4566 6
all 4567
imp 4568 6
imp 4569 6
imp 4564 4570
imp 4571 6
imp 1482 4518
imp 4573 6
imp 4574 6
imp 4450 4575
imp 4576 6
imp 4577 6
all 4578
imp 4579 6
imp 4580 6
all 4581
imp 4582 6
imp 4583 6
all 4584
imp 4585 6
imp 4586 6
all 4587
imp 4588 6
imp 4589 528
imp 4590 6
imp 4591 6
imp 193 4592
imp 4593 6
imp 4594 6
all 4595
imp 4596 6
imp 4597 6
all 4598
imp 4599 6
imp 4435 4600
all 4601
imp 4602 6
imp 4572 4603
imp 4604 6
imp 4605 6
imp 159 4606
imp 4607 6
imp 4608 6
all 4609
imp 4610 6
imp 4611 6
all 4612
imp 4613 6
= 12 340
imp 4615 6
all 4616
imp 4617 6
imp 4618 1639
all 4619
all 4620
* 2151 30
s 4622
= 3 4623
imp 4624 6
all 4625
imp 4626 6
* 2 4623
+ 4628 0
= 10 4629
imp 4630 6
all 4631
imp 4632 6
imp 4633 6
imp 4627 4634
imp 4635 6
imp 4636 6
imp 4621 4637
imp 4638 6
imp 4639 6
imp 70 4640
imp 4641 6
imp 4642 6
all 4643
imp 4644 6
imp 4645 6
all 4646
imp 4647 6
imp 4648 528
imp 4649 6
imp 4650 6
imp 193 4651
imp 4652 6
imp 4653 6
all 4654
imp 4655 6
imp 4656 6
all 4657
imp 4658 6
imp 2351 4659
all 4660
imp 4661 6
imp 427 4662
imp 4663 6
imp 4664 6
imp 159 4665
imp 4666 6
imp 4667 6
all 4668
imp 4669 6
imp 4670 6
all 4671
imp 4672 6
* 250 117
* 4674 2
+ 30 4675
= 10 4676
imp 4677 6
imp 4673 4678
imp 4679 6
imp 4680 6
imp 4614 4681
imp 4682 6
imp 4683 6
imp 4560 4684
imp 4685 6
imp 4686 6
all 4687
imp 4688 6
imp 4689 6
all 4690
imp 4691 6
imp 4692 6
all 4693
imp 4694 6
all 4695
imp 4696 6
imp 4419 4697
imp 4698 6
imp 4699 6
all 4700
imp 4701 6
imp 4702 6
all 4703
imp 4704 6
imp 4705 6
all 4706
imp 4707 6
imp 4708 6
all 4709
imp 4710 6
imp 4711 6
all 4712
imp 4713 6
= 3 3968
imp 4715 6
all 4716
imp 4717 6
imp 4718 641
all 4719
all 4720
all 4721
= 673 4003
imp 4723 6
all 4724
imp 4725 6
+ 4008 20
= 10 4727
imp 4728 6
all 4729
imp 4730 6
imp 4731 6
imp 4726 4732
imp 4733 6
imp 4734 6
imp 4000 4735
imp 4736 6
imp 4737 6
imp 70 4738
imp 4739 6
imp 4740 6
all 4741
imp 4742 6
imp 4743 6
all 4744
imp 4745 6
imp 4746 890
imp 4747 6
imp 4748 6
all 4749
imp 4750 6
imp 4751 6
all 4752
imp 4753 6
imp 4754 6
all 4755
imp 4756 6
imp 4757 6
all 4758
imp 4759 6
imp 4760 6
all 4761
imp 4762 6
imp 664 4763
imp 3845 4764
all 4765
all 4766
imp 4746 953
imp 4768 6
imp 4769 6
all 4770
imp 4771 6
imp 4772 6
all 4773
imp 4774 6
imp 4775 6
all 4776
imp 4777 6
imp 4778 6
all 4779
imp 4780 6
imp 4781 6
all 4782
imp 4783 6
imp 926 4784
imp 3845 4785
all 4786
all 4787
= 983 2154
imp 4789 6
all 4790
imp 4791 6
+ 2159 377
= 10 4793
imp 4794 6
all 4795
imp 4796 6
imp 4797 6
imp 4792 4798
imp 4799 6
imp 4800 6
imp 2150 4801
imp 4802 6
imp 4803 6
imp 70 4804
imp 4805 6
imp 4806 6
all 4807
imp 4808 6
imp 4809 6
all 4810
imp 4811 6
= 1012 3968
imp 4813 6
all 4814
imp 4815 6
imp 4816 1248
all 4817
all 4818
all 4819
imp 4820 6
imp 4812 4821
imp 4822 6
imp 4823 6
imp 4788 4824
imp 4825 6
imp 4826 6
imp 4767 4827
imp 4828 6
imp 4829 6
imp 4722 4830
imp 4831 6
imp 4832 6
all 4833
imp 4834 6
imp 4835 6
all 4836
imp 4837 6
imp 4838 6
all 4839
imp 4840 6
imp 4841 6
all 4842
imp 4843 6
imp 2800 1336
all 4845
all 4846
imp 2800 1375
all 4848
all 4849
imp 2919 1394
all 4851
all 4852
all 4853
imp 4854 6
imp 4850 4855
imp 4856 6
imp 4857 6
imp 4847 4858
imp 4859 6
imp 4860 6
imp 4844 4861
imp 4862 6
imp 4863 6
all 4864
imp 4865 6
imp 4866 6
all 4867
imp 4868 6
imp 4869 6
all 4870
imp 4871 6
imp 4872 6
all 4873
imp 4874 6
= 116 2890
imp 4876 6
all 4877
imp 4878 6
+ 2895 40
= 10 4880
imp 4881 6
all 4882
imp 4883 6
imp 4884 6
imp 4879 4885
imp 4886 6
= 32 2142
imp 4888 6
all 4889
imp 4890 6
= 765 2811
imp 4892 6
all 4893
imp 4894 6
= 1456 341
imp 4895 4896
+ 2811 2
= 4898 20
imp 4899 6
all 4900
imp 4901 6
imp 4902 737
imp 4903 6
imp 4897 4904
imp 4905 6
+ 2812 2
= 4907 20
imp 4908 6
all 4909
imp 4910 6
imp 4911 289
= 770 3292
v n32
s 4914
= 12 4915
imp 4916 6
all 4917
imp 4918 6
imp 4919 111
all 4920
all 4921
s 3993
* 4923 30
s 4924
= 116 4925
imp 4926 6
all 4927
imp 4928 6
* 2 4925
+ 4930 40
= 10 4931
imp 4932 6
all 4933
imp 4934 6
imp 4935 6
imp 4929 4936
imp 4937 6
imp 4938 6
imp 4922 4939
imp 4940 6
imp 4941 6
imp 70 4942
imp 4943 6
imp 4944 6
all 4945
imp 4946 6
imp 4947 6
all 4948
imp 4949 6
imp 4950 838
imp 4951 6
imp 4952 6
imp 4913 4953
imp 4954 6
imp 4955 6
all 4956
imp 4957 6
imp 4958 6
all 4959
imp 4960 6
imp 4961 6
all 4962
imp 4963 6
imp 4964 6
all 4965
imp 4966 6
imp 4895 4967
imp 4968 6
imp 4912 4969
imp 4970 6
imp 4971 2233
imp 4972 6
imp 4973 6
imp 2305 4974
imp 4975 6
imp 4976 6
imp 4906 4977
imp 4978 6
imp 4979 6
all 4980
imp 4981 6
imp 4982 6
all 4983
imp 4984 6
imp 4985 6
all 4986
imp 4987 6
imp 4988 6
all 4989
imp 4990 6
imp 4991 528
imp 4992 6
imp 4993 6
imp 193 4994
imp 4995 6
imp 4996 6
all 4997
imp 4998 6
imp 4999 6
all 5000
imp 5001 6
imp 4891 5002
all 5003
imp 5004 6
imp 4887 5005
imp 5006 6
imp 5007 6
imp 159 5008
imp 5009 6
imp 5010 6
all 5011
imp 5012 6
imp 5013 6
all 5014
imp 5015 6
= 161 2890
imp 5017 6
all 5018
imp 5019 6
+ 2895 33
= 10 5021
imp 5022 6
all 5023
imp 5024 6
imp 5025 6
imp 5020 5026
imp 5027 6
imp 1482 4974
imp 5029 6
imp 5030 6
imp 4906 5031
imp 5032 6
imp 5033 6
all 5034
imp 5035 6
imp 5036 6
all 5037
imp 5038 6
imp 5039 6
all 5040
imp 5041 6
imp 5042 6
all 5043
imp 5044 6
imp 5045 528
imp 5046 6
imp 5047 6
imp 193 5048
imp 5049 6
imp 5050 6
all 5051
imp 5052 6
imp 5053 6
all 5054
imp 5055 6
imp 4891 5056
all 5057
imp 5058 6
imp 5028 5059
imp 5060 6
imp 5061 6
imp 159 5062
imp 5063 6
imp 5064 6
all 5065
imp 5066 6
imp 5067 6
all 5068
imp 5069 6
= 12 2810
imp 5071 6
all 5072
imp 5073 6
imp 5074 1639
all 5075
all 5076
* 3968 30
s 5078
= 3 5079
imp 5080 6
all 5081
imp 5082 6
* 2 5079
+ 5084 0
= 10 5085
imp 5086 6
all 5087
imp 5088 6
imp 5089 6
imp 5083 5090
imp 5091 6
imp 5092 6
imp 5077 5093
imp 5094 6
imp 5095 6
imp 70 5096
imp 5097 6
imp 5098 6
all 5099
imp 5100 6
imp 5101 6
all 5102
imp 5103 6
imp 5104 528
imp 5105 6
imp 5106 6
imp 193 5107
imp 5108 6
imp 5109 6
all 5110
imp 5111 6
imp 5112 6
all 5113
imp 5114 6
imp 2351 5115
all 5116
imp 5117 6
imp 427 5118
imp 5119 6
imp 5120 6
imp 159 5121
imp 5122 6
imp 5123 6
all 5124
imp 5125 6
imp 5126 6
all 5127
imp 5128 6
* 2124 117
* 5130 2
+ 30 5131
= 10 5132
imp 5133 6
imp 5129 5134
imp 5135 6
imp 5136 6
imp 5070 5137
imp 5138 6
imp 5139 6
imp 5016 5140
imp 5141 6
imp 5142 6
all 5143
imp 5144 6
imp 5145 6
all 5146
imp 5147 6
imp 5148 6
all 5149
imp 5150 6
all 5151
imp 5152 6
imp 4875 5153
imp 5154 6
imp 5155 6
all 5156
imp 5157 6
imp 5158 6
all 5159
imp 5160 6
imp 5161 6
all 5162
imp 5163 6
imp 5164 6
all 5165
imp 5166 6
imp 5167 6
all 5168
imp 5169 6
+ 221 2
= 5171 4331
imp 5172 6
all 5173
imp 5174 6
+ 4336 220
= 10 5176
imp 5177 6
all 5178
imp 5179 6
imp 5180 6
imp 5175 5181
imp 5182 6
imp 5183 6
imp 4329 5184
imp 5185 6
imp 5186 6
imp 70 5187
imp 5188 6
imp 5189 6
all 5190
imp 5191 6
imp 5192 6
all 5193
imp 5194 6
* 10 220
+ 2 5196
= 30 5197
imp 1243 5198
imp 1183 5199
imp 4360 5200
all 5201
all 5202
all 5203
imp 5204 6
imp 5195 5205
imp 5206 6
imp 5207 6
imp 4322 5208
imp 5209 6
imp 5210 6
imp 4301 5211
imp 5212 6
imp 5213 6
imp 4256 5214
imp 5215 6
imp 5216 6
all 5217
imp 5218 6
imp 5219 6
all 5220
imp 5221 6
imp 5222 6
all 5223
imp 5224 6
imp 5225 6
all 5226
imp 5227 6
+ 2 377
= 30 5229
imp 1383 5230
imp 5231 1390
imp 5232 6
imp 1243 5233
imp 1183 5234
imp 2702 5235
all 5236
all 5237
all 5238
imp 5239 6
imp 4394 5240
imp 5241 6
imp 5242 6
imp 4391 5243
imp 5244 6
imp 5245 6
imp 5228 5246
imp 5247 6
imp 5248 6
all 5249
imp 5250 6
imp 5251 6
all 5252
imp 5253 6
imp 5254 6
all 5255
imp 5256 6
imp 5257 6
all 5258
imp 5259 6
* 250 326
* 5261 2
+ 30 5262
= 10 5263
imp 5264 6
imp 4673 5265
imp 5266 6
imp 5267 6
imp 4614 5268
imp 5269 6
imp 5270 6
imp 4560 5271
imp 5272 6
imp 5273 6
all 5274
imp 5275 6
imp 5276 6
all 5277
imp 5278 6
imp 5279 6
all 5280
imp 5281 6
all 5282
imp 5283 6
imp 5260 5284
imp 5285 6
imp 5286 6
all 5287
imp 5288 6
imp 5289 6
all 5290
imp 5291 6
imp 5292 6
all 5293
imp 5294 6
imp 5295 6
all 5296
imp 5297 6
spec 5168 33 2786
+ 2142 2
= 5300 3851
imp 5301 6
all 5302
imp 5303 6
+ 3856 975
= 10 5305
imp 5306 6
all 5307
imp 5308 6
imp 5309 6
imp 5304 5310
imp 5311 6
imp 5312 6
imp 3848 5313
imp 5314 6
imp 5315 6
imp 70 5316
imp 5317 6
imp 5318 6
all 5319
imp 5320 6
imp 5321 6
all 5322
imp 5323 6
* 10 975
+ 2 5325
= 30 5326
imp 1243 5327
imp 1183 5328
imp 3880 5329
all 5330
all 5331
all 5332
imp 5333 6
imp 5324 5334
imp 5335 6
imp 5336 6
imp 3841 5337
imp 5338 6
imp 5339 6
imp 3820 5340
imp 5341 6
imp 5342 6
imp 3775 5343
imp 5344 6
imp 5345 6
all 5346
imp 5347 6
imp 5348 6
all 5349
imp 5350 6
imp 5351 6
all 5352
imp 5353 6
imp 5354 6
all 5355
imp 5356 6
= 249 657
imp 5358 6
all 5359
imp 5360 6
imp 5361 6
imp 655 5362
imp 5363 6
imp 5364 1335
imp 3912 5365
all 5366
all 5367
= 210 1043
imp 5369 6
all 5370
imp 5371 6
imp 5372 6
imp 1041 5373
imp 5374 6
imp 5375 1150
imp 5376 6
imp 5377 6
all 5378
imp 5379 6
imp 5380 6
all 5381
imp 5382 6
imp 5383 528
imp 5384 6
imp 5385 6
imp 193 5386
imp 5387 6
imp 5388 6
all 5389
imp 5390 6
imp 5391 6
all 5392
imp 5393 6
imp 1035 5394
all 5395
imp 5396 6
imp 1031 5397
imp 5398 6
imp 5399 6
imp 159 5400
imp 5401 6
imp 5402 6
all 5403
imp 5404 6
imp 5405 6
all 5406
imp 5407 6
+ 2 566
= 30 5409
imp 1383 5410
imp 5411 1390
imp 5412 6
imp 1243 5413
imp 5408 5414
imp 3922 5415
all 5416
all 5417
all 5418
imp 5419 6
imp 3918 5420
imp 5421 6
imp 5422 6
imp 5368 5423
imp 5424 6
imp 5425 6
imp 5357 5426
imp 5427 6
imp 5428 6
all 5429
imp 5430 6
imp 5431 6
all 5432
imp 5433 6
imp 5434 6
all 5435
imp 5436 6
imp 5437 6
all 5438
imp 5439 6
= 328 2298
imp 5441 6
all 5442
imp 5443 6
imp 5444 6
imp 2296 5445
imp 5446 6
imp 5447 4052
imp 5448 6
imp 5449 6
imp 3983 5450
imp 5451 6
imp 5452 6
all 5453
imp 5454 6
imp 5455 6
all 5456
imp 5457 6
imp 5458 6
all 5459
imp 5460 6
imp 5461 6
all 5462
imp 5463 6
imp 5464 528
imp 5465 6
imp 5466 6
imp 193 5467
imp 5468 6
imp 5469 6
all 5470
imp 5471 6
imp 5472 6
all 5473
imp 5474 6
imp 3966 5475
all 5476
imp 5477 6
imp 3962 5478
imp 5479 6
imp 5480 6
imp 159 5481
imp 5482 6
imp 5483 6
all 5484
imp 5485 6
imp 5486 6
all 5487
imp 5488 6
* 2731 258
* 5490 2
+ 30 5491
= 10 5492
imp 5493 6
imp 4207 5494
imp 5495 6
imp 5496 6
imp 4148 5497
imp 5498 6
imp 5499 6
imp 5489 5500
imp 5501 6
imp 5502 6
all 5503
imp 5504 6
imp 5505 6
all 5506
imp 5507 6
imp 5508 6
all 5509
imp 5510 6
all 5511
imp 5512 6
imp 5440 5513
imp 5514 6
imp 5515 6
all 5516
imp 5517 6
imp 5518 6
all 5519
imp 5520 6
imp 5521 6
all 5522
imp 5523 6
spec 5296 0 2786
= 1727 3379
imp 5526 6
all 5527
imp 5528 6
+ 3384 4
= 10 5530
imp 5531 6
all 5532
imp 5533 6
imp 5534 6
imp 5529 5535
imp 5536 6
imp 5537 6
imp 3376 5538
imp 5539 6
imp 5540 6
imp 70 5541
imp 5542 6
imp 5543 6
all 5544
imp 5545 6
imp 5546 6
all 5547
imp 5548 6
* 10 4
+ 2 5550
= 30 5551
imp 1243 5552
imp 1183 5553
imp 3408 5554
all 5555
all 5556
all 5557
imp 5558 6
imp 5549 5559
imp 5560 6
imp 5561 6
imp 3369 5562
imp 5563 6
imp 5564 6
imp 3348 5565
imp 5566 6
imp 5567 6
imp 3290 5568
imp 5569 6
imp 5570 6
all 5571
imp 5572 6
imp 5573 6
all 5574
imp 5575 6
imp 5576 6
all 5577
imp 5578 6
imp 5579 6
all 5580
imp 5581 6
* 11 258
s 5583
= 32 5584
imp 5585 6
all 5586
imp 5587 6
* 2 5584
+ 5589 30
= 326 5590
imp 5591 6
all 5592
imp 5593 6
imp 5594 6
imp 5588 5595
imp 5596 6
imp 5597 1335
imp 3440 5598
all 5599
all 5600
* 115 220
s 5602
= 12 5603
imp 5604 6
all 5605
imp 5606 6
* 2 5603
+ 5608 10
= 328 5609
imp 5610 6
all 5611
imp 5612 6
imp 5613 6
imp 5607 5614
imp 5615 6
imp 5616 1150
imp 5617 6
imp 5618 6
all 5619
imp 5620 6
imp 5621 6
all 5622
imp 5623 6
imp 5624 528
imp 5625 6
imp 5626 6
imp 193 5627
imp 5628 6
imp 5629 6
all 5630
imp 5631 6
imp 5632 6
all 5633
imp 5634 6
imp 1035 5635
all 5636
imp 5637 6
imp 1031 5638
imp 5639 6
imp 5640 6
imp 159 5641
imp 5642 6
imp 5643 6
all 5644
imp 5645 6
imp 5646 6
all 5647
imp 5648 6
+ 2 249
= 30 5650
imp 1383 5651
imp 5652 1390
imp 5653 6
imp 1243 5654
imp 5649 5655
imp 3450 5656
all 5657
all 5658
all 5659
imp 5660 6
imp 3446 5661
imp 5662 6
imp 5663 6
imp 5601 5664
imp 5665 6
imp 5666 6
imp 5582 5667
imp 5668 6
imp 5669 6
all 5670
imp 5671 6
imp 5672 6
all 5673
imp 5674 6
imp 5675 6
all 5676
imp 5677 6
imp 5678 6
all 5679
imp 5680 6
imp 1882 3578
imp 5682 6
imp 5683 6
imp 3510 5684
imp 5685 6
imp 5686 6
all 5687
imp 5688 6
imp 5689 6
all 5690
imp 5691 6
imp 5692 6
all 5693
imp 5694 6
imp 5695 6
all 5696
imp 5697 6
imp 5698 528
imp 5699 6
imp 5700 6
imp 193 5701
imp 5702 6
imp 5703 6
all 5704
imp 5705 6
imp 5706 6
all 5707
imp 5708 6
imp 3495 5709
all 5710
imp 5711 6
imp 3491 5712
imp 5713 6
imp 5714 6
imp 159 5715
imp 5716 6
imp 5717 6
all 5718
imp 5719 6
imp 5720 6
all 5721
imp 5722 6
* 259 71
* 5724 2
+ 30 5725
= 10 5726
imp 5727 6
imp 3726 5728
imp 5729 6
imp 5730 6
imp 3674 5731
imp 5732 6
imp 5733 6
imp 5723 5734
imp 5735 6
imp 5736 6
all 5737
imp 5738 6
imp 5739 6
all 5740
imp 5741 6
imp 5742 6
all 5743
imp 5744 6
all 5745
imp 5746 6
imp 5681 5747
imp 5748 6
imp 5749 6
all 5750
imp 5751 6
imp 5752 6
all 5753
imp 5754 6
spec 5522 10 2786
+ 984 2
= 5757 2890
imp 5758 6
all 5759
imp 5760 6
+ 2895 194
= 10 5762
imp 5763 6
all 5764
imp 5765 6
imp 5766 6
imp 5761 5767
imp 5768 6
imp 5769 6
imp 2888 5770
imp 5771 6
imp 5772 6
imp 70 5773
imp 5774 6
imp 5775 6
all 5776
imp 5777 6
imp 5778 6
all 5779
imp 5780 6
* 10 194
+ 2 5782
= 30 5783
imp 1243 5784
imp 1183 5785
imp 2919 5786
all 5787
all 5788
all 5789
imp 5790 6
imp 5781 5791
imp 5792 6
imp 5793 6
imp 2881 5794
imp 5795 6
imp 5796 6
imp 2860 5797
imp 5798 6
imp 5799 6
imp 2796 5800
imp 5801 6
imp 5802 6
all 5803
imp 5804 6
imp 5805 6
all 5806
imp 5807 6
imp 5808 6
all 5809
imp 5810 6
imp 5811 6
all 5812
imp 5813 6
* 11 71
s 5815
= 32 5816
imp 5817 6
all 5818
imp 5819 6
* 2 5816
+ 5821 30
= 258 5822
imp 5823 6
all 5824
imp 5825 6
imp 5826 6
imp 5820 5827
imp 5828 6
imp 5829 1335
imp 254 5830
all 5831
all 5832
= 177 919
imp 5834 6
all 5835
imp 5836 6
imp 5837 6
imp 917 5838
imp 5839 6
imp 5840 1374
imp 254 5841
all 5842
all 5843
* 115 975
s 5845
= 12 5846
imp 5847 6
all 5848
imp 5849 6
* 2 5846
+ 5851 10
= 220 5852
imp 5853 6
all 5854
imp 5855 6
imp 5856 6
imp 5850 5857
imp 5858 6
imp 5859 1150
imp 5860 6
imp 5861 6
all 5862
imp 5863 6
imp 5864 6
all 5865
imp 5866 6
imp 5867 528
imp 5868 6
imp 5869 6
imp 193 5870
imp 5871 6
imp 5872 6
all 5873
imp 5874 6
imp 5875 6
all 5876
imp 5877 6
imp 1035 5878
all 5879
imp 5880 6
imp 1031 5881
imp 5882 6
imp 5883 6
imp 159 5884
imp 5885 6
imp 5886 6
all 5887
imp 5888 6
imp 5889 6
all 5890
imp 5891 6
= 4 1203
imp 5893 6
all 5894
imp 5895 6
imp 5896 6
imp 1201 5897
imp 5898 6
imp 5899 1150
imp 5900 6
imp 5901 6
all 5902
imp 5903 6
imp 5904 6
all 5905
imp 5906 6
imp 5907 528
imp 5908 6
imp 5909 6
imp 193 5910
imp 5911 6
imp 5912 6
all 5913
imp 5914 6
imp 5915 6
all 5916
imp 5917 6
imp 1035 5918
all 5919
imp 5920 6
imp 1195 5921
imp 5922 6
imp 5923 6
imp 159 5924
imp 5925 6
imp 5926 6
all 5927
imp 5928 6
imp 5929 6
all 5930
imp 5931 6
+ 2 326
= 30 5933
imp 1383 5934
imp 5935 1390
imp 5936 6
imp 5932 5937
imp 5892 5938
imp 2957 5939
all 5940
all 5941
all 5942
imp 5943 6
imp 5844 5944
imp 5945 6
imp 5946 6
imp 5833 5947
imp 5948 6
imp 5949 6
imp 5814 5950
imp 5951 6
imp 5952 6
all 5953
imp 5954 6
imp 5955 6
all 5956
imp 5957 6
imp 5958 6
all 5959
imp 5960 6
imp 5961 6
all 5962
imp 5963 6
* 672 4
s 5965
= 3 5966
imp 5967 6
all 5968
imp 5969 6
* 2 5966
+ 5971 0
= 975 5972
imp 5973 6
all 5974
imp 5975 6
imp 5976 6
imp 5970 5977
imp 5978 6
imp 5979 3086
imp 5980 6
imp 5981 6
imp 3017 5982
imp 5983 6
imp 5984 6
all 5985
imp 5986 6
imp 5987 6
all 5988
imp 5989 6
imp 5990 6
all 5991
imp 5992 6
imp 5993 6
all 5994
imp 5995 6
imp 5996 528
imp 5997 6
imp 5998 6
imp 193 5999
imp 6000 6
imp 6001 6
all 6002
imp 6003 6
imp 6004 6
all 6005
imp 6006 6
imp 3002 6007
all 6008
imp 6009 6
imp 2998 6010
imp 6011 6
imp 6012 6
imp 159 6013
imp 6014 6
imp 6015 6
all 6016
imp 6017 6
imp 6018 6
all 6019
imp 6020 6
= 194 1475
imp 6022 6
all 6023
imp 6024 6
imp 6025 6
imp 1473 6026
imp 6027 6
imp 6028 3086
imp 6029 6
imp 6030 6
imp 3017 6031
imp 6032 6
imp 6033 6
all 6034
imp 6035 6
imp 6036 6
all 6037
imp 6038 6
imp 6039 6
all 6040
imp 6041 6
imp 6042 6
all 6043
imp 6044 6
imp 6045 528
imp 6046 6
imp 6047 6
imp 193 6048
imp 6049 6
imp 6050 6
all 6051
imp 6052 6
imp 6053 6
all 6054
imp 6055 6
imp 3002 6056
all 6057
imp 6058 6
imp 3140 6059
imp 6060 6
imp 6061 6
imp 159 6062
imp 6063 6
imp 6064 6
all 6065
imp 6066 6
imp 6067 6
all 6068
imp 6069 6
* 72 177
* 6071 2
+ 30 6072
= 10 6073
imp 6074 6
imp 3241 6075
imp 6076 6
imp 6077 6
imp 6070 6078
imp 6079 6
imp 6080 6
imp 6021 6081
imp 6082 6
imp 6083 6
all 6084
imp 6085 6
imp 6086 6
all 6087
imp 6088 6
imp 6089 6
all 6090
imp 6091 6
all 6092
imp 6093 6
imp 5964 6094
imp 6095 6
imp 6096 6
all 6097
imp 6098 6
spec 5753 30 2786
s 2731
* 6101 30
s 6102
= 116 6103
imp 6104 6
all 6105
imp 6106 6
* 2 6103
+ 6108 40
= 10 6109
imp 6110 6
all 6111
imp 6112 6
imp 6113 6
imp 6107 6114
imp 6115 6
= 32 250
imp 6117 6
all 6118
imp 6119 6
= 765 221
imp 6121 6
all 6122
imp 6123 6
= 1456 2142
imp 6124 6125
= 5171 20
imp 6127 6
all 6128
imp 6129 6
imp 6130 737
imp 6131 6
imp 6126 6132
imp 6133 6
+ 3849 2
= 6135 20
imp 6136 6
all 6137
imp 6138 6
imp 6139 289
= 770 3968
= 116 3302
imp 6142 6
all 6143
imp 6144 6
+ 3307 40
= 10 6146
imp 6147 6
all 6148
imp 6149 6
imp 6150 6
imp 6145 6151
imp 6152 6
imp 6153 6
imp 3299 6154
imp 6155 6
imp 6156 6
imp 70 6157
imp 6158 6
imp 6159 6
all 6160
imp 6161 6
imp 6162 6
all 6163
imp 6164 6
imp 6165 838
imp 6166 6
imp 6167 6
imp 6141 6168
imp 6169 6
imp 6170 6
all 6171
imp 6172 6
imp 6173 6
all 6174
imp 6175 6
imp 6176 6
all 6177
imp 6178 6
imp 6179 6
all 6180
imp 6181 6
imp 6124 6182
imp 6183 6
imp 6140 6184
imp 6185 6
imp 6186 2233
imp 6187 6
imp 6188 6
imp 2305 6189
imp 6190 6
imp 6191 6
imp 6134 6192
imp 6193 6
imp 6194 6
all 6195
imp 6196 6
imp 6197 6
all 6198
imp 6199 6
imp 6200 6
all 6201
imp 6202 6
imp 6203 6
all 6204
imp 6205 6
imp 6206 528
imp 6207 6
imp 6208 6
imp 193 6209
imp 6210 6
imp 6211 6
all 6212
imp 6213 6
imp 6214 6
all 6215
imp 6216 6
imp 6120 6217
all 6218
imp 6219 6
imp 6116 6220
imp 6221 6
imp 6222 6
imp 159 6223
imp 6224 6
imp 6225 6
all 6226
imp 6227 6
imp 6228 6
all 6229
imp 6230 6
= 161 6103
imp 6232 6
all 6233
imp 6234 6
+ 6108 33
= 10 6236
imp 6237 6
all 6238
imp 6239 6
imp 6240 6
imp 6235 6241
imp 6242 6
imp 1482 6189
imp 6244 6
imp 6245 6
imp 6134 6246
imp 6247 6
imp 6248 6
all 6249
imp 6250 6
imp 6251 6
all 6252
imp 6253 6
imp 6254 6
all 6255
imp 6256 6
imp 6257 6
all 6258
imp 6259 6
imp 6260 528
imp 6261 6
imp 6262 6
imp 193 6263
imp 6264 6
imp 6265 6
all 6266
imp 6267 6
imp 6268 6
all 6269
imp 6270 6
imp 6120 6271
all 6272
imp 6273 6
imp 6243 6274
imp 6275 6
imp 6276 6
imp 159 6277
imp 6278 6
imp 6279 6
all 6280
imp 6281 6
imp 6282 6
all 6283
imp 6284 6
= 12 220
imp 6286 6
all 6287
imp 6288 6
imp 6289 1639
all 6290
all 6291
* 312 30
s 6293
= 3 6294
imp 6295 6
all 6296
imp 6297 6
* 2 6294
+ 6299 0
= 10 6300
imp 6301 6
all 6302
imp 6303 6
imp 6304 6
imp 6298 6305
imp 6306 6
imp 6307 6
imp 6292 6308
imp 6309 6
imp 6310 6
imp 70 6311
imp 6312 6
imp 6313 6
all 6314
imp 6315 6
imp 6316 6
all 6317
imp 6318 6
imp 6319 528
imp 6320 6
imp 6321 6
imp 193 6322
imp 6323 6
imp 6324 6
all 6325
imp 6326 6
imp 6327 6
all 6328
imp 6329 6
imp 2351 6330
all 6331
imp 6332 6
imp 427 6333
imp 6334 6
imp 6335 6
imp 159 6336
imp 6337 6
imp 6338 6
all 6339
imp 6340 6
imp 6341 6
all 6342
imp 6343 6
* 708 117
* 6345 2
+ 30 6346
= 10 6347
imp 6348 6
imp 6344 6349
imp 6350 6
imp 6351 6
imp 6285 6352
imp 6353 6
imp 6354 6
imp 6231 6355
imp 6356 6
imp 6357 6
all 6358
imp 6359 6
imp 6360 6
all 6361
imp 6362 6
imp 6363 6
all 6364
imp 6365 6
all 6366
imp 6367 6
imp 2770 6368
imp 6369 6
spec 6097 2 2786
mp 2770 2786 2786
= 3 1703
imp 6373 6
all 6374
imp 6375 6
+ 1708 0
= 10 6377
imp 6378 6
all 6379
imp 6380 6
imp 6381 6
imp 6376 6382
imp 6383 6
* 30 377
s 6385
+ 6386 2
= 6387 97
imp 6388 6
all 6389
imp 6390 6
+ 102 6385
= 33 6392
imp 6393 6
all 6394
imp 6395 6
imp 6396 6
imp 6391 6397
imp 6398 6
imp 91 6399
imp 409 6400
all 6401
all 6402
imp 6403 428
imp 6404 6
imp 6405 6
imp 70 6406
imp 6407 6
imp 6408 6
all 6409
imp 6410 6
imp 6411 6
all 6412
imp 6413 6
imp 6414 1566
imp 6415 6
imp 6416 6
imp 1777 6417
imp 6418 6
imp 6419 6
imp 1482 6420
imp 6421 6
imp 6422 6
imp 1735 6423
imp 6424 6
imp 6425 6
all 6426
imp 6427 6
imp 6428 6
all 6429
imp 6430 6
imp 6431 6
all 6432
imp 6433 6
imp 6434 6
all 6435
imp 6436 6
imp 6437 528
imp 6438 6
imp 6439 6
imp 193 6440
imp 6441 6
imp 6442 6
all 6443
imp 6444 6
imp 6445 6
all 6446
imp 6447 6
imp 1720 6448
all 6449
imp 6450 6
imp 6384 6451
imp 6452 6
imp 6453 6
imp 159 6454
imp 6455 6
imp 6456 6
all 6457
imp 6458 6
imp 6459 6
all 6460
imp 6461 6
imp 6462 6
all 6463
= 765 2142
imp 6465 6
all 6466
imp 6467 6
= 1456 312
imp 6468 6469
= 5300 20
imp 6471 6
all 6472
imp 6473 6
imp 6474 737
imp 6475 6
imp 6470 6476
imp 6477 6
* 672 377
s 6479
= 3 6480
imp 6481 6
all 6482
imp 6483 6
* 2 6480
+ 6485 0
= 194 6486
imp 6487 6
all 6488
imp 6489 6
imp 6490 6
imp 6484 6491
imp 6492 6
+ 3377 2
= 6494 20
imp 6495 6
all 6496
imp 6497 6
imp 6498 289
= 770 2151
= 116 2814
imp 6501 6
all 6502
imp 6503 6
+ 2819 40
= 10 6505
imp 6506 6
all 6507
imp 6508 6
imp 6509 6
imp 6504 6510
imp 6511 6
imp 6512 6
imp 2809 6513
imp 6514 6
imp 6515 6
imp 70 6516
imp 6517 6
imp 6518 6
all 6519
imp 6520 6
imp 6521 6
all 6522
imp 6523 6
imp 6524 838
imp 6525 6
imp 6526 6
imp 6500 6527
imp 6528 6
imp 6529 6
all 6530
imp 6531 6
imp 6532 6
all 6533
imp 6534 6
imp 6535 6
all 6536
imp 6537 6
imp 6538 6
all 6539
imp 6540 6
imp 6468 6541
imp 6542 6
imp 6499 6543
imp 6544 6
imp 6545 1569
imp 6546 6
imp 6547 6
imp 6493 6548
imp 6549 6
imp 6550 6
imp 6478 6551
imp 6552 6
imp 6553 6
all 6554
imp 6555 6
imp 6556 6
all 6557
imp 6558 6
imp 6559 6
all 6560
imp 6561 6
imp 6562 6
all 6563
imp 6564 6
imp 6565 528
imp 6566 6
imp 6567 6
imp 193 6568
imp 6569 6
imp 6570 6
all 6571
imp 6572 6
imp 6573 6
all 6574
imp 6575 6
imp 746 6576
all 6577
imp 6578 6
imp 1451 6579
imp 6580 6
imp 6581 6
imp 159 6582
imp 6583 6
imp 6584 6
all 6585
imp 6586 6
imp 6587 6
all 6588
imp 6589 6
imp 6590 6
all 6591
imp 6592 6
imp 6186 1569
imp 6594 6
imp 6595 6
imp 2305 6596
imp 6597 6
imp 6598 6
imp 6134 6599
imp 6600 6
imp 6601 6
all 6602
imp 6603 6
imp 6604 6
all 6605
imp 6606 6
imp 6607 6
all 6608
imp 6609 6
imp 6610 6
all 6611
imp 6612 6
imp 6613 528
imp 6614 6
imp 6615 6
imp 193 6616
imp 6617 6
imp 6618 6
all 6619
imp 6620 6
imp 6621 6
all 6622
imp 6623 6
imp 746 6624
all 6625
imp 6626 6
imp 1451 6627
imp 6628 6
imp 6629 6
imp 159 6630
imp 6631 6
imp 6632 6
all 6633
imp 6634 6
imp 6635 6
all 6636
imp 6637 6
imp 6638 6
all 6639
imp 6640 6
all 6641
imp 5979 1572
imp 6643 6
imp 6644 6
imp 1467 6645
imp 6646 6
imp 6647 6
all 6648
imp 6649 6
imp 6650 6
all 6651
imp 6652 6
imp 6653 6
all 6654
imp 6655 6
imp 6656 6
all 6657
imp 6658 6
imp 6659 528
imp 6660 6
imp 6661 6
imp 193 6662
imp 6663 6
imp 6664 6
all 6665
imp 6666 6
imp 6667 6
all 6668
imp 6669 6
imp 746 6670
all 6671
imp 6672 6
imp 1451 6673
imp 6674 6
imp 6675 6
imp 159 6676
imp 6677 6
imp 6678 6
all 6679
imp 6680 6
imp 6681 6
all 6682
imp 6683 6
imp 6684 6
all 6685
imp 6686 6
all 6687
all 6688
= 220 1475
imp 6690 6
all 6691
imp 6692 6
imp 6693 6
imp 1473 6694
imp 6695 6
imp 6696 1572
imp 6697 6
imp 6698 6
imp 1467 6699
imp 6700 6
imp 6701 6
all 6702
imp 6703 6
imp 6704 6
all 6705
imp 6706 6
imp 6707 6
all 6708
imp 6709 6
imp 6710 6
all 6711
imp 6712 6
imp 6713 528
imp 6714 6
imp 6715 6
imp 193 6716
imp 6717 6
imp 6718 6
all 6719
imp 6720 6
imp 6721 6
all 6722
imp 6723 6
imp 746 6724
all 6725
imp 6726 6
imp 1451 6727
imp 6728 6
imp 6729 6
imp 159 6730
imp 6731 6
imp 6732 6
all 6733
imp 6734 6
imp 6735 6
all 6736
imp 6737 6
imp 6738 6
all 6739
imp 6740 6
all 6741
all 6742
all 6743
mp 1622 2786 2786
spec 1621 33 6745
spec 6744 0 6746
spec 6689 218 6747
spec 6642 2 6748
spec 6593 218 6749
* 30 975
s 6751
+ 6752 2
= 6753 97
imp 6754 6
all 6755
imp 6756 6
+ 102 6751
= 33 6758
imp 6759 6
all 6760
imp 6761 6
imp 6762 6
imp 6757 6763
imp 6764 6
imp 91 6765
imp 409 6766
all 6767
all 6768
imp 6769 428
imp 6770 6
imp 6771 6
imp 70 6772
imp 6773 6
imp 6774 6
all 6775
imp 6776 6
imp 6777 6
all 6778
imp 6779 6
imp 6780 1566
imp 6781 6
imp 6782 6
imp 3083 6783
imp 6784 6
imp 6785 6
imp 5979 6786
imp 6787 6
imp 6788 6
imp 3017 6789
imp 6790 6
imp 6791 6
all 6792
imp 6793 6
imp 6794 6
all 6795
imp 6796 6
imp 6797 6
all 6798
imp 6799 6
imp 6800 6
all 6801
imp 6802 6
imp 6803 528
imp 6804 6
imp 6805 6
imp 193 6806
imp 6807 6
imp 6808 6
all 6809
imp 6810 6
imp 6811 6
all 6812
imp 6813 6
imp 3002 6814
all 6815
imp 6816 6
imp 2998 6817
imp 6818 6
imp 6819 6
imp 159 6820
imp 6821 6
imp 6822 6
all 6823
imp 6824 6
imp 6825 6
all 6826
imp 6827 6
imp 6493 6786
imp 6829 6
imp 6830 6
imp 3017 6831
imp 6832 6
imp 6833 6
all 6834
imp 6835 6
imp 6836 6
all 6837
imp 6838 6
imp 6839 6
all 6840
imp 6841 6
imp 6842 6
all 6843
imp 6844 6
imp 6845 528
imp 6846 6
imp 6847 6
imp 193 6848
imp 6849 6
imp 6850 6
all 6851
imp 6852 6
imp 6853 6
all 6854
imp 6855 6
imp 3002 6856
all 6857
imp 6858 6
imp 3140 6859
imp 6860 6
imp 6861 6
imp 159 6862
imp 6863 6
imp 6864 6
all 6865
imp 6866 6
imp 6867 6
all 6868
imp 6869 6
* 672 30
s 6871
= 3 6872
imp 6873 6
all 6874
imp 6875 6
* 2 6872
+ 6877 0
= 10 6878
imp 6879 6
all 6880
imp 6881 6
imp 6882 6
imp 6876 6883
imp 6884 6
= 32 117
imp 6886 6
all 6887
imp 6888 6
imp 6889 3227
all 6890
imp 6891 6
imp 6885 6892
imp 6893 6
imp 6894 6
imp 159 6895
imp 6896 6
imp 6897 6
all 6898
imp 6899 6
imp 6900 6
all 6901
imp 6902 6
imp 6903 6075
imp 6904 6
imp 6905 6
imp 6870 6906
imp 6907 6
imp 6908 6
imp 6828 6909
imp 6910 6
imp 6911 6
all 6912
imp 6913 6
imp 6914 6
all 6915
imp 6916 6
imp 6917 6
all 6918
imp 6919 6
= 3 262
imp 6921 6
all 6922
imp 6923 6
+ 267 0
= 10 6925
imp 6926 6
all 6927
imp 6928 6
imp 6929 6
imp 6924 6930
imp 6931 6
= 32 2731
imp 6933 6
all 6934
imp 6935 6
* 672 249
s 6937
= 3 6938
imp 6939 6
all 6940
imp 6941 6
* 2 6938
+ 6943 0
= 566 6944
imp 6945 6
all 6946
imp 6947 6
imp 6948 6
imp 6942 6949
imp 6950 6
imp 6951 6548
imp 6952 6
imp 6953 6
imp 6478 6954
imp 6955 6
imp 6956 6
all 6957
imp 6958 6
imp 6959 6
all 6960
imp 6961 6
imp 6962 6
all 6963
imp 6964 6
imp 6965 6
all 6966
imp 6967 6
imp 6968 528
imp 6969 6
imp 6970 6
imp 193 6971
imp 6972 6
imp 6973 6
all 6974
imp 6975 6
imp 6976 6
all 6977
imp 6978 6
imp 6936 6979
all 6980
imp 6981 6
imp 6932 6982
imp 6983 6
imp 6984 6
imp 159 6985
imp 6986 6
imp 6987 6
all 6988
imp 6989 6
imp 6990 6
all 6991
imp 6992 6
imp 6993 6
all 6994
imp 746 6271
all 6996
imp 6997 6
imp 1451 6998
imp 6999 6
imp 7000 6
imp 159 7001
imp 7002 6
imp 7003 6
all 7004
imp 7005 6
imp 7006 6
all 7007
imp 7008 6
imp 7009 6
all 7010
imp 7011 6
imp 3083 1569
imp 7013 6
imp 7014 6
imp 6493 7015
imp 7016 6
imp 7017 6
imp 3017 7018
imp 7019 6
imp 7020 6
all 7021
imp 7022 6
imp 7023 6
all 7024
imp 7025 6
imp 7026 6
all 7027
imp 7028 6
imp 7029 6
all 7030
imp 7031 6
imp 7032 528
imp 7033 6
imp 7034 6
imp 193 7035
imp 7036 6
imp 7037 6
all 7038
imp 7039 6
imp 7040 6
all 7041
imp 7042 6
imp 746 7043
all 7044
imp 7045 6
imp 1451 7046
imp 7047 6
imp 7048 6
imp 159 7049
imp 7050 6
imp 7051 6
all 7052
imp 7053 6
imp 7054 6
all 7055
imp 7056 6
imp 7057 6
all 7058
imp 7059 6
all 7060
imp 2305 1572
imp 7062 6
imp 7063 6
imp 1467 7064
imp 7065 6
imp 7066 6
all 7067
imp 7068 6
imp 7069 6
all 7070
imp 7071 6
imp 7072 6
all 7073
imp 7074 6
imp 7075 6
all 7076
imp 7077 6
imp 7078 528
imp 7079 6
imp 7080 6
imp 193 7081
imp 7082 6
imp 7083 6
all 7084
imp 7085 6
imp 7086 6
all 7087
imp 7088 6
imp 746 7089
all 7090
imp 7091 6
imp 1451 7092
imp 7093 6
imp 7094 6
imp 159 7095
imp 7096 6
imp 7097 6
all 7098
imp 7099 6
imp 7100 6
all 7101
imp 7102 6
imp 7103 6
all 7104
imp 7105 6
all 7106
all 7107
= 975 1475
imp 7109 6
all 7110
imp 7111 6
imp 7112 6
imp 1473 7113
imp 7114 6
imp 7115 1572
imp 7116 6
imp 7117 6
imp 1467 7118
imp 7119 6
imp 7120 6
all 7121
imp 7122 6
imp 7123 6
all 7124
imp 7125 6
imp 7126 6
all 7127
imp 7128 6
imp 7129 6
all 7130
imp 7131 6
imp 7132 528
imp 7133 6
imp 7134 6
imp 193 7135
imp 7136 6
imp 7137 6
all 7138
imp 7139 6
imp 7140 6
all 7141
imp 7142 6
imp 746 7143
all 7144
imp 7145 6
imp 1451 7146
imp 7147 6
imp 7148 6
imp 159 7149
imp 7150 6
imp 7151 6
all 7152
imp 7153 6
imp 7154 6
all 7155
imp 7156 6
imp 7157 6
all 7158
imp 7159 6
all 7160
all 7161
all 7162
spec 1621 0 6745
spec 7163 10 7164
spec 7108 672 7165
spec 7061 30 7166
spec 7012 672 7167
imp 3575 1810
imp 7169 6
imp 7170 6
imp 1882 7171
imp 7172 6
imp 7173 6
imp 3510 7174
imp 7175 6
imp 7176 6
all 7177
imp 7178 6
imp 7179 6
all 7180
imp 7181 6
imp 7182 6
all 7183
imp 7184 6
imp 7185 6
all 7186
imp 7187 6
imp 7188 528
imp 7189 6
imp 7190 6
imp 193 7191
imp 7192 6
imp 7193 6
all 7194
imp 7195 6
imp 7196 6
all 7197
imp 7198 6
imp 3495 7199
all 7200
imp 7201 6
imp 3491 7202
imp 7203 6
imp 7204 6
imp 159 7205
imp 7206 6
imp 7207 6
all 7208
imp 7209 6
imp 7210 6
all 7211
imp 7212 6
imp 2305 7171
imp 7214 6
imp 7215 6
imp 3510 7216
imp 7217 6
imp 7218 6
all 7219
imp 7220 6
imp 7221 6
all 7222
imp 7223 6
imp 7224 6
all 7225
imp 7226 6
imp 7227 6
all 7228
imp 7229 6
imp 7230 528
imp 7231 6
imp 7232 6
imp 193 7233
imp 7234 6
imp 7235 6
all 7236
imp 7237 6
imp 7238 6
all 7239
imp 7240 6
imp 3495 7241
all 7242
imp 7243 6
imp 3632 7244
imp 7245 6
imp 7246 6
imp 159 7247
imp 7248 6
imp 7249 6
all 7250
imp 7251 6
imp 7252 6
all 7253
imp 7254 6
imp 181 3712
all 7256
imp 7257 6
imp 565 7258
imp 7259 6
imp 7260 6
imp 159 7261
imp 7262 6
imp 7263 6
all 7264
imp 7265 6
imp 7266 6
all 7267
imp 7268 6
imp 7269 5728
imp 7270 6
imp 7271 6
imp 7255 7272
imp 7273 6
imp 7274 6
imp 7213 7275
imp 7276 6
imp 7277 6
all 7278
imp 7279 6
imp 7280 6
all 7281
imp 7282 6
imp 7283 6
all 7284
imp 7285 6
imp 6344 6
all 7287
imp 746 3227
all 7289
imp 7290 6
imp 1451 7291
imp 7292 6
imp 7293 6
imp 159 7294
imp 7295 6
imp 7296 6
all 7297
imp 7298 6
imp 7299 6
all 7300
imp 7301 6
imp 7302 6
all 7303
imp 7304 6
mp 1699 2786 2786
spec 1698 117 7306
spec 7305 10 7307
* 672 220
s 7309
= 3 7310
imp 7311 6
all 7312
imp 7313 6
* 2 7310
+ 7315 0
= 328 7316
imp 7317 6
all 7318
imp 7319 6
imp 7320 6
imp 7314 7321
imp 7322 6
* 30 328
s 7324
+ 7325 2
= 7326 97
imp 7327 6
all 7328
imp 7329 6
+ 102 7324
= 33 7331
imp 7332 6
all 7333
imp 7334 6
imp 7335 6
imp 7330 7336
imp 7337 6
imp 91 7338
imp 409 7339
all 7340
all 7341
imp 7342 428
imp 7343 6
imp 7344 6
imp 70 7345
imp 7346 6
imp 7347 6
all 7348
imp 7349 6
imp 7350 6
all 7351
imp 7352 6
imp 7353 1566
imp 7354 6
imp 7355 6
imp 4049 7356
imp 7357 6
imp 7358 6
imp 7323 7359
imp 7360 6
imp 7361 6
imp 3983 7362
imp 7363 6
imp 7364 6
all 7365
imp 7366 6
imp 7367 6
all 7368
imp 7369 6
imp 7370 6
all 7371
imp 7372 6
imp 7373 6
all 7374
imp 7375 6
imp 7376 528
imp 7377 6
imp 7378 6
imp 193 7379
imp 7380 6
imp 7381 6
all 7382
imp 7383 6
imp 7384 6
all 7385
imp 7386 6
imp 3966 7387
all 7388
imp 7389 6
imp 3962 7390
imp 7391 6
imp 7392 6
imp 159 7393
imp 7394 6
imp 7395 6
all 7396
imp 7397 6
imp 7398 6
all 7399
imp 7400 6
imp 5979 7359
imp 7402 6
imp 7403 6
imp 3983 7404
imp 7405 6
imp 7406 6
all 7407
imp 7408 6
imp 7409 6
all 7410
imp 7411 6
imp 7412 6
all 7413
imp 7414 6
imp 7415 6
all 7416
imp 7417 6
imp 7418 528
imp 7419 6
imp 7420 6
imp 193 7421
imp 7422 6
imp 7423 6
all 7424
imp 7425 6
imp 7426 6
all 7427
imp 7428 6
imp 3966 7429
all 7430
imp 7431 6
imp 4106 7432
imp 7433 6
imp 7434 6
imp 159 7435
imp 7436 6
imp 7437 6
all 7438
imp 7439 6
imp 7440 6
all 7441
imp 7442 6
* 708 30
s 7444
= 3 7445
imp 7446 6
all 7447
imp 7448 6
* 2 7445
+ 7450 0
= 10 7451
imp 7452 6
all 7453
imp 7454 6
imp 7455 6
imp 7449 7456
imp 7457 6
= 32 71
imp 7459 6
all 7460
imp 7461 6
imp 7462 4193
all 7463
imp 7464 6
imp 7458 7465
imp 7466 6
imp 7467 6
imp 159 7468
imp 7469 6
imp 7470 6
all 7471
imp 7472 6
imp 7473 6
all 7474
imp 7475 6
imp 7476 5494
imp 7477 6
imp 7478 6
imp 7443 7479
imp 7480 6
imp 7481 6
imp 7401 7482
imp 7483 6
imp 7484 6
all 7485
imp 7486 6
imp 7487 6
all 7488
imp 7489 6
imp 7490 6
all 7491
imp 7492 6
= 673 3478
imp 7494 6
all 7495
imp 7496 6
+ 3483 20
= 10 7498
imp 7499 6
all 7500
imp 7501 6
imp 7502 6
imp 7497 7503
imp 7504 6
imp 7505 7202
imp 7506 6
imp 7507 6
imp 159 7508
imp 7509 6
imp 7510 6
all 7511
imp 7512 6
imp 7513 6
all 7514
imp 7515 6
= 33 5726
imp 7517 6
imp 7269 7518
imp 7519 6
imp 7520 6
imp 7255 7521
imp 7522 6
imp 7523 6
imp 7516 7524
imp 7525 6
imp 7526 6
all 7527
imp 7528 6
imp 7529 6
all 7530
imp 7531 6
spec 7491 10 2786
= 219 2985
imp 7534 6
all 7535
imp 7536 6
+ 2990 13
= 10 7538
imp 7539 6
all 7540
imp 7541 6
imp 7542 6
imp 7537 7543
imp 7544 6
imp 7545 6817
imp 7546 6
imp 7547 6
imp 159 7548
imp 7549 6
imp 7550 6
all 7551
imp 7552 6
imp 7553 6
all 7554
imp 7555 6
imp 2998 6859
imp 7557 6
imp 7558 6
imp 159 7559
imp 7560 6
imp 7561 6
all 7562
imp 7563 6
imp 7564 6
all 7565
imp 7566 6
+ 10 6072
= 0 7568
imp 7569 6
imp 6903 7570
imp 7571 6
imp 7572 6
imp 7567 7573
imp 7574 6
imp 7575 6
imp 7556 7576
imp 7577 6
imp 7578 6
all 7579
imp 7580 6
spec 7530 30 2786
spec 7579 2 2786
mp 6231 2786 2786
mp 6285 2786 2786
mp 6344 2786 2786
imp 6903 7569
imp 7567 7587
imp 7556 7588
imp 7269 7517
imp 7255 7590
imp 7516 7591
all 7592
imp 7476 5493
imp 7443 7594
imp 7401 7595
all 7596
all 7597
imp 1750 4518
imp 7599 6
imp 7600 6
imp 4450 7601
imp 7602 6
imp 7603 6
all 7604
imp 7605 6
imp 7606 6
all 7607
imp 7608 6
imp 7609 6
all 7610
imp 7611 6
imp 7612 6
all 7613
imp 7614 6
imp 7615 528
imp 7616 6
imp 7617 6
imp 193 7618
imp 7619 6
imp 7620 6
all 7621
imp 7622 6
imp 7623 6
all 7624
imp 7625 6
imp 4435 7626
all 7627
imp 7628 6
imp 4431 7629
imp 7630 6
imp 7631 6
imp 159 7632
imp 7633 6
imp 7634 6
all 7635
imp 7636 6
imp 7637 6
all 7638
imp 7639 6
imp 1882 4518
imp 7641 6
imp 7642 6
imp 4450 7643
imp 7644 6
imp 7645 6
all 7646
imp 7647 6
imp 7648 6
all 7649
imp 7650 6
imp 7651 6
all 7652
imp 7653 6
imp 7654 6
all 7655
imp 7656 6
imp 7657 528
imp 7658 6
imp 7659 6
imp 193 7660
imp 7661 6
imp 7662 6
all 7663
imp 7664 6
imp 7665 6
all 7666
imp 7667 6
imp 4435 7668
all 7669
imp 7670 6
imp 4572 7671
imp 7672 6
imp 7673 6
imp 159 7674
imp 7675 6
imp 7676 6
all 7677
imp 7678 6
imp 7679 6
all 7680
imp 7681 6
imp 4673 5264
imp 7682 7683
imp 7640 7684
all 7685
all 7686
all 7687
= 673 3379
imp 7689 6
all 7690
imp 7691 6
+ 3384 20
= 10 7693
imp 7694 6
all 7695
imp 7696 6
imp 7697 6
imp 7692 7698
imp 7699 6
= 32 221
imp 7701 6
all 7702
imp 7703 6
= 765 332
imp 7705 6
all 7706
imp 7707 6
= 1456 2811
imp 7708 7709
+ 332 2
= 7711 20
imp 7712 6
all 7713
imp 7714 6
imp 7715 737
imp 7716 6
imp 7710 7717
imp 7718 6
* 672 3967
s 7720
= 3 7721
imp 7722 6
all 7723
imp 7724 6
* 2 7721
+ 7726 0
= 340 7727
imp 7728 6
all 7729
imp 7730 6
imp 7731 6
imp 7725 7732
imp 7733 6
+ 3300 2
= 7735 20
imp 7736 6
all 7737
imp 7738 6
imp 7739 289
= 770 3027
v n33
s 7742
= 12 7743
imp 7744 6
all 7745
imp 7746 6
imp 7747 111
all 7748
all 7749
s 4459
* 7751 30
s 7752
= 116 7753
imp 7754 6
all 7755
imp 7756 6
* 2 7753
+ 7758 40
= 10 7759
imp 7760 6
all 7761
imp 7762 6
imp 7763 6
imp 7757 7764
imp 7765 6
imp 7766 6
imp 7750 7767
imp 7768 6
imp 7769 6
imp 70 7770
imp 7771 6
imp 7772 6
all 7773
imp 7774 6
imp 7775 6
all 7776
imp 7777 6
imp 7778 838
imp 7779 6
imp 7780 6
imp 7741 7781
imp 7782 6
imp 7783 6
all 7784
imp 7785 6
imp 7786 6
all 7787
imp 7788 6
imp 7789 6
all 7790
imp 7791 6
imp 7792 6
all 7793
imp 7794 6
imp 7708 7795
imp 7796 6
imp 7740 7797
imp 7798 6
imp 7799 1810
imp 7800 6
imp 7801 6
imp 7734 7802
imp 7803 6
imp 7804 6
imp 7719 7805
imp 7806 6
imp 7807 6
all 7808
imp 7809 6
imp 7810 6
all 7811
imp 7812 6
imp 7813 6
all 7814
imp 7815 6
imp 7816 6
all 7817
imp 7818 6
imp 7819 528
imp 7820 6
imp 7821 6
imp 193 7822
imp 7823 6
imp 7824 6
all 7825
imp 7826 6
imp 7827 6
all 7828
imp 7829 6
imp 7704 7830
all 7831
imp 7832 6
imp 7700 7833
imp 7834 6
imp 7835 6
imp 159 7836
imp 7837 6
imp 7838 6
all 7839
imp 7840 6
imp 7841 6
all 7842
imp 7843 6
= 219 3379
imp 7845 6
all 7846
imp 7847 6
+ 3384 13
= 10 7849
imp 7850 6
all 7851
imp 7852 6
imp 7853 6
imp 7848 7854
imp 7855 6
imp 1750 7802
imp 7857 6
imp 7858 6
imp 7719 7859
imp 7860 6
imp 7861 6
all 7862
imp 7863 6
imp 7864 6
all 7865
imp 7866 6
imp 7867 6
all 7868
imp 7869 6
imp 7870 6
all 7871
imp 7872 6
imp 7873 528
imp 7874 6
imp 7875 6
imp 193 7876
imp 7877 6
imp 7878 6
all 7879
imp 7880 6
imp 7881 6
all 7882
imp 7883 6
imp 7704 7884
all 7885
imp 7886 6
imp 7856 7887
imp 7888 6
imp 7889 6
imp 159 7890
imp 7891 6
imp 7892 6
all 7893
imp 7894 6
imp 7895 6
all 7896
imp 7897 6
= 116 3379
imp 7899 6
all 7900
imp 7901 6
+ 3384 40
= 10 7903
imp 7904 6
all 7905
imp 7906 6
imp 7907 6
imp 7902 7908
imp 7909 6
imp 7799 1969
imp 7911 6
imp 7912 6
imp 7734 7913
imp 7914 6
imp 7915 6
imp 7719 7916
imp 7917 6
imp 7918 6
all 7919
imp 7920 6
imp 7921 6
all 7922
imp 7923 6
imp 7924 6
all 7925
imp 7926 6
imp 7927 6
all 7928
imp 7929 6
imp 7930 528
imp 7931 6
imp 7932 6
imp 193 7933
imp 7934 6
imp 7935 6
all 7936
imp 7937 6
imp 7938 6
all 7939
imp 7940 6
imp 7704 7941
all 7942
imp 7943 6
imp 7910 7944
imp 7945 6
imp 7946 6
imp 159 7947
imp 7948 6
imp 7949 6
all 7950
imp 7951 6
imp 7952 6
all 7953
imp 7954 6
= 161 3379
imp 7956 6
all 7957
imp 7958 6
+ 3384 33
= 10 7960
imp 7961 6
all 7962
imp 7963 6
imp 7964 6
imp 7959 7965
imp 7966 6
imp 1750 7913
imp 7968 6
imp 7969 6
imp 7719 7970
imp 7971 6
imp 7972 6
all 7973
imp 7974 6
imp 7975 6
all 7976
imp 7977 6
imp 7978 6
all 7979
imp 7980 6
imp 7981 6
all 7982
imp 7983 6
imp 7984 528
imp 7985 6
imp 7986 6
imp 193 7987
imp 7988 6
imp 7989 6
all 7990
imp 7991 6
imp 7992 6
all 7993
imp 7994 6
imp 7704 7995
all 7996
imp 7997 6
imp 7967 7998
imp 7999 6
imp 8000 6
imp 159 8001
imp 8002 6
imp 8003 6
all 8004
imp 8005 6
imp 8006 6
all 8007
imp 8008 6
imp 3186 2084
all 8010
all 8011
imp 8012 3205
imp 8013 6
imp 8014 6
imp 70 8015
imp 8016 6
imp 8017 6
all 8018
imp 8019 6
imp 8020 6
all 8021
imp 8022 6
* 378 566
* 8024 2
+ 2100 8025
= 2099 8026
imp 8023 8027
imp 8009 8028
imp 7955 8029
imp 7898 8030
imp 7844 8031
all 8032
all 8033
all 8034
all 8035
all 8036
all 8037
= 673 3851
imp 8039 6
all 8040
imp 8041 6
+ 3856 20
= 10 8043
imp 8044 6
all 8045
imp 8046 6
imp 8047 6
imp 8042 8048
imp 8049 6
= 32 329
imp 8051 6
all 8052
imp 8053 6
= 765 2802
imp 8055 6
all 8056
imp 8057 6
= 1456 332
imp 8058 8059
+ 2802 2
= 8061 20
imp 8062 6
all 8063
imp 8064 6
imp 8065 737
imp 8066 6
imp 8060 8067
imp 8068 6
* 672 340
s 8070
= 3 8071
imp 8072 6
all 8073
imp 8074 6
* 2 8071
+ 8076 0
= 2810 8077
imp 8078 6
all 8079
imp 8080 6
imp 8081 6
imp 8075 8082
imp 8083 6
+ 3035 2
= 8085 20
imp 8086 6
all 8087
imp 8088 6
imp 8089 289
= 770 3519
v n34
s 8092
= 12 8093
imp 8094 6
all 8095
imp 8096 6
imp 8097 111
all 8098
all 8099
s 4915
* 8101 30
s 8102
= 116 8103
imp 8104 6
all 8105
imp 8106 6
* 2 8103
+ 8108 40
= 10 8109
imp 8110 6
all 8111
imp 8112 6
imp 8113 6
imp 8107 8114
imp 8115 6
imp 8116 6
imp 8100 8117
imp 8118 6
imp 8119 6
imp 70 8120
imp 8121 6
imp 8122 6
all 8123
imp 8124 6
imp 8125 6
all 8126
imp 8127 6
imp 8128 838
imp 8129 6
imp 8130 6
imp 8091 8131
imp 8132 6
imp 8133 6
all 8134
imp 8135 6
imp 8136 6
all 8137
imp 8138 6
imp 8139 6
all 8140
imp 8141 6
imp 8142 6
all 8143
imp 8144 6
imp 8058 8145
imp 8146 6
imp 8090 8147
imp 8148 6
imp 8149 1810
imp 8150 6
imp 8151 6
imp 8084 8152
imp 8153 6
imp 8154 6
imp 8069 8155
imp 8156 6
imp 8157 6
all 8158
imp 8159 6
imp 8160 6
all 8161
imp 8162 6
imp 8163 6
all 8164
imp 8165 6
imp 8166 6
all 8167
imp 8168 6
imp 8169 528
imp 8170 6
imp 8171 6
imp 193 8172
imp 8173 6
imp 8174 6
all 8175
imp 8176 6
imp 8177 6
all 8178
imp 8179 6
imp 8054 8180
all 8181
imp 8182 6
imp 8050 8183
imp 8184 6
imp 8185 6
imp 159 8186
imp 8187 6
imp 8188 6
all 8189
imp 8190 6
imp 8191 6
all 8192
imp 8193 6
= 219 3851
imp 8195 6
all 8196
imp 8197 6
+ 3856 13
= 10 8199
imp 8200 6
all 8201
imp 8202 6
imp 8203 6
imp 8198 8204
imp 8205 6
* 672 210
s 8207
= 3 8208
imp 8209 6
all 8210
imp 8211 6
* 2 8208
+ 8213 0
= 3967 8214
imp 8215 6
all 8216
imp 8217 6
imp 8218 6
imp 8212 8219
imp 8220 6
imp 8221 8152
imp 8222 6
imp 8223 6
imp 8069 8224
imp 8225 6
imp 8226 6
all 8227
imp 8228 6
imp 8229 6
all 8230
imp 8231 6
imp 8232 6
all 8233
imp 8234 6
imp 8235 6
all 8236
imp 8237 6
imp 8238 528
imp 8239 6
imp 8240 6
imp 193 8241
imp 8242 6
imp 8243 6
all 8244
imp 8245 6
imp 8246 6
all 8247
imp 8248 6
imp 8054 8249
all 8250
imp 8251 6
imp 8206 8252
imp 8253 6
imp 8254 6
imp 159 8255
imp 8256 6
imp 8257 6
all 8258
imp 8259 6
imp 8260 6
all 8261
imp 8262 6
= 116 3851
imp 8264 6
all 8265
imp 8266 6
+ 3856 40
= 10 8268
imp 8269 6
all 8270
imp 8271 6
imp 8272 6
imp 8267 8273
imp 8274 6
imp 8149 1969
imp 8276 6
imp 8277 6
imp 8084 8278
imp 8279 6
imp 8280 6
imp 8069 8281
imp 8282 6
imp 8283 6
all 8284
imp 8285 6
imp 8286 6
all 8287
imp 8288 6
imp 8289 6
all 8290
imp 8291 6
imp 8292 6
all 8293
imp 8294 6
imp 8295 528
imp 8296 6
imp 8297 6
imp 193 8298
imp 8299 6
imp 8300 6
all 8301
imp 8302 6
imp 8303 6
all 8304
imp 8305 6
imp 8054 8306
all 8307
imp 8308 6
imp 8275 8309
imp 8310 6
imp 8311 6
imp 159 8312
imp 8313 6
imp 8314 6
all 8315
imp 8316 6
imp 8317 6
all 8318
imp 8319 6
= 161 3851
imp 8321 6
all 8322
imp 8323 6
+ 3856 33
= 10 8325
imp 8326 6
all 8327
imp 8328 6
imp 8329 6
imp 8324 8330
imp 8331 6
imp 8221 8278
imp 8333 6
imp 8334 6
imp 8069 8335
imp 8336 6
imp 8337 6
all 8338
imp 8339 6
imp 8340 6
all 8341
imp 8342 6
imp 8343 6
all 8344
imp 8345 6
imp 8346 6
all 8347
imp 8348 6
imp 8349 528
imp 8350 6
imp 8351 6
imp 193 8352
imp 8353 6
imp 8354 6
all 8355
imp 8356 6
imp 8357 6
all 8358
imp 8359 6
imp 8054 8360
all 8361
imp 8362 6
imp 8332 8363
imp 8364 6
imp 8365 6
imp 159 8366
imp 8367 6
imp 8368 6
all 8369
imp 8370 6
imp 8371 6
all 8372
imp 8373 6
imp 214 2084
all 8375
all 8376
imp 8377 3690
imp 8378 6
imp 8379 6
imp 70 8380
imp 8381 6
imp 8382 6
all 8383
imp 8384 6
imp 8385 6
all 8386
imp 8387 6
* 984 13
* 8389 2
+ 2100 8390
= 2099 8391
imp 8388 8392
imp 8374 8393
imp 8320 8394
imp 8263 8395
imp 8194 8396
all 8397
all 8398
all 8399
all 8400
all 8401
all 8402
imp 8221 4974
imp 8404 6
imp 8405 6
imp 4906 8406
imp 8407 6
imp 8408 6
all 8409
imp 8410 6
imp 8411 6
all 8412
imp 8413 6
imp 8414 6
all 8415
imp 8416 6
imp 8417 6
all 8418
imp 8419 6
imp 8420 528
imp 8421 6
imp 8422 6
imp 193 8423
imp 8424 6
imp 8425 6
all 8426
imp 8427 6
imp 8428 6
all 8429
imp 8430 6
imp 4891 8431
all 8432
imp 8433 6
imp 4887 8434
imp 8435 6
imp 8436 6
imp 159 8437
imp 8438 6
imp 8439 6
all 8440
imp 8441 6
imp 8442 6
all 8443
imp 8444 6
imp 7323 4974
imp 8446 6
imp 8447 6
imp 4906 8448
imp 8449 6
imp 8450 6
all 8451
imp 8452 6
imp 8453 6
all 8454
imp 8455 6
imp 8456 6
all 8457
imp 8458 6
imp 8459 6
all 8460
imp 8461 6
imp 8462 528
imp 8463 6
imp 8464 6
imp 193 8465
imp 8466 6
imp 8467 6
all 8468
imp 8469 6
imp 8470 6
all 8471
imp 8472 6
imp 4891 8473
all 8474
imp 8475 6
imp 5028 8476
imp 8477 6
imp 8478 6
imp 159 8479
imp 8480 6
imp 8481 6
all 8482
imp 8483 6
imp 8484 6
all 8485
imp 8486 6
* 2124 33
* 8488 2
+ 30 8489
= 10 8490
imp 5129 8491
imp 8487 8492
imp 8445 8493
all 8494
all 8495
all 8496
all 8497
imp 8403 8498
* 672 2810
s 8500
= 3 8501
imp 8502 6
all 8503
imp 8504 6
* 2 8501
+ 8506 0
= 331 8507
imp 8508 6
all 8509
imp 8510 6
imp 8511 6
imp 8505 8512
imp 8513 6
imp 8514 1813
imp 8515 6
imp 8516 6
imp 1735 8517
imp 8518 6
imp 8519 6
all 8520
imp 8521 6
imp 8522 6
all 8523
imp 8524 6
imp 8525 6
all 8526
imp 8527 6
imp 8528 6
all 8529
imp 8530 6
imp 8531 528
imp 8532 6
imp 8533 6
imp 193 8534
imp 8535 6
imp 8536 6
all 8537
imp 8538 6
imp 8539 6
all 8540
imp 8541 6
imp 1720 8542
all 8543
imp 8544 6
imp 1716 8545
imp 8546 6
imp 8547 6
imp 159 8548
imp 8549 6
imp 8550 6
all 8551
imp 8552 6
imp 8553 6
all 8554
imp 8555 6
imp 7734 1813
imp 8557 6
imp 8558 6
imp 1735 8559
imp 8560 6
imp 8561 6
all 8562
imp 8563 6
imp 8564 6
all 8565
imp 8566 6
imp 8567 6
all 8568
imp 8569 6
imp 8570 6
all 8571
imp 8572 6
imp 8573 528
imp 8574 6
imp 8575 6
imp 193 8576
imp 8577 6
imp 8578 6
all 8579
imp 8580 6
imp 8581 6
all 8582
imp 8583 6
imp 1720 8584
all 8585
imp 8586 6
imp 1867 8587
imp 8588 6
imp 8589 6
imp 159 8590
imp 8591 6
imp 8592 6
all 8593
imp 8594 6
imp 8595 6
all 8596
imp 8597 6
imp 8514 1972
imp 8599 6
imp 8600 6
imp 1735 8601
imp 8602 6
imp 8603 6
all 8604
imp 8605 6
imp 8606 6
all 8607
imp 8608 6
imp 8609 6
all 8610
imp 8611 6
imp 8612 6
all 8613
imp 8614 6
imp 8615 528
imp 8616 6
imp 8617 6
imp 193 8618
imp 8619 6
imp 8620 6
all 8621
imp 8622 6
imp 8623 6
all 8624
imp 8625 6
imp 1720 8626
all 8627
imp 8628 6
imp 1936 8629
imp 8630 6
imp 8631 6
imp 159 8632
imp 8633 6
imp 8634 6
all 8635
imp 8636 6
imp 8637 6
all 8638
imp 8639 6
imp 7734 1972
imp 8641 6
imp 8642 6
imp 1735 8643
imp 8644 6
imp 8645 6
all 8646
imp 8647 6
imp 8648 6
all 8649
imp 8650 6
imp 8651 6
all 8652
imp 8653 6
imp 8654 6
all 8655
imp 8656 6
imp 8657 528
imp 8658 6
imp 8659 6
imp 193 8660
imp 8661 6
imp 8662 6
all 8663
imp 8664 6
imp 8665 6
all 8666
imp 8667 6
imp 1720 8668
all 8669
imp 8670 6
imp 2026 8671
imp 8672 6
imp 8673 6
imp 159 8674
imp 8675 6
imp 8676 6
all 8677
imp 8678 6
imp 8679 6
all 8680
imp 8681 6
imp 8682 2105
imp 8640 8683
imp 8598 8684
imp 8556 8685
all 8686
all 8687
all 8688
all 8689
all 8690
all 8691
imp 7734 2236
imp 8693 6
imp 8694 6
imp 2134 8695
imp 8696 6
imp 8697 6
all 8698
imp 8699 6
imp 8700 6
all 8701
imp 8702 6
imp 8703 6
all 8704
imp 8705 6
imp 8706 6
all 8707
imp 8708 6
imp 8709 528
imp 8710 6
imp 8711 6
imp 193 8712
imp 8713 6
imp 8714 6
all 8715
imp 8716 6
imp 8717 6
all 8718
imp 8719 6
imp 2119 8720
all 8721
imp 8722 6
imp 134 8723
imp 8724 6
imp 8725 6
imp 159 8726
imp 8727 6
imp 8728 6
all 8729
imp 8730 6
imp 8731 6
all 8732
imp 8733 6
imp 1750 2236
imp 8735 6
imp 8736 6
imp 2134 8737
imp 8738 6
imp 8739 6
all 8740
imp 8741 6
imp 8742 6
all 8743
imp 8744 6
imp 8745 6
all 8746
imp 8747 6
imp 8748 6
all 8749
imp 8750 6
imp 8751 528
imp 8752 6
imp 8753 6
imp 193 8754
imp 8755 6
imp 8756 6
all 8757
imp 8758 6
imp 8759 6
all 8760
imp 8761 6
imp 2119 8762
all 8763
imp 8764 6
imp 2290 8765
imp 8766 6
imp 8767 6
imp 159 8768
imp 8769 6
imp 8770 6
all 8771
imp 8772 6
imp 8773 6
all 8774
imp 8775 6
imp 8776 2408
imp 8734 8777
all 8778
all 8779
all 8780
all 8781
imp 8692 8782
all 8783
* 672 331
s 8785
= 3 8786
imp 8787 6
all 8788
imp 8789 6
* 2 8786
+ 8791 0
= 2801 8792
imp 8793 6
all 8794
imp 8795 6
imp 8796 6
imp 8790 8797
imp 8798 6
imp 8799 1813
imp 8800 6
imp 8801 6
imp 1735 8802
imp 8803 6
imp 8804 6
all 8805
imp 8806 6
imp 8807 6
all 8808
imp 8809 6
imp 8810 6
all 8811
imp 8812 6
imp 8813 6
all 8814
imp 8815 6
imp 8816 528
imp 8817 6
imp 8818 6
imp 193 8819
imp 8820 6
imp 8821 6
all 8822
imp 8823 6
imp 8824 6
all 8825
imp 8826 6
imp 1720 8827
all 8828
imp 8829 6
imp 1716 8830
imp 8831 6
imp 8832 6
imp 159 8833
imp 8834 6
imp 8835 6
all 8836
imp 8837 6
imp 8838 6
all 8839
imp 8840 6
= 2810 1875
imp 8842 6
all 8843
imp 8844 6
imp 8845 6
imp 1873 8846
imp 8847 6
imp 8848 1813
imp 8849 6
imp 8850 6
imp 1735 8851
imp 8852 6
imp 8853 6
all 8854
imp 8855 6
imp 8856 6
all 8857
imp 8858 6
imp 8859 6
all 8860
imp 8861 6
imp 8862 6
all 8863
imp 8864 6
imp 8865 528
imp 8866 6
imp 8867 6
imp 193 8868
imp 8869 6
imp 8870 6
all 8871
imp 8872 6
imp 8873 6
all 8874
imp 8875 6
imp 1720 8876
all 8877
imp 8878 6
imp 1867 8879
imp 8880 6
imp 8881 6
imp 159 8882
imp 8883 6
imp 8884 6
all 8885
imp 8886 6
imp 8887 6
all 8888
imp 8889 6
imp 8799 1972
imp 8891 6
imp 8892 6
imp 1735 8893
imp 8894 6
imp 8895 6
all 8896
imp 8897 6
imp 8898 6
all 8899
imp 8900 6
imp 8901 6
all 8902
imp 8903 6
imp 8904 6
all 8905
imp 8906 6
imp 8907 528
imp 8908 6
imp 8909 6
imp 193 8910
imp 8911 6
imp 8912 6
all 8913
imp 8914 6
imp 8915 6
all 8916
imp 8917 6
imp 1720 8918
all 8919
imp 8920 6
imp 1936 8921
imp 8922 6
imp 8923 6
imp 159 8924
imp 8925 6
imp 8926 6
all 8927
imp 8928 6
imp 8929 6
all 8930
imp 8931 6
imp 8848 1972
imp 8933 6
imp 8934 6
imp 1735 8935
imp 8936 6
imp 8937 6
all 8938
imp 8939 6
imp 8940 6
all 8941
imp 8942 6
imp 8943 6
all 8944
imp 8945 6
imp 8946 6
all 8947
imp 8948 6
imp 8949 528
imp 8950 6
imp 8951 6
imp 193 8952
imp 8953 6
imp 8954 6
all 8955
imp 8956 6
imp 8957 6
all 8958
imp 8959 6
imp 1720 8960
all 8961
imp 8962 6
imp 2026 8963
imp 8964 6
imp 8965 6
imp 159 8966
imp 8967 6
imp 8968 6
all 8969
imp 8970 6
imp 8971 6
all 8972
imp 8973 6
imp 8974 2105
imp 8932 8975
imp 8890 8976
imp 8841 8977
all 8978
all 8979
all 8980
all 8981
all 8982
all 8983
imp 8084 2236
imp 8985 6
imp 8986 6
imp 2134 8987
imp 8988 6
imp 8989 6
all 8990
imp 8991 6
imp 8992 6
all 8993
imp 8994 6
imp 8995 6
all 8996
imp 8997 6
imp 8998 6
all 8999
imp 9000 6
imp 9001 528
imp 9002 6
imp 9003 6
imp 193 9004
imp 9005 6
imp 9006 6
all 9007
imp 9008 6
imp 9009 6
all 9010
imp 9011 6
imp 2119 9012
all 9013
imp 9014 6
imp 134 9015
imp 9016 6
imp 9017 6
imp 159 9018
imp 9019 6
imp 9020 6
all 9021
imp 9022 6
imp 9023 6
all 9024
imp 9025 6
= 3967 2298
imp 9027 6
all 9028
imp 9029 6
imp 9030 6
imp 2296 9031
imp 9032 6
imp 9033 2236
imp 9034 6
imp 9035 6
imp 2134 9036
imp 9037 6
imp 9038 6
all 9039
imp 9040 6
imp 9041 6
all 9042
imp 9043 6
imp 9044 6
all 9045
imp 9046 6
imp 9047 6
all 9048
imp 9049 6
imp 9050 528
imp 9051 6
imp 9052 6
imp 193 9053
imp 9054 6
imp 9055 6
all 9056
imp 9057 6
imp 9058 6
all 9059
imp 9060 6
imp 2119 9061
all 9062
imp 9063 6
imp 2290 9064
imp 9065 6
imp 9066 6
imp 159 9067
imp 9068 6
imp 9069 6
all 9070
imp 9071 6
imp 9072 6
all 9073
imp 9074 6
imp 9075 2408
imp 9026 9076
all 9077
all 9078
all 9079
all 9080
imp 8984 9081
all 9082
all 9083
* 672 2801
s 9085
= 3 9086
imp 9087 6
all 9088
imp 9089 6
* 2 9086
+ 9091 0
= 3291 9092
imp 9093 6
all 9094
imp 9095 6
imp 9096 6
imp 9090 9097
imp 9098 6
imp 9099 1813
imp 9100 6
imp 9101 6
imp 1735 9102
imp 9103 6
imp 9104 6
all 9105
imp 9106 6
imp 9107 6
all 9108
imp 9109 6
imp 9110 6
all 9111
imp 9112 6
imp 9113 6
all 9114
imp 9115 6
imp 9116 528
imp 9117 6
imp 9118 6
imp 193 9119
imp 9120 6
imp 9121 6
all 9122
imp 9123 6
imp 9124 6
all 9125
imp 9126 6
imp 1720 9127
all 9128
imp 9129 6
imp 1716 9130
imp 9131 6
imp 9132 6
imp 159 9133
imp 9134 6
imp 9135 6
all 9136
imp 9137 6
imp 9138 6
all 9139
imp 9140 6
imp 9099 1972
imp 9142 6
imp 9143 6
imp 1735 9144
imp 9145 6
imp 9146 6
all 9147
imp 9148 6
imp 9149 6
all 9150
imp 9151 6
imp 9152 6
all 9153
imp 9154 6
imp 9155 6
all 9156
imp 9157 6
imp 9158 528
imp 9159 6
imp 9160 6
imp 193 9161
imp 9162 6
imp 9163 6
all 9164
imp 9165 6
imp 9166 6
all 9167
imp 9168 6
imp 1720 9169
all 9170
imp 9171 6
imp 1936 9172
imp 9173 6
imp 9174 6
imp 159 9175
imp 9176 6
imp 9177 6
all 9178
imp 9179 6
imp 9180 6
all 9181
imp 9182 6
imp 9183 2106
imp 1924 9184
imp 9141 9185
all 9186
all 9187
all 9188
all 9189
all 9190
all 9191
imp 8514 2236
imp 9193 6
imp 9194 6
imp 2134 9195
imp 9196 6
imp 9197 6
all 9198
imp 9199 6
imp 9200 6
all 9201
imp 9202 6
imp 9203 6
all 9204
imp 9205 6
imp 9206 6
all 9207
imp 9208 6
imp 9209 528
imp 9210 6
imp 9211 6
imp 193 9212
imp 9213 6
imp 9214 6
all 9215
imp 9216 6
imp 9217 6
all 9218
imp 9219 6
imp 2119 9220
all 9221
imp 9222 6
imp 134 9223
imp 9224 6
imp 9225 6
imp 159 9226
imp 9227 6
imp 9228 6
all 9229
imp 9230 6
imp 9231 6
all 9232
imp 9233 6
imp 9234 2409
all 9235
all 9236
all 9237
all 9238
imp 9192 9239
all 9240
all 9241
all 9242
= 3026 1743
imp 9244 6
all 9245
imp 9246 6
imp 9247 6
imp 1741 9248
imp 9249 6
imp 9250 1813
imp 9251 6
imp 9252 6
imp 1735 9253
imp 9254 6
imp 9255 6
all 9256
imp 9257 6
imp 9258 6
all 9259
imp 9260 6
imp 9261 6
all 9262
imp 9263 6
imp 9264 6
all 9265
imp 9266 6
imp 9267 528
imp 9268 6
imp 9269 6
imp 193 9270
imp 9271 6
imp 9272 6
all 9273
imp 9274 6
imp 9275 6
all 9276
imp 9277 6
imp 1720 9278
all 9279
imp 9280 6
imp 1716 9281
imp 9282 6
imp 9283 6
imp 159 9284
imp 9285 6
imp 9286 6
all 9287
imp 9288 6
imp 9289 6
all 9290
imp 9291 6
imp 9250 1972
imp 9293 6
imp 9294 6
imp 1735 9295
imp 9296 6
imp 9297 6
all 9298
imp 9299 6
imp 9300 6
all 9301
imp 9302 6
imp 9303 6
all 9304
imp 9305 6
imp 9306 6
all 9307
imp 9308 6
imp 9309 528
imp 9310 6
imp 9311 6
imp 193 9312
imp 9313 6
imp 9314 6
all 9315
imp 9316 6
imp 9317 6
all 9318
imp 9319 6
imp 1720 9320
all 9321
imp 9322 6
imp 1936 9323
imp 9324 6
imp 9325 6
imp 159 9326
imp 9327 6
imp 9328 6
all 9329
imp 9330 6
imp 9331 6
all 9332
imp 9333 6
imp 9334 2106
imp 1924 9335
imp 9292 9336
all 9337
all 9338
all 9339
all 9340
all 9341
all 9342
= 2801 1875
imp 9344 6
all 9345
imp 9346 6
imp 9347 6
imp 1873 9348
imp 9349 6
imp 9350 2236
imp 9351 6
imp 9352 6
imp 2134 9353
imp 9354 6
imp 9355 6
all 9356
imp 9357 6
imp 9358 6
all 9359
imp 9360 6
imp 9361 6
all 9362
imp 9363 6
imp 9364 6
all 9365
imp 9366 6
imp 9367 528
imp 9368 6
imp 9369 6
imp 193 9370
imp 9371 6
imp 9372 6
all 9373
imp 9374 6
imp 9375 6
all 9376
imp 9377 6
imp 2119 9378
all 9379
imp 9380 6
imp 134 9381
imp 9382 6
imp 9383 6
imp 159 9384
imp 9385 6
imp 9386 6
all 9387
imp 9388 6
imp 9389 6
all 9390
imp 9391 6
imp 9392 2409
all 9393
all 9394
all 9395
all 9396
imp 9343 9397
all 9398
all 9399
all 9400
all 9401
mp 2421 2786 2786
spec 2420 20 9403
spec 9402 13 9404
spec 9243 40 9405
spec 9084 33 9406
spec 8784 177 9407
spec 8499 117 9408
imp 209 1150
imp 9410 6
imp 9411 6
all 9412
imp 9413 6
imp 9414 6
all 9415
imp 9416 6
imp 9417 528
imp 9418 6
imp 9419 6
imp 193 9420
imp 9421 6
imp 9422 6
all 9423
imp 9424 6
imp 9425 6
all 9426
imp 9427 6
imp 1035 9428
all 9429
imp 9430 6
imp 1195 9431
imp 9432 6
imp 9433 6
imp 159 9434
imp 9435 6
imp 9436 6
all 9437
imp 9438 6
imp 9439 6
all 9440
imp 9441 6
imp 9442 2490
imp 5892 9443
imp 2957 9444
all 9445
all 9446
all 9447
imp 9448 8403
imp 1195 1172
imp 9450 6
imp 9451 6
imp 159 9452
imp 9453 6
imp 9454 6
all 9455
imp 9456 6
imp 9457 6
all 9458
imp 9459 6
imp 9460 2490
imp 5649 9461
imp 2426 9462
all 9463
all 9464
all 9465
imp 9466 8692
all 9467
* 115 328
s 9469
= 12 9470
imp 9471 6
all 9472
imp 9473 6
* 2 9470
+ 9475 10
= 210 9476
imp 9477 6
all 9478
imp 9479 6
imp 9480 6
imp 9474 9481
imp 9482 6
imp 9483 1150
imp 9484 6
imp 9485 6
all 9486
imp 9487 6
imp 9488 6
all 9489
imp 9490 6
imp 9491 528
imp 9492 6
imp 9493 6
imp 193 9494
imp 9495 6
imp 9496 6
all 9497
imp 9498 6
imp 9499 6
all 9500
imp 9501 6
imp 1035 9502
all 9503
imp 9504 6
imp 1031 9505
imp 9506 6
imp 9507 6
imp 159 9508
imp 9509 6
imp 9510 6
all 9511
imp 9512 6
imp 9513 6
all 9514
imp 9515 6
= 220 2445
imp 9517 6
all 9518
imp 9519 6
imp 9520 6
imp 2443 9521
imp 9522 6
imp 9523 1150
imp 9524 6
imp 9525 6
all 9526
imp 9527 6
imp 9528 6
all 9529
imp 9530 6
imp 9531 528
imp 9532 6
imp 9533 6
imp 193 9534
imp 9535 6
imp 9536 6
all 9537
imp 9538 6
imp 9539 6
all 9540
imp 9541 6
imp 1035 9542
all 9543
imp 9544 6
imp 1195 9545
imp 9546 6
imp 9547 6
imp 159 9548
imp 9549 6
imp 9550 6
all 9551
imp 9552 6
imp 9553 6
all 9554
imp 9555 6
imp 9556 2490
imp 9516 9557
imp 2426 9558
all 9559
all 9560
all 9561
imp 9562 8984
all 9563
all 9564
* 115 210
s 9566
= 12 9567
imp 9568 6
all 9569
imp 9570 6
* 2 9567
+ 9572 10
= 3967 9573
imp 9574 6
all 9575
imp 9576 6
imp 9577 6
imp 9571 9578
imp 9579 6
imp 9580 1150
imp 9581 6
imp 9582 6
all 9583
imp 9584 6
imp 9585 6
all 9586
imp 9587 6
imp 9588 528
imp 9589 6
imp 9590 6
imp 193 9591
imp 9592 6
imp 9593 6
all 9594
imp 9595 6
imp 9596 6
all 9597
imp 9598 6
imp 1035 9599
all 9600
imp 9601 6
imp 1031 9602
imp 9603 6
imp 9604 6
imp 159 9605
imp 9606 6
imp 9607 6
all 9608
imp 9609 6
imp 9610 6
all 9611
imp 9612 6
imp 9613 2491
imp 2426 9614
all 9615
all 9616
all 9617
imp 9618 9192
all 9619
all 9620
all 9621
= 340 1203
imp 9623 6
all 9624
imp 9625 6
imp 9626 6
imp 1201 9627
imp 9628 6
imp 9629 1150
imp 9630 6
imp 9631 6
all 9632
imp 9633 6
imp 9634 6
all 9635
imp 9636 6
imp 9637 528
imp 9638 6
imp 9639 6
imp 193 9640
imp 9641 6
imp 9642 6
all 9643
imp 9644 6
imp 9645 6
all 9646
imp 9647 6
imp 1035 9648
all 9649
imp 9650 6
imp 1031 9651
imp 9652 6
imp 9653 6
imp 159 9654
imp 9655 6
imp 9656 6
all 9657
imp 9658 6
imp 9659 6
all 9660
imp 9661 6
imp 9662 2491
imp 2426 9663
all 9664
all 9665
all 9666
imp 9667 9343
all 9668
all 9669
all 9670
all 9671
mp 2503 2786 2786
spec 2502 20 9673
spec 9672 13 9674
spec 9622 40 9675
spec 9565 33 9676
spec 9468 177 9677
spec 9449 117 9678
* 11 249
s 9680
= 32 9681
imp 9682 6
all 9683
imp 9684 6
* 2 9681
+ 9686 30
= 566 9687
imp 9688 6
all 9689
imp 9690 6
imp 9691 6
imp 9685 9692
imp 9693 6
imp 9694 1335
imp 2597 9695
all 9696
all 9697
imp 5597 1374
imp 2597 9699
all 9700
all 9701
imp 1195 5638
imp 9703 6
imp 9704 6
imp 159 9705
imp 9706 6
imp 9707 6
all 9708
imp 9709 6
imp 9710 6
all 9711
imp 9712 6
imp 9713 5233
imp 9613 9714
imp 2702 9715
all 9716
all 9717
all 9718
imp 9719 6
imp 9702 9720
imp 9721 6
imp 9722 6
imp 9698 9723
imp 9724 6
imp 9725 6
imp 5228 9726
imp 9727 6
imp 9728 6
all 9729
imp 9730 6
imp 9731 6
all 9732
imp 9733 6
imp 9734 6
all 9735
imp 9736 6
imp 9737 6
all 9738
imp 9739 6
= 3009 2154
imp 9741 6
all 9742
imp 9743 6
+ 2159 328
= 10 9745
imp 9746 6
all 9747
imp 9748 6
imp 9749 6
imp 9744 9750
imp 9751 6
imp 9752 6
imp 2150 9753
imp 9754 6
imp 9755 6
imp 70 9756
imp 9757 6
imp 9758 6
all 9759
imp 9760 6
imp 9761 6
all 9762
imp 9763 6
* 10 328
+ 2 9765
= 30 9766
imp 1243 9767
imp 1183 9768
imp 4816 9769
all 9770
all 9771
all 9772
imp 9773 6
imp 9764 9774
imp 9775 6
imp 9776 6
imp 4788 9777
imp 9778 6
imp 9779 6
imp 4767 9780
imp 9781 6
imp 9782 6
imp 4722 9783
imp 9784 6
imp 9785 6
all 9786
imp 9787 6
imp 9788 6
all 9789
imp 9790 6
imp 9791 6
all 9792
imp 9793 6
imp 9794 6
all 9795
imp 9796 6
* 11 566
s 9798
= 32 9799
imp 9800 6
all 9801
imp 9802 6
* 2 9799
+ 9804 30
= 377 9805
imp 9806 6
all 9807
imp 9808 6
imp 9809 6
imp 9803 9810
imp 9811 6
imp 9812 1335
imp 2800 9813
all 9814
all 9815
= 249 919
imp 9817 6
all 9818
imp 9819 6
imp 9820 6
imp 917 9821
imp 9822 6
imp 9823 1374
imp 2800 9824
all 9825
all 9826
* 115 3967
s 9828
= 12 9829
imp 9830 6
all 9831
imp 9832 6
* 2 9829
+ 9834 10
= 340 9835
imp 9836 6
all 9837
imp 9838 6
imp 9839 6
imp 9833 9840
imp 9841 6
imp 9842 1150
imp 9843 6
imp 9844 6
all 9845
imp 9846 6
imp 9847 6
all 9848
imp 9849 6
imp 9850 528
imp 9851 6
imp 9852 6
imp 193 9853
imp 9854 6
imp 9855 6
all 9856
imp 9857 6
imp 9858 6
all 9859
imp 9860 6
imp 1035 9861
all 9862
imp 9863 6
imp 1031 9864
imp 9865 6
imp 9866 6
imp 159 9867
imp 9868 6
imp 9869 6
all 9870
imp 9871 6
imp 9872 6
all 9873
imp 9874 6
= 210 1203
imp 9876 6
all 9877
imp 9878 6
imp 9879 6
imp 1201 9880
imp 9881 6
imp 9882 1150
imp 9883 6
imp 9884 6
all 9885
imp 9886 6
imp 9887 6
all 9888
imp 9889 6
imp 9890 528
imp 9891 6
imp 9892 6
imp 193 9893
imp 9894 6
imp 9895 6
all 9896
imp 9897 6
imp 9898 6
all 9899
imp 9900 6
imp 1035 9901
all 9902
imp 9903 6
imp 1195 9904
imp 9905 6
imp 9906 6
imp 159 9907
imp 9908 6
imp 9909 6
all 9910
imp 9911 6
imp 9912 6
all 9913
imp 9914 6
+ 2 194
= 30 9916
imp 1383 9917
imp 9918 1390
imp 9919 6
imp 9915 9920
imp 9875 9921
imp 2919 9922
all 9923
all 9924
all 9925
imp 9926 6
imp 9827 9927
imp 9928 6
imp 9929 6
imp 9816 9930
imp 9931 6
imp 9932 6
imp 9797 9933
imp 9934 6
imp 9935 6
all 9936
imp 9937 6
imp 9938 6
all 9939
imp 9940 6
imp 9941 6
all 9942
imp 9943 6
imp 9944 6
all 9945
imp 9946 6
= 4 2527
imp 9948 6
all 9949
imp 9950 6
imp 9951 6
imp 2525 9952
imp 9953 6
imp 9954 1150
imp 9955 6
imp 9956 6
all 9957
imp 9958 6
imp 9959 6
all 9960
imp 9961 6
imp 9962 528
imp 9963 6
imp 9964 6
imp 193 9965
imp 9966 6
imp 9967 6
all 9968
imp 9969 6
imp 9970 6
all 9971
imp 9972 6
imp 1035 9973
all 9974
imp 9975 6
imp 1195 9976
imp 9977 6
imp 9978 6
imp 159 9979
imp 9980 6
imp 9981 6
all 9982
imp 9983 6
imp 9984 6
all 9985
imp 9986 6
imp 9987 5937
imp 5892 9988
imp 2957 9989
all 9990
all 9991
all 9992
imp 9947 9993
= 3 341
imp 9995 6
all 9996
imp 9997 6
imp 9998 641
all 9999
all 10000
all 10001
= 673 4469
imp 10003 6
all 10004
imp 10005 6
+ 4474 20
= 10 10007
imp 10008 6
all 10009
imp 10010 6
imp 10011 6
imp 10006 10012
imp 10013 6
imp 10014 6
imp 4466 10015
imp 10016 6
imp 10017 6
imp 70 10018
imp 10019 6
imp 10020 6
all 10021
imp 10022 6
imp 10023 6
all 10024
imp 10025 6
imp 10026 890
imp 10027 6
imp 10028 6
all 10029
imp 10030 6
imp 10031 6
all 10032
imp 10033 6
imp 10034 6
all 10035
imp 10036 6
imp 10037 6
all 10038
imp 10039 6
imp 10040 6
all 10041
imp 10042 6
imp 664 10043
imp 4326 10044
all 10045
all 10046
imp 10026 953
imp 10048 6
imp 10049 6
all 10050
imp 10051 6
imp 10052 6
all 10053
imp 10054 6
imp 10055 6
all 10056
imp 10057 6
imp 10058 6
all 10059
imp 10060 6
imp 10061 6
all 10062
imp 10063 6
imp 926 10064
imp 4326 10065
all 10066
all 10067
= 12 2811
imp 10069 6
all 10070
imp 10071 6
imp 10072 111
all 10073
all 10074
* 3984 30
s 10076
= 3502 10077
imp 10078 6
all 10079
imp 10080 6
* 2 10077
+ 10082 210
= 10 10083
imp 10084 6
all 10085
imp 10086 6
imp 10087 6
imp 10081 10088
imp 10089 6
imp 10090 6
imp 10075 10091
imp 10092 6
imp 10093 6
imp 70 10094
imp 10095 6
imp 10096 6
all 10097
imp 10098 6
imp 10099 6
all 10100
imp 10101 6
= 1012 341
imp 10103 6
all 10104
imp 10105 6
* 10 210
+ 2 10107
= 30 10108
imp 1243 10109
imp 1183 10110
imp 10106 10111
all 10112
all 10113
all 10114
imp 10115 6
imp 10102 10116
imp 10117 6
imp 10118 6
imp 10068 10119
imp 10120 6
imp 10121 6
imp 10047 10122
imp 10123 6
imp 10124 6
imp 10002 10125
imp 10126 6
imp 10127 6
all 10128
imp 10129 6
imp 10130 6
all 10131
imp 10132 6
imp 10133 6
all 10134
imp 10135 6
imp 10136 6
all 10137
imp 10138 6
* 11 377
s 10140
= 32 10141
imp 10142 6
all 10143
imp 10144 6
* 2 10141
+ 10146 30
= 194 10147
imp 10148 6
all 10149
imp 10150 6
imp 10151 6
imp 10145 10152
imp 10153 6
imp 10154 1335
imp 2667 10155
all 10156
all 10157
imp 2667 1375
all 10159
all 10160
* 115 340
s 10162
= 12 10163
imp 10164 6
all 10165
imp 10166 6
* 2 10163
+ 10168 10
= 2810 10169
imp 10170 6
all 10171
imp 10172 6
imp 10173 6
imp 10167 10174
imp 10175 6
imp 10176 1150
imp 10177 6
imp 10178 6
all 10179
imp 10180 6
imp 10181 6
all 10182
imp 10183 6
imp 10184 528
imp 10185 6
imp 10186 6
imp 193 10187
imp 10188 6
imp 10189 6
all 10190
imp 10191 6
imp 10192 6
all 10193
imp 10194 6
imp 1035 10195
all 10196
imp 10197 6
imp 1031 10198
imp 10199 6
imp 10200 6
imp 159 10201
imp 10202 6
imp 10203 6
all 10204
imp 10205 6
imp 10206 6
all 10207
imp 10208 6
+ 2 4
= 30 10210
imp 1383 10211
imp 10212 1390
imp 10213 6
imp 1243 10214
imp 10209 10215
imp 3408 10216
all 10217
all 10218
all 10219
imp 10220 6
imp 10161 10221
imp 10222 6
imp 10223 6
imp 10158 10224
imp 10225 6
imp 10226 6
imp 10139 10227
imp 10228 6
imp 10229 6
all 10230
imp 10231 6
imp 10232 6
all 10233
imp 10234 6
imp 10235 6
all 10236
imp 10237 6
imp 10238 6
all 10239
imp 10240 6
imp 2567 5654
imp 5649 10242
imp 3450 10243
all 10244
all 10245
all 10246
imp 10241 10247
all 10248
= 3 2811
imp 10250 6
all 10251
imp 10252 6
imp 10253 641
all 10254
all 10255
all 10256
= 673 4925
imp 10258 6
all 10259
imp 10260 6
+ 4930 20
= 10 10262
imp 10263 6
all 10264
imp 10265 6
imp 10266 6
imp 10261 10267
imp 10268 6
imp 10269 6
imp 4922 10270
imp 10271 6
imp 10272 6
imp 70 10273
imp 10274 6
imp 10275 6
all 10276
imp 10277 6
imp 10278 6
all 10279
imp 10280 6
imp 10281 890
imp 10282 6
imp 10283 6
all 10284
imp 10285 6
imp 10286 6
all 10287
imp 10288 6
imp 10289 6
all 10290
imp 10291 6
imp 10292 6
all 10293
imp 10294 6
imp 10295 6
all 10296
imp 10297 6
imp 664 10298
imp 2147 10299
all 10300
all 10301
imp 10281 953
imp 10303 6
imp 10304 6
all 10305
imp 10306 6
imp 10307 6
all 10308
imp 10309 6
imp 10310 6
all 10311
imp 10312 6
imp 10313 6
all 10314
imp 10315 6
imp 10316 6
all 10317
imp 10318 6
imp 926 10319
imp 2147 10320
all 10321
all 10322
= 3975 344
imp 10324 6
all 10325
imp 10326 6
+ 349 3967
= 10 10328
imp 10329 6
all 10330
imp 10331 6
imp 10332 6
imp 10327 10333
imp 10334 6
imp 10335 6
imp 339 10336
imp 10337 6
imp 10338 6
imp 70 10339
imp 10340 6
imp 10341 6
all 10342
imp 10343 6
imp 10344 6
all 10345
imp 10346 6
= 1012 2811
imp 10348 6
all 10349
imp 10350 6
* 10 3967
+ 2 10352
= 30 10353
imp 1243 10354
imp 1183 10355
imp 10351 10356
all 10357
all 10358
all 10359
imp 10360 6
imp 10347 10361
imp 10362 6
imp 10363 6
imp 10323 10364
imp 10365 6
imp 10366 6
imp 10302 10367
imp 10368 6
imp 10369 6
imp 10257 10370
imp 10371 6
imp 10372 6
all 10373
imp 10374 6
imp 10375 6
all 10376
imp 10377 6
imp 10378 6
all 10379
imp 10380 6
imp 10381 6
all 10382
imp 10383 6
= 4 657
imp 10385 6
all 10386
imp 10387 6
imp 10388 6
imp 655 10389
imp 10390 6
imp 10391 1335
imp 2885 10392
all 10393
all 10394
imp 2885 1375
all 10396
all 10397
= 331 1043
imp 10399 6
all 10400
imp 10401 6
imp 10402 6
imp 1041 10403
imp 10404 6
imp 10405 1150
imp 10406 6
imp 10407 6
all 10408
imp 10409 6
imp 10410 6
all 10411
imp 10412 6
imp 10413 528
imp 10414 6
imp 10415 6
imp 193 10416
imp 10417 6
imp 10418 6
all 10419
imp 10420 6
imp 10421 6
all 10422
imp 10423 6
imp 1035 10424
all 10425
imp 10426 6
imp 1031 10427
imp 10428 6
imp 10429 6
imp 159 10430
imp 10431 6
imp 10432 6
all 10433
imp 10434 6
imp 10435 6
all 10436
imp 10437 6
+ 2 975
= 30 10439
imp 1383 10440
imp 10441 1390
imp 10442 6
imp 1243 10443
imp 10438 10444
imp 3880 10445
all 10446
all 10447
all 10448
imp 10449 6
imp 10398 10450
imp 10451 6
imp 10452 6
imp 10395 10453
imp 10454 6
imp 10455 6
imp 10384 10456
imp 10457 6
imp 10458 6
all 10459
imp 10460 6
imp 10461 6
all 10462
imp 10463 6
imp 10464 6
all 10465
imp 10466 6
imp 10467 6
all 10468
imp 10469 6
= 210 2445
imp 10471 6
all 10472
imp 10473 6
imp 10474 6
imp 2443 10475
imp 10476 6
imp 10477 1150
imp 10478 6
imp 10479 6
all 10480
imp 10481 6
imp 10482 6
all 10483
imp 10484 6
imp 10485 528
imp 10486 6
imp 10487 6
imp 193 10488
imp 10489 6
imp 10490 6
all 10491
imp 10492 6
imp 10493 6
all 10494
imp 10495 6
imp 1035 10496
all 10497
imp 10498 6
imp 1031 10499
imp 10500 6
imp 10501 6
imp 159 10502
imp 10503 6
imp 10504 6
all 10505
imp 10506 6
imp 10507 6
all 10508
imp 10509 6
imp 2567 5413
imp 10510 10511
imp 3922 10512
all 10513
all 10514
all 10515
imp 10470 10516
all 10517
all 10518
= 3 332
imp 10520 6
all 10521
imp 10522 6
imp 10523 641
all 10524
all 10525
all 10526
= 673 7753
imp 10528 6
all 10529
imp 10530 6
+ 7758 20
= 10 10532
imp 10533 6
all 10534
imp 10535 6
imp 10536 6
imp 10531 10537
imp 10538 6
imp 10539 6
imp 7750 10540
imp 10541 6
imp 10542 6
imp 70 10543
imp 10544 6
imp 10545 6
all 10546
imp 10547 6
imp 10548 6
all 10549
imp 10550 6
imp 10551 890
imp 10552 6
imp 10553 6
all 10554
imp 10555 6
imp 10556 6
all 10557
imp 10558 6
imp 10559 6
all 10560
imp 10561 6
imp 10562 6
all 10563
imp 10564 6
imp 10565 6
all 10566
imp 10567 6
imp 664 10568
imp 10072 10569
all 10570
all 10571
imp 10551 953
imp 10573 6
imp 10574 6
all 10575
imp 10576 6
imp 10577 6
all 10578
imp 10579 6
imp 10580 6
all 10581
imp 10582 6
imp 10583 6
all 10584
imp 10585 6
imp 10586 6
all 10587
imp 10588 6
imp 926 10589
imp 10072 10590
all 10591
all 10592
= 4442 2814
imp 10594 6
all 10595
imp 10596 6
+ 2819 340
= 10 10598
imp 10599 6
all 10600
imp 10601 6
imp 10602 6
imp 10597 10603
imp 10604 6
imp 10605 6
imp 2809 10606
imp 10607 6
imp 10608 6
imp 70 10609
imp 10610 6
imp 10611 6
all 10612
imp 10613 6
imp 10614 6
all 10615
imp 10616 6
= 1012 332
imp 10618 6
all 10619
imp 10620 6
* 10 340
+ 2 10622
= 30 10623
imp 1243 10624
imp 1183 10625
imp 10621 10626
all 10627
all 10628
all 10629
imp 10630 6
imp 10617 10631
imp 10632 6
imp 10633 6
imp 10593 10634
imp 10635 6
imp 10636 6
imp 10572 10637
imp 10638 6
imp 10639 6
imp 10527 10640
imp 10641 6
imp 10642 6
all 10643
imp 10644 6
imp 10645 6
all 10646
imp 10647 6
imp 10648 6
all 10649
imp 10650 6
imp 10651 6
all 10652
imp 10653 6
imp 3373 1336
all 10655
all 10656
imp 3373 1375
all 10658
all 10659
+ 2 220
= 30 10661
imp 1383 10662
imp 10663 1390
imp 10664 6
imp 1243 10665
imp 1183 10666
imp 4360 10667
all 10668
all 10669
all 10670
imp 10671 6
imp 10660 10672
imp 10673 6
imp 10674 6
imp 10657 10675
imp 10676 6
imp 10677 6
imp 10654 10678
imp 10679 6
imp 10680 6
all 10681
imp 10682 6
imp 10683 6
all 10684
imp 10685 6
imp 10686 6
all 10687
imp 10688 6
imp 10689 6
all 10690
imp 10691 6
imp 2567 5233
imp 2519 10693
imp 2702 10694
all 10695
all 10696
all 10697
imp 10692 10698
all 10699
all 10700
all 10701
= 3 2802
imp 10703 6
all 10704
imp 10705 6
imp 10706 641
all 10707
all 10708
all 10709
= 673 8103
imp 10711 6
all 10712
imp 10713 6
+ 8108 20
= 10 10715
imp 10716 6
all 10717
imp 10718 6
imp 10719 6
imp 10714 10720
imp 10721 6
imp 10722 6
imp 8100 10723
imp 10724 6
imp 10725 6
imp 70 10726
imp 10727 6
imp 10728 6
all 10729
imp 10730 6
imp 10731 6
all 10732
imp 10733 6
imp 10734 890
imp 10735 6
imp 10736 6
all 10737
imp 10738 6
imp 10739 6
all 10740
imp 10741 6
imp 10742 6
all 10743
imp 10744 6
imp 10745 6
all 10746
imp 10747 6
imp 10748 6
all 10749
imp 10750 6
imp 664 10751
imp 336 10752
all 10753
all 10754
imp 10734 953
imp 10756 6
imp 10757 6
all 10758
imp 10759 6
imp 10760 6
all 10761
imp 10762 6
imp 10763 6
all 10764
imp 10765 6
imp 10766 6
all 10767
imp 10768 6
imp 10769 6
all 10770
imp 10771 6
imp 926 10772
imp 336 10773
all 10774
all 10775
= 983 3302
imp 10777 6
all 10778
imp 10779 6
+ 3307 377
= 10 10781
imp 10782 6
all 10783
imp 10784 6
imp 10785 6
imp 10780 10786
imp 10787 6
imp 10788 6
imp 3299 10789
imp 10790 6
imp 10791 6
imp 70 10792
imp 10793 6
imp 10794 6
all 10795
imp 10796 6
imp 10797 6
all 10798
imp 10799 6
= 1012 2802
imp 10801 6
all 10802
imp 10803 6
imp 10804 1248
all 10805
all 10806
all 10807
imp 10808 6
imp 10800 10809
imp 10810 6
imp 10811 6
imp 10776 10812
imp 10813 6
imp 10814 6
imp 10755 10815
imp 10816 6
imp 10817 6
imp 10710 10818
imp 10819 6
imp 10820 6
all 10821
imp 10822 6
imp 10823 6
all 10824
imp 10825 6
imp 10826 6
all 10827
imp 10828 6
imp 10829 6
all 10830
imp 10831 6
imp 3845 1336
all 10833
all 10834
imp 3845 1375
all 10836
all 10837
imp 4816 1394
all 10839
all 10840
all 10841
imp 10842 6
imp 10838 10843
imp 10844 6
imp 10845 6
imp 10835 10846
imp 10847 6
imp 10848 6
imp 10832 10849
imp 10850 6
imp 10851 6
all 10852
imp 10853 6
imp 10854 6
all 10855
imp 10856 6
imp 10857 6
all 10858
imp 10859 6
imp 10860 6
all 10861
imp 10862 6
imp 2919 2574
all 10864
all 10865
all 10866
imp 10863 10867
all 10868
all 10869
all 10870
all 10871
spec 2584 708 2786
spec 10872 117 10873
spec 10702 20 10874
spec 10519 13 10875
spec 10249 40 10876
spec 9994 33 10877
mp 9740 10878 2786
mp 2749 9679 10879
mp 8038 9409 10880
spec 7688 0 10881
spec 7598 10 10882
spec 7593 30 10883
spec 7589 2 10884
mp 6231 10885 2786
mp 6285 10886 2786
mp 6344 10887 2786
mp 6348 7586 10888
intro 10889
mp 6351 7585 10890
intro 10891
mp 6354 7584 10892
intro 10893
mp 6357 7583 10894
intro 10895
mp 7581 7582 10896
intro 10897
mp 7532 7533 10898
intro 10899
mp 7493 2786 10900
intro 10901
gen 10902
mp 7288 7308 10903
intro 10904
dne 10905
mp 7286 2786 10906
intro 10907
gen 10908
mp 6995 7168 10909
intro 10910
dne 10911
mp 6920 2786 10912
intro 10913
gen 10914
mp 6464 6750 10915
intro 10916
dne 10917
gen 10918
mp 6367 6372 10919
intro 10920
mp 6370 6371 10921
intro 10922
mp 6099 6100 10923
intro 10924
mp 5755 5756 10925
intro 10926
mp 5524 5525 10927
intro 10928
mp 5298 5299 10929
intro 10930
mp 5170 2786 10931
intro 10932
gen 10933
mp 2772 2786 10934
intro 10935
dne 10936
mp 4714 2786 10937
intro 10938
gen 10939
mp 2775 2786 10940
intro 10941
dne 10942
mp 4248 2786 10943
intro 10944
gen 10945
mp 2778 2786 10946
intro 10947
dne 10948
mp 3767 2786 10949
intro 10950
gen 10951
mp 2781 2786 10952
intro 10953
dne 10954
mp 3282 2786 10955
intro 10956
gen 10957
mp 2784 2788 10958
intro 10959
dne 10960
gen 10961
intro 10962
intro 10963
intro 10964
intro 10965
intro 10966
intro 10967
= 1012 71
imp 10969 6
all 10970
imp 10971 6
imp 581 1150
imp 10973 6
imp 10974 6
all 10975
imp 10976 6
imp 10977 6
all 10978
imp 10979 6
imp 10980 528
imp 10981 6
imp 10982 6
imp 193 10983
imp 10984 6
imp 10985 6
all 10986
imp 10987 6
imp 10988 6
all 10989
imp 10990 6
imp 1035 10991
all 10992
imp 10993 6
imp 1031 10994
imp 10995 6
imp 10996 6
imp 159 10997
imp 10998 6
imp 10999 6
all 11000
imp 11001 6
imp 11002 6
all 11003
imp 11004 6
* 115 326
s 11006
= 12 11007
imp 11008 6
all 11009
imp 11010 6
* 2 11007
+ 11012 10
= 249 11013
imp 11014 6
all 11015
imp 11016 6
imp 11017 6
imp 11011 11018
imp 11019 6
imp 11020 1150
imp 11021 6
imp 11022 6
all 11023
imp 11024 6
imp 11025 6
all 11026
imp 11027 6
imp 11028 528
imp 11029 6
imp 11030 6
imp 193 11031
imp 11032 6
imp 11033 6
all 11034
imp 11035 6
imp 11036 6
all 11037
imp 11038 6
imp 1035 11039
all 11040
imp 11041 6
imp 1195 11042
imp 11043 6
imp 11044 6
imp 159 11045
imp 11046 6
imp 11047 6
all 11048
imp 11049 6
imp 11050 6
all 11051
imp 11052 6
+ 2 117
= 30 11054
imp 1383 11055
imp 11056 1390
imp 11057 6
imp 11053 11058
imp 11005 11059
imp 10972 11060
all 11061
all 11062
all 11063
= 1012 258
imp 11065 6
all 11066
imp 11067 6
+ 2 177
= 30 11069
imp 1383 11070
imp 11071 1390
imp 11072 6
imp 2485 11073
imp 2437 11074
imp 11068 11075
all 11076
all 11077
all 11078
= 1012 326
imp 11080 6
all 11081
imp 11082 6
imp 1031 9431
imp 11084 6
imp 11085 6
imp 159 11086
imp 11087 6
imp 11088 6
all 11089
imp 11090 6
imp 11091 6
all 11092
imp 11093 6
imp 1195 10994
imp 11095 6
imp 11096 6
imp 159 11097
imp 11098 6
imp 11099 6
all 11100
imp 11101 6
imp 11102 6
all 11103
imp 11104 6
+ 2 71
= 30 11106
imp 1383 11107
imp 11108 1390
imp 11109 6
imp 11105 11110
imp 11094 11111
imp 11083 11112
all 11113
all 11114
all 11115
intro 2786
mp 1398 2786 2786
intro 11118
intro 11119
mp 1400 2786 11120
intro 11121
dne 11122
mp 1398 11117 11123
intro 11124
mp 1378 2786 2786
intro 11126
intro 11127
mp 1400 2786 11128
intro 11129
dne 11130
mp 1378 11125 11131
intro 11132
mp 1401 2786 2786
intro 11134
intro 11135
mp 1403 2786 11136
intro 11137
dne 11138
mp 1401 11133 11139
intro 11140
mp 1339 2786 2786
intro 11142
intro 11143
mp 1403 2786 11144
intro 11145
dne 11146
mp 1339 11141 11147
intro 11148
mp 1404 2786 2786
intro 11150
intro 11151
mp 1406 2786 11152
intro 11153
dne 11154
mp 1404 11149 11155
intro 11156
mp 1276 2786 2786
intro 11158
intro 11159
mp 1406 2786 11160
intro 11161
dne 11162
mp 1276 11157 11163
intro 11164
mp 1407 11165 2786
mp 1398 2786 11166
intro 11167
gen 11168
mp 1409 2786 11169
intro 11170
dne 11171
mp 11116 2786 11172
intro 11173
gen 11174
mp 1412 2786 11175
intro 11176
dne 11177
mp 11079 2786 11178
intro 11179
gen 11180
mp 1415 2786 11181
intro 11182
dne 11183
mp 11064 2786 11184
intro 11185
gen 11186
mp 1418 2786 11187
intro 11188
dne 11189
intro 11190
gen 11191
gen 11192
gen 11193
gen 11194
gen 11195
gen 11196
mp 2585 10968 11197
intro 11198
mp 2504 11199 11117
intro 11200
mp 2422 11201 11117
intro 11202
mp 1700 11203 11117
intro 11204
mp 1623 11205 11117
intro 11206
mp 1436 11207 11117"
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
