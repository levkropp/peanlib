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
v n8
= 12 66
v n7
= 2 68
imp 67 69
imp 67 8
= 2 0
imp 71 72
imp 73 8
imp 70 74
imp 75 8
+ 12 4
s 77
+ 78 2
s 23
* 80 25
s 81
= 79 82
imp 83 8
all 84
imp 85 8
* 2 82
+ 87 77
= 44 88
imp 89 8
all 90
imp 91 8
imp 92 8
imp 86 93
imp 94 8
imp 95 8
imp 76 96
imp 97 8
imp 98 8
imp 65 99
imp 100 8
imp 101 8
all 102
imp 103 8
imp 104 8
all 105
imp 106 8
imp 48 107
all 108
imp 109 8
imp 41 110
imp 111 8
imp 112 8
imp 21 113
imp 114 8
imp 115 8
all 116
imp 117 8
imp 118 8
all 119
imp 120 8
imp 121 8
all 122
imp 123 8
all 124
all 125
all 126"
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
v n6
= 17 258
= 1 248
imp 259 260
imp 259 89
imp 262 191
imp 263 89
imp 261 264
imp 265 89
s 18
+ 267 1
s 241
* 269 127
s 270
= 268 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 18
= 248 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
imp 284 89
imp 266 285
imp 286 89
imp 287 89
imp 257 288
imp 289 89
imp 290 89
all 291
imp 292 89
imp 293 89
all 294
imp 295 89
imp 240 296
all 297
imp 298 89
imp 236 299
imp 300 89
imp 301 89
imp 236 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
= 127 112
= 1 17
imp 313 314
imp 313 89
= 1 5
imp 316 317
imp 318 89
imp 315 319
imp 320 89
imp 321 89
all 322
imp 323 89
all 324
all 325
all 326
all 327
= 216 17
imp 329 89
all 330
imp 331 89
= 216 5
imp 333 89
all 334
imp 335 89
= 216 69
imp 337 89
all 338
imp 339 89
imp 336 340
imp 332 341
all 342
all 343
* 112 1
= 345 17
imp 346 89
all 347
imp 348 89
= 345 69
imp 350 89
all 351
imp 352 89
imp 349 353
all 354
all 355
all 356
imp 173 108
all 358
all 359
= 25 69
imp 361 89
all 362
imp 363 89
imp 336 364
all 365
all 366
= 8 112
imp 368 89
all 369
imp 370 89
= 59 17
imp 372 89
all 373
imp 374 89
imp 371 375
imp 336 376
all 377
imp 121 89
imp 378 379
imp 380 89
imp 381 89
imp 336 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
= 7 241
imp 390 89
all 391
imp 392 89
* 241 1
+ 394 5
= 395 17
imp 396 89
all 397
imp 398 89
imp 399 89
imp 393 400
imp 401 89
imp 402 89
all 403
imp 404 89
all 405
all 406
* 168 112
s 408
= 7 409
imp 410 89
all 411
imp 412 89
* 409 1
+ 414 5
= 415 127
imp 416 89
all 417
imp 418 89
imp 419 89
imp 413 420
imp 421 89
* 1 409
+ 423 5
= 127 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 413 429
imp 430 89
imp 422 431
all 432
all 433
all 434
all 435
imp 431 89
all 437
imp 438 89
all 439
all 440
all 441
imp 336 197
all 443
* 5 5
* 5 445
s 446
= 58 447
imp 448 89
all 449
imp 450 89
imp 336 451
all 452
* 112 17
* 454 59
* 148 70
= 455 456
all 457
all 458
all 459
all 460
= 216 127
imp 462 89
all 463
imp 464 89
= 8 127
imp 466 89
all 467
imp 468 89
= 59 248
imp 470 89
all 471
imp 472 89
imp 469 473
imp 336 474
all 475
= 25 112
imp 477 89
all 478
imp 479 89
= 7 17
imp 481 89
all 482
imp 483 89
* 168 248
s 485
* 486 5
* 241 248
s 488
* 489 1
s 490
= 487 491
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 484 498
imp 480 499
imp 476 500
imp 465 501
all 502
all 503
all 504
all 505
s 70
* 5 507
+ 508 1
* 17 509
s 510
s 69
* 512 507
= 511 513
all 514
all 515
all 516
= 59 112
imp 518 89
all 519
imp 520 89
imp 204 521
imp 336 522
all 523
= 7 112
imp 525 89
all 526
imp 527 89
* 6 127
s 529
* 530 1
* 243 17
s 532
= 531 533
imp 534 89
all 535
imp 536 89
imp 528 537
all 538
imp 539 89
all 540
imp 541 89
imp 524 542
imp 332 543
all 544
all 545
s 394
+ 454 5
* 547 548
+ 17 549
* 1 548
+ 551 17
* 552 241
+ 553 5
= 550 554
all 555
all 556
all 557
all 558
* 243 1
= 560 5
imp 561 89
all 562
imp 563 89
+ 248 5
= 565 250
imp 566 89
all 567
imp 568 89
imp 569 89
imp 247 570
imp 571 89
imp 564 572
imp 257 573
all 574
all 575
all 576
all 577
all 578
= 216 112
imp 580 89
all 581
imp 582 89
= 59 127
imp 584 89
all 585
imp 586 89
imp 371 587
imp 336 588
all 589
= 5 250
imp 591 89
all 592
imp 593 89
imp 594 89
imp 247 595
imp 596 89
= 169 248
imp 598 89
all 599
imp 600 89
* 168 258
s 602
= 7 603
imp 604 89
all 605
imp 606 89
v n7
* 1 603
+ 609 5
= 608 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 607 615
imp 616 89
= 112 610
imp 618 89
all 619
imp 620 89
imp 621 89
imp 607 622
imp 623 89
imp 617 624
imp 601 625
all 626
all 627
imp 628 89
imp 597 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 371 634
imp 590 635
imp 583 636
all 637
all 638
all 639
all 640
imp 431 469
all 642
all 643
all 644
all 645
imp 200 484
all 647
all 648
s 127
+ 650 1
s 248
= 651 652
imp 653 89
all 654
imp 655 89
* 650 5
+ 657 112
= 658 248
* 650 1
+ 660 17
= 661 248
imp 662 204
imp 659 663
imp 656 664
all 665
all 666
all 667
all 668
all 669
all 670
= 169 241
imp 672 89
all 673
imp 674 89
+ 394 17
= 676 127
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
= 395 127
imp 684 89
all 685
imp 686 89
imp 687 89
imp 393 688
imp 689 89
imp 690 104
imp 683 691
all 692
all 693
all 694
all 695
imp 431 422
all 697
all 698
all 699
all 700
= 7 243
imp 702 89
all 703
imp 704 89
+ 249 5
= 248 706
imp 707 89
all 708
imp 709 89
imp 710 89
imp 705 711
imp 712 89
imp 713 104
imp 257 714
all 715
all 716
all 717
all 718
all 719
= 128 5
imp 721 89
all 722
imp 723 89
* 168 127
s 725
= 7 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 5
= 112 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
imp 617 739
imp 601 740
all 741
all 742
imp 743 89
all 744
imp 745 89
imp 724 746
imp 378 747
imp 336 748
all 749
all 750
all 751
all 752
+ 241 1
s 657
= 754 755
imp 756 89
all 757
imp 758 89
* 1 755
+ 760 112
= 17 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 759 766
imp 767 89
= 169 258
imp 769 89
all 770
imp 771 89
* 168 608
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n8
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 431
imp 772 789
all 790
all 791
imp 792 89
imp 768 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
all 801
all 802
all 803
all 804
* 652 5
s 806
= 651 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 127
= 17 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 7 258
imp 821 89
all 822
imp 823 89
v n9
= 17 825
= 1 779
imp 826 827
imp 826 89
imp 829 191
imp 830 89
imp 828 831
imp 832 89
imp 833 285
imp 834 89
imp 835 89
imp 257 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 824 844
all 845
imp 846 89
imp 820 847
imp 848 89
imp 849 89
imp 236 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
= 17 127
= 1 112
imp 859 860
imp 859 89
imp 862 191
imp 863 89
imp 861 864
imp 865 89
+ 127 112
s 867
+ 868 1
s 652
* 870 5
s 871
= 869 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 867
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
s 258
= 7 886
imp 887 89
all 888
imp 889 89
imp 890 844
all 891
imp 892 89
imp 885 893
imp 894 89
imp 895 89
imp 236 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 866 904
imp 858 905
all 906
all 907
all 908
all 909
all 910
= 7 248
imp 912 89
all 913
imp 914 89
= 17 779
= 1 608
imp 916 917
imp 916 89
imp 919 191
imp 920 89
imp 918 921
imp 922 89
imp 923 285
imp 924 89
imp 925 89
imp 257 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 915 934
all 935
imp 936 89
imp 768 937
imp 938 89
imp 939 89
imp 236 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
s 650
* 952 5
s 953
= 754 954
imp 955 89
all 956
imp 957 89
* 1 954
+ 959 112
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 958 965
imp 966 89
= 7 652
imp 968 89
all 969
imp 970 89
imp 971 934
all 972
imp 973 89
imp 967 974
imp 975 89
imp 976 89
imp 236 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 951 988
all 989
= 754 223
imp 991 89
all 992
imp 993 89
+ 228 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 1001 89
= 17 608
= 1 258
imp 1003 1004
imp 1003 89
imp 1006 191
imp 1007 89
imp 1005 1008
imp 1009 89
imp 1010 285
imp 1011 89
imp 1012 89
imp 257 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 240 1021
all 1022
imp 1023 89
imp 1002 1024
imp 1025 89
imp 1026 89
imp 236 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
ind 951
hyp
spec 1036 0 1040
imp 1003 260
imp 1042 1008
imp 1043 89
imp 1044 285
imp 1045 89
imp 1046 89
imp 257 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 240 1055
all 1056
imp 1057 89
imp 236 1058
imp 1059 89
imp 1060 89
imp 236 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
spec 311 5 1040
spec 1069 1 1070
mp 310 1041 1071
intro 1072
mp 1038 1039 1073
= 754 872
imp 1075 89
all 1076
imp 1077 89
+ 877 112
= 17 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 1086 893
imp 1087 89
imp 1088 89
imp 236 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 866 89
all 1101
= 112 248
= 1 127
imp 1103 1104
imp 1103 89
imp 1106 317
imp 1107 89
imp 1105 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
= 127 258
imp 1114 314
imp 1114 89
imp 1116 317
imp 1117 89
imp 1115 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
all 1123
= 248 112
imp 1125 314
imp 1125 89
imp 1127 317
imp 1128 89
imp 1126 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
all 1134
all 1135
spec 327 5 1040
spec 1136 112 1137
spec 1124 17 1138
spec 1113 0 1139
s 886
* 1141 5
s 1142
= 754 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 112
= 17 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
s 608
= 7 1157
imp 1158 89
all 1159
imp 1160 89
v n10
= 17 1162
= 1 825
imp 1163 1164
imp 1163 89
imp 1166 191
imp 1167 89
imp 1165 1168
imp 1169 89
imp 1170 285
imp 1171 89
imp 1172 89
imp 257 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1161 1181
all 1182
imp 1183 89
imp 1156 1184
imp 1185 89
imp 1186 89
imp 236 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
spec 1196 8 1040
+ 652 1
* 886 5
s 1201
= 1200 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 248
= 17 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
= 7 608
imp 1216 89
all 1217
imp 1218 89
imp 1219 1181
all 1220
imp 1221 89
imp 1215 1222
imp 1223 89
imp 1224 89
imp 236 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1106 191
imp 1234 89
imp 1105 1235
imp 1236 89
+ 248 112
s 1238
+ 1239 1
= 1240 1143
imp 1241 89
all 1242
imp 1243 89
+ 1148 1238
= 17 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1244 1250
imp 1251 89
imp 1252 1184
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
imp 1237 1263
imp 1233 1264
* 1157 5
s 1266
= 651 1267
imp 1268 89
all 1269
imp 1270 89
* 1 1267
+ 1272 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1271 1278
imp 1279 89
= 7 779
imp 1281 89
all 1282
imp 1283 89
v n11
= 17 1285
= 1 1162
imp 1286 1287
imp 1286 89
imp 1289 191
imp 1290 89
imp 1288 1291
imp 1292 89
imp 1293 285
imp 1294 89
imp 1295 89
imp 257 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1284 1304
all 1305
imp 1306 89
imp 1280 1307
imp 1308 89
imp 1309 89
imp 236 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1114 260
imp 1116 191
imp 1320 89
imp 1319 1321
imp 1322 89
s 1157
* 1324 5
s 1325
= 869 1326
imp 1327 89
all 1328
imp 1329 89
* 1 1326
+ 1331 867
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1330 1337
imp 1338 89
s 779
= 7 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 1304
all 1345
imp 1346 89
imp 1339 1347
imp 1348 89
imp 1349 89
imp 236 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1323 1358
imp 1318 1359
all 1360
v n12
= 17 1362
= 1 1285
imp 1363 1364
imp 1363 89
imp 1366 191
imp 1367 89
imp 1365 1368
imp 1369 89
imp 1370 285
imp 1371 89
imp 1372 89
imp 257 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 824 1381
all 1382
imp 1383 89
imp 820 1384
imp 1385 89
imp 1386 89
imp 236 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 890 1381
all 1396
imp 1397 89
imp 885 1398
imp 1399 89
imp 1400 89
imp 236 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1010 1409
imp 1395 1410
all 1411
all 1412
v n13
= 17 1414
imp 1415 827
imp 1415 89
imp 1417 191
imp 1418 89
imp 1416 1419
imp 1420 89
imp 1421 285
imp 1422 89
imp 1423 89
imp 257 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 824 1432
all 1433
imp 1434 89
imp 820 1435
imp 1436 89
imp 1437 89
imp 236 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 916 860
imp 1447 921
imp 1448 89
imp 890 1432
all 1450
imp 1451 89
imp 885 1452
imp 1453 89
imp 1454 89
imp 236 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1449 1463
imp 1446 1464
all 1465
all 1466
all 1467
spec 910 127 1040
spec 1468 112 1469
spec 1413 17 1470
spec 1361 5 1471
spec 1265 1 1472
mp 858 1473 1040
mp 866 1474 1040
mp 904 1199 1475
intro 1476
mp 1198 1040 1477
intro 1478
gen 1479
mp 1102 1140 1480
intro 1481
dne 1482
mp 1100 1040 1483
intro 1484
gen 1485
mp 950 1040 1486
intro 1487
dne 1488
intro 1489
gen 1490
mp 990 1074 1491
gen 1492
gen 1493
intro 1494
+ 248 127
s 1496
+ 1497 1
= 1498 1143
imp 1499 89
all 1500
imp 1501 89
+ 1148 1496
= 17 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1502 1508
imp 1509 89
imp 1510 1184
imp 1511 89
imp 1512 89
imp 236 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
+ 258 248
s 1522
+ 1523 1
= 1524 1326
imp 1525 89
all 1526
imp 1527 89
+ 1331 1522
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1528 1534
imp 1535 89
imp 1536 1347
imp 1537 89
imp 1538 89
imp 236 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
s 825
= 169 1548
imp 1549 89
all 1550
imp 1551 89
= 7 486
imp 1553 89
all 1554
imp 1555 89
* 1 486
+ 1557 5
= 258 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1565 431
imp 1552 1566
all 1567
all 1568
imp 1569 89
imp 1536 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
s 1340
* 1578 5
s 1579
= 754 1580
imp 1581 89
all 1582
imp 1583 89
* 1 1580
+ 1585 112
= 17 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
s 1162
= 169 1594
imp 1595 89
all 1596
imp 1597 89
imp 617 431
imp 1598 1599
all 1600
all 1601
imp 1602 89
imp 1593 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
+ 112 17
= 825 781
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 778 1617
imp 1618 89
imp 1619 431
imp 772 1620
all 1621
all 1622
imp 1623 89
imp 768 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
all 1632
all 1633
spec 804 5 1040
spec 1634 1 1635
spec 802 650 1636
spec 1611 1612 1637
+ 608 258
s 1639
+ 1640 1
= 1641 1580
imp 1642 89
all 1643
imp 1644 89
+ 1585 1639
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
= 7 1548
imp 1654 89
all 1655
imp 1656 89
imp 1657 1381
all 1658
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 89
imp 236 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
+ 779 608
s 1672
+ 1673 1
s 1548
* 1675 5
s 1676
= 1674 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 1672
= 17 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
= 7 1594
imp 1691 89
all 1692
imp 1693 89
= 1 1362
imp 1415 1695
imp 1696 1419
imp 1697 89
imp 1698 285
imp 1699 89
imp 1700 89
imp 257 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1694 1709
all 1710
imp 1711 89
imp 1690 1712
imp 1713 89
imp 1714 89
imp 236 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
= 112 229
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 227 1728
imp 1729 89
= 112 1646
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1645 1735
imp 1736 89
= 258 250
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 247 1742
imp 1743 89
= 258 277
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 275 1749
imp 1750 89
imp 1751 89
imp 1370 1752
imp 1753 89
imp 1754 89
imp 1744 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1657 1763
all 1764
imp 1765 89
imp 1737 1766
imp 1767 89
imp 1768 89
imp 1730 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
spec 1721 5 1040
spec 1772 1 1040
* 51 112
s 1777
= 216 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 0
= 127 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
= 216 1157
imp 1792 89
all 1793
imp 1794 89
= 216 1340
imp 1796 89
all 1797
imp 1798 89
* 51 127
s 1800
= 7 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 5
= 248 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
* 51 17
s 1815
= 7 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 5
= 112 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
imp 1814 1829
imp 1799 1830
spec 1568 0 1040
spec 1831 0 1832
spec 220 258 1040
mp 1795 1833 1834
mp 1791 1835 1040
mp 236 1040 1836
mp 1536 1040 1040
imp 917 89
* 241 258
s 1840
= 169 1841
imp 1842 89
all 1843
imp 1844 89
* 1 1841
+ 1846 17
= 608 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1845 1852
imp 1853 89
* 269 258
s 1855
= 268 1856
imp 1857 89
all 1858
imp 1859 89
* 1 1856
+ 1861 18
= 608 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1860 1867
imp 1868 89
imp 1869 89
imp 1293 1870
imp 1871 89
imp 1872 89
imp 1854 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
= 7 825
imp 1881 89
all 1882
imp 1883 89
* 241 608
s 1885
= 169 1886
imp 1887 89
all 1888
imp 1889 89
* 1 1886
+ 1891 17
= 779 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
* 269 608
s 1900
= 268 1901
imp 1902 89
all 1903
imp 1904 89
* 1 1901
+ 1906 18
= 779 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1905 1912
imp 1913 89
imp 1914 89
imp 1370 1915
imp 1916 89
imp 1917 89
imp 1899 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1884 1926
spec 1927 1 1040
mp 1284 1928 1040
* 650 248
s 1930
= 169 1931
imp 1932 89
all 1933
imp 1934 89
* 1 1931
+ 1936 17
= 258 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1935 1942
imp 1943 89
= 112 1362
imp 1945 1364
imp 1945 89
imp 1947 191
imp 1948 89
imp 1946 1949
imp 1950 89
* 952 248
s 1952
= 268 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 18
= 258 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
imp 1966 89
imp 1951 1967
imp 1968 89
imp 1969 89
imp 1944 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
* 652 258
s 1979
= 169 1980
imp 1981 89
all 1982
imp 1983 89
* 1 1980
+ 1985 17
= 608 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1984 1991
imp 1992 89
= 127 1414
imp 1994 1695
imp 1994 89
imp 1996 191
imp 1997 89
imp 1995 1998
imp 1999 89
* 870 258
s 2001
= 268 2002
imp 2003 89
all 2004
imp 2005 89
* 1 2002
+ 2007 18
= 608 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
imp 2015 89
imp 2000 2016
imp 2017 89
imp 2018 89
imp 1993 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
= 754 1931
imp 2028 89
all 2029
imp 2030 89
+ 1936 112
= 258 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
s 135
+ 2040 1
= 2041 1953
imp 2042 89
all 2043
imp 2044 89
+ 1958 135
= 258 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2045 2051
imp 2052 89
imp 2053 89
imp 1951 2054
imp 2055 89
imp 2056 89
imp 2039 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
spec 2025 5 1040
spec 2060 1 1040
= 754 1594
imp 2065 89
all 2066
imp 2067 89
s 1285
= 651 2069
imp 2070 89
all 2071
imp 2072 89
* 650 608
s 2074
= 7 2075
imp 2076 89
all 2077
imp 2078 89
* 1 2075
+ 2080 5
= 779 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2079 2086
imp 2087 89
= 7 1931
imp 2089 89
all 2090
imp 2091 89
+ 1936 5
= 258 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 2088 2100
imp 2073 2101
s 1362
= 169 2103
imp 2104 89
all 2105
imp 2106 89
* 168 779
s 2108
= 7 2109
imp 2110 89
all 2111
imp 2112 89
* 1 2109
+ 2114 5
= 825 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
imp 2122 617
imp 2107 2123
all 2124
spec 2125 17 1040
spec 2102 5 2126
mp 2068 2127 1040
mp 1854 2128 1040
mp 257 1040 2129
mp 1293 1040 1040
+ 269 1
= 2132 1594
imp 2133 89
all 2134
imp 2135 89
+ 952 1
= 2137 2069
imp 2138 89
all 2139
imp 2140 89
* 952 608
s 2142
= 7 2143
imp 2144 89
all 2145
imp 2146 89
* 1 2143
+ 2148 5
= 779 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2147 2154
imp 2155 89
= 7 1953
imp 2157 89
all 2158
imp 2159 89
+ 1958 5
= 258 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 2156 2168
imp 2141 2169
spec 2125 168 1040
spec 2170 8 2171
= 754 1162
imp 2173 89
all 2174
imp 2175 89
= 651 5
imp 2177 89
all 2178
imp 2179 89
= 2137 6
imp 2181 89
all 2182
imp 2183 89
imp 2180 2184
spec 175 168 1040
spec 2185 825 2186
mp 2176 2187 1040
mp 2136 2172 2188
mp 1869 2189 1040
mp 284 2131 2190
intro 2191
mp 1295 2130 2192
intro 2193
mp 1298 2064 2194
intro 2195
mp 2062 2063 2196
intro 2197
intro 2198
mp 1869 1040 1040
intro 2200
intro 2201
mp 1871 1040 2202
intro 2203
dne 2204
mp 1869 2199 2205
intro 2206
intro 2131
intro 2208
mp 1871 1040 2209
intro 2210
dne 2211
mp 1293 2207 2212
intro 2213
mp 1872 1040 1040
intro 2215
intro 2216
mp 1874 1040 2217
intro 2218
dne 2219
mp 1872 2214 2220
intro 2221
mp 1854 1040 1040
intro 2223
intro 2224
mp 1874 1040 2225
intro 2226
dne 2227
mp 1854 2222 2228
intro 2229
mp 1875 2230 1040
mp 2027 1040 2231
intro 2232
gen 2233
mp 1877 1040 2234
intro 2235
dne 2236
mp 1978 1040 2237
intro 2238
gen 2239
mp 1880 1929 2240
intro 2241
dne 2242
intro 2243
= 8 779
imp 2245 89
all 2246
imp 2247 89
spec 210 1 1040
spec 209 608 2249
spec 359 1 1040
spec 358 608 2251
mp 1344 2252 1040
mp 2248 2250 2253
mp 1839 2254 1040
mp 1284 2244 2255
mp 1304 1040 2256
intro 2257
= 169 489
imp 2259 89
all 2260
imp 2261 89
* 1 489
+ 2263 17
= 258 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2262 2269
imp 2270 89
* 269 248
s 2272
= 268 2273
imp 2274 89
all 2275
imp 2276 89
* 1 2273
+ 2278 18
= 258 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2277 2284
imp 2285 89
imp 2286 89
imp 1370 2287
imp 2288 89
imp 2289 89
imp 2271 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
refl 1
law 2299
subst 317 1 608 1040 2300
+ 1340 1
* 1548 112
s 2303
= 2302 2304
imp 2305 89
all 2306
imp 2307 89
* 1 2304
+ 2309 779
= 127 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2308 2315
imp 2316 89
= 779 1162
imp 2318 1164
imp 2318 89
imp 2320 191
imp 2321 89
imp 2319 2322
imp 2323 89
+ 779 5
s 2325
+ 2326 1
* 1675 112
s 2328
= 2327 2329
imp 2330 89
all 2331
imp 2332 89
* 1 2329
+ 2334 2325
= 127 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2333 2340
imp 2341 89
imp 2342 89
imp 2324 2343
imp 2344 89
imp 2345 89
imp 2317 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
* 1594 127
s 2352
= 169 2353
imp 2354 89
all 2355
imp 2356 89
* 1 2353
+ 2358 17
= 248 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2357 2364
imp 2365 89
= 825 1285
imp 2367 1287
imp 2367 89
imp 2369 191
imp 2370 89
imp 2368 2371
imp 2372 89
s 1594
* 2374 127
s 2375
= 268 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 18
= 248 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
imp 2389 89
imp 2373 2390
imp 2391 89
imp 2392 89
imp 2366 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
spec 2399 258 1040
+ 1157 1
* 1340 17
s 2402
= 2401 2403
imp 2404 89
all 2405
imp 2406 89
* 1 2403
+ 2408 608
= 112 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
= 608 825
= 248 779
imp 2417 2418
imp 2417 89
= 248 0
imp 2420 2421
imp 2422 89
imp 2419 2423
imp 2424 89
* 1578 17
s 2426
= 1641 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 1639
= 112 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
imp 2440 89
imp 2425 2441
imp 2442 89
imp 2443 89
imp 2416 2444
imp 2445 89
spec 2349 248 1040
* 1340 127
s 2448
= 2401 2449
imp 2450 89
all 2451
imp 2452 89
* 1 2449
+ 2454 608
= 248 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2453 2460
imp 2461 89
= 2302 1340
imp 2463 89
all 2464
imp 2465 89
+ 1548 1
= 2467 1548
imp 2468 89
all 2469
imp 2470 89
* 1548 248
s 2472
= 7 2473
imp 2474 89
all 2475
imp 2476 89
* 1 2473
+ 2478 5
= 258 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2477 2484
imp 2485 89
= 7 2304
imp 2487 89
all 2488
imp 2489 89
+ 2309 5
= 127 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2497 89
imp 2486 2498
imp 2471 2499
= 248 732
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 730 2505
imp 2506 89
imp 617 2507
imp 1598 2508
all 2509
spec 2510 608 1040
spec 2500 258 2511
spec 92 1157 1040
mp 2466 2512 2513
mp 2462 2514 1040
mp 2416 1040 2515
mp 2425 1040 1040
mp 2440 2517 1040
intro 2518
mp 2443 2516 2519
intro 2520
mp 2446 2447 2521
intro 2522
mp 2351 2400 2523
intro 2524
subst 2298 608 1 2301 2525
mp 1304 1040 2526
intro 2527
mp 1839 2258 2528
intro 2529
dne 2530
intro 2531
gen 2532
mp 1346 1838 2533
intro 2534
mp 1538 1837 2535
intro 2536
mp 1541 1776 2537
intro 2538
mp 1774 1775 2539
intro 2540
intro 2541
mp 1569 1040 1040
intro 2543
intro 2544
mp 1571 1040 2545
intro 2546
dne 2547
mp 1569 2542 2548
intro 2549
intro 1838
intro 2551
mp 1571 1040 2552
intro 2553
dne 2554
mp 1536 2550 2555
intro 2556
mp 1572 2557 1040
mp 1723 1040 2558
intro 2559
gen 2560
mp 1574 1040 2561
intro 2562
dne 2563
mp 1671 1040 2564
intro 2565
gen 2566
mp 1577 1638 2567
intro 2568
dne 2569
intro 2570
mp 846 1040 1040
intro 2572
intro 2573
mp 848 1040 2574
intro 2575
dne 2576
mp 846 2571 2577
intro 2578
mp 820 1040 1040
intro 2580
intro 2581
mp 848 1040 2582
intro 2583
dne 2584
mp 820 2579 2585
intro 2586
mp 849 1040 1040
intro 2588
intro 2589
mp 851 1040 2590
intro 2591
dne 2592
mp 849 2587 2593
intro 2594
mp 236 1040 1040
intro 2596
intro 2597
mp 851 1040 2598
intro 2599
dne 2600
mp 236 2595 2601
intro 2602
mp 852 2603 1040
mp 1547 1040 2604
intro 2605
gen 2606
mp 854 1040 2607
intro 2608
dne 2609
mp 1521 1040 2610
intro 2611
gen 2612
mp 857 1040 2613
intro 2614
dne 2615
intro 2616
intro 2617
gen 2618
gen 2619
gen 2620
gen 2621
gen 2622
mp 911 1495 2623
intro 2624
imp 469 375
imp 336 2626
all 2627
+ 248 17
+ 2629 1
= 2630 5
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
imp 2637 89
imp 336 2638
imp 2639 89
imp 2640 89
all 2641
+ 258 112
+ 2643 1
= 2644 5
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 378 2649
imp 2650 89
imp 2651 89
imp 336 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
spec 388 113 1040
spec 2657 5 2658
= 169 608
imp 2660 89
all 2661
imp 2662 89
imp 2122 431
imp 2663 2664
all 2665
all 2666
imp 2667 89
imp 820 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 788 739
imp 772 2677
all 2678
all 2679
imp 2680 89
all 2681
+ 248 1
= 2683 5
imp 2684 89
all 2685
imp 2686 89
= 8 248
imp 2688 89
all 2689
imp 2690 89
imp 2691 375
imp 336 2692
all 2693
+ 258 1
= 2695 5
imp 2696 89
all 2697
imp 2698 89
imp 2122 739
imp 2663 2700
all 2701
all 2702
imp 2703 89
all 2704
imp 2705 89
imp 2699 2706
imp 2694 2707
imp 336 2708
+ 608 1
= 2710 5
imp 2711 89
all 2712
imp 2713 89
* 168 825
s 2715
= 7 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 5
= 1162 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
imp 2729 739
imp 601 2730
all 2731
all 2732
imp 2733 89
all 2734
imp 2735 89
imp 2714 2736
imp 378 2737
imp 336 2738
all 2739
+ 779 1
= 2741 5
imp 2742 89
all 2743
imp 2744 89
= 1285 610
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 607 2750
imp 2751 89
imp 2752 739
imp 601 2753
all 2754
all 2755
imp 2756 89
all 2757
imp 2758 89
imp 2745 2759
imp 378 2760
imp 336 2761
all 2762
all 2763
spec 752 127 1040
spec 2764 112 2765
spec 2740 17 2766
spec 2709 1 2767
mp 336 2768 1040
mp 2628 2769 1040
= 2683 2629
imp 2771 89
all 2772
imp 2773 89
= 2695 2643
imp 2775 89
all 2776
imp 2777 89
imp 2648 2699
imp 2778 2779
= 2710 17
imp 2781 89
all 2782
imp 2783 89
imp 108 2714
imp 2784 2785
all 2786
+ 127 5
spec 125 127 1040
spec 2787 2788 2789
spec 2780 1 2790
= 2788 2788
spec 2772 5 1040
refl 2788
law 2794
mp 2792 2793 2795
intro 2796
mp 2774 2791 2797
mp 2634 2798 1040
mp 2687 2770 2799
= 169 779
imp 2801 89
all 2802
imp 2803 89
imp 2729 431
imp 2804 2805
all 2806
all 2807
imp 2808 89
imp 1215 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
* 652 112
s 2818
= 651 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 127
= 5 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
= 127 1558
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 1556 2837
imp 2838 89
= 112 1558
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 1556 2844
imp 2845 89
imp 2839 2846
imp 2663 2847
all 2848
all 2849
imp 2850 89
imp 2832 2851
imp 2852 89
imp 2853 89
all 2854
imp 2691 521
imp 336 2856
all 2857
= 8 258
imp 2859 89
all 2860
imp 2861 89
imp 2862 587
imp 336 2863
all 2864
* 886 127
s 2866
= 169 2867
imp 2868 89
all 2869
imp 2870 89
* 1 2867
+ 2872 17
= 5 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2871 2878
imp 2879 89
= 248 610
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 607 2885
imp 2886 89
imp 2887 624
imp 2804 2888
all 2889
all 2890
imp 2891 89
imp 2880 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 371 2897
imp 2865 2898
imp 583 2899
imp 371 473
imp 336 2901
all 2902
= 5 2264
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2262 2908
imp 2909 89
= 258 781
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 778 2915
imp 2916 89
= 112 781
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 778 2922
imp 2923 89
imp 2917 2924
imp 601 2925
all 2926
all 2927
imp 2928 89
imp 2910 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 469 2934
imp 2903 2935
imp 465 2936
all 2937
spec 640 1 1040
spec 639 5 2939
spec 2938 112 2940
spec 2900 17 2941
mp 332 2942 1040
mp 2858 2943 1040
= 2644 17
imp 2945 89
all 2946
imp 2947 89
= 113 2643
imp 2949 89
all 2950
imp 2951 89
+ 608 127
= 128 2953
imp 2954 89
all 2955
imp 2956 89
+ 2953 1
= 2958 5
imp 2959 89
all 2960
imp 2961 89
imp 2962 724
imp 2957 2963
= 2683 17
imp 2965 89
all 2966
imp 2967 89
imp 108 2687
imp 2968 2969
all 2970
spec 125 17 1040
spec 2971 2629 2972
spec 2964 5 2973
+ 17 248
= 2975 2629
spec 2950 248 1040
+ 1 112
= 113 2978
spec 15 17 1040
spec 2979 248 2980
mp 2976 2977 2981
intro 2982
mp 2952 2974 2983
mp 2948 2984 1040
mp 117 2944 2985
+ 886 1
= 2987 1267
imp 2988 89
all 2989
imp 2990 89
+ 1272 258
= 17 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
= 169 825
imp 3000 89
all 3001
imp 3002 89
* 168 1162
s 3004
= 7 3005
imp 3006 89
all 3007
imp 3008 89
* 1 3005
+ 3010 5
= 1285 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3009 3016
imp 3017 89
imp 3018 431
imp 3003 3019
all 3020
all 3021
imp 3022 89
imp 2999 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
spec 3029 1 1040
imp 2122 2846
imp 2663 3033
all 3034
all 3035
imp 3036 89
imp 2832 3037
imp 3038 89
spec 2812 17 1040
mp 2832 1040 1040
= 754 779
imp 3042 89
all 3043
imp 3044 89
= 7 1841
imp 3046 89
all 3047
imp 3048 89
+ 1846 5
= 248 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3049 3055
imp 3056 89
= 127 3050
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3049 3062
imp 3063 89
imp 3057 3064
imp 3045 3065
= 248 781
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 778 3071
imp 3072 89
imp 2917 3073
imp 3003 3074
all 3075
spec 3076 5 1040
spec 3066 1 3077
mp 2663 3078 1040
* 241 825
s 3080
= 7 3081
imp 3082 89
all 3083
imp 3084 89
* 1 3081
+ 3086 5
= 1162 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3085 3092
imp 3093 89
imp 3094 3057
imp 3045 3095
imp 3018 2917
imp 3003 3097
all 3098
spec 3099 5 1040
spec 3096 1 3100
mp 2663 3101 1040
mp 2122 3102 1040
mp 2839 3079 3103
intro 3104
intro 3105
gen 3106
gen 3107
mp 3036 3041 3108
intro 3109
mp 3039 3040 3110
intro 3111
mp 2814 3032 3112
intro 3113
intro 3114
mp 2850 1040 1040
intro 3116
intro 3117
mp 2852 1040 3118
intro 3119
dne 3120
mp 2850 3115 3121
intro 3122
intro 3041
intro 3124
mp 2852 1040 3125
intro 3126
dne 3127
mp 2832 3123 3128
intro 3129
mp 2853 3130 1040
mp 3031 1040 3131
intro 3132
gen 3133
mp 2855 2986 3134
intro 3135
dne 3136
mp 2817 1040 3137
intro 3138
gen 3139
mp 2682 2800 3140
intro 3141
dne 3142
intro 3143
mp 2634 1040 1040
intro 3145
intro 3146
mp 2636 1040 3147
intro 3148
dne 3149
mp 2634 3144 3150
intro 3151
mp 2628 1040 1040
intro 3153
intro 3154
mp 2636 1040 3155
intro 3156
dne 3157
mp 2628 3152 3158
intro 3159
mp 2637 1040 1040
intro 3161
intro 3162
mp 2639 1040 3163
intro 3164
dne 3165
mp 2637 3160 3166
intro 3167
mp 336 1040 1040
intro 3169
intro 3170
mp 2639 1040 3171
intro 3172
dne 3173
mp 336 3168 3174
intro 3175
mp 2640 3176 1040
mp 2676 1040 3177
intro 3178
gen 3179
mp 2642 2659 3180
intro 3181
dne 3182
gen 3183
gen 3184
gen 3185
gen 3186
mp 805 2625 3187
intro 3188
= 169 127
imp 3190 89
all 3191
imp 3192 89
imp 788 2846
imp 3193 3194
all 3195
all 3196
imp 3197 89
all 3198
imp 3199 89
imp 371 3200
all 3201
= 25 17
imp 3203 89
all 3204
imp 3205 89
spec 3201 5 1040
spec 92 5 1040
mp 3206 3207 3208
intro 3209
= 169 650
imp 3211 89
all 3212
imp 3213 89
imp 3214 3194
all 3215
all 3216
imp 3217 89
all 3218
imp 3219 89
imp 528 3220
imp 3201 3221
all 3222
= 2 17
imp 3224 89
all 3225
imp 3226 89
= 169 0
imp 3228 89
all 3229
imp 3230 89
imp 3231 740
all 3232
all 3233
imp 3234 89
all 3235
imp 3236 89
imp 3227 3237
ind 3201
= 0 424
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 413 3244
imp 3245 89
imp 1565 3246
imp 3231 3247
all 3248
all 3249
spec 3235 0 1040
= 169 17
imp 3252 89
all 3253
imp 3254 89
spec 181 5 1040
= 754 0
imp 3257 89
all 3258
imp 3259 89
= 754 5
imp 3261 89
all 3262
imp 3263 89
imp 97 3264
imp 3260 3265
= 651 17
imp 3267 89
all 3268
imp 3269 89
imp 108 2180
imp 3270 3271
all 3272
spec 125 6 1040
spec 3273 0 3274
spec 3266 5 3275
mp 3231 3276 1040
spec 97 5 1040
mp 3227 3277 3278
mp 3255 3256 3279
intro 3280
dne 3281
intro 3282
intro 3283
gen 3284
gen 3285
mp 3250 3251 3286
intro 3287
intro 3288
mp 3238 3239 3289
mp 371 1040 1040
= 169 652
imp 3292 89
all 3293
imp 3294 89
imp 2122 624
imp 3295 3296
all 3297
all 3298
imp 3299 89
all 3300
imp 3301 89
= 608 3050
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3049 3307
imp 3308 89
imp 3309 89
all 3310
imp 788 89
all 3312
imp 3313 89
= 825 424
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 413 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
all 3324
spec 441 248 1040
spec 3325 127 3326
spec 3314 5 3327
= 169 886
imp 3329 89
all 3330
imp 3331 89
imp 2729 2924
imp 3332 3333
all 3334
all 3335
imp 3336 89
all 3337
imp 3338 89
= 5 1937
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 1935 3344
imp 3345 89
imp 3073 2924
imp 772 3347
all 3348
all 3349
imp 3350 89
imp 3346 3351
imp 3352 89
imp 3353 89
all 3354
= 216 248
imp 3356 89
all 3357
imp 3358 89
= 59 258
imp 3360 89
all 3361
imp 3362 89
imp 2691 3363
imp 336 3364
all 3365
= 5 1986
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 1984 3371
imp 3372 89
= 258 2115
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 2113 3378
imp 3379 89
= 112 2115
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 2113 3385
imp 3386 89
imp 3380 3387
imp 2663 3388
all 3389
all 3390
imp 3391 89
imp 3373 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 2691 3397
imp 3366 3398
imp 3359 3399
= 216 258
imp 3401 89
all 3402
imp 3403 89
= 59 608
imp 3405 89
all 3406
imp 3407 89
imp 371 3408
imp 336 3409
all 3410
= 5 1892
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 1890 3416
imp 3417 89
= 608 2722
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 2720 3423
imp 3424 89
= 112 2722
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 2720 3430
imp 3431 89
imp 3425 3432
imp 601 3433
all 3434
all 3435
imp 3436 89
imp 3418 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 2862 3442
imp 3411 3443
imp 3404 3444
all 3445
= 779 610
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 607 3451
imp 3452 89
imp 3453 624
imp 601 3454
all 3455
all 3456
imp 3457 89
imp 597 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 371 3463
imp 590 3464
imp 583 3465
all 3466
all 3467
spec 640 5 1040
spec 3468 112 3469
spec 3446 17 3470
spec 3400 1 3471
mp 465 3472 1040
= 8 608
imp 3474 89
all 3475
imp 3476 89
imp 3477 3363
imp 336 3478
spec 3479 1 1040
mp 336 3480 1040
= 128 258
imp 3482 89
all 3483
imp 3484 89
= 25 248
imp 3486 89
all 3487
imp 3488 89
imp 2687 108
imp 3489 3490
spec 125 1 1040
spec 124 112 3492
spec 3491 248 3493
mp 469 3494 1040
mp 3485 3495 1040
mp 2862 3481 3496
intro 3497
intro 3498
gen 3499
mp 476 3473 3500
= 2710 127
imp 3502 89
all 3503
imp 3504 89
= 25 779
imp 3506 89
all 3507
imp 3508 89
imp 2745 108
imp 3509 3510
spec 124 258 3492
spec 3511 112 3512
imp 2088 2248
= 8 825
imp 3515 89
all 3516
imp 3517 89
imp 2122 3518
all 3519
= 1162 424
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 413 3525
imp 3526 89
= 8 1162
imp 3528 89
all 3529
imp 3530 89
imp 3527 3531
all 3532
all 3533
spec 645 258 1040
spec 3534 248 3535
spec 3520 17 3536
spec 3514 1 3537
mp 3309 3538 1040
mp 3477 3513 3539
mp 3505 3540 1040
mp 469 3501 3541
= 169 1157
imp 3543 89
all 3544
imp 3545 89
imp 3018 3387
imp 3546 3547
all 3548
all 3549
imp 3550 89
all 3551
imp 3552 89
spec 3551 1 1040
= 5 248
imp 3555 89
= 754 608
imp 3557 89
all 3558
imp 3559 89
* 241 779
s 3561
= 7 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 5
= 258 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
= 127 3568
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3566 3580
imp 3581 89
imp 3575 3582
imp 3560 3583
= 248 2722
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 2720 3589
imp 3590 89
imp 3425 3591
imp 2804 3592
all 3593
spec 3594 5 1040
spec 3584 1 3595
mp 772 3596 1040
* 241 1162
s 3598
= 7 3599
imp 3600 89
all 3601
imp 3602 89
* 1 3599
+ 3604 5
= 1285 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3603 3610
imp 3611 89
imp 3612 3575
imp 3560 3613
* 168 1285
s 3615
= 7 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 5
= 1362 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3629 3425
imp 2804 3630
all 3631
spec 3632 5 1040
spec 3614 1 3633
mp 772 3634 1040
mp 2729 3635 1040
mp 3073 3597 3636
intro 3637
= 25 258
imp 3639 89
all 3640
imp 3641 89
= 17 1
imp 3643 89
imp 3644 3264
imp 121 3645
spec 210 5 1040
spec 3646 248 3647
= 754 6
imp 3649 89
all 3650
imp 3651 89
imp 3652 121
spec 359 5 1040
spec 3653 248 3654
mp 3332 3655 1040
mp 3642 3648 3656
mp 3556 3657 1040
mp 772 3638 3658
mp 2924 1040 3659
intro 3660
* 6 779
s 3662
= 169 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 17
= 127 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
refl 5
law 3677
subst 314 5 248 1040 3678
* 886 825
s 3680
= 7 3681
imp 3682 89
all 3683
imp 3684 89
* 1 3681
+ 3686 5
= 1162 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3685 3692
imp 3693 89
* 1157 779
s 3695
= 7 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 5
= 127 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
= 651 3681
imp 3710 89
all 3711
imp 3712 89
+ 3686 127
= 1162 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
* 1157 1162
s 3722
= 1200 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 248
= 1285 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
= 7 3723
imp 3737 89
all 3738
imp 3739 89
+ 3728 5
= 1285 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3740 3746
imp 3747 89
= 127 1
imp 3748 3749
imp 3736 3750
* 1340 1285
s 3752
= 169 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 17
= 1362 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
= 7 3753
imp 3767 89
all 3768
imp 3769 89
+ 3758 5
= 1362 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
imp 3778 104
imp 3766 3779
all 3780
* 241 1362
s 3782
= 169 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 17
= 1414 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
= 7 3783
imp 3797 89
all 3798
imp 3799 89
+ 3788 5
= 1414 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3800 3806
imp 3807 89
imp 3808 104
imp 3796 3809
all 3810
all 3811
v n14
= 3813 250
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 247 3818
imp 3819 89
= 3813 706
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 705 3825
imp 3826 89
imp 3827 104
imp 3820 3828
all 3829
all 3830
all 3831
spec 719 825 1040
spec 3832 779 3833
spec 3812 248 3834
spec 3781 112 3835
spec 3751 1 3836
mp 3721 3837 1040
mp 3694 3838 1040
subst 3709 112 1 3839 1040
intro 3840
* 6 1162
s 3842
= 169 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 17
= 1285 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
refl 248
law 3857
subst 1004 248 5 3679 3858
subst 3856 5 248 3859 1040
mp 3694 3841 3860
subst 3676 248 5 3679 3861
mp 2924 1040 3862
intro 3863
mp 3556 3661 3864
intro 3865
dne 3866
intro 3867
intro 3868
gen 3869
gen 3870
mp 3336 3554 3871
intro 3872
intro 3873
mp 3350 1040 1040
intro 3875
intro 3876
mp 3352 1040 3877
intro 3878
dne 3879
mp 3350 3874 3880
intro 3881
mp 3346 1040 1040
intro 3883
intro 3884
mp 3352 1040 3885
intro 3886
dne 3887
mp 3346 3882 3888
intro 3889
mp 3353 3890 1040
mp 3553 1040 3891
intro 3892
gen 3893
mp 3355 3542 3894
intro 3895
dne 3896
mp 3339 1040 3897
intro 3898
gen 3899
mp 3311 3328 3900
intro 3901
dne 3902
mp 3302 1040 3903
intro 3904
gen 3905
mp 3199 3291 3906
intro 3907
dne 3908
intro 3909
= 25 168
imp 3911 89
all 3912
imp 3913 89
imp 186 108
imp 3914 3915
spec 124 193 3492
spec 3916 17 3917
spec 102 1 1040
mp 102 3918 3919
mp 528 3920 1040
mp 371 3910 3921
intro 3922
intro 3923
gen 3924
mp 3223 3290 3925
mp 3202 3210 3926
intro 3927
intro 3928
intro 3929
gen 3930
gen 3931
gen 3932
gen 3933
mp 753 3189 3934
intro 3935
+ 560 5
= 3937 248
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 705 3942
imp 3943 89
+ 560 17
= 3945 248
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 247 3950
imp 3951 89
* 1931 1
+ 3953 112
= 3954 258
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 2031 3959
imp 3960 89
+ 3953 5
= 3962 258
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 2092 3967
imp 3968 89
imp 3969 3643
imp 3961 3970
* 1980 1
+ 3972 17
= 3973 608
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 1984 3978
imp 3979 89
= 7 1980
imp 3981 89
all 3982
imp 3983 89
+ 3972 5
= 3985 608
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3984 3990
imp 3991 89
imp 3992 104
imp 3980 3993
all 3994
= 676 779
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 675 4000
imp 4001 89
= 395 779
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 393 4007
imp 4008 89
imp 4009 104
imp 4002 4010
all 4011
all 4012
spec 695 127 1040
spec 4013 408 4014
spec 3995 5 4015
spec 3971 1 4016
imp 2100 3969
* 603 1
+ 4019 5
= 4020 608
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 607 4025
imp 4026 89
imp 617 4027
all 4028
= 779 424
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 413 4034
imp 4035 89
= 415 779
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 413 4041
imp 4042 89
imp 4036 4043
all 4044
all 4045
spec 700 127 1040
spec 4046 112 4047
spec 4029 17 4048
spec 4018 5 4049
mp 257 4050 1040
mp 3952 4017 4051
spec 4018 1 4049
mp 713 4053 1040
mp 3944 4052 4054
intro 4055
intro 4056
gen 4057
gen 4058
gen 4059
gen 4060
gen 4061
mp 720 3936 4062
intro 4063
mp 413 1040 1040
intro 4065
intro 4066
mp 430 1040 4067
intro 4068
dne 4069
mp 413 1040 4070
mp 428 1040 1040
intro 4072
intro 4073
mp 430 1040 4074
intro 4075
dne 4076
spec 3947 1 1040
* 243 5
+ 4079 17
= 4080 1
refl 127
law 4082
subst 260 127 424 1040 4083
= 4080 42
= 560 249
spec 66 409 1040
spec 4086 1 4087
refl 415
law 4089
subst 4085 414 423 4088 4090
subst 4081 424 127 4084 4091
mp 416 4078 4092
intro 4093
mp 3949 1040 4094
intro 4095
gen 4096
mp 427 4077 4097
intro 4098
dne 4099
mp 419 4071 4100
intro 4101
intro 4102
gen 4103
gen 4104
gen 4105
gen 4106
mp 701 4064 4107
intro 4108
imp 662 89
all 4110
= 112 17
+ 657 17
= 658 4113
+ 1 127
= 4115 2978
imp 4116 313
+ 1 248
= 4118 13
= 248 5
imp 4119 4120
all 4121
spec 46 112 1040
spec 4122 17 4123
spec 4117 657 4124
* 652 17
+ 4126 127
= 4127 1
= 258 1
* 652 1
+ 4130 112
+ 4126 112
= 4131 4132
imp 371 3643
imp 121 4134
spec 214 5 1040
spec 4135 1 4136
= 754 652
imp 4138 89
all 4139
imp 4140 89
= 651 886
imp 4142 89
all 4143
imp 4144 89
+ 806 112
= 4146 258
+ 4130 127
= 4148 258
imp 4149 204
imp 4147 4150
imp 4145 4151
= 1200 1157
imp 4153 89
all 4154
imp 4155 89
+ 1201 127
= 4157 608
* 886 1
+ 4159 248
= 4160 608
imp 4161 204
imp 4158 4162
imp 4156 4163
all 4164
= 2987 1340
imp 4166 89
all 4167
imp 4168 89
+ 1266 248
= 4170 779
* 1157 1
+ 4172 17
= 4173 779
imp 4174 204
imp 4171 4175
imp 4169 4176
all 4177
all 4178
= 651 1548
imp 4180 89
all 4181
imp 4182 89
* 1340 5
+ 4184 112
= 4185 825
* 1340 1
+ 4187 17
= 4188 825
imp 4189 204
imp 4186 4190
imp 4183 4191
all 4192
all 4193
all 4194
= 658 1162
= 661 1162
imp 4197 204
imp 4196 4198
imp 656 4199
all 4200
all 4201
all 4202
all 4203
spec 670 248 1040
spec 4204 127 4205
spec 4195 17 4206
spec 4179 112 4207
spec 4165 1 4208
spec 4152 5 4209
mp 4141 4210 1040
mp 662 4211 1040
mp 659 4212 1040
mp 108 4137 4213
= 1200 886
imp 4215 89
all 4216
imp 4217 89
= 4127 258
= 4131 258
imp 4220 371
imp 4219 4221
imp 4218 4222
= 2987 1157
imp 4224 89
all 4225
imp 4226 89
+ 1201 248
= 4228 608
+ 4159 127
= 4230 608
imp 4231 204
imp 4229 4232
imp 4227 4233
all 4234
= 2401 1340
imp 4236 89
all 4237
imp 4238 89
+ 1266 258
= 4240 779
imp 4241 4175
imp 4239 4242
all 4243
all 4244
spec 4195 112 4206
spec 4245 17 4246
spec 4235 5 4247
spec 4223 1 4248
mp 656 4249 1040
mp 659 4250 1040
mp 662 4251 1040
mp 204 4214 4252
subst 314 5 1 4253 3678
subst 317 1 5 4254 2300
refl 4113
law 4256
subst 4133 5 1 4255 4257
= 1 4146
refl 661
law 4260
subst 4259 661 248 1040 4261
subst 4129 661 4113 4258 4262
subst 4128 248 4113 4263 1040
mp 4114 4125 4264
mp 4112 1040 4265
intro 4266
gen 4267
mp 4111 1040 4268
intro 4269
dne 4270
mp 37 1040 4271
intro 4272
gen 4273
mp 679 1040 4274
intro 4275
dne 4276
intro 4277
mp 687 1040 1040
intro 4279
intro 4280
mp 689 1040 4281
intro 4282
dne 4283
mp 687 4278 4284
intro 4285
mp 393 1040 1040
intro 4287
intro 4288
mp 689 1040 4289
intro 4290
dne 4291
mp 393 4286 4292
intro 4293
mp 690 4294 1040
intro 4295
mp 680 1040 1040
intro 4297
intro 4298
mp 682 1040 4299
intro 4300
dne 4301
mp 680 4296 4302
intro 4303
mp 675 1040 1040
intro 4305
intro 4306
mp 682 1040 4307
intro 4308
dne 4309
mp 675 4304 4310
intro 4311
mp 683 4312 1040
intro 4313
intro 4314
gen 4315
gen 4316
gen 4317
gen 4318
mp 696 4109 4319
intro 4320
s 4127
+ 4322 1
= 4323 4127
imp 4324 89
all 4325
imp 4326 89
spec 181 658 1040
+ 4146 1
= 4329 4127
imp 4330 89
all 4331
imp 4332 89
= 4323 4146
imp 4334 89
all 4335
imp 4336 89
* 886 112
+ 4338 248
s 4339
+ 4340 1
* 886 17
+ 4342 127
= 4341 4343
imp 4344 89
all 4345
imp 4346 89
+ 4343 1
= 4348 5
imp 4349 89
all 4350
imp 4351 89
= 4341 5
imp 4353 89
all 4354
imp 4355 89
imp 4352 4356
imp 4347 4357
* 1157 127
+ 4359 258
s 4360
+ 4361 1
= 4362 17
imp 4363 89
all 4364
imp 4365 89
= 4362 5
imp 4367 89
all 4368
imp 4369 89
imp 108 4370
imp 4366 4371
all 4372
s 658
spec 125 4374 1040
spec 4373 661 4375
spec 4358 658 4376
+ 4126 652
+ 4378 1
= 4379 4146
imp 4380 89
all 4381
imp 4382 89
= 4323 4378
imp 4384 89
all 4385
imp 4386 89
+ 4338 886
= 4341 4388
imp 4389 89
all 4390
imp 4391 89
+ 4388 1
= 4393 5
imp 4394 89
all 4395
imp 4396 89
imp 4397 4356
imp 4392 4398
+ 657 650
spec 4373 4400 4375
spec 4399 661 4401
+ 4126 650
+ 4403 1
= 4404 4378
imp 4405 89
all 4406
imp 4407 89
= 4323 4403
imp 4409 89
all 4410
imp 4411 89
+ 4338 652
= 4341 4413
imp 4414 89
all 4415
imp 4416 89
+ 4413 1
= 4418 5
imp 4419 89
all 4420
imp 4421 89
imp 4422 4356
imp 4417 4423
+ 657 241
spec 4373 4425 4375
spec 4424 4400 4426
= 4374 4425
= 4322 1
imp 4429 4356
spec 110 4374 1040
spec 4430 4425 4431
= 1 4403
addS 657 112
law 4434
refl 4425
law 4436
subst 4433 4425 4374 4435 4437
mp 4428 4432 4438
mp 4412 4427 4439
+ 4126 1
= 4441 4126
imp 4442 89
all 4443
imp 4444 89
+ 4338 1
= 4446 4338
imp 4447 89
all 4448
imp 4449 89
= 1200 5
imp 4451 89
all 4452
imp 4453 89
+ 4338 5
= 4418 4455
imp 4456 89
all 4457
imp 4458 89
imp 4454 4459
imp 4450 4460
+ 4359 1
= 4462 4359
imp 4463 89
all 4464
imp 4465 89
+ 4359 17
+ 4467 1
+ 4359 5
= 4468 4469
imp 4470 89
all 4471
imp 4472 89
imp 108 4473
imp 4466 4474
all 4475
* 1340 248
+ 4477 1
= 4478 112
imp 4479 89
all 4480
imp 4481 89
+ 4477 17
+ 4483 1
= 4484 135
imp 4485 89
all 4486
imp 4487 89
imp 108 4488
imp 4482 4489
all 4490
all 4491
spec 144 657 1040
spec 4492 657 4493
spec 4476 241 4494
spec 4461 650 4495
spec 92 657 1040
mp 4445 4496 4497
mp 656 4498 1040
mp 4408 4440 4499
mp 4387 4402 4500
+ 806 1
= 4502 4146
imp 4503 89
all 4504
imp 4505 89
= 4379 806
imp 4507 89
all 4508
imp 4509 89
= 4393 4342
imp 4511 89
all 4512
imp 4513 89
+ 4342 1
= 4515 5
imp 4516 89
all 4517
imp 4518 89
imp 4519 4397
imp 4514 4520
+ 4359 1157
+ 4522 1
= 4523 17
imp 4524 89
all 4525
imp 4526 89
= 4523 5
imp 4528 89
all 4529
imp 4530 89
imp 108 4531
imp 4527 4532
all 4533
spec 125 4400 1040
spec 4534 660 4535
spec 4521 661 4536
* 652 168
+ 4538 1
= 4539 806
imp 4540 89
all 4541
imp 4542 89
= 4379 4538
imp 4544 89
all 4545
imp 4546 89
* 886 241
= 4393 4548
imp 4549 89
all 4550
imp 4551 89
+ 4548 1
= 4553 5
imp 4554 89
all 4555
imp 4556 89
imp 4557 4397
imp 4552 4558
* 650 6
spec 4534 4560 4535
spec 4559 660 4561
= 4400 4560
= 4378 1
imp 4564 4397
spec 110 4400 1040
spec 4565 4560 4566
= 1 4538
mulS 650 5
law 4569
refl 4560
law 4571
subst 4568 4560 4400 4570 4572
mp 4563 4567 4573
mp 4547 4562 4574
= 1200 652
imp 4576 89
all 4577
imp 4578 89
= 2987 886
imp 4580 89
all 4581
imp 4582 89
= 4553 1201
imp 4584 89
all 4585
imp 4586 89
imp 3264 4587
imp 4583 4588
= 2401 1157
imp 4590 89
all 4591
imp 4592 89
* 1157 17
+ 4594 1
= 4595 1266
imp 4596 89
all 4597
imp 4598 89
imp 108 4599
imp 4593 4600
all 4601
= 2302 112
imp 4603 89
all 4604
imp 4605 89
+ 2402 1
= 4607 148
imp 4608 89
all 4609
imp 4610 89
imp 108 4611
imp 4606 4612
all 4613
all 4614
spec 157 650 1040
spec 4615 650 4616
spec 4602 6 4617
spec 4589 1 4618
spec 92 650 1040
mp 4579 4619 4620
mp 186 4621 1040
mp 4543 4575 4622
mp 4510 4537 4623
= 661 661
spec 4504 17 1040
mp 4625 4626 4261
intro 4627
mp 4506 4624 4628
mp 4383 4501 4629
mp 4337 4377 4630
= 661 658
= 4146 1
imp 4633 4352
spec 110 661 1040
spec 4634 658 4635
= 1 4127
refl 658
law 4638
subst 4637 658 248 1040 4639
subst 4633 248 658 4640 1040
mp 4632 4636 4641
mp 4333 4631 4642
mp 4327 4328 4643
intro 4644
imp 204 89
spec 648 1 1040
spec 647 5 4647
mp 4646 4648 1040
mp 186 4645 4649
intro 4650
dne 4651
intro 4652
intro 4653
intro 4654
gen 4655
gen 4656
gen 4657
gen 4658
gen 4659
gen 4660
mp 671 4321 4661
intro 4662
imp 317 89
spec 209 5 2249
imp 379 371
spec 206 5 1040
spec 4666 1 4667
mp 200 4668 1040
mp 204 4665 4669
imp 3643 121
spec 110 5 1040
spec 4671 1 4672
subst 317 1 5 1040 2300
mp 104 4673 4674
mp 108 1040 4675
intro 4676
mp 4664 4670 4677
intro 4678
gen 4679
gen 4680
mp 649 4663 4681
intro 4682
+ 5 423
= 4684 127
spec 3487 423 1040
* 5 243
+ 17 4687
= 4688 1
= 25 42
spec 15 5 1040
spec 4690 423 4691
subst 4689 424 127 4084 4692
mp 4685 4686 4693
intro 4694
mp 3489 1040 4695
intro 4696
gen 4697
mp 427 4077 4698
intro 4699
dne 4700
intro 4701
gen 4702
gen 4703
gen 4704
gen 4705
mp 646 4683 4706
intro 4707
= 7 127
imp 4709 89
all 4710
imp 4711 89
* 6 248
s 4713
* 4714 1
* 1931 17
s 4716
= 4715 4717
imp 4718 89
all 4719
imp 4720 89
imp 4712 4721
all 4722
imp 4723 89
all 4724
imp 204 473
imp 336 4726
all 4727
* 6 258
s 4729
* 4730 1
* 1841 17
s 4732
= 4731 4733
imp 4734 89
all 4735
imp 4736 89
imp 528 4737
all 4738
imp 4739 89
all 4740
imp 4741 89
imp 4728 4742
imp 465 4743
spec 545 17 1040
spec 4744 5 4745
mp 583 4746 1040
mp 590 4747 1040
= 5 2032
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 2031 4753
imp 4754 89
imp 788 2924
imp 772 4756
all 4757
all 4758
imp 4759 89
imp 4755 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
s 4079
* 242 248
+ 4767 17
* 4766 4768
+ 248 4769
= 4770 250
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 247 4775
imp 4776 89
* 1980 112
s 4778
* 1979 608
+ 4780 127
* 4779 4781
+ 608 4782
= 4783 610
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 607 4788
imp 4789 89
imp 617 4790
imp 601 4791
all 4792
all 4793
imp 4794 89
imp 4777 4795
imp 4796 89
s 414
* 408 127
+ 4799 5
* 4798 4800
+ 127 4801
spec 4763 4802 1040
= 25 242
imp 4804 89
all 4805
imp 4806 89
imp 121 3652
spec 175 5 1040
spec 4808 408 4809
= 128 242
imp 4811 89
all 4812
imp 4813 89
= 25 127
imp 4815 89
all 4816
imp 4817 89
= 113 248
imp 4819 89
all 4820
imp 4821 89
imp 2687 121
imp 4822 4823
= 128 17
imp 4825 89
all 4826
imp 4827 89
imp 108 724
imp 4828 4829
all 4830
spec 125 5 1040
spec 4831 112 4832
spec 4824 408 4833
mp 4818 4834 1040
+ 1800 1
= 4836 242
imp 4837 89
all 4838
imp 4839 89
= 128 1800
imp 4841 89
all 4842
imp 4843 89
* 51 248
= 2683 4845
imp 4846 89
all 4847
imp 4848 89
+ 4845 1
= 4850 5
imp 4851 89
all 4852
imp 4853 89
imp 4854 2687
imp 4849 4855
= 2695 17
imp 4857 89
all 4858
imp 4859 89
imp 108 2699
imp 4860 4861
all 4862
spec 125 112 1040
spec 4863 1777 4864
spec 4856 408 4865
= 112 1777
imp 3749 2687
spec 110 112 1040
spec 4868 1777 4869
= 1 1800
spec 56 112 1040
refl 1777
law 4873
subst 4871 1777 112 4872 4874
mp 4867 4870 4875
mp 4844 4866 4876
= 128 127
imp 4878 89
all 4879
imp 4880 89
= 216 241
imp 4882 89
all 4883
imp 4884 89
= 216 650
imp 4886 89
all 4887
imp 4888 89
= 4850 657
imp 4890 89
all 4891
imp 4892 89
imp 2687 4893
imp 4889 4894
= 216 652
imp 4896 89
all 4897
imp 4898 89
+ 1815 1
= 4900 806
imp 4901 89
all 4902
imp 4903 89
imp 108 4904
imp 4899 4905
all 4906
= 4900 148
imp 4908 89
all 4909
imp 4910 89
imp 108 4911
imp 583 4912
all 4913
all 4914
spec 157 51 1040
spec 4915 168 4916
spec 4907 112 4917
spec 4895 112 4918
spec 220 17 1040
mp 4885 4919 4920
spec 92 112 1040
mp 4881 4921 4922
mp 4840 4877 4923
mp 4814 4835 4924
mp 4807 4810 4925
mp 247 1040 4926
* 1 4800
+ 4928 127
* 4929 409
+ 4930 5
= 4802 4931
spec 4772 4929 1040
s 560
* 4934 4768
+ 248 4935
* 1 4768
+ 4937 248
* 4938 243
+ 4939 17
= 4936 4940
s 3953
* 1930 258
+ 4943 5
* 4942 4944
+ 258 4945
* 1 4944
+ 4947 258
* 4948 1931
+ 4949 5
= 4946 4950
all 4951
s 3972
* 1979 17
+ 4954 5
* 4953 4955
+ 17 4956
* 1 4955
+ 4958 17
* 4959 1980
+ 4960 5
= 4957 4961
all 4962
all 4963
spec 558 408 1040
spec 4964 127 4965
spec 4952 5 4966
spec 4941 1 4967
mp 4932 4933 4968
intro 4969
mp 4774 4927 4970
intro 4971
mp 4777 1040 4972
= 4019 4782
imp 4974 89
all 4975
imp 4976 89
* 1886 1
= 4978 5
imp 4979 89
all 4980
imp 4981 89
= 2325 1892
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 1890 4987
imp 4988 89
imp 4982 4989
imp 1899 4990
+ 4943 112
* 4717 4992
* 650 779
s 4994
= 169 4995
imp 4996 89
all 4997
imp 4998 89
* 1 4995
+ 5000 17
= 825 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 4999 5006
imp 5007 89
* 4995 1
= 5009 5
imp 5010 89
all 5011
imp 5012 89
+ 825 5
= 5014 5001
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 4999 5019
imp 5020 89
imp 5013 5021
imp 5008 5022
all 5023
= 169 3081
imp 5025 89
all 5026
imp 5027 89
+ 3086 17
= 1162 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5028 5034
imp 5035 89
* 3081 1
= 5037 5
imp 5038 89
all 5039
imp 5040 89
+ 1162 5
= 5042 5029
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5028 5047
imp 5048 89
imp 5041 5049
imp 5036 5050
all 5051
all 5052
= 1285 250
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 247 5058
imp 5059 89
+ 1285 5
= 5061 250
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 247 5066
imp 5067 89
imp 564 5068
imp 5060 5069
all 5070
all 5071
all 5072
spec 578 258 1040
spec 5073 248 5074
spec 5053 5 5075
spec 5024 1 5076
spec 4991 4993 5077
mp 617 5078 1040
= 4019 4779
imp 5080 89
all 5081
imp 5082 89
* 886 608
s 5084
* 5085 127
s 5086
= 4978 5087
imp 5088 89
all 5089
imp 5090 89
* 5087 5
= 4978 5092
imp 5093 89
all 5094
imp 5095 89
imp 5091 5096
= 5009 17
imp 5098 89
all 5099
imp 5100 89
= 5009 69
imp 5102 89
all 5103
imp 5104 89
imp 5101 5105
all 5106
spec 356 4714 1040
spec 5107 4717 5108
spec 5097 4992 5109
* 6 608
s 5111
* 5112 1
= 5113 5087
imp 5114 89
all 5115
imp 5116 89
imp 824 5117
spec 5118 5 1040
mp 601 5119 1040
mp 5083 5110 5120
mp 4977 5079 5121
intro 5122
intro 5123
gen 5124
gen 5125
mp 4794 4973 5126
intro 5127
mp 4797 4803 5128
intro 5129
mp 4765 1040 5130
intro 5131
gen 5132
mp 4725 4748 5133
intro 5134
dne 5135
intro 5136
intro 5137
intro 5138
gen 5139
gen 5140
gen 5141
gen 5142
mp 641 4708 5143
intro 5144
mp 247 1040 1040
intro 5146
intro 5147
mp 256 1040 5148
intro 5149
dne 5150
mp 247 1040 5151
mp 254 1040 1040
intro 5153
intro 5154
mp 256 1040 5155
intro 5156
dne 5157
+ 258 17
= 5159 2032
imp 5160 89
all 5161
imp 5162 89
= 3953 17
imp 5164 89
all 5165
+ 608 112
+ 1985 127
= 5167 5168
imp 5169 89
all 5170
imp 5171 89
* 8 1931
+ 5173 112
= 5159 5174
spec 5170 8 1040
* 18 1980
+ 5177 127
= 2978 5178
* 5 1931
+ 5180 112
refl 258
law 5182
subst 917 258 5181 1040 5183
* 17 1980
+ 5185 127
+ 5186 1
= 5187 5178
* 1980 5
= 1 5189
refl 3953
law 5191
subst 5190 3953 17 1040 5192
refl 17
law 5194
subst 860 17 3953 5193 5195
+ 5186 5189
= 5197 1
* 127 248
* 1 5199
* 1 248
* 5 5199
* 5 248
+ 5203 112
+ 5202 5204
+ 5 5205
+ 5201 5206
+ 5200 5207
+ 1 5208
= 1 5178
= 5178 1
+ 5202 5203
+ 5 5212
+ 5201 5213
+ 5200 5214
+ 1 5215
+ 5216 112
* 248 258
* 5 5218
* 5 258
* 17 5218
* 17 258
+ 5221 5222
+ 17 5223
+ 5220 5224
+ 5219 5225
+ 5 5226
+ 5227 127
= 5228 1
+ 5215 112
+ 1 5230
+ 5226 127
+ 5 5232
= 5233 8
= 5232 1
+ 5214 112
+ 5200 5236
+ 5225 127
+ 5219 5238
+ 5219 1
= 5239 5240
= 5238 1
+ 5213 112
+ 5201 5243
+ 5224 127
+ 5220 5245
+ 5220 1
= 5246 5247
= 5245 1
+ 5212 112
+ 5 5250
+ 5223 127
+ 17 5252
= 5253 25
+ 5223 1
+ 5222 1
+ 5221 5256
= 5255 5257
* 258 608
* 112 5259
+ 5260 5
+ 5261 1
+ 5260 8
= 5262 5263
all 5264
spec 23 5202 1040
spec 5265 5203 5266
spec 5258 112 5267
refl 5251
law 5269
subst 5254 5250 5205 5268 5270
+ 5224 1
+ 17 5255
= 5272 5273
+ 112 8
= 159 5275
all 5276
spec 23 5 1040
spec 5277 5212 5278
spec 5274 112 5279
subst 5249 5251 5206 5271 5280
refl 5244
law 5282
subst 5248 5243 5206 5281 5283
+ 5225 1
+ 5220 5272
= 5285 5286
* 17 608
+ 5288 5
+ 5289 1
+ 5288 8
= 5290 5291
all 5292
spec 23 5201 1040
spec 5293 5213 5294
spec 5287 112 5295
subst 5242 5244 5207 5284 5296
refl 5237
law 5298
subst 5241 5236 5207 5297 5299
+ 5226 1
+ 5219 5285
= 5301 5302
* 17 5259
+ 5304 5
+ 5305 1
+ 5304 8
= 5306 5307
all 5308
spec 23 5200 1040
spec 5309 5214 5310
spec 5303 112 5311
subst 5235 5237 5208 5300 5312
refl 5231
law 5314
subst 5234 5230 5208 5313 5315
+ 5227 1
+ 5 5301
= 5317 5318
spec 23 1 1040
spec 22 5215 5320
spec 5319 112 5321
subst 5229 5231 5209 5316 5322
= 5178 4115
= 5177 1
+ 5199 248
+ 51 5326
* 13 5327
+ 5 17
+ 5218 258
+ 51 5330
* 5329 5331
= 5332 1
+ 5200 5201
+ 1 5334
+ 5335 5213
+ 5219 5220
+ 5 5337
+ 5338 5224
= 5339 1
+ 5334 5213
+ 1 5341
+ 5337 5224
+ 5 5343
= 5344 8
+ 5337 1
+ 5219 5247
= 5346 5347
spec 5309 5201 5310
spec 5348 5213 5349
refl 5342
law 5351
subst 5345 5341 5215 5350 5352
+ 5338 1
+ 5 5346
= 5354 5355
spec 22 5334 5320
spec 5356 5213 5357
subst 5340 5342 5216 5353 5358
* 1 5327
* 5 5327
+ 5360 5361
* 5 5331
* 17 5331
+ 5363 5364
= 5365 1
+ 5335 5361
+ 5338 5364
= 5368 5354
= 5364 1
* 5 51
* 5 5326
+ 5371 5372
* 17 51
* 17 5330
+ 5374 5375
= 5376 1
+ 5 5372
+ 17 5375
= 5379 25
+ 5218 1
* 17 5381
+ 5221 70
= 5382 5383
* 112 8
+ 148 345
= 5385 5386
all 5387
spec 74 5 1040
spec 5388 5199 5389
spec 5384 248 5390
refl 5378
law 5392
subst 5380 5372 5212 5391 5393
+ 1 5375
= 5376 5395
spec 53 5 1040
refl 5373
law 5398
subst 5396 5371 5 5397 5399
subst 5377 5378 5213 5394 5400
* 17 216
+ 5374 70
= 5402 5403
spec 5388 51 5389
spec 5404 5326 5405
subst 5370 5373 5213 5401 5406
refl 5367
law 5408
subst 5369 5361 5213 5407 5409
+ 1 5364
= 5365 5411
= 5363 1
* 1 5326
+ 52 5414
* 5 5330
+ 5371 5416
= 5417 1
+ 1 5414
+ 5 5416
= 5420 8
* 5 5381
+ 5219 59
= 5422 5423
spec 74 1 1040
spec 73 5199 5425
spec 5424 248 5426
refl 5419
law 5428
subst 5421 5414 5334 5427 5429
+ 1 5416
= 5417 5431
spec 53 1 1040
refl 5415
law 5434
subst 5432 52 1 5433 5435
subst 5418 5419 5335 5430 5436
* 5 216
+ 5371 59
= 5438 5439
spec 73 51 5425
spec 5440 5326 5441
subst 5413 5415 5335 5437 5442
refl 5362
law 5444
subst 5412 5360 5335 5443 5445
subst 5366 5367 5336 5410 5446
* 5329 1
+ 59 70
= 5448 5449
spec 80 1 1040
spec 79 5 5451
spec 5450 5327 5452
subst 5333 5362 5336 5447 5453
subst 5333 5336 5216 5359 5454
* 13 1931
* 5329 1980
= 5457 5448
= 1980 1
+ 5326 51
+ 5330 51
= 5461 1
+ 51 248
+ 5199 5463
+ 5218 216
+ 51 5381
= 5465 5466
+ 5259 8
+ 5259 1
+ 5 5469
= 5468 5470
all 5471
spec 34 5199 1040
spec 5472 51 5473
spec 5467 248 5474
+ 248 51
+ 5199 5476
+ 258 51
+ 5218 5478
= 5479 5381
+ 1 258
= 2695 5481
spec 15 248 1040
spec 5482 51 5483
refl 5477
law 5485
subst 5480 5476 5463 5484 5486
+ 5330 1
+ 5218 2695
= 5488 5489
+ 5259 5
+ 5491 1
= 5492 5468
all 5493
spec 23 5199 1040
spec 5494 248 5495
spec 5490 51 5496
subst 5462 5477 5464 5487 5497
subst 5462 5464 5327 5475 5498
s 5326
= 1 5461
+ 5326 0
s 5502
+ 5330 0
s 5504
= 5505 193
add0 5326
law 5507
refl 5503
law 5509
subst 5506 5502 5326 5508 5510
addS 5326 0
law 5512
subst 5462 5503 5500 5511 5513
refl 5460
law 5515
subst 5501 5460 5500 5514 5516
= 1980 193
= 1979 1
+ 51 127
* 5520 248
* 5463 258
= 5522 1
+ 248 5199
spec 5482 5199 5483
+ 4845 5199
* 51 258
+ 5527 5218
+ 1 5218
= 5528 5529
spec 56 248 1040
refl 5526
law 5532
subst 5530 4845 248 5531 5533
* 5463 1
* 248 1
+ 55 5536
= 5535 5537
+ 51 5
* 5539 1
+ 55 59
= 5540 5541
all 5542
spec 80 51 1040
spec 5543 127 5544
spec 5538 248 5545
subst 5523 5526 5524 5534 5546
subst 5523 5524 5326 5525 5547
* 1 258
= 1979 5549
= 652 1
+ 127 51
= 2683 4118
spec 15 127 1040
spec 5553 51 5554
= 1 5476
= 5476 1
+ 127 0
s 5558
+ 248 0
s 5560
= 5561 193
add0 127
law 5563
refl 5559
law 5565
subst 5562 5558 127 5564 5566
addS 127 0
law 5568
subst 5557 5559 650 5567 5569
refl 5552
law 5571
subst 5556 5552 650 5570 5572
subst 5551 5552 5520 5555 5573
refl 1930
law 5575
subst 5550 650 5520 5574 5576
subst 5519 5521 5326 5548 5577
refl 1931
law 5579
subst 5518 1930 5326 5578 5580
subst 5459 5500 5460 5517 5581
subst 5459 5460 5327 5499 5582
refl 5456
law 5584
subst 5458 1931 5327 5583 5585
= 5177 1985
spec 4690 1 4691
refl 5173
law 5589
subst 5587 8 13 5588 5590
subst 5325 5456 5328 5586 5591
subst 5325 5328 5216 5455 5592
refl 5174
law 5594
subst 5324 5173 5216 5593 5595
subst 5211 5217 5209 5323 5596
subst 5210 5174 5209 5597 5595
+ 5206 5335
+ 5222 127
+ 5221 5600
+ 17 5601
+ 5602 5338
= 5603 1
+ 5201 5205
+ 5200 5605
+ 1 5606
+ 5 5607
+ 5220 5601
+ 5219 5609
+ 5 5610
+ 17 5611
= 5612 1
+ 5 5606
+ 1 5614
+ 17 5610
+ 5 5616
= 5617 8
= 5616 1
+ 5 5605
+ 5200 5620
+ 17 5609
+ 5219 5622
= 5623 5240
+ 17 5247
+ 5220 25
= 5625 5626
+ 5 113
= 5275 5628
all 5629
spec 34 5 1040
spec 5630 5201 5631
spec 5627 5205 5632
refl 5621
law 5634
subst 5624 5620 5207 5633 5635
+ 17 5240
+ 5219 25
= 5637 5638
spec 5630 5200 5631
spec 5639 5605 5640
subst 5619 5621 5208 5636 5641
refl 5615
law 5643
subst 5618 5614 5208 5642 5644
spec 5630 1 5631
spec 32 5606 5646
subst 5613 5615 5209 5645 5647
+ 5205 5335
+ 5 5649
+ 5601 5338
+ 17 5651
= 5652 25
= 5651 1
+ 5201 5204
+ 5200 5655
+ 1 5656
+ 5202 5657
+ 5220 5600
+ 5219 5659
+ 5 5660
+ 5221 5661
= 5662 1
+ 5202 5656
+ 1 5664
+ 5221 5660
+ 5 5666
= 5667 8
= 5666 1
+ 5202 5655
+ 5200 5670
+ 5221 5659
+ 5219 5672
= 5673 5240
+ 5221 5247
+ 5221 1
+ 5220 5676
= 5675 5677
+ 5260 1
+ 5 5679
= 5263 5680
all 5681
spec 34 5202 1040
spec 5682 5201 5683
spec 5678 5204 5684
refl 5671
law 5686
subst 5674 5670 5605 5685 5687
+ 5221 5240
+ 5219 5676
= 5689 5690
spec 5682 5200 5683
spec 5691 5655 5692
subst 5669 5671 5606 5688 5693
refl 5665
law 5695
subst 5668 5664 5606 5694 5696
+ 5221 8
+ 5 5676
= 5698 5699
spec 5682 1 5683
spec 5700 5656 5701
subst 5663 5665 5607 5697 5702
+ 5204 5335
+ 5202 5704
+ 5600 5338
+ 5221 5706
= 5707 5676
= 5706 1
+ 5201 112
+ 5200 5710
+ 1 5711
+ 5203 5712
+ 5220 127
+ 5219 5714
+ 5 5715
+ 5222 5716
= 5717 1
+ 5203 5711
+ 1 5719
+ 5222 5715
+ 5 5721
= 5722 8
= 5721 1
+ 5203 5710
+ 5200 5725
+ 5222 5714
+ 5219 5727
= 5728 5240
+ 5222 5247
+ 5220 5256
= 5730 5731
* 112 608
+ 5733 8
+ 5733 1
+ 5 5735
= 5734 5736
all 5737
spec 34 5203 1040
spec 5738 5201 5739
spec 5732 112 5740
refl 5726
law 5742
subst 5729 5725 5655 5741 5743
+ 5222 5240
+ 5219 5256
= 5745 5746
spec 5738 5200 5739
spec 5747 5710 5748
subst 5724 5726 5656 5744 5749
refl 5720
law 5751
subst 5723 5719 5656 5750 5752
+ 5222 8
+ 5 5256
= 5754 5755
spec 5738 1 5739
spec 5756 5711 5757
subst 5718 5720 5657 5753 5758
+ 112 5335
+ 5203 5760
+ 127 5338
+ 5222 5762
= 5763 5256
= 5762 1
+ 112 5334
+ 1 5766
+ 127 5337
+ 5 5768
= 5769 8
= 5768 1
+ 112 5201
+ 5200 5772
+ 127 5220
+ 5219 5774
= 5775 5240
= 128 4115
spec 15 112 1040
spec 5777 5201 5778
refl 5773
law 5780
subst 5776 5772 5710 5779 5781
+ 127 5240
+ 5219 128
= 5783 5784
+ 248 8
+ 5 2683
= 5786 5787
all 5788
spec 34 112 1040
spec 5789 5200 5790
spec 5785 5201 5791
subst 5771 5773 5711 5782 5792
refl 5767
law 5794
subst 5770 5766 5711 5793 5795
+ 127 8
+ 5 128
= 5797 5798
spec 5789 1 5790
spec 5799 5334 5800
subst 5765 5767 5712 5796 5801
refl 5761
law 5803
subst 5764 5760 5712 5802 5804
+ 5600 1
+ 5222 128
= 5806 5807
+ 5733 5
+ 5809 1
= 5810 5734
all 5811
spec 23 5203 1040
spec 5812 112 5813
spec 5808 5335 5814
subst 5709 5761 5713 5805 5815
subst 5709 5713 5657 5759 5816
refl 5705
law 5818
subst 5708 5704 5657 5817 5819
+ 5601 1
+ 5221 5806
= 5821 5822
spec 5265 5204 5266
spec 5823 5335 5824
subst 5654 5705 5658 5820 5825
subst 5654 5658 5607 5703 5826
refl 5650
law 5828
subst 5653 5649 5607 5827 5829
+ 5602 1
+ 17 5821
= 5831 5832
spec 5277 5205 5278
spec 5833 5335 5834
subst 5604 5650 5608 5830 5835
subst 5604 5608 5209 5648 5836
+ 5206 3953
+ 5602 5189
= 5839 5831
= 5189 1
* 5327 1
* 5331 5
= 5843 1
* 5326 1
+ 55 5845
* 5330 5
+ 222 5847
= 5848 1
+ 1 5845
+ 5 5847
= 5851 8
= 5847 1
* 5199 1
+ 5854 5536
* 5218 5
* 258 5
+ 5856 5857
= 5858 1
+ 5200 5536
+ 5219 5857
= 5861 5240
* 258 1
= 5863 5549
spec 66 248 1040
spec 5864 1 5865
refl 5860
law 5867
subst 5862 5536 5201 5866 5868
+ 1 5857
= 5858 5870
= 5856 1
* 127 5201
* 248 5220
= 5874 1
* 1 127
* 5876 248
* 5203 1
* 5 5536
= 5878 5879
spec 86 1 1040
spec 85 127 5881
spec 5880 248 5882
* 127 1
* 5884 248
* 248 5
* 5886 258
= 5887 5549
= 5536 5201
spec 66 127 1040
spec 5889 1 5890
refl 5885
law 5892
subst 5888 5884 5876 5891 5893
= 1 5887
* 5886 1
* 248 59
= 5896 5897
* 5857 1
* 258 59
= 5899 5900
all 5901
spec 86 127 1040
spec 5902 1 5903
spec 5898 248 5904
subst 5895 5885 5873 5905 5893
subst 5875 5885 5877 5894 5906
subst 5875 5877 5200 5883 5907
* 127 5536
* 248 5857
= 5910 5536
refl 5909
law 5912
subst 5911 5536 5201 5866 5913
* 5218 1
* 248 5863
= 5915 5916
spec 5902 248 5903
spec 5917 1 5918
subst 5872 5909 5873 5914 5919
subst 5872 5873 5200 5908 5920
refl 5855
law 5922
subst 5871 5854 5200 5921 5923
subst 5859 5860 5334 5869 5924
* 5330 1
+ 5915 5863
= 5926 5927
* 5491 1
* 5259 1
+ 5930 59
= 5929 5931
all 5932
spec 80 5199 1040
spec 5933 248 5934
spec 5928 1 5935
subst 5853 5855 5334 5925 5936
refl 5850
law 5938
subst 5852 5845 5334 5937 5939
+ 1 5847
= 5848 5941
spec 56 1 1040
refl 5846
law 5944
subst 5942 55 1 5943 5945
subst 5849 5850 5335 5940 5946
* 5331 1
+ 55 5926
= 5948 5949
spec 5543 5326 5544
spec 5950 1 5951
subst 5844 5846 5335 5947 5952
= 5189 64
subst 5954 1931 5327 5583 5192
subst 5841 5842 5335 5953 5955
refl 5838
law 5957
subst 5840 3953 5335 5956 5958
+ 1 5189
= 5197 5960
= 5186 1
= 5186 4115
= 5185 1
= 5185 70
refl 5180
law 5966
subst 5965 1931 5327 5583 5967
subst 5964 5361 5213 5407 5968
refl 5181
law 5970
subst 5963 5180 5213 5969 5971
subst 5962 5243 5206 5281 5972
+ 5181 3953
refl 5974
law 5975
subst 5961 5181 5206 5973 5976
subst 5198 5838 5599 5959 5977
subst 5198 5599 5209 5837 5978
subst 5198 5209 5174 5598 5979
subst 5188 3953 17 5196 5980
subst 5179 5181 258 5184 5981
mp 5175 5176 5982
intro 5983
mp 5172 1040 5984
intro 5985
gen 5986
mp 5166 1040 5987
intro 5988
dne 5989
mp 5163 1040 5990
intro 5991
gen 5992
mp 253 5158 5993
intro 5994
dne 5995
mp 569 5152 5996
intro 5997
intro 5998
intro 5999
gen 6000
gen 6001
gen 6002
gen 6003
gen 6004
mp 579 5145 6005
intro 6006
* 127 112
+ 6008 17
* 755 6009
+ 112 6010
= 6011 1
* 5 112
* 1 6013
* 17 112
* 1 6015
* 112 112
* 17 6017
* 1 6018
+ 17 6015
+ 5 6020
+ 6019 6021
+ 6016 6022
+ 6014 6023
+ 64 6024
* 5 6009
+ 6026 112
* 6027 650
+ 6028 17
= 1 6029
= 6029 1
+ 6019 6020
+ 6016 6032
+ 6014 6033
+ 64 6034
+ 6035 5
* 5 17
* 17 127
* 5 6038
* 112 127
* 5 6040
* 127 127
* 112 6042
* 5 6043
+ 112 6040
+ 6044 6045
+ 6041 6046
+ 6039 6047
+ 6037 6048
+ 6049 17
= 6050 1
+ 6034 5
+ 64 6052
+ 6048 17
+ 6037 6054
+ 6037 1
= 6055 6056
= 6054 1
+ 6033 5
+ 6014 6059
+ 6047 17
+ 6039 6061
+ 6039 1
= 6062 6063
= 6061 1
+ 6032 5
+ 6016 6066
+ 6046 17
+ 6041 6068
+ 6041 1
= 6069 6070
= 6068 1
+ 6020 5
+ 6019 6073
+ 6045 17
+ 6044 6075
+ 6044 1
= 6076 6077
= 6075 1
+ 5 6015
+ 17 6080
+ 112 25
+ 17 113
= 6082 6083
all 5799
spec 34 17 1040
spec 6085 5 6086
spec 6084 6015 6087
+ 6015 5
+ 17 6089
+ 6040 17
+ 112 6091
= 6092 113
+ 6040 1
+ 1 6040
= 6094 6095
spec 15 6015 1040
spec 6096 5 6097
refl 6090
law 6099
subst 6093 6089 6080 6098 6100
+ 6045 1
+ 112 6094
= 6102 6103
+ 2788 1
= 6105 5797
all 6106
spec 23 17 1040
spec 6107 6015 6108
spec 6104 5 6109
subst 6079 6090 6081 6101 6110
subst 6079 6081 6021 6088 6111
refl 6074
law 6113
subst 6078 6073 6021 6112 6114
+ 6046 1
+ 6044 6102
= 6116 6117
* 248 248
* 127 6119
* 17 6120
+ 6121 5
+ 6122 1
+ 6121 8
= 6123 6124
all 6125
spec 23 6019 1040
spec 6126 6020 6127
spec 6118 5 6128
subst 6072 6074 6022 6115 6129
refl 6067
law 6131
subst 6071 6066 6022 6130 6132
+ 6047 1
+ 6041 6116
= 6134 6135
* 17 5199
+ 6137 5
+ 6138 1
+ 6137 8
= 6139 6140
all 6141
spec 23 6016 1040
spec 6142 6032 6143
spec 6136 5 6144
subst 6065 6067 6023 6133 6145
refl 6060
law 6147
subst 6064 6059 6023 6146 6148
+ 6048 1
+ 6039 6134
= 6150 6151
* 112 248
* 17 6153
+ 6154 5
+ 6155 1
+ 6154 8
= 6156 6157
all 6158
spec 23 6014 1040
spec 6159 6033 6160
spec 6152 5 6161
subst 6058 6060 6024 6149 6162
refl 6053
law 6164
subst 6057 6052 6024 6163 6165
+ 6049 1
+ 6037 6150
= 6167 6168
+ 6089 1
+ 6015 8
= 6170 6171
all 6172
spec 23 64 1040
spec 6173 6034 6174
spec 6169 5 6175
subst 6051 6053 6025 6166 6176
= 6029 42
= 6028 1
+ 6016 17
+ 64 6180
+ 51 112
* 6181 6182
+ 6041 112
+ 6037 6184
* 6185 5520
= 6186 1
+ 64 6014
+ 6188 6033
+ 6037 6039
+ 6190 1
+ 6037 6063
= 6191 6192
spec 6173 6014 6174
spec 6193 6033 6194
* 64 6182
* 6180 6182
+ 6196 6197
* 6037 5520
* 6184 5520
+ 6199 6200
= 6201 1
+ 6188 6197
+ 6190 6200
= 6204 6191
= 6200 1
+ 6016 6019
+ 6207 6020
+ 6041 6044
+ 6209 1
+ 6041 6077
= 6210 6211
spec 6142 6019 6143
spec 6212 6020 6213
* 6016 6182
* 17 6182
+ 6215 6216
* 6041 5520
* 112 5520
+ 6218 6219
= 6220 1
+ 6207 6216
+ 6209 6219
= 6223 6210
= 6219 1
+ 5374 6015
* 112 51
+ 6227 6040
= 6228 6095
spec 53 17 1040
refl 6226
law 6231
subst 6229 5374 17 6230 6232
* 112 216
+ 6227 345
= 6234 6235
* 127 8
* 127 5
+ 6238 5884
= 6237 6239
all 6240
spec 74 17 1040
spec 6241 51 6242
spec 6236 112 6243
subst 6225 6226 6020 6233 6244
refl 6222
law 6246
subst 6224 6216 6020 6245 6247
+ 1 6219
= 6220 6249
= 6218 1
* 6016 51
* 6016 112
+ 6252 6253
* 6041 51
* 6041 127
+ 6255 6256
= 6257 1
+ 6016 6253
+ 6041 6256
= 6260 6070
= 6256 1
* 6015 112
* 1 6263
* 6040 127
* 5 6265
= 6266 59
* 6040 1
* 112 5884
= 6268 6269
* 6238 1
* 127 59
= 6271 6272
all 6273
spec 86 17 1040
spec 6274 112 6275
spec 6270 112 6276
refl 6264
law 6278
subst 6267 6263 6018 6277 6279
* 6041 1
* 5 6268
= 6281 6282
spec 85 6015 5881
spec 6283 112 6284
subst 6262 6264 6019 6280 6285
refl 6259
law 6287
subst 6261 6253 6019 6286 6288
+ 1 6256
= 6257 6290
spec 53 6016 1040
refl 6254
law 6293
subst 6291 6252 6016 6292 6294
subst 6258 6259 6207 6289 6295
* 6041 216
+ 6255 6281
= 6297 6298
* 6137 8
* 6137 5
* 6137 1
+ 6301 6302
= 6300 6303
all 6304
spec 74 6016 1040
spec 6305 51 6306
spec 6299 112 6307
subst 6251 6254 6207 6296 6308
refl 6217
law 6310
subst 6250 6215 6207 6309 6311
subst 6221 6222 6208 6248 6312
* 6184 1
+ 6281 345
= 6314 6315
* 6138 1
+ 6302 59
= 6317 6318
all 6319
spec 80 6016 1040
spec 6320 17 6321
spec 6316 6182 6322
subst 6206 6217 6208 6313 6323
subst 6206 6208 6033 6214 6324
refl 6203
law 6326
subst 6205 6197 6033 6325 6327
+ 1 6200
= 6201 6329
= 6199 1
* 64 51
* 64 112
+ 6332 6333
* 6037 51
* 6037 127
+ 6335 6336
= 6337 1
+ 64 6333
+ 6037 6336
= 6340 6056
* 6037 1
* 5 70
= 6342 6343
spec 85 5 5881
spec 6344 112 6345
refl 6339
law 6347
subst 6341 6333 6014 6346 6348
+ 1 6336
= 6337 6350
spec 53 64 1040
refl 6334
law 6353
subst 6351 6332 64 6352 6354
subst 6338 6339 6188 6349 6355
* 6037 216
+ 6335 6342
= 6357 6358
* 6015 8
* 6015 5
* 6015 1
+ 6361 6362
= 6360 6363
all 6364
spec 74 64 1040
spec 6365 51 6366
spec 6359 112 6367
subst 6331 6334 6188 6356 6368
refl 6198
law 6370
subst 6330 6196 6188 6369 6371
subst 6202 6203 6189 6328 6372
* 6185 1
+ 6342 6314
= 6374 6375
* 6089 1
+ 6362 59
= 6377 6378
all 6379
spec 80 64 1040
spec 6380 6180 6381
spec 6376 6182 6382
subst 6187 6198 6189 6373 6383
subst 6187 6189 6035 6195 6384
* 6181 241
* 6185 650
= 6387 6374
= 650 1
+ 112 51
spec 5777 51 5778
= 1 5552
= 5552 1
+ 112 0
s 6394
= 5559 193
add0 112
law 6397
refl 6395
law 6399
subst 6396 6394 112 6398 6400
addS 112 0
law 6402
subst 6393 6395 241 6401 6403
refl 6390
law 6405
subst 6392 6390 241 6404 6406
subst 6389 6390 6182 6391 6407
refl 6386
law 6409
subst 6388 241 6182 6408 6410
* 1 650
= 6028 6412
= 6027 1
+ 64 6016
+ 6415 17
+ 6037 6041
+ 6417 1
+ 6037 6070
= 6418 6419
spec 6173 6016 6174
spec 6420 17 6421
= 6027 2978
= 6026 1
* 1 6080
* 5 25
+ 6037 59
= 6426 6427
spec 73 5 5425
spec 6428 6015 6429
= 6026 59
= 6009 1
= 6009 42
= 5884 5876
spec 66 112 1040
spec 6434 17 6435
refl 548
law 6437
subst 6433 454 6015 6436 6438
subst 6432 6089 6080 6098 6439
refl 551
law 6441
subst 6431 548 6080 6440 6442
subst 6424 6425 6415 6430 6443
refl 552
law 6445
subst 6423 551 6415 6444 6446
subst 6414 6416 6181 6422 6447
refl 553
law 6449
subst 6413 552 6181 6448 6450
subst 6179 6386 6183 6411 6451
subst 6179 6183 6035 6385 6452
refl 554
law 6454
subst 6178 553 6035 6453 6455
subst 6031 6036 6025 6177 6456
subst 6030 554 6025 6457 6455
+ 6019 6080
+ 6016 6459
+ 6014 6460
+ 64 6461
+ 17 6462
+ 17 6040
+ 6044 6464
+ 6041 6465
+ 6039 6466
+ 6037 6467
+ 112 6468
= 6469 1
+ 17 6461
+ 64 6471
+ 112 6467
+ 6037 6473
= 6474 6056
= 6473 1
+ 17 6460
+ 6014 6477
+ 112 6466
+ 6039 6479
= 6480 6063
= 6479 1
+ 17 6459
+ 6016 6483
+ 112 6465
+ 6041 6485
= 6486 6070
= 6485 1
+ 6019 6081
+ 112 6464
+ 6044 6490
= 6491 6077
refl 6489
law 6493
subst 6492 6081 6021 6088 6494
+ 112 6077
+ 6044 113
= 6496 6497
spec 6085 6019 6086
spec 6498 6080 6499
subst 6488 6489 6022 6495 6500
refl 6484
law 6502
subst 6487 6483 6022 6501 6503
+ 112 6070
+ 6041 113
= 6505 6506
spec 6085 6016 6086
spec 6507 6459 6508
subst 6482 6484 6023 6504 6509
refl 6478
law 6511
subst 6481 6477 6023 6510 6512
+ 112 6063
+ 6039 113
= 6514 6515
spec 6085 6014 6086
spec 6516 6460 6517
subst 6476 6478 6024 6513 6518
refl 6472
law 6520
subst 6475 6471 6024 6519 6521
+ 112 6056
+ 6037 113
= 6523 6524
spec 6085 64 6086
spec 6525 6461 6526
subst 6470 6472 6025 6522 6527
= 6011 113
= 6010 1
* 1 112
+ 1 6531
+ 51 6532
* 6533 6080
* 5 127
+ 5 6535
+ 51 6536
* 6537 6464
= 6538 1
+ 6014 6207
+ 64 6540
+ 6080 6541
+ 6039 6209
+ 6037 6543
+ 6464 6544
= 6545 1
+ 6019 6015
+ 6016 6547
+ 6014 6548
+ 64 6549
+ 5 6550
+ 6044 6040
+ 6041 6552
+ 6039 6553
+ 6037 6554
+ 17 6555
= 6556 1
+ 5 6549
+ 64 6558
+ 17 6554
+ 6037 6560
= 6561 6056
= 6560 1
+ 5 6548
+ 6014 6564
+ 17 6553
+ 6039 6566
= 6567 6063
= 6566 1
+ 5 6547
+ 6016 6570
+ 17 6552
+ 6041 6572
= 6573 6070
+ 17 6077
+ 6044 25
= 6575 6576
spec 5630 6019 5631
spec 6577 6015 6578
refl 6571
law 6580
subst 6574 6570 6459 6579 6581
+ 17 6070
+ 6041 25
= 6583 6584
spec 5630 6016 5631
spec 6585 6547 6586
subst 6569 6571 6460 6582 6587
refl 6565
law 6589
subst 6568 6564 6460 6588 6590
+ 17 6063
+ 6039 25
= 6592 6593
spec 5630 6014 5631
spec 6594 6548 6595
subst 6563 6565 6461 6591 6596
refl 6559
law 6598
subst 6562 6558 6461 6597 6599
+ 17 6056
+ 6037 25
= 6601 6602
spec 5630 64 5631
spec 6603 6549 6604
subst 6557 6559 6462 6600 6605
+ 6015 6541
+ 5 6607
+ 6040 6544
+ 17 6609
= 6610 25
= 6609 1
+ 6015 6540
+ 64 6613
+ 6040 6543
+ 6037 6615
= 6616 6056
= 6615 1
+ 6015 6207
+ 6014 6619
+ 6040 6209
+ 6039 6621
= 6622 6063
= 6621 1
+ 6015 6019
+ 6016 6625
+ 6040 6044
+ 6041 6627
= 6628 6070
spec 6096 6019 6097
refl 6626
law 6631
subst 6629 6625 6547 6630 6632
+ 6040 6070
+ 6041 6094
= 6634 6635
+ 5199 8
+ 5199 1
+ 5 6638
= 6637 6639
all 6640
spec 34 6015 1040
spec 6641 6016 6642
spec 6636 6019 6643
subst 6624 6626 6548 6633 6644
refl 6620
law 6646
subst 6623 6619 6548 6645 6647
+ 6040 6063
+ 6039 6094
= 6649 6650
spec 6641 6014 6642
spec 6651 6207 6652
subst 6618 6620 6549 6648 6653
refl 6614
law 6655
subst 6617 6613 6549 6654 6656
+ 6040 6056
+ 6037 6094
= 6658 6659
spec 6641 64 6642
spec 6660 6540 6661
subst 6612 6614 6550 6657 6662
refl 6608
law 6664
subst 6611 6607 6550 6663 6665
+ 6464 1
+ 17 6094
= 6667 6668
spec 5277 6015 5278
spec 6669 6541 6670
subst 6546 6608 6551 6666 6671
subst 6546 6551 6462 6606 6672
* 51 6080
* 6532 6080
+ 6674 6675
* 51 6464
* 6536 6464
+ 6677 6678
= 6679 1
+ 6080 6675
+ 6464 6678
= 6682 6667
= 6678 1
+ 6014 6019
+ 6415 6685
+ 6039 6044
+ 6417 6687
= 6688 1
+ 6016 6685
+ 64 6690
+ 6041 6687
+ 6037 6692
= 6693 6056
+ 6041 6063
+ 6039 6070
= 6695 6696
+ 6137 1
+ 5 6698
= 6140 6699
all 6700
spec 34 6016 1040
spec 6701 6014 6702
spec 6697 6019 6703
refl 6691
law 6705
subst 6694 6690 6540 6704 6706
spec 6420 6685 6421
subst 6689 6691 6541 6707 6708
* 6531 6080
+ 6425 6710
* 5 6464
* 6535 6464
+ 6712 6713
= 6714 1
+ 6415 6710
+ 6417 6713
= 6717 6418
= 6713 1
* 6531 5
* 6531 6015
+ 6720 6721
* 6535 17
* 6535 6040
+ 6723 6724
= 6725 1
+ 6014 6721
+ 6039 6724
= 6728 6063
= 6724 1
* 112 6015
* 1 6731
* 127 6040
* 5 6733
= 6734 59
= 6733 1
* 454 112
* 6008 127
= 6738 5876
refl 6737
law 6740
subst 6739 454 6015 6436 6741
= 1 6738
* 6008 1
* 127 345
= 6744 6745
all 5898
spec 86 112 1040
spec 6747 17 6748
spec 6746 112 6749
subst 6743 6737 6731 6750 6741
subst 6736 6737 6263 6742 6751
subst 6736 6263 6018 6277 6752
refl 6732
law 6754
subst 6735 6731 6018 6753 6755
* 6535 1
* 5 5884
= 6757 6758
spec 85 112 5881
spec 6759 6015 6760
subst 6730 6732 6019 6756 6761
refl 6727
law 6763
subst 6729 6721 6019 6762 6764
+ 1 6724
= 6725 6766
= 6723 1
* 1 148
* 5 146
= 6770 59
spec 6434 5 6435
refl 6769
law 6773
subst 6771 148 6013 6772 6774
spec 6759 5 6760
subst 6768 6769 6014 6775 6776
refl 6722
law 6778
subst 6767 6720 6014 6777 6779
subst 6726 6727 6685 6765 6780
* 6535 25
+ 6723 6757
= 6782 6783
* 17 248
* 6785 8
* 6785 5
* 6785 1
+ 6787 6788
= 6786 6789
all 6790
spec 74 6531 1040
spec 6791 5 6792
spec 6784 6015 6793
subst 6719 6722 6685 6781 6794
refl 6716
law 6796
subst 6718 6710 6685 6795 6797
+ 1 6713
= 6714 6799
refl 6711
law 6801
subst 6800 6425 6415 6430 6802
subst 6715 6716 6686 6798 6803
* 6536 1
+ 59 6757
= 6805 6806
spec 79 6531 5451
spec 6807 6080 6808
subst 6684 6711 6686 6804 6809
subst 6684 6686 6541 6709 6810
refl 6681
law 6812
subst 6683 6675 6541 6811 6813
+ 1 6678
= 6679 6815
= 6677 1
* 51 6015
+ 222 6818
* 51 6040
+ 1815 6820
= 6821 1
+ 5 6818
+ 17 6820
= 6824 25
spec 56 6015 1040
refl 6823
law 6827
subst 6825 6818 6015 6826 6828
+ 1 6820
= 6821 6830
spec 56 5 1040
refl 6819
law 6833
subst 6831 222 5 6832 6834
subst 6822 6823 6080 6829 6835
* 51 25
+ 1815 55
= 6837 6838
* 51 8
+ 222 55
= 6840 6841
all 6842
spec 74 51 1040
spec 6843 5 6844
spec 6839 6015 6845
subst 6817 6819 6080 6836 6846
refl 6676
law 6848
subst 6816 6674 6080 6847 6849
subst 6680 6681 6542 6814 6850
* 6537 1
+ 55 6805
= 6852 6853
spec 5543 6532 5544
spec 6854 6080 6855
subst 6539 6676 6542 6851 6856
subst 6539 6542 6462 6673 6857
* 6533 548
* 6537 6009
= 6860 6852
refl 6859
law 6862
subst 6861 548 6080 6440 6863
* 1 6009
= 6010 6865
= 755 1
+ 6532 51
+ 6536 51
= 6869 1
+ 51 6531
+ 1 6871
+ 5 216
+ 51 8
= 6873 6874
spec 34 1 1040
spec 33 51 6876
spec 6875 6531 6877
+ 6531 51
+ 1 6879
+ 6535 51
+ 5 6881
= 6882 8
+ 6535 1
+ 1 6535
= 6884 6885
spec 15 6531 1040
spec 6886 51 6887
refl 6880
law 6889
subst 6883 6879 6871 6888 6890
+ 6536 1
+ 5 6884
= 6892 6893
spec 22 6531 5320
spec 6894 51 6895
subst 6870 6880 6872 6891 6896
subst 6870 6872 6533 6878 6897
s 6532
= 1 6869
+ 6532 0
s 6901
+ 6536 0
s 6903
= 6904 193
add0 6532
law 6906
refl 6902
law 6908
subst 6905 6901 6532 6907 6909
addS 6532 0
law 6911
subst 6870 6902 6899 6910 6912
refl 6868
law 6914
subst 6900 6868 6899 6913 6915
= 755 193
= 657 1
* 6182 1
* 5520 5
= 6920 1
+ 55 345
+ 222 6238
= 6923 1
+ 1 345
+ 5 6238
= 6926 8
spec 6434 1 6435
refl 6925
law 6929
subst 6927 345 6531 6928 6930
+ 1 6238
= 6923 6932
refl 6922
law 6934
subst 6933 55 1 5943 6935
subst 6924 6925 6532 6931 6936
* 5520 1
+ 55 5884
= 6938 6939
spec 5543 112 5544
spec 6940 1 6941
subst 6921 6922 6532 6937 6942
= 657 64
refl 394
law 6945
subst 6944 241 6182 6408 6946
subst 6918 6919 6532 6943 6947
refl 547
law 6949
subst 6917 394 6532 6948 6950
subst 6867 6899 6868 6916 6951
subst 6867 6868 6533 6898 6952
refl 549
law 6954
subst 6866 547 6533 6953 6955
subst 6530 6859 6534 6864 6956
subst 6530 6534 6462 6858 6957
refl 550
law 6959
subst 6529 549 6462 6958 6960
subst 6012 6463 6025 6528 6961
subst 6012 6025 554 6458 6962
gen 6963
gen 6964
gen 6965
gen 6966
mp 559 6007 6967
intro 6968
imp 528 4721
all 6970
imp 6971 89
all 6972
imp 6973 89
imp 204 6974
all 6975
spec 6975 1 1040
spec 92 1 1040
mp 92 6977 6978
intro 6979
imp 393 4721
all 6981
imp 6982 89
all 6983
imp 6984 89
imp 484 6985
imp 6975 6986
all 6987
imp 240 537
all 6989
imp 6990 89
all 6991
imp 6992 89
imp 97 6993
ind 6975
* 6 112
s 6996
* 6997 1
* 409 0
s 6999
= 6998 7000
imp 7001 89
all 7002
imp 7003 89
imp 240 7004
all 7005
spec 6991 0 1040
spec 181 1 1040
imp 97 186
imp 3231 7009
= 754 17
imp 7011 89
all 7012
imp 7013 89
imp 108 3264
imp 7014 7015
all 7016
spec 125 193 1040
spec 7017 0 7018
spec 7010 1 7019
mp 240 7020 1040
spec 97 1 1040
mp 97 7021 7022
mp 180 7008 7023
intro 7024
dne 7025
intro 7026
gen 7027
mp 7006 7007 7028
intro 7029
intro 7030
mp 6994 6995 7031
spec 3916 5 3917
mp 102 7033 3919
mp 484 7034 1040
mp 204 1040 7035
= 7 650
imp 7037 89
all 7038
imp 7039 89
* 1980 17
s 7041
= 4731 7042
imp 7043 89
all 7044
imp 7045 89
imp 7040 7046
all 7047
imp 7048 89
all 7049
imp 7050 89
* 489 5
= 7052 4942
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
= 169 112
imp 7059 89
all 7060
imp 7061 89
= 113 112
imp 7063 89
all 7064
imp 7065 89
* 603 5
= 7067 4953
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 4712 7074
imp 4881 7075
imp 3366 7076
imp 3359 7077
imp 2862 3408
imp 336 7079
all 7080
* 774 5
s 4978
= 7082 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 484 7090
imp 3489 7091
imp 7081 7092
imp 3404 7093
all 7094
= 216 608
imp 7096 89
all 7097
imp 7098 89
= 59 779
imp 7100 89
all 7101
imp 7102 89
imp 469 7103
imp 336 7104
all 7105
* 2109 5
* 3562 1
s 7108
= 7107 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 484 7116
imp 480 7117
imp 7106 7118
imp 7099 7119
all 7120
all 7121
spec 505 112 1040
spec 7122 17 7123
spec 7095 17 7124
spec 7078 5 7125
mp 465 7126 1040
mp 476 7127 1040
spec 92 17 1040
mp 7066 7128 7129
mp 7062 7130 1040
* 5085 17
s 7132
= 5113 7133
imp 7134 89
all 7135
imp 7136 89
imp 971 7137
all 7138
imp 7139 89
all 7140
imp 7141 89
* 3663 1
* 3696 17
s 7144
= 7143 7145
imp 7146 89
all 7147
imp 7148 89
imp 890 7149
all 7150
imp 7151 89
all 7152
imp 7153 89
* 127 7133
+ 7155 17
* 5085 7156
s 7157
= 5113 7158
imp 7159 89
all 7160
imp 7161 89
imp 971 7162
all 7163
* 17 4942
+ 7165 1
spec 7152 7166 1040
* 2109 1
= 7168 5
imp 7169 89
all 7170
imp 7171 89
s 5189
* 4779 7173
* 112 7173
+ 7175 5
* 1980 7176
s 7177
= 1 7158
* 5085 1
s 7180
* 127 7181
+ 7182 1
* 5085 7183
s 7184
* 5087 7181
= 7185 7186
* 3696 1
s 7188
* 5 7189
+ 7190 1
* 3696 7191
s 7192
* 3696 5
s 7194
* 7195 7189
= 7193 7196
all 7197
spec 516 1980 1040
spec 7198 112 7199
spec 7187 5 7200
refl 7178
law 7202
subst 7179 7178 7174 7201 7203
imp 1104 89
* 5087 7133
= 5113 7206
imp 7207 89
all 7208
imp 7209 89
* 3696 248
s 7211
= 7168 7212
imp 7213 89
all 7214
imp 7215 89
* 7212 5
= 7168 7217
imp 7218 89
all 7219
imp 7220 89
imp 7216 7221
= 5037 17
imp 7223 89
all 7224
imp 7225 89
= 5037 69
imp 7227 89
all 7228
imp 7229 89
imp 7226 7230
all 7231
* 193 258
s 7233
spec 356 7234 1040
spec 7232 4779 7235
spec 7222 7173 7236
= 7143 7212
imp 7238 89
all 7239
imp 7240 89
imp 824 7241
spec 7242 1 1040
spec 209 127 2249
spec 358 127 2251
mp 971 7245 1040
mp 2691 7244 7246
mp 7205 7247 1040
mp 915 7243 7248
mp 5117 7237 7249
mp 7210 1040 7250
intro 7251
* 3696 112
s 7253
* 7212 7254
= 7143 7255
imp 7256 89
all 7257
imp 7258 89
subst 317 1 127 1040 2300
* 886 779
s 7261
* 7262 1
= 7263 5
imp 7264 89
all 7265
imp 7266 89
* 7173 4779
= 1 7206
* 5087 1
* 1 5087
= 7270 7271
spec 66 4779 1040
spec 7272 7173 7273
refl 7174
law 7275
subst 7269 7174 7268 7274 7276
* 652 608
s 7278
* 7279 1
= 7280 7133
imp 7281 89
all 7282
imp 7283 89
= 7263 7254
imp 7285 89
all 7286
imp 7287 89
* 7254 5
= 7263 7289
imp 7290 89
all 7291
imp 7292 89
imp 7288 7293
* 1157 825
s 7295
* 7296 1
= 7297 17
imp 7298 89
all 7299
imp 7300 89
= 7297 69
imp 7302 89
all 7303
imp 7304 89
imp 7301 7305
all 7306
* 650 258
s 7308
spec 356 7309 1040
spec 7307 7173 7310
spec 7294 4779 7311
* 7309 17
= 7313 7173
spec 7282 17 1040
mp 7314 7315 1040
intro 7316
mp 7284 7312 7317
subst 7267 7268 7174 7277 7318
subst 7259 127 1 7260 7319
mp 7210 1040 7320
intro 7321
mp 7205 7252 7322
intro 7323
dne 7324
subst 7172 7174 7178 7204 7325
intro 7326
gen 7327
mp 7164 7167 7328
intro 7329
mp 7154 1040 7330
intro 7331
gen 7332
mp 7055 1040 7333
intro 7334
dne 7335
mp 7142 1040 7336
intro 7337
gen 7338
mp 7058 7131 7339
intro 7340
dne 7341
mp 7051 1040 7342
intro 7343
gen 7344
mp 6973 7036 7345
intro 7346
dne 7347
intro 7348
intro 7349
gen 7350
mp 6988 7032 7351
mp 6976 6980 7352
intro 7353
intro 7354
gen 7355
gen 7356
mp 546 6969 7357
intro 7358
s 148
* 17 7360
+ 7361 5
* 112 7362
s 7363
= 7364 1
* 17 17
* 5 7366
* 1 7367
* 1 17
+ 7369 6037
+ 7368 7370
+ 51 7371
s 454
* 7373 7360
= 1 7374
= 7374 1
+ 51 6037
+ 51 7369
* 7377 7378
+ 51 6015
+ 51 6013
* 7380 7381
= 7382 1
+ 7368 6037
+ 7378 7384
* 5 6018
+ 7386 6015
+ 7381 7387
= 7388 1
+ 7369 7384
+ 51 7390
+ 6013 7387
+ 51 7392
= 7393 216
+ 7386 1
+ 6013 7395
+ 6013 1
+ 7386 7397
= 7396 7398
+ 6038 8
+ 6038 1
+ 5 7401
= 7400 7402
all 7403
spec 34 7369 1040
spec 7404 7368 7405
spec 7399 6037 7406
refl 7391
law 7408
subst 7394 7390 7371 7407 7409
+ 7381 1
+ 51 7397
= 7411 7412
+ 5539 1
= 7414 6874
all 7415
spec 23 51 1040
spec 7416 7369 7417
spec 7413 7384 7418
subst 7389 7391 7372 7410 7419
* 51 7378
* 6037 7378
+ 7421 7422
* 51 7381
* 6015 7381
+ 7424 7425
= 7426 1
+ 7378 7422
+ 7381 7425
= 7429 7411
= 7425 1
+ 6037 7368
+ 6015 1
+ 1 6015
= 7433 7434
spec 15 6037 1040
spec 7435 7368 7436
* 6037 7369
+ 6335 7438
* 6015 51
* 6015 6013
+ 7440 7441
= 7442 1
+ 6037 7438
+ 6015 7441
= 7445 7433
= 7441 1
* 1 7366
* 5 7448
* 5 6017
* 17 7450
= 7451 1
* 64 7366
spec 6344 7366 6345
* 59 7366
* 69 6017
* 1 6017
= 7456 7457
= 70 7369
spec 66 5 1040
spec 7459 1 7460
refl 7455
law 7462
subst 7458 59 64 7461 7463
= 1 7456
* 148 1
* 112 59
= 7466 7467
all 7468
spec 86 5 1040
spec 7469 1 7470
spec 84 7366 7471
subst 7465 7455 7449 7472 7463
subst 7452 7455 7453 7464 7473
subst 7452 7453 7368 7454 7474
* 17 7369
* 5 7476
* 112 6013
* 17 7478
= 7479 70
= 7478 1
* 7369 17
* 6013 1
* 5 345
= 7483 7484
spec 85 17 5881
spec 7485 17 7486
* 70 17
* 148 112
= 7489 6531
= 345 6531
spec 66 17 1040
spec 7491 1 7492
refl 7488
law 7494
subst 7490 70 7369 7493 7495
= 1 7489
spec 6274 1 6275
spec 7468 17 7498
subst 7497 7488 7476 7499 7495
subst 7481 7488 7482 7496 7500
subst 7481 7482 7448 7487 7501
refl 7477
law 7503
subst 7480 7476 7448 7502 7504
* 17 345
= 6362 7506
spec 7469 17 7470
spec 7507 7369 7508
subst 7447 7477 7449 7505 7509
subst 7447 7449 7368 7475 7510
refl 7444
law 7512
subst 7446 7438 7368 7511 7513
+ 1 7441
= 7442 7515
spec 53 6037 1040
refl 7439
law 7518
subst 7516 6335 6037 7517 7519
subst 7443 7444 7432 7514 7520
* 6015 216
+ 7440 6362
= 7522 7523
* 6040 8
* 6040 5
+ 7526 6268
= 7525 7527
all 7528
spec 74 6037 1040
spec 7529 51 7530
spec 7524 7369 7531
subst 7431 7439 7432 7521 7532
subst 7431 7432 7384 7437 7533
refl 7428
law 7535
subst 7430 7422 7384 7534 7536
+ 1 7425
= 7426 7538
= 7424 1
* 51 51
* 51 7369
+ 7541 7542
* 51 6013
+ 7541 7544
= 7545 1
+ 51 7542
+ 51 7544
= 7548 216
spec 56 7369 1040
refl 7547
law 7551
subst 7549 7542 7369 7550 7552
+ 1 7544
= 7545 7554
spec 56 51 1040
refl 7543
law 7557
subst 7555 7541 51 7556 7558
subst 7546 7547 7378 7553 7559
* 51 216
+ 7541 55
= 7561 7562
spec 6843 51 6844
spec 7563 7369 7564
subst 7540 7543 7378 7560 7565
refl 7423
law 7567
subst 7539 7421 7378 7566 7568
subst 7427 7428 7385 7537 7569
* 7380 1
+ 55 6362
= 7571 7572
spec 5543 6037 5544
spec 7573 7378 7574
subst 7383 7423 7385 7570 7575
subst 7383 7385 7372 7420 7576
* 7377 507
* 7380 7360
= 7579 7571
= 7360 1
+ 7369 51
+ 1 6013
= 7397 7583
spec 15 7369 1040
spec 7584 51 7585
s 7369
+ 6013 51
= 1 7588
= 7588 1
+ 7369 0
s 7591
+ 6013 0
s 7593
= 7594 193
add0 7369
law 7596
refl 7592
law 7598
subst 7595 7591 7369 7597 7599
addS 7369 0
law 7601
subst 7590 7592 7587 7600 7602
refl 7582
law 7604
subst 7589 7582 7587 7603 7605
= 7360 193
refl 507
law 7608
subst 7607 70 7369 7493 7609
subst 7581 7587 7582 7606 7610
subst 7581 7582 7378 7586 7611
refl 7578
law 7613
subst 7580 507 7378 7612 7614
* 1 7360
= 7374 7616
= 7373 1
+ 6037 51
spec 7435 51 7436
s 6037
+ 6015 51
= 1 7622
= 7622 1
+ 6037 0
s 7625
+ 6015 0
s 7627
= 7628 193
add0 6037
law 7630
refl 7626
law 7632
subst 7629 7625 6037 7631 7633
addS 6037 0
law 7635
subst 7624 7626 7621 7634 7636
refl 7619
law 7638
subst 7623 7619 7621 7637 7639
= 7373 193
spec 7491 5 7492
refl 512
law 7643
subst 7641 69 6037 7642 7644
subst 7618 7621 7619 7640 7645
subst 7618 7619 7377 7620 7646
refl 513
law 7648
subst 7617 512 7377 7647 7649
subst 7376 7578 7379 7615 7650
subst 7376 7379 7372 7577 7651
subst 7375 513 7372 7652 7649
+ 7371 51
+ 6013 6015
+ 7386 7655
+ 7656 51
= 7657 1
+ 51 7370
+ 7368 7659
+ 7386 216
+ 51 7395
= 7661 7662
* 17 6043
+ 7664 8
+ 7664 1
+ 5 7666
= 7665 7667
all 7668
spec 34 7368 1040
spec 7669 51 7670
spec 7663 7370 7671
+ 7370 51
+ 7368 7673
+ 7655 51
+ 7386 7675
= 7676 7395
= 7675 1
+ 7369 7377
+ 6013 216
= 7680 7412
spec 7404 51 7405
spec 7681 6037 7682
+ 7369 7619
+ 6013 7622
= 7685 7397
refl 7684
law 7687
subst 7686 7619 7377 7620 7688
+ 7655 1
+ 6013 7433
= 7690 7691
+ 6038 5
+ 7693 1
= 7694 7400
all 7695
spec 23 7369 1040
spec 7696 6037 7697
spec 7692 51 7698
subst 7678 7684 7679 7689 7699
subst 7678 7679 7659 7683 7700
refl 7674
law 7702
subst 7677 7673 7659 7701 7703
+ 7656 1
+ 7386 7690
= 7705 7706
+ 7664 5
+ 7708 1
= 7709 7665
all 7710
spec 23 7368 1040
spec 7711 7370 7712
spec 7707 51 7713
subst 7658 7674 7660 7704 7714
subst 7658 7660 7372 7672 7715
s 7371
= 1 7657
+ 7371 0
s 7719
+ 7656 0
s 7721
= 7722 193
add0 7371
law 7724
refl 7720
law 7726
subst 7723 7719 7371 7725 7727
addS 7371 0
law 7729
subst 7658 7720 7717 7728 7730
refl 7654
law 7732
subst 7718 7654 7717 7731 7733
= 7364 193
= 7363 1
* 1 6037
+ 7737 5
+ 1 7738
* 17 7739
* 5 6015
+ 7741 17
+ 5 7742
* 112 7743
= 7744 1
* 17 7738
+ 70 7746
* 112 7742
+ 148 7748
= 7749 1
+ 7369 7746
+ 6013 7748
= 7752 7397
= 7748 1
* 17 7737
+ 7755 69
* 112 7741
+ 7757 454
= 7758 1
+ 7368 69
+ 7386 454
= 7761 7395
refl 7760
law 7763
subst 7762 69 6037 7642 7764
+ 1 454
= 7758 7766
= 7757 1
* 17 6037
* 1 7769
* 5 6731
= 7771 59
= 6731 1
* 6037 17
spec 7507 17 7508
* 69 17
= 6737 6531
refl 7776
law 7778
subst 7777 69 6037 7642 7779
= 1 6737
* 454 1
* 112 70
= 7782 7783
spec 6274 5 6275
spec 7784 17 7785
subst 7781 7776 7769 7786 7779
subst 7773 7776 7774 7780 7787
subst 7773 7774 7367 7775 7788
refl 7770
law 7790
subst 7772 7769 7367 7789 7791
* 7369 6037
spec 7485 6037 7486
* 70 6037
* 148 6015
= 7796 6016
refl 7795
law 7798
subst 7797 70 7369 7493 7799
= 1 7796
spec 7468 6037 7498
subst 7801 7795 7755 7802 7799
subst 7768 7795 7793 7800 7803
subst 7768 7793 7770 7794 7804
subst 7768 7770 7368 7792 7805
refl 7756
law 7807
subst 7767 7755 7368 7806 7808
subst 7759 7760 7384 7765 7809
+ 7741 1
* 112 7811
+ 7757 345
= 7812 7813
spec 6241 7737 6242
spec 7814 5 7815
subst 7754 7756 7384 7810 7816
refl 7751
law 7818
subst 7753 7746 7384 7817 7819
+ 1 7748
= 7749 7821
refl 7747
law 7823
subst 7822 70 7369 7493 7824
subst 7750 7751 7390 7820 7825
spec 6241 1 6242
spec 5387 7738 7827
subst 7745 7747 7390 7826 7828
subst 7745 7390 7371 7407 7829
= 7363 345
= 7362 1
+ 7738 1
+ 7742 5
= 7834 1
+ 7737 13
+ 7741 8
+ 5 7811
= 7837 7838
* 17 6040
+ 7840 8
+ 7840 1
+ 5 7842
= 7841 7843
all 7844
spec 34 7737 1040
spec 7845 1 7846
spec 7839 5 7847
+ 7737 8
+ 7741 18
= 7850 7811
refl 7849
law 7852
subst 7851 8 13 5588 7853
+ 7742 1
+ 7741 25
= 7855 7856
+ 7840 5
+ 7858 1
= 7859 7841
all 7860
spec 23 7737 1040
spec 7861 5 7862
spec 7857 1 7863
subst 7835 7849 7836 7854 7864
subst 7835 7836 7739 7848 7865
= 7362 13
= 7361 1
* 5 7378
* 17 7381
= 7870 1
+ 5 7737
spec 4690 7737 4691
* 5 7369
+ 5371 7874
* 17 6013
+ 5374 7876
= 7877 1
+ 5 7874
+ 17 7876
= 7880 25
= 7876 1
* 64 17
spec 6344 17 6345
* 59 17
* 69 112
= 7886 6531
refl 7885
law 7888
subst 7887 59 64 7461 7889
= 1 7886
spec 84 17 7471
subst 7891 7885 7874 7892 7889
subst 7882 7885 7883 7890 7893
subst 7882 7883 7737 7884 7894
refl 7879
law 7896
subst 7881 7874 7737 7895 7897
+ 1 7876
= 7877 7899
refl 7875
law 7901
subst 7900 5371 5 5397 7902
subst 7878 7879 7872 7898 7903
spec 5404 7369 5405
subst 7871 7875 7872 7904 7905
subst 7871 7872 7738 7873 7906
= 7361 70
refl 508
law 7909
subst 7908 507 7378 7612 7910
subst 7868 7869 7738 7907 7911
refl 509
law 7913
subst 7867 508 7738 7912 7914
subst 7832 7833 7739 7866 7915
refl 510
law 7917
subst 7831 509 7739 7916 7918
subst 7736 7740 7371 7830 7919
refl 511
law 7921
subst 7735 510 7371 7920 7922
subst 7365 7717 7654 7734 7923
subst 7365 7654 7372 7716 7924
subst 7365 7372 513 7653 7925
gen 7926
gen 7927
gen 7928
mp 517 7359 7929
intro 7930
* 1841 5
* 7309 1
s 7933
= 7932 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
= 58 248
imp 7942 89
all 7943
spec 3365 193 1040
spec 220 1 1040
mp 220 7945 7946
= 113 127
imp 7948 89
all 7949
imp 7950 89
imp 724 186
imp 3193 7952
spec 7017 17 7018
spec 7953 112 7954
+ 193 5
= 7956 17
spec 526 5 1040
+ 6 17
= 7959 1
+ 51 13
+ 168 5
= 1 7962
= 7962 1
+ 51 17
+ 7965 5
= 7966 1
+ 51 18
= 7968 216
refl 6874
law 7970
subst 7969 8 13 5588 7971
+ 7965 1
+ 51 25
= 7973 7974
spec 7416 5 7417
spec 7975 1 7976
subst 7967 6874 7961 7972 7977
= 7962 13
= 168 1
+ 5 51
spec 4690 51 4691
+ 17 51
= 1 7983
= 7983 1
+ 5 0
s 7986
+ 17 0
s 7988
= 7989 193
add0 5
law 7991
refl 7987
law 7993
subst 7990 7986 5 7992 7994
addS 5 0
law 7996
subst 7985 7987 6 7995 7997
refl 7981
law 7999
subst 7984 7981 6 7998 8000
subst 7980 7981 5539 7982 8001
refl 7
law 8003
subst 7979 6 5539 8002 8004
subst 7964 7414 7961 7978 8005
subst 7963 7 7961 8006 8004
+ 216 5
spec 7416 1 7417
spec 7415 5 8009
= 7959 42
= 6 1
+ 1 51
spec 15 1 1040
spec 14 51 8014
= 1 7981
= 7981 1
+ 1 0
s 8018
= 7987 193
add0 1
law 8021
refl 8019
law 8023
subst 8020 8018 1 8022 8024
addS 1 0
law 8026
subst 8017 8019 193 8025 8027
refl 8013
law 8029
subst 8016 8013 193 8028 8030
subst 8012 8013 216 8015 8031
refl 7956
law 8033
subst 8011 193 216 8032 8034
subst 7960 8008 7961 8010 8035
subst 7960 7961 7 8007 8036
subst 7960 7 17 1040 8037
mp 7957 7958 8038
intro 8039
mp 528 7955 8040
mp 7951 8041 1040
mp 4712 7947 8042
* 2075 5
s 7280
= 8044 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
* 1841 1
* 1840 1840
* 1840 8054
s 8055
= 8053 8056
imp 8057 89
all 8058
= 216 1840
imp 8060 89
all 8061
imp 8062 89
spec 452 485 1040
= 216 657
imp 8065 89
all 8066
imp 8067 89
imp 336 8068
imp 4889 8069
spec 343 168 1040
spec 8070 248 8071
mp 4885 8072 4920
mp 3404 8073 1040
mp 8063 8064 8074
* 652 779
s 8076
* 8077 5
s 7263
= 8078 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
* 650 17
* 650 2074
* 8087 8088
+ 8089 5
* 2075 8090
= 8091 8045
imp 8092 89
all 8093
imp 8094 89
* 241 5
* 241 1840
* 8096 8097
+ 8098 1
spec 8084 8099 1040
* 1841 8099
* 7309 8098
s 8102
= 8101 8103
spec 8093 8098 1040
= 8091 1
* 1841 8098
+ 8107 8053
* 2075 8089
+ 8109 8044
= 8110 1
+ 8107 8056
* 2074 2074
* 2074 8113
s 8114
+ 8109 8115
= 8116 1
* 602 8098
s 8118
+ 8107 8119
* 1885 8089
s 8121
+ 8109 8122
= 8123 1
+ 1841 602
* 8125 8098
s 8126
+ 2075 1885
* 8128 8089
s 8129
* 1 8089
s 8131
= 8130 8132
= 1 7279
= 7279 1
+ 241 168
* 8136 258
s 8137
+ 650 241
* 8139 608
s 8140
= 8141 1
+ 1840 602
s 8143
= 1 8128
+ 2075 1
+ 2074 1
s 8147
= 8146 8148
spec 11 1840 1040
spec 8149 602 8150
refl 8125
law 8152
subst 8145 8125 8144 8151 8153
= 8141 193
* 8139 1
+ 660 394
= 8156 8157
+ 652 5
* 8159 1
+ 4130 59
= 8160 8161
all 8162
spec 80 241 1040
spec 8163 168 8164
spec 8158 258 8165
refl 8138
law 8167
subst 8155 8137 8143 8166 8168
subst 8142 8144 8125 8154 8169
* 1 608
s 8171
= 7279 8172
+ 241 17
s 8174
= 1 8139
addS 241 17
law 8177
refl 8136
law 8179
subst 8176 8136 8175 8178 8180
= 652 193
+ 650 112
= 1 8183
refl 8174
law 8185
subst 8184 8174 127 1040 8186
refl 650
law 8188
subst 8182 127 8174 8187 8189
subst 5551 8175 8136 8181 8190
refl 7309
law 8192
subst 8173 650 8136 8191 8193
subst 8135 8138 8125 8170 8194
subst 8134 7309 8125 8195 8193
refl 8127
law 8197
subst 8133 8125 7309 8196 8198
+ 8107 8118
s 8200
+ 8109 8121
s 8202
= 8203 193
= 1 8129
* 8128 1
* 2075 1
* 1885 1
+ 8207 8208
= 8206 8209
+ 8077 5
* 8211 1
* 8077 1
+ 8213 59
= 8212 8214
all 8215
spec 80 1841 1040
spec 8216 602 8217
spec 8210 8098 8218
refl 8126
law 8220
subst 8205 8126 8200 8219 8221
refl 8201
law 8223
subst 8204 8200 8126 8222 8224
addS 8107 8118
law 8226
subst 8124 8201 8127 8225 8227
subst 8124 8127 8103 8199 8228
+ 8109 193
= 8116 8230
= 1 8121
= 8121 1
* 168 8096
* 258 8097
* 8234 8235
* 608 8088
* 1 8237
= 8238 8114
* 241 8087
= 1 8240
= 8240 1
* 168 5
* 241 8243
* 241 17
* 650 8245
= 8246 660
refl 8244
law 8248
subst 8247 8243 258 1040 8249
+ 7741 6013
+ 6037 8251
+ 5 8252
= 1 8246
= 8246 1
+ 5 6037
* 6182 8256
* 5520 6020
= 8258 1
+ 8256 8251
+ 6020 1
+ 17 7433
= 8261 8262
spec 5277 6037 5278
spec 8263 8251 8264
* 51 8256
* 112 8256
+ 8266 8267
* 51 6020
* 127 6020
+ 8269 8270
= 8271 1
+ 8256 8267
+ 6020 8270
= 8274 8261
= 8270 1
+ 6013 7741
+ 1 6038
= 7401 8278
spec 15 6013 1040
spec 8279 7741 8280
* 112 6037
+ 148 8282
* 127 6015
+ 146 8284
= 8285 1
+ 6013 8282
+ 6038 8284
= 8288 7401
= 8284 1
* 5 454
* 17 6008
= 8292 70
refl 8291
law 8294
subst 8293 454 6015 6436 8295
* 6013 17
* 6038 1
* 17 5884
= 8298 8299
spec 7469 112 7470
spec 8300 17 8301
* 148 17
* 146 112
= 8304 6531
refl 8303
law 8306
subst 8305 148 6013 6772 8307
= 1 8304
* 146 1
* 127 70
= 8310 8311
spec 6747 5 6748
spec 8312 17 8313
subst 8309 8303 8282 8314 8307
subst 8290 8303 8297 8308 8315
subst 8290 8297 8291 8302 8316
subst 8290 8291 7741 8296 8317
refl 8287
law 8319
subst 8289 8282 7741 8318 8320
+ 1 8284
= 8285 8322
refl 8283
law 8324
subst 8323 148 6013 6772 8325
subst 8286 8287 8277 8321 8326
* 127 25
+ 146 5884
= 8328 8329
* 248 8
+ 5886 5536
= 8331 8332
all 8333
spec 74 112 1040
spec 8334 5 8335
spec 8330 6037 8336
subst 8276 8283 8277 8327 8337
subst 8276 8277 8251 8281 8338
refl 8273
law 8340
subst 8275 8267 8251 8339 8341
+ 1 8270
= 8271 8343
= 8269 1
* 51 6037
+ 222 8346
+ 1815 6818
= 8348 1
+ 5 8346
+ 17 6818
= 8351 25
spec 56 6037 1040
refl 8350
law 8354
subst 8352 8346 6037 8353 8355
+ 1 6818
= 8348 8357
refl 8347
law 8359
subst 8358 222 5 6832 8360
subst 8349 8350 8256 8356 8361
spec 6839 6037 6845
subst 8345 8347 8256 8362 8363
refl 8268
law 8365
subst 8344 8266 8256 8364 8366
subst 8272 8273 8260 8342 8367
spec 6940 8256 6941
subst 8259 8268 8260 8368 8369
subst 8259 8260 8253 8265 8370
* 6182 8243
* 5520 8245
= 8373 6938
= 8245 1
* 7965 5
* 6182 17
= 8377 1
+ 222 69
+ 1815 454
= 8380 1
+ 5 69
+ 17 454
= 8383 25
refl 8382
law 8385
subst 8384 69 6037 7642 8386
= 8380 7766
refl 8379
law 8389
subst 8388 222 5 6832 8390
subst 8381 8382 8256 8387 8391
= 6919 6922
spec 5543 17 5544
spec 8393 5 8394
subst 8378 8379 8256 8392 8395
= 8245 7369
= 241 1
spec 2979 51 2980
= 1 6390
= 6390 1
= 6395 193
add0 17
law 8403
refl 7989
law 8405
subst 8402 7988 17 8404 8406
addS 17 0
law 8408
subst 8401 7989 168 8407 8409
refl 7983
law 8411
subst 8400 7983 168 8410 8412
subst 8398 7983 7965 8399 8413
refl 8243
law 8415
subst 8397 168 7965 8414 8416
subst 8375 8376 8256 8396 8417
refl 8372
law 8419
subst 8374 8243 8256 8418 8420
* 1 8245
= 8246 8422
subst 8423 241 6182 6408 8249
subst 8255 8372 8257 8421 8424
subst 8255 8257 8253 8371 8425
subst 8254 8244 8253 8426 8249
+ 5 6013
* 7965 8428
+ 17 6038
* 6182 8430
= 8431 1
+ 6037 7741
+ 8428 8433
+ 6015 7840
+ 8430 8435
= 8436 1
+ 6013 8433
+ 5 8438
+ 6038 8435
+ 17 8440
= 8441 25
= 8440 1
+ 6037 8277
+ 6038 7840
+ 6015 8445
= 8446 7433
refl 8444
law 8448
subst 8447 8277 8251 8281 8449
+ 6038 7433
+ 6015 7401
= 8451 8452
+ 6153 8
+ 6153 1
+ 5 8455
= 8454 8456
all 8457
spec 34 6013 1040
spec 8458 6037 8459
spec 8453 7741 8460
subst 8443 8444 8252 8450 8461
refl 8439
law 8463
subst 8442 8438 8252 8462 8464
+ 8430 1
+ 17 7401
= 8466 8467
spec 5277 6013 5278
spec 8468 8433 8469
subst 8437 8439 8253 8465 8470
* 51 8428
* 17 8428
+ 8472 8473
* 51 8430
* 112 8430
+ 8475 8476
= 8477 1
+ 8428 8473
+ 8430 8476
= 8480 8466
= 8476 1
+ 69 7876
* 112 6038
+ 454 8484
= 8485 1
+ 6037 7876
+ 6015 8484
= 8488 7433
= 8484 1
* 6037 112
spec 7507 112 7508
* 454 127
= 8493 5876
refl 7886
law 8495
subst 8494 69 6037 7642 8496
= 1 8493
spec 7784 112 7785
subst 8498 7886 7876 8499 8496
subst 8490 7886 8491 8497 8500
subst 8490 8491 7741 8492 8501
refl 8487
law 8503
subst 8489 7876 7741 8502 8504
+ 1 8484
= 8485 8506
refl 8483
law 8508
subst 8507 69 6037 7642 8509
subst 8486 8487 8433 8505 8510
* 112 25
+ 454 345
= 8512 8513
spec 6241 5 6242
spec 8514 6013 8515
subst 8482 8483 8433 8511 8516
refl 8479
law 8518
subst 8481 8473 8433 8517 8519
+ 1 8476
= 8477 8521
= 8475 1
+ 222 7544
* 51 6038
+ 1815 8525
= 8526 1
+ 5 7544
+ 17 8525
= 8529 25
spec 56 6013 1040
refl 8528
law 8532
subst 8530 7544 6013 8531 8533
+ 1 8525
= 8526 8535
refl 8524
law 8537
subst 8536 222 5 6832 8538
subst 8527 8528 8428 8534 8539
spec 6839 6013 6845
subst 8523 8524 8428 8540 8541
refl 8474
law 8543
subst 8522 8472 8428 8542 8544
subst 8478 8479 8434 8520 8545
spec 8393 8428 8394
subst 8432 8474 8434 8546 8547
subst 8432 8434 8253 8471 8548
* 7965 8096
* 6182 8087
= 8551 6919
= 8087 1
* 6182 5
* 5520 17
= 8555 1
+ 222 148
+ 1815 146
= 8558 1
+ 5 148
+ 17 146
= 8561 25
refl 8560
law 8563
subst 8562 148 6013 6772 8564
+ 1 146
= 8558 8566
refl 8557
law 8568
subst 8567 222 5 6832 8569
subst 8559 8560 8428 8565 8570
spec 6940 5 6941
subst 8556 8557 8428 8571 8572
= 8087 7369
refl 8096
law 8575
subst 8574 241 6182 6408 8576
subst 8553 8554 8428 8573 8577
refl 8550
law 8579
subst 8552 8096 8428 8578 8580
* 1 8087
= 8240 8582
refl 8234
law 8584
subst 8583 168 7965 8414 8585
subst 8242 8550 8429 8581 8586
subst 8242 8429 8253 8549 8587
subst 8242 8253 8244 8427 8588
subst 8242 8244 1840 8250 8589
subst 8241 8234 1840 8590 8585
* 2074 1
= 8592 8114
= 1 8237
= 8237 1
* 258 241
* 8596 1840
* 608 650
* 8598 2074
* 1 2074
= 8599 8600
* 608 1
= 8602 8171
spec 66 258 1040
spec 8603 241 8604
refl 8597
law 8606
subst 8601 8596 1840 8605 8607
= 1 8599
* 8598 1
* 608 660
= 8610 8611
* 779 5
* 8613 1
* 779 59
= 8614 8615
all 8616
spec 86 258 1040
spec 8617 241 8618
spec 8612 1840 8619
subst 8609 8597 8235 8620 8607
subst 8595 8597 8054 8608 8621
refl 8235
law 8623
subst 8594 8235 8054 8622 8624
refl 8055
law 8626
subst 8593 8054 8235 8625 8627
subst 8239 1840 8234 8591 8628
* 8087 1
* 1885 8630
* 8240 8602
= 8631 8632
* 4994 59
* 779 1
* 657 8635
= 8634 8636
all 8637
* 4126 59
* 806 70
= 8639 8640
all 8641
all 8642
spec 460 168 1040
spec 8643 258 8644
spec 8638 8096 8645
spec 8633 8097 8646
subst 8233 8236 8055 8629 8647
refl 8118
law 8649
subst 8232 8118 8055 8648 8650
refl 8112
law 8652
subst 8231 8055 8118 8651 8653
subst 8117 8120 8103 8229 8654
+ 8109 1
= 8110 8656
refl 8108
law 8658
subst 8657 8053 8056 1040 8659
subst 8111 8112 8103 8655 8660
+ 8089 1
* 2075 8662
+ 8109 8207
= 8663 8664
* 8077 8
+ 8078 8213
= 8666 8667
all 8668
spec 74 1841 1040
spec 8669 8098 8670
spec 8665 1 8671
subst 8106 8108 8103 8661 8672
mp 8104 8105 8673
intro 8674
mp 8095 8100 8675
intro 8676
mp 8086 1040 8677
intro 8678
gen 8679
mp 8059 8075 8680
intro 8681
dne 8682
mp 8052 1040 8683
intro 8684
gen 8685
mp 7944 8043 8686
intro 8687
dne 8688
mp 7941 1040 8689
intro 8690
gen 8691
mp 483 1040 8692
intro 8693
dne 8694
intro 8695
intro 8696
intro 8697
intro 8698
gen 8699
gen 8700
gen 8701
gen 8702
mp 506 7931 8703
intro 8704
* 6008 69
= 8706 1
* 112 83
* 112 69
* 127 8709
= 8710 1
* 112 6343
* 146 148
= 1 8713
spec 8312 70 8313
refl 456
law 8716
subst 8714 456 8712 8715 8717
= 8710 5884
= 8709 1
* 17 148
= 1 8721
= 8721 1
= 8721 70
refl 6343
law 8725
subst 8724 70 7369 7493 8726
subst 8723 7874 7737 7895 8727
subst 8722 6343 7737 8728 8726
* 17 64
= 8282 1
* 1 69
= 8291 59
refl 8732
law 8734
subst 8733 69 6037 7642 8735
* 7369 5
spec 7485 5 7486
* 70 5
= 8303 7369
refl 8739
law 8741
subst 8740 70 7369 7493 8742
= 1 8303
spec 7468 5 7498
subst 8744 8739 8730 8745 8742
subst 8731 8739 8737 8743 8746
subst 8731 8737 8732 8738 8747
subst 8731 8732 7737 8736 8748
= 8709 345
refl 83
law 8751
subst 8750 59 64 7461 8752
subst 8720 8730 7737 8749 8753
subst 8720 7737 6343 8729 8754
refl 8708
law 8756
subst 8719 83 6343 8755 8757
subst 8711 8712 456 8718 8758
spec 6746 59 6749
subst 8707 8708 456 8759 8760
gen 8761
gen 8762
gen 8763
gen 8764
mp 461 8705 8765
intro 8766
spec 443 1 1040
mp 336 8768 1040
* 168 1
* 17 7366
s 8771
= 8770 8772
imp 8773 89
all 8774
imp 8775 89
s 59
* 6 8777
= 8778 447
spec 8774 8777 1040
s 64
* 193 8781
* 1 1
* 1 8783
s 8784
= 8782 8785
subst 314 5 193 1040 3678
s 6
* 6 5
s 8789
* 8788 8790
= 8791 1
+ 8783 8784
+ 8783 8793
+ 8783 8794
+ 1 8795
+ 1 8796
+ 1 8797
+ 51 8798
+ 51 8799
* 193 193
* 193 8801
s 8802
* 6 6
* 6 8804
s 8805
= 1 8806
= 8806 1
+ 8799 51
+ 445 446
+ 445 8810
+ 445 8811
+ 5 8812
+ 5 8813
+ 5 8814
+ 51 8815
+ 8816 51
= 8817 1
+ 8798 51
+ 51 8819
+ 8815 51
+ 51 8821
= 8822 216
= 8821 1
+ 51 8797
+ 1 8825
spec 6875 8797 6877
+ 8797 51
+ 1 8828
+ 8814 51
+ 5 8830
= 8831 8
= 8830 1
+ 51 8796
+ 1 8834
spec 6875 8796 6877
+ 8796 51
+ 1 8837
+ 8813 51
+ 5 8839
= 8840 8
= 8839 1
+ 51 8795
+ 1 8843
spec 6875 8795 6877
+ 8795 51
+ 1 8846
+ 8812 51
+ 5 8848
= 8849 8
= 8848 1
+ 51 8794
+ 8783 8852
+ 445 216
+ 445 1
+ 51 8855
= 8854 8856
+ 7366 8
+ 7366 1
+ 5 8859
= 8858 8860
all 8861
spec 34 8783 1040
spec 8862 51 8863
spec 8857 8794 8864
+ 8794 51
+ 8783 8866
+ 8811 51
+ 445 8868
= 8869 8855
= 8868 1
+ 51 8793
+ 8783 8872
spec 8857 8793 8864
+ 8793 51
+ 8783 8875
+ 8810 51
+ 445 8877
= 8878 8855
= 8877 1
+ 51 8784
+ 8783 8881
spec 8857 8784 8864
+ 8784 51
+ 8783 8884
+ 446 51
+ 445 8886
= 8887 8855
+ 446 1
+ 1 446
= 8889 8890
spec 15 8784 1040
spec 8891 51 8892
refl 8885
law 8894
subst 8888 8884 8881 8893 8895
+ 8810 1
+ 445 8889
= 8897 8898
+ 7366 5
+ 8900 1
= 8901 8858
all 8902
spec 23 8783 1040
spec 8903 8784 8904
spec 8899 51 8905
subst 8880 8885 8882 8896 8906
subst 8880 8882 8872 8883 8907
refl 8876
law 8909
subst 8879 8875 8872 8908 8910
+ 8811 1
+ 445 8897
= 8912 8913
spec 8903 8793 8904
spec 8914 51 8915
subst 8871 8876 8873 8911 8916
subst 8871 8873 8852 8874 8917
refl 8867
law 8919
subst 8870 8866 8852 8918 8920
+ 8812 1
+ 445 8912
= 8922 8923
spec 8903 8794 8904
spec 8924 51 8925
subst 8851 8867 8853 8921 8926
subst 8851 8853 8843 8865 8927
refl 8847
law 8929
subst 8850 8846 8843 8928 8930
+ 8813 1
+ 5 8922
= 8932 8933
spec 22 8795 5320
spec 8934 51 8935
subst 8842 8847 8844 8931 8936
subst 8842 8844 8834 8845 8937
refl 8838
law 8939
subst 8841 8837 8834 8938 8940
+ 8814 1
+ 5 8932
= 8942 8943
spec 22 8796 5320
spec 8944 51 8945
subst 8833 8838 8835 8941 8946
subst 8833 8835 8825 8836 8947
refl 8829
law 8949
subst 8832 8828 8825 8948 8950
+ 8815 1
+ 5 8942
= 8952 8953
spec 22 8797 5320
spec 8954 51 8955
subst 8824 8829 8826 8951 8956
subst 8824 8826 8799 8827 8957
refl 8820
law 8959
subst 8823 8819 8799 8958 8960
+ 8816 1
+ 51 8952
= 8962 8963
spec 7416 8798 7417
spec 8964 51 8965
subst 8818 8820 8800 8961 8966
s 8799
= 1 8817
+ 8799 0
s 8970
+ 8816 0
s 8972
= 8973 193
add0 8799
law 8975
refl 8971
law 8977
subst 8974 8970 8799 8976 8978
addS 8799 0
law 8980
subst 8818 8971 8968 8979 8981
refl 8809
law 8983
subst 8969 8809 8968 8982 8984
= 8806 193
= 8805 1
+ 1 8783
+ 1 8988
+ 51 8989
* 216 8990
+ 5 445
+ 5 8992
+ 51 8993
* 5539 8994
= 8995 1
+ 1 8794
+ 8990 8997
+ 5 8811
+ 8994 8999
= 9000 1
+ 8989 8997
+ 51 9002
+ 8993 8999
+ 51 9004
= 9005 216
= 9004 1
+ 8988 8997
+ 1 9008
+ 8992 8999
+ 5 9010
= 9011 8
= 9010 1
+ 8783 8997
+ 1 9014
+ 445 8999
+ 5 9016
= 9017 8
+ 445 8
+ 5 8855
= 9019 9020
spec 8862 1 8863
spec 9021 8794 9022
refl 9015
law 9024
subst 9018 9014 8796 9023 9025
+ 8992 1
= 9027 9020
spec 22 8783 5320
spec 9028 8997 9029
subst 9013 9015 8797 9026 9030
refl 9009
law 9032
subst 9012 9008 8797 9031 9033
+ 8993 1
+ 5 9027
= 9035 9036
spec 22 8988 5320
spec 9037 8997 9038
subst 9007 9009 8798 9034 9039
refl 9003
law 9041
subst 9006 9002 8798 9040 9042
+ 8994 1
+ 51 9035
= 9044 9045
spec 7416 8989 7417
spec 9046 8997 9047
subst 9001 9003 8799 9043 9048
* 51 8990
* 1 8990
+ 9050 9051
* 51 8994
* 5 8994
+ 9053 9054
= 9055 1
+ 8990 9051
+ 8994 9054
= 9058 9044
= 9054 1
* 1 8989
+ 52 9061
* 5 8993
+ 5371 9063
= 9064 1
+ 1 9061
+ 5 9063
= 9067 8
= 9063 1
* 1 8988
+ 8783 9070
* 5 8992
+ 445 9072
= 9073 8855
* 5 8
+ 445 59
= 9075 9076
spec 73 1 5425
spec 9077 8783 9078
refl 9071
law 9080
subst 9074 9070 8793 9079 9081
spec 9077 8988 9078
subst 9069 9071 8794 9082 9083
refl 9066
law 9085
subst 9068 9061 8794 9084 9086
+ 1 9063
= 9064 9088
refl 9062
law 9090
subst 9089 52 1 5433 9091
subst 9065 9066 8997 9087 9092
spec 5440 8989 5441
subst 9060 9062 8997 9093 9094
refl 9057
law 9096
subst 9059 9051 8997 9095 9097
+ 1 9054
= 9055 9099
= 9053 1
* 51 8989
+ 7541 9102
* 51 8993
+ 7541 9104
= 9105 1
+ 51 9102
+ 51 9104
= 9108 216
= 9104 1
* 51 8988
+ 55 9111
* 51 8992
+ 222 9113
= 9114 1
+ 1 9111
+ 5 9113
= 9117 8
= 9113 1
* 51 8783
+ 55 9120
* 51 445
+ 222 9122
= 9123 1
+ 1 9120
+ 5 9122
= 9126 8
spec 56 8783 1040
refl 9125
law 9129
subst 9127 9120 8783 9128 9130
+ 1 9122
= 9123 9132
refl 9121
law 9134
subst 9133 55 1 5943 9135
subst 9124 9125 8988 9131 9136
spec 6843 1 6844
spec 6842 8783 9138
subst 9119 9121 8988 9137 9139
refl 9116
law 9141
subst 9118 9111 8988 9140 9142
+ 1 9113
= 9114 9144
refl 9112
law 9146
subst 9145 55 1 5943 9147
subst 9115 9116 8989 9143 9148
spec 6842 8988 9138
subst 9110 9112 8989 9149 9150
refl 9107
law 9152
subst 9109 9102 8989 9151 9153
+ 1 9104
= 9105 9155
refl 9103
law 9157
subst 9156 7541 51 7556 9158
subst 9106 9107 8990 9154 9159
spec 7563 8989 7564
subst 9101 9103 8990 9160 9161
refl 9052
law 9163
subst 9100 9050 8990 9162 9164
subst 9056 9057 8998 9098 9165
spec 5543 1 5544
spec 5542 8990 9167
subst 8996 9052 8998 9166 9168
subst 8996 8998 8799 9049 9169
* 216 8801
* 5539 8804
= 9172 5540
= 8804 1
* 216 216
* 5539 5539
= 9176 1
+ 216 8988
spec 7415 8988 8009
* 1 216
+ 7561 9180
* 51 5539
* 5 5539
+ 9182 9183
= 9184 1
+ 216 9180
+ 5539 9183
= 9187 7414
= 9183 1
+ 52 8783
+ 5371 445
+ 1 445
= 9191 9192
refl 9190
law 9194
subst 9193 52 1 5433 9195
spec 5440 1 5441
subst 9189 9190 8988 9196 9197
refl 9186
law 9199
subst 9188 9180 8988 9198 9200
+ 1 9183
= 9184 9202
= 9182 1
+ 7541 222
= 9205 1
+ 51 55
+ 51 222
= 9208 216
refl 9207
law 9210
subst 9209 55 1 5943 9211
+ 1 222
= 9205 9213
refl 7562
law 9215
subst 9214 7541 51 7556 9216
subst 9206 9207 216 9212 9217
spec 7563 1 7564
subst 9204 7562 216 9218 9219
refl 9181
law 9221
subst 9203 7561 216 9220 9222
subst 9185 9186 9178 9201 9223
spec 5542 216 9167
subst 9177 9181 9178 9224 9225
subst 9177 9178 8990 9179 9226
* 216 193
* 5539 6
= 9229 5540
refl 9228
law 9231
subst 9230 193 216 8032 9232
* 1 6
= 8804 9234
refl 8801
law 9236
subst 9235 193 216 8032 9237
subst 9174 9228 9175 9233 9238
subst 9174 9175 8990 9227 9239
refl 9171
law 9241
subst 9173 8801 8990 9240 9242
* 1 8804
= 8805 9244
refl 8802
law 9246
subst 9245 193 216 8032 9247
subst 8987 9171 8991 9243 9248
subst 8987 8991 8799 9170 9249
refl 8803
law 9251
subst 8986 8802 8799 9250 9252
subst 8808 8968 8809 8985 9253
subst 8808 8809 8800 8967 9254
subst 8807 8803 8800 9255 9252
+ 51 216
+ 51 8988
* 9257 9258
+ 51 5539
+ 51 8992
* 9260 9261
= 9262 1
+ 1 8997
+ 51 9264
+ 9258 9265
+ 5 8999
+ 51 9267
+ 9261 9268
= 9269 1
+ 8988 9265
+ 51 9271
+ 8992 9268
+ 51 9273
= 9274 216
= 9273 1
+ 8783 9265
+ 1 9277
+ 445 9268
+ 5 9279
= 9280 8
= 9279 1
+ 8783 9264
+ 51 9283
+ 445 9267
+ 51 9285
= 9286 216
= 9285 1
spec 9021 8997 9022
subst 9288 9015 8797 9026 9289
refl 9284
law 9291
subst 9287 9283 8797 9290 9292
spec 8857 9264 8864
subst 9282 9284 8825 9293 9294
refl 9278
law 9296
subst 9281 9277 8825 9295 9297
spec 9028 9265 9029
subst 9276 9278 8826 9298 9299
subst 9276 8826 8799 8827 9300
refl 9272
law 9302
subst 9275 9271 8799 9301 9303
+ 9261 1
+ 51 9027
= 9305 9306
spec 7416 8988 7417
spec 9307 9265 9308
subst 9270 9272 8800 9304 9309
* 51 9258
* 216 9258
+ 9311 9312
* 51 9261
* 5539 9261
+ 9314 9315
= 9316 1
+ 9258 9312
+ 9261 9315
= 9319 9305
= 9315 1
+ 1 8793
+ 9258 9322
+ 5 8810
+ 9261 9324
= 9325 1
+ 8988 9322
+ 51 9327
+ 8992 9324
+ 51 9329
= 9330 216
= 9329 1
+ 8783 9322
+ 1 9333
+ 445 9324
+ 5 9335
= 9336 8
spec 9021 8793 9022
refl 9334
law 9339
subst 9337 9333 8997 9338 9340
spec 9028 9322 9029
subst 9332 9334 9264 9341 9342
refl 9328
law 9344
subst 9331 9327 9264 9343 9345
spec 9307 9322 9308
subst 9326 9328 9265 9346 9347
* 1 9258
+ 9311 9349
* 5 9261
+ 9314 9351
= 9352 1
+ 9258 9349
+ 9261 9351
= 9355 9305
= 9351 1
+ 52 9070
+ 5371 9072
= 9359 1
+ 1 9070
+ 5 9072
= 9362 8
refl 9361
law 9364
subst 9363 9070 8793 9079 9365
+ 1 9072
= 9359 9367
refl 9358
law 9369
subst 9368 52 1 5433 9370
subst 9360 9361 9322 9366 9371
spec 5440 8988 5441
subst 9357 9358 9322 9372 9373
refl 9354
law 9375
subst 9356 9349 9322 9374 9376
+ 1 9351
= 9352 9378
= 9314 1
+ 7541 9111
+ 7541 9113
= 9382 1
+ 51 9111
+ 51 9113
= 9385 216
refl 9384
law 9387
subst 9386 9111 8988 9140 9388
= 9382 9144
refl 9381
law 9391
subst 9390 7541 51 7556 9392
subst 9383 9384 9258 9389 9393
spec 7563 8988 7564
subst 9380 9381 9258 9394 9395
refl 9350
law 9397
subst 9379 9311 9258 9396 9398
subst 9353 9354 9323 9377 9399
spec 5542 9258 9167
subst 9321 9350 9323 9400 9401
subst 9321 9323 9265 9348 9402
refl 9318
law 9404
subst 9320 9312 9265 9403 9405
+ 1 9315
= 9316 9407
refl 9313
law 9409
subst 9408 9311 9258 9396 9410
subst 9317 9318 9266 9406 9411
* 9260 1
+ 55 5540
= 9413 9414
spec 5543 216 5544
spec 9415 9258 9416
subst 9263 9313 9266 9412 9417
subst 9263 9266 8800 9310 9418
* 193 1
s 9420
* 9257 9421
* 9260 8790
= 9423 9413
= 8790 1
+ 8988 51
+ 8992 51
= 9427 1
+ 51 8783
+ 1 9429
spec 6875 8783 6877
+ 8783 51
+ 1 9432
+ 445 51
+ 5 9434
= 9435 8
= 8855 9192
spec 15 8783 1040
spec 9437 51 9438
refl 9433
law 9440
subst 9436 9432 9429 9439 9441
spec 9028 51 9029
subst 9428 9433 9430 9442 9443
subst 9428 9430 9258 9431 9444
s 8988
= 1 9427
+ 8988 0
s 9448
+ 8992 0
s 9450
= 9451 193
add0 8988
law 9453
refl 9449
law 9455
subst 9452 9448 8988 9454 9456
addS 8988 0
law 9458
subst 9428 9449 9446 9457 9459
refl 9426
law 9461
subst 9447 9426 9446 9460 9462
= 8790 193
= 8789 1
* 216 1
* 5539 5
= 9467 1
+ 55 8783
+ 222 445
= 9470 9192
refl 9469
law 9472
subst 9471 55 1 5943 9473
spec 5542 1 9167
subst 9468 9469 8988 9474 9475
= 8789 64
refl 9420
law 9478
subst 9477 193 216 8032 9479
subst 9465 9466 8988 9476 9480
refl 9421
law 9482
subst 9464 9420 8988 9481 9483
subst 9425 9446 9426 9463 9484
subst 9425 9426 9258 9445 9485
refl 9422
law 9487
subst 9424 9421 9258 9486 9488
* 1 8790
= 8791 9490
s 193
= 8788 1
+ 216 51
+ 5539 51
= 9495 1
+ 51 8013
+ 51 7981
= 9498 216
refl 9497
law 9500
subst 9499 8013 216 8015 9501
spec 7415 51 8009
subst 9496 9497 9257 9502 9503
s 216
= 1 9495
+ 216 0
s 9507
+ 5539 0
s 9509
= 9510 193
add0 216
law 9512
refl 9508
law 9514
subst 9511 9507 216 9513 9515
addS 216 0
law 9517
subst 9496 9508 9505 9516 9518
refl 9494
law 9520
subst 9506 9494 9505 9519 9521
= 8788 193
refl 9492
law 9524
subst 9523 193 216 8032 9525
subst 9493 9505 9494 9522 9526
subst 9493 9494 9257 9504 9527
* 9492 9421
refl 9529
law 9530
subst 9491 9492 9257 9528 9531
subst 8792 9422 9259 9489 9532
subst 8792 9259 8800 9419 9533
subst 8792 8800 8803 9256 9534
subst 8786 193 5 8787 9535
mp 8779 8780 9536
intro 9537
mp 8776 1040 9538
intro 9539
gen 9540
mp 196 8769 9541
intro 9542
dne 9543
intro 9544
gen 9545
mp 453 8767 9546
intro 9547
spec 198 1 1040
= 0 1
imp 9550 89
imp 336 9551
spec 189 0 1040
spec 9552 1 9553
mp 336 9554 1040
subst 317 1 0 1040 2300
mp 9550 9555 9556
intro 9557
mp 192 9549 9558
intro 9559
gen 9560
mp 444 9548 9561
intro 9562
imp 422 89
all 9564
= 3937 17
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 705 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
* 193 5
spec 406 9576 1040
spec 9575 17 9577
imp 713 89
all 9579
imp 9580 89
spec 9579 1 1040
imp 3944 713
* 486 1
+ 9584 5
= 9585 258
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 1556 9590
imp 9591 89
imp 9592 1565
all 9593
= 415 608
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 413 9599
imp 9600 89
= 608 424
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 413 9606
imp 9607 89
imp 9601 9608
all 9609
all 9610
spec 435 112 1040
spec 9611 17 9612
spec 9594 5 9613
spec 9583 1 9614
mp 422 9615 1040
mp 431 9582 9616
intro 9617
mp 9581 1040 9618
intro 9619
gen 9620
mp 9565 9578 9621
intro 9622
dne 9623
gen 9624
gen 9625
gen 9626
mp 442 9563 9627
intro 9628
mp 421 1040 4067
intro 9630
dne 9631
mp 413 1040 9632
mp 419 1040 1040
intro 9634
intro 9635
mp 421 1040 9636
intro 9637
dne 9638
spec 252 1 1040
= 248 1
= 1 4080
subst 9642 415 127 1040 4090
subst 9641 415 424 4091 9643
mp 425 9640 9644
intro 9645
mp 254 1040 9646
intro 9647
gen 9648
mp 418 9639 9649
intro 9650
dne 9651
mp 428 9633 9652
intro 9653
intro 9654
gen 9655
gen 9656
gen 9657
gen 9658
mp 436 9629 9659
intro 9660
= 395 168
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 393 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 405 9671
all 9672
= 7 168
imp 9674 89
all 9675
imp 9676 89
+ 8770 5
= 9678 0
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9677 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
ind 405
+ 58 0
= 9690 0
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 220 9695
imp 9696 89
spec 9686 0 1040
mp 220 1040 7946
* 193 0
+ 9700 0
= 9701 0
spec 9692 0 1040
* 6 0
+ 9704 0
= 9705 1
mul0 193
law 9707
add0 9700
law 9709
subst 9706 9700 0 9708 9710
mp 9702 9703 9711
intro 9712
mp 9694 9699 9713
intro 9714
mp 9697 9698 9715
intro 9716
mp 9688 9689 9717
+ 660 5
= 9719 241
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 7040 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
mp 399 1040 1040
intro 9730
intro 9731
mp 401 1040 9732
intro 9733
dne 9734
+ 4130 5
= 9736 650
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 971 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
= 6 241
imp 9747 89
s 168
+ 9749 1
= 9750 650
imp 9751 89
all 9752
imp 9753 89
+ 660 168
= 9755 241
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9754 9760
imp 9761 89
spec 9744 6 1040
imp 7980 89
= 2132 5
imp 9765 89
all 9766
imp 9767 89
imp 9764 9768
imp 3264 9769
spec 210 6 1040
spec 9770 241 9771
mp 3214 9772 1040
mp 9748 9773 1040
mp 9754 1040 9774
+ 394 6
= 9776 168
spec 9757 1 1040
+ 657 168
= 9779 1
s 395
s 4113
= 9782 193
refl 9781
law 9784
subst 9783 395 17 1040 9785
addS 394 5
law 9787
subst 9780 9781 168 9786 9788
mp 9777 9778 9789
intro 9790
mp 9759 9775 9791
intro 9792
mp 9762 9763 9793
intro 9794
mp 9746 1040 9795
intro 9796
+ 660 0
= 9798 241
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
imp 4889 9803
imp 9804 89
spec 9744 0 1040
spec 220 112 1040
mp 4889 1040 9807
* 241 193
+ 9809 0
= 9810 168
spec 9800 193 1040
+ 4560 0
= 9813 1
+ 394 241
= 4400 1
+ 64 1
+ 64 168
= 9817 9818
= 1 650
= 1 168
refl 6
law 9822
subst 9821 6 241 1040 9823
refl 241
law 9825
subst 9820 241 6 9824 9826
+ 58 6
refl 9828
law 9829
subst 9819 6 241 9827 9830
subst 9816 9776 168 9789 9831
mulS 241 1
law 9833
add0 9809
law 9835
subst 9814 9809 9815 9834 9836
subst 9814 9815 168 9832 9837
mp 9811 9812 9838
intro 9839
mp 9802 9808 9840
intro 9841
mp 9805 9806 9842
intro 9843
mp 9746 1040 9844
intro 9845
mp 9748 9797 9846
intro 9847
dne 9848
mp 9746 1040 9849
intro 9850
gen 9851
mp 398 9735 9852
intro 9853
dne 9854
intro 9855
mp 401 1040 4289
intro 9857
dne 9858
mp 393 9856 9859
mp 9729 1040 9860
intro 9861
gen 9862
mp 404 1040 9863
intro 9864
dne 9865
intro 9866
gen 9867
mp 9673 9718 9868
gen 9869
mp 407 9661 9870
intro 9871
= 8 241
imp 9873 89
all 9874
imp 9875 89
imp 9876 375
imp 336 9877
all 9878
imp 9879 379
imp 9880 89
imp 9881 89
imp 336 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 387 9887
all 9888
= 8 0
imp 9890 89
all 9891
imp 9892 89
imp 9893 375
imp 336 9894
all 9895
imp 9896 200
imp 9897 89
imp 9898 89
imp 336 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
ind 387
= 59 168
imp 9906 89
all 9907
imp 9908 89
imp 9893 9909
imp 336 9910
all 9911
imp 102 89
imp 9912 9913
imp 9914 89
imp 9915 89
imp 220 9916
imp 9917 89
spec 9902 193 1040
= 216 0
imp 9920 89
all 9921
imp 9922 89
spec 181 0 1040
imp 108 336
imp 332 9925
all 9926
spec 125 51 1040
spec 9927 1 9928
spec 9926 0 9929
mp 336 9930 1040
mp 9893 9931 1040
mp 9923 9924 9932
intro 9933
dne 9934
intro 9935
intro 9936
gen 9937
mp 9912 1040 9938
mp 102 9939 3919
intro 9940
mp 9915 9699 9941
intro 9942
mp 9918 9919 9943
intro 9944
mp 9904 9905 9945
= 8 650
imp 9947 89
all 9948
imp 9949 89
imp 9950 375
imp 336 9951
all 9952
imp 724 89
imp 9953 9954
imp 9955 89
imp 9956 89
imp 336 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
* 5 168
= 216 9963
imp 9964 89
all 9965
imp 9966 89
* 17 241
= 59 9968
imp 9969 89
all 9970
imp 9971 89
imp 9876 9972
imp 336 9973
all 9974
= 113 9963
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 9975 9980
imp 9981 89
imp 9982 89
imp 9967 9983
imp 9984 89
spec 9960 9234 1040
= 216 168
imp 9987 89
all 9988
imp 9989 89
spec 343 1 1040
spec 342 6 9991
mp 336 9992 1040
spec 220 5 1040
mp 9990 9993 9994
mp 9967 1040 9995
imp 9821 89
= 70 112
imp 9998 89
all 9999
imp 10000 89
= 70 148
imp 10002 89
all 10003
imp 10004 89
imp 10001 10005
spec 356 1 1040
spec 355 5 10007
spec 10006 168 10008
imp 469 521
imp 336 10010
spec 10011 1 1040
mp 336 10012 1040
spec 358 17 2251
spec 209 168 2249
mp 9876 10015 1040
mp 9997 10016 1040
mp 393 10014 10017
mp 371 10013 10018
mp 375 10009 10019
mp 9972 1040 10020
intro 10021
= 64 9963
spec 9970 5 1040
= 7369 9968
subst 317 1 168 1040 2300
* 1 241
= 394 10027
spec 66 168 1040
spec 10028 5 10029
subst 10025 168 1 10026 10030
mp 10023 10024 10031
intro 10032
mp 9972 1040 10033
intro 10034
mp 9997 10022 10035
intro 10036
dne 10037
intro 10038
intro 10039
gen 10040
mp 9975 1040 10041
= 8 9963
imp 10043 89
all 10044
imp 10045 89
spec 2971 1 2972
spec 4830 9234 10047
mp 121 10048 1040
spec 366 1 1040
spec 365 6 10050
mp 9990 10051 9994
mp 10046 10049 10052
mp 9979 10042 10053
intro 10054
mp 9982 9996 10055
intro 10056
mp 9985 9986 10057
intro 10058
intro 10059
mp 121 1040 1040
intro 10061
intro 10062
mp 380 1040 10063
intro 10064
dne 10065
mp 121 10060 10066
intro 10067
mp 378 1040 1040
intro 10069
intro 10070
mp 380 1040 10071
intro 10072
dne 10073
mp 378 10068 10074
intro 10075
mp 381 1040 1040
intro 10077
intro 10078
mp 383 1040 10079
intro 10080
dne 10081
mp 381 10076 10082
intro 10083
mp 383 1040 3171
intro 10085
dne 10086
mp 336 10084 10087
intro 10088
mp 384 10089 1040
mp 9962 1040 10090
intro 10091
gen 10092
mp 386 1040 10093
intro 10094
dne 10095
intro 10096
gen 10097
mp 9889 9946 10098
gen 10099
mp 389 9872 10100
intro 10101
+ 5374 1
= 10103 69
imp 10104 89
all 10105
imp 10106 89
= 25 5374
imp 10108 89
all 10109
imp 10110 89
= 113 6227
imp 10112 89
all 10113
imp 10114 89
+ 6227 1
= 10116 5
imp 10117 89
all 10118
imp 10119 89
imp 10120 121
imp 10115 10121
spec 4831 5371 4832
spec 10122 59 10123
= 5 5371
spec 4671 5371 4672
= 1 5374
refl 5371
law 10128
subst 10127 5371 5 5397 10129
mp 10125 10126 10130
mp 10111 10124 10131
= 10116 148
imp 10133 89
all 10134
imp 10135 89
imp 336 10136
imp 7066 10137
= 147 6238
imp 10139 89
all 10140
imp 10141 89
imp 108 10142
imp 4881 10143
all 10144
= 2683 112
imp 10146 89
all 10147
imp 10148 89
* 248 17
+ 10150 1
= 10151 148
imp 10152 89
all 10153
imp 10154 89
imp 108 10155
imp 10149 10156
all 10157
all 10158
spec 157 5 1040
spec 10159 5 10160
spec 10145 51 10161
spec 10138 1 10162
mp 3206 10163 3208
mp 336 10164 1040
mp 10107 10132 10165
intro 10166
gen 10167
gen 10168
mp 367 10102 10169
intro 10170
+ 7983 1
= 10172 7981
imp 10173 89
all 10174
imp 10175 89
= 6105 18
imp 10177 89
all 10178
imp 10179 89
imp 10180 4828
all 10181
spec 166 5 1040
spec 10182 1 10183
spec 164 51 10184
= 169 7981
imp 10186 89
all 10187
imp 10188 89
= 10172 168
imp 10190 89
all 10191
imp 10192 89
+ 6390 1
= 10194 241
imp 10195 89
all 10196
imp 10197 89
= 10194 5
imp 10199 89
all 10200
imp 10201 89
imp 3264 10202
imp 10198 10203
+ 5552 1
= 10205 17
imp 10206 89
all 10207
imp 10208 89
= 10205 5
imp 10210 89
all 10211
imp 10212 89
imp 108 10213
imp 10209 10214
all 10215
spec 125 7981 1040
spec 10216 6 10217
spec 10204 8013 10218
= 7981 6
imp 7985 10202
spec 110 7981 1040
spec 10221 6 10222
subst 9821 6 5539 8002 9823
subst 7985 5539 6 10224 7982
mp 10220 10223 10225
mp 10193 10219 10226
= 7 7981
imp 10228 89
all 10229
imp 10230 89
= 754 168
imp 10232 89
all 10233
imp 10234 89
imp 186 3264
imp 10235 10236
spec 3273 193 3274
spec 10237 8013 10238
mp 173 10239 1040
= 193 8013
imp 8012 186
spec 110 193 1040
spec 10242 8013 10243
subst 8016 8013 216 8015 8030
subst 8012 216 8013 10245 8032
mp 10241 10244 10246
mp 10231 10240 10247
mp 10189 10227 10248
mp 10176 10185 10249
intro 10250
gen 10251
gen 10252
mp 360 10171 10253
intro 10254
= 5884 454
imp 10256 89
all 10257
imp 10258 89
* 112 64
= 10260 69
spec 10257 64 1040
* 127 6037
= 10263 1
* 345 5
* 6238 17
= 10266 7369
refl 10265
law 10268
subst 10267 345 17 1040 10269
= 1 10266
spec 6747 1 6748
spec 6273 5 10272
subst 10271 10265 10260 10273 10269
subst 10264 10265 69 10270 10274
mp 10261 10262 10275
intro 10276
mp 10259 1040 10277
intro 10278
gen 10279
mp 348 1040 10280
intro 10281
dne 10282
intro 10283
gen 10284
gen 10285
gen 10286
mp 357 10255 10287
intro 10288
+ 7541 1
= 10290 69
imp 10291 89
all 10292
imp 10293 89
= 216 7541
imp 10295 89
all 10296
imp 10297 89
= 10290 5
imp 10299 89
all 10300
imp 10301 89
imp 10302 336
imp 10298 10303
spec 9927 7541 9928
spec 10304 59 10305
= 51 7541
= 51 1
imp 10308 336
spec 110 51 1040
spec 10309 7541 10310
= 1 7541
refl 7541
law 10313
subst 10312 7541 51 7556 10314
mp 10307 10311 10315
mp 10298 10306 10316
= 10290 148
imp 10318 89
all 10319
imp 10320 89
imp 336 10321
imp 583 10322
= 4900 6238
imp 10324 89
all 10325
imp 10326 89
imp 108 10327
imp 465 10328
all 10329
spec 4915 5 4916
spec 10330 51 10331
spec 10323 1 10332
mp 332 10333 1040
mp 336 10334 1040
mp 10294 10317 10335
intro 10336
intro 10337
gen 10338
gen 10339
mp 344 10289 10340
intro 10341
imp 4112 89
imp 4112 317
= 1 1
imp 10343 10345
imp 10346 89
imp 10344 10347
imp 10348 89
spec 322 1 1040
mp 4112 1040 1040
intro 10351
dne 10352
intro 10353
mp 10344 1040 10354
intro 2300
mp 10346 10355 10356
intro 10357
mp 10349 10350 10358
intro 10359
mp 324 1040 10360
intro 10361
= 5 5
imp 4112 10363
imp 10343 104
imp 10365 89
imp 10364 10366
imp 10367 89
spec 322 5 1040
intro 3678
mp 10364 1040 10370
mp 10365 10371 10354
intro 10372
mp 10368 10369 10373
intro 10374
mp 324 1040 10375
intro 10376
mp 10343 10362 10377
intro 10378
dne 10379
gen 10380
gen 10381
gen 10382
gen 10383
mp 328 10342 10384
intro 10385
= 0 229
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 227 10391
imp 10392 89
= 0 250
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 247 10398
imp 10399 89
= 17 248
imp 10401 1104
imp 10401 89
imp 10403 191
imp 10404 89
imp 10402 10405
imp 10406 89
= 0 277
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 275 10412
imp 10413 89
imp 10414 89
imp 10407 10415
imp 10416 89
imp 10417 89
imp 10400 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 240 10426
all 10427
imp 10428 89
imp 10393 10429
imp 10430 89
imp 10431 89
imp 10393 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
spec 308 0 1040
* 51 0
s 10439
= 216 10440
imp 10441 89
all 10442
imp 10443 89
* 1 10440
+ 10445 0
= 0 10446
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
imp 10444 10451
imp 10452 89
* 241 0
s 10454
= 169 10455
imp 10456 89
all 10457
imp 10458 89
* 1 10455
+ 10460 17
= 0 10461
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
imp 10459 10466
imp 10467 89
* 269 0
s 10469
= 268 10470
imp 10471 89
all 10472
imp 10473 89
* 1 10470
+ 10475 18
= 0 10476
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 10474 10481
imp 10482 89
imp 10483 89
imp 866 10484
imp 10485 89
imp 10486 89
imp 10468 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 240 10495
all 10496
imp 10497 89
imp 10453 10498
imp 10499 89
imp 10500 89
imp 10453 10501
imp 10502 89
spec 10435 0 1040
spec 220 10439 1040
mp 10444 1040 10505
* 0 10440
+ 10507 0
= 0 10508
spec 10448 0 1040
= 1 10508
= 10508 1
+ 0 0
add0 0
law 10514
= 10508 8018
= 10507 1
* 0 51
spec 49 51 1040
= 10507 48
= 10440 193
mul0 51
law 10522
refl 10440
law 10524
subst 10521 10439 0 10523 10525
refl 10507
law 10527
subst 10520 10440 51 10526 10528
subst 10517 10518 0 10519 10529
refl 10508
law 10531
subst 10516 10507 0 10530 10532
subst 10512 10513 0 10515 10533
subst 10511 10508 0 10534 10532
mp 10509 10510 10535
intro 10536
mp 10450 10506 10537
intro 10538
mp 10453 1040 10539
mp 10497 10540 7028
intro 10541
mp 10500 10540 10542
intro 10543
mp 10503 10504 10544
intro 10545
mp 10437 10438 10546
intro 10547
gen 10548
gen 10549
mp 312 10386 10550
intro 10551
imp 97 220
spec 175 0 1040
spec 10553 1 10554
mp 97 10555 7022
gen 10556
mp 221 10552 10557
intro 10558
spec 3273 1 3274
spec 7016 5 10560
spec 3646 1 3647
mp 108 10562 1040
mp 187 10563 1040
mp 186 10561 10564
mp 204 10565 1040
mp 3255 3256 10566
intro 10567
dne 10568
intro 10569
intro 10570
gen 10571
gen 10572
mp 215 10559 10573
intro 10574
mp 192 9549 1040
= 651 112
imp 10577 89
all 10578
imp 10579 89
spec 10578 1 1040
+ 650 5
= 10582 1
= 1 133
refl 135
law 10585
subst 10584 135 17 1040 10586
subst 860 17 135 10587 5195
= 10582 128
+ 51 2978
+ 112 193
+ 127 6
= 1 10592
= 10592 1
+ 112 216
+ 127 5539
= 10596 1
+ 51 113
+ 51 2788
= 10599 216
spec 5777 1 5778
refl 10598
law 10602
subst 10600 113 2978 10601 10603
+ 127 216
+ 51 128
= 10605 10606
spec 5789 51 5790
spec 10607 1 10608
subst 10597 10598 10590 10604 10609
= 10592 128
refl 10591
law 10612
subst 10611 193 216 8032 10613
subst 10594 10595 10590 10610 10614
subst 10593 10591 10590 10615 10613
+ 6182 1
+ 5520 5
= 10618 1
+ 5520 1
= 10620 10606
spec 7416 112 7417
spec 10621 1 10622
subst 10619 10598 10590 10604 10623
= 10582 13
refl 754
law 10626
subst 10625 241 6182 6408 10627
subst 10583 10617 10590 10624 10628
subst 10583 10590 10591 10616 10629
subst 10589 193 5 8787 10630
subst 10583 135 17 10588 10631
mp 7011 10581 10632
intro 10633
mp 10580 1040 10634
intro 10635
gen 10636
mp 196 10576 10637
intro 10638
dne 10639
mp 7014 1040 10640
intro 10641
= 112 1
= 112 113
= 1 6394
refl 7988
law 10646
subst 10645 7988 17 8404 10647
subst 10644 0 1 9556 10648
subst 10643 25 5 1040 10649
mp 37 1040 10650
intro 10651
dne 10652
mp 7014 1040 10653
intro 10654
mp 192 10642 10655
intro 10656
dne 10657
mp 7014 1040 10658
intro 10659
gen 10660
mp 107 1040 10661
intro 10662
dne 10663
intro 10664
intro 10665
gen 10666
gen 10667
mp 211 10575 10668
intro 10669
imp 186 89
= 8 168
imp 10672 89
all 10673
imp 10674 89
imp 10671 10675
all 10676
imp 206 10677
all 10678
imp 97 89
imp 10680 9893
all 10681
ind 206
mp 97 1040 7022
intro 10684
dne 10685
intro 10686
gen 10687
mp 10682 10683 10688
= 25 241
imp 10690 89
all 10691
imp 10692 89
spec 175 1 1040
spec 174 17 10694
imp 9954 469
spec 10696 1 1040
= 651 6
imp 10698 89
all 10699
imp 10700 89
imp 724 10701
spec 175 17 1040
spec 10702 1 10703
mp 121 10704 1040
subst 2180 193 5 8787 10705
mp 7014 1040 10706
intro 10707
mp 379 10697 10708
mp 371 10695 10709
subst 9950 193 5 8787 10710
mp 10693 1040 10711
intro 10712
gen 10713
mp 196 10576 10714
intro 10715
dne 10716
mp 10675 1040 10717
intro 10718
spec 97 6 1040
subst 9876 0 1 9556 10720
mp 10675 1040 10721
intro 10722
mp 192 10719 10723
intro 10724
dne 10725
intro 10726
gen 10727
intro 10728
gen 10729
mp 10679 10689 10730
mp 207 10670 10731
intro 10732
= 193 0
imp 10734 89
= 6 193
imp 10736 89
all 10737
imp 10738 89
imp 10735 10739
imp 198 10740
all 10741
= 0 0
imp 10743 89
= 0 193
imp 10745 89
all 10746
imp 10747 89
imp 10744 10748
ind 198
refl 0
law 10751
mp 10743 1040 10752
intro 10753
dne 10754
intro 10755
mp 10749 10750 10756
= 193 193
spec 10737 1 1040
refl 193
law 10760
mp 10758 10759 10761
intro 10762
intro 10763
intro 10764
gen 10765
mp 10742 10757 10766
mp 199 10733 10767
intro 10768
mp 186 10561 1040
spec 110 1 1040
spec 109 5 10771
subst 314 5 1 1040 3678
mp 317 10772 10773
mp 204 10770 10774
mp 3255 3256 10775
intro 10776
intro 10777
gen 10778
gen 10779
mp 190 10769 10780
intro 10781
nz 1
law 10783
+ 5 193
= 10785 7986
+ 1 6
= 10787 8018
= 6 0
imp 10788 10789
+ 1 168
= 10791 13
= 168 5
imp 10792 10793
all 10794
spec 46 193 1040
spec 10795 0 10796
spec 10790 5 10797
+ 17 6
= 10799 1
= 1 7988
refl 7986
law 10802
subst 10801 7986 5 7992 10803
subst 7964 5 7986 10804 1040
+ 17 5539
= 10806 1
+ 17 216
= 10808 7974
spec 5630 51 5631
spec 10809 1 10810
subst 10807 6874 7961 7972 10811
= 10799 25
refl 10785
law 10814
subst 10813 193 216 8032 10815
subst 10800 6873 7961 10812 10816
subst 10800 7961 7 8007 10817
subst 10800 7 7986 10805 10818
mp 10786 10798 10819
mp 10734 10784 10820
mp 89 1040 10821
intro 10822
gen 10823
mp 179 1040 10824
intro 10825
dne 10826
intro 10827
gen 10828
mp 182 10782 10829
intro 10830
spec 10233 1 1040
+ 241 5
= 10833 193
= 1 135
refl 25
law 10836
subst 10835 25 5 1040 10837
subst 314 5 25 10838 3678
= 10833 1
+ 51 42
s 25
= 1 2040
= 2040 1
+ 42 51
+ 5 112
+ 10846 51
= 10847 1
+ 1 7965
spec 6875 17 6877
+ 1 7983
+ 5 6390
= 10852 8
refl 10851
law 10854
subst 10853 7983 7965 8399 10855
+ 10846 1
= 10857 5628
spec 22 17 5320
spec 10858 51 10859
subst 10848 10851 10849 10856 10860
subst 10848 10849 10841 10850 10861
s 42
= 1 10847
+ 42 0
s 10865
+ 10846 0
s 10867
= 10868 193
add0 42
law 10870
refl 10866
law 10872
subst 10869 10865 42 10871 10873
addS 42 0
law 10875
subst 10848 10866 10863 10874 10876
refl 10845
law 10878
subst 10864 10845 10863 10877 10879
= 2040 193
spec 2979 1 2980
refl 10842
law 10883
subst 10881 25 42 10882 10884
subst 10844 10863 10845 10880 10885
subst 10844 10845 10841 10862 10886
subst 10843 10842 10841 10887 10884
+ 6182 5
= 10889 1
+ 51 135
= 10891 216
refl 7974
law 10893
subst 10892 25 42 10882 10894
= 10617 10598
spec 7416 17 7417
spec 10896 1 10897
subst 10890 7974 10841 10895 10898
= 10833 13
refl 169
law 10901
subst 10900 168 7965 8414 10902
subst 10840 7973 10841 10899 10903
subst 10840 10841 10842 10888 10904
subst 10834 25 5 10839 10905
mp 170 10832 10906
intro 10907
mp 10235 1040 10908
intro 10909
gen 10910
mp 107 1040 10911
intro 10912
dne 10913
intro 10914
gen 10915
gen 10916
mp 176 10831 10917
intro 10918
spec 130 1 1040
+ 113 5
= 10921 18
= 6105 113
= 2788 112
imp 10923 10924
= 2630 8
= 2629 5
imp 10926 10927
all 10928
spec 40 113 1040
spec 10929 17 10930
spec 10925 5 10931
+ 2788 17
= 10933 1
+ 1 10846
+ 133 5
= 1 10936
= 10936 1
+ 17 127
+ 10939 5
= 10940 1
+ 5 2978
spec 32 112 5646
+ 17 2788
= 10944 25
refl 5628
law 10946
subst 10945 113 2978 10601 10947
+ 10939 1
+ 17 128
= 10949 10950
spec 5277 112 5278
spec 10951 1 10952
subst 10941 5628 10942 10948 10953
subst 10941 10942 10935 10943 10954
= 10936 13
spec 5777 5 5778
refl 159
law 10958
subst 10956 135 10846 10957 10959
subst 10938 10857 10935 10955 10960
subst 10937 159 10935 10961 10959
+ 2978 5
+ 5 127
+ 10964 17
= 10965 1
+ 1 135
+ 5 133
= 10968 8
refl 10967
law 10970
subst 10969 135 10846 10957 10971
+ 10964 1
= 10973 5798
spec 22 112 5320
spec 10974 5 10975
subst 10966 10967 10935 10972 10976
= 10933 42
refl 10921
law 10979
subst 10978 113 2978 10601 10980
subst 10934 10963 10935 10977 10981
subst 10934 10935 159 10962 10982
subst 10934 159 18 1040 10983
mp 10922 10932 10984
mp 114 10920 10985
intro 10986
mp 132 1040 10987
intro 10988
gen 10989
mp 162 1040 10990
intro 10991
dne 10992
intro 10993
gen 10994
gen 10995
gen 10996
mp 167 10919 10997
intro 10998
* 248 112
+ 11000 1
= 11001 146
imp 11002 89
all 11003
imp 11004 89
* 258 127
+ 11006 1
= 11007 11000
imp 11008 89
all 11009
imp 11010 89
+ 6013 5884
+ 11000 11012
= 11013 146
spec 11009 11012 1040
+ 6038 64
+ 11006 11016
= 11017 6531
= 1 5159
refl 565
law 11020
subst 11019 565 127 1040 11021
subst 260 127 565 11022 4083
* 5159 5
+ 6038 11024
+ 11006 11025
* 5159 1
= 11026 11027
= 1 2788
refl 113
law 11030
subst 11029 113 17 1040 11031
subst 860 17 113 11032 5195
= 11026 1
+ 6013 6153
+ 5201 11035
+ 64 11036
* 565 113
* 5159 2788
= 1 11039
= 11039 1
+ 5 248
* 11042 2978
+ 17 258
* 11044 10964
= 11045 1
+ 64 6013
+ 5201 6153
+ 11047 11048
+ 6037 6038
* 127 258
+ 5220 11051
+ 11050 11052
= 11053 1
+ 6013 11048
+ 64 11055
+ 6038 11052
+ 6037 11057
= 11058 6056
+ 6038 5247
+ 5220 7401
= 11060 11061
spec 8458 5201 8459
spec 11062 6153 11063
refl 11056
law 11065
subst 11059 11055 11036 11064 11066
+ 11050 1
+ 6037 7401
= 11068 11069
spec 6173 6013 6174
spec 11070 11048 11071
subst 11054 11056 11037 11067 11072
* 5 2978
* 248 2978
+ 11074 11075
* 17 10964
* 258 10964
+ 11077 11078
= 11079 1
+ 11047 11075
+ 11050 11078
= 11082 11068
= 11078 1
+ 5536 11000
+ 5857 11006
= 11086 1
+ 5201 11000
+ 5220 11006
= 11089 5247
spec 5864 112 5865
refl 11088
law 11092
subst 11090 11000 6153 11091 11093
+ 1 11006
= 11086 11095
refl 11085
law 11097
subst 11096 5536 5201 5866 11098
subst 11087 11088 11048 11094 11099
* 258 8
+ 5857 5863
= 11101 11102
* 608 8
* 608 5
+ 11105 8602
= 11104 11106
all 11107
spec 74 248 1040
spec 11108 1 11109
spec 11103 112 11110
subst 11084 11085 11048 11100 11111
refl 11081
law 11113
subst 11083 11075 11048 11112 11114
+ 1 11078
= 11079 11116
= 11077 1
+ 59 6013
+ 69 6038
= 11120 8278
refl 11119
law 11122
subst 11121 59 64 7461 11123
spec 5388 1 5389
spec 72 112 11125
subst 11118 11119 11047 11124 11126
refl 11076
law 11128
subst 11117 11074 11047 11127 11129
subst 11080 11081 11049 11115 11130
* 11044 1
+ 70 5863
= 11132 11133
* 135 1
+ 345 59
= 11135 11136
all 11137
spec 80 5 1040
spec 11138 248 11139
spec 11134 2978 11140
subst 11046 11076 11049 11131 11141
subst 11046 11049 11037 11073 11142
* 11042 113
* 11044 2788
= 11145 11132
refl 11144
law 11147
subst 11146 113 2978 10601 11148
* 1 2788
= 11039 11150
spec 5482 5 5483
refl 11038
law 11153
subst 11151 565 11042 11152 11154
subst 11041 11144 11043 11149 11155
subst 11041 11043 11037 11143 11156
subst 11040 11038 11037 11157 11154
+ 5201 6013
+ 64 11159
+ 6153 11160
+ 5220 6038
+ 6037 11162
+ 11051 11163
= 11164 1
+ 6153 11159
+ 64 11166
+ 11051 11162
+ 6037 11168
= 11169 6056
= 11168 1
+ 6153 6013
+ 5201 11172
+ 11051 6038
+ 5220 11174
= 11175 5247
+ 11051 1
+ 1 11051
= 11177 11178
spec 15 6153 1040
spec 11179 6013 11180
refl 11173
law 11182
subst 11176 11172 11035 11181 11183
+ 11051 5247
+ 5220 11177
= 11185 11186
* 248 608
+ 11188 8
+ 11188 1
+ 5 11190
= 11189 11191
all 11192
spec 34 6153 1040
spec 11193 5201 11194
spec 11187 6013 11195
subst 11171 11173 11036 11184 11196
refl 11167
law 11198
subst 11170 11166 11036 11197 11199
+ 11051 6056
+ 6037 11177
= 11201 11202
spec 11193 64 11194
spec 11203 11159 11204
subst 11165 11167 11037 11200 11205
* 565 1
+ 6013 11207
+ 6153 11208
+ 11051 11025
= 11210 11177
= 11025 1
+ 64 5201
+ 6013 11213
+ 6037 5220
+ 6038 11215
= 11216 1
+ 6013 5201
+ 64 11218
+ 6038 5220
+ 6037 11220
= 11221 6056
spec 8279 5201 8280
refl 11219
law 11224
subst 11222 11218 11159 11223 11225
+ 6038 6056
= 11227 11069
spec 8458 64 8459
spec 11228 5201 11229
subst 11217 11219 11160 11226 11230
= 11025 7401
= 11024 1
* 11042 1
* 11044 5
= 11235 1
+ 59 5536
+ 69 5857
= 11238 1
+ 64 5536
+ 6037 5857
= 11241 6056
refl 11240
law 11243
subst 11242 5536 5201 5866 11244
= 11238 5870
refl 11237
law 11247
subst 11246 59 64 7461 11248
subst 11239 11240 11213 11245 11249
spec 11134 1 11140
subst 11236 11237 11213 11250 11251
= 11024 64
refl 11207
law 11254
subst 11253 565 11042 11152 11255
subst 11233 11234 11213 11252 11256
refl 11208
law 11258
subst 11232 11207 11213 11257 11259
subst 11212 11214 11160 11231 11260
refl 11209
law 11262
subst 11211 11208 11160 11261 11263
+ 1 11025
= 11026 11265
+ 11000 11208
refl 11267
law 11268
subst 11266 11000 6153 11091 11269
subst 11034 11209 11161 11264 11270
subst 11034 11161 11037 11206 11271
subst 11034 11037 11038 11158 11272
subst 11028 113 17 11033 11273
subst 11018 565 127 11023 11274
mp 11014 11015 11275
intro 11276
mp 11011 1040 11277
intro 11278
gen 11279
mp 116 1040 11280
intro 11281
dne 11282
mp 11005 1040 11283
intro 11284
gen 11285
mp 131 1040 11286
intro 11287
dne 11288
intro 11289
intro 11290
gen 11291
gen 11292
gen 11293
gen 11294
mp 158 10999 11295
intro 11296
+ 1238 1
= 11298 133
imp 11299 89
all 11300
imp 11301 89
+ 258 127
+ 11303 1
= 11304 1238
imp 11305 89
all 11306
imp 11307 89
+ 1238 8
= 11309 133
spec 11306 8 1040
+ 11303 18
= 11312 2978
+ 5159 1
= 11312 11314
= 11312 1
+ 112 248
+ 5 11317
+ 1 11318
+ 565 113
+ 5159 2788
= 1 11321
= 11321 1
+ 11042 2978
+ 11044 10964
= 11325 1
+ 1 11317
+ 5 11327
spec 32 11317 5646
+ 248 2978
+ 5 11330
+ 258 10964
+ 17 11332
= 11333 25
= 11332 1
+ 1 1238
+ 5 11303
= 11337 8
spec 5482 112 5483
refl 11336
law 11340
subst 11338 1238 11317 11339 11341
+ 258 8
+ 5 2695
= 11343 11344
+ 608 8
+ 5 2710
= 11346 11347
all 11348
spec 34 248 1040
spec 11349 1 11350
spec 11345 112 11351
subst 11335 11336 11327 11342 11352
refl 11331
law 11354
subst 11334 11330 11327 11353 11355
+ 11044 1
+ 17 2695
= 11357 11358
spec 5277 248 5278
spec 11359 2978 11360
subst 11326 11331 11328 11356 11361
subst 11326 11328 11319 11329 11362
+ 11042 113
+ 11044 2788
= 11365 11357
refl 11364
law 11367
subst 11366 113 2978 10601 11368
+ 1 2788
= 11321 11370
refl 11320
law 11372
subst 11371 565 11042 11152 11373
subst 11323 11364 11324 11369 11374
subst 11323 11324 11319 11363 11375
subst 11322 11320 11319 11376 11373
+ 11317 13
+ 127 258
+ 11379 5329
= 11380 1
+ 1 11042
+ 112 11382
+ 5 11044
+ 127 11384
= 11385 1
+ 112 11042
+ 1 11387
+ 127 11044
+ 5 11389
= 11390 8
+ 127 25
= 11392 10950
spec 5789 5 5790
spec 11393 248 11394
refl 11388
law 11396
subst 11391 11387 11318 11395 11397
spec 5799 11042 5800
subst 11386 11388 11319 11398 11399
+ 248 13
+ 112 11401
+ 258 5329
+ 127 11403
= 11404 128
= 11403 1
+ 1 565
+ 5 5159
= 11408 8
refl 11407
law 11410
subst 11409 565 11042 11152 11411
spec 11345 5 11351
subst 11406 11407 11382 11412 11413
refl 11402
law 11415
subst 11405 11401 11382 11414 11416
+ 11379 1
+ 127 2695
= 11418 11419
+ 565 1
= 11421 5786
all 11422
spec 23 112 1040
spec 11423 248 11424
spec 11420 13 11425
subst 11381 11402 11383 11417 11426
subst 11381 11383 11319 11400 11427
+ 11317 8
+ 11379 18
= 11430 11418
refl 11429
law 11432
subst 11431 8 13 5588 11433
+ 1 18
= 11312 11435
refl 11309
law 11437
subst 11436 1238 11317 11339 11438
subst 11316 11429 11378 11434 11439
subst 11316 11378 11319 11428 11440
subst 11316 11319 11320 11377 11441
subst 11315 113 17 11033 11442
subst 11313 565 127 11023 11443
mp 11310 11311 11444
intro 11445
mp 11308 1040 11446
intro 11447
gen 11448
mp 116 1040 11449
intro 11450
dne 11451
mp 11302 1040 11452
intro 11453
gen 11454
mp 131 1040 11455
intro 11456
dne 11457
intro 11458
intro 11459
gen 11460
gen 11461
gen 11462
gen 11463
mp 145 11297 11464
intro 11465
= 5797 17
spec 10147 8 1040
+ 248 18
= 11469 1
= 11469 13
= 1 2629
subst 11472 2788 112 1040 2795
refl 112
law 11474
subst 1104 112 2788 11473 11475
+ 1 10964
+ 2629 5
= 1 11478
= 11478 1
+ 2975 5
= 11481 1
+ 5 4115
spec 32 127 5646
+ 17 565
= 11485 25
spec 5553 1 5554
refl 5798
law 11488
subst 11486 128 4115 11487 11489
+ 2975 1
+ 17 2683
= 11491 11492
spec 5277 127 5278
spec 11493 1 11494
subst 11482 5798 11483 11490 11495
subst 11482 11483 11477 11484 11496
= 11478 13
spec 5553 5 5554
refl 6105
law 11500
subst 11498 2788 10964 11499 11501
subst 11480 10973 11477 11497 11502
subst 11479 6105 11477 11503 11501
+ 127 13
+ 248 5329
= 11506 1
+ 5 2629
= 11508 8
refl 11370
law 11510
subst 11509 2788 10964 11499 11511
all 11345
spec 34 127 1040
spec 11513 1 11514
spec 5788 5 11515
subst 11507 11370 11477 11512 11516
= 11469 2683
refl 5797
law 11519
subst 11518 8 13 5588 11520
subst 11470 11505 11477 11517 11521
subst 11470 11477 6105 11504 11522
subst 11471 2788 112 11476 11523
subst 11470 113 17 11033 11524
mp 11467 11468 11525
intro 11526
mp 10149 1040 11527
intro 11528
gen 11529
mp 116 1040 11530
intro 11531
dne 11532
mp 4828 1040 11533
intro 11534
gen 11535
mp 116 1040 11536
intro 11537
dne 11538
intro 11539
intro 11540
gen 11541
gen 11542
gen 11543
mp 126 11466 11544
intro 11545
= 7986 1
spec 106 0 1040
= 7988 1
subst 11549 5 1 1040 7992
mp 11547 11548 11550
intro 11551
intro 11552
gen 11553
gen 11554
mp 111 11546 11555
intro 11556
= 8013 193
spec 100 51 1040
= 1 6
subst 11560 193 216 8032 10761
subst 8017 216 193 11561 8015
mp 11558 11559 11562
intro 11563
gen 11564
mp 103 11557 11565
intro 11566
spec 95 1 1040
spec 3 1 1040
mp 3 11568 11569
intro 11570
gen 11571
mp 98 11567 11572
intro 11573
= 8018 1
spec 90 0 1040
mp 11575 11576 8022
intro 11577
gen 11578
mp 93 11574 11579
intro 11580
* 69 193
* 5 193
* 17 11583
= 11582 11584
imp 84 11585
all 11586
* 59 0
* 1 0
* 5 11589
= 11588 11590
ind 84
* 69 0
= 11593 1
* 5 0
* 17 0
= 11596 70
= 1 11595
mul0 1
law 11599
refl 11589
law 11601
subst 11598 11589 0 11600 11602
refl 11595
law 11604
subst 11597 0 11589 11603 11605
= 1 11596
mul0 5
law 11608
subst 11607 11595 0 11609 11605
subst 9550 11595 11590 11606 11610
mul0 59
law 11612
subst 11594 0 11590 11611 11613
mp 11591 11592 11614
* 454 6
= 11616 1
+ 82 69
* 454 5
+ 11619 454
= 11620 1
+ 83 69
+ 8709 454
= 11623 1
+ 59 5
* 17 11625
+ 69 17
* 112 11627
= 11628 345
* 17 6
= 1 11630
mulS 5 1
law 11632
refl 11583
law 11634
subst 11631 11583 11625 11633 11635
refl 11626
law 11637
subst 11629 11625 11583 11636 11638
= 1 11628
+ 69 1
* 112 11641
+ 8709 345
= 11642 11643
spec 6241 59 6242
spec 11644 5 11645
subst 11640 11626 11622 11646 11638
subst 11624 11626 11584 11639 11647
= 11620 7766
refl 11618
law 11650
subst 11649 82 83 1040 11651
subst 11621 11622 11584 11648 11652
mulS 69 1
law 11654
subst 11617 11618 11584 11653 11655
intro 11656
gen 11657
mp 11587 11615 11658
gen 11659
gen 11660
mp 87 11581 11661
intro 11662
* 1612 5
= 11664 1
* 1 18
* 5 1612
= 11667 1
+ 7369 64
+ 6013 6037
= 11670 1
+ 70 64
+ 148 6037
+ 148 1
= 11673 11674
spec 66 1 1040
spec 65 5 11676
refl 11672
law 11678
subst 11675 64 59 11677 11679
+ 1 6037
= 11670 11681
spec 65 17 11676
refl 11669
law 11684
subst 11682 7369 70 11683 11685
subst 11671 11672 77 11680 11686
* 5 113
+ 6013 59
= 11688 11689
spec 73 17 5425
spec 11690 5 11691
subst 11668 11669 77 11687 11692
* 1612 1
* 1 1612
= 11694 11695
spec 66 18 1040
spec 11696 1 11697
subst 11665 11666 77 11693 11698
gen 11699
gen 11700
gen 11701
mp 81 11663 11702
intro 11703
* 17 10785
* 17 193
+ 69 11706
= 11705 11707
imp 72 11708
all 11709
* 5 8018
+ 59 11595
= 11711 11712
ind 72
* 17 7986
= 11715 1
= 69 1
+ 59 0
+ 69 0
= 11719 11641
refl 11718
law 11721
subst 11720 0 11595 11610 11722
= 1 11719
add0 59
law 11725
subst 11724 11718 59 11726 11722
subst 11717 11718 11712 11723 11727
= 11715 70
refl 11711
law 11730
subst 11729 8018 1 8022 11731
subst 11716 59 11712 11728 11732
mp 11713 11714 11733
* 112 10799
= 11735 1
* 17 9
* 112 267
= 11738 1
+ 68 17
* 112 18
+ 11741 112
= 11742 1
+ 71 17
+ 454 148
+ 11745 112
= 11746 1
+ 70 17
+ 69 11748
+ 148 112
+ 454 11750
+ 454 1
= 11751 11752
* 112 6
= 1 11754
mulS 17 1
law 11756
refl 11706
law 11758
subst 11755 11706 11748 11757 11759
refl 11749
law 11761
subst 11753 11748 11706 11760 11762
+ 11745 1
+ 454 11674
= 11764 11765
+ 6008 5
+ 11767 1
+ 6008 8
= 11768 11769
all 11770
spec 23 69 1040
spec 11771 70 11772
spec 11766 17 11773
subst 11747 11749 11707 11763 11774
= 11742 2978
refl 11740
law 11777
subst 11776 68 71 1040 11778
subst 11743 11744 11707 11775 11779
mulS 17 8
law 11781
subst 11739 11740 11707 11780 11782
= 11735 345
addS 5 1
law 11785
refl 11705
law 11787
subst 11784 10785 9 11786 11788
subst 11736 11737 11707 11783 11789
intro 11790
gen 11791
mp 11710 11734 11792
gen 11793
gen 11794
mp 75 11704 11795
intro 11796
= 11583 9576
imp 65 11798
all 11799
= 11589 48
ind 65
= 11595 1
* 0 5
= 1 11804
spec 49 1 1040
refl 48
law 11807
subst 11805 48 0 11806 11808
subst 11803 0 48 11809 11600
mp 11801 11802 11810
= 11630 1
= 11627 1
+ 64 5
* 6 17
= 1 11815
spec 62 1 1040
spec 61 5 11817
refl 9576
law 11819
subst 11816 9576 11814 11818 11820
= 11627 42
refl 11625
law 11823
subst 11822 59 64 1040 11824
subst 11813 11814 9576 11821 11825
subst 11812 11625 9576 11826 11633
intro 11827
gen 11828
mp 11800 11811 11829
gen 11830
mp 67 11797 11831
intro 11832
* 6 193
+ 11583 193
= 11834 11835
imp 61 11836
all 11837
+ 11589 0
= 9700 11839
ind 61
= 9704 1
+ 11595 0
= 1 11843
add0 11589
law 11845
refl 11839
law 11847
subst 11844 11839 11589 11846 11848
subst 9550 11589 11839 11849 11603
subst 11842 0 11839 11850 9708
mp 11840 11841 11851
* 168 6
= 11853 1
+ 8243 168
= 11855 1
+ 60 6
+ 69 5
+ 11858 168
= 11859 1
+ 60 5
s 11861
+ 11858 17
s 11863
= 11864 1
+ 11625 1
s 11866
+ 11627 5
s 11868
= 11869 1
+ 11625 193
+ 11627 6
= 11872 10787
refl 11871
law 11874
subst 11873 11625 11583 11636 11875
= 1 11872
addS 11625 1
law 11878
subst 11877 11871 11867 11879 11875
subst 11870 11871 11835 11876 11880
= 11864 193
+ 11858 1
+ 11641 5
= 11883 11884
+ 548 1
+ 11752 5
= 11886 11887
all 11888
spec 29 59 1040
spec 11889 1 11890
spec 11885 5 11891
refl 11862
law 11893
subst 11882 11861 11866 11892 11894
subst 11865 11867 11835 11881 11895
addS 60 5
law 11897
subst 11860 11862 11835 11896 11898
= 11855 10791
subst 11900 58 60 1040 9830
subst 11856 11857 11835 11899 11901
mulS 6 1
law 11903
subst 11854 9828 11835 11902 11904
intro 11905
gen 11906
mp 11838 11852 11907
gen 11908
mp 63 11833 11909
intro 11910
* 51 193
= 11912 193
imp 56 11913
all 11914
= 10439 0
ind 56
mp 11916 11917 10523
* 51 6
= 11919 1
+ 55 51
+ 222 51
= 11922 1
+ 55 0
s 11924
+ 222 0
s 11926
= 11927 1
s 55
= 223 193
refl 11929
law 11931
subst 11930 55 1 1040 11932
= 11927 193
add0 55
law 11935
refl 11925
law 11937
subst 11934 11924 55 11936 11938
subst 11928 11929 193 11933 11939
addS 55 0
law 11941
subst 11923 11925 193 11940 11942
mulS 51 1
law 11944
subst 11920 11921 193 11943 11945
intro 11946
gen 11947
mp 11915 11918 11948
mp 57 11911 11949
intro 11950
= 5371 1
+ 11589 1
+ 11595 5
= 11954 1
= 11954 13
refl 11953
law 11957
subst 11956 11589 0 11600 11958
subst 11955 2 1 11569 11959
mulS 1 0
law 11961
subst 11952 11953 1 11960 11962
gen 11963
mp 54 11951 11964
intro 11965
* 0 193
= 11967 0
imp 49 11968
all 11969
* 0 0
= 11971 0
ind 49
mul0 0
law 11974
mp 11972 11973 11975
* 0 6
= 11977 1
+ 48 0
+ 11804 0
= 11980 1
add0 48
law 11982
subst 11981 48 0 1040 11983
mulS 0 1
law 11985
subst 11978 11979 0 11984 11986
intro 11987
gen 11988
mp 11970 11976 11989
mp 50 11966 11990
intro 11991
= 113 25
imp 11993 4112
= 128 8
= 127 5
imp 11995 11996
all 11997
spec 40 17 1040
spec 11998 5 11999
spec 11994 1 12000
= 135 1
= 10846 1
spec 14 5 8014
subst 12003 13 8 12004 1040
subst 12002 42 8 12005 10882
mp 36 12001 12006
intro 12007
gen 12008
gen 12009
gen 12010
mp 47 11992 12011
intro 12012
+ 17 193
= 12014 10785
imp 12015 37
imp 38 12016
all 12017
= 7986 8018
imp 12019 104
ind 38
subst 11549 8018 1 8022 1040
subst 3643 7986 1 12022 10804
intro 12023
mp 12020 12021 12024
= 10842 9
inj 25 8
law 12027
+ 112 6
= 12029 1
subst 12030 10785 9 11786 1040
= 1 12029
addS 17 1
law 12033
refl 12014
law 12035
subst 12032 12014 10842 12034 12036
subst 10844 12014 9 12031 12037
mp 12026 12028 12038
mp 36 1040 12039
intro 12040
intro 12041
gen 12042
mp 12018 12025 12043
gen 12044
gen 12045
mp 41 12013 12046
intro 12047
+ 112 18
= 12049 1
+ 1612 5
= 12051 1
+ 5329 1
+ 17 112
+ 12054 1
= 12055 6083
spec 5277 17 5278
spec 12056 1 12057
= 12051 13
spec 2979 5 2980
refl 19
law 12061
subst 12059 18 5329 12060 12062
subst 12052 12053 31 12058 12063
= 1 12051
+ 1612 1
= 12066 6082
spec 6107 5 6108
spec 12067 1 12068
subst 12065 19 20 12069 12062
subst 12050 19 31 12064 12070
gen 12071
gen 12072
gen 12073
mp 35 12048 12074
intro 12075
+ 17 13
+ 135 17
= 1 12078
spec 6107 1 6108
spec 5276 5 12080
refl 26
law 12082
subst 12079 26 12077 12081 12083
= 12049 113
refl 20
law 12086
subst 12085 8 13 5588 12087
subst 12050 12077 26 12084 12088
subst 12052 20 26 12089 12069
gen 12090
gen 12091
gen 12092
mp 30 12076 12093
intro 12094
+ 18 193
+ 17 10785
= 12096 12097
imp 21 12098
all 12099
+ 8 0
+ 5 8018
= 12101 12102
ind 21
+ 18 0
= 12105 1
= 18 25
= 1 7986
refl 8018
law 12109
subst 12108 8018 1 8022 12110
refl 8
law 12112
subst 12107 1 8018 12111 12113
add0 8
law 12115
subst 12106 8 12102 12114 12116
mp 12103 12104 12117
+ 1612 6
= 12119 1
s 19
s 12051
= 12122 1
s 20
s 12049
= 12125 1
+ 17 9
+ 112 267
= 12128 113
= 1 10799
subst 12130 10785 9 11786 10815
refl 12127
law 12132
subst 12129 9 10785 12131 12133
= 1 12128
addS 17 8
law 12136
subst 12135 12127 12124 12137 12133
subst 12126 12127 12097 12134 12138
= 12122 193
refl 12121
law 12141
subst 12140 19 20 1040 12142
subst 12123 12124 12097 12139 12143
addS 18 1
law 12145
subst 12120 12121 12097 12144 12146
intro 12147
gen 12148
mp 12100 12118 12149
gen 12150
gen 12151
mp 24 12095 12152
intro 12153
= 10785 7956
imp 14 12155
all 12156
= 8018 2
ind 14
+ 0 5
= 1 12160
refl 2
law 12162
subst 12161 2 1 11569 12163
subst 11547 1 2 12164 8022
mp 12158 12159 12165
= 267 1
s 13
= 1 7959
spec 11 1 1040
spec 10 5 12170
subst 12169 7956 12168 12171 8034
= 267 193
refl 9
law 12174
subst 12173 8 13 1040 12175
subst 12167 12168 7956 12172 12176
subst 10800 9 7956 12177 11786
intro 12178
gen 12179
mp 12157 12166 12180
gen 12181
mp 16 12154 12182
intro 12183
+ 6 193
s 10785
= 12185 12186
imp 10 12187
all 12188
+ 193 0
= 12190 8019
ind 10
+ 6 0
= 12193 1
subst 10736 1 8018 12111 10761
add0 193
law 12196
subst 12194 193 8019 12195 12197
mp 12191 12192 12198
+ 168 6
= 12200 1
s 7
s 7962
= 12203 1
s 9
s 267
= 12206 193
refl 12205
law 12208
subst 12207 9 10785 12131 12209
= 12203 193
refl 12202
law 12212
subst 12211 7 9 1040 12213
subst 12204 12205 12186 12210 12214
addS 6 1
law 12216
subst 12201 12202 12186 12215 12217
intro 12218
gen 12219
mp 12189 12199 12220
gen 12221
mp 12 12184 12222
intro 12223
+ 0 193
= 12225 193
imp 3 12226
all 12227
= 10513 0
ind 3
mp 12229 12230 10515
+ 0 6
= 12232 1
s 2
s 12160
= 12235 193
refl 12234
law 12237
subst 12236 2 1 1040 12238
addS 0 1
law 12240
subst 12233 12234 193 12239 12241
intro 12242
gen 12243
mp 12228 12231 12244
mp 4 12224 12245"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((n6 = n0) → (n8 = n1)) → ((((n6 = n0) → False) → (n8 = 0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((((n6 = n0) → (n8 = n1)) ∧ (((n6 = n0) → False) → (n8 = 0))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))))))) :=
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
