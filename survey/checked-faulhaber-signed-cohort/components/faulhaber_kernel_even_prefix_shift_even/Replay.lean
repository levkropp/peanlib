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
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
+ 0 1
v n7
= 8 9
imp 10 4
all 11
imp 12 4
v n5
v n3
+ 14 15
= 16 0
imp 13 17
+ 9 1
= 19 0
imp 20 4
all 21
imp 22 4
z
= 15 24
imp 23 25
imp 26 4
imp 18 27
imp 28 4
s 9
+ 30 1
= 31 0
imp 32 4
all 33
imp 34 4
v n2
= 36 24
imp 35 37
v n9
+ 39 15
v n10
= 40 41
s 24
s 43
+ 44 1
v n1
* 43 46
s 47
= 45 48
imp 49 4
all 50
imp 51 4
* 1 48
+ 53 43
= 36 54
imp 55 4
all 56
imp 57 4
imp 58 4
imp 52 59
imp 60 4
s 36
+ 62 1
v n15
= 63 64
imp 65 4
all 66
imp 67 4
s 46
+ 69 1
* 62 15
s 71
= 70 72
imp 73 4
all 74
imp 75 4
v n4
* 1 72
+ 78 46
= 77 79
imp 80 4
all 81
imp 82 4
imp 83 4
imp 76 84
imp 85 4
* 62 46
s 87
+ 88 1
s 62
* 90 15
s 91
= 89 92
imp 93 4
all 94
imp 95 4
* 1 92
+ 97 87
= 77 98
imp 99 4
all 100
imp 101 4
imp 102 4
imp 96 103
imp 104 4
imp 86 105
imp 68 106
all 107
all 108
s 14
+ 110 1
v n13
s 112
* 113 46
s 114
= 111 115
imp 116 4
all 117
imp 118 4
* 1 115
+ 120 14
= 36 121
imp 122 4
all 123
imp 124 4
imp 125 4
imp 119 126
imp 127 4
imp 128 4
imp 109 129
imp 130 4
imp 131 4
imp 61 132
imp 133 4
imp 134 4
all 135
imp 136 4
imp 137 4
all 138
imp 139 4
v n14
= 63 141
imp 142 4
all 143
imp 144 4
imp 145 106
all 146
all 147
s 77
+ 149 1
v n12
s 151
* 152 46
s 153
= 150 154
imp 155 4
all 156
imp 157 4
* 1 154
+ 159 77
= 36 160
imp 161 4
all 162
imp 163 4
imp 164 4
imp 158 165
imp 166 4
imp 167 4
imp 148 168
imp 169 4
imp 170 4
imp 61 171
imp 172 4
imp 173 4
all 174
imp 175 4
imp 176 4
all 177
imp 178 4
v n8
= 63 180
imp 181 4
all 182
imp 183 4
imp 184 106
all 185
all 186
s 15
+ 188 1
s 0
* 190 46
s 191
= 189 192
imp 193 4
all 194
imp 195 4
* 1 192
+ 197 15
= 36 198
imp 199 4
all 200
imp 201 4
imp 202 4
imp 196 203
imp 204 4
imp 205 4
imp 187 206
imp 207 4
imp 208 4
imp 61 209
imp 210 4
imp 211 4
all 212
imp 213 4
imp 214 4
all 215
imp 216 4
* 46 1
* 218 0
= 219 36
imp 220 4
imp 217 221
imp 222 4
imp 223 4
imp 179 224
imp 225 4
imp 226 4
imp 140 227
imp 228 4
imp 229 4
imp 42 230
imp 231 4
imp 232 4
all 233
imp 234 4
imp 235 4
all 236
imp 237 4
imp 238 4
all 239
imp 240 4
imp 241 4
all 242
imp 243 4
imp 13 244
imp 245 4
imp 38 246
imp 247 4
s 41
+ 249 1
+ 39 180
= 250 251
imp 252 4
all 253
imp 254 4
= 1 24
imp 255 256
+ 251 1
= 258 41
imp 259 4
all 260
imp 261 4
v n11
+ 151 263
+ 264 15
= 265 112
v n18
= 63 267
imp 268 4
all 269
imp 270 4
imp 271 106
all 272
all 273
v n16
s 275
* 276 46
s 277
= 111 278
imp 279 4
all 280
imp 281 4
* 1 278
+ 283 14
= 36 284
imp 285 4
all 286
imp 287 4
imp 288 4
imp 282 289
imp 290 4
imp 291 4
imp 274 292
imp 293 4
imp 294 4
imp 61 295
imp 296 4
imp 297 4
all 298
imp 299 4
imp 300 4
all 301
imp 302 4
v n17
+ 304 275
= 63 305
imp 306 4
all 307
imp 308 4
imp 309 106
all 310
all 311
+ 64 141
s 313
* 314 46
s 315
= 150 316
imp 317 4
all 318
imp 319 4
* 1 316
+ 321 77
= 36 322
imp 323 4
all 324
imp 325 4
imp 326 4
imp 320 327
imp 328 4
imp 329 4
imp 312 330
imp 331 4
imp 332 4
imp 61 333
imp 334 4
imp 335 4
all 336
imp 337 4
imp 338 4
all 339
imp 340 4
* 218 77
= 342 36
imp 343 4
imp 217 344
imp 345 4
imp 346 4
imp 341 347
imp 348 4
imp 349 4
imp 303 350
imp 351 4
imp 352 4
imp 266 353
imp 354 4
imp 355 4
all 356
imp 357 4
imp 358 4
all 359
imp 360 4
imp 361 4
all 362
imp 363 4
imp 364 4
all 365
imp 366 4
imp 262 367
imp 368 4
imp 257 369
imp 370 4
= 251 2
imp 372 4
all 373
imp 374 4
= 36 1
imp 375 376
imp 375 4
imp 378 37
imp 379 4
imp 377 380
imp 381 4
imp 382 4
imp 371 383
imp 384 4
imp 385 4
all 386
imp 387 4
+ 180 9
s 389
+ 390 1
= 391 180
imp 392 4
all 393
imp 394 4
imp 395 256
+ 180 1
= 397 389
imp 398 4
all 399
imp 400 4
+ 263 15
+ 263 41
= 402 403
+ 275 64
= 63 405
imp 406 4
all 407
imp 408 4
imp 409 106
all 410
all 411
+ 141 112
s 413
* 414 46
s 415
= 111 416
imp 417 4
all 418
imp 419 4
* 1 416
+ 421 14
= 36 422
imp 423 4
all 424
imp 425 4
imp 426 4
imp 420 427
imp 428 4
imp 429 4
imp 412 430
imp 431 4
imp 432 4
imp 61 433
imp 434 4
imp 435 4
all 436
imp 437 4
imp 438 4
all 439
imp 440 4
= 63 275
imp 442 4
all 443
imp 444 4
imp 445 106
all 446
all 447
s 141
* 449 46
s 450
= 150 451
imp 452 4
all 453
imp 454 4
* 1 451
+ 456 77
= 36 457
imp 458 4
all 459
imp 460 4
imp 461 4
imp 455 462
imp 463 4
imp 464 4
imp 448 465
imp 466 4
imp 467 4
imp 61 468
imp 469 4
imp 470 4
all 471
imp 472 4
imp 473 4
all 474
imp 475 4
imp 476 347
imp 477 4
imp 478 4
imp 441 479
imp 480 4
imp 481 4
imp 404 482
imp 483 4
imp 484 4
all 485
imp 486 4
imp 487 4
all 488
imp 489 4
imp 490 4
all 491
imp 492 4
imp 493 4
all 494
imp 495 4
imp 401 496
imp 497 4
imp 396 498
imp 499 4
= 15 218
imp 501 4
imp 500 502
imp 503 4
imp 504 4
imp 388 505
imp 506 4
imp 507 4
all 508
imp 509 4
imp 510 4
all 511
imp 512 4
= 111 0
imp 514 4
all 515
imp 516 4
imp 517 256
= 8 14
imp 519 4
all 520
imp 521 4
= 40 180
= 63 112
imp 524 4
all 525
imp 526 4
imp 527 106
all 528
all 529
s 263
* 531 46
s 532
= 111 533
imp 534 4
all 535
imp 536 4
* 1 533
+ 538 14
= 36 539
imp 540 4
all 541
imp 542 4
imp 543 4
imp 537 544
imp 545 4
imp 546 4
imp 530 547
imp 548 4
imp 549 4
imp 61 550
imp 551 4
imp 552 4
all 553
imp 554 4
imp 555 4
all 556
imp 557 4
imp 179 347
imp 559 4
imp 560 4
imp 558 561
imp 562 4
imp 563 4
imp 523 564
imp 565 4
imp 566 4
all 567
imp 568 4
imp 569 4
all 570
imp 571 4
imp 572 4
all 573
imp 574 4
imp 575 4
all 576
imp 577 4
imp 522 578
imp 579 4
imp 518 580
imp 581 4
= 46 1
imp 7 583
imp 7 4
= 46 24
imp 585 586
imp 587 4
imp 584 588
imp 589 4
imp 590 4
imp 582 591
imp 592 4
imp 593 4
all 594
imp 595 4
* 36 1
= 46 597
imp 596 598
imp 513 599
imp 248 600
imp 29 601
imp 7 602
all 603
all 604
all 605
all 606
all 607
all 608
all 609
+ 46 1
= 611 36
imp 612 4
all 613
imp 614 4
+ 43 1
= 616 48
imp 617 4
all 618
imp 619 4
+ 53 24
= 36 621
imp 622 4
all 623
imp 624 4
imp 625 4
imp 620 626
imp 627 4
* 149 46
s 629
= 189 630
imp 631 4
all 632
imp 633 4
* 1 630
+ 635 15
= 36 636
imp 637 4
all 638
imp 639 4
imp 640 4
imp 634 641
imp 642 4
= 70 14
imp 644 4
all 645
imp 646 4
* 188 77
s 648
= 63 649
imp 650 4
all 651
imp 652 4
* 1 649
+ 654 36
= 14 655
imp 656 4
all 657
imp 658 4
imp 659 4
imp 653 660
imp 661 4
+ 152 1
= 663 0
imp 664 4
all 665
imp 666 4
imp 667 256
= 8 151
imp 669 4
all 670
imp 671 4
= 40 64
v n20
= 63 674
imp 675 4
all 676
imp 677 4
imp 678 106
all 679
all 680
s 267
* 682 46
s 683
= 111 684
imp 685 4
all 686
imp 687 4
* 1 684
+ 689 14
= 36 690
imp 691 4
all 692
imp 693 4
imp 694 4
imp 688 695
imp 696 4
imp 697 4
imp 681 698
imp 699 4
imp 700 4
imp 61 701
imp 702 4
imp 703 4
all 704
imp 705 4
imp 706 4
all 707
imp 708 4
imp 709 561
imp 710 4
imp 711 4
imp 673 712
imp 713 4
imp 714 4
all 715
imp 716 4
imp 717 4
all 718
imp 719 4
imp 720 4
all 721
imp 722 4
imp 723 4
all 724
imp 725 4
imp 672 726
imp 727 4
imp 668 728
imp 729 4
imp 7 376
imp 585 37
imp 732 4
imp 731 733
imp 734 4
imp 735 4
imp 730 736
imp 737 4
imp 738 4
all 739
imp 740 4
= 111 41
imp 742 4
all 743
imp 744 4
imp 745 256
+ 41 1
= 747 14
imp 748 4
all 749
imp 750 4
+ 112 15
= 752 180
= 150 278
imp 754 4
all 755
imp 756 4
+ 283 77
= 36 758
imp 759 4
all 760
imp 761 4
imp 762 4
imp 757 763
imp 764 4
imp 765 4
imp 274 766
imp 767 4
imp 768 4
imp 61 769
imp 770 4
imp 771 4
all 772
imp 773 4
imp 774 4
all 775
imp 776 4
imp 777 347
imp 778 4
imp 779 4
imp 558 780
imp 781 4
imp 782 4
imp 753 783
imp 784 4
imp 785 4
all 786
imp 787 4
imp 788 4
all 789
imp 790 4
imp 791 4
all 792
imp 793 4
imp 794 4
all 795
imp 796 4
imp 751 797
imp 798 4
imp 746 799
imp 800 4
= 36 218
imp 802 4
imp 801 803
imp 804 4
imp 805 4
imp 741 806
imp 807 4
imp 808 4
all 809
imp 810 4
imp 811 4
all 812
imp 813 4
+ 36 46
s 815
+ 816 1
s 188
* 818 77
s 819
= 817 820
imp 821 4
all 822
imp 823 4
* 1 820
+ 825 815
= 14 826
imp 827 4
all 828
imp 829 4
imp 830 4
imp 824 831
imp 832 4
imp 833 4
imp 814 834
imp 835 4
imp 836 4
imp 662 837
imp 838 4
imp 839 4
all 840
imp 841 4
imp 842 4
all 843
imp 844 4
imp 647 845
all 846
imp 847 4
imp 643 848
imp 849 4
imp 850 4
imp 628 851
imp 852 4
imp 853 4
all 854
imp 855 4
imp 856 4
all 857
imp 858 4
imp 859 256
all 860
imp 615 861
all 862
all 863
all 864
= 15 2
imp 866 4
all 867
imp 868 4
+ 15 1
= 870 77
imp 871 4
all 872
imp 873 4
= 815 15
imp 874 875
+ 77 1
= 877 15
imp 878 4
all 879
imp 880 4
imp 881 586
imp 882 4
imp 876 883
imp 884 4
= 150 15
imp 886 4
all 887
imp 888 4
imp 889 256
+ 0 15
= 891 9
= 63 151
imp 893 4
all 894
imp 895 4
imp 896 106
all 897
all 898
* 249 46
s 900
= 111 901
imp 902 4
all 903
imp 904 4
* 1 901
+ 906 14
= 36 907
imp 908 4
all 909
imp 910 4
imp 911 4
imp 905 912
imp 913 4
imp 914 4
imp 899 915
imp 916 4
imp 917 4
imp 61 918
imp 919 4
imp 920 4
all 921
imp 922 4
imp 923 4
all 924
imp 925 4
= 63 263
imp 927 4
all 928
imp 929 4
imp 930 106
all 931
all 932
s 39
* 934 46
s 935
= 150 936
imp 937 4
all 938
imp 939 4
* 1 936
+ 941 77
= 36 942
imp 943 4
all 944
imp 945 4
imp 946 4
imp 940 947
imp 948 4
imp 949 4
imp 933 950
imp 951 4
imp 952 4
imp 61 953
imp 954 4
imp 955 4
all 956
imp 957 4
imp 958 4
all 959
imp 960 4
imp 961 347
imp 962 4
imp 963 4
imp 926 964
imp 965 4
imp 966 4
imp 892 967
imp 968 4
imp 969 4
all 970
imp 971 4
imp 972 4
all 973
imp 974 4
imp 975 4
all 976
imp 977 4
imp 978 4
all 979
imp 980 4
imp 874 981
imp 982 4
imp 890 983
imp 984 4
+ 180 14
s 986
* 987 46
s 988
= 150 989
imp 990 4
all 991
imp 992 4
* 1 989
+ 994 77
= 36 995
imp 996 4
all 997
imp 998 4
imp 999 4
imp 993 1000
imp 1001 4
+ 39 0
= 70 1003
imp 1004 4
all 1005
imp 1006 4
s 64
+ 1008 1
= 1009 0
imp 1010 4
all 1011
imp 1012 4
imp 1013 256
= 8 64
imp 1015 4
all 1016
imp 1017 4
= 40 267
v n23
= 63 1020
imp 1021 4
all 1022
imp 1023 4
imp 1024 106
all 1025
all 1026
v n21
s 1028
* 1029 46
s 1030
= 111 1031
imp 1032 4
all 1033
imp 1034 4
* 1 1031
+ 1036 14
= 36 1037
imp 1038 4
all 1039
imp 1040 4
imp 1041 4
imp 1035 1042
imp 1043 4
imp 1044 4
imp 1027 1045
imp 1046 4
imp 1047 4
imp 61 1048
imp 1049 4
imp 1050 4
all 1051
imp 1052 4
imp 1053 4
all 1054
imp 1055 4
imp 1056 561
imp 1057 4
imp 1058 4
imp 1019 1059
imp 1060 4
imp 1061 4
all 1062
imp 1063 4
imp 1064 4
all 1065
imp 1066 4
imp 1067 4
all 1068
imp 1069 4
imp 1070 4
all 1071
imp 1072 4
imp 1018 1073
imp 1074 4
imp 1014 1075
imp 1076 4
imp 1077 736
imp 1078 4
imp 1079 4
all 1080
imp 1081 4
= 111 112
imp 1083 4
all 1084
imp 1085 4
imp 1086 256
+ 112 1
= 1088 14
imp 1089 4
all 1090
imp 1091 4
+ 275 15
= 1093 180
= 63 1028
imp 1095 4
all 1096
imp 1097 4
imp 1098 106
all 1099
all 1100
v n19
s 1102
* 1103 46
s 1104
= 150 1105
imp 1106 4
all 1107
imp 1108 4
* 1 1105
+ 1110 77
= 36 1111
imp 1112 4
all 1113
imp 1114 4
imp 1115 4
imp 1109 1116
imp 1117 4
imp 1118 4
imp 1101 1119
imp 1120 4
imp 1121 4
imp 61 1122
imp 1123 4
imp 1124 4
all 1125
imp 1126 4
imp 1127 4
all 1128
imp 1129 4
imp 1130 347
imp 1131 4
imp 1132 4
imp 558 1133
imp 1134 4
imp 1135 4
imp 1094 1136
imp 1137 4
imp 1138 4
all 1139
imp 1140 4
imp 1141 4
all 1142
imp 1143 4
imp 1144 4
all 1145
imp 1146 4
imp 1147 4
all 1148
imp 1149 4
imp 1092 1150
imp 1151 4
imp 1087 1152
imp 1153 4
imp 1154 803
imp 1155 4
imp 1156 4
imp 1082 1157
imp 1158 4
imp 1159 4
all 1160
imp 1161 4
imp 1162 4
all 1163
imp 1164 4
imp 1165 834
imp 1166 4
imp 1167 4
imp 662 1168
imp 1169 4
imp 1170 4
all 1171
imp 1172 4
imp 1173 4
all 1174
imp 1175 4
imp 1007 1176
all 1177
imp 1178 4
imp 1002 1179
imp 1180 4
imp 1181 4
imp 628 1182
imp 1183 4
imp 1184 4
all 1185
imp 1186 4
imp 1187 4
all 1188
imp 1189 4
* 110 46
s 1191
= 189 1192
imp 1193 4
all 1194
imp 1195 4
* 1 1192
+ 1197 15
= 36 1198
imp 1199 4
all 1200
imp 1201 4
imp 1202 4
imp 1196 1203
imp 1204 4
= 70 0
imp 1206 4
all 1207
imp 1208 4
+ 531 1
= 1210 77
imp 1211 4
all 1212
imp 1213 4
imp 1214 256
= 877 263
imp 1216 4
all 1217
imp 1218 4
+ 9 15
= 1220 141
= 63 1102
imp 1222 4
all 1223
imp 1224 4
imp 1225 106
all 1226
all 1227
s 304
* 1229 46
s 1230
= 111 1231
imp 1232 4
all 1233
imp 1234 4
* 1 1231
+ 1236 14
= 36 1237
imp 1238 4
all 1239
imp 1240 4
imp 1241 4
imp 1235 1242
imp 1243 4
imp 1244 4
imp 1228 1245
imp 1246 4
imp 1247 4
imp 61 1248
imp 1249 4
imp 1250 4
all 1251
imp 1252 4
imp 1253 4
all 1254
imp 1255 4
= 150 901
imp 1257 4
all 1258
imp 1259 4
+ 906 77
= 36 1261
imp 1262 4
all 1263
imp 1264 4
imp 1265 4
imp 1260 1266
imp 1267 4
imp 1268 4
imp 899 1269
imp 1270 4
imp 1271 4
imp 61 1272
imp 1273 4
imp 1274 4
all 1275
imp 1276 4
imp 1277 4
all 1278
imp 1279 4
imp 1280 347
imp 1281 4
imp 1282 4
imp 1256 1283
imp 1284 4
imp 1285 4
imp 1221 1286
imp 1287 4
imp 1288 4
all 1289
imp 1290 4
imp 1291 4
all 1292
imp 1293 4
imp 1294 4
all 1295
imp 1296 4
imp 1297 4
all 1298
imp 1299 4
imp 1219 1300
imp 1301 4
imp 1215 1302
imp 1303 4
= 77 2
imp 1305 4
all 1306
imp 1307 4
imp 1308 583
imp 1308 4
imp 1310 586
imp 1311 4
imp 1309 1312
imp 1313 4
imp 1314 4
imp 1304 1315
imp 1316 4
imp 1317 4
all 1318
imp 1319 4
imp 1320 834
imp 1321 4
imp 1322 4
imp 662 1323
imp 1324 4
imp 1325 4
all 1326
imp 1327 4
imp 1328 4
all 1329
imp 1330 4
imp 1209 1331
all 1332
imp 1333 4
imp 1205 1334
imp 1335 4
imp 1336 4
imp 628 1337
imp 1338 4
imp 1339 4
all 1340
imp 1341 4
imp 1342 4
all 1343
imp 1344 4
* 15 1
= 46 1346
imp 1345 1347
imp 1190 1348
all 1349
all 1350
all 1351
imp 985 1352
imp 885 1353
imp 869 1354
all 1355
all 1356
all 1357
all 1358
imp 865 1359
imp 610 1360"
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
v n12
s 246
+ 247 1
v n6
= 248 249
imp 250 76
all 251
imp 252 76
imp 253 161
+ 249 1
= 255 246
imp 256 76
all 257
imp 258 76
v n9
+ 260 99
v n15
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
v n20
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
v n18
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
v n14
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
v n8
= 147 388
imp 389 76
all 390
imp 391 76
imp 392 317
all 393
all 394
s 249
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
imp 395 412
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
* 52 114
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
+ 1 1
= 249 454
imp 455 76
all 456
imp 457 76
= 17 1
imp 458 459
imp 458 76
= 17 0
imp 461 462
imp 463 76
imp 460 464
imp 465 76
imp 466 76
imp 453 467
imp 468 76
imp 469 76
all 470
imp 471 76
v n10
= 322 473
imp 474 76
all 475
imp 476 76
imp 477 161
+ 473 1
= 479 226
imp 480 76
all 481
imp 482 76
v n13
+ 484 99
= 485 388
= 147 484
imp 487 76
all 488
imp 489 76
imp 490 317
all 491
all 492
v n11
s 494
* 495 5
s 496
= 322 497
imp 498 76
all 499
imp 500 76
* 1 497
+ 502 226
= 17 503
imp 504 76
all 505
imp 506 76
imp 507 76
imp 501 508
imp 509 76
imp 510 76
imp 493 511
imp 512 76
imp 513 76
imp 277 514
imp 515 76
imp 516 76
all 517
imp 518 76
imp 519 76
all 520
imp 521 76
= 147 323
imp 523 76
all 524
imp 525 76
imp 526 317
all 527
all 528
v n16
s 530
* 531 5
s 532
= 360 533
imp 534 76
all 535
imp 536 76
* 1 533
+ 538 114
= 17 539
imp 540 76
all 541
imp 542 76
imp 543 76
imp 537 544
imp 545 76
imp 546 76
imp 529 547
imp 548 76
imp 549 76
imp 277 550
imp 551 76
imp 552 76
all 553
imp 554 76
imp 555 76
all 556
imp 557 76
imp 558 429
imp 559 76
imp 560 76
imp 522 561
imp 562 76
imp 563 76
imp 486 564
imp 565 76
imp 566 76
all 567
imp 568 76
imp 569 76
all 570
imp 571 76
imp 572 76
all 573
imp 574 76
imp 575 76
all 576
imp 577 76
imp 483 578
imp 579 76
imp 478 580
imp 581 76
= 17 52
imp 583 76
imp 582 584
imp 585 76
imp 586 76
imp 472 587
imp 588 76
imp 589 76
all 590
imp 591 76
imp 592 76
all 593
imp 594 76
s 18
+ 596 1
s 208
* 598 114
s 599
= 597 600
imp 601 76
all 602
imp 603 76
* 1 600
+ 605 18
= 226 606
imp 607 76
all 608
imp 609 76
imp 610 76
imp 604 611
imp 612 76
imp 613 76
imp 595 614
imp 615 76
imp 616 76
imp 245 617
imp 618 76
imp 619 76
all 620
imp 621 76
imp 622 76
all 623
imp 624 76
imp 230 625
all 626
imp 627 76
imp 225 628
imp 629 76
imp 630 76
imp 207 631
imp 632 76
imp 633 76
all 634
imp 635 76
imp 636 76
all 637
imp 638 76
imp 639 161
all 640
imp 174 641
all 642
all 643
all 644
imp 645 645
= 7 17
imp 647 76
all 648
imp 649 76
imp 170 650
all 651
all 652
= 360 321
imp 654 76
all 655
imp 656 76
+ 211 99
= 658 226
* 210 1
+ 660 17
= 661 226
imp 662 174
imp 659 663
imp 657 664
all 665
all 666
all 667
all 668
all 669
all 670
= 147 208
imp 672 76
all 673
imp 674 76
* 208 1
+ 676 17
= 677 114
imp 678 76
all 679
imp 680 76
imp 681 76
imp 675 682
imp 683 76
= 7 208
imp 685 76
all 686
imp 687 76
+ 676 5
= 689 114
imp 690 76
all 691
imp 692 76
imp 693 76
imp 688 694
imp 695 76
imp 696 91
imp 684 697
all 698
all 699
all 700
all 701
* 284 1
+ 703 5
= 704 114
imp 705 76
all 706
imp 707 76
imp 708 76
imp 288 709
imp 710 76
imp 297 711
all 712
all 713
all 714
all 715
= 7 232
imp 717 76
all 718
imp 719 76
+ 237 5
= 226 721
imp 722 76
all 723
imp 724 76
imp 725 76
imp 720 726
imp 727 76
imp 728 91
imp 245 729
all 730
all 731
all 732
all 733
all 734
= 209 194
imp 736 76
all 737
imp 738 76
+ 199 99
= 17 740
imp 741 76
all 742
imp 743 76
imp 744 76
imp 739 745
imp 746 76
= 7 0
imp 748 76
all 749
imp 750 76
s 388
+ 752 1
= 753 114
imp 754 76
all 755
imp 756 76
imp 757 161
= 115 388
imp 759 76
all 760
imp 761 76
v n7
+ 763 99
= 764 494
= 147 530
imp 766 76
all 767
imp 768 76
imp 769 317
all 770
all 771
s 352
* 773 5
s 774
= 322 775
imp 776 76
all 777
imp 778 76
* 1 775
+ 780 226
= 17 781
imp 782 76
all 783
imp 784 76
imp 785 76
imp 779 786
imp 787 76
imp 788 76
imp 772 789
imp 790 76
imp 791 76
imp 277 792
imp 793 76
imp 794 76
all 795
imp 796 76
imp 797 76
all 798
imp 799 76
= 147 246
imp 801 76
all 802
imp 803 76
imp 804 317
all 805
all 806
s 473
* 808 5
s 809
= 360 810
imp 811 76
all 812
imp 813 76
* 1 810
+ 815 114
= 17 816
imp 817 76
all 818
imp 819 76
imp 820 76
imp 814 821
imp 822 76
imp 823 76
imp 807 824
imp 825 76
imp 826 76
imp 277 827
imp 828 76
imp 829 76
all 830
imp 831 76
imp 832 76
all 833
imp 834 76
imp 835 429
imp 836 76
imp 837 76
imp 800 838
imp 839 76
imp 840 76
imp 765 841
imp 842 76
imp 843 76
all 844
imp 845 76
imp 846 76
all 847
imp 848 76
imp 849 76
all 850
imp 851 76
imp 852 76
all 853
imp 854 76
imp 762 855
imp 856 76
imp 758 857
imp 858 76
= 114 454
imp 860 76
all 861
imp 862 76
imp 863 91
imp 863 76
= 5 0
imp 865 866
imp 867 76
imp 864 868
imp 869 76
imp 870 76
imp 859 871
imp 872 76
imp 873 76
all 874
imp 875 76
imp 876 614
imp 877 76
imp 878 76
imp 245 879
imp 880 76
imp 881 76
all 882
imp 883 76
imp 884 76
all 885
imp 886 76
imp 751 887
all 888
imp 889 76
imp 747 890
imp 891 76
imp 892 76
imp 207 893
imp 894 76
imp 895 76
all 896
imp 897 76
imp 898 76
all 899
imp 900 76
imp 901 161
all 902
all 903
s 210
* 905 5
s 906
= 209 907
imp 908 76
all 909
imp 910 76
* 1 907
+ 912 99
= 17 913
imp 914 76
all 915
imp 916 76
imp 917 76
imp 911 918
imp 919 76
= 7 321
imp 921 76
all 922
imp 923 76
imp 924 625
all 925
imp 926 76
imp 920 927
imp 928 76
imp 929 76
imp 207 930
imp 931 76
imp 932 76
all 933
imp 934 76
imp 935 76
all 936
imp 937 76
= 360 398
imp 939 76
all 940
imp 941 76
+ 403 114
= 17 943
imp 944 76
all 945
imp 946 76
imp 947 76
imp 942 948
imp 949 76
= 7 763
imp 951 76
all 952
imp 953 76
+ 773 1
= 955 249
imp 956 76
all 957
imp 958 76
imp 959 161
= 255 352
imp 961 76
all 962
imp 963 76
v n17
= 261 965
v n22
= 147 967
imp 968 76
all 969
imp 970 76
imp 971 317
all 972
all 973
s 278
* 975 5
s 976
= 322 977
imp 978 76
all 979
imp 980 76
* 1 977
+ 982 226
= 17 983
imp 984 76
all 985
imp 986 76
imp 987 76
imp 981 988
imp 989 76
imp 990 76
imp 974 991
imp 992 76
imp 993 76
imp 277 994
imp 995 76
imp 996 76
all 997
imp 998 76
imp 999 76
all 1000
imp 1001 76
imp 1002 432
imp 1003 76
imp 1004 76
imp 966 1005
imp 1006 76
imp 1007 76
all 1008
imp 1009 76
imp 1010 76
all 1011
imp 1012 76
imp 1013 76
all 1014
imp 1015 76
imp 1016 76
all 1017
imp 1018 76
imp 964 1019
imp 1020 76
imp 960 1021
imp 1022 76
imp 1023 467
imp 1024 76
imp 1025 76
all 1026
imp 1027 76
= 322 246
imp 1029 76
all 1030
imp 1031 76
imp 1032 161
+ 246 1
= 1034 226
imp 1035 76
all 1036
imp 1037 76
+ 262 99
= 1039 388
= 360 326
imp 1041 76
all 1042
imp 1043 76
+ 331 114
= 17 1045
imp 1046 76
all 1047
imp 1048 76
imp 1049 76
imp 1044 1050
imp 1051 76
imp 1052 76
imp 320 1053
imp 1054 76
imp 1055 76
imp 277 1056
imp 1057 76
imp 1058 76
all 1059
imp 1060 76
imp 1061 76
all 1062
imp 1063 76
imp 1064 429
imp 1065 76
imp 1066 76
imp 522 1067
imp 1068 76
imp 1069 76
imp 1040 1070
imp 1071 76
imp 1072 76
all 1073
imp 1074 76
imp 1075 76
all 1076
imp 1077 76
imp 1078 76
all 1079
imp 1080 76
imp 1081 76
all 1082
imp 1083 76
imp 1038 1084
imp 1085 76
imp 1033 1086
imp 1087 76
imp 1088 584
imp 1089 76
imp 1090 76
imp 1028 1091
imp 1092 76
imp 1093 76
all 1094
imp 1095 76
imp 1096 76
all 1097
imp 1098 76
imp 1099 614
imp 1100 76
imp 1101 76
imp 245 1102
imp 1103 76
imp 1104 76
all 1105
imp 1106 76
imp 1107 76
all 1108
imp 1109 76
imp 954 1110
all 1111
imp 1112 76
imp 950 1113
imp 1114 76
imp 1115 76
imp 207 1116
imp 1117 76
imp 1118 76
all 1119
imp 1120 76
imp 1121 76
all 1122
imp 1123 76
s 260
+ 1125 1
= 1126 763
imp 1127 76
all 1128
imp 1129 76
imp 1130 161
+ 763 1
= 1132 260
imp 1133 76
all 1134
imp 1135 76
+ 473 99
= 1137 246
= 147 965
imp 1139 76
all 1140
imp 1141 76
imp 1142 317
all 1143
all 1144
s 262
* 1146 5
s 1147
= 322 1148
imp 1149 76
all 1150
imp 1151 76
* 1 1148
+ 1153 226
= 17 1154
imp 1155 76
all 1156
imp 1157 76
imp 1158 76
imp 1152 1159
imp 1160 76
imp 1161 76
imp 1145 1162
imp 1163 76
imp 1164 76
imp 277 1165
imp 1166 76
imp 1167 76
all 1168
imp 1169 76
imp 1170 76
all 1171
imp 1172 76
= 147 262
imp 1174 76
all 1175
imp 1176 76
imp 1177 317
all 1178
all 1179
s 484
* 1181 5
s 1182
= 360 1183
imp 1184 76
all 1185
imp 1186 76
* 1 1183
+ 1188 114
= 17 1189
imp 1190 76
all 1191
imp 1192 76
imp 1193 76
imp 1187 1194
imp 1195 76
imp 1196 76
imp 1180 1197
imp 1198 76
imp 1199 76
imp 277 1200
imp 1201 76
imp 1202 76
all 1203
imp 1204 76
imp 1205 76
all 1206
imp 1207 76
imp 1208 429
imp 1209 76
imp 1210 76
imp 1173 1211
imp 1212 76
imp 1213 76
imp 1138 1214
imp 1215 76
imp 1216 76
all 1217
imp 1218 76
imp 1219 76
all 1220
imp 1221 76
imp 1222 76
all 1223
imp 1224 76
imp 1225 76
all 1226
imp 1227 76
imp 1136 1228
imp 1229 76
imp 1131 1230
imp 1231 76
= 763 454
imp 1233 76
all 1234
imp 1235 76
imp 1236 459
imp 1236 76
imp 1238 462
imp 1239 76
imp 1237 1240
imp 1241 76
imp 1242 76
imp 1232 1243
imp 1244 76
imp 1245 76
all 1246
imp 1247 76
+ 396 1
= 1249 763
imp 1250 76
all 1251
imp 1252 76
imp 1253 161
= 1132 249
imp 1255 76
all 1256
imp 1257 76
= 1137 260
= 322 362
imp 1260 76
all 1261
imp 1262 76
+ 367 226
= 17 1264
imp 1265 76
all 1266
imp 1267 76
imp 1268 76
imp 1263 1269
imp 1270 76
imp 1271 76
imp 359 1272
imp 1273 76
imp 1274 76
imp 277 1275
imp 1276 76
imp 1277 76
all 1278
imp 1279 76
imp 1280 76
all 1281
imp 1282 76
imp 1283 1211
imp 1284 76
imp 1285 76
imp 1259 1286
imp 1287 76
imp 1288 76
all 1289
imp 1290 76
imp 1291 76
all 1292
imp 1293 76
imp 1294 76
all 1295
imp 1296 76
imp 1297 76
all 1298
imp 1299 76
imp 1258 1300
imp 1301 76
imp 1254 1302
imp 1303 76
imp 1304 584
imp 1305 76
imp 1306 76
imp 1248 1307
imp 1308 76
imp 1309 76
all 1310
imp 1311 76
imp 1312 76
all 1313
imp 1314 76
= 17 8
imp 1316 76
imp 1315 1317
imp 1318 76
imp 1319 76
imp 1124 1320
imp 1321 76
imp 1322 76
all 1323
imp 1324 76
imp 1325 76
all 1326
imp 1327 76
imp 938 1328
all 1329
all 1330
all 1331
all 1332
= 1126 114
imp 1334 76
all 1335
imp 1336 76
imp 1337 161
= 115 260
imp 1339 76
all 1340
imp 1341 76
= 764 246
imp 1173 838
imp 1344 76
imp 1345 76
imp 1343 1346
imp 1347 76
imp 1348 76
all 1349
imp 1350 76
imp 1351 76
all 1352
imp 1353 76
imp 1354 76
all 1355
imp 1356 76
imp 1357 76
all 1358
imp 1359 76
imp 1342 1360
imp 1361 76
imp 1338 1362
imp 1363 76
imp 1364 871
imp 1365 76
imp 1366 76
all 1367
imp 1368 76
imp 1369 614
imp 1370 76
imp 1371 76
imp 245 1372
imp 1373 76
imp 1374 76
all 1375
imp 1376 76
imp 1377 76
all 1378
imp 1379 76
imp 924 1380
all 1381
imp 1382 76
imp 920 1383
imp 1384 76
imp 1385 76
imp 207 1386
imp 1387 76
imp 1388 76
all 1389
imp 1390 76
imp 1391 76
all 1392
imp 1393 76
+ 495 1
= 1395 114
imp 1396 76
all 1397
imp 1398 76
imp 1399 161
= 115 494
imp 1401 76
all 1402
imp 1403 76
= 764 352
v n19
= 147 1406
imp 1407 76
all 1408
imp 1409 76
imp 1410 317
all 1411
all 1412
s 965
* 1414 5
s 1415
= 322 1416
imp 1417 76
all 1418
imp 1419 76
* 1 1416
+ 1421 226
= 17 1422
imp 1423 76
all 1424
imp 1425 76
imp 1426 76
imp 1420 1427
imp 1428 76
imp 1429 76
imp 1413 1430
imp 1431 76
imp 1432 76
imp 277 1433
imp 1434 76
imp 1435 76
all 1436
imp 1437 76
imp 1438 76
all 1439
imp 1440 76
imp 1441 838
imp 1442 76
imp 1443 76
imp 1405 1444
imp 1445 76
imp 1446 76
all 1447
imp 1448 76
imp 1449 76
all 1450
imp 1451 76
imp 1452 76
all 1453
imp 1454 76
imp 1455 76
all 1456
imp 1457 76
imp 1404 1458
imp 1459 76
imp 1400 1460
imp 1461 76
imp 1462 871
imp 1463 76
imp 1464 76
all 1465
imp 1466 76
imp 1467 614
imp 1468 76
imp 1469 76
imp 245 1470
imp 1471 76
imp 1472 76
all 1473
imp 1474 76
imp 1475 76
all 1476
imp 1477 76
imp 954 1478
all 1479
imp 1480 76
imp 950 1481
imp 1482 76
imp 1483 76
imp 207 1484
imp 1485 76
imp 1486 76
all 1487
imp 1488 76
imp 1489 76
all 1490
imp 1491 76
= 1249 226
imp 1493 76
all 1494
imp 1495 76
imp 1496 161
+ 226 1
= 1498 249
imp 1499 76
all 1500
imp 1501 76
+ 388 99
= 1503 260
= 360 497
imp 1505 76
all 1506
imp 1507 76
+ 502 114
= 17 1509
imp 1510 76
all 1511
imp 1512 76
imp 1513 76
imp 1508 1514
imp 1515 76
imp 1516 76
imp 493 1517
imp 1518 76
imp 1519 76
imp 277 1520
imp 1521 76
imp 1522 76
all 1523
imp 1524 76
imp 1525 76
all 1526
imp 1527 76
imp 1528 429
imp 1529 76
imp 1530 76
imp 1283 1531
imp 1532 76
imp 1533 76
imp 1504 1534
imp 1535 76
imp 1536 76
all 1537
imp 1538 76
imp 1539 76
all 1540
imp 1541 76
imp 1542 76
all 1543
imp 1544 76
imp 1545 76
all 1546
imp 1547 76
imp 1502 1548
imp 1549 76
imp 1497 1550
imp 1551 76
= 226 454
imp 1553 76
all 1554
imp 1555 76
imp 1556 91
imp 1556 76
imp 1558 866
imp 1559 76
imp 1557 1560
imp 1561 76
imp 1562 76
imp 1552 1563
imp 1564 76
imp 1565 76
all 1566
imp 1567 76
imp 1568 1317
imp 1569 76
imp 1570 76
imp 1492 1571
imp 1572 76
imp 1573 76
all 1574
imp 1575 76
imp 1576 76
all 1577
imp 1578 76
imp 1394 1579
all 1580
all 1581
all 1582
= 255 763
imp 1584 76
all 1585
imp 1586 76
+ 226 99
= 1588 249
imp 1587 1589
= 99 0
imp 1258 1591
imp 1592 76
imp 1590 1593
imp 1594 76
s 763
+ 1596 1
= 1597 249
imp 1598 76
all 1599
imp 1600 76
imp 1601 462
= 261 473
= 322 1183
imp 1604 76
all 1605
imp 1606 76
+ 1188 226
= 17 1608
imp 1609 76
all 1610
imp 1611 76
imp 1612 76
imp 1607 1613
imp 1614 76
imp 1615 76
imp 1180 1616
imp 1617 76
imp 1618 76
imp 277 1619
imp 1620 76
imp 1621 76
all 1622
imp 1623 76
imp 1624 76
all 1625
imp 1626 76
* 52 249
= 1628 17
imp 1629 76
imp 423 1630
imp 1631 76
imp 1632 76
imp 387 1633
imp 1634 76
imp 1635 76
imp 1627 1636
imp 1637 76
imp 1638 76
imp 1603 1639
imp 1640 76
imp 1641 76
all 1642
imp 1643 76
imp 1644 76
all 1645
imp 1646 76
imp 1647 76
all 1648
imp 1649 76
imp 1650 76
all 1651
imp 1652 76
imp 1587 1653
imp 1654 76
imp 1602 1655
imp 1656 76
+ 808 1
+ 260 388
= 1658 1659
imp 1660 76
all 1661
imp 1662 76
imp 1663 161
+ 1659 1
= 1665 473
imp 1666 76
all 1667
imp 1668 76
+ 246 494
+ 1670 99
= 1671 484
= 322 533
imp 1673 76
all 1674
imp 1675 76
+ 538 226
= 17 1677
imp 1678 76
all 1679
imp 1680 76
imp 1681 76
imp 1676 1682
imp 1683 76
imp 1684 76
imp 529 1685
imp 1686 76
imp 1687 76
imp 277 1688
imp 1689 76
imp 1690 76
all 1691
imp 1692 76
imp 1693 76
all 1694
imp 1695 76
+ 965 530
= 147 1697
imp 1698 76
all 1699
imp 1700 76
imp 1701 317
all 1702
all 1703
+ 262 352
s 1705
* 1706 5
s 1707
= 360 1708
imp 1709 76
all 1710
imp 1711 76
* 1 1708
+ 1713 114
= 17 1714
imp 1715 76
all 1716
imp 1717 76
imp 1718 76
imp 1712 1719
imp 1720 76
imp 1721 76
imp 1704 1722
imp 1723 76
imp 1724 76
imp 277 1725
imp 1726 76
imp 1727 76
all 1728
imp 1729 76
imp 1730 76
all 1731
imp 1732 76
imp 1733 429
imp 1734 76
imp 1735 76
imp 1696 1736
imp 1737 76
imp 1738 76
imp 1672 1739
imp 1740 76
imp 1741 76
all 1742
imp 1743 76
imp 1744 76
all 1745
imp 1746 76
imp 1747 76
all 1748
imp 1749 76
imp 1750 76
all 1751
imp 1752 76
imp 1669 1753
imp 1754 76
imp 1664 1755
imp 1756 76
= 1659 454
imp 1758 76
all 1759
imp 1760 76
imp 1761 459
imp 1761 76
imp 1763 462
imp 1764 76
imp 1762 1765
imp 1766 76
imp 1767 76
imp 1757 1768
imp 1769 76
imp 1770 76
all 1771
imp 1772 76
+ 388 763
s 1774
+ 1775 1
= 1776 388
imp 1777 76
all 1778
imp 1779 76
imp 1780 161
+ 388 1
= 1782 1774
imp 1783 76
all 1784
imp 1785 76
+ 494 99
+ 494 473
= 1787 1788
+ 530 262
= 147 1790
imp 1791 76
all 1792
imp 1793 76
imp 1794 317
all 1795
all 1796
+ 352 484
s 1798
* 1799 5
s 1800
= 322 1801
imp 1802 76
all 1803
imp 1804 76
* 1 1801
+ 1806 226
= 17 1807
imp 1808 76
all 1809
imp 1810 76
imp 1811 76
imp 1805 1812
imp 1813 76
imp 1814 76
imp 1797 1815
imp 1816 76
imp 1817 76
imp 277 1818
imp 1819 76
imp 1820 76
all 1821
imp 1822 76
imp 1823 76
all 1824
imp 1825 76
= 360 775
imp 1827 76
all 1828
imp 1829 76
+ 780 114
= 17 1831
imp 1832 76
all 1833
imp 1834 76
imp 1835 76
imp 1830 1836
imp 1837 76
imp 1838 76
imp 772 1839
imp 1840 76
imp 1841 76
imp 277 1842
imp 1843 76
imp 1844 76
all 1845
imp 1846 76
imp 1847 76
all 1848
imp 1849 76
imp 1850 429
imp 1851 76
imp 1852 76
imp 1826 1853
imp 1854 76
imp 1855 76
imp 1789 1856
imp 1857 76
imp 1858 76
all 1859
imp 1860 76
imp 1861 76
all 1862
imp 1863 76
imp 1864 76
all 1865
imp 1866 76
imp 1867 76
all 1868
imp 1869 76
imp 1786 1870
imp 1871 76
imp 1781 1872
imp 1873 76
= 99 52
imp 1875 76
imp 1874 1876
imp 1877 76
imp 1878 76
imp 1773 1879
imp 1880 76
imp 1881 76
all 1882
imp 1883 76
imp 1884 76
all 1885
imp 1886 76
= 322 249
imp 1888 76
all 1889
imp 1890 76
imp 1891 161
= 255 226
imp 1893 76
all 1894
imp 1895 76
= 261 388
imp 522 432
imp 1898 76
imp 1899 76
imp 1897 1900
imp 1901 76
imp 1902 76
all 1903
imp 1904 76
imp 1905 76
all 1906
imp 1907 76
imp 1908 76
all 1909
imp 1910 76
imp 1911 76
all 1912
imp 1913 76
imp 1896 1914
imp 1915 76
imp 1892 1916
imp 1917 76
imp 458 91
imp 461 866
imp 1920 76
imp 1919 1921
imp 1922 76
imp 1923 76
imp 1918 1924
imp 1925 76
imp 1926 76
all 1927
imp 1928 76
= 5 63
imp 1929 1930
imp 1887 1931
imp 1657 1932
imp 1595 1933
imp 458 1934
all 1935
all 1936
all 1937
all 1938
all 1939
all 1940
all 1941
imp 1942 1942
+ 388 226
s 1944
* 1945 5
s 1946
= 360 1947
imp 1948 76
all 1949
imp 1950 76
* 1 1947
+ 1952 114
= 17 1953
imp 1954 76
all 1955
imp 1956 76
imp 1957 76
imp 1951 1958
imp 1959 76
+ 260 249
= 7 1961
imp 1962 76
all 1963
imp 1964 76
+ 1146 1
= 1966 249
imp 1967 76
all 1968
imp 1969 76
imp 1970 161
= 255 262
imp 1972 76
all 1973
imp 1974 76
= 261 323
v n23
= 147 1977
imp 1978 76
all 1979
imp 1980 76
imp 1981 317
all 1982
all 1983
v n21
s 1985
* 1986 5
s 1987
= 322 1988
imp 1989 76
all 1990
imp 1991 76
* 1 1988
+ 1993 226
= 17 1994
imp 1995 76
all 1996
imp 1997 76
imp 1998 76
imp 1992 1999
imp 2000 76
imp 2001 76
imp 1984 2002
imp 2003 76
imp 2004 76
imp 277 2005
imp 2006 76
imp 2007 76
all 2008
imp 2009 76
imp 2010 76
all 2011
imp 2012 76
imp 2013 432
imp 2014 76
imp 2015 76
imp 1976 2016
imp 2017 76
imp 2018 76
all 2019
imp 2020 76
imp 2021 76
all 2022
imp 2023 76
imp 2024 76
all 2025
imp 2026 76
imp 2027 76
all 2028
imp 2029 76
imp 1975 2030
imp 2031 76
imp 1971 2032
imp 2033 76
imp 2034 467
imp 2035 76
imp 2036 76
all 2037
imp 2038 76
= 322 484
imp 2040 76
all 2041
imp 2042 76
imp 2043 161
+ 484 1
= 2045 226
imp 2046 76
all 2047
imp 2048 76
+ 530 99
= 2050 388
= 147 1985
imp 2052 76
all 2053
imp 2054 76
imp 2055 317
all 2056
all 2057
s 1406
* 2059 5
s 2060
= 360 2061
imp 2062 76
all 2063
imp 2064 76
* 1 2061
+ 2066 114
= 17 2067
imp 2068 76
all 2069
imp 2070 76
imp 2071 76
imp 2065 2072
imp 2073 76
imp 2074 76
imp 2058 2075
imp 2076 76
imp 2077 76
imp 277 2078
imp 2079 76
imp 2080 76
all 2081
imp 2082 76
imp 2083 76
all 2084
imp 2085 76
imp 2086 429
imp 2087 76
imp 2088 76
imp 522 2089
imp 2090 76
imp 2091 76
imp 2051 2092
imp 2093 76
imp 2094 76
all 2095
imp 2096 76
imp 2097 76
all 2098
imp 2099 76
imp 2100 76
all 2101
imp 2102 76
imp 2103 76
all 2104
imp 2105 76
imp 2049 2106
imp 2107 76
imp 2044 2108
imp 2109 76
imp 2110 584
imp 2111 76
imp 2112 76
imp 2039 2113
imp 2114 76
imp 2115 76
all 2116
imp 2117 76
imp 2118 76
all 2119
imp 2120 76
imp 2121 614
imp 2122 76
imp 2123 76
imp 245 2124
imp 2125 76
imp 2126 76
all 2127
imp 2128 76
imp 2129 76
all 2130
imp 2131 76
imp 1965 2132
all 2133
imp 2134 76
imp 1960 2135
imp 2136 76
imp 2137 76
imp 207 2138
imp 2139 76
imp 2140 76
all 2141
imp 2142 76
imp 2143 76
all 2144
imp 2145 76
* 321 5
s 2147
= 209 2148
imp 2149 76
all 2150
imp 2151 76
* 1 2148
+ 2153 99
= 17 2154
imp 2155 76
all 2156
imp 2157 76
imp 2158 76
imp 2152 2159
imp 2160 76
= 7 249
imp 2162 76
all 2163
imp 2164 76
imp 2165 1478
all 2166
imp 2167 76
imp 2161 2168
imp 2169 76
imp 2170 76
imp 207 2171
imp 2172 76
imp 2173 76
all 2174
imp 2175 76
imp 2176 76
all 2177
imp 2178 76
* 99 1
= 5 2180
imp 2179 2181
imp 2146 2182
all 2183
all 2184
+ 388 321
s 2186
* 2187 5
s 2188
= 360 2189
imp 2190 76
all 2191
imp 2192 76
* 1 2189
+ 2194 114
= 17 2195
imp 2196 76
all 2197
imp 2198 76
imp 2199 76
imp 2193 2200
imp 2201 76
+ 260 396
= 7 2203
imp 2204 76
all 2205
imp 2206 76
imp 2207 2132
all 2208
imp 2209 76
imp 2202 2210
imp 2211 76
imp 2212 76
imp 207 2213
imp 2214 76
imp 2215 76
all 2216
imp 2217 76
imp 2218 76
all 2219
imp 2220 76
s 321
* 2222 5
s 2223
= 209 2224
imp 2225 76
all 2226
imp 2227 76
* 1 2224
+ 2229 99
= 17 2230
imp 2231 76
all 2232
imp 2233 76
imp 2234 76
imp 2228 2235
imp 2236 76
= 7 396
imp 2238 76
all 2239
imp 2240 76
imp 2241 1478
all 2242
imp 2243 76
imp 2237 2244
imp 2245 76
imp 2246 76
imp 207 2247
imp 2248 76
imp 2249 76
all 2250
imp 2251 76
imp 2252 76
all 2253
imp 2254 76
imp 2255 2181
imp 2221 2256
all 2257
all 2258
imp 2185 2259
all 2260
+ 763 0
s 2262
* 2263 5
s 2264
= 360 2265
imp 2266 76
all 2267
imp 2268 76
* 1 2265
+ 2270 114
= 17 2271
imp 2272 76
all 2273
imp 2274 76
imp 2275 76
imp 2269 2276
imp 2277 76
+ 388 0
= 7 2279
imp 2280 76
all 2281
imp 2282 76
imp 2283 1110
all 2284
imp 2285 76
imp 2278 2286
imp 2287 76
imp 2288 76
imp 207 2289
imp 2290 76
imp 2291 76
all 2292
imp 2293 76
imp 2294 76
all 2295
imp 2296 76
= 1658 114
imp 2298 76
all 2299
imp 2300 76
imp 2301 161
= 115 473
imp 2303 76
all 2304
imp 2305 76
= 764 484
imp 1696 838
imp 2308 76
imp 2309 76
imp 2307 2310
imp 2311 76
imp 2312 76
all 2313
imp 2314 76
imp 2315 76
all 2316
imp 2317 76
imp 2318 76
all 2319
imp 2320 76
imp 2321 76
all 2322
imp 2323 76
imp 2306 2324
imp 2325 76
imp 2302 2326
imp 2327 76
imp 2328 871
imp 2329 76
imp 2330 76
all 2331
imp 2332 76
imp 2333 614
imp 2334 76
imp 2335 76
imp 245 2336
imp 2337 76
imp 2338 76
all 2339
imp 2340 76
imp 2341 76
all 2342
imp 2343 76
imp 751 2344
all 2345
imp 2346 76
imp 747 2347
imp 2348 76
imp 2349 76
imp 207 2350
imp 2351 76
imp 2352 76
all 2353
imp 2354 76
imp 2355 76
all 2356
imp 2357 76
imp 2358 1930
imp 2297 2359
all 2360
all 2361
ind 2185
= 0 2180
= 1 5
imp 751 1478
all 2366
imp 2367 76
imp 747 2368
imp 2369 76
imp 2370 76
imp 207 2371
imp 2372 76
imp 2373 76
all 2374
imp 2375 76
imp 2376 76
all 2377
imp 2378 76
imp 2379 161
hyp
spec 903 99 2381
spec 2380 1 2382
mp 2358 2383 2381
refl 1
law 2385
subst 2365 1 0 2384 2386
* 99 0
= 1 2388
* 17 0
mul0 17
law 2391
refl 2390
law 2393
subst 2389 2390 0 2392 2394
subst 2364 0 1 2387 2395
* 1596 5
s 2397
= 360 2398
imp 2399 76
all 2400
imp 2401 76
* 1 2398
+ 2403 114
= 17 2404
imp 2405 76
all 2406
imp 2407 76
imp 2408 76
imp 2402 2409
imp 2410 76
= 7 388
imp 2412 76
all 2413
imp 2414 76
imp 2415 1110
all 2416
imp 2417 76
imp 2411 2418
imp 2419 76
imp 2420 76
imp 207 2421
imp 2422 76
imp 2423 76
all 2424
imp 2425 76
imp 2426 76
all 2427
imp 2428 76
* 752 5
s 2430
= 209 2431
imp 2432 76
all 2433
imp 2434 76
* 1 2431
+ 2436 99
= 17 2437
imp 2438 76
all 2439
imp 2440 76
imp 2441 76
imp 2435 2442
imp 2443 76
= 7 260
imp 2445 76
all 2446
imp 2447 76
imp 2448 2132
all 2449
imp 2450 76
imp 2444 2451
imp 2452 76
imp 2453 76
imp 207 2454
imp 2455 76
imp 2456 76
all 2457
imp 2458 76
imp 2459 76
all 2460
imp 2461 76
imp 2462 161
= 1498 226
imp 2464 76
all 2465
imp 2466 76
= 8 249
imp 2468 76
all 2469
imp 2470 76
+ 531 1
= 2472 249
imp 2473 76
all 2474
imp 2475 76
imp 2476 161
= 255 530
imp 2478 76
all 2479
imp 2480 76
= 261 1406
v n24
= 147 2483
imp 2484 76
all 2485
imp 2486 76
imp 2487 317
all 2488
all 2489
s 967
* 2491 5
s 2492
= 322 2493
imp 2494 76
all 2495
imp 2496 76
* 1 2493
+ 2498 226
= 17 2499
imp 2500 76
all 2501
imp 2502 76
imp 2503 76
imp 2497 2504
imp 2505 76
imp 2506 76
imp 2490 2507
imp 2508 76
imp 2509 76
imp 277 2510
imp 2511 76
imp 2512 76
all 2513
imp 2514 76
imp 2515 76
all 2516
imp 2517 76
imp 2518 432
imp 2519 76
imp 2520 76
imp 2482 2521
imp 2522 76
imp 2523 76
all 2524
imp 2525 76
imp 2526 76
all 2527
imp 2528 76
imp 2529 76
all 2530
imp 2531 76
imp 2532 76
all 2533
imp 2534 76
imp 2481 2535
imp 2536 76
imp 2477 2537
imp 2538 76
imp 2539 467
imp 2540 76
imp 2541 76
all 2542
imp 2543 76
= 322 352
imp 2545 76
all 2546
imp 2547 76
imp 2548 161
+ 352 1
= 2550 226
imp 2551 76
all 2552
imp 2553 76
+ 965 99
= 2555 388
= 360 977
imp 2557 76
all 2558
imp 2559 76
+ 982 114
= 17 2561
imp 2562 76
all 2563
imp 2564 76
imp 2565 76
imp 2560 2566
imp 2567 76
imp 2568 76
imp 974 2569
imp 2570 76
imp 2571 76
imp 277 2572
imp 2573 76
imp 2574 76
all 2575
imp 2576 76
imp 2577 76
all 2578
imp 2579 76
imp 2580 429
imp 2581 76
imp 2582 76
imp 522 2583
imp 2584 76
imp 2585 76
imp 2556 2586
imp 2587 76
imp 2588 76
all 2589
imp 2590 76
imp 2591 76
all 2592
imp 2593 76
imp 2594 76
all 2595
imp 2596 76
imp 2597 76
all 2598
imp 2599 76
imp 2554 2600
imp 2601 76
imp 2549 2602
imp 2603 76
imp 2604 584
imp 2605 76
imp 2606 76
imp 2544 2607
imp 2608 76
imp 2609 76
all 2610
imp 2611 76
imp 2612 76
all 2613
imp 2614 76
imp 2615 614
imp 2616 76
imp 2617 76
imp 245 2618
imp 2619 76
imp 2620 76
all 2621
imp 2622 76
imp 2623 76
all 2624
imp 2625 76
imp 230 2626
all 2627
imp 2628 76
imp 225 2629
imp 2630 76
imp 2631 76
imp 207 2632
imp 2633 76
imp 2634 76
all 2635
imp 2636 76
imp 2637 76
all 2638
imp 2639 76
imp 2640 161
all 2641
imp 2471 2642
+ 1414 1
= 2644 249
imp 2645 76
all 2646
imp 2647 76
imp 2648 161
= 255 965
imp 2650 76
all 2651
imp 2652 76
= 261 278
v n25
= 147 2655
imp 2656 76
all 2657
imp 2658 76
imp 2659 317
all 2660
all 2661
s 1977
* 2663 5
s 2664
= 322 2665
imp 2666 76
all 2667
imp 2668 76
* 1 2665
+ 2670 226
= 17 2671
imp 2672 76
all 2673
imp 2674 76
imp 2675 76
imp 2669 2676
imp 2677 76
imp 2678 76
imp 2662 2679
imp 2680 76
imp 2681 76
imp 277 2682
imp 2683 76
imp 2684 76
all 2685
imp 2686 76
imp 2687 76
all 2688
imp 2689 76
imp 2690 432
imp 2691 76
imp 2692 76
imp 2654 2693
imp 2694 76
imp 2695 76
all 2696
imp 2697 76
imp 2698 76
all 2699
imp 2700 76
imp 2701 76
all 2702
imp 2703 76
imp 2704 76
all 2705
imp 2706 76
imp 2653 2707
imp 2708 76
imp 2649 2709
imp 2710 76
imp 2711 467
imp 2712 76
imp 2713 76
all 2714
imp 2715 76
imp 2716 587
imp 2717 76
imp 2718 76
all 2719
imp 2720 76
imp 2721 76
all 2722
imp 2723 76
imp 2724 614
imp 2725 76
imp 2726 76
imp 245 2727
imp 2728 76
imp 2729 76
all 2730
imp 2731 76
imp 2732 76
all 2733
imp 2734 76
imp 230 2735
all 2736
imp 2737 76
imp 225 2738
imp 2739 76
imp 2740 76
imp 207 2741
imp 2742 76
imp 2743 76
all 2744
imp 2745 76
imp 2746 76
all 2747
imp 2748 76
imp 2749 161
all 2750
imp 174 2751
all 2752
mp 645 2381 2381
spec 644 226 2754
spec 2753 114 2755
spec 2643 114 2756
spec 79 114 2381
mp 2467 2757 2758
spec 2463 5 2759
* 208 5
s 2761
= 322 2762
imp 2763 76
all 2764
imp 2765 76
* 1 2762
+ 2767 226
= 17 2768
imp 2769 76
all 2770
imp 2771 76
imp 2772 76
imp 2766 2773
imp 2774 76
= 7 114
imp 2776 76
all 2777
imp 2778 76
imp 2779 2132
all 2780
imp 2781 76
imp 2775 2782
imp 2783 76
imp 2784 76
imp 207 2785
imp 2786 76
imp 2787 76
all 2788
imp 2789 76
imp 2790 76
all 2791
imp 2792 76
+ 114 0
add0 114
law 2795
subst 2793 2794 114 2796 2381
mp 2429 2760 2797
subst 459 0 63 2396 2798
intro 2799
intro 2800
gen 2801
gen 2802
mp 2362 2363 2803
+ 473 763
s 2805
* 2806 5
s 2807
= 360 2808
imp 2809 76
all 2810
imp 2811 76
* 1 2808
+ 2813 114
= 17 2814
imp 2815 76
all 2816
imp 2817 76
imp 2818 76
imp 2812 2819
imp 2820 76
+ 494 388
= 7 2822
imp 2823 76
all 2824
imp 2825 76
= 322 262
imp 2827 76
all 2828
imp 2829 76
imp 2830 161
+ 262 1
= 2832 226
imp 2833 76
all 2834
imp 2835 76
+ 323 99
= 2837 388
= 360 1988
imp 2839 76
all 2840
imp 2841 76
+ 1993 114
= 17 2843
imp 2844 76
all 2845
imp 2846 76
imp 2847 76
imp 2842 2848
imp 2849 76
imp 2850 76
imp 1984 2851
imp 2852 76
imp 2853 76
imp 277 2854
imp 2855 76
imp 2856 76
all 2857
imp 2858 76
imp 2859 76
all 2860
imp 2861 76
imp 2862 429
imp 2863 76
imp 2864 76
imp 522 2865
imp 2866 76
imp 2867 76
imp 2838 2868
imp 2869 76
imp 2870 76
all 2871
imp 2872 76
imp 2873 76
all 2874
imp 2875 76
imp 2876 76
all 2877
imp 2878 76
imp 2879 76
all 2880
imp 2881 76
imp 2836 2882
imp 2883 76
imp 2831 2884
imp 2885 76
imp 2886 584
imp 2887 76
imp 2888 76
imp 2716 2889
imp 2890 76
imp 2891 76
all 2892
imp 2893 76
imp 2894 76
all 2895
imp 2896 76
imp 2897 614
imp 2898 76
imp 2899 76
imp 245 2900
imp 2901 76
imp 2902 76
all 2903
imp 2904 76
imp 2905 76
all 2906
imp 2907 76
imp 2826 2908
all 2909
imp 2910 76
imp 2821 2911
imp 2912 76
imp 2913 76
imp 207 2914
imp 2915 76
imp 2916 76
all 2917
imp 2918 76
imp 2919 76
all 2920
imp 2921 76
= 248 2822
imp 2923 76
all 2924
imp 2925 76
imp 2926 161
+ 2822 1
= 2928 246
imp 2929 76
all 2930
imp 2931 76
+ 352 494
+ 2933 99
= 2934 262
+ 1406 530
= 147 2936
imp 2937 76
all 2938
imp 2939 76
imp 2940 317
all 2941
all 2942
+ 965 352
s 2944
* 2945 5
s 2946
= 360 2947
imp 2948 76
all 2949
imp 2950 76
* 1 2947
+ 2952 114
= 17 2953
imp 2954 76
all 2955
imp 2956 76
imp 2957 76
imp 2951 2958
imp 2959 76
imp 2960 76
imp 2943 2961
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
imp 2972 429
imp 2973 76
imp 2974 76
imp 351 2975
imp 2976 76
imp 2977 76
imp 2935 2978
imp 2979 76
imp 2980 76
all 2981
imp 2982 76
imp 2983 76
all 2984
imp 2985 76
imp 2986 76
all 2987
imp 2988 76
imp 2989 76
all 2990
imp 2991 76
imp 2932 2992
imp 2993 76
imp 2927 2994
imp 2995 76
= 2822 454
imp 2997 76
all 2998
imp 2999 76
imp 3000 459
imp 3000 76
imp 3002 462
imp 3003 76
imp 3001 3004
imp 3005 76
imp 3006 76
imp 2996 3007
imp 3008 76
imp 3009 76
all 3010
imp 3011 76
+ 2806 1
= 3013 473
imp 3014 76
all 3015
imp 3016 76
imp 3017 161
= 479 2805
imp 3019 76
all 3020
imp 3021 76
+ 484 473
= 485 3023
+ 323 262
= 147 3025
imp 3026 76
all 3027
imp 3028 76
imp 3029 317
all 3030
all 3031
+ 530 484
s 3033
* 3034 5
s 3035
= 322 3036
imp 3037 76
all 3038
imp 3039 76
* 1 3036
+ 3041 226
= 17 3042
imp 3043 76
all 3044
imp 3045 76
imp 3046 76
imp 3040 3047
imp 3048 76
imp 3049 76
imp 3032 3050
imp 3051 76
imp 3052 76
imp 277 3053
imp 3054 76
imp 3055 76
all 3056
imp 3057 76
imp 3058 76
all 3059
imp 3060 76
imp 3061 561
imp 3062 76
imp 3063 76
imp 3024 3064
imp 3065 76
imp 3066 76
all 3067
imp 3068 76
imp 3069 76
all 3070
imp 3071 76
imp 3072 76
all 3073
imp 3074 76
imp 3075 76
all 3076
imp 3077 76
imp 3022 3078
imp 3079 76
imp 3018 3080
imp 3081 76
imp 3082 584
imp 3083 76
imp 3084 76
imp 3012 3085
imp 3086 76
imp 3087 76
all 3088
imp 3089 76
imp 3090 76
all 3091
imp 3092 76
= 99 8
imp 3094 76
imp 3093 3095
imp 3096 76
imp 3097 76
imp 2922 3098
imp 3099 76
imp 3100 76
all 3101
imp 3102 76
imp 3103 76
all 3104
s 1945
* 3106 5
s 3107
= 360 3108
imp 3109 76
all 3110
imp 3111 76
* 1 3108
+ 3113 114
= 17 3114
imp 3115 76
all 3116
imp 3117 76
imp 3118 76
imp 3112 3119
imp 3120 76
s 1961
= 7 3122
imp 3123 76
all 3124
imp 3125 76
imp 3126 2132
all 3127
imp 3128 76
imp 3121 3129
imp 3130 76
imp 3131 76
imp 207 3132
imp 3133 76
imp 3134 76
all 3135
imp 3136 76
imp 3137 76
all 3138
imp 3139 76
s 3122
* 3141 5
s 3142
= 209 3143
imp 3144 76
all 3145
imp 3146 76
* 1 3143
+ 3148 99
= 17 3149
imp 3150 76
all 3151
imp 3152 76
imp 3153 76
imp 3147 3154
imp 3155 76
= 7 2806
imp 3157 76
all 3158
imp 3159 76
imp 3160 2626
all 3161
imp 3162 76
imp 3156 3163
imp 3164 76
imp 3165 76
imp 207 3166
imp 3167 76
imp 3168 76
all 3169
imp 3170 76
imp 3171 76
all 3172
imp 3173 76
s 2822
* 3175 5
s 3176
= 360 3177
imp 3178 76
all 3179
imp 3180 76
* 1 3177
+ 3182 114
= 17 3183
imp 3184 76
all 3185
imp 3186 76
imp 3187 76
imp 3181 3188
imp 3189 76
+ 246 260
= 7 3191
imp 3192 76
all 3193
imp 3194 76
+ 324 1
= 3196 249
imp 3197 76
all 3198
imp 3199 76
imp 3200 161
= 255 323
imp 3202 76
all 3203
imp 3204 76
= 261 1985
v n26
= 147 3207
imp 3208 76
all 3209
imp 3210 76
imp 3211 317
all 3212
all 3213
s 2483
* 3215 5
s 3216
= 322 3217
imp 3218 76
all 3219
imp 3220 76
* 1 3217
+ 3222 226
= 17 3223
imp 3224 76
all 3225
imp 3226 76
imp 3227 76
imp 3221 3228
imp 3229 76
imp 3230 76
imp 3214 3231
imp 3232 76
imp 3233 76
imp 277 3234
imp 3235 76
imp 3236 76
all 3237
imp 3238 76
imp 3239 76
all 3240
imp 3241 76
imp 3242 432
imp 3243 76
imp 3244 76
imp 3206 3245
imp 3246 76
imp 3247 76
all 3248
imp 3249 76
imp 3250 76
all 3251
imp 3252 76
imp 3253 76
all 3254
imp 3255 76
imp 3256 76
all 3257
imp 3258 76
imp 3205 3259
imp 3260 76
imp 3201 3261
imp 3262 76
imp 3263 467
imp 3264 76
imp 3265 76
all 3266
imp 3267 76
= 322 530
imp 3269 76
all 3270
imp 3271 76
imp 3272 161
+ 530 1
= 3274 226
imp 3275 76
all 3276
imp 3277 76
+ 1406 99
= 3279 388
= 360 2493
imp 3281 76
all 3282
imp 3283 76
+ 2498 114
= 17 3285
imp 3286 76
all 3287
imp 3288 76
imp 3289 76
imp 3284 3290
imp 3291 76
imp 3292 76
imp 2490 3293
imp 3294 76
imp 3295 76
imp 277 3296
imp 3297 76
imp 3298 76
all 3299
imp 3300 76
imp 3301 76
all 3302
imp 3303 76
imp 3304 429
imp 3305 76
imp 3306 76
imp 522 3307
imp 3308 76
imp 3309 76
imp 3280 3310
imp 3311 76
imp 3312 76
all 3313
imp 3314 76
imp 3315 76
all 3316
imp 3317 76
imp 3318 76
all 3319
imp 3320 76
imp 3321 76
all 3322
imp 3323 76
imp 3278 3324
imp 3325 76
imp 3273 3326
imp 3327 76
imp 3328 584
imp 3329 76
imp 3330 76
imp 3268 3331
imp 3332 76
imp 3333 76
all 3334
imp 3335 76
imp 3336 76
all 3337
imp 3338 76
imp 3339 614
imp 3340 76
imp 3341 76
imp 245 3342
imp 3343 76
imp 3344 76
all 3345
imp 3346 76
imp 3347 76
all 3348
imp 3349 76
imp 3195 3350
all 3351
imp 3352 76
imp 3190 3353
imp 3354 76
imp 3355 76
imp 207 3356
imp 3357 76
imp 3358 76
all 3359
imp 3360 76
imp 3361 76
all 3362
imp 3363 76
+ 1181 1
= 3365 3191
imp 3366 76
all 3367
imp 3368 76
imp 3369 161
+ 3191 1
= 3371 484
imp 3372 76
all 3373
imp 3374 76
+ 262 246
+ 3376 99
= 3377 530
= 322 2061
imp 3379 76
all 3380
imp 3381 76
+ 2066 226
= 17 3383
imp 3384 76
all 3385
imp 3386 76
imp 3387 76
imp 3382 3388
imp 3389 76
imp 3390 76
imp 2058 3391
imp 3392 76
imp 3393 76
imp 277 3394
imp 3395 76
imp 3396 76
all 3397
imp 3398 76
imp 3399 76
all 3400
imp 3401 76
+ 278 965
= 147 3403
imp 3404 76
all 3405
imp 3406 76
imp 3407 317
all 3408
all 3409
s 3025
* 3411 5
s 3412
= 360 3413
imp 3414 76
all 3415
imp 3416 76
* 1 3413
+ 3418 114
= 17 3419
imp 3420 76
all 3421
imp 3422 76
imp 3423 76
imp 3417 3424
imp 3425 76
imp 3426 76
imp 3410 3427
imp 3428 76
imp 3429 76
imp 277 3430
imp 3431 76
imp 3432 76
all 3433
imp 3434 76
imp 3435 76
all 3436
imp 3437 76
imp 3438 429
imp 3439 76
imp 3440 76
imp 3402 3441
imp 3442 76
imp 3443 76
imp 3378 3444
imp 3445 76
imp 3446 76
all 3447
imp 3448 76
imp 3449 76
all 3450
imp 3451 76
imp 3452 76
all 3453
imp 3454 76
imp 3455 76
all 3456
imp 3457 76
imp 3375 3458
imp 3459 76
imp 3370 3460
imp 3461 76
= 3191 454
imp 3463 76
all 3464
imp 3465 76
imp 3466 459
imp 3466 76
imp 3468 462
imp 3469 76
imp 3467 3470
imp 3471 76
imp 3472 76
imp 3462 3473
imp 3474 76
imp 3475 76
all 3476
imp 3477 76
+ 3175 1
= 3479 494
imp 3480 76
all 3481
imp 3482 76
imp 3483 161
+ 494 1
= 3485 2822
imp 3486 76
all 3487
imp 3488 76
+ 352 99
= 3490 2933
= 322 2947
imp 3492 76
all 3493
imp 3494 76
+ 2952 226
= 17 3496
imp 3497 76
all 3498
imp 3499 76
imp 3500 76
imp 3495 3501
imp 3502 76
imp 3503 76
imp 2943 3504
imp 3505 76
imp 3506 76
imp 277 3507
imp 3508 76
imp 3509 76
all 3510
imp 3511 76
imp 3512 76
all 3513
imp 3514 76
= 360 1416
imp 3516 76
all 3517
imp 3518 76
+ 1421 114
= 17 3520
imp 3521 76
all 3522
imp 3523 76
imp 3524 76
imp 3519 3525
imp 3526 76
imp 3527 76
imp 1413 3528
imp 3529 76
imp 3530 76
imp 277 3531
imp 3532 76
imp 3533 76
all 3534
imp 3535 76
imp 3536 76
all 3537
imp 3538 76
imp 3539 429
imp 3540 76
imp 3541 76
imp 3515 3542
imp 3543 76
imp 3544 76
imp 3491 3545
imp 3546 76
imp 3547 76
all 3548
imp 3549 76
imp 3550 76
all 3551
imp 3552 76
imp 3553 76
all 3554
imp 3555 76
imp 3556 76
all 3557
imp 3558 76
imp 3489 3559
imp 3560 76
imp 3484 3561
imp 3562 76
imp 3563 584
imp 3564 76
imp 3565 76
imp 3478 3566
imp 3567 76
imp 3568 76
all 3569
imp 3570 76
imp 3571 76
all 3572
imp 3573 76
imp 3574 1317
imp 3575 76
imp 3576 76
imp 3364 3577
imp 3578 76
imp 3579 76
all 3580
imp 3581 76
imp 3582 76
all 3583
imp 3584 76
imp 3174 3585
imp 924 2908
all 3587
imp 3588 76
imp 920 3589
imp 3590 76
imp 3591 76
imp 207 3592
imp 3593 76
imp 3594 76
all 3595
imp 3596 76
imp 3597 76
all 3598
imp 3599 76
+ 2059 1
= 3601 249
imp 3602 76
all 3603
imp 3604 76
imp 3605 161
= 255 1406
imp 3607 76
all 3608
imp 3609 76
= 261 967
v n27
= 147 3612
imp 3613 76
all 3614
imp 3615 76
imp 3616 317
all 3617
all 3618
s 2655
* 3620 5
s 3621
= 322 3622
imp 3623 76
all 3624
imp 3625 76
* 1 3622
+ 3627 226
= 17 3628
imp 3629 76
all 3630
imp 3631 76
imp 3632 76
imp 3626 3633
imp 3634 76
imp 3635 76
imp 3619 3636
imp 3637 76
imp 3638 76
imp 277 3639
imp 3640 76
imp 3641 76
all 3642
imp 3643 76
imp 3644 76
all 3645
imp 3646 76
imp 3647 432
imp 3648 76
imp 3649 76
imp 3611 3650
imp 3651 76
imp 3652 76
all 3653
imp 3654 76
imp 3655 76
all 3656
imp 3657 76
imp 3658 76
all 3659
imp 3660 76
imp 3661 76
all 3662
imp 3663 76
imp 3610 3664
imp 3665 76
imp 3606 3666
imp 3667 76
imp 3668 467
imp 3669 76
imp 3670 76
all 3671
imp 3672 76
= 322 965
imp 3674 76
all 3675
imp 3676 76
imp 3677 161
+ 965 1
= 3679 226
imp 3680 76
all 3681
imp 3682 76
+ 278 99
= 3684 388
= 360 2665
imp 3686 76
all 3687
imp 3688 76
+ 2670 114
= 17 3690
imp 3691 76
all 3692
imp 3693 76
imp 3694 76
imp 3689 3695
imp 3696 76
imp 3697 76
imp 2662 3698
imp 3699 76
imp 3700 76
imp 277 3701
imp 3702 76
imp 3703 76
all 3704
imp 3705 76
imp 3706 76
all 3707
imp 3708 76
imp 3709 429
imp 3710 76
imp 3711 76
imp 522 3712
imp 3713 76
imp 3714 76
imp 3685 3715
imp 3716 76
imp 3717 76
all 3718
imp 3719 76
imp 3720 76
all 3721
imp 3722 76
imp 3723 76
all 3724
imp 3725 76
imp 3726 76
all 3727
imp 3728 76
imp 3683 3729
imp 3730 76
imp 3678 3731
imp 3732 76
imp 3733 584
imp 3734 76
imp 3735 76
imp 3673 3736
imp 3737 76
imp 3738 76
all 3739
imp 3740 76
imp 3741 76
all 3742
imp 3743 76
imp 3744 614
imp 3745 76
imp 3746 76
imp 245 3747
imp 3748 76
imp 3749 76
all 3750
imp 3751 76
imp 3752 76
all 3753
imp 3754 76
imp 954 3755
all 3756
imp 3757 76
imp 950 3758
imp 3759 76
imp 3760 76
imp 207 3761
imp 3762 76
imp 3763 76
all 3764
imp 3765 76
imp 3766 76
all 3767
imp 3768 76
= 955 763
imp 3770 76
all 3771
imp 3772 76
imp 3773 161
= 1132 352
imp 3775 76
all 3776
imp 3777 76
= 1137 965
imp 1002 1211
imp 3780 76
imp 3781 76
imp 3779 3782
imp 3783 76
imp 3784 76
all 3785
imp 3786 76
imp 3787 76
all 3788
imp 3789 76
imp 3790 76
all 3791
imp 3792 76
imp 3793 76
all 3794
imp 3795 76
imp 3778 3796
imp 3797 76
imp 3774 3798
imp 3799 76
imp 3800 1243
imp 3801 76
imp 3802 76
all 3803
imp 3804 76
= 1249 246
imp 3806 76
all 3807
imp 3808 76
imp 3809 161
= 1034 249
imp 3811 76
all 3812
imp 3813 76
= 1039 260
imp 1283 1067
imp 3816 76
imp 3817 76
imp 3815 3818
imp 3819 76
imp 3820 76
all 3821
imp 3822 76
imp 3823 76
all 3824
imp 3825 76
imp 3826 76
all 3827
imp 3828 76
imp 3829 76
all 3830
imp 3831 76
imp 3814 3832
imp 3833 76
imp 3810 3834
imp 3835 76
imp 3836 584
imp 3837 76
imp 3838 76
imp 3805 3839
imp 3840 76
imp 3841 76
all 3842
imp 3843 76
imp 3844 76
all 3845
imp 3846 76
imp 3847 1317
imp 3848 76
imp 3849 76
imp 3769 3850
imp 3851 76
imp 3852 76
all 3853
imp 3854 76
imp 3855 76
all 3856
imp 3857 76
imp 3600 3858
all 3859
+ 226 17
imp 3268 587
imp 3862 76
imp 3863 76
all 3864
imp 3865 76
imp 3866 76
all 3867
imp 3868 76
imp 3869 614
imp 3870 76
imp 3871 76
imp 245 3872
imp 3873 76
imp 3874 76
all 3875
imp 3876 76
imp 3877 76
all 3878
imp 3879 76
imp 924 3880
all 3881
imp 3882 76
imp 920 3883
imp 3884 76
imp 3885 76
imp 207 3886
imp 3887 76
imp 3888 76
all 3889
imp 3890 76
imp 3891 76
all 3892
imp 3893 76
+ 975 1
= 3895 249
imp 3896 76
all 3897
imp 3898 76
imp 3899 161
= 255 278
imp 3901 76
all 3902
imp 3903 76
= 261 1977
v n28
= 147 3906
imp 3907 76
all 3908
imp 3909 76
imp 3910 317
all 3911
all 3912
s 3207
* 3914 5
s 3915
= 322 3916
imp 3917 76
all 3918
imp 3919 76
* 1 3916
+ 3921 226
= 17 3922
imp 3923 76
all 3924
imp 3925 76
imp 3926 76
imp 3920 3927
imp 3928 76
imp 3929 76
imp 3913 3930
imp 3931 76
imp 3932 76
imp 277 3933
imp 3934 76
imp 3935 76
all 3936
imp 3937 76
imp 3938 76
all 3939
imp 3940 76
imp 3941 432
imp 3942 76
imp 3943 76
imp 3905 3944
imp 3945 76
imp 3946 76
all 3947
imp 3948 76
imp 3949 76
all 3950
imp 3951 76
imp 3952 76
all 3953
imp 3954 76
imp 3955 76
all 3956
imp 3957 76
imp 3904 3958
imp 3959 76
imp 3900 3960
imp 3961 76
imp 3962 467
imp 3963 76
imp 3964 76
all 3965
imp 3966 76
imp 3967 1091
imp 3968 76
imp 3969 76
all 3970
imp 3971 76
imp 3972 76
all 3973
imp 3974 76
imp 3975 614
imp 3976 76
imp 3977 76
imp 245 3978
imp 3979 76
imp 3980 76
all 3981
imp 3982 76
imp 3983 76
all 3984
imp 3985 76
imp 954 3986
all 3987
imp 3988 76
imp 950 3989
imp 3990 76
imp 3991 76
imp 207 3992
imp 3993 76
imp 3994 76
all 3995
imp 3996 76
imp 3997 76
all 3998
imp 3999 76
= 1966 763
imp 4001 76
all 4002
imp 4003 76
imp 4004 161
= 1132 262
imp 4006 76
all 4007
imp 4008 76
= 1137 323
imp 2013 1211
imp 4011 76
imp 4012 76
imp 4010 4013
imp 4014 76
imp 4015 76
all 4016
imp 4017 76
imp 4018 76
all 4019
imp 4020 76
imp 4021 76
all 4022
imp 4023 76
imp 4024 76
all 4025
imp 4026 76
imp 4009 4027
imp 4028 76
imp 4005 4029
imp 4030 76
imp 4031 1243
imp 4032 76
imp 4033 76
all 4034
imp 4035 76
imp 4036 1307
imp 4037 76
imp 4038 76
all 4039
imp 4040 76
imp 4041 76
all 4042
imp 4043 76
imp 4044 1317
imp 4045 76
imp 4046 76
imp 4000 4047
imp 4048 76
imp 4049 76
all 4050
imp 4051 76
imp 4052 76
all 4053
imp 4054 76
imp 3894 4055
all 4056
all 4057
spec 1332 249 2381
spec 4058 226 4059
spec 3860 3861 4060
spec 3586 5 4061
imp 2779 2626
all 4063
imp 4064 76
imp 2775 4065
imp 4066 76
imp 4067 76
imp 207 4068
imp 4069 76
imp 4070 76
all 4071
imp 4072 76
imp 4073 76
all 4074
imp 4075 76
+ 226 146
s 3861
+ 249 208
= 4079 1
+ 17 226
+ 191 4081
+ 249 99
s 4083
= 1 4084
= 4084 1
+ 4081 191
+ 99 249
+ 4088 191
= 4089 1
+ 191 226
+ 17 4091
+ 99 192
+ 191 100
= 4093 4094
+ 114 8
+ 5 115
= 4096 4097
all 4098
spec 34 17 2381
spec 4099 191 4100
spec 4095 226 4101
+ 226 191
+ 17 4103
+ 249 191
+ 99 4105
= 4106 100
+ 1 249
= 255 4108
spec 15 226 2381
spec 4109 191 4110
refl 4104
law 4112
subst 4107 4103 4091 4111 4113
+ 4088 1
+ 99 255
= 4115 4116
+ 114 5
+ 4118 1
= 4119 4096
all 4120
spec 23 17 2381
spec 4121 226 4122
spec 4117 191 4123
subst 4090 4104 4092 4114 4124
subst 4090 4092 4082 4102 4125
s 4081
= 1 4089
+ 4081 0
s 4129
+ 4088 0
s 4131
= 4132 163
add0 4081
law 4134
refl 4130
law 4136
subst 4133 4129 4081 4135 4137
addS 4081 0
law 4139
subst 4090 4130 4127 4138 4140
refl 4087
law 4142
subst 4128 4087 4127 4141 4143
= 4084 163
spec 4109 17 4110
refl 4078
law 4147
subst 4145 3861 4081 4146 4148
subst 4086 4127 4087 4144 4149
subst 4086 4087 4082 4126 4150
subst 4085 4078 4082 4151 4148
+ 191 17
+ 226 4153
+ 191 99
+ 249 4155
= 4156 1
+ 191 3861
+ 191 4083
= 4159 192
refl 4158
law 4161
subst 4160 3861 4081 4146 4162
+ 249 192
+ 191 255
= 4164 4165
+ 763 8
+ 5 1132
= 4167 4168
all 4169
spec 34 226 2381
spec 4170 191 4171
spec 4166 17 4172
subst 4157 4158 4082 4163 4173
= 4079 255
= 208 1
+ 17 191
+ 1 99
= 100 4178
spec 15 17 2381
spec 4179 191 4180
+ 99 191
= 1 4182
= 4182 1
+ 17 0
s 4185
+ 99 0
s 4187
= 4188 163
add0 17
law 4190
refl 4186
law 4192
subst 4189 4185 17 4191 4193
addS 17 0
law 4195
subst 4184 4186 146 4194 4196
refl 4177
law 4198
subst 4183 4177 146 4197 4199
subst 4176 4177 4153 4181 4200
refl 4077
law 4202
subst 4175 146 4153 4201 4203
subst 4080 4154 4082 4174 4204
subst 4080 4082 4078 4152 4205
subst 4076 4077 4078 4206 2381
mp 3140 4062 4207
* 114 5
= 17 4209
* 226 17
= 99 4211
* 1125 5
s 4213
= 360 4214
imp 4215 76
all 4216
imp 4217 76
* 1 4214
+ 4219 114
= 17 4220
imp 4221 76
all 4222
imp 4223 76
imp 4224 76
imp 4218 4225
imp 4226 76
= 7 473
imp 4228 76
all 4229
imp 4230 76
= 1966 114
imp 4232 76
all 4233
imp 4234 76
imp 4235 161
= 115 262
imp 4237 76
all 4238
imp 4239 76
= 764 323
imp 2013 838
imp 4242 76
imp 4243 76
imp 4241 4244
imp 4245 76
imp 4246 76
all 4247
imp 4248 76
imp 4249 76
all 4250
imp 4251 76
imp 4252 76
all 4253
imp 4254 76
imp 4255 76
all 4256
imp 4257 76
imp 4240 4258
imp 4259 76
imp 4236 4260
imp 4261 76
imp 4262 871
imp 4263 76
imp 4264 76
all 4265
imp 4266 76
imp 4267 614
imp 4268 76
imp 4269 76
imp 245 4270
imp 4271 76
imp 4272 76
all 4273
imp 4274 76
imp 4275 76
all 4276
imp 4277 76
imp 4231 4278
all 4279
imp 4280 76
imp 4227 4281
imp 4282 76
imp 4283 76
imp 207 4284
imp 4285 76
imp 4286 76
all 4287
imp 4288 76
imp 4289 76
all 4290
imp 4291 76
= 1658 388
imp 4293 76
all 4294
imp 4295 76
imp 4296 161
= 1782 473
imp 4298 76
all 4299
imp 4300 76
= 1787 484
imp 1696 1853
imp 4303 76
imp 4304 76
imp 4302 4305
imp 4306 76
imp 4307 76
all 4308
imp 4309 76
imp 4310 76
all 4311
imp 4312 76
imp 4313 76
all 4314
imp 4315 76
imp 4316 76
all 4317
imp 4318 76
imp 4301 4319
imp 4320 76
imp 4297 4321
imp 4322 76
= 388 454
imp 4324 76
all 4325
imp 4326 76
imp 4327 91
imp 4327 76
imp 4329 866
imp 4330 76
imp 4328 4331
imp 4332 76
imp 4333 76
imp 4323 4334
imp 4335 76
imp 4336 76
all 4337
imp 4338 76
= 114 8
imp 4340 76
imp 4339 4341
imp 4342 76
imp 4343 76
imp 4292 4344
imp 4345 76
imp 4346 76
all 4347
imp 4348 76
imp 4349 76
all 4350
s 1596
* 4352 5
s 4353
= 322 4354
imp 4355 76
all 4356
imp 4357 76
* 1 4354
+ 4359 226
= 17 4360
imp 4361 76
all 4362
imp 4363 76
imp 4364 76
imp 4358 4365
imp 4366 76
= 7 752
imp 4368 76
all 4369
imp 4370 76
= 3365 114
imp 4372 76
all 4373
imp 4374 76
imp 4375 161
= 115 484
imp 4377 76
all 4378
imp 4379 76
= 764 530
imp 3402 838
imp 4382 76
imp 4383 76
imp 4381 4384
imp 4385 76
imp 4386 76
all 4387
imp 4388 76
imp 4389 76
all 4390
imp 4391 76
imp 4392 76
all 4393
imp 4394 76
imp 4395 76
all 4396
imp 4397 76
imp 4380 4398
imp 4399 76
imp 4376 4400
imp 4401 76
imp 4402 871
imp 4403 76
imp 4404 76
all 4405
imp 4406 76
imp 4407 614
imp 4408 76
imp 4409 76
imp 245 4410
imp 4411 76
imp 4412 76
all 4413
imp 4414 76
imp 4415 76
all 4416
imp 4417 76
imp 4371 4418
all 4419
imp 4420 76
imp 4367 4421
imp 4422 76
imp 4423 76
imp 207 4424
imp 4425 76
imp 4426 76
all 4427
imp 4428 76
imp 4429 76
all 4430
imp 4431 76
s 752
* 4433 5
s 4434
= 209 4435
imp 4436 76
all 4437
imp 4438 76
* 1 4435
+ 4440 99
= 17 4441
imp 4442 76
all 4443
imp 4444 76
imp 4445 76
imp 4439 4446
imp 4447 76
= 7 1125
imp 4449 76
all 4450
imp 4451 76
= 955 114
imp 4453 76
all 4454
imp 4455 76
imp 4456 161
= 115 352
imp 4458 76
all 4459
imp 4460 76
= 764 965
imp 1002 838
imp 4463 76
imp 4464 76
imp 4462 4465
imp 4466 76
imp 4467 76
all 4468
imp 4469 76
imp 4470 76
all 4471
imp 4472 76
imp 4473 76
all 4474
imp 4475 76
imp 4476 76
all 4477
imp 4478 76
imp 4461 4479
imp 4480 76
imp 4457 4481
imp 4482 76
imp 4483 871
imp 4484 76
imp 4485 76
all 4486
imp 4487 76
imp 4488 614
imp 4489 76
imp 4490 76
imp 245 4491
imp 4492 76
imp 4493 76
all 4494
imp 4495 76
imp 4496 76
all 4497
imp 4498 76
imp 4452 4499
all 4500
imp 4501 76
imp 4448 4502
imp 4503 76
imp 4504 76
imp 207 4505
imp 4506 76
imp 4507 76
all 4508
imp 4509 76
imp 4510 76
all 4511
imp 4512 76
= 7 494
imp 4514 76
all 4515
imp 4516 76
= 2472 114
imp 4518 76
all 4519
imp 4520 76
imp 4521 161
= 115 530
imp 4523 76
all 4524
imp 4525 76
= 764 1406
imp 2518 838
imp 4528 76
imp 4529 76
imp 4527 4530
imp 4531 76
imp 4532 76
all 4533
imp 4534 76
imp 4535 76
all 4536
imp 4537 76
imp 4538 76
all 4539
imp 4540 76
imp 4541 76
all 4542
imp 4543 76
imp 4526 4544
imp 4545 76
imp 4522 4546
imp 4547 76
imp 4548 871
imp 4549 76
imp 4550 76
all 4551
imp 4552 76
imp 4553 614
imp 4554 76
imp 4555 76
imp 245 4556
imp 4557 76
imp 4558 76
all 4559
imp 4560 76
imp 4561 76
all 4562
imp 4563 76
imp 4517 4564
all 4565
imp 4566 76
imp 823 4567
imp 4568 76
imp 4569 76
imp 207 4570
imp 4571 76
imp 4572 76
all 4573
imp 4574 76
imp 4575 76
all 4576
imp 4577 76
= 1395 260
imp 4579 76
all 4580
imp 4581 76
imp 4582 161
+ 260 1
= 4584 494
imp 4585 76
all 4586
imp 4587 76
+ 246 99
= 4589 352
= 360 1148
imp 4591 76
all 4592
imp 4593 76
+ 1153 114
= 17 4595
imp 4596 76
all 4597
imp 4598 76
imp 4599 76
imp 4594 4600
imp 4601 76
imp 4602 76
imp 1145 4603
imp 4604 76
imp 4605 76
imp 277 4606
imp 4607 76
imp 4608 76
all 4609
imp 4610 76
imp 4611 76
all 4612
imp 4613 76
imp 4614 429
imp 4615 76
imp 4616 76
imp 1441 4617
imp 4618 76
imp 4619 76
imp 4590 4620
imp 4621 76
imp 4622 76
all 4623
imp 4624 76
imp 4625 76
all 4626
imp 4627 76
imp 4628 76
all 4629
imp 4630 76
imp 4631 76
all 4632
imp 4633 76
imp 4588 4634
imp 4635 76
imp 4583 4636
imp 4637 76
= 260 454
imp 4639 76
all 4640
imp 4641 76
imp 4642 91
imp 4642 76
imp 4644 866
imp 4645 76
imp 4643 4646
imp 4647 76
imp 4648 76
imp 4638 4649
imp 4650 76
imp 4651 76
all 4652
imp 4653 76
imp 4654 1317
imp 4655 76
imp 4656 76
imp 4578 4657
imp 4658 76
imp 4659 76
all 4660
imp 4661 76
imp 4662 76
all 4663
imp 4664 76
imp 4513 4665
imp 924 4278
all 4667
imp 4668 76
imp 920 4669
imp 4670 76
imp 4671 76
imp 207 4672
imp 4673 76
imp 4674 76
all 4675
imp 4676 76
imp 4677 76
all 4678
imp 4679 76
= 2644 114
imp 4681 76
all 4682
imp 4683 76
imp 4684 161
= 115 965
imp 4686 76
all 4687
imp 4688 76
= 764 278
imp 2690 838
imp 4691 76
imp 4692 76
imp 4690 4693
imp 4694 76
imp 4695 76
all 4696
imp 4697 76
imp 4698 76
all 4699
imp 4700 76
imp 4701 76
all 4702
imp 4703 76
imp 4704 76
all 4705
imp 4706 76
imp 4689 4707
imp 4708 76
imp 4685 4709
imp 4710 76
imp 4711 871
imp 4712 76
imp 4713 76
all 4714
imp 4715 76
imp 4716 614
imp 4717 76
imp 4718 76
imp 245 4719
imp 4720 76
imp 4721 76
all 4722
imp 4723 76
imp 4724 76
all 4725
imp 4726 76
imp 954 4727
all 4728
imp 4729 76
imp 950 4730
imp 4731 76
imp 4732 76
imp 207 4733
imp 4734 76
imp 4735 76
all 4736
imp 4737 76
imp 4738 76
all 4739
imp 4740 76
= 248 226
imp 4742 76
all 4743
imp 4744 76
imp 4745 161
= 1498 246
imp 4747 76
all 4748
imp 4749 76
= 1503 262
imp 351 1531
imp 4752 76
imp 4753 76
imp 4751 4754
imp 4755 76
imp 4756 76
all 4757
imp 4758 76
imp 4759 76
all 4760
imp 4761 76
imp 4762 76
all 4763
imp 4764 76
imp 4765 76
all 4766
imp 4767 76
imp 4750 4768
imp 4769 76
imp 4746 4770
imp 4771 76
imp 4772 1563
imp 4773 76
imp 4774 76
all 4775
imp 4776 76
imp 4777 1317
imp 4778 76
imp 4779 76
imp 4741 4780
imp 4781 76
imp 4782 76
all 4783
imp 4784 76
imp 4785 76
all 4786
imp 4787 76
imp 4680 4788
all 4789
spec 1582 249 2381
spec 4790 114 4791
spec 4666 17 4792
mp 4432 4793 2381
* 249 99
= 114 4795
* 763 114
= 226 4797
= 249 1
+ 99 17
+ 114 99
= 4801 1
* 763 5
* 763 1
+ 4803 4804
* 388 17
* 388 5
+ 4806 4807
= 4808 1
* 763 8
* 388 1
* 388 226
= 4811 4812
= 1 18
= 1 226
refl 114
law 4816
subst 4815 114 8 2381 4817
refl 8
law 4819
subst 4814 8 114 4818 4820
refl 4797
law 4822
subst 4813 114 8 4821 4823
* 1 763
* 5 763
+ 4825 4826
* 388 18
= 1 4828
= 4828 1
* 763 13
+ 5 17
* 388 4832
= 4833 1
+ 4804 4803
+ 4807 4806
= 4836 1
+ 4825 4803
* 5 388
+ 4839 4806
+ 4839 1
= 4840 4841
* 1 388
= 4811 4843
spec 59 763 2381
spec 4844 5 4845
refl 4838
law 4847
subst 4842 4803 4826 4846 4848
+ 1 4806
= 4836 4850
spec 4844 1 4845
refl 4835
law 4853
subst 4851 4804 4825 4852 4854
subst 4837 4838 4827 4849 4855
* 388 8
+ 4807 4811
= 4857 4858
* 260 8
* 260 5
* 260 1
+ 4861 4862
= 4860 4863
all 4864
spec 67 763 2381
spec 4865 1 4866
spec 4859 5 4867
subst 4834 4835 4827 4856 4868
= 4828 4811
= 25 42
spec 15 5 2381
spec 4871 1 4872
refl 4810
law 4874
subst 4870 8 13 4873 4875
subst 4830 4831 4827 4869 4876
subst 4829 4810 4827 4877 4875
+ 4826 4825
* 17 388
+ 4880 1
+ 1 4880
= 4881 4882
spec 15 4826 2381
spec 4883 4825 4884
+ 4826 4804
+ 4880 4807
= 4887 4881
refl 4886
law 4889
subst 4888 4804 4825 4852 4890
+ 1 4807
= 4808 4892
refl 4805
law 4894
subst 4893 4803 4826 4846 4895
subst 4809 4886 4879 4891 4896
subst 4809 4879 4827 4885 4897
subst 4809 4827 4810 4878 4898
subst 4809 4810 4797 4824 4899
= 4178 4808
= 1 114
s 3191
* 4903 5
s 4904
= 1249 4905
imp 4906 76
all 4907
imp 4908 76
* 1 4905
+ 4910 249
= 17 4911
imp 4912 76
all 4913
imp 4914 76
imp 4915 76
imp 4909 4916
imp 4917 76
= 7 3023
imp 4919 76
all 4920
imp 4921 76
imp 4922 3755
all 4923
imp 4924 76
imp 4918 4925
imp 4926 76
imp 4927 76
imp 207 4928
imp 4929 76
imp 4930 76
all 4931
imp 4932 76
imp 4933 76
all 4934
imp 4935 76
s 3023
* 4937 5
s 4938
= 1597 4939
imp 4940 76
all 4941
imp 4942 76
* 1 4939
+ 4944 763
= 17 4945
imp 4946 76
all 4947
imp 4948 76
imp 4949 76
imp 4943 4950
imp 4951 76
= 7 2933
imp 4953 76
all 4954
imp 4955 76
= 322 323
imp 4957 76
all 4958
imp 4959 76
imp 4960 161
+ 323 1
= 4962 226
imp 4963 76
all 4964
imp 4965 76
+ 1985 99
= 4967 388
= 360 3217
imp 4969 76
all 4970
imp 4971 76
+ 3222 114
= 17 4973
imp 4974 76
all 4975
imp 4976 76
imp 4977 76
imp 4972 4978
imp 4979 76
imp 4980 76
imp 3214 4981
imp 4982 76
imp 4983 76
imp 277 4984
imp 4985 76
imp 4986 76
all 4987
imp 4988 76
imp 4989 76
all 4990
imp 4991 76
imp 4992 429
imp 4993 76
imp 4994 76
imp 522 4995
imp 4996 76
imp 4997 76
imp 4968 4998
imp 4999 76
imp 5000 76
all 5001
imp 5002 76
imp 5003 76
all 5004
imp 5005 76
imp 5006 76
all 5007
imp 5008 76
imp 5009 76
all 5010
imp 5011 76
imp 4966 5012
imp 5013 76
imp 4961 5014
imp 5015 76
imp 5016 584
imp 5017 76
imp 5018 76
imp 3967 5019
imp 5020 76
imp 5021 76
all 5022
imp 5023 76
imp 5024 76
all 5025
imp 5026 76
imp 5027 614
imp 5028 76
imp 5029 76
imp 245 5030
imp 5031 76
imp 5032 76
all 5033
imp 5034 76
imp 5035 76
all 5036
imp 5037 76
imp 4956 5038
all 5039
imp 5040 76
imp 4952 5041
imp 5042 76
imp 5043 76
imp 207 5044
imp 5045 76
imp 5046 76
all 5047
imp 5048 76
imp 5049 76
all 5050
imp 5051 76
= 209 810
imp 5053 76
all 5054
imp 5055 76
+ 815 99
= 17 5057
imp 5058 76
all 5059
imp 5060 76
imp 5061 76
imp 5056 5062
imp 5063 76
imp 5064 4567
imp 5065 76
imp 5066 76
imp 207 5067
imp 5068 76
imp 5069 76
all 5070
imp 5071 76
imp 5072 76
all 5073
imp 5074 76
= 114 4811
imp 5075 5076
imp 5052 5077
s 2933
* 5079 5
s 5080
= 360 5081
imp 5082 76
all 5083
imp 5084 76
* 1 5081
+ 5086 114
= 17 5087
imp 5088 76
all 5089
imp 5090 76
imp 5091 76
imp 5085 5092
imp 5093 76
= 7 3376
imp 5095 76
all 5096
imp 5097 76
+ 1986 1
= 5099 249
imp 5100 76
all 5101
imp 5102 76
imp 5103 161
= 255 1985
imp 5105 76
all 5106
imp 5107 76
= 261 2483
v n29
= 147 5110
imp 5111 76
all 5112
imp 5113 76
imp 5114 317
all 5115
all 5116
s 3612
* 5118 5
s 5119
= 322 5120
imp 5121 76
all 5122
imp 5123 76
* 1 5120
+ 5125 226
= 17 5126
imp 5127 76
all 5128
imp 5129 76
imp 5130 76
imp 5124 5131
imp 5132 76
imp 5133 76
imp 5117 5134
imp 5135 76
imp 5136 76
imp 277 5137
imp 5138 76
imp 5139 76
all 5140
imp 5141 76
imp 5142 76
all 5143
imp 5144 76
imp 5145 432
imp 5146 76
imp 5147 76
imp 5109 5148
imp 5149 76
imp 5150 76
all 5151
imp 5152 76
imp 5153 76
all 5154
imp 5155 76
imp 5156 76
all 5157
imp 5158 76
imp 5159 76
all 5160
imp 5161 76
imp 5108 5162
imp 5163 76
imp 5104 5164
imp 5165 76
imp 5166 467
imp 5167 76
imp 5168 76
all 5169
imp 5170 76
= 322 1406
imp 5172 76
all 5173
imp 5174 76
imp 5175 161
+ 1406 1
= 5177 226
imp 5178 76
all 5179
imp 5180 76
+ 967 99
= 5182 388
= 360 3622
imp 5184 76
all 5185
imp 5186 76
+ 3627 114
= 17 5188
imp 5189 76
all 5190
imp 5191 76
imp 5192 76
imp 5187 5193
imp 5194 76
imp 5195 76
imp 3619 5196
imp 5197 76
imp 5198 76
imp 277 5199
imp 5200 76
imp 5201 76
all 5202
imp 5203 76
imp 5204 76
all 5205
imp 5206 76
imp 5207 429
imp 5208 76
imp 5209 76
imp 522 5210
imp 5211 76
imp 5212 76
imp 5183 5213
imp 5214 76
imp 5215 76
all 5216
imp 5217 76
imp 5218 76
all 5219
imp 5220 76
imp 5221 76
all 5222
imp 5223 76
imp 5224 76
all 5225
imp 5226 76
imp 5181 5227
imp 5228 76
imp 5176 5229
imp 5230 76
imp 5231 584
imp 5232 76
imp 5233 76
imp 5171 5234
imp 5235 76
imp 5236 76
all 5237
imp 5238 76
imp 5239 76
all 5240
imp 5241 76
imp 5242 614
imp 5243 76
imp 5244 76
imp 245 5245
imp 5246 76
imp 5247 76
all 5248
imp 5249 76
imp 5250 76
all 5251
imp 5252 76
imp 5098 5253
all 5254
imp 5255 76
imp 5094 5256
imp 5257 76
imp 5258 76
imp 207 5259
imp 5260 76
imp 5261 76
all 5262
imp 5263 76
imp 5264 76
all 5265
imp 5266 76
= 209 497
imp 5268 76
all 5269
imp 5270 76
+ 502 99
= 17 5272
imp 5273 76
all 5274
imp 5275 76
imp 5276 76
imp 5271 5277
imp 5278 76
= 7 246
imp 5280 76
all 5281
imp 5282 76
imp 5283 4727
all 5284
imp 5285 76
imp 5279 5286
imp 5287 76
imp 5288 76
imp 207 5289
imp 5290 76
imp 5291 76
all 5292
imp 5293 76
imp 5294 76
all 5295
imp 5296 76
= 5 4862
imp 5297 5298
imp 5267 5299
all 5300
spec 5301 99 2381
spec 5078 5 5302
mp 4936 5303 2381
mp 4292 5304 2381
refl 99
law 5306
subst 4902 99 4803 5305 5307
+ 4806 1
= 5309 4808
= 1 99
= 955 3023
imp 5312 76
all 5313
imp 5314 76
imp 5315 161
+ 3023 1
= 5317 352
imp 5318 76
all 5319
imp 5320 76
+ 3033 99
= 5322 965
+ 1985 323
= 147 5324
imp 5325 76
all 5326
imp 5327 76
imp 5328 317
all 5329
all 5330
s 2936
* 5332 5
s 5333
= 360 5334
imp 5335 76
all 5336
imp 5337 76
* 1 5334
+ 5339 114
= 17 5340
imp 5341 76
all 5342
imp 5343 76
imp 5344 76
imp 5338 5345
imp 5346 76
imp 5347 76
imp 5331 5348
imp 5349 76
imp 5350 76
imp 277 5351
imp 5352 76
imp 5353 76
all 5354
imp 5355 76
imp 5356 76
all 5357
imp 5358 76
imp 5359 429
imp 5360 76
imp 5361 76
imp 1002 5362
imp 5363 76
imp 5364 76
imp 5323 5365
imp 5366 76
imp 5367 76
all 5368
imp 5369 76
imp 5370 76
all 5371
imp 5372 76
imp 5373 76
all 5374
imp 5375 76
imp 5376 76
all 5377
imp 5378 76
imp 5321 5379
imp 5380 76
imp 5316 5381
imp 5382 76
= 3023 454
imp 5384 76
all 5385
imp 5386 76
imp 5387 459
imp 5387 76
imp 5389 462
imp 5390 76
imp 5388 5391
imp 5392 76
imp 5393 76
imp 5383 5394
imp 5395 76
imp 5396 76
all 5397
imp 5398 76
+ 4903 1
= 5400 246
imp 5401 76
all 5402
imp 5403 76
imp 5404 161
= 1034 3191
imp 5406 76
all 5407
imp 5408 76
= 1039 3376
= 322 3413
imp 5411 76
all 5412
imp 5413 76
+ 3418 226
= 17 5415
imp 5416 76
all 5417
imp 5418 76
imp 5419 76
imp 5414 5420
imp 5421 76
imp 5422 76
imp 3410 5423
imp 5424 76
imp 5425 76
imp 277 5426
imp 5427 76
imp 5428 76
all 5429
imp 5430 76
imp 5431 76
all 5432
imp 5433 76
imp 5434 1067
imp 5435 76
imp 5436 76
imp 5410 5437
imp 5438 76
imp 5439 76
all 5440
imp 5441 76
imp 5442 76
all 5443
imp 5444 76
imp 5445 76
all 5446
imp 5447 76
imp 5448 76
all 5449
imp 5450 76
imp 5409 5451
imp 5452 76
imp 5405 5453
imp 5454 76
= 114 52
imp 5456 76
imp 5455 5457
imp 5458 76
imp 5459 76
imp 5399 5460
imp 5461 76
imp 5462 76
all 5463
imp 5464 76
imp 5465 76
all 5466
imp 5467 76
= 1395 473
imp 5469 76
all 5470
imp 5471 76
= 763 0
imp 5472 5473
= 479 494
imp 5475 76
all 5476
imp 5477 76
= 485 352
* 52 494
= 5480 17
imp 5481 76
imp 423 5482
imp 5483 76
imp 5484 76
imp 558 5485
imp 5486 76
imp 5487 76
imp 1441 5488
imp 5489 76
imp 5490 76
imp 5479 5491
imp 5492 76
imp 5493 76
all 5494
imp 5495 76
imp 5496 76
all 5497
imp 5498 76
imp 5499 76
all 5500
imp 5501 76
imp 5502 76
all 5503
imp 5504 76
imp 5478 5505
imp 5506 76
imp 5474 5507
imp 5508 76
= 1659 473
imp 5478 5510
= 3485 473
imp 5512 76
all 5513
imp 5514 76
= 388 0
imp 5515 5516
imp 5517 76
imp 5511 5518
imp 5519 76
= 473 454
imp 5521 76
all 5522
imp 5523 76
= 494 454
imp 5525 76
all 5526
imp 5527 76
= 3485 246
imp 5529 76
all 5530
imp 5531 76
+ 473 260
= 5533 494
imp 5532 5534
= 1034 494
imp 5536 76
all 5537
imp 5538 76
= 260 0
imp 5539 5540
imp 5541 76
imp 5535 5542
imp 5543 76
= 248 494
imp 5545 76
all 5546
imp 5547 76
imp 5548 5516
= 3490 262
* 52 246
= 5551 17
imp 5552 76
imp 423 5553
imp 5554 76
imp 5555 76
imp 3539 5556
imp 5557 76
imp 5558 76
imp 351 5559
imp 5560 76
imp 5561 76
imp 5550 5562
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
imp 5573 76
all 5574
imp 5575 76
imp 5532 5576
imp 5577 76
imp 5549 5578
imp 5579 76
= 1966 2933
imp 5581 76
all 5582
imp 5583 76
imp 5584 161
+ 2933 1
= 5586 262
imp 5587 76
all 5588
imp 5589 76
+ 2944 99
= 5591 323
+ 967 1406
= 147 5593
imp 5594 76
all 5595
imp 5596 76
imp 5597 317
all 5598
all 5599
s 3403
* 5601 5
s 5602
= 360 5603
imp 5604 76
all 5605
imp 5606 76
* 1 5603
+ 5608 114
= 17 5609
imp 5610 76
all 5611
imp 5612 76
imp 5613 76
imp 5607 5614
imp 5615 76
imp 5616 76
imp 5600 5617
imp 5618 76
imp 5619 76
imp 277 5620
imp 5621 76
imp 5622 76
all 5623
imp 5624 76
imp 5625 76
all 5626
imp 5627 76
imp 5628 429
imp 5629 76
imp 5630 76
imp 2013 5631
imp 5632 76
imp 5633 76
imp 5592 5634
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
imp 5590 5648
imp 5649 76
imp 5585 5650
imp 5651 76
= 2933 454
imp 5653 76
all 5654
imp 5655 76
imp 5656 459
imp 5656 76
imp 5658 462
imp 5659 76
imp 5657 5660
imp 5661 76
imp 5662 76
imp 5652 5663
imp 5664 76
imp 5665 76
all 5666
imp 5667 76
+ 4937 1
= 5669 484
imp 5670 76
all 5671
imp 5672 76
imp 5673 161
= 2045 3023
imp 5675 76
all 5676
imp 5677 76
= 2050 3033
= 322 5334
imp 5680 76
all 5681
imp 5682 76
+ 5339 226
= 17 5684
imp 5685 76
all 5686
imp 5687 76
imp 5688 76
imp 5683 5689
imp 5690 76
imp 5691 76
imp 5331 5692
imp 5693 76
imp 5694 76
imp 277 5695
imp 5696 76
imp 5697 76
all 5698
imp 5699 76
imp 5700 76
all 5701
imp 5702 76
imp 5703 2089
imp 5704 76
imp 5705 76
imp 5679 5706
imp 5707 76
imp 5708 76
all 5709
imp 5710 76
imp 5711 76
all 5712
imp 5713 76
imp 5714 76
all 5715
imp 5716 76
imp 5717 76
all 5718
imp 5719 76
imp 5678 5720
imp 5721 76
imp 5674 5722
imp 5723 76
= 226 52
imp 5725 76
imp 5724 5726
imp 5727 76
imp 5728 76
imp 5668 5729
imp 5730 76
imp 5731 76
all 5732
imp 5733 76
imp 5734 76
all 5735
imp 5736 76
= 99 4811
imp 4654 5738
imp 5737 5739
imp 5580 5740
imp 5544 5741
imp 5528 5742
= 246 454
imp 5744 76
all 5745
imp 5746 76
= 1034 484
imp 5748 76
all 5749
imp 5750 76
= 1788 246
imp 5751 5752
= 2045 246
imp 5754 76
all 5755
imp 5756 76
= 473 0
imp 5757 5758
imp 5759 76
imp 5753 5760
imp 5761 76
= 3365 246
imp 5763 76
all 5764
imp 5765 76
imp 5766 5540
= 1039 530
* 52 484
= 5769 17
imp 5770 76
imp 423 5771
imp 5772 76
imp 5773 76
imp 1064 5774
imp 5775 76
imp 5776 76
imp 3402 5777
imp 5778 76
imp 5779 76
imp 5768 5780
imp 5781 76
imp 5782 76
all 5783
imp 5784 76
imp 5785 76
all 5786
imp 5787 76
imp 5788 76
all 5789
imp 5790 76
imp 5791 76
all 5792
imp 5793 76
imp 5751 5794
imp 5795 76
imp 5767 5796
imp 5797 76
= 2472 3376
imp 5799 76
all 5800
imp 5801 76
imp 5802 161
+ 3376 1
= 5804 530
imp 5805 76
all 5806
imp 5807 76
+ 3025 99
= 5809 1406
+ 1977 278
= 147 5811
imp 5812 76
all 5813
imp 5814 76
imp 5815 317
all 5816
all 5817
s 5324
* 5819 5
s 5820
= 360 5821
imp 5822 76
all 5823
imp 5824 76
* 1 5821
+ 5826 114
= 17 5827
imp 5828 76
all 5829
imp 5830 76
imp 5831 76
imp 5825 5832
imp 5833 76
imp 5834 76
imp 5818 5835
imp 5836 76
imp 5837 76
imp 277 5838
imp 5839 76
imp 5840 76
all 5841
imp 5842 76
imp 5843 76
all 5844
imp 5845 76
imp 5846 429
imp 5847 76
imp 5848 76
imp 2518 5849
imp 5850 76
imp 5851 76
imp 5810 5852
imp 5853 76
imp 5854 76
all 5855
imp 5856 76
imp 5857 76
all 5858
imp 5859 76
imp 5860 76
all 5861
imp 5862 76
imp 5863 76
all 5864
imp 5865 76
imp 5808 5866
imp 5867 76
imp 5803 5868
imp 5869 76
= 3376 454
imp 5871 76
all 5872
imp 5873 76
imp 5874 459
imp 5874 76
imp 5876 462
imp 5877 76
imp 5875 5878
imp 5879 76
imp 5880 76
imp 5870 5881
imp 5882 76
imp 5883 76
all 5884
imp 5885 76
+ 5079 1
= 5887 352
imp 5888 76
all 5889
imp 5890 76
imp 5891 161
= 2550 2933
imp 5893 76
all 5894
imp 5895 76
= 2555 2944
= 322 5603
imp 5898 76
all 5899
imp 5900 76
+ 5608 226
= 17 5902
imp 5903 76
all 5904
imp 5905 76
imp 5906 76
imp 5901 5907
imp 5908 76
imp 5909 76
imp 5600 5910
imp 5911 76
imp 5912 76
imp 277 5913
imp 5914 76
imp 5915 76
all 5916
imp 5917 76
imp 5918 76
all 5919
imp 5920 76
imp 5921 2583
imp 5922 76
imp 5923 76
imp 5897 5924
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
imp 5935 76
all 5936
imp 5937 76
imp 5896 5938
imp 5939 76
imp 5892 5940
imp 5941 76
imp 5942 1876
imp 5943 76
imp 5944 76
imp 5886 5945
imp 5946 76
imp 5947 76
all 5948
imp 5949 76
imp 5950 76
all 5951
imp 5952 76
= 248 473
imp 5954 76
all 5955
imp 5956 76
imp 5957 161
= 479 246
imp 5959 76
all 5960
imp 5961 76
= 485 262
imp 351 561
imp 5964 76
imp 5965 76
imp 5963 5966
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
imp 5962 5980
imp 5981 76
imp 5958 5982
imp 5983 76
imp 5524 91
imp 5524 76
imp 5986 866
imp 5987 76
imp 5985 5988
imp 5989 76
imp 5990 76
imp 5984 5991
imp 5992 76
imp 5993 76
all 5994
imp 5995 76
imp 5996 5298
imp 5953 5997
imp 5798 5998
imp 5762 5999
imp 5747 6000
all 6001
= 484 454
imp 6003 76
all 6004
imp 6005 76
= 2045 352
imp 6007 76
all 6008
imp 6009 76
= 1670 484
imp 6010 6011
= 2550 484
imp 6013 76
all 6014
imp 6015 76
= 494 0
imp 6016 6017
imp 6018 76
imp 6012 6019
imp 6020 76
= 955 484
imp 6022 76
all 6023
imp 6024 76
imp 6025 462
= 2050 965
imp 2086 1633
imp 6028 76
imp 6029 76
imp 1002 6030
imp 6031 76
imp 6032 76
imp 6027 6033
imp 6034 76
imp 6035 76
all 6036
imp 6037 76
imp 6038 76
all 6039
imp 6040 76
imp 6041 76
all 6042
imp 6043 76
imp 6044 76
all 6045
imp 6046 76
imp 6010 6047
imp 6048 76
imp 6026 6049
imp 6050 76
= 2644 3033
imp 6052 76
all 6053
imp 6054 76
imp 6055 161
+ 3033 1
= 6057 965
imp 6058 76
all 6059
imp 6060 76
+ 2936 99
= 6062 278
+ 2483 1985
= 147 6064
imp 6065 76
all 6066
imp 6067 76
imp 6068 317
all 6069
all 6070
s 5593
* 6072 5
s 6073
= 360 6074
imp 6075 76
all 6076
imp 6077 76
* 1 6074
+ 6079 114
= 17 6080
imp 6081 76
all 6082
imp 6083 76
imp 6084 76
imp 6078 6085
imp 6086 76
imp 6087 76
imp 6071 6088
imp 6089 76
imp 6090 76
imp 277 6091
imp 6092 76
imp 6093 76
all 6094
imp 6095 76
imp 6096 76
all 6097
imp 6098 76
imp 6099 429
imp 6100 76
imp 6101 76
imp 2690 6102
imp 6103 76
imp 6104 76
imp 6063 6105
imp 6106 76
imp 6107 76
all 6108
imp 6109 76
imp 6110 76
all 6111
imp 6112 76
imp 6113 76
all 6114
imp 6115 76
imp 6116 76
all 6117
imp 6118 76
imp 6061 6119
imp 6120 76
imp 6056 6121
imp 6122 76
= 3033 454
imp 6124 76
all 6125
imp 6126 76
imp 6127 459
imp 6127 76
imp 6129 462
imp 6130 76
imp 6128 6131
imp 6132 76
imp 6133 76
imp 6123 6134
imp 6135 76
imp 6136 76
all 6137
imp 6138 76
s 3376
+ 6140 1
= 6141 262
imp 6142 76
all 6143
imp 6144 76
imp 6145 161
= 2832 3376
imp 6147 76
all 6148
imp 6149 76
= 2837 3025
= 322 5821
imp 6152 76
all 6153
imp 6154 76
+ 5826 226
= 17 6156
imp 6157 76
all 6158
imp 6159 76
imp 6160 76
imp 6155 6161
imp 6162 76
imp 6163 76
imp 5818 6164
imp 6165 76
imp 6166 76
imp 277 6167
imp 6168 76
imp 6169 76
all 6170
imp 6171 76
imp 6172 76
all 6173
imp 6174 76
imp 6175 2865
imp 6176 76
imp 6177 76
imp 6151 6178
imp 6179 76
imp 6180 76
all 6181
imp 6182 76
imp 6183 76
all 6184
imp 6185 76
imp 6186 76
all 6187
imp 6188 76
imp 6189 76
all 6190
imp 6191 76
imp 6150 6192
imp 6193 76
imp 6146 6194
imp 6195 76
imp 6196 1876
imp 6197 76
imp 6198 76
imp 6139 6199
imp 6200 76
imp 6201 76
all 6202
imp 6203 76
imp 6204 76
all 6205
imp 6206 76
= 3365 494
imp 6208 76
all 6209
imp 6210 76
imp 6211 161
= 3485 484
imp 6213 76
all 6214
imp 6215 76
= 3490 530
imp 3402 3542
imp 6218 76
imp 6219 76
imp 6217 6220
imp 6221 76
imp 6222 76
all 6223
imp 6224 76
imp 6225 76
all 6226
imp 6227 76
imp 6228 76
all 6229
imp 6230 76
imp 6231 76
all 6232
imp 6233 76
imp 6216 6234
imp 6235 76
imp 6212 6236
imp 6237 76
imp 5528 91
imp 5528 76
imp 6240 866
imp 6241 76
imp 6239 6242
imp 6243 76
imp 6244 76
imp 6238 6245
imp 6246 76
imp 6247 76
all 6248
imp 6249 76
imp 6250 1930
imp 6207 6251
imp 6051 6252
imp 6021 6253
imp 6006 6254
all 6255
all 6256
= 352 454
imp 6258 76
all 6259
imp 6260 76
= 2550 262
imp 6262 76
all 6263
imp 6264 76
imp 6265 5479
= 2832 352
imp 6267 76
all 6268
imp 6269 76
imp 6270 1591
imp 6271 76
imp 6266 6272
imp 6273 76
= 1966 352
imp 6275 76
all 6276
imp 6277 76
imp 6278 462
= 2555 323
imp 2580 1633
imp 6281 76
imp 6282 76
imp 2013 6283
imp 6284 76
imp 6285 76
imp 6280 6286
imp 6287 76
imp 6288 76
all 6289
imp 6290 76
imp 6291 76
all 6292
imp 6293 76
imp 6294 76
all 6295
imp 6296 76
imp 6297 76
all 6298
imp 6299 76
imp 6265 6300
imp 6301 76
imp 6279 6302
imp 6303 76
= 3196 2944
imp 6305 76
all 6306
imp 6307 76
imp 6308 161
+ 2944 1
= 6310 323
imp 6311 76
all 6312
imp 6313 76
+ 3403 99
= 6315 1985
+ 2655 967
= 147 6317
imp 6318 76
all 6319
imp 6320 76
imp 6321 317
all 6322
all 6323
s 5811
* 6325 5
s 6326
= 360 6327
imp 6328 76
all 6329
imp 6330 76
* 1 6327
+ 6332 114
= 17 6333
imp 6334 76
all 6335
imp 6336 76
imp 6337 76
imp 6331 6338
imp 6339 76
imp 6340 76
imp 6324 6341
imp 6342 76
imp 6343 76
imp 277 6344
imp 6345 76
imp 6346 76
all 6347
imp 6348 76
imp 6349 76
all 6350
imp 6351 76
imp 6352 429
imp 6353 76
imp 6354 76
imp 3242 6355
imp 6356 76
imp 6357 76
imp 6316 6358
imp 6359 76
imp 6360 76
all 6361
imp 6362 76
imp 6363 76
all 6364
imp 6365 76
imp 6366 76
all 6367
imp 6368 76
imp 6369 76
all 6370
imp 6371 76
imp 6314 6372
imp 6373 76
imp 6309 6374
imp 6375 76
= 2944 454
imp 6377 76
all 6378
imp 6379 76
imp 6380 459
imp 6380 76
imp 6382 462
imp 6383 76
imp 6381 6384
imp 6385 76
imp 6386 76
imp 6376 6387
imp 6388 76
imp 6389 76
all 6390
imp 6391 76
+ 3034 1
= 6393 530
imp 6394 76
all 6395
imp 6396 76
imp 6397 161
= 3274 3033
imp 6399 76
all 6400
imp 6401 76
= 3279 2936
= 322 6074
imp 6404 76
all 6405
imp 6406 76
+ 6079 226
= 17 6408
imp 6409 76
all 6410
imp 6411 76
imp 6412 76
imp 6407 6413
imp 6414 76
imp 6415 76
imp 6071 6416
imp 6417 76
imp 6418 76
imp 277 6419
imp 6420 76
imp 6421 76
all 6422
imp 6423 76
imp 6424 76
all 6425
imp 6426 76
imp 6427 3307
imp 6428 76
imp 6429 76
imp 6403 6430
imp 6431 76
imp 6432 76
all 6433
imp 6434 76
imp 6435 76
all 6436
imp 6437 76
imp 6438 76
all 6439
imp 6440 76
imp 6441 76
all 6442
imp 6443 76
imp 6402 6444
imp 6445 76
imp 6398 6446
imp 6447 76
imp 6448 1876
imp 6449 76
imp 6450 76
imp 6392 6451
imp 6452 76
imp 6453 76
all 6454
imp 6455 76
imp 6456 76
all 6457
imp 6458 76
imp 5747 91
imp 5747 76
imp 6461 866
imp 6462 76
imp 6460 6463
imp 6464 76
imp 6465 76
imp 1088 6466
imp 6467 76
imp 6468 76
all 6469
imp 6470 76
imp 6471 1930
imp 6459 6472
imp 6304 6473
imp 6274 6474
imp 6261 6475
all 6476
all 6477
all 6478
= 262 454
imp 6480 76
all 6481
imp 6482 76
= 2832 530
imp 6484 76
all 6485
imp 6486 76
imp 6487 5550
= 3274 262
imp 6489 76
all 6490
imp 6491 76
imp 6492 1591
imp 6493 76
imp 6488 6494
imp 6495 76
= 2472 262
imp 6497 76
all 6498
imp 6499 76
imp 6500 462
= 2837 1406
imp 2862 1633
imp 6503 76
imp 6504 76
imp 2518 6505
imp 6506 76
imp 6507 76
imp 6502 6508
imp 6509 76
imp 6510 76
all 6511
imp 6512 76
imp 6513 76
all 6514
imp 6515 76
imp 6516 76
all 6517
imp 6518 76
imp 6519 76
all 6520
imp 6521 76
imp 6487 6522
imp 6523 76
imp 6501 6524
imp 6525 76
+ 323 388
= 3601 6527
imp 6528 76
all 6529
imp 6530 76
imp 6531 161
+ 6527 1
= 6533 1406
imp 6534 76
all 6535
imp 6536 76
+ 1985 494
+ 6538 99
= 6539 967
+ 3207 530
= 147 6541
imp 6542 76
all 6543
imp 6544 76
imp 6545 317
all 6546
all 6547
+ 2483 352
s 6549
* 6550 5
s 6551
= 360 6552
imp 6553 76
all 6554
imp 6555 76
* 1 6552
+ 6557 114
= 17 6558
imp 6559 76
all 6560
imp 6561 76
imp 6562 76
imp 6556 6563
imp 6564 76
imp 6565 76
imp 6548 6566
imp 6567 76
imp 6568 76
imp 277 6569
imp 6570 76
imp 6571 76
all 6572
imp 6573 76
imp 6574 76
all 6575
imp 6576 76
imp 6577 429
imp 6578 76
imp 6579 76
imp 3647 6580
imp 6581 76
imp 6582 76
imp 6540 6583
imp 6584 76
imp 6585 76
all 6586
imp 6587 76
imp 6588 76
all 6589
imp 6590 76
imp 6591 76
all 6592
imp 6593 76
imp 6594 76
all 6595
imp 6596 76
imp 6537 6597
imp 6598 76
imp 6532 6599
imp 6600 76
= 6527 454
imp 6602 76
all 6603
imp 6604 76
imp 6605 459
imp 6605 76
imp 6607 462
imp 6608 76
imp 6606 6609
imp 6610 76
imp 6611 76
imp 6601 6612
imp 6613 76
imp 6614 76
all 6615
imp 6616 76
+ 965 763
s 6618
+ 6619 1
= 6620 965
imp 6621 76
all 6622
imp 6623 76
imp 6624 161
= 3679 6618
imp 6626 76
all 6627
imp 6628 76
+ 278 473
= 3684 6630
+ 2655 262
= 147 6632
imp 6633 76
all 6634
imp 6635 76
imp 6636 317
all 6637
all 6638
+ 1977 484
s 6640
* 6641 5
s 6642
= 322 6643
imp 6644 76
all 6645
imp 6646 76
* 1 6643
+ 6648 226
= 17 6649
imp 6650 76
all 6651
imp 6652 76
imp 6653 76
imp 6647 6654
imp 6655 76
imp 6656 76
imp 6639 6657
imp 6658 76
imp 6659 76
imp 277 6660
imp 6661 76
imp 6662 76
all 6663
imp 6664 76
imp 6665 76
all 6666
imp 6667 76
imp 6668 3712
imp 6669 76
imp 6670 76
imp 6631 6671
imp 6672 76
imp 6673 76
all 6674
imp 6675 76
imp 6676 76
all 6677
imp 6678 76
imp 6679 76
all 6680
imp 6681 76
imp 6682 76
all 6683
imp 6684 76
imp 6629 6685
imp 6686 76
imp 6625 6687
imp 6688 76
imp 6689 1876
imp 6690 76
imp 6691 76
imp 6617 6692
imp 6693 76
imp 6694 76
all 6695
imp 6696 76
imp 6697 76
all 6698
imp 6699 76
imp 6700 1931
imp 6526 6701
imp 6496 6702
imp 6483 6703
all 6704
all 6705
all 6706
all 6707
= 1588 530
imp 2653 6709
= 3679 249
imp 6711 76
all 6712
imp 6713 76
imp 6714 1591
imp 6715 76
imp 6710 6716
imp 6717 76
imp 2648 462
imp 2690 1636
imp 6720 76
imp 6721 76
imp 2654 6722
imp 6723 76
imp 6724 76
all 6725
imp 6726 76
imp 6727 76
all 6728
imp 6729 76
imp 6730 76
all 6731
imp 6732 76
imp 6733 76
all 6734
imp 6735 76
imp 2653 6736
imp 6737 76
imp 6719 6738
imp 6739 76
= 3895 1659
imp 6741 76
all 6742
imp 6743 76
imp 6744 161
= 1665 278
imp 6746 76
all 6747
imp 6748 76
= 1671 1977
imp 3941 1736
imp 6751 76
imp 6752 76
imp 6750 6753
imp 6754 76
imp 6755 76
all 6756
imp 6757 76
imp 6758 76
all 6759
imp 6760 76
imp 6761 76
all 6762
imp 6763 76
imp 6764 76
all 6765
imp 6766 76
imp 6749 6767
imp 6768 76
imp 6745 6769
imp 6770 76
imp 6771 1768
imp 6772 76
imp 6773 76
all 6774
imp 6775 76
imp 6776 1879
imp 6777 76
imp 6778 76
all 6779
imp 6780 76
imp 6781 76
all 6782
imp 6783 76
imp 6784 1931
imp 6740 6785
imp 6718 6786
imp 458 6787
all 6788
all 6789
all 6790
all 6791
all 6792
mp 1942 2381 2381
spec 1941 473 6794
spec 6793 260 6795
spec 6708 249 6796
spec 6479 388 6797
spec 6257 763 6798
spec 6002 17 6799
spec 5743 1 6800
mp 5524 6801 2381
mp 5520 6802 2381
mp 5509 6803 2381
mp 5468 6804 2381
mp 4339 6805 2381
refl 17
law 6807
subst 5311 17 4804 6806 6808
subst 5310 4804 17 6809 4895
subst 4901 4803 99 5308 6810
subst 4802 4805 4797 4900 6811
subst 4799 4800 4797 6812 2381
intro 6813
mp 4340 2381 2381
intro 6815
intro 6816
mp 4342 2381 6817
intro 6818
dne 6819
mp 4340 6814 6820
intro 6821
mp 4339 2381 2381
intro 6823
intro 6824
mp 4342 2381 6825
intro 6826
dne 6827
mp 4339 6822 6828
intro 6829
mp 4343 2381 2381
intro 6831
intro 6832
mp 4345 2381 6833
intro 6834
dne 6835
mp 4343 6830 6836
intro 6837
mp 4292 2381 2381
intro 6839
intro 6840
mp 4345 2381 6841
intro 6842
dne 6843
mp 4292 6838 6844
intro 6845
mp 4346 6846 2381
mp 4798 2381 6847
intro 6848
gen 6849
mp 4348 2381 6850
intro 6851
dne 6852
mp 4796 2381 6853
intro 6854
gen 6855
mp 4351 4794 6856
intro 6857
dne 6858
intro 6859
mp 3094 2381 2381
intro 6861
intro 6862
mp 3096 2381 6863
intro 6864
dne 6865
mp 3094 6860 6866
intro 6867
mp 3093 2381 2381
intro 6869
intro 6870
mp 3096 2381 6871
intro 6872
dne 6873
mp 3093 6868 6874
intro 6875
mp 3097 2381 2381
intro 6877
intro 6878
mp 3099 2381 6879
intro 6880
dne 6881
mp 3097 6876 6882
intro 6883
mp 2922 2381 2381
intro 6885
intro 6886
mp 3099 2381 6887
intro 6888
dne 6889
mp 2922 6884 6890
intro 6891
mp 3100 6892 2381
mp 4212 2381 6893
intro 6894
gen 6895
mp 3102 2381 6896
intro 6897
dne 6898
mp 4210 2381 6899
intro 6900
gen 6901
mp 3105 4208 6902
intro 6903
dne 6904
intro 6905
intro 6906
gen 6907
gen 6908
intro 6909
gen 6910
mp 2261 2804 6911
intro 6912
intro 6913
intro 6914
gen 6915
gen 6916
gen 6917
gen 6918
intro 6919
intro 6920
intro 6921
intro 2381
mp 1943 6922 6923
intro 6924
= 248 114
imp 6926 76
all 6927
imp 6928 76
imp 6929 161
= 115 246
imp 6931 76
all 6932
imp 6933 76
= 764 262
imp 351 838
imp 6936 76
imp 6937 76
imp 6935 6938
imp 6939 76
imp 6940 76
all 6941
imp 6942 76
imp 6943 76
all 6944
imp 6945 76
imp 6946 76
all 6947
imp 6948 76
imp 6949 76
all 6950
imp 6951 76
imp 6934 6952
imp 6953 76
imp 6930 6954
imp 6955 76
imp 6956 871
imp 6957 76
imp 6958 76
all 6959
imp 6960 76
imp 6961 614
imp 6962 76
imp 6963 76
imp 245 6964
imp 6965 76
imp 6966 76
all 6967
imp 6968 76
imp 6969 76
all 6970
imp 6971 76
imp 2415 6972
all 6973
imp 6974 76
imp 2411 6975
imp 6976 76
imp 6977 76
imp 207 6978
imp 6979 76
imp 6980 76
all 6981
imp 6982 76
imp 6983 76
all 6984
imp 6985 76
imp 1601 161
imp 1627 432
imp 6988 76
imp 6989 76
imp 1603 6990
imp 6991 76
imp 6992 76
all 6993
imp 6994 76
imp 6995 76
all 6996
imp 6997 76
imp 6998 76
all 6999
imp 7000 76
imp 7001 76
all 7002
imp 7003 76
imp 1587 7004
imp 7005 76
imp 6987 7006
imp 7007 76
imp 7008 1924
imp 7009 76
imp 7010 76
all 7011
imp 7012 76
imp 7013 3095
imp 7014 76
imp 7015 76
imp 6986 7016
imp 7017 76
imp 7018 76
all 7019
imp 7020 76
imp 7021 76
all 7022
imp 7023 76
= 360 2431
imp 7025 76
all 7026
imp 7027 76
+ 2436 114
= 17 7029
imp 7030 76
all 7031
imp 7032 76
imp 7033 76
imp 7028 7034
imp 7035 76
imp 2448 4418
all 7037
imp 7038 76
imp 7036 7039
imp 7040 76
imp 7041 76
imp 207 7042
imp 7043 76
imp 7044 76
all 7045
imp 7046 76
imp 7047 76
all 7048
imp 7049 76
= 753 763
imp 7051 76
all 7052
imp 7053 76
imp 7054 161
= 1132 388
imp 7056 76
all 7057
imp 7058 76
= 1137 494
imp 800 1211
imp 7061 76
imp 7062 76
imp 7060 7063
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
imp 7059 7077
imp 7078 76
imp 7055 7079
imp 7080 76
imp 1236 91
imp 1238 866
imp 7083 76
imp 7082 7084
imp 7085 76
imp 7086 76
imp 7081 7087
imp 7088 76
imp 7089 76
all 7090
imp 7091 76
imp 7092 4341
imp 7093 76
imp 7094 76
imp 7050 7095
imp 7096 76
imp 7097 76
all 7098
imp 7099 76
imp 7100 76
all 7101
imp 7102 76
* 396 99
s 7104
= 147 7105
imp 7106 76
all 7107
imp 7108 76
* 1 7105
+ 7110 17
= 114 7111
imp 7112 76
all 7113
imp 7114 76
imp 7115 76
imp 7109 7116
imp 7117 76
s 396
* 7119 99
s 7120
= 597 7121
imp 7122 76
all 7123
imp 7124 76
* 1 7121
+ 7126 18
= 114 7127
imp 7128 76
all 7129
imp 7130 76
imp 7131 76
imp 7125 7132
imp 7133 76
imp 7134 76
imp 7092 7135
imp 7136 76
imp 7137 76
imp 7118 7138
imp 7139 76
imp 7140 76
all 7141
imp 7142 76
imp 7143 76
all 7144
= 360 210
imp 7146 76
all 7147
imp 7148 76
spec 1381 99 2381
spec 79 208 2381
mp 7149 7150 7151
imp 4231 4499
all 7153
imp 7154 76
imp 4227 7155
imp 7156 76
imp 7157 76
imp 207 7158
imp 7159 76
imp 7160 76
all 7161
imp 7162 76
imp 7163 76
all 7164
imp 7165 76
= 1126 388
imp 7167 76
all 7168
imp 7169 76
imp 7170 161
= 1782 260
imp 7172 76
all 7173
imp 7174 76
= 1787 246
imp 1173 1853
imp 7177 76
imp 7178 76
imp 7176 7179
imp 7180 76
imp 7181 76
all 7182
imp 7183 76
imp 7184 76
all 7185
imp 7186 76
imp 7187 76
all 7188
imp 7189 76
imp 7190 76
all 7191
imp 7192 76
imp 7175 7193
imp 7194 76
imp 7171 7195
imp 7196 76
imp 7197 4334
imp 7198 76
imp 7199 76
all 7200
imp 7201 76
= 226 8
imp 7203 76
imp 7202 7204
imp 7205 76
imp 7206 76
imp 7166 7207
imp 7208 76
imp 7209 76
all 7210
imp 7211 76
imp 7212 76
all 7213
imp 7214 76
imp 4517 4278
all 7216
imp 7217 76
imp 823 7218
imp 7219 76
imp 7220 76
imp 207 7221
imp 7222 76
imp 7223 76
all 7224
imp 7225 76
imp 7226 76
all 7227
imp 7228 76
= 1658 260
imp 7230 76
all 7231
imp 7232 76
imp 7233 161
= 4584 473
imp 7235 76
all 7236
imp 7237 76
= 4589 484
imp 1696 4617
imp 7240 76
imp 7241 76
imp 7239 7242
imp 7243 76
imp 7244 76
all 7245
imp 7246 76
imp 7247 76
all 7248
imp 7249 76
imp 7250 76
all 7251
imp 7252 76
imp 7253 76
all 7254
imp 7255 76
imp 7238 7256
imp 7257 76
imp 7234 7258
imp 7259 76
imp 7260 4649
imp 7261 76
imp 7262 76
all 7263
imp 7264 76
= 249 8
imp 7266 76
imp 7265 7267
imp 7268 76
imp 7269 76
imp 7229 7270
imp 7271 76
imp 7272 76
all 7273
imp 7274 76
imp 7275 76
all 7276
imp 7277 76
= 322 4214
imp 7279 76
all 7280
imp 7281 76
+ 4219 226
= 17 7283
imp 7284 76
all 7285
imp 7286 76
imp 7287 76
imp 7282 7288
imp 7289 76
imp 7290 7155
imp 7291 76
imp 7292 76
imp 207 7293
imp 7294 76
imp 7295 76
all 7296
imp 7297 76
imp 7298 76
all 7299
imp 7300 76
= 226 25
imp 7302 76
imp 7202 7303
imp 7304 76
imp 7305 76
imp 7301 7306
imp 7307 76
imp 7308 76
all 7309
imp 7310 76
spec 7276 5 2381
spec 7309 1 2381
= 226 200
imp 7314 76
all 7315
imp 7316 76
imp 7317 76
imp 198 7318
imp 7319 76
= 209 2398
imp 7321 76
all 7322
imp 7323 76
+ 2403 99
= 226 7325
imp 7326 76
all 7327
imp 7328 76
imp 7329 76
imp 7324 7330
imp 7331 76
= 388 238
imp 7333 76
all 7334
imp 7335 76
imp 7336 76
imp 236 7337
imp 7338 76
= 388 606
imp 7340 76
all 7341
imp 7342 76
imp 7343 76
imp 604 7344
imp 7345 76
imp 7346 76
imp 6961 7347
imp 7348 76
imp 7349 76
imp 7339 7350
imp 7351 76
imp 7352 76
all 7353
imp 7354 76
imp 7355 76
all 7356
imp 7357 76
imp 2415 7358
all 7359
imp 7360 76
imp 7332 7361
imp 7362 76
imp 7363 76
imp 7320 7364
imp 7365 76
imp 7366 76
all 7367
imp 7368 76
spec 7048 99 2381
* 191 99
s 7371
= 192 7372
imp 7373 76
all 7374
imp 7375 76
* 1 7372
+ 7377 0
= 114 7378
imp 7379 76
all 7380
imp 7381 76
imp 7382 76
imp 7376 7383
imp 7384 76
* 208 249
s 7386
= 147 7387
imp 7388 76
all 7389
imp 7390 76
* 1 7387
+ 7392 17
= 763 7393
imp 7394 76
all 7395
imp 7396 76
imp 7397 76
imp 7391 7398
imp 7399 76
* 598 249
s 7401
= 597 7402
imp 7403 76
all 7404
imp 7405 76
* 1 7402
+ 7407 18
= 763 7408
imp 7409 76
all 7410
imp 7411 76
imp 7412 76
imp 7406 7413
imp 7414 76
imp 7415 76
imp 1467 7416
imp 7417 76
imp 7418 76
imp 7400 7419
imp 7420 76
imp 7421 76
all 7422
imp 7423 76
imp 7424 76
all 7425
imp 7426 76
imp 954 7427
all 7428
imp 7429 76
imp 7118 7430
imp 7431 76
imp 7432 76
imp 7385 7433
imp 7434 76
spec 7367 17 2381
mp 7385 2381 2381
mp 7118 2381 2381
= 7 1596
imp 7439 76
all 7440
imp 7441 76
* 208 763
s 7443
= 147 7444
imp 7445 76
all 7446
imp 7447 76
* 1 7444
+ 7449 17
= 388 7450
imp 7451 76
all 7452
imp 7453 76
imp 7454 76
imp 7448 7455
imp 7456 76
* 598 763
s 7458
= 597 7459
imp 7460 76
all 7461
imp 7462 76
* 1 7459
+ 7464 18
= 388 7465
imp 7466 76
all 7467
imp 7468 76
imp 7469 76
imp 7463 7470
imp 7471 76
imp 7472 76
imp 6961 7473
imp 7474 76
imp 7475 76
imp 7457 7476
imp 7477 76
imp 7478 76
all 7479
imp 7480 76
imp 7481 76
all 7482
imp 7483 76
imp 4371 7484
spec 7485 1 2381
= 1132 1596
imp 7487 76
all 7488
imp 7489 76
= 1782 5
imp 7491 76
all 7492
imp 7493 76
imp 7494 182
imp 392 7495
= 209 17
imp 7497 76
all 7498
imp 7499 76
= 209 5
imp 7501 76
all 7502
imp 7503 76
imp 95 7504
imp 7500 7505
all 7506
spec 112 163 2381
spec 7507 249 7508
spec 7496 396 7509
mp 954 7510 2381
spec 89 249 2381
mp 7490 7511 7512
mp 7442 7486 7513
intro 7514
gen 7515
mp 7429 7438 7516
intro 7517
mp 7432 7437 7518
intro 7519
mp 7435 7436 7520
intro 7521
mp 7369 7370 7522
intro 7523
mp 7050 2381 7524
mp 7092 2381 2381
= 322 7121
imp 7527 76
all 7528
imp 7529 76
+ 7126 226
= 114 7531
imp 7532 76
all 7533
imp 7534 76
imp 7535 76
imp 7530 7536
imp 7537 76
* 4352 114
s 7539
= 1249 7540
imp 7541 76
all 7542
imp 7543 76
* 1 7540
+ 7545 249
= 226 7546
imp 7547 76
all 7548
imp 7549 76
imp 7550 76
imp 7544 7551
imp 7552 76
= 7 7540
imp 7554 76
all 7555
imp 7556 76
+ 7545 5
= 226 7558
imp 7559 76
all 7560
imp 7561 76
imp 7562 76
imp 7557 7563
imp 7564 76
= 226 1
imp 7565 7566
imp 7553 7567
* 4433 226
s 7569
= 147 7570
imp 7571 76
all 7572
imp 7573 76
* 1 7570
+ 7575 17
= 249 7576
imp 7577 76
all 7578
imp 7579 76
imp 7580 76
imp 7574 7581
imp 7582 76
= 7 7570
imp 7584 76
all 7585
imp 7586 76
+ 7575 5
= 249 7588
imp 7589 76
all 7590
imp 7591 76
imp 7592 76
imp 7587 7593
imp 7594 76
imp 7595 91
imp 7583 7596
all 7597
= 7 7387
imp 7599 76
all 7600
imp 7601 76
+ 7392 5
= 763 7603
imp 7604 76
all 7605
imp 7606 76
imp 7607 76
imp 7602 7608
imp 7609 76
imp 7610 91
imp 7400 7611
all 7612
all 7613
= 388 721
imp 7615 76
all 7616
imp 7617 76
imp 7618 76
imp 720 7619
imp 7620 76
imp 7621 91
imp 7339 7622
all 7623
all 7624
all 7625
spec 734 99 2381
spec 7626 17 7627
spec 7614 321 7628
spec 7598 114 7629
spec 7568 8 7630
mp 7538 7631 2381
mp 7134 7632 2381
mp 4340 7526 7633
intro 7634
mp 7094 7525 7635
intro 7636
mp 7097 7313 7637
intro 7638
mp 7311 7312 7639
intro 7640
intro 7641
mp 7134 2381 2381
intro 7643
intro 7644
mp 7136 2381 7645
intro 7646
dne 7647
mp 7134 7642 7648
intro 7649
intro 7526
intro 7651
mp 7136 2381 7652
intro 7653
dne 7654
mp 7092 7650 7655
intro 7656
mp 7137 2381 2381
intro 7658
intro 7659
mp 7139 2381 7660
intro 7661
dne 7662
mp 7137 7657 7663
intro 7664
intro 7438
intro 7666
mp 7139 2381 7667
intro 7668
dne 7669
mp 7118 7665 7670
intro 7671
mp 7140 7672 2381
mp 7278 2381 7673
intro 7674
gen 7675
mp 7142 2381 7676
intro 7677
dne 7678
mp 7215 2381 7679
intro 7680
gen 7681
mp 7145 7152 7682
intro 7683
dne 7684
intro 7685
mp 1382 2381 2381
intro 7687
intro 7688
mp 1384 2381 7689
intro 7690
dne 7691
mp 1382 7686 7692
intro 7693
mp 920 2381 2381
intro 7695
intro 7696
mp 1384 2381 7697
intro 7698
dne 7699
mp 920 7694 7700
intro 7701
mp 1385 2381 2381
intro 7703
intro 7704
mp 1387 2381 7705
intro 7706
dne 7707
mp 1385 7702 7708
intro 7709
mp 207 2381 2381
intro 7711
intro 7712
mp 1387 2381 7713
intro 7714
dne 7715
mp 207 7710 7716
intro 7717
mp 1388 7718 2381
mp 7103 2381 7719
intro 7720
gen 7721
mp 1390 2381 7722
intro 7723
dne 7724
mp 7024 2381 7725
intro 7726
gen 7727
mp 1393 2381 7728
intro 7729
dne 7730
intro 7731
gen 7732
gen 7733
gen 7734
mp 1583 6925 7735
intro 7736
imp 2415 2132
all 7738
imp 7739 76
imp 2411 7740
imp 7741 76
imp 7742 76
imp 207 7743
imp 7744 76
imp 7745 76
all 7746
imp 7747 76
imp 7748 76
all 7749
imp 7750 76
imp 4327 459
imp 4329 462
imp 7753 76
imp 7752 7754
imp 7755 76
imp 7756 76
imp 4323 7757
imp 7758 76
imp 7759 76
all 7760
imp 7761 76
= 1597 388
imp 7763 76
all 7764
imp 7765 76
imp 7766 161
= 1782 763
imp 7768 76
all 7769
imp 7770 76
= 1787 473
imp 1627 1853
imp 7773 76
imp 7774 76
imp 7772 7775
imp 7776 76
imp 7777 76
all 7778
imp 7779 76
imp 7780 76
all 7781
imp 7782 76
imp 7783 76
all 7784
imp 7785 76
imp 7786 76
all 7787
imp 7788 76
imp 7771 7789
imp 7790 76
imp 7767 7791
imp 7792 76
imp 7793 584
imp 7794 76
imp 7795 76
imp 7762 7796
imp 7797 76
imp 7798 76
all 7799
imp 7800 76
imp 7801 76
all 7802
imp 7803 76
imp 7804 3095
imp 7805 76
imp 7806 76
imp 7751 7807
imp 7808 76
imp 7809 76
all 7810
imp 7811 76
imp 7812 76
all 7813
imp 7814 76
imp 2448 2626
all 7816
imp 7817 76
imp 7036 7818
imp 7819 76
imp 7820 76
imp 207 7821
imp 7822 76
imp 7823 76
all 7824
imp 7825 76
imp 7826 76
all 7827
imp 7828 76
imp 4642 459
imp 4644 462
imp 7831 76
imp 7830 7832
imp 7833 76
imp 7834 76
imp 4638 7835
imp 7836 76
imp 7837 76
all 7838
imp 7839 76
= 753 260
imp 7841 76
all 7842
imp 7843 76
imp 7844 161
= 4584 388
imp 7846 76
all 7847
imp 7848 76
= 4589 494
imp 800 4617
imp 7851 76
imp 7852 76
imp 7850 7853
imp 7854 76
imp 7855 76
all 7856
imp 7857 76
imp 7858 76
all 7859
imp 7860 76
imp 7861 76
all 7862
imp 7863 76
imp 7864 76
all 7865
imp 7866 76
imp 7849 7867
imp 7868 76
imp 7845 7869
imp 7870 76
imp 7871 584
imp 7872 76
imp 7873 76
imp 7840 7874
imp 7875 76
imp 7876 76
all 7877
imp 7878 76
imp 7879 76
all 7880
imp 7881 76
imp 7882 4341
imp 7883 76
imp 7884 76
imp 7829 7885
imp 7886 76
imp 7887 76
all 7888
imp 7889 76
imp 7890 76
all 7891
imp 7892 76
imp 7882 7135
imp 7894 76
imp 7895 76
imp 7118 7896
imp 7897 76
imp 7898 76
all 7899
imp 7900 76
imp 7901 76
all 7902
spec 925 99 2381
mp 7149 7904 7151
imp 4231 2908
all 7906
imp 7907 76
imp 4227 7908
imp 7909 76
imp 7910 76
imp 207 7911
imp 7912 76
imp 7913 76
all 7914
imp 7915 76
imp 7916 76
all 7917
imp 7918 76
imp 5524 459
imp 5986 462
imp 7921 76
imp 7920 7922
imp 7923 76
imp 7924 76
imp 5984 7925
imp 7926 76
imp 7927 76
all 7928
imp 7929 76
= 1126 473
imp 7931 76
all 7932
imp 7933 76
imp 7934 161
= 479 260
imp 7936 76
all 7937
imp 7938 76
= 485 246
imp 1173 561
imp 7941 76
imp 7942 76
imp 7940 7943
imp 7944 76
imp 7945 76
all 7946
imp 7947 76
imp 7948 76
all 7949
imp 7950 76
imp 7951 76
all 7952
imp 7953 76
imp 7954 76
all 7955
imp 7956 76
imp 7939 7957
imp 7958 76
imp 7935 7959
imp 7960 76
imp 7961 584
imp 7962 76
imp 7963 76
imp 7930 7964
imp 7965 76
imp 7966 76
all 7967
imp 7968 76
imp 7969 76
all 7970
imp 7971 76
imp 7972 7204
imp 7973 76
imp 7974 76
imp 7919 7975
imp 7976 76
imp 7977 76
all 7978
imp 7979 76
imp 7980 76
all 7981
imp 7982 76
imp 4517 3350
all 7984
imp 7985 76
imp 823 7986
imp 7987 76
imp 7988 76
imp 207 7989
imp 7990 76
imp 7991 76
all 7992
imp 7993 76
imp 7994 76
all 7995
imp 7996 76
imp 5528 459
imp 6240 462
imp 7999 76
imp 7998 8000
imp 8001 76
imp 8002 76
imp 6238 8003
imp 8004 76
imp 8005 76
all 8006
imp 8007 76
= 1658 494
imp 8009 76
all 8010
imp 8011 76
imp 8012 161
= 3490 484
imp 1696 3542
imp 8015 76
imp 8016 76
imp 8014 8017
imp 8018 76
imp 8019 76
all 8020
imp 8021 76
imp 8022 76
all 8023
imp 8024 76
imp 8025 76
all 8026
imp 8027 76
imp 8028 76
all 8029
imp 8030 76
imp 5515 8031
imp 8032 76
imp 8013 8033
imp 8034 76
imp 8035 584
imp 8036 76
imp 8037 76
imp 8008 8038
imp 8039 76
imp 8040 76
all 8041
imp 8042 76
imp 8043 76
all 8044
imp 8045 76
imp 8046 7267
imp 8047 76
imp 8048 76
imp 7997 8049
imp 8050 76
imp 8051 76
all 8052
imp 8053 76
imp 8054 76
all 8055
imp 8056 76
imp 7290 7908
imp 8058 76
imp 8059 76
imp 207 8060
imp 8061 76
imp 8062 76
all 8063
imp 8064 76
imp 8065 76
all 8066
imp 8067 76
imp 7972 7303
imp 8069 76
imp 8070 76
imp 8068 8071
imp 8072 76
imp 8073 76
all 8074
imp 8075 76
spec 8055 5 2381
spec 8074 1 2381
imp 2121 7347
imp 8079 76
imp 8080 76
imp 7339 8081
imp 8082 76
imp 8083 76
all 8084
imp 8085 76
imp 8086 76
all 8087
imp 8088 76
imp 2415 8089
all 8090
imp 8091 76
imp 7332 8092
imp 8093 76
imp 8094 76
imp 7320 8095
imp 8096 76
imp 8097 76
all 8098
imp 8099 76
spec 7827 99 2381
imp 1099 7416
imp 8102 76
imp 8103 76
imp 7400 8104
imp 8105 76
imp 8106 76
all 8107
imp 8108 76
imp 8109 76
all 8110
imp 8111 76
imp 954 8112
all 8113
imp 8114 76
imp 7118 8115
imp 8116 76
imp 8117 76
imp 7385 8118
imp 8119 76
spec 8098 17 2381
imp 2121 7473
imp 8122 76
imp 8123 76
imp 7457 8124
imp 8125 76
imp 8126 76
all 8127
imp 8128 76
imp 8129 76
all 8130
imp 8131 76
imp 4371 8132
spec 8133 1 2381
mp 7442 8134 7513
intro 8135
gen 8136
mp 8114 7438 8137
intro 8138
mp 8117 7437 8139
intro 8140
mp 8120 8121 8141
intro 8142
mp 8100 8101 8143
intro 8144
mp 7829 2381 8145
mp 7882 2381 2381
mp 4340 8147 7633
intro 8148
mp 7884 8146 8149
intro 8150
mp 7887 8078 8151
intro 8152
mp 8076 8077 8153
intro 8154
intro 8155
mp 7894 2381 7645
intro 8157
dne 8158
mp 7134 8156 8159
intro 8160
intro 8147
intro 8162
mp 7894 2381 8163
intro 8164
dne 8165
mp 7882 8161 8166
intro 8167
mp 7895 2381 2381
intro 8169
intro 8170
mp 7897 2381 8171
intro 8172
dne 8173
mp 7895 8168 8174
intro 8175
mp 7897 2381 7667
intro 8177
dne 8178
mp 7118 8176 8179
intro 8180
mp 7898 8181 2381
mp 8057 2381 8182
intro 8183
gen 8184
mp 7900 2381 8185
intro 8186
dne 8187
mp 7983 2381 8188
intro 8189
gen 8190
mp 7903 7905 8191
intro 8192
dne 8193
intro 8194
mp 926 2381 2381
intro 8196
intro 8197
mp 928 2381 8198
intro 8199
dne 8200
mp 926 8195 8201
intro 8202
mp 928 2381 7697
intro 8204
dne 8205
mp 920 8203 8206
intro 8207
mp 929 2381 2381
intro 8209
intro 8210
mp 931 2381 8211
intro 8212
dne 8213
mp 929 8208 8214
intro 8215
mp 931 2381 7713
intro 8217
dne 8218
mp 207 8216 8219
intro 8220
mp 932 8221 2381
mp 7893 2381 8222
intro 8223
gen 8224
mp 934 2381 8225
intro 8226
dne 8227
mp 7815 2381 8228
intro 8229
gen 8230
mp 937 2381 8231
intro 8232
dne 8233
intro 8234
gen 8235
gen 8236
gen 8237
gen 8238
mp 1333 7737 8239
intro 8240
* 191 17
s 8242
= 360 8243
imp 8244 76
all 8245
imp 8246 76
* 1 8243
+ 8248 114
= 99 8249
imp 8250 76
all 8251
imp 8252 76
imp 8253 76
imp 8247 8254
imp 8255 76
= 7 8243
imp 8257 76
all 8258
imp 8259 76
+ 8248 5
= 99 8261
imp 8262 76
all 8263
imp 8264 76
imp 8265 76
imp 8260 8266
imp 8267 76
= 99 1
imp 8268 8269
imp 8256 8270
= 147 7372
imp 8272 76
all 8273
imp 8274 76
+ 7377 17
= 114 8276
imp 8277 76
all 8278
imp 8279 76
imp 8280 76
imp 8275 8281
imp 8282 76
= 7 7372
imp 8284 76
all 8285
imp 8286 76
+ 7377 5
= 114 8288
imp 8289 76
all 8290
imp 8291 76
imp 8292 76
imp 8287 8293
imp 8294 76
imp 8295 91
imp 8283 8296
all 8297
= 249 238
imp 8299 76
all 8300
imp 8301 76
imp 8302 76
imp 236 8303
imp 8304 76
= 249 721
imp 8306 76
all 8307
imp 8308 76
imp 8309 76
imp 720 8310
imp 8311 76
imp 8312 91
imp 8305 8313
all 8314
all 8315
all 8316
spec 734 5 2381
spec 8317 1 8318
spec 732 0 8319
spec 8298 17 8320
spec 8271 0 8321
mp 747 8322 2381
mp 207 8323 2381
intro 8324
mp 889 2381 2381
intro 8326
intro 8327
mp 891 2381 8328
intro 8329
dne 8330
mp 889 8325 8331
intro 8332
mp 747 2381 2381
intro 8334
intro 8335
mp 891 2381 8336
intro 8337
dne 8338
mp 747 8333 8339
intro 8340
mp 892 2381 2381
intro 8342
intro 8343
mp 894 2381 8344
intro 8345
dne 8346
mp 892 8341 8347
intro 8348
mp 894 2381 7713
intro 8350
dne 8351
mp 207 8349 8352
intro 8353
mp 895 8354 2381
mp 462 2381 8355
intro 8356
gen 8357
mp 897 2381 8358
intro 8359
dne 8360
mp 866 2381 8361
intro 8362
gen 8363
mp 900 2381 8364
intro 8365
dne 8366
intro 8367
gen 8368
gen 8369
mp 904 8241 8370
intro 8371
* 232 1
+ 8373 5
= 8374 226
imp 8375 76
all 8376
imp 8377 76
imp 8378 76
imp 720 8379
imp 8380 76
+ 8373 17
= 8382 226
imp 8383 76
all 8384
imp 8385 76
imp 8386 76
imp 236 8387
imp 8388 76
* 210 226
s 8390
= 209 8391
imp 8392 76
all 8393
imp 8394 76
* 8391 1
+ 8396 99
= 8397 249
imp 8398 76
all 8399
imp 8400 76
imp 8401 76
imp 8395 8402
imp 8403 76
= 7 8391
imp 8405 76
all 8406
imp 8407 76
+ 8396 5
= 8409 249
imp 8410 76
all 8411
imp 8412 76
imp 8413 76
imp 8408 8414
imp 8415 76
imp 8416 459
imp 8404 8417
* 321 249
s 8419
= 147 8420
imp 8421 76
all 8422
imp 8423 76
* 8420 1
+ 8425 17
= 8426 763
imp 8427 76
all 8428
imp 8429 76
imp 8430 76
imp 8424 8431
imp 8432 76
= 7 8420
imp 8434 76
all 8435
imp 8436 76
+ 8425 5
= 8438 763
imp 8439 76
all 8440
imp 8441 76
imp 8442 76
imp 8437 8443
imp 8444 76
imp 8445 91
imp 8433 8446
all 8447
= 677 388
imp 8449 76
all 8450
imp 8451 76
imp 8452 76
imp 675 8453
imp 8454 76
= 689 388
imp 8456 76
all 8457
imp 8458 76
imp 8459 76
imp 688 8460
imp 8461 76
imp 8462 91
imp 8455 8463
all 8464
all 8465
spec 701 114 2381
spec 8466 283 8467
spec 8448 5 8468
spec 8418 1 8469
* 1 8391
+ 8471 5
= 249 8472
imp 8473 76
all 8474
imp 8475 76
imp 8476 76
imp 8408 8477
imp 8478 76
imp 8479 8416
* 146 249
s 8481
= 7 8482
imp 8483 76
all 8484
imp 8485 76
* 1 8482
+ 8487 5
= 763 8488
imp 8489 76
all 8490
imp 8491 76
imp 8492 76
imp 8486 8493
imp 8494 76
* 8482 1
+ 8496 5
= 8497 763
imp 8498 76
all 8499
imp 8500 76
imp 8501 76
imp 8486 8502
imp 8503 76
imp 8495 8504
all 8505
= 388 290
imp 8507 76
all 8508
imp 8509 76
imp 8510 76
imp 288 8511
imp 8512 76
= 704 388
imp 8514 76
all 8515
imp 8516 76
imp 8517 76
imp 288 8518
imp 8519 76
imp 8513 8520
all 8521
all 8522
spec 715 114 2381
spec 8523 99 8524
spec 8506 17 8525
spec 8480 5 8526
mp 245 8527 2381
mp 8389 8470 8528
spec 8480 1 8526
mp 728 8530 2381
mp 8381 8529 8531
intro 8532
intro 8533
gen 8534
gen 8535
gen 8536
gen 8537
gen 8538
mp 735 8372 8539
intro 8540
mp 288 2381 2381
intro 8542
intro 8543
mp 296 2381 8544
intro 8545
dne 8546
mp 288 2381 8547
mp 294 2381 2381
intro 8549
intro 8550
mp 296 2381 8551
intro 8552
dne 8553
spec 8384 1 2381
* 232 5
+ 8556 17
= 8557 1
subst 4815 114 290 2381 4817
= 8557 42
= 8373 237
spec 59 284 2381
spec 8561 1 8562
refl 704
law 8564
subst 8560 703 289 8563 8565
subst 8558 290 114 8559 8566
mp 705 8555 8567
intro 8568
mp 8386 2381 8569
intro 8570
gen 8571
mp 293 8554 8572
intro 8573
dne 8574
mp 708 8548 8575
intro 8576
intro 8577
gen 8578
gen 8579
gen 8580
gen 8581
mp 716 8541 8582
intro 8583
imp 662 76
all 8585
= 99 17
+ 211 17
= 658 8588
+ 1 114
= 8590 4178
= 114 99
imp 8591 8592
+ 1 226
= 8594 13
= 226 5
imp 8595 8596
all 8597
spec 46 99 2381
spec 8598 17 8599
spec 8593 211 8600
* 321 17
+ 8602 114
= 8603 1
* 321 1
+ 8605 99
+ 8602 99
= 8606 8607
= 1 17
= 8 99
imp 8610 76
all 8611
imp 8612 76
imp 8613 459
imp 108 8614
spec 189 5 2381
spec 8615 1 8616
= 209 321
imp 8618 76
all 8619
imp 8620 76
= 360 396
imp 8622 76
all 8623
imp 8624 76
+ 2147 99
= 8626 249
+ 8605 114
= 8628 249
imp 8629 174
imp 8627 8630
imp 8625 8631
= 322 1596
imp 8633 76
all 8634
imp 8635 76
+ 397 114
= 8637 763
* 396 1
+ 8639 226
= 8640 763
imp 8641 174
imp 8638 8642
imp 8636 8643
all 8644
= 1249 752
imp 8646 76
all 8647
imp 8648 76
+ 2397 226
= 8650 388
* 1596 1
+ 8652 17
= 8653 388
imp 8654 174
imp 8651 8655
imp 8649 8656
all 8657
all 8658
= 360 1125
imp 8660 76
all 8661
imp 8662 76
+ 2430 99
= 8664 260
* 752 1
+ 8666 17
= 8667 260
imp 8668 174
imp 8665 8669
imp 8663 8670
all 8671
all 8672
all 8673
= 658 473
= 661 473
imp 8676 174
imp 8675 8677
imp 657 8678
all 8679
all 8680
all 8681
all 8682
spec 670 226 2381
spec 8683 114 8684
spec 8674 17 8685
spec 8659 99 8686
spec 8645 1 8687
spec 8632 5 8688
mp 8621 8689 2381
mp 662 8690 2381
mp 659 8691 2381
mp 95 8617 8692
= 322 396
imp 8694 76
all 8695
imp 8696 76
= 8603 249
= 8606 249
imp 8699 8613
imp 8698 8700
imp 8697 8701
= 1249 1596
imp 8703 76
all 8704
imp 8705 76
+ 397 226
= 8707 763
+ 8639 114
= 8709 763
imp 8710 174
imp 8708 8711
imp 8706 8712
all 8713
= 1597 752
imp 8715 76
all 8716
imp 8717 76
+ 2397 249
= 8719 388
imp 8720 8655
imp 8718 8721
all 8722
all 8723
spec 8674 99 8685
spec 8724 17 8725
spec 8714 5 8726
spec 8702 1 8727
mp 657 8728 2381
mp 659 8729 2381
mp 662 8730 2381
mp 174 8693 8731
refl 5
law 8733
subst 8609 5 1 8732 8734
subst 2365 1 5 8735 2386
refl 8588
law 8737
subst 8608 5 1 8736 8738
= 1 8626
refl 661
law 8741
subst 8740 661 226 2381 8742
subst 4799 661 8588 8739 8743
subst 8604 226 8588 8744 2381
mp 8589 8601 8745
mp 8587 2381 8746
intro 8747
gen 8748
mp 8586 2381 8749
intro 8750
dne 8751
mp 37 2381 8752
intro 8753
gen 8754
mp 680 2381 8755
intro 8756
dne 8757
intro 8758
mp 693 2381 2381
intro 8760
intro 8761
mp 695 2381 8762
intro 8763
dne 8764
mp 693 8759 8765
intro 8766
mp 688 2381 2381
intro 8768
intro 8769
mp 695 2381 8770
intro 8771
dne 8772
mp 688 8767 8773
intro 8774
mp 696 8775 2381
intro 8776
mp 681 2381 2381
intro 8778
intro 8779
mp 683 2381 8780
intro 8781
dne 8782
mp 681 8777 8783
intro 8784
mp 675 2381 2381
intro 8786
intro 8787
mp 683 2381 8788
intro 8789
dne 8790
mp 675 8785 8791
intro 8792
mp 684 8793 2381
intro 8794
intro 8795
gen 8796
gen 8797
gen 8798
gen 8799
mp 702 8584 8800
intro 8801
s 8603
+ 8803 1
= 8804 8603
imp 8805 76
all 8806
imp 8807 76
spec 159 658 2381
+ 8626 1
= 8810 8603
imp 8811 76
all 8812
imp 8813 76
= 8804 8626
imp 8815 76
all 8816
imp 8817 76
+ 7104 226
s 8819
+ 8820 1
* 396 17
+ 8822 114
= 8821 8823
imp 8824 76
all 8825
imp 8826 76
+ 8823 1
= 8828 5
imp 8829 76
all 8830
imp 8831 76
= 8821 5
imp 8833 76
all 8834
imp 8835 76
imp 8832 8836
imp 8827 8837
* 1596 114
+ 8839 249
s 8840
+ 8841 1
= 8842 17
imp 8843 76
all 8844
imp 8845 76
= 8842 5
imp 8847 76
all 8848
imp 8849 76
imp 95 8850
imp 8846 8851
all 8852
s 658
spec 112 8854 2381
spec 8853 661 8855
spec 8838 658 8856
+ 8602 321
+ 8858 1
= 8859 8626
imp 8860 76
all 8861
imp 8862 76
= 8804 8858
imp 8864 76
all 8865
imp 8866 76
+ 7104 396
= 8821 8868
imp 8869 76
all 8870
imp 8871 76
+ 8868 1
= 8873 5
imp 8874 76
all 8875
imp 8876 76
imp 8877 8836
imp 8872 8878
+ 211 210
spec 8853 8880 8855
spec 8879 661 8881
+ 8602 210
+ 8883 1
= 8884 8858
imp 8885 76
all 8886
imp 8887 76
= 8804 8883
imp 8889 76
all 8890
imp 8891 76
+ 7104 321
= 8821 8893
imp 8894 76
all 8895
imp 8896 76
+ 8893 1
= 8898 5
imp 8899 76
all 8900
imp 8901 76
imp 8902 8836
imp 8897 8903
+ 211 208
spec 8853 8905 8855
spec 8904 8880 8906
= 8854 8905
= 8803 1
imp 8909 8836
spec 97 8854 2381
spec 8910 8905 8911
= 1 8883
addS 211 99
law 8914
refl 8905
law 8916
subst 8913 8905 8854 8915 8917
mp 8908 8912 8918
mp 8892 8907 8919
+ 8602 1
= 8921 8602
imp 8922 76
all 8923
imp 8924 76
+ 7104 1
= 8926 7104
imp 8927 76
all 8928
imp 8929 76
= 322 5
imp 8931 76
all 8932
imp 8933 76
+ 7104 5
= 8898 8935
imp 8936 76
all 8937
imp 8938 76
imp 8934 8939
imp 8930 8940
+ 8839 1
= 8942 8839
imp 8943 76
all 8944
imp 8945 76
+ 8839 17
+ 8947 1
+ 8839 5
= 8948 8949
imp 8950 76
all 8951
imp 8952 76
imp 95 8953
imp 8946 8954
all 8955
* 752 226
+ 8957 1
= 8958 99
imp 8959 76
all 8960
imp 8961 76
+ 8957 17
+ 8963 1
= 8964 122
imp 8965 76
all 8966
imp 8967 76
imp 95 8968
imp 8962 8969
all 8970
all 8971
spec 131 211 2381
spec 8972 211 8973
spec 8956 208 8974
spec 8941 210 8975
spec 79 211 2381
mp 8925 8976 8977
mp 657 8978 2381
mp 8888 8920 8979
mp 8867 8882 8980
+ 2147 1
= 8982 8626
imp 8983 76
all 8984
imp 8985 76
= 8859 2147
imp 8987 76
all 8988
imp 8989 76
= 8873 8822
imp 8991 76
all 8992
imp 8993 76
+ 8822 1
= 8995 5
imp 8996 76
all 8997
imp 8998 76
imp 8999 8877
imp 8994 9000
+ 8839 1596
+ 9002 1
= 9003 17
imp 9004 76
all 9005
imp 9006 76
= 9003 5
imp 9008 76
all 9009
imp 9010 76
imp 95 9011
imp 9007 9012
all 9013
spec 112 8880 2381
spec 9014 660 9015
spec 9001 661 9016
* 321 146
+ 9018 1
= 9019 2147
imp 9020 76
all 9021
imp 9022 76
= 8859 9018
imp 9024 76
all 9025
imp 9026 76
* 396 208
= 8873 9028
imp 9029 76
all 9030
imp 9031 76
+ 9028 1
= 9033 5
imp 9034 76
all 9035
imp 9036 76
imp 9037 8877
imp 9032 9038
* 210 6
spec 9014 9040 9015
spec 9039 660 9041
= 8880 9040
= 8858 1
imp 9044 8877
spec 97 8880 2381
spec 9045 9040 9046
= 1 9018
mulS 210 5
law 9049
refl 9040
law 9051
subst 9048 9040 8880 9050 9052
mp 9043 9047 9053
mp 9027 9042 9054
= 322 321
imp 9056 76
all 9057
imp 9058 76
= 1249 396
imp 9060 76
all 9061
imp 9062 76
= 9033 397
imp 9064 76
all 9065
imp 9066 76
imp 7504 9067
imp 9063 9068
= 1597 1596
imp 9070 76
all 9071
imp 9072 76
* 1596 17
+ 9074 1
= 9075 2397
imp 9076 76
all 9077
imp 9078 76
imp 95 9079
imp 9073 9080
all 9081
= 753 99
imp 9083 76
all 9084
imp 9085 76
* 752 17
+ 9087 1
= 9088 135
imp 9089 76
all 9090
imp 9091 76
imp 95 9092
imp 9086 9093
all 9094
all 9095
spec 144 210 2381
spec 9096 210 9097
spec 9082 6 9098
spec 9069 1 9099
spec 79 210 2381
mp 9059 9100 9101
mp 182 9102 2381
mp 9023 9055 9103
mp 8990 9017 9104
= 661 661
spec 8984 17 2381
mp 9106 9107 8742
intro 9108
mp 8986 9105 9109
mp 8863 8981 9110
mp 8818 8857 9111
= 661 658
= 8626 1
imp 9114 8832
spec 97 661 2381
spec 9115 658 9116
= 1 8603
refl 658
law 9119
subst 9118 658 226 2381 9120
subst 9114 226 658 9121 2381
mp 9113 9117 9122
mp 8814 9112 9123
mp 8808 8809 9124
intro 9125
imp 174 76
spec 652 1 2381
spec 651 5 9128
mp 9127 9129 2381
mp 182 9126 9130
intro 9131
dne 9132
intro 9133
intro 9134
intro 9135
gen 9136
gen 9137
gen 9138
gen 9139
gen 9140
gen 9141
mp 671 8802 9142
intro 9143
imp 2365 76
spec 185 1 2381
spec 184 5 9146
imp 108 76
imp 9148 8613
spec 176 5 2381
spec 9149 1 9150
mp 170 9151 2381
mp 174 9147 9152
imp 459 108
spec 97 5 2381
spec 9154 1 9155
subst 2365 1 5 2381 2386
mp 91 9156 9157
mp 95 2381 9158
intro 9159
mp 9145 9153 9160
intro 9161
gen 9162
gen 9163
mp 653 9144 9164
intro 9165
mp 646 9166 6923
intro 9167
= 147 17
imp 9169 76
all 9170
imp 9171 76
spec 159 5 2381
= 360 17
imp 9174 76
all 9175
imp 9176 76
= 360 5
imp 9178 76
all 9179
imp 9180 76
imp 95 9181
imp 9177 9182
all 9183
spec 112 6 2381
spec 9184 1 9185
spec 7506 5 9186
imp 459 76
imp 9188 7504
imp 108 9189
spec 185 5 2381
spec 9190 1 9191
mp 95 9192 2381
mp 178 9193 2381
mp 182 9187 9194
mp 174 9195 2381
mp 9172 9173 9196
intro 9197
dne 9198
intro 9199
intro 9200
gen 9201
gen 9202
mp 190 9168 9203
intro 9204
spec 168 1 2381
mp 162 9206 2381
= 360 99
imp 9208 76
all 9209
imp 9210 76
spec 9209 1 2381
+ 210 5
= 9213 1
= 1 120
refl 122
law 9216
subst 9215 122 17 2381 9217
subst 5311 17 122 9218 6808
= 9213 115
subst 8609 5 163 2381 8734
+ 191 4178
+ 99 163
+ 114 6
= 1 9224
= 9224 1
+ 191 5
+ 114 9227
= 9228 1
+ 191 4118
= 9230 192
= 115 8590
spec 15 99 2381
spec 9232 1 9233
refl 4094
law 9235
subst 9231 100 4178 9234 9236
+ 114 192
+ 191 115
= 9238 9239
+ 226 8
+ 5 1498
= 9241 9242
all 9243
spec 34 99 2381
spec 9244 191 9245
spec 9240 1 9246
subst 9229 4094 9222 9237 9247
= 9224 115
= 6 1
+ 1 191
spec 15 1 2381
spec 14 191 9252
+ 5 191
= 1 9254
= 9254 1
+ 1 0
s 9257
+ 5 0
s 9259
= 9260 163
add0 1
law 9262
refl 9258
law 9264
subst 9261 9257 1 9263 9265
addS 1 0
law 9267
subst 9256 9258 163 9266 9268
refl 9251
law 9270
subst 9255 9251 163 9269 9271
subst 9250 9251 192 9253 9272
refl 9223
law 9274
subst 9249 163 192 9273 9275
subst 9226 4093 9222 9248 9276
subst 9225 9223 9222 9277 9275
+ 4155 1
+ 191 114
+ 9280 5
= 9281 1
+ 9280 1
= 9283 9239
+ 9227 1
+ 191 8
= 9285 9286
all 9287
spec 23 191 2381
spec 9288 99 9289
spec 9284 1 9290
subst 9282 4094 9222 9237 9291
= 9213 13
= 210 1
spec 9232 191 9233
+ 114 191
= 1 9296
= 9296 1
s 2794
= 9299 163
add0 99
law 9301
refl 4188
law 9303
subst 9300 4187 99 9302 9304
addS 99 0
law 9306
subst 9298 4188 208 9305 9307
refl 4182
law 9309
subst 9297 4182 208 9308 9310
subst 9294 4182 4155 9295 9311
refl 209
law 9313
subst 9293 208 4155 9312 9314
subst 9214 9279 9222 9292 9315
subst 9214 9222 9223 9278 9316
subst 9220 163 5 9221 9317
subst 9214 122 17 9219 9318
mp 7497 9212 9319
intro 9320
mp 9211 2381 9321
intro 9322
gen 9323
mp 166 9207 9324
intro 9325
dne 9326
mp 7500 2381 9327
intro 9328
= 99 100
subst 2365 1 0 2381 2386
= 1 4187
refl 4185
law 9333
subst 9332 4185 17 4191 9334
subst 9330 0 1 9331 9335
subst 8269 25 5 2381 9336
mp 37 2381 9337
intro 9338
dne 9339
mp 7500 2381 9340
intro 9341
mp 162 9329 9342
intro 9343
dne 9344
mp 7500 2381 9345
intro 9346
gen 9347
mp 94 2381 9348
intro 9349
dne 9350
intro 9351
intro 9352
gen 9353
gen 9354
mp 186 9205 9355
intro 9356
imp 182 76
= 8 146
imp 9359 76
all 9360
imp 9361 76
imp 9358 9362
all 9363
imp 176 9364
all 9365
imp 84 76
= 8 0
imp 9368 76
all 9369
imp 9370 76
imp 9367 9371
all 9372
ind 176
spec 84 1 2381
mp 84 2381 9375
intro 9376
dne 9377
intro 9378
gen 9379
mp 9373 9374 9380
= 25 208
imp 9382 76
all 9383
imp 9384 76
= 8 210
imp 9386 76
all 9387
imp 9388 76
spec 153 1 2381
spec 152 17 9390
= 115 5
imp 9392 76
all 9393
imp 9394 76
imp 9395 76
= 8 114
imp 9397 76
all 9398
imp 9399 76
imp 9396 9400
spec 9401 1 2381
= 360 6
imp 9403 76
all 9404
imp 9405 76
imp 9395 9406
spec 153 17 2381
spec 9407 1 9408
mp 108 9409 2381
subst 9181 163 5 9221 9410
mp 7500 2381 9411
intro 9412
mp 9148 9402 9413
mp 8613 9391 9414
subst 9389 163 5 9221 9415
mp 9385 2381 9416
intro 9417
gen 9418
mp 166 9207 9419
intro 9420
dne 9421
mp 9362 2381 9422
intro 9423
= 8 208
imp 9425 76
all 9426
imp 9427 76
spec 84 6 2381
subst 9428 0 1 9331 9429
mp 9362 2381 9430
intro 9431
mp 162 9424 9432
intro 9433
dne 9434
intro 9435
gen 9436
intro 9437
gen 9438
mp 9366 9381 9439
mp 177 9357 9440
intro 9441
= 163 0
imp 9443 76
= 6 163
imp 9445 76
all 9446
imp 9447 76
imp 9444 9448
imp 168 9449
all 9450
= 0 0
imp 9452 76
= 0 163
imp 9454 76
all 9455
imp 9456 76
imp 9453 9457
ind 168
refl 0
law 9460
mp 9452 2381 9461
intro 9462
dne 9463
intro 9464
mp 9458 9459 9465
= 163 163
spec 9446 1 2381
refl 163
law 9469
mp 9467 9468 9470
intro 9471
intro 9472
intro 9473
gen 9474
mp 9451 9466 9475
mp 169 9442 9476
intro 9477
nz 1
law 9479
+ 5 163
= 9481 9259
+ 1 6
= 9483 9257
= 6 0
imp 9484 9485
+ 1 146
= 9487 13
= 146 5
imp 9488 9489
all 9490
spec 46 163 2381
spec 9491 0 9492
spec 9486 5 9493
+ 17 6
= 9495 1
+ 146 5
= 9497 1
= 1 4185
add0 5
law 9500
refl 9259
law 9502
subst 9499 9259 5 9501 9503
subst 9498 5 9259 9504 2381
+ 191 13
= 1 9497
+ 4153 5
= 9508 1
+ 191 18
= 9510 192
refl 9286
law 9512
subst 9511 8 13 4873 9513
+ 4153 1
+ 191 25
= 9515 9516
spec 9288 5 9289
spec 9517 1 9518
subst 9509 9286 9506 9514 9519
= 9497 13
= 146 1
spec 4871 191 4872
= 1 4177
= 4177 1
= 4186 163
refl 9260
law 9527
subst 9526 9259 5 9501 9528
addS 5 0
law 9530
subst 9525 9260 6 9529 9531
refl 9254
law 9533
subst 9524 9254 6 9532 9534
subst 9522 9254 9227 9523 9535
refl 7
law 9537
subst 9521 6 9227 9536 9538
subst 9498 9285 9506 9520 9539
subst 9507 7 9506 9540 9538
+ 5 192
+ 17 9227
= 9543 1
+ 17 192
= 9545 9516
+ 99 8
+ 5 100
= 9547 9548
all 9549
spec 34 5 2381
spec 9550 191 9551
spec 9546 1 9552
subst 9544 9286 9506 9514 9553
= 9495 25
refl 9481
law 9556
subst 9555 163 192 9273 9557
subst 9496 9542 9506 9554 9558
subst 9496 9506 7 9541 9559
subst 9496 7 9259 9505 9560
mp 9482 9494 9561
mp 9443 9480 9562
mp 76 2381 9563
intro 9564
gen 9565
mp 157 2381 9566
intro 9567
dne 9568
intro 9569
gen 9570
mp 160 9478 9571
intro 9572
= 209 146
imp 9574 76
all 9575
imp 9576 76
spec 9575 1 2381
+ 208 5
= 9579 163
= 1 122
refl 25
law 9582
subst 9581 25 5 2381 9583
subst 8609 5 25 9584 8734
= 9579 1
+ 191 42
s 25
s 122
= 1 9589
= 9589 1
+ 42 191
+ 5 99
+ 9593 191
= 9594 1
+ 1 4153
= 9542 9286
spec 34 1 2381
spec 33 191 9598
spec 9597 17 9599
+ 1 4177
+ 5 4182
= 9602 8
refl 9601
law 9604
subst 9603 4177 4153 4181 9605
+ 9593 1
= 9607 9548
spec 23 1 2381
spec 22 17 9609
spec 9608 191 9610
subst 9595 9601 9596 9606 9611
subst 9595 9596 9587 9600 9612
s 42
= 1 9594
+ 42 0
s 9616
+ 9593 0
s 9618
= 9619 163
add0 42
law 9621
refl 9617
law 9623
subst 9620 9616 42 9622 9624
addS 42 0
law 9626
subst 9595 9617 9614 9625 9627
refl 9592
law 9629
subst 9615 9592 9614 9628 9630
= 9589 163
spec 4179 1 4180
refl 9588
law 9634
subst 9632 25 42 9633 9635
subst 9591 9614 9592 9631 9636
subst 9591 9592 9587 9613 9637
subst 9590 9588 9587 9638 9635
+ 4155 5
= 9640 1
+ 191 122
= 9642 192
refl 9516
law 9644
subst 9643 25 42 9633 9645
= 9279 4094
spec 9288 17 9289
spec 9647 1 9648
subst 9641 9516 9587 9646 9649
= 9579 13
refl 147
law 9652
subst 9651 146 4153 4201 9653
subst 9586 9515 9587 9650 9654
subst 9586 9587 9588 9639 9655
subst 9580 25 5 9585 9656
mp 148 9578 9657
intro 9658
mp 9577 2381 9659
intro 9660
gen 9661
mp 94 2381 9662
intro 9663
dne 9664
intro 9665
gen 9666
gen 9667
mp 154 9573 9668
intro 9669
* 226 99
+ 9671 1
= 9672 133
imp 9673 76
all 9674
imp 9675 76
* 249 114
+ 9677 1
= 9678 9671
imp 9679 76
all 9680
imp 9681 76
* 5 99
* 114 1
+ 9683 9684
+ 9671 9685
= 9686 133
spec 9680 9685 2381
* 17 114
+ 9689 57
+ 9677 9690
* 1 99
= 9691 9692
+ 226 5
+ 249 17
= 1 9695
refl 9694
law 9697
subst 9696 9694 114 2381 9698
subst 4815 114 9694 9699 4817
* 9695 5
+ 9689 9701
+ 9677 9702
* 9695 1
= 9703 9704
= 1 4118
refl 100
law 9707
subst 9706 100 17 2381 9708
subst 5311 17 100 9709 6808
= 9703 1
* 1 226
* 99 226
+ 9683 9713
+ 9712 9714
+ 57 9715
* 9694 100
* 9695 4118
= 1 9718
= 9718 1
+ 5 226
* 9721 4178
+ 17 249
+ 5 114
* 9723 9724
= 9725 1
+ 57 9683
+ 9712 9713
+ 9727 9728
* 5 17
+ 9730 9689
* 5 249
* 114 249
+ 9732 9733
+ 9731 9734
= 9735 1
+ 9683 9728
+ 57 9737
+ 9689 9734
+ 9730 9739
+ 9730 1
= 9740 9741
+ 9732 1
+ 9689 9743
+ 9689 1
+ 9732 9745
= 9744 9746
+ 9713 8
+ 9713 1
+ 5 9749
= 9748 9750
all 9751
spec 34 9683 2381
spec 9752 9712 9753
spec 9747 9713 9754
refl 9738
law 9756
subst 9742 9737 9715 9755 9757
+ 9731 1
+ 9730 9745
= 9759 9760
* 17 99
+ 9762 5
+ 9763 1
+ 9762 8
= 9764 9765
all 9766
spec 23 57 2381
spec 9767 9683 9768
spec 9761 9728 9769
subst 9736 9738 9716 9758 9770
* 5 4178
* 226 4178
+ 9772 9773
* 17 9724
* 249 9724
+ 9775 9776
= 9777 1
+ 9727 9773
+ 9731 9776
= 9780 9759
= 9776 1
* 226 1
+ 9783 9671
* 249 5
+ 9785 9677
= 9786 1
+ 9712 9671
+ 9732 9677
= 9789 9743
* 249 1
* 1 249
= 9791 9792
spec 59 226 2381
spec 9793 99 9794
refl 9788
law 9796
subst 9790 9671 9713 9795 9797
+ 1 9677
= 9786 9799
spec 9793 1 9794
refl 9784
law 9802
subst 9800 9783 9712 9801 9803
subst 9787 9788 9728 9798 9804
* 249 8
+ 9785 9791
= 9806 9807
= 4810 4805
all 9809
spec 67 226 2381
spec 9810 1 9811
spec 9808 99 9812
subst 9782 9784 9728 9805 9813
refl 9779
law 9815
subst 9781 9773 9728 9814 9816
+ 1 9776
= 9777 9818
= 9775 1
+ 52 9683
+ 62 9689
+ 1 9689
= 9822 9823
* 1 17
= 63 9825
spec 59 5 2381
spec 9826 1 9827
refl 9821
law 9829
subst 9824 52 57 9828 9830
* 99 8
+ 135 2180
= 9832 9833
all 9834
spec 67 5 2381
spec 9835 1 9836
spec 65 99 9837
subst 9820 9821 9727 9831 9838
refl 9774
law 9840
subst 9819 9772 9727 9839 9841
subst 9778 9779 9729 9817 9842
* 9723 1
+ 63 9791
= 9844 9845
* 122 1
+ 2180 52
= 9847 9848
all 9849
spec 73 5 2381
spec 9850 226 9851
spec 9846 4178 9852
subst 9726 9774 9729 9843 9853
subst 9726 9729 9716 9771 9854
* 9721 100
* 9723 4118
= 9857 9844
refl 9856
law 9859
subst 9858 100 4178 9234 9860
* 1 4118
= 9718 9862
spec 4109 5 4110
refl 9717
law 9865
subst 9863 9694 9721 9864 9866
subst 9720 9856 9722 9861 9867
subst 9720 9722 9716 9855 9868
subst 9719 9717 9716 9869 9866
+ 9712 9683
+ 57 9871
+ 9713 9872
+ 9732 9689
+ 9730 9874
+ 9733 9875
= 9876 1
+ 9713 9871
+ 57 9878
+ 9733 9874
+ 9730 9880
= 9881 9741
= 9880 1
+ 9713 9683
+ 9712 9884
+ 9733 9689
+ 9732 9886
= 9887 9743
+ 9733 1
+ 1 9733
= 9889 9890
spec 15 9713 2381
spec 9891 9683 9892
refl 9885
law 9894
subst 9888 9884 9714 9893 9895
+ 9733 9743
+ 9732 9889
= 9897 9898
* 226 763
+ 9900 8
+ 9900 1
+ 5 9902
= 9901 9903
all 9904
spec 34 9713 2381
spec 9905 9712 9906
spec 9899 9683 9907
subst 9883 9885 9715 9896 9908
refl 9879
law 9910
subst 9882 9878 9715 9909 9911
+ 9733 9741
+ 9730 9889
= 9913 9914
spec 9905 57 9906
spec 9915 9871 9916
subst 9877 9879 9716 9912 9917
* 9694 1
+ 9683 9919
+ 9713 9920
+ 9733 9702
= 9922 9889
= 9702 1
+ 57 9712
+ 9683 9925
+ 9730 9732
+ 9689 9927
= 9928 1
+ 9683 9712
+ 57 9930
+ 9689 9732
+ 9730 9932
= 9933 9741
= 9745 9823
spec 15 9683 2381
spec 9935 9712 9936
refl 9931
law 9938
subst 9934 9930 9871 9937 9939
+ 9689 9741
= 9941 9760
spec 9752 57 9753
spec 9942 9712 9943
subst 9929 9931 9872 9940 9944
= 9702 9745
= 9701 1
* 9721 1
* 9723 5
= 9949 1
+ 52 9783
+ 62 9785
= 9952 1
+ 57 9783
+ 9730 9785
= 9955 9741
refl 9954
law 9957
subst 9956 9783 9712 9801 9958
+ 1 9785
= 9952 9960
refl 9951
law 9962
subst 9961 52 57 9828 9963
subst 9953 9954 9925 9959 9964
spec 9846 1 9852
subst 9950 9951 9925 9965 9966
= 9701 57
refl 9919
law 9969
subst 9968 9694 9721 9864 9970
subst 9947 9948 9925 9967 9971
refl 9920
law 9973
subst 9946 9919 9925 9972 9974
subst 9924 9926 9872 9945 9975
refl 9921
law 9977
subst 9923 9920 9872 9976 9978
+ 1 9702
= 9703 9980
+ 9671 9920
refl 9982
law 9983
subst 9981 9671 9713 9795 9984
subst 9711 9921 9873 9979 9985
subst 9711 9873 9716 9918 9986
subst 9711 9716 9717 9870 9987
subst 9705 100 17 9710 9988
subst 9693 9694 114 9700 9989
mp 9687 9688 9990
intro 9991
mp 9682 2381 9992
intro 9993
gen 9994
mp 103 2381 9995
intro 9996
dne 9997
mp 9676 2381 9998
intro 9999
gen 10000
mp 118 2381 10001
intro 10002
dne 10003
intro 10004
intro 10005
gen 10006
gen 10007
gen 10008
gen 10009
mp 145 9670 10010
intro 10011
+ 1588 1
= 10013 120
imp 10014 76
all 10015
imp 10016 76
+ 249 114
+ 10018 1
= 10019 1588
imp 10020 76
all 10021
imp 10022 76
+ 1588 8
= 10024 120
spec 10021 8 2381
+ 10018 18
= 10027 4178
+ 9695 1
= 10027 10029
= 10027 1
+ 99 226
+ 5 10032
+ 1 10033
+ 9694 100
+ 9695 4118
= 1 10036
= 10036 1
+ 9721 4178
+ 9723 9724
= 10040 1
+ 1 10032
+ 5 10042
spec 9550 1 9551
spec 32 10032 10044
+ 226 4178
+ 5 10046
+ 249 9724
+ 17 10048
= 10049 25
= 10048 1
+ 1 1588
+ 5 10018
= 10053 8
spec 4109 99 4110
refl 10052
law 10056
subst 10054 1588 10032 10055 10057
+ 249 8
+ 5 255
= 10059 10060
spec 4170 1 4171
spec 10061 99 10062
subst 10051 10052 10042 10058 10063
refl 10047
law 10065
subst 10050 10046 10042 10064 10066
+ 9723 1
+ 17 255
= 10068 10069
+ 122 1
= 10071 9547
all 10072
spec 23 5 2381
spec 10073 226 10074
spec 10070 4178 10075
subst 10041 10047 10043 10067 10076
subst 10041 10043 10034 10045 10077
+ 9721 100
+ 9723 4118
= 10080 10068
refl 10079
law 10082
subst 10081 100 4178 9234 10083
+ 1 4118
= 10036 10085
refl 10035
law 10087
subst 10086 9694 9721 9864 10088
subst 10038 10079 10039 10084 10089
subst 10038 10039 10034 10078 10090
subst 10037 10035 10034 10091 10088
+ 10032 13
+ 114 249
+ 10094 4832
= 10095 1
+ 1 9721
+ 99 10097
+ 5 9723
+ 114 10099
= 10100 1
+ 99 9721
+ 1 10102
+ 114 9723
+ 5 10104
= 10105 8
+ 114 25
+ 17 115
= 10107 10108
spec 9244 5 9245
spec 10109 226 10110
refl 10103
law 10112
subst 10106 10102 10033 10111 10113
spec 9244 1 9245
spec 4098 9721 10115
subst 10101 10103 10034 10114 10116
+ 226 13
+ 99 10118
+ 249 4832
+ 114 10120
= 10121 115
= 10120 1
+ 1 9694
+ 5 9695
= 10125 8
refl 10124
law 10127
subst 10126 9694 9721 9864 10128
spec 10061 5 10062
subst 10123 10124 10097 10129 10130
refl 10119
law 10132
subst 10122 10118 10097 10131 10133
+ 10094 1
+ 114 255
= 10135 10136
+ 9694 1
= 10138 9241
all 10139
spec 23 99 2381
spec 10140 226 10141
spec 10137 13 10142
subst 10096 10119 10098 10134 10143
subst 10096 10098 10034 10117 10144
+ 10032 8
+ 10094 18
= 10147 10135
refl 10146
law 10149
subst 10148 8 13 4873 10150
+ 1 18
= 10027 10152
refl 10024
law 10154
subst 10153 1588 10032 10055 10155
subst 10031 10146 10093 10151 10156
subst 10031 10093 10034 10145 10157
subst 10031 10034 10035 10092 10158
subst 10030 100 17 9710 10159
subst 10028 9694 114 9700 10160
mp 10025 10026 10161
intro 10162
mp 10023 2381 10163
intro 10164
gen 10165
mp 103 2381 10166
intro 10167
dne 10168
mp 10017 2381 10169
intro 10170
gen 10171
mp 118 2381 10172
intro 10173
dne 10174
intro 10175
intro 10176
gen 10177
gen 10178
gen 10179
gen 10180
mp 132 10012 10181
intro 10182
= 115 17
imp 10184 76
all 10185
imp 10186 76
= 1498 99
imp 10188 76
all 10189
imp 10190 76
= 4096 17
spec 10189 8 2381
+ 226 18
= 10194 1
= 10194 13
= 1 3861
refl 4118
law 10198
subst 10197 4118 99 2381 10199
subst 4902 99 4118 10200 5307
+ 1 9724
+ 3861 5
= 1 10203
= 10203 1
+ 9724 1
+ 4081 5
= 10207 1
+ 5 8590
spec 32 114 10044
+ 17 9694
= 10211 25
= 1498 8594
spec 15 114 2381
spec 10213 1 10214
refl 4097
law 10216
subst 10212 115 8590 10215 10217
+ 4081 1
+ 17 1498
= 10219 10220
spec 10073 114 10074
spec 10221 1 10222
subst 10208 4097 10209 10218 10223
subst 10208 10209 10202 10210 10224
= 10203 13
spec 10213 5 10214
refl 4119
law 10228
subst 10226 4118 9724 10227 10229
subst 10205 10206 10202 10225 10230
subst 10204 4119 10202 10231 10229
+ 114 13
+ 226 4832
= 10234 1
+ 5 3861
= 10236 8
refl 10085
law 10238
subst 10237 4118 9724 10227 10239
all 10061
spec 34 114 2381
spec 10241 1 10242
spec 9243 5 10243
subst 10235 10085 10202 10240 10244
= 10194 1498
refl 4096
law 10247
subst 10246 8 13 4873 10248
subst 10195 10233 10202 10245 10249
subst 10195 10202 4119 10232 10250
subst 10196 4118 99 10201 10251
subst 10195 100 17 9710 10252
mp 10192 10193 10253
intro 10254
mp 10191 2381 10255
intro 10256
gen 10257
mp 103 2381 10258
intro 10259
dne 10260
mp 10187 2381 10261
intro 10262
gen 10263
mp 103 2381 10264
intro 10265
dne 10266
intro 10267
intro 10268
gen 10269
gen 10270
gen 10271
mp 113 10183 10272
intro 10273
= 9259 1
spec 93 0 2381
= 4185 1
subst 10277 5 1 2381 9501
mp 10275 10276 10278
intro 10279
intro 10280
gen 10281
gen 10282
mp 98 10274 10283
intro 10284
= 9251 163
spec 87 191 2381
= 1 6
subst 10288 163 192 9273 9470
subst 9256 192 163 10289 9253
mp 10286 10287 10290
intro 10291
gen 10292
mp 90 10285 10293
intro 10294
spec 82 1 2381
spec 3 1 2381
mp 3 10296 10297
intro 10298
gen 10299
mp 85 10295 10300
intro 10301
= 9257 1
spec 77 0 2381
mp 10303 10304 9263
intro 10305
gen 10306
mp 80 10302 10307
intro 10308
* 4800 5
= 10310 1
* 1 18
* 5 4800
= 10313 1
+ 9825 57
+ 9683 9730
= 10316 1
+ 63 57
+ 135 9730
+ 135 1
= 10319 10320
spec 59 1 2381
spec 58 5 10322
refl 10318
law 10324
subst 10321 57 52 10323 10325
+ 1 9730
= 10316 10327
spec 58 17 10322
refl 10315
law 10330
subst 10328 9825 63 10329 10331
subst 10317 10318 70 10326 10332
* 5 100
+ 9683 52
= 10334 10335
spec 67 1 2381
spec 66 17 10337
spec 10336 5 10338
subst 10314 10315 70 10333 10339
* 4800 1
* 1 4800
= 10341 10342
spec 59 18 2381
spec 10343 1 10344
subst 10311 10312 70 10340 10345
gen 10346
gen 10347
gen 10348
mp 74 10309 10349
intro 10350
* 17 9481
* 17 163
+ 62 10353
= 10352 10354
imp 65 10355
all 10356
* 5 9257
* 5 0
+ 52 10359
= 10358 10360
ind 65
* 17 9259
= 10363 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 10367 10368
= 1 2390
mul0 5
law 10371
refl 10359
law 10373
subst 10370 10359 0 10372 10374
refl 10366
law 10376
subst 10369 0 10359 10375 10377
= 1 10367
add0 52
law 10380
subst 10379 10366 52 10381 10377
subst 10365 10366 10360 10378 10382
= 10363 63
refl 10358
law 10385
subst 10384 9257 1 9263 10386
subst 10364 52 10360 10383 10387
mp 10361 10362 10388
* 99 9495
= 10390 1
* 17 9
* 99 596
= 10393 1
+ 61 17
* 99 18
+ 10396 99
= 10397 1
+ 64 17
* 99 17
+ 10400 135
+ 10401 99
= 10402 1
+ 63 17
+ 62 10404
+ 135 99
+ 10400 10406
+ 10400 1
= 10407 10408
* 99 6
= 1 10410
mulS 17 1
law 10412
refl 10353
law 10414
subst 10411 10353 10404 10413 10415
refl 10405
law 10417
subst 10409 10404 10353 10416 10418
+ 10401 1
+ 10400 10320
= 10420 10421
* 114 99
+ 10423 5
+ 10424 1
+ 10423 8
= 10425 10426
all 10427
spec 23 62 2381
spec 10428 63 10429
spec 10422 17 10430
subst 10403 10405 10354 10419 10431
= 10397 4178
refl 10395
law 10434
subst 10433 61 64 2381 10435
subst 10398 10399 10354 10432 10436
mulS 17 8
law 10438
subst 10394 10395 10354 10437 10439
= 10390 2180
addS 5 1
law 10442
refl 10352
law 10444
subst 10441 9481 9 10443 10445
subst 10391 10392 10354 10440 10446
intro 10447
gen 10448
mp 10357 10389 10449
gen 10450
gen 10451
mp 68 10351 10452
intro 10453
* 5 163
* 163 5
= 10455 10456
imp 58 10457
all 10458
* 1 0
= 10460 48
ind 58
= 10359 1
* 0 5
= 1 10464
spec 49 1 2381
refl 48
law 10467
subst 10465 48 0 10466 10468
mul0 1
law 10470
subst 10463 0 48 10469 10471
mp 10461 10462 10472
* 17 6
= 10474 1
+ 52 5
+ 62 17
= 10477 1
+ 57 5
* 6 17
= 1 10480
spec 55 1 2381
spec 54 5 10482
refl 10456
law 10484
subst 10481 10456 10479 10483 10485
= 10477 42
refl 10476
law 10488
subst 10487 52 57 2381 10489
subst 10478 10479 10456 10486 10490
mulS 5 1
law 10492
subst 10475 10476 10456 10491 10493
intro 10494
gen 10495
mp 10459 10473 10496
gen 10497
mp 60 10454 10498
intro 10499
* 6 163
+ 10455 163
= 10501 10502
imp 54 10503
all 10504
* 163 0
+ 10460 0
= 10506 10507
ind 54
* 6 0
= 10510 1
= 0 1
+ 10359 0
= 1 10513
add0 10460
law 10515
refl 10507
law 10517
subst 10514 10507 10460 10516 10518
= 1 10359
refl 10460
law 10521
subst 10520 10460 0 10471 10522
subst 10512 10460 10507 10519 10523
mul0 163
law 10525
subst 10511 0 10507 10524 10526
mp 10508 10509 10527
* 146 6
= 10529 1
+ 51 6
+ 298 146
= 10532 1
+ 53 6
+ 62 5
+ 10535 146
= 10536 1
+ 53 5
s 10538
+ 10535 17
s 10540
= 10541 1
+ 10476 1
s 10543
+ 10477 5
s 10545
= 10546 1
+ 10476 163
+ 10477 6
= 10549 9483
= 1 10474
refl 10455
law 10552
subst 10551 10455 10476 10493 10553
refl 10548
law 10555
subst 10550 10476 10455 10554 10556
= 1 10549
addS 10476 1
law 10559
subst 10558 10548 10544 10560 10556
subst 10547 10548 10502 10557 10561
= 10541 163
+ 10535 1
+ 10368 5
= 10564 10565
+ 10400 5
+ 10567 1
+ 10408 5
= 10568 10569
all 10570
spec 29 52 2381
spec 10571 1 10572
spec 10566 5 10573
refl 10539
law 10575
subst 10563 10538 10543 10574 10576
subst 10542 10544 10502 10562 10577
addS 53 5
law 10579
subst 10537 10539 10502 10578 10580
= 10532 9487
refl 10531
law 10583
subst 10582 51 53 2381 10584
subst 10533 10534 10502 10581 10585
mulS 6 1
law 10587
subst 10530 10531 10502 10586 10588
intro 10589
gen 10590
mp 10505 10528 10591
gen 10592
mp 56 10500 10593
intro 10594
* 0 163
= 10596 0
imp 49 10597
all 10598
* 0 0
= 10600 0
ind 49
mul0 0
law 10603
mp 10601 10602 10604
* 0 6
= 10606 1
+ 48 0
+ 10464 0
= 10609 1
add0 48
law 10611
subst 10610 48 0 2381 10612
mulS 0 1
law 10614
subst 10607 10608 0 10613 10615
intro 10616
gen 10617
mp 10599 10605 10618
mp 50 10595 10619
intro 10620
= 100 25
imp 10622 8587
= 115 8
= 114 5
imp 10624 10625
all 10626
spec 40 17 2381
spec 10627 5 10628
spec 10623 1 10629
= 122 1
= 9593 1
spec 14 5 9252
subst 10632 13 8 10633 2381
subst 10631 42 8 10634 9633
mp 36 10630 10635
intro 10636
gen 10637
gen 10638
gen 10639
mp 47 10621 10640
intro 10641
+ 17 163
= 10643 9481
imp 10644 37
imp 38 10645
all 10646
= 9259 9257
imp 10648 91
ind 38
subst 10277 9257 1 9263 2381
subst 459 9259 1 10651 9504
intro 10652
mp 10649 10650 10653
= 9588 9
inj 25 8
law 10656
+ 99 6
= 10658 1
subst 10659 9481 9 10443 2381
= 1 10658
addS 17 1
law 10662
refl 10643
law 10664
subst 10661 10643 9588 10663 10665
subst 9591 10643 9 10660 10666
mp 10655 10657 10667
mp 36 2381 10668
intro 10669
intro 10670
gen 10671
mp 10647 10654 10672
gen 10673
gen 10674
mp 41 10642 10675
intro 10676
+ 99 18
= 10678 1
+ 4800 5
= 10680 1
+ 4832 1
+ 17 99
+ 10683 1
+ 17 100
= 10684 10685
spec 10073 17 10074
spec 10686 1 10687
= 10680 13
spec 4179 5 4180
refl 19
law 10691
subst 10689 18 4832 10690 10692
subst 10681 10682 31 10688 10693
= 1 10680
+ 4800 1
+ 99 25
= 10696 10697
spec 4121 5 4122
spec 10698 1 10699
subst 10695 19 20 10700 10692
subst 10679 19 31 10694 10701
gen 10702
gen 10703
gen 10704
mp 35 10677 10705
intro 10706
+ 17 13
+ 122 17
= 1 10709
spec 4121 1 4122
spec 10072 5 10711
refl 26
law 10713
subst 10710 26 10708 10712 10714
= 10678 100
refl 20
law 10717
subst 10716 8 13 4873 10718
subst 10679 10708 26 10715 10719
subst 10681 20 26 10720 10700
gen 10721
gen 10722
gen 10723
mp 30 10707 10724
intro 10725
+ 18 163
+ 17 9481
= 10727 10728
imp 21 10729
all 10730
+ 8 0
+ 5 9257
= 10732 10733
ind 21
+ 18 0
= 10736 1
= 18 25
= 1 9259
refl 9257
law 10740
subst 10739 9257 1 9263 10741
subst 10738 1 9257 10742 4820
add0 8
law 10744
subst 10737 8 10733 10743 10745
mp 10734 10735 10746
+ 4800 6
= 10748 1
s 19
s 10680
= 10751 1
s 20
s 10678
= 10754 1
+ 17 9
+ 99 596
= 10757 100
= 1 9495
subst 10759 9481 9 10443 9557
refl 10756
law 10761
subst 10758 9 9481 10760 10762
= 1 10757
addS 17 8
law 10765
subst 10764 10756 10753 10766 10762
subst 10755 10756 10728 10763 10767
= 10751 163
refl 10750
law 10770
subst 10769 19 20 2381 10771
subst 10752 10753 10728 10768 10772
addS 18 1
law 10774
subst 10749 10750 10728 10773 10775
intro 10776
gen 10777
mp 10731 10747 10778
gen 10779
gen 10780
mp 24 10726 10781
intro 10782
+ 163 5
= 9481 10784
imp 14 10785
all 10786
= 9257 2
ind 14
+ 0 5
= 1 10790
refl 2
law 10792
subst 10791 2 1 10297 10793
subst 10275 1 2 10794 9263
mp 10788 10789 10795
= 596 1
s 13
+ 6 17
= 1 10799
spec 11 1 2381
spec 10 5 10801
refl 10784
law 10803
subst 10800 10784 10798 10802 10804
= 596 163
refl 9
law 10807
subst 10806 8 13 2381 10808
subst 10797 10798 10784 10805 10809
subst 9496 9 10784 10810 10443
intro 10811
gen 10812
mp 10787 10796 10813
gen 10814
mp 16 10783 10815
intro 10816
+ 6 163
s 9481
= 10818 10819
imp 10 10820
all 10821
+ 163 0
= 10823 9258
ind 10
+ 6 0
= 10826 1
subst 9445 1 9257 10742 9470
add0 163
law 10829
subst 10827 163 9258 10828 10830
mp 10824 10825 10831
+ 146 6
= 10833 1
s 7
s 9497
= 10836 1
s 9
s 596
= 10839 163
refl 10838
law 10841
subst 10840 9 9481 10760 10842
= 10836 163
refl 10835
law 10845
subst 10844 7 9 2381 10846
subst 10837 10838 10819 10843 10847
addS 6 1
law 10849
subst 10834 10835 10819 10848 10850
intro 10851
gen 10852
mp 10822 10832 10853
gen 10854
mp 12 10817 10855
intro 10856
+ 0 163
= 10858 163
imp 3 10859
all 10860
+ 0 0
= 10862 0
ind 3
add0 0
law 10865
mp 10863 10864 10866
+ 0 6
= 10868 1
s 2
s 10790
= 10871 163
refl 10870
law 10873
subst 10872 2 1 2381 10874
addS 0 1
law 10876
subst 10869 10870 163 10875 10877
intro 10878
gen 10879
mp 10861 10867 10880
mp 4 10857 10881"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((n1 = (n7 + n7)) → False)) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n4) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ n0) + n10) = (n1 + n2)) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, ((((n1 + n2) + n10) = n0) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((n1 + n2) + n10) = n0) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (n1 + n2)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (n1 + n2)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (n1 + n2)) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n10 : Nat, (((n1 + n2) = (n10 + n10)) → False)) → False) → (n7 = n9)) → (((((∀ n10 : Nat, (((n1 + n2) = (n10 + n10)) → False)) → False) → False) → (n7 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ (n1 + n2)) + n9) = n1) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = (n1 + n2)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = (n1 + n2)) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (n1 + n2)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n5 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n3) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((n2 = (n8 + n8)) → False)) → False) → (n6 = n7)) → (((((∀ n8 : Nat, ((n2 = (n8 + n8)) → False)) → False) → False) → (n6 = 0)) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n4 * n6)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((∀ n11 : Nat, ((((((((∀ n12 : Nat, ((((Nat.succ n0) + n12) = n6) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n6 + n12) = n0) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n6 + n12) = n0) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n0) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n12 : Nat, ((n6 = (n12 + n12)) → False)) → False) → (n9 = n11)) → (((((∀ n12 : Nat, ((n6 = (n12 + n12)) → False)) → False) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n1) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n1 + n11) = n6) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n1 + n11) = n6) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n8 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((n1 = (n4 + n4)) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n1 + n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + n4)) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (n1 + n4)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, ((((((((∀ n15 : Nat, ((((Nat.succ n0) + n15) = n9) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n9 + n15) = n0) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n9 + n15) = n0) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n0) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n0) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n9) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n9) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n9) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n15 : Nat, ((n9 = (n15 + n15)) → False)) → False) → (n12 = n14)) → (((((∀ n15 : Nat, ((n9 = (n15 + n15)) → False)) → False) → False) → (n12 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n1) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n1 + n14) = n9) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n1 + n14) = n9) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n1) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n1) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n9) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n9 + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n9 + n13) = n2) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n9) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n13 : Nat, ((n9 = (n13 + n13)) → False)) → False) → (n11 = n12)) → (((((∀ n13 : Nat, ((n9 = (n13 + n13)) → False)) → False) → False) → (n11 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n3 * n6)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (n1 = (n7 + n7))) → ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n3 = 0))) → ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n4) = n8))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ n0) + n10) = (n1 + n2))) → (n9 = 0)) ∧ ((∃ n10 : Nat, (((n1 + n2) + n10) = n0)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((n1 + n2) + n10) = n0) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (n1 + n2))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (n1 + n2)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (n1 + n2)) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (((∃ n10 : Nat, ((n1 + n2) = (n10 + n10))) → (n7 = n9)) ∧ (((∃ n10 : Nat, ((n1 + n2) = (n10 + n10))) → False) → (n7 = 0))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (n1 + n2)) + n9) = n1)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = (n1 + n2))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = (n1 + n2)) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (n1 + n2))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n5 = (n7 * n8)))))) → ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n8) = n3) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (((∃ n8 : Nat, (n2 = (n8 + n8))) → (n6 = n7)) ∧ (((∃ n8 : Nat, (n2 = (n8 + n8))) → False) → (n6 = 0))))) → (n5 = (n4 * n6)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, ((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ n0) + n12) = n6)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n6 + n12) = n0)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n6 + n12) = n0) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n0)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (((∃ n12 : Nat, (n6 = (n12 + n12))) → (n9 = n11)) ∧ (((∃ n12 : Nat, (n6 = (n12 + n12))) → False) → (n9 = 0))))) ∧ ((((∃ n11 : Nat, (((Nat.succ n6) + n11) = n1)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n1 + n11) = n6)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n1 + n11) = n6) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (n8 = (n9 * n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (n3 = 0))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (n1 = (n4 + n4))) → ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = 0))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n1 + n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + n4)) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (n1 + n4))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((((∃ n15 : Nat, (((Nat.succ n0) + n15) = n9)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n9 + n15) = n0)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n9 + n15) = n0) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n0)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n0) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n9)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n9) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n9) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) ∧ (((∃ n15 : Nat, (n9 = (n15 + n15))) → (n12 = n14)) ∧ (((∃ n15 : Nat, (n9 = (n15 + n15))) → False) → (n12 = 0))))) ∧ ((((∃ n14 : Nat, (((Nat.succ n9) + n14) = n1)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n1 + n14) = n9)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n1 + n14) = n9) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n1)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n1) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n4)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ n2) + n13) = n9)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n9 + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n9 + n13) = n2) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n9)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (((∃ n13 : Nat, (n9 = (n13 + n13))) → (n11 = n12)) ∧ (((∃ n13 : Nat, (n9 = (n13 + n13))) → False) → (n11 = 0))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → (n5 = (n3 * n6)))))))))))))))) :=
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
