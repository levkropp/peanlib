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
imp 7 4
+ 0 1
v n7
= 9 10
imp 11 4
all 12
imp 13 4
v n5
v n3
+ 15 16
= 17 0
imp 14 18
+ 10 1
= 20 0
imp 21 4
all 22
imp 23 4
z
= 16 25
imp 24 26
imp 27 4
imp 19 28
imp 29 4
s 10
+ 31 1
= 32 0
imp 33 4
all 34
imp 35 4
v n2
= 37 25
imp 36 38
v n9
+ 40 16
v n10
= 41 42
s 25
s 44
+ 45 1
v n1
* 44 47
s 48
= 46 49
imp 50 4
all 51
imp 52 4
* 1 49
+ 54 44
= 37 55
imp 56 4
all 57
imp 58 4
imp 59 4
imp 53 60
imp 61 4
s 37
+ 63 1
v n15
= 64 65
imp 66 4
all 67
imp 68 4
s 47
+ 70 1
* 63 16
s 72
= 71 73
imp 74 4
all 75
imp 76 4
v n4
* 1 73
+ 79 47
= 78 80
imp 81 4
all 82
imp 83 4
imp 84 4
imp 77 85
imp 86 4
* 63 47
s 88
+ 89 1
s 63
* 91 16
s 92
= 90 93
imp 94 4
all 95
imp 96 4
* 1 93
+ 98 88
= 78 99
imp 100 4
all 101
imp 102 4
imp 103 4
imp 97 104
imp 105 4
imp 87 106
imp 69 107
all 108
all 109
s 15
+ 111 1
v n13
s 113
* 114 47
s 115
= 112 116
imp 117 4
all 118
imp 119 4
* 1 116
+ 121 15
= 37 122
imp 123 4
all 124
imp 125 4
imp 126 4
imp 120 127
imp 128 4
imp 129 4
imp 110 130
imp 131 4
imp 132 4
imp 62 133
imp 134 4
imp 135 4
all 136
imp 137 4
imp 138 4
all 139
imp 140 4
v n14
= 64 142
imp 143 4
all 144
imp 145 4
imp 146 107
all 147
all 148
s 78
+ 150 1
v n12
s 152
* 153 47
s 154
= 151 155
imp 156 4
all 157
imp 158 4
* 1 155
+ 160 78
= 37 161
imp 162 4
all 163
imp 164 4
imp 165 4
imp 159 166
imp 167 4
imp 168 4
imp 149 169
imp 170 4
imp 171 4
imp 62 172
imp 173 4
imp 174 4
all 175
imp 176 4
imp 177 4
all 178
imp 179 4
v n8
= 64 181
imp 182 4
all 183
imp 184 4
imp 185 107
all 186
all 187
s 16
+ 189 1
s 0
* 191 47
s 192
= 190 193
imp 194 4
all 195
imp 196 4
* 1 193
+ 198 16
= 37 199
imp 200 4
all 201
imp 202 4
imp 203 4
imp 197 204
imp 205 4
imp 206 4
imp 188 207
imp 208 4
imp 209 4
imp 62 210
imp 211 4
imp 212 4
all 213
imp 214 4
imp 215 4
all 216
imp 217 4
* 47 1
* 219 0
= 220 37
imp 221 4
imp 218 222
imp 223 4
imp 224 4
imp 180 225
imp 226 4
imp 227 4
imp 141 228
imp 229 4
imp 230 4
imp 43 231
imp 232 4
imp 233 4
all 234
imp 235 4
imp 236 4
all 237
imp 238 4
imp 239 4
all 240
imp 241 4
imp 242 4
all 243
imp 244 4
imp 14 245
imp 246 4
imp 39 247
imp 248 4
s 42
+ 250 1
+ 40 181
= 251 252
imp 253 4
all 254
imp 255 4
= 1 25
imp 256 257
+ 252 1
= 259 42
imp 260 4
all 261
imp 262 4
v n11
+ 152 264
+ 265 16
= 266 113
v n18
= 64 268
imp 269 4
all 270
imp 271 4
imp 272 107
all 273
all 274
v n16
s 276
* 277 47
s 278
= 112 279
imp 280 4
all 281
imp 282 4
* 1 279
+ 284 15
= 37 285
imp 286 4
all 287
imp 288 4
imp 289 4
imp 283 290
imp 291 4
imp 292 4
imp 275 293
imp 294 4
imp 295 4
imp 62 296
imp 297 4
imp 298 4
all 299
imp 300 4
imp 301 4
all 302
imp 303 4
v n17
+ 305 276
= 64 306
imp 307 4
all 308
imp 309 4
imp 310 107
all 311
all 312
+ 65 142
s 314
* 315 47
s 316
= 151 317
imp 318 4
all 319
imp 320 4
* 1 317
+ 322 78
= 37 323
imp 324 4
all 325
imp 326 4
imp 327 4
imp 321 328
imp 329 4
imp 330 4
imp 313 331
imp 332 4
imp 333 4
imp 62 334
imp 335 4
imp 336 4
all 337
imp 338 4
imp 339 4
all 340
imp 341 4
* 219 78
= 343 37
imp 344 4
imp 218 345
imp 346 4
imp 347 4
imp 342 348
imp 349 4
imp 350 4
imp 304 351
imp 352 4
imp 353 4
imp 267 354
imp 355 4
imp 356 4
all 357
imp 358 4
imp 359 4
all 360
imp 361 4
imp 362 4
all 363
imp 364 4
imp 365 4
all 366
imp 367 4
imp 263 368
imp 369 4
imp 258 370
imp 371 4
= 252 2
imp 373 4
all 374
imp 375 4
= 37 1
imp 376 377
imp 376 4
imp 379 38
imp 380 4
imp 378 381
imp 382 4
imp 383 4
imp 372 384
imp 385 4
imp 386 4
all 387
imp 388 4
+ 181 10
s 390
+ 391 1
= 392 181
imp 393 4
all 394
imp 395 4
imp 396 257
+ 181 1
= 398 390
imp 399 4
all 400
imp 401 4
+ 264 16
+ 264 42
= 403 404
+ 276 65
= 64 406
imp 407 4
all 408
imp 409 4
imp 410 107
all 411
all 412
+ 142 113
s 414
* 415 47
s 416
= 112 417
imp 418 4
all 419
imp 420 4
* 1 417
+ 422 15
= 37 423
imp 424 4
all 425
imp 426 4
imp 427 4
imp 421 428
imp 429 4
imp 430 4
imp 413 431
imp 432 4
imp 433 4
imp 62 434
imp 435 4
imp 436 4
all 437
imp 438 4
imp 439 4
all 440
imp 441 4
= 64 276
imp 443 4
all 444
imp 445 4
imp 446 107
all 447
all 448
s 142
* 450 47
s 451
= 151 452
imp 453 4
all 454
imp 455 4
* 1 452
+ 457 78
= 37 458
imp 459 4
all 460
imp 461 4
imp 462 4
imp 456 463
imp 464 4
imp 465 4
imp 449 466
imp 467 4
imp 468 4
imp 62 469
imp 470 4
imp 471 4
all 472
imp 473 4
imp 474 4
all 475
imp 476 4
imp 477 348
imp 478 4
imp 479 4
imp 442 480
imp 481 4
imp 482 4
imp 405 483
imp 484 4
imp 485 4
all 486
imp 487 4
imp 488 4
all 489
imp 490 4
imp 491 4
all 492
imp 493 4
imp 494 4
all 495
imp 496 4
imp 402 497
imp 498 4
imp 397 499
imp 500 4
= 16 219
imp 502 4
imp 501 503
imp 504 4
imp 505 4
imp 389 506
imp 507 4
imp 508 4
all 509
imp 510 4
imp 511 4
all 512
imp 513 4
= 112 0
imp 515 4
all 516
imp 517 4
imp 518 257
= 9 15
imp 520 4
all 521
imp 522 4
= 41 181
= 64 113
imp 525 4
all 526
imp 527 4
imp 528 107
all 529
all 530
s 264
* 532 47
s 533
= 112 534
imp 535 4
all 536
imp 537 4
* 1 534
+ 539 15
= 37 540
imp 541 4
all 542
imp 543 4
imp 544 4
imp 538 545
imp 546 4
imp 547 4
imp 531 548
imp 549 4
imp 550 4
imp 62 551
imp 552 4
imp 553 4
all 554
imp 555 4
imp 556 4
all 557
imp 558 4
imp 180 348
imp 560 4
imp 561 4
imp 559 562
imp 563 4
imp 564 4
imp 524 565
imp 566 4
imp 567 4
all 568
imp 569 4
imp 570 4
all 571
imp 572 4
imp 573 4
all 574
imp 575 4
imp 576 4
all 577
imp 578 4
imp 523 579
imp 580 4
imp 519 581
imp 582 4
= 47 1
imp 8 584
= 47 25
imp 7 586
imp 587 4
imp 585 588
imp 589 4
imp 590 4
imp 583 591
imp 592 4
imp 593 4
all 594
imp 595 4
* 37 1
= 47 597
imp 596 598
imp 514 599
imp 249 600
imp 30 601
imp 8 602
all 603
all 604
all 605
all 606
all 607
all 608
all 609"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
+ 1 1
= 5 236
imp 237 89
all 238
imp 239 89
s 51
* 241 1
= 242 5
imp 243 89
all 244
imp 245 89
imp 240 246
imp 246 240
imp 248 89
imp 247 249
imp 250 89
all 251
imp 221 89
all 253
imp 254 89
imp 255 196
all 256
* 117 1
= 258 17
imp 259 89
all 260
imp 261 89
= 258 18
imp 263 89
all 264
imp 265 89
= 258 5
imp 267 89
all 268
imp 269 89
imp 266 270
imp 262 271
all 272
all 273
all 274
imp 266 262
imp 270 276
all 277
all 278
all 279
+ 17 153
+ 0 258
= 281 282
imp 283 89
all 284
imp 285 89
imp 286 89
all 287
imp 288 89
= 70 5
imp 290 89
all 291
imp 292 89
imp 289 293
all 294
all 295
v n5
* 297 5
+ 132 298
* 297 1
+ 117 300
= 299 301
imp 302 89
all 303
imp 304 89
imp 305 89
all 306
imp 307 89
+ 117 298
+ 17 300
= 309 310
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
= 299 310
imp 318 89
all 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 317 324
imp 308 325
all 326
all 327
all 328
all 329
* 132 5
+ 117 331
* 132 1
+ 17 333
= 332 334
imp 335 89
all 336
imp 337 89
imp 338 89
all 339
imp 340 89
+ 17 331
+ 117 333
= 342 343
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 341 350
all 351
all 352
all 353
imp 293 289
all 355
all 356
+ 51 1
= 358 5
imp 359 89
all 360
imp 361 89
imp 362 202
all 363
= 358 6
imp 365 89
all 366
imp 367 89
all 368
s 117
= 7 370
imp 371 89
all 372
imp 373 89
* 370 1
+ 375 5
= 376 17
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
imp 383 89
all 384
imp 385 89
all 386
all 387
= 7 117
imp 389 89
all 390
imp 391 89
+ 69 1
= 393 117
imp 394 89
imp 392 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
imp 362 403
all 404
all 405
= 17 0
= 1 117
imp 407 408
= 358 117
imp 410 89
all 411
imp 412 89
+ 258 5
= 414 132
imp 415 89
all 416
imp 417 89
imp 418 89
imp 392 419
imp 420 89
imp 413 421
imp 422 89
imp 409 423
imp 424 89
imp 397 425
all 426
all 427
all 428
all 429
= 5 0
= 1 17
imp 431 432
= 358 17
imp 434 89
all 435
imp 436 89
= 7 17
imp 438 89
all 439
imp 440 89
+ 70 5
= 442 117
imp 443 89
all 444
imp 445 89
imp 446 89
imp 441 447
imp 448 89
imp 437 449
imp 450 89
imp 433 451
imp 452 89
imp 453 89
all 454
imp 455 89
all 456
all 457
imp 178 113
all 459
all 460
= 241 0
= 1 5
imp 462 463
= 358 241
imp 465 89
all 466
imp 467 89
= 7 241
imp 469 89
all 470
imp 471 89
+ 242 5
= 473 17
imp 474 89
all 475
imp 476 89
imp 477 89
imp 472 478
imp 479 89
imp 468 480
imp 481 89
imp 464 482
imp 483 89
= 1 51
imp 197 485
imp 484 486
all 487
all 488
imp 407 431
= 7 132
imp 491 89
all 492
imp 493 89
* 117 17
+ 495 1
= 496 132
imp 497 89
imp 494 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 413 503
imp 504 89
imp 490 505
imp 506 89
imp 397 507
all 508
all 509
all 510
all 511
imp 431 196
imp 437 400
imp 514 89
imp 513 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
imp 205 441
all 523
all 524
s 132
+ 526 1
s 297
= 527 528
imp 529 89
all 530
imp 531 89
* 526 5
+ 533 117
= 534 297
* 526 1
+ 536 17
= 537 297
imp 538 209
imp 535 539
imp 532 540
all 541
all 542
all 543
all 544
all 545
all 546
+ 370 1
= 548 297
imp 549 89
all 550
imp 551 89
* 132 117
+ 553 17
= 554 297
imp 555 89
imp 552 556
imp 557 89
= 7 297
imp 559 89
all 560
imp 561 89
+ 331 1
= 563 297
imp 564 89
imp 562 565
imp 566 89
= 117 5
= 17 1
imp 569 89
imp 568 570
imp 571 89
imp 567 572
imp 558 573
all 574
all 575
all 576
all 577
all 578
all 579
imp 425 397
imp 507 581
imp 413 582
all 583
all 584
all 585
all 586
imp 425 394
imp 507 588
all 589
all 590
all 591
all 592
+ 132 258
= 281 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 453 601
all 602
all 603
all 604
= 25 69
imp 606 89
all 607
imp 608 89
imp 362 609
all 610
all 611
imp 197 113
imp 293 613
all 614
all 615
+ 17 132
+ 617 298
+ 17 117
+ 619 300
= 618 620
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 308
all 628
all 629
all 630
all 631
imp 308 627
all 633
all 634
all 635
all 636
+ 117 17
+ 638 333
= 332 639
imp 640 89
all 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 270
imp 270 646
imp 648 89
imp 647 649
imp 650 89
all 651
all 652
all 653
+ 619 1
= 655 5
imp 656 89
all 657
imp 658 89
imp 191 659
imp 341 660
all 661
all 662
all 663
+ 5 117
= 174 665
imp 666 89
all 667
imp 668 89
imp 669 113
imp 341 670
all 671
all 672
all 673
= 174 117
imp 675 89
all 676
imp 677 89
imp 392 109
imp 678 679
imp 341 680
all 681
all 682
all 683
+ 17 258
= 281 685
imp 686 89
all 687
imp 688 89
imp 689 89
all 690
imp 691 89
all 692
all 693
* 0 5
+ 117 695
+ 17 48
= 696 697
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 704 109
imp 109 704
imp 706 89
imp 705 707
imp 708 89
all 709
all 710
= 132 0
= 5 117
imp 712 713
= 358 297
imp 715 89
all 716
imp 717 89
= 174 297
imp 719 89
all 720
imp 721 89
+ 300 17
= 723 132
imp 724 89
all 725
imp 726 89
imp 727 89
imp 722 728
imp 729 89
imp 718 730
imp 731 89
imp 714 732
imp 733 89
imp 712 432
+ 300 5
= 736 117
imp 737 89
all 738
imp 739 89
imp 740 89
imp 562 741
imp 742 89
imp 718 743
imp 744 89
imp 735 745
imp 746 89
v n6
* 748 5
+ 297 749
* 748 1
+ 132 751
= 750 752
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 109
imp 109 759
imp 761 89
imp 760 762
imp 763 89
imp 747 764
imp 734 765
all 766
all 767
all 768
all 769
all 770
imp 407 713
+ 258 17
= 773 132
imp 774 89
all 775
imp 776 89
imp 777 89
imp 678 778
imp 779 89
imp 413 780
imp 781 89
imp 772 782
imp 783 89
imp 425 109
imp 784 785
all 786
all 787
all 788
all 789
= 442 0
imp 791 89
all 792
imp 793 89
imp 794 89
imp 441 795
imp 796 89
imp 437 797
imp 798 89
imp 513 799
imp 800 89
imp 801 196
all 802
all 803
= 70 117
imp 805 89
all 806
imp 807 89
imp 196 808
imp 808 196
imp 810 89
imp 809 811
imp 812 89
imp 453 813
all 814
all 815
all 816
+ 132 69
+ 117 70
= 818 819
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 431 408
= 442 132
imp 828 89
all 829
imp 830 89
imp 831 89
imp 441 832
imp 833 89
imp 437 834
imp 835 89
imp 827 836
imp 837 89
imp 838 432
all 839
imp 191 840
imp 826 841
all 842
all 843
all 844
imp 484 196
all 846
imp 240 847
imp 847 240
imp 849 89
imp 848 850
imp 851 89
all 852
imp 240 89
imp 484 485
all 855
imp 854 856
imp 856 854
imp 858 89
imp 857 859
imp 860 89
all 861
* 241 5
+ 117 863
+ 17 242
= 864 865
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
= 17 236
imp 873 89
all 874
imp 875 89
imp 876 240
imp 240 876
imp 878 89
imp 877 879
imp 880 89
imp 872 881
imp 881 872
imp 883 89
imp 882 884
imp 885 89
all 886
all 887
+ 138 298
+ 638 300
= 889 890
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 897 308
all 898
all 899
all 900
all 901
imp 308 897
all 903
all 904
all 905
all 906
= 18 236
imp 908 89
all 909
imp 910 89
imp 911 881
imp 881 911
imp 913 89
imp 912 914
imp 915 89
all 916
all 917
= 548 17
imp 919 89
all 920
imp 921 89
imp 922 196
= 25 117
imp 924 89
all 925
imp 926 89
+ 297 117
= 928 748
+ 241 1
* 51 5
s 931
= 930 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 51
= 17 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
v n11
= 174 946
imp 947 89
all 948
imp 949 89
* 173 117
s 951
= 7 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 5
= 132 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
* 173 5
s 966
+ 967 1
s 173
* 969 117
s 970
= 968 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 966
= 132 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 965 984
imp 950 985
all 986
all 987
+ 528 1
v n9
s 990
* 991 5
s 992
= 989 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 297
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
imp 1006 89
imp 988 1007
imp 1008 89
imp 1009 89
imp 945 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
v n10
= 174 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 985
all 1024
all 1025
v n8
s 1027
* 1028 5
s 1029
= 527 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 132
= 17 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
imp 1043 89
imp 1026 1044
imp 1045 89
imp 1046 89
imp 945 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
= 174 1027
imp 1056 89
all 1057
imp 1058 89
imp 1059 985
all 1060
all 1061
s 748
* 1063 5
s 1064
= 548 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 117
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
imp 1078 89
imp 1062 1079
imp 1080 89
imp 1081 89
imp 945 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
* 59 132
= 1091 17
imp 1092 89
imp 1090 1093
imp 1094 89
imp 1095 89
imp 1055 1096
imp 1097 89
imp 1098 89
imp 1018 1099
imp 1100 89
imp 1101 89
imp 929 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 927 1116
imp 1117 89
imp 923 1118
imp 1119 89
imp 1120 196
imp 922 1121
all 1122
all 1123
all 1124
imp 191 89
imp 1126 209
all 1127
all 1128
= 174 0
imp 1130 89
all 1131
imp 1132 89
imp 1133 985
all 1134
all 1135
imp 945 89
imp 1136 1137
imp 1138 89
imp 1139 89
imp 945 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
= 358 69
imp 1149 89
all 1150
imp 1151 89
imp 362 1152
imp 437 1153
all 1154
all 1155
= 258 69
imp 1157 89
all 1158
imp 1159 89
imp 262 1160
all 1161
all 1162
all 1163
= 8 117
imp 1165 89
all 1166
imp 1167 89
= 59 17
imp 1169 89
all 1170
imp 1171 89
imp 1168 1172
imp 362 1173
all 1174
imp 126 89
imp 1175 1176
imp 1177 89
imp 1178 89
imp 362 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
all 1184
all 1185
* 952 1
+ 1187 5
= 1188 132
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 956 1193
imp 1194 89
imp 1195 965
all 1196
all 1197
all 1198
all 1199
imp 965 89
all 1201
imp 1202 89
all 1203
all 1204
all 1205
* 5 5
* 5 1207
s 1208
= 58 1209
imp 1210 89
all 1211
imp 1212 89
imp 362 1213
all 1214
* 495 59
* 153 70
= 1216 1217
all 1218
all 1219
all 1220
all 1221
= 358 132
imp 1223 89
all 1224
imp 1225 89
= 8 132
imp 1227 89
all 1228
imp 1229 89
= 59 297
imp 1231 89
all 1232
imp 1233 89
imp 1230 1234
imp 362 1235
all 1236
* 173 297
s 1238
* 1239 5
* 370 297
s 1241
* 1242 1
s 1243
= 1240 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 441 1251
imp 927 1252
imp 1237 1253
imp 1226 1254
all 1255
all 1256
all 1257
all 1258
s 70
* 5 1260
+ 1261 1
* 17 1262
s 1263
s 69
* 1265 1260
= 1264 1266
all 1267
all 1268
all 1269
= 59 117
imp 1271 89
all 1272
imp 1273 89
imp 209 1274
imp 362 1275
all 1276
* 6 132
s 1278
* 1279 1
* 370 132
s 1281
* 1282 17
s 1283
= 1280 1284
imp 1285 89
all 1286
imp 1287 89
imp 392 1288
all 1289
imp 1290 89
all 1291
imp 1292 89
imp 1277 1293
imp 437 1294
all 1295
all 1296
s 375
+ 495 5
* 1298 1299
+ 17 1300
* 1 1299
+ 1302 17
* 1303 370
+ 1304 5
= 1301 1305
all 1306
all 1307
all 1308
all 1309
= 174 1282
imp 1311 89
all 1312
imp 1313 89
* 1 1282
+ 1315 17
= 297 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1314 1321
imp 1322 89
* 1282 1
= 1324 5
imp 1325 89
all 1326
imp 1327 89
+ 297 5
= 1329 1316
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1314 1334
imp 1335 89
imp 1328 1336
imp 1323 1337
all 1338
all 1339
all 1340
all 1341
all 1342
= 59 132
imp 1344 89
all 1345
imp 1346 89
imp 1168 1347
imp 362 1348
all 1349
= 5 1316
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1314 1355
imp 1356 89
* 173 748
s 1358
= 7 1359
imp 1360 89
all 1361
imp 1362 89
v n7
* 1 1359
+ 1365 5
= 1364 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1363 1371
imp 1372 89
= 117 1366
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1363 1378
imp 1379 89
imp 1373 1380
imp 722 1381
all 1382
all 1383
imp 1384 89
imp 1357 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1168 1390
imp 1350 1391
imp 413 1392
all 1393
all 1394
all 1395
all 1396
imp 965 1230
all 1398
all 1399
all 1400
all 1401
= 174 370
imp 1403 89
all 1404
imp 1405 89
+ 375 17
= 1407 132
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1406 1412
imp 1413 89
= 376 132
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 374 1419
imp 1420 89
imp 1421 109
imp 1414 1422
all 1423
all 1424
all 1425
all 1426
imp 965 1195
all 1428
all 1429
all 1430
all 1431
= 7 1282
imp 1433 89
all 1434
imp 1435 89
+ 1315 5
= 297 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1436 1442
imp 1443 89
imp 1444 109
imp 1323 1445
all 1446
all 1447
all 1448
all 1449
all 1450
= 133 5
imp 1452 89
all 1453
imp 1454 89
* 173 132
s 1456
= 7 1457
imp 1458 89
all 1459
imp 1460 89
* 1 1457
+ 1462 5
= 117 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1461 1468
imp 1469 89
imp 1373 1470
imp 722 1471
all 1472
all 1473
imp 1474 89
all 1475
imp 1476 89
imp 1455 1477
imp 1175 1478
imp 362 1479
all 1480
all 1481
all 1482
all 1483
s 533
= 548 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 117
= 17 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
= 174 748
imp 1499 89
all 1500
imp 1501 89
* 173 1364
s 1503
= 7 1504
imp 1505 89
all 1506
imp 1507 89
* 1 1504
+ 1509 5
= 1027 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1508 1515
imp 1516 89
imp 1517 965
imp 1502 1518
all 1519
all 1520
imp 1521 89
imp 1498 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
all 1530
all 1531
all 1532
all 1533
* 173 1027
s 1535
= 7 1536
imp 1537 89
all 1538
imp 1539 89
* 1 1536
+ 1541 5
= 990 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
imp 1549 1373
imp 722 1550
all 1551
all 1552
= 297 1463
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1461 1558
imp 1559 89
imp 1560 1373
imp 678 1561
imp 1553 1562
all 1563
all 1564
all 1565
all 1566
all 1567
all 1568
all 1569
imp 1502 985
all 1571
all 1572
imp 1498 89
imp 1573 1574
imp 1575 89
imp 1576 89
imp 945 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 174 1063
imp 1586 89
all 1587
imp 1588 89
imp 1589 985
all 1590
all 1591
* 526 117
s 1593
+ 1594 1
s 526
* 1596 5
s 1597
= 1595 1598
imp 1599 89
all 1600
imp 1601 89
* 1 1598
+ 1603 1593
= 17 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1602 1609
imp 1610 89
imp 1611 89
imp 1592 1612
imp 1613 89
imp 1614 89
imp 945 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1585 1623
all 1624
all 1625
imp 1585 89
all 1627
imp 1628 89
all 1629
= 548 932
imp 1631 89
all 1632
imp 1633 89
+ 937 117
= 17 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 1642 89
imp 1136 1643
imp 1644 89
imp 1645 89
imp 945 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 485
all 1655
= 548 1598
imp 1657 89
all 1658
imp 1659 89
+ 1603 117
= 17 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1660 1666
imp 1667 89
imp 1668 89
imp 1592 1669
imp 1670 89
imp 1671 89
imp 945 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
= 174 1364
imp 1681 89
all 1682
imp 1683 89
imp 1684 985
all 1685
all 1686
* 528 5
s 1688
= 548 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 117
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1687 1703
imp 1704 89
imp 1705 89
imp 945 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
* 173 1
= 5 1715
imp 1716 89
imp 1714 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1680 1722
all 1723
all 1724
imp 1585 362
all 1726
all 1727
= 527 1689
imp 1729 89
all 1730
imp 1731 89
+ 1694 132
= 17 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1732 1738
imp 1739 89
imp 1740 89
imp 1687 1741
imp 1742 89
imp 1743 89
imp 945 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1714 109
imp 1752 1753
all 1754
all 1755
all 1756
s 1364
+ 1758 1
= 1759 748
imp 1760 89
all 1761
imp 1762 89
imp 1763 712
+ 748 1
= 1765 1364
imp 1766 89
all 1767
imp 1768 89
+ 990 117
= 1770 1019
v n15
= 174 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 985
all 1777
all 1778
v n13
s 1780
* 1781 5
s 1782
= 989 1783
imp 1784 89
all 1785
imp 1786 89
* 1 1783
+ 1788 297
= 17 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1787 1794
imp 1795 89
imp 1796 89
imp 1779 1797
imp 1798 89
imp 1799 89
imp 945 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
v n14
= 174 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 985
all 1814
all 1815
v n12
s 1817
* 1818 5
s 1819
= 527 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 132
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
imp 1833 89
imp 1816 1834
imp 1835 89
imp 1836 89
imp 945 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
* 59 1027
= 1846 17
imp 1847 89
imp 1090 1848
imp 1849 89
imp 1850 89
imp 1845 1851
imp 1852 89
imp 1853 89
imp 1808 1854
imp 1855 89
imp 1856 89
imp 1771 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1769 1871
imp 1872 89
imp 1764 1873
imp 1874 89
imp 1090 1092
imp 1055 1876
imp 1018 1877
imp 929 1878
imp 1875 1879
all 1880
all 1881
all 1882
all 1883
all 1884
all 1885
all 1886
+ 991 1
= 1888 1027
imp 1889 89
all 1890
imp 1891 89
= 297 0
imp 1892 1893
+ 1027 1
= 1895 990
imp 1896 89
all 1897
imp 1898 89
+ 946 117
= 1900 1817
v n17
= 174 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 985
all 1907
all 1908
s 1772
* 1910 5
s 1911
= 989 1912
imp 1913 89
all 1914
imp 1915 89
* 1 1912
+ 1917 297
= 17 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1916 1923
imp 1924 89
imp 1925 89
imp 1909 1926
imp 1927 89
imp 1928 89
imp 945 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
v n16
= 174 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 985
all 1943
all 1944
s 1809
* 1946 5
s 1947
= 527 1948
imp 1949 89
all 1950
imp 1951 89
* 1 1948
+ 1953 132
= 17 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1952 1959
imp 1960 89
imp 1961 89
imp 1945 1962
imp 1963 89
imp 1964 89
imp 945 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
* 59 990
= 1974 17
imp 1975 89
imp 1090 1976
imp 1977 89
imp 1978 89
imp 1973 1979
imp 1980 89
imp 1981 89
imp 1937 1982
imp 1983 89
imp 1984 89
imp 1901 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1899 1999
imp 2000 89
imp 1894 2001
imp 2002 89
+ 1028 1
= 2004 1364
imp 2005 89
all 2006
imp 2007 89
imp 2008 712
+ 1364 1
= 2010 1027
imp 2011 89
all 2012
imp 2013 89
+ 1019 117
= 2015 946
= 989 1948
imp 2017 89
all 2018
imp 2019 89
+ 1953 297
= 17 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
imp 2028 89
imp 1945 2029
imp 2030 89
imp 2031 89
imp 945 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
= 527 1783
imp 2041 89
all 2042
imp 2043 89
+ 1788 132
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 2052 89
imp 1779 2053
imp 2054 89
imp 2055 89
imp 945 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 1851
imp 2065 89
imp 2066 89
imp 2040 2067
imp 2068 89
imp 2069 89
imp 2016 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2014 2084
imp 2085 89
imp 2009 2086
imp 2087 89
= 1888 1364
imp 2089 89
all 2090
imp 2091 89
= 117 0
imp 2092 2093
= 2010 990
imp 2095 89
all 2096
imp 2097 89
= 2015 1817
* 59 1364
= 2100 17
imp 2101 89
imp 1090 2102
imp 2103 89
imp 2104 89
imp 2064 2105
imp 2106 89
imp 2107 89
imp 1937 2108
imp 2109 89
imp 2110 89
imp 2099 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2098 2125
imp 2126 89
imp 2094 2127
imp 2128 89
+ 748 17
= 2130 1027
imp 2098 2131
+ 990 1
= 2133 1364
imp 2134 89
all 2135
imp 2136 89
imp 2137 407
imp 2138 89
imp 2132 2139
imp 2140 89
+ 748 5
= 2142 1364
imp 2014 2143
= 1895 1364
imp 2145 89
all 2146
imp 2147 89
imp 2148 431
imp 2149 89
imp 2144 2150
imp 2151 89
* 297 132
= 2153 258
imp 1120 2154
imp 2152 2155
imp 2141 2156
imp 2129 2157
imp 2088 2158
imp 2003 2159
all 2160
all 2161
all 2162
all 2163
all 2164
all 2165
imp 209 2166
all 2167
all 2168
all 2169
imp 927 206
imp 122 196
imp 2172 89
imp 2171 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
all 2178
all 2179
= 118 638
imp 2181 89
all 2182
imp 2183 89
= 25 18
imp 2184 2185
+ 638 1
= 2187 117
imp 2188 89
all 2189
imp 2190 89
imp 2191 196
imp 2192 89
imp 2186 2193
imp 2194 89
imp 2195 463
all 2196
all 2197
all 2198
s 1019
+ 2200 1
+ 990 1027
= 2201 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 196
+ 2202 1
= 2208 1019
imp 2209 89
all 2210
imp 2211 89
+ 1817 946
+ 2213 117
= 2214 1780
v n18
= 174 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 985
all 2221
all 2222
s 1938
* 2224 5
s 2225
= 989 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 297
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
imp 2239 89
imp 2223 2240
imp 2241 89
imp 2242 89
imp 945 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
+ 1902 1938
= 174 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 985
all 2257
all 2258
+ 1772 1809
s 2260
* 2261 5
s 2262
= 527 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 132
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
imp 2276 89
imp 2259 2277
imp 2278 89
imp 2279 89
imp 945 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 1096
imp 2289 89
imp 2290 89
imp 2251 2291
imp 2292 89
imp 2293 89
imp 2215 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2212 2308
imp 2309 89
imp 2207 2310
imp 2311 89
= 2202 236
imp 2313 89
all 2314
imp 2315 89
imp 2316 569
imp 2316 89
imp 2318 407
imp 2319 89
imp 2317 2320
imp 2321 89
imp 2322 89
imp 2312 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
+ 1027 1364
s 2329
+ 2330 1
= 2331 1027
imp 2332 89
all 2333
imp 2334 89
imp 2335 196
= 1895 2329
imp 2337 89
all 2338
imp 2339 89
+ 946 1019
= 1900 2341
+ 1938 1772
= 174 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 985
all 2348
all 2349
+ 1809 1780
s 2351
* 2352 5
s 2353
= 989 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 297
= 17 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
imp 2367 89
imp 2350 2368
imp 2369 89
imp 2370 89
imp 945 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 1973 1096
imp 2380 89
imp 2381 89
imp 2379 2382
imp 2383 89
imp 2384 89
imp 2342 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2340 2399
imp 2400 89
imp 2336 2401
imp 2402 89
= 117 59
imp 2404 89
imp 2403 2405
imp 2406 89
imp 2407 89
imp 2328 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
hyp
= 17 153
= 117 151
* 297 117
= 132 2419
= 2004 990
imp 2421 89
all 2422
imp 2423 89
imp 2424 196
= 2133 1027
imp 2426 89
all 2427
imp 2428 89
+ 1817 117
= 2430 946
= 527 1912
imp 2432 89
all 2433
imp 2434 89
+ 1917 132
= 17 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
imp 2443 89
imp 1909 2444
imp 2445 89
imp 2446 89
imp 945 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 1096
imp 2456 89
imp 2457 89
imp 2040 2458
imp 2459 89
imp 2460 89
imp 2431 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2429 2475
imp 2476 89
imp 2425 2477
imp 2478 89
= 990 236
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
= 132 1
imp 2484 2485
imp 2483 712
imp 2487 89
imp 2486 2488
imp 2489 89
imp 2490 89
imp 2479 2491
imp 2492 89
imp 2493 89
all 2494
* 748 132
= 297 2496
= 748 1
= 553 1
* 5 17
* 17 117
= 2501 1
* 1364 1
* 1364 297
= 2503 2504
= 1 297
mp 2484 2416 2416
refl 132
law 2508
subst 2506 132 1 2507 2509
refl 1
law 2511
subst 463 1 132 2510 2512
refl 2496
law 2514
subst 2505 132 1 2513 2515
+ 1019 1
+ 1019 990
= 2517 2518
imp 2519 89
all 2520
imp 2521 89
= 2202 2202
imp 2522 2523
+ 2518 1
= 2525 1019
imp 2526 89
all 2527
imp 2528 89
= 1027 0
imp 2529 2530
imp 2531 89
imp 2524 2532
imp 2533 89
= 2517 946
imp 2535 89
all 2536
imp 2537 89
+ 990 1364
= 2539 1019
imp 2538 2540
+ 946 1
= 2542 1019
imp 2543 89
all 2544
imp 2545 89
= 1364 0
imp 2546 2547
imp 2548 89
imp 2541 2549
imp 2550 89
s 946
+ 2552 1
= 2553 1019
imp 2554 89
all 2555
imp 2556 89
= 748 0
imp 2557 2558
+ 1780 117
= 2560 1809
v n19
= 174 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 985
all 2567
all 2568
s 1902
* 2570 5
s 2571
= 989 2572
imp 2573 89
all 2574
imp 2575 89
* 1 2572
+ 2577 297
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2576 2583
imp 2584 89
imp 2585 89
imp 2569 2586
imp 2587 89
imp 2588 89
imp 945 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
= 527 2226
imp 2598 89
all 2599
imp 2600 89
+ 2231 132
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 2223 2610
imp 2611 89
imp 2612 89
imp 945 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
* 59 1019
= 2622 17
imp 2623 89
imp 1090 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 89
imp 2597 2630
imp 2631 89
imp 2632 89
imp 2561 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2538 2647
imp 2648 89
imp 2559 2649
imp 2650 89
s 2518
+ 2652 1
= 2653 1019
imp 2654 89
all 2655
imp 2656 89
imp 2657 407
+ 1780 1817
= 2560 2659
+ 2216 1902
= 174 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 985
all 2666
all 2667
s 2343
* 2669 5
s 2670
= 989 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 297
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2684 89
imp 2668 2685
imp 2686 89
imp 2687 89
imp 945 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
* 59 748
= 2697 17
imp 2698 89
imp 1090 2699
imp 2700 89
imp 2701 89
imp 2621 2702
imp 2703 89
imp 2704 89
imp 2696 2705
imp 2706 89
imp 2707 89
imp 2660 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2522 2722
imp 2723 89
imp 2658 2724
imp 2725 89
= 2553 2518
imp 2727 89
all 2728
imp 2729 89
imp 2730 431
= 2525 946
imp 2732 89
all 2733
imp 2734 89
+ 2659 117
= 2736 1809
= 527 2671
imp 2738 89
all 2739
imp 2740 89
+ 2676 132
= 17 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
imp 2749 89
imp 2668 2750
imp 2751 89
imp 2752 89
imp 945 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
* 59 297
= 2762 17
imp 2763 89
imp 1090 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
imp 2769 89
imp 2597 2770
imp 2771 89
imp 2772 89
imp 2737 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2735 2787
imp 2788 89
imp 2731 2789
imp 2790 89
+ 1818 1
= 2792 2341
imp 2793 89
all 2794
imp 2795 89
imp 2796 407
+ 2341 1
= 2798 1817
imp 2799 89
all 2800
imp 2801 89
+ 2351 117
= 2803 1772
v n20
= 174 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 985
all 2810
all 2811
s 2216
* 2813 5
s 2814
= 989 2815
imp 2816 89
all 2817
imp 2818 89
* 1 2815
+ 2820 297
= 17 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2819 2826
imp 2827 89
imp 2828 89
imp 2812 2829
imp 2830 89
imp 2831 89
imp 945 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
+ 2562 2216
= 174 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 985
all 2846
all 2847
s 2252
* 2849 5
s 2850
= 527 2851
imp 2852 89
all 2853
imp 2854 89
* 1 2851
+ 2856 132
= 17 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2855 2862
imp 2863 89
imp 2864 89
imp 2848 2865
imp 2866 89
imp 2867 89
imp 945 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 2702
imp 2877 89
imp 2878 89
imp 2840 2879
imp 2880 89
imp 2881 89
imp 2804 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2802 2896
imp 2897 89
imp 2797 2898
imp 2899 89
s 2341
+ 2901 1
= 2902 946
imp 2903 89
all 2904
imp 2905 89
imp 2906 2093
= 2542 2341
imp 2908 89
all 2909
imp 2910 89
+ 1809 117
= 2912 2351
= 989 2851
imp 2914 89
all 2915
imp 2916 89
+ 2856 297
= 17 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2917 2923
imp 2924 89
imp 2925 89
imp 2848 2926
imp 2927 89
imp 2928 89
imp 945 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
= 527 2572
imp 2938 89
all 2939
imp 2940 89
+ 2577 132
= 17 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2941 2947
imp 2948 89
imp 2949 89
imp 2569 2950
imp 2951 89
imp 2952 89
imp 945 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 2105
imp 2962 89
imp 2963 89
imp 2937 2964
imp 2965 89
imp 2966 89
imp 2913 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2911 2981
imp 2982 89
imp 2907 2983
imp 2984 89
= 2792 946
imp 2986 89
all 2987
imp 2988 89
imp 2989 2547
= 2542 1817
imp 2991 89
all 2992
imp 2993 89
= 2912 1772
* 59 946
= 2996 17
imp 2997 89
imp 1090 2998
imp 2999 89
imp 3000 89
imp 2961 3001
imp 3002 89
imp 3003 89
imp 2840 3004
imp 3005 89
imp 3006 89
imp 2995 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 2994 3021
imp 3022 89
imp 2990 3023
imp 3024 89
+ 1019 1027
= 3026 946
imp 2994 3027
+ 1817 1
= 3029 946
imp 3030 89
all 3031
imp 3032 89
imp 3033 2530
imp 3034 89
imp 3028 3035
imp 3036 89
= 2518 2518
imp 2911 3038
= 2798 946
imp 3040 89
all 3041
imp 3042 89
= 990 0
imp 3043 3044
imp 3045 89
imp 3039 3046
imp 3047 89
= 1888 1019
imp 3049 89
all 3050
imp 3051 89
imp 3052 196
= 2517 990
imp 3054 89
all 3055
imp 3056 89
= 2560 1817
imp 2621 1096
imp 3059 89
imp 3060 89
imp 1937 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3057 3078
imp 3079 89
imp 3053 3080
imp 3081 89
= 2501 2503
imp 3082 3083
imp 3048 3084
imp 3037 3085
imp 3025 3086
imp 2985 3087
imp 2900 3088
+ 1781 1
= 3090 2213
imp 3091 89
all 3092
imp 3093 89
imp 3094 2093
+ 2213 1
= 3096 1780
imp 3097 89
all 3098
imp 3099 89
+ 2260 117
= 3101 1938
v n21
= 174 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 985
all 3108
all 3109
s 2562
* 3111 5
s 3112
= 989 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 297
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
imp 3126 89
imp 3110 3127
imp 3128 89
imp 3129 89
imp 945 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
+ 2805 2562
= 174 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 985
all 3144
all 3145
s 2661
* 3147 5
s 3148
= 527 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 132
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 89
imp 3146 3163
imp 3164 89
imp 3165 89
imp 945 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 2105
imp 3175 89
imp 3176 89
imp 3138 3177
imp 3178 89
imp 3179 89
imp 3102 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3100 3194
imp 3195 89
imp 3095 3196
imp 3197 89
s 2213
+ 3199 1
= 3200 1817
imp 3201 89
all 3202
imp 3203 89
imp 3204 712
= 3029 2213
imp 3206 89
all 3207
imp 3208 89
+ 1772 117
= 3210 2260
= 989 3149
imp 3212 89
all 3213
imp 3214 89
+ 3154 297
= 17 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3215 3221
imp 3222 89
imp 3223 89
imp 3146 3224
imp 3225 89
imp 3226 89
imp 945 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
= 527 2815
imp 3236 89
all 3237
imp 3238 89
+ 2820 132
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3239 3245
imp 3246 89
imp 3247 89
imp 2812 3248
imp 3249 89
imp 3250 89
imp 945 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 1851
imp 3260 89
imp 3261 89
imp 3235 3262
imp 3263 89
imp 3264 89
imp 3211 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3209 3279
imp 3280 89
imp 3205 3281
imp 3282 89
= 3090 1817
imp 3284 89
all 3285
imp 3286 89
imp 3287 2530
= 3029 1780
imp 3289 89
all 3290
imp 3291 89
= 3210 1938
* 59 1817
= 3294 17
imp 3295 89
imp 1090 3296
imp 3297 89
imp 3298 89
imp 3259 3299
imp 3300 89
imp 3301 89
imp 3138 3302
imp 3303 89
imp 3304 89
imp 3293 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3292 3319
imp 3320 89
imp 3288 3321
imp 3322 89
+ 946 990
= 3324 1817
imp 3292 3325
+ 1780 1
= 3327 1817
imp 3328 89
all 3329
imp 3330 89
imp 3331 3044
imp 3332 89
imp 3326 3333
imp 3334 89
+ 946 5
= 3336 2341
imp 3209 3337
= 3096 1817
imp 3339 89
all 3340
imp 3341 89
imp 3342 431
imp 3343 89
imp 3338 3344
imp 3345 89
= 2201 17
imp 3347 89
all 3348
imp 3349 89
imp 3350 196
= 25 1019
imp 3352 89
all 3353
imp 3354 89
= 928 1780
imp 2251 1099
imp 3357 89
imp 3358 89
imp 3356 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3355 3373
imp 3374 89
imp 3351 3375
imp 3376 89
* 117 132
* 1027 1
= 3378 3379
imp 3377 3380
imp 3346 3381
imp 3335 3382
imp 3323 3383
imp 3283 3384
imp 3198 3385
all 3386
+ 1946 1
= 3388 2659
imp 3389 89
all 3390
imp 3391 89
imp 3392 712
+ 2659 1
= 3394 1809
imp 3395 89
all 3396
imp 3397 89
+ 2343 117
= 3399 1902
v n22
= 174 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 985
all 3406
all 3407
s 2805
* 3409 5
s 3410
= 989 3411
imp 3412 89
all 3413
imp 3414 89
* 1 3411
+ 3416 297
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3415 3422
imp 3423 89
imp 3424 89
imp 3408 3425
imp 3426 89
imp 3427 89
imp 945 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
+ 3103 2805
= 174 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 985
all 3442
all 3443
s 2841
* 3445 5
s 3446
= 527 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 132
= 17 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3451 3458
imp 3459 89
imp 3460 89
imp 3444 3461
imp 3462 89
imp 3463 89
imp 945 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 1851
imp 3473 89
imp 3474 89
imp 3436 3475
imp 3476 89
imp 3477 89
imp 3400 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3398 3492
imp 3493 89
imp 3393 3494
imp 3495 89
s 2659
+ 3497 1
= 3498 1780
imp 3499 89
all 3500
imp 3501 89
imp 3502 1893
= 3327 2659
imp 3504 89
all 3505
imp 3506 89
+ 1938 117
= 3508 2343
= 989 3447
imp 3510 89
all 3511
imp 3512 89
+ 3452 297
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
imp 3521 89
imp 3444 3522
imp 3523 89
imp 3524 89
imp 945 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
= 527 3113
imp 3534 89
all 3535
imp 3536 89
+ 3118 132
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3537 3543
imp 3544 89
imp 3545 89
imp 3110 3546
imp 3547 89
imp 3548 89
imp 945 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 1979
imp 3558 89
imp 3559 89
imp 3533 3560
imp 3561 89
imp 3562 89
imp 3509 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3507 3577
imp 3578 89
imp 3503 3579
imp 3580 89
= 3388 1780
imp 3582 89
all 3583
imp 3584 89
imp 3585 3044
= 3327 1809
imp 3587 89
all 3588
imp 3589 89
= 3508 1902
* 59 1780
= 3592 17
imp 3593 89
imp 1090 3594
imp 3595 89
imp 3596 89
imp 3557 3597
imp 3598 89
imp 3599 89
imp 3436 3600
imp 3601 89
imp 3602 89
imp 3591 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3590 3617
imp 3618 89
imp 3586 3619
imp 3620 89
+ 1817 17
= 3622 1780
imp 3590 3623
+ 1809 1
= 3625 1780
imp 3626 89
all 3627
imp 3628 89
imp 3629 407
imp 3630 89
imp 3624 3631
imp 3632 89
+ 1817 5
= 3634 2213
imp 3507 3635
= 3394 1780
imp 3637 89
all 3638
imp 3639 89
imp 3640 431
imp 3641 89
imp 3636 3642
imp 3643 89
* 132 297
* 990 1
= 3645 3646
imp 1120 3647
imp 3644 3648
imp 3633 3649
imp 3621 3650
imp 3581 3651
imp 3496 3652
all 3653
all 3654
+ 1910 1
= 3656 2351
imp 3657 89
all 3658
imp 3659 89
imp 3660 1893
+ 2351 1
= 3662 1772
imp 3663 89
all 3664
imp 3665 89
+ 2252 117
= 3667 2216
v n23
= 174 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 985
all 3674
all 3675
s 3103
* 3677 5
s 3678
= 989 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 297
= 17 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
imp 3692 89
imp 3676 3693
imp 3694 89
imp 3695 89
imp 945 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
+ 3401 3103
= 174 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 985
all 3710
all 3711
s 3139
* 3713 5
s 3714
= 527 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 132
= 17 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
imp 3728 89
imp 3712 3729
imp 3730 89
imp 3731 89
imp 945 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 1979
imp 3741 89
imp 3742 89
imp 3704 3743
imp 3744 89
imp 3745 89
imp 3668 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3666 3760
imp 3761 89
imp 3661 3762
imp 3763 89
+ 2352 1
= 3765 1809
imp 3766 89
all 3767
imp 3768 89
imp 3769 2558
= 3625 2351
imp 3771 89
all 3772
imp 3773 89
+ 1902 117
= 3775 2252
= 989 3715
imp 3777 89
all 3778
imp 3779 89
+ 3720 297
= 17 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3780 3786
imp 3787 89
imp 3788 89
imp 3712 3789
imp 3790 89
imp 3791 89
imp 945 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
= 527 3411
imp 3801 89
all 3802
imp 3803 89
+ 3416 132
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3812 89
imp 3408 3813
imp 3814 89
imp 3815 89
imp 945 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 2627
imp 3825 89
imp 3826 89
imp 3800 3827
imp 3828 89
imp 3829 89
imp 3776 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3774 3844
imp 3845 89
imp 3770 3846
imp 3847 89
= 3656 1809
imp 3849 89
all 3850
imp 3851 89
imp 3852 2093
= 3625 1772
imp 3854 89
all 3855
imp 3856 89
= 3775 2216
imp 3824 2105
imp 3859 89
imp 3860 89
imp 3704 3861
imp 3862 89
imp 3863 89
imp 3858 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3857 3878
imp 3879 89
imp 3853 3880
imp 3881 89
+ 1780 17
= 3883 1809
imp 3857 3884
+ 1772 1
= 3886 1809
imp 3887 89
all 3888
imp 3889 89
imp 3890 407
imp 3891 89
imp 3885 3892
imp 3893 89
+ 1780 5
= 3895 2659
imp 3774 3896
= 3662 1809
imp 3898 89
all 3899
imp 3900 89
imp 3901 431
imp 3902 89
imp 3897 3903
imp 3904 89
* 297 748
= 3906 258
imp 1120 3907
imp 3905 3908
imp 3894 3909
imp 3882 3910
imp 3848 3911
imp 3764 3912
all 3913
all 3914
all 3915
+ 2224 1
= 3917 2260
imp 3918 89
all 3919
imp 3920 89
imp 3921 2558
+ 2260 1
= 3923 1938
imp 3924 89
all 3925
imp 3926 89
+ 2661 117
= 3928 2562
v n24
= 174 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 985
all 3935
all 3936
s 3401
* 3938 5
s 3939
= 989 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 297
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 89
imp 3937 3954
imp 3955 89
imp 3956 89
imp 945 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
+ 3669 3401
= 174 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 985
all 3971
all 3972
s 3437
* 3974 5
s 3975
= 527 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 132
= 17 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
imp 3989 89
imp 3973 3990
imp 3991 89
imp 3992 89
imp 945 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 2627
imp 4002 89
imp 4003 89
imp 3965 4004
imp 4005 89
imp 4006 89
imp 3929 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 3927 4021
imp 4022 89
imp 3922 4023
imp 4024 89
+ 2261 1
= 4026 1772
imp 4027 89
all 4028
imp 4029 89
imp 4030 712
= 3886 2260
imp 4032 89
all 4033
imp 4034 89
+ 2216 117
= 4036 2661
= 989 3976
imp 4038 89
all 4039
imp 4040 89
+ 3981 297
= 17 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 4041 4047
imp 4048 89
imp 4049 89
imp 3973 4050
imp 4051 89
imp 4052 89
imp 945 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
= 527 3679
imp 4062 89
all 4063
imp 4064 89
+ 3684 132
= 17 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4065 4071
imp 4072 89
imp 4073 89
imp 3676 4074
imp 4075 89
imp 4076 89
imp 945 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 1851
imp 4086 89
imp 4087 89
imp 4061 4088
imp 4089 89
imp 4090 89
imp 4037 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4035 4105
imp 4106 89
imp 4031 4107
imp 4108 89
= 3917 1772
imp 4110 89
all 4111
imp 4112 89
imp 4113 2093
= 3886 1938
imp 4115 89
all 4116
imp 4117 89
= 4036 2562
imp 4085 2105
imp 4120 89
imp 4121 89
imp 3965 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4118 4139
imp 4140 89
imp 4114 4141
imp 4142 89
+ 1809 17
= 4144 1772
imp 4118 4145
+ 1938 1
= 4147 1772
imp 4148 89
all 4149
imp 4150 89
imp 4151 407
imp 4152 89
imp 4146 4153
imp 4154 89
+ 1809 5
= 4156 2351
imp 4035 4157
= 3923 1772
imp 4159 89
all 4160
imp 4161 89
imp 4162 431
imp 4163 89
imp 4158 4164
imp 4165 89
= 2496 258
imp 1120 4167
imp 4166 4168
imp 4155 4169
imp 4143 4170
imp 4109 4171
imp 4025 4172
all 4173
all 4174
all 4175
all 4176
+ 2570 1
= 4178 2343
imp 4179 89
all 4180
imp 4181 89
imp 4182 1893
+ 2343 1
= 4184 1902
imp 4185 89
all 4186
imp 4187 89
+ 2841 117
= 4189 2805
v n25
= 174 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 985
all 4196
all 4197
s 3669
* 4199 5
s 4200
= 989 4201
imp 4202 89
all 4203
imp 4204 89
* 1 4201
+ 4206 297
= 17 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4205 4212
imp 4213 89
imp 4214 89
imp 4198 4215
imp 4216 89
imp 4217 89
imp 945 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
+ 3930 3669
= 174 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 985
all 4232
all 4233
s 3705
* 4235 5
s 4236
= 527 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 132
= 17 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
imp 4250 89
imp 4234 4251
imp 4252 89
imp 4253 89
imp 945 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 1979
imp 4263 89
imp 4264 89
imp 4226 4265
imp 4266 89
imp 4267 89
imp 4190 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4188 4282
imp 4283 89
imp 4183 4284
imp 4285 89
+ 2669 1
= 4287 1938
imp 4288 89
all 4289
imp 4290 89
imp 4291 712
= 4147 2343
imp 4293 89
all 4294
imp 4295 89
+ 2562 117
= 4297 2841
= 989 4237
imp 4299 89
all 4300
imp 4301 89
+ 4242 297
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4302 4308
imp 4309 89
imp 4310 89
imp 4234 4311
imp 4312 89
imp 4313 89
imp 945 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
= 527 3940
imp 4323 89
all 4324
imp 4325 89
+ 3945 132
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 4334 89
imp 3937 4335
imp 4336 89
imp 4337 89
imp 945 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 1851
imp 4347 89
imp 4348 89
imp 4322 4349
imp 4350 89
imp 4351 89
imp 4298 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4296 4366
imp 4367 89
imp 4292 4368
imp 4369 89
= 4178 1938
imp 4371 89
all 4372
imp 4373 89
imp 4374 2093
= 4147 1902
imp 4376 89
all 4377
imp 4378 89
= 4297 2805
imp 4346 2105
imp 4381 89
imp 4382 89
imp 4226 4383
imp 4384 89
imp 4385 89
imp 4380 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4379 4400
imp 4401 89
imp 4375 4402
imp 4403 89
+ 1772 17
= 4405 1938
imp 4379 4406
+ 1902 1
= 4408 1938
imp 4409 89
all 4410
imp 4411 89
imp 4412 407
imp 4413 89
imp 4407 4414
imp 4415 89
+ 1772 5
= 4417 2260
imp 4296 4418
= 4184 1938
imp 4420 89
all 4421
imp 4422 89
imp 4423 431
imp 4424 89
imp 4419 4425
imp 4426 89
imp 4427 2155
imp 4416 4428
imp 4404 4429
imp 4370 4430
imp 4286 4431
all 4432
all 4433
all 4434
all 4435
all 4436
= 8 2341
imp 4438 89
all 4439
imp 4440 89
+ 2813 1
= 4442 2252
imp 4443 89
all 4444
imp 4445 89
imp 4446 1893
+ 2252 1
= 4448 2216
imp 4449 89
all 4450
imp 4451 89
+ 3139 117
= 4453 3103
v n26
= 174 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 985
all 4460
all 4461
s 3930
* 4463 5
s 4464
= 989 4465
imp 4466 89
all 4467
imp 4468 89
* 1 4465
+ 4470 297
= 17 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4469 4476
imp 4477 89
imp 4478 89
imp 4462 4479
imp 4480 89
imp 4481 89
imp 945 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
+ 4191 3930
= 174 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 985
all 4496
all 4497
s 3966
* 4499 5
s 4500
= 527 4501
imp 4502 89
all 4503
imp 4504 89
* 1 4501
+ 4506 132
= 17 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4505 4512
imp 4513 89
imp 4514 89
imp 4498 4515
imp 4516 89
imp 4517 89
imp 945 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 1979
imp 4527 89
imp 4528 89
imp 4490 4529
imp 4530 89
imp 4531 89
imp 4454 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4452 4546
imp 4547 89
imp 4447 4548
imp 4549 89
+ 2849 1
= 4551 1364
imp 4552 89
all 4553
imp 4554 89
imp 4555 712
= 2010 2252
imp 4557 89
all 4558
imp 4559 89
= 2015 3139
= 989 4501
imp 4562 89
all 4563
imp 4564 89
+ 4506 297
= 17 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
imp 4573 89
imp 4498 4574
imp 4575 89
imp 4576 89
imp 945 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 2067
imp 4586 89
imp 4587 89
imp 4561 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4560 4602
imp 4603 89
imp 4556 4604
imp 4605 89
= 4442 1364
imp 4607 89
all 4608
imp 4609 89
imp 4610 2093
= 2010 2216
imp 4612 89
all 4613
imp 4614 89
= 2015 3103
imp 4490 2108
imp 4617 89
imp 4618 89
imp 4616 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4615 4633
imp 4634 89
imp 4611 4635
imp 4636 89
= 2130 1902
imp 4615 4638
+ 2216 1
= 4640 1364
imp 4641 89
all 4642
imp 4643 89
imp 4644 407
imp 4645 89
imp 4639 4646
imp 4647 89
= 2142 2343
imp 4560 4649
= 4448 1364
imp 4651 89
all 4652
imp 4653 89
imp 4654 431
imp 4655 89
imp 4650 4656
imp 4657 89
imp 4658 2155
imp 4648 4659
imp 4637 4660
imp 4606 4661
imp 4550 4662
all 4663
all 4664
all 4665
all 4666
all 4667
all 4668
imp 4441 4669
+ 3111 1
= 4671 1027
imp 4672 89
all 4673
imp 4674 89
imp 4675 1893
= 1895 2562
imp 4677 89
all 4678
imp 4679 89
= 1900 3401
v n27
= 174 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 985
all 4687
all 4688
s 4191
* 4690 5
s 4691
= 989 4692
imp 4693 89
all 4694
imp 4695 89
* 1 4692
+ 4697 297
= 17 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4696 4703
imp 4704 89
imp 4705 89
imp 4689 4706
imp 4707 89
imp 4708 89
imp 945 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 1982
imp 4718 89
imp 4719 89
imp 4681 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4680 4734
imp 4735 89
imp 4676 4736
imp 4737 89
= 4671 1364
imp 4739 89
all 4740
imp 4741 89
imp 4742 2093
= 2010 2562
imp 4744 89
all 4745
imp 4746 89
= 2015 3401
imp 4717 2108
imp 4749 89
imp 4750 89
imp 4748 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4747 4765
imp 4766 89
imp 4743 4767
imp 4768 89
= 2130 2216
imp 4747 4770
+ 2562 1
= 4772 1364
imp 4773 89
all 4774
imp 4775 89
imp 4776 407
imp 4777 89
imp 4771 4778
imp 4779 89
imp 4780 2156
imp 4769 4781
imp 2088 4782
imp 4738 4783
all 4784
all 4785
all 4786
all 4787
all 4788
all 4789
imp 209 4790
all 4791
spec 2169 1019 2416
spec 4792 2202 4793
spec 4670 990 4794
spec 2520 1027 2416
refl 2202
law 4797
mp 2523 4796 4798
intro 4799
mp 2522 4795 4800
spec 4437 5 4801
spec 4177 17 4802
spec 3916 748 4803
spec 3655 1364 4804
spec 3387 1027 4805
spec 3089 1 4806
mp 2791 4807 2416
mp 2726 4808 2416
mp 2651 4809 2416
mp 2551 4810 2416
imp 2911 2519
imp 3043 196
imp 4813 89
imp 4812 4814
imp 4815 89
imp 4816 89
all 4817
= 25 2213
imp 4819 89
all 4820
imp 4821 89
imp 4822 4438
= 3096 17
imp 4824 89
all 4825
imp 4826 89
imp 4827 196
imp 4828 89
imp 4823 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
spec 2179 2202 2416
spec 4834 990 4835
imp 3209 2908
imp 3342 196
imp 4838 89
imp 4837 4839
imp 4840 89
= 1 1019
imp 4841 4842
= 3327 3883
imp 4844 89
all 4845
imp 4846 89
= 3029 3634
imp 4847 4848
+ 3883 1
= 4850 1780
imp 4851 89
all 4852
imp 4853 89
imp 4854 196
imp 4855 89
imp 4849 4856
imp 4857 89
imp 4858 463
all 4859
spec 2198 1019 2416
spec 4860 990 4861
spec 4843 1 4862
mp 4816 4863 2416
subst 4841 1 990 4864 2416
mp 3048 2416 4865
intro 4866
gen 4867
mp 4818 4836 4868
intro 4869
dne 4870
mp 2534 4811 4871
mp 2479 4872 2416
subst 2502 751 2496 2516 4873
* 1 117
= 4875 2501
= 1 132
= 2518 236
imp 4878 89
all 4879
imp 4880 89
= 1019 236
imp 4882 89
all 4883
imp 4884 89
imp 4885 2483
imp 2483 4885
imp 4887 89
imp 4886 4888
imp 4889 89
imp 4881 4890
imp 4890 4881
imp 4892 89
imp 4891 4893
= 3336 236
imp 4895 89
all 4896
imp 4897 89
= 946 236
imp 4899 89
all 4900
imp 4901 89
imp 4902 240
imp 240 4902
imp 4904 89
imp 4903 4905
imp 4906 89
imp 4898 4907
imp 4907 4898
imp 4909 89
imp 4908 4910
imp 4911 89
spec 917 990 2416
spec 4912 1027 4913
mp 4892 2416 2416
intro 4915
intro 4916
mp 4894 4914 4917
intro 4918
dne 4919
mp 4885 2416 2416
intro 4921
dne 4922
intro 4923
mp 4886 2416 4924
mp 2483 2416 2416
intro 4926
dne 4927
intro 4928
mp 4887 4925 4929
intro 4930
mp 4890 4920 4931
mp 4881 2416 4932
refl 117
law 4934
subst 4877 117 5 4933 4935
refl 2500
law 4937
subst 4876 5 117 4936 4938
subst 2499 2500 2496 4874 4939
subst 2498 495 2496 4940 2416
mp 2497 2416 4941
intro 4942
= 0 2503
subst 2506 132 0 4926 2509
* 1364 0
= 1 4946
* 748 0
mul0 748
law 4949
refl 4948
law 4951
subst 4947 4948 0 4950 4952
subst 4944 0 132 4945 4953
= 4875 0
imp 4881 89
mp 4891 2416 2416
intro 4957
intro 4958
mp 4894 4914 4959
intro 4960
dne 4961
mp 4881 4962 2416
mp 4887 2416 2416
intro 4964
intro 4965
mp 4889 4963 4966
intro 4967
dne 4968
mp 2483 4969 2416
mp 4885 2416 4970
intro 4971
mp 4956 2416 4972
subst 4877 117 0 4973 4935
spec 49 17 2416
subst 4955 0 117 4974 4975
subst 2499 0 2496 4954 4976
subst 2498 495 2496 4977 2416
mp 2497 2416 4978
intro 4979
mp 2484 4943 4980
intro 4981
dne 4982
intro 4983
mp 2487 2416 2416
intro 4985
intro 4986
mp 2489 2416 4987
intro 4988
dne 4989
mp 2487 4984 4990
intro 4991
mp 2486 2416 2416
intro 4993
intro 4994
mp 2489 2416 4995
intro 4996
dne 4997
mp 2486 4992 4998
intro 4999
mp 2490 2416 2416
intro 5001
intro 5002
mp 2492 2416 5003
intro 5004
dne 5005
mp 2490 5000 5006
intro 5007
mp 2479 2416 2416
intro 5009
intro 5010
mp 2492 2416 5011
intro 5012
dne 5013
mp 2479 5008 5014
intro 5015
mp 2493 5016 2416
mp 2497 2416 5017
intro 5018
gen 5019
mp 2495 2416 5020
intro 5021
dne 5022
intro 5023
mp 2319 2416 2416
intro 5025
intro 5026
mp 2321 2416 5027
intro 5028
dne 5029
mp 2319 5024 5030
intro 5031
mp 2317 2416 2416
intro 5033
intro 5034
mp 2321 2416 5035
intro 5036
dne 5037
mp 2317 5032 5038
intro 5039
mp 2322 2416 2416
intro 5041
intro 5042
mp 2324 2416 5043
intro 5044
dne 5045
mp 2322 5040 5046
intro 5047
mp 2312 2416 2416
intro 5049
intro 5050
mp 2324 2416 5051
intro 5052
dne 5053
mp 2312 5048 5054
intro 5055
mp 2325 5056 2416
mp 2420 2416 5057
intro 5058
gen 5059
mp 2327 2416 5060
intro 5061
dne 5062
intro 5063
mp 2404 2416 2416
intro 5065
intro 5066
mp 2406 2416 5067
intro 5068
dne 5069
mp 2404 5064 5070
intro 5071
mp 2403 2416 2416
intro 5073
intro 5074
mp 2406 2416 5075
intro 5076
dne 5077
mp 2403 5072 5078
intro 5079
mp 2407 2416 2416
intro 5081
intro 5082
mp 2409 2416 5083
intro 5084
dne 5085
mp 2407 5080 5086
intro 5087
mp 2328 2416 2416
intro 5089
intro 5090
mp 2409 2416 5091
intro 5092
dne 5093
mp 2328 5088 5094
intro 5095
mp 2410 5096 2416
mp 2418 2416 5097
intro 5098
gen 5099
mp 2412 2416 5100
intro 5101
dne 5102
mp 2417 2416 5103
intro 5104
gen 5105
mp 2415 2416 5106
intro 5107
dne 5108
intro 5109
intro 5110
intro 5111
intro 5112
intro 5113
gen 5114
gen 5115
gen 5116
gen 5117
gen 5118
gen 5119
gen 5120
intro 5121
= 13 42
= 5 17
imp 5123 5124
spec 46 1 2416
spec 45 5 5126
spec 5125 17 5127
mp 2186 2416 2416
intro 5129
intro 5130
mp 2194 2416 5131
intro 5132
dne 5133
= 18 18
spec 2182 5 2416
refl 18
law 5137
mp 5135 5136 5138
intro 5139
mp 2184 5134 5140
mp 2185 5128 5141
intro 5142
gen 5143
gen 5144
gen 5145
mp 2199 5122 5146
intro 5147
imp 1176 1168
spec 211 5 2416
spec 5149 1 5150
mp 205 5151 2416
= 118 132
imp 5153 89
all 5154
imp 5155 89
imp 5156 924
imp 137 196
imp 5158 89
imp 5157 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
spec 5162 1 2416
intro 2416
mp 2171 2416 5166
mp 122 2416 2416
intro 5168
dne 5169
intro 5170
mp 2172 5167 5171
intro 5172
mp 2175 5165 5173
intro 5174
mp 5164 2416 5175
intro 5176
gen 5177
mp 208 5152 5178
intro 5179
dne 5180
mp 2178 2416 5181
intro 5182
+ 1 0
= 5184 5
imp 209 5185
= 0 0
imp 113 5187
imp 5188 89
imp 5186 5189
imp 5190 89
spec 2176 0 2416
+ 5 0
= 5193 1
spec 219 1 2416
spec 218 5 5195
mp 209 5196 2416
mp 113 5197 2416
add0 1
law 5199
subst 5194 1 5 5198 5200
intro 5201
mp 5186 2416 5202
refl 0
law 5204
intro 5205
mp 5188 5203 5206
intro 5207
mp 5191 5192 5208
intro 5209
mp 2178 2416 5210
intro 5211
mp 205 5183 5212
intro 5213
dne 5214
gen 5215
gen 5216
mp 2180 5148 5217
intro 5218
imp 1899 89
imp 2092 89
* 1 297
= 5222 331
= 1 748
= 2201 990
imp 5225 89
all 5226
imp 5227 89
imp 5228 196
= 2133 1019
imp 5230 89
all 5231
imp 5232 89
= 2430 1780
imp 2251 2458
imp 5235 89
imp 5236 89
imp 5234 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5233 5251
imp 5252 89
imp 5229 5253
imp 5254 89
imp 5255 196
imp 5228 5256
= 2553 17
imp 5258 89
all 5259
imp 5260 89
imp 5261 196
= 25 946
imp 5263 89
all 5264
imp 5265 89
= 928 1809
imp 2597 1099
imp 5268 89
imp 5269 89
imp 5267 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5266 5284
imp 5285 89
imp 5262 5286
imp 5287 89
imp 5288 196
imp 5261 5289
all 5290
spec 1124 1027 2416
spec 5291 1364 5292
spec 5257 297 5293
= 2133 5
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
= 7 990
imp 5300 89
all 5301
imp 5302 89
imp 5299 5303
spec 524 1364 2416
spec 5304 1027 5305
mp 5220 5306 2416
mp 1892 5294 5307
mp 2003 5308 2416
refl 297
law 5310
subst 5224 297 0 5309 5311
* 0 297
= 5313 333
= 527 117
imp 5315 89
all 5316
imp 5317 89
imp 5318 196
+ 748 117
= 5320 1364
= 174 1817
imp 5322 89
all 5323
imp 5324 89
imp 5325 985
all 5326
all 5327
* 2200 5
s 5329
= 989 5330
imp 5331 89
all 5332
imp 5333 89
* 1 5330
+ 5335 297
= 17 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5334 5341
imp 5342 89
imp 5343 89
imp 5328 5344
imp 5345 89
imp 5346 89
imp 945 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
= 527 993
imp 5356 89
all 5357
imp 5358 89
+ 998 132
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5359 5365
imp 5366 89
imp 5367 89
imp 988 5368
imp 5369 89
imp 5370 89
imp 945 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 1096
imp 5380 89
imp 5381 89
imp 5355 5382
imp 5383 89
imp 5384 89
imp 5321 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5156 5399
imp 5400 89
imp 5319 5401
imp 5402 89
imp 5403 196
imp 5318 5404
= 989 17
imp 5406 89
all 5407
imp 5408 89
imp 5409 196
= 25 297
imp 5411 89
all 5412
imp 5413 89
= 928 1027
= 174 1780
imp 5416 89
all 5417
imp 5418 89
imp 5419 985
all 5420
all 5421
* 2552 5
s 5423
= 989 5424
imp 5425 89
all 5426
imp 5427 89
* 1 5424
+ 5429 297
= 17 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
imp 5437 89
imp 5422 5438
imp 5439 89
imp 5440 89
imp 945 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 1099
imp 5450 89
imp 5451 89
imp 5415 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5414 5466
imp 5467 89
imp 5410 5468
imp 5469 89
imp 5470 196
imp 5409 5471
all 5472
spec 1124 17 2416
spec 5473 5 5474
spec 5405 1 5475
imp 927 89
imp 1176 392
spec 524 5 2416
spec 5478 17 5479
= 1888 990
imp 5481 89
all 5482
imp 5483 89
spec 186 1027 2416
= 2201 5
imp 5486 89
all 5487
imp 5488 89
imp 5298 5489
imp 5228 5490
= 2553 5
imp 5492 89
all 5493
imp 5494 89
imp 113 5495
imp 5261 5496
all 5497
spec 130 1028 2416
spec 5498 1364 5499
spec 5491 1027 5500
mp 1892 5501 2416
+ 1364 17
+ 5503 1
= 5504 990
imp 5505 89
all 5506
imp 5507 89
= 1895 5503
imp 5509 89
all 5510
imp 5511 89
+ 1027 117
= 2133 5513
imp 5514 89
all 5515
imp 5516 89
+ 5513 1
= 5518 5
imp 5519 89
all 5520
imp 5521 89
imp 5522 5298
imp 5517 5523
= 2517 17
imp 5525 89
all 5526
imp 5527 89
= 2517 5
imp 5529 89
all 5530
imp 5531 89
imp 113 5532
imp 5528 5533
all 5534
spec 130 1364 2416
spec 5535 2142 5536
spec 5524 1027 5537
= 1364 2142
= 1027 1
imp 5540 5298
spec 115 1364 2416
spec 5541 2142 5542
= 1 5503
mp 2144 2416 2416
intro 5545
intro 5546
mp 2151 2416 5547
intro 5548
dne 5549
mp 2014 5550 2416
refl 2142
law 5552
subst 5544 2142 1364 5551 5553
mp 5539 5543 5554
mp 5512 5538 5555
+ 1364 117
+ 5557 1
= 5558 990
imp 5559 89
all 5560
imp 5561 89
= 5504 5557
imp 5563 89
all 5564
imp 5565 89
+ 1027 132
= 5518 5567
imp 5568 89
all 5569
imp 5570 89
+ 5567 1
= 5572 5
imp 5573 89
all 5574
imp 5575 89
imp 5576 5522
imp 5571 5577
+ 990 132
+ 5579 1
= 5580 17
imp 5581 89
all 5582
imp 5583 89
= 5580 5
imp 5585 89
all 5586
imp 5587 89
imp 113 5588
imp 5584 5589
all 5590
spec 130 2142 2416
spec 5591 2130 5592
spec 5578 1027 5593
= 2010 1364
imp 5595 89
all 5596
imp 5597 89
= 1895 1027
imp 5599 89
all 5600
imp 5601 89
+ 1027 5
= 5518 5603
imp 5604 89
all 5605
imp 5606 89
imp 126 5607
imp 5602 5608
= 2133 990
imp 5610 89
all 5611
imp 5612 89
+ 990 17
+ 5614 1
+ 990 5
= 5615 5616
imp 5617 89
all 5618
imp 5619 89
imp 113 5620
imp 5613 5621
all 5622
= 2517 117
imp 5624 89
all 5625
imp 5626 89
+ 1019 17
+ 5628 1
= 5629 140
imp 5630 89
all 5631
imp 5632 89
imp 113 5633
imp 5627 5634
all 5635
all 5636
spec 149 748 2416
spec 5637 748 5638
spec 5623 5 5639
spec 5609 17 5640
spec 97 748 2416
mp 5598 5641 5642
mp 927 5643 2416
mp 5566 5594 5644
= 5557 1
imp 5646 5576
spec 115 2130 2416
spec 5647 1027 5648
mp 2132 2416 2416
intro 5650
intro 5651
mp 2140 2416 5652
intro 5653
dne 5654
imp 5489 89
= 8 1019
imp 5657 89
all 5658
imp 5659 89
imp 5656 5660
spec 1128 1027 2416
spec 5661 748 5662
mp 5221 5663 2416
mp 2098 5655 5664
mp 2131 5649 5665
mp 5562 5645 5666
mp 5508 5556 5667
mp 1899 5502 5668
mp 5484 5485 5669
intro 5670
mp 5477 5480 5671
mp 922 5476 5672
mp 1120 5673 2416
subst 463 1 0 5674 2512
= 5313 1
* 117 0
* 132 0
= 1 5678
mul0 117
law 5680
refl 5677
law 5682
subst 5679 5677 0 5681 5683
spec 49 132 2416
subst 5676 0 5677 5684 5685
subst 5314 0 1 5675 5686
subst 5223 0 297 5312 5687
mp 2154 2416 5688
intro 5689
= 5313 64
= 2201 1027
imp 5692 89
all 5693
imp 5694 89
imp 5695 196
= 1895 1019
imp 5697 89
all 5698
imp 5699 89
= 1900 1780
imp 2251 2382
imp 5702 89
imp 5703 89
imp 5701 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5700 5718
imp 5719 89
imp 5696 5720
imp 5721 89
imp 5722 196
imp 5695 5723
spec 5291 748 5292
spec 5724 117 5725
mp 2092 5726 2416
mp 2129 5727 2416
subst 4877 117 0 5728 4935
= 1 695
spec 49 1 2416
refl 48
law 5732
subst 5730 48 0 5731 5733
subst 5676 0 48 5734 5685
subst 5691 0 117 5729 5735
subst 5223 0 297 5312 5736
mp 2154 2416 5737
intro 5738
mp 5221 5690 5739
intro 5740
dne 5741
intro 5742
mp 1892 5743 5307
mp 2154 2416 5744
intro 5745
* 748 297
= 5747 331
= 548 1783
imp 5749 89
all 5750
imp 5751 89
+ 1788 117
= 17 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5752 5758
imp 5759 89
imp 5760 89
imp 1779 5761
imp 5762 89
imp 5763 89
imp 945 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
spec 1629 990 2416
* 1364 748
* 297 17
= 5776 5777
* 1027 1364
* 748 117
= 5779 5780
* 990 1027
* 1364 132
= 5782 5783
= 548 5330
imp 5785 89
all 5786
imp 5787 89
+ 5335 117
= 17 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5788 5794
imp 5795 89
imp 5796 89
imp 5328 5797
imp 5798 89
imp 5799 89
imp 945 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
spec 1629 748 2416
* 1019 990
* 1027 297
= 5812 5813
* 946 1019
* 990 748
= 5815 5816
= 548 993
imp 5818 89
all 5819
imp 5820 89
+ 998 117
= 17 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5821 5827
imp 5828 89
imp 5829 89
imp 988 5830
imp 5831 89
imp 5832 89
imp 945 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
spec 1629 297 2416
* 1817 946
* 1019 1364
= 5845 5846
* 151 5
= 5848 198
imp 5849 89
all 5850
* 153 1
= 5852 0
imp 5853 89
spec 203 5852 2416
= 0 5852
= 358 5848
imp 5857 89
all 5858
imp 5859 89
= 0 1
imp 5861 89
imp 362 5862
spec 194 0 2416
spec 5863 5852 5864
= 358 151
imp 5866 89
all 5867
imp 5868 89
= 358 2419
imp 5870 89
all 5871
imp 5872 89
* 2419 5
= 358 5874
imp 5875 89
all 5876
imp 5877 89
imp 362 5878
imp 5873 5879
spec 1155 153 2416
spec 5880 1 5881
= 358 298
imp 5883 89
all 5884
imp 5885 89
imp 362 5886
imp 718 5887
spec 1155 117 2416
spec 5888 5 5889
+ 1063 1
= 5891 2226
imp 5892 89
all 5893
imp 5894 89
+ 2231 748
= 17 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
imp 5903 89
imp 2223 5904
imp 5905 89
imp 5906 89
imp 945 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
= 548 2572
imp 5916 89
all 5917
imp 5918 89
+ 2577 117
= 17 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5919 5925
imp 5926 89
imp 5927 89
imp 2569 5928
imp 5929 89
imp 5930 89
imp 945 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 362
spec 1727 1780 2416
spec 5940 117 5941
mp 5915 5942 2416
mp 1226 5890 5943
= 527 5424
imp 5945 89
all 5946
imp 5947 89
+ 5429 132
= 17 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5948 5954
imp 5955 89
imp 5956 89
imp 5422 5957
imp 5958 89
imp 5959 89
imp 945 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
= 548 1820
imp 5969 89
all 5970
imp 5971 89
+ 1825 117
= 17 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5972 5978
imp 5979 89
imp 5980 89
imp 1816 5981
imp 5982 89
imp 5983 89
imp 945 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 362
spec 1727 1027 2416
spec 5993 5 5994
mp 5968 5995 2416
mp 437 5944 5996
mp 5869 5882 5997
imp 5808 362
spec 1727 748 2416
spec 5999 1 6000
mp 5841 6001 2416
mp 362 5998 6002
mp 5860 5865 6003
= 1 5848
refl 5852
law 6006
subst 6005 5852 0 2416 6007
mp 5856 6004 6008
intro 6009
mp 5854 5855 6010
* 1780 1817
* 946 1027
= 6012 6013
* 6012 198
* 6013 198
= 6015 6016
* 1809 1780
* 6018 198
* 1817 990
* 6020 198
= 6019 6021
= 6018 6020
imp 6022 6023
* 1772 1809
* 6025 198
= 6026 226
= 6025 5
imp 6027 6028
all 6029
spec 234 6012 2416
spec 6030 6013 6031
spec 6024 1 6032
* 6018 1
* 6020 1
= 6034 6035
* 2419 17
* 6018 6037
= 6038 1
* 6013 5848
* 6020 6037
= 1 6041
= 6041 1
* 69 1027
* 132 6044
* 6045 946
* 495 990
* 297 6047
* 6048 1817
= 6049 1
* 553 946
= 5891 1783
imp 6052 89
all 6053
imp 6054 89
+ 1788 748
= 17 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6055 6061
imp 6062 89
imp 6063 89
imp 1779 6064
imp 6065 89
imp 6066 89
imp 945 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
= 1759 2572
imp 6076 89
all 6077
imp 6078 89
+ 2577 1364
= 17 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 6087 89
imp 2569 6088
imp 6089 89
imp 6090 89
imp 945 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
= 1888 3113
imp 6100 89
all 6101
imp 6102 89
+ 3118 990
= 17 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6103 6109
imp 6110 89
imp 6111 89
imp 3110 6112
imp 6113 89
imp 6114 89
imp 945 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
+ 1809 1019
= 6124 1938
= 4178 1772
imp 6126 89
all 6127
imp 6128 89
= 946 0
imp 6129 6130
= 3886 1902
imp 6132 89
all 6133
imp 6134 89
= 4036 2805
* 59 1772
= 6137 17
imp 6138 89
imp 1090 6139
imp 6140 89
imp 6141 89
imp 4085 6142
imp 6143 89
imp 6144 89
imp 4226 6145
imp 6146 89
imp 6147 89
imp 6136 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6135 6162
imp 6163 89
imp 6131 6164
imp 6165 89
= 4442 1938
imp 6167 89
all 6168
imp 6169 89
= 1817 0
imp 6170 6171
= 4147 2216
imp 6173 89
all 6174
imp 6175 89
= 4297 3103
* 59 1938
= 6178 17
imp 6179 89
imp 1090 6180
imp 6181 89
imp 6182 89
imp 4346 6183
imp 6184 89
imp 6185 89
imp 4490 6186
imp 6187 89
imp 6188 89
imp 6177 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6176 6203
imp 6204 89
imp 6172 6205
imp 6206 89
+ 1772 946
= 6208 1902
= 2201 3411
imp 6210 89
all 6211
imp 6212 89
+ 3416 1019
= 17 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6213 6219
imp 6220 89
imp 6221 89
imp 3408 6222
imp 6223 89
imp 6224 89
imp 945 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
= 2004 2815
imp 6234 89
all 6235
imp 6236 89
+ 2820 1027
= 17 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6237 6243
imp 6244 89
imp 6245 89
imp 2812 6246
imp 6247 89
imp 6248 89
imp 945 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
= 548 1948
imp 6258 89
all 6259
imp 6260 89
+ 1953 117
= 17 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
imp 6269 89
imp 1945 6270
imp 6271 89
imp 6272 89
imp 945 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
* 300 1817
= 6282 1364
imp 6281 6283
imp 6257 6284
imp 6233 6285
imp 6209 6286
imp 6207 6287
= 4671 1902
imp 6289 89
all 6290
imp 6291 89
= 1780 0
imp 6292 6293
= 4408 2562
imp 6295 89
all 6296
imp 6297 89
+ 2805 117
= 6299 3401
= 527 4201
imp 6301 89
all 6302
imp 6303 89
+ 4206 132
= 17 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 6304 6310
imp 6311 89
imp 6312 89
imp 4198 6313
imp 6314 89
imp 6315 89
imp 945 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
* 59 1902
= 6325 17
imp 6326 89
imp 1090 6327
imp 6328 89
imp 6329 89
imp 6324 6330
imp 6331 89
imp 6332 89
imp 4717 6333
imp 6334 89
imp 6335 89
imp 6300 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6298 6350
imp 6351 89
imp 6294 6352
imp 6353 89
+ 1938 1817
= 6355 2216
= 2553 3679
imp 6357 89
all 6358
imp 6359 89
+ 3684 946
= 17 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6360 6366
imp 6367 89
imp 6368 89
imp 3676 6369
imp 6370 89
imp 6371 89
imp 945 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
= 548 1912
imp 6381 89
all 6382
imp 6383 89
+ 1917 117
= 17 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6384 6390
imp 6391 89
imp 6392 89
imp 1909 6393
imp 6394 89
imp 6395 89
imp 945 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
= 3592 1027
imp 6404 6405
imp 3557 6406
imp 6380 6407
imp 6356 6408
imp 6354 6409
all 6410
+ 3409 1
= 6412 2216
imp 6413 89
all 6414
imp 6415 89
= 1809 0
imp 6416 6417
= 4640 2805
imp 6419 89
all 6420
imp 6421 89
+ 3103 117
= 6423 3669
v n28
= 174 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 985
all 6430
all 6431
s 4455
* 6433 5
s 6434
= 989 6435
imp 6436 89
all 6437
imp 6438 89
* 1 6435
+ 6440 297
= 17 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6439 6446
imp 6447 89
imp 6448 89
imp 6432 6449
imp 6450 89
imp 6451 89
imp 945 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
= 527 4465
imp 6461 89
all 6462
imp 6463 89
+ 4470 132
= 17 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6464 6470
imp 6471 89
imp 6472 89
imp 4462 6473
imp 6474 89
imp 6475 89
imp 945 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
* 59 2216
= 6485 17
imp 6486 89
imp 1090 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
imp 6492 89
imp 6460 6493
imp 6494 89
imp 6495 89
imp 6424 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6422 6510
imp 6511 89
imp 6418 6512
imp 6513 89
+ 1902 1780
= 6515 2562
= 548 2226
imp 6517 89
all 6518
imp 6519 89
+ 2231 117
= 17 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6520 6526
imp 6527 89
imp 6528 89
imp 2223 6529
imp 6530 89
imp 6531 89
imp 945 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
* 59 1809
= 6541 17
imp 6540 6542
imp 3824 6543
imp 3965 6544
imp 6516 6545
imp 6514 6546
all 6547
all 6548
+ 3677 1
= 6550 2562
imp 6551 89
all 6552
imp 6553 89
= 1772 0
imp 6554 6555
= 4772 3103
imp 6557 89
all 6558
imp 6559 89
+ 3401 117
= 6561 3930
v n29
= 174 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 985
all 6568
all 6569
s 4682
* 6571 5
s 6572
= 989 6573
imp 6574 89
all 6575
imp 6576 89
* 1 6573
+ 6578 297
= 17 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6577 6584
imp 6585 89
imp 6586 89
imp 6570 6587
imp 6588 89
imp 6589 89
imp 945 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
= 527 4692
imp 6599 89
all 6600
imp 6601 89
+ 4697 132
= 17 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6602 6608
imp 6609 89
imp 6610 89
imp 4689 6611
imp 6612 89
imp 6613 89
imp 945 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
* 59 2562
= 6623 17
imp 6624 89
imp 1090 6625
imp 6626 89
imp 6627 89
imp 6622 6628
imp 6629 89
imp 6630 89
imp 6598 6631
imp 6632 89
imp 6633 89
imp 6562 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6560 6648
imp 6649 89
imp 6556 6650
imp 6651 89
imp 1090 6138
imp 4085 6653
imp 4226 6654
imp 6136 6655
imp 6652 6656
all 6657
all 6658
all 6659
+ 3938 1
= 6661 2805
imp 6662 89
all 6663
imp 6664 89
imp 6665 712
+ 2805 1
= 6667 3401
imp 6668 89
all 6669
imp 6670 89
+ 3669 117
= 6672 4191
v n30
= 174 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 985
all 6679
all 6680
s 6425
* 6682 5
s 6683
= 989 6684
imp 6685 89
all 6686
imp 6687 89
* 1 6684
+ 6689 297
= 17 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
imp 6697 89
imp 6681 6698
imp 6699 89
imp 6700 89
imp 945 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
= 527 6435
imp 6710 89
all 6711
imp 6712 89
+ 6440 132
= 17 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6713 6719
imp 6720 89
imp 6721 89
imp 6432 6722
imp 6723 89
imp 6724 89
imp 945 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 1851
imp 6734 89
imp 6735 89
imp 6709 6736
imp 6737 89
imp 6738 89
imp 6673 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6671 6753
imp 6754 89
imp 6666 6755
imp 6756 89
imp 4346 1876
imp 4490 6758
imp 6177 6759
imp 6757 6760
all 6761
all 6762
all 6763
all 6764
+ 4199 1
= 6766 748
imp 6767 89
all 6768
imp 6769 89
imp 6770 712
= 1765 3669
imp 6772 89
all 6773
imp 6774 89
= 1770 4455
v n31
= 174 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 985
all 6782
all 6783
s 6563
* 6785 5
s 6786
= 989 6787
imp 6788 89
all 6789
imp 6790 89
* 1 6787
+ 6792 297
= 17 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6791 6798
imp 6799 89
imp 6800 89
imp 6784 6801
imp 6802 89
imp 6803 89
imp 945 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 1854
imp 6813 89
imp 6814 89
imp 6776 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6775 6829
imp 6830 89
imp 6771 6831
imp 6832 89
= 928 3401
imp 4717 1877
imp 6834 6835
imp 6833 6836
all 6837
all 6838
all 6839
all 6840
all 6841
spec 1886 1938 2416
spec 6842 1809 6843
spec 6765 946 6844
spec 6660 1019 6845
spec 6549 748 6846
spec 6411 132 6847
spec 6288 117 6848
mp 6166 6849 2416
imp 6135 6125
= 4408 1772
imp 6852 89
all 6853
imp 6854 89
= 1019 0
imp 6855 6856
imp 6857 89
imp 6851 6858
mp 6851 2416 2416
intro 6860
intro 6861
mp 6859 2416 6862
intro 6863
dne 6864
= 4408 5
imp 6866 89
all 6867
imp 6868 89
= 4147 5
imp 6870 89
all 6871
imp 6872 89
imp 6869 6873
imp 4379 6874
= 4408 17
imp 6876 89
all 6877
imp 6878 89
imp 113 6869
imp 6879 6880
all 6881
spec 130 1809 2416
spec 6882 1772 6883
spec 6875 1938 6884
mp 4118 6885 2416
mp 4379 6886 2416
mp 6135 6865 6887
mp 6125 6850 6888
mp 6123 6889 2416
mp 6099 6890 2416
mp 6075 6891 2416
= 6049 6282
= 527 5330
imp 6894 89
all 6895
imp 6896 89
+ 5335 132
= 17 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6897 6903
imp 6904 89
imp 6905 89
imp 5328 6906
imp 6907 89
imp 6908 89
imp 945 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
= 989 1820
imp 6918 89
all 6919
imp 6920 89
+ 1825 297
= 17 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6921 6927
imp 6928 89
imp 6929 89
imp 1816 6930
imp 6931 89
imp 6932 89
imp 945 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 2557 2530
imp 2621 3299
imp 6943 89
imp 6944 89
imp 2597 6945
imp 6946 89
imp 6947 89
imp 2561 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 2538 6962
imp 6963 89
imp 6942 6964
imp 6965 89
imp 2989 3044
imp 2961 3597
imp 6968 89
imp 6969 89
imp 2840 6970
imp 6971 89
imp 6972 89
imp 2995 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 2994 6987
imp 6988 89
imp 6967 6989
imp 6990 89
= 1759 1948
imp 6992 89
all 6993
imp 6994 89
+ 1953 1364
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6995 7001
imp 7002 89
imp 7003 89
imp 1945 7004
imp 7005 89
imp 7006 89
imp 945 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
= 548 5424
imp 7016 89
all 7017
imp 7018 89
+ 5429 117
= 17 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7019 7025
imp 7026 89
imp 7027 89
imp 5422 7028
imp 7029 89
imp 7030 89
imp 945 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
* 258 990
= 7040 132
imp 7039 7041
imp 6075 7042
imp 7015 7043
imp 3027 7044
imp 6991 7045
imp 3287 6856
imp 6542 89
imp 1090 7048
imp 7049 89
imp 7050 89
imp 3259 7051
imp 7052 89
imp 7053 89
imp 3138 7054
imp 7055 89
imp 7056 89
imp 3293 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 3292 7071
imp 7072 89
imp 7047 7073
imp 7074 89
= 2004 1912
imp 7076 89
all 7077
imp 7078 89
+ 1917 1027
= 17 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7079 7085
imp 7086 89
imp 7087 89
imp 1909 7088
imp 7089 89
imp 7090 89
imp 945 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
= 2622 297
imp 5992 7100
imp 1973 7101
imp 7099 7102
imp 3325 7103
imp 7075 7104
all 7105
imp 3585 6130
imp 3557 6142
imp 7108 89
imp 7109 89
imp 3436 7110
imp 7111 89
imp 7112 89
imp 3591 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 3590 7127
imp 7128 89
imp 7107 7129
imp 7130 89
+ 1817 1019
= 7132 1780
imp 5772 2997
imp 2455 7134
imp 2251 7135
imp 7133 7136
imp 7131 7137
all 7138
all 7139
imp 3852 6171
imp 3824 6183
imp 7142 89
imp 7143 89
imp 3704 7144
imp 7145 89
imp 7146 89
imp 3858 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 3857 7161
imp 7162 89
imp 7141 7163
imp 7164 89
imp 1090 3295
imp 2621 7166
imp 2597 7167
imp 2561 7168
imp 7165 7169
all 7170
all 7171
all 7172
imp 4113 712
imp 3965 4088
imp 7175 89
imp 7176 89
imp 4119 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 4118 7191
imp 7192 89
imp 7174 7193
imp 7194 89
imp 2961 1876
imp 2840 7196
imp 2995 7197
imp 7195 7198
all 7199
all 7200
all 7201
all 7202
= 4178 748
imp 7204 89
all 7205
imp 7206 89
imp 7207 712
= 1765 1902
imp 7209 89
all 7210
imp 7211 89
= 1770 2805
imp 4226 1854
imp 7214 89
imp 7215 89
imp 7213 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7212 7230
imp 7231 89
imp 7208 7232
imp 7233 89
= 928 1938
imp 3138 1877
imp 7235 7236
imp 7234 7237
all 7238
all 7239
all 7240
all 7241
all 7242
spec 1886 1019 2416
spec 7243 990 7244
spec 7203 1027 7245
spec 7173 1364 7246
spec 7140 117 7247
spec 7106 17 7248
spec 7046 5 7249
mp 6966 7250 2416
= 1 946
+ 1809 2539
= 6124 7253
+ 1 946
+ 1 3026
= 7255 7256
= 946 3026
imp 7257 7258
+ 1 1817
= 7260 13
= 1817 5
imp 7261 7262
all 7263
spec 46 1019 2416
spec 7264 2539 7265
spec 7259 1809 7266
= 6208 1
= 1902 1
+ 1772 1364
+ 1 1027
+ 1772 3026
= 7271 7272
+ 1809 990
= 1 1938
+ 1772 1019
= 1 7276
= 7274 1772
imp 4118 7278
imp 4151 3044
imp 7280 89
imp 7279 7281
mp 7279 2416 2416
intro 7283
intro 7284
mp 7282 2416 7285
intro 7286
dne 7287
mp 4118 7288 2416
refl 7274
law 7290
subst 7277 7274 1772 7289 7291
refl 1772
law 7293
subst 7275 1772 7274 7292 7294
+ 7276 1027
= 7296 1
+ 990 1809
+ 1364 7298
= 1 7272
= 7272 1
+ 1364 990
+ 1809 7302
+ 1027 1019
+ 1772 7304
= 7305 1
+ 1364 7274
+ 1027 7276
= 7308 1895
+ 1 1772
= 3886 7310
spec 15 1809 2416
spec 7311 990 7312
refl 7307
law 7314
subst 7309 7274 7298 7313 7315
+ 1772 1895
+ 1027 3886
= 7317 7318
+ 1938 8
+ 5 4147
= 7320 7321
all 7322
spec 34 1809 2416
spec 7323 1364 7324
spec 7319 990 7325
subst 7306 7307 7299 7316 7326
= 7272 3886
+ 1 1019
= 2517 7329
spec 15 990 2416
spec 7330 1364 7331
refl 7253
law 7333
subst 7328 2539 7302 7332 7334
subst 7301 7303 7299 7327 7335
subst 7300 7253 7299 7336 7334
+ 7298 1364
+ 1019 1772
+ 7339 1027
= 7340 1
+ 1364 1809
+ 990 7342
+ 1019 1895
+ 1027 2517
= 7344 7345
+ 946 8
+ 5 2542
= 7347 7348
all 7349
spec 34 990 2416
spec 7350 1364 7351
spec 7346 1809 7352
+ 1809 1364
+ 990 7354
+ 1772 1027
+ 1019 7356
= 7357 2517
spec 7311 1364 7312
refl 7355
law 7360
subst 7358 7354 7342 7359 7361
+ 7339 1
+ 1019 3886
= 7363 7364
+ 3336 1
= 7366 7347
all 7367
spec 23 990 2416
spec 7368 1809 7369
spec 7365 1364 7370
subst 7341 7355 7343 7362 7371
subst 7341 7343 7299 7353 7372
= 7296 7271
+ 7274 1364
refl 7375
law 7376
subst 7374 7274 7298 7313 7377
subst 7297 7338 7299 7373 7378
subst 7297 7299 7253 7337 7379
subst 7273 7274 1772 7295 7380
+ 1938 1027
= 1 7382
refl 7270
law 7384
subst 7383 7270 1938 2416 7385
subst 7269 7270 7253 7381 7386
subst 7268 1938 7253 7387 6888
mp 7254 7267 7388
refl 1019
law 7390
subst 7252 1019 2539 7389 7391
mp 2540 7251 7392
mp 6075 7393 2416
mp 6941 7394 2416
mp 6917 7395 2416
refl 6046
law 7397
subst 6893 6044 117 7396 7398
subst 6050 6051 748 6892 7399
* 1027 946
* 132 7401
* 17 7402
* 5 7403
= 1 6049
* 132 1027
* 17 7406
* 5 7407
* 7408 946
* 297 990
* 117 7410
* 17 7411
* 7412 1817
= 7413 1
* 7407 946
* 5 7415
* 7411 1817
* 17 7417
= 7418 70
= 7417 1
* 7406 946
* 17 7421
* 7410 1817
* 117 7423
= 7424 258
* 7410 1
* 297 3646
= 7426 7427
* 749 1
* 748 59
= 7429 7430
all 7431
spec 86 132 2416
spec 7432 1027 7433
spec 7428 946 7434
refl 7422
law 7436
subst 7425 7421 7402 7435 7437
* 7411 1
* 117 7426
= 7439 7440
* 331 1
* 132 59
= 7442 7443
all 7444
spec 86 17 2416
spec 7445 7406 7446
spec 7441 946 7447
subst 7420 7422 7403 7438 7448
refl 7416
law 7450
subst 7419 7415 7403 7449 7451
* 7412 1
* 17 7439
= 7453 7454
* 117 59
= 5852 7456
all 7457
spec 86 5 2416
spec 7458 7407 7459
spec 7455 946 7460
subst 7414 7416 7404 7452 7461
* 1 1817
= 6049 7463
= 6048 1
* 17 1027
* 5 7466
* 132 7467
* 117 990
* 17 7469
* 297 7470
= 7471 1
* 132 7466
* 5 7473
* 297 7469
* 17 7475
= 7476 70
= 7475 1
* 17 132
* 7479 1027
* 117 297
* 7481 1
* 117 300
= 7482 7483
spec 7445 132 7446
spec 7484 1027 7485
* 151 1027
* 2419 990
* 1 990
= 7488 7489
= 300 5222
spec 66 132 2416
spec 7491 17 7492
refl 7487
law 7494
subst 7490 151 7479 7493 7495
= 1 7488
* 2419 1
* 297 258
= 7498 7499
spec 7432 17 7433
spec 7500 1027 7501
subst 7497 7487 7473 7502 7495
subst 7478 7487 7480 7496 7503
subst 7478 7480 7407 7486 7504
refl 7474
law 7506
subst 7477 7473 7407 7505 7507
* 5 132
* 7509 7466
* 17 297
* 7511 1
* 17 300
= 7512 7513
spec 7458 132 7459
spec 7514 7466 7515
* 331 7466
* 5777 7469
* 1 7469
= 7518 7519
spec 7491 5 7492
refl 7517
law 7522
subst 7520 331 7509 7521 7523
= 1 7518
* 5777 1
* 297 70
= 7526 7527
spec 7432 5 7433
spec 7528 7466 7529
subst 7525 7517 7468 7530 7523
subst 7472 7517 7510 7524 7531
subst 7472 7510 7474 7516 7532
subst 7472 7474 7408 7508 7533
= 6048 300
= 6047 1
* 2500 1027
* 2501 1
* 17 258
= 7538 7539
spec 7458 17 7459
spec 7540 1027 7541
= 6047 7489
= 258 4875
spec 66 17 2416
spec 7544 5 7545
refl 6044
law 7547
subst 7543 69 2500 7546 7548
subst 7536 7537 7467 7542 7549
refl 6045
law 7551
subst 7535 6044 7467 7550 7552
subst 7465 7468 7408 7534 7553
subst 7464 6045 7408 7554 7398
subst 6050 7409 7404 7462 7555
subst 7405 6046 7404 7556 7398
* 5 7479
* 7401 7558
* 990 1817
* 17 7481
* 7560 7561
= 7562 1
* 132 946
* 17 7564
* 5 7565
* 1027 7566
* 297 1817
* 117 7568
* 17 7569
* 990 7570
= 7571 1
* 1027 7565
* 5 7573
* 990 7569
* 17 7575
= 7576 70
= 7575 1
* 1027 7564
* 17 7579
* 990 7568
* 117 7581
= 7582 258
= 7581 1
* 1027 132
* 7585 946
* 990 297
* 7587 1817
= 7588 7463
= 3646 7489
spec 66 1027 2416
spec 7590 132 7591
refl 7586
law 7593
subst 7589 7585 7406 7592 7594
= 1 7588
* 7587 1
* 990 300
= 7597 7598
* 1019 5
* 7600 1
* 1019 59
= 7601 7602
all 7603
spec 86 1027 2416
spec 7604 132 7605
spec 7599 946 7606
subst 7596 7586 7579 7607 7594
subst 7584 7586 7421 7595 7608
subst 7584 7421 7402 7435 7609
refl 7580
law 7611
subst 7583 7579 7402 7610 7612
* 7466 7564
* 7469 1
* 117 3646
= 7615 7616
spec 7445 1027 7446
spec 7617 7564 7618
* 1027 17
* 7620 7564
* 990 117
* 7622 7568
* 1 7568
= 7623 7624
spec 7590 17 7591
refl 7621
law 7627
subst 7625 7620 7466 7626 7628
= 1 7623
* 7622 1
* 990 258
= 7631 7632
spec 7604 17 7605
spec 7633 7564 7634
subst 7630 7621 7573 7635 7628
subst 7578 7621 7614 7629 7636
subst 7578 7614 7580 7619 7637
subst 7578 7580 7403 7613 7638
refl 7574
law 7640
subst 7577 7573 7403 7639 7641
* 5 1027
* 7643 7565
* 17 990
* 7645 1
* 17 3646
= 7646 7647
spec 7458 1027 7459
spec 7648 7565 7649
* 1027 5
* 7651 7565
* 990 17
* 7653 7569
* 1 7569
= 7654 7655
spec 7590 5 7591
refl 7652
law 7658
subst 7656 7651 7643 7657 7659
= 1 7654
* 7653 1
* 990 70
= 7662 7663
spec 7604 5 7605
spec 7664 7565 7665
subst 7661 7652 7567 7666 7659
subst 7572 7652 7644 7660 7667
subst 7572 7644 7574 7650 7668
subst 7572 7574 7404 7642 7669
* 946 7558
* 1027 7671
* 1817 7561
* 990 7673
= 7674 3646
= 7673 1
* 946 7479
* 5 7677
* 1817 7481
* 17 7679
= 7680 70
= 7679 1
* 946 132
* 17 7683
* 1817 297
* 117 7685
= 7686 258
* 1817 1
= 7688 7463
spec 66 946 2416
spec 7689 132 7690
refl 7684
law 7692
subst 7687 7683 7564 7691 7693
* 17 946
* 7695 132
* 117 1817
* 7697 1
* 117 7688
= 7698 7699
spec 7445 946 7446
spec 7700 132 7701
* 946 17
* 7703 132
* 1817 117
* 7705 297
= 7706 5222
spec 7689 17 7690
refl 7704
law 7709
subst 7707 7703 7695 7708 7710
= 1 7706
* 7705 1
* 1817 258
= 7713 7714
* 1780 5
* 7716 1
* 1780 59
= 7717 7718
all 7719
spec 86 946 2416
spec 7720 17 7721
spec 7715 132 7722
subst 7712 7704 7677 7723 7710
subst 7682 7704 7696 7711 7724
subst 7682 7696 7684 7702 7725
subst 7682 7684 7565 7694 7726
refl 7678
law 7728
subst 7681 7677 7565 7727 7729
* 5 946
* 7731 7479
* 17 1817
* 7733 1
* 17 7688
= 7734 7735
spec 7458 946 7459
spec 7736 7479 7737
* 946 5
* 7739 7479
* 1817 17
* 7741 7481
* 1 7481
= 7742 7743
spec 7689 5 7690
refl 7740
law 7746
subst 7744 7739 7731 7745 7747
= 1 7742
* 7741 1
* 1817 70
= 7750 7751
spec 7720 5 7721
spec 7752 7479 7753
subst 7749 7740 7671 7754 7747
subst 7676 7740 7732 7748 7755
subst 7676 7732 7678 7738 7756
subst 7676 7678 7566 7730 7757
refl 7672
law 7759
subst 7675 7671 7566 7758 7760
* 7560 1
* 990 7688
= 7762 7763
spec 7604 946 7605
spec 7764 7558 7765
subst 7563 7672 7567 7761 7766
subst 7563 7567 7404 7670 7767
* 7401 5848
* 7560 6037
= 7770 7762
= 6037 1
* 7479 5
* 7481 17
= 7774 1
* 17 7509
* 117 7511
= 7777 1
* 2500 132
spec 7540 132 7541
* 69 132
* 495 297
= 7782 5222
refl 7781
law 7784
subst 7783 69 2500 7546 7785
= 1 7782
* 495 1
* 117 70
= 7788 7789
spec 7445 5 7446
spec 7790 132 7791
subst 7787 7781 7776 7792 7785
subst 7778 7781 7779 7786 7793
subst 7778 7779 7558 7780 7794
* 17 331
* 117 5777
= 7797 258
refl 7796
law 7799
subst 7798 331 7509 7521 7800
spec 7484 5 7485
subst 7775 7796 7776 7801 7802
subst 7775 7776 7558 7795 7803
* 1 17
= 6037 7805
refl 5848
law 7807
subst 7806 151 7479 7493 7808
subst 7772 7773 7558 7804 7809
refl 7769
law 7811
subst 7771 5848 7558 7810 7812
* 1 6037
= 6041 7814
spec 7689 1027 7690
refl 6040
law 7817
subst 7815 6013 7401 7816 7818
subst 6043 7769 7559 7813 7819
subst 6043 7559 7404 7768 7820
subst 6043 7404 6046 7557 7821
subst 6043 6046 748 7400 7822
subst 6042 6040 748 7823 7818
* 151 1817
* 7825 5
* 7826 1780
* 2419 1780
* 7828 17
* 7829 1809
= 7830 1
* 298 1780
= 7270 1938
imp 4374 6293
imp 4346 6330
imp 7835 89
imp 7836 89
imp 4226 7837
imp 7838 89
imp 7839 89
imp 4380 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 4379 7854
imp 7855 89
imp 7834 7856
imp 7857 89
= 4442 1902
imp 7859 89
all 7860
imp 7861 89
imp 7862 6417
= 4408 2216
imp 7864 89
all 7865
imp 7866 89
= 6299 3103
imp 6324 6490
imp 7869 89
imp 7870 89
imp 4490 7871
imp 7872 89
imp 7873 89
imp 7868 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7867 7888
imp 7889 89
imp 7863 7890
imp 7891 89
= 7382 1902
* 751 1809
= 7894 1364
imp 7039 7895
imp 6123 7896
imp 6233 7897
imp 7893 7898
imp 7892 7899
= 4671 2216
imp 7901 89
all 7902
imp 7903 89
imp 7904 6555
= 4640 2562
imp 7906 89
all 7907
imp 7908 89
= 6423 3401
imp 6484 6628
imp 7911 89
imp 7912 89
imp 4717 7913
imp 7914 89
imp 7915 89
imp 7910 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7909 7930
imp 7931 89
imp 7905 7932
imp 7933 89
+ 1902 990
= 7935 2216
= 6137 1027
imp 5992 7937
imp 3824 7938
imp 6380 7939
imp 7936 7940
imp 7934 7941
all 7942
= 6412 2562
imp 7944 89
all 7945
imp 7946 89
= 1938 0
imp 7947 7948
= 4772 2805
imp 7950 89
all 7951
imp 7952 89
= 6561 3669
* 59 2805
= 7955 17
imp 7956 89
imp 1090 7957
imp 7958 89
imp 7959 89
imp 6622 7960
imp 7961 89
imp 7962 89
imp 6460 7963
imp 7964 89
imp 7965 89
imp 7954 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7953 7980
imp 7981 89
imp 7949 7982
imp 7983 89
+ 2216 1019
= 7985 2562
imp 5772 6179
imp 4085 7987
imp 3965 7988
imp 7986 7989
imp 7984 7990
all 7991
all 7992
= 6550 2805
imp 7994 89
all 7995
imp 7996 89
= 1902 0
imp 7997 7998
= 6667 3103
imp 8000 89
all 8001
imp 8002 89
= 6672 3930
* 59 3103
= 8005 17
imp 8006 89
imp 1090 8007
imp 8008 89
imp 8009 89
imp 6733 8010
imp 8011 89
imp 8012 89
imp 6598 8013
imp 8014 89
imp 8015 89
imp 8004 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8003 8030
imp 8031 89
imp 7999 8032
imp 8033 89
imp 1090 6326
imp 4346 8035
imp 4226 8036
imp 4380 8037
imp 8034 8038
all 8039
all 8040
all 8041
= 6661 3103
imp 8043 89
all 8044
imp 8045 89
imp 8046 712
+ 3103 1
= 8048 3401
imp 8049 89
all 8050
imp 8051 89
+ 3930 117
= 8053 4191
= 527 6573
imp 8055 89
all 8056
imp 8057 89
+ 6578 132
= 17 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 8058 8064
imp 8065 89
imp 8066 89
imp 6570 8067
imp 8068 89
imp 8069 89
imp 945 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 1851
imp 8079 89
imp 8080 89
imp 6709 8081
imp 8082 89
imp 8083 89
imp 8054 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8052 8098
imp 8099 89
imp 8047 8100
imp 8101 89
imp 6324 1876
imp 4490 8103
imp 7868 8104
imp 8102 8105
all 8106
all 8107
all 8108
all 8109
spec 6842 1772 6843
spec 8110 1780 8111
spec 8042 1364 8112
spec 7993 748 8113
spec 7943 297 8114
spec 7900 5 8115
mp 7858 8116 2416
mp 7833 8117 2416
mp 6123 8118 2416
mp 6257 8119 2416
mp 6917 8120 2416
* 7805 1809
= 7830 8122
imp 4113 6171
imp 4085 6183
imp 8125 89
imp 8126 89
imp 3965 8127
imp 8128 89
imp 8129 89
imp 4119 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 4118 8144
imp 8145 89
imp 8124 8146
imp 8147 89
= 7276 1938
* 300 1780
= 8150 748
imp 5772 8151
imp 6257 8152
imp 6123 8153
imp 8149 8154
imp 7858 8155
+ 1938 946
= 8157 1902
= 6541 1364
imp 6281 8159
imp 3557 8160
imp 6233 8161
imp 8158 8162
imp 7892 8163
all 8164
+ 1902 1817
= 8166 2216
imp 6404 6138
imp 3824 8168
imp 3704 8169
imp 8167 8170
imp 7934 8171
all 8172
all 8173
imp 1090 6179
imp 4085 8175
imp 3965 8176
imp 4119 8177
imp 7984 8178
all 8179
all 8180
all 8181
imp 7997 712
imp 6598 6736
imp 8184 89
imp 8185 89
imp 8004 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8003 8200
imp 8201 89
imp 8183 8202
imp 8203 89
imp 4226 6758
imp 4380 8205
imp 8204 8206
all 8207
all 8208
all 8209
all 8210
= 6661 748
imp 8212 89
all 8213
imp 8214 89
imp 8215 712
= 1765 3401
imp 8217 89
all 8218
imp 8219 89
= 1770 4191
imp 6709 1854
imp 8222 89
imp 8223 89
imp 8221 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8220 8238
imp 8239 89
imp 8216 8240
imp 8241 89
= 928 3103
imp 4490 1877
imp 8243 8244
imp 8242 8245
all 8246
all 8247
all 8248
all 8249
all 8250
spec 1886 1772 2416
spec 8251 1809 8252
spec 8211 1817 8253
spec 8182 990 8254
spec 8174 297 8255
spec 8165 132 8256
spec 8156 17 8257
mp 8148 8258 2416
mp 7278 8259 7289
mp 6257 8260 2416
mp 6099 8261 2416
mp 6941 8262 2416
refl 7827
law 8264
subst 8123 7825 297 8263 8265
subst 7831 7832 748 8121 8266
* 1817 1780
* 132 8268
* 17 8269
* 5 8270
= 1 7830
* 132 1817
* 17 8273
* 5 8274
* 8275 1780
* 297 1780
* 117 8277
* 17 8278
* 8279 1809
= 8280 1
* 8274 1780
* 5 8282
* 8278 1809
* 17 8284
= 8285 70
= 8284 1
* 8273 1780
* 17 8288
* 8277 1809
* 117 8290
= 8291 258
* 8277 1
* 1780 1
* 297 8294
= 8293 8295
spec 7432 1817 7433
spec 8296 1780 8297
refl 8289
law 8299
subst 8292 8288 8269 8298 8300
* 8278 1
* 117 8293
= 8302 8303
spec 7445 8273 7446
spec 8304 1780 8305
subst 8287 8289 8270 8301 8306
refl 8283
law 8308
subst 8286 8282 8270 8307 8309
* 8279 1
* 17 8302
= 8311 8312
spec 7458 8274 7459
spec 8313 1780 8314
subst 8281 8283 8271 8310 8315
* 1 1809
= 7830 8317
= 7829 1
* 8274 5
* 8278 17
= 8321 1
* 5 8273
* 17 8323
* 17 8277
* 117 8325
= 8326 1
* 2500 8273
spec 7540 8273 7541
* 69 8273
* 495 8277
* 1 8277
= 8331 8332
refl 8330
law 8334
subst 8333 69 2500 7546 8335
= 1 8331
spec 7790 8273 7791
subst 8337 8330 8324 8338 8335
subst 8327 8330 8328 8336 8339
subst 8327 8328 8275 8329 8340
* 8273 5
* 17 8342
* 8277 17
* 117 8344
= 8345 258
= 8344 1
* 5 1817
* 132 8348
* 17 1780
* 297 8350
= 8351 1
* 7509 1817
spec 7514 1817 7515
* 331 1817
* 5777 1780
* 1 1780
= 8356 8357
refl 8355
law 8359
subst 8358 331 7509 7521 8360
= 1 8356
spec 7528 1817 7529
subst 8362 8355 8349 8363 8360
subst 8352 8355 8353 8361 8364
subst 8352 8353 8323 8354 8365
* 1817 5
* 132 8367
* 1780 17
* 297 8369
= 8370 300
= 8294 8357
spec 66 1817 2416
spec 8372 5 8373
refl 8368
law 8375
subst 8371 8367 8348 8374 8376
spec 8296 5 8297
subst 8347 8368 8349 8377 8378
subst 8347 8349 8323 8366 8379
refl 8343
law 8381
subst 8346 8342 8323 8380 8382
spec 8304 5 8305
subst 8322 8343 8324 8383 8384
subst 8322 8324 8275 8341 8385
= 7829 7805
= 7828 1
* 7479 1817
spec 7484 1817 7485
= 7828 8357
refl 7825
law 8392
subst 8391 151 7479 7493 8393
subst 8388 8389 8274 8390 8394
refl 7826
law 8396
subst 8387 7825 8274 8395 8397
subst 8319 8320 8275 8386 8398
subst 8318 7826 8275 8399 8265
subst 7831 8276 8271 8316 8400
subst 8272 7827 8271 8401 8265
* 8268 7558
* 1780 1809
* 8404 7561
= 8405 1
* 132 1780
* 17 8407
* 5 8408
* 1817 8409
* 297 1809
* 117 8411
* 17 8412
* 1780 8413
= 8414 1
* 1817 8408
* 5 8416
* 1780 8412
* 17 8418
= 8419 70
= 8418 1
* 1817 8407
* 17 8422
* 1780 8411
* 117 8424
= 8425 258
= 8424 1
* 1817 132
* 8428 1780
* 1780 297
* 8430 1809
= 8431 8317
spec 8372 132 8373
refl 8429
law 8434
subst 8432 8428 8273 8433 8435
= 1 8431
* 8430 1
* 1780 300
= 8438 8439
* 1809 5
* 8441 1
* 1809 59
= 8442 8443
all 8444
spec 86 1817 2416
spec 8445 132 8446
spec 8440 1780 8447
subst 8437 8429 8422 8448 8435
subst 8427 8429 8288 8436 8449
subst 8427 8288 8269 8298 8450
refl 8423
law 8452
subst 8426 8422 8269 8451 8453
* 7733 8407
* 117 1780
* 8456 1
* 117 8294
= 8457 8458
spec 7445 1817 7446
spec 8459 8407 8460
* 7741 8407
* 1780 117
* 8463 8411
* 1 8411
= 8464 8465
spec 8372 17 8373
refl 8462
law 8468
subst 8466 7741 7733 8467 8469
= 1 8464
* 8463 1
* 1780 258
= 8472 8473
spec 8445 17 8446
spec 8474 8407 8475
subst 8471 8462 8416 8476 8469
subst 8421 8462 8455 8470 8477
subst 8421 8455 8423 8461 8478
subst 8421 8423 8270 8454 8479
refl 8417
law 8481
subst 8420 8416 8270 8480 8482
* 8348 8408
* 8350 1
* 17 8294
= 8485 8486
spec 7458 1817 7459
spec 8487 8408 8488
* 8367 8408
* 8369 8412
* 1 8412
= 8491 8492
refl 8490
law 8494
subst 8493 8367 8348 8374 8495
= 1 8491
* 8369 1
* 1780 70
= 8498 8499
spec 8445 5 8446
spec 8500 8408 8501
subst 8497 8490 8410 8502 8495
subst 8415 8490 8484 8496 8503
subst 8415 8484 8417 8489 8504
subst 8415 8417 8271 8483 8505
* 1780 7558
* 1817 8507
* 1809 7561
* 1780 8509
= 8510 8294
= 8509 1
* 1780 7479
* 5 8513
* 1809 7481
* 17 8515
= 8516 70
= 8515 1
* 1780 132
* 17 8519
* 1809 297
* 117 8521
= 8522 258
* 1809 1
= 8524 8317
spec 66 1780 2416
spec 8525 132 8526
refl 8520
law 8528
subst 8523 8519 8407 8527 8529
* 8350 132
* 117 1809
* 8532 1
* 117 8524
= 8533 8534
spec 7445 1780 7446
spec 8535 132 8536
* 8369 132
* 1809 117
* 8539 297
= 8540 5222
spec 8525 17 8526
refl 8538
law 8543
subst 8541 8369 8350 8542 8544
= 1 8540
* 8539 1
* 1809 258
= 8547 8548
* 1772 5
* 8550 1
* 1772 59
= 8551 8552
all 8553
spec 86 1780 2416
spec 8554 17 8555
spec 8549 132 8556
subst 8546 8538 8513 8557 8544
subst 8518 8538 8531 8545 8558
subst 8518 8531 8520 8537 8559
subst 8518 8520 8408 8530 8560
refl 8514
law 8562
subst 8517 8513 8408 8561 8563
* 5 1780
* 8565 7479
* 17 1809
* 8567 1
* 17 8524
= 8568 8569
spec 7458 1780 7459
spec 8570 7479 8571
* 7716 7479
* 1809 17
* 8574 7481
= 8575 7743
spec 8525 5 8526
refl 8573
law 8578
subst 8576 7716 8565 8577 8579
= 1 8575
* 8574 1
* 1809 70
= 8582 8583
spec 8554 5 8555
spec 8584 7479 8585
subst 8581 8573 8507 8586 8579
subst 8512 8573 8566 8580 8587
subst 8512 8566 8514 8572 8588
subst 8512 8514 8409 8564 8589
refl 8508
law 8591
subst 8511 8507 8409 8590 8592
* 8404 1
* 1780 8524
= 8594 8595
spec 8445 1780 8446
spec 8596 7558 8597
subst 8406 8508 8410 8593 8598
subst 8406 8410 8271 8506 8599
* 8268 5848
* 8404 6037
= 8602 8594
refl 8601
law 8604
subst 8603 5848 7558 7810 8605
= 6038 7814
spec 8525 1817 8526
* 6012 5848
refl 8609
law 8610
subst 8607 6012 8268 8608 8611
subst 6039 8601 8403 8606 8612
subst 6039 8403 8271 8600 8613
subst 6039 8271 7827 8402 8614
subst 6039 7827 748 8267 8615
subst 6039 748 6040 7824 8616
subst 6036 5848 198 2416 8617
mp 6017 6033 8618
mp 6014 2416 8619
intro 8620
gen 8621
mp 5851 6011 8622
intro 8623
dne 8624
mp 5847 2416 8625
intro 8626
gen 8627
mp 5843 5844 8628
intro 8629
dne 8630
mp 5817 2416 8631
intro 8632
gen 8633
mp 5810 5811 8634
intro 8635
dne 8636
mp 5814 2416 8637
intro 8638
gen 8639
mp 5810 5811 8640
intro 8641
dne 8642
mp 5784 2416 8643
intro 8644
gen 8645
mp 5774 5775 8646
intro 8647
dne 8648
mp 5781 2416 8649
intro 8650
gen 8651
mp 5774 5775 8652
intro 8653
dne 8654
mp 5778 2416 8655
intro 8656
gen 8657
mp 5774 5775 8658
intro 8659
dne 8660
mp 5748 2416 8661
intro 8662
gen 8663
mp 1898 2416 8664
intro 8665
dne 8666
mp 2154 2416 8667
intro 8668
mp 5220 5746 8669
intro 8670
dne 8671
intro 8672
intro 8673
intro 8674
intro 8675
intro 8676
intro 8677
gen 8678
gen 8679
gen 8680
gen 8681
gen 8682
gen 8683
intro 8684
gen 8685
gen 8686
gen 8687
mp 2170 5219 8688
intro 8689
mp 1872 2416 2416
intro 8691
intro 8692
mp 1874 2416 8693
intro 8694
dne 8695
spec 1767 117 2416
mp 929 8697 2416
intro 8698
mp 1769 8696 8699
* 69 297
= 8701 117
* 495 748
= 8703 132
* 553 1364
= 8705 297
* 2153 1027
= 8707 748
* 5747 990
= 8709 1
= 1 1364
= 1888 1783
imp 8712 89
all 8713
imp 8714 89
+ 1788 990
= 17 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8715 8721
imp 8722 89
imp 8723 89
imp 1779 8724
imp 8725 89
imp 8726 89
imp 945 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
= 2201 1948
imp 8736 89
all 8737
imp 8738 89
+ 1953 1019
= 17 8740
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8739 8745
imp 8746 89
imp 8747 89
imp 1945 8748
imp 8749 89
imp 8750 89
imp 945 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
= 1364 1
imp 6281 8760
imp 8759 8761
imp 6404 109
imp 2455 8763
all 8764
spec 1756 1019 2416
spec 8765 748 8766
spec 8762 17 8767
mp 8735 8768 2416
mp 1808 8769 2416
refl 748
law 8771
subst 8711 748 17 8770 8772
* 5222 990
= 8774 117
= 2004 1820
imp 8776 89
all 8777
imp 8778 89
+ 1825 1027
= 17 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8779 8785
imp 8786 89
imp 8787 89
imp 1816 8788
imp 8789 89
imp 8790 89
imp 945 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 5772 2498
imp 8735 8800
imp 6281 109
imp 1973 8802
all 8803
spec 1756 990 2416
spec 8804 297 8805
spec 8801 5 8806
mp 8799 8807 2416
mp 1845 8808 2416
subst 5224 297 5 8809 5311
* 70 990
= 8811 117
= 1759 5330
imp 8813 89
all 8814
imp 8815 89
+ 5335 1364
= 17 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8816 8822
imp 8823 89
imp 8824 89
imp 5328 8825
imp 8826 89
imp 8827 89
imp 945 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
= 2004 5424
imp 8837 89
all 8838
imp 8839 89
+ 5429 1027
= 17 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 8840 8846
imp 8847 89
imp 8848 89
imp 5422 8849
imp 8850 89
imp 8851 89
imp 945 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
= 297 1
imp 7039 8861
imp 8860 8862
imp 5992 109
imp 1845 8864
all 8865
spec 1756 1364 2416
spec 8866 132 8867
spec 8863 1 8868
mp 8836 8869 2416
imp 722 985
all 8871
all 8872
* 370 5
s 8874
= 527 8875
imp 8876 89
all 8877
imp 8878 89
* 1 8875
+ 8880 132
= 17 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8879 8886
imp 8887 89
imp 8888 89
imp 8873 8889
imp 8890 89
imp 8891 89
imp 945 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
= 1770 2539
+ 1 132
= 8902 7271
= 132 1027
imp 8903 8904
+ 1 297
= 8906 13
= 297 5
imp 8907 8908
all 8909
spec 46 117 2416
spec 8910 1364 8911
spec 8905 990 8912
+ 1019 132
= 8914 1
= 1 3026
refl 2539
law 8917
subst 8916 2539 1019 2416 8918
subst 8915 1019 2539 8919 2416
mp 8901 8913 8920
subst 8900 117 1364 8921 2416
mp 5808 8870 8922
subst 2506 132 1 8923 2509
subst 8812 1 132 8924 2416
subst 8775 5 297 8810 8925
subst 8710 17 748 8773 8926
intro 8927
mp 1847 2416 2416
intro 8929
intro 8930
mp 1849 2416 8931
intro 8932
dne 8933
mp 1847 8928 8934
intro 8935
mp 1090 2416 2416
intro 8937
intro 8938
mp 1849 2416 8939
intro 8940
dne 8941
mp 1090 8936 8942
intro 8943
mp 1850 2416 2416
intro 8945
intro 8946
mp 1852 2416 8947
intro 8948
dne 8949
mp 1850 8944 8950
intro 8951
mp 1845 2416 2416
intro 8953
intro 8954
mp 1852 2416 8955
intro 8956
dne 8957
mp 1845 8952 8958
intro 8959
mp 1853 2416 2416
intro 8961
intro 8962
mp 1855 2416 8963
intro 8964
dne 8965
mp 1853 8960 8966
intro 8967
mp 1808 2416 2416
intro 8969
intro 8970
mp 1855 2416 8971
intro 8972
dne 8973
mp 1808 8968 8974
intro 8975
mp 1856 2416 2416
intro 8977
intro 8978
mp 1858 2416 8979
intro 8980
dne 8981
mp 1856 8976 8982
intro 8983
mp 1771 2416 2416
intro 8985
intro 8986
mp 1858 2416 8987
intro 8988
dne 8989
mp 1771 8984 8990
intro 8991
mp 1859 8992 2416
mp 8708 2416 8993
intro 8994
gen 8995
mp 1861 2416 8996
intro 8997
dne 8998
mp 8706 2416 8999
intro 9000
gen 9001
mp 1864 2416 9002
intro 9003
dne 9004
mp 8704 2416 9005
intro 9006
gen 9007
mp 1867 2416 9008
intro 9009
dne 9010
mp 8702 2416 9011
intro 9012
gen 9013
mp 1870 8700 9014
intro 9015
dne 9016
intro 9017
intro 9018
intro 9019
intro 9020
intro 9021
gen 9022
gen 9023
gen 9024
gen 9025
gen 9026
gen 9027
gen 9028
mp 1887 8690 9029
intro 9030
= 174 1758
imp 9032 89
all 9033
imp 9034 89
imp 9035 985
all 9036
all 9037
s 528
* 9039 5
s 9040
= 527 9041
imp 9042 89
all 9043
imp 9044 89
* 1 9041
+ 9046 132
= 17 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9045 9052
imp 9053 89
imp 9054 89
imp 9038 9055
imp 9056 89
imp 9057 89
imp 945 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
= 548 9041
imp 9067 89
all 9068
imp 9069 89
+ 9046 117
= 17 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9070 9076
imp 9077 89
imp 9078 89
imp 9038 9079
imp 9080 89
imp 9081 89
imp 945 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 109
imp 9066 9091
all 9092
all 9093
imp 1756 9094
all 9095
= 527 932
imp 9097 89
all 9098
imp 9099 89
+ 937 132
= 17 9101
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 9100 9106
imp 9107 89
imp 9108 89
imp 1136 9109
imp 9110 89
imp 9111 89
imp 945 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 1654 109
imp 9120 9121
all 9122
all 9123
ind 1756
spec 1655 1 2416
mp 1654 9126 2416
subst 463 1 51 9127 2512
spec 1655 5 2416
mp 9120 9129 2416
subst 569 51 1 9128 9130
intro 9131
intro 9132
gen 9133
gen 9134
mp 9124 9125 9135
= 17 375
imp 9137 89
imp 1090 9138
imp 9139 89
imp 9140 89
all 9141
= 174 1028
imp 9143 89
all 9144
imp 9145 89
imp 9146 985
all 9147
all 9148
s 1063
* 9150 5
s 9151
= 548 9152
imp 9153 89
all 9154
imp 9155 89
* 1 9152
+ 9157 117
= 17 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9156 9163
imp 9164 89
imp 9165 89
imp 9149 9166
imp 9167 89
imp 9168 89
imp 945 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
= 174 990
imp 9178 89
all 9179
imp 9180 89
imp 9181 985
all 9182
all 9183
* 1758 5
s 9185
= 548 9186
imp 9187 89
all 9188
imp 9189 89
* 1 9186
+ 9191 117
= 17 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9190 9197
imp 9198 89
imp 9199 89
imp 9184 9200
imp 9201 89
imp 9202 89
imp 945 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
= 5 536
imp 9212 89
imp 9211 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9177 9218
spec 1724 17 2416
spec 9219 5 9220
mp 9066 9221 2416
= 17 536
imp 9223 89
imp 9211 9224
imp 9225 89
imp 9226 89
all 9227
= 527 9152
imp 9229 89
all 9230
imp 9231 89
+ 9157 132
= 17 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 9232 9238
imp 9239 89
imp 9240 89
imp 9149 9241
imp 9242 89
imp 9243 89
imp 945 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
= 174 991
imp 9253 89
all 9254
imp 9255 89
imp 9256 985
all 9257
all 9258
s 1758
* 9260 5
s 9261
= 548 9262
imp 9263 89
all 9264
imp 9265 89
* 1 9262
+ 9267 117
= 17 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 9266 9273
imp 9274 89
imp 9275 89
imp 9259 9276
imp 9277 89
imp 9278 89
imp 945 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
= 548 1030
imp 9288 89
all 9289
imp 9290 89
+ 1035 117
= 17 9292
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 9291 9297
imp 9298 89
imp 9299 89
imp 1026 9300
imp 9301 89
imp 9302 89
imp 945 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
* 528 1
= 5 9312
imp 9313 89
imp 9311 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 9287 9319
spec 1724 117 2416
spec 9320 5 9321
mp 9252 9322 2416
= 117 17
* 528 17
= 9325 1
mp 9223 2416 2416
intro 9327
intro 9328
mp 9225 2416 9329
intro 9330
dne 9331
refl 17
law 9333
subst 408 17 536 9332 9334
= 9325 9312
= 527 9186
imp 9337 89
all 9338
imp 9339 89
+ 9191 132
= 17 9341
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 9340 9346
imp 9347 89
imp 9348 89
imp 9184 9349
imp 9350 89
imp 9351 89
imp 945 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
= 989 1030
imp 9361 89
all 9362
imp 9363 89
+ 1035 297
= 17 9365
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 9364 9370
imp 9371 89
imp 9372 89
imp 1026 9373
imp 9374 89
imp 9375 89
imp 945 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9311 569
imp 9384 9385
imp 5841 109
imp 5379 9387
all 9388
spec 9389 5 2416
spec 9386 1 9390
= 117 533
imp 9392 89
imp 9360 9393
mp 9360 2416 2416
intro 9395
intro 9396
mp 9394 2416 9397
intro 9398
dne 9399
mp 9360 9391 9400
mp 9211 2416 2416
intro 9402
intro 9403
mp 9225 2416 9404
intro 9405
dne 9406
mp 9211 9401 9407
refl 533
law 9409
subst 9336 5 1 9408 9410
subst 9326 536 17 9335 9411
mp 9392 2416 2416
intro 9413
intro 9414
mp 9394 2416 9415
intro 9416
dne 9417
subst 2485 533 17 9412 9418
mp 9324 2416 9419
intro 9420
gen 9421
mp 9228 9323 9422
intro 9423
dne 9424
mp 37 2416 9425
intro 9426
gen 9427
mp 9142 9222 9428
intro 9429
dne 9430
intro 9431
intro 9432
gen 9433
gen 9434
intro 9435
gen 9436
mp 9096 9136 9437
mp 1757 9031 9438
intro 9439
imp 1680 362
all 9441
imp 1727 9442
all 9443
imp 1654 362
all 9445
ind 1727
spec 368 0 2416
subst 362 51 1 9128 9448
intro 9449
gen 9450
mp 9446 9447 9451
= 5 375
imp 9453 89
imp 1090 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9090 9459
spec 1724 5 2416
spec 9460 1 9461
mp 1680 9462 2416
refl 5
law 9464
subst 432 5 1715 2416 9465
= 358 370
imp 9467 89
all 9468
imp 9469 89
= 358 526
imp 9471 89
all 9472
imp 9473 89
= 358 533
imp 9475 89
all 9476
imp 9477 89
imp 362 9478
imp 9474 9479
spec 1155 173 2416
spec 9480 1 9481
spec 368 17 2416
mp 9470 9482 9483
imp 1090 362
spec 9485 1 2416
mp 1714 9486 2416
mp 362 9484 9487
subst 362 1715 5 9466 9488
intro 9489
mp 1716 2416 2416
intro 9491
intro 9492
mp 1718 2416 9493
intro 9494
dne 9495
mp 1716 9490 9496
intro 9497
mp 1714 2416 2416
intro 9499
intro 9500
mp 1718 2416 9501
intro 9502
dne 9503
mp 1714 9498 9504
intro 9505
mp 1719 9506 2416
mp 437 2416 9507
intro 9508
gen 9509
mp 1721 9463 9510
intro 9511
dne 9512
intro 9513
gen 9514
intro 9515
gen 9516
mp 9444 9452 9517
mp 1728 9440 9518
intro 9519
imp 9142 89
= 117 536
imp 9522 89
imp 9211 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
s 9325
= 7 9529
imp 9530 89
all 9531
imp 9532 89
* 1 9529
+ 9534 5
= 117 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9533 9540
imp 9541 89
imp 9542 89
all 9543
= 297 958
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
imp 956 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
all 9554
spec 1205 5 2416
spec 9555 1 9556
spec 1203 117 9557
= 132 9312
imp 9559 89
imp 9311 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
spec 9563 1 2416
= 132 938
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 936 9571
imp 9572 89
= 748 958
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 956 9578
imp 9579 89
= 748 977
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 975 9585
imp 9586 89
imp 9580 9587
imp 1059 9588
all 9589
all 9590
= 174 1065
imp 9592 89
all 9593
imp 9594 89
+ 1070 17
= 132 9596
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 9595 9601
imp 9602 89
imp 9603 89
imp 9591 9604
imp 9605 89
imp 9606 89
imp 9573 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
spec 9209 17 2416
* 51 17
s 9614
= 930 9615
imp 9616 89
all 9617
imp 9618 89
* 1 9615
+ 9620 51
= 117 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9619 9626
imp 9627 89
* 969 132
s 9629
= 968 9630
imp 9631 89
all 9632
imp 9633 89
* 1 9630
+ 9635 966
= 297 9636
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9634 9641
imp 9642 89
imp 1560 9643
imp 1684 9644
all 9645
all 9646
imp 9647 9543
imp 9648 89
imp 9649 89
imp 9628 9650
imp 9651 89
spec 9610 5 2416
mp 9628 2416 2416
= 548 1028
imp 9655 89
all 9656
imp 9657 89
= 7 1242
imp 9659 89
all 9660
imp 9661 89
* 1 1242
+ 9663 5
= 748 9664
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 9662 9669
imp 9670 89
+ 8875 1
s 370
* 9673 297
s 9674
= 9672 9675
imp 9676 89
all 9677
imp 9678 89
* 1 9675
+ 9680 8874
= 748 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9679 9686
imp 9687 89
imp 9671 9688
imp 9658 9689
* 969 748
s 9691
= 968 9692
imp 9693 89
all 9694
imp 9695 89
* 1 9692
+ 9697 966
= 1364 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9696 9703
imp 9704 89
imp 1373 9705
imp 9256 9706
all 9707
spec 9708 5 2416
spec 9690 1 9709
= 2010 1758
imp 9711 89
all 9712
imp 9713 89
= 548 1027
imp 9715 89
all 9716
imp 9717 89
= 1895 5
imp 9719 89
all 9720
imp 9721 89
= 548 5
imp 9723 89
all 9724
imp 9725 89
imp 9722 9726
imp 9718 9727
= 527 17
imp 9729 89
all 9730
imp 9731 89
= 527 5
imp 9733 89
all 9734
imp 9735 89
imp 113 9736
imp 9732 9737
all 9738
spec 130 6 2416
spec 9739 748 9740
spec 9728 1063 9741
mp 1684 9742 2416
spec 107 748 2416
mp 9714 9743 9744
mp 9035 9710 9745
mp 1560 9746 2416
intro 9747
intro 9748
gen 9749
gen 9750
mp 9647 2416 9751
mp 9542 9752 2416
intro 9753
mp 9649 9654 9754
intro 9755
mp 9652 9653 9756
intro 9757
mp 9612 9613 9758
intro 9759
mp 9211 2416 9760
+ 1689 1
* 9039 17
s 9763
= 9762 9764
imp 9765 89
all 9766
imp 9767 89
* 1 9764
+ 9769 1688
= 117 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9768 9775
imp 9776 89
= 527 9764
imp 9778 89
all 9779
imp 9780 89
+ 9769 132
= 117 9782
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 9781 9787
imp 9788 89
* 9150 117
s 9790
= 989 9791
imp 9792 89
all 9793
imp 9794 89
* 1 9791
+ 9796 297
= 132 9797
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 9795 9802
imp 9803 89
= 7 9791
imp 9805 89
all 9806
imp 9807 89
+ 9796 5
= 132 9809
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 9808 9814
imp 9815 89
imp 9816 2485
imp 9804 9817
* 9260 132
s 9819
= 174 9820
imp 9821 89
all 9822
imp 9823 89
* 1 9820
+ 9825 17
= 297 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9824 9831
imp 9832 89
= 7 9820
imp 9834 89
all 9835
imp 9836 89
+ 9825 5
= 297 9838
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
imp 9837 9843
imp 9844 89
imp 9845 109
imp 9833 9846
all 9847
= 174 1242
imp 9849 89
all 9850
imp 9851 89
+ 9663 17
= 748 9853
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 9852 9858
imp 9859 89
imp 9671 109
imp 9860 9861
all 9862
all 9863
= 1364 1316
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 1314 9869
imp 9870 89
= 1364 1437
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 1436 9876
imp 9877 89
imp 9878 109
imp 9871 9879
all 9880
all 9881
all 9882
spec 1450 17 2416
spec 9883 5 9884
spec 9864 526 9885
spec 9848 117 9886
spec 9818 536 9887
mp 9789 9888 2416
= 989 528
imp 9890 89
all 9891
imp 9892 89
= 5891 1063
imp 9894 89
all 9895
imp 9896 89
* 1063 117
s 9898
= 7 9899
imp 9900 89
all 9901
imp 9902 89
* 1 9899
+ 9904 5
= 132 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9903 9910
imp 9911 89
+ 1065 1
= 9913 9791
imp 9914 89
all 9915
imp 9916 89
+ 9796 1064
= 132 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 9917 9923
imp 9924 89
imp 9912 9925
imp 9897 9926
imp 9035 9644
all 9928
spec 9929 132 2416
spec 9927 1 9930
spec 97 526 2416
mp 9893 9931 9932
mp 9542 9933 2416
mp 9777 9889 9934
mp 9522 9761 9935
intro 9936
mp 9525 9566 9937
intro 9938
mp 9565 2416 9939
intro 9940
gen 9941
mp 9544 9558 9942
intro 9943
dne 9944
intro 9945
mp 1668 2416 2416
intro 9947
intro 9948
mp 1670 2416 9949
intro 9950
dne 9951
mp 1668 9946 9952
intro 9953
mp 1592 2416 2416
intro 9955
intro 9956
mp 1670 2416 9957
intro 9958
dne 9959
mp 1592 9954 9960
intro 9961
mp 1671 2416 2416
intro 9963
intro 9964
mp 1673 2416 9965
intro 9966
dne 9967
mp 1671 9962 9968
intro 9969
mp 945 2416 2416
intro 9971
intro 9972
mp 1673 2416 9973
intro 9974
dne 9975
mp 945 9970 9976
intro 9977
mp 1674 9978 2416
mp 9528 2416 9979
intro 9980
gen 9981
mp 1676 2416 9982
intro 9983
dne 9984
mp 9521 2416 9985
intro 9986
gen 9987
mp 1679 2416 9988
intro 9989
dne 9990
intro 9991
gen 9992
gen 9993
mp 1725 9520 9994
intro 9995
= 5 51
= 17 51
= 527 9615
imp 9999 89
all 10000
imp 10001 89
+ 9620 132
= 117 10003
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
imp 10002 10008
imp 10009 89
= 7 9615
imp 10011 89
all 10012
imp 10013 89
+ 9620 5
= 117 10015
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 10014 10020
imp 10021 89
= 117 1
imp 10022 10023
imp 10010 10024
* 51 117
s 10026
= 174 10027
imp 10028 89
all 10029
imp 10030 89
* 1 10027
+ 10032 17
= 132 10033
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
imp 10031 10038
imp 10039 89
= 7 10027
imp 10041 89
all 10042
imp 10043 89
+ 10032 5
= 132 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 10044 10050
imp 10051 89
imp 10052 109
imp 10040 10053
all 10054
= 748 1316
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 1314 10060
imp 10061 89
= 748 1437
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 1436 10067
imp 10068 89
imp 10069 109
imp 10062 10070
all 10071
all 10072
all 10073
spec 1450 5 2416
spec 10074 1 10075
spec 1448 0 10076
spec 10055 17 10077
spec 10025 51 10078
mp 1642 10079 2416
mp 945 10080 2416
intro 10081
mp 1642 2416 2416
intro 10083
intro 10084
mp 1644 2416 10085
intro 10086
dne 10087
mp 1642 10082 10088
intro 10089
mp 1136 2416 2416
intro 10091
intro 10092
mp 1644 2416 10093
intro 10094
dne 10095
mp 1136 10090 10096
intro 10097
mp 1645 2416 2416
intro 10099
intro 10100
mp 1647 2416 10101
intro 10102
dne 10103
mp 1645 10098 10104
intro 10105
mp 1647 2416 9973
intro 10107
dne 10108
mp 945 10106 10109
intro 10110
mp 1648 10111 2416
mp 9998 2416 10112
intro 10113
gen 10114
mp 1650 2416 10115
intro 10116
dne 10117
mp 9997 2416 10118
intro 10119
gen 10120
mp 1653 2416 10121
intro 10122
dne 10123
intro 10124
gen 10125
mp 1656 9996 10126
intro 10127
imp 1680 89
all 10129
imp 10130 89
imp 1629 10131
all 10132
imp 1654 89
all 10134
imp 10135 89
ind 1629
spec 10134 51 2416
mp 1148 10138 2416
intro 10139
mp 10136 10137 10140
imp 9090 89
all 10142
imp 10143 89
spec 10142 58 2416
* 528 117
s 10146
+ 10147 1
= 10148 9041
imp 10149 89
all 10150
imp 10151 89
+ 9046 10146
= 17 10153
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 10152 10158
imp 10159 89
imp 10160 89
imp 9038 10161
imp 10162 89
imp 10163 89
imp 945 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 1714 10172
spec 1625 5 2416
spec 10173 1 10174
mp 1585 10175 2416
mp 1623 10145 10176
intro 10177
mp 10144 2416 10178
intro 10179
gen 10180
mp 1628 2416 10181
intro 10182
dne 10183
intro 10184
gen 10185
mp 10133 10141 10186
mp 1630 10128 10187
intro 10188
* 528 132
s 10190
+ 10191 1
= 10192 9041
imp 10193 89
all 10194
imp 10195 89
+ 9046 10190
= 17 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
imp 10196 10202
imp 10203 89
imp 10204 89
imp 9038 10205
imp 10206 89
imp 10207 89
imp 945 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
* 1063 297
s 10217
+ 10218 1
= 10219 9152
imp 10220 89
all 10221
imp 10222 89
+ 9157 10217
= 17 10224
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10223 10229
imp 10230 89
imp 10231 89
imp 9149 10232
imp 10233 89
imp 10234 89
imp 945 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
= 7 1239
imp 10244 89
all 10245
imp 10246 89
* 1 1239
+ 10248 5
= 748 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10247 10254
imp 10255 89
imp 10256 965
imp 9146 10257
all 10258
all 10259
imp 10260 89
imp 10231 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 1373 965
imp 9256 10269
all 10270
all 10271
imp 10272 89
imp 9275 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
* 370 17
= 990 1510
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 1508 10287
imp 10288 89
imp 10289 965
imp 1502 10290
all 10291
all 10292
imp 10293 89
imp 1498 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
all 10302
all 10303
spec 1533 5 2416
spec 10304 1 10305
spec 1531 370 10306
spec 10281 10282 10307
* 1758 748
s 10309
+ 10310 1
= 10311 9262
imp 10312 89
all 10313
imp 10314 89
+ 9267 10309
= 17 10316
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 10315 10321
imp 10322 89
imp 10323 89
imp 9259 10324
imp 10325 89
imp 10326 89
imp 945 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
= 174 2200
imp 10336 89
all 10337
imp 10338 89
imp 10339 985
all 10340
all 10341
* 1028 1364
s 10343
+ 10344 1
s 1028
* 10346 5
s 10347
= 10345 10348
imp 10349 89
all 10350
imp 10351 89
* 1 10348
+ 10353 10343
= 17 10354
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
imp 10352 10359
imp 10360 89
imp 10361 89
imp 10342 10362
imp 10363 89
imp 10364 89
imp 945 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
= 117 938
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 936 10378
imp 10379 89
= 297 977
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
imp 975 10385
imp 10386 89
imp 9551 10387
imp 9256 10388
all 10389
all 10390
= 117 10316
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 10315 10396
imp 10397 89
imp 10398 89
imp 10391 10399
imp 10400 89
imp 10401 89
imp 10380 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
spec 10371 5 2416
spec 10405 1 2416
= 930 10027
imp 10410 89
all 10411
imp 10412 89
+ 10032 51
= 132 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10413 10419
imp 10420 89
= 358 1063
imp 10422 89
all 10423
imp 10424 89
= 358 1758
imp 10426 89
all 10427
imp 10428 89
* 51 132
s 10430
= 7 10431
imp 10432 89
all 10433
imp 10434 89
* 1 10431
+ 10436 5
= 297 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10435 10442
imp 10443 89
imp 10444 10022
imp 10429 10445
spec 10259 0 2416
spec 10446 51 10447
spec 368 297 2416
mp 10425 10448 10449
mp 10421 10450 2416
mp 945 2416 10451
= 5 1364
imp 10453 89
* 969 297
s 10455
= 968 10456
imp 10457 89
all 10458
imp 10459 89
* 1 10456
+ 10461 966
= 748 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10460 10467
imp 10468 89
+ 969 1
= 10470 1028
imp 10471 89
all 10472
imp 10473 89
+ 9673 1
= 10475 991
imp 10476 89
all 10477
imp 10478 89
* 9673 748
s 10480
= 7 10481
imp 10482 89
all 10483
imp 10484 89
* 1 10481
+ 10486 5
= 1364 10487
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10485 10492
imp 10493 89
* 9673 132
s 10495
= 7 10496
imp 10497 89
all 10498
imp 10499 89
* 1 10496
+ 10501 5
= 297 10502
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 10500 10507
imp 10508 89
imp 10494 10509
imp 10479 10510
imp 1517 10256
imp 10339 10512
all 10513
spec 10514 6 2416
spec 10511 58 10515
= 10475 6
imp 10517 89
all 10518
imp 10519 89
imp 9726 10520
spec 180 6 2416
spec 10521 1364 10522
mp 1059 10523 2416
mp 10474 10516 10524
= 548 990
imp 10526 89
all 10527
imp 10528 89
* 370 748
s 10530
= 7 10531
imp 10532 89
all 10533
imp 10534 89
* 1 10531
+ 10536 5
= 1364 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10535 10542
imp 10543 89
= 9672 10481
imp 10545 89
all 10546
imp 10547 89
+ 10486 8874
= 1364 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10548 10554
imp 10555 89
imp 10544 10556
imp 10529 10557
* 969 1364
s 10559
= 968 10560
imp 10561 89
all 10562
imp 10563 89
* 1 10560
+ 10565 966
= 1027 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 10564 10571
imp 10572 89
imp 1517 10573
imp 1023 10574
all 10575
spec 10576 5 2416
spec 10558 1 10577
mp 1059 10578 2416
all 10514
= 174 2552
imp 10581 89
all 10582
imp 10583 89
imp 10584 1550
all 10585
all 10586
= 548 991
imp 10588 89
all 10589
imp 10590 89
imp 1444 10544
imp 10591 10592
imp 10587 10593
= 174 1818
imp 10595 89
all 10596
imp 10597 89
* 173 990
s 10599
= 7 10600
imp 10601 89
all 10602
imp 10603 89
* 1 10600
+ 10605 5
= 1019 10606
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
imp 10604 10611
imp 10612 89
imp 10613 1517
imp 10598 10614
all 10615
all 10616
imp 10256 1517
imp 10339 10618
imp 10617 10619
all 10620
* 173 1019
s 10622
= 7 10623
imp 10624 89
all 10625
imp 10626 89
* 1 10623
+ 10628 5
= 946 10629
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
imp 10627 10634
imp 10635 89
imp 10636 1549
imp 722 10637
all 10638
all 10639
imp 1373 1549
imp 678 10641
imp 10640 10642
all 10643
all 10644
* 173 946
s 10646
= 7 10647
imp 10648 89
all 10649
imp 10650 89
* 1 10647
+ 10652 5
= 1817 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 10651 10658
imp 10659 89
= 1019 1366
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 1363 10665
imp 10666 89
imp 10660 10667
imp 722 10668
all 10669
all 10670
= 1027 1463
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 1461 10676
imp 10677 89
imp 10678 10613
imp 678 10679
imp 10671 10680
all 10681
all 10682
all 10683
* 173 1817
s 10685
= 7 10686
imp 10687 89
all 10688
imp 10689 89
* 1 10686
+ 10691 5
= 1780 10692
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 10690 10697
imp 10698 89
imp 10699 1373
imp 722 10700
all 10701
all 10702
imp 1560 10636
imp 678 10704
imp 10703 10705
all 10706
all 10707
all 10708
all 10709
= 1809 1542
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 1540 10715
imp 10716 89
imp 10717 1373
imp 722 10718
all 10719
all 10720
= 1817 1366
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 1363 10726
imp 10727 89
imp 1560 10728
imp 678 10729
imp 10721 10730
all 10731
all 10732
all 10733
all 10734
all 10735
spec 1569 297 2416
spec 10736 132 10737
spec 10710 117 10738
spec 10684 17 10739
spec 10645 1758 10740
spec 10621 5 10741
spec 10594 1 10742
mp 10580 10743 2416
mp 9146 10744 2416
mp 965 10745 2416
mp 10256 10579 10746
mp 10469 10525 10747
intro 10748
= 25 1027
imp 10750 89
all 10751
imp 10752 89
imp 570 9726
imp 126 10754
spec 215 5 2416
spec 10755 1364 10756
= 548 6
imp 10758 89
all 10759
imp 10760 89
imp 10761 126
spec 460 5 2416
spec 10762 1364 10763
mp 9146 10764 2416
mp 10753 10757 10765
mp 10454 10766 2416
mp 1059 10749 10767
mp 984 2416 10768
intro 10769
* 6 17
s 10771
+ 10772 1
s 6
* 10774 132
s 10775
= 10773 10776
imp 10777 89
all 10778
imp 10779 89
* 1 10776
+ 10781 10771
= 297 10782
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
imp 10780 10787
imp 10788 89
subst 432 5 1364 2416 9465
+ 993 1
s 991
* 10792 132
s 10793
= 10791 10794
imp 10795 89
all 10796
imp 10797 89
* 1 10794
+ 10799 992
= 297 10800
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 10798 10805
imp 10806 89
* 1028 117
s 10808
= 7 10809
imp 10810 89
all 10811
imp 10812 89
* 1 10809
+ 10814 5
= 132 10815
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 10813 10820
imp 10821 89
= 1759 10809
imp 10823 89
all 10824
imp 10825 89
+ 10814 1364
= 132 10827
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10826 10832
imp 10833 89
* 991 132
s 10835
= 2004 10836
imp 10837 89
all 10838
imp 10839 89
* 1 10836
+ 10841 1027
= 297 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10840 10847
imp 10848 89
= 7 10836
imp 10850 89
all 10851
imp 10852 89
+ 10841 5
= 297 10854
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
imp 10853 10859
imp 10860 89
imp 10861 8760
imp 10849 10862
* 2200 297
s 10864
= 174 10865
imp 10866 89
all 10867
imp 10868 89
* 1 10865
+ 10870 17
= 748 10871
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 10869 10876
imp 10877 89
= 7 10865
imp 10879 89
all 10880
imp 10881 89
+ 10870 5
= 748 10883
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 10882 10888
imp 10889 89
imp 10890 109
imp 10878 10891
all 10892
= 174 10531
imp 10894 89
all 10895
imp 10896 89
+ 10536 17
= 1364 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 10897 10903
imp 10904 89
imp 10544 109
imp 10905 10906
all 10907
all 10908
= 1027 1316
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 1314 10914
imp 10915 89
= 1027 1437
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 1436 10921
imp 10922 89
imp 10923 109
imp 10916 10924
all 10925
all 10926
all 10927
spec 1450 117 2416
spec 10928 17 10929
spec 10909 1364 10930
spec 10893 748 10931
spec 10863 1 10932
* 1028 297
s 10934
= 1759 10935
imp 10936 89
all 10937
imp 10938 89
* 1 10935
+ 10940 1364
= 748 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10939 10946
imp 10947 89
= 2004 1028
imp 10949 89
all 10950
imp 10951 89
= 1888 991
imp 10953 89
all 10954
imp 10955 89
* 991 748
s 10957
= 7 10958
imp 10959 89
all 10960
imp 10961 89
* 1 10958
+ 10963 5
= 1364 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10962 10969
imp 10970 89
imp 10971 10861
imp 10956 10972
spec 10514 1364 2416
spec 10973 748 10974
spec 97 1758 2416
mp 10952 10975 10976
mp 10948 10977 2416
mp 10834 10933 10978
= 174 1279
imp 10980 89
all 10981
imp 10982 89
* 1 1279
+ 10984 17
= 297 10985
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 10983 10990
imp 10991 89
subst 10992 5 1364 2416 2416
mp 10822 10979 10993
subst 10807 748 1 10994 2416
subst 10789 1364 5 10790 10995
mp 984 2416 10996
intro 10997
mp 10454 10770 10998
intro 10999
dne 11000
intro 11001
intro 11002
gen 11003
gen 11004
mp 9149 2416 11005
mp 10231 11006 2416
intro 11007
mp 10234 10452 11008
intro 11009
mp 10237 10409 11010
intro 11011
mp 10407 10408 11012
intro 11013
intro 11014
mp 10260 2416 2416
intro 11016
intro 11017
mp 10262 2416 11018
intro 11019
dne 11020
mp 10260 11015 11021
intro 11022
mp 10231 2416 2416
intro 11024
intro 11025
mp 10262 2416 11026
intro 11027
dne 11028
mp 10231 11023 11029
intro 11030
mp 10263 11031 2416
mp 10373 2416 11032
intro 11033
gen 11034
mp 10265 2416 11035
intro 11036
dne 11037
mp 10335 2416 11038
intro 11039
gen 11040
mp 10268 10308 11041
intro 11042
dne 11043
intro 11044
mp 1498 2416 2416
intro 11046
intro 11047
mp 1575 2416 11048
intro 11049
dne 11050
mp 1498 11045 11051
intro 11052
mp 1573 2416 2416
intro 11054
intro 11055
mp 1575 2416 11056
intro 11057
dne 11058
mp 1573 11053 11059
intro 11060
mp 1576 2416 2416
intro 11062
intro 11063
mp 1578 2416 11064
intro 11065
dne 11066
mp 1576 11061 11067
intro 11068
mp 1578 2416 9973
intro 11070
dne 11071
mp 945 11069 11072
intro 11073
mp 1579 11074 2416
mp 10243 2416 11075
intro 11076
gen 11077
mp 1581 2416 11078
intro 11079
dne 11080
mp 10216 2416 11081
intro 11082
gen 11083
mp 1584 2416 11084
intro 11085
dne 11086
intro 11087
gen 11088
gen 11089
mp 1626 10189 11090
intro 11091
* 370 1364
s 11093
= 7 11094
imp 11095 89
all 11096
imp 11097 89
* 1 11094
+ 11099 5
= 1027 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 11098 11105
imp 11106 89
imp 11107 89
all 11108
imp 1549 89
all 11110
imp 11111 89
= 1019 958
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 956 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
all 11122
spec 1205 748 2416
spec 11123 297 11124
spec 11112 5 11125
= 174 11094
imp 11127 89
all 11128
imp 11129 89
+ 11099 17
= 1027 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11130 11136
imp 11137 89
* 526 1027
s 11139
= 7 11140
imp 11141 89
all 11142
imp 11143 89
* 1 11140
+ 11145 5
= 990 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 11144 11151
imp 11152 89
* 526 748
s 11154
= 174 11155
imp 11156 89
all 11157
imp 11158 89
* 1 11155
+ 11160 17
= 1364 11161
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
imp 11159 11166
imp 11167 89
= 7 11155
imp 11169 89
all 11170
imp 11171 89
+ 11160 5
= 1364 11173
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 11172 11178
imp 11179 89
imp 11180 109
imp 11168 11181
* 528 1364
s 11183
= 174 11184
imp 11185 89
all 11186
imp 11187 89
* 1 11184
+ 11189 17
= 1027 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 11188 11195
imp 11196 89
= 7 11184
imp 11198 89
all 11199
imp 11200 89
+ 11189 5
= 1027 11202
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 11201 11207
imp 11208 89
imp 11209 109
imp 11197 11210
all 11211
* 370 1027
s 11213
= 174 11214
imp 11215 89
all 11216
imp 11217 89
* 1 11214
+ 11219 17
= 990 11220
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
imp 11218 11225
imp 11226 89
= 7 11214
imp 11228 89
all 11229
imp 11230 89
+ 11219 5
= 990 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11231 11237
imp 11238 89
imp 11239 109
imp 11227 11240
all 11241
all 11242
= 1019 1316
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 1314 11248
imp 11249 89
= 1019 1437
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 1436 11255
imp 11256 89
imp 11257 109
imp 11250 11258
all 11259
all 11260
all 11261
spec 1450 297 2416
spec 11262 132 11263
spec 11243 17 11264
spec 11212 1 11265
spec 11182 5 11266
= 548 132
imp 11268 89
all 11269
imp 11270 89
= 527 297
imp 11272 89
all 11273
imp 11274 89
imp 11153 11180
imp 11275 11276
imp 1502 10614
all 11278
spec 11279 17 2416
spec 11277 1 11280
mp 11271 11281 2416
mp 11107 11282 2416
mp 9671 11267 11283
mp 9860 11284 2416
subst 11153 1 5 11285 2416
mp 11138 2416 11286
intro 11287
gen 11288
mp 11109 11126 11289
intro 11290
dne 11291
intro 11292
intro 11293
intro 11294
gen 11295
gen 11296
gen 11297
gen 11298
gen 11299
gen 11300
gen 11301
mp 1570 11092 11302
intro 11303
imp 1230 1172
imp 362 11305
all 11306
+ 297 17
+ 11308 1
= 11309 5
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
imp 11307 11314
imp 11315 89
imp 11316 89
imp 362 11317
imp 11318 89
imp 11319 89
all 11320
+ 5320 1
= 11322 5
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 1175 11327
imp 11328 89
imp 11329 89
imp 362 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
spec 1185 118 2416
spec 11335 5 11336
imp 1549 965
imp 1684 11338
all 11339
all 11340
imp 11341 89
imp 1740 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 1517 1470
imp 1502 11351
all 11352
all 11353
imp 11354 89
all 11355
+ 297 1
= 11357 5
imp 11358 89
all 11359
imp 11360 89
= 8 297
imp 11362 89
all 11363
imp 11364 89
imp 11365 1172
imp 362 11366
all 11367
= 1765 5
imp 11369 89
all 11370
imp 11371 89
imp 1549 1470
imp 1684 11373
all 11374
all 11375
imp 11376 89
all 11377
imp 11378 89
imp 11372 11379
imp 11368 11380
imp 362 11381
= 2010 5
imp 11383 89
all 11384
imp 11385 89
imp 10613 1470
imp 722 11387
all 11388
all 11389
imp 11390 89
all 11391
imp 11392 89
imp 11386 11393
imp 1175 11394
imp 362 11395
all 11396
= 946 1366
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 1363 11402
imp 11403 89
imp 11404 1470
imp 722 11405
all 11406
all 11407
imp 11408 89
all 11409
imp 11410 89
imp 9722 11411
imp 1175 11412
imp 362 11413
all 11414
all 11415
spec 1483 132 2416
spec 11416 117 11417
spec 11397 17 11418
spec 11382 1 11419
mp 362 11420 2416
mp 11307 11421 2416
= 11357 11308
imp 11423 89
all 11424
imp 11425 89
= 1765 5320
imp 11427 89
all 11428
imp 11429 89
imp 11326 11372
imp 11430 11431
= 2010 17
imp 11433 89
all 11434
imp 11435 89
imp 113 11386
imp 11436 11437
all 11438
+ 132 5
spec 130 132 2416
spec 11439 11440 11441
spec 11432 1 11442
= 11440 11440
spec 11424 5 2416
refl 11440
law 11446
mp 11444 11445 11447
intro 11448
mp 11426 11443 11449
mp 11313 11450 2416
mp 11361 11422 11451
= 989 1065
imp 11453 89
all 11454
imp 11455 89
+ 1070 297
= 17 11457
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 11456 11462
imp 11463 89
imp 10613 965
imp 1059 11465
all 11466
all 11467
imp 11468 89
imp 11464 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
= 527 10147
imp 11478 89
all 11479
imp 11480 89
* 1 10147
+ 11482 132
= 5 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11481 11488
imp 11489 89
= 132 10249
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 10247 11495
imp 11496 89
= 117 10249
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 10247 11502
imp 11503 89
imp 11497 11504
imp 1684 11505
all 11506
all 11507
imp 11508 89
imp 11490 11509
imp 11510 89
imp 11511 89
all 11512
imp 11365 1274
imp 362 11514
all 11515
= 8 748
imp 11517 89
all 11518
imp 11519 89
imp 11520 1347
imp 362 11521
all 11522
* 1063 132
s 11524
= 174 11525
imp 11526 89
all 11527
imp 11528 89
* 1 11525
+ 11530 17
= 5 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 11529 11536
imp 11537 89
= 297 1366
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 1363 11543
imp 11544 89
imp 11545 1380
imp 1059 11546
all 11547
all 11548
imp 11549 89
imp 11538 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 1168 11555
imp 11523 11556
imp 413 11557
imp 1168 1234
imp 362 11559
all 11560
= 5 9853
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 9852 11566
imp 11567 89
= 748 1510
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 1508 11573
imp 11574 89
= 117 1510
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 1508 11580
imp 11581 89
imp 11575 11582
imp 722 11583
all 11584
all 11585
imp 11586 89
imp 11568 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
imp 1230 11592
imp 11561 11593
imp 1226 11594
all 11595
spec 1396 1 2416
spec 1395 5 11597
spec 11596 117 11598
spec 11558 17 11599
mp 437 11600 2416
mp 11516 11601 2416
= 11322 17
imp 11603 89
all 11604
imp 11605 89
= 118 5320
imp 11607 89
all 11608
imp 11609 89
+ 1364 132
= 133 11611
imp 11612 89
all 11613
imp 11614 89
+ 11611 1
= 11616 5
imp 11617 89
all 11618
imp 11619 89
imp 11620 1455
imp 11615 11621
= 11357 17
imp 11623 89
all 11624
imp 11625 89
imp 113 11361
imp 11626 11627
all 11628
spec 130 17 2416
spec 11629 11308 11630
spec 11622 5 11631
+ 17 297
= 11633 11308
spec 11608 297 2416
+ 1 117
= 118 11636
spec 15 17 2416
spec 11637 297 11638
mp 11634 11635 11639
intro 11640
mp 11610 11632 11641
mp 11606 11642 2416
mp 122 11602 11643
= 5891 9186
imp 11645 89
all 11646
imp 11647 89
+ 9191 748
= 17 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 11648 11654
imp 11655 89
imp 10636 965
imp 9181 11657
all 11658
all 11659
imp 11660 89
imp 11656 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
spec 11667 1 2416
imp 1549 11504
imp 1684 11671
all 11672
all 11673
imp 11674 89
imp 11490 11675
imp 11676 89
spec 11472 17 2416
mp 11490 2416 2416
= 297 10537
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 10535 11684
imp 11685 89
= 132 10537
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 10535 11691
imp 11692 89
imp 11686 11693
imp 9718 11694
= 297 1510
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
imp 1508 11700
imp 11701 89
imp 11575 11702
imp 9181 11703
all 11704
spec 11705 5 2416
spec 11695 1 11706
mp 1684 11707 2416
* 370 990
s 11709
= 7 11710
imp 11711 89
all 11712
imp 11713 89
* 1 11710
+ 11715 5
= 1019 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 11714 11721
imp 11722 89
imp 11723 11686
imp 9718 11724
imp 10636 11575
imp 9181 11726
all 11727
spec 11728 5 2416
spec 11725 1 11729
mp 1684 11730 2416
mp 1549 11731 2416
mp 11497 11708 11732
intro 11733
intro 11734
gen 11735
gen 11736
mp 11674 11679 11737
intro 11738
mp 11677 11678 11739
intro 11740
mp 11474 11670 11741
intro 11742
intro 11743
mp 11508 2416 2416
intro 11745
intro 11746
mp 11510 2416 11747
intro 11748
dne 11749
mp 11508 11744 11750
intro 11751
intro 11679
intro 11753
mp 11510 2416 11754
intro 11755
dne 11756
mp 11490 11752 11757
intro 11758
mp 11511 11759 2416
mp 11669 2416 11760
intro 11761
gen 11762
mp 11513 11644 11763
intro 11764
dne 11765
mp 11477 2416 11766
intro 11767
gen 11768
mp 11356 11452 11769
intro 11770
dne 11771
intro 11772
mp 11313 2416 2416
intro 11774
intro 11775
mp 11315 2416 11776
intro 11777
dne 11778
mp 11313 11773 11779
intro 11780
mp 11307 2416 2416
intro 11782
intro 11783
mp 11315 2416 11784
intro 11785
dne 11786
mp 11307 11781 11787
intro 11788
mp 11316 2416 2416
intro 11790
intro 11791
mp 11318 2416 11792
intro 11793
dne 11794
mp 11316 11789 11795
intro 11796
mp 362 2416 2416
intro 11798
intro 11799
mp 11318 2416 11800
intro 11801
dne 11802
mp 362 11797 11803
intro 11804
mp 11319 11805 2416
mp 11350 2416 11806
intro 11807
gen 11808
mp 11321 11337 11809
intro 11810
dne 11811
gen 11812
gen 11813
gen 11814
gen 11815
mp 1534 11304 11816
intro 11817
= 174 132
imp 11819 89
all 11820
imp 11821 89
imp 1517 11504
imp 11822 11823
all 11824
all 11825
imp 11826 89
all 11827
imp 11828 89
imp 1168 11829
all 11830
= 25 17
imp 11832 89
all 11833
imp 11834 89
spec 11830 5 2416
spec 97 5 2416
mp 11835 11836 11837
intro 11838
= 174 526
imp 11840 89
all 11841
imp 11842 89
imp 11843 11823
all 11844
all 11845
imp 11846 89
all 11847
imp 11848 89
imp 392 11849
imp 11830 11850
all 11851
= 2 17
imp 11853 89
all 11854
imp 11855 89
imp 1133 1471
all 11857
all 11858
imp 11859 89
all 11860
imp 11861 89
imp 11856 11862
ind 11830
= 0 958
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
imp 956 11869
imp 11870 89
imp 10256 11871
imp 1133 11872
all 11873
all 11874
spec 11860 0 2416
= 174 17
imp 11877 89
all 11878
imp 11879 89
spec 186 5 2416
= 548 0
imp 11882 89
all 11883
imp 11884 89
imp 102 9726
imp 11885 11886
spec 9739 0 9740
spec 11887 5 11888
mp 1133 11889 2416
spec 102 5 2416
mp 11856 11890 11891
mp 11880 11881 11892
intro 11893
dne 11894
intro 11895
intro 11896
gen 11897
gen 11898
mp 11875 11876 11899
intro 11900
intro 11901
mp 11863 11864 11902
mp 1168 2416 2416
= 174 528
imp 11905 89
all 11906
imp 11907 89
imp 1549 1380
imp 11908 11909
all 11910
all 11911
imp 11912 89
all 11913
imp 11914 89
imp 10544 89
all 11916
imp 1517 89
all 11918
imp 11919 89
= 990 958
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 956 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
all 11930
spec 1205 297 2416
spec 11931 132 11932
spec 11920 5 11933
imp 10613 11582
imp 1589 11935
all 11936
all 11937
imp 11938 89
all 11939
imp 11940 89
* 526 297
s 11942
= 174 11943
imp 11944 89
all 11945
imp 11946 89
* 1 11943
+ 11948 17
= 5 11949
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
imp 11947 11954
imp 11955 89
imp 11702 11582
imp 1502 11957
all 11958
all 11959
imp 11960 89
imp 11956 11961
imp 11962 89
imp 11963 89
all 11964
= 59 748
imp 11966 89
all 11967
imp 11968 89
imp 11365 11969
imp 362 11970
all 11971
* 528 748
s 11973
= 174 11974
imp 11975 89
all 11976
imp 11977 89
* 1 11974
+ 11979 17
= 5 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11978 11985
imp 11986 89
= 748 1542
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 1540 11992
imp 11993 89
= 117 1542
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 1540 11999
imp 12000 89
imp 11994 12001
imp 1684 12002
all 12003
all 12004
imp 12005 89
imp 11987 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 11365 12011
imp 11972 12012
imp 718 12013
= 358 748
imp 12015 89
all 12016
imp 12017 89
= 59 1364
imp 12019 89
all 12020
imp 12021 89
imp 1168 12022
imp 362 12023
all 12024
= 5 11131
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 11130 12030
imp 12031 89
= 1364 10606
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 10604 12037
imp 12038 89
= 117 10606
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 10604 12044
imp 12045 89
imp 12039 12046
imp 722 12047
all 12048
all 12049
imp 12050 89
imp 12032 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 11520 12056
imp 12025 12057
imp 12018 12058
all 12059
= 1027 1366
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 1363 12065
imp 12066 89
imp 12067 1380
imp 722 12068
all 12069
all 12070
imp 12071 89
imp 1357 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 1168 12077
imp 1350 12078
imp 413 12079
all 12080
all 12081
spec 1396 5 2416
spec 12082 117 12083
spec 12060 17 12084
spec 12014 1 12085
mp 1226 12086 2416
= 8 1364
imp 12088 89
all 12089
imp 12090 89
imp 12091 11969
imp 362 12092
spec 12093 1 2416
mp 362 12094 2416
= 133 748
imp 12096 89
all 12097
imp 12098 89
imp 11361 113
imp 5414 12100
spec 130 1 2416
spec 129 117 12102
spec 12101 297 12103
mp 1230 12104 2416
mp 12099 12105 2416
mp 11520 12095 12106
intro 12107
intro 12108
gen 12109
mp 1237 12087 12110
= 2010 132
imp 12112 89
all 12113
imp 12114 89
imp 9722 113
imp 10753 12116
spec 129 748 12102
spec 12117 117 12118
* 526 1364
s 12120
= 7 12121
imp 12122 89
all 12123
imp 12124 89
* 1 12121
+ 12126 5
= 1027 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12125 12132
imp 12133 89
= 8 1027
imp 12135 89
all 12136
imp 12137 89
imp 12134 12138
= 8 990
imp 12140 89
all 12141
imp 12142 89
imp 1549 12143
all 12144
imp 11119 5660
all 12146
all 12147
spec 1401 748 2416
spec 12148 297 12149
spec 12145 17 12150
spec 12139 1 12151
mp 10544 12152 2416
mp 12091 12119 12153
mp 12115 12154 2416
mp 1230 12111 12155
imp 10636 12001
imp 9035 12157
all 12158
all 12159
imp 12160 89
all 12161
imp 12162 89
spec 12161 1 2416
= 5 297
imp 12165 89
= 548 1364
imp 12167 89
all 12168
imp 12169 89
= 748 11232
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 11231 12175
imp 12176 89
= 132 11232
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 11231 12182
imp 12183 89
imp 12177 12184
imp 12170 12185
= 297 10606
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 10604 12191
imp 12192 89
imp 12039 12193
imp 1059 12194
all 12195
spec 12196 5 2416
spec 12186 1 12197
mp 1502 12198 2416
* 370 1019
s 12200
= 7 12201
imp 12202 89
all 12203
imp 12204 89
* 1 12201
+ 12206 5
= 946 12207
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
imp 12205 12212
imp 12213 89
imp 12214 12177
imp 12170 12215
imp 10660 12039
imp 1059 12217
all 12218
spec 12219 5 2416
spec 12216 1 12220
mp 1502 12221 2416
mp 10613 12222 2416
mp 11702 12199 12223
intro 12224
= 25 748
imp 12226 89
all 12227
imp 12228 89
spec 10755 297 10756
spec 10762 297 10763
mp 1589 12231 2416
mp 12229 12230 12232
mp 12166 12233 2416
mp 1502 12225 12234
mp 11582 2416 12235
intro 12236
* 6 1027
s 12238
= 174 12239
imp 12240 89
all 12241
imp 12242 89
* 1 12239
+ 12244 17
= 132 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 12243 12250
imp 12251 89
subst 432 5 297 2416 9465
* 1063 990
s 12254
= 7 12255
imp 12256 89
all 12257
imp 12258 89
* 1 12255
+ 12260 5
= 1019 12261
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 12259 12266
imp 12267 89
* 1758 1027
s 12269
= 7 12270
imp 12271 89
all 12272
imp 12273 89
* 1 12270
+ 12275 5
= 132 12276
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
imp 12274 12281
imp 12282 89
= 527 12255
imp 12284 89
all 12285
imp 12286 89
+ 12260 132
= 1019 12288
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
imp 12287 12293
imp 12294 89
* 1758 1019
s 12296
= 989 12297
imp 12298 89
all 12299
imp 12300 89
* 1 12297
+ 12302 297
= 946 12303
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 12301 12308
imp 12309 89
= 7 12297
imp 12311 89
all 12312
imp 12313 89
+ 12302 5
= 946 12315
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 12314 12320
imp 12321 89
imp 12322 2485
imp 12310 12323
* 1028 946
s 12325
= 174 12326
imp 12327 89
all 12328
imp 12329 89
* 1 12326
+ 12331 17
= 1817 12332
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 12330 12337
imp 12338 89
= 7 12326
imp 12340 89
all 12341
imp 12342 89
+ 12331 5
= 1817 12344
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 12343 12349
imp 12350 89
imp 12351 109
imp 12339 12352
all 12353
* 370 1817
s 12355
= 174 12356
imp 12357 89
all 12358
imp 12359 89
* 1 12356
+ 12361 17
= 1780 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
= 7 12356
imp 12370 89
all 12371
imp 12372 89
+ 12361 5
= 1780 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12373 12379
imp 12380 89
imp 12381 109
imp 12369 12382
all 12383
all 12384
= 1809 1316
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
imp 1314 12390
imp 12391 89
= 1809 1437
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 1436 12397
imp 12398 89
imp 12399 109
imp 12392 12400
all 12401
all 12402
all 12403
spec 1450 990 2416
spec 12404 1027 12405
spec 12385 297 12406
spec 12354 117 12407
spec 12324 1 12408
mp 12295 12409 2416
mp 12268 12410 2416
subst 12283 117 1 12411 2416
intro 12412
* 6 1019
s 12414
= 174 12415
imp 12416 89
all 12417
imp 12418 89
* 1 12415
+ 12420 17
= 946 12421
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 12419 12426
imp 12427 89
subst 5224 297 5 12253 5311
subst 12428 5 297 12429 2416
mp 12268 12413 12430
subst 12252 297 5 12253 12431
mp 11582 2416 12432
intro 12433
mp 12166 12237 12434
intro 12435
dne 12436
intro 12437
intro 12438
gen 12439
gen 12440
mp 11938 12164 12441
intro 12442
intro 12443
mp 11960 2416 2416
intro 12445
intro 12446
mp 11962 2416 12447
intro 12448
dne 12449
mp 11960 12444 12450
intro 12451
mp 11956 2416 2416
intro 12453
intro 12454
mp 11962 2416 12455
intro 12456
dne 12457
mp 11956 12452 12458
intro 12459
mp 11963 12460 2416
mp 12163 2416 12461
intro 12462
gen 12463
mp 11965 12156 12464
intro 12465
dne 12466
mp 11941 2416 12467
intro 12468
gen 12469
mp 11917 11934 12470
intro 12471
dne 12472
mp 11915 2416 12473
intro 12474
gen 12475
mp 11828 11904 12476
intro 12477
dne 12478
intro 12479
= 25 173
imp 12481 89
all 12482
imp 12483 89
imp 191 113
imp 12484 12485
spec 129 198 12102
spec 12486 17 12487
spec 107 1 2416
mp 107 12488 12489
mp 392 12490 2416
mp 1168 12480 12491
intro 12492
intro 12493
gen 12494
mp 11852 11903 12495
mp 11831 11839 12496
intro 12497
intro 12498
intro 12499
gen 12500
gen 12501
gen 12502
gen 12503
mp 1484 11818 12504
intro 12505
+ 1324 5
= 12507 297
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 1436 12512
imp 12513 89
+ 1324 17
= 12515 297
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 1314 12520
imp 12521 89
= 548 11943
imp 12523 89
all 12524
imp 12525 89
* 11943 1
+ 12527 117
= 12528 748
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
imp 12526 12533
imp 12534 89
= 7 11943
imp 12536 89
all 12537
imp 12538 89
+ 12527 5
= 12540 748
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
imp 12539 12545
imp 12546 89
imp 12547 569
imp 12535 12548
* 11974 1
+ 12550 17
= 12551 1364
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 11978 12556
imp 12557 89
= 7 11974
imp 12559 89
all 12560
imp 12561 89
+ 12550 5
= 12563 1364
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12562 12568
imp 12569 89
imp 12570 109
imp 12558 12571
all 12572
= 1407 1027
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 1406 12578
imp 12579 89
= 376 1027
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 374 12585
imp 12586 89
imp 12587 109
imp 12580 12588
all 12589
all 12590
spec 1426 132 2416
spec 12591 951 12592
spec 12573 5 12593
spec 12549 1 12594
+ 11948 5
= 748 12596
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 12539 12601
imp 12602 89
imp 12603 12547
* 1359 1
+ 12605 5
= 12606 1364
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 1363 12611
imp 12612 89
imp 1373 12613
all 12614
= 1027 958
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 956 12620
imp 12621 89
= 1188 1027
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 956 12627
imp 12628 89
imp 12622 12629
all 12630
all 12631
spec 1431 132 2416
spec 12632 117 12633
spec 12615 17 12634
spec 12604 5 12635
mp 1323 12636 2416
mp 12522 12595 12637
spec 12604 1 12635
mp 1444 12639 2416
mp 12514 12638 12640
intro 12641
intro 12642
gen 12643
gen 12644
gen 12645
gen 12646
gen 12647
mp 1451 12506 12648
intro 12649
mp 956 2416 2416
intro 12651
intro 12652
mp 964 2416 12653
intro 12654
dne 12655
mp 956 2416 12656
mp 962 2416 2416
intro 12658
intro 12659
mp 964 2416 12660
intro 12661
dne 12662
spec 12517 1 2416
* 1282 5
+ 12665 17
= 12666 1
subst 2506 132 958 2416 2509
= 12666 42
= 1324 1315
spec 66 952 2416
spec 12670 1 12671
refl 1188
law 12673
subst 12669 1187 957 12672 12674
subst 12667 958 132 12668 12675
mp 1189 12664 12676
intro 12677
mp 12519 2416 12678
intro 12679
gen 12680
mp 961 12663 12681
intro 12682
dne 12683
mp 1192 12657 12684
intro 12685
intro 12686
gen 12687
gen 12688
gen 12689
gen 12690
mp 1432 12650 12691
intro 12692
imp 538 89
all 12694
+ 533 17
= 534 12696
= 8902 11636
= 132 117
imp 12698 12699
spec 8910 17 8911
spec 12700 533 12701
+ 9325 132
= 12703 1
+ 9312 117
+ 9325 117
= 12705 12706
imp 1168 569
imp 126 12708
spec 219 5 2416
spec 12709 1 12710
= 548 528
imp 12712 89
all 12713
imp 12714 89
= 527 1063
imp 12716 89
all 12717
imp 12718 89
+ 1688 117
= 12720 748
+ 9312 132
= 12722 748
imp 12723 209
imp 12721 12724
imp 12719 12725
= 989 1758
imp 12727 89
all 12728
imp 12729 89
+ 1064 132
= 12731 1364
* 1063 1
+ 12733 297
= 12734 1364
imp 12735 209
imp 12732 12736
imp 12730 12737
all 12738
= 5891 1028
imp 12740 89
all 12741
imp 12742 89
+ 9185 297
= 12744 1027
* 1758 1
+ 12746 17
= 12747 1027
imp 12748 209
imp 12745 12749
imp 12743 12750
all 12751
all 12752
= 527 991
imp 12754 89
all 12755
imp 12756 89
+ 1029 117
= 12758 990
* 1028 1
+ 12760 17
= 12761 990
imp 12762 209
imp 12759 12763
imp 12757 12764
all 12765
all 12766
all 12767
= 534 1019
= 537 1019
imp 12770 209
imp 12769 12771
imp 532 12772
all 12773
all 12774
all 12775
all 12776
spec 546 297 2416
spec 12777 132 12778
spec 12768 17 12779
spec 12753 117 12780
spec 12739 1 12781
spec 12726 5 12782
mp 12715 12783 2416
mp 538 12784 2416
mp 535 12785 2416
mp 113 12711 12786
= 989 1063
imp 12788 89
all 12789
imp 12790 89
= 12703 748
= 12705 748
imp 12793 1168
imp 12792 12794
imp 12791 12795
= 5891 1758
imp 12797 89
all 12798
imp 12799 89
+ 1064 297
= 12801 1364
+ 12733 132
= 12803 1364
imp 12804 209
imp 12802 12805
imp 12800 12806
all 12807
= 1759 1028
imp 12809 89
all 12810
imp 12811 89
+ 9185 748
= 12813 1027
imp 12814 12749
imp 12812 12815
all 12816
all 12817
spec 12768 117 12779
spec 12818 17 12819
spec 12808 5 12820
spec 12796 1 12821
mp 532 12822 2416
mp 535 12823 2416
mp 538 12824 2416
mp 209 12787 12825
subst 432 5 1 12826 9465
subst 463 1 5 12827 2512
refl 12696
law 12829
subst 12707 5 1 12828 12830
= 1 12720
refl 537
law 12833
subst 12832 537 297 2416 12834
subst 2498 537 12696 12831 12835
subst 12704 297 12696 12836 2416
mp 12697 12702 12837
mp 9324 2416 12838
intro 12839
gen 12840
mp 12695 2416 12841
intro 12842
dne 12843
mp 37 2416 12844
intro 12845
gen 12846
mp 1410 2416 12847
intro 12848
dne 12849
intro 12850
mp 1418 2416 2416
intro 12852
intro 12853
mp 1420 2416 12854
intro 12855
dne 12856
mp 1418 12851 12857
intro 12858
mp 374 2416 2416
intro 12860
intro 12861
mp 1420 2416 12862
intro 12863
dne 12864
mp 374 12859 12865
intro 12866
mp 1421 12867 2416
intro 12868
mp 1411 2416 2416
intro 12870
intro 12871
mp 1413 2416 12872
intro 12873
dne 12874
mp 1411 12869 12875
intro 12876
mp 1406 2416 2416
intro 12878
intro 12879
mp 1413 2416 12880
intro 12881
dne 12882
mp 1406 12877 12883
intro 12884
mp 1414 12885 2416
intro 12886
intro 12887
gen 12888
gen 12889
gen 12890
gen 12891
mp 1427 12693 12892
intro 12893
+ 5 957
= 12895 132
spec 5412 957 2416
* 5 1282
+ 17 12898
= 12899 1
= 25 42
spec 15 5 2416
spec 12901 957 12902
subst 12900 958 132 12668 12903
mp 12896 12897 12904
intro 12905
mp 5414 2416 12906
intro 12907
gen 12908
mp 961 12663 12909
intro 12910
dne 12911
intro 12912
gen 12913
gen 12914
gen 12915
gen 12916
mp 1402 12894 12917
intro 12918
* 6 297
s 12920
* 12921 1
* 11943 17
s 12923
= 12922 12924
imp 12925 89
all 12926
imp 12927 89
imp 494 12928
all 12929
imp 12930 89
all 12931
imp 209 1234
imp 362 12933
all 12934
* 6 748
s 12936
* 12937 1
* 10531 17
s 12939
= 12938 12940
imp 12941 89
all 12942
imp 12943 89
imp 392 12944
all 12945
imp 12946 89
all 12947
imp 12948 89
imp 12935 12949
imp 1226 12950
spec 1296 17 2416
spec 12951 5 12952
mp 413 12953 2416
mp 1350 12954 2416
+ 11948 117
= 5 12956
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
imp 12526 12961
imp 12962 89
imp 1517 11582
imp 1502 12964
all 12965
all 12966
imp 12967 89
imp 12963 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
s 12665
* 1281 297
+ 12975 17
* 12974 12976
+ 297 12977
= 12978 1316
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 1314 12983
imp 12984 89
* 11974 117
s 12986
* 11973 1364
+ 12988 132
* 12987 12989
+ 1364 12990
= 12991 1366
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 1363 12996
imp 12997 89
imp 1373 12998
imp 722 12999
all 13000
all 13001
imp 13002 89
imp 12985 13003
imp 13004 89
s 1187
* 951 132
+ 13007 5
* 13006 13008
+ 132 13009
spec 12971 13010 2416
= 25 1281
imp 13012 89
all 13013
imp 13014 89
imp 126 10761
spec 180 5 2416
spec 13016 951 13017
= 133 1281
imp 13019 89
all 13020
imp 13021 89
= 25 132
imp 13023 89
all 13024
imp 13025 89
= 118 297
imp 13027 89
all 13028
imp 13029 89
imp 11361 126
imp 13030 13031
= 133 17
imp 13033 89
all 13034
imp 13035 89
imp 113 1455
imp 13036 13037
all 13038
spec 130 5 2416
spec 13039 117 13040
spec 13032 951 13041
mp 13026 13042 2416
+ 10430 1
= 13044 1281
imp 13045 89
all 13046
imp 13047 89
= 133 10430
imp 13049 89
all 13050
imp 13051 89
* 51 297
= 11357 13053
imp 13054 89
all 13055
imp 13056 89
+ 13053 1
= 13058 5
imp 13059 89
all 13060
imp 13061 89
imp 13062 11361
imp 13057 13063
= 1765 17
imp 13065 89
all 13066
imp 13067 89
imp 113 11372
imp 13068 13069
all 13070
spec 130 117 2416
spec 13071 10026 13072
spec 13064 951 13073
= 117 10026
imp 2485 11361
spec 115 117 2416
spec 13076 10026 13077
= 1 10430
spec 56 117 2416
refl 10026
law 13081
subst 13079 10026 117 13080 13082
mp 13075 13078 13083
mp 13052 13074 13084
= 133 132
imp 13086 89
all 13087
imp 13088 89
= 13058 533
imp 13090 89
all 13091
imp 13092 89
imp 11361 13093
imp 9474 13094
= 358 528
imp 13096 89
all 13097
imp 13098 89
+ 9614 1
= 13100 1688
imp 13101 89
all 13102
imp 13103 89
imp 113 13104
imp 13099 13105
all 13106
= 13100 153
imp 13108 89
all 13109
imp 13110 89
imp 113 13111
imp 413 13112
all 13113
all 13114
spec 162 51 2416
spec 13115 173 13116
spec 13107 117 13117
spec 13095 117 13118
mp 9470 13119 9483
spec 97 117 2416
mp 13089 13120 13121
mp 13048 13085 13122
mp 13022 13043 13123
mp 13015 13018 13124
mp 1314 2416 13125
* 1 13008
+ 13127 132
* 13128 952
+ 13129 5
= 13010 13130
spec 12980 13128 2416
s 1324
* 13133 12976
+ 297 13134
* 1 12976
+ 13136 297
* 13137 1282
+ 13138 17
= 13135 13139
s 12527
* 11942 748
+ 13142 5
* 13141 13143
+ 748 13144
* 1 13143
+ 13146 748
* 13147 11943
+ 13148 5
= 13145 13149
all 13150
s 12550
* 11973 17
+ 13153 5
* 13152 13154
+ 17 13155
* 1 13154
+ 13157 17
* 13158 11974
+ 13159 5
= 13156 13160
all 13161
all 13162
spec 1309 951 2416
spec 13163 132 13164
spec 13151 5 13165
spec 13140 1 13166
mp 13131 13132 13167
intro 13168
mp 12982 13126 13169
intro 13170
mp 12985 2416 13171
= 12605 12990
imp 13173 89
all 13174
imp 13175 89
* 11094 1
= 13177 5
imp 13178 89
all 13179
imp 13180 89
= 5603 11131
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 11130 13186
imp 13187 89
imp 13181 13188
imp 11138 13189
+ 13142 117
* 12924 13191
= 174 11140
imp 13193 89
all 13194
imp 13195 89
+ 11145 17
= 990 13197
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 13196 13202
imp 13203 89
* 11140 1
= 13205 5
imp 13206 89
all 13207
imp 13208 89
= 5616 13197
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13196 13214
imp 13215 89
imp 13209 13216
imp 13204 13217
all 13218
= 174 11710
imp 13220 89
all 13221
imp 13222 89
+ 11715 17
= 1019 13224
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 13223 13229
imp 13230 89
* 11710 1
= 13232 5
imp 13233 89
all 13234
imp 13235 89
+ 1019 5
= 13237 13224
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 13223 13242
imp 13243 89
imp 13236 13244
imp 13231 13245
all 13246
all 13247
= 946 1316
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 1314 13253
imp 13254 89
= 3336 1316
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 1314 13260
imp 13261 89
imp 1328 13262
imp 13255 13263
all 13264
all 13265
all 13266
spec 1342 748 2416
spec 13267 297 13268
spec 13248 5 13269
spec 13219 1 13270
spec 13190 13192 13271
mp 1373 13272 2416
= 12605 12987
imp 13274 89
all 13275
imp 13276 89
* 1063 1364
s 13278
* 13279 132
s 13280
= 13177 13281
imp 13282 89
all 13283
imp 13284 89
* 13281 5
= 13177 13286
imp 13287 89
all 13288
imp 13289 89
imp 13285 13290
= 13205 17
imp 13292 89
all 13293
imp 13294 89
= 13205 69
imp 13296 89
all 13297
imp 13298 89
imp 13295 13299
all 13300
spec 1163 12921 2416
spec 13301 12924 13302
spec 13291 13191 13303
= 7 748
imp 13305 89
all 13306
imp 13307 89
* 6 1364
s 13309
* 13310 1
= 13311 13281
imp 13312 89
all 13313
imp 13314 89
imp 13308 13315
spec 13316 5 2416
mp 722 13317 2416
mp 13277 13304 13318
mp 13176 13273 13319
intro 13320
intro 13321
gen 13322
gen 13323
mp 13002 13172 13324
intro 13325
mp 13005 13011 13326
intro 13327
mp 12973 2416 13328
intro 13329
gen 13330
mp 12932 12955 13331
intro 13332
dne 13333
intro 13334
intro 13335
intro 13336
gen 13337
gen 13338
gen 13339
gen 13340
mp 1397 12919 13341
intro 13342
mp 1314 2416 2416
intro 13344
intro 13345
mp 1322 2416 13346
intro 13347
dne 13348
mp 1314 2416 13349
mp 1320 2416 2416
intro 13351
intro 13352
mp 1322 2416 13353
intro 13354
dne 13355
= 2130 12956
imp 13357 89
all 13358
imp 13359 89
= 12527 17
imp 13361 89
all 13362
+ 11979 132
= 5557 13364
imp 13365 89
all 13366
imp 13367 89
* 8 11943
+ 13369 117
= 2130 13370
spec 13366 8 2416
* 18 11974
+ 13373 132
= 11636 13374
* 5 11943
+ 13376 117
subst 8711 748 13377 2416 8772
* 17 11974
+ 13379 132
+ 13380 1
= 13381 13374
* 11974 5
= 1 13383
refl 12527
law 13385
subst 13384 12527 17 2416 13386
subst 408 17 12527 13387 9334
+ 13380 13383
= 13389 1
* 1 3645
* 5 3645
* 5 297
+ 13393 117
+ 13392 13394
+ 5 13395
+ 5222 13396
+ 13391 13397
+ 1 13398
= 1 13374
= 13374 1
+ 13392 13393
+ 5 13402
+ 5222 13403
+ 13391 13404
+ 1 13405
+ 13406 117
* 5 3906
* 5 748
* 17 3906
* 17 748
+ 13410 13411
+ 17 13412
+ 13409 13413
+ 13408 13414
+ 5 13415
+ 13416 132
= 13417 1
+ 13405 117
+ 1 13419
+ 13415 132
+ 5 13421
= 13422 8
= 13421 1
+ 13404 117
+ 13391 13425
+ 13414 132
+ 13408 13427
+ 13408 1
= 13428 13429
= 13427 1
+ 13403 117
+ 5222 13432
+ 13413 132
+ 13409 13434
+ 13409 1
= 13435 13436
= 13434 1
+ 13402 117
+ 5 13439
+ 13412 132
+ 17 13441
= 13442 25
+ 13412 1
+ 13411 1
+ 13410 13445
= 13444 13446
* 748 1364
* 117 13448
+ 13449 5
+ 13450 1
+ 13449 8
= 13451 13452
all 13453
spec 23 13392 2416
spec 13454 13393 13455
spec 13447 117 13456
refl 13440
law 13458
subst 13443 13439 13395 13457 13459
+ 13413 1
+ 17 13444
= 13461 13462
+ 117 8
= 164 13464
all 13465
spec 23 5 2416
spec 13466 13402 13467
spec 13463 117 13468
subst 13438 13440 13396 13460 13469
refl 13433
law 13471
subst 13437 13432 13396 13470 13472
+ 13414 1
+ 13409 13461
= 13474 13475
* 17 1364
+ 13477 5
+ 13478 1
+ 13477 8
= 13479 13480
all 13481
spec 23 5222 2416
spec 13482 13403 13483
spec 13476 117 13484
subst 13431 13433 13397 13473 13485
refl 13426
law 13487
subst 13430 13425 13397 13486 13488
+ 13415 1
+ 13408 13474
= 13490 13491
* 17 13448
+ 13493 5
+ 13494 1
+ 13493 8
= 13495 13496
all 13497
spec 23 13391 2416
spec 13498 13404 13499
spec 13492 117 13500
subst 13424 13426 13398 13489 13501
refl 13420
law 13503
subst 13423 13419 13398 13502 13504
+ 13416 1
+ 5 13490
= 13506 13507
spec 23 1 2416
spec 22 13405 13509
spec 13508 117 13510
subst 13418 13420 13399 13505 13511
= 13374 8902
= 13373 1
+ 3645 297
+ 51 13515
* 13 13516
+ 5 17
+ 3906 748
+ 51 13519
* 13518 13520
= 13521 1
+ 13391 5222
+ 1 13523
+ 13524 13403
+ 13408 13409
+ 5 13526
+ 13527 13413
= 13528 1
+ 13523 13403
+ 1 13530
+ 13526 13413
+ 5 13532
= 13533 8
+ 13526 1
+ 13408 13436
= 13535 13536
spec 13498 5222 13499
spec 13537 13403 13538
refl 13531
law 13540
subst 13534 13530 13405 13539 13541
+ 13527 1
+ 5 13535
= 13543 13544
spec 22 13523 13509
spec 13545 13403 13546
subst 13529 13531 13406 13542 13547
* 1 13516
* 5 13516
+ 13549 13550
* 5 13520
* 17 13520
+ 13552 13553
= 13554 1
+ 13524 13550
+ 13527 13553
= 13557 13543
= 13553 1
* 5 51
* 5 13515
+ 13560 13561
* 17 51
* 17 13519
+ 13563 13564
= 13565 1
+ 5 13561
+ 17 13564
= 13568 25
+ 3906 1
* 17 13570
+ 13410 70
= 13571 13572
* 117 8
+ 153 258
= 13574 13575
all 13576
spec 74 5 2416
spec 13577 3645 13578
spec 13573 297 13579
refl 13567
law 13581
subst 13569 13561 13402 13580 13582
+ 1 13564
= 13565 13584
spec 53 5 2416
refl 13562
law 13587
subst 13585 13560 5 13586 13588
subst 13566 13567 13403 13583 13589
* 17 358
+ 13563 70
= 13591 13592
spec 13577 51 13578
spec 13593 13515 13594
subst 13559 13562 13403 13590 13595
refl 13556
law 13597
subst 13558 13550 13403 13596 13598
+ 1 13553
= 13554 13600
= 13552 1
* 1 13515
+ 52 13603
* 5 13519
+ 13560 13605
= 13606 1
+ 1 13603
+ 5 13605
= 13609 8
* 5 13570
+ 13408 59
= 13611 13612
spec 74 1 2416
spec 73 3645 13614
spec 13613 297 13615
refl 13608
law 13617
subst 13610 13603 13523 13616 13618
+ 1 13605
= 13606 13620
spec 53 1 2416
refl 13604
law 13623
subst 13621 52 1 13622 13624
subst 13607 13608 13524 13619 13625
* 5 358
+ 13560 59
= 13627 13628
spec 73 51 13614
spec 13629 13515 13630
subst 13602 13604 13524 13626 13631
refl 13551
law 13633
subst 13601 13549 13524 13632 13634
subst 13555 13556 13525 13599 13635
* 13518 1
+ 59 70
= 13637 13638
spec 80 1 2416
spec 79 5 13640
spec 13639 13516 13641
subst 13522 13551 13525 13636 13642
subst 13522 13525 13406 13548 13643
* 13 11943
* 13518 11974
= 13646 13637
= 11974 1
+ 13515 51
+ 13519 51
= 13650 1
+ 51 297
+ 3645 13652
+ 3906 358
+ 51 13570
= 13654 13655
+ 13448 8
+ 13448 1
+ 5 13658
= 13657 13659
all 13660
spec 34 3645 2416
spec 13661 51 13662
spec 13656 297 13663
+ 297 51
+ 3645 13665
+ 748 51
+ 3906 13667
= 13668 13570
+ 1 748
= 1765 13670
spec 15 297 2416
spec 13671 51 13672
refl 13666
law 13674
subst 13669 13665 13652 13673 13675
+ 13519 1
+ 3906 1765
= 13677 13678
+ 13448 5
+ 13680 1
= 13681 13657
all 13682
spec 23 3645 2416
spec 13683 297 13684
spec 13679 51 13685
subst 13651 13666 13653 13676 13686
subst 13651 13653 13516 13664 13687
s 13515
= 1 13650
+ 13515 0
s 13691
+ 13519 0
s 13693
= 13694 198
add0 13515
law 13696
refl 13692
law 13698
subst 13695 13691 13515 13697 13699
addS 13515 0
law 13701
subst 13651 13692 13689 13700 13702
refl 13649
law 13704
subst 13690 13649 13689 13703 13705
= 11974 198
= 11973 1
+ 51 132
* 13709 297
* 13652 748
= 13711 1
+ 297 3645
spec 13671 3645 13672
+ 13053 3645
* 51 748
+ 13716 3906
+ 1 3906
= 13717 13718
spec 56 297 2416
refl 13715
law 13721
subst 13719 13053 297 13720 13722
* 13652 1
+ 55 300
= 13724 13725
+ 51 5
* 13727 1
+ 55 59
= 13728 13729
all 13730
spec 80 51 2416
spec 13731 132 13732
spec 13726 297 13733
subst 13712 13715 13713 13723 13734
subst 13712 13713 13515 13714 13735
* 1 748
= 11973 13737
= 528 1
+ 132 51
= 11357 8906
spec 15 132 2416
spec 13741 51 13742
= 1 13665
= 13665 1
+ 132 0
s 13746
+ 297 0
s 13748
= 13749 198
add0 132
law 13751
refl 13747
law 13753
subst 13750 13746 132 13752 13754
addS 132 0
law 13756
subst 13745 13747 526 13755 13757
refl 13740
law 13759
subst 13744 13740 526 13758 13760
subst 13739 13740 13709 13743 13761
refl 11942
law 13763
subst 13738 526 13709 13762 13764
subst 13708 13710 13515 13736 13765
refl 11943
law 13767
subst 13707 11942 13515 13766 13768
subst 13648 13689 13649 13706 13769
subst 13648 13649 13516 13688 13770
refl 13645
law 13772
subst 13647 11943 13516 13771 13773
= 13373 11979
spec 12901 1 12902
refl 13369
law 13777
subst 13775 8 13 13776 13778
subst 13514 13645 13517 13774 13779
subst 13514 13517 13406 13644 13780
refl 13370
law 13782
subst 13513 13369 13406 13781 13783
subst 13401 13407 13399 13512 13784
subst 13400 13370 13399 13785 13783
+ 13396 13524
+ 13411 132
+ 13410 13788
+ 17 13789
+ 13790 13527
= 13791 1
+ 5222 13395
+ 13391 13793
+ 1 13794
+ 5 13795
+ 13409 13789
+ 13408 13797
+ 5 13798
+ 17 13799
= 13800 1
+ 5 13794
+ 1 13802
+ 17 13798
+ 5 13804
= 13805 8
= 13804 1
+ 5 13793
+ 13391 13808
+ 17 13797
+ 13408 13810
= 13811 13429
+ 17 13436
+ 13409 25
= 13813 13814
+ 5 118
= 13464 13816
all 13817
spec 34 5 2416
spec 13818 5222 13819
spec 13815 13395 13820
refl 13809
law 13822
subst 13812 13808 13397 13821 13823
+ 17 13429
+ 13408 25
= 13825 13826
spec 13818 13391 13819
spec 13827 13793 13828
subst 13807 13809 13398 13824 13829
refl 13803
law 13831
subst 13806 13802 13398 13830 13832
spec 13818 1 13819
spec 32 13794 13834
subst 13801 13803 13399 13833 13835
+ 13395 13524
+ 5 13837
+ 13789 13527
+ 17 13839
= 13840 25
= 13839 1
+ 5222 13394
+ 13391 13843
+ 1 13844
+ 13392 13845
+ 13409 13788
+ 13408 13847
+ 5 13848
+ 13410 13849
= 13850 1
+ 13392 13844
+ 1 13852
+ 13410 13848
+ 5 13854
= 13855 8
= 13854 1
+ 13392 13843
+ 13391 13858
+ 13410 13847
+ 13408 13860
= 13861 13429
+ 13410 13436
+ 13410 1
+ 13409 13864
= 13863 13865
+ 13449 1
+ 5 13867
= 13452 13868
all 13869
spec 34 13392 2416
spec 13870 5222 13871
spec 13866 13394 13872
refl 13859
law 13874
subst 13862 13858 13793 13873 13875
+ 13410 13429
+ 13408 13864
= 13877 13878
spec 13870 13391 13871
spec 13879 13843 13880
subst 13857 13859 13794 13876 13881
refl 13853
law 13883
subst 13856 13852 13794 13882 13884
+ 13410 8
+ 5 13864
= 13886 13887
spec 13870 1 13871
spec 13888 13844 13889
subst 13851 13853 13795 13885 13890
+ 13394 13524
+ 13392 13892
+ 13788 13527
+ 13410 13894
= 13895 13864
= 13894 1
+ 5222 117
+ 13391 13898
+ 1 13899
+ 13393 13900
+ 13409 132
+ 13408 13902
+ 5 13903
+ 13411 13904
= 13905 1
+ 13393 13899
+ 1 13907
+ 13411 13903
+ 5 13909
= 13910 8
= 13909 1
+ 13393 13898
+ 13391 13913
+ 13411 13902
+ 13408 13915
= 13916 13429
+ 13411 13436
+ 13409 13445
= 13918 13919
* 117 1364
+ 13921 8
+ 13921 1
+ 5 13923
= 13922 13924
all 13925
spec 34 13393 2416
spec 13926 5222 13927
spec 13920 117 13928
refl 13914
law 13930
subst 13917 13913 13843 13929 13931
+ 13411 13429
+ 13408 13445
= 13933 13934
spec 13926 13391 13927
spec 13935 13898 13936
subst 13912 13914 13844 13932 13937
refl 13908
law 13939
subst 13911 13907 13844 13938 13940
+ 13411 8
+ 5 13445
= 13942 13943
spec 13926 1 13927
spec 13944 13899 13945
subst 13906 13908 13845 13941 13946
+ 117 13524
+ 13393 13948
+ 132 13527
+ 13411 13950
= 13951 13445
= 13950 1
+ 117 13523
+ 1 13954
+ 132 13526
+ 5 13956
= 13957 8
= 13956 1
+ 117 5222
+ 13391 13960
+ 132 13409
+ 13408 13962
= 13963 13429
= 133 8902
spec 15 117 2416
spec 13965 5222 13966
refl 13961
law 13968
subst 13964 13960 13898 13967 13969
+ 132 13429
+ 13408 133
= 13971 13972
+ 297 8
+ 5 11357
= 13974 13975
all 13976
spec 34 117 2416
spec 13977 13391 13978
spec 13973 5222 13979
subst 13959 13961 13899 13970 13980
refl 13955
law 13982
subst 13958 13954 13899 13981 13983
+ 132 8
+ 5 133
= 13985 13986
spec 13977 1 13978
spec 13987 13523 13988
subst 13953 13955 13900 13984 13989
refl 13949
law 13991
subst 13952 13948 13900 13990 13992
+ 13788 1
+ 13411 133
= 13994 13995
+ 13921 5
+ 13997 1
= 13998 13922
all 13999
spec 23 13393 2416
spec 14000 117 14001
spec 13996 13524 14002
subst 13897 13949 13901 13993 14003
subst 13897 13901 13845 13947 14004
refl 13893
law 14006
subst 13896 13892 13845 14005 14007
+ 13789 1
+ 13410 13994
= 14009 14010
spec 13454 13394 13455
spec 14011 13524 14012
subst 13842 13893 13846 14008 14013
subst 13842 13846 13795 13891 14014
refl 13838
law 14016
subst 13841 13837 13795 14015 14017
+ 13790 1
+ 17 14009
= 14019 14020
spec 13466 13395 13467
spec 14021 13524 14022
subst 13792 13838 13796 14018 14023
subst 13792 13796 13399 13836 14024
+ 13396 12527
+ 13790 13383
= 14027 14019
= 13383 1
* 13516 1
* 13520 5
= 14031 1
* 13515 1
+ 55 14033
* 13519 5
+ 931 14035
= 14036 1
+ 1 14033
+ 5 14035
= 14039 8
= 14035 1
* 3645 1
+ 14042 300
* 3906 5
+ 14044 749
= 14045 1
+ 13391 300
+ 13408 749
= 14048 13429
= 751 13737
spec 66 297 2416
spec 14050 1 14051
refl 14047
law 14053
subst 14049 300 5222 14052 14054
+ 1 749
= 14045 14056
= 14044 1
* 132 5222
* 297 13409
= 14060 1
* 1 132
* 14062 297
* 13393 1
* 5 300
= 14064 14065
spec 86 1 2416
spec 85 132 14067
spec 14066 297 14068
* 333 297
* 298 748
= 14071 13737
spec 7491 1 7492
refl 14070
law 14074
subst 14072 333 14062 14073 14075
= 1 14071
* 298 1
* 297 59
= 14078 14079
spec 7432 1 7433
spec 14080 297 14081
subst 14077 14070 14059 14082 14075
subst 14061 14070 14063 14076 14083
subst 14061 14063 13391 14069 14084
* 132 300
* 297 749
= 14087 300
refl 14086
law 14089
subst 14088 300 5222 14052 14090
* 3906 1
* 297 751
= 14092 14093
spec 7432 297 7433
spec 14094 1 14095
subst 14058 14086 14059 14091 14096
subst 14058 14059 13391 14085 14097
refl 14043
law 14099
subst 14057 14042 13391 14098 14100
subst 14046 14047 13523 14055 14101
* 13519 1
+ 14092 751
= 14103 14104
* 13680 1
* 13448 1
+ 14107 59
= 14106 14108
all 14109
spec 80 3645 2416
spec 14110 297 14111
spec 14105 1 14112
subst 14041 14043 13523 14102 14113
refl 14038
law 14115
subst 14040 14033 13523 14114 14116
+ 1 14035
= 14036 14118
spec 56 1 2416
refl 14034
law 14121
subst 14119 55 1 14120 14122
subst 14037 14038 13524 14117 14123
* 13520 1
+ 55 14103
= 14125 14126
spec 13731 13515 13732
spec 14127 1 14128
subst 14032 14034 13524 14124 14129
= 13383 64
subst 14131 11943 13516 13771 13386
subst 14029 14030 13524 14130 14132
refl 14026
law 14134
subst 14028 12527 13524 14133 14135
+ 1 13383
= 13389 14137
= 13380 1
= 13380 8902
= 13379 1
= 13379 70
refl 13376
law 14143
subst 14142 11943 13516 13771 14144
subst 14141 13550 13403 13596 14145
refl 13377
law 14147
subst 14140 13376 13403 14146 14148
subst 14139 13432 13396 13470 14149
+ 13377 12527
refl 14151
law 14152
subst 14138 13377 13396 14150 14153
subst 13390 14026 13787 14136 14154
subst 13390 13787 13399 14025 14155
subst 13390 13399 13370 13786 14156
subst 13382 12527 17 13388 14157
subst 13375 13377 748 13378 14158
mp 13371 13372 14159
intro 14160
mp 13368 2416 14161
intro 14162
gen 14163
mp 13363 2416 14164
intro 14165
dne 14166
mp 13360 2416 14167
intro 14168
gen 14169
mp 1319 13356 14170
intro 14171
dne 14172
mp 1333 13350 14173
intro 14174
intro 14175
intro 14176
gen 14177
gen 14178
gen 14179
gen 14180
gen 14181
mp 1343 13343 14182
intro 14183
* 1485 554
+ 117 14185
= 14186 1
* 5 117
* 1 14188
* 1 2501
* 117 117
* 17 14191
* 1 14192
+ 17 2501
+ 5 14194
+ 14193 14195
+ 14190 14196
+ 14189 14197
+ 64 14198
* 5 554
+ 14200 117
* 14201 526
+ 14202 17
= 1 14203
= 14203 1
+ 14193 14194
+ 14190 14206
+ 14189 14207
+ 64 14208
+ 14209 5
* 5 3378
* 132 132
* 117 14212
* 5 14213
+ 117 3378
+ 14214 14215
+ 14211 14216
+ 7558 14217
+ 2500 14218
+ 14219 17
= 14220 1
+ 14208 5
+ 64 14222
+ 14218 17
+ 2500 14224
+ 2500 1
= 14225 14226
= 14224 1
+ 14207 5
+ 14189 14229
+ 14217 17
+ 7558 14231
+ 7558 1
= 14232 14233
= 14231 1
+ 14206 5
+ 14190 14236
+ 14216 17
+ 14211 14238
+ 14211 1
= 14239 14240
= 14238 1
+ 14194 5
+ 14193 14243
+ 14215 17
+ 14214 14245
+ 14214 1
= 14246 14247
= 14245 1
+ 5 2501
+ 17 14250
+ 117 25
+ 17 118
= 14252 14253
all 13987
spec 34 17 2416
spec 14255 5 14256
spec 14254 2501 14257
+ 2501 5
+ 17 14259
+ 3378 17
+ 117 14261
= 14262 118
+ 3378 1
+ 1 3378
= 14264 14265
spec 15 2501 2416
spec 14266 5 14267
refl 14260
law 14269
subst 14263 14259 14250 14268 14270
+ 14215 1
+ 117 14264
= 14272 14273
+ 11440 1
= 14275 13985
all 14276
spec 23 17 2416
spec 14277 2501 14278
spec 14274 5 14279
subst 14249 14260 14251 14271 14280
subst 14249 14251 14195 14258 14281
refl 14244
law 14283
subst 14248 14243 14195 14282 14284
+ 14216 1
+ 14214 14272
= 14286 14287
* 297 297
* 132 14289
* 17 14290
+ 14291 5
+ 14292 1
+ 14291 8
= 14293 14294
all 14295
spec 23 14193 2416
spec 14296 14194 14297
spec 14288 5 14298
subst 14242 14244 14196 14285 14299
refl 14237
law 14301
subst 14241 14236 14196 14300 14302
+ 14217 1
+ 14211 14286
= 14304 14305
* 17 3645
+ 14307 5
+ 14308 1
+ 14307 8
= 14309 14310
all 14311
spec 23 14190 2416
spec 14312 14206 14313
spec 14306 5 14314
subst 14235 14237 14197 14303 14315
refl 14230
law 14317
subst 14234 14229 14197 14316 14318
+ 14218 1
+ 7558 14304
= 14320 14321
+ 7561 5
+ 14323 1
+ 7561 8
= 14324 14325
all 14326
spec 23 14189 2416
spec 14327 14207 14328
spec 14322 5 14329
subst 14228 14230 14198 14319 14330
refl 14223
law 14332
subst 14227 14222 14198 14331 14333
+ 14219 1
+ 2500 14320
= 14335 14336
+ 14259 1
+ 2501 8
= 14338 14339
all 14340
spec 23 64 2416
spec 14341 14208 14342
spec 14337 5 14343
subst 14221 14223 14199 14334 14344
= 14203 42
= 14202 1
+ 14190 17
+ 64 14348
+ 51 117
* 14349 14350
+ 14211 117
+ 2500 14352
* 14353 13709
= 14354 1
+ 64 14189
+ 14356 14207
+ 2500 7558
+ 14358 1
+ 2500 14233
= 14359 14360
spec 14341 14189 14342
spec 14361 14207 14362
* 64 14350
* 14348 14350
+ 14364 14365
* 2500 13709
* 14352 13709
+ 14367 14368
= 14369 1
+ 14356 14365
+ 14358 14368
= 14372 14359
= 14368 1
+ 14190 14193
+ 14375 14194
+ 14211 14214
+ 14377 1
+ 14211 14247
= 14378 14379
spec 14312 14193 14313
spec 14380 14194 14381
* 14190 14350
* 17 14350
+ 14383 14384
* 14211 13709
* 117 13709
+ 14386 14387
= 14388 1
+ 14375 14384
+ 14377 14387
= 14391 14378
= 14387 1
+ 13563 2501
* 117 51
+ 14395 3378
= 14396 14265
spec 53 17 2416
refl 14394
law 14399
subst 14397 13563 17 14398 14400
* 117 358
+ 14395 258
= 14402 14403
* 132 8
+ 331 333
= 14405 14406
all 14407
spec 74 17 2416
spec 14408 51 14409
spec 14404 117 14410
subst 14393 14394 14194 14401 14411
refl 14390
law 14413
subst 14392 14384 14194 14412 14414
+ 1 14387
= 14388 14416
= 14386 1
* 14190 51
* 14190 117
+ 14419 14420
* 14211 51
* 14211 132
+ 14422 14423
= 14424 1
+ 14190 14420
+ 14211 14423
= 14427 14240
= 14423 1
* 2501 117
* 1 14430
* 3378 132
* 5 14432
= 14433 59
* 3378 1
* 117 333
= 14435 14436
spec 7445 117 7446
spec 14437 117 14438
refl 14431
law 14440
subst 14434 14430 14192 14439 14441
* 14211 1
* 5 14435
= 14443 14444
spec 85 2501 14067
spec 14445 117 14446
subst 14429 14431 14193 14442 14447
refl 14426
law 14449
subst 14428 14420 14193 14448 14450
+ 1 14423
= 14424 14452
spec 53 14190 2416
refl 14421
law 14455
subst 14453 14419 14190 14454 14456
subst 14425 14426 14375 14451 14457
* 14211 358
+ 14422 14443
= 14459 14460
* 14307 8
* 14307 5
* 14307 1
+ 14463 14464
= 14462 14465
all 14466
spec 74 14190 2416
spec 14467 51 14468
spec 14461 117 14469
subst 14418 14421 14375 14458 14470
refl 14385
law 14472
subst 14417 14383 14375 14471 14473
subst 14389 14390 14376 14415 14474
* 14352 1
+ 14443 258
= 14476 14477
* 14308 1
+ 14464 59
= 14479 14480
all 14481
spec 80 14190 2416
spec 14482 17 14483
spec 14478 14350 14484
subst 14374 14385 14376 14475 14485
subst 14374 14376 14207 14382 14486
refl 14371
law 14488
subst 14373 14365 14207 14487 14489
+ 1 14368
= 14369 14491
= 14367 1
* 64 51
* 64 117
+ 14494 14495
* 2500 51
+ 14497 7779
= 14498 1
+ 64 14495
+ 2500 7779
= 14501 14226
* 2500 1
* 5 70
= 14503 14504
spec 85 5 14067
spec 14505 117 14506
refl 14500
law 14508
subst 14502 14495 14189 14507 14509
+ 1 7779
= 14498 14511
spec 53 64 2416
refl 14496
law 14514
subst 14512 14494 64 14513 14515
subst 14499 14500 14356 14510 14516
* 2500 358
+ 14497 14503
= 14518 14519
* 2501 8
* 2501 5
+ 14522 7538
= 14521 14523
all 14524
spec 74 64 2416
spec 14525 51 14526
spec 14520 117 14527
subst 14493 14496 14356 14517 14528
refl 14366
law 14530
subst 14492 14364 14356 14529 14531
subst 14370 14371 14357 14490 14532
* 14353 1
+ 14503 14476
= 14534 14535
* 14259 1
+ 7538 59
= 14537 14538
all 14539
spec 80 64 2416
spec 14540 14348 14541
spec 14536 14350 14542
subst 14355 14366 14357 14533 14543
subst 14355 14357 14209 14363 14544
* 14349 370
* 14353 526
= 14547 14534
= 526 1
+ 117 51
spec 13965 51 13966
= 1 13740
= 13740 1
+ 117 0
s 14554
= 13747 198
add0 117
law 14557
refl 14555
law 14559
subst 14556 14554 117 14558 14560
addS 117 0
law 14562
subst 14553 14555 370 14561 14563
refl 14550
law 14565
subst 14552 14550 370 14564 14566
subst 14549 14550 14350 14551 14567
refl 14546
law 14569
subst 14548 370 14350 14568 14570
* 1 526
= 14202 14572
= 14201 1
+ 64 14190
+ 14575 17
+ 2500 14211
+ 14577 1
+ 2500 14240
= 14578 14579
spec 14341 14190 14342
spec 14580 17 14581
= 14201 11636
= 14200 1
* 1 14250
* 5 25
+ 2500 59
= 14586 14587
spec 73 5 13614
spec 14588 2501 14589
= 14200 59
= 554 1
= 554 42
= 333 14062
spec 66 117 2416
spec 14594 17 14595
refl 1299
law 14597
subst 14593 495 2501 14596 14598
subst 14592 14259 14250 14268 14599
refl 1302
law 14601
subst 14591 1299 14250 14600 14602
subst 14584 14585 14575 14590 14603
refl 1303
law 14605
subst 14583 1302 14575 14604 14606
subst 14574 14576 14349 14582 14607
refl 1304
law 14609
subst 14573 1303 14349 14608 14610
subst 14347 14546 14351 14571 14611
subst 14347 14351 14209 14545 14612
refl 1305
law 14614
subst 14346 1304 14209 14613 14615
subst 14205 14210 14199 14345 14616
subst 14204 1305 14199 14617 14615
+ 14193 14250
+ 14190 14619
+ 14189 14620
+ 64 14621
+ 17 14622
+ 17 3378
+ 14214 14624
+ 14211 14625
+ 7558 14626
+ 2500 14627
+ 117 14628
= 14629 1
+ 17 14621
+ 64 14631
+ 117 14627
+ 2500 14633
= 14634 14226
= 14633 1
+ 17 14620
+ 14189 14637
+ 117 14626
+ 7558 14639
= 14640 14233
= 14639 1
+ 17 14619
+ 14190 14643
+ 117 14625
+ 14211 14645
= 14646 14240
= 14645 1
+ 14193 14251
+ 117 14624
+ 14214 14650
= 14651 14247
refl 14649
law 14653
subst 14652 14251 14195 14258 14654
+ 117 14247
+ 14214 118
= 14656 14657
spec 14255 14193 14256
spec 14658 14250 14659
subst 14648 14649 14196 14655 14660
refl 14644
law 14662
subst 14647 14643 14196 14661 14663
+ 117 14240
+ 14211 118
= 14665 14666
spec 14255 14190 14256
spec 14667 14619 14668
subst 14642 14644 14197 14664 14669
refl 14638
law 14671
subst 14641 14637 14197 14670 14672
+ 117 14233
+ 7558 118
= 14674 14675
spec 14255 14189 14256
spec 14676 14620 14677
subst 14636 14638 14198 14673 14678
refl 14632
law 14680
subst 14635 14631 14198 14679 14681
+ 117 14226
+ 2500 118
= 14683 14684
spec 14255 64 14256
spec 14685 14621 14686
subst 14630 14632 14199 14682 14687
= 14186 118
= 14185 1
+ 1 4875
+ 51 14691
* 14692 14250
+ 5 7509
+ 51 14694
* 14695 14624
= 14696 1
+ 14189 14375
+ 64 14698
+ 14250 14699
+ 7558 14377
+ 2500 14701
+ 14624 14702
= 14703 1
+ 14193 2501
+ 14190 14705
+ 14189 14706
+ 64 14707
+ 5 14708
+ 14214 3378
+ 14211 14710
+ 7558 14711
+ 2500 14712
+ 17 14713
= 14714 1
+ 5 14707
+ 64 14716
+ 17 14712
+ 2500 14718
= 14719 14226
= 14718 1
+ 5 14706
+ 14189 14722
+ 17 14711
+ 7558 14724
= 14725 14233
= 14724 1
+ 5 14705
+ 14190 14728
+ 17 14710
+ 14211 14730
= 14731 14240
+ 17 14247
+ 14214 25
= 14733 14734
spec 13818 14193 13819
spec 14735 2501 14736
refl 14729
law 14738
subst 14732 14728 14619 14737 14739
+ 17 14240
+ 14211 25
= 14741 14742
spec 13818 14190 13819
spec 14743 14705 14744
subst 14727 14729 14620 14740 14745
refl 14723
law 14747
subst 14726 14722 14620 14746 14748
+ 17 14233
+ 7558 25
= 14750 14751
spec 13818 14189 13819
spec 14752 14706 14753
subst 14721 14723 14621 14749 14754
refl 14717
law 14756
subst 14720 14716 14621 14755 14757
+ 17 14226
+ 2500 25
= 14759 14760
spec 13818 64 13819
spec 14761 14707 14762
subst 14715 14717 14622 14758 14763
+ 2501 14699
+ 5 14765
+ 3378 14702
+ 17 14767
= 14768 25
= 14767 1
+ 2501 14698
+ 64 14771
+ 3378 14701
+ 2500 14773
= 14774 14226
= 14773 1
+ 2501 14375
+ 14189 14777
+ 3378 14377
+ 7558 14779
= 14780 14233
= 14779 1
+ 2501 14193
+ 14190 14783
+ 3378 14214
+ 14211 14785
= 14786 14240
spec 14266 14193 14267
refl 14784
law 14789
subst 14787 14783 14705 14788 14790
+ 3378 14240
+ 14211 14264
= 14792 14793
+ 3645 8
+ 3645 1
+ 5 14796
= 14795 14797
all 14798
spec 34 2501 2416
spec 14799 14190 14800
spec 14794 14193 14801
subst 14782 14784 14706 14791 14802
refl 14778
law 14804
subst 14781 14777 14706 14803 14805
+ 3378 14233
+ 7558 14264
= 14807 14808
spec 14799 14189 14800
spec 14809 14375 14810
subst 14776 14778 14707 14806 14811
refl 14772
law 14813
subst 14775 14771 14707 14812 14814
+ 3378 14226
+ 2500 14264
= 14816 14817
spec 14799 64 14800
spec 14818 14698 14819
subst 14770 14772 14708 14815 14820
refl 14766
law 14822
subst 14769 14765 14708 14821 14823
+ 14624 1
+ 17 14264
= 14825 14826
spec 13466 2501 13467
spec 14827 14699 14828
subst 14704 14766 14709 14824 14829
subst 14704 14709 14622 14764 14830
* 51 14250
* 14691 14250
+ 14832 14833
* 51 14624
* 14694 14624
+ 14835 14836
= 14837 1
+ 14250 14833
+ 14624 14836
= 14840 14825
= 14836 1
+ 14189 14193
+ 14575 14843
+ 7558 14214
+ 14577 14845
= 14846 1
+ 14190 14843
+ 64 14848
+ 14211 14845
+ 2500 14850
= 14851 14226
+ 14211 14233
+ 7558 14240
= 14853 14854
+ 14307 1
+ 5 14856
= 14310 14857
all 14858
spec 34 14190 2416
spec 14859 14189 14860
spec 14855 14193 14861
refl 14849
law 14863
subst 14852 14848 14698 14862 14864
spec 14580 14843 14581
subst 14847 14849 14699 14865 14866
* 4875 14250
+ 14585 14868
* 5 14624
* 7509 14624
+ 14870 14871
= 14872 1
+ 14575 14868
+ 14577 14871
= 14875 14578
= 14871 1
* 4875 5
* 4875 2501
+ 14878 14879
* 7509 17
* 7509 3378
+ 14881 14882
= 14883 1
+ 14189 14879
+ 7558 14882
= 14886 14233
= 14882 1
* 117 2501
* 1 14889
* 132 3378
* 5 14891
= 14892 59
= 14891 1
* 495 117
* 553 132
= 14896 14062
refl 14895
law 14898
subst 14897 495 2501 14596 14899
= 1 14896
* 553 1
* 132 258
= 14902 14903
all 14080
spec 86 117 2416
spec 14905 17 14906
spec 14904 117 14907
subst 14901 14895 14889 14908 14899
subst 14894 14895 14430 14900 14909
subst 14894 14430 14192 14439 14910
refl 14890
law 14912
subst 14893 14889 14192 14911 14913
* 7509 1
* 5 333
= 14915 14916
spec 85 117 14067
spec 14917 2501 14918
subst 14888 14890 14193 14914 14919
refl 14885
law 14921
subst 14887 14879 14193 14920 14922
+ 1 14882
= 14883 14924
= 14881 1
* 1 153
* 5 151
= 14928 59
spec 14594 5 14595
refl 14927
law 14931
subst 14929 153 14188 14930 14932
spec 14917 5 14918
subst 14926 14927 14189 14933 14934
refl 14880
law 14936
subst 14925 14878 14189 14935 14937
subst 14884 14885 14843 14923 14938
* 7509 25
+ 14881 14915
= 14940 14941
* 7511 8
* 7511 5
+ 14944 7512
= 14943 14945
all 14946
spec 74 4875 2416
spec 14947 5 14948
spec 14942 2501 14949
subst 14877 14880 14843 14939 14950
refl 14874
law 14952
subst 14876 14868 14843 14951 14953
+ 1 14871
= 14872 14955
refl 14869
law 14957
subst 14956 14585 14575 14590 14958
subst 14873 14874 14844 14954 14959
* 14694 1
+ 59 14915
= 14961 14962
spec 79 4875 13640
spec 14963 14250 14964
subst 14842 14869 14844 14960 14965
subst 14842 14844 14699 14867 14966
refl 14839
law 14968
subst 14841 14833 14699 14967 14969
+ 1 14836
= 14837 14971
= 14835 1
* 51 2501
+ 931 14974
* 51 3378
+ 9614 14976
= 14977 1
+ 5 14974
+ 17 14976
= 14980 25
spec 56 2501 2416
refl 14979
law 14983
subst 14981 14974 2501 14982 14984
+ 1 14976
= 14977 14986
spec 56 5 2416
refl 14975
law 14989
subst 14987 931 5 14988 14990
subst 14978 14979 14250 14985 14991
* 51 25
+ 9614 55
= 14993 14994
* 51 8
+ 931 55
= 14996 14997
all 14998
spec 74 51 2416
spec 14999 5 15000
spec 14995 2501 15001
subst 14973 14975 14250 14992 15002
refl 14834
law 15004
subst 14972 14832 14250 15003 15005
subst 14838 14839 14700 14970 15006
* 14695 1
+ 55 14961
= 15008 15009
spec 13731 14691 13732
spec 15010 14250 15011
subst 14697 14834 14700 15007 15012
subst 14697 14700 14622 14831 15013
* 14692 1299
* 14695 554
= 15016 15008
refl 15015
law 15018
subst 15017 1299 14250 14600 15019
* 1 554
= 14185 15021
= 1485 1
+ 14691 51
+ 14694 51
= 15025 1
+ 51 4875
+ 1 15027
+ 5 358
+ 51 8
= 15029 15030
spec 34 1 2416
spec 33 51 15032
spec 15031 4875 15033
+ 4875 51
+ 1 15035
+ 7509 51
+ 5 15037
= 15038 8
+ 7509 1
+ 1 7509
= 15040 15041
spec 15 4875 2416
spec 15042 51 15043
refl 15036
law 15045
subst 15039 15035 15027 15044 15046
+ 14694 1
+ 5 15040
= 15048 15049
spec 22 4875 13509
spec 15050 51 15051
subst 15026 15036 15028 15047 15052
subst 15026 15028 14692 15034 15053
s 14691
= 1 15025
+ 14691 0
s 15057
+ 14694 0
s 15059
= 15060 198
add0 14691
law 15062
refl 15058
law 15064
subst 15061 15057 14691 15063 15065
addS 14691 0
law 15067
subst 15026 15058 15055 15066 15068
refl 15024
law 15070
subst 15056 15024 15055 15069 15071
= 1485 198
= 533 1
* 14350 1
* 13709 5
= 15076 1
+ 55 258
+ 931 331
= 15079 1
+ 1 258
+ 5 331
= 15082 8
spec 14594 1 14595
refl 15081
law 15085
subst 15083 258 4875 15084 15086
+ 1 331
= 15079 15088
refl 15078
law 15090
subst 15089 55 1 14120 15091
subst 15080 15081 14691 15087 15092
* 13709 1
+ 55 333
= 15094 15095
spec 13731 117 13732
spec 15096 1 15097
subst 15077 15078 14691 15093 15098
= 533 64
refl 375
law 15101
subst 15100 370 14350 14568 15102
subst 15074 15075 14691 15099 15103
refl 1298
law 15105
subst 15073 375 14691 15104 15106
subst 15023 15055 15024 15072 15107
subst 15023 15024 14692 15054 15108
refl 1300
law 15110
subst 15022 1298 14692 15109 15111
subst 14690 15015 14693 15020 15112
subst 14690 14693 14622 15014 15113
refl 1301
law 15115
subst 14689 1300 14622 15114 15116
subst 14187 14623 14199 14688 15117
subst 14187 14199 1305 14618 15118
gen 15119
gen 15120
gen 15121
gen 15122
mp 1310 14184 15123
intro 15124
imp 392 12928
all 15126
imp 15127 89
all 15128
imp 15129 89
imp 209 15130
all 15131
spec 15131 1 2416
spec 97 1 2416
mp 97 15133 15134
intro 15135
imp 374 12928
all 15137
imp 15138 89
all 15139
imp 15140 89
imp 441 15141
imp 15131 15142
all 15143
= 7 0
imp 15145 89
all 15146
imp 15147 89
imp 15148 1288
all 15149
imp 15150 89
all 15151
imp 15152 89
imp 102 15153
ind 15131
* 6 117
s 15156
* 15157 1
* 952 0
s 15159
= 15158 15160
imp 15161 89
all 15162
imp 15163 89
imp 15148 15164
all 15165
spec 15151 0 2416
spec 186 1 2416
imp 102 191
imp 1133 15169
imp 113 9726
imp 922 15171
all 15172
spec 130 198 2416
spec 15173 0 15174
spec 15170 1 15175
mp 15148 15176 2416
spec 102 1 2416
mp 102 15177 15178
mp 185 15168 15179
intro 15180
dne 15181
intro 15182
gen 15183
mp 15166 15167 15184
intro 15185
intro 15186
mp 15154 15155 15187
spec 12486 5 12487
mp 107 15189 12489
mp 441 15190 2416
mp 209 2416 15191
= 7 526
imp 15193 89
all 15194
imp 15195 89
* 11974 17
s 15197
= 12938 15198
imp 15199 89
all 15200
imp 15201 89
imp 15196 15202
all 15203
imp 15204 89
all 15205
imp 15206 89
* 1242 5
= 15208 13141
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
all 15213
= 118 117
imp 15215 89
all 15216
imp 15217 89
* 1359 5
= 15219 13152
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 494 15226
imp 13089 15227
imp 11972 15228
imp 718 15229
imp 11520 12022
imp 362 15231
all 15232
* 1504 5
s 13177
= 15234 15235
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 441 15242
imp 5414 15243
imp 15233 15244
imp 12018 15245
all 15246
= 358 1364
imp 15248 89
all 15249
imp 15250 89
= 59 1027
imp 15252 89
all 15253
imp 15254 89
imp 1230 15255
imp 362 15256
all 15257
* 1536 5
* 11214 1
s 15260
= 15259 15261
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 441 15268
imp 927 15269
imp 15258 15270
imp 15251 15271
all 15272
all 15273
spec 1258 117 2416
spec 15274 17 15275
spec 15247 17 15276
spec 15230 5 15277
mp 1226 15278 2416
mp 1237 15279 2416
spec 97 17 2416
mp 15218 15280 15281
mp 678 15282 2416
= 7 528
imp 15284 89
all 15285
imp 15286 89
* 13279 17
s 15288
= 13311 15289
imp 15290 89
all 15291
imp 15292 89
imp 15287 15293
all 15294
imp 15295 89
all 15296
imp 15297 89
= 7 1063
imp 15299 89
all 15300
imp 15301 89
* 12239 1
* 12270 17
s 15304
= 15303 15305
imp 15306 89
all 15307
imp 15308 89
imp 15302 15309
all 15310
imp 15311 89
all 15312
imp 15313 89
* 132 15289
+ 15315 17
* 13279 15316
s 15317
= 13311 15318
imp 15319 89
all 15320
imp 15321 89
imp 15287 15322
all 15323
* 17 13141
+ 15325 1
spec 15312 15326 2416
* 1536 1
= 15328 5
imp 15329 89
all 15330
imp 15331 89
s 13383
* 12987 15333
* 117 15333
+ 15335 5
* 11974 15336
s 15337
= 1 15318
* 13279 1
s 15340
* 132 15341
+ 15342 1
* 13279 15343
s 15344
* 13281 15341
= 15345 15346
* 12270 1
s 15348
* 5 15349
+ 15350 1
* 12270 15351
s 15352
* 12270 5
s 15354
* 15355 15349
= 15353 15356
all 15357
spec 1269 11974 2416
spec 15358 117 15359
spec 15347 5 15360
refl 15338
law 15362
subst 15339 15338 15334 15361 15363
imp 4877 89
* 13281 15289
= 13311 15366
imp 15367 89
all 15368
imp 15369 89
* 12270 297
s 15371
= 15328 15372
imp 15373 89
all 15374
imp 15375 89
* 15372 5
= 15328 15377
imp 15378 89
all 15379
imp 15380 89
imp 15376 15381
= 13232 17
imp 15383 89
all 15384
imp 15385 89
= 13232 69
imp 15387 89
all 15388
imp 15389 89
imp 15386 15390
all 15391
* 198 748
s 15393
spec 1163 15394 2416
spec 15392 12987 15395
spec 15382 15333 15396
= 15303 15372
imp 15398 89
all 15399
imp 15400 89
imp 13308 15401
spec 15402 1 2416
spec 215 1 2416
spec 214 132 15404
spec 460 1 2416
spec 459 132 15406
mp 15287 15407 2416
mp 11365 15405 15408
mp 15365 15409 2416
mp 562 15403 15410
mp 13315 15397 15411
mp 15370 2416 15412
intro 15413
* 12270 117
s 15415
* 15372 15416
= 15303 15417
imp 15418 89
all 15419
imp 15420 89
subst 463 1 132 2416 2512
* 1063 1027
s 15423
* 15424 1
= 15425 5
imp 15426 89
all 15427
imp 15428 89
* 15333 12987
= 1 15366
* 13281 1
* 1 13281
= 15432 15433
spec 66 12987 2416
spec 15434 15333 15435
refl 15334
law 15437
subst 15431 15334 15430 15436 15438
* 11184 1
= 15440 15289
imp 15441 89
all 15442
imp 15443 89
= 15425 15416
imp 15445 89
all 15446
imp 15447 89
* 15416 5
= 15425 15449
imp 15450 89
all 15451
imp 15452 89
imp 15448 15453
* 1758 990
s 15455
* 15456 1
= 15457 17
imp 15458 89
all 15459
imp 15460 89
= 15457 69
imp 15462 89
all 15463
imp 15464 89
imp 15461 15465
all 15466
spec 1163 11155 2416
spec 15467 15333 15468
spec 15454 12987 15469
* 11155 17
= 15471 15333
spec 15442 17 2416
mp 15472 15473 2416
intro 15474
mp 15444 15470 15475
subst 15429 15430 15334 15439 15476
subst 15421 132 1 15422 15477
mp 15370 2416 15478
intro 15479
mp 15365 15414 15480
intro 15481
dne 15482
subst 15332 15334 15338 15364 15483
intro 15484
gen 15485
mp 15324 15327 15486
intro 15487
mp 15314 2416 15488
intro 15489
gen 15490
mp 15211 2416 15491
intro 15492
dne 15493
mp 15298 2416 15494
intro 15495
gen 15496
mp 15214 15283 15497
intro 15498
dne 15499
mp 15207 2416 15500
intro 15501
gen 15502
mp 15129 15192 15503
intro 15504
dne 15505
intro 15506
intro 15507
gen 15508
mp 15144 15188 15509
mp 15132 15136 15510
intro 15511
intro 15512
gen 15513
gen 15514
mp 1297 15125 15515
intro 15516
s 153
* 17 15518
+ 15519 5
* 117 15520
s 15521
= 15522 1
* 17 17
* 5 15524
* 1 15525
+ 7805 2500
+ 15526 15527
+ 51 15528
s 495
* 15530 15518
= 1 15531
= 15531 1
+ 51 2500
+ 51 7805
* 15534 15535
+ 51 2501
+ 51 14188
* 15537 15538
= 15539 1
+ 15526 2500
+ 15535 15541
* 5 14192
+ 15543 2501
+ 15538 15544
= 15545 1
+ 7805 15541
+ 51 15547
+ 14188 15544
+ 51 15549
= 15550 358
+ 15543 1
+ 14188 15552
+ 14188 1
+ 15543 15554
= 15553 15555
+ 7479 8
+ 7479 1
+ 5 15558
= 15557 15559
all 15560
spec 34 7805 2416
spec 15561 15526 15562
spec 15556 2500 15563
refl 15548
law 15565
subst 15551 15547 15528 15564 15566
+ 15538 1
+ 51 15554
= 15568 15569
+ 13727 1
= 15571 15030
all 15572
spec 23 51 2416
spec 15573 7805 15574
spec 15570 15541 15575
subst 15546 15548 15529 15567 15576
* 51 15535
* 2500 15535
+ 15578 15579
* 51 15538
* 2501 15538
+ 15581 15582
= 15583 1
+ 15535 15579
+ 15538 15582
= 15586 15568
= 15582 1
+ 2500 15526
+ 2501 1
+ 1 2501
= 15590 15591
spec 15 2500 2416
spec 15592 15526 15593
* 2500 7805
+ 14497 15595
* 2501 51
* 2501 14188
+ 15597 15598
= 15599 1
+ 2500 15595
+ 2501 15598
= 15602 15590
= 15598 1
* 1 15524
* 5 15605
* 5 14191
* 17 15607
= 15608 1
* 64 15524
spec 14505 15524 14506
* 59 15524
* 69 14191
* 1 14191
= 15613 15614
= 70 7805
spec 66 5 2416
spec 15616 1 15617
refl 15612
law 15619
subst 15615 59 64 15618 15620
= 1 15613
spec 7458 1 7459
spec 84 15524 15623
subst 15622 15612 15606 15624 15620
subst 15609 15612 15610 15621 15625
subst 15609 15610 15526 15611 15626
* 17 7805
* 5 15628
* 117 14188
* 17 15630
= 15631 70
= 15630 1
* 7805 17
* 14188 1
* 5 258
= 15635 15636
spec 85 17 14067
spec 15637 17 15638
* 70 17
* 153 117
= 15641 4875
spec 7544 1 7545
refl 15640
law 15644
subst 15642 70 7805 15643 15645
= 1 15641
spec 7445 1 7446
spec 7457 17 15648
subst 15647 15640 15628 15649 15645
subst 15633 15640 15634 15646 15650
subst 15633 15634 15605 15639 15651
refl 15629
law 15653
subst 15632 15628 15605 15652 15654
spec 7540 7805 7541
subst 15604 15629 15606 15655 15656
subst 15604 15606 15526 15627 15657
refl 15601
law 15659
subst 15603 15595 15526 15658 15660
+ 1 15598
= 15599 15662
spec 53 2500 2416
refl 15596
law 15665
subst 15663 14497 2500 15664 15666
subst 15600 15601 15589 15661 15667
* 2501 358
+ 15597 7538
= 15669 15670
* 3378 8
* 3378 5
+ 15673 14435
= 15672 15674
all 15675
spec 74 2500 2416
spec 15676 51 15677
spec 15671 7805 15678
subst 15588 15596 15589 15668 15679
subst 15588 15589 15541 15594 15680
refl 15585
law 15682
subst 15587 15579 15541 15681 15683
+ 1 15582
= 15583 15685
= 15581 1
* 51 51
* 51 7805
+ 15688 15689
* 51 14188
+ 15688 15691
= 15692 1
+ 51 15689
+ 51 15691
= 15695 358
spec 56 7805 2416
refl 15694
law 15698
subst 15696 15689 7805 15697 15699
+ 1 15691
= 15692 15701
spec 56 51 2416
refl 15690
law 15704
subst 15702 15688 51 15703 15705
subst 15693 15694 15535 15700 15706
* 51 358
+ 15688 55
= 15708 15709
spec 14999 51 15000
spec 15710 7805 15711
subst 15687 15690 15535 15707 15712
refl 15580
law 15714
subst 15686 15578 15535 15713 15715
subst 15584 15585 15542 15684 15716
* 15537 1
+ 55 7538
= 15718 15719
spec 13731 2500 13732
spec 15720 15535 15721
subst 15540 15580 15542 15717 15722
subst 15540 15542 15529 15577 15723
* 15534 1260
* 15537 15518
= 15726 15718
= 15518 1
+ 7805 51
+ 1 14188
= 15554 15730
spec 15 7805 2416
spec 15731 51 15732
s 7805
+ 14188 51
= 1 15735
= 15735 1
+ 7805 0
s 15738
+ 14188 0
s 15740
= 15741 198
add0 7805
law 15743
refl 15739
law 15745
subst 15742 15738 7805 15744 15746
addS 7805 0
law 15748
subst 15737 15739 15734 15747 15749
refl 15729
law 15751
subst 15736 15729 15734 15750 15752
= 15518 198
refl 1260
law 15755
subst 15754 70 7805 15643 15756
subst 15728 15734 15729 15753 15757
subst 15728 15729 15535 15733 15758
refl 15725
law 15760
subst 15727 1260 15535 15759 15761
* 1 15518
= 15531 15763
= 15530 1
+ 2500 51
spec 15592 51 15593
s 2500
+ 2501 51
= 1 15769
= 15769 1
+ 2500 0
s 15772
+ 2501 0
s 15774
= 15775 198
add0 2500
law 15777
refl 15773
law 15779
subst 15776 15772 2500 15778 15780
addS 2500 0
law 15782
subst 15771 15773 15768 15781 15783
refl 15766
law 15785
subst 15770 15766 15768 15784 15786
= 15530 198
refl 1265
law 15789
subst 15788 69 2500 7546 15790
subst 15765 15768 15766 15787 15791
subst 15765 15766 15534 15767 15792
refl 1266
law 15794
subst 15764 1265 15534 15793 15795
subst 15533 15725 15536 15762 15796
subst 15533 15536 15529 15724 15797
subst 15532 1266 15529 15798 15795
+ 15528 51
+ 14188 2501
+ 15543 15801
+ 15802 51
= 15803 1
+ 51 15527
+ 15526 15805
+ 15543 358
+ 51 15552
= 15807 15808
* 17 14213
+ 15810 8
+ 15810 1
+ 5 15812
= 15811 15813
all 15814
spec 34 15526 2416
spec 15815 51 15816
spec 15809 15527 15817
+ 15527 51
+ 15526 15819
+ 15801 51
+ 15543 15821
= 15822 15552
= 15821 1
+ 7805 15534
+ 14188 358
= 15826 15569
spec 15561 51 15562
spec 15827 2500 15828
+ 7805 15766
+ 14188 15769
= 15831 15554
refl 15830
law 15833
subst 15832 15766 15534 15767 15834
+ 15801 1
+ 14188 15590
= 15836 15837
+ 7479 5
+ 15839 1
= 15840 15557
all 15841
spec 23 7805 2416
spec 15842 2500 15843
spec 15838 51 15844
subst 15824 15830 15825 15835 15845
subst 15824 15825 15805 15829 15846
refl 15820
law 15848
subst 15823 15819 15805 15847 15849
+ 15802 1
+ 15543 15836
= 15851 15852
+ 15810 5
+ 15854 1
= 15855 15811
all 15856
spec 23 15526 2416
spec 15857 15527 15858
spec 15853 51 15859
subst 15804 15820 15806 15850 15860
subst 15804 15806 15529 15818 15861
s 15528
= 1 15803
+ 15528 0
s 15865
+ 15802 0
s 15867
= 15868 198
add0 15528
law 15870
refl 15866
law 15872
subst 15869 15865 15528 15871 15873
addS 15528 0
law 15875
subst 15804 15866 15863 15874 15876
refl 15800
law 15878
subst 15864 15800 15863 15877 15879
= 15522 198
= 15521 1
* 1 2500
+ 15883 5
+ 1 15884
* 17 15885
* 5 2501
+ 15887 17
+ 5 15888
* 117 15889
= 15890 1
* 17 15884
+ 70 15892
* 117 15888
+ 153 15894
= 15895 1
+ 7805 15892
+ 14188 15894
= 15898 15554
= 15894 1
* 17 15883
+ 15901 69
* 117 15887
+ 15903 495
= 15904 1
+ 15526 69
+ 15543 495
= 15907 15552
refl 15906
law 15909
subst 15908 69 2500 7546 15910
+ 1 495
= 15904 15912
= 15903 1
* 17 2500
* 1 15915
* 5 14889
= 15917 59
= 14889 1
* 2500 17
spec 7540 17 7541
* 69 17
= 14895 4875
refl 15922
law 15924
subst 15923 69 2500 7546 15925
= 1 14895
spec 7790 17 7791
subst 15927 15922 15915 15928 15925
subst 15919 15922 15920 15926 15929
subst 15919 15920 15525 15921 15930
refl 15916
law 15932
subst 15918 15915 15525 15931 15933
* 7805 2500
spec 15637 2500 15638
* 70 2500
* 153 2501
= 15938 14190
refl 15937
law 15940
subst 15939 70 7805 15643 15941
= 1 15938
spec 7457 2500 15648
subst 15943 15937 15901 15944 15941
subst 15914 15937 15935 15942 15945
subst 15914 15935 15916 15936 15946
subst 15914 15916 15526 15934 15947
refl 15902
law 15949
subst 15913 15901 15526 15948 15950
subst 15905 15906 15541 15911 15951
+ 15887 1
* 117 15953
+ 15903 258
= 15954 15955
spec 14408 15883 14409
spec 15956 5 15957
subst 15900 15902 15541 15952 15958
refl 15897
law 15960
subst 15899 15892 15541 15959 15961
+ 1 15894
= 15895 15963
refl 15893
law 15965
subst 15964 70 7805 15643 15966
subst 15896 15897 15547 15962 15967
spec 14408 1 14409
spec 13576 15884 15969
subst 15891 15893 15547 15968 15970
subst 15891 15547 15528 15564 15971
= 15521 258
= 15520 1
+ 15884 1
+ 15888 5
= 15976 1
+ 15883 13
+ 15887 8
+ 5 15953
= 15979 15980
* 17 3378
+ 15982 8
+ 15982 1
+ 5 15984
= 15983 15985
all 15986
spec 34 15883 2416
spec 15987 1 15988
spec 15981 5 15989
+ 15883 8
+ 15887 18
= 15992 15953
refl 15991
law 15994
subst 15993 8 13 13776 15995
+ 15888 1
+ 15887 25
= 15997 15998
+ 15982 5
+ 16000 1
= 16001 15983
all 16002
spec 23 15883 2416
spec 16003 5 16004
spec 15999 1 16005
subst 15977 15991 15978 15996 16006
subst 15977 15978 15885 15990 16007
= 15520 13
= 15519 1
* 5 15535
* 17 15538
= 16012 1
+ 5 15883
spec 12901 15883 12902
* 5 7805
+ 13560 16016
* 17 14188
+ 13563 16018
= 16019 1
+ 5 16016
+ 17 16018
= 16022 25
= 16018 1
* 64 17
spec 14505 17 14506
* 59 17
* 69 117
= 16028 4875
refl 16027
law 16030
subst 16029 59 64 15618 16031
= 1 16028
spec 84 17 15623
subst 16033 16027 16016 16034 16031
subst 16024 16027 16025 16032 16035
subst 16024 16025 15883 16026 16036
refl 16021
law 16038
subst 16023 16016 15883 16037 16039
+ 1 16018
= 16019 16041
refl 16017
law 16043
subst 16042 13560 5 13586 16044
subst 16020 16021 16014 16040 16045
spec 13593 7805 13594
subst 16013 16017 16014 16046 16047
subst 16013 16014 15884 16015 16048
= 15519 70
refl 1261
law 16051
subst 16050 1260 15535 15759 16052
subst 16010 16011 15884 16049 16053
refl 1262
law 16055
subst 16009 1261 15884 16054 16056
subst 15974 15975 15885 16008 16057
refl 1263
law 16059
subst 15973 1262 15885 16058 16060
subst 15882 15886 15528 15972 16061
refl 1264
law 16063
subst 15881 1263 15528 16062 16064
subst 15523 15863 15800 15880 16065
subst 15523 15800 15529 15862 16066
subst 15523 15529 1266 15799 16067
gen 16068
gen 16069
gen 16070
mp 1270 15517 16071
intro 16072
* 10531 5
* 11155 1
s 16075
= 16074 16076
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
= 58 297
imp 16084 89
all 16085
spec 11971 198 2416
spec 368 1 2416
mp 368 16087 16088
imp 1455 191
imp 11822 16090
spec 15173 17 15174
spec 16091 117 16092
+ 198 5
= 16094 17
spec 390 5 2416
+ 6 17
= 16097 1
+ 51 13
+ 173 5
= 1 16100
= 16100 1
+ 51 17
+ 16103 5
= 16104 1
+ 51 18
= 16106 358
refl 15030
law 16108
subst 16107 8 13 13776 16109
+ 16103 1
+ 51 25
= 16111 16112
spec 15573 5 15574
spec 16113 1 16114
subst 16105 15030 16099 16110 16115
= 16100 13
= 173 1
+ 5 51
spec 12901 51 12902
+ 17 51
= 1 16121
= 16121 1
s 5193
+ 17 0
s 16125
= 16126 198
add0 5
law 16128
refl 16124
law 16130
subst 16127 5193 5 16129 16131
addS 5 0
law 16133
subst 16123 16124 6 16132 16134
refl 16119
law 16136
subst 16122 16119 6 16135 16137
subst 16118 16119 13727 16120 16138
refl 7
law 16140
subst 16117 6 13727 16139 16141
subst 16102 15571 16099 16116 16142
subst 16101 7 16099 16143 16141
+ 358 5
spec 15573 1 15574
spec 15572 5 16146
= 16097 42
= 6 1
+ 1 51
spec 15 1 2416
spec 14 51 16151
= 1 16119
= 16119 1
s 5184
= 16124 198
refl 16155
law 16157
subst 16156 5184 1 5200 16158
addS 1 0
law 16160
subst 16154 16155 198 16159 16161
refl 16150
law 16163
subst 16153 16150 198 16162 16164
subst 16149 16150 358 16152 16165
refl 16094
law 16167
subst 16148 198 358 16166 16168
subst 16098 16145 16099 16147 16169
subst 16098 16099 7 16144 16170
subst 16098 7 17 2416 16171
mp 16095 16096 16172
intro 16173
mp 392 16093 16174
mp 5156 16175 2416
mp 494 16089 16176
* 12121 5
s 15440
= 16178 16179
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
* 10531 1
* 10530 10530
* 10530 16188
s 16189
= 16187 16190
imp 16191 89
all 16192
= 358 10530
imp 16194 89
all 16195
imp 16196 89
spec 1214 1238 2416
spec 9480 297 9481
mp 9470 16199 9483
mp 12018 16200 2416
mp 16197 16198 16201
* 528 1027
s 16203
* 16204 5
s 15425
= 16205 16206
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
* 526 17
* 526 12120
* 16214 16215
+ 16216 5
* 12121 16217
= 16218 16179
imp 16219 89
all 16220
imp 16221 89
* 370 10530
* 8874 16223
+ 16224 1
spec 16211 16225 2416
* 10531 16225
* 11155 16224
s 16228
= 16227 16229
spec 16220 16224 2416
= 16218 1
* 10531 16224
+ 16233 16187
* 12121 16216
+ 16235 16178
= 16236 1
+ 16233 16190
* 12120 12120
* 12120 16239
s 16240
+ 16235 16241
= 16242 1
* 1358 16224
s 16244
+ 16233 16245
* 11093 16216
s 16247
+ 16235 16248
= 16249 1
+ 10531 1358
* 16251 16224
s 16252
+ 12121 11093
* 16254 16216
s 16255
* 1 16216
s 16257
= 16256 16258
= 1 11184
= 11184 1
+ 370 173
* 16262 748
s 16263
+ 526 370
* 16265 1364
s 16266
= 16267 1
+ 10530 1358
s 16269
= 1 16254
+ 12121 1
+ 12120 1
s 16273
= 16272 16274
spec 11 10530 2416
spec 16275 1358 16276
refl 16251
law 16278
subst 16271 16251 16270 16277 16279
= 16267 198
* 16265 1
+ 536 375
= 16282 16283
+ 528 5
* 16285 1
+ 9312 59
= 16286 16287
all 16288
spec 80 370 2416
spec 16289 173 16290
spec 16284 748 16291
refl 16264
law 16293
subst 16281 16263 16269 16292 16294
subst 16268 16270 16251 16280 16295
* 1 1364
s 16297
= 11184 16298
+ 370 17
s 16300
= 1 16265
addS 370 17
law 16303
refl 16262
law 16305
subst 16302 16262 16301 16304 16306
= 528 198
+ 526 117
= 1 16309
refl 16300
law 16311
subst 16310 16300 132 2416 16312
refl 526
law 16314
subst 16308 132 16300 16313 16315
subst 13739 16301 16262 16307 16316
refl 11155
law 16318
subst 16299 526 16262 16317 16319
subst 16261 16264 16251 16296 16320
subst 16260 11155 16251 16321 16319
refl 16253
law 16323
subst 16259 16251 11155 16322 16324
+ 16233 16244
s 16326
+ 16235 16247
s 16328
= 16329 198
= 1 16255
* 16254 1
* 12121 1
* 11093 1
+ 16333 16334
= 16332 16335
+ 16204 5
* 16337 1
* 16204 1
+ 16339 59
= 16338 16340
all 16341
spec 80 10531 2416
spec 16342 1358 16343
spec 16336 16224 16344
refl 16252
law 16346
subst 16331 16252 16326 16345 16347
refl 16327
law 16349
subst 16330 16326 16252 16348 16350
addS 16233 16244
law 16352
subst 16250 16327 16253 16351 16353
subst 16250 16253 16229 16325 16354
+ 16235 198
= 16242 16356
= 1 16247
= 16247 1
* 173 8874
* 748 16223
* 16360 16361
* 1364 16215
* 1 16363
= 16364 16240
* 370 16214
= 1 16366
= 16366 1
* 370 966
* 526 10282
= 16370 536
refl 16369
law 16372
subst 16371 966 748 2416 16373
+ 15887 14188
+ 2500 16375
+ 5 16376
= 1 16370
= 16370 1
+ 5 2500
* 14350 16380
* 13709 14194
= 16382 1
+ 16380 16375
+ 14194 1
+ 17 15590
= 16385 16386
spec 13466 2500 13467
spec 16387 16375 16388
* 51 16380
* 117 16380
+ 16390 16391
* 51 14194
* 132 14194
+ 16393 16394
= 16395 1
+ 16380 16391
+ 14194 16394
= 16398 16385
= 16394 1
+ 14188 15887
+ 1 7479
= 15558 16402
spec 15 14188 2416
spec 16403 15887 16404
* 117 2500
+ 153 16406
* 132 2501
+ 151 16408
= 16409 1
+ 14188 16406
+ 7479 16408
= 16412 15558
= 16408 1
* 5 495
* 17 553
= 16416 70
refl 16415
law 16418
subst 16417 495 2501 14596 16419
* 14188 17
* 7479 1
* 17 333
= 16422 16423
spec 7458 117 7459
spec 16424 17 16425
* 153 17
* 151 117
= 16428 4875
refl 16427
law 16430
subst 16429 153 14188 14930 16431
= 1 16428
* 151 1
* 132 70
= 16434 16435
spec 14905 5 14906
spec 16436 17 16437
subst 16433 16427 16406 16438 16431
subst 16414 16427 16421 16432 16439
subst 16414 16421 16415 16426 16440
subst 16414 16415 15887 16420 16441
refl 16411
law 16443
subst 16413 16406 15887 16442 16444
+ 1 16408
= 16409 16446
refl 16407
law 16448
subst 16447 153 14188 14930 16449
subst 16410 16411 16401 16445 16450
* 132 25
+ 151 333
= 16452 16453
* 297 8
+ 298 300
= 16455 16456
all 16457
spec 74 117 2416
spec 16458 5 16459
spec 16454 2500 16460
subst 16400 16407 16401 16451 16461
subst 16400 16401 16375 16405 16462
refl 16397
law 16464
subst 16399 16391 16375 16463 16465
+ 1 16394
= 16395 16467
= 16393 1
* 51 2500
+ 931 16470
+ 9614 14974
= 16472 1
+ 5 16470
+ 17 14974
= 16475 25
spec 56 2500 2416
refl 16474
law 16478
subst 16476 16470 2500 16477 16479
+ 1 14974
= 16472 16481
refl 16471
law 16483
subst 16482 931 5 14988 16484
subst 16473 16474 16380 16480 16485
spec 14995 2500 15001
subst 16469 16471 16380 16486 16487
refl 16392
law 16489
subst 16468 16390 16380 16488 16490
subst 16396 16397 16384 16466 16491
spec 15096 16380 15097
subst 16383 16392 16384 16492 16493
subst 16383 16384 16377 16389 16494
* 14350 966
* 13709 10282
= 16497 15094
= 10282 1
* 16103 5
* 14350 17
= 16501 1
+ 931 69
+ 9614 495
= 16504 1
+ 5 69
+ 17 495
= 16507 25
refl 16506
law 16509
subst 16508 69 2500 7546 16510
= 16504 15912
refl 16503
law 16513
subst 16512 931 5 14988 16514
subst 16505 16506 16380 16511 16515
= 15075 15078
spec 13731 17 13732
spec 16517 5 16518
subst 16502 16503 16380 16516 16519
= 10282 7805
= 370 1
spec 11637 51 11638
= 1 14550
= 14550 1
= 14555 198
add0 17
law 16527
refl 16126
law 16529
subst 16526 16125 17 16528 16530
addS 17 0
law 16532
subst 16525 16126 173 16531 16533
refl 16121
law 16535
subst 16524 16121 173 16534 16536
subst 16522 16121 16103 16523 16537
refl 966
law 16539
subst 16521 173 16103 16538 16540
subst 16499 16500 16380 16520 16541
refl 16496
law 16543
subst 16498 966 16380 16542 16544
* 1 10282
= 16370 16546
subst 16547 370 14350 14568 16373
subst 16379 16496 16381 16545 16548
subst 16379 16381 16377 16495 16549
subst 16378 16369 16377 16550 16373
+ 5 14188
* 16103 16552
+ 17 7479
* 14350 16554
= 16555 1
+ 2500 15887
+ 16552 16557
+ 2501 15982
+ 16554 16559
= 16560 1
+ 14188 16557
+ 5 16562
+ 7479 16559
+ 17 16564
= 16565 25
= 16564 1
+ 2500 16401
+ 7479 15982
+ 2501 16569
= 16570 15590
refl 16568
law 16572
subst 16571 16401 16375 16405 16573
+ 7479 15590
+ 2501 15558
= 16575 16576
+ 7481 8
+ 7481 1
+ 5 16579
= 16578 16580
all 16581
spec 34 14188 2416
spec 16582 2500 16583
spec 16577 15887 16584
subst 16567 16568 16376 16574 16585
refl 16563
law 16587
subst 16566 16562 16376 16586 16588
+ 16554 1
+ 17 15558
= 16590 16591
spec 13466 14188 13467
spec 16592 16557 16593
subst 16561 16563 16377 16589 16594
* 51 16552
* 17 16552
+ 16596 16597
* 51 16554
* 117 16554
+ 16599 16600
= 16601 1
+ 16552 16597
+ 16554 16600
= 16604 16590
= 16600 1
+ 69 16018
* 117 7479
+ 495 16608
= 16609 1
+ 2500 16018
+ 2501 16608
= 16612 15590
= 16608 1
* 2500 117
spec 7540 117 7541
* 495 132
= 16617 14062
refl 16028
law 16619
subst 16618 69 2500 7546 16620
= 1 16617
spec 7790 117 7791
subst 16622 16028 16018 16623 16620
subst 16614 16028 16615 16621 16624
subst 16614 16615 15887 16616 16625
refl 16611
law 16627
subst 16613 16018 15887 16626 16628
+ 1 16608
= 16609 16630
refl 16607
law 16632
subst 16631 69 2500 7546 16633
subst 16610 16611 16557 16629 16634
* 117 25
+ 495 258
= 16636 16637
spec 14408 5 14409
spec 16638 14188 16639
subst 16606 16607 16557 16635 16640
refl 16603
law 16642
subst 16605 16597 16557 16641 16643
+ 1 16600
= 16601 16645
= 16599 1
+ 931 15691
* 51 7479
+ 9614 16649
= 16650 1
+ 5 15691
+ 17 16649
= 16653 25
spec 56 14188 2416
refl 16652
law 16656
subst 16654 15691 14188 16655 16657
+ 1 16649
= 16650 16659
refl 16648
law 16661
subst 16660 931 5 14988 16662
subst 16651 16652 16552 16658 16663
spec 14995 14188 15001
subst 16647 16648 16552 16664 16665
refl 16598
law 16667
subst 16646 16596 16552 16666 16668
subst 16602 16603 16558 16644 16669
spec 16517 16552 16518
subst 16556 16598 16558 16670 16671
subst 16556 16558 16377 16595 16672
* 16103 8874
* 14350 16214
= 16675 15075
= 16214 1
* 14350 5
* 13709 17
= 16679 1
+ 931 153
+ 9614 151
= 16682 1
+ 5 153
+ 17 151
= 16685 25
refl 16684
law 16687
subst 16686 153 14188 14930 16688
+ 1 151
= 16682 16690
refl 16681
law 16692
subst 16691 931 5 14988 16693
subst 16683 16684 16552 16689 16694
spec 15096 5 15097
subst 16680 16681 16552 16695 16696
= 16214 7805
refl 8874
law 16699
subst 16698 370 14350 14568 16700
subst 16677 16678 16552 16697 16701
refl 16674
law 16703
subst 16676 8874 16552 16702 16704
* 1 16214
= 16366 16706
refl 16360
law 16708
subst 16707 173 16103 16538 16709
subst 16368 16674 16553 16705 16710
subst 16368 16553 16377 16673 16711
subst 16368 16377 16369 16551 16712
subst 16368 16369 10530 16374 16713
subst 16367 16360 10530 16714 16709
* 12120 1
= 16716 16240
= 1 16363
= 16363 1
* 748 370
* 16720 10530
* 1364 526
* 16722 12120
* 1 12120
= 16723 16724
= 2503 16297
spec 66 748 2416
spec 16726 370 16727
refl 16721
law 16729
subst 16725 16720 10530 16728 16730
= 1 16723
* 16722 1
* 1364 536
= 16733 16734
* 7651 1
* 1027 59
= 16736 16737
all 16738
spec 86 748 2416
spec 16739 370 16740
spec 16735 10530 16741
subst 16732 16721 16361 16742 16730
subst 16719 16721 16188 16731 16743
refl 16361
law 16745
subst 16718 16361 16188 16744 16746
refl 16189
law 16748
subst 16717 16188 16361 16747 16749
subst 16365 10530 16360 16715 16750
* 16214 1
* 11093 16752
* 16366 2503
= 16753 16754
* 11139 59
* 533 3379
= 16756 16757
all 16758
* 9325 59
* 1688 70
= 16760 16761
all 16762
all 16763
spec 1221 173 2416
spec 16764 748 16765
spec 16759 8874 16766
spec 16755 16223 16767
subst 16359 16362 16189 16751 16768
refl 16244
law 16770
subst 16358 16244 16189 16769 16771
refl 16238
law 16773
subst 16357 16189 16244 16772 16774
subst 16243 16246 16229 16355 16775
+ 16235 1
= 16236 16777
refl 16234
law 16779
subst 16778 16187 16190 2416 16780
subst 16237 16238 16229 16776 16781
+ 16216 1
* 12121 16783
+ 16235 16333
= 16784 16785
* 16204 8
+ 16205 16339
= 16787 16788
all 16789
spec 74 10531 2416
spec 16790 16224 16791
spec 16786 1 16792
subst 16232 16234 16229 16782 16793
mp 16230 16231 16794
intro 16795
mp 16222 16226 16796
intro 16797
mp 16213 2416 16798
intro 16799
gen 16800
mp 16193 16202 16801
intro 16802
dne 16803
mp 16186 2416 16804
intro 16805
gen 16806
mp 16086 16177 16807
intro 16808
dne 16809
mp 16083 2416 16810
intro 16811
gen 16812
mp 440 2416 16813
intro 16814
dne 16815
intro 16816
intro 16817
intro 16818
intro 16819
gen 16820
gen 16821
gen 16822
gen 16823
mp 1259 16073 16824
intro 16825
* 553 69
= 16827 1
* 117 83
* 117 69
* 132 16830
= 16831 1
* 117 14504
* 151 153
= 1 16834
spec 16436 70 16437
refl 1217
law 16837
subst 16835 1217 16833 16836 16838
= 16831 333
= 16830 1
* 17 153
= 1 16842
= 16842 1
= 16842 70
refl 14504
law 16846
subst 16845 70 7805 15643 16847
subst 16844 16016 15883 16037 16848
subst 16843 14504 15883 16849 16847
* 17 64
= 16406 1
* 1 69
= 16415 59
refl 16853
law 16855
subst 16854 69 2500 7546 16856
* 7805 5
spec 15637 5 15638
* 70 5
= 16427 7805
refl 16860
law 16862
subst 16861 70 7805 15643 16863
= 1 16427
spec 7457 5 15648
subst 16865 16860 16851 16866 16863
subst 16852 16860 16858 16864 16867
subst 16852 16858 16853 16859 16868
subst 16852 16853 15883 16857 16869
= 16830 258
refl 83
law 16872
subst 16871 59 64 15618 16873
subst 16841 16851 15883 16870 16874
subst 16841 15883 14504 16850 16875
refl 16829
law 16877
subst 16840 83 14504 16876 16878
subst 16832 16833 1217 16839 16879
spec 14904 59 14907
subst 16828 16829 1217 16880 16881
gen 16882
gen 16883
gen 16884
gen 16885
mp 1222 16826 16886
intro 16887
spec 363 1 2416
mp 362 16889 2416
* 17 15524
s 16891
= 1715 16892
imp 16893 89
all 16894
imp 16895 89
s 59
* 6 16897
= 16898 1209
spec 16894 16897 2416
s 64
* 198 16901
* 1 1
* 1 16903
s 16904
= 16902 16905
subst 432 5 198 2416 9465
* 6 5
s 16908
* 10774 16909
= 16910 1
+ 16903 16904
+ 16903 16912
+ 16903 16913
+ 1 16914
+ 1 16915
+ 1 16916
+ 51 16917
+ 51 16918
* 198 198
* 198 16920
s 16921
* 6 6
* 6 16923
s 16924
= 1 16925
= 16925 1
+ 16918 51
+ 1207 1208
+ 1207 16929
+ 1207 16930
+ 5 16931
+ 5 16932
+ 5 16933
+ 51 16934
+ 16935 51
= 16936 1
+ 16917 51
+ 51 16938
+ 16934 51
+ 51 16940
= 16941 358
= 16940 1
+ 51 16916
+ 1 16944
spec 15031 16916 15033
+ 16916 51
+ 1 16947
+ 16933 51
+ 5 16949
= 16950 8
= 16949 1
+ 51 16915
+ 1 16953
spec 15031 16915 15033
+ 16915 51
+ 1 16956
+ 16932 51
+ 5 16958
= 16959 8
= 16958 1
+ 51 16914
+ 1 16962
spec 15031 16914 15033
+ 16914 51
+ 1 16965
+ 16931 51
+ 5 16967
= 16968 8
= 16967 1
+ 51 16913
+ 16903 16971
+ 1207 358
+ 1207 1
+ 51 16974
= 16973 16975
+ 15524 8
+ 15524 1
+ 5 16978
= 16977 16979
all 16980
spec 34 16903 2416
spec 16981 51 16982
spec 16976 16913 16983
+ 16913 51
+ 16903 16985
+ 16930 51
+ 1207 16987
= 16988 16974
= 16987 1
+ 51 16912
+ 16903 16991
spec 16976 16912 16983
+ 16912 51
+ 16903 16994
+ 16929 51
+ 1207 16996
= 16997 16974
= 16996 1
+ 51 16904
+ 16903 17000
spec 16976 16904 16983
+ 16904 51
+ 16903 17003
+ 1208 51
+ 1207 17005
= 17006 16974
+ 1208 1
+ 1 1208
= 17008 17009
spec 15 16904 2416
spec 17010 51 17011
refl 17004
law 17013
subst 17007 17003 17000 17012 17014
+ 16929 1
+ 1207 17008
= 17016 17017
+ 15524 5
+ 17019 1
= 17020 16977
all 17021
spec 23 16903 2416
spec 17022 16904 17023
spec 17018 51 17024
subst 16999 17004 17001 17015 17025
subst 16999 17001 16991 17002 17026
refl 16995
law 17028
subst 16998 16994 16991 17027 17029
+ 16930 1
+ 1207 17016
= 17031 17032
spec 17022 16912 17023
spec 17033 51 17034
subst 16990 16995 16992 17030 17035
subst 16990 16992 16971 16993 17036
refl 16986
law 17038
subst 16989 16985 16971 17037 17039
+ 16931 1
+ 1207 17031
= 17041 17042
spec 17022 16913 17023
spec 17043 51 17044
subst 16970 16986 16972 17040 17045
subst 16970 16972 16962 16984 17046
refl 16966
law 17048
subst 16969 16965 16962 17047 17049
+ 16932 1
+ 5 17041
= 17051 17052
spec 22 16914 13509
spec 17053 51 17054
subst 16961 16966 16963 17050 17055
subst 16961 16963 16953 16964 17056
refl 16957
law 17058
subst 16960 16956 16953 17057 17059
+ 16933 1
+ 5 17051
= 17061 17062
spec 22 16915 13509
spec 17063 51 17064
subst 16952 16957 16954 17060 17065
subst 16952 16954 16944 16955 17066
refl 16948
law 17068
subst 16951 16947 16944 17067 17069
+ 16934 1
+ 5 17061
= 17071 17072
spec 22 16916 13509
spec 17073 51 17074
subst 16943 16948 16945 17070 17075
subst 16943 16945 16918 16946 17076
refl 16939
law 17078
subst 16942 16938 16918 17077 17079
+ 16935 1
+ 51 17071
= 17081 17082
spec 15573 16917 15574
spec 17083 51 17084
subst 16937 16939 16919 17080 17085
s 16918
= 1 16936
+ 16918 0
s 17089
+ 16935 0
s 17091
= 17092 198
add0 16918
law 17094
refl 17090
law 17096
subst 17093 17089 16918 17095 17097
addS 16918 0
law 17099
subst 16937 17090 17087 17098 17100
refl 16928
law 17102
subst 17088 16928 17087 17101 17103
= 16925 198
= 16924 1
+ 1 16903
+ 1 17107
+ 51 17108
* 358 17109
+ 5 1207
+ 5 17111
+ 51 17112
* 13727 17113
= 17114 1
+ 1 16913
+ 17109 17116
+ 5 16930
+ 17113 17118
= 17119 1
+ 17108 17116
+ 51 17121
+ 17112 17118
+ 51 17123
= 17124 358
= 17123 1
+ 17107 17116
+ 1 17127
+ 17111 17118
+ 5 17129
= 17130 8
= 17129 1
+ 16903 17116
+ 1 17133
+ 1207 17118
+ 5 17135
= 17136 8
+ 1207 8
+ 5 16974
= 17138 17139
spec 16981 1 16982
spec 17140 16913 17141
refl 17134
law 17143
subst 17137 17133 16915 17142 17144
+ 17111 1
= 17146 17139
spec 22 16903 13509
spec 17147 17116 17148
subst 17132 17134 16916 17145 17149
refl 17128
law 17151
subst 17131 17127 16916 17150 17152
+ 17112 1
+ 5 17146
= 17154 17155
spec 22 17107 13509
spec 17156 17116 17157
subst 17126 17128 16917 17153 17158
refl 17122
law 17160
subst 17125 17121 16917 17159 17161
+ 17113 1
+ 51 17154
= 17163 17164
spec 15573 17108 15574
spec 17165 17116 17166
subst 17120 17122 16918 17162 17167
* 51 17109
* 1 17109
+ 17169 17170
* 51 17113
* 5 17113
+ 17172 17173
= 17174 1
+ 17109 17170
+ 17113 17173
= 17177 17163
= 17173 1
* 1 17108
+ 52 17180
* 5 17112
+ 13560 17182
= 17183 1
+ 1 17180
+ 5 17182
= 17186 8
= 17182 1
* 1 17107
+ 16903 17189
* 5 17111
+ 1207 17191
= 17192 16974
* 5 8
+ 1207 59
= 17194 17195
spec 73 1 13614
spec 17196 16903 17197
refl 17190
law 17199
subst 17193 17189 16912 17198 17200
spec 17196 17107 17197
subst 17188 17190 16913 17201 17202
refl 17185
law 17204
subst 17187 17180 16913 17203 17205
+ 1 17182
= 17183 17207
refl 17181
law 17209
subst 17208 52 1 13622 17210
subst 17184 17185 17116 17206 17211
spec 13629 17108 13630
subst 17179 17181 17116 17212 17213
refl 17176
law 17215
subst 17178 17170 17116 17214 17216
+ 1 17173
= 17174 17218
= 17172 1
* 51 17108
+ 15688 17221
* 51 17112
+ 15688 17223
= 17224 1
+ 51 17221
+ 51 17223
= 17227 358
= 17223 1
* 51 17107
+ 55 17230
* 51 17111
+ 931 17232
= 17233 1
+ 1 17230
+ 5 17232
= 17236 8
= 17232 1
* 51 16903
+ 55 17239
* 51 1207
+ 931 17241
= 17242 1
+ 1 17239
+ 5 17241
= 17245 8
spec 56 16903 2416
refl 17244
law 17248
subst 17246 17239 16903 17247 17249
+ 1 17241
= 17242 17251
refl 17240
law 17253
subst 17252 55 1 14120 17254
subst 17243 17244 17107 17250 17255
spec 14999 1 15000
spec 14998 16903 17257
subst 17238 17240 17107 17256 17258
refl 17235
law 17260
subst 17237 17230 17107 17259 17261
+ 1 17232
= 17233 17263
refl 17231
law 17265
subst 17264 55 1 14120 17266
subst 17234 17235 17108 17262 17267
spec 14998 17107 17257
subst 17229 17231 17108 17268 17269
refl 17226
law 17271
subst 17228 17221 17108 17270 17272
+ 1 17223
= 17224 17274
refl 17222
law 17276
subst 17275 15688 51 15703 17277
subst 17225 17226 17109 17273 17278
spec 15710 17108 15711
subst 17220 17222 17109 17279 17280
refl 17171
law 17282
subst 17219 17169 17109 17281 17283
subst 17175 17176 17117 17217 17284
spec 13731 1 13732
spec 13730 17109 17286
subst 17115 17171 17117 17285 17287
subst 17115 17117 16918 17168 17288
* 358 16920
* 13727 16923
= 17291 13728
= 16923 1
* 358 358
* 13727 13727
= 17295 1
+ 358 17107
spec 15572 17107 16146
* 1 358
+ 15708 17299
* 51 13727
* 5 13727
+ 17301 17302
= 17303 1
+ 358 17299
+ 13727 17302
= 17306 15571
= 17302 1
+ 52 16903
+ 13560 1207
+ 1 1207
= 17310 17311
refl 17309
law 17313
subst 17312 52 1 13622 17314
spec 13629 1 13630
subst 17308 17309 17107 17315 17316
refl 17305
law 17318
subst 17307 17299 17107 17317 17319
+ 1 17302
= 17303 17321
= 17301 1
+ 15688 931
= 17324 1
+ 51 55
+ 51 931
= 17327 358
refl 17326
law 17329
subst 17328 55 1 14120 17330
+ 1 931
= 17324 17332
refl 15709
law 17334
subst 17333 15688 51 15703 17335
subst 17325 17326 358 17331 17336
spec 15710 1 15711
subst 17323 15709 358 17337 17338
refl 17300
law 17340
subst 17322 15708 358 17339 17341
subst 17304 17305 17297 17320 17342
spec 13730 358 17286
subst 17296 17300 17297 17343 17344
subst 17296 17297 17109 17298 17345
* 358 198
* 13727 6
= 17348 13728
refl 17347
law 17350
subst 17349 198 358 16166 17351
* 1 6
= 16923 17353
refl 16920
law 17355
subst 17354 198 358 16166 17356
subst 17293 17347 17294 17352 17357
subst 17293 17294 17109 17346 17358
refl 17290
law 17360
subst 17292 16920 17109 17359 17361
* 1 16923
= 16924 17363
refl 16921
law 17365
subst 17364 198 358 16166 17366
subst 17106 17290 17110 17362 17367
subst 17106 17110 16918 17289 17368
refl 16922
law 17370
subst 17105 16921 16918 17369 17371
subst 16927 17087 16928 17104 17372
subst 16927 16928 16919 17086 17373
subst 16926 16922 16919 17374 17371
+ 51 358
+ 51 17107
* 17376 17377
+ 51 13727
+ 51 17111
* 17379 17380
= 17381 1
+ 1 17116
+ 51 17383
+ 17377 17384
+ 5 17118
+ 51 17386
+ 17380 17387
= 17388 1
+ 17107 17384
+ 51 17390
+ 17111 17387
+ 51 17392
= 17393 358
= 17392 1
+ 16903 17384
+ 1 17396
+ 1207 17387
+ 5 17398
= 17399 8
= 17398 1
+ 16903 17383
+ 51 17402
+ 1207 17386
+ 51 17404
= 17405 358
= 17404 1
spec 17140 17116 17141
subst 17407 17134 16916 17145 17408
refl 17403
law 17410
subst 17406 17402 16916 17409 17411
spec 16976 17383 16983
subst 17401 17403 16944 17412 17413
refl 17397
law 17415
subst 17400 17396 16944 17414 17416
spec 17147 17384 17148
subst 17395 17397 16945 17417 17418
subst 17395 16945 16918 16946 17419
refl 17391
law 17421
subst 17394 17390 16918 17420 17422
+ 17380 1
+ 51 17146
= 17424 17425
spec 15573 17107 15574
spec 17426 17384 17427
subst 17389 17391 16919 17423 17428
* 51 17377
* 358 17377
+ 17430 17431
* 51 17380
* 13727 17380
+ 17433 17434
= 17435 1
+ 17377 17431
+ 17380 17434
= 17438 17424
= 17434 1
+ 1 16912
+ 17377 17441
+ 5 16929
+ 17380 17443
= 17444 1
+ 17107 17441
+ 51 17446
+ 17111 17443
+ 51 17448
= 17449 358
= 17448 1
+ 16903 17441
+ 1 17452
+ 1207 17443
+ 5 17454
= 17455 8
spec 17140 16912 17141
refl 17453
law 17458
subst 17456 17452 17116 17457 17459
spec 17147 17441 17148
subst 17451 17453 17383 17460 17461
refl 17447
law 17463
subst 17450 17446 17383 17462 17464
spec 17426 17441 17427
subst 17445 17447 17384 17465 17466
* 1 17377
+ 17430 17468
* 5 17380
+ 17433 17470
= 17471 1
+ 17377 17468
+ 17380 17470
= 17474 17424
= 17470 1
+ 52 17189
+ 13560 17191
= 17478 1
+ 1 17189
+ 5 17191
= 17481 8
refl 17480
law 17483
subst 17482 17189 16912 17198 17484
+ 1 17191
= 17478 17486
refl 17477
law 17488
subst 17487 52 1 13622 17489
subst 17479 17480 17441 17485 17490
spec 13629 17107 13630
subst 17476 17477 17441 17491 17492
refl 17473
law 17494
subst 17475 17468 17441 17493 17495
+ 1 17470
= 17471 17497
= 17433 1
+ 15688 17230
+ 15688 17232
= 17501 1
+ 51 17230
+ 51 17232
= 17504 358
refl 17503
law 17506
subst 17505 17230 17107 17259 17507
= 17501 17263
refl 17500
law 17510
subst 17509 15688 51 15703 17511
subst 17502 17503 17377 17508 17512
spec 15710 17107 15711
subst 17499 17500 17377 17513 17514
refl 17469
law 17516
subst 17498 17430 17377 17515 17517
subst 17472 17473 17442 17496 17518
spec 13730 17377 17286
subst 17440 17469 17442 17519 17520
subst 17440 17442 17384 17467 17521
refl 17437
law 17523
subst 17439 17431 17384 17522 17524
+ 1 17434
= 17435 17526
refl 17432
law 17528
subst 17527 17430 17377 17515 17529
subst 17436 17437 17385 17525 17530
* 17379 1
+ 55 13728
= 17532 17533
spec 13731 358 13732
spec 17534 17377 17535
subst 17382 17432 17385 17531 17536
subst 17382 17385 16919 17429 17537
* 198 1
s 17539
* 17376 17540
* 17379 16909
= 17542 17532
= 16909 1
+ 17107 51
+ 17111 51
= 17546 1
+ 51 16903
+ 1 17548
spec 15031 16903 15033
+ 16903 51
+ 1 17551
+ 1207 51
+ 5 17553
= 17554 8
= 16974 17311
spec 15 16903 2416
spec 17556 51 17557
refl 17552
law 17559
subst 17555 17551 17548 17558 17560
spec 17147 51 17148
subst 17547 17552 17549 17561 17562
subst 17547 17549 17377 17550 17563
s 17107
= 1 17546
+ 17107 0
s 17567
+ 17111 0
s 17569
= 17570 198
add0 17107
law 17572
refl 17568
law 17574
subst 17571 17567 17107 17573 17575
addS 17107 0
law 17577
subst 17547 17568 17565 17576 17578
refl 17545
law 17580
subst 17566 17545 17565 17579 17581
= 16909 198
= 16908 1
* 358 1
* 13727 5
= 17586 1
+ 55 16903
+ 931 1207
= 17589 17311
refl 17588
law 17591
subst 17590 55 1 14120 17592
spec 13730 1 17286
subst 17587 17588 17107 17593 17594
= 16908 64
refl 17539
law 17597
subst 17596 198 358 16166 17598
subst 17584 17585 17107 17595 17599
refl 17540
law 17601
subst 17583 17539 17107 17600 17602
subst 17544 17565 17545 17582 17603
subst 17544 17545 17377 17564 17604
refl 17541
law 17606
subst 17543 17540 17377 17605 17607
* 1 16909
= 16910 17609
s 198
= 10774 1
+ 358 51
+ 13727 51
= 17614 1
+ 51 16150
+ 51 16119
= 17617 358
refl 17616
law 17619
subst 17618 16150 358 16152 17620
spec 15572 51 16146
subst 17615 17616 17376 17621 17622
s 358
= 1 17614
+ 358 0
s 17626
+ 13727 0
s 17628
= 17629 198
add0 358
law 17631
refl 17627
law 17633
subst 17630 17626 358 17632 17634
addS 358 0
law 17636
subst 17615 17627 17624 17635 17637
refl 17613
law 17639
subst 17625 17613 17624 17638 17640
= 10774 198
refl 17611
law 17643
subst 17642 198 358 16166 17644
subst 17612 17624 17613 17641 17645
subst 17612 17613 17376 17623 17646
* 17611 17540
refl 17648
law 17649
subst 17610 17611 17376 17647 17650
subst 16911 17541 17378 17608 17651
subst 16911 17378 16919 17538 17652
subst 16911 16919 16922 17375 17653
subst 16906 198 5 16907 17654
mp 16899 16900 17655
intro 17656
mp 16896 2416 17657
intro 17658
gen 17659
mp 201 16890 17660
intro 17661
dne 17662
intro 17663
gen 17664
mp 1215 16888 17665
intro 17666
imp 1195 89
all 17668
= 12507 17
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 1436 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
* 198 5
spec 387 17680 2416
spec 17679 17 17681
imp 1444 89
all 17683
imp 17684 89
spec 17683 1 2416
imp 12514 1444
* 1239 1
+ 17688 5
= 17689 748
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
imp 10247 17694
imp 17695 89
imp 17696 10256
all 17697
= 1188 1364
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
imp 956 17703
imp 17704 89
= 1364 958
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
imp 956 17710
imp 17711 89
imp 17705 17712
all 17713
all 17714
spec 1199 117 2416
spec 17715 17 17716
spec 17698 5 17717
spec 17687 1 17718
mp 1195 17719 2416
mp 965 17686 17720
intro 17721
mp 17685 2416 17722
intro 17723
gen 17724
mp 17669 17682 17725
intro 17726
dne 17727
gen 17728
gen 17729
gen 17730
mp 1206 17667 17731
intro 17732
mp 1194 2416 12653
intro 17734
dne 17735
mp 956 2416 17736
mp 1192 2416 2416
intro 17738
intro 17739
mp 1194 2416 17740
intro 17741
dne 17742
spec 1318 1 2416
= 1 12666
subst 17745 1188 132 2416 12674
subst 8861 1188 958 12675 17746
mp 959 17744 17747
intro 17748
mp 1320 2416 17749
intro 17750
gen 17751
mp 1191 17743 17752
intro 17753
dne 17754
mp 962 17737 17755
intro 17756
intro 17757
gen 17758
gen 17759
gen 17760
gen 17761
mp 1200 17733 17762
intro 17763
= 8 370
imp 17765 89
all 17766
imp 17767 89
imp 17768 1172
imp 362 17769
all 17770
imp 17771 1176
imp 17772 89
imp 17773 89
imp 362 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 1184 17779
all 17780
imp 255 1172
imp 362 17782
all 17783
imp 17784 205
imp 17785 89
imp 17786 89
imp 362 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
ind 1184
= 59 173
imp 17794 89
all 17795
imp 17796 89
imp 255 17797
imp 362 17798
all 17799
imp 107 89
imp 17800 17801
imp 17802 89
imp 17803 89
imp 368 17804
imp 17805 89
spec 17790 198 2416
mp 368 2416 16088
= 358 0
imp 17809 89
all 17810
imp 17811 89
spec 186 0 2416
imp 113 362
imp 437 17814
all 17815
spec 130 51 2416
spec 17816 1 17817
spec 17815 0 17818
mp 362 17819 2416
mp 255 17820 2416
mp 17812 17813 17821
intro 17822
dne 17823
intro 17824
intro 17825
gen 17826
mp 17800 2416 17827
mp 107 17828 12489
intro 17829
mp 17803 17808 17830
intro 17831
mp 17806 17807 17832
intro 17833
mp 17792 17793 17834
= 8 526
imp 17836 89
all 17837
imp 17838 89
imp 17839 1172
imp 362 17840
all 17841
imp 1455 89
imp 17842 17843
imp 17844 89
imp 17845 89
imp 362 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
* 5 173
= 358 17852
imp 17853 89
all 17854
imp 17855 89
* 17 370
= 59 17857
imp 17858 89
all 17859
imp 17860 89
imp 17768 17861
imp 362 17862
all 17863
= 118 17852
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
imp 17864 17869
imp 17870 89
imp 17871 89
imp 17856 17872
imp 17873 89
spec 17849 17353 2416
= 358 173
imp 17876 89
all 17877
imp 17878 89
spec 1155 1 2416
spec 1154 6 17880
mp 362 17881 2416
spec 368 5 2416
mp 17879 17882 17883
mp 17856 2416 17884
= 1 173
imp 17886 89
= 70 153
imp 17888 89
all 17889
imp 17890 89
imp 808 17891
spec 1163 1 2416
spec 1162 5 17893
spec 17892 173 17894
imp 1230 1274
imp 362 17896
spec 17897 1 2416
mp 362 17898 2416
spec 459 17 15406
spec 214 173 15404
mp 17768 17901 2416
mp 17887 17902 2416
mp 374 17900 17903
mp 1168 17899 17904
mp 1172 17895 17905
mp 17861 2416 17906
intro 17907
= 64 17852
spec 17859 5 2416
= 7805 17857
subst 463 1 173 2416 2512
* 1 370
= 375 17913
spec 66 173 2416
spec 17914 5 17915
subst 17911 173 1 17912 17916
mp 17909 17910 17917
intro 17918
mp 17861 2416 17919
intro 17920
mp 17887 17908 17921
intro 17922
dne 17923
intro 17924
intro 17925
gen 17926
mp 17864 2416 17927
= 8 17852
imp 17929 89
all 17930
imp 17931 89
spec 11629 1 11630
spec 13038 17353 17933
mp 126 17934 2416
spec 611 1 2416
spec 610 6 17936
mp 17879 17937 17883
mp 17932 17935 17938
mp 17868 17928 17939
intro 17940
mp 17871 17885 17941
intro 17942
mp 17874 17875 17943
intro 17944
intro 17945
mp 126 2416 2416
intro 17947
intro 17948
mp 1177 2416 17949
intro 17950
dne 17951
mp 126 17946 17952
intro 17953
mp 1175 2416 2416
intro 17955
intro 17956
mp 1177 2416 17957
intro 17958
dne 17959
mp 1175 17954 17960
intro 17961
mp 1178 2416 2416
intro 17963
intro 17964
mp 1180 2416 17965
intro 17966
dne 17967
mp 1178 17962 17968
intro 17969
mp 1180 2416 11800
intro 17971
dne 17972
mp 362 17970 17973
intro 17974
mp 1181 17975 2416
mp 17851 2416 17976
intro 17977
gen 17978
mp 1183 2416 17979
intro 17980
dne 17981
intro 17982
gen 17983
mp 17781 17835 17984
gen 17985
mp 1186 17764 17986
intro 17987
= 333 495
imp 17989 89
all 17990
imp 17991 89
* 117 64
= 17993 69
spec 17990 64 2416
* 132 2500
= 17996 1
* 258 5
* 331 17
= 17999 7805
refl 17998
law 18001
subst 18000 258 17 2416 18002
= 1 17999
spec 14905 1 14906
spec 7444 5 18005
subst 18004 17998 17993 18006 18002
subst 17997 17998 69 18003 18007
mp 17994 17995 18008
intro 18009
mp 17992 2416 18010
intro 18011
gen 18012
mp 261 2416 18013
intro 18014
dne 18015
intro 18016
gen 18017
gen 18018
gen 18019
mp 1164 17988 18020
intro 18021
+ 15688 1
= 18023 69
imp 18024 89
all 18025
imp 18026 89
= 358 15688
imp 18028 89
all 18029
imp 18030 89
= 18023 5
imp 18032 89
all 18033
imp 18034 89
imp 18035 362
imp 18031 18036
spec 17816 15688 17817
spec 18037 59 18038
= 51 15688
= 51 1
imp 18041 362
spec 115 51 2416
spec 18042 15688 18043
= 1 15688
refl 15688
law 18046
subst 18045 15688 51 15703 18047
mp 18040 18044 18048
mp 18031 18039 18049
= 18023 153
imp 18051 89
all 18052
imp 18053 89
imp 362 18054
imp 413 18055
= 13100 331
imp 18057 89
all 18058
imp 18059 89
imp 113 18060
imp 1226 18061
all 18062
spec 13115 5 13116
spec 18063 51 18064
spec 18056 1 18065
mp 437 18066 2416
mp 362 18067 2416
mp 18027 18050 18068
intro 18069
intro 18070
gen 18071
gen 18072
mp 1156 18022 18073
intro 18074
= 51 938
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
imp 936 18080
imp 18081 89
= 51 958
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
imp 956 18087
imp 18088 89
= 51 977
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 975 18094
imp 18095 89
imp 18089 18096
imp 1133 18097
all 18098
all 18099
imp 18082 89
imp 18100 18101
imp 18102 89
imp 18103 89
imp 18082 18104
imp 18105 89
imp 18106 89
all 18107
imp 18108 89
spec 1146 51 2416
s 15688
= 930 18111
imp 18112 89
all 18113
imp 18114 89
* 1 18111
+ 18116 51
= 51 18117
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 18115 18122
imp 18123 89
* 173 51
s 18125
= 7 18126
imp 18127 89
all 18128
imp 18129 89
* 1 18126
+ 18131 5
= 51 18132
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
imp 18130 18137
imp 18138 89
* 969 51
s 18140
= 968 18141
imp 18142 89
all 18143
imp 18144 89
* 1 18141
+ 18146 966
= 51 18147
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
imp 18145 18152
imp 18153 89
imp 18139 18154
imp 1133 18155
all 18156
all 18157
imp 18124 89
imp 18158 18159
imp 18160 89
imp 18161 89
imp 18124 18162
imp 18163 89
spec 18107 51 2416
+ 241 0
= 18166 18111
spec 18113 0 2416
= 18166 1
+ 51 51
= 1 18111
= 18111 1
= 1 18170
= 18170 1
+ 51 0
s 18175
= 18176 198
add0 51
law 18178
refl 18176
law 18180
subst 18177 18175 51 18179 18181
addS 51 0
law 18183
subst 18174 18176 241 18182 18184
refl 18170
law 18186
subst 18173 18170 241 18185 18187
= 18111 198
refl 18111
law 18190
subst 18189 15688 51 15703 18191
subst 18172 241 18170 18188 18192
subst 18171 18111 18170 18193 18191
+ 18170 0
add0 18170
law 18196
= 18166 5184
refl 18166
law 18199
subst 18198 241 18170 18188 18200
subst 18169 18195 18170 18197 18201
subst 18169 18170 18111 18194 18202
mp 18167 18168 18203
intro 18204
mp 18115 2416 18205
* 0 18111
+ 18207 51
= 51 18208
spec 18119 0 2416
= 1 18208
= 18208 1
+ 0 51
spec 3 51 2416
= 18208 16150
= 18207 1
* 0 18170
spec 49 18170 2416
= 18207 48
refl 18207
law 18220
subst 18219 18111 18170 18193 18221
subst 18216 18217 0 18218 18222
refl 18208
law 18224
subst 18215 18207 0 18223 18225
subst 18212 18213 51 18214 18226
subst 18211 18208 51 18227 18225
mp 18209 18210 18228
intro 18229
mp 18121 18206 18230
intro 18231
mp 18124 2416 18232
mp 18158 2416 11899
mp 18124 18234 18232
intro 18235
mp 18161 18233 18236
intro 18237
mp 18164 18165 18238
intro 18239
mp 18109 18110 18240
intro 18241
mp 1148 18075 18242
intro 18243
imp 209 89
spec 524 1 2416
spec 523 5 18246
mp 18245 18247 2416
mp 191 2416 18248
intro 18249
dne 18250
intro 18251
gen 18252
gen 18253
mp 1129 18244 18254
intro 18255
mp 923 2416 2416
intro 18257
intro 18258
mp 1119 2416 18259
intro 18260
dne 18261
mp 922 18262 2416
intro 18263
intro 18264
gen 18265
gen 18266
gen 18267
mp 1125 18256 18268
intro 18269
+ 132 863
= 18271 865
imp 18272 89
all 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
= 117 236
imp 18279 89
all 18280
imp 18281 89
imp 18282 240
imp 240 18282
imp 18284 89
imp 18283 18285
imp 18286 89
imp 18278 18287
imp 18287 18278
imp 18289 89
imp 18288 18290
imp 18291 89
spec 887 5 2416
spec 18292 1 18293
mp 882 2416 2416
intro 18295
intro 18296
mp 885 18294 18297
intro 18298
dne 18299
+ 638 863
+ 17 17
+ 18302 242
= 18301 18303
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
+ 138 863
+ 638 242
= 18311 18312
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
all 18317
imp 18318 89
+ 117 242
= 18271 18320
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
imp 18319 18327
+ 11308 863
= 18329 18312
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
all 18334
imp 18335 89
+ 297 863
= 18337 18320
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 18336 18344
all 18345
all 18328
all 18347
spec 901 241 2416
spec 18348 5 18349
spec 18346 1 18350
spec 18328 1 18351
+ 0 863
= 18353 18303
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
+ 0 242
= 18301 18361
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
+ 132 117
+ 18369 863
= 18370 18361
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
all 18375
imp 18376 89
= 18353 865
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
= 18370 865
imp 18385 89
all 18386
imp 18387 89
imp 18388 89
all 18389
imp 18390 89
imp 18384 18391
imp 18377 18392
+ 297 132
+ 18394 863
= 18395 18320
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
all 18400
imp 18401 89
= 18395 865
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 872 18409
imp 18402 18410
all 18411
imp 872 18278
imp 18327 18413
all 18414
all 18415
spec 329 241 2416
spec 18416 8 18417
spec 18412 0 18418
spec 18393 236 18419
= 242 18
imp 18421 89
all 18422
imp 18423 89
+ 17 863
= 18425 18361
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
imp 246 18432
spec 356 241 2416
spec 18433 8 18434
imp 911 18424
imp 18424 911
imp 18437 89
imp 18436 18438
spec 251 8 2416
mp 18436 2416 2416
intro 18441
intro 18442
mp 18439 18440 18443
intro 18444
dne 18445
mp 911 18446 2416
mp 18424 18435 18447
mp 18368 18420 18448
+ 18302 863
= 18450 18361
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
all 18455
imp 18456 89
+ 117 117
+ 18458 863
= 18459 865
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
+ 18458 242
= 18425 18467
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
all 18472
imp 18473 89
imp 18466 18474
= 18425 18320
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
imp 872 18482
all 18483
spec 353 241 2416
spec 18484 236 18485
spec 18475 0 18486
+ 5 5
= 242 18488
imp 18489 89
all 18490
imp 18491 89
spec 18433 236 18434
= 18488 236
imp 18494 89
all 18495
imp 18496 89
imp 18497 18492
imp 18492 18497
imp 18499 89
imp 18498 18500
spec 251 236 2416
mp 18498 2416 2416
intro 18503
intro 18504
mp 18501 18502 18505
intro 18506
dne 18507
= 236 236
spec 18495 1 2416
refl 236
law 18511
mp 18509 18510 18512
intro 18513
mp 18497 18508 18514
mp 18492 18493 18515
mp 18457 18487 18516
mp 18360 18449 18517
mp 18310 18352 18518
mp 872 18300 18519
intro 18520
mp 912 2416 18521
mp 18437 2416 2416
intro 18523
intro 18524
mp 18439 18440 18525
intro 18526
dne 18527
imp 18432 246
spec 295 241 2416
spec 18529 8 18530
= 18370 18467
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18466 18391
imp 18538 18539
spec 18412 236 18418
spec 18540 0 18541
imp 18327 18319
imp 18344 18336
all 18544
all 18543
all 18546
spec 906 241 2416
spec 18547 5 18548
spec 18545 1 18549
spec 18543 1 18550
mp 883 2416 2416
intro 18552
intro 18553
mp 885 18294 18554
intro 18555
dne 18556
mp 881 18557 2416
mp 872 18551 18558
mp 18310 18542 18559
mp 18457 18560 18516
mp 18368 18531 18561
mp 18424 18528 18562
intro 18563
mp 913 18522 18564
intro 18565
gen 18566
gen 18567
mp 918 18270 18568
intro 18569
+ 928 749
+ 18369 751
= 18571 18572
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
+ 748 132
* 1364 5
+ 18580 18581
+ 18394 2503
= 18582 18583
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
* 748 17
+ 928 18591
= 18592 18572
imp 18593 89
all 18594
imp 18595 89
spec 18588 5 2416
spec 18594 1 2416
= 18592 1
+ 299 17
+ 297 18591
+ 18601 117
= 18602 1
+ 301 17
+ 132 749
+ 18605 117
= 18606 1
+ 5222 619
+ 18369 749
= 1 18609
= 18609 1
+ 619 5222
+ 117 132
+ 18613 13409
= 18614 1
+ 17 13898
+ 117 13436
+ 13409 118
= 18617 18618
spec 14255 5222 14256
spec 18619 117 18620
+ 17 13960
+ 117 13962
= 18623 118
refl 18622
law 18625
subst 18624 13960 13898 13967 18626
+ 18613 1
+ 117 133
= 18628 18629
spec 14277 117 14278
spec 18630 5222 18631
subst 18615 18622 18616 18627 18632
subst 18615 18616 18608 18621 18633
+ 18613 749
= 18635 18628
refl 620
law 18637
subst 18636 300 5222 14052 18638
= 18609 14056
spec 13965 17 13966
refl 890
law 18642
subst 18640 638 619 18641 18643
subst 18611 620 18612 18639 18644
subst 18611 18612 18608 18634 18645
subst 18610 890 18608 18646 18643
+ 13898 17
+ 13902 117
= 18649 1
+ 5222 638
+ 13409 18369
= 18652 13436
refl 18651
law 18654
subst 18653 638 619 18641 18655
+ 13902 1
+ 13409 133
= 18657 18658
spec 13482 117 13483
spec 18659 17 18660
subst 18650 18651 18608 18656 18661
= 18606 11636
= 18605 1
= 18605 133
refl 301
law 18666
subst 18665 300 5222 14052 18667
subst 18664 13960 13898 13967 18668
refl 18604
law 18670
subst 18663 301 13898 18669 18671
subst 18607 18648 18608 18662 18672
subst 18607 18608 890 18647 18673
= 18602 11636
refl 18600
law 18676
subst 18675 299 301 2416 18677
subst 18603 18604 890 18674 18678
+ 13393 617
= 1 18602
+ 13393 132
+ 18682 17
+ 13411 297
+ 18684 117
= 18685 1
+ 13393 138
+ 13411 928
= 18688 13445
spec 13741 17 13742
refl 18687
law 18691
subst 18689 138 617 18690 18692
+ 18684 1
+ 13411 11357
= 18694 18695
spec 14000 132 14001
spec 18696 17 18697
subst 18686 18687 18680 18693 18698
= 18601 1
+ 132 13393
spec 13741 13393 13742
= 18601 11357
spec 14050 5 14051
refl 299
law 18705
subst 18703 298 13393 18704 18706
subst 18700 18701 18682 18702 18707
subst 18675 299 18682 18708 18677
subst 18603 18683 18680 18699 18709
subst 18681 18600 18680 18710 18677
+ 617 13393
+ 117 297
+ 18713 13411
= 18714 1
+ 17 18682
+ 117 13445
+ 13411 118
= 18717 18718
spec 14255 13393 14256
spec 18719 132 18720
+ 17 18701
+ 297 13411
+ 117 18723
= 18724 118
refl 18722
law 18726
subst 18725 18701 18682 18702 18727
+ 18713 1
+ 117 11357
= 18729 18730
spec 14277 132 14278
spec 18731 13393 18732
subst 18715 18722 18716 18728 18733
subst 18715 18716 18680 18721 18734
+ 18713 18591
= 18736 18729
refl 618
law 18738
subst 18737 298 13393 18704 18739
+ 1 18591
= 18592 18741
refl 889
law 18743
subst 18742 138 617 18690 18744
subst 18599 618 18712 18740 18745
subst 18599 18712 18680 18735 18746
subst 18599 18680 18600 18711 18747
subst 18599 18600 890 18679 18748
mp 891 18598 18749
intro 18750
mp 18596 18597 18751
intro 18752
mp 18590 2416 18753
intro 18754
gen 18755
mp 304 2416 18756
intro 18757
dne 18758
mp 18579 2416 18759
intro 18760
gen 18761
mp 307 2416 18762
intro 18763
dne 18764
intro 18765
gen 18766
gen 18767
gen 18768
gen 18769
mp 907 18570 18770
intro 18771
+ 748 18581
+ 297 2503
= 18773 18774
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
= 18601 752
imp 18782 89
all 18783
imp 18784 89
spec 18779 5 2416
spec 18783 1 2416
+ 17 299
+ 17 301
= 18788 18789
+ 1 18601
+ 1 18605
= 18791 18792
= 18601 18605
imp 18793 18794
* 1364 117
+ 748 18796
+ 1 18797
= 18798 13
= 18797 5
imp 18799 18800
all 18801
spec 46 299 2416
spec 18802 301 18803
spec 18795 17 18804
+ 117 18601
= 18806 1
+ 117 18605
= 1 18808
= 18808 1
= 18808 118
refl 18789
law 18812
subst 18811 301 13898 18669 18813
subst 18810 18616 18608 18621 18814
subst 18809 18789 18608 18815 18813
subst 18611 18608 18789 18816 18646
subst 18599 890 18789 18817 2416
= 1 18592
subst 18819 889 18680 18747 18744
= 18806 118
refl 18788
law 18822
subst 18821 299 18682 18708 18823
subst 18807 18716 18680 18721 18824
subst 18807 18680 889 18820 18825
subst 18807 889 18789 18818 18826
mp 18790 18805 18827
mp 302 18787 18828
intro 18829
mp 18785 18786 18830
intro 18831
mp 18781 2416 18832
intro 18833
gen 18834
mp 893 2416 18835
intro 18836
dne 18837
mp 759 2416 18838
intro 18839
gen 18840
mp 896 2416 18841
intro 18842
dne 18843
intro 18844
gen 18845
gen 18846
gen 18847
gen 18848
mp 902 18772 18849
intro 18850
spec 251 1 2416
mp 248 2416 2416
intro 18853
intro 18854
mp 250 18852 18855
intro 18856
dne 18857
spec 18529 1 18530
= 864 18361
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
+ 132 242
= 864 18867
imp 18868 89
all 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 18278 872
imp 18874 18875
spec 18416 1 18417
spec 18415 5 18877
spec 18876 0 18878
= 18425 18867
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
imp 18278 18886
spec 18484 5 18485
spec 18887 1 18888
mp 872 18889 2416
mp 18482 18879 18890
= 242 17
imp 18892 89
all 18893
imp 18894 89
spec 18433 5 18434
imp 876 18895
imp 18895 876
imp 18898 89
imp 18897 18899
spec 251 5 2416
mp 18897 2416 2416
intro 18902
intro 18903
mp 18900 18901 18904
intro 18905
dne 18906
mp 876 18907 2416
mp 18895 18896 18908
mp 18866 18891 18909
mp 18432 18859 18910
mp 246 18858 18911
intro 18912
mp 877 2416 18913
mp 18898 2416 2416
intro 18915
intro 18916
mp 18900 18901 18917
intro 18918
dne 18919
spec 18529 5 18530
= 18337 865
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 872 18928
imp 18344 18929
all 18930
spec 18416 5 18417
spec 18931 1 18932
spec 18414 0 18933
spec 18484 1 18485
spec 18483 5 18935
mp 18482 18936 18890
mp 872 18934 18937
spec 18433 1 18434
mp 247 2416 2416
intro 18940
intro 18941
mp 250 18852 18942
intro 18943
dne 18944
mp 240 18945 2416
mp 246 18939 18946
mp 18432 18938 18947
mp 18866 18921 18948
mp 18895 18920 18949
intro 18950
mp 878 18914 18951
intro 18952
intro 18953
mp 882 2416 18954
imp 876 89
+ 51 863
= 18957 865
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
+ 51 242
= 864 18965
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
= 18271 18965
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 18964 18278
imp 18979 18980
spec 18931 51 18932
spec 18981 1 18982
imp 462 432
= 473 117
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
imp 472 18989
imp 18990 89
imp 468 18991
imp 18992 89
imp 18984 18993
imp 18994 89
imp 18995 89
all 18996
imp 838 89
all 18998
imp 18999 89
spec 457 5 2416
spec 19000 241 19001
imp 462 408
= 473 132
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
imp 472 19008
imp 19009 89
imp 468 19010
imp 19011 89
imp 19003 19012
imp 19013 89
imp 19014 485
imp 18282 89
all 19015
imp 19016 19017
imp 19017 19016
imp 19019 89
imp 19018 19020
spec 861 17 2416
mp 19018 2416 2416
intro 19023
intro 19024
mp 19021 19022 19025
intro 19026
dne 19027
mp 19016 19028 2416
spec 19015 1 19029
mp 18995 19030 2416
spec 18483 17 18935
+ 297 242
= 18425 19033
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19014 19040
imp 431 4877
= 442 297
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
imp 441 19047
imp 19048 89
imp 437 19049
imp 19050 89
imp 19042 19051
imp 19052 89
+ 748 258
= 281 19054
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
all 19059
imp 19060 89
imp 19053 19061
all 19062
spec 604 17 2416
spec 19063 241 19064
spec 19041 1 19065
mp 18995 19066 2416
mp 18886 19032 19067
subst 18928 1 51 19031 19068
mp 18979 2416 19069
intro 19070
gen 19071
mp 18997 19002 19072
intro 19073
dne 19074
mp 18972 18983 19075
= 18425 18965
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
all 19081
imp 19082 89
spec 18483 51 18935
imp 484 89
all 19085
spec 457 1 2416
spec 456 241 19087
imp 18995 485
all 19089
imp 18956 19090
imp 19090 18956
imp 19092 89
imp 19091 19093
spec 861 5 2416
mp 19091 2416 2416
intro 19096
intro 19097
mp 19094 19095 19098
intro 19099
dne 19100
imp 18282 876
imp 876 18282
imp 19103 89
imp 19102 19104
mp 19103 2416 2416
intro 19106
intro 19107
mp 19105 2416 19108
intro 19109
dne 19110
mp 876 19111 2416
mp 18282 2416 19112
intro 19113
mp 18956 19101 19114
spec 19089 1 19115
mp 484 19116 2416
imp 18995 18886
+ 297 258
= 281 19119
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
all 19124
imp 19125 89
imp 838 19126
all 19127
spec 604 5 2416
spec 19128 241 19129
spec 19118 1 19130
mp 484 19131 2416
mp 18482 18936 19132
subst 18278 1 51 19117 19133
mp 18972 2416 19134
intro 19135
gen 19136
mp 19086 19088 19137
intro 19138
dne 19139
mp 19083 19084 19140
mp 18964 19076 19141
mp 872 2416 19142
intro 19143
= 18271 18361
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
imp 18384 18278
imp 19151 19152
spec 18931 0 18932
spec 19153 1 19154
mp 18866 19155 18909
spec 18483 0 18935
mp 877 2416 2416
intro 19158
intro 19159
mp 880 2416 19160
intro 19161
dne 19162
mp 876 19163 2416
mp 240 18945 19164
mp 246 18939 19165
mp 18432 19157 19166
mp 18384 19156 19167
mp 872 2416 19168
intro 19169
mp 18956 19144 19170
intro 19171
dne 19172
intro 19173
mp 883 18955 19174
intro 19175
gen 19176
gen 19177
mp 888 18851 19178
intro 19179
imp 18995 486
spec 488 5 2416
spec 19181 1 19182
mp 484 19183 2416
imp 196 18895
imp 18895 196
imp 19186 89
imp 19185 19187
= 242 117
imp 19189 89
all 19190
imp 19191 89
imp 196 19192
imp 19192 196
imp 19194 89
imp 19193 19195
imp 19196 89
imp 18995 19197
= 70 132
imp 19199 89
all 19200
imp 19201 89
imp 196 19202
imp 19202 196
imp 19204 89
imp 19203 19205
imp 19206 89
imp 838 19207
all 19208
spec 816 5 2416
spec 19209 241 19210
spec 19198 1 19211
mp 484 19212 2416
mp 19185 2416 2416
intro 19214
intro 19215
mp 19188 19213 19216
intro 19217
dne 19218
mp 196 19219 2416
mp 18895 18920 19220
mp 876 2416 19221
intro 19222
mp 197 19184 19223
intro 19224
gen 19225
intro 19226
mp 857 2416 19227
= 0 51
= 358 51
imp 19230 89
all 19231
imp 19232 89
spec 5863 51 5864
mp 19233 19234 9448
spec 19089 1 2416
mp 484 19236 2416
imp 18995 196
all 19238
imp 876 19239
imp 19239 876
imp 19241 89
imp 19240 19242
spec 852 5 2416
mp 19240 2416 2416
intro 19245
intro 19246
mp 19243 19244 19247
intro 19248
dne 19249
mp 876 19250 2416
spec 19238 1 19251
mp 484 19252 2416
subst 463 1 0 19253 2512
subst 5861 1 51 19237 19254
mp 19229 19235 19255
mp 89 2416 19256
intro 19257
gen 19258
mp 19086 19088 19259
intro 19260
dne 19261
intro 19262
intro 19263
mp 858 19228 19264
intro 19265
gen 19266
mp 862 19180 19267
intro 19268
+ 117 69
+ 0 70
= 19270 19271
imp 19272 89
all 19273
imp 19274 89
imp 19275 89
all 19276
imp 19277 89
imp 453 196
all 19279
imp 362 19280
imp 19278 19281
spec 844 1 2416
spec 843 0 19283
spec 19282 241 19284
mp 18432 19285 18947
= 18170 241
spec 466 51 2416
= 1 241
refl 241
law 19290
subst 19289 241 18170 18188 19291
mp 19287 19288 19292
intro 19293
mp 468 19286 19294
intro 19295
mp 848 2416 19296
spec 19238 1 2416
mp 484 19298 2416
subst 18278 1 0 19299 19133
mp 18866 2416 19300
intro 19301
gen 19302
mp 19086 19088 19303
intro 19304
dne 19305
mp 18432 18859 19306
mp 246 18858 19307
intro 19308
mp 849 19297 19309
intro 19310
gen 19311
mp 853 19269 19312
intro 19313
imp 494 109
imp 11822 19315
imp 317 19316
all 19317
spec 683 5 2416
spec 19318 1 19319
spec 681 17 19320
+ 297 153
= 19322 594
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
+ 748 333
= 332 19330
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
+ 748 331
= 19338 334
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
imp 19345 341
imp 19337 19346
+ 117 751
= 18605 19348
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
all 19353
imp 19354 89
+ 117 749
+ 17 751
= 19356 19357
imp 19358 89
all 19359
imp 19360 89
imp 19361 89
all 19362
imp 19363 89
= 18605 19357
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 19364 19371
imp 19355 19372
all 19373
all 19374
spec 329 5 2416
spec 19375 1 19376
spec 327 117 19377
spec 19347 17 19378
imp 407 4877
= 414 297
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
imp 392 19385
imp 19386 89
imp 413 19387
imp 19388 89
imp 19380 19389
imp 19390 89
= 342 19330
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
imp 19391 19398
imp 431 2506
= 442 748
imp 19401 89
all 19402
imp 19403 89
imp 19404 89
imp 441 19405
imp 19406 89
imp 437 19407
imp 19408 89
imp 19400 19409
imp 19410 89
+ 1364 258
= 281 19412
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
all 19417
imp 19418 89
imp 19411 19419
all 19420
spec 604 117 2416
spec 19421 5 19422
spec 19399 1 19423
mp 838 19424 2416
mp 19126 19379 19425
mp 19329 19426 2416
mp 601 19321 19427
mp 835 2416 2416
intro 19429
intro 19430
mp 837 2416 19431
intro 19432
dne 19433
imp 9736 362
imp 9474 19435
spec 17816 173 17817
spec 19436 5 19437
= 2 117
imp 19439 89
all 19440
imp 19441 89
imp 102 368
spec 180 0 2416
spec 19443 17 19444
spec 102 17 2416
mp 19442 19445 19446
mp 9470 19438 19447
mp 922 19448 2416
mp 437 19434 19449
mp 441 2416 2416
intro 19451
intro 19452
mp 833 19450 19453
intro 19454
dne 19455
mp 441 19428 19456
mp 922 19457 2416
intro 19458
gen 19459
intro 19460
intro 19461
gen 19462
gen 19463
gen 19464
mp 845 19314 19465
intro 19466
+ 132 153
= 19468 282
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
+ 0 333
= 342 19476
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
imp 19483 270
spec 295 5 2416
spec 19484 17 19485
+ 297 331
= 19487 334
imp 19488 89
all 19489
imp 19490 89
imp 19491 89
all 19492
imp 19493 89
+ 17 298
= 19495 301
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
imp 317 19502
all 19503
spec 353 5 2416
spec 19504 1 19505
spec 351 17 19506
+ 297 333
= 342 19508
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 425 19515
spec 19063 5 19064
spec 19516 1 19517
mp 453 19518 2416
mp 601 19507 19519
subst 19494 1 0 2416 19520
mp 19475 19486 19521
intro 19522
mp 809 2416 19523
imp 407 196
= 414 0
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
imp 392 19530
imp 19531 89
imp 413 19532
imp 19533 89
imp 19525 19534
imp 19535 89
imp 19536 89
all 19537
imp 801 89
all 19539
imp 19540 89
spec 457 0 2416
spec 19541 5 19542
imp 2093 196
+ 333 5
= 19545 0
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
imp 494 19550
imp 19551 89
imp 1226 19552
imp 19553 89
imp 19544 19554
imp 19555 89
imp 19556 196
spec 803 17 2416
spec 19557 1 19558
mp 19536 19559 2416
= 19487 19476
imp 19561 89
all 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
imp 19567 109
imp 109 19567
imp 19569 89
imp 19568 19570
= 17 132
imp 2093 19572
+ 333 117
= 19574 297
imp 19575 89
all 19576
imp 19577 89
imp 19578 89
imp 11271 19579
imp 19580 89
imp 1226 19581
imp 19582 89
imp 19573 19583
imp 19584 89
+ 748 298
+ 0 300
= 19586 19587
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 19594 569
imp 569 19594
imp 19596 89
imp 19595 19597
imp 19598 89
imp 19556 19599
imp 19585 19600
imp 712 12165
= 723 748
imp 19603 89
all 19604
imp 19605 89
imp 19606 89
imp 722 19607
imp 19608 89
imp 718 19609
imp 19610 89
imp 19602 19611
imp 19612 89
imp 712 196
= 736 0
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
imp 562 19619
imp 19620 89
imp 718 19621
imp 19622 89
imp 19614 19623
imp 19624 89
+ 1364 749
+ 0 751
= 19626 19627
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
imp 19634 109
imp 109 19634
imp 19636 89
imp 19635 19637
imp 19638 89
imp 19625 19639
imp 19613 19640
all 19641
= 5 748
imp 1893 19643
+ 751 17
= 19645 1364
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
imp 1502 19650
imp 19651 89
imp 12018 19652
imp 19653 89
imp 19644 19654
imp 19655 89
imp 1893 432
+ 751 5
= 19658 117
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
imp 13308 19663
imp 19664 89
imp 12018 19665
imp 19666 89
imp 19657 19667
imp 19668 89
+ 1027 18581
+ 132 2503
= 19670 19671
imp 19672 89
all 19673
imp 19674 89
imp 19675 89
all 19676
imp 19677 89
imp 19678 109
imp 109 19678
imp 19680 89
imp 19679 19681
imp 19682 89
imp 19669 19683
imp 19656 19684
all 19685
all 19686
imp 2558 713
+ 2503 17
= 19689 132
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
imp 1684 19694
imp 19695 89
imp 15251 19696
imp 19697 89
imp 19688 19698
imp 19699 89
imp 2558 432
= 7 1364
imp 19702 89
all 19703
imp 19704 89
+ 2503 5
= 19706 117
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
imp 19705 19711
imp 19712 89
imp 15251 19713
imp 19714 89
imp 19701 19715
imp 19716 89
+ 297 7651
+ 132 3379
= 19718 19719
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 19726 109
imp 109 19726
imp 19728 89
imp 19727 19729
imp 19730 89
imp 19717 19731
imp 19700 19732
all 19733
all 19734
all 19735
spec 770 17 2416
spec 19736 117 19737
spec 19687 0 19738
spec 19642 5 19739
spec 19601 1 19740
mp 784 19741 2416
mp 19536 19742 2416
mp 19568 2416 2416
intro 19744
intro 19745
mp 19571 19743 19746
intro 19747
dne 19748
= 258 132
imp 19750 89
all 19751
imp 19752 89
= 333 5
imp 19754 89
all 19755
imp 19756 89
= 19495 19587
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
imp 19757 19764
spec 356 17 2416
spec 19765 117 19766
mp 19753 19767 2416
mp 19567 19749 19768
subst 569 1 0 19560 19769
mp 431 2416 19770
intro 19771
gen 19772
mp 19538 19543 19773
intro 19774
dne 19775
intro 19776
mp 810 19524 19777
intro 19778
intro 19779
gen 19780
gen 19781
gen 19782
mp 817 19467 19783
intro 19784
imp 431 5187
+ 70 0
= 19787 0
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
imp 437 19792
imp 19793 89
imp 437 19794
imp 19795 89
imp 19786 19796
imp 19797 89
= 773 0
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
imp 678 19803
imp 19804 89
imp 413 19805
imp 19806 89
imp 490 19807
imp 19808 89
imp 19536 109
imp 19809 19810
imp 2093 431
+ 333 17
= 19813 0
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
imp 11822 19818
imp 19819 89
imp 1226 19820
imp 19821 89
imp 19812 19822
imp 19823 89
imp 19556 109
imp 19824 19825
all 19826
all 19811
all 19828
spec 789 0 2416
spec 19829 5 19830
spec 19827 1 19831
spec 19811 0 19832
mp 801 19833 2416
mp 19786 2416 5206
mp 437 2416 2416
* 5 0
+ 19837 0
= 19838 0
spec 19789 0 2416
* 17 0
+ 19841 0
= 19842 1
+ 0 0
add0 0
law 19845
= 19842 5184
mul0 5
law 19848
refl 19838
law 19850
subst 19847 19837 0 19849 19851
subst 19843 19844 0 19846 19852
mp 19839 19840 19853
intro 19854
mp 19791 19836 19855
intro 19856
intro 19857
mp 19795 19835 19858
intro 19859
mp 19798 19834 19860
intro 19861
gen 19862
gen 19863
mp 804 19785 19864
intro 19865
imp 407 89
imp 11271 775
imp 19868 89
= 19813 297
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
imp 11822 19874
imp 19875 89
imp 552 19871
imp 19877 89
imp 9324 89
imp 109 19879
+ 331 117
= 19881 297
imp 19882 89
imp 11275 19883
imp 19884 89
= 989 748
imp 19886 89
all 19887
imp 19888 89
+ 5777 132
= 19890 748
imp 19891 89
imp 19889 19892
imp 19893 89
+ 298 1
= 19895 748
imp 19896 89
imp 13308 19897
imp 19898 89
imp 2485 89
imp 37 19900
imp 19901 89
imp 19899 19902
imp 19894 19903
= 5891 1364
imp 19905 89
all 19906
imp 19907 89
+ 5780 297
= 19909 1364
imp 19910 89
imp 19908 19911
imp 19912 89
+ 749 1
= 19914 1364
imp 19915 89
imp 19705 19916
imp 19917 89
imp 8861 89
imp 568 19919
imp 19920 89
imp 19918 19921
imp 19913 19922
all 19923
+ 5783 17
= 19925 1027
imp 19926 89
imp 9718 19927
imp 19928 89
= 7 1027
imp 19930 89
all 19931
imp 19932 89
+ 18581 1
= 19934 1027
imp 19935 89
imp 19933 19936
imp 19937 89
= 132 5
imp 19939 570
imp 19940 89
imp 19938 19941
imp 19929 19942
all 19943
all 19944
* 1027 117
+ 19946 17
= 19947 990
imp 19948 89
imp 10529 19949
imp 19950 89
+ 7651 1
= 19952 990
imp 19953 89
imp 5303 19954
imp 19955 89
imp 19956 572
imp 19951 19957
all 19958
all 19959
all 19960
= 554 1019
imp 19962 89
imp 552 19963
imp 19964 89
= 563 1019
imp 19966 89
imp 562 19967
imp 19968 89
imp 19969 572
imp 19965 19970
all 19971
all 19972
all 19973
all 19974
spec 579 297 2416
spec 19975 132 19976
spec 19961 5 19977
spec 19945 117 19978
spec 19924 1 19979
spec 19904 17 19980
mp 19885 19981 2416
mp 19878 19982 2416
mp 9324 2416 2416
intro 19984
intro 19985
mp 19880 19983 19986
intro 19987
dne 19988
intro 19989
mp 552 2416 2416
mp 19870 19991 2416
intro 19992
mp 19878 19990 19993
mp 9324 2416 19994
intro 19995
gen 19996
mp 19872 2416 19997
intro 19998
dne 19999
intro 20000
mp 19873 2416 2416
intro 20002
intro 20003
mp 19875 2416 20004
intro 20005
dne 20006
mp 19873 20001 20007
intro 20008
mp 11822 2416 2416
intro 20010
intro 20011
mp 19875 2416 20012
intro 20013
dne 20014
mp 11822 20009 20015
intro 20016
= 5 132
imp 2093 20018
imp 1226 19876
imp 20020 89
imp 20019 20021
mp 20020 2416 2416
intro 20023
intro 20024
mp 20022 2416 20025
intro 20026
dne 20027
= 0 117
imp 20029 89
= 2 132
imp 20031 89
all 20032
imp 20033 89
imp 5862 362
imp 102 20035
spec 215 0 2416
spec 20036 117 20037
spec 102 117 2416
mp 20034 20038 20039
subst 196 0 117 2416 5205
mp 2093 2416 20041
intro 20042
mp 20030 20040 20043
mp 1226 20028 20044
mp 19876 20017 20045
intro 20046
mp 11271 2416 2416
mp 774 20048 2416
intro 20049
mp 19869 20047 20050
mp 37 2416 20051
intro 20052
gen 20053
mp 776 2416 20054
intro 20055
dne 20056
intro 20057
mp 777 2416 2416
intro 20059
intro 20060
mp 779 2416 20061
intro 20062
dne 20063
mp 777 20058 20064
intro 20065
mp 678 2416 2416
intro 20067
intro 20068
mp 779 2416 20069
intro 20070
dne 20071
mp 678 20066 20072
intro 20073
mp 781 2416 2416
intro 20075
intro 20076
mp 783 2416 20077
intro 20078
dne 20079
= 0 17
imp 20081 89
spec 20036 17 20037
mp 19442 20083 19446
subst 196 0 17 2416 5205
mp 407 2416 20085
intro 20086
mp 20082 20084 20087
mp 413 20080 20088
mp 780 20074 20089
mp 109 2416 20090
intro 20091
mp 409 2416 2416
intro 20093
intro 20094
mp 424 2416 20095
intro 20096
dne 20097
mp 407 20098 2416
subst 463 1 117 20099 2512
mp 772 2416 2416
intro 20101
intro 20102
mp 783 2416 20103
intro 20104
dne 20105
mp 407 20106 2416
subst 569 117 1 20100 20107
mp 109 2416 20108
intro 20109
mp 19867 20092 20110
intro 20111
dne 20112
intro 20113
intro 20114
gen 20115
gen 20116
gen 20117
gen 20118
mp 790 19866 20119
intro 20120
imp 712 89
+ 132 18581
+ 17 2503
= 20123 20124
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
all 20129
imp 20130 89
= 548 748
imp 20132 89
all 20133
imp 20134 89
imp 13308 569
imp 20135 20136
imp 20131 20137
+ 117 7651
+ 17 3379
= 20139 20140
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 19705 109
imp 1684 20148
imp 20147 20149
all 20150
spec 683 132 2416
spec 20151 5 20152
spec 20138 1 20153
= 750 19357
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
+ 297 751
= 19356 20162
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
+ 748 2503
= 20123 20170
imp 20171 89
all 20172
imp 20173 89
imp 20174 89
all 20175
imp 20176 89
= 18773 20124
imp 20178 89
all 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
imp 20184 20131
imp 20177 20185
+ 117 3379
= 19718 20187
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
all 20192
imp 20193 89
= 19718 20140
imp 20195 89
all 20196
imp 20197 89
imp 20198 89
all 20199
imp 20200 89
imp 20147 20201
imp 20194 20202
all 20203
* 990 5
+ 132 20205
+ 117 3646
= 20206 20207
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
+ 117 20205
+ 17 3646
= 20215 20216
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
= 20206 20216
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
all 20228
imp 20229 89
imp 20223 20230
imp 20214 20231
all 20232
all 20233
spec 329 132 2416
spec 20234 5 20235
spec 20204 117 20236
spec 20186 1 20237
imp 1893 4877
= 19658 297
imp 20240 89
all 20241
imp 20242 89
imp 20243 89
imp 13308 20244
imp 20245 89
imp 12018 20246
imp 20247 89
imp 20239 20248
imp 20249 89
+ 17 18581
= 20251 20170
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
imp 20250 20258
spec 19421 132 19422
spec 20259 5 20260
mp 734 20261 2416
mp 20169 20238 20262
+ 297 18581
= 20264 20124
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 20271 20184
imp 18781 20272
+ 1364 7651
= 20274 20187
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
all 20279
imp 20280 89
= 20274 20140
imp 20282 89
all 20283
imp 20284 89
imp 20285 89
all 20286
imp 20287 89
imp 20147 20288
imp 20281 20289
all 20290
spec 20234 117 20235
spec 20291 17 20292
spec 20273 1 20293
mp 759 20294 2416
+ 17 749
= 20296 752
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
all 20301
imp 20302 89
+ 117 18581
= 20304 20124
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
+ 117 2503
= 20251 20312
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 20311 20319
+ 17 7651
= 20321 20187
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
all 20326
imp 20327 89
imp 20147 20328
all 20329
spec 353 132 2416
spec 20330 1 20331
spec 20320 17 20332
imp 1893 408
= 19658 132
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
imp 13308 20339
imp 20340 89
imp 12018 20341
imp 20342 89
imp 20334 20343
imp 20344 89
= 20251 18774
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
imp 20345 20352
spec 19063 132 19064
spec 20353 1 20354
mp 747 20355 2416
mp 20303 20333 20356
mp 19371 20295 20357
mp 20161 20263 20358
mp 19364 20154 20359
mp 731 2416 2416
intro 20361
intro 20362
mp 733 2416 20363
intro 20364
dne 20365
= 0 132
imp 20367 89
= 2 297
imp 20369 89
all 20370
imp 20371 89
spec 20036 132 20037
spec 102 132 2416
mp 20372 20373 20374
subst 196 0 132 2416 5205
mp 712 2416 20376
intro 20377
mp 20368 20375 20378
mp 718 20366 20379
mp 722 2416 2416
intro 20381
intro 20382
mp 729 20380 20383
intro 20384
dne 20385
mp 722 20360 20386
mp 744 2416 2416
intro 20388
intro 20389
mp 746 2416 20390
intro 20391
dne 20392
mp 718 20393 20379
mp 562 2416 2416
intro 20395
intro 20396
mp 742 20394 20397
intro 20398
dne 20399
mp 562 20387 20400
mp 109 2416 20401
intro 20402
mp 735 2416 2416
intro 20404
intro 20405
mp 746 2416 20406
intro 20407
dne 20408
mp 712 20409 2416
subst 463 1 17 20410 2512
+ 297 695
+ 132 48
= 20412 20413
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
all 20418
imp 20419 89
imp 20420 9324
imp 9324 20420
imp 20422 89
imp 20421 20423
+ 748 695
= 20425 697
imp 20426 89
all 20427
imp 20428 89
imp 20429 89
all 20430
imp 20431 89
imp 20432 2485
imp 2485 20432
imp 20434 89
imp 20433 20435
imp 20436 89
spec 710 117 2416
spec 20437 17 20438
mp 20421 2416 2416
intro 20440
intro 20441
mp 20424 20439 20442
intro 20443
dne 20444
+ 748 69
+ 297 70
= 20446 20447
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
all 20452
imp 20453 89
subst 20454 132 0 2416 2416
mp 20420 20445 20455
subst 2485 17 1 20411 20456
mp 714 2416 2416
intro 20458
intro 20459
mp 733 2416 20460
intro 20461
dne 20462
mp 712 20463 2416
subst 569 117 1 20457 20464
mp 109 2416 20465
intro 20466
mp 20122 20403 20467
intro 20468
dne 20469
intro 20470
mp 760 2416 20471
= 19356 752
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
= 750 19348
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
= 18773 19671
imp 20487 89
all 20488
imp 20489 89
imp 20490 89
all 20491
imp 20492 89
imp 20131 20184
imp 20493 20494
spec 20291 5 20292
spec 20495 17 20496
= 20251 19671
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
imp 20131 20504
spec 20330 5 20331
spec 20505 117 20506
mp 20169 20507 20262
mp 20486 20497 20508
subst 432 5 1 2416 9465
subst 20352 1 5 20510 20356
mp 20479 20509 20511
intro 20512
mp 761 20472 20513
intro 20514
intro 20515
intro 20516
gen 20517
gen 20518
gen 20519
gen 20520
gen 20521
mp 771 20121 20522
intro 20523
* 0 17
+ 132 20525
= 20526 1
= 696 1
= 696 118
refl 697
law 20530
subst 20529 48 0 5731 20531
subst 20528 16125 17 16528 20532
subst 20527 697 17 20533 2416
= 1 20526
= 20526 133
spec 49 5 2416
refl 696
law 20538
subst 20536 695 0 20537 20539
subst 20527 14554 117 14558 20540
subst 20535 696 117 20541 20539
subst 2485 696 17 20534 20542
mp 9324 2416 20543
intro 20544
gen 20545
mp 700 2416 20546
intro 20547
dne 20548
mp 37 2416 20549
intro 20550
gen 20551
mp 703 2416 20552
intro 20553
dne 20554
intro 20555
mp 705 2416 20556
+ 132 695
= 20558 697
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
all 20563
imp 20564 89
+ 17 695
= 20566 697
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
spec 693 0 2416
spec 20573 5 20574
subst 20565 5 1 2416 20575
intro 20576
mp 706 20557 20577
intro 20578
gen 20579
gen 20580
mp 711 20524 20581
intro 20582
+ 5 19841
+ 5 70
= 20584 20585
imp 20586 89
all 20587
imp 20588 89
spec 690 0 2416
+ 1 19837
= 20591 20591
spec 20587 0 2416
refl 20591
law 20594
mp 20592 20593 20595
intro 20596
mp 20589 20590 20597
intro 20598
gen 20599
gen 20600
mp 694 20583 20601
intro 20602
+ 5 132
= 548 20604
imp 20605 89
all 20606
imp 20607 89
imp 20608 126
imp 324 20609
+ 5 297
= 174 20611
imp 20612 89
all 20613
imp 20614 89
imp 20615 113
imp 19364 20616
all 20617
spec 673 17 2416
spec 20618 5 20619
spec 20610 1 20620
mp 341 20621 2416
= 118 665
imp 20623 89
all 20624
imp 20625 89
imp 1455 9726
imp 11271 20627
spec 9739 17 9740
spec 20628 42 20629
mp 678 20630 2416
spec 20624 1 2416
spec 11637 1 11638
mp 12901 20632 20633
intro 20634
mp 20626 20631 20635
mp 669 20622 20636
mp 113 12711 20637
= 7 619
imp 20639 89
all 20640
imp 20641 89
= 174 20604
imp 20643 89
all 20644
imp 20645 89
imp 20646 113
imp 317 20647
spec 20618 1 20619
spec 20648 5 20649
+ 132 300
= 19495 20651
imp 20652 89
all 20653
imp 20654 89
imp 20655 89
all 20656
imp 20657 89
imp 324 20658
= 20296 19348
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
all 20664
imp 20665 89
imp 19364 20666
all 20667
spec 353 17 2416
spec 20668 5 20669
spec 20659 1 20670
mp 341 20671 2416
mp 350 20650 20672
= 118 619
imp 20674 89
all 20675
imp 20676 89
spec 16091 13518 16092
mp 392 20678 2416
= 18 13518
spec 20675 5 2416
spec 11637 5 11638
mp 20680 20681 20682
intro 20683
mp 20677 20679 20684
mp 20642 20673 20685
mp 209 20638 20686
intro 20687
intro 20688
intro 20689
gen 20690
gen 20691
gen 20692
mp 684 20603 20693
intro 20694
+ 665 1
= 20696 17
imp 20697 89
all 20698
imp 20699 89
= 548 617
imp 20701 89
all 20702
imp 20703 89
+ 617 1
= 20705 5
imp 20706 89
all 20707
imp 20708 89
imp 20709 9726
imp 20704 20710
spec 9739 42 9740
spec 20711 5 20712
mp 669 20713 2416
imp 191 20709
imp 317 20715
+ 11633 1
= 20717 5
imp 20718 89
all 20719
imp 20720 89
imp 191 20721
imp 19364 20722
all 20723
spec 663 17 2416
spec 20724 1 20725
spec 20716 5 20726
mp 350 20727 20672
spec 5478 1 5479
mp 205 20729 2416
mp 441 20728 20730
mp 20700 20714 20731
mp 11880 11881 20732
intro 20733
dne 20734
intro 20735
intro 20736
gen 20737
gen 20738
gen 20739
mp 674 20695 20740
intro 20741
= 118 370
imp 20743 89
all 20744
imp 20745 89
imp 9726 126
imp 20746 20747
spec 13039 6 13040
spec 20748 1 20749
spec 107 5 2416
mp 12484 20750 20751
mp 191 20752 2416
= 18628 17
imp 20754 89
all 20755
imp 20756 89
= 164 17
imp 20758 89
all 20759
imp 20760 89
= 18628 140
imp 20762 89
all 20763
imp 20764 89
+ 132 297
+ 20766 1
= 20767 138
imp 20768 89
all 20769
imp 20770 89
= 139 5
imp 20772 89
all 20773
imp 20774 89
= 20767 5
imp 20776 89
all 20777
imp 20778 89
imp 20775 20779
imp 20771 20780
+ 297 748
+ 20782 1
= 20783 17
imp 20784 89
all 20785
imp 20786 89
= 20783 5
imp 20788 89
all 20789
imp 20790 89
imp 113 20791
imp 20787 20792
all 20793
spec 130 619 2416
spec 20794 25 20795
spec 20781 5 20796
= 20767 11440
imp 20798 89
all 20799
imp 20800 89
imp 11361 20801
imp 13089 20802
= 11357 297
imp 20804 89
all 20805
imp 20806 89
= 11309 1329
imp 20808 89
all 20809
imp 20810 89
imp 113 20811
imp 20807 20812
all 20813
= 1765 117
imp 20815 89
all 20816
imp 20817 89
+ 2130 1
= 20819 140
imp 20820 89
all 20821
imp 20822 89
imp 113 20823
imp 20818 20824
all 20825
all 20826
spec 149 17 2416
spec 20827 17 20828
spec 20814 117 20829
spec 20803 1 20830
mp 15218 20831 15281
= 300 5
imp 20833 89
all 20834
imp 20835 89
imp 197 11361
imp 20836 20837
spec 615 117 2416
spec 20838 1 20839
+ 138 300
= 299 20841
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
imp 20848 19757
imp 19757 20848
imp 20850 89
imp 20849 20851
+ 11308 751
= 750 20853
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
imp 20860 20836
imp 20836 20860
imp 20862 89
imp 20861 20863
imp 20864 89
+ 638 2503
= 20304 20866
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
= 751 5
imp 20874 89
all 20875
imp 20876 89
imp 20873 20877
imp 20877 20873
imp 20879 89
imp 20878 20880
imp 20881 89
all 20882
spec 653 117 2416
spec 20883 17 20884
spec 20865 1 20885
mp 20849 2416 2416
intro 20887
intro 20888
mp 20852 20886 20889
intro 20890
dne 20891
= 1 140
refl 25
law 20894
subst 20893 25 5 2416 20895
subst 20161 5 25 20896 2416
mp 20848 20892 20897
mp 19757 20840 20898
mp 197 20899 2416
mp 1455 20832 20900
mp 20765 20797 20901
= 140 1
imp 20903 20775
spec 115 25 2416
spec 20904 5 20905
mp 110 20906 2416
mp 20761 20902 20907
intro 20908
imp 10023 89
imp 9736 20910
spec 194 17 2416
spec 20911 5 20912
mp 922 20913 2416
= 14554 1
= 14554 118
subst 463 1 0 2416 2512
refl 16125
law 20918
subst 20916 0 1 20917 20919
subst 20915 25 5 2416 20920
= 1 14554
subst 20922 16125 17 16528 20919
subst 10023 16125 5 20921 20923
mp 37 20914 20924
intro 20925
mp 197 20909 20926
mp 20757 2416 20927
intro 20928
gen 20929
mp 112 20753 20930
intro 20931
dne 20932
intro 20933
intro 20934
gen 20935
gen 20936
gen 20937
mp 664 20742 20938
intro 20939
imp 19764 19757
spec 295 17 2416
spec 20941 1 20942
+ 638 331
+ 14554 333
= 20944 20945
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
+ 619 298
+ 16125 300
= 20953 20954
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
all 20959
imp 20960 89
= 309 19587
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
all 20966
imp 20967 89
imp 20961 20968
+ 617 749
+ 619 751
= 20970 20971
imp 20972 89
all 20973
imp 20974 89
imp 20975 89
all 20976
imp 20977 89
imp 20978 19355
all 20979
+ 617 18581
+ 619 2503
= 20981 20982
imp 20983 89
all 20984
imp 20985 89
imp 20986 89
all 20987
imp 20988 89
= 20123 20312
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
all 20994
imp 20995 89
imp 20989 20996
all 20997
all 20998
spec 631 17 2416
spec 20999 1 21000
spec 20980 0 21001
spec 20969 5 21002
+ 18369 298
= 21004 310
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
all 21009
imp 21010 89
= 1 16125
refl 5193
law 21013
subst 21012 5193 5 16129 21014
refl 8
law 21016
spec 20659 8 20670
mp 646 21018 2416
subst 20658 8 8 21017 21019
subst 21011 5 5193 21015 21020
mp 20952 21003 21021
mp 19483 20943 21022
intro 21023
mp 647 2416 21024
= 20944 343
imp 21026 89
all 21027
imp 21028 89
imp 21029 89
all 21030
imp 21031 89
+ 18369 300
= 19495 21033
imp 21034 89
all 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
imp 21011 21040
spec 20668 8 20669
spec 21041 5 21042
+ 13746 300
= 19495 21044
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 20968 20961
imp 19355 20978
all 21053
imp 20996 20989
all 21055
all 21056
spec 636 17 2416
spec 21057 1 21058
spec 21054 0 21059
spec 21052 5 21060
spec 19765 1 19766
mp 270 21062 2416
mp 19483 21061 21063
subst 21051 8 8 21017 21064
subst 21011 5193 5 16129 21065
mp 21032 21043 21066
intro 21067
mp 648 21025 21068
intro 21069
gen 21070
gen 21071
gen 21072
mp 654 20940 21073
intro 21074
+ 18713 749
+ 18613 751
= 21076 21077
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
+ 132 748
+ 21085 18581
+ 20766 2503
= 21086 21087
imp 21088 89
all 21089
imp 21090 89
imp 21091 89
all 21092
imp 21093 89
= 18736 21077
imp 21095 89
all 21096
imp 21097 89
spec 21092 5 2416
spec 21096 1 2416
= 18736 1
= 1 18635
= 18635 1
subst 21103 18612 18608 18634 18639
subst 21102 620 18608 21104 18638
subst 18810 18608 620 21105 18815
subst 18821 299 301 2416 18823
subst 18807 18789 620 21106 21107
= 1 18806
subst 21109 18788 18680 18825 18823
subst 21101 18712 18680 18735 18740
subst 21101 18680 18788 21110 21111
subst 21101 18788 620 21108 21112
mp 621 21100 21113
intro 21114
mp 21098 21099 21115
intro 21116
mp 21094 2416 21117
intro 21118
gen 21119
mp 304 2416 21120
intro 21121
dne 21122
mp 21084 2416 21123
intro 21124
gen 21125
mp 307 2416 21126
intro 21127
dne 21128
intro 21129
gen 21130
gen 21131
gen 21132
gen 21133
mp 637 21075 21134
intro 21135
subst 21103 18608 18789 18816 21104
subst 21101 620 18789 21137 2416
= 1 18736
subst 21139 618 18680 21111 18739
subst 18807 18680 618 21140 18825
subst 18807 618 18789 21138 21141
mp 18790 18805 21142
mp 302 18787 21143
intro 21144
mp 18785 18786 21145
intro 21146
mp 18781 2416 21147
intro 21148
gen 21149
mp 623 2416 21150
intro 21151
dne 21152
mp 759 2416 21153
intro 21154
gen 21155
mp 626 2416 21156
intro 21157
dne 21158
intro 21159
gen 21160
gen 21161
gen 21162
gen 21163
mp 632 21136 21164
intro 21165
+ 153 1
= 21167 17
imp 21168 89
all 21169
imp 21170 89
= 118 153
imp 21172 89
all 21173
imp 21174 89
= 133 151
imp 21176 89
all 21177
imp 21178 89
= 152 5
imp 21180 89
all 21181
imp 21182 89
imp 21183 1455
imp 21179 21184
spec 11629 70 11630
spec 21185 5 21186
= 133 331
imp 21188 89
all 21189
imp 21190 89
imp 362 21191
spec 611 17 2416
spec 21192 1 21193
spec 20036 1 20037
mp 102 21195 15178
subst 196 0 1 2416 5205
mp 196 2416 21197
intro 21198
mp 5862 21196 21199
mp 362 21194 21200
mp 21175 21187 21201
= 153 1
imp 21203 21183
spec 115 70 2416
spec 21204 5 21205
mp 290 21206 2416
mp 21171 21202 21207
intro 21208
mul0 17
law 21210
= 153 258
refl 70
law 21213
subst 21212 1 0 2416 21214
subst 21203 19841 0 21211 21215
= 1 153
subst 21217 70 5 2416 21214
subst 569 70 0 21216 21218
mp 431 2416 21219
intro 21220
mp 197 21209 21221
mp 122 2416 21222
intro 21223
gen 21224
mp 292 2416 21225
intro 21226
dne 21227
intro 21228
intro 21229
gen 21230
gen 21231
mp 616 21166 21232
intro 21233
+ 13563 1
= 21235 69
imp 21236 89
all 21237
imp 21238 89
= 25 13563
imp 21240 89
all 21241
imp 21242 89
= 118 14395
imp 21244 89
all 21245
imp 21246 89
+ 14395 1
= 21248 5
imp 21249 89
all 21250
imp 21251 89
imp 21252 126
imp 21247 21253
spec 13039 13560 13040
spec 21254 59 21255
= 5 13560
imp 569 126
spec 115 5 2416
spec 21258 13560 21259
= 1 13563
refl 13560
law 21262
subst 21261 13560 5 13586 21263
mp 21257 21260 21264
mp 21243 21256 21265
= 21248 153
imp 21267 89
all 21268
imp 21269 89
imp 362 21270
imp 15218 21271
= 152 331
imp 21273 89
all 21274
imp 21275 89
imp 113 21276
imp 13089 21277
all 21278
= 11357 117
imp 21280 89
all 21281
imp 21282 89
+ 5777 1
= 21284 153
imp 21285 89
all 21286
imp 21287 89
imp 113 21288
imp 21283 21289
all 21290
all 21291
spec 162 5 2416
spec 21292 5 21293
spec 21279 51 21294
spec 21272 1 21295
mp 11835 21296 11837
mp 362 21297 2416
mp 21239 21266 21298
intro 21299
gen 21300
gen 21301
mp 612 21234 21302
intro 21303
= 21167 132
imp 21305 89
imp 494 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
imp 413 21311
imp 21312 89
imp 19525 21313
imp 21314 89
imp 21315 89
all 21316
= 393 297
imp 21318 89
imp 392 21319
imp 21320 89
imp 21321 89
all 21322
imp 21323 89
imp 437 21324
imp 21325 89
imp 513 21326
imp 21327 89
imp 21328 89
all 21329
imp 21330 89
spec 521 17 2416
spec 21331 5 21332
= 332 19508
imp 21334 89
all 21335
imp 21336 89
imp 21337 89
all 21338
imp 21339 89
spec 21338 1 2416
+ 117 19841
= 20585 21342
spec 596 0 2416
= 281 1
+ 153 17
= 21346 1
+ 132 5677
= 1 21348
= 21348 1
= 21348 133
refl 21342
law 21352
subst 21351 19841 0 21211 21353
subst 21350 14554 117 14558 21354
subst 21349 21342 117 21355 21353
= 152 297
imp 21357 89
imp 562 21358
imp 21359 89
imp 21360 89
all 21361
imp 21362 89
imp 1226 21363
imp 21364 89
imp 19812 21365
imp 21366 89
imp 2093 4877
= 19545 297
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 494 21373
imp 21374 89
imp 1226 21375
imp 21376 89
imp 21368 21377
imp 21378 89
imp 21379 21305
imp 21367 21380
imp 712 431
= 21284 748
imp 21383 89
imp 13308 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 718 21389
imp 21390 89
imp 21382 21391
imp 21392 89
imp 712 2506
= 736 748
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
imp 562 21399
imp 21400 89
imp 718 21401
imp 21402 89
imp 21394 21403
imp 21404 89
imp 21405 564
imp 21393 21406
all 21407
= 496 1364
imp 21409 89
imp 494 21410
imp 21411 89
imp 21412 89
all 21413
imp 21414 89
imp 413 21415
imp 21416 89
imp 490 21417
imp 21418 89
imp 407 5224
= 414 1364
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
imp 392 21425
imp 21426 89
imp 413 21427
imp 21428 89
imp 21420 21429
imp 21430 89
= 393 748
imp 21431 21432
imp 21419 21433
all 21434
all 21435
spec 592 117 2416
spec 21436 17 21437
spec 21408 1 21438
spec 21381 5 21439
mp 21315 21440 2416
mp 784 21441 2416
subst 21347 117 21342 21356 21442
+ 7805 5
= 1 21346
= 21346 42
refl 442
law 21447
subst 21446 70 7805 15643 21448
subst 21445 442 21444 21449 21448
+ 5 7805
spec 12901 7805 12902
= 281 25
refl 20585
law 21454
subst 21453 70 7805 15643 21455
subst 21345 21451 21444 21452 21456
subst 21345 21444 442 21450 21457
subst 21345 442 21342 21443 21458
mp 21343 21344 21459
intro 21460
mp 598 21341 21461
intro 21462
mp 21340 2416 21463
intro 21464
gen 21465
mp 21317 21333 21466
intro 21467
dne 21468
intro 21469
gen 21470
gen 21471
gen 21472
mp 605 21304 21473
intro 21474
imp 2093 407
+ 553 1
= 21477 297
imp 21478 89
imp 562 21479
imp 21480 89
imp 21481 89
all 21482
imp 21483 89
imp 1226 21484
imp 21485 89
imp 21476 21486
imp 21487 89
imp 21379 500
imp 21488 21489
imp 1226 21490
imp 21405 567
imp 21393 21492
imp 718 21493
all 21494
imp 21432 89
imp 392 21496
imp 21497 89
imp 21431 21498
imp 21419 21499
imp 413 21500
all 21501
all 21502
spec 586 117 2416
spec 21503 17 21504
spec 21495 5 21505
spec 21491 1 21506
mp 413 21507 20088
mp 507 21508 2416
mp 425 21509 2416
mp 394 2416 2416
intro 21511
intro 21512
mp 396 21510 21513
intro 21514
dne 21515
mp 394 2416 21516
intro 21517
= 1299 1
spec 3 1 2416
= 1299 13
= 495 1
= 495 7805
refl 69
law 21524
subst 21523 17 0 2416 21525
subst 21522 695 0 20537 21526
refl 393
law 21528
subst 21521 69 0 21527 21529
subst 21519 2 1 21520 21530
subst 21519 1 117 20099 21531
mp 394 2416 21532
intro 21533
mp 19867 21518 21534
intro 21535
dne 21536
intro 21537
intro 21538
gen 21539
gen 21540
gen 21541
gen 21542
mp 593 21475 21543
intro 21544
mp 504 2416 2416
intro 21546
intro 21547
mp 506 2416 21548
intro 21549
dne 21550
mp 413 21551 2416
= 1299 132
imp 21553 89
imp 11822 21554
imp 21555 89
+ 2153 1
= 21557 748
imp 21558 89
imp 13308 21559
imp 21560 89
imp 5124 89
imp 10023 21562
+ 553 5
= 21564 297
imp 21565 89
imp 722 21566
imp 21567 89
+ 2153 17
= 21569 748
imp 21570 89
imp 20135 21571
imp 21572 89
imp 19899 19941
imp 21573 21574
= 527 1364
imp 21576 89
all 21577
imp 21578 89
+ 5747 117
= 21580 1364
imp 21581 89
imp 21579 21582
imp 21583 89
imp 8908 20910
imp 21585 89
imp 19918 21586
imp 21584 21587
all 21588
+ 5776 17
= 21590 1027
imp 21591 89
imp 9718 21592
imp 21593 89
= 748 5
imp 21595 570
imp 21596 89
imp 19938 21597
imp 21594 21598
all 21599
all 21600
spec 19961 117 19977
spec 21601 5 21602
spec 21589 1 21603
spec 21575 17 21604
mp 21568 21605 2416
mp 19878 21606 2416
mp 5124 2416 2416
intro 21608
intro 21609
mp 21563 21607 21610
intro 21611
dne 21612
subst 21561 5 17 21613 2416
intro 21614
mp 19878 21615 19993
mp 558 2416 21616
intro 21617
gen 21618
mp 19872 2416 21619
intro 21620
dne 21621
intro 21622
mp 19873 21623 20007
intro 21624
mp 11822 21625 20015
intro 21626
mp 1226 20028 2416
mp 19876 21627 21628
intro 21629
mp 497 2416 2416
intro 21631
intro 21632
mp 499 2416 21633
intro 21634
dne 21635
mp 497 21630 21636
intro 21637
mp 494 2416 2416
intro 21639
intro 21640
mp 499 2416 21641
intro 21642
dne 21643
mp 494 21638 21644
intro 21645
mp 500 21646 2416
mp 21556 2416 21647
intro 21648
gen 21649
mp 502 21552 21650
intro 21651
dne 21652
intro 21653
intro 21654
intro 21655
gen 21656
gen 21657
gen 21658
gen 21659
mp 587 21545 21660
intro 21661
= 297 198
imp 21663 89
all 21664
spec 363 132 2416
spec 19436 132 19437
mp 9470 21667 19447
intro 19991
intro 21669
mp 557 2416 21670
intro 21671
dne 21672
mp 552 21668 21673
mp 718 21666 21674
= 132 17
imp 568 89
imp 21676 21677
imp 21678 89
= 527 6
imp 21680 89
all 21681
imp 21682 89
* 198 132
+ 21684 117
= 21685 748
imp 21686 89
imp 21683 21687
imp 21688 89
* 198 17
+ 21690 5
= 21691 748
imp 21692 89
imp 178 21693
imp 21694 89
imp 11520 8861
imp 11372 21696
spec 219 132 2416
spec 21697 17 21698
= 548 173
imp 21700 89
all 21701
imp 21702 89
+ 15156 17
= 21704 1364
+ 58 132
= 21706 1364
imp 21707 1230
imp 21705 21708
imp 21703 21709
= 527 370
imp 21711 89
all 21712
imp 21713 89
+ 966 117
= 21715 1027
+ 1715 297
= 21717 1027
imp 21718 209
imp 21716 21719
imp 21714 21720
all 21721
= 989 526
imp 21723 89
all 21724
imp 21725 89
+ 8874 132
= 21727 990
= 1407 990
imp 21729 209
imp 21728 21730
imp 21726 21731
all 21732
all 21733
= 534 946
= 537 946
imp 21736 209
imp 21735 21737
imp 532 21738
all 21739
all 21740
all 21741
all 21742
spec 546 748 2416
spec 21743 1 21744
spec 12776 5 21745
spec 21734 117 21746
spec 21722 17 21747
spec 21710 132 21748
mp 178 21749 2416
mp 21692 21750 2416
mp 21686 21751 2416
mp 21283 21699 21752
= 989 173
imp 21754 89
all 21755
imp 21756 89
+ 12920 132
= 21758 1364
+ 58 17
= 21760 1364
imp 21761 11520
imp 21759 21762
imp 21757 21763
= 5891 370
imp 21765 89
all 21766
imp 21767 89
+ 966 297
= 21769 1027
+ 1715 117
= 21771 1027
imp 21772 209
imp 21770 21773
imp 21768 21774
all 21775
= 1759 526
imp 21777 89
all 21778
imp 21779 89
+ 8874 748
= 21781 990
imp 21782 21730
imp 21780 21783
all 21784
all 21785
spec 12776 117 21745
spec 21786 5 21787
spec 21776 132 21788
spec 21764 17 21789
mp 21683 21790 2416
mp 21686 21791 2416
mp 21692 21792 2416
mp 13030 21753 21793
mp 21676 2416 21794
+ 21684 5
= 21685 21796
= 8902 42
imp 21798 21676
spec 8910 5 8911
spec 21799 21684 21800
= 21758 1
= 21704 21760
subst 2506 132 17 21794 2509
refl 21691
law 21805
subst 21803 17 132 21804 21806
= 1 21704
subst 21808 21691 748 2416 21806
subst 8760 21691 21796 21807 21809
subst 21802 748 21796 21810 2416
mp 21797 21801 21811
mp 568 21795 21812
intro 21813
intro 21814
mp 21692 2416 2416
intro 21816
intro 21817
mp 21694 2416 21818
intro 21819
dne 21820
mp 21692 21815 21821
intro 21822
mp 178 2416 2416
intro 21824
intro 21825
mp 21694 2416 21826
intro 21827
dne 21828
mp 178 21823 21829
intro 21830
+ 4875 17
= 21832 1364
imp 21833 89
imp 9726 21834
imp 21835 89
subst 21836 297 198 2416 2416
mp 21695 21831 21837
intro 21838
mp 21686 2416 2416
intro 21840
intro 21841
mp 21688 2416 21842
intro 21843
dne 21844
mp 21686 21839 21845
intro 21846
mp 21683 2416 2416
intro 21848
intro 21849
mp 21688 2416 21850
intro 21851
dne 21852
mp 21683 21847 21853
intro 21854
= 989 5
imp 21856 89
all 21857
imp 21858 89
+ 5222 132
= 21860 1364
imp 21861 89
imp 21859 21862
imp 21863 89
subst 21864 297 198 2416 2416
mp 21689 21855 21865
mp 21679 2416 21866
intro 21867
gen 21868
mp 21665 21675 21869
intro 21870
dne 21871
intro 21872
intro 21873
gen 21874
gen 21875
gen 21876
gen 21877
gen 21878
gen 21879
mp 580 21662 21880
intro 21881
s 12703
+ 21883 1
= 21884 12703
imp 21885 89
all 21886
imp 21887 89
spec 186 534 2416
+ 12720 1
= 21890 12703
imp 21891 89
all 21892
imp 21893 89
= 21884 12720
imp 21895 89
all 21896
imp 21897 89
+ 9898 297
s 21899
+ 21900 1
* 1063 17
+ 21902 132
= 21901 21903
imp 21904 89
all 21905
imp 21906 89
+ 21903 1
= 21908 5
imp 21909 89
all 21910
imp 21911 89
= 21901 5
imp 21913 89
all 21914
imp 21915 89
imp 21912 21916
imp 21907 21917
* 1758 132
+ 21919 748
s 21920
+ 21921 1
= 21922 17
imp 21923 89
all 21924
imp 21925 89
= 21922 5
imp 21927 89
all 21928
imp 21929 89
imp 113 21930
imp 21926 21931
all 21932
s 534
spec 130 21934 2416
spec 21933 537 21935
spec 21918 534 21936
+ 9325 528
+ 21938 1
= 21939 12720
imp 21940 89
all 21941
imp 21942 89
= 21884 21938
imp 21944 89
all 21945
imp 21946 89
+ 9898 1063
= 21901 21948
imp 21949 89
all 21950
imp 21951 89
+ 21948 1
= 21953 5
imp 21954 89
all 21955
imp 21956 89
imp 21957 21916
imp 21952 21958
+ 533 526
spec 21933 21960 21935
spec 21959 537 21961
+ 9325 526
+ 21963 1
= 21964 21938
imp 21965 89
all 21966
imp 21967 89
= 21884 21963
imp 21969 89
all 21970
imp 21971 89
+ 9898 528
= 21901 21973
imp 21974 89
all 21975
imp 21976 89
+ 21973 1
= 21978 5
imp 21979 89
all 21980
imp 21981 89
imp 21982 21916
imp 21977 21983
+ 533 370
spec 21933 21985 21935
spec 21984 21960 21986
= 21934 21985
= 21883 1
imp 21989 21916
spec 115 21934 2416
spec 21990 21985 21991
= 1 21963
addS 533 117
law 21994
refl 21985
law 21996
subst 21993 21985 21934 21995 21997
mp 21988 21992 21998
mp 21972 21987 21999
+ 9325 1
= 22001 9325
imp 22002 89
all 22003
imp 22004 89
+ 9898 1
= 22006 9898
imp 22007 89
all 22008
imp 22009 89
+ 9898 5
= 21978 22011
imp 22012 89
all 22013
imp 22014 89
imp 21859 22015
imp 22010 22016
+ 21919 1
= 22018 21919
imp 22019 89
all 22020
imp 22021 89
+ 21919 17
+ 22023 1
+ 21919 5
= 22024 22025
imp 22026 89
all 22027
imp 22028 89
imp 113 22029
imp 22022 22030
all 22031
+ 10934 1
= 22033 117
imp 22034 89
all 22035
imp 22036 89
+ 10934 17
+ 22038 1
= 22039 140
imp 22040 89
all 22041
imp 22042 89
imp 113 22043
imp 22037 22044
all 22045
all 22046
spec 149 533 2416
spec 22047 533 22048
spec 22032 370 22049
spec 22017 526 22050
spec 97 533 2416
mp 22005 22051 22052
mp 532 22053 2416
mp 21968 22000 22054
mp 21947 21962 22055
+ 1688 1
= 22057 12720
imp 22058 89
all 22059
imp 22060 89
= 21939 1688
imp 22062 89
all 22063
imp 22064 89
= 21953 21902
imp 22066 89
all 22067
imp 22068 89
+ 21902 1
= 22070 5
imp 22071 89
all 22072
imp 22073 89
imp 22074 21957
imp 22069 22075
+ 21919 1758
+ 22077 1
= 22078 17
imp 22079 89
all 22080
imp 22081 89
= 22078 5
imp 22083 89
all 22084
imp 22085 89
imp 113 22086
imp 22082 22087
all 22088
spec 130 21960 2416
spec 22089 536 22090
spec 22076 537 22091
* 528 173
+ 22093 1
= 22094 1688
imp 22095 89
all 22096
imp 22097 89
= 21939 22093
imp 22099 89
all 22100
imp 22101 89
* 1063 370
= 21953 22103
imp 22104 89
all 22105
imp 22106 89
+ 22103 1
= 22108 5
imp 22109 89
all 22110
imp 22111 89
imp 22112 21957
imp 22107 22113
* 526 6
spec 22089 22115 22090
spec 22114 536 22116
= 21960 22115
= 21938 1
imp 22119 21957
spec 115 21960 2416
spec 22120 22115 22121
= 1 22093
mulS 526 5
law 22124
refl 22115
law 22126
subst 22123 22115 21960 22125 22127
mp 22118 22122 22128
mp 22102 22117 22129
= 22108 1064
imp 22131 89
all 22132
imp 22133 89
imp 9726 22134
imp 9897 22135
= 1759 1758
imp 22137 89
all 22138
imp 22139 89
* 1758 17
+ 22141 1
= 22142 9185
imp 22143 89
all 22144
imp 22145 89
imp 113 22146
imp 22140 22147
all 22148
= 2004 117
imp 22150 89
all 22151
imp 22152 89
* 1028 17
+ 22154 1
= 22155 153
imp 22156 89
all 22157
imp 22158 89
imp 113 22159
imp 22153 22160
all 22161
all 22162
spec 162 526 2416
spec 22163 526 22164
spec 22149 6 22165
spec 22136 1 22166
mp 9893 22167 9932
mp 191 22168 2416
mp 22098 22130 22169
mp 22065 22092 22170
= 537 537
spec 22059 17 2416
mp 22172 22173 12834
intro 22174
mp 22061 22171 22175
mp 21943 22056 22176
mp 21898 21937 22177
= 537 534
= 12720 1
imp 22180 21912
spec 115 537 2416
spec 22181 534 22182
= 1 12703
refl 534
law 22185
subst 22184 534 297 2416 22186
subst 22180 297 534 22187 2416
mp 22179 22183 22188
mp 21894 22178 22189
mp 21888 21889 22190
intro 22191
mp 191 22192 18248
intro 22193
dne 22194
intro 22195
intro 22196
intro 22197
gen 22198
gen 22199
gen 22200
gen 22201
gen 22202
gen 22203
mp 547 21882 22204
intro 22205
imp 463 89
spec 214 5 15404
mp 209 22208 5152
spec 21258 1 21259
subst 463 1 5 2416 2512
mp 109 22210 22211
mp 113 2416 22212
intro 22213
mp 22207 22209 22214
intro 22215
gen 22216
gen 22217
mp 525 22206 22218
intro 22219
= 393 132
imp 22221 89
imp 392 22222
imp 22223 89
imp 22224 89
all 22225
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
imp 362 22230
spec 405 5 2416
spec 22231 1 22232
mp 362 22233 21200
imp 21317 89
imp 567 89
all 22236
imp 22237 89
imp 1226 22238
imp 22239 89
imp 19544 22240
imp 22241 89
imp 22242 89
all 22243
imp 22244 89
spec 22243 5 2416
imp 500 21488
imp 567 21393
all 22248
imp 21498 21419
all 22250
all 22251
spec 511 117 2416
spec 22252 17 22253
spec 22249 5 22254
spec 22247 1 22255
mp 397 22256 2416
mp 507 22246 22257
intro 22258
mp 22245 2416 22259
intro 22260
gen 22261
mp 399 2416 22262
intro 22263
dne 22264
mp 22235 2416 22265
intro 22266
gen 22267
mp 402 22234 22268
intro 22269
dne 22270
mp 520 2416 22271
intro 22272
imp 196 5187
+ 19837 1
= 22275 17
imp 22276 89
imp 441 22277
imp 22278 89
imp 22279 89
all 22280
imp 22281 89
imp 362 22282
imp 22283 89
imp 22274 22284
imp 22285 89
spec 518 0 2416
mp 22274 2416 5206
spec 5863 1 5864
mp 362 22289 2416
mp 5861 22290 20917
intro 22291
dne 22292
intro 22293
mp 22283 22288 22294
intro 22295
mp 22286 22287 22296
intro 22297
mp 520 2416 22298
intro 22299
mp 197 22273 22300
intro 22301
dne 22302
gen 22303
gen 22304
mp 522 22220 22305
intro 22306
spec 5863 17 5864
imp 191 362
imp 17879 22309
spec 17816 198 17817
spec 22310 17 22311
spec 19443 1 19444
mp 102 22313 15178
mp 368 22312 22314
mp 392 2416 2416
intro 22316
intro 22317
mp 396 2416 22318
intro 22319
dne 22320
mp 392 22315 22321
mp 413 22308 22322
subst 408 17 0 2416 9334
mp 20081 22323 22324
intro 22325
dne 22326
intro 22327
mp 490 2416 22328
spec 501 1 2416
mp 397 22330 2416
intro 22331
intro 22332
mp 504 22329 22333
intro 22334
intro 22335
gen 22336
gen 22337
gen 22338
gen 22339
mp 512 22307 22340
intro 22341
= 8 51
imp 22343 89
all 22344
imp 22345 89
spec 218 51 5195
spec 459 51 15406
mp 481 2416 2416
intro 22349
intro 22350
mp 483 2416 22351
intro 22352
dne 22353
spec 368 51 2416
mp 468 22354 22355
mp 472 2416 2416
intro 22357
intro 22358
mp 479 22356 22359
intro 22360
dne 22361
mp 472 22348 22362
mp 22346 22347 22363
mp 362 22364 21200
intro 22365
intro 22366
gen 22367
gen 22368
mp 489 22342 22369
intro 22370
+ 16121 1
= 22372 16119
imp 22373 89
all 22374
imp 22375 89
= 14275 18
imp 22377 89
all 22378
imp 22379 89
imp 22380 13036
all 22381
spec 171 5 2416
spec 22382 1 22383
spec 169 51 22384
= 174 16119
imp 22386 89
all 22387
imp 22388 89
= 22372 173
imp 22390 89
all 22391
imp 22392 89
+ 14550 1
= 22394 370
imp 22395 89
all 22396
imp 22397 89
= 22394 5
imp 22399 89
all 22400
imp 22401 89
imp 9726 22402
imp 22398 22403
+ 13740 1
= 22405 17
imp 22406 89
all 22407
imp 22408 89
= 22405 5
imp 22410 89
all 22411
imp 22412 89
imp 113 22413
imp 22409 22414
all 22415
spec 130 16119 2416
spec 22416 6 22417
spec 22404 16150 22418
= 16119 6
imp 16123 22402
spec 115 16119 2416
spec 22421 6 22422
refl 6
law 22424
subst 17886 6 13727 16139 22425
subst 16123 13727 6 22426 16120
mp 22420 22423 22427
mp 22393 22419 22428
= 7 16119
imp 22430 89
all 22431
imp 22432 89
imp 191 9726
imp 21703 22434
spec 9739 198 9740
spec 22435 16150 22436
mp 178 22437 2416
= 198 16150
imp 16149 191
spec 115 198 2416
spec 22440 16150 22441
subst 16153 16150 358 16152 16164
subst 16149 358 16150 22443 16166
mp 22439 22442 22444
mp 22433 22438 22445
mp 22389 22429 22446
mp 22376 22385 22447
intro 22448
gen 22449
gen 22450
mp 461 22371 22451
intro 22452
imp 425 89
all 22454
imp 22455 89
imp 21379 89
all 22457
imp 22458 89
spec 22457 1 2416
imp 500 21379
imp 567 21405
all 22462
imp 21498 21431
all 22464
all 22465
spec 429 117 2416
spec 22466 17 22467
spec 22463 5 22468
spec 22461 1 22469
mp 397 22470 2416
mp 425 22460 22471
intro 22472
mp 22459 2416 22473
intro 22474
gen 22475
mp 399 2416 22476
intro 22477
dne 22478
mp 22456 2416 22479
intro 22480
gen 22481
mp 402 22234 22482
intro 22483
dne 22484
mp 456 2416 22485
intro 22486
= 5 5
imp 196 22488
+ 59 17
= 22490 17
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 191 22495
imp 22496 89
imp 362 22497
imp 22498 89
imp 22489 22499
imp 22500 89
spec 454 5 2416
intro 9465
mp 22489 2416 22503
mp 22498 22504 22294
intro 22505
mp 22501 22502 22506
intro 22507
mp 456 2416 22508
intro 22509
mp 197 22487 22510
intro 22511
dne 22512
gen 22513
gen 22514
mp 458 22453 22515
intro 22516
mp 409 2416 22328
mp 392 2416 22321
spec 416 5 2416
mp 396 2416 21513
intro 22521
dne 22522
mp 394 22520 22523
intro 22524
mp 418 22519 22525
intro 22526
intro 22527
mp 422 22518 22528
intro 22529
intro 22530
gen 22531
gen 22532
gen 22533
gen 22534
mp 430 22517 22535
intro 22536
imp 21311 89
all 22538
imp 22539 89
imp 21324 89
all 22541
imp 22542 89
= 7 173
imp 22544 89
all 22545
imp 22546 89
+ 1715 5
= 22548 132
imp 22549 89
all 22550
imp 22551 89
imp 22552 89
imp 22547 22553
imp 22554 89
imp 22555 89
all 22556
spec 387 1 2416
spec 386 17 22558
+ 8874 1
= 22560 297
imp 22561 89
imp 15196 22562
imp 22563 89
imp 22564 89
all 22565
imp 22566 89
imp 22567 89
all 22568
imp 22569 89
+ 533 1
= 22571 748
imp 22572 89
imp 15287 22573
imp 22574 89
imp 22575 89
all 22576
imp 22577 89
imp 22578 89
all 22579
imp 22580 89
spec 22579 1 2416
imp 1406 22550
imp 22583 89
spec 22565 5 2416
mp 22549 12878 2416
intro 22586
mp 22584 22585 22587
intro 22588
mp 22567 22582 22589
intro 22590
mp 22581 2416 22591
intro 22592
gen 22593
mp 22551 2416 22594
intro 22595
dne 22596
intro 22597
mp 22552 2416 2416
intro 22599
intro 22600
mp 22554 2416 22601
intro 22602
dne 22603
mp 22552 22598 22604
intro 22605
mp 22547 2416 2416
intro 22607
intro 22608
mp 22554 2416 22609
intro 22610
dne 22611
mp 22547 22606 22612
intro 22613
mp 22555 22614 2416
mp 22570 2416 22615
intro 22616
gen 22617
mp 22557 22559 22618
intro 22619
dne 22620
subst 22543 198 5 16907 22621
mp 22540 2416 22622
intro 22623
gen 22624
mp 201 16890 22625
intro 22626
dne 22627
intro 22628
gen 22629
gen 22630
mp 406 22537 22631
intro 22632
= 376 173
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
imp 374 22638
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
imp 386 22643
all 22644
= 22548 0
imp 22646 89
all 22647
imp 22648 89
imp 22649 89
imp 22547 22650
imp 22651 89
imp 22652 89
all 22653
imp 22654 89
ind 386
+ 58 0
= 22657 0
imp 22658 89
all 22659
imp 22660 89
imp 22661 89
imp 368 22662
imp 22663 89
spec 22653 0 2416
* 198 0
+ 22666 0
= 22667 0
spec 22659 0 2416
* 6 0
+ 22670 0
= 22671 1
mul0 198
law 22673
add0 22666
law 22675
subst 22672 22666 0 22674 22676
mp 22668 22669 22677
intro 22678
mp 22661 17808 22679
intro 22680
mp 22664 22665 22681
intro 22682
mp 22655 22656 22683
+ 536 5
= 22685 370
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
imp 15196 22690
imp 22691 89
imp 22692 89
all 22693
imp 22694 89
mp 380 2416 2416
intro 22696
intro 22697
mp 382 2416 22698
intro 22699
dne 22700
+ 9312 5
= 22702 526
imp 22703 89
all 22704
imp 22705 89
imp 22706 89
imp 15287 22707
imp 22708 89
imp 22709 89
all 22710
imp 22711 89
= 6 370
imp 22713 89
= 10470 526
imp 22715 89
all 22716
imp 22717 89
+ 536 173
= 22719 370
imp 22720 89
all 22721
imp 22722 89
imp 22723 89
imp 22718 22724
imp 22725 89
spec 22710 6 2416
imp 16118 89
= 10475 5
imp 22729 89
all 22730
imp 22731 89
imp 22728 22732
imp 9726 22733
spec 215 6 2416
spec 22734 370 22735
mp 11843 22736 2416
mp 22714 22737 2416
mp 22718 2416 22738
+ 375 6
= 22740 173
spec 22721 1 2416
+ 533 173
= 22743 1
s 376
s 12696
= 22746 198
refl 22745
law 22748
subst 22747 376 17 2416 22749
addS 375 5
law 22751
subst 22744 22745 173 22750 22752
mp 22741 22742 22753
intro 22754
mp 22723 22739 22755
intro 22756
mp 22726 22727 22757
intro 22758
mp 22712 2416 22759
intro 22760
+ 536 0
= 22762 370
imp 22763 89
all 22764
imp 22765 89
imp 22766 89
imp 9474 22767
imp 22768 89
spec 22710 0 2416
spec 368 117 2416
mp 9474 2416 22771
* 370 198
+ 22773 0
= 22774 173
spec 22764 198 2416
+ 22115 0
= 22777 1
+ 375 370
= 21960 1
+ 64 1
+ 64 173
= 22781 22782
= 1 526
subst 17886 6 370 2416 22425
refl 370
law 22786
subst 22784 370 6 22785 22787
+ 58 6
refl 22789
law 22790
subst 22783 6 370 22788 22791
subst 22780 22740 173 22753 22792
mulS 370 1
law 22794
add0 22773
law 22796
subst 22778 22773 22779 22795 22797
subst 22778 22779 173 22793 22798
mp 22775 22776 22799
intro 22800
mp 22766 22772 22801
intro 22802
mp 22769 22770 22803
intro 22804
mp 22712 2416 22805
intro 22806
mp 22714 22761 22807
intro 22808
dne 22809
mp 22712 2416 22810
intro 22811
gen 22812
mp 379 22701 22813
intro 22814
dne 22815
intro 22816
mp 382 2416 12862
intro 22818
dne 22819
mp 374 22817 22820
mp 22695 2416 22821
intro 22822
gen 22823
mp 385 2416 22824
intro 22825
dne 22826
intro 22827
gen 22828
mp 22645 22684 22829
gen 22830
mp 388 22633 22831
intro 22832
gen 22314
mp 369 22833 22834
intro 22835
spec 203 1 2416
mp 197 22837 22292
intro 22838
gen 22839
mp 364 22836 22840
intro 22841
= 332 19476
imp 22843 89
all 22844
imp 22845 89
imp 22846 89
all 22847
imp 22848 89
+ 17 5677
= 22850 282
imp 22851 89
all 22852
imp 22853 89
spec 22847 0 2416
= 20584 19271
spec 22852 1 2416
= 22850 1
+ 0 153
= 1 22859
= 22859 1
+ 0 7805
spec 3 7805 2416
= 22859 2
refl 19271
law 22865
subst 22864 70 7805 15643 22866
subst 22861 22862 7805 22863 22867
subst 22860 19271 7805 22868 22866
subst 21203 7805 19271 22869 15643
subst 569 70 19271 22870 21218
= 22850 25
refl 20584
law 22873
subst 22872 19841 0 21211 22874
subst 22858 5193 5 16129 22875
subst 22858 5 19271 22871 22876
mp 22856 22857 22877
intro 22878
mp 22854 22855 22879
intro 22880
mp 22849 2416 22881
intro 22882
gen 22883
mp 292 2416 22884
intro 22885
dne 22886
intro 22887
gen 22888
gen 22889
mp 357 22842 22890
intro 22891
= 309 20651
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
= 18605 20162
imp 22900 89
all 22901
imp 22902 89
imp 22903 89
all 22904
imp 22905 89
spec 22904 1 2416
= 334 332
spec 22894 5 2416
+ 132 5777
= 1 22910
refl 332
law 22912
subst 22911 332 334 2416 22913
mp 22908 22909 22914
intro 22915
mp 22896 22907 22916
intro 22917
mp 22906 2416 22918
intro 22919
gen 22920
mp 337 2416 22921
intro 22922
dne 22923
mp 22899 2416 22924
intro 22925
gen 22926
mp 340 2416 22927
intro 22928
dne 22929
intro 22930
gen 22931
gen 22932
gen 22933
mp 354 22892 22934
intro 22935
= 20264 19671
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
all 22941
+ 297 3379
= 20274 22943
imp 22944 89
all 22945
imp 22946 89
imp 22947 89
all 22948
imp 22949 89
+ 1027 20205
+ 748 3646
= 22951 22952
imp 22953 89
all 22954
imp 22955 89
imp 22956 89
all 22957
imp 22958 89
* 1027 138
+ 1364 22960
= 22961 22943
imp 22962 89
all 22963
imp 22964 89
spec 22957 140 2416
* 1364 140
+ 748 22967
* 1364 25
+ 132 22969
= 22968 22970
spec 22963 25 2416
= 22961 1
+ 18797 18581
+ 1364 7585
+ 22975 7620
= 22976 1
* 1364 17
+ 297 22978
+ 22979 18581
+ 748 19946
+ 22981 7620
= 22982 1
+ 20264 22978
+ 748 7620
+ 22985 19946
= 22986 1
+ 19671 22978
+ 19718 19946
= 22989 1
+ 13477 132
+ 16297 22991
* 1027 140
+ 297 22993
= 1 22994
= 22994 1
+ 16297 13477
+ 132 22997
* 117 1027
+ 7643 22999
+ 297 23000
= 23001 1
+ 132 13477
+ 16297 23003
+ 297 22999
+ 7643 23005
+ 7643 1
= 23006 23007
spec 13741 13477 13742
refl 23004
law 23010
subst 23008 23003 22991 23009 23011
+ 297 23007
+ 7643 11357
= 23013 23014
+ 748 8
+ 5 1765
= 23016 23017
all 23018
spec 34 132 2416
spec 23019 16297 23020
spec 23015 13477 23021
subst 23002 23004 22992 23012 23022
= 22994 11357
= 22993 1
* 1364 42
* 1027 665
= 23027 1
+ 2503 22978
+ 7651 19946
= 23030 1
+ 16297 22978
+ 7643 19946
= 23033 23007
* 1 1027
= 3379 23035
spec 66 1364 2416
spec 23036 17 23037
refl 23032
law 23039
subst 23034 22978 13477 23038 23040
+ 1 19946
= 23030 23042
spec 23036 1 23037
refl 23029
law 23045
subst 23043 2503 16297 23044 23046
subst 23031 23032 22997 23041 23047
* 1027 8
+ 7651 3379
= 23049 23050
* 990 8
+ 20205 3646
= 23052 23053
all 23054
spec 74 1364 2416
spec 23055 1 23056
spec 23051 17 23057
subst 23028 23029 22997 23048 23058
= 22993 3379
refl 22969
law 23061
subst 23060 25 42 20633 23062
subst 23025 23026 22997 23059 23063
refl 22970
law 23065
subst 23024 22969 22997 23064 23066
subst 22996 22998 22992 23023 23067
subst 22995 22970 22992 23068 23066
+ 16297 132
+ 23070 13477
+ 7643 297
+ 23072 22999
= 23073 1
+ 23072 1
= 23075 23014
+ 7645 5
+ 23077 1
+ 7645 8
= 23078 23079
all 23080
spec 23 16297 2416
spec 23081 132 23082
spec 23076 13477 23083
subst 23074 23004 22992 23012 23084
+ 23070 22978
+ 23072 19946
= 23087 23075
refl 23086
law 23089
subst 23088 22978 13477 23038 23090
= 22989 23042
= 19718 1
+ 132 16297
spec 13741 16297 13742
= 19718 11357
refl 19671
law 23097
subst 23096 2503 16297 23044 23098
subst 23093 23094 23070 23095 23099
refl 22988
law 23101
subst 23092 19671 23070 23100 23102
subst 22990 23086 23071 23091 23103
subst 22990 23071 22992 23085 23104
subst 22990 22992 22970 23069 23105
= 22986 23042
refl 22984
law 23108
subst 23107 20264 19671 2416 23109
subst 22987 22988 22970 23106 23110
* 5 1364
+ 13477 297
+ 23112 23113
= 1 22986
+ 23112 297
+ 23116 13477
+ 7466 748
+ 23118 22999
= 23119 1
+ 297 13477
+ 23112 23121
+ 748 22999
+ 7466 23123
+ 7466 1
= 23124 23125
spec 13671 13477 13672
refl 23122
law 23128
subst 23126 23121 23113 23127 23129
+ 23118 1
+ 7466 1765
= 23131 23132
+ 7469 5
+ 23134 1
+ 7469 8
= 23135 23136
all 23137
spec 23 23112 2416
spec 23138 297 23139
spec 23133 13477 23140
subst 23120 23122 23114 23130 23141
+ 23116 22978
+ 23118 19946
= 23144 23131
refl 23143
law 23146
subst 23145 22978 13477 23038 23147
= 22985 1
+ 297 23112
spec 13671 23112 13672
= 22985 1765
spec 23036 5 23037
refl 20264
law 23154
subst 23152 18581 23112 23153 23155
subst 23149 23150 23116 23151 23156
subst 23107 20264 23116 23157 23109
subst 22987 23143 23117 23148 23158
subst 22987 23117 23114 23142 23159
subst 23115 22984 23114 23160 23109
+ 23113 23112
+ 22999 748
+ 23163 7466
= 23164 1
+ 13477 23116
+ 22999 23125
+ 22999 1
+ 7466 23168
= 23167 23169
* 132 990
+ 23171 8
+ 23171 1
+ 5 23173
= 23172 23174
all 23175
spec 34 13477 2416
spec 23176 23112 23177
spec 23170 297 23178
+ 13477 23150
+ 748 7466
+ 22999 23181
= 23182 23168
refl 23180
law 23184
subst 23183 23150 23116 23151 23185
+ 23163 1
+ 22999 1765
= 23187 23188
+ 23171 5
+ 23190 1
= 23191 23172
all 23192
spec 23 13477 2416
spec 23193 297 23194
spec 23189 23112 23195
subst 23165 23180 23166 23186 23196
subst 23165 23166 23114 23179 23197
+ 23113 18581
+ 23163 7620
= 23200 23187
refl 23199
law 23202
subst 23201 18581 23112 23153 23203
+ 1 7620
= 22982 23205
= 22981 1
= 22981 1765
refl 22979
law 23209
subst 23208 22978 13477 23038 23210
subst 23207 23121 23113 23127 23211
refl 22980
law 23213
subst 23206 22979 23113 23212 23214
subst 22983 23199 23162 23204 23215
subst 22983 23162 23114 23198 23216
subst 22983 23114 22984 23161 23217
subst 22983 22984 22970 23111 23218
= 22976 23205
refl 22974
law 23221
subst 23220 18797 22979 2416 23222
subst 22977 22980 22970 23219 23223
+ 13921 748
+ 23112 23225
= 1 22976
+ 23225 23112
+ 7406 1364
+ 23229 7466
= 23230 1
+ 23112 748
+ 13921 23232
+ 7406 23125
+ 7406 1
+ 7466 23235
= 23234 23236
+ 7410 8
+ 7410 1
+ 5 23239
= 23238 23240
all 23241
spec 34 13921 2416
spec 23242 23112 23243
spec 23237 748 23244
+ 748 23112
+ 13921 23246
+ 1364 7466
+ 7406 23248
= 23249 23235
+ 1 1364
= 2010 23251
spec 15 748 2416
spec 23252 23112 23253
refl 23247
law 23255
subst 23250 23246 23232 23254 23256
+ 23229 1
+ 7406 2010
= 23258 23259
+ 7410 5
+ 23261 1
= 23262 23238
all 23263
spec 23 13921 2416
spec 23264 748 23265
spec 23260 23112 23266
subst 23231 23247 23233 23257 23267
subst 23231 23233 23226 23245 23268
+ 23225 18581
+ 23229 7620
= 23271 23258
refl 23270
law 23273
subst 23272 18581 23112 23153 23274
= 22975 1
+ 748 13921
spec 23252 13921 23253
= 22975 2010
spec 23036 117 23037
refl 18797
law 23281
subst 23279 18796 13921 23280 23282
subst 23276 23277 23225 23278 23283
subst 23220 18797 23225 23284 23222
subst 22977 23270 23228 23275 23285
subst 22977 23228 23226 23269 23286
subst 23227 22974 23226 23287 23222
+ 23112 13921
+ 748 23289
+ 7466 7406
+ 1364 23291
= 23292 1
+ 23112 23277
+ 1364 7406
+ 7466 23295
= 23296 23125
refl 23294
law 23298
subst 23297 23277 23225 23278 23299
+ 1364 23125
+ 7466 2010
= 23301 23302
+ 1027 8
+ 5 1895
= 23304 23305
all 23306
spec 34 748 2416
spec 23307 23112 23308
spec 23303 13921 23309
subst 23293 23294 23226 23300 23310
= 22961 2010
= 22960 1
* 1364 665
* 1027 617
= 23315 1
+ 18581 18796
+ 7620 7585
= 23318 1
+ 23112 18796
+ 7466 7585
= 23321 23125
refl 23320
law 23323
subst 23322 18796 13921 23280 23324
+ 1 7585
= 23318 23326
refl 23317
law 23328
subst 23327 18581 23112 23153 23329
subst 23319 23320 23289 23325 23330
* 1027 25
+ 7620 3379
= 23332 23333
spec 23055 5 23056
spec 23334 117 23335
subst 23316 23317 23289 23331 23336
= 22960 3379
spec 13965 5 13966
refl 22967
law 23340
subst 23338 140 665 23339 23341
subst 23313 23314 23289 23337 23342
refl 22968
law 23344
subst 23312 22967 23289 23343 23345
subst 22973 23290 23226 23311 23346
subst 22973 23226 22974 23288 23347
subst 22973 22974 22970 23224 23348
mp 22971 22972 23349
intro 23350
mp 22965 22966 23351
intro 23352
mp 22959 2416 23353
intro 23354
gen 23355
mp 22939 2416 23356
intro 23357
dne 23358
mp 22950 2416 23359
intro 23360
gen 23361
mp 22942 2416 23362
intro 23363
dne 23364
mp 20493 2416 23365
intro 23366
gen 23367
mp 304 2416 23368
intro 23369
dne 23370
mp 20486 2416 23371
intro 23372
gen 23373
mp 307 2416 23374
intro 23375
dne 23376
intro 23377
intro 23378
gen 23379
gen 23380
gen 23381
gen 23382
mp 330 22936 23383
intro 23384
= 333 117
imp 23386 89
all 23387
imp 23388 89
+ 117 151
= 333 23390
imp 23391 89
all 23392
imp 23393 89
= 333 151
imp 23395 89
all 23396
imp 23397 89
= 300 11440
imp 23399 89
all 23400
imp 23401 89
= 300 132
imp 23403 89
all 23404
imp 23405 89
imp 23402 23406
imp 20836 23407
= 751 18
imp 23409 89
all 23410
imp 23411 89
= 751 17
imp 23413 89
all 23414
imp 23415 89
imp 23412 23416
imp 20877 23417
all 23418
spec 279 117 2416
spec 23419 17 23420
spec 23408 153 23421
= 153 153
spec 23396 5 2416
refl 153
law 23425
mp 23423 23424 23426
intro 23427
mp 23398 23422 23428
= 258 281
spec 23392 1 2416
= 331 1
= 1 23390
refl 281
law 23434
subst 23433 281 282 2416 23435
+ 0 331
= 1 23437
= 23437 1
+ 0 4875
spec 3 4875 2416
= 23437 2
refl 282
law 23443
subst 23442 258 4875 15084 23444
subst 23439 23440 4875 23441 23445
subst 23438 282 4875 23446 23444
subst 23432 4875 282 23447 15084
subst 23432 282 281 23436 23448
mp 23430 23431 23449
intro 23450
mp 23394 23429 23451
mp 23389 2416 23452
intro 23453
gen 23454
mp 285 2416 23455
intro 23456
dne 23457
mp 262 2416 23458
intro 23459
gen 23460
mp 288 2416 23461
intro 23462
dne 23463
intro 23464
gen 23465
gen 23466
mp 296 23385 23467
intro 23468
= 258 13518
imp 23470 89
all 23471
imp 23472 89
= 333 17
imp 23474 89
all 23475
imp 23476 89
= 333 18
imp 23478 89
all 23479
imp 23480 89
imp 23481 19757
imp 23477 23482
= 300 17
imp 23484 89
all 23485
imp 23486 89
= 300 18
imp 23488 89
all 23489
imp 23490 89
imp 23491 20836
imp 23487 23492
all 23493
spec 274 17 2416
spec 23494 1 23495
spec 23483 5 23496
mp 270 23497 2416
subst 19757 8 13 13776 2416
mp 23473 23498 23499
intro 23500
intro 23501
gen 23502
gen 23503
gen 23504
mp 280 23469 23505
intro 23506
= 333 638
imp 23508 89
all 23509
= 300 117
imp 23511 89
all 23512
imp 23513 89
+ 18369 1
= 23515 132
imp 23516 89
all 23517
imp 23518 89
spec 92 132 2416
subst 20877 0 17 22324 23520
intro 23521
= 118 0
imp 23523 89
all 23524
imp 23525 89
spec 256 17 2416
+ 0 132
= 18628 23528
imp 23529 89
all 23530
imp 23531 89
+ 0 5
= 14275 23533
imp 23534 89
all 23535
imp 23536 89
= 133 0
imp 23538 89
all 23539
imp 23540 89
imp 23537 23541
+ 1329 1
= 23543 18
imp 23544 89
all 23545
imp 23546 89
imp 23547 11626
all 23548
spec 171 17 2416
spec 23549 0 23550
spec 23542 117 23551
= 23515 23528
imp 23553 89
all 23554
imp 23555 89
= 18628 18369
imp 23557 89
all 23558
imp 23559 89
= 20767 18394
imp 23561 89
all 23562
imp 23563 89
+ 18394 1
= 23565 5
imp 23566 89
all 23567
imp 23568 89
imp 23569 20779
imp 23564 23570
+ 0 117
spec 20794 638 20795
spec 23571 23572 23573
= 619 638
= 18613 1
imp 23576 20779
spec 115 619 2416
spec 23577 638 23578
= 1 18369
refl 638
law 23581
subst 23580 638 619 18641 23582
mp 23575 23579 23583
mp 23560 23574 23584
= 133 23528
imp 23586 89
all 23587
imp 23588 89
= 23565 297
imp 23590 89
all 23591
imp 23592 89
imp 11361 23569
imp 23593 23594
+ 748 297
+ 23596 1
= 23597 17
imp 23598 89
all 23599
imp 23600 89
= 23597 5
imp 23602 89
all 23603
imp 23604 89
imp 113 23605
imp 23601 23606
all 23607
spec 130 638 2416
spec 23608 117 23609
spec 23595 23572 23610
mp 23519 23611 2416
= 117 23572
spec 13076 23572 13077
= 1 23528
spec 3 117 2416
refl 23572
law 23617
subst 23615 23572 117 23616 23618
mp 23613 23614 23619
mp 23589 23612 23620
mp 23556 23585 23621
mp 23532 23552 23622
mp 23526 23527 23623
mp 407 23522 23624
intro 23625
= 19895 132
imp 23627 89
all 23628
imp 23629 89
= 23515 298
imp 23631 89
all 23632
imp 23633 89
= 23565 18591
imp 23635 89
all 23636
imp 23637 89
+ 18591 1
= 23639 5
imp 23640 89
all 23641
imp 23642 89
imp 23643 23569
imp 23638 23644
spec 23608 333 23609
spec 23645 117 23646
= 638 333
= 18369 1
imp 23649 23569
spec 115 638 2416
spec 23650 333 23651
= 1 298
refl 333
law 23654
subst 23653 333 638 2416 23655
mp 23648 23652 23656
mp 23634 23647 23657
= 21284 132
imp 23659 89
all 23660
imp 23661 89
= 19895 5777
imp 23663 89
all 23664
imp 23665 89
= 23639 5780
imp 23667 89
all 23668
imp 23669 89
+ 5780 1
= 23671 5
imp 23672 89
all 23673
imp 23674 89
imp 23675 23643
imp 23670 23676
+ 18796 1
= 23678 17
imp 23679 89
all 23680
imp 23681 89
= 23678 5
imp 23683 89
all 23684
imp 23685 89
imp 113 23686
imp 23682 23687
all 23688
spec 130 333 2416
spec 23689 331 23690
spec 23677 117 23691
= 1765 748
imp 23693 89
all 23694
imp 23695 89
= 23639 749
imp 23697 89
all 23698
imp 23699 89
imp 113 23700
imp 23696 23701
+ 22978 1
= 23703 18581
imp 23704 89
all 23705
imp 23706 89
imp 113 23707
imp 5598 23708
all 23709
= 1895 117
imp 23711 89
all 23712
imp 23713 89
+ 7620 1
= 23715 153
imp 23716 89
all 23717
imp 23718 89
imp 113 23719
imp 23714 23720
all 23721
all 23722
spec 162 132 2416
spec 23723 132 23724
spec 23710 1 23725
spec 23702 5 23726
spec 97 132 2416
mp 20807 23727 23728
mp 209 23729 5152
mp 23666 23692 23730
= 331 117
= 5777 1
imp 23733 23675
spec 115 331 2416
spec 23734 117 23735
mp 23732 23736 2416
mp 23662 23731 23737
mp 23630 23658 23738
mp 23519 23626 23739
mp 23514 2416 23740
intro 23741
= 751 132
imp 23743 89
all 23744
imp 23745 89
spec 23744 1 2416
= 20651 18369
= 14056 8902
= 749 132
imp 23749 23750
+ 1 22978
= 23752 13
= 22978 5
imp 23753 23754
all 23755
spec 46 300 2416
spec 23756 117 23757
spec 23751 132 23758
= 750 1
+ 5777 300
+ 5780 749
= 23762 1
* 297 25
* 748 140
= 23765 1
= 23765 751
refl 23764
law 23768
subst 23767 25 5 2416 23769
subst 23766 298 18369 2416 23770
= 1 23765
* 748 118
+ 5780 751
= 23773 23774
* 1364 8
+ 18581 2503
= 23776 23777
all 23778
spec 74 297 2416
spec 23779 17 23780
spec 23775 1 23781
subst 23772 23764 23761 23782 23769
subst 23763 23764 18369 23771 23783
= 750 14056
= 1 5780
refl 5777
law 23787
subst 23786 5777 132 2416 23788
refl 20651
law 23790
subst 23785 132 5777 23789 23791
subst 23760 23761 18369 23784 23792
mp 23748 23759 23793
mp 23511 23747 23794
intro 23795
mp 23746 2416 23796
intro 23797
gen 23798
mp 112 2416 23799
intro 23800
dne 23801
mp 23514 2416 23802
intro 23803
mp 205 23742 23804
intro 23805
dne 23806
mp 23514 2416 23807
intro 23808
gen 23809
mp 23510 2416 23810
intro 23811
dne 23812
mp 23477 2416 23813
intro 23814
gen 23815
mp 261 2416 23816
intro 23817
dne 23818
intro 23819
intro 23820
gen 23821
gen 23822
gen 23823
mp 275 23507 23824
intro 23825
spec 218 0 5195
mp 255 23827 2416
mp 102 23828 15178
intro 23829
gen 23830
mp 257 23826 23831
intro 23832
spec 18893 1 2416
= 863 1
subst 432 5 236 2416 9465
* 18170 1
* 18170 5
= 23838 1
+ 55 55
+ 931 931
= 23841 1
+ 1 55
+ 5 931
= 23844 8
refl 23843
law 23846
subst 23845 55 1 14120 23847
= 23841 17332
refl 23840
law 23850
subst 23849 55 1 14120 23851
subst 23842 23843 236 23848 23852
= 23837 23840
spec 13731 51 13732
spec 23854 1 23855
subst 23839 23840 236 23853 23856
= 863 64
refl 242
law 23859
subst 23858 241 18170 18188 23860
subst 23835 23837 236 23857 23861
subst 23835 236 5 23836 23862
mp 243 23834 23863
intro 23864
mp 18895 2416 23865
intro 23866
gen 23867
mp 239 2416 23868
intro 23869
dne 23870
intro 23871
mp 247 2416 23872
spec 874 1 2416
= 1 863
subst 23875 242 5 2416 23860
subst 569 242 236 23862 23876
mp 237 23874 23877
intro 23878
mp 876 2416 23879
intro 23880
gen 23881
mp 245 2416 23882
intro 23883
dne 23884
intro 23885
mp 248 23873 23886
intro 23887
gen 23888
mp 252 23833 23889
intro 23890
imp 122 89
= 226 225
* 117 198
= 225 23894
= 17 117
imp 23895 23896
imp 5156 23897
= 23894 226
imp 23899 568
imp 13036 23900
all 23901
spec 231 5 2416
spec 23902 17 23903
spec 23898 1 23904
imp 17843 1230
spec 211 17 2416
spec 23906 5 23907
mp 23892 23908 2416
mp 927 23905 23909
* 117 6
= 1 23911
refl 225
law 23913
subst 23912 225 226 2416 23914
mp 23893 23910 23915
subst 432 5 17 23916 9465
mp 37 2416 23917
intro 23918
= 23894 225
imp 23920 9324
imp 137 23921
* 132 198
= 23923 226
imp 23924 19939
imp 11626 23925
all 23926
spec 231 17 2416
spec 23927 5 23928
spec 23922 1 23929
mp 122 23930 2416
mp 227 23931 2416
mp 37 2416 23932
intro 23933
mp 23892 23919 23934
intro 23935
dne 23936
intro 23937
gen 23938
gen 23939
gen 23940
mp 235 23891 23941
intro 23942
= 17353 0
= 132 133
= 1 13746
refl 14554
law 23947
subst 23946 14554 117 14558 23948
subst 23945 0 1 20917 23949
subst 2485 118 17 2416 23950
intro 23951
= 22781 0
= 14226 0
imp 23954 196
spec 223 64 2416
spec 23955 1 23956
+ 2500 5
= 23958 1
= 1 17852
mulS 1 5
law 23961
refl 17353
law 23963
subst 23960 17353 22781 23962 23964
subst 23959 17353 0 2416 23965
mp 23953 23957 23966
mp 196 23952 23967
intro 23968
+ 23911 17353
+ 23911 0
= 23970 23971
+ 1 17852
= 23973 5184
= 17852 0
imp 23974 23975
+ 1 17857
= 23977 13
= 17857 5
imp 23978 23979
all 23980
spec 46 17353 2416
spec 23981 0 23982
spec 23976 23911 23983
* 132 173
+ 23985 17852
= 23986 1
* 118 6
* 11440 173
= 23989 1
* 17 6
* 117 173
= 23992 1
+ 23985 0
= 1 23994
add0 23911
law 23996
refl 23971
law 23998
subst 23995 23971 23911 23997 23999
= 1 23985
refl 23911
law 24002
subst 24001 23911 23991 2416 24003
subst 23993 23911 23971 24000 24004
* 1 173
= 23989 24006
refl 23988
law 24008
subst 24007 118 17 2416 24009
subst 23990 23991 23971 24005 24010
+ 14188 117
+ 64 24012
+ 1 24013
= 1 23989
* 11636 13727
* 20604 16103
= 24017 1
+ 1 64
+ 24019 24012
+ 16380 1
+ 5 14226
= 24021 24022
spec 22 64 13509
spec 24023 24012 24024
* 1 13727
* 117 13727
+ 24026 24027
* 5 16103
* 132 16103
+ 24029 24030
= 24031 1
+ 24019 24027
+ 16380 24030
= 24034 24021
= 24030 1
+ 117 14188
spec 13965 14188 13966
+ 14395 153
* 132 51
+ 24040 151
= 24041 1
+ 117 153
+ 132 151
= 24044 133
refl 24043
law 24046
subst 24045 153 14188 14930 24047
= 24041 16690
spec 53 117 2416
refl 24039
law 24051
subst 24049 14395 117 24050 24052
subst 24042 24043 24037 24048 24053
* 132 358
+ 24040 333
= 24055 24056
spec 16458 51 16459
spec 24057 5 24058
subst 24036 24039 24037 24054 24059
subst 24036 24037 24012 24038 24060
refl 24033
law 24062
subst 24035 24027 24012 24061 24063
+ 1 24030
= 24031 24065
= 24029 1
+ 52 64
+ 13560 2500
+ 1 2500
= 24069 24070
refl 24068
law 24072
subst 24071 52 1 13622 24073
spec 13629 5 13630
subst 24067 24068 24019 24074 24075
refl 24028
law 24077
subst 24066 24026 24019 24076 24078
subst 24032 24033 24020 24064 24079
* 20604 1
+ 59 333
= 24081 24082
spec 79 117 13640
spec 24083 13727 24084
subst 24018 24028 24020 24080 24085
subst 24018 24020 24014 24025 24086
* 11636 6
* 20604 173
= 24089 24081
refl 24088
law 24091
subst 24090 6 13727 16139 24092
spec 13965 1 13966
subst 24007 118 11636 24094 24009
subst 23990 24088 24016 24093 24095
subst 23990 24016 24014 24087 24096
subst 24015 23988 24014 24097 24009
+ 24012 24019
+ 7479 132
+ 24100 16380
= 24101 1
+ 64 117
+ 1 24103
+ 14188 24104
+ 2500 132
+ 5 24106
+ 7479 24107
= 24108 1
+ 14188 24103
+ 1 24110
+ 7479 24106
+ 5 24112
= 24113 8
+ 7479 14226
+ 2500 15558
= 24115 24116
spec 16582 64 16583
spec 24117 117 24118
refl 24111
law 24120
subst 24114 24110 24013 24119 24121
spec 16582 1 16583
spec 15560 24103 24123
subst 24109 24111 24014 24122 24124
+ 117 24019
+ 14188 24126
+ 132 16380
+ 7479 24128
= 24129 15558
= 24128 1
+ 117 64
+ 1 24132
+ 132 2500
+ 5 24134
= 24135 8
spec 13965 64 13966
refl 24133
law 24138
subst 24136 24132 24103 24137 24139
spec 13987 64 13988
subst 24131 24133 24104 24140 24141
refl 24127
law 24143
subst 24130 24126 24104 24142 24144
+ 24100 1
+ 7479 133
= 24146 24147
+ 7481 5
+ 24149 1
= 24150 16578
all 24151
spec 23 14188 2416
spec 24152 117 24153
spec 24148 24019 24154
subst 24102 24127 24105 24145 24155
subst 24102 24105 24014 24125 24156
+ 24012 17353
+ 24100 17852
= 24159 24146
= 17852 1
= 17852 59
subst 24162 6 13727 16139 23964
subst 24161 24026 24019 24076 24163
refl 24158
law 24165
subst 24160 17353 24019 24164 24166
= 23986 23973
= 23985 1
= 23985 333
subst 24170 6 13727 16139 24003
subst 24169 24027 24012 24061 24171
refl 23970
law 24173
subst 24168 23911 24012 24172 24174
subst 23987 24158 24099 24167 24175
subst 23987 24099 24014 24157 24176
subst 23987 24014 23988 24098 24177
subst 23987 23988 23971 24011 24178
mp 23972 23984 24179
mp 23944 23969 24180
mp 9324 2416 24181
intro 24182
gen 24183
mp 121 2416 24184
intro 24185
dne 24186
intro 24187
intro 24188
gen 24189
gen 24190
gen 24191
mp 232 23943 24192
intro 24193
+ 5 198
= 24195 0
= 198 0
imp 24196 24197
imp 222 24198
all 24199
= 5184 0
imp 24201 5187
ind 222
mp 24202 24203 5206
= 9 0
nz 8
law 24206
s 18
= 24208 1
+ 17 6
= 1 24210
addS 5 1
law 24212
refl 24195
law 24214
subst 24211 24195 9 24213 24215
subst 24209 24195 0 2416 24216
mp 24205 24207 24217
intro 24218
dne 24219
intro 24220
intro 24221
gen 24222
mp 24200 24204 24223
gen 24224
mp 224 24194 24225
intro 24226
spec 9739 1 9740
spec 15172 5 24228
spec 10755 1 10756
mp 113 24230 2416
mp 192 24231 2416
mp 191 24229 24232
mp 209 24233 2416
mp 11880 11881 24234
intro 24235
dne 24236
intro 24237
intro 24238
gen 24239
gen 24240
mp 220 24227 24241
intro 24242
mp 197 22837 2416
spec 5316 1 2416
+ 526 5
= 24246 1
= 1 138
refl 140
law 24249
subst 24248 140 17 2416 24250
subst 408 17 140 24251 9334
= 24246 133
+ 51 11636
+ 117 198
+ 132 6
= 1 24256
= 24256 1
+ 117 358
+ 132 13727
= 24260 1
+ 51 118
+ 51 11440
= 24263 358
refl 24262
law 24265
subst 24264 118 11636 24094 24266
+ 132 358
+ 51 133
= 24268 24269
spec 13977 51 13978
spec 24270 1 24271
subst 24261 24262 24254 24267 24272
= 24256 133
refl 24255
law 24275
subst 24274 198 358 16166 24276
subst 24258 24259 24254 24273 24277
subst 24257 24255 24254 24278 24276
+ 14350 1
+ 13709 5
= 24281 1
+ 13709 1
= 24283 24269
spec 15573 117 15574
spec 24284 1 24285
subst 24282 24262 24254 24267 24286
= 24246 13
refl 548
law 24289
subst 24288 370 14350 14568 24290
subst 24247 24280 24254 24287 24291
subst 24247 24254 24255 24279 24292
subst 24253 198 5 16907 24293
subst 24247 140 17 24252 24294
mp 919 24245 24295
intro 24296
mp 5318 2416 24297
intro 24298
gen 24299
mp 201 24244 24300
intro 24301
dne 24302
mp 922 2416 24303
intro 24304
= 117 118
subst 24306 0 1 20917 20923
subst 10023 25 5 2416 24307
mp 37 2416 24308
intro 24309
dne 24310
mp 922 2416 24311
intro 24312
mp 197 24305 24313
intro 24314
dne 24315
mp 922 2416 24316
intro 24317
gen 24318
mp 112 2416 24319
intro 24320
dne 24321
intro 24322
intro 24323
gen 24324
gen 24325
mp 216 24243 24326
intro 24327
= 8 173
imp 24329 89
all 24330
imp 24331 89
imp 1126 24332
all 24333
imp 211 24334
all 24335
imp 102 89
imp 24337 255
all 24338
ind 211
mp 102 2416 15178
intro 24341
dne 24342
intro 24343
gen 24344
mp 24339 24340 24345
= 25 370
imp 24347 89
all 24348
imp 24349 89
spec 180 1 2416
spec 179 17 24351
spec 23906 1 2416
imp 1455 21683
spec 180 17 2416
spec 24354 1 24355
mp 126 24356 2416
subst 9736 198 5 16907 24357
mp 922 2416 24358
intro 24359
mp 1176 24353 24360
mp 1168 24352 24361
subst 17839 198 5 16907 24362
mp 24350 2416 24363
intro 24364
gen 24365
mp 201 24244 24366
intro 24367
dne 24368
mp 24332 2416 24369
intro 24370
spec 102 6 2416
subst 17768 0 1 20917 24372
mp 24332 2416 24373
intro 24374
mp 197 24371 24375
intro 24376
dne 24377
intro 24378
gen 24379
intro 24380
gen 24381
mp 24336 24346 24382
mp 212 24328 24383
intro 24384
imp 24197 89
= 6 198
imp 24387 89
all 24388
imp 24389 89
imp 24386 24390
imp 203 24391
all 24392
imp 5187 89
= 0 198
imp 24395 89
all 24396
imp 24397 89
imp 24394 24398
ind 203
mp 5187 2416 5205
intro 24401
dne 24402
intro 24403
mp 24399 24400 24404
= 198 198
spec 24388 1 2416
refl 198
law 24408
mp 24406 24407 24409
intro 24410
intro 24411
intro 24412
gen 24413
mp 24393 24405 24414
mp 204 24385 24415
intro 24416
mp 191 24229 2416
spec 115 1 2416
spec 114 5 24419
mp 463 24420 20510
mp 209 24418 24421
mp 11880 11881 24422
intro 24423
intro 24424
gen 24425
gen 24426
mp 195 24417 24427
intro 24428
nz 1
law 24430
= 24195 5193
+ 1 6
= 24433 5184
= 6 0
imp 24434 24435
+ 1 173
= 24437 13
= 173 5
imp 24438 24439
all 24440
spec 46 198 2416
spec 24441 0 24442
spec 24436 5 24443
= 24210 1
subst 16102 5 5193 21015 2416
+ 17 13727
= 24447 1
+ 17 358
= 24449 16112
spec 13818 51 13819
spec 24450 1 24451
subst 24448 15030 16099 16110 24452
= 24210 25
subst 24454 198 358 16166 24215
subst 24445 15029 16099 24453 24455
subst 24445 16099 7 16144 24456
subst 24445 7 5193 24446 24457
mp 24432 24444 24458
mp 24197 24431 24459
mp 89 2416 24460
intro 24461
gen 24462
mp 184 2416 24463
intro 24464
dne 24465
intro 24466
gen 24467
mp 187 24429 24468
intro 24469
spec 21701 1 2416
+ 370 5
= 24472 198
subst 432 5 25 20896 9465
= 24472 1
+ 51 42
s 25
s 140
= 1 24478
= 24478 1
+ 42 51
+ 665 51
= 24482 1
+ 1 16103
spec 15031 17 15033
+ 1 16121
+ 5 14550
= 24487 8
refl 24486
law 24489
subst 24488 16121 16103 16523 24490
= 20696 13816
spec 22 17 13509
spec 24492 51 24493
subst 24483 24486 24484 24491 24494
subst 24483 24484 24476 24485 24495
s 42
= 1 24482
+ 42 0
s 24499
+ 665 0
s 24501
= 24502 198
add0 42
law 24504
refl 24500
law 24506
subst 24503 24499 42 24505 24507
addS 42 0
law 24509
subst 24483 24500 24497 24508 24510
refl 24481
law 24512
subst 24498 24481 24497 24511 24513
= 24478 198
refl 24477
law 24516
subst 24515 25 42 20633 24517
subst 24480 24497 24481 24514 24518
subst 24480 24481 24476 24496 24519
subst 24479 24477 24476 24520 24517
+ 14350 5
= 24522 1
+ 51 140
= 24524 358
refl 16112
law 24526
subst 24525 25 42 20633 24527
= 24280 24262
spec 15573 17 15574
spec 24529 1 24530
subst 24523 16112 24476 24528 24531
= 24472 13
refl 174
law 24534
subst 24533 173 16103 16538 24535
subst 24475 16111 24476 24532 24536
subst 24475 24476 24477 24521 24537
subst 24473 25 5 24474 24538
mp 175 24471 24539
intro 24540
mp 21703 2416 24541
intro 24542
gen 24543
mp 112 2416 24544
intro 24545
dne 24546
intro 24547
gen 24548
gen 24549
mp 181 24470 24550
intro 24551
spec 135 1 2416
+ 118 5
= 24554 18
= 14275 118
= 11440 117
imp 24556 24557
= 11309 8
= 11308 5
imp 24559 24560
all 24561
spec 40 118 2416
spec 24562 17 24563
spec 24558 5 24564
+ 11440 17
= 24566 1
+ 1 665
+ 138 5
= 1 24569
= 24569 1
+ 617 5
= 24572 1
+ 5 11636
spec 32 117 13834
+ 17 11440
= 24576 25
refl 13816
law 24578
subst 24577 118 11636 24094 24579
+ 17 133
= 20705 24581
spec 13466 117 13467
spec 24582 1 24583
subst 24573 13816 24574 24580 24584
subst 24573 24574 24568 24575 24585
= 24569 13
refl 164
law 24588
subst 24587 140 665 23339 24589
subst 24571 20696 24568 24586 24590
subst 24570 164 24568 24591 24589
+ 11636 5
+ 20604 17
= 24594 1
+ 1 140
+ 5 138
= 24597 8
refl 24596
law 24599
subst 24598 140 665 23339 24600
+ 20604 1
= 24602 13986
spec 22 117 13509
spec 24603 5 24604
subst 24595 24596 24568 24601 24605
= 24566 42
refl 24554
law 24608
subst 24607 118 11636 24094 24609
subst 24567 24593 24568 24606 24610
subst 24567 24568 164 24592 24611
subst 24567 164 18 2416 24612
mp 24555 24565 24613
mp 119 24553 24614
intro 24615
mp 137 2416 24616
intro 24617
gen 24618
mp 167 2416 24619
intro 24620
dne 24621
intro 24622
gen 24623
gen 24624
gen 24625
mp 172 24552 24626
intro 24627
+ 2419 1
= 24629 151
imp 24630 89
all 24631
imp 24632 89
+ 2496 1
= 24634 2419
imp 24635 89
all 24636
imp 24637 89
+ 14188 333
+ 2419 24639
= 24640 151
spec 24636 24639 2416
+ 7479 64
+ 2496 24643
= 24644 4875
= 1 2130
refl 1329
law 24647
subst 24646 1329 132 2416 24648
subst 2506 132 1329 24649 2509
* 2130 5
+ 7479 24651
+ 2496 24652
* 2130 1
= 24653 24654
= 1 11440
refl 118
law 24657
subst 24656 118 17 2416 24658
subst 408 17 118 24659 9334
= 24653 1
+ 14188 7481
+ 5222 24662
+ 64 24663
* 1329 118
* 2130 11440
= 1 24666
= 24666 1
* 20611 11636
+ 17 748
* 24670 20604
= 24671 1
+ 64 14188
+ 5222 7481
+ 24673 24674
+ 2500 7479
* 132 748
+ 13409 24677
+ 24676 24678
= 24679 1
+ 14188 24674
+ 64 24681
+ 7479 24678
+ 2500 24683
= 24684 14226
+ 7479 13436
+ 13409 15558
= 24686 24687
spec 16582 5222 16583
spec 24688 7481 24689
refl 24682
law 24691
subst 24685 24681 24663 24690 24692
+ 24676 1
= 24694 24116
spec 14341 14188 14342
spec 24695 24674 24696
subst 24680 24682 24664 24693 24697
* 5 11636
* 297 11636
+ 24699 24700
* 17 20604
* 748 20604
+ 24702 24703
= 24704 1
+ 24673 24700
+ 24676 24703
= 24707 24694
= 24703 1
+ 300 2419
+ 749 2496
= 24711 1
+ 5222 2419
+ 13409 2496
= 24714 13436
spec 14050 117 14051
refl 24713
law 24717
subst 24715 2419 7481 24716 24718
+ 1 2496
= 24711 24720
refl 24710
law 24722
subst 24721 300 5222 14052 24723
subst 24712 24713 24674 24719 24724
* 748 8
+ 749 751
= 24726 24727
spec 23779 1 23780
spec 24728 117 24729
subst 24709 24710 24674 24725 24730
refl 24706
law 24732
subst 24708 24700 24674 24731 24733
+ 1 24703
= 24704 24735
= 24702 1
+ 59 14188
+ 69 7479
= 24739 16402
refl 24738
law 24741
subst 24740 59 64 15618 24742
spec 13577 1 13578
spec 72 117 24744
subst 24737 24738 24673 24743 24745
refl 24701
law 24747
subst 24736 24699 24673 24746 24748
subst 24705 24706 24675 24734 24749
* 24670 1
+ 70 751
= 24751 24752
* 140 1
+ 258 59
= 24754 24755
all 24756
spec 80 5 2416
spec 24757 297 24758
spec 24753 11636 24759
subst 24672 24701 24675 24750 24760
subst 24672 24675 24664 24698 24761
* 20611 118
* 24670 11440
= 24764 24751
refl 24763
law 24766
subst 24765 118 11636 24094 24767
* 1 11440
= 24666 24769
spec 13671 5 13672
refl 24665
law 24772
subst 24770 1329 20611 24771 24773
subst 24668 24763 24669 24768 24774
subst 24668 24669 24664 24762 24775
subst 24667 24665 24664 24776 24773
+ 5222 14188
+ 64 24778
+ 7481 24779
+ 13409 7479
+ 2500 24781
+ 24677 24782
= 24783 1
+ 7481 24778
+ 64 24785
+ 24677 24781
+ 2500 24787
= 24788 14226
= 24787 1
+ 7481 14188
+ 5222 24791
+ 24677 7479
+ 13409 24793
= 24794 13436
+ 24677 1
+ 1 24677
= 24796 24797
spec 15 7481 2416
spec 24798 14188 24799
refl 24792
law 24801
subst 24795 24791 24662 24800 24802
+ 24677 13436
+ 13409 24796
= 24804 24805
* 297 1364
+ 24807 8
+ 24807 1
+ 5 24809
= 24808 24810
all 24811
spec 34 7481 2416
spec 24812 5222 24813
spec 24806 14188 24814
subst 24790 24792 24663 24803 24815
refl 24786
law 24817
subst 24789 24785 24663 24816 24818
+ 24677 14226
+ 2500 24796
= 24820 24821
spec 24812 64 24813
spec 24822 24778 24823
subst 24784 24786 24664 24819 24824
* 1329 1
+ 14188 24826
+ 7481 24827
+ 24677 24652
= 24829 24796
= 24652 1
+ 64 5222
+ 14188 24832
+ 2500 13409
+ 7479 24834
= 24835 1
+ 14188 5222
+ 64 24837
+ 7479 13409
+ 2500 24839
= 24840 14226
spec 16403 5222 16404
refl 24838
law 24843
subst 24841 24837 24778 24842 24844
spec 24117 5222 24118
subst 24836 24838 24779 24845 24846
= 24652 15558
= 24651 1
* 20611 1
* 24670 5
= 24851 1
+ 59 300
+ 69 749
= 24854 1
+ 64 300
+ 2500 749
= 24857 14226
refl 24856
law 24859
subst 24858 300 5222 14052 24860
= 24854 14056
refl 24853
law 24863
subst 24862 59 64 15618 24864
subst 24855 24856 24832 24861 24865
spec 24753 1 24759
subst 24852 24853 24832 24866 24867
= 24651 64
refl 24826
law 24870
subst 24869 1329 20611 24771 24871
subst 24849 24850 24832 24868 24872
refl 24827
law 24874
subst 24848 24826 24832 24873 24875
subst 24831 24833 24779 24847 24876
refl 24828
law 24878
subst 24830 24827 24779 24877 24879
+ 1 24652
= 24653 24881
+ 2419 24827
refl 24883
law 24884
subst 24882 2419 7481 24716 24885
subst 24661 24828 24780 24880 24886
subst 24661 24780 24664 24825 24887
subst 24661 24664 24665 24777 24888
subst 24655 118 17 24660 24889
subst 24645 1329 132 24650 24890
mp 24641 24642 24891
intro 24892
mp 24638 2416 24893
intro 24894
gen 24895
mp 121 2416 24896
intro 24897
dne 24898
mp 24633 2416 24899
intro 24900
gen 24901
mp 136 2416 24902
intro 24903
dne 24904
intro 24905
intro 24906
gen 24907
gen 24908
gen 24909
gen 24910
mp 163 24628 24911
intro 24912
+ 928 1
= 24914 138
imp 24915 89
all 24916
imp 24917 89
+ 18580 1
= 24919 928
imp 24920 89
all 24921
imp 24922 89
+ 928 8
= 24924 138
spec 24921 8 2416
+ 18580 18
= 24927 11636
= 24927 20819
= 24927 1
+ 5 18713
+ 1 24931
+ 1329 118
+ 2130 11440
= 1 24934
= 24934 1
+ 20611 11636
+ 24670 20604
= 24938 1
+ 1 18713
+ 5 24940
spec 32 18713 13834
+ 297 11636
+ 5 24943
+ 748 20604
+ 17 24945
= 24946 25
= 24945 1
+ 1 928
+ 5 18580
= 24950 8
spec 13671 117 13672
refl 24949
law 24953
subst 24951 928 18713 24952 24954
+ 1364 8
+ 5 2010
= 24956 24957
all 24958
spec 34 297 2416
spec 24959 1 24960
spec 23018 117 24961
subst 24948 24949 24940 24955 24962
refl 24944
law 24964
subst 24947 24943 24940 24963 24965
+ 24670 1
+ 17 1765
= 24967 24968
spec 13466 297 13467
spec 24969 11636 24970
subst 24939 24944 24941 24966 24971
subst 24939 24941 24932 24942 24972
+ 20611 118
+ 24670 11440
= 24975 24967
refl 24974
law 24977
subst 24976 118 11636 24094 24978
+ 1 11440
= 24934 24980
refl 24933
law 24982
subst 24981 1329 20611 24771 24983
subst 24936 24974 24937 24979 24984
subst 24936 24937 24932 24973 24985
subst 24935 24933 24932 24986 24983
+ 18713 13
+ 21085 13518
= 24989 1
+ 1 20611
+ 117 24991
+ 5 24670
+ 132 24993
= 24994 1
+ 117 20611
+ 1 24996
+ 132 24670
+ 5 24998
= 24999 8
+ 132 25
= 25001 24581
spec 13977 5 13978
spec 25002 297 25003
refl 24997
law 25005
subst 25000 24996 24931 25004 25006
spec 13987 20611 13988
subst 24995 24997 24932 25007 25008
+ 297 13
+ 117 25010
+ 748 13518
+ 132 25012
= 25013 133
= 25012 1
+ 1 1329
+ 5 2130
= 25017 8
refl 25016
law 25019
subst 25018 1329 20611 24771 25020
spec 23018 5 24961
subst 25015 25016 24991 25021 25022
refl 25011
law 25024
subst 25014 25010 24991 25023 25025
+ 21085 1
+ 132 1765
= 25027 25028
= 23543 13974
all 25030
spec 23 117 2416
spec 25031 297 25032
spec 25029 13 25033
subst 24990 25011 24992 25026 25034
subst 24990 24992 24932 25009 25035
+ 18713 8
+ 21085 18
= 25038 25027
refl 25037
law 25040
subst 25039 8 13 13776 25041
+ 1 18
= 24927 25043
refl 24924
law 25045
subst 25044 928 18713 24952 25046
subst 24930 25037 24988 25042 25047
subst 24930 24988 24932 25036 25048
subst 24930 24932 24933 24987 25049
subst 24929 118 17 24660 25050
subst 24928 1329 132 24650 25051
mp 24925 24926 25052
intro 25053
mp 24923 2416 25054
intro 25055
gen 25056
mp 121 2416 25057
intro 25058
dne 25059
mp 24918 2416 25060
intro 25061
gen 25062
mp 136 2416 25063
intro 25064
dne 25065
intro 25066
intro 25067
gen 25068
gen 25069
gen 25070
gen 25071
mp 150 24913 25072
intro 25073
= 13985 17
spec 21281 8 2416
+ 297 18
= 25077 1
= 25077 13
= 1 11308
subst 25080 11440 117 2416 11447
subst 4877 117 11440 25081 4935
+ 1 20604
+ 11308 5
= 1 25084
= 25084 1
+ 11633 5
= 25087 1
+ 5 8902
spec 32 132 13834
+ 17 1329
= 25091 25
spec 13741 1 13742
refl 13986
law 25094
subst 25092 133 8902 25093 25095
+ 17 11357
= 20717 25097
spec 13466 132 13467
spec 25098 1 25099
subst 25088 13986 25089 25096 25100
subst 25088 25089 25083 25090 25101
= 25084 13
spec 13741 5 13742
refl 14275
law 25105
subst 25103 11440 20604 25104 25106
subst 25086 24602 25083 25102 25107
subst 25085 14275 25083 25108 25106
+ 132 13
+ 297 13518
= 25111 1
+ 5 11308
= 25113 8
refl 24980
law 25115
subst 25114 11440 20604 25104 25116
spec 23019 1 23020
spec 13976 5 25118
subst 25112 24980 25083 25117 25119
= 25077 11357
refl 13985
law 25122
subst 25121 8 13 13776 25123
subst 25078 25110 25083 25120 25124
subst 25078 25083 14275 25109 25125
subst 25079 11440 117 25082 25126
subst 25078 118 17 24660 25127
mp 25075 25076 25128
intro 25129
mp 21283 2416 25130
intro 25131
gen 25132
mp 121 2416 25133
intro 25134
dne 25135
mp 13036 2416 25136
intro 25137
gen 25138
mp 121 2416 25139
intro 25140
dne 25141
intro 25142
intro 25143
gen 25144
gen 25145
gen 25146
mp 131 25074 25147
intro 25148
spec 111 0 2416
= 16125 1
subst 25151 5 1 2416 16129
mp 5194 25150 25152
intro 25153
intro 25154
gen 25155
gen 25156
mp 116 25149 25157
intro 25158
= 16150 198
spec 105 51 2416
= 1 6
subst 25162 198 358 16166 24409
subst 16154 358 198 25163 16152
mp 25160 25161 25164
intro 25165
gen 25166
mp 108 25159 25167
intro 25168
spec 100 1 2416
mp 3 25170 21520
intro 25171
gen 25172
mp 103 25169 25173
intro 25174
= 5184 1
spec 95 0 2416
mp 25176 25177 5200
intro 25178
gen 25179
mp 98 25175 25180
intro 25181
* 1 0
= 25183 0
spec 90 0 2416
mul0 1
law 25186
mp 25184 25185 25187
intro 25188
gen 25189
mp 93 25182 25190
intro 25191
* 69 198
* 17 226
= 25193 25194
imp 84 25195
all 25196
* 59 0
* 5 25183
= 25198 25199
ind 84
* 69 0
= 25202 1
= 19841 70
= 1 19837
refl 25183
law 25206
subst 25205 25183 0 25187 25207
refl 19837
law 25209
subst 25204 0 25183 25208 25210
= 1 19841
subst 25212 19837 0 19849 25210
subst 5861 19837 25199 25211 25213
mul0 59
law 25215
subst 25203 0 25199 25214 25216
mp 25200 25201 25217
* 495 6
= 25219 1
+ 82 69
* 495 5
+ 25222 495
= 25223 1
+ 83 69
+ 16830 495
= 25226 1
+ 59 5
* 17 25228
+ 69 17
* 117 25230
= 25231 258
= 1 23991
mulS 5 1
law 25234
refl 226
law 25236
subst 25233 226 25228 25235 25237
refl 25229
law 25239
subst 25232 25228 226 25238 25240
= 1 25231
* 117 393
+ 16830 258
= 25243 25244
spec 14408 59 14409
spec 25245 5 25246
subst 25242 25229 25225 25247 25240
subst 25227 25229 25194 25241 25248
= 25223 15912
refl 25221
law 25251
subst 25250 82 83 2416 25252
subst 25224 25225 25194 25249 25253
mulS 69 1
law 25255
subst 25220 25221 25194 25254 25256
intro 25257
gen 25258
mp 25197 25218 25259
gen 25260
gen 25261
mp 87 25192 25262
intro 25263
* 638 5
= 25265 1
* 1 18
* 5 638
= 25268 1
+ 7805 64
+ 14188 2500
= 25271 1
+ 70 64
+ 153 2500
= 25274 21167
spec 66 1 2416
spec 65 5 25276
refl 25273
law 25278
subst 25275 64 59 25277 25279
= 25271 24070
spec 65 17 25276
refl 25270
law 25283
subst 25281 7805 70 25282 25284
subst 25272 25273 77 25280 25285
* 5 118
+ 14188 59
= 25287 25288
spec 73 17 13614
spec 25289 5 25290
subst 25269 25270 77 25286 25291
* 638 1
* 1 638
= 25293 25294
spec 66 18 2416
spec 25295 1 25296
subst 25266 25267 77 25292 25297
gen 25298
gen 25299
gen 25300
mp 81 25264 25301
intro 25302
* 17 24195
+ 69 225
= 25304 25305
imp 72 25306
all 25307
* 5 5184
+ 59 19837
= 25309 25310
ind 72
* 17 5193
= 25313 1
= 69 1
+ 59 0
+ 69 0
= 25317 393
refl 25316
law 25319
subst 25318 0 19837 25213 25320
= 1 25317
add0 59
law 25323
subst 25322 25316 59 25324 25320
subst 25315 25316 25310 25321 25325
= 25313 70
refl 25309
law 25328
subst 25327 5184 1 5200 25329
subst 25314 59 25310 25326 25330
mp 25311 25312 25331
* 117 24210
= 25333 1
* 17 9
* 117 24208
= 25336 1
+ 68 17
* 117 18
+ 25339 117
= 25340 1
+ 71 17
+ 495 153
+ 25343 117
= 25344 1
+ 70 17
+ 69 25346
+ 153 117
+ 495 25348
= 25349 496
mulS 17 1
law 25351
subst 23912 225 25346 25352 23914
refl 25347
law 25354
subst 25350 25346 225 25353 25355
+ 25343 1
+ 495 21167
= 25357 25358
+ 21564 1
+ 553 8
= 25360 25361
all 25362
spec 23 69 2416
spec 25363 70 25364
spec 25359 17 25365
subst 25345 25347 25305 25356 25366
= 25340 11636
refl 25338
law 25369
subst 25368 68 71 2416 25370
subst 25341 25342 25305 25367 25371
mulS 17 8
law 25373
subst 25337 25338 25305 25372 25374
= 25333 258
refl 25304
law 25377
subst 25376 24195 9 24213 25378
subst 25334 25335 25305 25375 25379
intro 25380
gen 25381
mp 25308 25332 25382
gen 25383
gen 25384
mp 75 25303 25385
intro 25386
= 226 17680
imp 65 25388
all 25389
= 25183 48
ind 65
= 19837 1
subst 25393 0 48 5734 25187
mp 25391 25392 25394
= 23991 1
= 25230 1
+ 64 5
= 1 10771
spec 62 1 2416
spec 61 5 25400
refl 17680
law 25402
subst 25399 17680 25398 25401 25403
= 25230 42
refl 25228
law 25406
subst 25405 59 64 2416 25407
subst 25397 25398 17680 25404 25408
subst 25396 25228 17680 25409 25235
intro 25410
gen 25411
mp 25390 25395 25412
gen 25413
mp 67 25387 25414
intro 25415
* 6 198
+ 226 198
= 25417 25418
imp 61 25419
all 25420
+ 25183 0
= 22666 25422
ind 61
= 22670 1
= 1 19838
add0 25183
law 25427
refl 25422
law 25429
subst 25426 25422 25183 25428 25430
subst 5861 25183 25422 25431 25208
subst 25425 0 25422 25432 22674
mp 25423 25424 25433
* 173 6
= 25435 1
+ 966 173
= 25437 1
+ 60 6
+ 69 5
+ 25440 173
= 25441 1
+ 60 5
s 25443
+ 25440 17
s 25445
= 25446 1
+ 25228 1
s 25448
+ 25230 5
s 25450
= 25451 1
+ 25228 198
+ 25230 6
= 25454 24433
refl 25453
law 25456
subst 25455 25228 226 25238 25457
= 1 25454
addS 25228 1
law 25460
subst 25459 25453 25449 25461 25457
subst 25452 25453 25418 25458 25462
= 25446 198
+ 25440 1
+ 393 5
= 25465 25466
+ 1299 1
+ 496 5
= 25468 25469
all 25470
spec 29 59 2416
spec 25471 1 25472
spec 25467 5 25473
refl 25444
law 25475
subst 25464 25443 25448 25474 25476
subst 25447 25449 25418 25463 25477
addS 60 5
law 25479
subst 25442 25444 25418 25478 25480
= 25437 24437
subst 25482 58 60 2416 22791
subst 25438 25439 25418 25481 25483
mulS 6 1
law 25485
subst 25436 22789 25418 25484 25486
intro 25487
gen 25488
mp 25421 25434 25489
gen 25490
mp 63 25416 25491
intro 25492
* 51 198
= 25494 198
imp 56 25495
all 25496
* 51 0
= 25498 0
ind 56
mul0 51
law 25501
mp 25499 25500 25502
* 51 6
= 25504 1
+ 55 51
+ 931 51
= 25507 1
+ 55 0
s 25509
+ 931 0
s 25511
= 25512 1
s 55
= 932 198
refl 25514
law 25516
subst 25515 55 1 2416 25517
= 25512 198
add0 55
law 25520
refl 25510
law 25522
subst 25519 25509 55 25521 25523
subst 25513 25514 198 25518 25524
addS 55 0
law 25526
subst 25508 25510 198 25525 25527
mulS 51 1
law 25529
subst 25505 25506 198 25528 25530
intro 25531
gen 25532
mp 25497 25503 25533
mp 57 25493 25534
intro 25535
= 13560 1
+ 25183 1
+ 19837 5
= 25539 1
= 25539 13
refl 25538
law 25542
subst 25541 25183 0 25187 25543
subst 25540 2 1 21520 25544
mulS 1 0
law 25546
subst 25537 25538 1 25545 25547
gen 25548
mp 54 25536 25549
intro 25550
* 0 198
= 25552 0
imp 49 25553
all 25554
* 0 0
= 25556 0
ind 49
mul0 0
law 25559
mp 25557 25558 25560
* 0 6
= 25562 1
+ 48 0
+ 695 0
= 25565 1
add0 48
law 25567
subst 25566 48 0 2416 25568
mulS 0 1
law 25570
subst 25563 25564 0 25569 25571
intro 25572
gen 25573
mp 25555 25561 25574
mp 50 25551 25575
intro 25576
= 118 25
imp 25578 9324
= 133 8
imp 25580 19939
all 25581
spec 40 17 2416
spec 25582 5 25583
spec 25579 1 25584
= 665 1
spec 14 5 16151
subst 25586 13 8 25587 2416
subst 20903 42 8 25588 20633
mp 36 25585 25589
intro 25590
gen 25591
gen 25592
gen 25593
mp 47 25577 25594
intro 25595
+ 17 198
= 25597 24195
imp 25598 37
imp 38 25599
all 25600
= 5193 5184
imp 25602 109
ind 38
subst 25151 5184 1 5200 2416
subst 569 5193 1 25605 21015
intro 25606
mp 25603 25604 25607
= 24477 9
inj 25 8
law 25610
+ 117 6
= 25612 1
subst 25613 24195 9 24213 2416
= 1 25612
addS 17 1
law 25616
refl 25597
law 25618
subst 25615 25597 24477 25617 25619
subst 24480 25597 9 25614 25620
mp 25609 25611 25621
mp 36 2416 25622
intro 25623
intro 25624
gen 25625
mp 25601 25608 25626
gen 25627
gen 25628
mp 41 25596 25629
intro 25630
+ 117 18
= 25632 1
+ 638 5
= 25634 1
+ 13518 1
= 655 14253
spec 13466 17 13467
spec 25637 1 25638
= 25634 13
refl 19
law 25641
subst 25640 18 13518 20682 25642
subst 25635 25636 31 25639 25643
= 1 25634
= 2187 14252
spec 14277 5 14278
spec 25646 1 25647
subst 25645 19 20 25648 25642
subst 25633 19 31 25644 25649
gen 25650
gen 25651
gen 25652
mp 35 25631 25653
intro 25654
+ 17 13
+ 140 17
= 1 25657
spec 14277 1 14278
spec 13465 5 25659
refl 26
law 25661
subst 25658 26 25656 25660 25662
= 25632 118
refl 20
law 25665
subst 25664 8 13 13776 25666
subst 25633 25656 26 25663 25667
subst 25635 20 26 25668 25648
gen 25669
gen 25670
gen 25671
mp 30 25655 25672
intro 25673
+ 18 198
+ 17 24195
= 25675 25676
imp 21 25677
all 25678
+ 8 0
+ 5 5184
= 25680 25681
ind 21
+ 18 0
= 25684 1
= 18 25
= 1 5193
refl 5184
law 25688
subst 25687 5184 1 5200 25689
subst 25686 1 5184 25690 21017
add0 8
law 25692
subst 25685 8 25681 25691 25693
mp 25682 25683 25694
+ 638 6
= 25696 1
s 19
s 25634
= 25699 1
s 20
s 25632
= 25702 1
+ 17 9
+ 117 24208
= 25705 118
refl 25704
law 25707
subst 25706 9 24195 24216 25708
= 1 25705
addS 17 8
law 25711
subst 25710 25704 25701 25712 25708
subst 25703 25704 25676 25709 25713
= 25699 198
refl 25698
law 25716
subst 25715 19 20 2416 25717
subst 25700 25701 25676 25714 25718
addS 18 1
law 25720
subst 25697 25698 25676 25719 25721
intro 25722
gen 25723
mp 25679 25695 25724
gen 25725
gen 25726
mp 24 25674 25727
intro 25728
= 24195 16094
imp 14 25730
all 25731
= 5184 2
ind 14
= 1 23533
refl 2
law 25736
subst 25735 2 1 21520 25737
subst 5194 1 2 25738 5200
mp 25733 25734 25739
s 13
= 1 16097
spec 11 1 2416
spec 10 5 25743
subst 25742 16094 25741 25744 16168
= 24208 198
refl 9
law 25747
subst 25746 8 13 2416 25748
subst 24209 25741 16094 25745 25749
subst 24445 9 16094 25750 24213
intro 25751
gen 25752
mp 25732 25740 25753
gen 25754
mp 16 25729 25755
intro 25756
+ 6 198
s 24195
= 25758 25759
imp 10 25760
all 25761
+ 198 0
= 25763 16155
ind 10
+ 6 0
= 25766 1
subst 24387 1 5184 25690 24409
add0 198
law 25769
subst 25767 198 16155 25768 25770
mp 25764 25765 25771
+ 173 6
= 25773 1
s 7
s 16100
= 25776 1
s 9
s 24208
= 25779 198
refl 25778
law 25781
subst 25780 9 24195 24216 25782
= 25776 198
refl 25775
law 25785
subst 25784 7 9 2416 25786
subst 25777 25778 25759 25783 25787
addS 6 1
law 25789
subst 25774 25775 25759 25788 25790
intro 25791
gen 25792
mp 25762 25772 25793
gen 25794
mp 12 25757 25795
intro 25796
+ 0 198
= 25798 198
imp 3 25799
all 25800
= 19844 0
ind 3
mp 25802 25803 19846
+ 0 6
= 25805 1
s 2
s 23533
= 25808 198
refl 25807
law 25810
subst 25809 2 1 2416 25811
addS 0 1
law 25813
subst 25806 25807 198 25812 25814
intro 25815
gen 25816
mp 25801 25804 25817
mp 4 25797 25818"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∀ n7 : Nat, ((n1 = (n7 + n7)) → False)) → False) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n4) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ n0) + n10) = (n1 + n2)) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, ((((n1 + n2) + n10) = n0) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((n1 + n2) + n10) = n0) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (n1 + n2)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (n1 + n2)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (n1 + n2)) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n10 : Nat, (((n1 + n2) = (n10 + n10)) → False)) → False) → (n7 = n9)) → (((((∀ n10 : Nat, (((n1 + n2) = (n10 + n10)) → False)) → False) → False) → (n7 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ (n1 + n2)) + n9) = n1) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = (n1 + n2)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = (n1 + n2)) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (n1 + n2)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n5 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n3) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n8 : Nat, ((n2 = (n8 + n8)) → False)) → False) → False) → (n6 = n7)) → ((((∀ n8 : Nat, ((n2 = (n8 + n8)) → False)) → False) → (n6 = 0)) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n4 * n6)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (n1 = (n7 + n7))) → False) → ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n3 = 0))) → ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n4) = n8))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ n0) + n10) = (n1 + n2))) → (n9 = 0)) ∧ ((∃ n10 : Nat, (((n1 + n2) + n10) = n0)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((n1 + n2) + n10) = n0) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (n1 + n2))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (n1 + n2)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (n1 + n2)) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (((∃ n10 : Nat, ((n1 + n2) = (n10 + n10))) → (n7 = n9)) ∧ (((∃ n10 : Nat, ((n1 + n2) = (n10 + n10))) → False) → (n7 = 0))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (n1 + n2)) + n9) = n1)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = (n1 + n2))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = (n1 + n2)) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (n1 + n2))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n5 = (n7 * n8)))))) → ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n8) = n3) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ ((((∃ n8 : Nat, (n2 = (n8 + n8))) → False) → (n6 = n7)) ∧ ((∃ n8 : Nat, (n2 = (n8 + n8))) → (n6 = 0))))) → (n5 = (n4 * n6)))))))))))))) :=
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
