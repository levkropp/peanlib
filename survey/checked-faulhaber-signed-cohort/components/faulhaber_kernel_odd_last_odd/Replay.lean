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
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
imp 7 4
s 0
+ 9 1
v n3
= 10 11
imp 12 4
all 13
imp 14 4
z
= 1 16
imp 15 17
+ 11 1
= 19 0
imp 20 4
all 21
imp 22 4
v n6
+ 24 11
v n7
= 25 26
s 16
s 28
+ 29 1
v n1
* 28 31
s 32
= 30 33
imp 34 4
all 35
imp 36 4
v n2
* 1 33
+ 39 28
= 38 40
imp 41 4
all 42
imp 43 4
imp 44 4
imp 37 45
imp 46 4
s 38
+ 48 1
v n12
= 49 50
imp 51 4
all 52
imp 53 4
s 31
+ 55 1
* 48 11
s 57
= 56 58
imp 59 4
all 60
imp 61 4
* 1 58
+ 63 31
= 0 64
imp 65 4
all 66
imp 67 4
imp 68 4
imp 62 69
imp 70 4
* 48 31
s 72
+ 73 1
s 48
* 75 11
s 76
= 74 77
imp 78 4
all 79
imp 80 4
* 1 77
+ 82 72
= 0 83
imp 84 4
all 85
imp 86 4
imp 87 4
imp 81 88
imp 89 4
imp 71 90
imp 54 91
all 92
all 93
v n5
s 95
+ 96 1
v n10
s 98
* 99 31
s 100
= 97 101
imp 102 4
all 103
imp 104 4
* 1 101
+ 106 95
= 38 107
imp 108 4
all 109
imp 110 4
imp 111 4
imp 105 112
imp 113 4
imp 114 4
imp 94 115
imp 116 4
imp 117 4
imp 47 118
imp 119 4
imp 120 4
all 121
imp 122 4
imp 123 4
all 124
imp 125 4
v n11
= 49 127
imp 128 4
all 129
imp 130 4
imp 131 91
all 132
all 133
v n9
s 135
* 136 31
s 137
= 10 138
imp 139 4
all 140
imp 141 4
* 1 138
+ 143 0
= 38 144
imp 145 4
all 146
imp 147 4
imp 148 4
imp 142 149
imp 150 4
imp 151 4
imp 134 152
imp 153 4
imp 154 4
imp 47 155
imp 156 4
imp 157 4
all 158
imp 159 4
imp 160 4
all 161
imp 162 4
v n8
= 49 164
imp 165 4
all 166
imp 167 4
imp 168 91
all 169
all 170
s 11
+ 172 1
s 24
* 174 31
s 175
= 173 176
imp 177 4
all 178
imp 179 4
* 1 176
+ 181 11
= 38 182
imp 183 4
all 184
imp 185 4
imp 186 4
imp 180 187
imp 188 4
imp 189 4
imp 171 190
imp 191 4
imp 192 4
imp 47 193
imp 194 4
imp 195 4
all 196
imp 197 4
imp 198 4
all 199
imp 200 4
* 31 1
* 202 0
= 203 38
imp 204 4
imp 201 205
imp 206 4
imp 207 4
imp 163 208
imp 209 4
imp 210 4
imp 126 211
imp 212 4
imp 213 4
imp 27 214
imp 215 4
imp 216 4
all 217
imp 218 4
imp 219 4
all 220
imp 221 4
imp 222 4
all 223
imp 224 4
imp 225 4
all 226
imp 227 4
imp 23 228
imp 229 4
imp 18 230
imp 231 4
s 26
+ 233 1
= 234 26
imp 235 4
all 236
imp 237 4
imp 238 17
+ 26 1
= 240 26
imp 241 4
all 242
imp 243 4
+ 98 11
= 245 98
v n15
= 49 247
imp 248 4
all 249
imp 250 4
imp 251 91
all 252
all 253
v n13
s 255
* 256 31
s 257
= 97 258
imp 259 4
all 260
imp 261 4
* 1 258
+ 263 95
= 38 264
imp 265 4
all 266
imp 267 4
imp 268 4
imp 262 269
imp 270 4
imp 271 4
imp 254 272
imp 273 4
imp 274 4
imp 47 275
imp 276 4
imp 277 4
all 278
imp 279 4
imp 280 4
all 281
imp 282 4
= 10 258
imp 284 4
all 285
imp 286 4
+ 263 0
= 38 288
imp 289 4
all 290
imp 291 4
imp 292 4
imp 287 293
imp 294 4
imp 295 4
imp 254 296
imp 297 4
imp 298 4
imp 47 299
imp 300 4
imp 301 4
all 302
imp 303 4
imp 304 4
all 305
imp 306 4
imp 307 208
imp 308 4
imp 309 4
imp 283 310
imp 311 4
imp 312 4
imp 246 313
imp 314 4
imp 315 4
all 316
imp 317 4
imp 318 4
all 319
imp 320 4
imp 321 4
all 322
imp 323 4
imp 324 4
all 325
imp 326 4
imp 244 327
imp 328 4
imp 239 329
imp 330 4
= 26 2
imp 332 4
all 333
imp 334 4
imp 335 4
= 38 1
imp 336 337
= 38 16
imp 335 339
imp 340 4
imp 338 341
imp 342 4
imp 343 4
imp 331 344
imp 345 4
imp 346 4
all 347
imp 348 4
+ 174 1
= 350 95
imp 351 4
all 352
imp 353 4
imp 354 17
+ 95 1
= 356 24
imp 357 4
all 358
imp 359 4
+ 164 11
= 361 135
v n14
= 49 363
imp 364 4
all 365
imp 366 4
imp 367 91
all 368
all 369
s 50
* 371 31
s 372
= 97 373
imp 374 4
all 375
imp 376 4
* 1 373
+ 378 95
= 38 379
imp 380 4
all 381
imp 382 4
imp 383 4
imp 377 384
imp 385 4
imp 386 4
imp 370 387
imp 388 4
imp 389 4
imp 47 390
imp 391 4
imp 392 4
all 393
imp 394 4
imp 395 4
all 396
imp 397 4
= 49 255
imp 399 4
all 400
imp 401 4
imp 402 91
all 403
all 404
s 127
* 406 31
s 407
= 10 408
imp 409 4
all 410
imp 411 4
* 1 408
+ 413 0
= 38 414
imp 415 4
all 416
imp 417 4
imp 418 4
imp 412 419
imp 420 4
imp 421 4
imp 405 422
imp 423 4
imp 424 4
imp 47 425
imp 426 4
imp 427 4
all 428
imp 429 4
imp 430 4
all 431
imp 432 4
imp 433 208
imp 434 4
imp 435 4
imp 398 436
imp 437 4
imp 438 4
imp 362 439
imp 440 4
imp 441 4
all 442
imp 443 4
imp 444 4
all 445
imp 446 4
imp 447 4
all 448
imp 449 4
imp 450 4
all 451
imp 452 4
imp 360 453
imp 454 4
imp 355 455
imp 456 4
= 11 202
imp 458 4
imp 457 459
imp 460 4
imp 461 4
imp 349 462
imp 463 4
imp 464 4
all 465
imp 466 4
imp 467 4
all 468
imp 469 4
= 31 1
imp 470 471
imp 232 472
imp 8 473
all 474
all 475
all 476
all 477"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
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
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
= 51 0
imp 180 1446
+ 127 112
= 1448 127
= 169 798
imp 1450 89
all 1451
imp 1452 89
imp 1453 297
all 1454
all 1455
* 1022 5
s 1457
= 1046 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 446
= 17 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
imp 1471 89
imp 1456 1472
imp 1473 89
imp 1474 89
imp 258 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
= 637 1458
imp 1484 89
all 1485
imp 1486 89
+ 1463 127
= 17 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
imp 1495 89
imp 1456 1496
imp 1497 89
imp 1498 89
imp 258 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
* 59 51
= 1508 17
imp 1509 89
imp 1146 1510
imp 1511 89
imp 1512 89
imp 1507 1513
imp 1514 89
imp 1515 89
imp 1483 1516
imp 1517 89
imp 1518 89
imp 1449 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 92 1533
imp 1534 89
imp 1447 1535
imp 1536 89
all 1537
= 169 17
imp 1539 89
all 1540
imp 1541 89
imp 1542 191
= 25 17
imp 1544 89
all 1545
imp 1546 89
= 1177 446
= 1046 1224
imp 1549 89
all 1550
imp 1551 89
+ 1229 446
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 1560 89
imp 1221 1561
imp 1562 89
imp 1563 89
imp 258 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 1275
imp 1573 89
imp 1574 89
imp 1548 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1547 1589
imp 1590 89
imp 1543 1591
imp 1592 89
imp 1593 918
all 1594
all 1595
= 1023 597
imp 1597 89
all 1598
imp 1599 89
imp 1600 191
+ 597 1
= 1602 597
imp 1603 89
all 1604
imp 1605 89
+ 1036 112
= 1607 1036
= 637 1050
imp 1609 89
all 1610
imp 1611 89
+ 1055 127
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1619 89
imp 1620 89
imp 1045 1621
imp 1622 89
imp 1623 89
imp 258 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 1272
imp 1633 89
imp 1634 89
imp 1075 1635
imp 1636 89
imp 1637 89
imp 1608 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1606 1652
imp 1653 89
imp 1601 1654
imp 1655 89
+ 1 1
= 597 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
= 17 1
imp 1662 1663
= 17 0
imp 1661 1665
imp 1666 89
imp 1664 1667
imp 1668 89
imp 1669 89
imp 1656 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
+ 848 1
= 1676 446
imp 1677 89
all 1678
imp 1679 89
imp 1680 191
+ 446 1
= 1682 590
imp 1683 89
all 1684
imp 1685 89
+ 765 112
= 1687 798
= 1046 1087
imp 1689 89
all 1690
imp 1691 89
+ 1092 446
= 17 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 1700 89
imp 1083 1701
imp 1702 89
imp 1703 89
imp 258 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
= 169 1047
imp 1713 89
all 1714
imp 1715 89
imp 1716 297
all 1717
all 1718
s 1179
* 1720 5
s 1721
= 637 1722
imp 1723 89
all 1724
imp 1725 89
* 1 1722
+ 1727 127
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1726 1733
imp 1734 89
imp 1735 89
imp 1719 1736
imp 1737 89
imp 1738 89
imp 258 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 1272
imp 1748 89
imp 1749 89
imp 1712 1750
imp 1751 89
imp 1752 89
imp 1688 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1686 1767
imp 1768 89
imp 1681 1769
imp 1770 89
= 112 59
imp 1772 89
imp 1771 1773
imp 1774 89
imp 1775 89
imp 1675 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
hyp
= 112 17
= 127 112
= 446 1
* 1 17
= 1788 127
= 1 112
= 112 1
+ 1222 1
= 1792 765
imp 1793 89
all 1794
imp 1795 89
imp 1796 191
+ 765 1
= 1798 765
imp 1799 89
all 1800
imp 1801 89
+ 1179 112
= 1803 1179
v n16
= 169 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 297
all 1810
all 1811
s 1076
* 1813 5
s 1814
= 1046 1815
imp 1816 89
all 1817
imp 1818 89
* 1 1815
+ 1820 446
= 17 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1819 1826
imp 1827 89
imp 1828 89
imp 1812 1829
imp 1830 89
imp 1831 89
imp 258 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
= 637 1815
imp 1841 89
all 1842
imp 1843 89
+ 1820 127
= 17 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1844 1850
imp 1851 89
imp 1852 89
imp 1812 1853
imp 1854 89
imp 1855 89
imp 258 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 1272
imp 1865 89
imp 1866 89
imp 1840 1867
imp 1868 89
imp 1869 89
imp 1804 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1802 1884
imp 1885 89
imp 1797 1886
imp 1887 89
imp 1888 918
spec 1595 590 1784
spec 1889 1 1890
mp 1656 1891 1784
mp 1662 1784 1784
subst 1791 1 51 1892 1893
refl 17
law 1895
subst 1790 17 51 1894 1896
= 55 127
= 1 17
= 112 0
imp 1027 1900
* 59 597
= 1902 17
imp 1903 89
imp 1146 1904
imp 1905 89
imp 1906 89
imp 1112 1907
imp 1908 89
imp 1909 89
imp 1075 1910
imp 1911 89
imp 1912 89
imp 1037 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1034 1927
imp 1928 89
imp 1901 1929
imp 1930 89
imp 1027 1306
imp 1112 1378
imp 1933 89
imp 1934 89
imp 1075 1935
imp 1936 89
imp 1937 89
imp 1037 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1034 1952
imp 1953 89
imp 1932 1954
imp 1955 89
= 1792 597
imp 1957 89
all 1958
imp 1959 89
imp 1960 1665
= 1602 765
imp 1962 89
all 1963
imp 1964 89
= 1607 1179
* 59 590
= 1967 17
imp 1968 89
imp 1146 1969
imp 1970 89
imp 1971 89
imp 1632 1972
imp 1973 89
imp 1974 89
imp 1840 1975
imp 1976 89
imp 1977 89
imp 1966 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1965 1992
imp 1993 89
imp 1961 1994
imp 1995 89
imp 1960 191
imp 1840 1635
imp 1998 89
imp 1999 89
imp 1966 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 1965 2014
imp 2015 89
imp 1997 2016
imp 2017 89
imp 2018 1663
imp 1996 2019
+ 1187 1
= 2021 765
imp 2022 89
all 2023
imp 2024 89
imp 2025 1306
= 1798 798
imp 2027 89
all 2028
imp 2029 89
= 1803 1084
v n17
= 169 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 297
all 2037
all 2038
s 1038
* 2040 5
s 2041
= 1046 2042
imp 2043 89
all 2044
imp 2045 89
* 1 2042
+ 2047 446
= 17 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
imp 2055 89
imp 2039 2056
imp 2057 89
imp 2058 89
imp 258 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 1864 1378
imp 2068 89
imp 2069 89
imp 2067 2070
imp 2071 89
imp 2072 89
imp 2031 2073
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
imp 2084 89
all 2085
imp 2086 89
imp 2030 2087
imp 2088 89
imp 2026 2089
imp 2090 89
imp 2025 191
imp 2067 1867
imp 2093 89
imp 2094 89
imp 2031 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2030 2109
imp 2110 89
imp 2092 2111
imp 2112 89
imp 2113 104
imp 2091 2114
all 2115
+ 1321 1
= 2117 112
imp 2118 89
all 2119
imp 2120 89
imp 2121 1306
= 113 1036
imp 2123 89
all 2124
imp 2125 89
= 1312 1047
v n18
= 169 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 297
all 2133
all 2134
s 1805
* 2136 5
s 2137
= 1046 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 446
= 17 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
imp 2151 89
imp 2135 2152
imp 2153 89
imp 2154 89
imp 258 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 1381
imp 2164 89
imp 2165 89
imp 2127 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2126 2180
imp 2181 89
imp 2122 2182
imp 2183 89
imp 2121 191
imp 2163 1406
imp 2186 89
imp 2187 89
imp 2127 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2126 2202
imp 2203 89
imp 2185 2204
imp 2205 89
imp 2206 104
imp 2184 2207
all 2208
all 2209
spec 1432 590 1784
spec 2210 446 2211
spec 2116 5 2212
spec 2020 112 2213
mp 1956 2214 1784
mp 1931 2215 1784
refl 5
law 2217
subst 1899 5 112 2216 2218
spec 56 112 1784
subst 1898 112 5 2219 2220
subst 1789 51 17 1897 2221
subst 1787 69 112 2222 1784
intro 2223
mp 1666 1784 1784
intro 2225
intro 2226
mp 1668 1784 2227
intro 2228
dne 2229
mp 1666 2224 2230
intro 2231
mp 1664 1784 1784
intro 2233
intro 2234
mp 1668 1784 2235
intro 2236
dne 2237
mp 1664 2232 2238
intro 2239
mp 1669 1784 1784
intro 2241
intro 2242
mp 1671 1784 2243
intro 2244
dne 2245
mp 1669 2240 2246
intro 2247
mp 1656 1784 1784
intro 2249
intro 2250
mp 1671 1784 2251
intro 2252
dne 2253
mp 1656 2248 2254
intro 2255
mp 1672 2256 1784
mp 1786 1784 2257
intro 2258
gen 2259
mp 1674 1784 2260
intro 2261
dne 2262
intro 2263
mp 1772 1784 1784
intro 2265
intro 2266
mp 1774 1784 2267
intro 2268
dne 2269
mp 1772 2264 2270
intro 2271
mp 1771 1784 1784
intro 2273
intro 2274
mp 1774 1784 2275
intro 2276
dne 2277
mp 1771 2272 2278
intro 2279
mp 1775 1784 1784
intro 2281
intro 2282
mp 1777 1784 2283
intro 2284
dne 2285
mp 1775 2280 2286
intro 2287
mp 1675 1784 1784
intro 2289
intro 2290
mp 1777 1784 2291
intro 2292
dne 2293
mp 1675 2288 2294
intro 2295
mp 1778 2296 1784
mp 1785 1784 2297
intro 2298
gen 2299
mp 1780 1784 2300
intro 2301
dne 2302
mp 37 1784 2303
intro 2304
gen 2305
mp 1783 1784 2306
intro 2307
dne 2308
intro 2309
intro 2310
intro 2311
gen 2312
gen 2313
gen 2314
gen 2315
intro 2316
imp 1542 1446
imp 1249 1513
imp 2319 89
imp 2320 89
imp 1572 2321
imp 2322 89
imp 2323 89
imp 1548 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 1547 2338
imp 2339 89
imp 2318 2340
imp 2341 89
= 740 112
imp 2343 89
all 2344
imp 2345 89
imp 2346 1306
= 113 112
imp 2348 89
all 2349
imp 2350 89
= 1312 590
imp 1214 1381
imp 2353 89
imp 2354 89
imp 2352 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2351 2369
imp 2370 89
imp 2347 2371
imp 2372 89
imp 2346 191
imp 1214 1406
imp 2375 89
imp 2376 89
imp 2352 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2351 2391
imp 2392 89
imp 2374 2393
imp 2394 89
imp 2395 104
imp 2373 2396
= 637 127
imp 2398 89
all 2399
imp 2400 89
imp 2401 1306
= 128 127
imp 2403 89
all 2404
imp 2405 89
+ 597 112
= 2407 597
= 637 1323
imp 2409 89
all 2410
imp 2411 89
+ 1328 127
= 17 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2412 2418
imp 2419 89
imp 2420 89
imp 1320 2421
imp 2422 89
imp 2423 89
imp 258 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 1378
imp 2433 89
imp 2434 89
imp 1348 2435
imp 2436 89
imp 2437 89
imp 2408 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2406 2452
imp 2453 89
imp 2402 2454
imp 2455 89
imp 2401 191
imp 2432 1272
imp 2458 89
imp 2459 89
imp 1348 2460
imp 2461 89
imp 2462 89
imp 2408 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2406 2477
imp 2478 89
imp 2457 2479
imp 2480 89
imp 2481 104
imp 2456 2482
all 2483
= 1046 112
imp 2485 89
all 2486
imp 2487 89
imp 2488 1306
= 113 446
imp 2490 89
all 2491
imp 2492 89
= 1312 765
= 1046 1722
imp 2495 89
all 2496
imp 2497 89
+ 1727 446
= 17 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2498 2504
imp 2505 89
imp 2506 89
imp 1719 2507
imp 2508 89
imp 2509 89
imp 258 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 1381
imp 2519 89
imp 2520 89
imp 2494 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2493 2535
imp 2536 89
imp 2489 2537
imp 2538 89
imp 2488 191
imp 2518 1406
imp 2541 89
imp 2542 89
imp 2494 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2493 2557
imp 2558 89
imp 2540 2559
imp 2560 89
imp 2561 104
imp 2539 2562
all 2563
all 2564
spec 1432 5 1784
spec 2565 5 2566
spec 2484 1 2567
spec 2397 51 2568
mp 1593 2569 1784
spec 1537 5 1784
mp 2342 2570 2571
intro 2572
gen 2573
gen 2574
mp 1596 2317 2575
intro 2576
spec 892 1 1784
* 52 51
= 2579 1
+ 5 0
= 2581 5
+ 17 0
= 2583 17
= 1508 5
imp 2346 1446
imp 1372 1513
imp 2587 89
imp 2588 89
imp 1214 2589
imp 2590 89
imp 2591 89
imp 2352 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2351 2606
imp 2607 89
imp 2586 2608
imp 2609 89
imp 2585 2610
imp 917 2611
imp 1016 2612
imp 1016 2613
imp 2584 2614
+ 112 0
= 2616 112
= 1046 1121
imp 2618 89
all 2619
imp 2620 89
+ 1126 446
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 89
imp 1119 2630
imp 2631 89
imp 2632 89
imp 258 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
= 637 1121
imp 2642 89
all 2643
imp 2644 89
+ 1126 127
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 2653 89
imp 1119 2654
imp 2655 89
imp 2656 89
imp 258 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2401 1446
imp 2432 1513
imp 2667 89
imp 2668 89
imp 1348 2669
imp 2670 89
imp 2671 89
imp 2408 2672
imp 2673 89
imp 2674 89
all 2675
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
imp 2406 2686
imp 2687 89
imp 2666 2688
imp 2689 89
imp 1509 2690
imp 917 2691
imp 2665 2692
imp 2641 2693
imp 2617 2694
all 2695
+ 127 0
= 2697 127
= 1046 446
imp 2699 89
all 2700
imp 2701 89
imp 2702 1446
= 1682 446
imp 2704 89
all 2705
imp 2706 89
= 1687 765
imp 1747 1513
imp 2709 89
imp 2710 89
imp 2518 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2707 2728
imp 2729 89
imp 2703 2730
imp 2731 89
imp 1509 2732
imp 917 2733
imp 1507 2734
imp 1483 2735
imp 2698 2736
all 2737
all 2738
= 1676 590
imp 2740 89
all 2741
imp 2742 89
imp 2743 1446
= 1030 590
imp 2745 89
all 2746
imp 2747 89
= 1035 798
imp 1112 1513
imp 2750 89
imp 2751 89
imp 1712 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2748 2769
imp 2770 89
imp 2744 2771
imp 2772 89
imp 1509 2773
imp 1146 2774
imp 1249 2775
imp 1572 2776
imp 1548 2777
all 2778
all 2779
all 2780
imp 1600 1028
imp 1632 1152
imp 2783 89
imp 2784 89
imp 1075 2785
imp 2786 89
imp 2787 89
imp 1608 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 1606 2802
imp 2803 89
imp 2782 2804
imp 2805 89
imp 1251 2806
imp 1146 2807
imp 1372 2808
imp 1214 2809
imp 2352 2810
all 2811
all 2812
all 2813
all 2814
= 1177 597
= 1792 590
imp 2817 89
all 2818
imp 2819 89
imp 2820 1028
= 1030 765
imp 2822 89
all 2823
imp 2824 89
= 1035 1179
imp 1840 1155
imp 2827 89
imp 2828 89
imp 2826 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2825 2843
imp 2844 89
imp 2821 2845
imp 2846 89
imp 1251 2847
imp 1146 2848
imp 1249 2849
imp 1348 2850
imp 2816 2851
all 2852
all 2853
all 2854
all 2855
all 2856
spec 1444 5 1784
spec 2857 5 2858
spec 2815 51 2859
spec 2781 0 2860
spec 2739 1 2861
spec 2696 1 2862
spec 2615 51 2863
add0 5
law 2865
mp 2582 2864 2866
mp 847 2867 1784
mp 847 2868 1784
mp 312 2869 1784
* 5 51
* 2871 51
= 2872 1
spec 53 1 1784
= 2872 52
refl 2579
law 2876
subst 2875 52 1 2874 2877
subst 2873 52 1 2874 2878
mp 2580 2870 2879
mp 2342 1784 2880
intro 2881
gen 2882
mp 891 2578 2883
intro 2884
dne 2885
gen 2886
mp 1538 2577 2887
intro 2888
spec 181 590 1784
= 1602 5
imp 2891 89
all 2892
imp 2893 89
= 1792 5
imp 2895 89
all 2896
imp 2897 89
imp 2894 2898
imp 1960 2899
= 2021 17
imp 2901 89
all 2902
imp 2903 89
= 2021 5
imp 2905 89
all 2906
imp 2907 89
imp 108 2908
imp 2904 2909
all 2910
spec 125 848 1784
spec 2911 446 2912
spec 2900 590 2913
mp 1027 2914 1784
spec 1032 112 1784
mp 1178 2916 1784
intro 2917
mp 1034 2915 2918
mp 1600 2890 2919
intro 2920
dne 2921
intro 2922
mp 1029 1784 2923
+ 765 590
= 2925 798
= 740 1189
imp 2927 89
all 2928
imp 2929 89
+ 1194 112
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2938 89
imp 1186 2939
imp 2940 89
imp 2941 89
imp 258 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 1904
imp 2951 89
imp 2952 89
imp 1747 2953
imp 2954 89
imp 2955 89
imp 1712 2956
imp 2957 89
imp 2958 89
imp 2926 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
spec 1170 112 1784
+ 597 446
= 2972 765
= 1023 1722
imp 2974 89
all 2975
imp 2976 89
+ 1727 597
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 89
imp 1719 2986
imp 2987 89
imp 2988 89
imp 258 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
= 740 1224
imp 2998 89
all 2999
imp 3000 89
+ 1229 112
= 17 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3001 3007
imp 3008 89
imp 3009 89
imp 1221 3010
imp 3011 89
imp 3012 89
imp 258 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
= 1967 127
imp 3022 89
imp 3021 3023
imp 3024 89
imp 3025 89
imp 2432 3026
imp 3027 89
imp 3028 89
imp 2997 3029
imp 3030 89
imp 3031 89
imp 2973 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
spec 2968 17 1784
+ 590 127
= 3042 597
= 1676 1323
imp 3044 89
all 3045
imp 3046 89
+ 1328 590
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 3055 89
imp 1320 3056
imp 3057 89
imp 3058 89
imp 258 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
= 740 1458
imp 3068 89
all 3069
imp 3070 89
+ 1463 112
= 17 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3078 89
imp 3079 89
imp 1456 3080
imp 3081 89
imp 3082 89
imp 258 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
* 70 446
= 3092 112
imp 3093 89
imp 3091 3094
imp 3095 89
imp 3096 89
imp 1214 3097
imp 3098 89
imp 3099 89
imp 3067 3100
imp 3101 89
imp 3102 89
imp 3043 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
spec 3038 5 1784
spec 3106 1 1784
mp 1178 1784 1784
mp 1214 1784 1784
mp 1249 1784 1784
mp 1146 1784 1784
mp 1251 3114 1784
intro 3115
mp 1271 3113 3116
intro 3117
mp 1274 3112 3118
intro 3119
mp 1277 3111 3120
intro 3121
mp 1280 3110 3122
intro 3123
mp 3108 3109 3124
intro 3125
mp 3040 3041 3126
intro 3127
mp 2970 2971 3128
intro 3129
intro 3130
mp 1173 2924 3131
intro 3132
intro 3133
intro 3134
intro 3135
intro 3136
intro 3137
gen 3138
gen 3139
gen 3140
gen 3141
gen 3142
gen 3143
gen 3144
mp 1445 2889 3145
intro 3146
imp 1305 89
= 1046 5
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
= 8 446
imp 3154 89
all 3155
imp 3156 89
imp 3153 3157
spec 240 112 1784
spec 3158 17 3159
mp 3148 3160 1784
imp 3021 89
all 3162
spec 892 127 1784
imp 1146 89
all 3165
spec 892 17 1784
= 446 127
= 69 193
imp 3169 89
all 3170
= 59 0
imp 3172 89
spec 198 59 1784
= 0 59
= 0 1
imp 3176 89
imp 326 3177
spec 189 0 1784
spec 3178 59 3179
= 313 148
imp 3181 89
all 3182
imp 3183 89
imp 326 3184
imp 571 3185
spec 333 5 1784
spec 3186 1 3187
= 740 1323
imp 3189 89
all 3190
imp 3191 89
+ 1328 112
= 17 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3192 3198
imp 3199 89
imp 3200 89
imp 1320 3201
imp 3202 89
imp 3203 89
imp 258 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 326
spec 991 590 1784
spec 3213 5 3214
mp 1372 3215 1784
mp 322 3188 3216
imp 3091 326
spec 991 112 1784
spec 3218 1 3219
mp 1146 3220 1784
mp 326 3217 3221
mp 330 3180 3222
= 1 69
refl 59
law 3225
subst 3224 59 0 1784 3226
mp 3175 3223 3227
intro 3228
mp 3173 3174 3229
= 590 446
* 590 193
* 446 193
= 3232 3233
* 597 193
= 3235 3232
= 597 590
imp 3236 3237
* 765 193
= 3239 221
= 765 5
imp 3240 3241
all 3242
spec 229 590 1784
spec 3243 446 3244
spec 3238 1 3245
* 597 1
* 590 1
= 3247 3248
* 597 430
= 3250 1
* 69 590
* 446 69
* 430 597
= 3254 1
= 127 1
* 69 446
* 430 590
= 3258 1
* 17 446
* 5 3260
* 590 430
= 1 3262
= 3262 1
* 5 17
* 446 3265
* 17 112
* 590 3267
= 3268 1
* 446 17
* 5 3270
* 590 112
* 17 3272
= 3273 70
* 1 590
= 3248 3275
spec 66 446 1784
spec 3276 17 3277
refl 3271
law 3279
subst 3274 3270 3260 3278 3280
* 5 446
* 3282 17
* 17 590
* 3284 1
* 17 3248
= 3285 3286
* 148 1
* 112 59
= 3288 3289
all 3290
spec 86 5 1784
spec 3291 446 3292
spec 3287 17 3293
* 446 5
* 3295 17
* 590 17
* 3297 112
* 1 112
= 3298 3299
spec 3276 5 3277
refl 3296
law 3302
subst 3300 3295 3282 3301 3303
= 1 3298
* 3297 1
* 590 70
= 3306 3307
* 597 5
* 3309 1
* 597 59
= 3310 3311
all 3312
spec 86 446 1784
spec 3313 5 3314
spec 3308 17 3315
subst 3305 3296 3266 3316 3303
subst 3269 3296 3283 3304 3317
subst 3269 3283 3271 3294 3318
subst 3269 3271 3261 3281 3319
= 3262 3248
= 335 3299
spec 66 17 1784
spec 3322 5 3323
refl 3253
law 3325
subst 3321 69 3265 3324 3326
subst 3264 3266 3261 3320 3327
subst 3263 3253 3261 3328 3326
* 3265 446
* 3267 1
* 17 335
= 3331 3332
spec 3291 17 3292
spec 3333 446 3334
= 3258 3275
refl 3257
law 3337
subst 3336 69 3265 3324 3338
subst 3259 3330 3261 3335 3339
subst 3259 3261 3253 3329 3340
= 1 3258
= 1676 1722
imp 3343 89
all 3344
imp 3345 89
+ 1727 590
= 17 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
imp 3354 89
imp 1719 3355
imp 3356 89
imp 3357 89
imp 258 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
+ 597 127
= 3367 765
= 446 0
imp 2025 3369
* 59 798
= 3371 17
imp 3372 89
imp 1146 3373
imp 3374 89
imp 3375 89
imp 1864 3376
imp 3377 89
imp 3378 89
imp 2067 3379
imp 3380 89
imp 3381 89
imp 2031 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 2030 3396
imp 3397 89
imp 3370 3398
imp 3399 89
= 2117 798
imp 3401 89
all 3402
imp 3403 89
= 590 0
imp 3404 3405
+ 798 1
= 3407 1036
imp 3408 89
all 3409
imp 3410 89
+ 1084 112
= 3412 1047
= 637 2042
imp 3414 89
all 3415
imp 3416 89
+ 2047 127
= 17 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3417 3423
imp 3424 89
imp 3425 89
imp 2039 3426
imp 3427 89
imp 3428 89
imp 258 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
* 59 1036
= 3438 17
imp 3439 89
imp 1146 3440
imp 3441 89
imp 3442 89
imp 3437 3443
imp 3444 89
imp 3445 89
imp 2163 3446
imp 3447 89
imp 3448 89
imp 3413 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3411 3463
imp 3464 89
imp 3406 3465
imp 3466 89
+ 765 446
= 3468 798
= 1023 1087
imp 3470 89
all 3471
imp 3472 89
+ 1092 597
= 17 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3473 3479
imp 3480 89
imp 3481 89
imp 1083 3482
imp 3483 89
imp 3484 89
imp 258 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
* 335 590
= 3494 127
imp 3021 3495
imp 3366 3496
imp 3493 3497
imp 3469 3498
imp 3467 3499
+ 1720 1
= 3501 1036
imp 3502 89
all 3503
imp 3504 89
= 597 0
imp 3505 3506
+ 1036 1
= 3508 1179
imp 3509 89
all 3510
imp 3511 89
+ 1047 112
= 3513 1076
v n19
= 169 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 297
all 3520
all 3521
s 2032
* 3523 5
s 3524
= 1046 3525
imp 3526 89
all 3527
imp 3528 89
* 1 3525
+ 3530 446
= 17 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3529 3536
imp 3537 89
imp 3538 89
imp 3522 3539
imp 3540 89
imp 3541 89
imp 258 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
= 637 2138
imp 3551 89
all 3552
imp 3553 89
+ 2143 127
= 17 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
imp 3562 89
imp 2135 3563
imp 3564 89
imp 3565 89
imp 258 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
* 59 1179
= 3575 17
imp 3576 89
imp 1146 3577
imp 3578 89
imp 3579 89
imp 3574 3580
imp 3581 89
imp 3582 89
imp 3550 3583
imp 3584 89
imp 3585 89
imp 3514 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3512 3600
imp 3601 89
imp 3507 3602
imp 3603 89
+ 798 590
= 3605 1036
= 1792 1050
imp 3607 89
all 3608
imp 3609 89
+ 1055 765
= 17 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3610 3616
imp 3617 89
imp 3618 89
imp 1045 3619
imp 3620 89
imp 3621 89
imp 258 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
= 1902 446
imp 2950 3631
imp 1112 3632
imp 3630 3633
imp 3606 3634
imp 3604 3635
all 3636
+ 1085 1
= 3638 1179
imp 3639 89
all 3640
imp 3641 89
= 765 0
imp 3642 3643
+ 1179 1
= 3645 1084
imp 3646 89
all 3647
imp 3648 89
+ 1076 112
= 3650 1038
v n20
= 169 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 297
all 3657
all 3658
s 2128
* 3660 5
s 3661
= 1046 3662
imp 3663 89
all 3664
imp 3665 89
* 1 3662
+ 3667 446
= 17 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3666 3673
imp 3674 89
imp 3675 89
imp 3659 3676
imp 3677 89
imp 3678 89
imp 258 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
= 637 3525
imp 3688 89
all 3689
imp 3690 89
+ 3530 127
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3691 3697
imp 3698 89
imp 3699 89
imp 3522 3700
imp 3701 89
imp 3702 89
imp 258 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
* 59 1084
= 3712 17
imp 3713 89
imp 1146 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3718 89
imp 3719 89
imp 3687 3720
imp 3721 89
imp 3722 89
imp 3651 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3649 3737
imp 3738 89
imp 3644 3739
imp 3740 89
+ 1036 597
= 3742 1179
imp 3212 1148
imp 1632 3744
imp 1840 3745
imp 3743 3746
imp 3741 3747
all 3748
all 3749
+ 1048 1
= 3751 1084
imp 3752 89
all 3753
imp 3754 89
= 798 0
imp 3755 3756
+ 1084 1
= 3758 1047
imp 3759 89
all 3760
imp 3761 89
+ 1038 112
= 3763 1805
v n21
= 169 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 297
all 3770
all 3771
s 3515
* 3773 5
s 3774
= 1046 3775
imp 3776 89
all 3777
imp 3778 89
* 1 3775
+ 3780 446
= 17 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3779 3786
imp 3787 89
imp 3788 89
imp 3772 3789
imp 3790 89
imp 3791 89
imp 258 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
= 637 3662
imp 3801 89
all 3802
imp 3803 89
+ 3667 127
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3812 89
imp 3659 3813
imp 3814 89
imp 3815 89
imp 258 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
* 59 1047
= 3825 17
imp 3826 89
imp 1146 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
imp 3832 89
imp 3800 3833
imp 3834 89
imp 3835 89
imp 3764 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3762 3850
imp 3851 89
imp 3757 3852
imp 3853 89
imp 1146 3372
imp 1864 3855
imp 2067 3856
imp 2031 3857
imp 3854 3858
all 3859
all 3860
all 3861
+ 1813 1
= 3863 1047
imp 3864 89
all 3865
imp 3866 89
imp 3867 1028
+ 1047 1
= 3869 1076
imp 3870 89
all 3871
imp 3872 89
+ 1805 112
= 3874 2032
v n22
= 169 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 297
all 3881
all 3882
s 3652
* 3884 5
s 3885
= 1046 3886
imp 3887 89
all 3888
imp 3889 89
* 1 3886
+ 3891 446
= 17 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
imp 3899 89
imp 3883 3900
imp 3901 89
imp 3902 89
imp 258 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
= 637 3775
imp 3912 89
all 3913
imp 3914 89
+ 3780 127
= 17 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3915 3921
imp 3922 89
imp 3923 89
imp 3772 3924
imp 3925 89
imp 3926 89
imp 258 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 1152
imp 3936 89
imp 3937 89
imp 3911 3938
imp 3939 89
imp 3940 89
imp 3875 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3873 3955
imp 3956 89
imp 3868 3957
imp 3958 89
imp 3437 1252
imp 2163 3960
imp 3413 3961
imp 3959 3962
all 3963
all 3964
all 3965
all 3966
+ 2040 1
= 3968 590
imp 3969 89
all 3970
imp 3971 89
imp 3972 1028
= 1030 1038
imp 3974 89
all 3975
imp 3976 89
= 1035 2128
v n23
= 169 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 297
all 3984
all 3985
s 3765
* 3987 5
s 3988
= 1046 3989
imp 3990 89
all 3991
imp 3992 89
* 1 3989
+ 3994 446
= 17 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3993 4000
imp 4001 89
imp 4002 89
imp 3986 4003
imp 4004 89
imp 4005 89
imp 258 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 1155
imp 4015 89
imp 4016 89
imp 3978 4017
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
imp 4028 89
all 4029
imp 4030 89
imp 3977 4031
imp 4032 89
imp 3973 4033
imp 4034 89
= 1177 1076
imp 3550 1253
imp 4036 4037
imp 4035 4038
all 4039
all 4040
all 4041
all 4042
all 4043
spec 1262 765 1784
spec 4044 597 4045
spec 3967 446 4046
spec 3862 127 4047
spec 3750 112 4048
spec 3637 17 4049
spec 3500 5 4050
mp 3400 4051 1784
mp 3368 4052 1784
mp 3366 4053 1784
mp 1348 4054 1784
mp 1507 4055 1784
subst 3342 3257 112 4056 3338
subst 3256 3257 3253 3341 4057
imp 2025 3405
imp 1864 3443
imp 4060 89
imp 4061 89
imp 2067 4062
imp 4063 89
imp 4064 89
imp 2031 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 2030 4079
imp 4080 89
imp 4059 4081
imp 4082 89
imp 3404 3506
imp 3437 3580
imp 4085 89
imp 4086 89
imp 2163 4087
imp 4088 89
imp 4089 89
imp 3413 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 3411 4104
imp 4105 89
imp 4084 4106
imp 4107 89
* 335 597
= 4109 127
imp 3021 4110
imp 3366 4111
imp 3493 4112
imp 3469 4113
imp 4108 4114
imp 3505 3643
imp 3574 3717
imp 4117 89
imp 4118 89
imp 3550 4119
imp 4120 89
imp 4121 89
imp 3514 4122
imp 4123 89
imp 4124 89
all 4125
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
imp 3512 4136
imp 4137 89
imp 4116 4138
imp 4139 89
= 1147 446
imp 2950 4141
imp 1112 4142
imp 3630 4143
imp 3606 4144
imp 4140 4145
all 4146
imp 3642 3756
imp 3711 3830
imp 4149 89
imp 4150 89
imp 3687 4151
imp 4152 89
imp 4153 89
imp 3651 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 3649 4168
imp 4169 89
imp 4148 4170
imp 4171 89
imp 3212 3372
imp 1632 4173
imp 1840 4174
imp 3743 4175
imp 4172 4176
all 4177
all 4178
= 1036 0
imp 3755 4180
* 59 1076
= 4182 17
imp 4183 89
imp 1146 4184
imp 4185 89
imp 4186 89
imp 3824 4187
imp 4188 89
imp 4189 89
imp 3800 4190
imp 4191 89
imp 4192 89
imp 3764 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 3762 4207
imp 4208 89
imp 4181 4209
imp 4210 89
imp 1146 3439
imp 1864 4212
imp 2067 4213
imp 2031 4214
imp 4211 4215
all 4216
all 4217
all 4218
spec 3967 590 4046
spec 4219 127 4220
spec 4179 112 4221
spec 4147 17 4222
spec 4115 5 4223
mp 4083 4224 1784
mp 3368 4225 1784
mp 3366 4226 1784
mp 1348 4227 1784
mp 1507 4228 1784
subst 3255 112 3253 4058 4229
* 5 3284
= 1 3254
* 3265 590
spec 3333 590 3334
* 1 597
= 3254 4235
refl 3252
law 4237
subst 4236 69 3265 3324 4238
subst 3255 4233 4231 4234 4239
subst 4232 3252 4231 4240 4238
* 590 3265
* 597 3267
= 4243 1
* 5 3297
* 597 112
* 17 4246
= 4247 70
= 3247 4235
spec 66 590 1784
spec 4249 17 4250
refl 4245
law 4252
subst 4248 3297 3284 4251 4253
* 5 590
* 4255 17
* 17 597
* 4257 1
* 17 3247
= 4258 4259
spec 3291 590 3292
spec 4260 17 4261
* 590 5
* 4263 17
* 597 17
* 4265 112
= 4266 3299
spec 4249 5 4250
refl 4264
law 4269
subst 4267 4263 4255 4268 4270
= 1 4266
* 4265 1
* 597 70
= 4273 4274
* 765 5
* 4276 1
* 765 59
= 4277 4278
all 4279
spec 86 590 1784
spec 4280 5 4281
spec 4275 17 4282
subst 4272 4264 4242 4283 4270
subst 4244 4264 4256 4271 4284
subst 4244 4256 4245 4262 4285
subst 4244 4245 4231 4254 4286
= 3250 3247
* 590 69
refl 4289
law 4290
subst 4288 69 3265 3324 4291
subst 3251 4242 4231 4287 4292
subst 3251 4231 3252 4241 4293
subst 3251 3252 3253 4230 4294
subst 3249 69 193 1784 4295
mp 3234 3246 4296
mp 3231 1784 4297
intro 4298
gen 4299
mp 3171 3230 4300
intro 4301
dne 4302
mp 3168 1784 4303
intro 4304
gen 4305
mp 3166 3167 4306
intro 4307
dne 4308
mp 1786 1784 4309
intro 4310
gen 4311
mp 3163 3164 4312
intro 4313
dne 4314
mp 1785 1784 4315
intro 4316
gen 4317
mp 3163 3164 4318
intro 4319
dne 4320
mp 37 1784 4321
intro 4322
gen 4323
mp 1310 3161 4324
intro 4325
dne 4326
mp 104 1784 4327
intro 4328
= 1 5
= 1046 127
imp 4331 89
all 4332
imp 4333 89
imp 4334 191
= 128 446
imp 4336 89
all 4337
imp 4338 89
= 2407 765
imp 2518 2460
imp 4341 89
imp 4342 89
imp 4340 4343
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
imp 4354 89
all 4355
imp 4356 89
imp 4339 4357
imp 4358 89
imp 4335 4359
imp 4360 89
imp 4361 191
imp 4334 4362
= 1676 17
imp 4364 89
all 4365
imp 4366 89
imp 4367 191
= 25 590
imp 4369 89
all 4370
imp 4371 89
= 1177 798
imp 1712 1275
imp 4374 89
imp 4375 89
imp 4373 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4372 4390
imp 4391 89
imp 4368 4392
imp 4393 89
imp 4394 191
imp 4367 4395
all 4396
spec 1300 112 1784
spec 4397 17 4398
spec 4363 1 4399
mp 1305 4400 1784
mp 1427 4401 1784
refl 1
law 4403
subst 4330 1 0 4402 4404
spec 4363 5 4399
mp 1305 4406 1784
mp 1402 4407 1784
subst 1663 0 1 4405 4408
mp 104 1784 4409
intro 4410
mp 3148 4329 4411
intro 4412
dne 4413
intro 4414
intro 4415
gen 4416
gen 4417
gen 4418
gen 4419
mp 1433 3147 4420
intro 4421
mp 1268 1784 1784
intro 4423
intro 4424
mp 1295 1784 4425
intro 4426
dne 4427
mp 1267 4428 1784
intro 4429
intro 4430
gen 4431
gen 4432
gen 4433
mp 1301 4422 4434
intro 4435
mp 1173 1784 1784
intro 4437
intro 4438
mp 1175 1784 4439
intro 4440
dne 4441
mp 1034 4442 2918
= 3257 112
= 3258 127
* 127 112
* 4446 597
= 4447 446
* 446 127
* 4449 765
= 4450 590
* 590 446
* 4452 798
= 4453 1
= 1 597
= 2021 1050
imp 4456 89
all 4457
imp 4458 89
+ 1055 798
= 17 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4459 4465
imp 4466 89
imp 4467 89
imp 1045 4468
imp 4469 89
imp 4470 89
imp 258 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
= 2117 1815
imp 4480 89
all 4481
imp 4482 89
+ 1820 1036
= 17 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4483 4489
imp 4490 89
imp 4491 89
imp 1812 4492
imp 4493 89
imp 4494 89
imp 258 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
= 740 1815
imp 4504 89
all 4505
imp 4506 89
+ 1820 112
= 17 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4507 4513
imp 4514 89
imp 4515 89
imp 1812 4516
imp 4517 89
imp 4518 89
imp 258 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
= 597 1
imp 4527 4528
imp 4503 4529
= 740 2042
imp 4531 89
all 4532
imp 4533 89
+ 2047 112
= 17 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4534 4540
imp 4541 89
imp 4542 89
imp 2039 4543
imp 4544 89
imp 4545 89
imp 258 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 104
imp 3437 4555
all 4556
spec 1020 1036 1784
spec 4557 590 4558
spec 4530 17 4559
mp 4479 4560 1784
mp 1075 4561 1784
refl 590
law 4563
subst 4455 590 17 4562 4564
* 1 446
* 4566 798
= 4567 112
= 1 590
= 1792 1087
imp 4570 89
all 4571
imp 4572 89
+ 1092 765
= 17 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4573 4579
imp 4580 89
imp 4581 89
imp 1083 4582
imp 4583 89
imp 4584 89
imp 258 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
= 740 1050
imp 4594 89
all 4595
imp 4596 89
+ 1055 112
= 17 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4597 4603
imp 4604 89
imp 4605 89
imp 1045 4606
imp 4607 89
imp 4608 89
imp 258 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
= 590 1
imp 4617 4618
imp 4479 4619
imp 4527 104
imp 1864 4621
all 4622
spec 1020 798 1784
spec 4623 446 4624
spec 4620 5 4625
mp 4593 4626 1784
mp 1112 4627 1784
refl 446
law 4629
subst 4569 446 5 4628 4630
* 70 798
= 4632 112
= 1 446
= 1023 1323
imp 4635 89
all 4636
imp 4637 89
+ 1328 597
= 17 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4638 4644
imp 4645 89
imp 4646 89
imp 1320 4647
imp 4648 89
imp 4649 89
imp 258 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
= 1792 1722
imp 4659 89
all 4660
imp 4661 89
+ 1727 765
= 17 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4662 4668
imp 4669 89
imp 4670 89
imp 1719 4671
imp 4672 89
imp 4673 89
imp 258 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
= 740 1722
imp 4683 89
all 4684
imp 4685 89
+ 1727 112
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4686 4692
imp 4693 89
imp 4694 89
imp 1719 4695
imp 4696 89
imp 4697 89
imp 258 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 1787
imp 4682 4707
= 740 1087
imp 4709 89
all 4710
imp 4711 89
+ 1092 112
= 17 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 89
imp 1083 4721
imp 4722 89
imp 4723 89
imp 258 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 104
imp 1112 4733
all 4734
spec 1020 597 1784
spec 4735 127 4736
spec 4708 1 4737
mp 4658 4738 1784
imp 589 297
all 4740
all 4741
* 380 5
s 4743
= 637 4744
imp 4745 89
all 4746
imp 4747 89
* 1 4744
+ 4749 127
= 17 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4748 4755
imp 4756 89
imp 4757 89
imp 4742 4758
imp 4759 89
imp 4760 89
imp 258 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
+ 798 597
= 1035 4770
+ 1 127
+ 1 765
= 4772 4773
= 127 765
imp 4774 4775
+ 1 446
= 4777 13
= 446 5
imp 4778 4779
all 4780
spec 46 112 1784
spec 4781 597 4782
spec 4776 798 4783
+ 1036 127
= 4785 1
+ 1036 765
= 1 4787
refl 4770
law 4789
subst 4788 4770 1036 1784 4790
subst 4786 1036 4770 4791 1784
mp 4771 4784 4792
subst 4769 112 597 4793 1784
mp 3212 4739 4794
refl 127
law 4796
subst 4634 127 1 4795 4797
subst 4633 1 127 4798 1784
subst 4568 5 446 4631 4799
subst 4454 17 590 4565 4800
intro 4801
mp 1148 1784 1784
intro 4803
intro 4804
mp 1150 1784 4805
intro 4806
dne 4807
mp 1148 4802 4808
intro 4809
intro 3114
intro 4811
mp 1150 1784 4812
intro 4813
dne 4814
mp 1146 4810 4815
intro 4816
mp 1151 1784 1784
intro 4818
intro 4819
mp 1153 1784 4820
intro 4821
dne 4822
mp 1151 4817 4823
intro 4824
mp 1112 1784 1784
intro 4826
intro 4827
mp 1153 1784 4828
intro 4829
dne 4830
mp 1112 4825 4831
intro 4832
mp 1154 1784 1784
intro 4834
intro 4835
mp 1156 1784 4836
intro 4837
dne 4838
mp 1154 4833 4839
intro 4840
mp 1075 1784 1784
intro 4842
intro 4843
mp 1156 1784 4844
intro 4845
dne 4846
mp 1075 4841 4847
intro 4848
mp 1157 1784 1784
intro 4850
intro 4851
mp 1159 1784 4852
intro 4853
dne 4854
mp 1157 4849 4855
intro 4856
mp 1037 1784 1784
intro 4858
intro 4859
mp 1159 1784 4860
intro 4861
dne 4862
mp 1037 4857 4863
intro 4864
mp 1160 4865 1784
mp 4451 1784 4866
intro 4867
gen 4868
mp 1162 1784 4869
intro 4870
dne 4871
mp 4448 1784 4872
intro 4873
gen 4874
mp 1165 1784 4875
intro 4876
dne 4877
mp 4445 1784 4878
intro 4879
gen 4880
mp 1168 1784 4881
intro 4882
dne 4883
mp 4444 1784 4884
intro 4885
gen 4886
mp 1171 4443 4887
intro 4888
dne 4889
intro 4890
intro 4891
intro 4892
intro 4893
intro 4894
gen 4895
gen 4896
gen 4897
gen 4898
gen 4899
gen 4900
gen 4901
mp 1263 4436 4902
intro 4903
= 169 1022
imp 4905 89
all 4906
imp 4907 89
imp 4908 297
all 4909
all 4910
s 638
* 4912 5
s 4913
= 637 4914
imp 4915 89
all 4916
imp 4917 89
* 1 4914
+ 4919 127
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4918 4925
imp 4926 89
imp 4927 89
imp 4911 4928
imp 4929 89
imp 4930 89
imp 258 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
= 740 4914
imp 4940 89
all 4941
imp 4942 89
+ 4919 112
= 17 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4943 4949
imp 4950 89
imp 4951 89
imp 4911 4952
imp 4953 89
imp 4954 89
imp 258 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 104
imp 4939 4964
all 4965
all 4966
imp 1020 4967
all 4968
= 637 245
imp 4970 89
all 4971
imp 4972 89
+ 250 127
= 17 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4973 4979
imp 4980 89
imp 4981 89
imp 300 4982
imp 4983 89
imp 4984 89
imp 258 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 917 104
imp 4993 4994
all 4995
all 4996
ind 1020
spec 919 1 1784
mp 917 4999 1784
subst 4330 1 51 5000 4404
spec 919 5 1784
mp 4993 5002 1784
subst 1663 51 1 5001 5003
intro 5004
intro 5005
gen 5006
gen 5007
mp 4997 4998 5008
= 17 385
imp 5010 89
imp 1146 5011
imp 5012 89
imp 5013 89
all 5014
= 169 1222
imp 5016 89
all 5017
imp 5018 89
imp 5019 297
all 5020
all 5021
s 848
* 5023 5
s 5024
= 740 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 112
= 17 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
imp 5038 89
imp 5022 5039
imp 5040 89
imp 5041 89
imp 258 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
= 5 646
imp 5051 89
imp 3091 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5050 5057
spec 988 17 1784
spec 5058 5 5059
mp 4939 5060 1784
= 17 646
imp 5062 89
imp 3091 5063
imp 5064 89
imp 5065 89
all 5066
= 637 5025
imp 5068 89
all 5069
imp 5070 89
+ 5030 127
= 17 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5071 5077
imp 5078 89
imp 5079 89
imp 5022 5080
imp 5081 89
imp 5082 89
imp 258 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
= 169 1187
imp 5092 89
all 5093
imp 5094 89
imp 5095 297
all 5096
all 5097
s 1022
* 5099 5
s 5100
= 740 5101
imp 5102 89
all 5103
imp 5104 89
* 1 5101
+ 5106 112
= 17 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
imp 5114 89
imp 5098 5115
imp 5116 89
imp 5117 89
imp 258 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
* 638 1
= 5 5127
imp 5128 89
imp 3021 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5126 5134
spec 988 112 1784
spec 5135 5 5136
mp 5091 5137 1784
* 638 17
= 5139 1
mp 5062 1784 1784
intro 5141
intro 5142
mp 5064 1784 5143
intro 5144
dne 5145
subst 1790 17 646 5146 1896
= 5139 5127
imp 3021 1663
imp 1572 5149
imp 2950 104
imp 1372 5151
all 5152
spec 5153 5 1784
spec 5150 1 5154
= 112 643
imp 5156 89
imp 1507 5157
mp 1507 1784 1784
intro 5159
intro 5160
mp 5158 1784 5161
intro 5162
dne 5163
mp 1507 5155 5164
mp 3091 1784 1784
intro 5166
intro 5167
mp 5064 1784 5168
intro 5169
dne 5170
mp 3091 5165 5171
refl 643
law 5173
subst 5148 5 1 5172 5174
subst 5140 646 17 5147 5175
mp 5156 1784 1784
intro 5177
intro 5178
mp 5158 1784 5179
intro 5180
dne 5181
subst 3256 643 17 5176 5182
mp 1785 1784 5183
intro 5184
gen 5185
mp 5067 5138 5186
intro 5187
dne 5188
mp 37 1784 5189
intro 5190
gen 5191
mp 5015 5061 5192
intro 5193
dne 5194
intro 5195
intro 5196
gen 5197
gen 5198
intro 5199
gen 5200
mp 4969 5009 5201
mp 1021 4904 5202
intro 5203
imp 944 326
all 5205
imp 991 5206
all 5207
imp 917 326
all 5209
ind 991
spec 317 0 1784
subst 326 51 1 5001 5212
intro 5213
gen 5214
mp 5210 5211 5215
= 5 385
imp 5217 89
imp 1146 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 4963 5223
spec 988 5 1784
spec 5224 1 5225
mp 944 5226 1784
subst 1899 5 979 1784 2218
= 313 380
imp 5229 89
all 5230
imp 5231 89
= 313 636
imp 5233 89
all 5234
imp 5235 89
= 313 643
imp 5237 89
all 5238
imp 5239 89
imp 326 5240
imp 5236 5241
spec 333 168 1784
spec 5242 1 5243
spec 317 17 1784
mp 5232 5244 5245
imp 1146 326
spec 5247 1 1784
mp 978 5248 1784
mp 326 5246 5249
subst 326 979 5 5228 5250
intro 5251
mp 980 1784 1784
intro 5253
intro 5254
mp 982 1784 5255
intro 5256
dne 5257
mp 980 5252 5258
intro 5259
mp 978 1784 1784
intro 5261
intro 5262
mp 982 1784 5263
intro 5264
dne 5265
mp 978 5260 5266
intro 5267
mp 983 5268 1784
mp 322 1784 5269
intro 5270
gen 5271
mp 985 5227 5272
intro 5273
dne 5274
intro 5275
gen 5276
intro 5277
gen 5278
mp 5208 5216 5279
mp 992 5204 5280
intro 5281
imp 5015 89
= 112 646
imp 5284 89
imp 3091 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
s 5139
= 7 5291
imp 5292 89
all 5293
imp 5294 89
* 1 5291
+ 5296 5
= 112 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5295 5302
imp 5303 89
imp 5304 89
all 5305
= 446 270
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 268 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
all 5316
spec 417 5 1784
spec 5317 1 5318
spec 415 112 5319
= 127 5127
imp 5321 89
imp 3021 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
spec 5325 1 1784
= 127 251
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 249 5333
imp 5334 89
= 590 270
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 268 5340
imp 5341 89
= 590 289
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 287 5347
imp 5348 89
imp 5342 5349
imp 1116 5350
all 5351
all 5352
= 169 1121
imp 5354 89
all 5355
imp 5356 89
+ 1126 17
= 127 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 5357 5363
imp 5364 89
imp 5365 89
imp 5353 5366
imp 5367 89
imp 5368 89
imp 5335 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
spec 3089 17 1784
* 51 17
s 5376
= 243 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 51
= 112 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
* 281 127
s 5391
= 280 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 278
= 446 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
imp 822 5405
imp 948 5406
all 5407
all 5408
imp 5409 5305
imp 5410 89
imp 5411 89
imp 5390 5412
imp 5413 89
spec 5372 5 1784
mp 5390 1784 1784
= 740 1222
imp 5417 89
all 5418
imp 5419 89
= 7 462
imp 5421 89
all 5422
imp 5423 89
* 1 462
+ 5425 5
= 590 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5424 5431
imp 5432 89
+ 4744 1
s 380
* 5435 446
s 5436
= 5434 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 4743
= 590 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
imp 5433 5450
imp 5420 5451
* 281 590
s 5453
= 280 5454
imp 5455 89
all 5456
imp 5457 89
* 1 5454
+ 5459 278
= 597 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5458 5465
imp 5466 89
imp 606 5467
imp 5095 5468
all 5469
spec 5470 5 1784
spec 5452 1 5471
= 1602 1022
imp 5473 89
all 5474
imp 5475 89
= 740 765
imp 5477 89
all 5478
imp 5479 89
= 1798 5
imp 5481 89
all 5482
imp 5483 89
= 740 5
imp 5485 89
all 5486
imp 5487 89
imp 5484 5488
imp 5480 5489
= 637 17
imp 5491 89
all 5492
imp 5493 89
= 637 5
imp 5495 89
all 5496
imp 5497 89
imp 108 5498
imp 5494 5499
all 5500
spec 125 6 1784
spec 5501 590 5502
spec 5490 848 5503
mp 948 5504 1784
spec 102 590 1784
mp 5476 5505 5506
mp 4908 5472 5507
mp 822 5508 1784
intro 5509
intro 5510
gen 5511
gen 5512
mp 5409 1784 5513
mp 5304 5514 1784
intro 5515
mp 5411 5416 5516
intro 5517
mp 5414 5415 5518
intro 5519
mp 5374 5375 5520
intro 5521
mp 3091 1784 5522
+ 953 1
* 4912 17
s 5525
= 5524 5526
imp 5527 89
all 5528
imp 5529 89
* 1 5526
+ 5531 952
= 112 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5530 5537
imp 5538 89
= 637 5526
imp 5540 89
all 5541
imp 5542 89
+ 5531 127
= 112 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5543 5549
imp 5550 89
* 5023 112
s 5552
= 1046 5553
imp 5554 89
all 5555
imp 5556 89
* 1 5553
+ 5558 446
= 127 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
= 7 5553
imp 5567 89
all 5568
imp 5569 89
+ 5558 5
= 127 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
imp 5578 3256
imp 5566 5579
* 5099 127
s 5581
= 169 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 17
= 446 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
= 7 5582
imp 5596 89
all 5597
imp 5598 89
+ 5587 5
= 446 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5607 104
imp 5595 5608
all 5609
= 169 462
imp 5611 89
all 5612
imp 5613 89
+ 5425 17
= 590 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5614 5620
imp 5621 89
imp 5433 104
imp 5622 5623
all 5624
all 5625
= 597 540
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 538 5631
imp 5632 89
= 597 692
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 691 5638
imp 5639 89
imp 5640 104
imp 5633 5641
all 5642
all 5643
all 5644
spec 705 17 1784
spec 5645 5 5646
spec 5626 636 5647
spec 5610 112 5648
spec 5580 646 5649
mp 5551 5650 1784
= 1046 638
imp 5652 89
all 5653
imp 5654 89
= 1676 848
imp 5656 89
all 5657
imp 5658 89
* 848 112
s 5660
= 7 5661
imp 5662 89
all 5663
imp 5664 89
* 1 5661
+ 5666 5
= 127 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5665 5672
imp 5673 89
+ 1121 1
= 5675 5553
imp 5676 89
all 5677
imp 5678 89
+ 5558 1120
= 127 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
imp 5674 5687
imp 5659 5688
imp 4908 5406
all 5690
spec 5691 127 1784
spec 5689 1 5692
spec 92 636 1784
mp 5655 5693 5694
mp 5304 5695 1784
mp 5539 5651 5696
mp 5284 5523 5697
intro 5698
mp 5287 5328 5699
intro 5700
mp 5327 1784 5701
intro 5702
gen 5703
mp 5306 5320 5704
intro 5705
dne 5706
intro 5707
mp 932 1784 1784
intro 5709
intro 5710
mp 934 1784 5711
intro 5712
dne 5713
mp 932 5708 5714
intro 5715
mp 855 1784 1784
intro 5717
intro 5718
mp 934 1784 5719
intro 5720
dne 5721
mp 855 5716 5722
intro 5723
mp 935 1784 1784
intro 5725
intro 5726
mp 937 1784 5727
intro 5728
dne 5729
mp 935 5724 5730
intro 5731
mp 258 1784 1784
intro 5733
intro 5734
mp 937 1784 5735
intro 5736
dne 5737
mp 258 5732 5738
intro 5739
mp 938 5740 1784
mp 5290 1784 5741
intro 5742
gen 5743
mp 940 1784 5744
intro 5745
dne 5746
mp 5283 1784 5747
intro 5748
gen 5749
mp 943 1784 5750
intro 5751
dne 5752
intro 5753
gen 5754
gen 5755
mp 989 5282 5756
intro 5757
= 5 51
= 17 51
= 637 5377
imp 5761 89
all 5762
imp 5763 89
+ 5382 127
= 112 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5764 5770
imp 5771 89
= 7 5377
imp 5773 89
all 5774
imp 5775 89
+ 5382 5
= 112 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5776 5782
imp 5783 89
imp 5784 1791
imp 5772 5785
* 51 112
s 5787
= 169 5788
imp 5789 89
all 5790
imp 5791 89
* 1 5788
+ 5793 17
= 127 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5792 5799
imp 5800 89
= 7 5788
imp 5802 89
all 5803
imp 5804 89
+ 5793 5
= 127 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5805 5811
imp 5812 89
imp 5813 104
imp 5801 5814
all 5815
= 590 540
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 538 5821
imp 5822 89
= 590 692
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 691 5828
imp 5829 89
imp 5830 104
imp 5823 5831
all 5832
all 5833
all 5834
spec 705 5 1784
spec 5835 1 5836
spec 703 0 5837
spec 5816 17 5838
spec 5786 51 5839
mp 905 5840 1784
mp 258 5841 1784
intro 5842
mp 905 1784 1784
intro 5844
intro 5845
mp 907 1784 5846
intro 5847
dne 5848
mp 905 5843 5849
intro 5850
mp 300 1784 1784
intro 5852
intro 5853
mp 907 1784 5854
intro 5855
dne 5856
mp 300 5851 5857
intro 5858
mp 908 1784 1784
intro 5860
intro 5861
mp 910 1784 5862
intro 5863
dne 5864
mp 908 5859 5865
intro 5866
mp 910 1784 5735
intro 5868
dne 5869
mp 258 5867 5870
intro 5871
mp 911 5872 1784
mp 5760 1784 5873
intro 5874
gen 5875
mp 913 1784 5876
intro 5877
dne 5878
mp 5759 1784 5879
intro 5880
gen 5881
mp 916 1784 5882
intro 5883
dne 5884
intro 5885
gen 5886
mp 920 5758 5887
intro 5888
imp 944 89
all 5890
imp 5891 89
imp 892 5892
all 5893
imp 917 89
all 5895
imp 5896 89
ind 892
spec 5895 51 1784
mp 312 5899 1784
intro 5900
mp 5897 5898 5901
imp 4963 89
all 5903
imp 5904 89
spec 5903 58 1784
* 638 112
s 5907
+ 5908 1
= 5909 4914
imp 5910 89
all 5911
imp 5912 89
+ 4919 5907
= 17 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5913 5919
imp 5920 89
imp 5921 89
imp 4911 5922
imp 5923 89
imp 5924 89
imp 258 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 978 5933
spec 888 5 1784
spec 5934 1 5935
mp 847 5936 1784
mp 886 5906 5937
intro 5938
mp 5905 1784 5939
intro 5940
gen 5941
mp 891 1784 5942
intro 5943
dne 5944
intro 5945
gen 5946
mp 5894 5902 5947
mp 893 5889 5948
intro 5949
* 638 127
s 5951
+ 5952 1
= 5953 4914
imp 5954 89
all 5955
imp 5956 89
+ 4919 5951
= 17 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5957 5963
imp 5964 89
imp 5965 89
imp 4911 5966
imp 5967 89
imp 5968 89
imp 258 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
* 848 446
s 5978
+ 5979 1
= 5980 5025
imp 5981 89
all 5982
imp 5983 89
+ 5030 5978
= 17 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5984 5990
imp 5991 89
imp 5992 89
imp 5022 5993
imp 5994 89
imp 5995 89
imp 258 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
= 7 459
imp 6005 89
all 6006
imp 6007 89
* 1 459
+ 6009 5
= 590 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6008 6015
imp 6016 89
imp 6017 277
imp 5019 6018
all 6019
all 6020
imp 6021 89
imp 5992 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 606 277
imp 5095 6030
all 6031
all 6032
imp 6033 89
imp 5114 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
* 380 17
= 798 767
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 764 6048
imp 6049 89
imp 6050 277
imp 758 6051
all 6052
all 6053
imp 6054 89
imp 754 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
all 6063
all 6064
spec 790 5 1784
spec 6065 1 6066
spec 788 380 6067
spec 6042 6043 6068
* 1022 590
s 6070
+ 6071 1
= 6072 5101
imp 6073 89
all 6074
imp 6075 89
+ 5106 6070
= 17 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6076 6082
imp 6083 89
imp 6084 89
imp 5098 6085
imp 6086 89
imp 6087 89
imp 258 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
= 169 1321
imp 6097 89
all 6098
imp 6099 89
imp 6100 297
all 6101
all 6102
* 1222 597
s 6104
+ 6105 1
s 1222
* 6107 5
s 6108
= 6106 6109
imp 6110 89
all 6111
imp 6112 89
* 1 6109
+ 6114 6104
= 17 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6113 6120
imp 6121 89
imp 6122 89
imp 6103 6123
imp 6124 89
imp 6125 89
imp 258 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
= 112 251
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 249 6139
imp 6140 89
= 446 289
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 287 6146
imp 6147 89
imp 5313 6148
imp 5095 6149
all 6150
all 6151
= 112 6077
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6076 6157
imp 6158 89
imp 6159 89
imp 6152 6160
imp 6161 89
imp 6162 89
imp 6141 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
spec 6132 5 1784
spec 6166 1 1784
= 243 5788
imp 6171 89
all 6172
imp 6173 89
+ 5793 51
= 127 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
= 313 848
imp 6183 89
all 6184
imp 6185 89
= 313 1022
imp 6187 89
all 6188
imp 6189 89
* 51 127
s 6191
= 7 6192
imp 6193 89
all 6194
imp 6195 89
* 1 6192
+ 6197 5
= 446 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6196 6203
imp 6204 89
imp 6205 5784
imp 6190 6206
spec 6020 0 1784
spec 6207 51 6208
spec 317 446 1784
mp 6186 6209 6210
mp 6182 6211 1784
mp 258 1784 6212
= 5 597
imp 6214 89
* 281 446
s 6216
= 280 6217
imp 6218 89
all 6219
imp 6220 89
* 1 6217
+ 6222 278
= 590 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6221 6228
imp 6229 89
+ 281 1
= 6231 1222
imp 6232 89
all 6233
imp 6234 89
+ 5435 1
= 6236 1187
imp 6237 89
all 6238
imp 6239 89
* 5435 590
s 6241
= 7 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 5
= 597 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
* 5435 127
s 6256
= 7 6257
imp 6258 89
all 6259
imp 6260 89
* 1 6257
+ 6262 5
= 446 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6261 6268
imp 6269 89
imp 6255 6270
imp 6240 6271
imp 774 6017
imp 6100 6273
all 6274
spec 6275 6 1784
spec 6272 58 6276
= 6236 6
imp 6278 89
all 6279
imp 6280 89
imp 5488 6281
spec 175 6 1784
spec 6282 597 6283
mp 1116 6284 1784
mp 6235 6277 6285
= 740 798
imp 6287 89
all 6288
imp 6289 89
* 380 590
s 6291
= 7 6292
imp 6293 89
all 6294
imp 6295 89
* 1 6292
+ 6297 5
= 597 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6296 6303
imp 6304 89
= 5434 6242
imp 6306 89
all 6307
imp 6308 89
+ 6247 4743
= 597 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6309 6315
imp 6316 89
imp 6305 6317
imp 6290 6318
* 281 597
s 6320
= 280 6321
imp 6322 89
all 6323
imp 6324 89
* 1 6321
+ 6326 278
= 765 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6325 6332
imp 6333 89
imp 774 6334
imp 1218 6335
all 6336
spec 6337 5 1784
spec 6319 1 6338
mp 1116 6339 1784
all 6275
= 169 1720
imp 6342 89
all 6343
imp 6344 89
imp 6345 808
all 6346
all 6347
= 740 1187
imp 6349 89
all 6350
imp 6351 89
imp 699 6305
imp 6352 6353
imp 6348 6354
= 169 1085
imp 6356 89
all 6357
imp 6358 89
* 168 798
s 6360
= 7 6361
imp 6362 89
all 6363
imp 6364 89
* 1 6361
+ 6366 5
= 1036 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6365 6372
imp 6373 89
imp 6374 774
imp 6359 6375
all 6376
all 6377
imp 6017 774
imp 6100 6379
imp 6378 6380
all 6381
* 168 1036
s 6383
= 7 6384
imp 6385 89
all 6386
imp 6387 89
* 1 6384
+ 6389 5
= 1179 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6388 6395
imp 6396 89
imp 6397 807
imp 589 6398
all 6399
all 6400
imp 606 807
imp 815 6402
imp 6401 6403
all 6404
all 6405
* 168 1179
s 6407
= 7 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 5
= 1084 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
= 1036 599
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 596 6426
imp 6427 89
imp 6421 6428
imp 589 6429
all 6430
all 6431
= 765 718
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 716 6437
imp 6438 89
imp 6439 6374
imp 815 6440
imp 6432 6441
all 6442
all 6443
all 6444
* 168 1084
s 6446
= 7 6447
imp 6448 89
all 6449
imp 6450 89
* 1 6447
+ 6452 5
= 1047 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
imp 6460 606
imp 589 6461
all 6462
all 6463
imp 822 6397
imp 815 6465
imp 6464 6466
all 6467
all 6468
all 6469
all 6470
= 1076 800
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 797 6476
imp 6477 89
imp 6478 606
imp 589 6479
all 6480
all 6481
= 1084 599
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 596 6487
imp 6488 89
imp 822 6489
imp 815 6490
imp 6482 6491
all 6492
all 6493
all 6494
all 6495
all 6496
spec 831 446 1784
spec 6497 127 6498
spec 6471 112 6499
spec 6445 17 6500
spec 6406 1022 6501
spec 6382 5 6502
spec 6355 1 6503
mp 6341 6504 1784
mp 5019 6505 1784
mp 277 6506 1784
mp 6017 6340 6507
mp 6230 6286 6508
intro 6509
= 25 765
imp 6511 89
all 6512
imp 6513 89
imp 1663 89
imp 6515 5488
imp 121 6516
spec 210 5 1784
spec 6517 597 6518
= 740 6
imp 6520 89
all 6521
imp 6522 89
imp 6523 121
spec 349 5 1784
spec 6524 597 6525
mp 5019 6526 1784
mp 6514 6519 6527
mp 6215 6528 1784
mp 1116 6510 6529
mp 296 1784 6530
intro 6531
* 6 17
s 6533
+ 6534 1
s 6
* 6536 127
s 6537
= 6535 6538
imp 6539 89
all 6540
imp 6541 89
* 1 6538
+ 6543 6533
= 446 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 6542 6549
imp 6550 89
subst 1899 5 597 1784 2218
+ 1189 1
s 1187
* 6554 127
s 6555
= 6553 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 1188
= 446 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
* 1222 112
s 6570
= 7 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 5
= 127 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
= 1023 6571
imp 6585 89
all 6586
imp 6587 89
+ 6576 597
= 127 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6588 6594
imp 6595 89
* 1187 127
s 6597
= 1792 6598
imp 6599 89
all 6600
imp 6601 89
* 1 6598
+ 6603 765
= 446 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6602 6609
imp 6610 89
= 7 6598
imp 6612 89
all 6613
imp 6614 89
+ 6603 5
= 446 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
imp 6623 4528
imp 6611 6624
* 1321 446
s 6626
= 169 6627
imp 6628 89
all 6629
imp 6630 89
* 1 6627
+ 6632 17
= 590 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
= 7 6627
imp 6641 89
all 6642
imp 6643 89
+ 6632 5
= 590 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6644 6650
imp 6651 89
imp 6652 104
imp 6640 6653
all 6654
= 169 6292
imp 6656 89
all 6657
imp 6658 89
+ 6297 17
= 597 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 6659 6665
imp 6666 89
imp 6305 104
imp 6667 6668
all 6669
all 6670
= 765 540
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 538 6676
imp 6677 89
= 765 692
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 691 6683
imp 6684 89
imp 6685 104
imp 6678 6686
all 6687
all 6688
all 6689
spec 705 112 1784
spec 6690 17 6691
spec 6671 597 6692
spec 6655 590 6693
spec 6625 1 6694
* 1222 446
s 6696
= 1023 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 597
= 590 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
= 1792 1222
imp 6711 89
all 6712
imp 6713 89
= 2021 1187
imp 6715 89
all 6716
imp 6717 89
* 1187 590
s 6719
= 7 6720
imp 6721 89
all 6722
imp 6723 89
* 1 6720
+ 6725 5
= 597 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6724 6731
imp 6732 89
imp 6733 6623
imp 6718 6734
spec 6275 597 1784
spec 6735 590 6736
spec 92 1022 1784
mp 6714 6737 6738
mp 6710 6739 1784
mp 6596 6695 6740
= 169 503
imp 6742 89
all 6743
imp 6744 89
* 1 503
+ 6746 17
= 446 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6745 6752
imp 6753 89
subst 6754 5 597 1784 1784
mp 6584 6741 6755
subst 6569 590 1 6756 1784
subst 6551 597 5 6552 6757
mp 296 1784 6758
intro 6759
mp 6215 6532 6760
intro 6761
dne 6762
intro 6763
intro 6764
gen 6765
gen 6766
mp 5022 1784 6767
mp 5992 6768 1784
intro 6769
mp 5995 6213 6770
intro 6771
mp 5998 6170 6772
intro 6773
mp 6168 6169 6774
intro 6775
intro 6776
mp 6021 1784 1784
intro 6778
intro 6779
mp 6023 1784 6780
intro 6781
dne 6782
mp 6021 6777 6783
intro 6784
mp 5992 1784 1784
intro 6786
intro 6787
mp 6023 1784 6788
intro 6789
dne 6790
mp 5992 6785 6791
intro 6792
mp 6024 6793 1784
mp 6134 1784 6794
intro 6795
gen 6796
mp 6026 1784 6797
intro 6798
dne 6799
mp 6096 1784 6800
intro 6801
gen 6802
mp 6029 6069 6803
intro 6804
dne 6805
intro 6806
mp 754 1784 1784
intro 6808
intro 6809
mp 837 1784 6810
intro 6811
dne 6812
mp 754 6807 6813
intro 6814
mp 835 1784 1784
intro 6816
intro 6817
mp 837 1784 6818
intro 6819
dne 6820
mp 835 6815 6821
intro 6822
mp 838 1784 1784
intro 6824
intro 6825
mp 840 1784 6826
intro 6827
dne 6828
mp 838 6823 6829
intro 6830
mp 840 1784 5735
intro 6832
dne 6833
mp 258 6831 6834
intro 6835
mp 841 6836 1784
mp 6004 1784 6837
intro 6838
gen 6839
mp 843 1784 6840
intro 6841
dne 6842
mp 5977 1784 6843
intro 6844
gen 6845
mp 846 1784 6846
intro 6847
dne 6848
intro 6849
gen 6850
gen 6851
mp 889 5950 6852
intro 6853
* 380 597
s 6855
= 7 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 5
= 765 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
imp 6869 89
all 6870
imp 807 89
all 6872
imp 6873 89
= 1036 270
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 268 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
all 6884
spec 417 590 1784
spec 6885 446 6886
spec 6874 5 6887
= 169 6856
imp 6889 89
all 6890
imp 6891 89
+ 6861 17
= 765 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6892 6898
imp 6899 89
* 636 765
s 6901
= 7 6902
imp 6903 89
all 6904
imp 6905 89
* 1 6902
+ 6907 5
= 798 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6906 6913
imp 6914 89
* 636 590
s 6916
= 169 6917
imp 6918 89
all 6919
imp 6920 89
* 1 6917
+ 6922 17
= 597 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6921 6928
imp 6929 89
= 7 6917
imp 6931 89
all 6932
imp 6933 89
+ 6922 5
= 597 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
imp 6942 104
imp 6930 6943
* 638 597
s 6945
= 169 6946
imp 6947 89
all 6948
imp 6949 89
* 1 6946
+ 6951 17
= 765 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6950 6957
imp 6958 89
= 7 6946
imp 6960 89
all 6961
imp 6962 89
+ 6951 5
= 765 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6963 6969
imp 6970 89
imp 6971 104
imp 6959 6972
all 6973
* 380 765
s 6975
= 169 6976
imp 6977 89
all 6978
imp 6979 89
* 1 6976
+ 6981 17
= 798 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6980 6987
imp 6988 89
= 7 6976
imp 6990 89
all 6991
imp 6992 89
+ 6981 5
= 798 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6993 6999
imp 7000 89
imp 7001 104
imp 6989 7002
all 7003
all 7004
= 1036 540
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 538 7010
imp 7011 89
= 1036 692
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 691 7017
imp 7018 89
imp 7019 104
imp 7012 7020
all 7021
all 7022
all 7023
spec 705 446 1784
spec 7024 127 7025
spec 7005 17 7026
spec 6974 1 7027
spec 6944 5 7028
= 740 127
imp 7030 89
all 7031
imp 7032 89
= 637 446
imp 7034 89
all 7035
imp 7036 89
imp 6915 6942
imp 7037 7038
imp 758 6375
all 7040
spec 7041 17 1784
spec 7039 1 7042
mp 7033 7043 1784
mp 6869 7044 1784
mp 5433 7029 7045
mp 5622 7046 1784
subst 6915 1 5 7047 1784
mp 6900 1784 7048
intro 7049
gen 7050
mp 6871 6888 7051
intro 7052
dne 7053
intro 7054
intro 7055
intro 7056
gen 7057
gen 7058
gen 7059
gen 7060
gen 7061
gen 7062
gen 7063
mp 832 6854 7064
intro 7065
imp 445 365
imp 326 7067
all 7068
+ 446 17
+ 7070 1
= 7071 5
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
imp 7078 89
imp 326 7079
imp 7080 89
imp 7081 89
all 7082
+ 1312 1
= 7084 5
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 368 7089
imp 7090 89
imp 7091 89
imp 326 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
spec 378 113 1784
spec 7097 5 7098
imp 807 277
imp 948 7100
all 7101
all 7102
imp 7103 89
imp 1004 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 774 725
imp 758 7113
all 7114
all 7115
imp 7116 89
all 7117
= 1682 5
imp 7119 89
all 7120
imp 7121 89
imp 3157 365
imp 326 7123
all 7124
= 1030 5
imp 7126 89
all 7127
imp 7128 89
imp 807 725
imp 948 7130
all 7131
all 7132
imp 7133 89
all 7134
imp 7135 89
imp 7129 7136
imp 7125 7137
imp 326 7138
imp 6374 725
imp 589 7140
all 7141
all 7142
imp 7143 89
all 7144
imp 7145 89
imp 2894 7146
imp 368 7147
imp 326 7148
all 7149
= 1179 599
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 596 7155
imp 7156 89
imp 7157 725
imp 589 7158
all 7159
all 7160
imp 7161 89
all 7162
imp 7163 89
imp 5484 7164
imp 368 7165
imp 326 7166
all 7167
all 7168
spec 738 127 1784
spec 7169 112 7170
spec 7150 17 7171
spec 7139 1 7172
mp 326 7173 1784
mp 7069 7174 1784
= 1682 7070
imp 7176 89
all 7177
imp 7178 89
= 1030 1312
imp 7180 89
all 7181
imp 7182 89
imp 7088 7129
imp 7183 7184
= 1602 17
imp 7186 89
all 7187
imp 7188 89
imp 108 2894
imp 7189 7190
all 7191
+ 127 5
spec 125 127 1784
spec 7192 7193 7194
spec 7185 1 7195
= 7193 7193
spec 7177 5 1784
refl 7193
law 7199
mp 7197 7198 7200
intro 7201
mp 7179 7196 7202
mp 7075 7203 1784
mp 7122 7175 7204
imp 6374 277
imp 1116 7206
all 7207
all 7208
imp 7209 89
imp 2629 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
= 637 5908
imp 7219 89
all 7220
imp 7221 89
* 1 5908
+ 7223 127
= 5 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
= 127 6010
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 6008 7236
imp 7237 89
= 112 6010
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 6008 7243
imp 7244 89
imp 7238 7245
imp 948 7246
all 7247
all 7248
imp 7249 89
imp 7231 7250
imp 7251 89
imp 7252 89
all 7253
imp 3157 494
imp 326 7255
all 7256
= 8 590
imp 7258 89
all 7259
imp 7260 89
imp 7261 575
imp 326 7262
all 7263
* 848 127
s 7265
= 169 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 17
= 5 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
= 446 599
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 596 7284
imp 7285 89
imp 7286 613
imp 1116 7287
all 7288
all 7289
imp 7290 89
imp 7279 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 361 7296
imp 7264 7297
imp 571 7298
imp 361 450
imp 326 7300
all 7301
= 5 5615
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 5614 7307
imp 7308 89
= 590 767
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 764 7314
imp 7315 89
= 112 767
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 764 7321
imp 7322 89
imp 7316 7323
imp 589 7324
all 7325
all 7326
imp 7327 89
imp 7309 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 445 7333
imp 7302 7334
imp 441 7335
all 7336
spec 629 1 1784
spec 628 5 7338
spec 7337 112 7339
spec 7299 17 7340
mp 322 7341 1784
mp 7257 7342 1784
= 7084 17
imp 7344 89
all 7345
imp 7346 89
= 113 1312
imp 7348 89
all 7349
imp 7350 89
= 128 3367
imp 7352 89
all 7353
imp 7354 89
+ 3367 1
= 7356 5
imp 7357 89
all 7358
imp 7359 89
imp 7360 710
imp 7355 7361
= 1682 17
imp 7363 89
all 7364
imp 7365 89
imp 108 7122
imp 7366 7367
all 7368
spec 125 17 1784
spec 7369 7070 7370
spec 7362 5 7371
+ 17 446
= 7373 7070
spec 7349 446 1784
+ 1 112
= 113 7376
spec 15 17 1784
spec 7377 446 7378
mp 7374 7375 7379
intro 7380
mp 7351 7372 7381
mp 7347 7382 1784
mp 117 7343 7383
= 1676 1458
imp 7385 89
all 7386
imp 7387 89
+ 1463 590
= 17 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7388 7394
imp 7395 89
imp 6397 277
imp 1453 7397
all 7398
all 7399
imp 7400 89
imp 7396 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
spec 7407 1 1784
imp 807 7245
imp 948 7411
all 7412
all 7413
imp 7414 89
imp 7231 7415
imp 7416 89
spec 7213 17 1784
mp 7231 1784 1784
= 446 6298
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 6296 7424
imp 7425 89
= 127 6298
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 6296 7431
imp 7432 89
imp 7426 7433
imp 5480 7434
= 446 767
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 764 7440
imp 7441 89
imp 7316 7442
imp 1453 7443
all 7444
spec 7445 5 1784
spec 7435 1 7446
mp 948 7447 1784
* 380 798
s 7449
= 7 7450
imp 7451 89
all 7452
imp 7453 89
* 1 7450
+ 7455 5
= 1036 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7454 7461
imp 7462 89
imp 7463 7426
imp 5480 7464
imp 6397 7316
imp 1453 7466
all 7467
spec 7468 5 1784
spec 7465 1 7469
mp 948 7470 1784
mp 807 7471 1784
mp 7238 7448 7472
intro 7473
intro 7474
gen 7475
gen 7476
mp 7414 7419 7477
intro 7478
mp 7417 7418 7479
intro 7480
mp 7215 7410 7481
intro 7482
intro 7483
mp 7249 1784 1784
intro 7485
intro 7486
mp 7251 1784 7487
intro 7488
dne 7489
mp 7249 7484 7490
intro 7491
intro 7419
intro 7493
mp 7251 1784 7494
intro 7495
dne 7496
mp 7231 7492 7497
intro 7498
mp 7252 7499 1784
mp 7409 1784 7500
intro 7501
gen 7502
mp 7254 7384 7503
intro 7504
dne 7505
mp 7218 1784 7506
intro 7507
gen 7508
mp 7118 7205 7509
intro 7510
dne 7511
intro 7512
mp 7075 1784 1784
intro 7514
intro 7515
mp 7077 1784 7516
intro 7517
dne 7518
mp 7075 7513 7519
intro 7520
mp 7069 1784 1784
intro 7522
intro 7523
mp 7077 1784 7524
intro 7525
dne 7526
mp 7069 7521 7527
intro 7528
mp 7078 1784 1784
intro 7530
intro 7531
mp 7080 1784 7532
intro 7533
dne 7534
mp 7078 7529 7535
intro 7536
mp 326 1784 1784
intro 7538
intro 7539
mp 7080 1784 7540
intro 7541
dne 7542
mp 326 7537 7543
intro 7544
mp 7081 7545 1784
mp 7112 1784 7546
intro 7547
gen 7548
mp 7083 7099 7549
intro 7550
dne 7551
gen 7552
gen 7553
gen 7554
gen 7555
mp 791 7066 7556
intro 7557
= 169 127
imp 7559 89
all 7560
imp 7561 89
imp 774 7245
imp 7562 7563
all 7564
all 7565
imp 7566 89
all 7567
imp 7568 89
imp 361 7569
all 7570
spec 7570 5 1784
spec 92 5 1784
mp 1547 7572 7573
intro 7574
= 169 636
imp 7576 89
all 7577
imp 7578 89
imp 7579 7563
all 7580
all 7581
imp 7582 89
all 7583
imp 7584 89
imp 501 7585
imp 7570 7586
all 7587
= 2 17
imp 7589 89
all 7590
imp 7591 89
imp 262 726
all 7593
all 7594
imp 7595 89
all 7596
imp 7597 89
imp 7592 7598
ind 7570
= 0 270
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 268 7605
imp 7606 89
imp 6017 7607
imp 262 7608
all 7609
all 7610
spec 7596 0 1784
spec 181 5 1784
= 740 0
imp 7614 89
all 7615
imp 7616 89
imp 97 5488
imp 7617 7618
spec 5501 0 5502
spec 7619 5 7620
mp 262 7621 1784
spec 97 5 1784
mp 7592 7622 7623
mp 1542 7613 7624
intro 7625
dne 7626
intro 7627
intro 7628
gen 7629
gen 7630
mp 7611 7612 7631
intro 7632
intro 7633
mp 7599 7600 7634
mp 361 1784 1784
= 169 638
imp 7637 89
all 7638
imp 7639 89
imp 807 613
imp 7640 7641
all 7642
all 7643
imp 7644 89
all 7645
imp 7646 89
imp 6305 89
all 7648
imp 774 89
all 7650
imp 7651 89
= 798 270
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 268 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
all 7662
spec 417 446 1784
spec 7663 127 7664
spec 7652 5 7665
imp 6374 7323
imp 852 7667
all 7668
all 7669
imp 7670 89
all 7671
imp 7672 89
* 636 446
s 7674
= 169 7675
imp 7676 89
all 7677
imp 7678 89
* 1 7675
+ 7680 17
= 5 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 7679 7686
imp 7687 89
imp 7442 7323
imp 758 7689
all 7690
all 7691
imp 7692 89
imp 7688 7693
imp 7694 89
imp 7695 89
all 7696
= 313 446
imp 7698 89
all 7699
imp 7700 89
= 59 590
imp 7702 89
all 7703
imp 7704 89
imp 3157 7705
imp 326 7706
all 7707
* 638 590
s 7709
= 169 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 17
= 5 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
= 590 800
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 797 7728
imp 7729 89
= 112 800
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 797 7735
imp 7736 89
imp 7730 7737
imp 948 7738
all 7739
all 7740
imp 7741 89
imp 7723 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 3157 7747
imp 7708 7748
imp 7701 7749
= 313 590
imp 7751 89
all 7752
imp 7753 89
= 59 597
imp 7755 89
all 7756
imp 7757 89
imp 361 7758
imp 326 7759
all 7760
= 5 6893
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 6892 7766
imp 7767 89
= 597 6367
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 6365 7773
imp 7774 89
= 112 6367
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 6365 7780
imp 7781 89
imp 7775 7782
imp 589 7783
all 7784
all 7785
imp 7786 89
imp 7768 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7261 7792
imp 7761 7793
imp 7754 7794
all 7795
= 765 599
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 596 7801
imp 7802 89
imp 7803 613
imp 589 7804
all 7805
all 7806
imp 7807 89
imp 585 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 361 7813
imp 578 7814
imp 571 7815
all 7816
all 7817
spec 629 5 1784
spec 7818 112 7819
spec 7796 17 7820
spec 7750 1 7821
mp 441 7822 1784
= 8 597
imp 7824 89
all 7825
imp 7826 89
imp 7827 7705
imp 326 7828
spec 7829 1 1784
mp 326 7830 1784
= 128 590
imp 7832 89
all 7833
imp 7834 89
= 25 446
imp 7836 89
all 7837
imp 7838 89
imp 7122 108
imp 7839 7840
spec 125 1 1784
spec 124 112 7842
spec 7841 446 7843
mp 445 7844 1784
mp 7835 7845 1784
mp 7261 7831 7846
intro 7847
intro 7848
gen 7849
mp 453 7823 7850
= 1602 127
imp 7852 89
all 7853
imp 7854 89
imp 5484 108
imp 6514 7856
spec 124 590 7842
spec 7857 112 7858
* 636 597
s 7860
= 7 7861
imp 7862 89
all 7863
imp 7864 89
* 1 7861
+ 7866 5
= 765 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7865 7872
imp 7873 89
= 8 765
imp 7875 89
all 7876
imp 7877 89
imp 7874 7878
= 8 798
imp 7880 89
all 7881
imp 7882 89
imp 807 7883
all 7884
= 8 1036
imp 7886 89
all 7887
imp 7888 89
imp 6881 7889
all 7890
all 7891
spec 634 590 1784
spec 7892 446 7893
spec 7885 17 7894
spec 7879 1 7895
mp 6305 7896 1784
mp 7827 7859 7897
mp 7855 7898 1784
mp 445 7851 7899
imp 6397 7737
imp 4908 7901
all 7902
all 7903
imp 7904 89
all 7905
imp 7906 89
spec 7905 1 1784
= 5 446
imp 7909 89
= 740 597
imp 7911 89
all 7912
imp 7913 89
= 590 6994
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 6993 7919
imp 7920 89
= 127 6994
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 6993 7926
imp 7927 89
imp 7921 7928
imp 7914 7929
= 446 6367
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 6365 7935
imp 7936 89
imp 7775 7937
imp 1116 7938
all 7939
spec 7940 5 1784
spec 7930 1 7941
mp 758 7942 1784
* 380 1036
s 7944
= 7 7945
imp 7946 89
all 7947
imp 7948 89
* 1 7945
+ 7950 5
= 1179 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7949 7956
imp 7957 89
imp 7958 7921
imp 7914 7959
imp 6421 7775
imp 1116 7961
all 7962
spec 7963 5 1784
spec 7960 1 7964
mp 758 7965 1784
mp 6374 7966 1784
mp 7442 7943 7967
intro 7968
spec 6517 446 6518
spec 6524 446 6525
mp 852 7971 1784
mp 4372 7970 7972
mp 7910 7973 1784
mp 758 7969 7974
mp 7323 1784 7975
intro 7976
* 6 765
s 7978
= 169 7979
imp 7980 89
all 7981
imp 7982 89
* 1 7979
+ 7984 17
= 127 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7983 7990
imp 7991 89
subst 1899 5 446 1784 2218
* 848 798
s 7994
= 7 7995
imp 7996 89
all 7997
imp 7998 89
* 1 7995
+ 8000 5
= 1036 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 7999 8006
imp 8007 89
* 1022 765
s 8009
= 7 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 5
= 127 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
= 637 7995
imp 8024 89
all 8025
imp 8026 89
+ 8000 127
= 1036 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8027 8033
imp 8034 89
* 1022 1036
s 8036
= 1046 8037
imp 8038 89
all 8039
imp 8040 89
* 1 8037
+ 8042 446
= 1179 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8041 8048
imp 8049 89
= 7 8037
imp 8051 89
all 8052
imp 8053 89
+ 8042 5
= 1179 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8061 89
imp 8062 3256
imp 8050 8063
* 1222 1179
s 8065
= 169 8066
imp 8067 89
all 8068
imp 8069 89
* 1 8066
+ 8071 17
= 1084 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 8070 8077
imp 8078 89
= 7 8066
imp 8080 89
all 8081
imp 8082 89
+ 8071 5
= 1084 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
imp 8091 104
imp 8079 8092
all 8093
* 380 1084
s 8095
= 169 8096
imp 8097 89
all 8098
imp 8099 89
* 1 8096
+ 8101 17
= 1047 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8100 8107
imp 8108 89
= 7 8096
imp 8110 89
all 8111
imp 8112 89
+ 8101 5
= 1047 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8113 8119
imp 8120 89
imp 8121 104
imp 8109 8122
all 8123
all 8124
= 1076 540
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 538 8130
imp 8131 89
= 1076 692
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 691 8137
imp 8138 89
imp 8139 104
imp 8132 8140
all 8141
all 8142
all 8143
spec 705 798 1784
spec 8144 765 8145
spec 8125 446 8146
spec 8094 112 8147
spec 8064 1 8148
mp 8035 8149 1784
mp 8008 8150 1784
subst 8023 112 1 8151 1784
intro 8152
* 6 1036
s 8154
= 169 8155
imp 8156 89
all 8157
imp 8158 89
* 1 8155
+ 8160 17
= 1179 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8159 8166
imp 8167 89
subst 4569 446 5 7993 4630
subst 8168 5 446 8169 1784
mp 8008 8153 8170
subst 7992 446 5 7993 8171
mp 7323 1784 8172
intro 8173
mp 7910 7977 8174
intro 8175
dne 8176
intro 8177
intro 8178
gen 8179
gen 8180
mp 7670 7908 8181
intro 8182
intro 8183
mp 7692 1784 1784
intro 8185
intro 8186
mp 7694 1784 8187
intro 8188
dne 8189
mp 7692 8184 8190
intro 8191
mp 7688 1784 1784
intro 8193
intro 8194
mp 7694 1784 8195
intro 8196
dne 8197
mp 7688 8192 8198
intro 8199
mp 7695 8200 1784
mp 7907 1784 8201
intro 8202
gen 8203
mp 7697 7900 8204
intro 8205
dne 8206
mp 7673 1784 8207
intro 8208
gen 8209
mp 7649 7666 8210
intro 8211
dne 8212
mp 7647 1784 8213
intro 8214
gen 8215
mp 7568 7636 8216
intro 8217
dne 8218
intro 8219
= 25 168
imp 8221 89
all 8222
imp 8223 89
imp 186 108
imp 8224 8225
spec 124 193 7842
spec 8226 17 8227
spec 102 1 1784
mp 102 8228 8229
mp 501 8230 1784
mp 361 8220 8231
intro 8232
intro 8233
gen 8234
mp 7588 7635 8235
mp 7571 7575 8236
intro 8237
intro 8238
intro 8239
gen 8240
gen 8241
gen 8242
gen 8243
mp 739 7558 8244
intro 8245
+ 548 5
= 8247 446
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 691 8252
imp 8253 89
+ 548 17
= 8255 446
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 538 8260
imp 8261 89
= 740 7675
imp 8263 89
all 8264
imp 8265 89
* 7675 1
+ 8267 112
= 8268 590
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 8266 8273
imp 8274 89
= 7 7675
imp 8276 89
all 8277
imp 8278 89
+ 8267 5
= 8280 590
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8279 8285
imp 8286 89
imp 8287 1663
imp 8275 8288
* 7710 1
+ 8290 17
= 8291 597
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 7714 8296
imp 8297 89
= 7 7710
imp 8299 89
all 8300
imp 8301 89
+ 8290 5
= 8303 597
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8302 8308
imp 8309 89
imp 8310 104
imp 8298 8311
all 8312
= 662 765
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 661 8318
imp 8319 89
= 386 765
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 384 8325
imp 8326 89
imp 8327 104
imp 8320 8328
all 8329
all 8330
spec 681 127 1784
spec 8331 263 8332
spec 8313 5 8333
spec 8289 1 8334
+ 7680 5
= 590 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8279 8341
imp 8342 89
imp 8343 8287
* 592 1
+ 8345 5
= 8346 597
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 596 8351
imp 8352 89
imp 606 8353
all 8354
= 765 270
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 268 8360
imp 8361 89
= 400 765
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 268 8367
imp 8368 89
imp 8362 8369
all 8370
all 8371
spec 686 127 1784
spec 8372 112 8373
spec 8355 17 8374
spec 8344 5 8375
mp 547 8376 1784
mp 8262 8335 8377
spec 8344 1 8375
mp 699 8379 1784
mp 8254 8378 8380
intro 8381
intro 8382
gen 8383
gen 8384
gen 8385
gen 8386
gen 8387
mp 706 8246 8388
intro 8389
mp 268 1784 1784
intro 8391
intro 8392
mp 276 1784 8393
intro 8394
dne 8395
mp 268 1784 8396
mp 274 1784 1784
intro 8398
intro 8399
mp 276 1784 8400
intro 8401
dne 8402
spec 8257 1 1784
* 506 5
+ 8405 17
= 8406 1
subst 4634 127 270 1784 4797
= 8406 42
= 548 539
spec 66 264 1784
spec 8410 1 8411
refl 400
law 8413
subst 8409 399 269 8412 8414
subst 8407 270 127 8408 8415
mp 401 8404 8416
intro 8417
mp 8259 1784 8418
intro 8419
gen 8420
mp 273 8403 8421
intro 8422
dne 8423
mp 404 8397 8424
intro 8425
intro 8426
gen 8427
gen 8428
gen 8429
gen 8430
mp 687 8390 8431
intro 8432
imp 648 89
all 8434
+ 643 17
= 644 8436
= 4772 7376
imp 8438 1786
spec 4781 17 4782
spec 8439 643 8440
+ 5139 127
= 8442 1
+ 5127 112
+ 5139 112
= 8444 8445
imp 361 1663
imp 121 8447
spec 214 5 1784
spec 8448 1 8449
= 740 638
imp 8451 89
all 8452
imp 8453 89
= 637 848
imp 8455 89
all 8456
imp 8457 89
+ 952 112
= 8459 590
+ 5127 127
= 8461 590
imp 8462 204
imp 8460 8463
imp 8458 8464
= 1046 1022
imp 8466 89
all 8467
imp 8468 89
+ 1120 127
= 8470 597
* 848 1
+ 8472 446
= 8473 597
imp 8474 204
imp 8471 8475
imp 8469 8476
all 8477
= 1676 1222
imp 8479 89
all 8480
imp 8481 89
+ 1457 446
= 8483 765
* 1022 1
+ 8485 17
= 8486 765
imp 8487 204
imp 8484 8488
imp 8482 8489
all 8490
all 8491
= 637 1187
imp 8493 89
all 8494
imp 8495 89
+ 1223 112
= 8497 798
* 1222 1
+ 8499 17
= 8500 798
imp 8501 204
imp 8498 8502
imp 8496 8503
all 8504
all 8505
all 8506
= 644 1036
= 647 1036
imp 8509 204
imp 8508 8510
imp 642 8511
all 8512
all 8513
all 8514
all 8515
spec 656 446 1784
spec 8516 127 8517
spec 8507 17 8518
spec 8492 112 8519
spec 8478 1 8520
spec 8465 5 8521
mp 8454 8522 1784
mp 648 8523 1784
mp 645 8524 1784
mp 108 8450 8525
= 1046 848
imp 8527 89
all 8528
imp 8529 89
= 8442 590
= 8444 590
imp 8532 361
imp 8531 8533
imp 8530 8534
= 1676 1022
imp 8536 89
all 8537
imp 8538 89
+ 1120 446
= 8540 597
+ 8472 127
= 8542 597
imp 8543 204
imp 8541 8544
imp 8539 8545
all 8546
= 1023 1222
imp 8548 89
all 8549
imp 8550 89
+ 1457 590
= 8552 765
imp 8553 8488
imp 8551 8554
all 8555
all 8556
spec 8507 112 8518
spec 8557 17 8558
spec 8547 5 8559
spec 8535 1 8560
mp 642 8561 1784
mp 645 8562 1784
mp 648 8563 1784
mp 204 8526 8564
subst 1899 5 1 8565 2218
subst 4330 1 5 8566 4404
refl 8436
law 8568
subst 8446 5 1 8567 8569
= 1 8459
refl 647
law 8572
subst 8571 647 446 1784 8573
subst 4618 647 8436 8570 8574
subst 8443 446 8436 8575 1784
mp 8437 8441 8576
mp 1785 1784 8577
intro 8578
gen 8579
mp 8435 1784 8580
intro 8581
dne 8582
mp 37 1784 8583
intro 8584
gen 8585
mp 665 1784 8586
intro 8587
dne 8588
intro 8589
mp 673 1784 1784
intro 8591
intro 8592
mp 675 1784 8593
intro 8594
dne 8595
mp 673 8590 8596
intro 8597
mp 384 1784 1784
intro 8599
intro 8600
mp 675 1784 8601
intro 8602
dne 8603
mp 384 8598 8604
intro 8605
mp 676 8606 1784
intro 8607
mp 666 1784 1784
intro 8609
intro 8610
mp 668 1784 8611
intro 8612
dne 8613
mp 666 8608 8614
intro 8615
mp 661 1784 1784
intro 8617
intro 8618
mp 668 1784 8619
intro 8620
dne 8621
mp 661 8616 8622
intro 8623
mp 669 8624 1784
intro 8625
intro 8626
gen 8627
gen 8628
gen 8629
gen 8630
mp 682 8433 8631
intro 8632
s 8442
+ 8634 1
= 8635 8442
imp 8636 89
all 8637
imp 8638 89
spec 181 644 1784
+ 8459 1
= 8641 8442
imp 8642 89
all 8643
imp 8644 89
= 8635 8459
imp 8646 89
all 8647
imp 8648 89
+ 5660 446
s 8650
+ 8651 1
* 848 17
+ 8653 127
= 8652 8654
imp 8655 89
all 8656
imp 8657 89
+ 8654 1
= 8659 5
imp 8660 89
all 8661
imp 8662 89
= 8652 5
imp 8664 89
all 8665
imp 8666 89
imp 8663 8667
imp 8658 8668
* 1022 127
+ 8670 590
s 8671
+ 8672 1
= 8673 17
imp 8674 89
all 8675
imp 8676 89
= 8673 5
imp 8678 89
all 8679
imp 8680 89
imp 108 8681
imp 8677 8682
all 8683
s 644
spec 125 8685 1784
spec 8684 647 8686
spec 8669 644 8687
+ 5139 638
+ 8689 1
= 8690 8459
imp 8691 89
all 8692
imp 8693 89
= 8635 8689
imp 8695 89
all 8696
imp 8697 89
+ 5660 848
= 8652 8699
imp 8700 89
all 8701
imp 8702 89
+ 8699 1
= 8704 5
imp 8705 89
all 8706
imp 8707 89
imp 8708 8667
imp 8703 8709
+ 643 636
spec 8684 8711 8686
spec 8710 647 8712
+ 5139 636
+ 8714 1
= 8715 8689
imp 8716 89
all 8717
imp 8718 89
= 8635 8714
imp 8720 89
all 8721
imp 8722 89
+ 5660 638
= 8652 8724
imp 8725 89
all 8726
imp 8727 89
+ 8724 1
= 8729 5
imp 8730 89
all 8731
imp 8732 89
imp 8733 8667
imp 8728 8734
+ 643 380
spec 8684 8736 8686
spec 8735 8711 8737
= 8685 8736
= 8634 1
imp 8740 8667
spec 110 8685 1784
spec 8741 8736 8742
= 1 8714
addS 643 112
law 8745
refl 8736
law 8747
subst 8744 8736 8685 8746 8748
mp 8739 8743 8749
mp 8723 8738 8750
+ 5139 1
= 8752 5139
imp 8753 89
all 8754
imp 8755 89
+ 5660 1
= 8757 5660
imp 8758 89
all 8759
imp 8760 89
+ 5660 5
= 8729 8762
imp 8763 89
all 8764
imp 8765 89
imp 3152 8766
imp 8761 8767
+ 8670 1
= 8769 8670
imp 8770 89
all 8771
imp 8772 89
+ 8670 17
+ 8774 1
+ 8670 5
= 8775 8776
imp 8777 89
all 8778
imp 8779 89
imp 108 8780
imp 8773 8781
all 8782
+ 6696 1
= 8784 112
imp 8785 89
all 8786
imp 8787 89
+ 6696 17
+ 8789 1
= 8790 135
imp 8791 89
all 8792
imp 8793 89
imp 108 8794
imp 8788 8795
all 8796
all 8797
spec 144 643 1784
spec 8798 643 8799
spec 8783 380 8800
spec 8768 636 8801
spec 92 643 1784
mp 8756 8802 8803
mp 642 8804 1784
mp 8719 8751 8805
mp 8698 8713 8806
+ 952 1
= 8808 8459
imp 8809 89
all 8810
imp 8811 89
= 8690 952
imp 8813 89
all 8814
imp 8815 89
= 8704 8653
imp 8817 89
all 8818
imp 8819 89
+ 8653 1
= 8821 5
imp 8822 89
all 8823
imp 8824 89
imp 8825 8708
imp 8820 8826
+ 8670 1022
+ 8828 1
= 8829 17
imp 8830 89
all 8831
imp 8832 89
= 8829 5
imp 8834 89
all 8835
imp 8836 89
imp 108 8837
imp 8833 8838
all 8839
spec 125 8711 1784
spec 8840 646 8841
spec 8827 647 8842
* 638 168
+ 8844 1
= 8845 952
imp 8846 89
all 8847
imp 8848 89
= 8690 8844
imp 8850 89
all 8851
imp 8852 89
* 848 380
= 8704 8854
imp 8855 89
all 8856
imp 8857 89
+ 8854 1
= 8859 5
imp 8860 89
all 8861
imp 8862 89
imp 8863 8708
imp 8858 8864
* 636 6
spec 8840 8866 8841
spec 8865 646 8867
= 8711 8866
= 8689 1
imp 8870 8708
spec 110 8711 1784
spec 8871 8866 8872
= 1 8844
mulS 636 5
law 8875
refl 8866
law 8877
subst 8874 8866 8711 8876 8878
mp 8869 8873 8879
mp 8853 8868 8880
= 8859 1120
imp 8882 89
all 8883
imp 8884 89
imp 5488 8885
imp 5659 8886
= 1023 1022
imp 8888 89
all 8889
imp 8890 89
* 1022 17
+ 8892 1
= 8893 1457
imp 8894 89
all 8895
imp 8896 89
imp 108 8897
imp 8891 8898
all 8899
= 1792 112
imp 8901 89
all 8902
imp 8903 89
* 1222 17
+ 8905 1
= 8906 148
imp 8907 89
all 8908
imp 8909 89
imp 108 8910
imp 8904 8911
all 8912
all 8913
spec 157 636 1784
spec 8914 636 8915
spec 8900 6 8916
spec 8887 1 8917
mp 5655 8918 5694
mp 186 8919 1784
mp 8849 8881 8920
mp 8816 8843 8921
= 647 647
spec 8810 17 1784
mp 8923 8924 8573
intro 8925
mp 8812 8922 8926
mp 8694 8807 8927
mp 8649 8688 8928
= 647 644
= 8459 1
imp 8931 8663
spec 110 647 1784
spec 8932 644 8933
= 1 8442
refl 644
law 8936
subst 8935 644 446 1784 8937
subst 8931 446 644 8938 1784
mp 8930 8934 8939
mp 8645 8929 8940
mp 8639 8640 8941
intro 8942
imp 204 89
spec 236 1 1784
spec 235 5 8945
mp 8944 8946 1784
mp 186 8943 8947
intro 8948
dne 8949
intro 8950
intro 8951
intro 8952
gen 8953
gen 8954
gen 8955
gen 8956
gen 8957
gen 8958
mp 657 8633 8959
intro 8960
+ 5 269
= 8962 127
spec 7837 269 1784
* 5 506
+ 17 8965
= 8966 1
= 25 42
spec 15 5 1784
spec 8968 269 8969
subst 8967 270 127 8408 8970
mp 8963 8964 8971
intro 8972
mp 7839 1784 8973
intro 8974
gen 8975
mp 273 8403 8976
intro 8977
dne 8978
intro 8979
gen 8980
gen 8981
gen 8982
gen 8983
mp 635 8961 8984
intro 8985
= 7 127
imp 8987 89
all 8988
imp 8989 89
* 6 446
s 8991
* 8992 1
* 7675 17
s 8994
= 8993 8995
imp 8996 89
all 8997
imp 8998 89
imp 8990 8999
all 9000
imp 9001 89
all 9002
imp 204 450
imp 326 9004
all 9005
* 6 590
s 9007
* 9008 1
* 6292 17
s 9010
= 9009 9011
imp 9012 89
all 9013
imp 9014 89
imp 501 9015
all 9016
imp 9017 89
all 9018
imp 9019 89
imp 9006 9020
imp 441 9021
spec 520 17 1784
spec 9022 5 9023
mp 571 9024 1784
mp 578 9025 1784
+ 7680 112
= 5 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 8266 9032
imp 9033 89
imp 774 7323
imp 758 9035
all 9036
all 9037
imp 9038 89
imp 9034 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
s 8405
* 505 446
+ 9046 17
* 9045 9047
+ 446 9048
= 9049 540
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
imp 538 9054
imp 9055 89
* 7710 112
s 9057
* 7709 597
+ 9059 127
* 9058 9060
+ 597 9061
= 9062 599
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
imp 596 9067
imp 9068 89
imp 606 9069
imp 589 9070
all 9071
all 9072
imp 9073 89
imp 9056 9074
imp 9075 89
s 399
* 263 127
+ 9078 5
* 9077 9079
+ 127 9080
spec 9042 9081 1784
= 25 505
imp 9083 89
all 9084
imp 9085 89
imp 121 6523
spec 175 5 1784
spec 9087 263 9088
= 128 505
imp 9090 89
all 9091
imp 9092 89
= 25 127
imp 9094 89
all 9095
imp 9096 89
imp 7122 121
imp 2493 9098
= 128 17
imp 9100 89
all 9101
imp 9102 89
imp 108 710
imp 9103 9104
all 9105
spec 125 5 1784
spec 9106 112 9107
spec 9099 263 9108
mp 9097 9109 1784
+ 6191 1
= 9111 505
imp 9112 89
all 9113
imp 9114 89
= 128 6191
imp 9116 89
all 9117
imp 9118 89
* 51 446
= 1682 9120
imp 9121 89
all 9122
imp 9123 89
+ 9120 1
= 9125 5
imp 9126 89
all 9127
imp 9128 89
imp 9129 7122
imp 9124 9130
= 1030 17
imp 9132 89
all 9133
imp 9134 89
imp 108 7129
imp 9135 9136
all 9137
spec 125 112 1784
spec 9138 5787 9139
spec 9131 263 9140
= 112 5787
imp 3256 7122
spec 110 112 1784
spec 9143 5787 9144
= 1 6191
refl 5787
law 9147
subst 9146 5787 112 2220 9148
mp 9142 9145 9149
mp 9119 9141 9150
= 9125 643
imp 9152 89
all 9153
imp 9154 89
imp 7122 9155
imp 5236 9156
= 313 638
imp 9158 89
all 9159
imp 9160 89
+ 5376 1
= 9162 952
imp 9163 89
all 9164
imp 9165 89
imp 108 9166
imp 9161 9167
all 9168
= 9162 148
imp 9170 89
all 9171
imp 9172 89
imp 108 9173
imp 571 9174
all 9175
all 9176
spec 157 51 1784
spec 9177 168 9178
spec 9169 112 9179
spec 9157 112 9180
mp 5232 9181 5245
spec 92 112 1784
mp 2406 9182 9183
mp 9115 9151 9184
mp 9093 9110 9185
mp 9086 9089 9186
mp 538 1784 9187
* 1 9079
+ 9189 127
* 9190 264
+ 9191 5
= 9081 9192
spec 9051 9190 1784
s 548
* 9195 9047
+ 446 9196
* 1 9047
+ 9198 446
* 9199 506
+ 9200 17
= 9197 9201
s 8267
* 7674 590
+ 9204 5
* 9203 9205
+ 590 9206
* 1 9205
+ 9208 590
* 9209 7675
+ 9210 5
= 9207 9211
all 9212
s 8290
* 7709 17
+ 9215 5
* 9214 9216
+ 17 9217
* 1 9216
+ 9219 17
* 9220 7710
+ 9221 5
= 9218 9222
all 9223
all 9224
spec 533 263 1784
spec 9225 127 9226
spec 9213 5 9227
spec 9202 1 9228
mp 9193 9194 9229
intro 9230
mp 9053 9188 9231
intro 9232
mp 9056 1784 9233
= 8345 9061
imp 9235 89
all 9236
imp 9237 89
* 6856 1
= 9239 5
imp 9240 89
all 9241
imp 9242 89
+ 765 5
= 9244 6893
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 6892 9249
imp 9250 89
imp 9243 9251
imp 6900 9252
+ 9204 112
* 8995 9254
= 169 6902
imp 9256 89
all 9257
imp 9258 89
+ 6907 17
= 798 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9259 9265
imp 9266 89
* 6902 1
= 9268 5
imp 9269 89
all 9270
imp 9271 89
+ 798 5
= 9273 9260
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 9259 9278
imp 9279 89
imp 9272 9280
imp 9267 9281
all 9282
= 169 7450
imp 9284 89
all 9285
imp 9286 89
+ 7455 17
= 1036 9288
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
imp 9287 9293
imp 9294 89
* 7450 1
= 9296 5
imp 9297 89
all 9298
imp 9299 89
+ 1036 5
= 9301 9288
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9287 9306
imp 9307 89
imp 9300 9308
imp 9295 9309
all 9310
all 9311
= 1179 540
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 538 9317
imp 9318 89
+ 1179 5
= 9320 540
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 538 9325
imp 9326 89
imp 552 9327
imp 9319 9328
all 9329
all 9330
all 9331
spec 566 590 1784
spec 9332 446 9333
spec 9312 5 9334
spec 9283 1 9335
spec 9253 9255 9336
mp 606 9337 1784
= 8345 9058
imp 9339 89
all 9340
imp 9341 89
* 848 597
s 9343
* 9344 127
s 9345
= 9239 9346
imp 9347 89
all 9348
imp 9349 89
* 9346 5
= 9239 9351
imp 9352 89
all 9353
imp 9354 89
imp 9350 9355
= 9268 17
imp 9357 89
all 9358
imp 9359 89
= 9268 69
imp 9361 89
all 9362
imp 9363 89
imp 9360 9364
all 9365
spec 346 8992 1784
spec 9366 8995 9367
spec 9356 9254 9368
= 7 590
imp 9370 89
all 9371
imp 9372 89
* 6 597
s 9374
* 9375 1
= 9376 9346
imp 9377 89
all 9378
imp 9379 89
imp 9373 9380
spec 9381 5 1784
mp 589 9382 1784
mp 9342 9369 9383
mp 9238 9338 9384
intro 9385
intro 9386
gen 9387
gen 9388
mp 9073 9234 9389
intro 9390
mp 9076 9082 9391
intro 9392
mp 9044 1784 9393
intro 9394
gen 9395
mp 9003 9026 9396
intro 9397
dne 9398
intro 9399
intro 9400
intro 9401
gen 9402
gen 9403
gen 9404
gen 9405
mp 630 8986 9406
intro 9407
mp 538 1784 1784
intro 9409
intro 9410
mp 546 1784 9411
intro 9412
dne 9413
mp 538 1784 9414
mp 544 1784 1784
intro 9416
intro 9417
mp 546 1784 9418
intro 9419
dne 9420
+ 590 17
= 9422 9027
imp 9423 89
all 9424
imp 9425 89
= 8267 17
imp 9427 89
all 9428
+ 7715 127
= 2407 9430
imp 9431 89
all 9432
imp 9433 89
* 8 7675
+ 9435 112
= 9422 9436
spec 9432 8 1784
* 18 7710
+ 9439 127
= 7376 9440
* 5 7675
+ 9442 112
subst 4455 590 9443 1784 4564
* 17 7710
+ 9445 127
+ 9446 1
= 9447 9440
* 7710 5
= 1 9449
refl 8267
law 9451
subst 9450 8267 17 1784 9452
subst 1790 17 8267 9453 1896
+ 9446 9449
= 9455 1
* 127 446
* 1 9457
* 5 9457
+ 3282 112
+ 9459 9460
+ 5 9461
+ 4566 9462
+ 9458 9463
+ 1 9464
= 1 9440
= 9440 1
+ 9459 3282
+ 5 9468
+ 4566 9469
+ 9458 9470
+ 1 9471
+ 9472 112
* 446 590
* 5 9474
* 17 9474
+ 9476 3284
+ 17 9477
+ 4255 9478
+ 9475 9479
+ 5 9480
+ 9481 127
= 9482 1
+ 9471 112
+ 1 9484
+ 9480 127
+ 5 9486
= 9487 8
= 9486 1
+ 9470 112
+ 9458 9490
+ 9479 127
+ 9475 9492
+ 9475 1
= 9493 9494
= 9492 1
+ 9469 112
+ 4566 9497
+ 9478 127
+ 4255 9499
+ 4255 1
= 9500 9501
= 9499 1
+ 9468 112
+ 5 9504
+ 9477 127
+ 17 9506
= 9507 25
+ 9477 1
+ 3284 1
+ 9476 9510
= 9509 9511
* 590 597
* 112 9513
+ 9514 5
+ 9515 1
+ 9514 8
= 9516 9517
all 9518
spec 23 9459 1784
spec 9519 3282 9520
spec 9512 112 9521
refl 9505
law 9523
subst 9508 9504 9461 9522 9524
+ 9478 1
+ 17 9509
= 9526 9527
+ 112 8
= 159 9529
all 9530
spec 23 5 1784
spec 9531 9468 9532
spec 9528 112 9533
subst 9503 9505 9462 9525 9534
refl 9498
law 9536
subst 9502 9497 9462 9535 9537
+ 9479 1
+ 4255 9526
= 9539 9540
+ 4257 5
+ 9542 1
+ 4257 8
= 9543 9544
all 9545
spec 23 4566 1784
spec 9546 9469 9547
spec 9541 112 9548
subst 9496 9498 9463 9538 9549
refl 9491
law 9551
subst 9495 9490 9463 9550 9552
+ 9480 1
+ 9475 9539
= 9554 9555
* 17 9513
+ 9557 5
+ 9558 1
+ 9557 8
= 9559 9560
all 9561
spec 23 9458 1784
spec 9562 9470 9563
spec 9556 112 9564
subst 9489 9491 9464 9553 9565
refl 9485
law 9567
subst 9488 9484 9464 9566 9568
+ 9481 1
+ 5 9554
= 9570 9571
spec 23 1 1784
spec 22 9471 9573
spec 9572 112 9574
subst 9483 9485 9465 9569 9575
= 9440 4772
= 9439 1
+ 9457 446
+ 51 9579
* 13 9580
+ 5 17
+ 9474 590
+ 51 9583
* 9582 9584
= 9585 1
+ 9458 4566
+ 1 9587
+ 9588 9469
+ 9475 4255
+ 5 9590
+ 9591 9478
= 9592 1
+ 9587 9469
+ 1 9594
+ 9590 9478
+ 5 9596
= 9597 8
+ 9590 1
+ 9475 9501
= 9599 9600
spec 9562 4566 9563
spec 9601 9469 9602
refl 9595
law 9604
subst 9598 9594 9471 9603 9605
+ 9591 1
+ 5 9599
= 9607 9608
spec 22 9587 9573
spec 9609 9469 9610
subst 9593 9595 9472 9606 9611
* 1 9580
* 5 9580
+ 9613 9614
* 5 9584
* 17 9584
+ 9616 9617
= 9618 1
+ 9588 9614
+ 9591 9617
= 9621 9607
= 9617 1
* 5 9579
+ 2871 9624
* 17 51
* 17 9583
+ 9626 9627
= 9628 1
+ 5 9624
+ 17 9627
= 9631 25
+ 9474 1
* 17 9633
+ 9476 70
= 9634 9635
* 112 8
+ 148 335
= 9637 9638
all 9639
spec 74 5 1784
spec 9640 9457 9641
spec 9636 446 9642
refl 9630
law 9644
subst 9632 9624 9468 9643 9645
+ 1 9627
= 9628 9647
spec 53 5 1784
refl 9625
law 9650
subst 9648 2871 5 9649 9651
subst 9629 9630 9469 9646 9652
* 17 313
+ 9626 70
= 9654 9655
spec 9640 51 9641
spec 9656 9579 9657
subst 9623 9625 9469 9653 9658
refl 9620
law 9660
subst 9622 9614 9469 9659 9661
+ 1 9617
= 9618 9663
= 9616 1
* 1 9579
+ 52 9666
* 5 9583
+ 2871 9668
= 9669 1
+ 1 9666
+ 5 9668
= 9672 8
* 5 9633
+ 9475 59
= 9674 9675
spec 74 1 1784
spec 73 9457 9677
spec 9676 446 9678
refl 9671
law 9680
subst 9673 9666 9587 9679 9681
+ 1 9668
= 9669 9683
refl 9667
law 9685
subst 9684 52 1 2874 9686
subst 9670 9671 9588 9682 9687
* 5 313
+ 2871 59
= 9689 9690
spec 73 51 9677
spec 9691 9579 9692
subst 9665 9667 9588 9688 9693
refl 9615
law 9695
subst 9664 9613 9588 9694 9696
subst 9619 9620 9589 9662 9697
* 9582 1
+ 59 70
= 9699 9700
spec 80 1 1784
spec 79 5 9702
spec 9701 9580 9703
subst 9586 9615 9589 9698 9704
subst 9586 9589 9472 9612 9705
* 13 7675
* 9582 7710
= 9708 9699
= 7710 1
+ 9579 51
+ 9583 51
= 9712 1
+ 51 446
+ 9457 9714
+ 9474 313
+ 51 9633
= 9716 9717
+ 9513 8
+ 9513 1
+ 5 9720
= 9719 9721
all 9722
spec 34 9457 1784
spec 9723 51 9724
spec 9718 446 9725
+ 446 51
+ 9457 9727
+ 590 51
+ 9474 9729
= 9730 9633
+ 1 590
= 1030 9732
spec 15 446 1784
spec 9733 51 9734
refl 9728
law 9736
subst 9731 9727 9714 9735 9737
+ 9583 1
+ 9474 1030
= 9739 9740
+ 9513 5
+ 9742 1
= 9743 9719
all 9744
spec 23 9457 1784
spec 9745 446 9746
spec 9741 51 9747
subst 9713 9728 9715 9738 9748
subst 9713 9715 9580 9726 9749
s 9579
= 1 9712
+ 9579 0
s 9753
+ 9583 0
s 9755
= 9756 193
add0 9579
law 9758
refl 9754
law 9760
subst 9757 9753 9579 9759 9761
addS 9579 0
law 9763
subst 9713 9754 9751 9762 9764
refl 9711
law 9766
subst 9752 9711 9751 9765 9767
= 7710 193
= 7709 1
+ 51 127
* 9771 446
* 9714 590
= 9773 1
+ 446 9457
spec 9733 9457 9734
+ 9120 9457
* 51 590
+ 9778 9474
+ 1 9474
= 9779 9780
spec 56 446 1784
refl 9777
law 9783
subst 9781 9120 446 9782 9784
* 9714 1
* 446 1
+ 55 9787
= 9786 9788
+ 51 5
* 9790 1
+ 55 59
= 9791 9792
all 9793
spec 80 51 1784
spec 9794 127 9795
spec 9789 446 9796
subst 9774 9777 9775 9785 9797
subst 9774 9775 9579 9776 9798
= 7709 3275
= 638 1
+ 127 51
= 1682 4777
spec 15 127 1784
spec 9803 51 9804
= 1 9727
= 9727 1
s 2697
+ 446 0
s 9809
= 9810 193
add0 127
law 9812
refl 9808
law 9814
subst 9811 2697 127 9813 9815
addS 127 0
law 9817
subst 9807 9808 636 9816 9818
refl 9802
law 9820
subst 9806 9802 636 9819 9821
subst 9801 9802 9771 9805 9822
refl 7674
law 9824
subst 9800 636 9771 9823 9825
subst 9770 9772 9579 9799 9826
refl 7675
law 9828
subst 9769 7674 9579 9827 9829
subst 9710 9751 9711 9768 9830
subst 9710 9711 9580 9750 9831
refl 9707
law 9833
subst 9709 7675 9580 9832 9834
= 9439 7715
spec 8968 1 8969
refl 9435
law 9838
subst 9836 8 13 9837 9839
subst 9578 9707 9581 9835 9840
subst 9578 9581 9472 9706 9841
refl 9436
law 9843
subst 9577 9435 9472 9842 9844
subst 9467 9473 9465 9576 9845
subst 9466 9436 9465 9846 9844
+ 9462 9588
+ 3284 127
+ 9476 9849
+ 17 9850
+ 9851 9591
= 9852 1
+ 4566 9461
+ 9458 9854
+ 1 9855
+ 5 9856
+ 4255 9850
+ 9475 9858
+ 5 9859
+ 17 9860
= 9861 1
+ 5 9855
+ 1 9863
+ 17 9859
+ 5 9865
= 9866 8
= 9865 1
+ 5 9854
+ 9458 9869
+ 17 9858
+ 9475 9871
= 9872 9494
+ 17 9501
+ 4255 25
= 9874 9875
+ 5 113
= 9529 9877
all 9878
spec 34 5 1784
spec 9879 4566 9880
spec 9876 9461 9881
refl 9870
law 9883
subst 9873 9869 9463 9882 9884
+ 17 9494
+ 9475 25
= 9886 9887
spec 9879 9458 9880
spec 9888 9854 9889
subst 9868 9870 9464 9885 9890
refl 9864
law 9892
subst 9867 9863 9464 9891 9893
spec 9879 1 9880
spec 32 9855 9895
subst 9862 9864 9465 9894 9896
+ 9461 9588
+ 5 9898
+ 9850 9591
+ 17 9900
= 9901 25
= 9900 1
+ 4566 9460
+ 9458 9904
+ 1 9905
+ 9459 9906
+ 4255 9849
+ 9475 9908
+ 5 9909
+ 9476 9910
= 9911 1
+ 9459 9905
+ 1 9913
+ 9476 9909
+ 5 9915
= 9916 8
= 9915 1
+ 9459 9904
+ 9458 9919
+ 9476 9908
+ 9475 9921
= 9922 9494
+ 9476 9501
+ 9476 1
+ 4255 9925
= 9924 9926
+ 9514 1
+ 5 9928
= 9517 9929
all 9930
spec 34 9459 1784
spec 9931 4566 9932
spec 9927 9460 9933
refl 9920
law 9935
subst 9923 9919 9854 9934 9936
+ 9476 9494
+ 9475 9925
= 9938 9939
spec 9931 9458 9932
spec 9940 9904 9941
subst 9918 9920 9855 9937 9942
refl 9914
law 9944
subst 9917 9913 9855 9943 9945
+ 9476 8
+ 5 9925
= 9947 9948
spec 9931 1 9932
spec 9949 9905 9950
subst 9912 9914 9856 9946 9951
+ 9460 9588
+ 9459 9953
+ 9849 9591
+ 9476 9955
= 9956 9925
= 9955 1
+ 4566 112
+ 9458 9959
+ 1 9960
+ 3282 9961
+ 4255 127
+ 9475 9963
+ 5 9964
+ 3284 9965
= 9966 1
+ 3282 9960
+ 1 9968
+ 3284 9964
+ 5 9970
= 9971 8
= 9970 1
+ 3282 9959
+ 9458 9974
+ 3284 9963
+ 9475 9976
= 9977 9494
+ 3284 9501
+ 4255 9510
= 9979 9980
* 112 597
+ 9982 8
+ 9982 1
+ 5 9984
= 9983 9985
all 9986
spec 34 3282 1784
spec 9987 4566 9988
spec 9981 112 9989
refl 9975
law 9991
subst 9978 9974 9904 9990 9992
+ 3284 9494
+ 9475 9510
= 9994 9995
spec 9987 9458 9988
spec 9996 9959 9997
subst 9973 9975 9905 9993 9998
refl 9969
law 10000
subst 9972 9968 9905 9999 10001
+ 3284 8
+ 5 9510
= 10003 10004
spec 9987 1 9988
spec 10005 9960 10006
subst 9967 9969 9906 10002 10007
+ 112 9588
+ 3282 10009
+ 127 9591
+ 3284 10011
= 10012 9510
= 10011 1
+ 112 9587
+ 1 10015
+ 127 9590
+ 5 10017
= 10018 8
= 10017 1
+ 112 4566
+ 9458 10021
+ 127 4255
+ 9475 10023
= 10024 9494
= 128 4772
spec 15 112 1784
spec 10026 4566 10027
refl 10022
law 10029
subst 10025 10021 9959 10028 10030
+ 127 9494
+ 9475 128
= 10032 10033
+ 446 8
+ 5 1682
= 10035 10036
all 10037
spec 34 112 1784
spec 10038 9458 10039
spec 10034 4566 10040
subst 10020 10022 9960 10031 10041
refl 10016
law 10043
subst 10019 10015 9960 10042 10044
+ 127 8
+ 5 128
= 10046 10047
spec 10038 1 10039
spec 10048 9587 10049
subst 10014 10016 9961 10045 10050
refl 10010
law 10052
subst 10013 10009 9961 10051 10053
+ 9849 1
+ 3284 128
= 10055 10056
+ 9982 5
+ 10058 1
= 10059 9983
all 10060
spec 23 3282 1784
spec 10061 112 10062
spec 10057 9588 10063
subst 9958 10010 9962 10054 10064
subst 9958 9962 9906 10008 10065
refl 9954
law 10067
subst 9957 9953 9906 10066 10068
+ 9850 1
+ 9476 10055
= 10070 10071
spec 9519 9460 9520
spec 10072 9588 10073
subst 9903 9954 9907 10069 10074
subst 9903 9907 9856 9952 10075
refl 9899
law 10077
subst 9902 9898 9856 10076 10078
+ 9851 1
+ 17 10070
= 10080 10081
spec 9531 9461 9532
spec 10082 9588 10083
subst 9853 9899 9857 10079 10084
subst 9853 9857 9465 9897 10085
+ 9462 8267
+ 9851 9449
= 10088 10080
= 9449 1
* 9580 1
* 9584 5
= 10092 1
* 9579 1
+ 55 10094
* 9583 5
+ 244 10096
= 10097 1
+ 1 10094
+ 5 10096
= 10100 8
= 10096 1
* 9457 1
+ 10103 9787
* 9474 5
+ 10105 4263
= 10106 1
+ 9458 9787
+ 9475 4263
= 10109 9494
spec 3276 1 3277
refl 10108
law 10112
subst 10110 9787 4566 10111 10113
+ 1 4263
= 10106 10115
= 10105 1
* 127 4566
* 446 4255
= 10119 1
* 1 127
* 10121 446
* 3282 1
* 5 9787
= 10123 10124
spec 86 1 1784
spec 85 127 10126
spec 10125 446 10127
* 127 1
* 10129 446
* 3295 590
= 10131 3275
= 9787 4566
spec 66 127 1784
spec 10133 1 10134
refl 10130
law 10136
subst 10132 10129 10121 10135 10137
= 1 10131
* 3295 1
* 446 59
= 10140 10141
* 4263 1
* 590 59
= 10143 10144
all 10145
spec 86 127 1784
spec 10146 1 10147
spec 10142 446 10148
subst 10139 10130 10118 10149 10137
subst 10120 10130 10122 10138 10150
subst 10120 10122 9458 10128 10151
* 127 9787
* 446 4263
= 10154 9787
refl 10153
law 10156
subst 10155 9787 4566 10111 10157
* 9474 1
* 446 3248
= 10159 10160
spec 10146 446 10147
spec 10161 1 10162
subst 10117 10153 10118 10158 10163
subst 10117 10118 9458 10152 10164
refl 10104
law 10166
subst 10116 10103 9458 10165 10167
subst 10107 10108 9587 10114 10168
* 9583 1
+ 10159 3248
= 10170 10171
* 9742 1
* 9513 1
+ 10174 59
= 10173 10175
all 10176
spec 80 9457 1784
spec 10177 446 10178
spec 10172 1 10179
subst 10102 10104 9587 10169 10180
refl 10099
law 10182
subst 10101 10094 9587 10181 10183
+ 1 10096
= 10097 10185
spec 56 1 1784
refl 10095
law 10188
subst 10186 55 1 10187 10189
subst 10098 10099 9588 10184 10190
* 9584 1
+ 55 10170
= 10192 10193
spec 9794 9579 9795
spec 10194 1 10195
subst 10093 10095 9588 10191 10196
= 9449 64
subst 10198 7675 9580 9832 9452
subst 10090 10091 9588 10197 10199
refl 10087
law 10201
subst 10089 8267 9588 10200 10202
+ 1 9449
= 9455 10204
= 9446 1
= 9446 4772
= 9445 1
= 9445 70
refl 9442
law 10210
subst 10209 7675 9580 9832 10211
subst 10208 9614 9469 9659 10212
refl 9443
law 10214
subst 10207 9442 9469 10213 10215
subst 10206 9497 9462 9535 10216
+ 9443 8267
refl 10218
law 10219
subst 10205 9443 9462 10217 10220
subst 9456 10087 9848 10203 10221
subst 9456 9848 9465 10086 10222
subst 9456 9465 9436 9847 10223
subst 9448 8267 17 9454 10224
subst 9441 9443 590 9444 10225
mp 9437 9438 10226
intro 10227
mp 9434 1784 10228
intro 10229
gen 10230
mp 9429 1784 10231
intro 10232
dne 10233
mp 9426 1784 10234
intro 10235
gen 10236
mp 543 9421 10237
intro 10238
dne 10239
mp 557 9415 10240
intro 10241
intro 10242
intro 10243
gen 10244
gen 10245
gen 10246
gen 10247
gen 10248
mp 567 9408 10249
intro 10250
+ 4446 17
* 741 10252
+ 112 10253
= 10254 1
* 5 112
* 1 10256
* 1 3267
* 112 112
* 17 10259
* 1 10260
+ 17 3267
+ 5 10262
+ 10261 10263
+ 10258 10264
+ 10257 10265
+ 64 10266
* 5 10252
+ 10268 112
* 10269 636
+ 10270 17
= 1 10271
= 10271 1
+ 10261 10262
+ 10258 10274
+ 10257 10275
+ 64 10276
+ 10277 5
* 17 127
* 5 10279
* 112 127
* 5 10281
* 127 127
* 112 10283
* 5 10284
+ 112 10281
+ 10285 10286
+ 10282 10287
+ 10280 10288
+ 3265 10289
+ 10290 17
= 10291 1
+ 10276 5
+ 64 10293
+ 10289 17
+ 3265 10295
+ 3265 1
= 10296 10297
= 10295 1
+ 10275 5
+ 10257 10300
+ 10288 17
+ 10280 10302
+ 10280 1
= 10303 10304
= 10302 1
+ 10274 5
+ 10258 10307
+ 10287 17
+ 10282 10309
+ 10282 1
= 10310 10311
= 10309 1
+ 10262 5
+ 10261 10314
+ 10286 17
+ 10285 10316
+ 10285 1
= 10317 10318
= 10316 1
+ 5 3267
+ 17 10321
+ 112 25
+ 17 113
= 10323 10324
all 10048
spec 34 17 1784
spec 10326 5 10327
spec 10325 3267 10328
+ 3267 5
+ 17 10330
+ 10281 17
+ 112 10332
= 10333 113
+ 10281 1
+ 1 10281
= 10335 10336
spec 15 3267 1784
spec 10337 5 10338
refl 10331
law 10340
subst 10334 10330 10321 10339 10341
+ 10286 1
+ 112 10335
= 10343 10344
+ 7193 1
= 10346 10046
all 10347
spec 23 17 1784
spec 10348 3267 10349
spec 10345 5 10350
subst 10320 10331 10322 10342 10351
subst 10320 10322 10263 10329 10352
refl 10315
law 10354
subst 10319 10314 10263 10353 10355
+ 10287 1
+ 10285 10343
= 10357 10358
* 446 446
* 127 10360
* 17 10361
+ 10362 5
+ 10363 1
+ 10362 8
= 10364 10365
all 10366
spec 23 10261 1784
spec 10367 10262 10368
spec 10359 5 10369
subst 10313 10315 10264 10356 10370
refl 10308
law 10372
subst 10312 10307 10264 10371 10373
+ 10288 1
+ 10282 10357
= 10375 10376
* 17 9457
+ 10378 5
+ 10379 1
+ 10378 8
= 10380 10381
all 10382
spec 23 10258 1784
spec 10383 10274 10384
spec 10377 5 10385
subst 10306 10308 10265 10374 10386
refl 10301
law 10388
subst 10305 10300 10265 10387 10389
+ 10289 1
+ 10280 10375
= 10391 10392
* 112 446
* 17 10394
+ 10395 5
+ 10396 1
+ 10395 8
= 10397 10398
all 10399
spec 23 10257 1784
spec 10400 10275 10401
spec 10393 5 10402
subst 10299 10301 10266 10390 10403
refl 10294
law 10405
subst 10298 10293 10266 10404 10406
+ 10290 1
+ 3265 10391
= 10408 10409
+ 10330 1
+ 3267 8
= 10411 10412
all 10413
spec 23 64 1784
spec 10414 10276 10415
spec 10410 5 10416
subst 10292 10294 10267 10407 10417
= 10271 42
= 10270 1
+ 10258 17
+ 64 10421
+ 51 112
* 10422 10423
+ 10282 112
+ 3265 10425
* 10426 9771
= 10427 1
+ 64 10257
+ 10429 10275
+ 3265 10280
+ 10431 1
+ 3265 10304
= 10432 10433
spec 10414 10257 10415
spec 10434 10275 10435
* 64 10423
* 10421 10423
+ 10437 10438
* 3265 9771
* 10425 9771
+ 10440 10441
= 10442 1
+ 10429 10438
+ 10431 10441
= 10445 10432
= 10441 1
+ 10258 10261
+ 10448 10262
+ 10282 10285
+ 10450 1
+ 10282 10318
= 10451 10452
spec 10383 10261 10384
spec 10453 10262 10454
* 10258 10423
* 17 10423
+ 10456 10457
* 10282 9771
* 112 9771
+ 10459 10460
= 10461 1
+ 10448 10457
+ 10450 10460
= 10464 10451
= 10460 1
+ 9626 3267
* 112 51
+ 10468 10281
= 10469 10336
spec 53 17 1784
refl 10467
law 10472
subst 10470 9626 17 10471 10473
* 112 313
+ 10468 335
= 10475 10476
* 127 8
* 127 5
+ 10479 10129
= 10478 10480
all 10481
spec 74 17 1784
spec 10482 51 10483
spec 10477 112 10484
subst 10466 10467 10262 10474 10485
refl 10463
law 10487
subst 10465 10457 10262 10486 10488
+ 1 10460
= 10461 10490
= 10459 1
* 10258 51
* 10258 112
+ 10493 10494
* 10282 51
* 10282 127
+ 10496 10497
= 10498 1
+ 10258 10494
+ 10282 10497
= 10501 10311
= 10497 1
* 3267 112
* 1 10504
* 10281 127
* 5 10506
= 10507 59
* 10281 1
* 112 10129
= 10509 10510
* 10479 1
* 127 59
= 10512 10513
all 10514
spec 86 17 1784
spec 10515 112 10516
spec 10511 112 10517
refl 10505
law 10519
subst 10508 10504 10260 10518 10520
* 10282 1
* 5 10509
= 10522 10523
spec 85 3267 10126
spec 10524 112 10525
subst 10503 10505 10261 10521 10526
refl 10500
law 10528
subst 10502 10494 10261 10527 10529
+ 1 10497
= 10498 10531
spec 53 10258 1784
refl 10495
law 10534
subst 10532 10493 10258 10533 10535
subst 10499 10500 10448 10530 10536
* 10282 313
+ 10496 10522
= 10538 10539
* 10378 8
* 10378 5
* 10378 1
+ 10542 10543
= 10541 10544
all 10545
spec 74 10258 1784
spec 10546 51 10547
spec 10540 112 10548
subst 10492 10495 10448 10537 10549
refl 10458
law 10551
subst 10491 10456 10448 10550 10552
subst 10462 10463 10449 10489 10553
* 10425 1
+ 10522 335
= 10555 10556
* 10379 1
+ 10543 59
= 10558 10559
all 10560
spec 80 10258 1784
spec 10561 17 10562
spec 10557 10423 10563
subst 10447 10458 10449 10554 10564
subst 10447 10449 10275 10455 10565
refl 10444
law 10567
subst 10446 10438 10275 10566 10568
+ 1 10441
= 10442 10570
= 10440 1
* 64 51
* 64 112
+ 10573 10574
* 3265 51
* 3265 127
+ 10576 10577
= 10578 1
+ 64 10574
+ 3265 10577
= 10581 10297
* 3265 1
* 5 70
= 10583 10584
spec 85 5 10126
spec 10585 112 10586
refl 10580
law 10588
subst 10582 10574 10257 10587 10589
+ 1 10577
= 10578 10591
spec 53 64 1784
refl 10575
law 10594
subst 10592 10573 64 10593 10595
subst 10579 10580 10429 10590 10596
* 3265 313
+ 10576 10583
= 10598 10599
* 3267 8
* 3267 5
+ 10602 3331
= 10601 10603
all 10604
spec 74 64 1784
spec 10605 51 10606
spec 10600 112 10607
subst 10572 10575 10429 10597 10608
refl 10439
law 10610
subst 10571 10437 10429 10609 10611
subst 10443 10444 10430 10569 10612
* 10426 1
+ 10583 10555
= 10614 10615
* 10330 1
+ 3331 59
= 10617 10618
all 10619
spec 80 64 1784
spec 10620 10421 10621
spec 10616 10423 10622
subst 10428 10439 10430 10613 10623
subst 10428 10430 10277 10436 10624
* 10422 380
* 10426 636
= 10627 10614
= 636 1
+ 112 51
spec 10026 51 10027
= 1 9802
= 9802 1
s 2616
= 9808 193
add0 112
law 10636
refl 10634
law 10638
subst 10635 2616 112 10637 10639
addS 112 0
law 10641
subst 10633 10634 380 10640 10642
refl 10630
law 10644
subst 10632 10630 380 10643 10645
subst 10629 10630 10423 10631 10646
refl 10626
law 10648
subst 10628 380 10423 10647 10649
* 1 636
= 10270 10651
= 10269 1
+ 64 10258
+ 10654 17
+ 3265 10282
+ 10656 1
+ 3265 10311
= 10657 10658
spec 10414 10258 10415
spec 10659 17 10660
= 10269 7376
= 10268 1
* 1 10321
* 5 25
+ 3265 59
= 10665 10666
spec 73 5 9677
spec 10667 3267 10668
= 10268 59
= 10252 1
= 10252 42
= 10129 10121
spec 66 112 1784
spec 10673 17 10674
refl 523
law 10676
subst 10672 430 3267 10675 10677
subst 10671 10330 10321 10339 10678
refl 526
law 10680
subst 10670 523 10321 10679 10681
subst 10663 10664 10654 10669 10682
refl 527
law 10684
subst 10662 526 10654 10683 10685
subst 10653 10655 10422 10661 10686
refl 528
law 10688
subst 10652 527 10422 10687 10689
subst 10420 10626 10424 10650 10690
subst 10420 10424 10277 10625 10691
refl 529
law 10693
subst 10419 528 10277 10692 10694
subst 10273 10278 10267 10418 10695
subst 10272 529 10267 10696 10694
+ 10261 10321
+ 10258 10698
+ 10257 10699
+ 64 10700
+ 17 10701
+ 17 10281
+ 10285 10703
+ 10282 10704
+ 10280 10705
+ 3265 10706
+ 112 10707
= 10708 1
+ 17 10700
+ 64 10710
+ 112 10706
+ 3265 10712
= 10713 10297
= 10712 1
+ 17 10699
+ 10257 10716
+ 112 10705
+ 10280 10718
= 10719 10304
= 10718 1
+ 17 10698
+ 10258 10722
+ 112 10704
+ 10282 10724
= 10725 10311
= 10724 1
+ 10261 10322
+ 112 10703
+ 10285 10729
= 10730 10318
refl 10728
law 10732
subst 10731 10322 10263 10329 10733
+ 112 10318
+ 10285 113
= 10735 10736
spec 10326 10261 10327
spec 10737 10321 10738
subst 10727 10728 10264 10734 10739
refl 10723
law 10741
subst 10726 10722 10264 10740 10742
+ 112 10311
+ 10282 113
= 10744 10745
spec 10326 10258 10327
spec 10746 10698 10747
subst 10721 10723 10265 10743 10748
refl 10717
law 10750
subst 10720 10716 10265 10749 10751
+ 112 10304
+ 10280 113
= 10753 10754
spec 10326 10257 10327
spec 10755 10699 10756
subst 10715 10717 10266 10752 10757
refl 10711
law 10759
subst 10714 10710 10266 10758 10760
+ 112 10297
+ 3265 113
= 10762 10763
spec 10326 64 10327
spec 10764 10700 10765
subst 10709 10711 10267 10761 10766
= 10254 113
= 10253 1
+ 1 3299
+ 51 10770
* 10771 10321
* 5 127
+ 5 10773
+ 51 10774
* 10775 10703
= 10776 1
+ 10257 10448
+ 64 10778
+ 10321 10779
+ 10280 10450
+ 3265 10781
+ 10703 10782
= 10783 1
+ 10261 3267
+ 10258 10785
+ 10257 10786
+ 64 10787
+ 5 10788
+ 10285 10281
+ 10282 10790
+ 10280 10791
+ 3265 10792
+ 17 10793
= 10794 1
+ 5 10787
+ 64 10796
+ 17 10792
+ 3265 10798
= 10799 10297
= 10798 1
+ 5 10786
+ 10257 10802
+ 17 10791
+ 10280 10804
= 10805 10304
= 10804 1
+ 5 10785
+ 10258 10808
+ 17 10790
+ 10282 10810
= 10811 10311
+ 17 10318
+ 10285 25
= 10813 10814
spec 9879 10261 9880
spec 10815 3267 10816
refl 10809
law 10818
subst 10812 10808 10698 10817 10819
+ 17 10311
+ 10282 25
= 10821 10822
spec 9879 10258 9880
spec 10823 10785 10824
subst 10807 10809 10699 10820 10825
refl 10803
law 10827
subst 10806 10802 10699 10826 10828
+ 17 10304
+ 10280 25
= 10830 10831
spec 9879 10257 9880
spec 10832 10786 10833
subst 10801 10803 10700 10829 10834
refl 10797
law 10836
subst 10800 10796 10700 10835 10837
+ 17 10297
+ 3265 25
= 10839 10840
spec 9879 64 9880
spec 10841 10787 10842
subst 10795 10797 10701 10838 10843
+ 3267 10779
+ 5 10845
+ 10281 10782
+ 17 10847
= 10848 25
= 10847 1
+ 3267 10778
+ 64 10851
+ 10281 10781
+ 3265 10853
= 10854 10297
= 10853 1
+ 3267 10448
+ 10257 10857
+ 10281 10450
+ 10280 10859
= 10860 10304
= 10859 1
+ 3267 10261
+ 10258 10863
+ 10281 10285
+ 10282 10865
= 10866 10311
spec 10337 10261 10338
refl 10864
law 10869
subst 10867 10863 10785 10868 10870
+ 10281 10311
+ 10282 10335
= 10872 10873
+ 9457 8
+ 9457 1
+ 5 10876
= 10875 10877
all 10878
spec 34 3267 1784
spec 10879 10258 10880
spec 10874 10261 10881
subst 10862 10864 10786 10871 10882
refl 10858
law 10884
subst 10861 10857 10786 10883 10885
+ 10281 10304
+ 10280 10335
= 10887 10888
spec 10879 10257 10880
spec 10889 10448 10890
subst 10856 10858 10787 10886 10891
refl 10852
law 10893
subst 10855 10851 10787 10892 10894
+ 10281 10297
+ 3265 10335
= 10896 10897
spec 10879 64 10880
spec 10898 10778 10899
subst 10850 10852 10788 10895 10900
refl 10846
law 10902
subst 10849 10845 10788 10901 10903
+ 10703 1
+ 17 10335
= 10905 10906
spec 9531 3267 9532
spec 10907 10779 10908
subst 10784 10846 10789 10904 10909
subst 10784 10789 10701 10844 10910
* 51 10321
* 10770 10321
+ 10912 10913
* 51 10703
* 10774 10703
+ 10915 10916
= 10917 1
+ 10321 10913
+ 10703 10916
= 10920 10905
= 10916 1
+ 10257 10261
+ 10654 10923
+ 10280 10285
+ 10656 10925
= 10926 1
+ 10258 10923
+ 64 10928
+ 10282 10925
+ 3265 10930
= 10931 10297
+ 10282 10304
+ 10280 10311
= 10933 10934
+ 10378 1
+ 5 10936
= 10381 10937
all 10938
spec 34 10258 1784
spec 10939 10257 10940
spec 10935 10261 10941
refl 10929
law 10943
subst 10932 10928 10778 10942 10944
spec 10659 10923 10660
subst 10927 10929 10779 10945 10946
* 3299 10321
+ 10664 10948
* 5 10703
* 10773 10703
+ 10950 10951
= 10952 1
+ 10654 10948
+ 10656 10951
= 10955 10657
= 10951 1
* 3299 5
* 3299 3267
+ 10958 10959
* 10773 17
* 10773 10281
+ 10961 10962
= 10963 1
+ 10257 10959
+ 10280 10962
= 10966 10304
= 10962 1
* 112 3267
* 1 10969
* 127 10281
* 5 10971
= 10972 59
= 10971 1
* 430 112
* 4446 127
= 10976 10121
refl 10975
law 10978
subst 10977 430 3267 10675 10979
= 1 10976
* 4446 1
* 127 335
= 10982 10983
all 10142
spec 86 112 1784
spec 10985 17 10986
spec 10984 112 10987
subst 10981 10975 10969 10988 10979
subst 10974 10975 10504 10980 10989
subst 10974 10504 10260 10518 10990
refl 10970
law 10992
subst 10973 10969 10260 10991 10993
* 10773 1
* 5 10129
= 10995 10996
spec 85 112 10126
spec 10997 3267 10998
subst 10968 10970 10261 10994 10999
refl 10965
law 11001
subst 10967 10959 10261 11000 11002
+ 1 10962
= 10963 11004
= 10961 1
* 1 148
* 5 146
= 11008 59
spec 10673 5 10674
refl 11007
law 11011
subst 11009 148 10256 11010 11012
spec 10997 5 10998
subst 11006 11007 10257 11013 11014
refl 10960
law 11016
subst 11005 10958 10257 11015 11017
subst 10964 10965 10923 11003 11018
* 10773 25
+ 10961 10995
= 11020 11021
* 3260 8
* 3260 5
* 3260 1
+ 11024 11025
= 11023 11026
all 11027
spec 74 3299 1784
spec 11028 5 11029
spec 11022 3267 11030
subst 10957 10960 10923 11019 11031
refl 10954
law 11033
subst 10956 10948 10923 11032 11034
+ 1 10951
= 10952 11036
refl 10949
law 11038
subst 11037 10664 10654 10669 11039
subst 10953 10954 10924 11035 11040
* 10774 1
+ 59 10995
= 11042 11043
spec 79 3299 9702
spec 11044 10321 11045
subst 10922 10949 10924 11041 11046
subst 10922 10924 10779 10947 11047
refl 10919
law 11049
subst 10921 10913 10779 11048 11050
+ 1 10916
= 10917 11052
= 10915 1
* 51 3267
+ 244 11055
* 51 10281
+ 5376 11057
= 11058 1
+ 5 11055
+ 17 11057
= 11061 25
spec 56 3267 1784
refl 11060
law 11064
subst 11062 11055 3267 11063 11065
+ 1 11057
= 11058 11067
spec 56 5 1784
refl 11056
law 11070
subst 11068 244 5 11069 11071
subst 11059 11060 10321 11066 11072
* 51 25
+ 5376 55
= 11074 11075
* 51 8
+ 244 55
= 11077 11078
all 11079
spec 74 51 1784
spec 11080 5 11081
spec 11076 3267 11082
subst 11054 11056 10321 11073 11083
refl 10914
law 11085
subst 11053 10912 10321 11084 11086
subst 10918 10919 10780 11051 11087
* 10775 1
+ 55 11042
= 11089 11090
spec 9794 10770 9795
spec 11091 10321 11092
subst 10777 10914 10780 11088 11093
subst 10777 10780 10701 10911 11094
* 10771 523
* 10775 10252
= 11097 11089
refl 11096
law 11099
subst 11098 523 10321 10679 11100
* 1 10252
= 10253 11102
= 741 1
+ 10770 51
+ 10774 51
= 11106 1
+ 51 3299
+ 1 11108
+ 5 313
+ 51 8
= 11110 11111
spec 34 1 1784
spec 33 51 11113
spec 11112 3299 11114
+ 3299 51
+ 1 11116
+ 10773 51
+ 5 11118
= 11119 8
+ 10773 1
+ 1 10773
= 11121 11122
spec 15 3299 1784
spec 11123 51 11124
refl 11117
law 11126
subst 11120 11116 11108 11125 11127
+ 10774 1
+ 5 11121
= 11129 11130
spec 22 3299 9573
spec 11131 51 11132
subst 11107 11117 11109 11128 11133
subst 11107 11109 10771 11115 11134
s 10770
= 1 11106
+ 10770 0
s 11138
+ 10774 0
s 11140
= 11141 193
add0 10770
law 11143
refl 11139
law 11145
subst 11142 11138 10770 11144 11146
addS 10770 0
law 11148
subst 11107 11139 11136 11147 11149
refl 11105
law 11151
subst 11137 11105 11136 11150 11152
= 741 193
= 643 1
* 10423 1
* 9771 5
= 11157 1
+ 55 335
+ 244 10479
= 11160 1
+ 1 335
+ 5 10479
= 11163 8
spec 10673 1 10674
refl 11162
law 11166
subst 11164 335 3299 11165 11167
+ 1 10479
= 11160 11169
refl 11159
law 11171
subst 11170 55 1 10187 11172
subst 11161 11162 10770 11168 11173
* 9771 1
+ 55 10129
= 11175 11176
spec 9794 112 9795
spec 11177 1 11178
subst 11158 11159 10770 11174 11179
= 643 64
refl 385
law 11182
subst 11181 380 10423 10647 11183
subst 11155 11156 10770 11180 11184
refl 522
law 11186
subst 11154 385 10770 11185 11187
subst 11104 11136 11105 11153 11188
subst 11104 11105 10771 11135 11189
refl 524
law 11191
subst 11103 522 10771 11190 11192
subst 10769 11096 10772 11101 11193
subst 10769 10772 10701 11095 11194
refl 525
law 11196
subst 10768 524 10701 11195 11197
subst 10255 10702 10267 10767 11198
subst 10255 10267 529 10697 11199
gen 11200
gen 11201
gen 11202
gen 11203
mp 534 10251 11204
intro 11205
imp 501 8999
all 11207
imp 11208 89
all 11209
imp 11210 89
imp 204 11211
all 11212
spec 11212 1 1784
spec 92 1 1784
mp 92 11214 11215
intro 11216
imp 384 8999
all 11218
imp 11219 89
all 11220
imp 11221 89
imp 234 11222
imp 11212 11223
all 11224
= 7 0
imp 11226 89
all 11227
imp 11228 89
imp 11229 512
all 11230
imp 11231 89
all 11232
imp 11233 89
imp 97 11234
ind 11212
* 6 112
s 11237
* 11238 1
* 264 0
s 11240
= 11239 11241
imp 11242 89
all 11243
imp 11244 89
imp 11229 11245
all 11246
spec 11232 0 1784
spec 181 1 1784
imp 97 186
imp 262 11250
imp 108 5488
imp 1267 11252
all 11253
spec 125 193 1784
spec 11254 0 11255
spec 11251 1 11256
mp 11229 11257 1784
spec 97 1 1784
mp 97 11258 11259
mp 180 11249 11260
intro 11261
dne 11262
intro 11263
gen 11264
mp 11247 11248 11265
intro 11266
intro 11267
mp 11235 11236 11268
spec 8226 5 8227
mp 102 11270 8229
mp 234 11271 1784
mp 204 1784 11272
= 7 636
imp 11274 89
all 11275
imp 11276 89
* 7710 17
s 11278
= 9009 11279
imp 11280 89
all 11281
imp 11282 89
imp 11277 11283
all 11284
imp 11285 89
all 11286
imp 11287 89
* 462 5
= 11289 9203
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
all 11294
* 592 5
= 11296 9214
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 8990 11303
imp 2406 11304
imp 7708 11305
imp 7701 11306
imp 7261 7758
imp 326 11308
all 11309
* 760 5
s 9239
= 11311 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 234 11319
imp 7839 11320
imp 11310 11321
imp 7754 11322
all 11323
= 313 597
imp 11325 89
all 11326
imp 11327 89
= 59 765
imp 11329 89
all 11330
imp 11331 89
imp 445 11332
imp 326 11333
all 11334
* 793 5
* 6976 1
s 11337
= 11336 11338
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 234 11345
imp 457 11346
imp 11335 11347
imp 11328 11348
all 11349
all 11350
spec 478 112 1784
spec 11351 17 11352
spec 11324 17 11353
spec 11307 5 11354
mp 441 11355 1784
mp 453 11356 1784
spec 92 17 1784
mp 2351 11357 11358
mp 815 11359 1784
= 7 638
imp 11361 89
all 11362
imp 11363 89
* 9344 17
s 11365
= 9376 11366
imp 11367 89
all 11368
imp 11369 89
imp 11364 11370
all 11371
imp 11372 89
all 11373
imp 11374 89
= 7 848
imp 11376 89
all 11377
imp 11378 89
* 7979 1
* 8010 17
s 11381
= 11380 11382
imp 11383 89
all 11384
imp 11385 89
imp 11379 11386
all 11387
imp 11388 89
all 11389
imp 11390 89
* 127 11366
+ 11392 17
* 9344 11393
s 11394
= 9376 11395
imp 11396 89
all 11397
imp 11398 89
imp 11364 11399
all 11400
* 17 9203
+ 11402 1
spec 11389 11403 1784
* 793 1
= 11405 5
imp 11406 89
all 11407
imp 11408 89
s 9449
* 9058 11410
* 112 11410
+ 11412 5
* 7710 11413
s 11414
= 1 11395
* 9344 1
s 11417
* 127 11418
+ 11419 1
* 9344 11420
s 11421
* 9346 11418
= 11422 11423
* 8010 1
s 11425
* 5 11426
+ 11427 1
* 8010 11428
s 11429
* 8010 5
s 11431
* 11432 11426
= 11430 11433
all 11434
spec 489 7710 1784
spec 11435 112 11436
spec 11424 5 11437
refl 11415
law 11439
subst 11416 11415 11411 11438 11440
= 1 127
imp 11442 89
* 9346 11366
= 9376 11444
imp 11445 89
all 11446
imp 11447 89
* 8010 446
s 11449
= 11405 11450
imp 11451 89
all 11452
imp 11453 89
* 11450 5
= 11405 11455
imp 11456 89
all 11457
imp 11458 89
imp 11454 11459
= 9296 17
imp 11461 89
all 11462
imp 11463 89
= 9296 69
imp 11465 89
all 11466
imp 11467 89
imp 11464 11468
all 11469
* 193 590
s 11471
spec 346 11472 1784
spec 11470 9058 11473
spec 11460 11410 11474
= 7 446
imp 11476 89
all 11477
imp 11478 89
= 11380 11450
imp 11480 89
all 11481
imp 11482 89
imp 9373 11483
spec 11484 1 1784
spec 210 1 1784
spec 209 127 11486
spec 349 1 1784
spec 348 127 11488
mp 11364 11489 1784
mp 3157 11487 11490
mp 11443 11491 1784
mp 11479 11485 11492
mp 9380 11475 11493
mp 11448 1784 11494
intro 11495
* 8010 112
s 11497
* 11450 11498
= 11380 11499
imp 11500 89
all 11501
imp 11502 89
subst 4330 1 127 1784 4404
* 848 765
s 11505
* 11506 1
= 11507 5
imp 11508 89
all 11509
imp 11510 89
* 11410 9058
= 1 11444
* 9346 1
* 1 9346
= 11514 11515
spec 66 9058 1784
spec 11516 11410 11517
refl 11411
law 11519
subst 11513 11411 11512 11518 11520
* 6946 1
= 11522 11366
imp 11523 89
all 11524
imp 11525 89
= 11507 11498
imp 11527 89
all 11528
imp 11529 89
* 11498 5
= 11507 11531
imp 11532 89
all 11533
imp 11534 89
imp 11530 11535
* 1022 798
s 11537
* 11538 1
= 11539 17
imp 11540 89
all 11541
imp 11542 89
= 11539 69
imp 11544 89
all 11545
imp 11546 89
imp 11543 11547
all 11548
spec 346 6917 1784
spec 11549 11410 11550
spec 11536 9058 11551
* 6917 17
= 11553 11410
spec 11524 17 1784
mp 11554 11555 1784
intro 11556
mp 11526 11552 11557
subst 11511 11512 11411 11521 11558
subst 11503 127 1 11504 11559
mp 11448 1784 11560
intro 11561
mp 11443 11496 11562
intro 11563
dne 11564
subst 11409 11411 11415 11441 11565
intro 11566
gen 11567
mp 11401 11404 11568
intro 11569
mp 11391 1784 11570
intro 11571
gen 11572
mp 11292 1784 11573
intro 11574
dne 11575
mp 11375 1784 11576
intro 11577
gen 11578
mp 11295 11360 11579
intro 11580
dne 11581
mp 11288 1784 11582
intro 11583
gen 11584
mp 11210 11273 11585
intro 11586
dne 11587
intro 11588
intro 11589
gen 11590
mp 11225 11269 11591
mp 11213 11217 11592
intro 11593
intro 11594
gen 11595
gen 11596
mp 521 11206 11597
intro 11598
s 148
* 17 11600
+ 11601 5
* 112 11602
s 11603
= 11604 1
* 17 17
* 5 11606
* 1 11607
+ 1788 3265
+ 11608 11609
+ 51 11610
s 430
* 11612 11600
= 1 11613
= 11613 1
+ 51 3265
+ 51 1788
* 11616 11617
+ 51 3267
+ 51 10256
* 11619 11620
= 11621 1
+ 11608 3265
+ 11617 11623
* 5 10260
+ 11625 3267
+ 11620 11626
= 11627 1
+ 1788 11623
+ 51 11629
+ 10256 11626
+ 51 11631
= 11632 313
+ 11625 1
+ 10256 11634
+ 10256 1
+ 11625 11636
= 11635 11637
+ 10279 8
+ 10279 1
+ 5 11640
= 11639 11641
all 11642
spec 34 1788 1784
spec 11643 11608 11644
spec 11638 3265 11645
refl 11630
law 11647
subst 11633 11629 11610 11646 11648
+ 11620 1
+ 51 11636
= 11650 11651
+ 9790 1
= 11653 11111
all 11654
spec 23 51 1784
spec 11655 1788 11656
spec 11652 11623 11657
subst 11628 11630 11611 11649 11658
* 51 11617
* 3265 11617
+ 11660 11661
* 51 11620
* 3267 11620
+ 11663 11664
= 11665 1
+ 11617 11661
+ 11620 11664
= 11668 11650
= 11664 1
+ 3265 11608
+ 3267 1
+ 1 3267
= 11672 11673
spec 15 3265 1784
spec 11674 11608 11675
* 3265 1788
+ 10576 11677
* 3267 51
* 3267 10256
+ 11679 11680
= 11681 1
+ 3265 11677
+ 3267 11680
= 11684 11672
= 11680 1
* 1 11606
* 5 11687
* 5 10259
* 17 11689
= 11690 1
* 64 11606
spec 10585 11606 10586
* 59 11606
* 69 10259
* 1 10259
= 11695 11696
= 70 1788
spec 66 5 1784
spec 11698 1 11699
refl 11694
law 11701
subst 11697 59 64 11700 11702
= 1 11695
spec 3291 1 3292
spec 84 11606 11705
subst 11704 11694 11688 11706 11702
subst 11691 11694 11692 11703 11707
subst 11691 11692 11608 11693 11708
* 17 1788
* 5 11710
* 112 10256
* 17 11712
= 11713 70
= 11712 1
* 1788 17
* 10256 1
* 5 335
= 11717 11718
spec 85 17 10126
spec 11719 17 11720
* 70 17
* 148 112
= 11723 3299
spec 3322 1 3323
refl 11722
law 11726
subst 11724 70 1788 11725 11727
= 1 11723
spec 10515 1 10516
spec 3290 17 11730
subst 11729 11722 11710 11731 11727
subst 11715 11722 11716 11728 11732
subst 11715 11716 11687 11721 11733
refl 11711
law 11735
subst 11714 11710 11687 11734 11736
spec 3333 1788 3334
subst 11686 11711 11688 11737 11738
subst 11686 11688 11608 11709 11739
refl 11683
law 11741
subst 11685 11677 11608 11740 11742
+ 1 11680
= 11681 11744
spec 53 3265 1784
refl 11678
law 11747
subst 11745 10576 3265 11746 11748
subst 11682 11683 11671 11743 11749
* 3267 313
+ 11679 3331
= 11751 11752
* 10281 8
* 10281 5
+ 11755 10509
= 11754 11756
all 11757
spec 74 3265 1784
spec 11758 51 11759
spec 11753 1788 11760
subst 11670 11678 11671 11750 11761
subst 11670 11671 11623 11676 11762
refl 11667
law 11764
subst 11669 11661 11623 11763 11765
+ 1 11664
= 11665 11767
= 11663 1
* 51 51
* 51 1788
+ 11770 11771
* 51 10256
+ 11770 11773
= 11774 1
+ 51 11771
+ 51 11773
= 11777 313
spec 56 1788 1784
refl 11776
law 11780
subst 11778 11771 1788 11779 11781
+ 1 11773
= 11774 11783
spec 56 51 1784
refl 11772
law 11786
subst 11784 11770 51 11785 11787
subst 11775 11776 11617 11782 11788
* 51 313
+ 11770 55
= 11790 11791
spec 11080 51 11081
spec 11792 1788 11793
subst 11769 11772 11617 11789 11794
refl 11662
law 11796
subst 11768 11660 11617 11795 11797
subst 11666 11667 11624 11766 11798
* 11619 1
+ 55 3331
= 11800 11801
spec 9794 3265 9795
spec 11802 11617 11803
subst 11622 11662 11624 11799 11804
subst 11622 11624 11611 11659 11805
* 11616 480
* 11619 11600
= 11808 11800
= 11600 1
+ 1788 51
+ 1 10256
= 11636 11812
spec 15 1788 1784
spec 11813 51 11814
s 1788
+ 10256 51
= 1 11817
= 11817 1
+ 1788 0
s 11820
+ 10256 0
s 11822
= 11823 193
add0 1788
law 11825
refl 11821
law 11827
subst 11824 11820 1788 11826 11828
addS 1788 0
law 11830
subst 11819 11821 11816 11829 11831
refl 11811
law 11833
subst 11818 11811 11816 11832 11834
= 11600 193
refl 480
law 11837
subst 11836 70 1788 11725 11838
subst 11810 11816 11811 11835 11839
subst 11810 11811 11617 11815 11840
refl 11807
law 11842
subst 11809 480 11617 11841 11843
* 1 11600
= 11613 11845
= 11612 1
+ 3265 51
spec 11674 51 11675
s 3265
+ 3267 51
= 1 11851
= 11851 1
+ 3265 0
s 11854
+ 3267 0
s 11856
= 11857 193
add0 3265
law 11859
refl 11855
law 11861
subst 11858 11854 3265 11860 11862
addS 3265 0
law 11864
subst 11853 11855 11850 11863 11865
refl 11848
law 11867
subst 11852 11848 11850 11866 11868
= 11612 193
refl 485
law 11871
subst 11870 69 3265 3324 11872
subst 11847 11850 11848 11869 11873
subst 11847 11848 11616 11849 11874
refl 486
law 11876
subst 11846 485 11616 11875 11877
subst 11615 11807 11618 11844 11878
subst 11615 11618 11611 11806 11879
subst 11614 486 11611 11880 11877
+ 11610 51
+ 10256 3267
+ 11625 11883
+ 11884 51
= 11885 1
+ 51 11609
+ 11608 11887
+ 11625 313
+ 51 11634
= 11889 11890
* 17 10284
+ 11892 8
+ 11892 1
+ 5 11894
= 11893 11895
all 11896
spec 34 11608 1784
spec 11897 51 11898
spec 11891 11609 11899
+ 11609 51
+ 11608 11901
+ 11883 51
+ 11625 11903
= 11904 11634
= 11903 1
+ 1788 11616
+ 10256 313
= 11908 11651
spec 11643 51 11644
spec 11909 3265 11910
+ 1788 11848
+ 10256 11851
= 11913 11636
refl 11912
law 11915
subst 11914 11848 11616 11849 11916
+ 11883 1
+ 10256 11672
= 11918 11919
+ 10279 5
+ 11921 1
= 11922 11639
all 11923
spec 23 1788 1784
spec 11924 3265 11925
spec 11920 51 11926
subst 11906 11912 11907 11917 11927
subst 11906 11907 11887 11911 11928
refl 11902
law 11930
subst 11905 11901 11887 11929 11931
+ 11884 1
+ 11625 11918
= 11933 11934
+ 11892 5
+ 11936 1
= 11937 11893
all 11938
spec 23 11608 1784
spec 11939 11609 11940
spec 11935 51 11941
subst 11886 11902 11888 11932 11942
subst 11886 11888 11611 11900 11943
s 11610
= 1 11885
+ 11610 0
s 11947
+ 11884 0
s 11949
= 11950 193
add0 11610
law 11952
refl 11948
law 11954
subst 11951 11947 11610 11953 11955
addS 11610 0
law 11957
subst 11886 11948 11945 11956 11958
refl 11882
law 11960
subst 11946 11882 11945 11959 11961
= 11604 193
= 11603 1
* 1 3265
+ 11965 5
+ 1 11966
* 17 11967
* 5 3267
+ 11969 17
+ 5 11970
* 112 11971
= 11972 1
* 17 11966
+ 70 11974
* 112 11970
+ 148 11976
= 11977 1
+ 1788 11974
+ 10256 11976
= 11980 11636
= 11976 1
* 17 11965
+ 11983 69
* 112 11969
+ 11985 430
= 11986 1
+ 11608 69
+ 11625 430
= 11989 11634
refl 11988
law 11991
subst 11990 69 3265 3324 11992
+ 1 430
= 11986 11994
= 11985 1
* 17 3265
* 1 11997
* 5 10969
= 11999 59
= 10969 1
* 3265 17
spec 3333 17 3334
* 69 17
= 10975 3299
refl 12004
law 12006
subst 12005 69 3265 3324 12007
= 1 10975
* 430 1
* 112 70
= 12010 12011
spec 10515 5 10516
spec 12012 17 12013
subst 12009 12004 11997 12014 12007
subst 12001 12004 12002 12008 12015
subst 12001 12002 11607 12003 12016
refl 11998
law 12018
subst 12000 11997 11607 12017 12019
* 1788 3265
spec 11719 3265 11720
* 70 3265
* 148 3267
= 12024 10258
refl 12023
law 12026
subst 12025 70 1788 11725 12027
= 1 12024
spec 3290 3265 11730
subst 12029 12023 11983 12030 12027
subst 11996 12023 12021 12028 12031
subst 11996 12021 11998 12022 12032
subst 11996 11998 11608 12020 12033
refl 11984
law 12035
subst 11995 11983 11608 12034 12036
subst 11987 11988 11623 11993 12037
+ 11969 1
* 112 12039
+ 11985 335
= 12040 12041
spec 10482 11965 10483
spec 12042 5 12043
subst 11982 11984 11623 12038 12044
refl 11979
law 12046
subst 11981 11974 11623 12045 12047
+ 1 11976
= 11977 12049
refl 11975
law 12051
subst 12050 70 1788 11725 12052
subst 11978 11979 11629 12048 12053
spec 10482 1 10483
spec 9639 11966 12055
subst 11973 11975 11629 12054 12056
subst 11973 11629 11610 11646 12057
= 11603 335
= 11602 1
+ 11966 1
+ 11970 5
= 12062 1
+ 11965 13
+ 11969 8
+ 5 12039
= 12065 12066
* 17 10281
+ 12068 8
+ 12068 1
+ 5 12070
= 12069 12071
all 12072
spec 34 11965 1784
spec 12073 1 12074
spec 12067 5 12075
+ 11965 8
+ 11969 18
= 12078 12039
refl 12077
law 12080
subst 12079 8 13 9837 12081
+ 11970 1
+ 11969 25
= 12083 12084
+ 12068 5
+ 12086 1
= 12087 12069
all 12088
spec 23 11965 1784
spec 12089 5 12090
spec 12085 1 12091
subst 12063 12077 12064 12082 12092
subst 12063 12064 11967 12076 12093
= 11602 13
= 11601 1
* 5 11617
* 17 11620
= 12098 1
+ 5 11965
spec 8968 11965 8969
* 5 1788
+ 2871 12102
* 17 10256
+ 9626 12104
= 12105 1
+ 5 12102
+ 17 12104
= 12108 25
= 12104 1
* 64 17
spec 10585 17 10586
* 59 17
* 69 112
= 12114 3299
refl 12113
law 12116
subst 12115 59 64 11700 12117
= 1 12114
spec 84 17 11705
subst 12119 12113 12102 12120 12117
subst 12110 12113 12111 12118 12121
subst 12110 12111 11965 12112 12122
refl 12107
law 12124
subst 12109 12102 11965 12123 12125
+ 1 12104
= 12105 12127
refl 12103
law 12129
subst 12128 2871 5 9649 12130
subst 12106 12107 12100 12126 12131
spec 9656 1788 9657
subst 12099 12103 12100 12132 12133
subst 12099 12100 11966 12101 12134
= 11601 70
refl 481
law 12137
subst 12136 480 11617 11841 12138
subst 12096 12097 11966 12135 12139
refl 482
law 12141
subst 12095 481 11966 12140 12142
subst 12060 12061 11967 12094 12143
refl 483
law 12145
subst 12059 482 11967 12144 12146
subst 11964 11968 11610 12058 12147
refl 484
law 12149
subst 11963 483 11610 12148 12150
subst 11605 11945 11882 11962 12151
subst 11605 11882 11611 11944 12152
subst 11605 11611 486 11881 12153
gen 12154
gen 12155
gen 12156
mp 490 11599 12157
intro 12158
* 6292 5
* 6917 1
s 12161
= 12160 12162
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
= 58 446
imp 12170 89
all 12171
spec 7707 193 1784
spec 317 1 1784
mp 317 12173 12174
imp 710 186
imp 7562 12176
spec 11254 17 11255
spec 12177 112 12178
+ 193 5
= 12180 17
spec 499 5 1784
+ 6 17
= 12183 1
+ 51 13
+ 168 5
= 1 12186
= 12186 1
+ 51 17
+ 12189 5
= 12190 1
+ 51 18
= 12192 313
refl 11111
law 12194
subst 12193 8 13 9837 12195
+ 12189 1
+ 51 25
= 12197 12198
spec 11655 5 11656
spec 12199 1 12200
subst 12191 11111 12185 12196 12201
= 12186 13
= 168 1
+ 5 51
spec 8968 51 8969
+ 17 51
= 1 12207
= 12207 1
s 2581
s 2583
= 12211 193
refl 12210
law 12213
subst 12212 2581 5 2866 12214
addS 5 0
law 12216
subst 12209 12210 6 12215 12217
refl 12205
law 12219
subst 12208 12205 6 12218 12220
subst 12204 12205 9790 12206 12221
refl 7
law 12223
subst 12203 6 9790 12222 12224
subst 12188 11653 12185 12202 12225
subst 12187 7 12185 12226 12224
+ 313 5
spec 11655 1 11656
spec 11654 5 12229
= 12183 42
= 6 1
+ 1 51
spec 15 1 1784
spec 14 51 12234
= 1 12205
= 12205 1
+ 1 0
s 12238
= 12210 193
add0 1
law 12241
refl 12239
law 12243
subst 12240 12238 1 12242 12244
addS 1 0
law 12246
subst 12237 12239 193 12245 12247
refl 12233
law 12249
subst 12236 12233 193 12248 12250
subst 12232 12233 313 12235 12251
refl 12180
law 12253
subst 12231 193 313 12252 12254
subst 12184 12228 12185 12230 12255
subst 12184 12185 7 12227 12256
subst 12184 7 17 1784 12257
mp 12181 12182 12258
intro 12259
mp 501 12179 12260
mp 1311 12261 1784
mp 8990 12175 12262
* 7861 5
s 11522
= 12264 12265
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
* 6292 1
* 6291 6291
* 6291 12274
s 12275
= 12273 12276
imp 12277 89
all 12278
= 313 6291
imp 12280 89
all 12281
imp 12282 89
spec 428 458 1784
spec 5242 446 5243
mp 5232 12285 5245
mp 7754 12286 1784
mp 12283 12284 12287
* 638 765
s 12289
* 12290 5
s 11507
= 12291 12292
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
* 636 17
* 636 7860
* 12300 12301
+ 12302 5
* 7861 12303
= 12304 12265
imp 12305 89
all 12306
imp 12307 89
* 380 6291
* 4743 12309
+ 12310 1
spec 12297 12311 1784
* 6292 12311
* 6917 12310
s 12314
= 12313 12315
spec 12306 12310 1784
= 12304 1
* 6292 12310
+ 12319 12273
* 7861 12302
+ 12321 12264
= 12322 1
+ 12319 12276
* 7860 7860
* 7860 12325
s 12326
+ 12321 12327
= 12328 1
* 591 12310
s 12330
+ 12319 12331
* 6855 12302
s 12333
+ 12321 12334
= 12335 1
+ 6292 591
* 12337 12310
s 12338
+ 7861 6855
* 12340 12302
s 12341
* 1 12302
s 12343
= 12342 12344
= 1 6946
= 6946 1
+ 380 168
* 12348 590
s 12349
+ 636 380
* 12351 597
s 12352
= 12353 1
+ 6291 591
s 12355
= 1 12340
+ 7861 1
+ 7860 1
s 12359
= 12358 12360
spec 11 6291 1784
spec 12361 591 12362
refl 12337
law 12364
subst 12357 12337 12356 12363 12365
= 12353 193
* 12351 1
+ 646 385
= 12368 12369
+ 638 5
* 12371 1
+ 5127 59
= 12372 12373
all 12374
spec 80 380 1784
spec 12375 168 12376
spec 12370 590 12377
refl 12350
law 12379
subst 12367 12349 12355 12378 12380
subst 12354 12356 12337 12366 12381
s 4235
= 6946 12383
+ 380 17
s 12385
= 1 12351
addS 380 17
law 12388
refl 12348
law 12390
subst 12387 12348 12386 12389 12391
= 638 193
+ 636 112
= 1 12394
refl 12385
law 12396
subst 12395 12385 127 1784 12397
refl 636
law 12399
subst 12393 127 12385 12398 12400
subst 9801 12386 12348 12392 12401
refl 6917
law 12403
subst 12384 636 12348 12402 12404
subst 12347 12350 12337 12382 12405
subst 12346 6917 12337 12406 12404
refl 12339
law 12408
subst 12345 12337 6917 12407 12409
+ 12319 12330
s 12411
+ 12321 12333
s 12413
= 12414 193
= 1 12341
* 12340 1
* 7861 1
* 6855 1
+ 12418 12419
= 12417 12420
+ 12290 5
* 12422 1
* 12290 1
+ 12424 59
= 12423 12425
all 12426
spec 80 6292 1784
spec 12427 591 12428
spec 12421 12310 12429
refl 12338
law 12431
subst 12416 12338 12411 12430 12432
refl 12412
law 12434
subst 12415 12411 12338 12433 12435
addS 12319 12330
law 12437
subst 12336 12412 12339 12436 12438
subst 12336 12339 12315 12410 12439
+ 12321 193
= 12328 12441
= 1 12333
= 12333 1
* 168 4743
* 590 12309
* 12445 12446
* 597 12301
* 1 12448
= 12449 12326
* 380 12300
= 1 12451
= 12451 1
* 380 278
* 636 6043
= 12455 646
refl 12454
law 12457
subst 12456 278 590 1784 12458
+ 11969 10256
+ 3265 12460
+ 5 12461
= 1 12455
= 12455 1
+ 5 3265
* 10423 12465
* 9771 10262
= 12467 1
+ 12465 12460
+ 10262 1
+ 17 11672
= 12470 12471
spec 9531 3265 9532
spec 12472 12460 12473
* 51 12465
* 112 12465
+ 12475 12476
* 51 10262
* 127 10262
+ 12478 12479
= 12480 1
+ 12465 12476
+ 10262 12479
= 12483 12470
= 12479 1
+ 10256 11969
+ 1 10279
= 11640 12487
spec 15 10256 1784
spec 12488 11969 12489
* 112 3265
+ 148 12491
* 127 3267
+ 146 12493
= 12494 1
+ 10256 12491
+ 10279 12493
= 12497 11640
= 12493 1
* 5 430
* 17 4446
= 12501 70
refl 12500
law 12503
subst 12502 430 3267 10675 12504
* 10256 17
* 10279 1
* 17 10129
= 12507 12508
spec 3291 112 3292
spec 12509 17 12510
* 148 17
* 146 112
= 12513 3299
refl 12512
law 12515
subst 12514 148 10256 11010 12516
= 1 12513
* 146 1
* 127 70
= 12519 12520
spec 10985 5 10986
spec 12521 17 12522
subst 12518 12512 12491 12523 12516
subst 12499 12512 12506 12517 12524
subst 12499 12506 12500 12511 12525
subst 12499 12500 11969 12505 12526
refl 12496
law 12528
subst 12498 12491 11969 12527 12529
+ 1 12493
= 12494 12531
refl 12492
law 12533
subst 12532 148 10256 11010 12534
subst 12495 12496 12486 12530 12535
* 127 25
+ 146 10129
= 12537 12538
* 446 8
+ 3295 9787
= 12540 12541
all 12542
spec 74 112 1784
spec 12543 5 12544
spec 12539 3265 12545
subst 12485 12492 12486 12536 12546
subst 12485 12486 12460 12490 12547
refl 12482
law 12549
subst 12484 12476 12460 12548 12550
+ 1 12479
= 12480 12552
= 12478 1
* 51 3265
+ 244 12555
+ 5376 11055
= 12557 1
+ 5 12555
+ 17 11055
= 12560 25
spec 56 3265 1784
refl 12559
law 12563
subst 12561 12555 3265 12562 12564
+ 1 11055
= 12557 12566
refl 12556
law 12568
subst 12567 244 5 11069 12569
subst 12558 12559 12465 12565 12570
spec 11076 3265 11082
subst 12554 12556 12465 12571 12572
refl 12477
law 12574
subst 12553 12475 12465 12573 12575
subst 12481 12482 12469 12551 12576
spec 11177 12465 11178
subst 12468 12477 12469 12577 12578
subst 12468 12469 12462 12474 12579
* 10423 278
* 9771 6043
= 12582 11175
= 6043 1
* 12189 5
* 10423 17
= 12586 1
+ 244 69
+ 5376 430
= 12589 1
+ 5 69
+ 17 430
= 12592 25
refl 12591
law 12594
subst 12593 69 3265 3324 12595
= 12589 11994
refl 12588
law 12598
subst 12597 244 5 11069 12599
subst 12590 12591 12465 12596 12600
= 11156 11159
spec 9794 17 9795
spec 12602 5 12603
subst 12587 12588 12465 12601 12604
= 6043 1788
= 380 1
spec 7377 51 7378
= 1 10630
= 10630 1
= 10634 193
add0 17
law 12612
refl 12211
law 12614
subst 12611 2583 17 12613 12615
addS 17 0
law 12617
subst 12610 12211 168 12616 12618
refl 12207
law 12620
subst 12609 12207 168 12619 12621
subst 12607 12207 12189 12608 12622
refl 278
law 12624
subst 12606 168 12189 12623 12625
subst 12584 12585 12465 12605 12626
refl 12581
law 12628
subst 12583 278 12465 12627 12629
* 1 6043
= 12455 12631
subst 12632 380 10423 10647 12458
subst 12464 12581 12466 12630 12633
subst 12464 12466 12462 12580 12634
subst 12463 12454 12462 12635 12458
+ 5 10256
* 12189 12637
+ 17 10279
* 10423 12639
= 12640 1
+ 3265 11969
+ 12637 12642
+ 3267 12068
+ 12639 12644
= 12645 1
+ 10256 12642
+ 5 12647
+ 10279 12644
+ 17 12649
= 12650 25
= 12649 1
+ 3265 12486
+ 10279 12068
+ 3267 12654
= 12655 11672
refl 12653
law 12657
subst 12656 12486 12460 12490 12658
+ 10279 11672
+ 3267 11640
= 12660 12661
+ 10394 8
+ 10394 1
+ 5 12664
= 12663 12665
all 12666
spec 34 10256 1784
spec 12667 3265 12668
spec 12662 11969 12669
subst 12652 12653 12461 12659 12670
refl 12648
law 12672
subst 12651 12647 12461 12671 12673
+ 12639 1
+ 17 11640
= 12675 12676
spec 9531 10256 9532
spec 12677 12642 12678
subst 12646 12648 12462 12674 12679
* 51 12637
* 17 12637
+ 12681 12682
* 51 12639
* 112 12639
+ 12684 12685
= 12686 1
+ 12637 12682
+ 12639 12685
= 12689 12675
= 12685 1
+ 69 12104
* 112 10279
+ 430 12693
= 12694 1
+ 3265 12104
+ 3267 12693
= 12697 11672
= 12693 1
* 3265 112
spec 3333 112 3334
* 430 127
= 12702 10121
refl 12114
law 12704
subst 12703 69 3265 3324 12705
= 1 12702
spec 12012 112 12013
subst 12707 12114 12104 12708 12705
subst 12699 12114 12700 12706 12709
subst 12699 12700 11969 12701 12710
refl 12696
law 12712
subst 12698 12104 11969 12711 12713
+ 1 12693
= 12694 12715
refl 12692
law 12717
subst 12716 69 3265 3324 12718
subst 12695 12696 12642 12714 12719
* 112 25
+ 430 335
= 12721 12722
spec 10482 5 10483
spec 12723 10256 12724
subst 12691 12692 12642 12720 12725
refl 12688
law 12727
subst 12690 12682 12642 12726 12728
+ 1 12685
= 12686 12730
= 12684 1
+ 244 11773
* 51 10279
+ 5376 12734
= 12735 1
+ 5 11773
+ 17 12734
= 12738 25
spec 56 10256 1784
refl 12737
law 12741
subst 12739 11773 10256 12740 12742
+ 1 12734
= 12735 12744
refl 12733
law 12746
subst 12745 244 5 11069 12747
subst 12736 12737 12637 12743 12748
spec 11076 10256 11082
subst 12732 12733 12637 12749 12750
refl 12683
law 12752
subst 12731 12681 12637 12751 12753
subst 12687 12688 12643 12729 12754
spec 12602 12637 12603
subst 12641 12683 12643 12755 12756
subst 12641 12643 12462 12680 12757
* 12189 4743
* 10423 12300
= 12760 11156
= 12300 1
* 10423 5
* 9771 17
= 12764 1
+ 244 148
+ 5376 146
= 12767 1
+ 5 148
+ 17 146
= 12770 25
refl 12769
law 12772
subst 12771 148 10256 11010 12773
+ 1 146
= 12767 12775
refl 12766
law 12777
subst 12776 244 5 11069 12778
subst 12768 12769 12637 12774 12779
spec 11177 5 11178
subst 12765 12766 12637 12780 12781
= 12300 1788
refl 4743
law 12784
subst 12783 380 10423 10647 12785
subst 12762 12763 12637 12782 12786
refl 12759
law 12788
subst 12761 4743 12637 12787 12789
* 1 12300
= 12451 12791
refl 12445
law 12793
subst 12792 168 12189 12623 12794
subst 12453 12759 12638 12790 12795
subst 12453 12638 12462 12758 12796
subst 12453 12462 12454 12636 12797
subst 12453 12454 6291 12459 12798
subst 12452 12445 6291 12799 12794
* 7860 1
= 12801 12326
= 1 12448
= 12448 1
* 590 380
* 12805 6291
* 597 636
* 12807 7860
* 1 7860
= 12808 12809
spec 4249 380 4250
refl 12806
law 12812
subst 12810 12805 6291 12811 12813
= 1 12808
* 12807 1
* 597 646
= 12816 12817
spec 4280 380 4281
spec 12818 6291 12819
subst 12815 12806 12446 12820 12813
subst 12804 12806 12274 12814 12821
refl 12446
law 12823
subst 12803 12446 12274 12822 12824
refl 12275
law 12826
subst 12802 12274 12446 12825 12827
subst 12450 6291 12445 12800 12828
* 12300 1
* 6855 12830
* 12451 3247
= 12831 12832
* 6901 59
* 765 1
* 643 12835
= 12834 12836
all 12837
* 5139 59
* 952 70
= 12839 12840
all 12841
all 12842
spec 436 168 1784
spec 12843 590 12844
spec 12838 4743 12845
spec 12833 12309 12846
subst 12444 12447 12275 12829 12847
refl 12330
law 12849
subst 12443 12330 12275 12848 12850
refl 12324
law 12852
subst 12442 12275 12330 12851 12853
subst 12329 12332 12315 12440 12854
+ 12321 1
= 12322 12856
refl 12320
law 12858
subst 12857 12273 12276 1784 12859
subst 12323 12324 12315 12855 12860
+ 12302 1
* 7861 12862
+ 12321 12418
= 12863 12864
* 12290 8
+ 12291 12424
= 12866 12867
all 12868
spec 74 6292 1784
spec 12869 12310 12870
spec 12865 1 12871
subst 12318 12320 12315 12861 12872
mp 12316 12317 12873
intro 12874
mp 12308 12312 12875
intro 12876
mp 12299 1784 12877
intro 12878
gen 12879
mp 12279 12288 12880
intro 12881
dne 12882
mp 12272 1784 12883
intro 12884
gen 12885
mp 12172 12263 12886
intro 12887
dne 12888
mp 12169 1784 12889
intro 12890
gen 12891
mp 233 1784 12892
intro 12893
dne 12894
intro 12895
intro 12896
intro 12897
intro 12898
gen 12899
gen 12900
gen 12901
gen 12902
mp 479 12159 12903
intro 12904
* 4446 69
= 12906 1
* 112 83
* 112 69
* 127 12909
= 12910 1
* 112 10584
* 146 148
= 1 12913
spec 12521 70 12522
refl 432
law 12916
subst 12914 432 12912 12915 12917
= 12910 10129
= 12909 1
* 17 148
= 1 12921
= 12921 1
= 12921 70
refl 10584
law 12925
subst 12924 70 1788 11725 12926
subst 12923 12102 11965 12123 12927
subst 12922 10584 11965 12928 12926
* 17 64
= 12491 1
* 1 69
= 12500 59
refl 12932
law 12934
subst 12933 69 3265 3324 12935
* 1788 5
spec 11719 5 11720
* 70 5
= 12512 1788
refl 12939
law 12941
subst 12940 70 1788 11725 12942
= 1 12512
spec 3290 5 11730
subst 12944 12939 12930 12945 12942
subst 12931 12939 12937 12943 12946
subst 12931 12937 12932 12938 12947
subst 12931 12932 11965 12936 12948
= 12909 335
refl 83
law 12951
subst 12950 59 64 11700 12952
subst 12920 12930 11965 12949 12953
subst 12920 11965 10584 12929 12954
refl 12908
law 12956
subst 12919 83 10584 12955 12957
subst 12911 12912 432 12918 12958
spec 10984 59 10987
subst 12907 12908 432 12959 12960
gen 12961
gen 12962
gen 12963
gen 12964
mp 437 12905 12965
intro 12966
spec 419 1 1784
mp 326 12968 1784
* 17 11606
s 12970
= 979 12971
imp 12972 89
all 12973
imp 12974 89
s 59
* 6 12976
= 12977 423
spec 12973 12976 1784
s 64
* 193 12980
* 1 1
* 1 12982
s 12983
= 12981 12984
subst 1899 5 193 1784 2218
* 6 5
s 12987
* 6536 12988
= 12989 1
+ 12982 12983
+ 12982 12991
+ 12982 12992
+ 1 12993
+ 1 12994
+ 1 12995
+ 51 12996
+ 51 12997
* 193 193
* 193 12999
s 13000
* 6 6
* 6 13002
s 13003
= 1 13004
= 13004 1
+ 12997 51
+ 421 422
+ 421 13008
+ 421 13009
+ 5 13010
+ 5 13011
+ 5 13012
+ 51 13013
+ 13014 51
= 13015 1
+ 12996 51
+ 51 13017
+ 13013 51
+ 51 13019
= 13020 313
= 13019 1
+ 51 12995
+ 1 13023
spec 11112 12995 11114
+ 12995 51
+ 1 13026
+ 13012 51
+ 5 13028
= 13029 8
= 13028 1
+ 51 12994
+ 1 13032
spec 11112 12994 11114
+ 12994 51
+ 1 13035
+ 13011 51
+ 5 13037
= 13038 8
= 13037 1
+ 51 12993
+ 1 13041
spec 11112 12993 11114
+ 12993 51
+ 1 13044
+ 13010 51
+ 5 13046
= 13047 8
= 13046 1
+ 51 12992
+ 12982 13050
+ 421 313
+ 421 1
+ 51 13053
= 13052 13054
+ 11606 8
+ 11606 1
+ 5 13057
= 13056 13058
all 13059
spec 34 12982 1784
spec 13060 51 13061
spec 13055 12992 13062
+ 12992 51
+ 12982 13064
+ 13009 51
+ 421 13066
= 13067 13053
= 13066 1
+ 51 12991
+ 12982 13070
spec 13055 12991 13062
+ 12991 51
+ 12982 13073
+ 13008 51
+ 421 13075
= 13076 13053
= 13075 1
+ 51 12983
+ 12982 13079
spec 13055 12983 13062
+ 12983 51
+ 12982 13082
+ 422 51
+ 421 13084
= 13085 13053
+ 422 1
+ 1 422
= 13087 13088
spec 15 12983 1784
spec 13089 51 13090
refl 13083
law 13092
subst 13086 13082 13079 13091 13093
+ 13008 1
+ 421 13087
= 13095 13096
+ 11606 5
+ 13098 1
= 13099 13056
all 13100
spec 23 12982 1784
spec 13101 12983 13102
spec 13097 51 13103
subst 13078 13083 13080 13094 13104
subst 13078 13080 13070 13081 13105
refl 13074
law 13107
subst 13077 13073 13070 13106 13108
+ 13009 1
+ 421 13095
= 13110 13111
spec 13101 12991 13102
spec 13112 51 13113
subst 13069 13074 13071 13109 13114
subst 13069 13071 13050 13072 13115
refl 13065
law 13117
subst 13068 13064 13050 13116 13118
+ 13010 1
+ 421 13110
= 13120 13121
spec 13101 12992 13102
spec 13122 51 13123
subst 13049 13065 13051 13119 13124
subst 13049 13051 13041 13063 13125
refl 13045
law 13127
subst 13048 13044 13041 13126 13128
+ 13011 1
+ 5 13120
= 13130 13131
spec 22 12993 9573
spec 13132 51 13133
subst 13040 13045 13042 13129 13134
subst 13040 13042 13032 13043 13135
refl 13036
law 13137
subst 13039 13035 13032 13136 13138
+ 13012 1
+ 5 13130
= 13140 13141
spec 22 12994 9573
spec 13142 51 13143
subst 13031 13036 13033 13139 13144
subst 13031 13033 13023 13034 13145
refl 13027
law 13147
subst 13030 13026 13023 13146 13148
+ 13013 1
+ 5 13140
= 13150 13151
spec 22 12995 9573
spec 13152 51 13153
subst 13022 13027 13024 13149 13154
subst 13022 13024 12997 13025 13155
refl 13018
law 13157
subst 13021 13017 12997 13156 13158
+ 13014 1
+ 51 13150
= 13160 13161
spec 11655 12996 11656
spec 13162 51 13163
subst 13016 13018 12998 13159 13164
s 12997
= 1 13015
+ 12997 0
s 13168
+ 13014 0
s 13170
= 13171 193
add0 12997
law 13173
refl 13169
law 13175
subst 13172 13168 12997 13174 13176
addS 12997 0
law 13178
subst 13016 13169 13166 13177 13179
refl 13007
law 13181
subst 13167 13007 13166 13180 13182
= 13004 193
= 13003 1
+ 1 12982
+ 1 13186
+ 51 13187
* 313 13188
+ 5 421
+ 5 13190
+ 51 13191
* 9790 13192
= 13193 1
+ 1 12992
+ 13188 13195
+ 5 13009
+ 13192 13197
= 13198 1
+ 13187 13195
+ 51 13200
+ 13191 13197
+ 51 13202
= 13203 313
= 13202 1
+ 13186 13195
+ 1 13206
+ 13190 13197
+ 5 13208
= 13209 8
= 13208 1
+ 12982 13195
+ 1 13212
+ 421 13197
+ 5 13214
= 13215 8
+ 421 8
+ 5 13053
= 13217 13218
spec 13060 1 13061
spec 13219 12992 13220
refl 13213
law 13222
subst 13216 13212 12994 13221 13223
+ 13190 1
= 13225 13218
spec 22 12982 9573
spec 13226 13195 13227
subst 13211 13213 12995 13224 13228
refl 13207
law 13230
subst 13210 13206 12995 13229 13231
+ 13191 1
+ 5 13225
= 13233 13234
spec 22 13186 9573
spec 13235 13195 13236
subst 13205 13207 12996 13232 13237
refl 13201
law 13239
subst 13204 13200 12996 13238 13240
+ 13192 1
+ 51 13233
= 13242 13243
spec 11655 13187 11656
spec 13244 13195 13245
subst 13199 13201 12997 13241 13246
* 51 13188
* 1 13188
+ 13248 13249
* 51 13192
* 5 13192
+ 13251 13252
= 13253 1
+ 13188 13249
+ 13192 13252
= 13256 13242
= 13252 1
* 1 13187
+ 52 13259
* 5 13191
+ 2871 13261
= 13262 1
+ 1 13259
+ 5 13261
= 13265 8
= 13261 1
* 1 13186
+ 12982 13268
* 5 13190
+ 421 13270
= 13271 13053
* 5 8
+ 421 59
= 13273 13274
spec 73 1 9677
spec 13275 12982 13276
refl 13269
law 13278
subst 13272 13268 12991 13277 13279
spec 13275 13186 13276
subst 13267 13269 12992 13280 13281
refl 13264
law 13283
subst 13266 13259 12992 13282 13284
+ 1 13261
= 13262 13286
refl 13260
law 13288
subst 13287 52 1 2874 13289
subst 13263 13264 13195 13285 13290
spec 9691 13187 9692
subst 13258 13260 13195 13291 13292
refl 13255
law 13294
subst 13257 13249 13195 13293 13295
+ 1 13252
= 13253 13297
= 13251 1
* 51 13187
+ 11770 13300
* 51 13191
+ 11770 13302
= 13303 1
+ 51 13300
+ 51 13302
= 13306 313
= 13302 1
* 51 13186
+ 55 13309
* 51 13190
+ 244 13311
= 13312 1
+ 1 13309
+ 5 13311
= 13315 8
= 13311 1
* 51 12982
+ 55 13318
* 51 421
+ 244 13320
= 13321 1
+ 1 13318
+ 5 13320
= 13324 8
spec 56 12982 1784
refl 13323
law 13327
subst 13325 13318 12982 13326 13328
+ 1 13320
= 13321 13330
refl 13319
law 13332
subst 13331 55 1 10187 13333
subst 13322 13323 13186 13329 13334
spec 11080 1 11081
spec 11079 12982 13336
subst 13317 13319 13186 13335 13337
refl 13314
law 13339
subst 13316 13309 13186 13338 13340
+ 1 13311
= 13312 13342
refl 13310
law 13344
subst 13343 55 1 10187 13345
subst 13313 13314 13187 13341 13346
spec 11079 13186 13336
subst 13308 13310 13187 13347 13348
refl 13305
law 13350
subst 13307 13300 13187 13349 13351
+ 1 13302
= 13303 13353
refl 13301
law 13355
subst 13354 11770 51 11785 13356
subst 13304 13305 13188 13352 13357
spec 11792 13187 11793
subst 13299 13301 13188 13358 13359
refl 13250
law 13361
subst 13298 13248 13188 13360 13362
subst 13254 13255 13196 13296 13363
spec 9794 1 9795
spec 9793 13188 13365
subst 13194 13250 13196 13364 13366
subst 13194 13196 12997 13247 13367
* 313 12999
* 9790 13002
= 13370 9791
= 13002 1
* 313 313
* 9790 9790
= 13374 1
+ 313 13186
spec 11654 13186 12229
* 1 313
+ 11790 13378
* 51 9790
* 5 9790
+ 13380 13381
= 13382 1
+ 313 13378
+ 9790 13381
= 13385 11653
= 13381 1
+ 52 12982
+ 2871 421
+ 1 421
= 13389 13390
refl 13388
law 13392
subst 13391 52 1 2874 13393
spec 9691 1 9692
subst 13387 13388 13186 13394 13395
refl 13384
law 13397
subst 13386 13378 13186 13396 13398
+ 1 13381
= 13382 13400
= 13380 1
+ 11770 244
= 13403 1
+ 51 55
+ 51 244
= 13406 313
refl 13405
law 13408
subst 13407 55 1 10187 13409
+ 1 244
= 13403 13411
refl 11791
law 13413
subst 13412 11770 51 11785 13414
subst 13404 13405 313 13410 13415
spec 11792 1 11793
subst 13402 11791 313 13416 13417
refl 13379
law 13419
subst 13401 11790 313 13418 13420
subst 13383 13384 13376 13399 13421
spec 9793 313 13365
subst 13375 13379 13376 13422 13423
subst 13375 13376 13188 13377 13424
* 313 193
* 9790 6
= 13427 9791
refl 13426
law 13429
subst 13428 193 313 12252 13430
* 1 6
= 13002 13432
refl 12999
law 13434
subst 13433 193 313 12252 13435
subst 13372 13426 13373 13431 13436
subst 13372 13373 13188 13425 13437
refl 13369
law 13439
subst 13371 12999 13188 13438 13440
* 1 13002
= 13003 13442
refl 13000
law 13444
subst 13443 193 313 12252 13445
subst 13185 13369 13189 13441 13446
subst 13185 13189 12997 13368 13447
refl 13001
law 13449
subst 13184 13000 12997 13448 13450
subst 13006 13166 13007 13183 13451
subst 13006 13007 12998 13165 13452
subst 13005 13001 12998 13453 13450
+ 51 313
+ 51 13186
* 13455 13456
+ 51 9790
+ 51 13190
* 13458 13459
= 13460 1
+ 1 13195
+ 51 13462
+ 13456 13463
+ 5 13197
+ 51 13465
+ 13459 13466
= 13467 1
+ 13186 13463
+ 51 13469
+ 13190 13466
+ 51 13471
= 13472 313
= 13471 1
+ 12982 13463
+ 1 13475
+ 421 13466
+ 5 13477
= 13478 8
= 13477 1
+ 12982 13462
+ 51 13481
+ 421 13465
+ 51 13483
= 13484 313
= 13483 1
spec 13219 13195 13220
subst 13486 13213 12995 13224 13487
refl 13482
law 13489
subst 13485 13481 12995 13488 13490
spec 13055 13462 13062
subst 13480 13482 13023 13491 13492
refl 13476
law 13494
subst 13479 13475 13023 13493 13495
spec 13226 13463 13227
subst 13474 13476 13024 13496 13497
subst 13474 13024 12997 13025 13498
refl 13470
law 13500
subst 13473 13469 12997 13499 13501
+ 13459 1
+ 51 13225
= 13503 13504
spec 11655 13186 11656
spec 13505 13463 13506
subst 13468 13470 12998 13502 13507
* 51 13456
* 313 13456
+ 13509 13510
* 51 13459
* 9790 13459
+ 13512 13513
= 13514 1
+ 13456 13510
+ 13459 13513
= 13517 13503
= 13513 1
+ 1 12991
+ 13456 13520
+ 5 13008
+ 13459 13522
= 13523 1
+ 13186 13520
+ 51 13525
+ 13190 13522
+ 51 13527
= 13528 313
= 13527 1
+ 12982 13520
+ 1 13531
+ 421 13522
+ 5 13533
= 13534 8
spec 13219 12991 13220
refl 13532
law 13537
subst 13535 13531 13195 13536 13538
spec 13226 13520 13227
subst 13530 13532 13462 13539 13540
refl 13526
law 13542
subst 13529 13525 13462 13541 13543
spec 13505 13520 13506
subst 13524 13526 13463 13544 13545
* 1 13456
+ 13509 13547
* 5 13459
+ 13512 13549
= 13550 1
+ 13456 13547
+ 13459 13549
= 13553 13503
= 13549 1
+ 52 13268
+ 2871 13270
= 13557 1
+ 1 13268
+ 5 13270
= 13560 8
refl 13559
law 13562
subst 13561 13268 12991 13277 13563
+ 1 13270
= 13557 13565
refl 13556
law 13567
subst 13566 52 1 2874 13568
subst 13558 13559 13520 13564 13569
spec 9691 13186 9692
subst 13555 13556 13520 13570 13571
refl 13552
law 13573
subst 13554 13547 13520 13572 13574
+ 1 13549
= 13550 13576
= 13512 1
+ 11770 13309
+ 11770 13311
= 13580 1
+ 51 13309
+ 51 13311
= 13583 313
refl 13582
law 13585
subst 13584 13309 13186 13338 13586
= 13580 13342
refl 13579
law 13589
subst 13588 11770 51 11785 13590
subst 13581 13582 13456 13587 13591
spec 11792 13186 11793
subst 13578 13579 13456 13592 13593
refl 13548
law 13595
subst 13577 13509 13456 13594 13596
subst 13551 13552 13521 13575 13597
spec 9793 13456 13365
subst 13519 13548 13521 13598 13599
subst 13519 13521 13463 13546 13600
refl 13516
law 13602
subst 13518 13510 13463 13601 13603
+ 1 13513
= 13514 13605
refl 13511
law 13607
subst 13606 13509 13456 13594 13608
subst 13515 13516 13464 13604 13609
* 13458 1
+ 55 9791
= 13611 13612
spec 9794 313 9795
spec 13613 13456 13614
subst 13461 13511 13464 13610 13615
subst 13461 13464 12998 13508 13616
* 193 1
s 13618
* 13455 13619
* 13458 12988
= 13621 13611
= 12988 1
+ 13186 51
+ 13190 51
= 13625 1
+ 51 12982
+ 1 13627
spec 11112 12982 11114
+ 12982 51
+ 1 13630
+ 421 51
+ 5 13632
= 13633 8
= 13053 13390
spec 15 12982 1784
spec 13635 51 13636
refl 13631
law 13638
subst 13634 13630 13627 13637 13639
spec 13226 51 13227
subst 13626 13631 13628 13640 13641
subst 13626 13628 13456 13629 13642
s 13186
= 1 13625
+ 13186 0
s 13646
+ 13190 0
s 13648
= 13649 193
add0 13186
law 13651
refl 13647
law 13653
subst 13650 13646 13186 13652 13654
addS 13186 0
law 13656
subst 13626 13647 13644 13655 13657
refl 13624
law 13659
subst 13645 13624 13644 13658 13660
= 12988 193
= 12987 1
* 313 1
* 9790 5
= 13665 1
+ 55 12982
+ 244 421
= 13668 13390
refl 13667
law 13670
subst 13669 55 1 10187 13671
spec 9793 1 13365
subst 13666 13667 13186 13672 13673
= 12987 64
refl 13618
law 13676
subst 13675 193 313 12252 13677
subst 13663 13664 13186 13674 13678
refl 13619
law 13680
subst 13662 13618 13186 13679 13681
subst 13623 13644 13624 13661 13682
subst 13623 13624 13456 13643 13683
refl 13620
law 13685
subst 13622 13619 13456 13684 13686
* 1 12988
= 12989 13688
s 193
= 6536 1
+ 313 51
+ 9790 51
= 13693 1
+ 51 12233
+ 51 12205
= 13696 313
refl 13695
law 13698
subst 13697 12233 313 12235 13699
spec 11654 51 12229
subst 13694 13695 13455 13700 13701
s 313
= 1 13693
+ 313 0
s 13705
+ 9790 0
s 13707
= 13708 193
add0 313
law 13710
refl 13706
law 13712
subst 13709 13705 313 13711 13713
addS 313 0
law 13715
subst 13694 13706 13703 13714 13716
refl 13692
law 13718
subst 13704 13692 13703 13717 13719
= 6536 193
refl 13690
law 13722
subst 13721 193 313 12252 13723
subst 13691 13703 13692 13720 13724
subst 13691 13692 13455 13702 13725
* 13690 13619
refl 13727
law 13728
subst 13689 13690 13455 13726 13729
subst 12990 13620 13457 13687 13730
subst 12990 13457 12998 13617 13731
subst 12990 12998 13001 13454 13732
subst 12985 193 5 12986 13733
mp 12978 12979 13734
intro 13735
mp 12975 1784 13736
intro 13737
gen 13738
mp 196 12969 13739
intro 13740
dne 13741
intro 13742
gen 13743
mp 429 12967 13744
intro 13745
spec 198 1 1784
spec 3178 1 3179
mp 326 13748 1784
subst 4330 1 0 1784 4404
mp 3176 13749 13750
intro 13751
mp 192 13747 13752
intro 13753
gen 13754
mp 420 13746 13755
intro 13756
imp 407 89
all 13758
= 8247 17
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 691 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
* 193 5
spec 397 13770 1784
spec 13769 17 13771
imp 699 89
all 13773
imp 13774 89
spec 13773 1 1784
imp 8254 699
* 459 1
+ 13778 5
= 13779 590
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 6008 13784
imp 13785 89
imp 13786 6017
all 13787
= 400 597
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 268 13793
imp 13794 89
= 597 270
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 268 13800
imp 13801 89
imp 13795 13802
all 13803
all 13804
spec 411 112 1784
spec 13805 17 13806
spec 13788 5 13807
spec 13777 1 13808
mp 407 13809 1784
mp 277 13776 13810
intro 13811
mp 13775 1784 13812
intro 13813
gen 13814
mp 13759 13772 13815
intro 13816
dne 13817
gen 13818
gen 13819
gen 13820
mp 418 13757 13821
intro 13822
mp 406 1784 8393
intro 13824
dne 13825
mp 268 1784 13826
mp 404 1784 1784
intro 13828
intro 13829
mp 406 1784 13830
intro 13831
dne 13832
spec 542 1 1784
= 1 8406
subst 13835 400 127 1784 8414
subst 1787 400 270 8415 13836
mp 271 13834 13837
intro 13838
mp 544 1784 13839
intro 13840
gen 13841
mp 403 13833 13842
intro 13843
dne 13844
mp 274 13827 13845
intro 13846
intro 13847
gen 13848
gen 13849
gen 13850
gen 13851
mp 412 13823 13852
intro 13853
= 386 168
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 384 13859
imp 13860 89
imp 13861 89
all 13862
imp 13863 89
imp 396 13864
all 13865
= 7 168
imp 13867 89
all 13868
imp 13869 89
+ 979 5
= 13871 0
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 13870 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
ind 396
+ 58 0
= 13883 0
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 317 13888
imp 13889 89
spec 13879 0 1784
mp 317 1784 12174
* 193 0
+ 13893 0
= 13894 0
spec 13885 0 1784
* 6 0
+ 13897 0
= 13898 1
mul0 193
law 13900
add0 13893
law 13902
subst 13899 13893 0 13901 13903
mp 13895 13896 13904
intro 13905
mp 13887 13892 13906
intro 13907
mp 13890 13891 13908
intro 13909
mp 13881 13882 13910
+ 646 5
= 13912 380
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
imp 11277 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
mp 390 1784 1784
intro 13923
intro 13924
mp 392 1784 13925
intro 13926
dne 13927
+ 5127 5
= 13929 636
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 11364 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
= 6 380
imp 13940 89
= 6231 636
imp 13942 89
all 13943
imp 13944 89
+ 646 168
= 13946 380
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13945 13951
imp 13952 89
spec 13937 6 1784
imp 12204 89
= 6236 5
imp 13956 89
all 13957
imp 13958 89
imp 13955 13959
imp 5488 13960
spec 210 6 1784
spec 13961 380 13962
mp 7579 13963 1784
mp 13941 13964 1784
mp 13945 1784 13965
+ 385 6
= 13967 168
spec 13948 1 1784
+ 643 168
= 13970 1
s 386
s 8436
= 13973 193
refl 13972
law 13975
subst 13974 386 17 1784 13976
addS 385 5
law 13978
subst 13971 13972 168 13977 13979
mp 13968 13969 13980
intro 13981
mp 13950 13966 13982
intro 13983
mp 13953 13954 13984
intro 13985
mp 13939 1784 13986
intro 13987
+ 646 0
= 13989 380
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
imp 5236 13994
imp 13995 89
spec 13937 0 1784
spec 317 112 1784
mp 5236 1784 13998
* 380 193
+ 14000 0
= 14001 168
spec 13991 193 1784
+ 8866 0
= 14004 1
+ 385 380
= 8711 1
+ 64 1
+ 64 168
= 14008 14009
= 1 636
= 1 168
refl 6
law 14013
subst 14012 6 380 1784 14014
refl 380
law 14016
subst 14011 380 6 14015 14017
+ 58 6
refl 14019
law 14020
subst 14010 6 380 14018 14021
subst 14007 13967 168 13980 14022
mulS 380 1
law 14024
add0 14000
law 14026
subst 14005 14000 14006 14025 14027
subst 14005 14006 168 14023 14028
mp 14002 14003 14029
intro 14030
mp 13993 13999 14031
intro 14032
mp 13996 13997 14033
intro 14034
mp 13939 1784 14035
intro 14036
mp 13941 13988 14037
intro 14038
dne 14039
mp 13939 1784 14040
intro 14041
gen 14042
mp 389 13928 14043
intro 14044
dne 14045
intro 14046
mp 392 1784 8601
intro 14048
dne 14049
mp 384 14047 14050
mp 13922 1784 14051
intro 14052
gen 14053
mp 395 1784 14054
intro 14055
dne 14056
intro 14057
gen 14058
mp 13866 13911 14059
gen 14060
mp 398 13854 14061
intro 14062
= 8 380
imp 14064 89
all 14065
imp 14066 89
imp 14067 365
imp 326 14068
all 14069
imp 14070 369
imp 14071 89
imp 14072 89
imp 326 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 377 14078
all 14079
imp 216 89
all 14081
imp 14082 89
imp 14083 365
imp 326 14084
all 14085
imp 14086 200
imp 14087 89
imp 14088 89
imp 326 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
ind 377
= 59 168
imp 14096 89
all 14097
imp 14098 89
imp 14083 14099
imp 326 14100
all 14101
imp 102 89
imp 14102 14103
imp 14104 89
imp 14105 89
imp 317 14106
imp 14107 89
spec 14092 193 1784
= 313 0
imp 14110 89
all 14111
imp 14112 89
spec 181 0 1784
imp 108 326
imp 322 14115
all 14116
spec 125 51 1784
spec 14117 1 14118
spec 14116 0 14119
mp 326 14120 1784
mp 14083 14121 1784
mp 14113 14114 14122
intro 14123
dne 14124
intro 14125
intro 14126
gen 14127
mp 14102 1784 14128
mp 102 14129 8229
intro 14130
mp 14105 13892 14131
intro 14132
mp 14108 14109 14133
intro 14134
mp 14094 14095 14135
= 8 636
imp 14137 89
all 14138
imp 14139 89
imp 14140 365
imp 326 14141
all 14142
imp 710 89
imp 14143 14144
imp 14145 89
imp 14146 89
imp 326 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
* 5 168
= 313 14153
imp 14154 89
all 14155
imp 14156 89
* 17 380
= 59 14158
imp 14159 89
all 14160
imp 14161 89
imp 14067 14162
imp 326 14163
all 14164
= 113 14153
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 14165 14170
imp 14171 89
imp 14172 89
imp 14157 14173
imp 14174 89
spec 14150 13432 1784
= 313 168
imp 14177 89
all 14178
imp 14179 89
spec 333 1 1784
spec 332 6 14181
mp 326 14182 1784
spec 317 5 1784
mp 14180 14183 14184
mp 14157 1784 14185
imp 14012 89
= 70 112
imp 14188 89
all 14189
imp 14190 89
= 70 148
imp 14192 89
all 14193
imp 14194 89
imp 14191 14195
spec 346 1 1784
spec 345 5 14197
spec 14196 168 14198
imp 445 494
imp 326 14200
spec 14201 1 1784
mp 326 14202 1784
spec 348 17 11488
spec 209 168 11486
mp 14067 14205 1784
mp 14187 14206 1784
mp 384 14204 14207
mp 361 14203 14208
mp 365 14199 14209
mp 14162 1784 14210
intro 14211
= 64 14153
spec 14160 5 1784
= 1788 14158
subst 4330 1 168 1784 4404
* 1 380
= 385 14217
spec 66 168 1784
spec 14218 5 14219
subst 14215 168 1 14216 14220
mp 14213 14214 14221
intro 14222
mp 14162 1784 14223
intro 14224
mp 14187 14212 14225
intro 14226
dne 14227
intro 14228
intro 14229
gen 14230
mp 14165 1784 14231
= 8 14153
imp 14233 89
all 14234
imp 14235 89
spec 7369 1 7370
spec 9105 13432 14237
mp 121 14238 1784
spec 356 1 1784
spec 355 6 14240
mp 14180 14241 14184
mp 14236 14239 14242
mp 14169 14232 14243
intro 14244
mp 14172 14186 14245
intro 14246
mp 14175 14176 14247
intro 14248
intro 14249
mp 121 1784 1784
intro 14251
intro 14252
mp 370 1784 14253
intro 14254
dne 14255
mp 121 14250 14256
intro 14257
mp 368 1784 1784
intro 14259
intro 14260
mp 370 1784 14261
intro 14262
dne 14263
mp 368 14258 14264
intro 14265
mp 371 1784 1784
intro 14267
intro 14268
mp 373 1784 14269
intro 14270
dne 14271
mp 371 14266 14272
intro 14273
mp 373 1784 7540
intro 14275
dne 14276
mp 326 14274 14277
intro 14278
mp 374 14279 1784
mp 14152 1784 14280
intro 14281
gen 14282
mp 376 1784 14283
intro 14284
dne 14285
intro 14286
gen 14287
mp 14080 14136 14288
gen 14289
mp 379 14063 14290
intro 14291
+ 9626 1
= 14293 69
imp 14294 89
all 14295
imp 14296 89
= 25 9626
imp 14298 89
all 14299
imp 14300 89
= 113 10468
imp 14302 89
all 14303
imp 14304 89
+ 10468 1
= 14306 5
imp 14307 89
all 14308
imp 14309 89
imp 14310 121
imp 14305 14311
spec 9106 2871 9107
spec 14312 59 14313
= 5 2871
imp 1663 121
spec 110 5 1784
spec 14316 2871 14317
= 1 9626
refl 2871
law 14320
subst 14319 2871 5 9649 14321
mp 14315 14318 14322
mp 14301 14314 14323
= 14306 148
imp 14325 89
all 14326
imp 14327 89
imp 326 14328
imp 2351 14329
= 147 10479
imp 14331 89
all 14332
imp 14333 89
imp 108 14334
imp 2406 14335
all 14336
= 1682 112
imp 14338 89
all 14339
imp 14340 89
+ 3270 1
= 14342 148
imp 14343 89
all 14344
imp 14345 89
imp 108 14346
imp 14341 14347
all 14348
all 14349
spec 157 5 1784
spec 14350 5 14351
spec 14337 51 14352
spec 14330 1 14353
mp 1547 14354 7573
mp 326 14355 1784
mp 14297 14324 14356
intro 14357
gen 14358
gen 14359
mp 357 14292 14360
intro 14361
+ 12207 1
= 14363 12205
imp 14364 89
all 14365
imp 14366 89
= 10346 18
imp 14368 89
all 14369
imp 14370 89
imp 14371 9103
all 14372
spec 166 5 1784
spec 14373 1 14374
spec 164 51 14375
= 169 12205
imp 14377 89
all 14378
imp 14379 89
= 14363 168
imp 14381 89
all 14382
imp 14383 89
+ 10630 1
= 14385 380
imp 14386 89
all 14387
imp 14388 89
= 14385 5
imp 14390 89
all 14391
imp 14392 89
imp 5488 14393
imp 14389 14394
+ 9802 1
= 14396 17
imp 14397 89
all 14398
imp 14399 89
= 14396 5
imp 14401 89
all 14402
imp 14403 89
imp 108 14404
imp 14400 14405
all 14406
spec 125 12205 1784
spec 14407 6 14408
spec 14395 12233 14409
= 12205 6
imp 12209 14393
spec 110 12205 1784
spec 14412 6 14413
subst 14012 6 9790 12222 14014
subst 12209 9790 6 14415 12206
mp 14411 14414 14416
mp 14384 14410 14417
= 7 12205
imp 14419 89
all 14420
imp 14421 89
= 740 168
imp 14423 89
all 14424
imp 14425 89
imp 186 5488
imp 14426 14427
spec 5501 193 5502
spec 14428 12233 14429
mp 173 14430 1784
= 193 12233
imp 12232 186
spec 110 193 1784
spec 14433 12233 14434
subst 12236 12233 313 12235 12250
subst 12232 313 12233 14436 12252
mp 14432 14435 14437
mp 14422 14431 14438
mp 14380 14418 14439
mp 14367 14376 14440
intro 14441
gen 14442
gen 14443
mp 350 14362 14444
intro 14445
= 10129 430
imp 14447 89
all 14448
imp 14449 89
* 112 64
= 14451 69
spec 14448 64 1784
* 127 3265
= 14454 1
* 335 5
* 10479 17
= 14457 1788
refl 14456
law 14459
subst 14458 335 17 1784 14460
= 1 14457
spec 10985 1 10986
spec 10514 5 14463
subst 14462 14456 14451 14464 14460
subst 14455 14456 69 14461 14465
mp 14452 14453 14466
intro 14467
mp 14450 1784 14468
intro 14469
gen 14470
mp 338 1784 14471
intro 14472
dne 14473
intro 14474
gen 14475
gen 14476
gen 14477
mp 347 14446 14478
intro 14479
+ 11770 1
= 14481 69
imp 14482 89
all 14483
imp 14484 89
= 313 11770
imp 14486 89
all 14487
imp 14488 89
= 14481 5
imp 14490 89
all 14491
imp 14492 89
imp 14493 326
imp 14489 14494
spec 14117 11770 14118
spec 14495 59 14496
= 51 11770
= 51 1
imp 14499 326
spec 110 51 1784
spec 14500 11770 14501
= 1 11770
refl 11770
law 14504
subst 14503 11770 51 11785 14505
mp 14498 14502 14506
mp 14489 14497 14507
= 14481 148
imp 14509 89
all 14510
imp 14511 89
imp 326 14512
imp 571 14513
= 9162 10479
imp 14515 89
all 14516
imp 14517 89
imp 108 14518
imp 441 14519
all 14520
spec 9177 5 9178
spec 14521 51 14522
spec 14514 1 14523
mp 322 14524 1784
mp 326 14525 1784
mp 14485 14508 14526
intro 14527
intro 14528
gen 14529
gen 14530
mp 334 14480 14531
intro 14532
imp 97 317
spec 175 0 1784
spec 14534 1 14535
mp 97 14536 11259
gen 14537
mp 318 14533 14538
intro 14539
= 51 251
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 249 14545
imp 14546 89
= 51 270
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 268 14552
imp 14553 89
= 51 289
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 287 14559
imp 14560 89
imp 14554 14561
imp 262 14562
all 14563
all 14564
imp 14547 89
imp 14565 14566
imp 14567 89
imp 14568 89
imp 14547 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
spec 310 51 1784
s 11770
= 243 14576
imp 14577 89
all 14578
imp 14579 89
* 1 14576
+ 14581 51
= 51 14582
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
imp 14580 14587
imp 14588 89
* 168 51
s 14590
= 7 14591
imp 14592 89
all 14593
imp 14594 89
* 1 14591
+ 14596 5
= 51 14597
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 14595 14602
imp 14603 89
* 281 51
s 14605
= 280 14606
imp 14607 89
all 14608
imp 14609 89
* 1 14606
+ 14611 278
= 51 14612
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 14610 14617
imp 14618 89
imp 14604 14619
imp 262 14620
all 14621
all 14622
imp 14589 89
imp 14623 14624
imp 14625 89
imp 14626 89
imp 14589 14627
imp 14628 89
spec 14572 51 1784
+ 242 0
= 14631 14576
spec 14578 0 1784
= 14631 1
+ 51 51
= 1 14576
= 14576 1
= 1 14635
= 14635 1
+ 51 0
s 14640
= 14641 193
add0 51
law 14643
refl 14641
law 14645
subst 14642 14640 51 14644 14646
addS 51 0
law 14648
subst 14639 14641 242 14647 14649
refl 14635
law 14651
subst 14638 14635 242 14650 14652
= 14576 193
refl 14576
law 14655
subst 14654 11770 51 11785 14656
subst 14637 242 14635 14653 14657
subst 14636 14576 14635 14658 14656
+ 14635 0
add0 14635
law 14661
= 14631 12238
refl 14631
law 14664
subst 14663 242 14635 14653 14665
subst 14634 14660 14635 14662 14666
subst 14634 14635 14576 14659 14667
mp 14632 14633 14668
intro 14669
mp 14580 1784 14670
* 0 14576
+ 14672 51
= 51 14673
spec 14584 0 1784
= 1 14673
= 14673 1
+ 0 51
spec 3 51 1784
= 14673 12233
= 14672 1
* 0 14635
spec 49 14635 1784
= 14672 48
refl 14672
law 14685
subst 14684 14576 14635 14658 14686
subst 14681 14682 0 14683 14687
refl 14673
law 14689
subst 14680 14672 0 14688 14690
subst 14677 14678 51 14679 14691
subst 14676 14673 51 14692 14690
mp 14674 14675 14693
intro 14694
mp 14586 14671 14695
intro 14696
mp 14589 1784 14697
mp 14623 1784 7631
mp 14589 14699 14697
intro 14700
mp 14626 14698 14701
intro 14702
mp 14629 14630 14703
intro 14704
mp 14574 14575 14705
intro 14706
mp 312 14540 14707
intro 14708
mp 186 1784 8947
intro 14710
dne 14711
intro 14712
gen 14713
gen 14714
mp 241 14709 14715
intro 14716
imp 4330 89
spec 209 5 11486
imp 369 361
spec 206 5 1784
spec 14720 1 14721
mp 200 14722 1784
mp 204 14719 14723
spec 14316 1 14317
subst 4330 1 5 1784 4404
mp 104 14725 14726
mp 108 1784 14727
intro 14728
mp 14718 14724 14729
intro 14730
gen 14731
gen 14732
mp 237 14717 14733
intro 14734
imp 117 89
= 221 220
* 112 193
= 220 14738
= 17 112
imp 14739 14740
imp 1311 14741
= 14738 221
= 112 5
imp 14743 14744
imp 9103 14745
all 14746
spec 226 5 1784
spec 14747 17 14748
spec 14742 1 14749
imp 14144 445
spec 206 17 1784
spec 14751 5 14752
mp 14736 14753 1784
mp 457 14750 14754
* 112 6
= 1 14756
refl 220
law 14758
subst 14757 220 221 1784 14759
mp 14737 14755 14760
subst 1899 5 17 14761 2218
mp 37 1784 14762
intro 14763
= 14738 220
imp 14765 1785
imp 132 14766
* 127 193
= 14768 221
= 127 5
imp 14769 14770
imp 7366 14771
all 14772
spec 226 17 1784
spec 14773 5 14774
spec 14767 1 14775
mp 117 14776 1784
mp 222 14777 1784
mp 37 1784 14778
intro 14779
mp 14736 14764 14780
intro 14781
dne 14782
intro 14783
gen 14784
gen 14785
gen 14786
mp 230 14735 14787
intro 14788
= 13432 0
= 127 128
= 1 2697
refl 2616
law 14793
subst 14792 2616 112 10637 14794
subst 14791 0 1 13750 14795
subst 3256 113 17 1784 14796
intro 14797
= 14008 0
= 10297 0
imp 14800 191
spec 218 64 1784
spec 14801 1 14802
+ 3265 5
= 14804 1
= 1 14153
mulS 1 5
law 14807
refl 13432
law 14809
subst 14806 13432 14008 14808 14810
subst 14805 13432 0 1784 14811
mp 14799 14803 14812
mp 191 14798 14813
intro 14814
+ 14756 13432
+ 14756 0
= 14816 14817
+ 1 14153
= 14819 12238
= 14153 0
imp 14820 14821
+ 1 14158
= 14823 13
= 14158 5
imp 14824 14825
all 14826
spec 46 13432 1784
spec 14827 0 14828
spec 14822 14756 14829
* 127 168
+ 14831 14153
= 14832 1
* 113 6
* 7193 168
= 14835 1
* 17 6
* 112 168
= 14838 1
+ 14831 0
= 1 14840
add0 14756
law 14842
refl 14817
law 14844
subst 14841 14817 14756 14843 14845
= 1 14831
refl 14756
law 14848
subst 14847 14756 14837 1784 14849
subst 14839 14756 14817 14846 14850
* 1 168
= 14835 14852
refl 14834
law 14854
subst 14853 113 17 1784 14855
subst 14836 14837 14817 14851 14856
+ 10256 112
+ 64 14858
+ 1 14859
= 1 14835
* 7376 9790
+ 5 127
* 14863 12189
= 14864 1
+ 1 64
+ 14866 14858
+ 12465 1
+ 5 10297
= 14868 14869
spec 22 64 9573
spec 14870 14858 14871
* 1 9790
* 112 9790
+ 14873 14874
* 5 12189
* 127 12189
+ 14876 14877
= 14878 1
+ 14866 14874
+ 12465 14877
= 14881 14868
= 14877 1
+ 112 10256
spec 10026 10256 10027
+ 10468 148
* 127 51
+ 14887 146
= 14888 1
+ 112 148
+ 127 146
= 14891 128
refl 14890
law 14893
subst 14892 148 10256 11010 14894
= 14888 12775
spec 53 112 1784
refl 14886
law 14898
subst 14896 10468 112 14897 14899
subst 14889 14890 14884 14895 14900
* 127 313
+ 14887 10129
= 14902 14903
spec 12543 51 12544
spec 14904 5 14905
subst 14883 14886 14884 14901 14906
subst 14883 14884 14858 14885 14907
refl 14880
law 14909
subst 14882 14874 14858 14908 14910
+ 1 14877
= 14878 14912
= 14876 1
+ 52 64
+ 2871 3265
+ 1 3265
= 14916 14917
refl 14915
law 14919
subst 14918 52 1 2874 14920
spec 9691 5 9692
subst 14914 14915 14866 14921 14922
refl 14875
law 14924
subst 14913 14873 14866 14923 14925
subst 14879 14880 14867 14911 14926
* 14863 1
+ 59 10129
= 14928 14929
spec 79 112 9702
spec 14930 9790 14931
subst 14865 14875 14867 14927 14932
subst 14865 14867 14860 14872 14933
* 7376 6
* 14863 168
= 14936 14928
refl 14935
law 14938
subst 14937 6 9790 12222 14939
spec 10026 1 10027
subst 14853 113 7376 14941 14855
subst 14836 14935 14862 14940 14942
subst 14836 14862 14860 14934 14943
subst 14861 14834 14860 14944 14855
+ 14858 14866
+ 10279 127
+ 14947 12465
= 14948 1
+ 64 112
+ 1 14950
+ 10256 14951
+ 3265 127
+ 5 14953
+ 10279 14954
= 14955 1
+ 10256 14950
+ 1 14957
+ 10279 14953
+ 5 14959
= 14960 8
+ 10279 10297
+ 3265 11640
= 14962 14963
spec 12667 64 12668
spec 14964 112 14965
refl 14958
law 14967
subst 14961 14957 14859 14966 14968
spec 12667 1 12668
spec 11642 14950 14970
subst 14956 14958 14860 14969 14971
+ 112 14866
+ 10256 14973
+ 127 12465
+ 10279 14975
= 14976 11640
= 14975 1
+ 112 64
+ 1 14979
+ 127 3265
+ 5 14981
= 14982 8
spec 10026 64 10027
refl 14980
law 14985
subst 14983 14979 14950 14984 14986
spec 10048 64 10049
subst 14978 14980 14951 14987 14988
refl 14974
law 14990
subst 14977 14973 14951 14989 14991
+ 14947 1
+ 10279 128
= 14993 14994
+ 10394 5
+ 14996 1
= 14997 12663
all 14998
spec 23 10256 1784
spec 14999 112 15000
spec 14995 14866 15001
subst 14949 14974 14952 14992 15002
subst 14949 14952 14860 14972 15003
+ 14858 13432
+ 14947 14153
= 15006 14993
= 14153 1
= 14153 59
subst 15009 6 9790 12222 14810
subst 15008 14873 14866 14923 15010
refl 15005
law 15012
subst 15007 13432 14866 15011 15013
= 14832 14819
= 14831 1
= 14831 10129
subst 15017 6 9790 12222 14849
subst 15016 14874 14858 14908 15018
refl 14816
law 15020
subst 15015 14756 14858 15019 15021
subst 14833 15005 14946 15014 15022
subst 14833 14946 14860 15004 15023
subst 14833 14860 14834 14945 15024
subst 14833 14834 14817 14857 15025
mp 14818 14830 15026
mp 14790 14815 15027
mp 1785 1784 15028
intro 15029
gen 15030
mp 116 1784 15031
intro 15032
dne 15033
intro 15034
intro 15035
gen 15036
gen 15037
gen 15038
mp 227 14789 15039
intro 15040
+ 5 193
= 15042 0
= 193 0
imp 15043 15044
imp 217 15045
all 15046
= 12238 0
= 0 0
imp 15048 15049
ind 217
refl 0
law 15052
intro 15053
mp 15050 15051 15054
= 9 0
nz 8
law 15057
s 18
= 15059 1
+ 17 6
= 1 15061
addS 5 1
law 15063
refl 15042
law 15065
subst 15062 15042 9 15064 15066
subst 15060 15042 0 1784 15067
mp 15056 15058 15068
intro 15069
dne 15070
intro 15071
intro 15072
gen 15073
mp 15047 15055 15074
gen 15075
mp 219 15041 15076
intro 15077
spec 5501 1 5502
spec 11253 5 15079
spec 6517 1 6518
mp 108 15081 1784
mp 187 15082 1784
mp 186 15080 15083
mp 204 15084 1784
mp 1542 7613 15085
intro 15086
dne 15087
intro 15088
intro 15089
gen 15090
gen 15091
mp 215 15078 15092
intro 15093
mp 192 13747 1784
spec 1303 1 1784
+ 636 5
= 15097 1
= 1 133
refl 135
law 15100
subst 15099 135 17 1784 15101
subst 1790 17 135 15102 1896
= 15097 128
+ 51 7376
+ 112 193
+ 127 6
= 1 15107
= 15107 1
+ 112 313
+ 127 9790
= 15111 1
+ 51 113
+ 51 7193
= 15114 313
refl 15113
law 15116
subst 15115 113 7376 14941 15117
+ 127 313
+ 51 128
= 15119 15120
spec 10038 51 10039
spec 15121 1 15122
subst 15112 15113 15105 15118 15123
= 15107 128
refl 15106
law 15126
subst 15125 193 313 12252 15127
subst 15109 15110 15105 15124 15128
subst 15108 15106 15105 15129 15127
+ 10423 1
+ 9771 5
= 15132 1
+ 9771 1
= 15134 15120
spec 11655 112 11656
spec 15135 1 15136
subst 15133 15113 15105 15118 15137
= 15097 13
refl 740
law 15140
subst 15139 380 10423 10647 15141
subst 15098 15131 15105 15138 15142
subst 15098 15105 15106 15130 15143
subst 15104 193 5 12986 15144
subst 15098 135 17 15103 15145
mp 1264 15096 15146
intro 15147
mp 1305 1784 15148
intro 15149
gen 15150
mp 196 15095 15151
intro 15152
dne 15153
mp 1267 1784 15154
intro 15155
= 112 113
= 1 2616
refl 2583
law 15159
subst 15158 2583 17 12613 15160
subst 15157 0 1 13750 15161
subst 1791 25 5 1784 15162
mp 37 1784 15163
intro 15164
dne 15165
mp 1267 1784 15166
intro 15167
mp 192 15156 15168
intro 15169
dne 15170
mp 1267 1784 15171
intro 15172
gen 15173
mp 107 1784 15174
intro 15175
dne 15176
intro 15177
intro 15178
gen 15179
gen 15180
mp 211 15094 15181
intro 15182
= 8 168
imp 15184 89
all 15185
imp 15186 89
imp 238 15187
all 15188
imp 206 15189
all 15190
imp 97 89
imp 15192 14083
all 15193
ind 206
mp 97 1784 11259
intro 15196
dne 15197
intro 15198
gen 15199
mp 15194 15195 15200
= 25 380
imp 15202 89
all 15203
imp 15204 89
spec 175 1 1784
spec 174 17 15206
spec 14751 1 1784
= 637 6
imp 15209 89
all 15210
imp 15211 89
imp 710 15212
spec 175 17 1784
spec 15213 1 15214
mp 121 15215 1784
subst 5498 193 5 12986 15216
mp 1267 1784 15217
intro 15218
mp 369 15208 15219
mp 361 15207 15220
subst 14140 193 5 12986 15221
mp 15205 1784 15222
intro 15223
gen 15224
mp 196 15095 15225
intro 15226
dne 15227
mp 15187 1784 15228
intro 15229
spec 97 6 1784
subst 14067 0 1 13750 15231
mp 15187 1784 15232
intro 15233
mp 192 15230 15234
intro 15235
dne 15236
intro 15237
gen 15238
intro 15239
gen 15240
mp 15191 15201 15241
mp 207 15183 15242
intro 15243
imp 15044 89
= 6 193
imp 15246 89
all 15247
imp 15248 89
imp 15245 15249
imp 198 15250
all 15251
imp 15049 89
= 0 193
imp 15254 89
all 15255
imp 15256 89
imp 15253 15257
ind 198
mp 15049 1784 15053
intro 15260
dne 15261
intro 15262
mp 15258 15259 15263
= 193 193
spec 15247 1 1784
refl 193
law 15267
mp 15265 15266 15268
intro 15269
intro 15270
intro 15271
gen 15272
mp 15252 15264 15273
mp 199 15244 15274
intro 15275
mp 186 15080 1784
spec 110 1 1784
spec 109 5 15278
subst 1899 5 1 1784 2218
mp 4330 15279 15280
mp 204 15277 15281
mp 1542 7613 15282
intro 15283
intro 15284
gen 15285
gen 15286
mp 190 15276 15287
intro 15288
nz 1
law 15290
= 15042 2581
+ 1 6
= 15293 12238
= 6 0
imp 15294 15295
+ 1 168
= 15297 13
= 168 5
imp 15298 15299
all 15300
spec 46 193 1784
spec 15301 0 15302
spec 15296 5 15303
= 15061 1
= 1 2583
refl 2581
law 15307
subst 15306 2581 5 2866 15308
subst 12188 5 2581 15309 1784
+ 17 9790
= 15311 1
+ 17 313
= 15313 12198
spec 9879 51 9880
spec 15314 1 15315
subst 15312 11111 12185 12196 15316
= 15061 25
subst 15318 193 313 12252 15066
subst 15305 11110 12185 15317 15319
subst 15305 12185 7 12227 15320
subst 15305 7 2581 15310 15321
mp 15292 15304 15322
mp 15044 15291 15323
mp 89 1784 15324
intro 15325
gen 15326
mp 179 1784 15327
intro 15328
dne 15329
intro 15330
gen 15331
mp 182 15289 15332
intro 15333
spec 14424 1 1784
+ 380 5
= 15336 193
= 1 135
refl 25
law 15339
subst 15338 25 5 1784 15340
subst 1899 5 25 15341 2218
= 15336 1
+ 51 42
s 25
s 135
= 1 15346
= 15346 1
+ 42 51
+ 5 112
+ 15350 51
= 15351 1
+ 1 12189
spec 11112 17 11114
+ 1 12207
+ 5 10630
= 15356 8
refl 15355
law 15358
subst 15357 12207 12189 12608 15359
+ 15350 1
= 15361 9877
spec 22 17 9573
spec 15362 51 15363
subst 15352 15355 15353 15360 15364
subst 15352 15353 15344 15354 15365
s 42
= 1 15351
+ 42 0
s 15369
+ 15350 0
s 15371
= 15372 193
add0 42
law 15374
refl 15370
law 15376
subst 15373 15369 42 15375 15377
addS 42 0
law 15379
subst 15352 15370 15367 15378 15380
refl 15349
law 15382
subst 15368 15349 15367 15381 15383
= 15346 193
spec 7377 1 7378
refl 15345
law 15387
subst 15385 25 42 15386 15388
subst 15348 15367 15349 15384 15389
subst 15348 15349 15344 15366 15390
subst 15347 15345 15344 15391 15388
+ 10423 5
= 15393 1
+ 51 135
= 15395 313
refl 12198
law 15397
subst 15396 25 42 15386 15398
= 15131 15113
spec 11655 17 11656
spec 15400 1 15401
subst 15394 12198 15344 15399 15402
= 15336 13
refl 169
law 15405
subst 15404 168 12189 12623 15406
subst 15343 12197 15344 15403 15407
subst 15343 15344 15345 15392 15408
subst 15337 25 5 15342 15409
mp 170 15335 15410
intro 15411
mp 14426 1784 15412
intro 15413
gen 15414
mp 107 1784 15415
intro 15416
dne 15417
intro 15418
gen 15419
gen 15420
mp 176 15334 15421
intro 15422
spec 130 1 1784
+ 113 5
= 15425 18
= 10346 113
= 7193 112
imp 15427 15428
= 7071 8
= 7070 5
imp 15430 15431
all 15432
spec 40 113 1784
spec 15433 17 15434
spec 15429 5 15435
+ 7193 17
= 15437 1
+ 1 15350
+ 133 5
= 1 15440
= 15440 1
+ 17 127
+ 15443 5
= 15444 1
+ 5 7376
spec 32 112 9895
+ 17 7193
= 15448 25
refl 9877
law 15450
subst 15449 113 7376 14941 15451
+ 15443 1
+ 17 128
= 15453 15454
spec 9531 112 9532
spec 15455 1 15456
subst 15445 9877 15446 15452 15457
subst 15445 15446 15439 15447 15458
= 15440 13
spec 10026 5 10027
refl 159
law 15462
subst 15460 135 15350 15461 15463
subst 15442 15361 15439 15459 15464
subst 15441 159 15439 15465 15463
+ 7376 5
+ 14863 17
= 15468 1
+ 1 135
+ 5 133
= 15471 8
refl 15470
law 15473
subst 15472 135 15350 15461 15474
+ 14863 1
= 15476 10047
spec 22 112 9573
spec 15477 5 15478
subst 15469 15470 15439 15475 15479
= 15437 42
refl 15425
law 15482
subst 15481 113 7376 14941 15483
subst 15438 15467 15439 15480 15484
subst 15438 15439 159 15466 15485
subst 15438 159 18 1784 15486
mp 15426 15436 15487
mp 114 15424 15488
intro 15489
mp 132 1784 15490
intro 15491
gen 15492
mp 162 1784 15493
intro 15494
dne 15495
intro 15496
gen 15497
gen 15498
gen 15499
mp 167 15423 15500
intro 15501
* 446 112
+ 15503 1
= 15504 146
imp 15505 89
all 15506
imp 15507 89
* 590 127
+ 15509 1
= 15510 15503
imp 15511 89
all 15512
imp 15513 89
+ 10256 10129
+ 15503 15515
= 15516 146
spec 15512 15515 1784
+ 10279 64
+ 15509 15519
= 15520 3299
= 1 9422
refl 553
law 15523
subst 15522 553 127 1784 15524
subst 4634 127 553 15525 4797
* 9422 5
+ 10279 15527
+ 15509 15528
* 9422 1
= 15529 15530
= 1 7193
refl 113
law 15533
subst 15532 113 17 1784 15534
subst 1790 17 113 15535 1896
= 15529 1
+ 10256 10394
+ 4566 15538
+ 64 15539
* 553 113
* 9422 7193
= 1 15542
= 15542 1
+ 5 446
* 15545 7376
+ 17 590
* 15547 14863
= 15548 1
+ 64 10256
+ 4566 10394
+ 15550 15551
+ 3265 10279
* 127 590
+ 4255 15554
+ 15553 15555
= 15556 1
+ 10256 15551
+ 64 15558
+ 10279 15555
+ 3265 15560
= 15561 10297
+ 10279 9501
+ 4255 11640
= 15563 15564
spec 12667 4566 12668
spec 15565 10394 15566
refl 15559
law 15568
subst 15562 15558 15539 15567 15569
+ 15553 1
= 15571 14963
spec 10414 10256 10415
spec 15572 15551 15573
subst 15557 15559 15540 15570 15574
* 5 7376
* 446 7376
+ 15576 15577
* 17 14863
* 590 14863
+ 15579 15580
= 15581 1
+ 15550 15577
+ 15553 15580
= 15584 15571
= 15580 1
+ 9787 15503
+ 4263 15509
= 15588 1
+ 4566 15503
+ 4255 15509
= 15591 9501
spec 3276 112 3277
refl 15590
law 15594
subst 15592 15503 10394 15593 15595
+ 1 15509
= 15588 15597
refl 15587
law 15599
subst 15598 9787 4566 10111 15600
subst 15589 15590 15551 15596 15601
* 590 8
+ 4263 3248
= 15603 15604
* 597 8
+ 3309 3247
= 15606 15607
all 15608
spec 74 446 1784
spec 15609 1 15610
spec 15605 112 15611
subst 15586 15587 15551 15602 15612
refl 15583
law 15614
subst 15585 15577 15551 15613 15615
+ 1 15580
= 15581 15617
= 15579 1
+ 59 10256
+ 69 10279
= 15621 12487
refl 15620
law 15623
subst 15622 59 64 11700 15624
spec 9640 1 9641
spec 72 112 15626
subst 15619 15620 15550 15625 15627
refl 15578
law 15629
subst 15618 15576 15550 15628 15630
subst 15582 15583 15552 15616 15631
* 15547 1
+ 70 3248
= 15633 15634
* 135 1
+ 335 59
= 15636 15637
all 15638
spec 80 5 1784
spec 15639 446 15640
spec 15635 7376 15641
subst 15549 15578 15552 15632 15642
subst 15549 15552 15540 15575 15643
* 15545 113
* 15547 7193
= 15646 15633
refl 15645
law 15648
subst 15647 113 7376 14941 15649
* 1 7193
= 15542 15651
spec 9733 5 9734
refl 15541
law 15654
subst 15652 553 15545 15653 15655
subst 15544 15645 15546 15650 15656
subst 15544 15546 15540 15644 15657
subst 15543 15541 15540 15658 15655
+ 4566 10256
+ 64 15660
+ 10394 15661
+ 4255 10279
+ 3265 15663
+ 15554 15664
= 15665 1
+ 10394 15660
+ 64 15667
+ 15554 15663
+ 3265 15669
= 15670 10297
= 15669 1
+ 10394 10256
+ 4566 15673
+ 15554 10279
+ 4255 15675
= 15676 9501
+ 15554 1
+ 1 15554
= 15678 15679
spec 15 10394 1784
spec 15680 10256 15681
refl 15674
law 15683
subst 15677 15673 15538 15682 15684
+ 15554 9501
+ 4255 15678
= 15686 15687
* 446 597
+ 15689 8
+ 15689 1
+ 5 15691
= 15690 15692
all 15693
spec 34 10394 1784
spec 15694 4566 15695
spec 15688 10256 15696
subst 15672 15674 15539 15685 15697
refl 15668
law 15699
subst 15671 15667 15539 15698 15700
+ 15554 10297
+ 3265 15678
= 15702 15703
spec 15694 64 15695
spec 15704 15660 15705
subst 15666 15668 15540 15701 15706
* 553 1
+ 10256 15708
+ 10394 15709
+ 15554 15528
= 15711 15678
= 15528 1
+ 64 4566
+ 10256 15714
+ 3265 4255
+ 10279 15716
= 15717 1
+ 10256 4566
+ 64 15719
+ 10279 4255
+ 3265 15721
= 15722 10297
spec 12488 4566 12489
refl 15720
law 15725
subst 15723 15719 15660 15724 15726
spec 14964 4566 14965
subst 15718 15720 15661 15727 15728
= 15528 11640
= 15527 1
* 15545 1
* 15547 5
= 15733 1
+ 59 9787
+ 69 4263
= 15736 1
+ 64 9787
+ 3265 4263
= 15739 10297
refl 15738
law 15741
subst 15740 9787 4566 10111 15742
= 15736 10115
refl 15735
law 15745
subst 15744 59 64 11700 15746
subst 15737 15738 15714 15743 15747
spec 15635 1 15641
subst 15734 15735 15714 15748 15749
= 15527 64
refl 15708
law 15752
subst 15751 553 15545 15653 15753
subst 15731 15732 15714 15750 15754
refl 15709
law 15756
subst 15730 15708 15714 15755 15757
subst 15713 15715 15661 15729 15758
refl 15710
law 15760
subst 15712 15709 15661 15759 15761
+ 1 15528
= 15529 15763
+ 15503 15709
refl 15765
law 15766
subst 15764 15503 10394 15593 15767
subst 15537 15710 15662 15762 15768
subst 15537 15662 15540 15707 15769
subst 15537 15540 15541 15659 15770
subst 15531 113 17 15536 15771
subst 15521 553 127 15526 15772
mp 15517 15518 15773
intro 15774
mp 15514 1784 15775
intro 15776
gen 15777
mp 116 1784 15778
intro 15779
dne 15780
mp 15508 1784 15781
intro 15782
gen 15783
mp 131 1784 15784
intro 15785
dne 15786
intro 15787
intro 15788
gen 15789
gen 15790
gen 15791
gen 15792
mp 158 15502 15793
intro 15794
+ 1177 1
= 15796 133
imp 15797 89
all 15798
imp 15799 89
+ 3042 1
= 15801 1177
imp 15802 89
all 15803
imp 15804 89
+ 1177 8
= 15806 133
spec 15803 8 1784
+ 3042 18
= 15809 7376
+ 9422 1
= 15809 15811
= 15809 1
+ 112 446
+ 5 15814
+ 1 15815
+ 553 113
+ 9422 7193
= 1 15818
= 15818 1
+ 15545 7376
+ 15547 14863
= 15822 1
+ 1 15814
+ 5 15824
spec 32 15814 9895
+ 446 7376
+ 5 15827
+ 590 14863
+ 17 15829
= 15830 25
= 15829 1
+ 1 1177
+ 5 3042
= 15834 8
spec 9733 112 9734
refl 15833
law 15837
subst 15835 1177 15814 15836 15838
+ 590 8
+ 5 1030
= 15840 15841
+ 597 8
+ 5 1602
= 15843 15844
all 15845
spec 34 446 1784
spec 15846 1 15847
spec 15842 112 15848
subst 15832 15833 15824 15839 15849
refl 15828
law 15851
subst 15831 15827 15824 15850 15852
+ 15547 1
+ 17 1030
= 15854 15855
spec 9531 446 9532
spec 15856 7376 15857
subst 15823 15828 15825 15853 15858
subst 15823 15825 15816 15826 15859
+ 15545 113
+ 15547 7193
= 15862 15854
refl 15861
law 15864
subst 15863 113 7376 14941 15865
+ 1 7193
= 15818 15867
refl 15817
law 15869
subst 15868 553 15545 15653 15870
subst 15820 15861 15821 15866 15871
subst 15820 15821 15816 15860 15872
subst 15819 15817 15816 15873 15870
+ 15814 13
+ 127 590
+ 15876 9582
= 15877 1
+ 1 15545
+ 112 15879
+ 5 15547
+ 127 15881
= 15882 1
+ 112 15545
+ 1 15884
+ 127 15547
+ 5 15886
= 15887 8
+ 127 25
= 15889 15454
spec 10038 5 10039
spec 15890 446 15891
refl 15885
law 15893
subst 15888 15884 15815 15892 15894
spec 10048 15545 10049
subst 15883 15885 15816 15895 15896
+ 446 13
+ 112 15898
+ 590 9582
+ 127 15900
= 15901 128
= 15900 1
+ 1 553
+ 5 9422
= 15905 8
refl 15904
law 15907
subst 15906 553 15545 15653 15908
spec 15842 5 15848
subst 15903 15904 15879 15909 15910
refl 15899
law 15912
subst 15902 15898 15879 15911 15913
+ 15876 1
+ 127 1030
= 15915 15916
+ 553 1
= 15918 10035
all 15919
spec 23 112 1784
spec 15920 446 15921
spec 15917 13 15922
subst 15878 15899 15880 15914 15923
subst 15878 15880 15816 15897 15924
+ 15814 8
+ 15876 18
= 15927 15915
refl 15926
law 15929
subst 15928 8 13 9837 15930
+ 1 18
= 15809 15932
refl 15806
law 15934
subst 15933 1177 15814 15836 15935
subst 15813 15926 15875 15931 15936
subst 15813 15875 15816 15925 15937
subst 15813 15816 15817 15874 15938
subst 15812 113 17 15536 15939
subst 15810 553 127 15526 15940
mp 15807 15808 15941
intro 15942
mp 15805 1784 15943
intro 15944
gen 15945
mp 116 1784 15946
intro 15947
dne 15948
mp 15800 1784 15949
intro 15950
gen 15951
mp 131 1784 15952
intro 15953
dne 15954
intro 15955
intro 15956
gen 15957
gen 15958
gen 15959
gen 15960
mp 145 15795 15961
intro 15962
= 10046 17
spec 14339 8 1784
+ 446 18
= 15966 1
= 15966 13
= 1 7070
subst 15969 7193 112 1784 7200
refl 112
law 15971
subst 11442 112 7193 15970 15972
+ 1 14863
+ 7070 5
= 1 15975
= 15975 1
+ 7373 5
= 15978 1
+ 5 4772
spec 32 127 9895
+ 17 553
= 15982 25
spec 9803 1 9804
refl 10047
law 15985
subst 15983 128 4772 15984 15986
+ 7373 1
+ 17 1682
= 15988 15989
spec 9531 127 9532
spec 15990 1 15991
subst 15979 10047 15980 15987 15992
subst 15979 15980 15974 15981 15993
= 15975 13
spec 9803 5 9804
refl 10346
law 15997
subst 15995 7193 14863 15996 15998
subst 15977 15476 15974 15994 15999
subst 15976 10346 15974 16000 15998
+ 127 13
+ 446 9582
= 16003 1
+ 5 7070
= 16005 8
refl 15867
law 16007
subst 16006 7193 14863 15996 16008
all 15842
spec 34 127 1784
spec 16010 1 16011
spec 10037 5 16012
subst 16004 15867 15974 16009 16013
= 15966 1682
refl 10046
law 16016
subst 16015 8 13 9837 16017
subst 15967 16002 15974 16014 16018
subst 15967 15974 10346 16001 16019
subst 15968 7193 112 15973 16020
subst 15967 113 17 15536 16021
mp 15964 15965 16022
intro 16023
mp 14341 1784 16024
intro 16025
gen 16026
mp 116 1784 16027
intro 16028
dne 16029
mp 9103 1784 16030
intro 16031
gen 16032
mp 116 1784 16033
intro 16034
dne 16035
intro 16036
intro 16037
gen 16038
gen 16039
gen 16040
mp 126 15963 16041
intro 16042
= 2581 1
spec 106 0 1784
= 2583 1
subst 16046 5 1 1784 2866
mp 16044 16045 16047
intro 16048
intro 16049
gen 16050
gen 16051
mp 111 16043 16052
intro 16053
= 12233 193
spec 100 51 1784
= 1 6
subst 16057 193 313 12252 15268
subst 12237 313 193 16058 12235
mp 16055 16056 16059
intro 16060
gen 16061
mp 103 16054 16062
intro 16063
spec 95 1 1784
spec 3 1 1784
mp 3 16065 16066
intro 16067
gen 16068
mp 98 16064 16069
intro 16070
= 12238 1
spec 90 0 1784
mp 16072 16073 12242
intro 16074
gen 16075
mp 93 16071 16076
intro 16077
* 69 193
* 17 221
= 16079 16080
imp 84 16081
all 16082
* 59 0
* 1 0
* 5 16085
= 16084 16086
ind 84
* 69 0
= 16089 1
* 5 0
* 17 0
= 16092 70
= 1 16091
mul0 1
law 16095
refl 16085
law 16097
subst 16094 16085 0 16096 16098
refl 16091
law 16100
subst 16093 0 16085 16099 16101
= 1 16092
mul0 5
law 16104
subst 16103 16091 0 16105 16101
subst 3176 16091 16086 16102 16106
mul0 59
law 16108
subst 16090 0 16086 16107 16109
mp 16087 16088 16110
* 430 6
= 16112 1
+ 82 69
* 430 5
+ 16115 430
= 16116 1
+ 83 69
+ 12909 430
= 16119 1
+ 59 5
* 17 16121
+ 69 17
* 112 16123
= 16124 335
= 1 14837
mulS 5 1
law 16127
refl 221
law 16129
subst 16126 221 16121 16128 16130
refl 16122
law 16132
subst 16125 16121 221 16131 16133
= 1 16124
+ 69 1
* 112 16136
+ 12909 335
= 16137 16138
spec 10482 59 10483
spec 16139 5 16140
subst 16135 16122 16118 16141 16133
subst 16120 16122 16080 16134 16142
= 16116 11994
refl 16114
law 16145
subst 16144 82 83 1784 16146
subst 16117 16118 16080 16143 16147
mulS 69 1
law 16149
subst 16113 16114 16080 16148 16150
intro 16151
gen 16152
mp 16083 16111 16153
gen 16154
gen 16155
mp 87 16078 16156
intro 16157
+ 112 17
* 16159 5
= 16160 1
* 1 18
* 5 16159
= 16163 1
+ 1788 64
+ 10256 3265
= 16166 1
+ 70 64
+ 148 3265
+ 148 1
= 16169 16170
spec 66 1 1784
spec 65 5 16172
refl 16168
law 16174
subst 16171 64 59 16173 16175
= 16166 14917
spec 65 17 16172
refl 16165
law 16179
subst 16177 1788 70 16178 16180
subst 16167 16168 77 16176 16181
* 5 113
+ 10256 59
= 16183 16184
spec 73 17 9677
spec 16185 5 16186
subst 16164 16165 77 16182 16187
* 16159 1
* 1 16159
= 16189 16190
spec 66 18 1784
spec 16191 1 16192
subst 16161 16162 77 16188 16193
gen 16194
gen 16195
gen 16196
mp 81 16158 16197
intro 16198
* 17 15042
+ 69 220
= 16200 16201
imp 72 16202
all 16203
* 5 12238
+ 59 16091
= 16205 16206
ind 72
* 17 2581
= 16209 1
= 69 1
+ 59 0
+ 69 0
= 16213 16136
refl 16212
law 16215
subst 16214 0 16091 16106 16216
= 1 16213
add0 59
law 16219
subst 16218 16212 59 16220 16216
subst 16211 16212 16206 16217 16221
= 16209 70
refl 16205
law 16224
subst 16223 12238 1 12242 16225
subst 16210 59 16206 16222 16226
mp 16207 16208 16227
* 112 15061
= 16229 1
* 17 9
* 112 15059
= 16232 1
+ 68 17
* 112 18
+ 16235 112
= 16236 1
+ 71 17
+ 430 148
+ 16239 112
= 16240 1
+ 70 17
+ 69 16242
+ 148 112
+ 430 16244
+ 430 1
= 16245 16246
mulS 17 1
law 16248
subst 14757 220 16242 16249 14759
refl 16243
law 16251
subst 16247 16242 220 16250 16252
+ 16239 1
+ 430 16170
= 16254 16255
+ 4446 5
+ 16257 1
+ 4446 8
= 16258 16259
all 16260
spec 23 69 1784
spec 16261 70 16262
spec 16256 17 16263
subst 16241 16243 16201 16253 16264
= 16236 7376
refl 16234
law 16267
subst 16266 68 71 1784 16268
subst 16237 16238 16201 16265 16269
mulS 17 8
law 16271
subst 16233 16234 16201 16270 16272
= 16229 335
refl 16200
law 16275
subst 16274 15042 9 15064 16276
subst 16230 16231 16201 16273 16277
intro 16278
gen 16279
mp 16204 16228 16280
gen 16281
gen 16282
mp 75 16199 16283
intro 16284
= 221 13770
imp 65 16286
all 16287
= 16085 48
ind 65
= 16091 1
* 0 5
= 1 16292
spec 49 1 1784
refl 48
law 16295
subst 16293 48 0 16294 16296
subst 16291 0 48 16297 16096
mp 16289 16290 16298
= 14837 1
= 16123 1
+ 64 5
= 1 6533
spec 62 1 1784
spec 61 5 16304
refl 13770
law 16306
subst 16303 13770 16302 16305 16307
= 16123 42
refl 16121
law 16310
subst 16309 59 64 1784 16311
subst 16301 16302 13770 16308 16312
subst 16300 16121 13770 16313 16128
intro 16314
gen 16315
mp 16288 16299 16316
gen 16317
mp 67 16285 16318
intro 16319
* 6 193
+ 221 193
= 16321 16322
imp 61 16323
all 16324
+ 16085 0
= 13893 16326
ind 61
= 13897 1
+ 16091 0
= 1 16330
add0 16085
law 16332
refl 16326
law 16334
subst 16331 16326 16085 16333 16335
subst 3176 16085 16326 16336 16099
subst 16329 0 16326 16337 13901
mp 16327 16328 16338
* 168 6
= 16340 1
+ 278 168
= 16342 1
+ 60 6
+ 69 5
+ 16345 168
= 16346 1
+ 60 5
s 16348
+ 16345 17
s 16350
= 16351 1
+ 16121 1
s 16353
+ 16123 5
s 16355
= 16356 1
+ 16121 193
+ 16123 6
= 16359 15293
refl 16358
law 16361
subst 16360 16121 221 16131 16362
= 1 16359
addS 16121 1
law 16365
subst 16364 16358 16354 16366 16362
subst 16357 16358 16322 16363 16367
= 16351 193
+ 16345 1
+ 16136 5
= 16370 16371
+ 523 1
+ 16246 5
= 16373 16374
all 16375
spec 29 59 1784
spec 16376 1 16377
spec 16372 5 16378
refl 16349
law 16380
subst 16369 16348 16353 16379 16381
subst 16352 16354 16322 16368 16382
addS 60 5
law 16384
subst 16347 16349 16322 16383 16385
= 16342 15297
subst 16387 58 60 1784 14021
subst 16343 16344 16322 16386 16388
mulS 6 1
law 16390
subst 16341 14019 16322 16389 16391
intro 16392
gen 16393
mp 16325 16339 16394
gen 16395
mp 63 16320 16396
intro 16397
* 51 193
= 16399 193
imp 56 16400
all 16401
* 51 0
= 16403 0
ind 56
mul0 51
law 16406
mp 16404 16405 16407
* 51 6
= 16409 1
+ 55 51
+ 244 51
= 16412 1
+ 55 0
s 16414
+ 244 0
s 16416
= 16417 1
s 55
= 245 193
refl 16419
law 16421
subst 16420 55 1 1784 16422
= 16417 193
add0 55
law 16425
refl 16415
law 16427
subst 16424 16414 55 16426 16428
subst 16418 16419 193 16423 16429
addS 55 0
law 16431
subst 16413 16415 193 16430 16432
mulS 51 1
law 16434
subst 16410 16411 193 16433 16435
intro 16436
gen 16437
mp 16402 16408 16438
mp 57 16398 16439
intro 16440
= 2871 1
+ 16085 1
+ 16091 5
= 16444 1
= 16444 13
refl 16443
law 16447
subst 16446 16085 0 16096 16448
subst 16445 2 1 16066 16449
mulS 1 0
law 16451
subst 16442 16443 1 16450 16452
gen 16453
mp 54 16441 16454
intro 16455
* 0 193
= 16457 0
imp 49 16458
all 16459
* 0 0
= 16461 0
ind 49
mul0 0
law 16464
mp 16462 16463 16465
* 0 6
= 16467 1
+ 48 0
+ 16292 0
= 16470 1
add0 48
law 16472
subst 16471 48 0 1784 16473
mulS 0 1
law 16475
subst 16468 16469 0 16474 16476
intro 16477
gen 16478
mp 16460 16466 16479
mp 50 16456 16480
intro 16481
= 113 25
imp 16483 1785
= 128 8
imp 16485 14770
all 16486
spec 40 17 1784
spec 16487 5 16488
spec 16484 1 16489
= 135 1
= 15350 1
spec 14 5 12234
subst 16492 13 8 16493 1784
subst 16491 42 8 16494 15386
mp 36 16490 16495
intro 16496
gen 16497
gen 16498
gen 16499
mp 47 16482 16500
intro 16501
+ 17 193
= 16503 15042
imp 16504 37
imp 38 16505
all 16506
= 2581 12238
imp 16508 104
ind 38
subst 16046 12238 1 12242 1784
subst 1663 2581 1 16511 15309
intro 16512
mp 16509 16510 16513
= 15345 9
inj 25 8
law 16516
+ 112 6
= 16518 1
subst 16519 15042 9 15064 1784
= 1 16518
addS 17 1
law 16522
refl 16503
law 16524
subst 16521 16503 15345 16523 16525
subst 15348 16503 9 16520 16526
mp 16515 16517 16527
mp 36 1784 16528
intro 16529
intro 16530
gen 16531
mp 16507 16514 16532
gen 16533
gen 16534
mp 41 16502 16535
intro 16536
+ 112 18
= 16538 1
+ 16159 5
= 16540 1
+ 9582 1
+ 17 112
+ 16543 1
= 16544 10324
spec 9531 17 9532
spec 16545 1 16546
= 16540 13
spec 7377 5 7378
refl 19
law 16550
subst 16548 18 9582 16549 16551
subst 16541 16542 31 16547 16552
= 1 16540
+ 16159 1
= 16555 10323
spec 10348 5 10349
spec 16556 1 16557
subst 16554 19 20 16558 16551
subst 16539 19 31 16553 16559
gen 16560
gen 16561
gen 16562
mp 35 16537 16563
intro 16564
+ 17 13
+ 135 17
= 1 16567
spec 10348 1 10349
spec 9530 5 16569
refl 26
law 16571
subst 16568 26 16566 16570 16572
= 16538 113
refl 20
law 16575
subst 16574 8 13 9837 16576
subst 16539 16566 26 16573 16577
subst 16541 20 26 16578 16558
gen 16579
gen 16580
gen 16581
mp 30 16565 16582
intro 16583
+ 18 193
+ 17 15042
= 16585 16586
imp 21 16587
all 16588
+ 8 0
+ 5 12238
= 16590 16591
ind 21
+ 18 0
= 16594 1
= 18 25
= 1 2581
refl 12238
law 16598
subst 16597 12238 1 12242 16599
refl 8
law 16601
subst 16596 1 12238 16600 16602
add0 8
law 16604
subst 16595 8 16591 16603 16605
mp 16592 16593 16606
+ 16159 6
= 16608 1
s 19
s 16540
= 16611 1
s 20
s 16538
= 16614 1
+ 17 9
+ 112 15059
= 16617 113
refl 16616
law 16619
subst 16618 9 15042 15067 16620
= 1 16617
addS 17 8
law 16623
subst 16622 16616 16613 16624 16620
subst 16615 16616 16586 16621 16625
= 16611 193
refl 16610
law 16628
subst 16627 19 20 1784 16629
subst 16612 16613 16586 16626 16630
addS 18 1
law 16632
subst 16609 16610 16586 16631 16633
intro 16634
gen 16635
mp 16589 16607 16636
gen 16637
gen 16638
mp 24 16584 16639
intro 16640
= 15042 12180
imp 14 16642
all 16643
= 12238 2
ind 14
+ 0 5
= 1 16647
refl 2
law 16649
subst 16648 2 1 16066 16650
subst 16044 1 2 16651 12242
mp 16645 16646 16652
s 13
= 1 12183
spec 11 1 1784
spec 10 5 16656
subst 16655 12180 16654 16657 12254
= 15059 193
refl 9
law 16660
subst 16659 8 13 1784 16661
subst 15060 16654 12180 16658 16662
subst 15305 9 12180 16663 15064
intro 16664
gen 16665
mp 16644 16653 16666
gen 16667
mp 16 16641 16668
intro 16669
+ 6 193
s 15042
= 16671 16672
imp 10 16673
all 16674
+ 193 0
= 16676 12239
ind 10
+ 6 0
= 16679 1
subst 15246 1 12238 16600 15268
add0 193
law 16682
subst 16680 193 12239 16681 16683
mp 16677 16678 16684
+ 168 6
= 16686 1
s 7
s 12186
= 16689 1
s 9
s 15059
= 16692 193
refl 16691
law 16694
subst 16693 9 15042 15067 16695
= 16689 193
refl 16688
law 16698
subst 16697 7 9 1784 16699
subst 16690 16691 16672 16696 16700
addS 6 1
law 16702
subst 16687 16688 16672 16701 16703
intro 16704
gen 16705
mp 16675 16685 16706
gen 16707
mp 12 16670 16708
intro 16709
+ 0 193
= 16711 193
imp 3 16712
all 16713
+ 0 0
= 16715 0
ind 3
add0 0
law 16718
mp 16716 16717 16719
+ 0 6
= 16721 1
s 2
s 16647
= 16724 193
refl 16723
law 16726
subst 16725 2 1 1784 16727
addS 0 1
law 16729
subst 16722 16723 193 16728 16730
intro 16731
gen 16732
mp 16714 16720 16733
mp 4 16710 16734"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∀ n4 : Nat, ((n0 = (n4 + n4)) → False)) → False) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n0) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n0 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n0 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n7 : Nat, ((n0 = (n7 + n7)) → False)) → False) → False) → (n4 = n6)) → ((((∀ n7 : Nat, ((n0 = (n7 + n7)) → False)) → False) → (n4 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (n0 = (n4 + n4))) → False) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n0)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n0 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ ((((∃ n7 : Nat, (n0 = (n7 + n7))) → False) → (n4 = n6)) ∧ ((∃ n7 : Nat, (n0 = (n7 + n7))) → (n4 = 0))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → (n2 = n3)))))))) :=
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
