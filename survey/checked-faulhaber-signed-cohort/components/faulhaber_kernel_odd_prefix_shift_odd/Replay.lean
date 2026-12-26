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
imp 376 4
= 37 1
imp 377 378
imp 376 38
imp 380 4
imp 379 381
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
imp 7 584
= 47 25
imp 8 586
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
all 609
+ 47 1
= 611 37
imp 612 4
all 613
imp 614 4
+ 44 1
= 616 49
imp 617 4
all 618
imp 619 4
+ 54 25
= 37 621
imp 622 4
all 623
imp 624 4
imp 625 4
imp 620 626
imp 627 4
* 150 47
s 629
= 190 630
imp 631 4
all 632
imp 633 4
* 1 630
+ 635 16
= 37 636
imp 637 4
all 638
imp 639 4
imp 640 4
imp 634 641
imp 642 4
= 71 15
imp 644 4
all 645
imp 646 4
* 189 78
s 648
= 64 649
imp 650 4
all 651
imp 652 4
* 1 649
+ 654 37
= 15 655
imp 656 4
all 657
imp 658 4
imp 659 4
imp 653 660
imp 661 4
+ 153 1
= 663 0
imp 664 4
all 665
imp 666 4
imp 667 257
= 9 152
imp 669 4
all 670
imp 671 4
= 41 65
v n20
= 64 674
imp 675 4
all 676
imp 677 4
imp 678 107
all 679
all 680
s 268
* 682 47
s 683
= 112 684
imp 685 4
all 686
imp 687 4
* 1 684
+ 689 15
= 37 690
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
imp 62 701
imp 702 4
imp 703 4
all 704
imp 705 4
imp 706 4
all 707
imp 708 4
imp 709 562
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
imp 8 378
imp 7 38
imp 732 4
imp 731 733
imp 734 4
imp 735 4
imp 730 736
imp 737 4
imp 738 4
all 739
imp 740 4
= 112 42
imp 742 4
all 743
imp 744 4
imp 745 257
+ 42 1
= 747 15
imp 748 4
all 749
imp 750 4
+ 113 16
= 752 181
= 151 279
imp 754 4
all 755
imp 756 4
+ 284 78
= 37 758
imp 759 4
all 760
imp 761 4
imp 762 4
imp 757 763
imp 764 4
imp 765 4
imp 275 766
imp 767 4
imp 768 4
imp 62 769
imp 770 4
imp 771 4
all 772
imp 773 4
imp 774 4
all 775
imp 776 4
imp 777 348
imp 778 4
imp 779 4
imp 559 780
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
= 37 219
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
+ 37 47
s 815
+ 816 1
s 189
* 818 78
s 819
= 817 820
imp 821 4
all 822
imp 823 4
* 1 820
+ 825 815
= 15 826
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
imp 859 257
all 860
imp 615 861
all 862
all 863
all 864
= 16 2
imp 866 4
all 867
imp 868 4
imp 869 4
+ 16 1
= 871 78
imp 872 4
all 873
imp 874 4
= 815 16
imp 875 876
+ 78 1
= 878 16
imp 879 4
all 880
imp 881 4
imp 882 586
imp 883 4
imp 877 884
imp 885 4
= 151 16
imp 887 4
all 888
imp 889 4
imp 890 257
+ 0 16
= 892 10
= 64 152
imp 894 4
all 895
imp 896 4
imp 897 107
all 898
all 899
* 250 47
s 901
= 112 902
imp 903 4
all 904
imp 905 4
* 1 902
+ 907 15
= 37 908
imp 909 4
all 910
imp 911 4
imp 912 4
imp 906 913
imp 914 4
imp 915 4
imp 900 916
imp 917 4
imp 918 4
imp 62 919
imp 920 4
imp 921 4
all 922
imp 923 4
imp 924 4
all 925
imp 926 4
= 64 264
imp 928 4
all 929
imp 930 4
imp 931 107
all 932
all 933
s 40
* 935 47
s 936
= 151 937
imp 938 4
all 939
imp 940 4
* 1 937
+ 942 78
= 37 943
imp 944 4
all 945
imp 946 4
imp 947 4
imp 941 948
imp 949 4
imp 950 4
imp 934 951
imp 952 4
imp 953 4
imp 62 954
imp 955 4
imp 956 4
all 957
imp 958 4
imp 959 4
all 960
imp 961 4
imp 962 348
imp 963 4
imp 964 4
imp 927 965
imp 966 4
imp 967 4
imp 893 968
imp 969 4
imp 970 4
all 971
imp 972 4
imp 973 4
all 974
imp 975 4
imp 976 4
all 977
imp 978 4
imp 979 4
all 980
imp 981 4
imp 875 982
imp 983 4
imp 891 984
imp 985 4
+ 181 15
s 987
* 988 47
s 989
= 151 990
imp 991 4
all 992
imp 993 4
* 1 990
+ 995 78
= 37 996
imp 997 4
all 998
imp 999 4
imp 1000 4
imp 994 1001
imp 1002 4
+ 40 0
= 71 1004
imp 1005 4
all 1006
imp 1007 4
s 65
+ 1009 1
= 1010 0
imp 1011 4
all 1012
imp 1013 4
imp 1014 257
= 9 65
imp 1016 4
all 1017
imp 1018 4
= 41 268
v n23
= 64 1021
imp 1022 4
all 1023
imp 1024 4
imp 1025 107
all 1026
all 1027
v n21
s 1029
* 1030 47
s 1031
= 112 1032
imp 1033 4
all 1034
imp 1035 4
* 1 1032
+ 1037 15
= 37 1038
imp 1039 4
all 1040
imp 1041 4
imp 1042 4
imp 1036 1043
imp 1044 4
imp 1045 4
imp 1028 1046
imp 1047 4
imp 1048 4
imp 62 1049
imp 1050 4
imp 1051 4
all 1052
imp 1053 4
imp 1054 4
all 1055
imp 1056 4
imp 1057 562
imp 1058 4
imp 1059 4
imp 1020 1060
imp 1061 4
imp 1062 4
all 1063
imp 1064 4
imp 1065 4
all 1066
imp 1067 4
imp 1068 4
all 1069
imp 1070 4
imp 1071 4
all 1072
imp 1073 4
imp 1019 1074
imp 1075 4
imp 1015 1076
imp 1077 4
imp 1078 736
imp 1079 4
imp 1080 4
all 1081
imp 1082 4
= 112 113
imp 1084 4
all 1085
imp 1086 4
imp 1087 257
+ 113 1
= 1089 15
imp 1090 4
all 1091
imp 1092 4
+ 276 16
= 1094 181
= 64 1029
imp 1096 4
all 1097
imp 1098 4
imp 1099 107
all 1100
all 1101
v n19
s 1103
* 1104 47
s 1105
= 151 1106
imp 1107 4
all 1108
imp 1109 4
* 1 1106
+ 1111 78
= 37 1112
imp 1113 4
all 1114
imp 1115 4
imp 1116 4
imp 1110 1117
imp 1118 4
imp 1119 4
imp 1102 1120
imp 1121 4
imp 1122 4
imp 62 1123
imp 1124 4
imp 1125 4
all 1126
imp 1127 4
imp 1128 4
all 1129
imp 1130 4
imp 1131 348
imp 1132 4
imp 1133 4
imp 559 1134
imp 1135 4
imp 1136 4
imp 1095 1137
imp 1138 4
imp 1139 4
all 1140
imp 1141 4
imp 1142 4
all 1143
imp 1144 4
imp 1145 4
all 1146
imp 1147 4
imp 1148 4
all 1149
imp 1150 4
imp 1093 1151
imp 1152 4
imp 1088 1153
imp 1154 4
imp 1155 803
imp 1156 4
imp 1157 4
imp 1083 1158
imp 1159 4
imp 1160 4
all 1161
imp 1162 4
imp 1163 4
all 1164
imp 1165 4
imp 1166 834
imp 1167 4
imp 1168 4
imp 662 1169
imp 1170 4
imp 1171 4
all 1172
imp 1173 4
imp 1174 4
all 1175
imp 1176 4
imp 1008 1177
all 1178
imp 1179 4
imp 1003 1180
imp 1181 4
imp 1182 4
imp 628 1183
imp 1184 4
imp 1185 4
all 1186
imp 1187 4
imp 1188 4
all 1189
imp 1190 4
* 111 47
s 1192
= 190 1193
imp 1194 4
all 1195
imp 1196 4
* 1 1193
+ 1198 16
= 37 1199
imp 1200 4
all 1201
imp 1202 4
imp 1203 4
imp 1197 1204
imp 1205 4
= 71 0
imp 1207 4
all 1208
imp 1209 4
+ 532 1
= 1211 78
imp 1212 4
all 1213
imp 1214 4
imp 1215 257
= 878 264
imp 1217 4
all 1218
imp 1219 4
+ 10 16
= 1221 142
= 64 1103
imp 1223 4
all 1224
imp 1225 4
imp 1226 107
all 1227
all 1228
s 305
* 1230 47
s 1231
= 112 1232
imp 1233 4
all 1234
imp 1235 4
* 1 1232
+ 1237 15
= 37 1238
imp 1239 4
all 1240
imp 1241 4
imp 1242 4
imp 1236 1243
imp 1244 4
imp 1245 4
imp 1229 1246
imp 1247 4
imp 1248 4
imp 62 1249
imp 1250 4
imp 1251 4
all 1252
imp 1253 4
imp 1254 4
all 1255
imp 1256 4
= 151 902
imp 1258 4
all 1259
imp 1260 4
+ 907 78
= 37 1262
imp 1263 4
all 1264
imp 1265 4
imp 1266 4
imp 1261 1267
imp 1268 4
imp 1269 4
imp 900 1270
imp 1271 4
imp 1272 4
imp 62 1273
imp 1274 4
imp 1275 4
all 1276
imp 1277 4
imp 1278 4
all 1279
imp 1280 4
imp 1281 348
imp 1282 4
imp 1283 4
imp 1257 1284
imp 1285 4
imp 1286 4
imp 1222 1287
imp 1288 4
imp 1289 4
all 1290
imp 1291 4
imp 1292 4
all 1293
imp 1294 4
imp 1295 4
all 1296
imp 1297 4
imp 1298 4
all 1299
imp 1300 4
imp 1220 1301
imp 1302 4
imp 1216 1303
imp 1304 4
= 78 2
imp 1306 4
all 1307
imp 1308 4
imp 1309 584
imp 1309 4
imp 1311 586
imp 1312 4
imp 1310 1313
imp 1314 4
imp 1315 4
imp 1305 1316
imp 1317 4
imp 1318 4
all 1319
imp 1320 4
imp 1321 834
imp 1322 4
imp 1323 4
imp 662 1324
imp 1325 4
imp 1326 4
all 1327
imp 1328 4
imp 1329 4
all 1330
imp 1331 4
imp 1210 1332
all 1333
imp 1334 4
imp 1206 1335
imp 1336 4
imp 1337 4
imp 628 1338
imp 1339 4
imp 1340 4
all 1341
imp 1342 4
imp 1343 4
all 1344
imp 1345 4
* 16 1
= 47 1347
imp 1346 1348
imp 1191 1349
all 1350
all 1351
all 1352
imp 986 1353
imp 886 1354
imp 870 1355
all 1356
all 1357
all 1358
all 1359
imp 865 1360
imp 610 1361"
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
imp 458 76
= 17 1
imp 459 460
= 17 0
imp 458 462
imp 463 76
imp 461 464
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
imp 1236 76
imp 1237 460
imp 1236 462
imp 1239 76
imp 1238 1240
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
imp 1761 76
imp 1762 460
imp 1761 462
imp 1764 76
imp 1763 1765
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
imp 459 866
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
imp 459 1934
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
subst 460 0 63 2396 2798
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
imp 3000 76
imp 3001 460
imp 3000 462
imp 3003 76
imp 3002 3004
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
imp 3466 76
imp 3467 460
imp 3466 462
imp 3469 76
imp 3468 3470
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
imp 5387 76
imp 5388 460
imp 5387 462
imp 5390 76
imp 5389 5391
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
imp 5524 76
= 494 454
imp 5526 76
all 5527
imp 5528 76
imp 5529 76
= 3485 246
imp 5531 76
all 5532
imp 5533 76
+ 473 260
= 5535 494
imp 5534 5536
= 1034 494
imp 5538 76
all 5539
imp 5540 76
= 260 0
imp 5541 5542
imp 5543 76
imp 5537 5544
imp 5545 76
= 248 494
imp 5547 76
all 5548
imp 5549 76
imp 5550 5516
= 3490 262
* 52 246
= 5553 17
imp 5554 76
imp 423 5555
imp 5556 76
imp 5557 76
imp 3539 5558
imp 5559 76
imp 5560 76
imp 351 5561
imp 5562 76
imp 5563 76
imp 5552 5564
imp 5565 76
imp 5566 76
all 5567
imp 5568 76
imp 5569 76
all 5570
imp 5571 76
imp 5572 76
all 5573
imp 5574 76
imp 5575 76
all 5576
imp 5577 76
imp 5534 5578
imp 5579 76
imp 5551 5580
imp 5581 76
= 1966 2933
imp 5583 76
all 5584
imp 5585 76
imp 5586 161
+ 2933 1
= 5588 262
imp 5589 76
all 5590
imp 5591 76
+ 2944 99
= 5593 323
+ 967 1406
= 147 5595
imp 5596 76
all 5597
imp 5598 76
imp 5599 317
all 5600
all 5601
s 3403
* 5603 5
s 5604
= 360 5605
imp 5606 76
all 5607
imp 5608 76
* 1 5605
+ 5610 114
= 17 5611
imp 5612 76
all 5613
imp 5614 76
imp 5615 76
imp 5609 5616
imp 5617 76
imp 5618 76
imp 5602 5619
imp 5620 76
imp 5621 76
imp 277 5622
imp 5623 76
imp 5624 76
all 5625
imp 5626 76
imp 5627 76
all 5628
imp 5629 76
imp 5630 429
imp 5631 76
imp 5632 76
imp 2013 5633
imp 5634 76
imp 5635 76
imp 5594 5636
imp 5637 76
imp 5638 76
all 5639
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
imp 5592 5650
imp 5651 76
imp 5587 5652
imp 5653 76
= 2933 454
imp 5655 76
all 5656
imp 5657 76
imp 5658 76
imp 5659 460
imp 5658 462
imp 5661 76
imp 5660 5662
imp 5663 76
imp 5664 76
imp 5654 5665
imp 5666 76
imp 5667 76
all 5668
imp 5669 76
+ 4937 1
= 5671 484
imp 5672 76
all 5673
imp 5674 76
imp 5675 161
= 2045 3023
imp 5677 76
all 5678
imp 5679 76
= 2050 3033
= 322 5334
imp 5682 76
all 5683
imp 5684 76
+ 5339 226
= 17 5686
imp 5687 76
all 5688
imp 5689 76
imp 5690 76
imp 5685 5691
imp 5692 76
imp 5693 76
imp 5331 5694
imp 5695 76
imp 5696 76
imp 277 5697
imp 5698 76
imp 5699 76
all 5700
imp 5701 76
imp 5702 76
all 5703
imp 5704 76
imp 5705 2089
imp 5706 76
imp 5707 76
imp 5681 5708
imp 5709 76
imp 5710 76
all 5711
imp 5712 76
imp 5713 76
all 5714
imp 5715 76
imp 5716 76
all 5717
imp 5718 76
imp 5719 76
all 5720
imp 5721 76
imp 5680 5722
imp 5723 76
imp 5676 5724
imp 5725 76
= 226 52
imp 5727 76
imp 5726 5728
imp 5729 76
imp 5730 76
imp 5670 5731
imp 5732 76
imp 5733 76
all 5734
imp 5735 76
imp 5736 76
all 5737
imp 5738 76
= 99 4811
imp 4654 5740
imp 5739 5741
imp 5582 5742
imp 5546 5743
imp 5530 5744
= 246 454
imp 5746 76
all 5747
imp 5748 76
imp 5749 76
= 1034 484
imp 5751 76
all 5752
imp 5753 76
= 1788 246
imp 5754 5755
= 2045 246
imp 5757 76
all 5758
imp 5759 76
= 473 0
imp 5760 5761
imp 5762 76
imp 5756 5763
imp 5764 76
= 3365 246
imp 5766 76
all 5767
imp 5768 76
imp 5769 5542
= 1039 530
* 52 484
= 5772 17
imp 5773 76
imp 423 5774
imp 5775 76
imp 5776 76
imp 1064 5777
imp 5778 76
imp 5779 76
imp 3402 5780
imp 5781 76
imp 5782 76
imp 5771 5783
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
imp 5794 76
all 5795
imp 5796 76
imp 5754 5797
imp 5798 76
imp 5770 5799
imp 5800 76
= 2472 3376
imp 5802 76
all 5803
imp 5804 76
imp 5805 161
+ 3376 1
= 5807 530
imp 5808 76
all 5809
imp 5810 76
+ 3025 99
= 5812 1406
+ 1977 278
= 147 5814
imp 5815 76
all 5816
imp 5817 76
imp 5818 317
all 5819
all 5820
s 5324
* 5822 5
s 5823
= 360 5824
imp 5825 76
all 5826
imp 5827 76
* 1 5824
+ 5829 114
= 17 5830
imp 5831 76
all 5832
imp 5833 76
imp 5834 76
imp 5828 5835
imp 5836 76
imp 5837 76
imp 5821 5838
imp 5839 76
imp 5840 76
imp 277 5841
imp 5842 76
imp 5843 76
all 5844
imp 5845 76
imp 5846 76
all 5847
imp 5848 76
imp 5849 429
imp 5850 76
imp 5851 76
imp 2518 5852
imp 5853 76
imp 5854 76
imp 5813 5855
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
imp 5866 76
all 5867
imp 5868 76
imp 5811 5869
imp 5870 76
imp 5806 5871
imp 5872 76
= 3376 454
imp 5874 76
all 5875
imp 5876 76
imp 5877 76
imp 5878 460
imp 5877 462
imp 5880 76
imp 5879 5881
imp 5882 76
imp 5883 76
imp 5873 5884
imp 5885 76
imp 5886 76
all 5887
imp 5888 76
+ 5079 1
= 5890 352
imp 5891 76
all 5892
imp 5893 76
imp 5894 161
= 2550 2933
imp 5896 76
all 5897
imp 5898 76
= 2555 2944
= 322 5605
imp 5901 76
all 5902
imp 5903 76
+ 5610 226
= 17 5905
imp 5906 76
all 5907
imp 5908 76
imp 5909 76
imp 5904 5910
imp 5911 76
imp 5912 76
imp 5602 5913
imp 5914 76
imp 5915 76
imp 277 5916
imp 5917 76
imp 5918 76
all 5919
imp 5920 76
imp 5921 76
all 5922
imp 5923 76
imp 5924 2583
imp 5925 76
imp 5926 76
imp 5900 5927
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
imp 5938 76
all 5939
imp 5940 76
imp 5899 5941
imp 5942 76
imp 5895 5943
imp 5944 76
imp 5945 1876
imp 5946 76
imp 5947 76
imp 5889 5948
imp 5949 76
imp 5950 76
all 5951
imp 5952 76
imp 5953 76
all 5954
imp 5955 76
= 248 473
imp 5957 76
all 5958
imp 5959 76
imp 5960 161
= 479 246
imp 5962 76
all 5963
imp 5964 76
= 485 262
imp 351 561
imp 5967 76
imp 5968 76
imp 5966 5969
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
imp 5980 76
all 5981
imp 5982 76
imp 5965 5983
imp 5984 76
imp 5961 5985
imp 5986 76
imp 5524 91
imp 5525 866
imp 5989 76
imp 5988 5990
imp 5991 76
imp 5992 76
imp 5987 5993
imp 5994 76
imp 5995 76
all 5996
imp 5997 76
imp 5998 5298
imp 5956 5999
imp 5801 6000
imp 5765 6001
imp 5750 6002
all 6003
= 484 454
imp 6005 76
all 6006
imp 6007 76
imp 6008 76
= 2045 352
imp 6010 76
all 6011
imp 6012 76
= 1670 484
imp 6013 6014
= 2550 484
imp 6016 76
all 6017
imp 6018 76
= 494 0
imp 6019 6020
imp 6021 76
imp 6015 6022
imp 6023 76
= 955 484
imp 6025 76
all 6026
imp 6027 76
imp 6028 462
= 2050 965
imp 2086 1633
imp 6031 76
imp 6032 76
imp 1002 6033
imp 6034 76
imp 6035 76
imp 6030 6036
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
imp 6047 76
all 6048
imp 6049 76
imp 6013 6050
imp 6051 76
imp 6029 6052
imp 6053 76
= 2644 3033
imp 6055 76
all 6056
imp 6057 76
imp 6058 161
+ 3033 1
= 6060 965
imp 6061 76
all 6062
imp 6063 76
+ 2936 99
= 6065 278
+ 2483 1985
= 147 6067
imp 6068 76
all 6069
imp 6070 76
imp 6071 317
all 6072
all 6073
s 5595
* 6075 5
s 6076
= 360 6077
imp 6078 76
all 6079
imp 6080 76
* 1 6077
+ 6082 114
= 17 6083
imp 6084 76
all 6085
imp 6086 76
imp 6087 76
imp 6081 6088
imp 6089 76
imp 6090 76
imp 6074 6091
imp 6092 76
imp 6093 76
imp 277 6094
imp 6095 76
imp 6096 76
all 6097
imp 6098 76
imp 6099 76
all 6100
imp 6101 76
imp 6102 429
imp 6103 76
imp 6104 76
imp 2690 6105
imp 6106 76
imp 6107 76
imp 6066 6108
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
imp 6119 76
all 6120
imp 6121 76
imp 6064 6122
imp 6123 76
imp 6059 6124
imp 6125 76
= 3033 454
imp 6127 76
all 6128
imp 6129 76
imp 6130 76
imp 6131 460
imp 6130 462
imp 6133 76
imp 6132 6134
imp 6135 76
imp 6136 76
imp 6126 6137
imp 6138 76
imp 6139 76
all 6140
imp 6141 76
s 3376
+ 6143 1
= 6144 262
imp 6145 76
all 6146
imp 6147 76
imp 6148 161
= 2832 3376
imp 6150 76
all 6151
imp 6152 76
= 2837 3025
= 322 5824
imp 6155 76
all 6156
imp 6157 76
+ 5829 226
= 17 6159
imp 6160 76
all 6161
imp 6162 76
imp 6163 76
imp 6158 6164
imp 6165 76
imp 6166 76
imp 5821 6167
imp 6168 76
imp 6169 76
imp 277 6170
imp 6171 76
imp 6172 76
all 6173
imp 6174 76
imp 6175 76
all 6176
imp 6177 76
imp 6178 2865
imp 6179 76
imp 6180 76
imp 6154 6181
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
imp 6192 76
all 6193
imp 6194 76
imp 6153 6195
imp 6196 76
imp 6149 6197
imp 6198 76
imp 6199 1876
imp 6200 76
imp 6201 76
imp 6142 6202
imp 6203 76
imp 6204 76
all 6205
imp 6206 76
imp 6207 76
all 6208
imp 6209 76
= 3365 494
imp 6211 76
all 6212
imp 6213 76
imp 6214 161
= 3485 484
imp 6216 76
all 6217
imp 6218 76
= 3490 530
imp 3402 3542
imp 6221 76
imp 6222 76
imp 6220 6223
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
imp 6234 76
all 6235
imp 6236 76
imp 6219 6237
imp 6238 76
imp 6215 6239
imp 6240 76
imp 5529 91
imp 5530 866
imp 6243 76
imp 6242 6244
imp 6245 76
imp 6246 76
imp 6241 6247
imp 6248 76
imp 6249 76
all 6250
imp 6251 76
imp 6252 1930
imp 6210 6253
imp 6054 6254
imp 6024 6255
imp 6009 6256
all 6257
all 6258
= 352 454
imp 6260 76
all 6261
imp 6262 76
imp 6263 76
= 2550 262
imp 6265 76
all 6266
imp 6267 76
imp 6268 5479
= 2832 352
imp 6270 76
all 6271
imp 6272 76
imp 6273 1591
imp 6274 76
imp 6269 6275
imp 6276 76
= 1966 352
imp 6278 76
all 6279
imp 6280 76
imp 6281 462
= 2555 323
imp 2580 1633
imp 6284 76
imp 6285 76
imp 2013 6286
imp 6287 76
imp 6288 76
imp 6283 6289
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
imp 6300 76
all 6301
imp 6302 76
imp 6268 6303
imp 6304 76
imp 6282 6305
imp 6306 76
= 3196 2944
imp 6308 76
all 6309
imp 6310 76
imp 6311 161
+ 2944 1
= 6313 323
imp 6314 76
all 6315
imp 6316 76
+ 3403 99
= 6318 1985
+ 2655 967
= 147 6320
imp 6321 76
all 6322
imp 6323 76
imp 6324 317
all 6325
all 6326
s 5814
* 6328 5
s 6329
= 360 6330
imp 6331 76
all 6332
imp 6333 76
* 1 6330
+ 6335 114
= 17 6336
imp 6337 76
all 6338
imp 6339 76
imp 6340 76
imp 6334 6341
imp 6342 76
imp 6343 76
imp 6327 6344
imp 6345 76
imp 6346 76
imp 277 6347
imp 6348 76
imp 6349 76
all 6350
imp 6351 76
imp 6352 76
all 6353
imp 6354 76
imp 6355 429
imp 6356 76
imp 6357 76
imp 3242 6358
imp 6359 76
imp 6360 76
imp 6319 6361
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
imp 6372 76
all 6373
imp 6374 76
imp 6317 6375
imp 6376 76
imp 6312 6377
imp 6378 76
= 2944 454
imp 6380 76
all 6381
imp 6382 76
imp 6383 76
imp 6384 460
imp 6383 462
imp 6386 76
imp 6385 6387
imp 6388 76
imp 6389 76
imp 6379 6390
imp 6391 76
imp 6392 76
all 6393
imp 6394 76
+ 3034 1
= 6396 530
imp 6397 76
all 6398
imp 6399 76
imp 6400 161
= 3274 3033
imp 6402 76
all 6403
imp 6404 76
= 3279 2936
= 322 6077
imp 6407 76
all 6408
imp 6409 76
+ 6082 226
= 17 6411
imp 6412 76
all 6413
imp 6414 76
imp 6415 76
imp 6410 6416
imp 6417 76
imp 6418 76
imp 6074 6419
imp 6420 76
imp 6421 76
imp 277 6422
imp 6423 76
imp 6424 76
all 6425
imp 6426 76
imp 6427 76
all 6428
imp 6429 76
imp 6430 3307
imp 6431 76
imp 6432 76
imp 6406 6433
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
imp 6444 76
all 6445
imp 6446 76
imp 6405 6447
imp 6448 76
imp 6401 6449
imp 6450 76
imp 6451 1876
imp 6452 76
imp 6453 76
imp 6395 6454
imp 6455 76
imp 6456 76
all 6457
imp 6458 76
imp 6459 76
all 6460
imp 6461 76
imp 5749 91
imp 5750 866
imp 6464 76
imp 6463 6465
imp 6466 76
imp 6467 76
imp 1088 6468
imp 6469 76
imp 6470 76
all 6471
imp 6472 76
imp 6473 1930
imp 6462 6474
imp 6307 6475
imp 6277 6476
imp 6264 6477
all 6478
all 6479
all 6480
= 262 454
imp 6482 76
all 6483
imp 6484 76
imp 6485 76
= 2832 530
imp 6487 76
all 6488
imp 6489 76
imp 6490 5552
= 3274 262
imp 6492 76
all 6493
imp 6494 76
imp 6495 1591
imp 6496 76
imp 6491 6497
imp 6498 76
= 2472 262
imp 6500 76
all 6501
imp 6502 76
imp 6503 462
= 2837 1406
imp 2862 1633
imp 6506 76
imp 6507 76
imp 2518 6508
imp 6509 76
imp 6510 76
imp 6505 6511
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
imp 6522 76
all 6523
imp 6524 76
imp 6490 6525
imp 6526 76
imp 6504 6527
imp 6528 76
+ 323 388
= 3601 6530
imp 6531 76
all 6532
imp 6533 76
imp 6534 161
+ 6530 1
= 6536 1406
imp 6537 76
all 6538
imp 6539 76
+ 1985 494
+ 6541 99
= 6542 967
+ 3207 530
= 147 6544
imp 6545 76
all 6546
imp 6547 76
imp 6548 317
all 6549
all 6550
+ 2483 352
s 6552
* 6553 5
s 6554
= 360 6555
imp 6556 76
all 6557
imp 6558 76
* 1 6555
+ 6560 114
= 17 6561
imp 6562 76
all 6563
imp 6564 76
imp 6565 76
imp 6559 6566
imp 6567 76
imp 6568 76
imp 6551 6569
imp 6570 76
imp 6571 76
imp 277 6572
imp 6573 76
imp 6574 76
all 6575
imp 6576 76
imp 6577 76
all 6578
imp 6579 76
imp 6580 429
imp 6581 76
imp 6582 76
imp 3647 6583
imp 6584 76
imp 6585 76
imp 6543 6586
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
imp 6597 76
all 6598
imp 6599 76
imp 6540 6600
imp 6601 76
imp 6535 6602
imp 6603 76
= 6530 454
imp 6605 76
all 6606
imp 6607 76
imp 6608 76
imp 6609 460
imp 6608 462
imp 6611 76
imp 6610 6612
imp 6613 76
imp 6614 76
imp 6604 6615
imp 6616 76
imp 6617 76
all 6618
imp 6619 76
+ 965 763
s 6621
+ 6622 1
= 6623 965
imp 6624 76
all 6625
imp 6626 76
imp 6627 161
= 3679 6621
imp 6629 76
all 6630
imp 6631 76
+ 278 473
= 3684 6633
+ 2655 262
= 147 6635
imp 6636 76
all 6637
imp 6638 76
imp 6639 317
all 6640
all 6641
+ 1977 484
s 6643
* 6644 5
s 6645
= 322 6646
imp 6647 76
all 6648
imp 6649 76
* 1 6646
+ 6651 226
= 17 6652
imp 6653 76
all 6654
imp 6655 76
imp 6656 76
imp 6650 6657
imp 6658 76
imp 6659 76
imp 6642 6660
imp 6661 76
imp 6662 76
imp 277 6663
imp 6664 76
imp 6665 76
all 6666
imp 6667 76
imp 6668 76
all 6669
imp 6670 76
imp 6671 3712
imp 6672 76
imp 6673 76
imp 6634 6674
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
imp 6685 76
all 6686
imp 6687 76
imp 6632 6688
imp 6689 76
imp 6628 6690
imp 6691 76
imp 6692 1876
imp 6693 76
imp 6694 76
imp 6620 6695
imp 6696 76
imp 6697 76
all 6698
imp 6699 76
imp 6700 76
all 6701
imp 6702 76
imp 6703 1931
imp 6529 6704
imp 6499 6705
imp 6486 6706
all 6707
all 6708
all 6709
all 6710
= 1588 530
imp 2653 6712
= 3679 249
imp 6714 76
all 6715
imp 6716 76
imp 6717 1591
imp 6718 76
imp 6713 6719
imp 6720 76
imp 2648 462
imp 2690 1636
imp 6723 76
imp 6724 76
imp 2654 6725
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
imp 6736 76
all 6737
imp 6738 76
imp 2653 6739
imp 6740 76
imp 6722 6741
imp 6742 76
= 3895 1659
imp 6744 76
all 6745
imp 6746 76
imp 6747 161
= 1665 278
imp 6749 76
all 6750
imp 6751 76
= 1671 1977
imp 3941 1736
imp 6754 76
imp 6755 76
imp 6753 6756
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
imp 6767 76
all 6768
imp 6769 76
imp 6752 6770
imp 6771 76
imp 6748 6772
imp 6773 76
imp 6774 1768
imp 6775 76
imp 6776 76
all 6777
imp 6778 76
imp 6779 1879
imp 6780 76
imp 6781 76
all 6782
imp 6783 76
imp 6784 76
all 6785
imp 6786 76
imp 6787 1931
imp 6743 6788
imp 6721 6789
imp 459 6790
all 6791
all 6792
all 6793
all 6794
all 6795
mp 1942 2381 2381
spec 1941 473 6797
spec 6796 260 6798
spec 6711 249 6799
spec 6481 388 6800
spec 6259 763 6801
spec 6004 17 6802
spec 5745 1 6803
mp 5525 6804 2381
mp 5520 6805 2381
mp 5509 6806 2381
mp 5468 6807 2381
mp 4339 6808 2381
refl 17
law 6810
subst 5311 17 4804 6809 6811
subst 5310 4804 17 6812 4895
subst 4901 4803 99 5308 6813
subst 4802 4805 4797 4900 6814
subst 4799 4800 4797 6815 2381
intro 6816
mp 4340 2381 2381
intro 6818
intro 6819
mp 4342 2381 6820
intro 6821
dne 6822
mp 4340 6817 6823
intro 6824
mp 4339 2381 2381
intro 6826
intro 6827
mp 4342 2381 6828
intro 6829
dne 6830
mp 4339 6825 6831
intro 6832
mp 4343 2381 2381
intro 6834
intro 6835
mp 4345 2381 6836
intro 6837
dne 6838
mp 4343 6833 6839
intro 6840
mp 4292 2381 2381
intro 6842
intro 6843
mp 4345 2381 6844
intro 6845
dne 6846
mp 4292 6841 6847
intro 6848
mp 4346 6849 2381
mp 4798 2381 6850
intro 6851
gen 6852
mp 4348 2381 6853
intro 6854
dne 6855
mp 4796 2381 6856
intro 6857
gen 6858
mp 4351 4794 6859
intro 6860
dne 6861
intro 6862
mp 3094 2381 2381
intro 6864
intro 6865
mp 3096 2381 6866
intro 6867
dne 6868
mp 3094 6863 6869
intro 6870
mp 3093 2381 2381
intro 6872
intro 6873
mp 3096 2381 6874
intro 6875
dne 6876
mp 3093 6871 6877
intro 6878
mp 3097 2381 2381
intro 6880
intro 6881
mp 3099 2381 6882
intro 6883
dne 6884
mp 3097 6879 6885
intro 6886
mp 2922 2381 2381
intro 6888
intro 6889
mp 3099 2381 6890
intro 6891
dne 6892
mp 2922 6887 6893
intro 6894
mp 3100 6895 2381
mp 4212 2381 6896
intro 6897
gen 6898
mp 3102 2381 6899
intro 6900
dne 6901
mp 4210 2381 6902
intro 6903
gen 6904
mp 3105 4208 6905
intro 6906
dne 6907
intro 6908
intro 6909
gen 6910
gen 6911
intro 6912
gen 6913
mp 2261 2804 6914
intro 6915
intro 6916
intro 6917
gen 6918
gen 6919
gen 6920
gen 6921
intro 6922
intro 6923
intro 6924
intro 2381
mp 1943 6925 6926
intro 6927
= 248 114
imp 6929 76
all 6930
imp 6931 76
imp 6932 161
= 115 246
imp 6934 76
all 6935
imp 6936 76
= 764 262
imp 351 838
imp 6939 76
imp 6940 76
imp 6938 6941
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
imp 6952 76
all 6953
imp 6954 76
imp 6937 6955
imp 6956 76
imp 6933 6957
imp 6958 76
imp 6959 871
imp 6960 76
imp 6961 76
all 6962
imp 6963 76
imp 6964 614
imp 6965 76
imp 6966 76
imp 245 6967
imp 6968 76
imp 6969 76
all 6970
imp 6971 76
imp 6972 76
all 6973
imp 6974 76
imp 2415 6975
all 6976
imp 6977 76
imp 2411 6978
imp 6979 76
imp 6980 76
imp 207 6981
imp 6982 76
imp 6983 76
all 6984
imp 6985 76
imp 6986 76
all 6987
imp 6988 76
imp 1601 161
imp 1627 432
imp 6991 76
imp 6992 76
imp 1603 6993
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
imp 7004 76
all 7005
imp 7006 76
imp 1587 7007
imp 7008 76
imp 6990 7009
imp 7010 76
imp 7011 1924
imp 7012 76
imp 7013 76
all 7014
imp 7015 76
imp 7016 3095
imp 7017 76
imp 7018 76
imp 6989 7019
imp 7020 76
imp 7021 76
all 7022
imp 7023 76
imp 7024 76
all 7025
imp 7026 76
= 360 2431
imp 7028 76
all 7029
imp 7030 76
+ 2436 114
= 17 7032
imp 7033 76
all 7034
imp 7035 76
imp 7036 76
imp 7031 7037
imp 7038 76
imp 2448 4418
all 7040
imp 7041 76
imp 7039 7042
imp 7043 76
imp 7044 76
imp 207 7045
imp 7046 76
imp 7047 76
all 7048
imp 7049 76
imp 7050 76
all 7051
imp 7052 76
= 753 763
imp 7054 76
all 7055
imp 7056 76
imp 7057 161
= 1132 388
imp 7059 76
all 7060
imp 7061 76
= 1137 494
imp 800 1211
imp 7064 76
imp 7065 76
imp 7063 7066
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
imp 7077 76
all 7078
imp 7079 76
imp 7062 7080
imp 7081 76
imp 7058 7082
imp 7083 76
imp 1236 91
imp 1237 866
imp 7086 76
imp 7085 7087
imp 7088 76
imp 7089 76
imp 7084 7090
imp 7091 76
imp 7092 76
all 7093
imp 7094 76
imp 7095 4341
imp 7096 76
imp 7097 76
imp 7053 7098
imp 7099 76
imp 7100 76
all 7101
imp 7102 76
imp 7103 76
all 7104
imp 7105 76
* 396 99
s 7107
= 147 7108
imp 7109 76
all 7110
imp 7111 76
* 1 7108
+ 7113 17
= 114 7114
imp 7115 76
all 7116
imp 7117 76
imp 7118 76
imp 7112 7119
imp 7120 76
s 396
* 7122 99
s 7123
= 597 7124
imp 7125 76
all 7126
imp 7127 76
* 1 7124
+ 7129 18
= 114 7130
imp 7131 76
all 7132
imp 7133 76
imp 7134 76
imp 7128 7135
imp 7136 76
imp 7137 76
imp 7095 7138
imp 7139 76
imp 7140 76
imp 7121 7141
imp 7142 76
imp 7143 76
all 7144
imp 7145 76
imp 7146 76
all 7147
= 360 210
imp 7149 76
all 7150
imp 7151 76
spec 1381 99 2381
spec 79 208 2381
mp 7152 7153 7154
imp 4231 4499
all 7156
imp 7157 76
imp 4227 7158
imp 7159 76
imp 7160 76
imp 207 7161
imp 7162 76
imp 7163 76
all 7164
imp 7165 76
imp 7166 76
all 7167
imp 7168 76
= 1126 388
imp 7170 76
all 7171
imp 7172 76
imp 7173 161
= 1782 260
imp 7175 76
all 7176
imp 7177 76
= 1787 246
imp 1173 1853
imp 7180 76
imp 7181 76
imp 7179 7182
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
imp 7193 76
all 7194
imp 7195 76
imp 7178 7196
imp 7197 76
imp 7174 7198
imp 7199 76
imp 7200 4334
imp 7201 76
imp 7202 76
all 7203
imp 7204 76
= 226 8
imp 7206 76
imp 7205 7207
imp 7208 76
imp 7209 76
imp 7169 7210
imp 7211 76
imp 7212 76
all 7213
imp 7214 76
imp 7215 76
all 7216
imp 7217 76
imp 4517 4278
all 7219
imp 7220 76
imp 823 7221
imp 7222 76
imp 7223 76
imp 207 7224
imp 7225 76
imp 7226 76
all 7227
imp 7228 76
imp 7229 76
all 7230
imp 7231 76
= 1658 260
imp 7233 76
all 7234
imp 7235 76
imp 7236 161
= 4584 473
imp 7238 76
all 7239
imp 7240 76
= 4589 484
imp 1696 4617
imp 7243 76
imp 7244 76
imp 7242 7245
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
imp 7256 76
all 7257
imp 7258 76
imp 7241 7259
imp 7260 76
imp 7237 7261
imp 7262 76
imp 7263 4649
imp 7264 76
imp 7265 76
all 7266
imp 7267 76
= 249 8
imp 7269 76
imp 7268 7270
imp 7271 76
imp 7272 76
imp 7232 7273
imp 7274 76
imp 7275 76
all 7276
imp 7277 76
imp 7278 76
all 7279
imp 7280 76
= 322 4214
imp 7282 76
all 7283
imp 7284 76
+ 4219 226
= 17 7286
imp 7287 76
all 7288
imp 7289 76
imp 7290 76
imp 7285 7291
imp 7292 76
imp 7293 7158
imp 7294 76
imp 7295 76
imp 207 7296
imp 7297 76
imp 7298 76
all 7299
imp 7300 76
imp 7301 76
all 7302
imp 7303 76
= 226 25
imp 7305 76
imp 7205 7306
imp 7307 76
imp 7308 76
imp 7304 7309
imp 7310 76
imp 7311 76
all 7312
imp 7313 76
spec 7279 5 2381
spec 7312 1 2381
= 226 200
imp 7317 76
all 7318
imp 7319 76
imp 7320 76
imp 198 7321
imp 7322 76
= 209 2398
imp 7324 76
all 7325
imp 7326 76
+ 2403 99
= 226 7328
imp 7329 76
all 7330
imp 7331 76
imp 7332 76
imp 7327 7333
imp 7334 76
= 388 238
imp 7336 76
all 7337
imp 7338 76
imp 7339 76
imp 236 7340
imp 7341 76
= 388 606
imp 7343 76
all 7344
imp 7345 76
imp 7346 76
imp 604 7347
imp 7348 76
imp 7349 76
imp 6964 7350
imp 7351 76
imp 7352 76
imp 7342 7353
imp 7354 76
imp 7355 76
all 7356
imp 7357 76
imp 7358 76
all 7359
imp 7360 76
imp 2415 7361
all 7362
imp 7363 76
imp 7335 7364
imp 7365 76
imp 7366 76
imp 7323 7367
imp 7368 76
imp 7369 76
all 7370
imp 7371 76
spec 7051 99 2381
* 191 99
s 7374
= 192 7375
imp 7376 76
all 7377
imp 7378 76
* 1 7375
+ 7380 0
= 114 7381
imp 7382 76
all 7383
imp 7384 76
imp 7385 76
imp 7379 7386
imp 7387 76
* 208 249
s 7389
= 147 7390
imp 7391 76
all 7392
imp 7393 76
* 1 7390
+ 7395 17
= 763 7396
imp 7397 76
all 7398
imp 7399 76
imp 7400 76
imp 7394 7401
imp 7402 76
* 598 249
s 7404
= 597 7405
imp 7406 76
all 7407
imp 7408 76
* 1 7405
+ 7410 18
= 763 7411
imp 7412 76
all 7413
imp 7414 76
imp 7415 76
imp 7409 7416
imp 7417 76
imp 7418 76
imp 1467 7419
imp 7420 76
imp 7421 76
imp 7403 7422
imp 7423 76
imp 7424 76
all 7425
imp 7426 76
imp 7427 76
all 7428
imp 7429 76
imp 954 7430
all 7431
imp 7432 76
imp 7121 7433
imp 7434 76
imp 7435 76
imp 7388 7436
imp 7437 76
spec 7370 17 2381
mp 7388 2381 2381
mp 7121 2381 2381
= 7 1596
imp 7442 76
all 7443
imp 7444 76
* 208 763
s 7446
= 147 7447
imp 7448 76
all 7449
imp 7450 76
* 1 7447
+ 7452 17
= 388 7453
imp 7454 76
all 7455
imp 7456 76
imp 7457 76
imp 7451 7458
imp 7459 76
* 598 763
s 7461
= 597 7462
imp 7463 76
all 7464
imp 7465 76
* 1 7462
+ 7467 18
= 388 7468
imp 7469 76
all 7470
imp 7471 76
imp 7472 76
imp 7466 7473
imp 7474 76
imp 7475 76
imp 6964 7476
imp 7477 76
imp 7478 76
imp 7460 7479
imp 7480 76
imp 7481 76
all 7482
imp 7483 76
imp 7484 76
all 7485
imp 7486 76
imp 4371 7487
spec 7488 1 2381
= 1132 1596
imp 7490 76
all 7491
imp 7492 76
= 1782 5
imp 7494 76
all 7495
imp 7496 76
imp 7497 182
imp 392 7498
= 209 17
imp 7500 76
all 7501
imp 7502 76
= 209 5
imp 7504 76
all 7505
imp 7506 76
imp 95 7507
imp 7503 7508
all 7509
spec 112 163 2381
spec 7510 249 7511
spec 7499 396 7512
mp 954 7513 2381
spec 89 249 2381
mp 7493 7514 7515
mp 7445 7489 7516
intro 7517
gen 7518
mp 7432 7441 7519
intro 7520
mp 7435 7440 7521
intro 7522
mp 7438 7439 7523
intro 7524
mp 7372 7373 7525
intro 7526
mp 7053 2381 7527
mp 7095 2381 2381
= 322 7124
imp 7530 76
all 7531
imp 7532 76
+ 7129 226
= 114 7534
imp 7535 76
all 7536
imp 7537 76
imp 7538 76
imp 7533 7539
imp 7540 76
* 4352 114
s 7542
= 1249 7543
imp 7544 76
all 7545
imp 7546 76
* 1 7543
+ 7548 249
= 226 7549
imp 7550 76
all 7551
imp 7552 76
imp 7553 76
imp 7547 7554
imp 7555 76
= 7 7543
imp 7557 76
all 7558
imp 7559 76
+ 7548 5
= 226 7561
imp 7562 76
all 7563
imp 7564 76
imp 7565 76
imp 7560 7566
imp 7567 76
= 226 1
imp 7568 7569
imp 7556 7570
* 4433 226
s 7572
= 147 7573
imp 7574 76
all 7575
imp 7576 76
* 1 7573
+ 7578 17
= 249 7579
imp 7580 76
all 7581
imp 7582 76
imp 7583 76
imp 7577 7584
imp 7585 76
= 7 7573
imp 7587 76
all 7588
imp 7589 76
+ 7578 5
= 249 7591
imp 7592 76
all 7593
imp 7594 76
imp 7595 76
imp 7590 7596
imp 7597 76
imp 7598 91
imp 7586 7599
all 7600
= 7 7390
imp 7602 76
all 7603
imp 7604 76
+ 7395 5
= 763 7606
imp 7607 76
all 7608
imp 7609 76
imp 7610 76
imp 7605 7611
imp 7612 76
imp 7613 91
imp 7403 7614
all 7615
all 7616
= 388 721
imp 7618 76
all 7619
imp 7620 76
imp 7621 76
imp 720 7622
imp 7623 76
imp 7624 91
imp 7342 7625
all 7626
all 7627
all 7628
spec 734 99 2381
spec 7629 17 7630
spec 7617 321 7631
spec 7601 114 7632
spec 7571 8 7633
mp 7541 7634 2381
mp 7137 7635 2381
mp 4340 7529 7636
intro 7637
mp 7097 7528 7638
intro 7639
mp 7100 7316 7640
intro 7641
mp 7314 7315 7642
intro 7643
intro 7644
mp 7137 2381 2381
intro 7646
intro 7647
mp 7139 2381 7648
intro 7649
dne 7650
mp 7137 7645 7651
intro 7652
intro 7529
intro 7654
mp 7139 2381 7655
intro 7656
dne 7657
mp 7095 7653 7658
intro 7659
mp 7140 2381 2381
intro 7661
intro 7662
mp 7142 2381 7663
intro 7664
dne 7665
mp 7140 7660 7666
intro 7667
intro 7441
intro 7669
mp 7142 2381 7670
intro 7671
dne 7672
mp 7121 7668 7673
intro 7674
mp 7143 7675 2381
mp 7281 2381 7676
intro 7677
gen 7678
mp 7145 2381 7679
intro 7680
dne 7681
mp 7218 2381 7682
intro 7683
gen 7684
mp 7148 7155 7685
intro 7686
dne 7687
intro 7688
mp 1382 2381 2381
intro 7690
intro 7691
mp 1384 2381 7692
intro 7693
dne 7694
mp 1382 7689 7695
intro 7696
mp 920 2381 2381
intro 7698
intro 7699
mp 1384 2381 7700
intro 7701
dne 7702
mp 920 7697 7703
intro 7704
mp 1385 2381 2381
intro 7706
intro 7707
mp 1387 2381 7708
intro 7709
dne 7710
mp 1385 7705 7711
intro 7712
mp 207 2381 2381
intro 7714
intro 7715
mp 1387 2381 7716
intro 7717
dne 7718
mp 207 7713 7719
intro 7720
mp 1388 7721 2381
mp 7106 2381 7722
intro 7723
gen 7724
mp 1390 2381 7725
intro 7726
dne 7727
mp 7027 2381 7728
intro 7729
gen 7730
mp 1393 2381 7731
intro 7732
dne 7733
intro 7734
gen 7735
gen 7736
gen 7737
mp 1583 6928 7738
intro 7739
imp 2415 2132
all 7741
imp 7742 76
imp 2411 7743
imp 7744 76
imp 7745 76
imp 207 7746
imp 7747 76
imp 7748 76
all 7749
imp 7750 76
imp 7751 76
all 7752
imp 7753 76
imp 4329 460
imp 4327 462
imp 7756 76
imp 7755 7757
imp 7758 76
imp 7759 76
imp 4323 7760
imp 7761 76
imp 7762 76
all 7763
imp 7764 76
= 1597 388
imp 7766 76
all 7767
imp 7768 76
imp 7769 161
= 1782 763
imp 7771 76
all 7772
imp 7773 76
= 1787 473
imp 1627 1853
imp 7776 76
imp 7777 76
imp 7775 7778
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
imp 7789 76
all 7790
imp 7791 76
imp 7774 7792
imp 7793 76
imp 7770 7794
imp 7795 76
imp 7796 584
imp 7797 76
imp 7798 76
imp 7765 7799
imp 7800 76
imp 7801 76
all 7802
imp 7803 76
imp 7804 76
all 7805
imp 7806 76
imp 7807 3095
imp 7808 76
imp 7809 76
imp 7754 7810
imp 7811 76
imp 7812 76
all 7813
imp 7814 76
imp 7815 76
all 7816
imp 7817 76
imp 2448 2626
all 7819
imp 7820 76
imp 7039 7821
imp 7822 76
imp 7823 76
imp 207 7824
imp 7825 76
imp 7826 76
all 7827
imp 7828 76
imp 7829 76
all 7830
imp 7831 76
imp 4644 460
imp 4642 462
imp 7834 76
imp 7833 7835
imp 7836 76
imp 7837 76
imp 4638 7838
imp 7839 76
imp 7840 76
all 7841
imp 7842 76
= 753 260
imp 7844 76
all 7845
imp 7846 76
imp 7847 161
= 4584 388
imp 7849 76
all 7850
imp 7851 76
= 4589 494
imp 800 4617
imp 7854 76
imp 7855 76
imp 7853 7856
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
imp 7867 76
all 7868
imp 7869 76
imp 7852 7870
imp 7871 76
imp 7848 7872
imp 7873 76
imp 7874 584
imp 7875 76
imp 7876 76
imp 7843 7877
imp 7878 76
imp 7879 76
all 7880
imp 7881 76
imp 7882 76
all 7883
imp 7884 76
imp 7885 4341
imp 7886 76
imp 7887 76
imp 7832 7888
imp 7889 76
imp 7890 76
all 7891
imp 7892 76
imp 7893 76
all 7894
imp 7895 76
imp 7885 7138
imp 7897 76
imp 7898 76
imp 7121 7899
imp 7900 76
imp 7901 76
all 7902
imp 7903 76
imp 7904 76
all 7905
spec 925 99 2381
mp 7152 7907 7154
imp 4231 2908
all 7909
imp 7910 76
imp 4227 7911
imp 7912 76
imp 7913 76
imp 207 7914
imp 7915 76
imp 7916 76
all 7917
imp 7918 76
imp 7919 76
all 7920
imp 7921 76
imp 5525 460
imp 5524 462
imp 7924 76
imp 7923 7925
imp 7926 76
imp 7927 76
imp 5987 7928
imp 7929 76
imp 7930 76
all 7931
imp 7932 76
= 1126 473
imp 7934 76
all 7935
imp 7936 76
imp 7937 161
= 479 260
imp 7939 76
all 7940
imp 7941 76
= 485 246
imp 1173 561
imp 7944 76
imp 7945 76
imp 7943 7946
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
imp 7957 76
all 7958
imp 7959 76
imp 7942 7960
imp 7961 76
imp 7938 7962
imp 7963 76
imp 7964 584
imp 7965 76
imp 7966 76
imp 7933 7967
imp 7968 76
imp 7969 76
all 7970
imp 7971 76
imp 7972 76
all 7973
imp 7974 76
imp 7975 7207
imp 7976 76
imp 7977 76
imp 7922 7978
imp 7979 76
imp 7980 76
all 7981
imp 7982 76
imp 7983 76
all 7984
imp 7985 76
imp 4517 3350
all 7987
imp 7988 76
imp 823 7989
imp 7990 76
imp 7991 76
imp 207 7992
imp 7993 76
imp 7994 76
all 7995
imp 7996 76
imp 7997 76
all 7998
imp 7999 76
imp 5530 460
imp 5529 462
imp 8002 76
imp 8001 8003
imp 8004 76
imp 8005 76
imp 6241 8006
imp 8007 76
imp 8008 76
all 8009
imp 8010 76
= 1658 494
imp 8012 76
all 8013
imp 8014 76
imp 8015 161
= 3490 484
imp 1696 3542
imp 8018 76
imp 8019 76
imp 8017 8020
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
imp 8031 76
all 8032
imp 8033 76
imp 5515 8034
imp 8035 76
imp 8016 8036
imp 8037 76
imp 8038 584
imp 8039 76
imp 8040 76
imp 8011 8041
imp 8042 76
imp 8043 76
all 8044
imp 8045 76
imp 8046 76
all 8047
imp 8048 76
imp 8049 7270
imp 8050 76
imp 8051 76
imp 8000 8052
imp 8053 76
imp 8054 76
all 8055
imp 8056 76
imp 8057 76
all 8058
imp 8059 76
imp 7293 7911
imp 8061 76
imp 8062 76
imp 207 8063
imp 8064 76
imp 8065 76
all 8066
imp 8067 76
imp 8068 76
all 8069
imp 8070 76
imp 7975 7306
imp 8072 76
imp 8073 76
imp 8071 8074
imp 8075 76
imp 8076 76
all 8077
imp 8078 76
spec 8058 5 2381
spec 8077 1 2381
imp 2121 7350
imp 8082 76
imp 8083 76
imp 7342 8084
imp 8085 76
imp 8086 76
all 8087
imp 8088 76
imp 8089 76
all 8090
imp 8091 76
imp 2415 8092
all 8093
imp 8094 76
imp 7335 8095
imp 8096 76
imp 8097 76
imp 7323 8098
imp 8099 76
imp 8100 76
all 8101
imp 8102 76
spec 7830 99 2381
imp 1099 7419
imp 8105 76
imp 8106 76
imp 7403 8107
imp 8108 76
imp 8109 76
all 8110
imp 8111 76
imp 8112 76
all 8113
imp 8114 76
imp 954 8115
all 8116
imp 8117 76
imp 7121 8118
imp 8119 76
imp 8120 76
imp 7388 8121
imp 8122 76
spec 8101 17 2381
imp 2121 7476
imp 8125 76
imp 8126 76
imp 7460 8127
imp 8128 76
imp 8129 76
all 8130
imp 8131 76
imp 8132 76
all 8133
imp 8134 76
imp 4371 8135
spec 8136 1 2381
mp 7445 8137 7516
intro 8138
gen 8139
mp 8117 7441 8140
intro 8141
mp 8120 7440 8142
intro 8143
mp 8123 8124 8144
intro 8145
mp 8103 8104 8146
intro 8147
mp 7832 2381 8148
mp 7885 2381 2381
mp 4340 8150 7636
intro 8151
mp 7887 8149 8152
intro 8153
mp 7890 8081 8154
intro 8155
mp 8079 8080 8156
intro 8157
intro 8158
mp 7897 2381 7648
intro 8160
dne 8161
mp 7137 8159 8162
intro 8163
intro 8150
intro 8165
mp 7897 2381 8166
intro 8167
dne 8168
mp 7885 8164 8169
intro 8170
mp 7898 2381 2381
intro 8172
intro 8173
mp 7900 2381 8174
intro 8175
dne 8176
mp 7898 8171 8177
intro 8178
mp 7900 2381 7670
intro 8180
dne 8181
mp 7121 8179 8182
intro 8183
mp 7901 8184 2381
mp 8060 2381 8185
intro 8186
gen 8187
mp 7903 2381 8188
intro 8189
dne 8190
mp 7986 2381 8191
intro 8192
gen 8193
mp 7906 7908 8194
intro 8195
dne 8196
intro 8197
mp 926 2381 2381
intro 8199
intro 8200
mp 928 2381 8201
intro 8202
dne 8203
mp 926 8198 8204
intro 8205
mp 928 2381 7700
intro 8207
dne 8208
mp 920 8206 8209
intro 8210
mp 929 2381 2381
intro 8212
intro 8213
mp 931 2381 8214
intro 8215
dne 8216
mp 929 8211 8217
intro 8218
mp 931 2381 7716
intro 8220
dne 8221
mp 207 8219 8222
intro 8223
mp 932 8224 2381
mp 7896 2381 8225
intro 8226
gen 8227
mp 934 2381 8228
intro 8229
dne 8230
mp 7818 2381 8231
intro 8232
gen 8233
mp 937 2381 8234
intro 8235
dne 8236
intro 8237
gen 8238
gen 8239
gen 8240
gen 8241
mp 1333 7740 8242
intro 8243
* 191 17
s 8245
= 360 8246
imp 8247 76
all 8248
imp 8249 76
* 1 8246
+ 8251 114
= 99 8252
imp 8253 76
all 8254
imp 8255 76
imp 8256 76
imp 8250 8257
imp 8258 76
= 7 8246
imp 8260 76
all 8261
imp 8262 76
+ 8251 5
= 99 8264
imp 8265 76
all 8266
imp 8267 76
imp 8268 76
imp 8263 8269
imp 8270 76
= 99 1
imp 8271 8272
imp 8259 8273
= 147 7375
imp 8275 76
all 8276
imp 8277 76
+ 7380 17
= 114 8279
imp 8280 76
all 8281
imp 8282 76
imp 8283 76
imp 8278 8284
imp 8285 76
= 7 7375
imp 8287 76
all 8288
imp 8289 76
+ 7380 5
= 114 8291
imp 8292 76
all 8293
imp 8294 76
imp 8295 76
imp 8290 8296
imp 8297 76
imp 8298 91
imp 8286 8299
all 8300
= 249 238
imp 8302 76
all 8303
imp 8304 76
imp 8305 76
imp 236 8306
imp 8307 76
= 249 721
imp 8309 76
all 8310
imp 8311 76
imp 8312 76
imp 720 8313
imp 8314 76
imp 8315 91
imp 8308 8316
all 8317
all 8318
all 8319
spec 734 5 2381
spec 8320 1 8321
spec 732 0 8322
spec 8301 17 8323
spec 8274 0 8324
mp 747 8325 2381
mp 207 8326 2381
intro 8327
mp 889 2381 2381
intro 8329
intro 8330
mp 891 2381 8331
intro 8332
dne 8333
mp 889 8328 8334
intro 8335
mp 747 2381 2381
intro 8337
intro 8338
mp 891 2381 8339
intro 8340
dne 8341
mp 747 8336 8342
intro 8343
mp 892 2381 2381
intro 8345
intro 8346
mp 894 2381 8347
intro 8348
dne 8349
mp 892 8344 8350
intro 8351
mp 894 2381 7716
intro 8353
dne 8354
mp 207 8352 8355
intro 8356
mp 895 8357 2381
mp 462 2381 8358
intro 8359
gen 8360
mp 897 2381 8361
intro 8362
dne 8363
mp 866 2381 8364
intro 8365
gen 8366
mp 900 2381 8367
intro 8368
dne 8369
intro 8370
gen 8371
gen 8372
mp 904 8244 8373
intro 8374
* 232 1
+ 8376 5
= 8377 226
imp 8378 76
all 8379
imp 8380 76
imp 8381 76
imp 720 8382
imp 8383 76
+ 8376 17
= 8385 226
imp 8386 76
all 8387
imp 8388 76
imp 8389 76
imp 236 8390
imp 8391 76
* 210 226
s 8393
= 209 8394
imp 8395 76
all 8396
imp 8397 76
* 8394 1
+ 8399 99
= 8400 249
imp 8401 76
all 8402
imp 8403 76
imp 8404 76
imp 8398 8405
imp 8406 76
= 7 8394
imp 8408 76
all 8409
imp 8410 76
+ 8399 5
= 8412 249
imp 8413 76
all 8414
imp 8415 76
imp 8416 76
imp 8411 8417
imp 8418 76
imp 8419 460
imp 8407 8420
* 321 249
s 8422
= 147 8423
imp 8424 76
all 8425
imp 8426 76
* 8423 1
+ 8428 17
= 8429 763
imp 8430 76
all 8431
imp 8432 76
imp 8433 76
imp 8427 8434
imp 8435 76
= 7 8423
imp 8437 76
all 8438
imp 8439 76
+ 8428 5
= 8441 763
imp 8442 76
all 8443
imp 8444 76
imp 8445 76
imp 8440 8446
imp 8447 76
imp 8448 91
imp 8436 8449
all 8450
= 677 388
imp 8452 76
all 8453
imp 8454 76
imp 8455 76
imp 675 8456
imp 8457 76
= 689 388
imp 8459 76
all 8460
imp 8461 76
imp 8462 76
imp 688 8463
imp 8464 76
imp 8465 91
imp 8458 8466
all 8467
all 8468
spec 701 114 2381
spec 8469 283 8470
spec 8451 5 8471
spec 8421 1 8472
* 1 8394
+ 8474 5
= 249 8475
imp 8476 76
all 8477
imp 8478 76
imp 8479 76
imp 8411 8480
imp 8481 76
imp 8482 8419
* 146 249
s 8484
= 7 8485
imp 8486 76
all 8487
imp 8488 76
* 1 8485
+ 8490 5
= 763 8491
imp 8492 76
all 8493
imp 8494 76
imp 8495 76
imp 8489 8496
imp 8497 76
* 8485 1
+ 8499 5
= 8500 763
imp 8501 76
all 8502
imp 8503 76
imp 8504 76
imp 8489 8505
imp 8506 76
imp 8498 8507
all 8508
= 388 290
imp 8510 76
all 8511
imp 8512 76
imp 8513 76
imp 288 8514
imp 8515 76
= 704 388
imp 8517 76
all 8518
imp 8519 76
imp 8520 76
imp 288 8521
imp 8522 76
imp 8516 8523
all 8524
all 8525
spec 715 114 2381
spec 8526 99 8527
spec 8509 17 8528
spec 8483 5 8529
mp 245 8530 2381
mp 8392 8473 8531
spec 8483 1 8529
mp 728 8533 2381
mp 8384 8532 8534
intro 8535
intro 8536
gen 8537
gen 8538
gen 8539
gen 8540
gen 8541
mp 735 8375 8542
intro 8543
mp 288 2381 2381
intro 8545
intro 8546
mp 296 2381 8547
intro 8548
dne 8549
mp 288 2381 8550
mp 294 2381 2381
intro 8552
intro 8553
mp 296 2381 8554
intro 8555
dne 8556
spec 8387 1 2381
* 232 5
+ 8559 17
= 8560 1
subst 4815 114 290 2381 4817
= 8560 42
= 8376 237
spec 59 284 2381
spec 8564 1 8565
refl 704
law 8567
subst 8563 703 289 8566 8568
subst 8561 290 114 8562 8569
mp 705 8558 8570
intro 8571
mp 8389 2381 8572
intro 8573
gen 8574
mp 293 8557 8575
intro 8576
dne 8577
mp 708 8551 8578
intro 8579
intro 8580
gen 8581
gen 8582
gen 8583
gen 8584
mp 716 8544 8585
intro 8586
imp 662 76
all 8588
= 99 17
+ 211 17
= 658 8591
+ 1 114
= 8593 4178
= 114 99
imp 8594 8595
+ 1 226
= 8597 13
= 226 5
imp 8598 8599
all 8600
spec 46 99 2381
spec 8601 17 8602
spec 8596 211 8603
* 321 17
+ 8605 114
= 8606 1
* 321 1
+ 8608 99
+ 8605 99
= 8609 8610
= 1 17
= 8 99
imp 8613 76
all 8614
imp 8615 76
imp 8616 460
imp 108 8617
spec 189 5 2381
spec 8618 1 8619
= 209 321
imp 8621 76
all 8622
imp 8623 76
= 360 396
imp 8625 76
all 8626
imp 8627 76
+ 2147 99
= 8629 249
+ 8608 114
= 8631 249
imp 8632 174
imp 8630 8633
imp 8628 8634
= 322 1596
imp 8636 76
all 8637
imp 8638 76
+ 397 114
= 8640 763
* 396 1
+ 8642 226
= 8643 763
imp 8644 174
imp 8641 8645
imp 8639 8646
all 8647
= 1249 752
imp 8649 76
all 8650
imp 8651 76
+ 2397 226
= 8653 388
* 1596 1
+ 8655 17
= 8656 388
imp 8657 174
imp 8654 8658
imp 8652 8659
all 8660
all 8661
= 360 1125
imp 8663 76
all 8664
imp 8665 76
+ 2430 99
= 8667 260
* 752 1
+ 8669 17
= 8670 260
imp 8671 174
imp 8668 8672
imp 8666 8673
all 8674
all 8675
all 8676
= 658 473
= 661 473
imp 8679 174
imp 8678 8680
imp 657 8681
all 8682
all 8683
all 8684
all 8685
spec 670 226 2381
spec 8686 114 8687
spec 8677 17 8688
spec 8662 99 8689
spec 8648 1 8690
spec 8635 5 8691
mp 8624 8692 2381
mp 662 8693 2381
mp 659 8694 2381
mp 95 8620 8695
= 322 396
imp 8697 76
all 8698
imp 8699 76
= 8606 249
= 8609 249
imp 8702 8616
imp 8701 8703
imp 8700 8704
= 1249 1596
imp 8706 76
all 8707
imp 8708 76
+ 397 226
= 8710 763
+ 8642 114
= 8712 763
imp 8713 174
imp 8711 8714
imp 8709 8715
all 8716
= 1597 752
imp 8718 76
all 8719
imp 8720 76
+ 2397 249
= 8722 388
imp 8723 8658
imp 8721 8724
all 8725
all 8726
spec 8677 99 8688
spec 8727 17 8728
spec 8717 5 8729
spec 8705 1 8730
mp 657 8731 2381
mp 659 8732 2381
mp 662 8733 2381
mp 174 8696 8734
refl 5
law 8736
subst 8612 5 1 8735 8737
subst 2365 1 5 8738 2386
refl 8591
law 8740
subst 8611 5 1 8739 8741
= 1 8629
refl 661
law 8744
subst 8743 661 226 2381 8745
subst 4799 661 8591 8742 8746
subst 8607 226 8591 8747 2381
mp 8592 8604 8748
mp 8590 2381 8749
intro 8750
gen 8751
mp 8589 2381 8752
intro 8753
dne 8754
mp 37 2381 8755
intro 8756
gen 8757
mp 680 2381 8758
intro 8759
dne 8760
intro 8761
mp 693 2381 2381
intro 8763
intro 8764
mp 695 2381 8765
intro 8766
dne 8767
mp 693 8762 8768
intro 8769
mp 688 2381 2381
intro 8771
intro 8772
mp 695 2381 8773
intro 8774
dne 8775
mp 688 8770 8776
intro 8777
mp 696 8778 2381
intro 8779
mp 681 2381 2381
intro 8781
intro 8782
mp 683 2381 8783
intro 8784
dne 8785
mp 681 8780 8786
intro 8787
mp 675 2381 2381
intro 8789
intro 8790
mp 683 2381 8791
intro 8792
dne 8793
mp 675 8788 8794
intro 8795
mp 684 8796 2381
intro 8797
intro 8798
gen 8799
gen 8800
gen 8801
gen 8802
mp 702 8587 8803
intro 8804
s 8606
+ 8806 1
= 8807 8606
imp 8808 76
all 8809
imp 8810 76
spec 159 658 2381
+ 8629 1
= 8813 8606
imp 8814 76
all 8815
imp 8816 76
= 8807 8629
imp 8818 76
all 8819
imp 8820 76
+ 7107 226
s 8822
+ 8823 1
* 396 17
+ 8825 114
= 8824 8826
imp 8827 76
all 8828
imp 8829 76
+ 8826 1
= 8831 5
imp 8832 76
all 8833
imp 8834 76
= 8824 5
imp 8836 76
all 8837
imp 8838 76
imp 8835 8839
imp 8830 8840
* 1596 114
+ 8842 249
s 8843
+ 8844 1
= 8845 17
imp 8846 76
all 8847
imp 8848 76
= 8845 5
imp 8850 76
all 8851
imp 8852 76
imp 95 8853
imp 8849 8854
all 8855
s 658
spec 112 8857 2381
spec 8856 661 8858
spec 8841 658 8859
+ 8605 321
+ 8861 1
= 8862 8629
imp 8863 76
all 8864
imp 8865 76
= 8807 8861
imp 8867 76
all 8868
imp 8869 76
+ 7107 396
= 8824 8871
imp 8872 76
all 8873
imp 8874 76
+ 8871 1
= 8876 5
imp 8877 76
all 8878
imp 8879 76
imp 8880 8839
imp 8875 8881
+ 211 210
spec 8856 8883 8858
spec 8882 661 8884
+ 8605 210
+ 8886 1
= 8887 8861
imp 8888 76
all 8889
imp 8890 76
= 8807 8886
imp 8892 76
all 8893
imp 8894 76
+ 7107 321
= 8824 8896
imp 8897 76
all 8898
imp 8899 76
+ 8896 1
= 8901 5
imp 8902 76
all 8903
imp 8904 76
imp 8905 8839
imp 8900 8906
+ 211 208
spec 8856 8908 8858
spec 8907 8883 8909
= 8857 8908
= 8806 1
imp 8912 8839
spec 97 8857 2381
spec 8913 8908 8914
= 1 8886
addS 211 99
law 8917
refl 8908
law 8919
subst 8916 8908 8857 8918 8920
mp 8911 8915 8921
mp 8895 8910 8922
+ 8605 1
= 8924 8605
imp 8925 76
all 8926
imp 8927 76
+ 7107 1
= 8929 7107
imp 8930 76
all 8931
imp 8932 76
= 322 5
imp 8934 76
all 8935
imp 8936 76
+ 7107 5
= 8901 8938
imp 8939 76
all 8940
imp 8941 76
imp 8937 8942
imp 8933 8943
+ 8842 1
= 8945 8842
imp 8946 76
all 8947
imp 8948 76
+ 8842 17
+ 8950 1
+ 8842 5
= 8951 8952
imp 8953 76
all 8954
imp 8955 76
imp 95 8956
imp 8949 8957
all 8958
* 752 226
+ 8960 1
= 8961 99
imp 8962 76
all 8963
imp 8964 76
+ 8960 17
+ 8966 1
= 8967 122
imp 8968 76
all 8969
imp 8970 76
imp 95 8971
imp 8965 8972
all 8973
all 8974
spec 131 211 2381
spec 8975 211 8976
spec 8959 208 8977
spec 8944 210 8978
spec 79 211 2381
mp 8928 8979 8980
mp 657 8981 2381
mp 8891 8923 8982
mp 8870 8885 8983
+ 2147 1
= 8985 8629
imp 8986 76
all 8987
imp 8988 76
= 8862 2147
imp 8990 76
all 8991
imp 8992 76
= 8876 8825
imp 8994 76
all 8995
imp 8996 76
+ 8825 1
= 8998 5
imp 8999 76
all 9000
imp 9001 76
imp 9002 8880
imp 8997 9003
+ 8842 1596
+ 9005 1
= 9006 17
imp 9007 76
all 9008
imp 9009 76
= 9006 5
imp 9011 76
all 9012
imp 9013 76
imp 95 9014
imp 9010 9015
all 9016
spec 112 8883 2381
spec 9017 660 9018
spec 9004 661 9019
* 321 146
+ 9021 1
= 9022 2147
imp 9023 76
all 9024
imp 9025 76
= 8862 9021
imp 9027 76
all 9028
imp 9029 76
* 396 208
= 8876 9031
imp 9032 76
all 9033
imp 9034 76
+ 9031 1
= 9036 5
imp 9037 76
all 9038
imp 9039 76
imp 9040 8880
imp 9035 9041
* 210 6
spec 9017 9043 9018
spec 9042 660 9044
= 8883 9043
= 8861 1
imp 9047 8880
spec 97 8883 2381
spec 9048 9043 9049
= 1 9021
mulS 210 5
law 9052
refl 9043
law 9054
subst 9051 9043 8883 9053 9055
mp 9046 9050 9056
mp 9030 9045 9057
= 322 321
imp 9059 76
all 9060
imp 9061 76
= 1249 396
imp 9063 76
all 9064
imp 9065 76
= 9036 397
imp 9067 76
all 9068
imp 9069 76
imp 7507 9070
imp 9066 9071
= 1597 1596
imp 9073 76
all 9074
imp 9075 76
* 1596 17
+ 9077 1
= 9078 2397
imp 9079 76
all 9080
imp 9081 76
imp 95 9082
imp 9076 9083
all 9084
= 753 99
imp 9086 76
all 9087
imp 9088 76
* 752 17
+ 9090 1
= 9091 135
imp 9092 76
all 9093
imp 9094 76
imp 95 9095
imp 9089 9096
all 9097
all 9098
spec 144 210 2381
spec 9099 210 9100
spec 9085 6 9101
spec 9072 1 9102
spec 79 210 2381
mp 9062 9103 9104
mp 182 9105 2381
mp 9026 9058 9106
mp 8993 9020 9107
= 661 661
spec 8987 17 2381
mp 9109 9110 8745
intro 9111
mp 8989 9108 9112
mp 8866 8984 9113
mp 8821 8860 9114
= 661 658
= 8629 1
imp 9117 8835
spec 97 661 2381
spec 9118 658 9119
= 1 8606
refl 658
law 9122
subst 9121 658 226 2381 9123
subst 9117 226 658 9124 2381
mp 9116 9120 9125
mp 8817 9115 9126
mp 8811 8812 9127
intro 9128
imp 174 76
spec 652 1 2381
spec 651 5 9131
mp 9130 9132 2381
mp 182 9129 9133
intro 9134
dne 9135
intro 9136
intro 9137
intro 9138
gen 9139
gen 9140
gen 9141
gen 9142
gen 9143
gen 9144
mp 671 8805 9145
intro 9146
imp 2365 76
spec 185 1 2381
spec 184 5 9149
imp 108 76
imp 9151 8616
spec 176 5 2381
spec 9152 1 9153
mp 170 9154 2381
mp 174 9150 9155
imp 460 108
spec 97 5 2381
spec 9157 1 9158
subst 2365 1 5 2381 2386
mp 91 9159 9160
mp 95 2381 9161
intro 9162
mp 9148 9156 9163
intro 9164
gen 9165
gen 9166
mp 653 9147 9167
intro 9168
mp 646 9169 6926
intro 9170
= 147 17
imp 9172 76
all 9173
imp 9174 76
spec 159 5 2381
= 360 17
imp 9177 76
all 9178
imp 9179 76
= 360 5
imp 9181 76
all 9182
imp 9183 76
imp 95 9184
imp 9180 9185
all 9186
spec 112 6 2381
spec 9187 1 9188
spec 7509 5 9189
imp 460 76
imp 9191 7507
imp 108 9192
spec 185 5 2381
spec 9193 1 9194
mp 95 9195 2381
mp 178 9196 2381
mp 182 9190 9197
mp 174 9198 2381
mp 9175 9176 9199
intro 9200
dne 9201
intro 9202
intro 9203
gen 9204
gen 9205
mp 190 9171 9206
intro 9207
spec 168 1 2381
mp 162 9209 2381
= 360 99
imp 9211 76
all 9212
imp 9213 76
spec 9212 1 2381
+ 210 5
= 9216 1
= 1 120
refl 122
law 9219
subst 9218 122 17 2381 9220
subst 5311 17 122 9221 6811
= 9216 115
subst 8612 5 163 2381 8737
+ 191 4178
+ 99 163
+ 114 6
= 1 9227
= 9227 1
+ 191 5
+ 114 9230
= 9231 1
+ 191 4118
= 9233 192
= 115 8593
spec 15 99 2381
spec 9235 1 9236
refl 4094
law 9238
subst 9234 100 4178 9237 9239
+ 114 192
+ 191 115
= 9241 9242
+ 226 8
+ 5 1498
= 9244 9245
all 9246
spec 34 99 2381
spec 9247 191 9248
spec 9243 1 9249
subst 9232 4094 9225 9240 9250
= 9227 115
= 6 1
+ 1 191
spec 15 1 2381
spec 14 191 9255
+ 5 191
= 1 9257
= 9257 1
+ 1 0
s 9260
+ 5 0
s 9262
= 9263 163
add0 1
law 9265
refl 9261
law 9267
subst 9264 9260 1 9266 9268
addS 1 0
law 9270
subst 9259 9261 163 9269 9271
refl 9254
law 9273
subst 9258 9254 163 9272 9274
subst 9253 9254 192 9256 9275
refl 9226
law 9277
subst 9252 163 192 9276 9278
subst 9229 4093 9225 9251 9279
subst 9228 9226 9225 9280 9278
+ 4155 1
+ 191 114
+ 9283 5
= 9284 1
+ 9283 1
= 9286 9242
+ 9230 1
+ 191 8
= 9288 9289
all 9290
spec 23 191 2381
spec 9291 99 9292
spec 9287 1 9293
subst 9285 4094 9225 9240 9294
= 9216 13
= 210 1
spec 9235 191 9236
+ 114 191
= 1 9299
= 9299 1
s 2794
= 9302 163
add0 99
law 9304
refl 4188
law 9306
subst 9303 4187 99 9305 9307
addS 99 0
law 9309
subst 9301 4188 208 9308 9310
refl 4182
law 9312
subst 9300 4182 208 9311 9313
subst 9297 4182 4155 9298 9314
refl 209
law 9316
subst 9296 208 4155 9315 9317
subst 9217 9282 9225 9295 9318
subst 9217 9225 9226 9281 9319
subst 9223 163 5 9224 9320
subst 9217 122 17 9222 9321
mp 7500 9215 9322
intro 9323
mp 9214 2381 9324
intro 9325
gen 9326
mp 166 9210 9327
intro 9328
dne 9329
mp 7503 2381 9330
intro 9331
= 99 100
subst 2365 1 0 2381 2386
= 1 4187
refl 4185
law 9336
subst 9335 4185 17 4191 9337
subst 9333 0 1 9334 9338
subst 8272 25 5 2381 9339
mp 37 2381 9340
intro 9341
dne 9342
mp 7503 2381 9343
intro 9344
mp 162 9332 9345
intro 9346
dne 9347
mp 7503 2381 9348
intro 9349
gen 9350
mp 94 2381 9351
intro 9352
dne 9353
intro 9354
intro 9355
gen 9356
gen 9357
mp 186 9208 9358
intro 9359
imp 182 76
= 8 146
imp 9362 76
all 9363
imp 9364 76
imp 9361 9365
all 9366
imp 176 9367
all 9368
imp 84 76
= 8 0
imp 9371 76
all 9372
imp 9373 76
imp 9370 9374
all 9375
ind 176
spec 84 1 2381
mp 84 2381 9378
intro 9379
dne 9380
intro 9381
gen 9382
mp 9376 9377 9383
= 25 208
imp 9385 76
all 9386
imp 9387 76
= 8 210
imp 9389 76
all 9390
imp 9391 76
spec 153 1 2381
spec 152 17 9393
= 115 5
imp 9395 76
all 9396
imp 9397 76
imp 9398 76
= 8 114
imp 9400 76
all 9401
imp 9402 76
imp 9399 9403
spec 9404 1 2381
= 360 6
imp 9406 76
all 9407
imp 9408 76
imp 9398 9409
spec 153 17 2381
spec 9410 1 9411
mp 108 9412 2381
subst 9184 163 5 9224 9413
mp 7503 2381 9414
intro 9415
mp 9151 9405 9416
mp 8616 9394 9417
subst 9392 163 5 9224 9418
mp 9388 2381 9419
intro 9420
gen 9421
mp 166 9210 9422
intro 9423
dne 9424
mp 9365 2381 9425
intro 9426
= 8 208
imp 9428 76
all 9429
imp 9430 76
spec 84 6 2381
subst 9431 0 1 9334 9432
mp 9365 2381 9433
intro 9434
mp 162 9427 9435
intro 9436
dne 9437
intro 9438
gen 9439
intro 9440
gen 9441
mp 9369 9384 9442
mp 177 9360 9443
intro 9444
= 163 0
imp 9446 76
= 6 163
imp 9448 76
all 9449
imp 9450 76
imp 9447 9451
imp 168 9452
all 9453
= 0 0
imp 9455 76
= 0 163
imp 9457 76
all 9458
imp 9459 76
imp 9456 9460
ind 168
refl 0
law 9463
mp 9455 2381 9464
intro 9465
dne 9466
intro 9467
mp 9461 9462 9468
= 163 163
spec 9449 1 2381
refl 163
law 9472
mp 9470 9471 9473
intro 9474
intro 9475
intro 9476
gen 9477
mp 9454 9469 9478
mp 169 9445 9479
intro 9480
nz 1
law 9482
+ 5 163
= 9484 9262
+ 1 6
= 9486 9260
= 6 0
imp 9487 9488
+ 1 146
= 9490 13
= 146 5
imp 9491 9492
all 9493
spec 46 163 2381
spec 9494 0 9495
spec 9489 5 9496
+ 17 6
= 9498 1
+ 146 5
= 9500 1
= 1 4185
add0 5
law 9503
refl 9262
law 9505
subst 9502 9262 5 9504 9506
subst 9501 5 9262 9507 2381
+ 191 13
= 1 9500
+ 4153 5
= 9511 1
+ 191 18
= 9513 192
refl 9289
law 9515
subst 9514 8 13 4873 9516
+ 4153 1
+ 191 25
= 9518 9519
spec 9291 5 9292
spec 9520 1 9521
subst 9512 9289 9509 9517 9522
= 9500 13
= 146 1
spec 4871 191 4872
= 1 4177
= 4177 1
= 4186 163
refl 9263
law 9530
subst 9529 9262 5 9504 9531
addS 5 0
law 9533
subst 9528 9263 6 9532 9534
refl 9257
law 9536
subst 9527 9257 6 9535 9537
subst 9525 9257 9230 9526 9538
refl 7
law 9540
subst 9524 6 9230 9539 9541
subst 9501 9288 9509 9523 9542
subst 9510 7 9509 9543 9541
+ 5 192
+ 17 9230
= 9546 1
+ 17 192
= 9548 9519
+ 99 8
+ 5 100
= 9550 9551
all 9552
spec 34 5 2381
spec 9553 191 9554
spec 9549 1 9555
subst 9547 9289 9509 9517 9556
= 9498 25
refl 9484
law 9559
subst 9558 163 192 9276 9560
subst 9499 9545 9509 9557 9561
subst 9499 9509 7 9544 9562
subst 9499 7 9262 9508 9563
mp 9485 9497 9564
mp 9446 9483 9565
mp 76 2381 9566
intro 9567
gen 9568
mp 157 2381 9569
intro 9570
dne 9571
intro 9572
gen 9573
mp 160 9481 9574
intro 9575
= 209 146
imp 9577 76
all 9578
imp 9579 76
spec 9578 1 2381
+ 208 5
= 9582 163
= 1 122
refl 25
law 9585
subst 9584 25 5 2381 9586
subst 8612 5 25 9587 8737
= 9582 1
+ 191 42
s 25
s 122
= 1 9592
= 9592 1
+ 42 191
+ 5 99
+ 9596 191
= 9597 1
+ 1 4153
= 9545 9289
spec 34 1 2381
spec 33 191 9601
spec 9600 17 9602
+ 1 4177
+ 5 4182
= 9605 8
refl 9604
law 9607
subst 9606 4177 4153 4181 9608
+ 9596 1
= 9610 9551
spec 23 1 2381
spec 22 17 9612
spec 9611 191 9613
subst 9598 9604 9599 9609 9614
subst 9598 9599 9590 9603 9615
s 42
= 1 9597
+ 42 0
s 9619
+ 9596 0
s 9621
= 9622 163
add0 42
law 9624
refl 9620
law 9626
subst 9623 9619 42 9625 9627
addS 42 0
law 9629
subst 9598 9620 9617 9628 9630
refl 9595
law 9632
subst 9618 9595 9617 9631 9633
= 9592 163
spec 4179 1 4180
refl 9591
law 9637
subst 9635 25 42 9636 9638
subst 9594 9617 9595 9634 9639
subst 9594 9595 9590 9616 9640
subst 9593 9591 9590 9641 9638
+ 4155 5
= 9643 1
+ 191 122
= 9645 192
refl 9519
law 9647
subst 9646 25 42 9636 9648
= 9282 4094
spec 9291 17 9292
spec 9650 1 9651
subst 9644 9519 9590 9649 9652
= 9582 13
refl 147
law 9655
subst 9654 146 4153 4201 9656
subst 9589 9518 9590 9653 9657
subst 9589 9590 9591 9642 9658
subst 9583 25 5 9588 9659
mp 148 9581 9660
intro 9661
mp 9580 2381 9662
intro 9663
gen 9664
mp 94 2381 9665
intro 9666
dne 9667
intro 9668
gen 9669
gen 9670
mp 154 9576 9671
intro 9672
* 226 99
+ 9674 1
= 9675 133
imp 9676 76
all 9677
imp 9678 76
* 249 114
+ 9680 1
= 9681 9674
imp 9682 76
all 9683
imp 9684 76
* 5 99
* 114 1
+ 9686 9687
+ 9674 9688
= 9689 133
spec 9683 9688 2381
* 17 114
+ 9692 57
+ 9680 9693
* 1 99
= 9694 9695
+ 226 5
+ 249 17
= 1 9698
refl 9697
law 9700
subst 9699 9697 114 2381 9701
subst 4815 114 9697 9702 4817
* 9698 5
+ 9692 9704
+ 9680 9705
* 9698 1
= 9706 9707
= 1 4118
refl 100
law 9710
subst 9709 100 17 2381 9711
subst 5311 17 100 9712 6811
= 9706 1
* 1 226
* 99 226
+ 9686 9716
+ 9715 9717
+ 57 9718
* 9697 100
* 9698 4118
= 1 9721
= 9721 1
+ 5 226
* 9724 4178
+ 17 249
+ 5 114
* 9726 9727
= 9728 1
+ 57 9686
+ 9715 9716
+ 9730 9731
* 5 17
+ 9733 9692
* 5 249
* 114 249
+ 9735 9736
+ 9734 9737
= 9738 1
+ 9686 9731
+ 57 9740
+ 9692 9737
+ 9733 9742
+ 9733 1
= 9743 9744
+ 9735 1
+ 9692 9746
+ 9692 1
+ 9735 9748
= 9747 9749
+ 9716 8
+ 9716 1
+ 5 9752
= 9751 9753
all 9754
spec 34 9686 2381
spec 9755 9715 9756
spec 9750 9716 9757
refl 9741
law 9759
subst 9745 9740 9718 9758 9760
+ 9734 1
+ 9733 9748
= 9762 9763
* 17 99
+ 9765 5
+ 9766 1
+ 9765 8
= 9767 9768
all 9769
spec 23 57 2381
spec 9770 9686 9771
spec 9764 9731 9772
subst 9739 9741 9719 9761 9773
* 5 4178
* 226 4178
+ 9775 9776
* 17 9727
* 249 9727
+ 9778 9779
= 9780 1
+ 9730 9776
+ 9734 9779
= 9783 9762
= 9779 1
* 226 1
+ 9786 9674
* 249 5
+ 9788 9680
= 9789 1
+ 9715 9674
+ 9735 9680
= 9792 9746
* 249 1
* 1 249
= 9794 9795
spec 59 226 2381
spec 9796 99 9797
refl 9791
law 9799
subst 9793 9674 9716 9798 9800
+ 1 9680
= 9789 9802
spec 9796 1 9797
refl 9787
law 9805
subst 9803 9786 9715 9804 9806
subst 9790 9791 9731 9801 9807
* 249 8
+ 9788 9794
= 9809 9810
= 4810 4805
all 9812
spec 67 226 2381
spec 9813 1 9814
spec 9811 99 9815
subst 9785 9787 9731 9808 9816
refl 9782
law 9818
subst 9784 9776 9731 9817 9819
+ 1 9779
= 9780 9821
= 9778 1
+ 52 9686
+ 62 9692
+ 1 9692
= 9825 9826
* 1 17
= 63 9828
spec 59 5 2381
spec 9829 1 9830
refl 9824
law 9832
subst 9827 52 57 9831 9833
* 99 8
+ 135 2180
= 9835 9836
all 9837
spec 67 5 2381
spec 9838 1 9839
spec 65 99 9840
subst 9823 9824 9730 9834 9841
refl 9777
law 9843
subst 9822 9775 9730 9842 9844
subst 9781 9782 9732 9820 9845
* 9726 1
+ 63 9794
= 9847 9848
* 122 1
+ 2180 52
= 9850 9851
all 9852
spec 73 5 2381
spec 9853 226 9854
spec 9849 4178 9855
subst 9729 9777 9732 9846 9856
subst 9729 9732 9719 9774 9857
* 9724 100
* 9726 4118
= 9860 9847
refl 9859
law 9862
subst 9861 100 4178 9237 9863
* 1 4118
= 9721 9865
spec 4109 5 4110
refl 9720
law 9868
subst 9866 9697 9724 9867 9869
subst 9723 9859 9725 9864 9870
subst 9723 9725 9719 9858 9871
subst 9722 9720 9719 9872 9869
+ 9715 9686
+ 57 9874
+ 9716 9875
+ 9735 9692
+ 9733 9877
+ 9736 9878
= 9879 1
+ 9716 9874
+ 57 9881
+ 9736 9877
+ 9733 9883
= 9884 9744
= 9883 1
+ 9716 9686
+ 9715 9887
+ 9736 9692
+ 9735 9889
= 9890 9746
+ 9736 1
+ 1 9736
= 9892 9893
spec 15 9716 2381
spec 9894 9686 9895
refl 9888
law 9897
subst 9891 9887 9717 9896 9898
+ 9736 9746
+ 9735 9892
= 9900 9901
* 226 763
+ 9903 8
+ 9903 1
+ 5 9905
= 9904 9906
all 9907
spec 34 9716 2381
spec 9908 9715 9909
spec 9902 9686 9910
subst 9886 9888 9718 9899 9911
refl 9882
law 9913
subst 9885 9881 9718 9912 9914
+ 9736 9744
+ 9733 9892
= 9916 9917
spec 9908 57 9909
spec 9918 9874 9919
subst 9880 9882 9719 9915 9920
* 9697 1
+ 9686 9922
+ 9716 9923
+ 9736 9705
= 9925 9892
= 9705 1
+ 57 9715
+ 9686 9928
+ 9733 9735
+ 9692 9930
= 9931 1
+ 9686 9715
+ 57 9933
+ 9692 9735
+ 9733 9935
= 9936 9744
= 9748 9826
spec 15 9686 2381
spec 9938 9715 9939
refl 9934
law 9941
subst 9937 9933 9874 9940 9942
+ 9692 9744
= 9944 9763
spec 9755 57 9756
spec 9945 9715 9946
subst 9932 9934 9875 9943 9947
= 9705 9748
= 9704 1
* 9724 1
* 9726 5
= 9952 1
+ 52 9786
+ 62 9788
= 9955 1
+ 57 9786
+ 9733 9788
= 9958 9744
refl 9957
law 9960
subst 9959 9786 9715 9804 9961
+ 1 9788
= 9955 9963
refl 9954
law 9965
subst 9964 52 57 9831 9966
subst 9956 9957 9928 9962 9967
spec 9849 1 9855
subst 9953 9954 9928 9968 9969
= 9704 57
refl 9922
law 9972
subst 9971 9697 9724 9867 9973
subst 9950 9951 9928 9970 9974
refl 9923
law 9976
subst 9949 9922 9928 9975 9977
subst 9927 9929 9875 9948 9978
refl 9924
law 9980
subst 9926 9923 9875 9979 9981
+ 1 9705
= 9706 9983
+ 9674 9923
refl 9985
law 9986
subst 9984 9674 9716 9798 9987
subst 9714 9924 9876 9982 9988
subst 9714 9876 9719 9921 9989
subst 9714 9719 9720 9873 9990
subst 9708 100 17 9713 9991
subst 9696 9697 114 9703 9992
mp 9690 9691 9993
intro 9994
mp 9685 2381 9995
intro 9996
gen 9997
mp 103 2381 9998
intro 9999
dne 10000
mp 9679 2381 10001
intro 10002
gen 10003
mp 118 2381 10004
intro 10005
dne 10006
intro 10007
intro 10008
gen 10009
gen 10010
gen 10011
gen 10012
mp 145 9673 10013
intro 10014
+ 1588 1
= 10016 120
imp 10017 76
all 10018
imp 10019 76
+ 249 114
+ 10021 1
= 10022 1588
imp 10023 76
all 10024
imp 10025 76
+ 1588 8
= 10027 120
spec 10024 8 2381
+ 10021 18
= 10030 4178
+ 9698 1
= 10030 10032
= 10030 1
+ 99 226
+ 5 10035
+ 1 10036
+ 9697 100
+ 9698 4118
= 1 10039
= 10039 1
+ 9724 4178
+ 9726 9727
= 10043 1
+ 1 10035
+ 5 10045
spec 9553 1 9554
spec 32 10035 10047
+ 226 4178
+ 5 10049
+ 249 9727
+ 17 10051
= 10052 25
= 10051 1
+ 1 1588
+ 5 10021
= 10056 8
spec 4109 99 4110
refl 10055
law 10059
subst 10057 1588 10035 10058 10060
+ 249 8
+ 5 255
= 10062 10063
spec 4170 1 4171
spec 10064 99 10065
subst 10054 10055 10045 10061 10066
refl 10050
law 10068
subst 10053 10049 10045 10067 10069
+ 9726 1
+ 17 255
= 10071 10072
+ 122 1
= 10074 9550
all 10075
spec 23 5 2381
spec 10076 226 10077
spec 10073 4178 10078
subst 10044 10050 10046 10070 10079
subst 10044 10046 10037 10048 10080
+ 9724 100
+ 9726 4118
= 10083 10071
refl 10082
law 10085
subst 10084 100 4178 9237 10086
+ 1 4118
= 10039 10088
refl 10038
law 10090
subst 10089 9697 9724 9867 10091
subst 10041 10082 10042 10087 10092
subst 10041 10042 10037 10081 10093
subst 10040 10038 10037 10094 10091
+ 10035 13
+ 114 249
+ 10097 4832
= 10098 1
+ 1 9724
+ 99 10100
+ 5 9726
+ 114 10102
= 10103 1
+ 99 9724
+ 1 10105
+ 114 9726
+ 5 10107
= 10108 8
+ 114 25
+ 17 115
= 10110 10111
spec 9247 5 9248
spec 10112 226 10113
refl 10106
law 10115
subst 10109 10105 10036 10114 10116
spec 9247 1 9248
spec 4098 9724 10118
subst 10104 10106 10037 10117 10119
+ 226 13
+ 99 10121
+ 249 4832
+ 114 10123
= 10124 115
= 10123 1
+ 1 9697
+ 5 9698
= 10128 8
refl 10127
law 10130
subst 10129 9697 9724 9867 10131
spec 10064 5 10065
subst 10126 10127 10100 10132 10133
refl 10122
law 10135
subst 10125 10121 10100 10134 10136
+ 10097 1
+ 114 255
= 10138 10139
+ 9697 1
= 10141 9244
all 10142
spec 23 99 2381
spec 10143 226 10144
spec 10140 13 10145
subst 10099 10122 10101 10137 10146
subst 10099 10101 10037 10120 10147
+ 10035 8
+ 10097 18
= 10150 10138
refl 10149
law 10152
subst 10151 8 13 4873 10153
+ 1 18
= 10030 10155
refl 10027
law 10157
subst 10156 1588 10035 10058 10158
subst 10034 10149 10096 10154 10159
subst 10034 10096 10037 10148 10160
subst 10034 10037 10038 10095 10161
subst 10033 100 17 9713 10162
subst 10031 9697 114 9703 10163
mp 10028 10029 10164
intro 10165
mp 10026 2381 10166
intro 10167
gen 10168
mp 103 2381 10169
intro 10170
dne 10171
mp 10020 2381 10172
intro 10173
gen 10174
mp 118 2381 10175
intro 10176
dne 10177
intro 10178
intro 10179
gen 10180
gen 10181
gen 10182
gen 10183
mp 132 10015 10184
intro 10185
= 115 17
imp 10187 76
all 10188
imp 10189 76
= 1498 99
imp 10191 76
all 10192
imp 10193 76
= 4096 17
spec 10192 8 2381
+ 226 18
= 10197 1
= 10197 13
= 1 3861
refl 4118
law 10201
subst 10200 4118 99 2381 10202
subst 4902 99 4118 10203 5307
+ 1 9727
+ 3861 5
= 1 10206
= 10206 1
+ 9727 1
+ 4081 5
= 10210 1
+ 5 8593
spec 32 114 10047
+ 17 9697
= 10214 25
= 1498 8597
spec 15 114 2381
spec 10216 1 10217
refl 4097
law 10219
subst 10215 115 8593 10218 10220
+ 4081 1
+ 17 1498
= 10222 10223
spec 10076 114 10077
spec 10224 1 10225
subst 10211 4097 10212 10221 10226
subst 10211 10212 10205 10213 10227
= 10206 13
spec 10216 5 10217
refl 4119
law 10231
subst 10229 4118 9727 10230 10232
subst 10208 10209 10205 10228 10233
subst 10207 4119 10205 10234 10232
+ 114 13
+ 226 4832
= 10237 1
+ 5 3861
= 10239 8
refl 10088
law 10241
subst 10240 4118 9727 10230 10242
all 10064
spec 34 114 2381
spec 10244 1 10245
spec 9246 5 10246
subst 10238 10088 10205 10243 10247
= 10197 1498
refl 4096
law 10250
subst 10249 8 13 4873 10251
subst 10198 10236 10205 10248 10252
subst 10198 10205 4119 10235 10253
subst 10199 4118 99 10204 10254
subst 10198 100 17 9713 10255
mp 10195 10196 10256
intro 10257
mp 10194 2381 10258
intro 10259
gen 10260
mp 103 2381 10261
intro 10262
dne 10263
mp 10190 2381 10264
intro 10265
gen 10266
mp 103 2381 10267
intro 10268
dne 10269
intro 10270
intro 10271
gen 10272
gen 10273
gen 10274
mp 113 10186 10275
intro 10276
= 9262 1
spec 93 0 2381
= 4185 1
subst 10280 5 1 2381 9504
mp 10278 10279 10281
intro 10282
intro 10283
gen 10284
gen 10285
mp 98 10277 10286
intro 10287
= 9254 163
spec 87 191 2381
= 1 6
subst 10291 163 192 9276 9473
subst 9259 192 163 10292 9256
mp 10289 10290 10293
intro 10294
gen 10295
mp 90 10288 10296
intro 10297
spec 82 1 2381
spec 3 1 2381
mp 3 10299 10300
intro 10301
gen 10302
mp 85 10298 10303
intro 10304
= 9260 1
spec 77 0 2381
mp 10306 10307 9266
intro 10308
gen 10309
mp 80 10305 10310
intro 10311
* 4800 5
= 10313 1
* 1 18
* 5 4800
= 10316 1
+ 9828 57
+ 9686 9733
= 10319 1
+ 63 57
+ 135 9733
+ 135 1
= 10322 10323
spec 59 1 2381
spec 58 5 10325
refl 10321
law 10327
subst 10324 57 52 10326 10328
+ 1 9733
= 10319 10330
spec 58 17 10325
refl 10318
law 10333
subst 10331 9828 63 10332 10334
subst 10320 10321 70 10329 10335
* 5 100
+ 9686 52
= 10337 10338
spec 67 1 2381
spec 66 17 10340
spec 10339 5 10341
subst 10317 10318 70 10336 10342
* 4800 1
* 1 4800
= 10344 10345
spec 59 18 2381
spec 10346 1 10347
subst 10314 10315 70 10343 10348
gen 10349
gen 10350
gen 10351
mp 74 10312 10352
intro 10353
* 17 9484
* 17 163
+ 62 10356
= 10355 10357
imp 65 10358
all 10359
* 5 9260
* 5 0
+ 52 10362
= 10361 10363
ind 65
* 17 9262
= 10366 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 10370 10371
= 1 2390
mul0 5
law 10374
refl 10362
law 10376
subst 10373 10362 0 10375 10377
refl 10369
law 10379
subst 10372 0 10362 10378 10380
= 1 10370
add0 52
law 10383
subst 10382 10369 52 10384 10380
subst 10368 10369 10363 10381 10385
= 10366 63
refl 10361
law 10388
subst 10387 9260 1 9266 10389
subst 10367 52 10363 10386 10390
mp 10364 10365 10391
* 99 9498
= 10393 1
* 17 9
* 99 596
= 10396 1
+ 61 17
* 99 18
+ 10399 99
= 10400 1
+ 64 17
* 99 17
+ 10403 135
+ 10404 99
= 10405 1
+ 63 17
+ 62 10407
+ 135 99
+ 10403 10409
+ 10403 1
= 10410 10411
* 99 6
= 1 10413
mulS 17 1
law 10415
refl 10356
law 10417
subst 10414 10356 10407 10416 10418
refl 10408
law 10420
subst 10412 10407 10356 10419 10421
+ 10404 1
+ 10403 10323
= 10423 10424
* 114 99
+ 10426 5
+ 10427 1
+ 10426 8
= 10428 10429
all 10430
spec 23 62 2381
spec 10431 63 10432
spec 10425 17 10433
subst 10406 10408 10357 10422 10434
= 10400 4178
refl 10398
law 10437
subst 10436 61 64 2381 10438
subst 10401 10402 10357 10435 10439
mulS 17 8
law 10441
subst 10397 10398 10357 10440 10442
= 10393 2180
addS 5 1
law 10445
refl 10355
law 10447
subst 10444 9484 9 10446 10448
subst 10394 10395 10357 10443 10449
intro 10450
gen 10451
mp 10360 10392 10452
gen 10453
gen 10454
mp 68 10354 10455
intro 10456
* 5 163
* 163 5
= 10458 10459
imp 58 10460
all 10461
* 1 0
= 10463 48
ind 58
= 10362 1
* 0 5
= 1 10467
spec 49 1 2381
refl 48
law 10470
subst 10468 48 0 10469 10471
mul0 1
law 10473
subst 10466 0 48 10472 10474
mp 10464 10465 10475
* 17 6
= 10477 1
+ 52 5
+ 62 17
= 10480 1
+ 57 5
* 6 17
= 1 10483
spec 55 1 2381
spec 54 5 10485
refl 10459
law 10487
subst 10484 10459 10482 10486 10488
= 10480 42
refl 10479
law 10491
subst 10490 52 57 2381 10492
subst 10481 10482 10459 10489 10493
mulS 5 1
law 10495
subst 10478 10479 10459 10494 10496
intro 10497
gen 10498
mp 10462 10476 10499
gen 10500
mp 60 10457 10501
intro 10502
* 6 163
+ 10458 163
= 10504 10505
imp 54 10506
all 10507
* 163 0
+ 10463 0
= 10509 10510
ind 54
* 6 0
= 10513 1
= 0 1
+ 10362 0
= 1 10516
add0 10463
law 10518
refl 10510
law 10520
subst 10517 10510 10463 10519 10521
= 1 10362
refl 10463
law 10524
subst 10523 10463 0 10474 10525
subst 10515 10463 10510 10522 10526
mul0 163
law 10528
subst 10514 0 10510 10527 10529
mp 10511 10512 10530
* 146 6
= 10532 1
+ 51 6
+ 298 146
= 10535 1
+ 53 6
+ 62 5
+ 10538 146
= 10539 1
+ 53 5
s 10541
+ 10538 17
s 10543
= 10544 1
+ 10479 1
s 10546
+ 10480 5
s 10548
= 10549 1
+ 10479 163
+ 10480 6
= 10552 9486
= 1 10477
refl 10458
law 10555
subst 10554 10458 10479 10496 10556
refl 10551
law 10558
subst 10553 10479 10458 10557 10559
= 1 10552
addS 10479 1
law 10562
subst 10561 10551 10547 10563 10559
subst 10550 10551 10505 10560 10564
= 10544 163
+ 10538 1
+ 10371 5
= 10567 10568
+ 10403 5
+ 10570 1
+ 10411 5
= 10571 10572
all 10573
spec 29 52 2381
spec 10574 1 10575
spec 10569 5 10576
refl 10542
law 10578
subst 10566 10541 10546 10577 10579
subst 10545 10547 10505 10565 10580
addS 53 5
law 10582
subst 10540 10542 10505 10581 10583
= 10535 9490
refl 10534
law 10586
subst 10585 51 53 2381 10587
subst 10536 10537 10505 10584 10588
mulS 6 1
law 10590
subst 10533 10534 10505 10589 10591
intro 10592
gen 10593
mp 10508 10531 10594
gen 10595
mp 56 10503 10596
intro 10597
* 0 163
= 10599 0
imp 49 10600
all 10601
* 0 0
= 10603 0
ind 49
mul0 0
law 10606
mp 10604 10605 10607
* 0 6
= 10609 1
+ 48 0
+ 10467 0
= 10612 1
add0 48
law 10614
subst 10613 48 0 2381 10615
mulS 0 1
law 10617
subst 10610 10611 0 10616 10618
intro 10619
gen 10620
mp 10602 10608 10621
mp 50 10598 10622
intro 10623
= 100 25
imp 10625 8590
= 115 8
= 114 5
imp 10627 10628
all 10629
spec 40 17 2381
spec 10630 5 10631
spec 10626 1 10632
= 122 1
= 9596 1
spec 14 5 9255
subst 10635 13 8 10636 2381
subst 10634 42 8 10637 9636
mp 36 10633 10638
intro 10639
gen 10640
gen 10641
gen 10642
mp 47 10624 10643
intro 10644
+ 17 163
= 10646 9484
imp 10647 37
imp 38 10648
all 10649
= 9262 9260
imp 10651 91
ind 38
subst 10280 9260 1 9266 2381
subst 460 9262 1 10654 9507
intro 10655
mp 10652 10653 10656
= 9591 9
inj 25 8
law 10659
+ 99 6
= 10661 1
subst 10662 9484 9 10446 2381
= 1 10661
addS 17 1
law 10665
refl 10646
law 10667
subst 10664 10646 9591 10666 10668
subst 9594 10646 9 10663 10669
mp 10658 10660 10670
mp 36 2381 10671
intro 10672
intro 10673
gen 10674
mp 10650 10657 10675
gen 10676
gen 10677
mp 41 10645 10678
intro 10679
+ 99 18
= 10681 1
+ 4800 5
= 10683 1
+ 4832 1
+ 17 99
+ 10686 1
+ 17 100
= 10687 10688
spec 10076 17 10077
spec 10689 1 10690
= 10683 13
spec 4179 5 4180
refl 19
law 10694
subst 10692 18 4832 10693 10695
subst 10684 10685 31 10691 10696
= 1 10683
+ 4800 1
+ 99 25
= 10699 10700
spec 4121 5 4122
spec 10701 1 10702
subst 10698 19 20 10703 10695
subst 10682 19 31 10697 10704
gen 10705
gen 10706
gen 10707
mp 35 10680 10708
intro 10709
+ 17 13
+ 122 17
= 1 10712
spec 4121 1 4122
spec 10075 5 10714
refl 26
law 10716
subst 10713 26 10711 10715 10717
= 10681 100
refl 20
law 10720
subst 10719 8 13 4873 10721
subst 10682 10711 26 10718 10722
subst 10684 20 26 10723 10703
gen 10724
gen 10725
gen 10726
mp 30 10710 10727
intro 10728
+ 18 163
+ 17 9484
= 10730 10731
imp 21 10732
all 10733
+ 8 0
+ 5 9260
= 10735 10736
ind 21
+ 18 0
= 10739 1
= 18 25
= 1 9262
refl 9260
law 10743
subst 10742 9260 1 9266 10744
subst 10741 1 9260 10745 4820
add0 8
law 10747
subst 10740 8 10736 10746 10748
mp 10737 10738 10749
+ 4800 6
= 10751 1
s 19
s 10683
= 10754 1
s 20
s 10681
= 10757 1
+ 17 9
+ 99 596
= 10760 100
= 1 9498
subst 10762 9484 9 10446 9560
refl 10759
law 10764
subst 10761 9 9484 10763 10765
= 1 10760
addS 17 8
law 10768
subst 10767 10759 10756 10769 10765
subst 10758 10759 10731 10766 10770
= 10754 163
refl 10753
law 10773
subst 10772 19 20 2381 10774
subst 10755 10756 10731 10771 10775
addS 18 1
law 10777
subst 10752 10753 10731 10776 10778
intro 10779
gen 10780
mp 10734 10750 10781
gen 10782
gen 10783
mp 24 10729 10784
intro 10785
+ 163 5
= 9484 10787
imp 14 10788
all 10789
= 9260 2
ind 14
+ 0 5
= 1 10793
refl 2
law 10795
subst 10794 2 1 10300 10796
subst 10278 1 2 10797 9266
mp 10791 10792 10798
= 596 1
s 13
+ 6 17
= 1 10802
spec 11 1 2381
spec 10 5 10804
refl 10787
law 10806
subst 10803 10787 10801 10805 10807
= 596 163
refl 9
law 10810
subst 10809 8 13 2381 10811
subst 10800 10801 10787 10808 10812
subst 9499 9 10787 10813 10446
intro 10814
gen 10815
mp 10790 10799 10816
gen 10817
mp 16 10786 10818
intro 10819
+ 6 163
s 9484
= 10821 10822
imp 10 10823
all 10824
+ 163 0
= 10826 9261
ind 10
+ 6 0
= 10829 1
subst 9448 1 9260 10745 9473
add0 163
law 10832
subst 10830 163 9261 10831 10833
mp 10827 10828 10834
+ 146 6
= 10836 1
s 7
s 9500
= 10839 1
s 9
s 596
= 10842 163
refl 10841
law 10844
subst 10843 9 9484 10763 10845
= 10839 163
refl 10838
law 10848
subst 10847 7 9 2381 10849
subst 10840 10841 10822 10846 10850
addS 6 1
law 10852
subst 10837 10838 10822 10851 10853
intro 10854
gen 10855
mp 10825 10835 10856
gen 10857
mp 12 10820 10858
intro 10859
+ 0 163
= 10861 163
imp 3 10862
all 10863
+ 0 0
= 10865 0
ind 3
add0 0
law 10868
mp 10866 10867 10869
+ 0 6
= 10871 1
s 2
s 10793
= 10874 163
refl 10873
law 10876
subst 10875 2 1 2381 10877
addS 0 1
law 10879
subst 10872 10873 163 10878 10880
intro 10881
gen 10882
mp 10864 10870 10883
mp 4 10860 10884"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∀ n7 : Nat, ((n1 = (n7 + n7)) → False)) → False) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n4) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ n0) + n10) = (n1 + n2)) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, ((((n1 + n2) + n10) = n0) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((n1 + n2) + n10) = n0) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (n1 + n2)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (n1 + n2)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (n1 + n2)) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n10 : Nat, (((n1 + n2) = (n10 + n10)) → False)) → False) → False) → (n7 = n9)) → ((((∀ n10 : Nat, (((n1 + n2) = (n10 + n10)) → False)) → False) → (n7 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ (n1 + n2)) + n9) = n1) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = (n1 + n2)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = (n1 + n2)) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (n1 + n2)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n5 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n3) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((n2 = (n8 + n8)) → False)) → False) → (n6 = n7)) → (((((∀ n8 : Nat, ((n2 = (n8 + n8)) → False)) → False) → False) → (n6 = 0)) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n4 * n6)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((∀ n11 : Nat, ((((((((∀ n12 : Nat, ((((Nat.succ n0) + n12) = n6) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n6 + n12) = n0) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n6 + n12) = n0) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n0) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n12 : Nat, ((n6 = (n12 + n12)) → False)) → False) → False) → (n9 = n11)) → ((((∀ n12 : Nat, ((n6 = (n12 + n12)) → False)) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n1) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n1 + n11) = n6) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n1 + n11) = n6) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n8 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∀ n4 : Nat, ((n1 = (n4 + n4)) → False)) → False) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n1 + n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + n4)) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (n1 + n4)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, ((((((((∀ n15 : Nat, ((((Nat.succ n0) + n15) = n9) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n9 + n15) = n0) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n9 + n15) = n0) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n0) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n0) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n9) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n9) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n9) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n15 : Nat, ((n9 = (n15 + n15)) → False)) → False) → False) → (n12 = n14)) → ((((∀ n15 : Nat, ((n9 = (n15 + n15)) → False)) → False) → (n12 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n1) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n1 + n14) = n9) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n1 + n14) = n9) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n1) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n1) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n9) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n9 + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n9 + n13) = n2) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n9) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n13 : Nat, ((n9 = (n13 + n13)) → False)) → False) → (n11 = n12)) → (((((∀ n13 : Nat, ((n9 = (n13 + n13)) → False)) → False) → False) → (n11 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n3 * n6)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (n1 = (n7 + n7))) → False) → ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n3 = 0))) → ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n4) = n8))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ n0) + n10) = (n1 + n2))) → (n9 = 0)) ∧ ((∃ n10 : Nat, (((n1 + n2) + n10) = n0)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((n1 + n2) + n10) = n0) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (n1 + n2))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (n1 + n2)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (n1 + n2)) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ ((((∃ n10 : Nat, ((n1 + n2) = (n10 + n10))) → False) → (n7 = n9)) ∧ ((∃ n10 : Nat, ((n1 + n2) = (n10 + n10))) → (n7 = 0))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (n1 + n2)) + n9) = n1)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = (n1 + n2))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = (n1 + n2)) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (n1 + n2))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n5 = (n7 * n8)))))) → ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n8) = n3) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (((∃ n8 : Nat, (n2 = (n8 + n8))) → (n6 = n7)) ∧ (((∃ n8 : Nat, (n2 = (n8 + n8))) → False) → (n6 = 0))))) → (n5 = (n4 * n6)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, ((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ n0) + n12) = n6)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n6 + n12) = n0)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n6 + n12) = n0) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n0)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ ((((∃ n12 : Nat, (n6 = (n12 + n12))) → False) → (n9 = n11)) ∧ ((∃ n12 : Nat, (n6 = (n12 + n12))) → (n9 = 0))))) ∧ ((((∃ n11 : Nat, (((Nat.succ n6) + n11) = n1)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n1 + n11) = n6)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n1 + n11) = n6) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (n8 = (n9 * n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (n3 = 0))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (n1 = (n4 + n4))) → False) → ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = 0))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n1 + n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + n4)) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (n1 + n4))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((((∃ n15 : Nat, (((Nat.succ n0) + n15) = n9)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n9 + n15) = n0)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n9 + n15) = n0) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n0)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n0) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n9)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n9) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n9) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) ∧ ((((∃ n15 : Nat, (n9 = (n15 + n15))) → False) → (n12 = n14)) ∧ ((∃ n15 : Nat, (n9 = (n15 + n15))) → (n12 = 0))))) ∧ ((((∃ n14 : Nat, (((Nat.succ n9) + n14) = n1)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n1 + n14) = n9)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n1 + n14) = n9) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n1)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n1) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n4)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ n2) + n13) = n9)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n9 + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n9 + n13) = n2) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n9)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (((∃ n13 : Nat, (n9 = (n13 + n13))) → (n11 = n12)) ∧ (((∃ n13 : Nat, (n9 = (n13 + n13))) → False) → (n11 = 0))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → (n5 = (n3 * n6)))))))))))))))) :=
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
