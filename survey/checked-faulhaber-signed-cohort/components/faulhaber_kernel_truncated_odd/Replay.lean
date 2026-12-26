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
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n8
v n3
+ 18 19
v n10
= 20 21
s 10
s 23
+ 24 2
v n1
* 23 26
s 27
= 25 28
imp 29 6
all 30
imp 31 6
v n2
* 2 28
+ 34 23
= 33 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 32 40
imp 41 6
s 33
+ 43 2
v n15
= 44 45
imp 46 6
all 47
imp 48 6
s 26
+ 50 2
* 43 19
s 52
= 51 53
imp 54 6
all 55
imp 56 6
v n4
* 2 53
+ 59 26
= 58 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 57 65
imp 66 6
* 43 26
s 68
+ 69 2
s 43
* 71 19
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 2 73
+ 78 68
= 58 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 67 86
imp 49 87
all 88
all 89
s 4
+ 91 2
v n13
s 93
* 94 26
s 95
= 92 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 4
= 33 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 90 110
imp 111 6
imp 112 6
imp 42 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
= 44 93
imp 122 6
all 123
imp 124 6
imp 125 87
all 126
all 127
s 58
+ 129 2
v n11
s 131
* 132 26
s 133
= 130 134
imp 135 6
all 136
imp 137 6
* 2 134
+ 139 58
= 33 140
imp 141 6
all 142
imp 143 6
imp 144 6
imp 138 145
imp 146 6
imp 147 6
imp 128 148
imp 149 6
imp 150 6
imp 42 151
imp 152 6
imp 153 6
all 154
imp 155 6
imp 156 6
all 157
imp 158 6
= 44 18
imp 160 6
all 161
imp 162 6
imp 163 87
all 164
all 165
s 19
+ 167 2
v n6
s 169
* 170 26
s 171
= 168 172
imp 173 6
all 174
imp 175 6
* 2 172
+ 177 19
= 33 178
imp 179 6
all 180
imp 181 6
imp 182 6
imp 176 183
imp 184 6
imp 185 6
imp 166 186
imp 187 6
imp 188 6
imp 42 189
imp 190 6
imp 191 6
all 192
imp 193 6
imp 194 6
all 195
imp 196 6
* 26 2
* 198 58
= 199 33
imp 200 6
imp 197 201
imp 202 6
imp 203 6
imp 159 204
imp 205 6
imp 206 6
imp 121 207
imp 208 6
imp 209 6
imp 22 210
imp 211 6
imp 212 6
all 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 17 224
imp 225 6
imp 12 226
imp 227 6
+ 2 2
= 4 229
imp 230 6
all 231
imp 232 6
= 33 2
imp 233 234
imp 233 6
= 33 10
imp 236 237
imp 238 6
imp 235 239
imp 240 6
imp 241 6
imp 228 242
imp 243 6
imp 244 6
all 245
imp 246 6
= 130 4
imp 248 6
all 249
imp 250 6
imp 251 11
= 13 58
imp 253 6
all 254
imp 255 6
= 20 0
v n12
= 44 258
imp 259 6
all 260
imp 261 6
imp 262 87
all 263
all 264
s 21
* 266 26
s 267
= 92 268
imp 269 6
all 270
imp 271 6
* 2 268
+ 273 4
= 33 274
imp 275 6
all 276
imp 277 6
imp 278 6
imp 272 279
imp 280 6
imp 281 6
imp 265 282
imp 283 6
imp 284 6
imp 42 285
imp 286 6
imp 287 6
all 288
imp 289 6
imp 290 6
all 291
imp 292 6
imp 293 207
imp 294 6
imp 295 6
imp 257 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 256 310
imp 311 6
imp 252 312
imp 313 6
= 33 198
imp 315 6
imp 314 316
imp 317 6
imp 318 6
imp 247 319
imp 320 6
imp 321 6
all 322
imp 323 6
imp 324 6
all 325
imp 326 6
imp 327 6
all 328
imp 329 6
all 330
all 331
all 332
imp 236 234
imp 233 237
imp 335 6
imp 334 336
imp 337 6
imp 338 6
imp 228 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 344 319
imp 345 6
imp 346 6
all 347
imp 348 6
imp 349 6
all 350
imp 351 6
imp 352 6
all 353
imp 354 6
all 355
all 356
all 357
= 58 229
imp 359 6
all 360
imp 361 6
imp 362 6
= 130 19
imp 364 6
all 365
imp 366 6
imp 367 11
+ 19 2
= 369 58
imp 370 6
all 371
imp 372 6
+ 169 19
= 374 0
= 44 131
imp 376 6
all 377
imp 378 6
imp 379 87
all 380
all 381
v n9
s 383
* 384 26
s 385
= 130 386
imp 387 6
all 388
imp 389 6
* 2 386
+ 391 58
= 33 392
imp 393 6
all 394
imp 395 6
imp 396 6
imp 390 397
imp 398 6
imp 399 6
imp 382 400
imp 401 6
imp 402 6
imp 42 403
imp 404 6
imp 405 6
all 406
imp 407 6
imp 408 6
all 409
imp 410 6
imp 411 204
imp 412 6
imp 413 6
imp 293 414
imp 415 6
imp 416 6
imp 375 417
imp 418 6
imp 419 6
all 420
imp 421 6
imp 422 6
all 423
imp 424 6
imp 425 6
all 426
imp 427 6
imp 428 6
all 429
imp 430 6
imp 373 431
imp 432 6
imp 368 433
imp 434 6
= 3 0
imp 436 6
all 437
imp 438 6
imp 439 11
+ 0 2
= 441 0
imp 442 6
all 443
imp 444 6
+ 21 19
= 446 21
= 130 96
imp 448 6
all 449
imp 450 6
+ 101 58
= 33 452
imp 453 6
all 454
imp 455 6
imp 456 6
imp 451 457
imp 458 6
imp 459 6
imp 90 460
imp 461 6
imp 462 6
imp 42 463
imp 464 6
imp 465 6
all 466
imp 467 6
imp 468 6
all 469
imp 470 6
imp 471 204
imp 472 6
imp 473 6
imp 121 474
imp 475 6
imp 476 6
imp 447 477
imp 478 6
imp 479 6
all 480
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
imp 445 491
imp 492 6
imp 440 493
imp 494 6
= 0 229
imp 496 6
all 497
imp 498 6
imp 499 234
imp 499 6
imp 501 237
imp 502 6
imp 500 503
imp 504 6
imp 505 6
imp 495 506
imp 507 6
imp 508 6
all 509
imp 510 6
+ 170 2
= 512 4
imp 513 6
all 514
imp 515 6
imp 516 11
= 13 169
imp 518 6
all 519
imp 520 6
= 20 383
v n14
= 44 523
imp 524 6
all 525
imp 526 6
imp 527 87
all 528
all 529
s 258
* 531 26
s 532
= 92 533
imp 534 6
all 535
imp 536 6
* 2 533
+ 538 4
= 33 539
imp 540 6
all 541
imp 542 6
imp 543 6
imp 537 544
imp 545 6
imp 546 6
imp 530 547
imp 548 6
imp 549 6
imp 42 550
imp 551 6
imp 552 6
all 553
imp 554 6
imp 555 6
all 556
imp 557 6
imp 558 207
imp 559 6
imp 560 6
imp 522 561
imp 562 6
imp 563 6
all 564
imp 565 6
imp 566 6
all 567
imp 568 6
imp 569 6
all 570
imp 571 6
imp 572 6
all 573
imp 574 6
imp 521 575
imp 576 6
imp 517 577
imp 578 6
= 19 198
imp 580 6
imp 579 581
imp 582 6
imp 583 6
imp 511 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 6
all 590
imp 591 6
= 26 10
imp 592 593
imp 435 594
imp 363 595
all 596
all 597
all 598
all 599
= 168 58
imp 601 6
all 602
imp 603 6
+ 23 2
= 605 28
imp 606 6
all 607
imp 608 6
+ 34 10
= 33 610
imp 611 6
all 612
imp 613 6
imp 614 6
imp 609 615
imp 616 6
s 170
* 618 26
s 619
= 130 620
imp 621 6
all 622
imp 623 6
* 2 620
+ 625 58
= 33 626
imp 627 6
all 628
imp 629 6
imp 630 6
imp 624 631
imp 632 6
= 51 1
imp 634 6
all 635
imp 636 6
* 167 58
s 638
= 44 639
imp 640 6
all 641
imp 642 6
* 2 639
+ 644 33
= 4 645
imp 646 6
all 647
imp 648 6
imp 649 6
imp 643 650
imp 651 6
+ 531 2
= 653 169
imp 654 6
all 655
imp 656 6
imp 657 11
+ 169 2
= 659 258
imp 660 6
all 661
imp 662 6
+ 383 19
= 664 45
v n20
= 44 666
imp 667 6
all 668
imp 669 6
imp 670 87
all 671
all 672
v n18
s 674
* 675 26
s 676
= 92 677
imp 678 6
all 679
imp 680 6
* 2 677
+ 682 4
= 33 683
imp 684 6
all 685
imp 686 6
imp 687 6
imp 681 688
imp 689 6
imp 690 6
imp 673 691
imp 692 6
imp 693 6
imp 42 694
imp 695 6
imp 696 6
all 697
imp 698 6
imp 699 6
all 700
imp 701 6
= 130 533
imp 703 6
all 704
imp 705 6
+ 538 58
= 33 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 706 712
imp 713 6
imp 714 6
imp 530 715
imp 716 6
imp 717 6
imp 42 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
imp 726 204
imp 727 6
imp 728 6
imp 702 729
imp 730 6
imp 731 6
imp 665 732
imp 733 6
imp 734 6
all 735
imp 736 6
imp 737 6
all 738
imp 739 6
imp 740 6
all 741
imp 742 6
imp 743 6
all 744
imp 745 6
imp 663 746
imp 747 6
imp 658 748
imp 749 6
= 169 229
imp 751 6
all 752
imp 753 6
imp 754 234
imp 754 6
imp 756 237
imp 757 6
imp 755 758
imp 759 6
imp 760 6
imp 750 761
imp 762 6
imp 763 6
all 764
imp 765 6
= 92 21
imp 767 6
all 768
imp 769 6
imp 770 11
+ 21 2
= 772 4
imp 773 6
all 774
imp 775 6
+ 93 19
= 777 18
= 92 134
imp 779 6
all 780
imp 781 6
+ 139 4
= 33 783
imp 784 6
all 785
imp 786 6
imp 787 6
imp 782 788
imp 789 6
imp 790 6
imp 128 791
imp 792 6
imp 793 6
imp 42 794
imp 795 6
imp 796 6
all 797
imp 798 6
imp 799 6
all 800
imp 801 6
= 44 674
imp 803 6
all 804
imp 805 6
imp 806 87
all 807
all 808
v n16
s 810
* 811 26
s 812
= 130 813
imp 814 6
all 815
imp 816 6
* 2 813
+ 818 58
= 33 819
imp 820 6
all 821
imp 822 6
imp 823 6
imp 817 824
imp 825 6
imp 826 6
imp 809 827
imp 828 6
imp 829 6
imp 42 830
imp 831 6
imp 832 6
all 833
imp 834 6
imp 835 6
all 836
imp 837 6
imp 838 204
imp 839 6
imp 840 6
imp 802 841
imp 842 6
imp 843 6
imp 778 844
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
imp 855 6
all 856
imp 857 6
imp 776 858
imp 859 6
imp 771 860
imp 861 6
imp 862 316
imp 863 6
imp 864 6
imp 766 865
imp 866 6
imp 867 6
all 868
imp 869 6
imp 870 6
all 871
imp 872 6
+ 33 26
s 874
+ 875 2
s 167
* 877 58
s 878
= 876 879
imp 880 6
all 881
imp 882 6
* 2 879
+ 884 874
= 4 885
imp 886 6
all 887
imp 888 6
imp 889 6
imp 883 890
imp 891 6
imp 892 6
imp 873 893
imp 894 6
imp 895 6
imp 652 896
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 637 904
all 905
imp 906 6
imp 633 907
imp 908 6
imp 909 6
imp 617 910
imp 911 6
imp 912 6
all 913
imp 914 6
imp 915 6
all 916
imp 917 6
= 168 620
imp 919 6
all 920
imp 921 6
+ 625 19
= 33 923
imp 924 6
all 925
imp 926 6
imp 927 6
imp 922 928
imp 929 6
imp 756 234
imp 754 237
imp 932 6
imp 931 933
imp 934 6
imp 935 6
imp 750 936
imp 937 6
imp 938 6
all 939
imp 940 6
imp 941 865
imp 942 6
imp 943 6
all 944
imp 945 6
imp 946 6
all 947
imp 948 6
imp 949 893
imp 950 6
imp 951 6
imp 652 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 637 960
all 961
imp 962 6
imp 930 963
imp 964 6
imp 965 6
imp 617 966
imp 967 6
imp 968 6
all 969
imp 970 6
imp 971 6
all 972
imp 973 6
= 26 2
imp 974 975
imp 918 976
imp 604 977
all 978
all 979
all 980
all 981
* 91 26
s 983
= 130 984
imp 985 6
all 986
imp 987 6
* 2 984
+ 989 58
= 33 990
imp 991 6
all 992
imp 993 6
imp 994 6
imp 988 995
imp 996 6
= 51 169
imp 998 6
all 999
imp 1000 6
+ 94 2
= 1002 169
imp 1003 6
all 1004
imp 1005 6
imp 1006 11
= 659 93
imp 1008 6
all 1009
imp 1010 6
= 664 810
v n21
= 44 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 87
all 1018
all 1019
v n19
s 1021
* 1022 26
s 1023
= 92 1024
imp 1025 6
all 1026
imp 1027 6
* 2 1024
+ 1029 4
= 33 1030
imp 1031 6
all 1032
imp 1033 6
imp 1034 6
imp 1028 1035
imp 1036 6
imp 1037 6
imp 1020 1038
imp 1039 6
imp 1040 6
imp 42 1041
imp 1042 6
imp 1043 6
all 1044
imp 1045 6
imp 1046 6
all 1047
imp 1048 6
imp 1049 729
imp 1050 6
imp 1051 6
imp 1012 1052
imp 1053 6
imp 1054 6
all 1055
imp 1056 6
imp 1057 6
all 1058
imp 1059 6
imp 1060 6
all 1061
imp 1062 6
imp 1063 6
all 1064
imp 1065 6
imp 1011 1066
imp 1067 6
imp 1007 1068
imp 1069 6
imp 1070 761
imp 1071 6
imp 1072 6
all 1073
imp 1074 6
= 92 131
imp 1076 6
all 1077
imp 1078 6
imp 1079 11
+ 131 2
= 1081 4
imp 1082 6
all 1083
imp 1084 6
+ 523 19
= 1086 18
= 44 1021
imp 1088 6
all 1089
imp 1090 6
imp 1091 87
all 1092
all 1093
v n17
s 1095
* 1096 26
s 1097
= 130 1098
imp 1099 6
all 1100
imp 1101 6
* 2 1098
+ 1103 58
= 33 1104
imp 1105 6
all 1106
imp 1107 6
imp 1108 6
imp 1102 1109
imp 1110 6
imp 1111 6
imp 1094 1112
imp 1113 6
imp 1114 6
imp 42 1115
imp 1116 6
imp 1117 6
all 1118
imp 1119 6
imp 1120 6
all 1121
imp 1122 6
imp 1123 204
imp 1124 6
imp 1125 6
imp 802 1126
imp 1127 6
imp 1128 6
imp 1087 1129
imp 1130 6
imp 1131 6
all 1132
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
imp 1085 1143
imp 1144 6
imp 1080 1145
imp 1146 6
imp 1147 316
imp 1148 6
imp 1149 6
imp 1075 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 893
imp 1159 6
imp 1160 6
imp 652 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 6
all 1167
imp 1168 6
imp 1001 1169
all 1170
imp 1171 6
imp 997 1172
imp 1173 6
imp 1174 6
imp 617 1175
imp 1176 6
imp 1177 6
all 1178
imp 1179 6
imp 1180 6
all 1181
imp 1182 6
s 18
+ 1184 2
= 1185 169
imp 1186 6
all 1187
imp 1188 6
imp 1189 11
= 659 18
imp 1191 6
all 1192
imp 1193 6
= 664 131
= 44 810
imp 1196 6
all 1197
imp 1198 6
imp 1199 87
all 1200
all 1201
s 523
* 1203 26
s 1204
= 92 1205
imp 1206 6
all 1207
imp 1208 6
* 2 1205
+ 1210 4
= 33 1211
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
imp 1209 1216
imp 1217 6
imp 1218 6
imp 1202 1219
imp 1220 6
imp 1221 6
imp 42 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1230 729
imp 1231 6
imp 1232 6
imp 1195 1233
imp 1234 6
imp 1235 6
all 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
imp 1244 6
all 1245
imp 1246 6
imp 1194 1247
imp 1248 6
imp 1190 1249
imp 1250 6
imp 1251 761
imp 1252 6
imp 1253 6
all 1254
imp 1255 6
= 92 169
imp 1257 6
all 1258
imp 1259 6
imp 1260 11
= 659 4
imp 1262 6
all 1263
imp 1264 6
= 664 18
imp 802 729
imp 1267 6
imp 1268 6
imp 1266 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
imp 1277 6
all 1278
imp 1279 6
imp 1280 6
all 1281
imp 1282 6
imp 1265 1283
imp 1284 6
imp 1261 1285
imp 1286 6
imp 1287 316
imp 1288 6
imp 1289 6
imp 1256 1290
imp 1291 6
imp 1292 6
all 1293
imp 1294 6
imp 1295 6
all 1296
imp 1297 6
+ 58 19
s 1299
+ 1300 2
s 91
* 1302 26
s 1303
= 1301 1304
imp 1305 6
all 1306
imp 1307 6
* 2 1304
+ 1309 1299
= 33 1310
imp 1311 6
all 1312
imp 1313 6
imp 1314 6
imp 1308 1315
imp 1316 6
= 51 170
imp 1318 6
all 1319
imp 1320 6
imp 1321 1169
all 1322
imp 1323 6
imp 1317 1324
imp 1325 6
imp 1326 6
imp 617 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 1298 1335
imp 1183 1336
all 1337
all 1338
all 1339
all 1340
all 1341
imp 1070 936
imp 1343 6
imp 1344 6
all 1345
imp 1346 6
imp 1347 1150
imp 1348 6
imp 1349 6
all 1350
imp 1351 6
imp 1352 6
all 1353
imp 1354 6
imp 1355 893
imp 1356 6
imp 1357 6
imp 652 1358
imp 1359 6
imp 1360 6
all 1361
imp 1362 6
imp 1363 6
all 1364
imp 1365 6
imp 1001 1366
all 1367
imp 1368 6
imp 997 1369
imp 1370 6
imp 1371 6
imp 617 1372
imp 1373 6
imp 1374 6
all 1375
imp 1376 6
imp 1377 6
all 1378
imp 1379 6
imp 1251 936
imp 1381 6
imp 1382 6
all 1383
imp 1384 6
imp 1385 1290
imp 1386 6
imp 1387 6
all 1388
imp 1389 6
imp 1390 6
all 1391
imp 1392 6
imp 1321 1366
all 1394
imp 1395 6
imp 1317 1396
imp 1397 6
imp 1398 6
imp 617 1399
imp 1400 6
imp 1401 6
all 1402
imp 1403 6
imp 1404 6
all 1405
imp 1406 6
imp 1393 1407
imp 1380 1408
all 1409
all 1410
all 1411
all 1412
all 1413
imp 501 234
imp 499 237
imp 1416 6
imp 1415 1417
imp 1418 6
imp 1419 6
imp 495 1420
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1425 584
imp 1426 6
imp 1427 6
all 1428
imp 1429 6
imp 1430 6
all 1431
imp 1432 6
imp 1433 975
imp 435 1434
imp 363 1435
all 1436
all 1437
all 1438
all 1439
= 92 58
imp 1441 6
all 1442
imp 1443 6
imp 1444 237
+ 58 2
= 1446 4
imp 1447 6
all 1448
imp 1449 6
+ 0 19
= 1451 18
= 130 268
imp 1453 6
all 1454
imp 1455 6
+ 273 58
= 33 1457
imp 1458 6
all 1459
imp 1460 6
imp 1461 6
imp 1456 1462
imp 1463 6
imp 1464 6
imp 265 1465
imp 1466 6
imp 1467 6
imp 42 1468
imp 1469 6
imp 1470 6
all 1471
imp 1472 6
imp 1473 6
all 1474
imp 1475 6
* 198 169
= 1477 33
imp 1478 6
imp 197 1479
imp 1480 6
imp 1481 6
imp 1476 1482
imp 1483 6
imp 1484 6
imp 802 1485
imp 1486 6
imp 1487 6
imp 1452 1488
imp 1489 6
imp 1490 6
all 1491
imp 1492 6
imp 1493 6
all 1494
imp 1495 6
imp 1496 6
all 1497
imp 1498 6
imp 1499 6
all 1500
imp 1501 6
imp 1450 1502
imp 1503 6
imp 1445 1504
imp 1505 6
* 1 26
s 1507
= 130 1508
imp 1509 6
all 1510
imp 1511 6
* 2 1508
+ 1513 58
= 33 1514
imp 1515 6
all 1516
imp 1517 6
imp 1518 6
imp 1512 1519
imp 1520 6
= 51 18
imp 1522 6
all 1523
imp 1524 6
imp 1525 1169
all 1526
imp 1527 6
imp 1521 1528
imp 1529 6
imp 1530 6
imp 617 1531
imp 1532 6
imp 1533 6
all 1534
imp 1535 6
imp 1536 6
all 1537
imp 1538 6
= 168 1508
imp 1540 6
all 1541
imp 1542 6
+ 1513 19
= 33 1544
imp 1545 6
all 1546
imp 1547 6
imp 1548 6
imp 1543 1549
imp 1550 6
imp 1525 1366
all 1552
imp 1553 6
imp 1551 1554
imp 1555 6
imp 1556 6
imp 617 1557
imp 1558 6
imp 1559 6
all 1560
imp 1561 6
imp 1562 6
all 1563
imp 1564 6
+ 2 33
= 26 1566
imp 1565 1567
imp 1539 1568
imp 1506 1569
imp 236 1570
imp 251 1571
all 1572
all 1573
all 1574
all 1575
all 1576
imp 1440 1577
imp 1414 1578
imp 1342 1579
imp 982 1580
imp 600 1581
imp 358 1582
imp 333 1583"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n8
v n3
+ 18 19
v n10
= 20 21
s 10
s 23
+ 24 2
v n1
* 23 26
s 27
= 25 28
imp 29 6
all 30
imp 31 6
v n2
* 2 28
+ 34 23
= 33 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 32 40
imp 41 6
s 33
+ 43 2
v n15
= 44 45
imp 46 6
all 47
imp 48 6
s 26
+ 50 2
* 43 19
s 52
= 51 53
imp 54 6
all 55
imp 56 6
v n4
* 2 53
+ 59 26
= 58 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 57 65
imp 66 6
* 43 26
s 68
+ 69 2
s 43
* 71 19
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 2 73
+ 78 68
= 58 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 67 86
imp 49 87
all 88
all 89
s 4
+ 91 2
v n13
s 93
* 94 26
s 95
= 92 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 4
= 33 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 90 110
imp 111 6
imp 112 6
imp 42 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
= 44 93
imp 122 6
all 123
imp 124 6
imp 125 87
all 126
all 127
s 58
+ 129 2
v n11
s 131
* 132 26
s 133
= 130 134
imp 135 6
all 136
imp 137 6
* 2 134
+ 139 58
= 33 140
imp 141 6
all 142
imp 143 6
imp 144 6
imp 138 145
imp 146 6
imp 147 6
imp 128 148
imp 149 6
imp 150 6
imp 42 151
imp 152 6
imp 153 6
all 154
imp 155 6
imp 156 6
all 157
imp 158 6
= 44 18
imp 160 6
all 161
imp 162 6
imp 163 87
all 164
all 165
s 19
+ 167 2
v n6
s 169
* 170 26
s 171
= 168 172
imp 173 6
all 174
imp 175 6
* 2 172
+ 177 19
= 33 178
imp 179 6
all 180
imp 181 6
imp 182 6
imp 176 183
imp 184 6
imp 185 6
imp 166 186
imp 187 6
imp 188 6
imp 42 189
imp 190 6
imp 191 6
all 192
imp 193 6
imp 194 6
all 195
imp 196 6
* 26 2
* 198 58
= 199 33
imp 200 6
imp 197 201
imp 202 6
imp 203 6
imp 159 204
imp 205 6
imp 206 6
imp 121 207
imp 208 6
imp 209 6
imp 22 210
imp 211 6
imp 212 6
all 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 17 224
imp 225 6
imp 12 226
imp 227 6
+ 2 2
= 4 229
imp 230 6
all 231
imp 232 6
= 33 2
imp 233 234
imp 233 6
= 33 10
imp 236 237
imp 238 6
imp 235 239
imp 240 6
imp 241 6
imp 228 242
imp 243 6
imp 244 6
all 245
imp 246 6
= 130 4
imp 248 6
all 249
imp 250 6
imp 251 11
= 13 58
imp 253 6
all 254
imp 255 6
= 20 0
v n12
= 44 258
imp 259 6
all 260
imp 261 6
imp 262 87
all 263
all 264
s 21
* 266 26
s 267
= 92 268
imp 269 6
all 270
imp 271 6
* 2 268
+ 273 4
= 33 274
imp 275 6
all 276
imp 277 6
imp 278 6
imp 272 279
imp 280 6
imp 281 6
imp 265 282
imp 283 6
imp 284 6
imp 42 285
imp 286 6
imp 287 6
all 288
imp 289 6
imp 290 6
all 291
imp 292 6
imp 293 207
imp 294 6
imp 295 6
imp 257 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 256 310
imp 311 6
imp 252 312
imp 313 6
= 33 198
imp 315 6
imp 314 316
imp 317 6
imp 318 6
imp 247 319
imp 320 6
imp 321 6
all 322
imp 323 6
imp 324 6
all 325
imp 326 6
imp 327 6
all 328
imp 329 6
all 330
all 331
all 332
imp 333 333
imp 236 234
imp 233 237
imp 336 6
imp 335 337
imp 338 6
imp 339 6
imp 228 340
imp 341 6
imp 342 6
all 343
imp 344 6
imp 345 319
imp 346 6
imp 347 6
all 348
imp 349 6
imp 350 6
all 351
imp 352 6
imp 353 6
all 354
imp 355 6
all 356
all 357
all 358
imp 359 359
= 58 229
imp 361 6
all 362
imp 363 6
imp 364 6
= 130 19
imp 366 6
all 367
imp 368 6
imp 369 11
+ 19 2
= 371 58
imp 372 6
all 373
imp 374 6
+ 169 19
= 376 0
= 44 131
imp 378 6
all 379
imp 380 6
imp 381 87
all 382
all 383
v n9
s 385
* 386 26
s 387
= 130 388
imp 389 6
all 390
imp 391 6
* 2 388
+ 393 58
= 33 394
imp 395 6
all 396
imp 397 6
imp 398 6
imp 392 399
imp 400 6
imp 401 6
imp 384 402
imp 403 6
imp 404 6
imp 42 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 413 204
imp 414 6
imp 415 6
imp 293 416
imp 417 6
imp 418 6
imp 377 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
imp 427 6
all 428
imp 429 6
imp 430 6
all 431
imp 432 6
imp 375 433
imp 434 6
imp 370 435
imp 436 6
= 3 0
imp 438 6
all 439
imp 440 6
imp 441 11
+ 0 2
= 443 0
imp 444 6
all 445
imp 446 6
+ 21 19
= 448 21
= 130 96
imp 450 6
all 451
imp 452 6
+ 101 58
= 33 454
imp 455 6
all 456
imp 457 6
imp 458 6
imp 453 459
imp 460 6
imp 461 6
imp 90 462
imp 463 6
imp 464 6
imp 42 465
imp 466 6
imp 467 6
all 468
imp 469 6
imp 470 6
all 471
imp 472 6
imp 473 204
imp 474 6
imp 475 6
imp 121 476
imp 477 6
imp 478 6
imp 449 479
imp 480 6
imp 481 6
all 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 447 493
imp 494 6
imp 442 495
imp 496 6
= 0 229
imp 498 6
all 499
imp 500 6
imp 501 234
imp 501 6
imp 503 237
imp 504 6
imp 502 505
imp 506 6
imp 507 6
imp 497 508
imp 509 6
imp 510 6
all 511
imp 512 6
+ 170 2
= 514 4
imp 515 6
all 516
imp 517 6
imp 518 11
= 13 169
imp 520 6
all 521
imp 522 6
= 20 385
v n14
= 44 525
imp 526 6
all 527
imp 528 6
imp 529 87
all 530
all 531
s 258
* 533 26
s 534
= 92 535
imp 536 6
all 537
imp 538 6
* 2 535
+ 540 4
= 33 541
imp 542 6
all 543
imp 544 6
imp 545 6
imp 539 546
imp 547 6
imp 548 6
imp 532 549
imp 550 6
imp 551 6
imp 42 552
imp 553 6
imp 554 6
all 555
imp 556 6
imp 557 6
all 558
imp 559 6
imp 560 207
imp 561 6
imp 562 6
imp 524 563
imp 564 6
imp 565 6
all 566
imp 567 6
imp 568 6
all 569
imp 570 6
imp 571 6
all 572
imp 573 6
imp 574 6
all 575
imp 576 6
imp 523 577
imp 578 6
imp 519 579
imp 580 6
= 19 198
imp 582 6
imp 581 583
imp 584 6
imp 585 6
imp 513 586
imp 587 6
imp 588 6
all 589
imp 590 6
imp 591 6
all 592
imp 593 6
= 26 10
imp 594 595
imp 437 596
imp 365 597
all 598
all 599
all 600
all 601
imp 602 602
= 168 58
imp 604 6
all 605
imp 606 6
+ 23 2
= 608 28
imp 609 6
all 610
imp 611 6
+ 34 10
= 33 613
imp 614 6
all 615
imp 616 6
imp 617 6
imp 612 618
imp 619 6
s 170
* 621 26
s 622
= 130 623
imp 624 6
all 625
imp 626 6
* 2 623
+ 628 58
= 33 629
imp 630 6
all 631
imp 632 6
imp 633 6
imp 627 634
imp 635 6
= 51 1
imp 637 6
all 638
imp 639 6
* 167 58
s 641
= 44 642
imp 643 6
all 644
imp 645 6
* 2 642
+ 647 33
= 4 648
imp 649 6
all 650
imp 651 6
imp 652 6
imp 646 653
imp 654 6
+ 533 2
= 656 169
imp 657 6
all 658
imp 659 6
imp 660 11
+ 169 2
= 662 258
imp 663 6
all 664
imp 665 6
+ 385 19
= 667 45
v n20
= 44 669
imp 670 6
all 671
imp 672 6
imp 673 87
all 674
all 675
v n18
s 677
* 678 26
s 679
= 92 680
imp 681 6
all 682
imp 683 6
* 2 680
+ 685 4
= 33 686
imp 687 6
all 688
imp 689 6
imp 690 6
imp 684 691
imp 692 6
imp 693 6
imp 676 694
imp 695 6
imp 696 6
imp 42 697
imp 698 6
imp 699 6
all 700
imp 701 6
imp 702 6
all 703
imp 704 6
= 130 535
imp 706 6
all 707
imp 708 6
+ 540 58
= 33 710
imp 711 6
all 712
imp 713 6
imp 714 6
imp 709 715
imp 716 6
imp 717 6
imp 532 718
imp 719 6
imp 720 6
imp 42 721
imp 722 6
imp 723 6
all 724
imp 725 6
imp 726 6
all 727
imp 728 6
imp 729 204
imp 730 6
imp 731 6
imp 705 732
imp 733 6
imp 734 6
imp 668 735
imp 736 6
imp 737 6
all 738
imp 739 6
imp 740 6
all 741
imp 742 6
imp 743 6
all 744
imp 745 6
imp 746 6
all 747
imp 748 6
imp 666 749
imp 750 6
imp 661 751
imp 752 6
= 169 229
imp 754 6
all 755
imp 756 6
imp 757 234
imp 757 6
imp 759 237
imp 760 6
imp 758 761
imp 762 6
imp 763 6
imp 753 764
imp 765 6
imp 766 6
all 767
imp 768 6
= 92 21
imp 770 6
all 771
imp 772 6
imp 773 11
+ 21 2
= 775 4
imp 776 6
all 777
imp 778 6
+ 93 19
= 780 18
= 92 134
imp 782 6
all 783
imp 784 6
+ 139 4
= 33 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 785 791
imp 792 6
imp 793 6
imp 128 794
imp 795 6
imp 796 6
imp 42 797
imp 798 6
imp 799 6
all 800
imp 801 6
imp 802 6
all 803
imp 804 6
= 44 677
imp 806 6
all 807
imp 808 6
imp 809 87
all 810
all 811
v n16
s 813
* 814 26
s 815
= 130 816
imp 817 6
all 818
imp 819 6
* 2 816
+ 821 58
= 33 822
imp 823 6
all 824
imp 825 6
imp 826 6
imp 820 827
imp 828 6
imp 829 6
imp 812 830
imp 831 6
imp 832 6
imp 42 833
imp 834 6
imp 835 6
all 836
imp 837 6
imp 838 6
all 839
imp 840 6
imp 841 204
imp 842 6
imp 843 6
imp 805 844
imp 845 6
imp 846 6
imp 781 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 855 6
all 856
imp 857 6
imp 858 6
all 859
imp 860 6
imp 779 861
imp 862 6
imp 774 863
imp 864 6
imp 865 316
imp 866 6
imp 867 6
imp 769 868
imp 869 6
imp 870 6
all 871
imp 872 6
imp 873 6
all 874
imp 875 6
+ 33 26
s 877
+ 878 2
s 167
* 880 58
s 881
= 879 882
imp 883 6
all 884
imp 885 6
* 2 882
+ 887 877
= 4 888
imp 889 6
all 890
imp 891 6
imp 892 6
imp 886 893
imp 894 6
imp 895 6
imp 876 896
imp 897 6
imp 898 6
imp 655 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 640 907
all 908
imp 909 6
imp 636 910
imp 911 6
imp 912 6
imp 620 913
imp 914 6
imp 915 6
all 916
imp 917 6
imp 918 6
all 919
imp 920 6
= 168 623
imp 922 6
all 923
imp 924 6
+ 628 19
= 33 926
imp 927 6
all 928
imp 929 6
imp 930 6
imp 925 931
imp 932 6
imp 759 234
imp 757 237
imp 935 6
imp 934 936
imp 937 6
imp 938 6
imp 753 939
imp 940 6
imp 941 6
all 942
imp 943 6
imp 944 868
imp 945 6
imp 946 6
all 947
imp 948 6
imp 949 6
all 950
imp 951 6
imp 952 896
imp 953 6
imp 954 6
imp 655 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 960 6
all 961
imp 962 6
imp 640 963
all 964
imp 965 6
imp 933 966
imp 967 6
imp 968 6
imp 620 969
imp 970 6
imp 971 6
all 972
imp 973 6
imp 974 6
all 975
imp 976 6
= 26 2
imp 977 978
imp 921 979
imp 607 980
all 981
all 982
all 983
all 984
imp 985 985
* 91 26
s 987
= 130 988
imp 989 6
all 990
imp 991 6
* 2 988
+ 993 58
= 33 994
imp 995 6
all 996
imp 997 6
imp 998 6
imp 992 999
imp 1000 6
= 51 169
imp 1002 6
all 1003
imp 1004 6
+ 94 2
= 1006 169
imp 1007 6
all 1008
imp 1009 6
imp 1010 11
= 662 93
imp 1012 6
all 1013
imp 1014 6
= 667 813
v n21
= 44 1017
imp 1018 6
all 1019
imp 1020 6
imp 1021 87
all 1022
all 1023
v n19
s 1025
* 1026 26
s 1027
= 92 1028
imp 1029 6
all 1030
imp 1031 6
* 2 1028
+ 1033 4
= 33 1034
imp 1035 6
all 1036
imp 1037 6
imp 1038 6
imp 1032 1039
imp 1040 6
imp 1041 6
imp 1024 1042
imp 1043 6
imp 1044 6
imp 42 1045
imp 1046 6
imp 1047 6
all 1048
imp 1049 6
imp 1050 6
all 1051
imp 1052 6
imp 1053 732
imp 1054 6
imp 1055 6
imp 1016 1056
imp 1057 6
imp 1058 6
all 1059
imp 1060 6
imp 1061 6
all 1062
imp 1063 6
imp 1064 6
all 1065
imp 1066 6
imp 1067 6
all 1068
imp 1069 6
imp 1015 1070
imp 1071 6
imp 1011 1072
imp 1073 6
imp 1074 764
imp 1075 6
imp 1076 6
all 1077
imp 1078 6
= 92 131
imp 1080 6
all 1081
imp 1082 6
imp 1083 11
+ 131 2
= 1085 4
imp 1086 6
all 1087
imp 1088 6
+ 525 19
= 1090 18
= 44 1025
imp 1092 6
all 1093
imp 1094 6
imp 1095 87
all 1096
all 1097
v n17
s 1099
* 1100 26
s 1101
= 130 1102
imp 1103 6
all 1104
imp 1105 6
* 2 1102
+ 1107 58
= 33 1108
imp 1109 6
all 1110
imp 1111 6
imp 1112 6
imp 1106 1113
imp 1114 6
imp 1115 6
imp 1098 1116
imp 1117 6
imp 1118 6
imp 42 1119
imp 1120 6
imp 1121 6
all 1122
imp 1123 6
imp 1124 6
all 1125
imp 1126 6
imp 1127 204
imp 1128 6
imp 1129 6
imp 805 1130
imp 1131 6
imp 1132 6
imp 1091 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 6
all 1139
imp 1140 6
imp 1141 6
all 1142
imp 1143 6
imp 1144 6
all 1145
imp 1146 6
imp 1089 1147
imp 1148 6
imp 1084 1149
imp 1150 6
imp 1151 316
imp 1152 6
imp 1153 6
imp 1079 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 6
all 1160
imp 1161 6
imp 1162 896
imp 1163 6
imp 1164 6
imp 655 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1170 6
all 1171
imp 1172 6
imp 1005 1173
all 1174
imp 1175 6
imp 1001 1176
imp 1177 6
imp 1178 6
imp 620 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
imp 1184 6
all 1185
imp 1186 6
s 18
+ 1188 2
= 1189 169
imp 1190 6
all 1191
imp 1192 6
imp 1193 11
= 662 18
imp 1195 6
all 1196
imp 1197 6
= 667 131
= 44 813
imp 1200 6
all 1201
imp 1202 6
imp 1203 87
all 1204
all 1205
s 525
* 1207 26
s 1208
= 92 1209
imp 1210 6
all 1211
imp 1212 6
* 2 1209
+ 1214 4
= 33 1215
imp 1216 6
all 1217
imp 1218 6
imp 1219 6
imp 1213 1220
imp 1221 6
imp 1222 6
imp 1206 1223
imp 1224 6
imp 1225 6
imp 42 1226
imp 1227 6
imp 1228 6
all 1229
imp 1230 6
imp 1231 6
all 1232
imp 1233 6
imp 1234 732
imp 1235 6
imp 1236 6
imp 1199 1237
imp 1238 6
imp 1239 6
all 1240
imp 1241 6
imp 1242 6
all 1243
imp 1244 6
imp 1245 6
all 1246
imp 1247 6
imp 1248 6
all 1249
imp 1250 6
imp 1198 1251
imp 1252 6
imp 1194 1253
imp 1254 6
imp 1255 764
imp 1256 6
imp 1257 6
all 1258
imp 1259 6
= 92 169
imp 1261 6
all 1262
imp 1263 6
imp 1264 11
= 662 4
imp 1266 6
all 1267
imp 1268 6
= 667 18
imp 805 732
imp 1271 6
imp 1272 6
imp 1270 1273
imp 1274 6
imp 1275 6
all 1276
imp 1277 6
imp 1278 6
all 1279
imp 1280 6
imp 1281 6
all 1282
imp 1283 6
imp 1284 6
all 1285
imp 1286 6
imp 1269 1287
imp 1288 6
imp 1265 1289
imp 1290 6
imp 1291 316
imp 1292 6
imp 1293 6
imp 1260 1294
imp 1295 6
imp 1296 6
all 1297
imp 1298 6
imp 1299 6
all 1300
imp 1301 6
+ 58 19
s 1303
+ 1304 2
s 91
* 1306 26
s 1307
= 1305 1308
imp 1309 6
all 1310
imp 1311 6
* 2 1308
+ 1313 1303
= 33 1314
imp 1315 6
all 1316
imp 1317 6
imp 1318 6
imp 1312 1319
imp 1320 6
= 51 170
imp 1322 6
all 1323
imp 1324 6
imp 1325 1173
all 1326
imp 1327 6
imp 1321 1328
imp 1329 6
imp 1330 6
imp 620 1331
imp 1332 6
imp 1333 6
all 1334
imp 1335 6
imp 1336 6
all 1337
imp 1338 6
imp 1302 1339
imp 1187 1340
all 1341
all 1342
all 1343
all 1344
all 1345
imp 1346 1346
imp 1074 939
imp 1348 6
imp 1349 6
all 1350
imp 1351 6
imp 1352 1154
imp 1353 6
imp 1354 6
all 1355
imp 1356 6
imp 1357 6
all 1358
imp 1359 6
imp 1360 896
imp 1361 6
imp 1362 6
imp 655 1363
imp 1364 6
imp 1365 6
all 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 1005 1371
all 1372
imp 1373 6
imp 1001 1374
imp 1375 6
imp 1376 6
imp 620 1377
imp 1378 6
imp 1379 6
all 1380
imp 1381 6
imp 1382 6
all 1383
imp 1384 6
imp 1255 939
imp 1386 6
imp 1387 6
all 1388
imp 1389 6
imp 1390 1294
imp 1391 6
imp 1392 6
all 1393
imp 1394 6
imp 1395 6
all 1396
imp 1397 6
imp 1325 1371
all 1399
imp 1400 6
imp 1321 1401
imp 1402 6
imp 1403 6
imp 620 1404
imp 1405 6
imp 1406 6
all 1407
imp 1408 6
imp 1409 6
all 1410
imp 1411 6
imp 1398 1412
imp 1385 1413
all 1414
all 1415
all 1416
all 1417
all 1418
imp 1419 1419
imp 503 234
imp 501 237
imp 1422 6
imp 1421 1423
imp 1424 6
imp 1425 6
imp 497 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
imp 1431 586
imp 1432 6
imp 1433 6
all 1434
imp 1435 6
imp 1436 6
all 1437
imp 1438 6
imp 1439 978
imp 437 1440
imp 365 1441
all 1442
all 1443
all 1444
all 1445
imp 1446 1446
+ 386 2
= 1448 385
imp 1449 6
all 1450
imp 1451 6
imp 1452 11
+ 385 2
= 1454 385
imp 1455 6
all 1456
imp 1457 6
+ 258 19
= 1459 258
= 44 1099
imp 1461 6
all 1462
imp 1463 6
imp 1464 87
all 1465
all 1466
s 45
* 1468 26
s 1469
= 92 1470
imp 1471 6
all 1472
imp 1473 6
* 2 1470
+ 1475 4
= 33 1476
imp 1477 6
all 1478
imp 1479 6
imp 1480 6
imp 1474 1481
imp 1482 6
imp 1483 6
imp 1467 1484
imp 1485 6
imp 1486 6
imp 42 1487
imp 1488 6
imp 1489 6
all 1490
imp 1491 6
imp 1492 6
all 1493
imp 1494 6
= 130 1470
imp 1496 6
all 1497
imp 1498 6
+ 1475 58
= 33 1500
imp 1501 6
all 1502
imp 1503 6
imp 1504 6
imp 1499 1505
imp 1506 6
imp 1507 6
imp 1467 1508
imp 1509 6
imp 1510 6
imp 42 1511
imp 1512 6
imp 1513 6
all 1514
imp 1515 6
imp 1516 6
all 1517
imp 1518 6
imp 1519 204
imp 1520 6
imp 1521 6
imp 1495 1522
imp 1523 6
imp 1524 6
imp 1460 1525
imp 1526 6
imp 1527 6
all 1528
imp 1529 6
imp 1530 6
all 1531
imp 1532 6
imp 1533 6
all 1534
imp 1535 6
imp 1536 6
all 1537
imp 1538 6
imp 1458 1539
imp 1540 6
imp 1453 1541
imp 1542 6
= 385 229
imp 1544 6
all 1545
imp 1546 6
imp 1547 234
imp 1547 6
imp 1549 237
imp 1550 6
imp 1548 1551
imp 1552 6
imp 1553 6
imp 1543 1554
imp 1555 6
imp 1556 6
all 1557
imp 1558 6
= 1189 0
imp 1560 6
all 1561
imp 1562 6
imp 1563 11
= 443 18
imp 1565 6
all 1566
imp 1567 6
= 448 131
imp 1234 476
imp 1570 6
imp 1571 6
imp 1569 1572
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
imp 1583 6
all 1584
imp 1585 6
imp 1568 1586
imp 1587 6
imp 1564 1588
imp 1589 6
imp 1590 316
imp 1591 6
imp 1592 6
imp 1559 1593
imp 1594 6
imp 1595 6
all 1596
imp 1597 6
imp 1598 6
all 1599
imp 1600 6
imp 1601 6
all 1602
+ 266 2
= 1604 4
imp 1605 6
all 1606
imp 1607 6
imp 1608 11
= 13 21
imp 1610 6
all 1611
imp 1612 6
= 20 93
= 92 816
imp 1615 6
all 1616
imp 1617 6
+ 821 4
= 33 1619
imp 1620 6
all 1621
imp 1622 6
imp 1623 6
imp 1618 1624
imp 1625 6
imp 1626 6
imp 812 1627
imp 1628 6
imp 1629 6
imp 42 1630
imp 1631 6
imp 1632 6
all 1633
imp 1634 6
imp 1635 6
all 1636
imp 1637 6
imp 1638 207
imp 1639 6
imp 1640 6
imp 1614 1641
imp 1642 6
imp 1643 6
all 1644
imp 1645 6
imp 1646 6
all 1647
imp 1648 6
imp 1649 6
all 1650
imp 1651 6
imp 1652 6
all 1653
imp 1654 6
imp 1613 1655
imp 1656 6
imp 1609 1657
imp 1658 6
imp 1659 242
imp 1660 6
imp 1661 6
all 1662
imp 1663 6
= 130 18
imp 1665 6
all 1666
imp 1667 6
imp 1668 11
+ 18 2
= 1670 58
imp 1671 6
all 1672
imp 1673 6
+ 131 19
= 1675 0
= 130 1209
imp 1677 6
all 1678
imp 1679 6
+ 1214 58
= 33 1681
imp 1682 6
all 1683
imp 1684 6
imp 1685 6
imp 1680 1686
imp 1687 6
imp 1688 6
imp 1206 1689
imp 1690 6
imp 1691 6
imp 42 1692
imp 1693 6
imp 1694 6
all 1695
imp 1696 6
imp 1697 6
all 1698
imp 1699 6
imp 1700 204
imp 1701 6
imp 1702 6
imp 293 1703
imp 1704 6
imp 1705 6
imp 1676 1706
imp 1707 6
imp 1708 6
all 1709
imp 1710 6
imp 1711 6
all 1712
imp 1713 6
imp 1714 6
all 1715
imp 1716 6
imp 1717 6
all 1718
imp 1719 6
imp 1674 1720
imp 1721 6
imp 1669 1722
imp 1723 6
imp 1724 316
imp 1725 6
imp 1726 6
imp 1664 1727
imp 1728 6
imp 1729 6
all 1730
imp 1731 6
imp 1732 6
all 1733
imp 1734 6
imp 1735 6
all 1736
imp 1737 6
+ 132 2
= 1739 4
imp 1740 6
all 1741
imp 1742 6
imp 1743 11
= 13 131
imp 1745 6
all 1746
imp 1747 6
= 20 525
= 92 1102
imp 1750 6
all 1751
imp 1752 6
+ 1107 4
= 33 1754
imp 1755 6
all 1756
imp 1757 6
imp 1758 6
imp 1753 1759
imp 1760 6
imp 1761 6
imp 1098 1762
imp 1763 6
imp 1764 6
imp 42 1765
imp 1766 6
imp 1767 6
all 1768
imp 1769 6
imp 1770 6
all 1771
imp 1772 6
imp 1773 207
imp 1774 6
imp 1775 6
imp 1749 1776
imp 1777 6
imp 1778 6
all 1779
imp 1780 6
imp 1781 6
all 1782
imp 1783 6
imp 1784 6
all 1785
imp 1786 6
imp 1787 6
all 1788
imp 1789 6
imp 1748 1790
imp 1791 6
imp 1744 1792
imp 1793 6
imp 1794 242
imp 1795 6
imp 1796 6
all 1797
imp 1798 6
imp 1799 319
imp 1800 6
imp 1801 6
all 1802
imp 1803 6
imp 1804 6
all 1805
imp 1806 6
imp 1807 6
all 1808
imp 1809 6
all 1810
hyp
mp 333 1812 1812
spec 332 58 1813
spec 1811 19 1814
spec 1738 58 1815
+ 26 19
= 33 1817
= 1604 21
imp 1819 6
all 1820
imp 1821 6
imp 1822 11
= 775 21
imp 1824 6
all 1825
imp 1826 6
= 780 93
imp 1638 844
imp 1829 6
imp 1830 6
imp 1828 1831
imp 1832 6
imp 1833 6
all 1834
imp 1835 6
imp 1836 6
all 1837
imp 1838 6
imp 1839 6
all 1840
imp 1841 6
imp 1842 6
all 1843
imp 1844 6
imp 1827 1845
imp 1846 6
imp 1823 1847
imp 1848 6
= 21 229
imp 1850 6
all 1851
imp 1852 6
imp 1853 6
imp 1854 234
imp 1853 237
imp 1856 6
imp 1855 1857
imp 1858 6
imp 1859 6
imp 1849 1860
imp 1861 6
imp 1862 6
all 1863
imp 1864 6
= 1448 18
imp 1866 6
all 1867
imp 1868 6
imp 1869 11
= 1670 385
imp 1871 6
all 1872
imp 1873 6
= 1675 258
imp 1495 1703
imp 1876 6
imp 1877 6
imp 1875 1878
imp 1879 6
imp 1880 6
all 1881
imp 1882 6
imp 1883 6
all 1884
imp 1885 6
imp 1886 6
all 1887
imp 1888 6
imp 1889 6
all 1890
imp 1891 6
imp 1874 1892
imp 1893 6
imp 1870 1894
imp 1895 6
imp 1896 316
imp 1897 6
imp 1898 6
imp 1865 1899
imp 1900 6
imp 1901 6
all 1902
imp 1903 6
imp 1904 6
all 1905
imp 1906 6
imp 1907 6
all 1908
imp 1794 340
imp 1910 6
imp 1911 6
all 1912
imp 1913 6
= 130 385
imp 1915 6
all 1916
imp 1917 6
imp 1918 11
= 1454 58
imp 1920 6
all 1921
imp 1922 6
= 1459 0
imp 293 1522
imp 1925 6
imp 1926 6
imp 1924 1927
imp 1928 6
imp 1929 6
all 1930
imp 1931 6
imp 1932 6
all 1933
imp 1934 6
imp 1935 6
all 1936
imp 1937 6
imp 1938 6
all 1939
imp 1940 6
imp 1923 1941
imp 1942 6
imp 1919 1943
imp 1944 6
imp 1945 316
imp 1946 6
imp 1947 6
imp 1914 1948
imp 1949 6
imp 1950 6
all 1951
imp 1952 6
imp 1953 6
all 1954
imp 1955 6
imp 1956 6
all 1957
imp 1958 6
= 656 4
imp 1960 6
all 1961
imp 1962 6
imp 1963 11
= 13 258
imp 1965 6
all 1966
imp 1967 6
= 20 45
imp 705 207
imp 1970 6
imp 1971 6
imp 1969 1972
imp 1973 6
imp 1974 6
all 1975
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
imp 1968 1986
imp 1987 6
imp 1964 1988
imp 1989 6
imp 1990 340
imp 1991 6
imp 1992 6
all 1993
imp 1994 6
imp 1995 319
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
all 2006
mp 359 1812 1812
spec 358 4 2008
spec 2007 58 2009
spec 1959 4 2010
+ 33 58
= 19 2012
= 58 2
+ 19 26
+ 58 33
= 2016 2
+ 33 2
+ 19 4
= 371 2019
= 2 26
= 3 169
imp 2022 6
all 2023
imp 2024 6
= 58 10
imp 2025 2026
= 662 0
imp 2028 6
all 2029
imp 2030 6
= 667 21
* 198 18
= 2033 33
imp 2034 6
imp 197 2035
imp 2036 6
imp 2037 6
imp 729 2038
imp 2039 6
imp 2040 6
imp 121 2041
imp 2042 6
imp 2043 6
imp 2032 2044
imp 2045 6
imp 2046 6
all 2047
imp 2048 6
imp 2049 6
all 2050
imp 2051 6
imp 2052 6
all 2053
imp 2054 6
imp 2055 6
all 2056
imp 2057 6
imp 2031 2058
imp 2059 6
imp 2027 2060
imp 2061 6
= 18 229
imp 2063 6
all 2064
imp 2065 6
imp 2066 6
= 1739 131
imp 2068 6
all 2069
imp 2070 6
imp 2071 11
= 1085 131
imp 2073 6
all 2074
imp 2075 6
= 1090 525
imp 1773 1130
imp 2078 6
imp 2079 6
imp 2077 2080
imp 2081 6
imp 2082 6
all 2083
imp 2084 6
imp 2085 6
all 2086
imp 2087 6
imp 2088 6
all 2089
imp 2090 6
imp 2091 6
all 2092
imp 2093 6
imp 2076 2094
imp 2095 6
imp 2072 2096
imp 2097 6
= 131 229
imp 2099 6
all 2100
imp 2101 6
imp 2102 6
imp 2103 234
imp 2102 237
imp 2105 6
imp 2104 2106
imp 2107 6
imp 2108 6
imp 2098 2109
imp 2110 6
imp 2111 6
all 2112
imp 2113 6
= 1604 385
imp 2115 6
all 2116
imp 2117 6
imp 2118 11
= 1454 21
imp 2120 6
all 2121
imp 2122 6
= 1459 93
imp 1638 1522
imp 2125 6
imp 2126 6
imp 2124 2127
imp 2128 6
imp 2129 6
all 2130
imp 2131 6
imp 2132 6
all 2133
imp 2134 6
imp 2135 6
all 2136
imp 2137 6
imp 2138 6
all 2139
imp 2140 6
imp 2123 2141
imp 2142 6
imp 2119 2143
imp 2144 6
imp 2145 583
imp 2146 6
imp 2147 6
imp 2114 2148
imp 2149 6
imp 2150 6
all 2151
imp 2152 6
imp 2153 6
all 2154
imp 2155 6
imp 2156 978
imp 1590 2157
imp 2067 2158
= 656 258
imp 2160 6
all 2161
imp 2162 6
imp 2163 11
+ 258 2
= 2165 258
imp 2166 6
all 2167
imp 2168 6
+ 45 19
= 2170 45
= 130 680
imp 2172 6
all 2173
imp 2174 6
+ 685 58
= 33 2176
imp 2177 6
all 2178
imp 2179 6
imp 2180 6
imp 2175 2181
imp 2182 6
imp 2183 6
imp 676 2184
imp 2185 6
imp 2186 6
imp 42 2187
imp 2188 6
imp 2189 6
all 2190
imp 2191 6
imp 2192 6
all 2193
imp 2194 6
imp 2195 204
imp 2196 6
imp 2197 6
imp 705 2198
imp 2199 6
imp 2200 6
imp 2171 2201
imp 2202 6
imp 2203 6
all 2204
imp 2205 6
imp 2206 6
all 2207
imp 2208 6
imp 2209 6
all 2210
imp 2211 6
imp 2212 6
all 2213
imp 2214 6
imp 2169 2215
imp 2216 6
imp 2164 2217
imp 2218 6
= 258 229
imp 2220 6
all 2221
imp 2222 6
imp 2223 6
imp 2224 234
imp 2223 237
imp 2226 6
imp 2225 2227
imp 2228 6
imp 2229 6
imp 2219 2230
imp 2231 6
imp 2232 6
all 2233
imp 2234 6
= 1739 21
imp 2236 6
all 2237
imp 2238 6
imp 2239 11
= 775 131
imp 2241 6
all 2242
imp 2243 6
= 780 525
imp 1773 844
imp 2246 6
imp 2247 6
imp 2245 2248
imp 2249 6
imp 2250 6
all 2251
imp 2252 6
imp 2253 6
all 2254
imp 2255 6
imp 2256 6
all 2257
imp 2258 6
imp 2259 6
all 2260
imp 2261 6
imp 2244 2262
imp 2263 6
imp 2240 2264
imp 2265 6
imp 2266 583
imp 2267 6
imp 2268 6
imp 2235 2269
imp 2270 6
imp 2271 6
all 2272
imp 2273 6
imp 2274 6
all 2275
imp 2276 6
imp 2277 978
imp 1896 2278
imp 1549 2279
all 2280
= 1604 19
imp 2282 6
all 2283
imp 2284 6
imp 2285 11
= 371 21
imp 2287 6
all 2288
imp 2289 6
= 376 93
imp 1638 416
imp 2292 6
imp 2293 6
imp 2291 2294
imp 2295 6
imp 2296 6
all 2297
imp 2298 6
imp 2299 6
all 2300
imp 2301 6
imp 2302 6
all 2303
imp 2304 6
imp 2305 6
all 2306
imp 2307 6
imp 2290 2308
imp 2309 6
imp 2286 2310
imp 2311 6
= 1006 93
imp 2313 6
all 2314
imp 2315 6
imp 2316 11
+ 93 2
= 2318 93
imp 2319 6
all 2320
imp 2321 6
+ 813 19
= 2323 813
= 130 1028
imp 2325 6
all 2326
imp 2327 6
+ 1033 58
= 33 2329
imp 2330 6
all 2331
imp 2332 6
imp 2333 6
imp 2328 2334
imp 2335 6
imp 2336 6
imp 1024 2337
imp 2338 6
imp 2339 6
imp 42 2340
imp 2341 6
imp 2342 6
all 2343
imp 2344 6
imp 2345 6
all 2346
imp 2347 6
imp 2348 204
imp 2349 6
imp 2350 6
imp 1053 2351
imp 2352 6
imp 2353 6
imp 2324 2354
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
imp 2365 6
all 2366
imp 2367 6
imp 2322 2368
imp 2369 6
imp 2317 2370
imp 2371 6
= 93 229
imp 2373 6
all 2374
imp 2375 6
imp 2376 6
imp 2377 234
imp 2376 237
imp 2379 6
imp 2378 2380
imp 2381 6
imp 2382 6
imp 2372 2383
imp 2384 6
imp 2385 6
all 2386
imp 2387 6
imp 1990 583
imp 2389 6
imp 2390 6
imp 2388 2391
imp 2392 6
imp 2393 6
all 2394
imp 2395 6
imp 2396 6
all 2397
imp 2398 6
imp 2399 978
imp 2312 2400
imp 1854 2401
all 2402
all 2403
mp 1446 1812 1812
spec 1445 169 2405
spec 2404 4 2406
spec 2281 2 2407
spec 2159 58 2408
mp 503 2409 1812
mp 2062 2410 1812
mp 1907 2411 1812
refl 2
law 2413
subst 2021 2 58 2412 2414
refl 2012
law 2416
subst 2020 58 2 2415 2417
+ 4 19
s 2419
+ 2420 2
s 386
* 2422 26
s 2423
= 2421 2424
imp 2425 6
all 2426
imp 2427 6
* 2 2424
+ 2429 2419
= 33 2430
imp 2431 6
all 2432
imp 2433 6
imp 2434 6
imp 2428 2435
imp 2436 6
= 51 266
imp 2438 6
all 2439
imp 2440 6
+ 1468 2
= 2442 169
imp 2443 6
all 2444
imp 2445 6
imp 2446 11
= 662 45
imp 2448 6
all 2449
imp 2450 6
= 667 677
v n23
= 44 2453
imp 2454 6
all 2455
imp 2456 6
imp 2457 87
all 2458
all 2459
s 1017
* 2461 26
s 2462
= 92 2463
imp 2464 6
all 2465
imp 2466 6
* 2 2463
+ 2468 4
= 33 2469
imp 2470 6
all 2471
imp 2472 6
imp 2473 6
imp 2467 2474
imp 2475 6
imp 2476 6
imp 2460 2477
imp 2478 6
imp 2479 6
imp 42 2480
imp 2481 6
imp 2482 6
all 2483
imp 2484 6
imp 2485 6
all 2486
imp 2487 6
imp 2488 732
imp 2489 6
imp 2490 6
imp 2452 2491
imp 2492 6
imp 2493 6
all 2494
imp 2495 6
imp 2496 6
all 2497
imp 2498 6
imp 2499 6
all 2500
imp 2501 6
imp 2502 6
all 2503
imp 2504 6
imp 2451 2505
imp 2506 6
imp 2447 2507
imp 2508 6
imp 2509 939
imp 2510 6
imp 2511 6
all 2512
imp 2513 6
= 92 93
imp 2515 6
all 2516
imp 2517 6
imp 2518 11
= 2318 4
imp 2520 6
all 2521
imp 2522 6
= 2323 18
imp 805 2351
imp 2525 6
imp 2526 6
imp 2524 2527
imp 2528 6
imp 2529 6
all 2530
imp 2531 6
imp 2532 6
all 2533
imp 2534 6
imp 2535 6
all 2536
imp 2537 6
imp 2538 6
all 2539
imp 2540 6
imp 2523 2541
imp 2542 6
imp 2519 2543
imp 2544 6
imp 2545 316
imp 2546 6
imp 2547 6
imp 2514 2548
imp 2549 6
imp 2550 6
all 2551
imp 2552 6
imp 2553 6
all 2554
imp 2555 6
imp 2556 896
imp 2557 6
imp 2558 6
imp 655 2559
imp 2560 6
imp 2561 6
all 2562
imp 2563 6
imp 2564 6
all 2565
imp 2566 6
imp 2441 2567
all 2568
imp 2569 6
imp 2437 2570
imp 2571 6
imp 2572 6
imp 620 2573
imp 2574 6
imp 2575 6
all 2576
imp 2577 6
imp 2578 6
all 2579
imp 2580 6
+ 169 58
s 2582
+ 2583 2
= 2584 2424
imp 2585 6
all 2586
imp 2587 6
+ 2429 2582
= 33 2589
imp 2590 6
all 2591
imp 2592 6
imp 2593 6
imp 2588 2594
imp 2595 6
imp 2509 764
imp 2597 6
imp 2598 6
all 2599
imp 2600 6
imp 2601 2548
imp 2602 6
imp 2603 6
all 2604
imp 2605 6
imp 2606 6
all 2607
imp 2608 6
imp 2609 896
imp 2610 6
imp 2611 6
imp 655 2612
imp 2613 6
imp 2614 6
all 2615
imp 2616 6
imp 2617 6
all 2618
imp 2619 6
imp 2441 2620
all 2621
imp 2622 6
imp 2596 2623
imp 2624 6
imp 2625 6
imp 620 2626
imp 2627 6
imp 2628 6
all 2629
imp 2630 6
imp 2631 6
all 2632
imp 2633 6
= 514 0
imp 2635 6
all 2636
imp 2637 6
= 3 18
imp 2639 6
all 2640
imp 2641 6
+ 0 4
s 2643
+ 2644 2
s 266
* 2646 26
s 2647
= 2645 2648
imp 2649 6
all 2650
imp 2651 6
* 2 2648
+ 2653 2643
= 33 2654
imp 2655 6
all 2656
imp 2657 6
imp 2658 6
imp 2652 2659
imp 2660 6
= 51 132
imp 2662 6
all 2663
imp 2664 6
+ 814 2
= 2666 169
imp 2667 6
all 2668
imp 2669 6
imp 2670 11
= 662 813
imp 2672 6
all 2673
imp 2674 6
= 667 1025
v n24
= 44 2677
imp 2678 6
all 2679
imp 2680 6
imp 2681 87
all 2682
all 2683
v n22
s 2685
* 2686 26
s 2687
= 92 2688
imp 2689 6
all 2690
imp 2691 6
* 2 2688
+ 2693 4
= 33 2694
imp 2695 6
all 2696
imp 2697 6
imp 2698 6
imp 2692 2699
imp 2700 6
imp 2701 6
imp 2684 2702
imp 2703 6
imp 2704 6
imp 42 2705
imp 2706 6
imp 2707 6
all 2708
imp 2709 6
imp 2710 6
all 2711
imp 2712 6
imp 2713 732
imp 2714 6
imp 2715 6
imp 2676 2716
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
imp 2675 2730
imp 2731 6
imp 2671 2732
imp 2733 6
imp 2734 764
imp 2735 6
imp 2736 6
all 2737
imp 2738 6
= 92 525
imp 2740 6
all 2741
imp 2742 6
imp 2743 11
+ 525 2
= 2745 4
imp 2746 6
all 2747
imp 2748 6
+ 1099 19
= 2750 18
= 44 2685
imp 2752 6
all 2753
imp 2754 6
imp 2755 87
all 2756
all 2757
s 669
* 2759 26
s 2760
= 130 2761
imp 2762 6
all 2763
imp 2764 6
* 2 2761
+ 2766 58
= 33 2767
imp 2768 6
all 2769
imp 2770 6
imp 2771 6
imp 2765 2772
imp 2773 6
imp 2774 6
imp 2758 2775
imp 2776 6
imp 2777 6
imp 42 2778
imp 2779 6
imp 2780 6
all 2781
imp 2782 6
imp 2783 6
all 2784
imp 2785 6
imp 2786 204
imp 2787 6
imp 2788 6
imp 805 2789
imp 2790 6
imp 2791 6
imp 2751 2792
imp 2793 6
imp 2794 6
all 2795
imp 2796 6
imp 2797 6
all 2798
imp 2799 6
imp 2800 6
all 2801
imp 2802 6
imp 2803 6
all 2804
imp 2805 6
imp 2749 2806
imp 2807 6
imp 2744 2808
imp 2809 6
imp 2810 316
imp 2811 6
imp 2812 6
imp 2739 2813
imp 2814 6
imp 2815 6
all 2816
imp 2817 6
imp 2818 6
all 2819
imp 2820 6
imp 2821 896
imp 2822 6
imp 2823 6
imp 655 2824
imp 2825 6
imp 2826 6
all 2827
imp 2828 6
imp 2829 6
all 2830
imp 2831 6
imp 2665 2832
all 2833
imp 2834 6
imp 2661 2835
imp 2836 6
imp 2837 6
imp 620 2838
imp 2839 6
imp 2840 6
all 2841
imp 2842 6
imp 2843 6
all 2844
imp 2845 6
= 168 2648
imp 2847 6
all 2848
imp 2849 6
+ 2653 19
= 33 2851
imp 2852 6
all 2853
imp 2854 6
imp 2855 6
imp 2850 2856
imp 2857 6
imp 2734 939
imp 2859 6
imp 2860 6
all 2861
imp 2862 6
imp 2863 2813
imp 2864 6
imp 2865 6
all 2866
imp 2867 6
imp 2868 6
all 2869
imp 2870 6
imp 2871 896
imp 2872 6
imp 2873 6
imp 655 2874
imp 2875 6
imp 2876 6
all 2877
imp 2878 6
imp 2879 6
all 2880
imp 2881 6
imp 2665 2882
all 2883
imp 2884 6
imp 2858 2885
imp 2886 6
imp 2887 6
imp 620 2888
imp 2889 6
imp 2890 6
all 2891
imp 2892 6
imp 2893 6
all 2894
imp 2895 6
imp 2896 2017
imp 2846 2897
imp 2642 2898
= 1189 385
imp 2900 6
all 2901
imp 2902 6
s 132
* 2904 26
s 2905
= 130 2906
imp 2907 6
all 2908
imp 2909 6
* 2 2906
+ 2911 58
= 33 2912
imp 2913 6
all 2914
imp 2915 6
imp 2916 6
imp 2910 2917
imp 2918 6
= 51 533
imp 2920 6
all 2921
imp 2922 6
+ 1100 2
= 2924 169
imp 2925 6
all 2926
imp 2927 6
imp 2928 11
= 662 1099
imp 2930 6
all 2931
imp 2932 6
= 667 669
v n25
= 44 2935
imp 2936 6
all 2937
imp 2938 6
imp 2939 87
all 2940
all 2941
s 2453
* 2943 26
s 2944
= 92 2945
imp 2946 6
all 2947
imp 2948 6
* 2 2945
+ 2950 4
= 33 2951
imp 2952 6
all 2953
imp 2954 6
imp 2955 6
imp 2949 2956
imp 2957 6
imp 2958 6
imp 2942 2959
imp 2960 6
imp 2961 6
imp 42 2962
imp 2963 6
imp 2964 6
all 2965
imp 2966 6
imp 2967 6
all 2968
imp 2969 6
imp 2970 732
imp 2971 6
imp 2972 6
imp 2934 2973
imp 2974 6
imp 2975 6
all 2976
imp 2977 6
imp 2978 6
all 2979
imp 2980 6
imp 2981 6
all 2982
imp 2983 6
imp 2984 6
all 2985
imp 2986 6
imp 2933 2987
imp 2988 6
imp 2929 2989
imp 2990 6
imp 2991 764
imp 2992 6
imp 2993 6
all 2994
imp 2995 6
= 92 45
imp 2997 6
all 2998
imp 2999 6
imp 3000 11
+ 45 2
= 3002 4
imp 3003 6
all 3004
imp 3005 6
+ 677 19
= 3007 18
= 130 2463
imp 3009 6
all 3010
imp 3011 6
+ 2468 58
= 33 3013
imp 3014 6
all 3015
imp 3016 6
imp 3017 6
imp 3012 3018
imp 3019 6
imp 3020 6
imp 2460 3021
imp 3022 6
imp 3023 6
imp 42 3024
imp 3025 6
imp 3026 6
all 3027
imp 3028 6
imp 3029 6
all 3030
imp 3031 6
imp 3032 204
imp 3033 6
imp 3034 6
imp 805 3035
imp 3036 6
imp 3037 6
imp 3008 3038
imp 3039 6
imp 3040 6
all 3041
imp 3042 6
imp 3043 6
all 3044
imp 3045 6
imp 3046 6
all 3047
imp 3048 6
imp 3049 6
all 3050
imp 3051 6
imp 3006 3052
imp 3053 6
imp 3001 3054
imp 3055 6
imp 3056 316
imp 3057 6
imp 3058 6
imp 2996 3059
imp 3060 6
imp 3061 6
all 3062
imp 3063 6
imp 3064 6
all 3065
imp 3066 6
imp 3067 896
imp 3068 6
imp 3069 6
imp 655 3070
imp 3071 6
imp 3072 6
all 3073
imp 3074 6
imp 3075 6
all 3076
imp 3077 6
imp 2923 3078
all 3079
imp 3080 6
imp 2919 3081
imp 3082 6
imp 3083 6
imp 620 3084
imp 3085 6
imp 3086 6
all 3087
imp 3088 6
imp 3089 6
all 3090
imp 3091 6
= 168 2906
imp 3093 6
all 3094
imp 3095 6
+ 2911 19
= 33 3097
imp 3098 6
all 3099
imp 3100 6
imp 3101 6
imp 3096 3102
imp 3103 6
imp 2991 939
imp 3105 6
imp 3106 6
all 3107
imp 3108 6
imp 3109 3059
imp 3110 6
imp 3111 6
all 3112
imp 3113 6
imp 3114 6
all 3115
imp 3116 6
imp 3117 896
imp 3118 6
imp 3119 6
imp 655 3120
imp 3121 6
imp 3122 6
all 3123
imp 3124 6
imp 3125 6
all 3126
imp 3127 6
imp 2923 3128
all 3129
imp 3130 6
imp 3104 3131
imp 3132 6
imp 3133 6
imp 620 3134
imp 3135 6
imp 3136 6
all 3137
imp 3138 6
imp 3139 6
all 3140
imp 3141 6
imp 3142 978
imp 3092 3143
imp 2903 3144
all 3145
= 168 21
imp 3147 6
all 3148
imp 3149 6
s 533
* 3151 26
s 3152
= 130 3153
imp 3154 6
all 3155
imp 3156 6
* 2 3153
+ 3158 58
= 33 3159
imp 3160 6
all 3161
imp 3162 6
imp 3163 6
imp 3157 3164
imp 3165 6
= 51 94
imp 3167 6
all 3168
imp 3169 6
+ 678 2
= 3171 169
imp 3172 6
all 3173
imp 3174 6
imp 3175 11
= 662 677
imp 3177 6
all 3178
imp 3179 6
= 667 1017
v n26
= 44 3182
imp 3183 6
all 3184
imp 3185 6
imp 3186 87
all 3187
all 3188
s 2677
* 3190 26
s 3191
= 92 3192
imp 3193 6
all 3194
imp 3195 6
* 2 3192
+ 3197 4
= 33 3198
imp 3199 6
all 3200
imp 3201 6
imp 3202 6
imp 3196 3203
imp 3204 6
imp 3205 6
imp 3189 3206
imp 3207 6
imp 3208 6
imp 42 3209
imp 3210 6
imp 3211 6
all 3212
imp 3213 6
imp 3214 6
all 3215
imp 3216 6
imp 3217 732
imp 3218 6
imp 3219 6
imp 3181 3220
imp 3221 6
imp 3222 6
all 3223
imp 3224 6
imp 3225 6
all 3226
imp 3227 6
imp 3228 6
all 3229
imp 3230 6
imp 3231 6
all 3232
imp 3233 6
imp 3180 3234
imp 3235 6
imp 3176 3236
imp 3237 6
imp 3238 764
imp 3239 6
imp 3240 6
all 3241
imp 3242 6
imp 3243 868
imp 3244 6
imp 3245 6
all 3246
imp 3247 6
imp 3248 6
all 3249
imp 3250 6
imp 3251 896
imp 3252 6
imp 3253 6
imp 655 3254
imp 3255 6
imp 3256 6
all 3257
imp 3258 6
imp 3259 6
all 3260
imp 3261 6
imp 3170 3262
all 3263
imp 3264 6
imp 3166 3265
imp 3266 6
imp 3267 6
imp 620 3268
imp 3269 6
imp 3270 6
all 3271
imp 3272 6
imp 3273 6
all 3274
imp 3275 6
= 168 3153
imp 3277 6
all 3278
imp 3279 6
+ 3158 19
= 33 3281
imp 3282 6
all 3283
imp 3284 6
imp 3285 6
imp 3280 3286
imp 3287 6
imp 3238 939
imp 3289 6
imp 3290 6
all 3291
imp 3292 6
imp 3293 868
imp 3294 6
imp 3295 6
all 3296
imp 3297 6
imp 3298 6
all 3299
imp 3300 6
imp 3301 896
imp 3302 6
imp 3303 6
imp 655 3304
imp 3305 6
imp 3306 6
all 3307
imp 3308 6
imp 3309 6
all 3310
imp 3311 6
imp 3170 3312
all 3313
imp 3314 6
imp 3288 3315
imp 3316 6
imp 3317 6
imp 620 3318
imp 3319 6
imp 3320 6
all 3321
imp 3322 6
imp 3323 6
all 3324
imp 3325 6
imp 3326 978
imp 3276 3327
imp 3150 3328
all 3329
all 3330
mp 985 1812 1812
spec 984 169 3332
spec 3331 4 3333
spec 3146 2015 3334
spec 2899 2018 3335
mp 2638 3336 1812
imp 1853 234
imp 1854 237
imp 3339 6
imp 3338 3340
imp 3341 6
imp 3342 6
imp 1849 3343
imp 3344 6
imp 3345 6
all 3346
imp 3347 6
imp 1896 583
imp 3349 6
imp 3350 6
imp 3348 3351
imp 3352 6
imp 3353 6
all 3354
imp 3355 6
imp 3356 6
all 3357
imp 3358 6
= 514 388
imp 3360 6
all 3361
imp 3362 6
+ 393 169
= 33 3364
imp 3365 6
all 3366
imp 3367 6
imp 3368 6
imp 3363 3369
imp 3370 6
= 51 21
imp 3372 6
all 3373
imp 3374 6
imp 3375 2620
all 3376
imp 3377 6
imp 3371 3378
imp 3379 6
imp 3380 6
imp 620 3381
imp 3382 6
imp 3383 6
all 3384
imp 3385 6
imp 3386 6
all 3387
imp 3388 6
= 3 268
imp 3390 6
all 3391
imp 3392 6
+ 273 0
= 33 3394
imp 3395 6
all 3396
imp 3397 6
imp 3398 6
imp 3393 3399
imp 3400 6
= 51 131
imp 3402 6
all 3403
imp 3404 6
imp 3405 2832
all 3406
imp 3407 6
imp 3401 3408
imp 3409 6
imp 3410 6
imp 620 3411
imp 3412 6
imp 3413 6
all 3414
imp 3415 6
imp 3416 6
all 3417
imp 3418 6
imp 2102 234
imp 2103 237
imp 3421 6
imp 3420 3422
imp 3423 6
imp 3424 6
imp 2098 3425
imp 3426 6
imp 3427 6
all 3428
imp 3429 6
imp 2145 316
imp 3431 6
imp 3432 6
imp 3430 3433
imp 3434 6
imp 3435 6
all 3436
imp 3437 6
imp 3438 6
all 3439
imp 3440 6
+ 0 19
s 3442
+ 3443 2
= 3444 2648
imp 3445 6
all 3446
imp 3447 6
+ 2653 3442
= 33 3449
imp 3450 6
all 3451
imp 3452 6
imp 3453 6
imp 3448 3454
imp 3455 6
imp 3456 2835
imp 3457 6
imp 3458 6
imp 620 3459
imp 3460 6
imp 3461 6
all 3462
imp 3463 6
imp 3464 6
all 3465
imp 3466 6
imp 3441 3467
imp 3419 3468
= 51 258
imp 3470 6
all 3471
imp 3472 6
imp 3473 3078
all 3474
imp 3475 6
imp 147 3476
imp 3477 6
imp 3478 6
imp 620 3479
imp 3480 6
imp 3481 6
all 3482
imp 3483 6
imp 3484 6
all 3485
imp 3486 6
imp 2223 234
imp 2224 237
imp 3489 6
imp 3488 3490
imp 3491 6
imp 3492 6
imp 2219 3493
imp 3494 6
imp 3495 6
all 3496
imp 3497 6
imp 2266 316
imp 3499 6
imp 3500 6
imp 3498 3501
imp 3502 6
imp 3503 6
all 3504
imp 3505 6
imp 3506 6
all 3507
imp 3508 6
= 1305 2906
imp 3510 6
all 3511
imp 3512 6
+ 2911 1303
= 33 3514
imp 3515 6
all 3516
imp 3517 6
imp 3518 6
imp 3513 3519
imp 3520 6
imp 3521 3081
imp 3522 6
imp 3523 6
imp 620 3524
imp 3525 6
imp 3526 6
all 3527
imp 3528 6
imp 3529 6
all 3530
imp 3531 6
imp 3509 3532
imp 3487 3533
all 3534
= 92 813
imp 3536 6
all 3537
imp 3538 6
imp 3539 11
+ 813 2
= 3541 4
imp 3542 6
all 3543
imp 3544 6
+ 1025 19
= 3546 18
= 130 2688
imp 3548 6
all 3549
imp 3550 6
+ 2693 58
= 33 3552
imp 3553 6
all 3554
imp 3555 6
imp 3556 6
imp 3551 3557
imp 3558 6
imp 3559 6
imp 2684 3560
imp 3561 6
imp 3562 6
imp 42 3563
imp 3564 6
imp 3565 6
all 3566
imp 3567 6
imp 3568 6
all 3569
imp 3570 6
imp 3571 204
imp 3572 6
imp 3573 6
imp 805 3574
imp 3575 6
imp 3576 6
imp 3547 3577
imp 3578 6
imp 3579 6
all 3580
imp 3581 6
imp 3582 6
all 3583
imp 3584 6
imp 3585 6
all 3586
imp 3587 6
imp 3588 6
all 3589
imp 3590 6
imp 3545 3591
imp 3592 6
imp 3540 3593
imp 3594 6
imp 3595 316
imp 3596 6
imp 3597 6
imp 3243 3598
imp 3599 6
imp 3600 6
all 3601
imp 3602 6
imp 3603 6
all 3604
imp 3605 6
imp 3606 896
imp 3607 6
imp 3608 6
imp 655 3609
imp 3610 6
imp 3611 6
all 3612
imp 3613 6
imp 3614 6
all 3615
imp 3616 6
imp 1005 3617
all 3618
imp 3619 6
imp 1001 3620
imp 3621 6
imp 3622 6
imp 620 3623
imp 3624 6
imp 3625 6
all 3626
imp 3627 6
imp 3628 6
all 3629
imp 3630 6
imp 1325 3617
all 3632
imp 3633 6
imp 1321 3634
imp 3635 6
imp 3636 6
imp 620 3637
imp 3638 6
imp 3639 6
all 3640
imp 3641 6
imp 3642 6
all 3643
imp 3644 6
imp 1162 3645
imp 3631 3646
all 3647
all 3648
+ 1026 2
= 3650 169
imp 3651 6
all 3652
imp 3653 6
imp 3654 11
= 662 1025
imp 3656 6
all 3657
imp 3658 6
= 667 2685
v n27
= 44 3661
imp 3662 6
all 3663
imp 3664 6
imp 3665 87
all 3666
all 3667
s 2935
* 3669 26
s 3670
= 92 3671
imp 3672 6
all 3673
imp 3674 6
* 2 3671
+ 3676 4
= 33 3677
imp 3678 6
all 3679
imp 3680 6
imp 3681 6
imp 3675 3682
imp 3683 6
imp 3684 6
imp 3668 3685
imp 3686 6
imp 3687 6
imp 42 3688
imp 3689 6
imp 3690 6
all 3691
imp 3692 6
imp 3693 6
all 3694
imp 3695 6
imp 3696 732
imp 3697 6
imp 3698 6
imp 3660 3699
imp 3700 6
imp 3701 6
all 3702
imp 3703 6
imp 3704 6
all 3705
imp 3706 6
imp 3707 6
all 3708
imp 3709 6
imp 3710 6
all 3711
imp 3712 6
imp 3659 3713
imp 3714 6
imp 3655 3715
imp 3716 6
imp 3717 764
imp 3718 6
imp 3719 6
all 3720
imp 3721 6
imp 3722 1154
imp 3723 6
imp 3724 6
all 3725
imp 3726 6
imp 3727 6
all 3728
imp 3729 6
imp 3730 896
imp 3731 6
imp 3732 6
imp 655 3733
imp 3734 6
imp 3735 6
all 3736
imp 3737 6
imp 3738 6
all 3739
imp 3740 6
imp 1005 3741
all 3742
imp 3743 6
imp 1001 3744
imp 3745 6
imp 3746 6
imp 620 3747
imp 3748 6
imp 3749 6
all 3750
imp 3751 6
imp 3752 6
all 3753
imp 3754 6
+ 1207 2
= 3756 169
imp 3757 6
all 3758
imp 3759 6
imp 3760 11
= 662 525
imp 3762 6
all 3763
imp 3764 6
= 667 1099
= 92 2761
imp 3767 6
all 3768
imp 3769 6
+ 2766 4
= 33 3771
imp 3772 6
all 3773
imp 3774 6
imp 3775 6
imp 3770 3776
imp 3777 6
imp 3778 6
imp 2758 3779
imp 3780 6
imp 3781 6
imp 42 3782
imp 3783 6
imp 3784 6
all 3785
imp 3786 6
imp 3787 6
all 3788
imp 3789 6
imp 3790 732
imp 3791 6
imp 3792 6
imp 3766 3793
imp 3794 6
imp 3795 6
all 3796
imp 3797 6
imp 3798 6
all 3799
imp 3800 6
imp 3801 6
all 3802
imp 3803 6
imp 3804 6
all 3805
imp 3806 6
imp 3765 3807
imp 3808 6
imp 3761 3809
imp 3810 6
imp 3811 764
imp 3812 6
imp 3813 6
all 3814
imp 3815 6
imp 3816 1294
imp 3817 6
imp 3818 6
all 3819
imp 3820 6
imp 3821 6
all 3822
imp 3823 6
imp 1325 3741
all 3825
imp 3826 6
imp 1321 3827
imp 3828 6
imp 3829 6
imp 620 3830
imp 3831 6
imp 3832 6
all 3833
imp 3834 6
imp 3835 6
all 3836
imp 3837 6
imp 3824 3838
imp 3755 3839
all 3840
all 3841
all 3842
mp 1346 1812 1812
spec 1345 169 3844
spec 3843 4 3845
spec 3649 169 3846
spec 3535 19 3847
spec 3469 26 3848
mp 3389 3849 1812
mp 3359 3850 1812
mp 2634 3337 3851
= 92 388
imp 3853 6
all 3854
imp 3855 6
+ 393 4
= 33 3857
imp 3858 6
all 3859
imp 3860 6
imp 3861 6
imp 3856 3862
imp 3863 6
imp 3375 2567
all 3865
imp 3866 6
imp 3864 3867
imp 3868 6
imp 3869 6
imp 620 3870
imp 3871 6
imp 3872 6
all 3873
imp 3874 6
imp 3875 6
all 3876
imp 3877 6
= 514 268
imp 3879 6
all 3880
imp 3881 6
+ 273 169
= 33 3883
imp 3884 6
all 3885
imp 3886 6
imp 3887 6
imp 3882 3888
imp 3889 6
imp 3405 2882
all 3891
imp 3892 6
imp 3890 3893
imp 3894 6
imp 3895 6
imp 620 3896
imp 3897 6
imp 3898 6
all 3899
imp 3900 6
imp 3901 6
all 3902
imp 3903 6
imp 2114 3433
imp 3905 6
imp 3906 6
all 3907
imp 3908 6
imp 3909 6
all 3910
imp 3911 6
s 376
+ 3913 2
= 3914 2648
imp 3915 6
all 3916
imp 3917 6
+ 2653 376
= 33 3919
imp 3920 6
all 3921
imp 3922 6
imp 3923 6
imp 3918 3924
imp 3925 6
imp 3926 2885
imp 3927 6
imp 3928 6
imp 620 3929
imp 3930 6
imp 3931 6
all 3932
imp 3933 6
imp 3934 6
all 3935
imp 3936 6
imp 3912 3937
imp 3904 3938
imp 3473 3128
all 3940
imp 3941 6
imp 147 3942
imp 3943 6
imp 3944 6
imp 620 3945
imp 3946 6
imp 3947 6
all 3948
imp 3949 6
imp 3950 6
all 3951
imp 3952 6
imp 2235 3501
imp 3954 6
imp 3955 6
all 3956
imp 3957 6
imp 3958 6
all 3959
imp 3960 6
imp 3521 3131
imp 3962 6
imp 3963 6
imp 620 3964
imp 3965 6
imp 3966 6
all 3967
imp 3968 6
imp 3969 6
all 3970
imp 3971 6
imp 3961 3972
imp 3953 3973
all 3974
imp 3293 3598
imp 3976 6
imp 3977 6
all 3978
imp 3979 6
imp 3980 6
all 3981
imp 3982 6
imp 3983 896
imp 3984 6
imp 3985 6
imp 655 3986
imp 3987 6
imp 3988 6
all 3989
imp 3990 6
imp 3991 6
all 3992
imp 3993 6
imp 1005 3994
all 3995
imp 3996 6
imp 1001 3997
imp 3998 6
imp 3999 6
imp 620 4000
imp 4001 6
imp 4002 6
all 4003
imp 4004 6
imp 4005 6
all 4006
imp 4007 6
imp 1325 3994
all 4009
imp 4010 6
imp 1321 4011
imp 4012 6
imp 4013 6
imp 620 4014
imp 4015 6
imp 4016 6
all 4017
imp 4018 6
imp 4019 6
all 4020
imp 4021 6
imp 1360 4022
imp 4008 4023
all 4024
all 4025
imp 3717 939
imp 4027 6
imp 4028 6
all 4029
imp 4030 6
imp 4031 1154
imp 4032 6
imp 4033 6
all 4034
imp 4035 6
imp 4036 6
all 4037
imp 4038 6
imp 4039 896
imp 4040 6
imp 4041 6
imp 655 4042
imp 4043 6
imp 4044 6
all 4045
imp 4046 6
imp 4047 6
all 4048
imp 4049 6
imp 1005 4050
all 4051
imp 4052 6
imp 1001 4053
imp 4054 6
imp 4055 6
imp 620 4056
imp 4057 6
imp 4058 6
all 4059
imp 4060 6
imp 4061 6
all 4062
imp 4063 6
imp 3811 939
imp 4065 6
imp 4066 6
all 4067
imp 4068 6
imp 4069 1294
imp 4070 6
imp 4071 6
all 4072
imp 4073 6
imp 4074 6
all 4075
imp 4076 6
imp 1325 4050
all 4078
imp 4079 6
imp 1321 4080
imp 4081 6
imp 4082 6
imp 620 4083
imp 4084 6
imp 4085 6
all 4086
imp 4087 6
imp 4088 6
all 4089
imp 4090 6
imp 4077 4091
imp 4064 4092
all 4093
all 4094
all 4095
mp 1419 1812 1812
spec 1418 169 4097
spec 4096 4 4098
spec 4026 169 4099
spec 3975 33 4100
spec 3939 2 4101
mp 3878 4102 1812
mp 1907 4103 1812
mp 2581 3852 4104
subst 2017 2018 2012 2418 4105
+ 58 2
= 58 4107
= 2 33
= 58 198
imp 4110 6
imp 2145 4111
imp 4112 6
imp 4113 6
imp 3430 4114
imp 4115 6
imp 4116 6
all 4117
imp 4118 6
imp 4119 6
all 4120
imp 4121 6
imp 4122 237
imp 1590 4123
imp 2067 4124
imp 3498 2269
imp 4126 6
imp 4127 6
all 4128
imp 4129 6
imp 4130 6
all 4131
imp 4132 6
imp 4133 595
imp 1896 4134
imp 1549 4135
all 4136
imp 2376 234
imp 2377 237
imp 4139 6
imp 4138 4140
imp 4141 6
imp 4142 6
imp 2372 4143
imp 4144 6
imp 4145 6
all 4146
imp 4147 6
imp 4148 2391
imp 4149 6
imp 4150 6
all 4151
imp 4152 6
imp 4153 6
all 4154
imp 4155 6
imp 4156 595
imp 2312 4157
imp 1854 4158
all 4159
all 4160
mp 602 1812 1812
spec 601 169 4162
spec 4161 4 4163
spec 4137 26 4164
spec 4125 58 4165
mp 503 4166 1812
mp 2062 4167 1812
mp 3359 4168 1812
refl 26
law 4170
subst 4109 26 10 4169 4171
+ 58 10
= 2 4173
+ 19 10
add0 19
law 4176
refl 4175
law 4178
subst 4174 4175 19 4177 4179
subst 4108 10 26 4172 4180
subst 2014 2015 2012 4106 4181
mp 2013 1812 4182
intro 4183
gen 4184
mp 1909 2011 4185
intro 4186
dne 4187
mp 1818 1812 4188
intro 4189
gen 4190
mp 1603 1816 4191
intro 4192
dne 4193
intro 4194
intro 4195
intro 4196
intro 4197
intro 4198
gen 4199
gen 4200
gen 4201
gen 4202
gen 4203
intro 4204
intro 4205
intro 4206
intro 4207
intro 4208
intro 4209
intro 4210
intro 4211
intro 1812
mp 1447 4212 4213
intro 4214
mp 1420 4215 4213
intro 4216
mp 1347 4217 4213
intro 4218
mp 986 4219 4213
intro 4220
mp 603 4221 4213
intro 4222
mp 360 4223 4213
intro 4224
mp 334 4225 4213"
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
