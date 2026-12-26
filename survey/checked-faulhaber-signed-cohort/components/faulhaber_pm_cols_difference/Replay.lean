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
all 126
+ 26 2
= 128 44
imp 129 8
all 130
imp 131 8
s 44
+ 133 2
v n11
s 135
s 136
* 137 4
s 138
= 134 139
imp 140 8
all 141
imp 142 8
* 2 139
+ 144 44
= 12 145
imp 146 8
all 147
imp 148 8
imp 149 8
imp 143 150
imp 151 8
v n12
s 153
= 43 154
imp 155 8
all 156
imp 157 8
v n9
+ 22 159
s 160
+ 161 2
v n14
s 163
= 162 164
imp 165 8
all 166
imp 167 8
+ 66 2
v n19
s 170
= 169 171
imp 172 8
all 173
imp 174 8
+ 68 25
v n18
s 177
= 176 178
imp 175 179
+ 171 2
= 181 66
imp 182 8
all 183
imp 184 8
= 25 0
imp 185 186
imp 187 8
imp 180 188
imp 189 8
s 171
+ 191 2
= 192 66
imp 193 8
all 194
imp 195 8
= 22 0
imp 196 197
+ 135 22
v n22
s 200
= 199 201
s 1
+ 203 2
= 204 6
imp 205 8
all 206
imp 207 8
+ 13 1
= 12 209
imp 210 8
all 211
imp 212 8
imp 213 8
imp 208 214
imp 215 8
v n27
s 217
= 50 218
imp 219 8
all 220
imp 221 8
* 49 22
s 223
= 43 224
imp 225 8
all 226
imp 227 8
* 2 224
+ 229 4
= 25 230
imp 231 8
all 232
imp 233 8
imp 234 8
imp 228 235
imp 236 8
* 49 4
s 238
+ 239 2
s 49
* 241 22
s 242
= 240 243
imp 244 8
all 245
imp 246 8
* 2 243
+ 248 238
= 25 249
imp 250 8
all 251
imp 252 8
imp 253 8
imp 247 254
imp 255 8
imp 237 256
imp 222 257
all 258
all 259
v n25
s 261
s 262
* 263 4
s 264
= 134 265
imp 266 8
all 267
imp 268 8
* 2 265
+ 270 44
= 12 271
imp 272 8
all 273
imp 274 8
imp 275 8
imp 269 276
imp 277 8
imp 278 8
imp 260 279
imp 280 8
imp 281 8
imp 216 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 287 8
all 288
imp 289 8
v n16
= 50 291
imp 292 8
all 293
imp 294 8
imp 295 257
all 296
all 297
* 164 4
s 299
= 128 300
imp 301 8
all 302
imp 303 8
* 2 300
+ 305 25
= 12 306
imp 307 8
all 308
imp 309 8
imp 310 8
imp 304 311
imp 312 8
imp 313 8
imp 298 314
imp 315 8
imp 316 8
imp 216 317
imp 318 8
imp 319 8
all 320
imp 321 8
imp 322 8
all 323
imp 324 8
= 50 66
imp 326 8
all 327
imp 328 8
imp 329 257
all 330
all 331
v n6
s 333
* 334 4
s 335
= 24 336
imp 337 8
all 338
imp 339 8
* 2 336
+ 341 22
= 12 342
imp 343 8
all 344
imp 345 8
imp 346 8
imp 340 347
imp 348 8
imp 349 8
imp 332 350
imp 351 8
imp 352 8
imp 216 353
imp 354 8
imp 355 8
all 356
imp 357 8
imp 358 8
all 359
imp 360 8
* 4 2
* 362 68
= 363 12
imp 364 8
imp 361 365
imp 366 8
imp 367 8
imp 325 368
imp 369 8
imp 370 8
imp 290 371
imp 372 8
imp 373 8
imp 202 374
imp 375 8
imp 376 8
all 377
imp 378 8
imp 379 8
all 380
imp 381 8
imp 382 8
all 383
imp 384 8
imp 385 8
all 386
imp 387 8
imp 175 388
imp 389 8
imp 198 390
imp 391 8
= 134 163
imp 393 8
all 394
imp 395 8
= 12 0
imp 396 397
+ 163 2
= 399 44
imp 400 8
all 401
imp 402 8
v n17
+ 404 22
= 405 66
v n13
= 50 407
imp 408 8
all 409
imp 410 8
imp 411 257
all 412
all 413
* 136 4
s 415
= 134 416
imp 417 8
all 418
imp 419 8
* 2 416
+ 421 44
= 12 422
imp 423 8
all 424
imp 425 8
imp 426 8
imp 420 427
imp 428 8
imp 429 8
imp 414 430
imp 431 8
imp 432 8
imp 216 433
imp 434 8
imp 435 8
all 436
imp 437 8
imp 438 8
all 439
imp 440 8
= 50 200
imp 442 8
all 443
imp 444 8
imp 445 257
all 446
all 447
v n20
s 449
* 450 4
s 451
= 128 452
imp 453 8
all 454
imp 455 8
* 2 452
+ 457 25
= 12 458
imp 459 8
all 460
imp 461 8
imp 462 8
imp 456 463
imp 464 8
imp 465 8
imp 448 466
imp 467 8
imp 468 8
imp 216 469
imp 470 8
imp 471 8
all 472
imp 473 8
imp 474 8
all 475
imp 476 8
* 362 333
= 478 12
imp 479 8
imp 361 480
imp 481 8
imp 482 8
imp 477 483
imp 484 8
imp 485 8
imp 441 486
imp 487 8
imp 488 8
imp 406 489
imp 490 8
imp 491 8
all 492
imp 493 8
imp 494 8
all 495
imp 496 8
imp 497 8
all 498
imp 499 8
imp 500 8
all 501
imp 502 8
imp 403 503
imp 504 8
imp 398 505
imp 506 8
= 50 177
imp 508 8
all 509
imp 510 8
* 4 200
s 512
+ 513 2
= 514 243
imp 515 8
all 516
imp 517 8
+ 248 512
= 25 519
imp 520 8
all 521
imp 522 8
imp 523 8
imp 518 524
imp 525 8
imp 237 526
imp 511 527
all 528
all 529
s 291
* 531 4
s 532
= 128 533
imp 534 8
all 535
imp 536 8
* 2 533
+ 538 25
= 12 539
imp 540 8
all 541
imp 542 8
imp 543 8
imp 537 544
imp 545 8
imp 546 8
imp 530 547
imp 548 8
imp 549 8
imp 216 550
imp 551 8
imp 552 8
all 553
imp 554 8
imp 555 8
all 556
imp 557 8
s 66
* 559 200
s 560
= 43 561
imp 562 8
all 563
imp 564 8
v n23
* 2 561
+ 567 4
= 566 568
imp 569 8
all 570
imp 571 8
imp 572 8
imp 565 573
imp 574 8
* 22 12
* 576 4
* 577 2
= 44 578
imp 579 8
imp 575 580
imp 581 8
imp 582 8
imp 558 583
imp 584 8
imp 585 8
imp 507 586
imp 587 8
imp 588 8
imp 392 589
imp 590 8
imp 591 8
imp 190 592
imp 593 8
imp 594 8
all 595
imp 596 8
imp 597 8
all 598
imp 599 8
imp 600 8
all 601
imp 602 8
imp 603 8
all 604
imp 605 8
imp 606 8
all 607
imp 608 8
imp 168 609
imp 168 8
imp 611 72
imp 612 8
imp 610 613
imp 614 8
imp 615 96
imp 616 8
imp 617 8
imp 65 618
imp 619 8
imp 620 8
all 621
imp 622 8
imp 623 8
all 624
imp 625 8
imp 158 626
all 627
imp 628 8
imp 152 629
imp 630 8
imp 631 8
imp 21 632
imp 633 8
imp 634 8
all 635
imp 636 8
imp 637 8
all 638
imp 639 8
= 128 139
imp 641 8
all 642
imp 643 8
+ 144 25
= 12 645
imp 646 8
all 647
imp 648 8
imp 649 8
imp 644 650
imp 651 8
* 559 449
s 653
= 43 654
imp 655 8
all 656
imp 657 8
v n21
* 2 654
+ 660 4
= 659 661
imp 662 8
all 663
imp 664 8
imp 665 8
imp 658 666
imp 667 8
imp 668 580
imp 669 8
imp 670 8
imp 558 671
imp 672 8
imp 673 8
imp 507 674
imp 675 8
imp 676 8
imp 392 677
imp 678 8
imp 679 8
imp 190 680
imp 681 8
imp 682 8
all 683
imp 684 8
imp 685 8
all 686
imp 687 8
imp 688 8
all 689
imp 690 8
imp 691 8
all 692
imp 693 8
imp 694 8
all 695
imp 696 8
imp 168 697
imp 698 613
imp 699 8
imp 700 96
imp 701 8
imp 702 8
imp 65 703
imp 704 8
imp 705 8
all 706
imp 707 8
imp 708 8
all 709
imp 710 8
imp 158 711
all 712
imp 713 8
imp 652 714
imp 715 8
imp 716 8
imp 21 717
imp 718 8
imp 719 8
all 720
imp 721 8
imp 722 8
all 723
imp 724 8
= 22 66
* 559 333
* 727 44
= 2 728
imp 726 729
imp 726 8
imp 731 72
imp 732 8
imp 730 733
imp 734 8
+ 4 2
= 12 736
imp 735 737
imp 725 738
imp 640 739
imp 132 740
all 741
all 742
all 743
all 744
= 134 336
imp 746 8
all 747
imp 748 8
+ 341 44
= 12 750
imp 751 8
all 752
imp 753 8
imp 754 8
imp 749 755
imp 756 8
= 43 68
imp 758 8
all 759
imp 760 8
v n15
s 762
s 763
* 764 4
s 765
= 24 766
imp 767 8
all 768
imp 769 8
* 2 766
+ 771 22
= 12 772
imp 773 8
all 774
imp 775 8
imp 776 8
imp 770 777
imp 778 8
= 43 531
imp 780 8
all 781
imp 782 8
+ 22 66
s 784
+ 785 2
= 786 178
imp 787 8
all 788
imp 789 8
s 566
= 169 791
imp 792 8
all 793
imp 794 8
= 176 201
imp 795 796
+ 791 2
= 798 66
imp 799 8
all 800
imp 801 8
imp 802 186
imp 803 8
imp 797 804
imp 805 8
s 791
+ 807 2
= 808 66
imp 809 8
all 810
imp 811 8
imp 812 197
v n26
s 814
= 199 815
v n31
s 817
= 50 818
imp 819 8
all 820
imp 821 8
imp 822 257
all 823
all 824
v n29
s 826
s 827
* 828 4
s 829
= 134 830
imp 831 8
all 832
imp 833 8
* 2 830
+ 835 44
= 12 836
imp 837 8
all 838
imp 839 8
imp 840 8
imp 834 841
imp 842 8
imp 843 8
imp 825 844
imp 845 8
imp 846 8
imp 216 847
imp 848 8
imp 849 8
all 850
imp 851 8
imp 852 8
all 853
imp 854 8
imp 855 371
imp 856 8
imp 857 8
imp 816 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 8
all 864
imp 865 8
imp 866 8
all 867
imp 868 8
imp 869 8
all 870
imp 871 8
imp 795 872
imp 873 8
imp 813 874
imp 875 8
= 134 407
imp 877 8
all 878
imp 879 8
imp 880 397
+ 407 2
= 882 44
imp 883 8
all 884
imp 885 8
+ 291 22
= 887 66
= 50 659
imp 889 8
all 890
imp 891 8
imp 892 257
all 893
all 894
* 171 4
s 896
= 128 897
imp 898 8
all 899
imp 900 8
* 2 897
+ 902 25
= 12 903
imp 904 8
all 905
imp 906 8
imp 907 8
imp 901 908
imp 909 8
imp 910 8
imp 895 911
imp 912 8
imp 913 8
imp 216 914
imp 915 8
imp 916 8
all 917
imp 918 8
imp 919 8
all 920
imp 921 8
imp 922 483
imp 923 8
imp 924 8
imp 441 925
imp 926 8
imp 927 8
imp 888 928
imp 929 8
imp 930 8
all 931
imp 932 8
imp 933 8
all 934
imp 935 8
imp 936 8
all 937
imp 938 8
imp 939 8
all 940
imp 941 8
imp 886 942
imp 943 8
imp 881 944
imp 945 8
= 50 404
imp 947 8
all 948
imp 949 8
* 4 814
s 951
+ 952 2
= 953 243
imp 954 8
all 955
imp 956 8
+ 248 951
= 25 958
imp 959 8
all 960
imp 961 8
imp 962 8
imp 957 963
imp 964 8
imp 237 965
imp 950 966
all 967
all 968
* 763 4
s 970
= 128 971
imp 972 8
all 973
imp 974 8
* 2 971
+ 976 25
= 12 977
imp 978 8
all 979
imp 980 8
imp 981 8
imp 975 982
imp 983 8
imp 984 8
imp 969 985
imp 986 8
imp 987 8
imp 216 988
imp 989 8
imp 990 8
all 991
imp 992 8
imp 993 8
all 994
imp 995 8
* 559 814
s 997
= 43 998
imp 999 8
all 1000
imp 1001 8
* 2 998
+ 1003 4
= 217 1004
imp 1005 8
all 1006
imp 1007 8
imp 1008 8
imp 1002 1009
imp 1010 8
imp 1011 580
imp 1012 8
imp 1013 8
imp 996 1014
imp 1015 8
imp 1016 8
imp 946 1017
imp 1018 8
imp 1019 8
imp 876 1020
imp 1021 8
imp 1022 8
imp 806 1023
imp 1024 8
imp 1025 8
all 1026
imp 1027 8
imp 1028 8
all 1029
imp 1030 8
imp 1031 8
all 1032
imp 1033 8
imp 1034 8
all 1035
imp 1036 8
imp 1037 8
all 1038
imp 1039 8
imp 790 1040
imp 790 8
imp 1042 72
imp 1043 8
imp 1041 1044
imp 1045 8
imp 1046 96
imp 1047 8
imp 1048 8
imp 65 1049
imp 1050 8
imp 1051 8
all 1052
imp 1053 8
imp 1054 8
all 1055
imp 1056 8
imp 783 1057
all 1058
imp 1059 8
imp 779 1060
imp 1061 8
imp 1062 8
imp 21 1063
imp 1064 8
imp 1065 8
all 1066
imp 1067 8
imp 1068 8
all 1069
imp 1070 8
imp 1071 96
imp 1072 8
imp 1073 8
imp 65 1074
imp 1075 8
imp 1076 8
all 1077
imp 1078 8
imp 1079 8
all 1080
imp 1081 8
imp 761 1082
all 1083
imp 1084 8
imp 757 1085
imp 1086 8
imp 1087 8
imp 21 1088
imp 1089 8
imp 1090 8
all 1091
imp 1092 8
imp 1093 8
all 1094
imp 1095 8
= 128 336
imp 1097 8
all 1098
imp 1099 8
+ 341 25
= 12 1101
imp 1102 8
all 1103
imp 1104 8
imp 1105 8
imp 1100 1106
imp 1107 8
v n24
* 559 1109
s 1110
= 43 1111
imp 1112 8
all 1113
imp 1114 8
* 2 1111
+ 1116 4
= 261 1117
imp 1118 8
all 1119
imp 1120 8
imp 1121 8
imp 1115 1122
imp 1123 8
imp 1124 580
imp 1125 8
imp 1126 8
imp 996 1127
imp 1128 8
imp 1129 8
imp 946 1130
imp 1131 8
imp 1132 8
imp 876 1133
imp 1134 8
imp 1135 8
imp 806 1136
imp 1137 8
imp 1138 8
all 1139
imp 1140 8
imp 1141 8
all 1142
imp 1143 8
imp 1144 8
all 1145
imp 1146 8
imp 1147 8
all 1148
imp 1149 8
imp 1150 8
all 1151
imp 1152 8
imp 790 1153
imp 1154 1044
imp 1155 8
imp 1156 96
imp 1157 8
imp 1158 8
imp 65 1159
imp 1160 8
imp 1161 8
all 1162
imp 1163 8
imp 1164 8
all 1165
imp 1166 8
imp 783 1167
all 1168
imp 1169 8
imp 779 1170
imp 1171 8
imp 1172 8
imp 21 1173
imp 1174 8
imp 1175 8
all 1176
imp 1177 8
imp 1178 8
all 1179
imp 1180 8
imp 1181 96
imp 1182 8
imp 1183 8
imp 65 1184
imp 1185 8
imp 1186 8
all 1187
imp 1188 8
imp 1189 8
all 1190
imp 1191 8
imp 761 1192
all 1193
imp 1194 8
imp 1108 1195
imp 1196 8
imp 1197 8
imp 21 1198
imp 1199 8
imp 1200 8
all 1201
imp 1202 8
imp 1203 8
all 1204
imp 1205 8
= 12 153
v n10
* 154 1208
* 1209 159
= 2 1210
imp 1207 1211
imp 1207 8
imp 1213 72
imp 1214 8
imp 1212 1215
imp 1216 8
imp 1217 96
imp 1218 8
imp 1219 8
imp 65 1220
imp 1221 8
imp 1222 8
all 1223
imp 1224 8
imp 1225 8
all 1226
imp 1227 8
imp 761 1228
all 1229
imp 1230 8
imp 349 1231
imp 1232 8
imp 1233 8
imp 21 1234
imp 1235 8
imp 1236 8
all 1237
imp 1238 8
imp 1239 8
all 1240
imp 1241 8
imp 1242 737
imp 1206 1243
imp 1096 1244
all 1245
all 1246
all 1247
imp 745 1248
all 1249
all 1250
all 1251
all 1252
all 1253
all 1254
all 1255
all 1256
all 1257
+ 334 2
= 1259 559
imp 1260 8
all 1261
imp 1262 8
+ 22 2
= 1264 136
imp 1265 8
all 1266
imp 1267 8
* 133 4
s 1269
= 128 1270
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
= 43 333
imp 1284 8
all 1285
imp 1286 8
* 133 659
s 1288
= 50 1289
imp 1290 8
all 1291
imp 1292 8
* 2 1289
+ 1294 12
= 200 1295
imp 1296 8
all 1297
imp 1298 8
imp 1299 8
imp 1293 1300
imp 1301 8
s 1208
+ 1303 2
= 1304 44
imp 1305 8
all 1306
imp 1307 8
imp 1308 72
+ 44 2
= 1310 1208
imp 1311 8
all 1312
imp 1313 8
+ 66 22
= 1315 407
imp 511 257
all 1317
all 1318
= 134 533
imp 1320 8
all 1321
imp 1322 8
+ 538 44
= 12 1324
imp 1325 8
all 1326
imp 1327 8
imp 1328 8
imp 1323 1329
imp 1330 8
imp 1331 8
imp 1319 1332
imp 1333 8
imp 1334 8
imp 216 1335
imp 1336 8
imp 1337 8
all 1338
imp 1339 8
imp 1340 8
all 1341
imp 1342 8
= 128 416
imp 1344 8
all 1345
imp 1346 8
+ 421 25
= 12 1348
imp 1349 8
all 1350
imp 1351 8
imp 1352 8
imp 1347 1353
imp 1354 8
imp 1355 8
imp 414 1356
imp 1357 8
imp 1358 8
imp 216 1359
imp 1360 8
imp 1361 8
all 1362
imp 1363 8
imp 1364 8
all 1365
imp 1366 8
* 362 25
= 1368 12
imp 1369 8
imp 361 1370
imp 1371 8
imp 1372 8
imp 1367 1373
imp 1374 8
imp 1375 8
imp 1343 1376
imp 1377 8
imp 1378 8
imp 1316 1379
imp 1380 8
imp 1381 8
all 1382
imp 1383 8
imp 1384 8
all 1385
imp 1386 8
imp 1387 8
all 1388
imp 1389 8
imp 1390 8
all 1391
imp 1392 8
imp 1314 1393
imp 1394 8
imp 1309 1395
imp 1396 8
= 12 362
imp 1398 8
imp 1397 1399
imp 1400 8
imp 1401 8
imp 1302 1402
imp 1403 8
imp 1404 8
all 1405
imp 1406 8
imp 1407 8
all 1408
imp 1409 8
imp 1410 96
imp 1411 8
imp 1412 8
imp 65 1413
imp 1414 8
imp 1415 8
all 1416
imp 1417 8
imp 1418 8
all 1419
imp 1420 8
imp 1287 1421
all 1422
imp 1423 8
imp 1283 1424
imp 1425 8
imp 1426 8
imp 21 1427
imp 1428 8
imp 1429 8
all 1430
imp 1431 8
imp 1432 8
all 1433
imp 1434 8
= 24 1270
imp 1436 8
all 1437
imp 1438 8
+ 1275 22
= 12 1440
imp 1441 8
all 1442
imp 1443 8
imp 1444 8
imp 1439 1445
imp 1446 8
* 133 170
s 1448
= 50 1449
imp 1450 8
all 1451
imp 1452 8
* 2 1449
+ 1454 12
= 449 1455
imp 1456 8
all 1457
imp 1458 8
imp 1459 8
imp 1453 1460
imp 1461 8
imp 1462 1402
imp 1463 8
imp 1464 8
all 1465
imp 1466 8
imp 1467 8
all 1468
imp 1469 8
imp 1470 96
imp 1471 8
imp 1472 8
imp 65 1473
imp 1474 8
imp 1475 8
all 1476
imp 1477 8
imp 1478 8
all 1479
imp 1480 8
imp 1287 1481
all 1482
imp 1483 8
imp 1447 1484
imp 1485 8
imp 1486 8
imp 21 1487
imp 1488 8
imp 1489 8
all 1490
imp 1491 8
imp 1492 8
all 1493
imp 1494 8
= 12 1
+ 2 68
= 4 1497
imp 1496 1498
imp 1496 8
= 4 2
imp 1500 1501
imp 1502 8
imp 1499 1503
imp 1504 8
imp 1495 1505
imp 1435 1506
imp 1268 1507
all 1508
all 1509
all 1510
= 50 153
imp 1512 8
all 1513
imp 1514 8
* 4 135
s 1516
+ 1517 2
= 1518 243
imp 1519 8
all 1520
imp 1521 8
+ 248 1516
= 25 1523
imp 1524 8
all 1525
imp 1526 8
imp 1527 8
imp 1522 1528
imp 1529 8
imp 237 1530
imp 1515 1531
all 1532
all 1533
* 1303 4
s 1535
= 1259 1536
imp 1537 8
all 1538
imp 1539 8
* 2 1536
+ 1541 333
= 12 1542
imp 1543 8
all 1544
imp 1545 8
imp 1546 8
imp 1540 1547
imp 1548 8
imp 1549 8
imp 1534 1550
imp 1551 8
imp 1552 8
imp 216 1553
imp 1554 8
imp 1555 8
all 1556
imp 1557 8
imp 1558 8
all 1559
imp 1560 8
= 44 68
s 68
* 1563 25
* 1564 22
= 2 1565
imp 1562 1566
imp 1562 8
imp 1568 72
imp 1569 8
imp 1567 1570
imp 1571 8
s 1303
* 1573 4
s 1574
= 134 1575
imp 1576 8
all 1577
imp 1578 8
* 2 1575
+ 1580 44
= 12 1581
imp 1582 8
all 1583
imp 1584 8
imp 1585 8
imp 1579 1586
imp 1587 8
= 43 136
imp 1589 8
all 1590
imp 1591 8
+ 22 135
s 1593
+ 1594 2
s 407
= 1595 1596
imp 1597 8
all 1598
imp 1599 8
= 169 178
imp 1601 8
all 1602
imp 1603 8
s 404
= 176 1605
imp 1604 1606
+ 178 2
= 1608 66
imp 1609 8
all 1610
imp 1611 8
imp 1612 186
imp 1613 8
imp 1607 1614
imp 1615 8
s 178
+ 1617 2
= 1618 66
imp 1619 8
all 1620
imp 1621 8
imp 1622 197
s 659
= 199 1624
= 50 815
imp 1626 8
all 1627
imp 1628 8
imp 1629 257
all 1630
all 1631
s 1109
s 1633
* 1634 4
s 1635
= 134 1636
imp 1637 8
all 1638
imp 1639 8
* 2 1636
+ 1641 44
= 12 1642
imp 1643 8
all 1644
imp 1645 8
imp 1646 8
imp 1640 1647
imp 1648 8
imp 1649 8
imp 1632 1650
imp 1651 8
imp 1652 8
imp 216 1653
imp 1654 8
imp 1655 8
all 1656
imp 1657 8
imp 1658 8
all 1659
imp 1660 8
imp 1661 371
imp 1662 8
imp 1663 8
imp 1625 1664
imp 1665 8
imp 1666 8
all 1667
imp 1668 8
imp 1669 8
all 1670
imp 1671 8
imp 1672 8
all 1673
imp 1674 8
imp 1675 8
all 1676
imp 1677 8
imp 1604 1678
imp 1679 8
imp 1623 1680
imp 1681 8
= 134 291
imp 1683 8
all 1684
imp 1685 8
imp 1686 397
+ 291 2
= 1688 44
imp 1689 8
all 1690
imp 1691 8
+ 170 22
= 1693 66
= 50 1109
imp 1695 8
all 1696
imp 1697 8
imp 1698 257
all 1699
all 1700
* 201 4
s 1702
= 128 1703
imp 1704 8
all 1705
imp 1706 8
* 2 1703
+ 1708 25
= 12 1709
imp 1710 8
all 1711
imp 1712 8
imp 1713 8
imp 1707 1714
imp 1715 8
imp 1716 8
imp 1701 1717
imp 1718 8
imp 1719 8
imp 216 1720
imp 1721 8
imp 1722 8
all 1723
imp 1724 8
imp 1725 8
all 1726
imp 1727 8
imp 1728 483
imp 1729 8
imp 1730 8
imp 441 1731
imp 1732 8
imp 1733 8
imp 1694 1734
imp 1735 8
imp 1736 8
all 1737
imp 1738 8
imp 1739 8
all 1740
imp 1741 8
imp 1742 8
all 1743
imp 1744 8
imp 1745 8
all 1746
imp 1747 8
imp 1692 1748
imp 1749 8
imp 1687 1750
imp 1751 8
= 50 449
imp 1753 8
all 1754
imp 1755 8
* 4 659
s 1757
+ 1758 2
= 1759 243
imp 1760 8
all 1761
imp 1762 8
+ 248 1757
= 25 1764
imp 1765 8
all 1766
imp 1767 8
imp 1768 8
imp 1763 1769
imp 1770 8
imp 237 1771
imp 1756 1772
all 1773
all 1774
* 178 4
s 1776
= 128 1777
imp 1778 8
all 1779
imp 1780 8
* 2 1777
+ 1782 25
= 12 1783
imp 1784 8
all 1785
imp 1786 8
imp 1787 8
imp 1781 1788
imp 1789 8
imp 1790 8
imp 1775 1791
imp 1792 8
imp 1793 8
imp 216 1794
imp 1795 8
imp 1796 8
all 1797
imp 1798 8
imp 1799 8
all 1800
imp 1801 8
* 559 659
s 1803
= 43 1804
imp 1805 8
all 1806
imp 1807 8
* 2 1804
+ 1809 4
= 200 1810
imp 1811 8
all 1812
imp 1813 8
imp 1814 8
imp 1808 1815
imp 1816 8
imp 1817 580
imp 1818 8
imp 1819 8
imp 1802 1820
imp 1821 8
imp 1822 8
imp 1752 1823
imp 1824 8
imp 1825 8
imp 1682 1826
imp 1827 8
imp 1828 8
imp 1616 1829
imp 1830 8
imp 1831 8
all 1832
imp 1833 8
imp 1834 8
all 1835
imp 1836 8
imp 1837 8
all 1838
imp 1839 8
imp 1840 8
all 1841
imp 1842 8
imp 1843 8
all 1844
imp 1845 8
imp 1600 1846
imp 1600 8
imp 1848 72
imp 1849 8
imp 1847 1850
imp 1851 8
imp 1852 96
imp 1853 8
imp 1854 8
imp 65 1855
imp 1856 8
imp 1857 8
all 1858
imp 1859 8
imp 1860 8
all 1861
imp 1862 8
imp 1592 1863
all 1864
imp 1865 8
imp 1588 1866
imp 1867 8
imp 1868 8
imp 21 1869
imp 1870 8
imp 1871 8
all 1872
imp 1873 8
imp 1874 8
all 1875
imp 1876 8
= 128 1575
imp 1878 8
all 1879
imp 1880 8
+ 1580 25
= 12 1882
imp 1883 8
all 1884
imp 1885 8
imp 1886 8
imp 1881 1887
imp 1888 8
* 559 170
s 1890
= 43 1891
imp 1892 8
all 1893
imp 1894 8
* 2 1891
+ 1896 4
= 449 1897
imp 1898 8
all 1899
imp 1900 8
imp 1901 8
imp 1895 1902
imp 1903 8
imp 1904 580
imp 1905 8
imp 1906 8
imp 1802 1907
imp 1908 8
imp 1909 8
imp 1752 1910
imp 1911 8
imp 1912 8
imp 1682 1913
imp 1914 8
imp 1915 8
imp 1616 1916
imp 1917 8
imp 1918 8
all 1919
imp 1920 8
imp 1921 8
all 1922
imp 1923 8
imp 1924 8
all 1925
imp 1926 8
imp 1927 8
all 1928
imp 1929 8
imp 1930 8
all 1931
imp 1932 8
imp 1600 1933
imp 1934 1850
imp 1935 8
imp 1936 96
imp 1937 8
imp 1938 8
imp 65 1939
imp 1940 8
imp 1941 8
all 1942
imp 1943 8
imp 1944 8
all 1945
imp 1946 8
imp 1592 1947
all 1948
imp 1949 8
imp 1889 1950
imp 1951 8
imp 1952 8
imp 21 1953
imp 1954 8
imp 1955 8
all 1956
imp 1957 8
imp 1958 8
all 1959
imp 1960 8
imp 1961 737
imp 1877 1962
imp 1572 1963
imp 1561 1964
imp 1511 1965
imp 1263 1966
all 1967
all 1968
all 1969
all 1970
all 1971
all 1972
all 1973
all 1974
all 1975
all 1976
all 1977
all 1978
s 133
* 1980 4
s 1981
= 24 1982
imp 1983 8
all 1984
imp 1985 8
* 2 1982
+ 1987 22
= 12 1988
imp 1989 8
all 1990
imp 1991 8
imp 1992 8
imp 1986 1993
imp 1994 8
= 43 334
imp 1996 8
all 1997
imp 1998 8
= 12 68
= 2 333
imp 2000 2001
imp 2000 8
imp 2003 72
imp 2004 8
imp 2002 2005
imp 2006 8
imp 2007 96
imp 2008 8
imp 2009 8
imp 65 2010
imp 2011 8
imp 2012 8
all 2013
imp 2014 8
imp 2015 8
all 2016
imp 2017 8
imp 1999 2018
all 2019
imp 2020 8
imp 1995 2021
imp 2022 8
imp 2023 8
imp 21 2024
imp 2025 8
imp 2026 8
all 2027
imp 2028 8
imp 2029 8
all 2030
imp 2031 8
= 2 4
imp 2032 2033
all 2034
all 2035
all 2036
s 159
= 1264 2038
imp 2039 8
all 2040
imp 2041 8
imp 1283 1484
imp 2043 8
imp 2044 8
imp 21 2045
imp 2046 8
imp 2047 8
all 2048
imp 2049 8
imp 2050 8
all 2051
imp 2052 8
* 133 404
s 2054
= 50 2055
imp 2056 8
all 2057
imp 2058 8
* 2 2055
+ 2060 12
= 177 2061
imp 2062 8
all 2063
imp 2064 8
imp 2065 8
imp 2059 2066
imp 2067 8
imp 2068 1402
imp 2069 8
imp 2070 8
all 2071
imp 2072 8
imp 2073 8
all 2074
imp 2075 8
imp 2076 96
imp 2077 8
imp 2078 8
imp 65 2079
imp 2080 8
imp 2081 8
all 2082
imp 2083 8
imp 2084 8
all 2085
imp 2086 8
imp 1287 2087
all 2088
imp 2089 8
imp 1447 2090
imp 2091 8
imp 2092 8
imp 21 2093
imp 2094 8
imp 2095 8
all 2096
imp 2097 8
imp 2098 8
all 2099
imp 2100 8
+ 2 333
= 4 2102
imp 1496 2103
imp 2104 1503
imp 2105 8
imp 2101 2106
imp 2053 2107
imp 2042 2108
all 2109
all 2110
all 2111
= 50 1208
imp 2113 8
all 2114
imp 2115 8
* 4 159
s 2117
+ 2118 2
= 2119 243
imp 2120 8
all 2121
imp 2122 8
+ 248 2117
= 25 2124
imp 2125 8
all 2126
imp 2127 8
imp 2128 8
imp 2123 2129
imp 2130 8
imp 237 2131
imp 2116 2132
all 2133
all 2134
* 559 4
s 2136
= 134 2137
imp 2138 8
all 2139
imp 2140 8
* 2 2137
+ 2142 44
= 12 2143
imp 2144 8
all 2145
imp 2146 8
imp 2147 8
imp 2141 2148
imp 2149 8
imp 2150 8
imp 2135 2151
imp 2152 8
imp 2153 8
imp 216 2154
imp 2155 8
imp 2156 8
all 2157
imp 2158 8
imp 2159 8
all 2160
imp 2161 8
s 559
* 2163 4
s 2164
= 128 2165
imp 2166 8
all 2167
imp 2168 8
* 2 2165
+ 2170 25
= 12 2171
imp 2172 8
all 2173
imp 2174 8
imp 2175 8
imp 2169 2176
imp 2177 8
= 43 2038
imp 2179 8
all 2180
imp 2181 8
s 1596
* 2183 4
s 2184
= 24 2185
imp 2186 8
all 2187
imp 2188 8
* 2 2185
+ 2190 22
= 12 2191
imp 2192 8
all 2193
imp 2194 8
imp 2195 8
imp 2189 2196
imp 2197 8
= 43 164
imp 2199 8
all 2200
imp 2201 8
= 786 531
imp 2203 8
all 2204
imp 2205 8
= 169 1624
imp 2207 8
all 2208
imp 2209 8
= 176 450
imp 2210 2211
+ 1624 2
= 2213 66
imp 2214 8
all 2215
imp 2216 8
imp 2217 186
imp 2218 8
imp 2212 2219
imp 2220 8
s 1624
+ 2222 2
= 2223 66
imp 2224 8
all 2225
imp 2226 8
imp 2227 197
= 199 1633
= 50 827
imp 2230 8
all 2231
imp 2232 8
imp 2233 257
all 2234
all 2235
s 218
* 2237 4
s 2238
= 134 2239
imp 2240 8
all 2241
imp 2242 8
* 2 2239
+ 2244 44
= 12 2245
imp 2246 8
all 2247
imp 2248 8
imp 2249 8
imp 2243 2250
imp 2251 8
imp 2252 8
imp 2236 2253
imp 2254 8
imp 2255 8
imp 216 2256
imp 2257 8
imp 2258 8
all 2259
imp 2260 8
imp 2261 8
all 2262
imp 2263 8
imp 2264 371
imp 2265 8
imp 2266 8
imp 2229 2267
imp 2268 8
imp 2269 8
all 2270
imp 2271 8
imp 2272 8
all 2273
imp 2274 8
imp 2275 8
all 2276
imp 2277 8
imp 2278 8
all 2279
imp 2280 8
imp 2210 2281
imp 2282 8
imp 2228 2283
imp 2284 8
* 4 1109
s 2286
+ 2287 2
= 2288 243
imp 2289 8
all 2290
imp 2291 8
+ 248 2286
= 25 2293
imp 2294 8
all 2295
imp 2296 8
imp 2297 8
imp 2292 2298
imp 2299 8
imp 237 2300
imp 950 2301
all 2302
all 2303
imp 2304 985
imp 2305 8
imp 2306 8
imp 216 2307
imp 2308 8
imp 2309 8
all 2310
imp 2311 8
imp 2312 8
all 2313
imp 2314 8
imp 2315 1127
imp 2316 8
imp 2317 8
imp 946 2318
imp 2319 8
imp 2320 8
imp 2285 2321
imp 2322 8
imp 2323 8
imp 2221 2324
imp 2325 8
imp 2326 8
all 2327
imp 2328 8
imp 2329 8
all 2330
imp 2331 8
imp 2332 8
all 2333
imp 2334 8
imp 2335 8
all 2336
imp 2337 8
imp 2338 8
all 2339
imp 2340 8
imp 2206 2341
imp 2206 8
imp 2343 72
imp 2344 8
imp 2342 2345
imp 2346 8
imp 2347 96
imp 2348 8
imp 2349 8
imp 65 2350
imp 2351 8
imp 2352 8
all 2353
imp 2354 8
imp 2355 8
all 2356
imp 2357 8
imp 2202 2358
all 2359
imp 2360 8
imp 2198 2361
imp 2362 8
imp 2363 8
imp 21 2364
imp 2365 8
imp 2366 8
all 2367
imp 2368 8
imp 2369 8
all 2370
imp 2371 8
imp 2372 96
imp 2373 8
imp 2374 8
imp 65 2375
imp 2376 8
imp 2377 8
all 2378
imp 2379 8
imp 2380 8
all 2381
imp 2382 8
imp 2182 2383
all 2384
imp 2385 8
imp 2178 2386
imp 2387 8
imp 2388 8
imp 21 2389
imp 2390 8
imp 2391 8
all 2392
imp 2393 8
imp 2394 8
all 2395
imp 2396 8
= 24 2165
imp 2398 8
all 2399
imp 2400 8
+ 2170 22
= 12 2402
imp 2403 8
all 2404
imp 2405 8
imp 2406 8
imp 2401 2407
imp 2408 8
imp 2315 583
imp 2410 8
imp 2411 8
imp 946 2412
imp 2413 8
imp 2414 8
imp 2285 2415
imp 2416 8
imp 2417 8
imp 2221 2418
imp 2419 8
imp 2420 8
all 2421
imp 2422 8
imp 2423 8
all 2424
imp 2425 8
imp 2426 8
all 2427
imp 2428 8
imp 2429 8
all 2430
imp 2431 8
imp 2432 8
all 2433
imp 2434 8
imp 2206 2435
imp 2436 2345
imp 2437 8
imp 2438 96
imp 2439 8
imp 2440 8
imp 65 2441
imp 2442 8
imp 2443 8
all 2444
imp 2445 8
imp 2446 8
all 2447
imp 2448 8
imp 2202 2449
all 2450
imp 2451 8
imp 2198 2452
imp 2453 8
imp 2454 8
imp 21 2455
imp 2456 8
imp 2457 8
all 2458
imp 2459 8
imp 2460 8
all 2461
imp 2462 8
imp 2463 96
imp 2464 8
imp 2465 8
imp 65 2466
imp 2467 8
imp 2468 8
all 2469
imp 2470 8
imp 2471 8
all 2472
imp 2473 8
imp 2182 2474
all 2475
imp 2476 8
imp 2409 2477
imp 2478 8
imp 2479 8
imp 21 2480
imp 2481 8
imp 2482 8
all 2483
imp 2484 8
imp 2485 8
all 2486
imp 2487 8
* 133 22
* 2489 12
+ 2 2490
= 4 2491
imp 2488 2492
imp 2397 2493
imp 2162 2494
imp 2112 2495
all 2496
all 2497
all 2498
all 2499
all 2500
all 2501
all 2502
all 2503
all 2504
all 2505
imp 2037 2506
imp 1979 2507
imp 1258 2508
imp 127 2509"
noncomputable def certificate : Peanis.Proof :=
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
all 126
imp 127 127
+ 26 2
= 129 44
imp 130 8
all 131
imp 132 8
s 44
+ 134 2
v n11
s 136
s 137
* 138 4
s 139
= 135 140
imp 141 8
all 142
imp 143 8
* 2 140
+ 145 44
= 12 146
imp 147 8
all 148
imp 149 8
imp 150 8
imp 144 151
imp 152 8
v n12
s 154
= 43 155
imp 156 8
all 157
imp 158 8
v n9
+ 22 160
s 161
+ 162 2
v n14
s 164
= 163 165
imp 166 8
all 167
imp 168 8
+ 66 2
v n19
s 171
= 170 172
imp 173 8
all 174
imp 175 8
+ 68 25
v n18
s 178
= 177 179
imp 176 180
+ 172 2
= 182 66
imp 183 8
all 184
imp 185 8
= 25 0
imp 186 187
imp 188 8
imp 181 189
imp 190 8
s 172
+ 192 2
= 193 66
imp 194 8
all 195
imp 196 8
= 22 0
imp 197 198
+ 136 22
v n22
s 201
= 200 202
s 1
+ 204 2
= 205 6
imp 206 8
all 207
imp 208 8
+ 13 1
= 12 210
imp 211 8
all 212
imp 213 8
imp 214 8
imp 209 215
imp 216 8
v n27
s 218
= 50 219
imp 220 8
all 221
imp 222 8
* 49 22
s 224
= 43 225
imp 226 8
all 227
imp 228 8
* 2 225
+ 230 4
= 25 231
imp 232 8
all 233
imp 234 8
imp 235 8
imp 229 236
imp 237 8
* 49 4
s 239
+ 240 2
s 49
* 242 22
s 243
= 241 244
imp 245 8
all 246
imp 247 8
* 2 244
+ 249 239
= 25 250
imp 251 8
all 252
imp 253 8
imp 254 8
imp 248 255
imp 256 8
imp 238 257
imp 223 258
all 259
all 260
v n25
s 262
s 263
* 264 4
s 265
= 135 266
imp 267 8
all 268
imp 269 8
* 2 266
+ 271 44
= 12 272
imp 273 8
all 274
imp 275 8
imp 276 8
imp 270 277
imp 278 8
imp 279 8
imp 261 280
imp 281 8
imp 282 8
imp 217 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
v n16
= 50 292
imp 293 8
all 294
imp 295 8
imp 296 258
all 297
all 298
* 165 4
s 300
= 129 301
imp 302 8
all 303
imp 304 8
* 2 301
+ 306 25
= 12 307
imp 308 8
all 309
imp 310 8
imp 311 8
imp 305 312
imp 313 8
imp 314 8
imp 299 315
imp 316 8
imp 317 8
imp 217 318
imp 319 8
imp 320 8
all 321
imp 322 8
imp 323 8
all 324
imp 325 8
= 50 66
imp 327 8
all 328
imp 329 8
imp 330 258
all 331
all 332
v n6
s 334
* 335 4
s 336
= 24 337
imp 338 8
all 339
imp 340 8
* 2 337
+ 342 22
= 12 343
imp 344 8
all 345
imp 346 8
imp 347 8
imp 341 348
imp 349 8
imp 350 8
imp 333 351
imp 352 8
imp 353 8
imp 217 354
imp 355 8
imp 356 8
all 357
imp 358 8
imp 359 8
all 360
imp 361 8
* 4 2
* 363 68
= 364 12
imp 365 8
imp 362 366
imp 367 8
imp 368 8
imp 326 369
imp 370 8
imp 371 8
imp 291 372
imp 373 8
imp 374 8
imp 203 375
imp 376 8
imp 377 8
all 378
imp 379 8
imp 380 8
all 381
imp 382 8
imp 383 8
all 384
imp 385 8
imp 386 8
all 387
imp 388 8
imp 176 389
imp 390 8
imp 199 391
imp 392 8
= 135 164
imp 394 8
all 395
imp 396 8
= 12 0
imp 397 398
+ 164 2
= 400 44
imp 401 8
all 402
imp 403 8
v n17
+ 405 22
= 406 66
v n13
= 50 408
imp 409 8
all 410
imp 411 8
imp 412 258
all 413
all 414
* 137 4
s 416
= 135 417
imp 418 8
all 419
imp 420 8
* 2 417
+ 422 44
= 12 423
imp 424 8
all 425
imp 426 8
imp 427 8
imp 421 428
imp 429 8
imp 430 8
imp 415 431
imp 432 8
imp 433 8
imp 217 434
imp 435 8
imp 436 8
all 437
imp 438 8
imp 439 8
all 440
imp 441 8
= 50 201
imp 443 8
all 444
imp 445 8
imp 446 258
all 447
all 448
v n20
s 450
* 451 4
s 452
= 129 453
imp 454 8
all 455
imp 456 8
* 2 453
+ 458 25
= 12 459
imp 460 8
all 461
imp 462 8
imp 463 8
imp 457 464
imp 465 8
imp 466 8
imp 449 467
imp 468 8
imp 469 8
imp 217 470
imp 471 8
imp 472 8
all 473
imp 474 8
imp 475 8
all 476
imp 477 8
* 363 334
= 479 12
imp 480 8
imp 362 481
imp 482 8
imp 483 8
imp 478 484
imp 485 8
imp 486 8
imp 442 487
imp 488 8
imp 489 8
imp 407 490
imp 491 8
imp 492 8
all 493
imp 494 8
imp 495 8
all 496
imp 497 8
imp 498 8
all 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 404 504
imp 505 8
imp 399 506
imp 507 8
= 50 178
imp 509 8
all 510
imp 511 8
* 4 201
s 513
+ 514 2
= 515 244
imp 516 8
all 517
imp 518 8
+ 249 513
= 25 520
imp 521 8
all 522
imp 523 8
imp 524 8
imp 519 525
imp 526 8
imp 238 527
imp 512 528
all 529
all 530
s 292
* 532 4
s 533
= 129 534
imp 535 8
all 536
imp 537 8
* 2 534
+ 539 25
= 12 540
imp 541 8
all 542
imp 543 8
imp 544 8
imp 538 545
imp 546 8
imp 547 8
imp 531 548
imp 549 8
imp 550 8
imp 217 551
imp 552 8
imp 553 8
all 554
imp 555 8
imp 556 8
all 557
imp 558 8
s 66
* 560 201
s 561
= 43 562
imp 563 8
all 564
imp 565 8
v n23
* 2 562
+ 568 4
= 567 569
imp 570 8
all 571
imp 572 8
imp 573 8
imp 566 574
imp 575 8
* 22 12
* 577 4
* 578 2
= 44 579
imp 580 8
imp 576 581
imp 582 8
imp 583 8
imp 559 584
imp 585 8
imp 586 8
imp 508 587
imp 588 8
imp 589 8
imp 393 590
imp 591 8
imp 592 8
imp 191 593
imp 594 8
imp 595 8
all 596
imp 597 8
imp 598 8
all 599
imp 600 8
imp 601 8
all 602
imp 603 8
imp 604 8
all 605
imp 606 8
imp 607 8
all 608
imp 609 8
imp 169 610
imp 169 8
imp 612 72
imp 613 8
imp 611 614
imp 615 8
imp 616 96
imp 617 8
imp 618 8
imp 65 619
imp 620 8
imp 621 8
all 622
imp 623 8
imp 624 8
all 625
imp 626 8
imp 159 627
all 628
imp 629 8
imp 153 630
imp 631 8
imp 632 8
imp 21 633
imp 634 8
imp 635 8
all 636
imp 637 8
imp 638 8
all 639
imp 640 8
= 129 140
imp 642 8
all 643
imp 644 8
+ 145 25
= 12 646
imp 647 8
all 648
imp 649 8
imp 650 8
imp 645 651
imp 652 8
* 560 450
s 654
= 43 655
imp 656 8
all 657
imp 658 8
v n21
* 2 655
+ 661 4
= 660 662
imp 663 8
all 664
imp 665 8
imp 666 8
imp 659 667
imp 668 8
imp 669 581
imp 670 8
imp 671 8
imp 559 672
imp 673 8
imp 674 8
imp 508 675
imp 676 8
imp 677 8
imp 393 678
imp 679 8
imp 680 8
imp 191 681
imp 682 8
imp 683 8
all 684
imp 685 8
imp 686 8
all 687
imp 688 8
imp 689 8
all 690
imp 691 8
imp 692 8
all 693
imp 694 8
imp 695 8
all 696
imp 697 8
imp 169 698
imp 699 614
imp 700 8
imp 701 96
imp 702 8
imp 703 8
imp 65 704
imp 705 8
imp 706 8
all 707
imp 708 8
imp 709 8
all 710
imp 711 8
imp 159 712
all 713
imp 714 8
imp 653 715
imp 716 8
imp 717 8
imp 21 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 723 8
all 724
imp 725 8
= 22 66
* 560 334
* 728 44
= 2 729
imp 727 730
imp 727 8
imp 732 72
imp 733 8
imp 731 734
imp 735 8
+ 4 2
= 12 737
imp 736 738
imp 726 739
imp 641 740
imp 133 741
all 742
all 743
all 744
all 745
= 135 337
imp 747 8
all 748
imp 749 8
+ 342 44
= 12 751
imp 752 8
all 753
imp 754 8
imp 755 8
imp 750 756
imp 757 8
= 43 68
imp 759 8
all 760
imp 761 8
v n15
s 763
s 764
* 765 4
s 766
= 24 767
imp 768 8
all 769
imp 770 8
* 2 767
+ 772 22
= 12 773
imp 774 8
all 775
imp 776 8
imp 777 8
imp 771 778
imp 779 8
= 43 532
imp 781 8
all 782
imp 783 8
+ 22 66
s 785
+ 786 2
= 787 179
imp 788 8
all 789
imp 790 8
s 567
= 170 792
imp 793 8
all 794
imp 795 8
= 177 202
imp 796 797
+ 792 2
= 799 66
imp 800 8
all 801
imp 802 8
imp 803 187
imp 804 8
imp 798 805
imp 806 8
s 792
+ 808 2
= 809 66
imp 810 8
all 811
imp 812 8
imp 813 198
v n26
s 815
= 200 816
v n31
s 818
= 50 819
imp 820 8
all 821
imp 822 8
imp 823 258
all 824
all 825
v n29
s 827
s 828
* 829 4
s 830
= 135 831
imp 832 8
all 833
imp 834 8
* 2 831
+ 836 44
= 12 837
imp 838 8
all 839
imp 840 8
imp 841 8
imp 835 842
imp 843 8
imp 844 8
imp 826 845
imp 846 8
imp 847 8
imp 217 848
imp 849 8
imp 850 8
all 851
imp 852 8
imp 853 8
all 854
imp 855 8
imp 856 372
imp 857 8
imp 858 8
imp 817 859
imp 860 8
imp 861 8
all 862
imp 863 8
imp 864 8
all 865
imp 866 8
imp 867 8
all 868
imp 869 8
imp 870 8
all 871
imp 872 8
imp 796 873
imp 874 8
imp 814 875
imp 876 8
= 135 408
imp 878 8
all 879
imp 880 8
imp 881 398
+ 408 2
= 883 44
imp 884 8
all 885
imp 886 8
+ 292 22
= 888 66
= 50 660
imp 890 8
all 891
imp 892 8
imp 893 258
all 894
all 895
* 172 4
s 897
= 129 898
imp 899 8
all 900
imp 901 8
* 2 898
+ 903 25
= 12 904
imp 905 8
all 906
imp 907 8
imp 908 8
imp 902 909
imp 910 8
imp 911 8
imp 896 912
imp 913 8
imp 914 8
imp 217 915
imp 916 8
imp 917 8
all 918
imp 919 8
imp 920 8
all 921
imp 922 8
imp 923 484
imp 924 8
imp 925 8
imp 442 926
imp 927 8
imp 928 8
imp 889 929
imp 930 8
imp 931 8
all 932
imp 933 8
imp 934 8
all 935
imp 936 8
imp 937 8
all 938
imp 939 8
imp 940 8
all 941
imp 942 8
imp 887 943
imp 944 8
imp 882 945
imp 946 8
= 50 405
imp 948 8
all 949
imp 950 8
* 4 815
s 952
+ 953 2
= 954 244
imp 955 8
all 956
imp 957 8
+ 249 952
= 25 959
imp 960 8
all 961
imp 962 8
imp 963 8
imp 958 964
imp 965 8
imp 238 966
imp 951 967
all 968
all 969
* 764 4
s 971
= 129 972
imp 973 8
all 974
imp 975 8
* 2 972
+ 977 25
= 12 978
imp 979 8
all 980
imp 981 8
imp 982 8
imp 976 983
imp 984 8
imp 985 8
imp 970 986
imp 987 8
imp 988 8
imp 217 989
imp 990 8
imp 991 8
all 992
imp 993 8
imp 994 8
all 995
imp 996 8
* 560 815
s 998
= 43 999
imp 1000 8
all 1001
imp 1002 8
* 2 999
+ 1004 4
= 218 1005
imp 1006 8
all 1007
imp 1008 8
imp 1009 8
imp 1003 1010
imp 1011 8
imp 1012 581
imp 1013 8
imp 1014 8
imp 997 1015
imp 1016 8
imp 1017 8
imp 947 1018
imp 1019 8
imp 1020 8
imp 877 1021
imp 1022 8
imp 1023 8
imp 807 1024
imp 1025 8
imp 1026 8
all 1027
imp 1028 8
imp 1029 8
all 1030
imp 1031 8
imp 1032 8
all 1033
imp 1034 8
imp 1035 8
all 1036
imp 1037 8
imp 1038 8
all 1039
imp 1040 8
imp 791 1041
imp 791 8
imp 1043 72
imp 1044 8
imp 1042 1045
imp 1046 8
imp 1047 96
imp 1048 8
imp 1049 8
imp 65 1050
imp 1051 8
imp 1052 8
all 1053
imp 1054 8
imp 1055 8
all 1056
imp 1057 8
imp 784 1058
all 1059
imp 1060 8
imp 780 1061
imp 1062 8
imp 1063 8
imp 21 1064
imp 1065 8
imp 1066 8
all 1067
imp 1068 8
imp 1069 8
all 1070
imp 1071 8
imp 1072 96
imp 1073 8
imp 1074 8
imp 65 1075
imp 1076 8
imp 1077 8
all 1078
imp 1079 8
imp 1080 8
all 1081
imp 1082 8
imp 762 1083
all 1084
imp 1085 8
imp 758 1086
imp 1087 8
imp 1088 8
imp 21 1089
imp 1090 8
imp 1091 8
all 1092
imp 1093 8
imp 1094 8
all 1095
imp 1096 8
= 129 337
imp 1098 8
all 1099
imp 1100 8
+ 342 25
= 12 1102
imp 1103 8
all 1104
imp 1105 8
imp 1106 8
imp 1101 1107
imp 1108 8
v n24
* 560 1110
s 1111
= 43 1112
imp 1113 8
all 1114
imp 1115 8
* 2 1112
+ 1117 4
= 262 1118
imp 1119 8
all 1120
imp 1121 8
imp 1122 8
imp 1116 1123
imp 1124 8
imp 1125 581
imp 1126 8
imp 1127 8
imp 997 1128
imp 1129 8
imp 1130 8
imp 947 1131
imp 1132 8
imp 1133 8
imp 877 1134
imp 1135 8
imp 1136 8
imp 807 1137
imp 1138 8
imp 1139 8
all 1140
imp 1141 8
imp 1142 8
all 1143
imp 1144 8
imp 1145 8
all 1146
imp 1147 8
imp 1148 8
all 1149
imp 1150 8
imp 1151 8
all 1152
imp 1153 8
imp 791 1154
imp 1155 1045
imp 1156 8
imp 1157 96
imp 1158 8
imp 1159 8
imp 65 1160
imp 1161 8
imp 1162 8
all 1163
imp 1164 8
imp 1165 8
all 1166
imp 1167 8
imp 784 1168
all 1169
imp 1170 8
imp 780 1171
imp 1172 8
imp 1173 8
imp 21 1174
imp 1175 8
imp 1176 8
all 1177
imp 1178 8
imp 1179 8
all 1180
imp 1181 8
imp 1182 96
imp 1183 8
imp 1184 8
imp 65 1185
imp 1186 8
imp 1187 8
all 1188
imp 1189 8
imp 1190 8
all 1191
imp 1192 8
imp 762 1193
all 1194
imp 1195 8
imp 1109 1196
imp 1197 8
imp 1198 8
imp 21 1199
imp 1200 8
imp 1201 8
all 1202
imp 1203 8
imp 1204 8
all 1205
imp 1206 8
= 12 154
v n10
* 155 1209
* 1210 160
= 2 1211
imp 1208 1212
imp 1208 8
imp 1214 72
imp 1215 8
imp 1213 1216
imp 1217 8
imp 1218 96
imp 1219 8
imp 1220 8
imp 65 1221
imp 1222 8
imp 1223 8
all 1224
imp 1225 8
imp 1226 8
all 1227
imp 1228 8
imp 762 1229
all 1230
imp 1231 8
imp 350 1232
imp 1233 8
imp 1234 8
imp 21 1235
imp 1236 8
imp 1237 8
all 1238
imp 1239 8
imp 1240 8
all 1241
imp 1242 8
imp 1243 738
imp 1207 1244
imp 1097 1245
all 1246
all 1247
all 1248
imp 746 1249
all 1250
all 1251
all 1252
all 1253
all 1254
all 1255
all 1256
all 1257
all 1258
imp 1259 1259
+ 335 2
= 1261 560
imp 1262 8
all 1263
imp 1264 8
+ 22 2
= 1266 137
imp 1267 8
all 1268
imp 1269 8
* 134 4
s 1271
= 129 1272
imp 1273 8
all 1274
imp 1275 8
* 2 1272
+ 1277 25
= 12 1278
imp 1279 8
all 1280
imp 1281 8
imp 1282 8
imp 1276 1283
imp 1284 8
= 43 334
imp 1286 8
all 1287
imp 1288 8
* 134 660
s 1290
= 50 1291
imp 1292 8
all 1293
imp 1294 8
* 2 1291
+ 1296 12
= 201 1297
imp 1298 8
all 1299
imp 1300 8
imp 1301 8
imp 1295 1302
imp 1303 8
s 1209
+ 1305 2
= 1306 44
imp 1307 8
all 1308
imp 1309 8
imp 1310 72
+ 44 2
= 1312 1209
imp 1313 8
all 1314
imp 1315 8
+ 66 22
= 1317 408
imp 512 258
all 1319
all 1320
= 135 534
imp 1322 8
all 1323
imp 1324 8
+ 539 44
= 12 1326
imp 1327 8
all 1328
imp 1329 8
imp 1330 8
imp 1325 1331
imp 1332 8
imp 1333 8
imp 1321 1334
imp 1335 8
imp 1336 8
imp 217 1337
imp 1338 8
imp 1339 8
all 1340
imp 1341 8
imp 1342 8
all 1343
imp 1344 8
= 129 417
imp 1346 8
all 1347
imp 1348 8
+ 422 25
= 12 1350
imp 1351 8
all 1352
imp 1353 8
imp 1354 8
imp 1349 1355
imp 1356 8
imp 1357 8
imp 415 1358
imp 1359 8
imp 1360 8
imp 217 1361
imp 1362 8
imp 1363 8
all 1364
imp 1365 8
imp 1366 8
all 1367
imp 1368 8
* 363 25
= 1370 12
imp 1371 8
imp 362 1372
imp 1373 8
imp 1374 8
imp 1369 1375
imp 1376 8
imp 1377 8
imp 1345 1378
imp 1379 8
imp 1380 8
imp 1318 1381
imp 1382 8
imp 1383 8
all 1384
imp 1385 8
imp 1386 8
all 1387
imp 1388 8
imp 1389 8
all 1390
imp 1391 8
imp 1392 8
all 1393
imp 1394 8
imp 1316 1395
imp 1396 8
imp 1311 1397
imp 1398 8
= 12 363
imp 1400 8
imp 1399 1401
imp 1402 8
imp 1403 8
imp 1304 1404
imp 1405 8
imp 1406 8
all 1407
imp 1408 8
imp 1409 8
all 1410
imp 1411 8
imp 1412 96
imp 1413 8
imp 1414 8
imp 65 1415
imp 1416 8
imp 1417 8
all 1418
imp 1419 8
imp 1420 8
all 1421
imp 1422 8
imp 1289 1423
all 1424
imp 1425 8
imp 1285 1426
imp 1427 8
imp 1428 8
imp 21 1429
imp 1430 8
imp 1431 8
all 1432
imp 1433 8
imp 1434 8
all 1435
imp 1436 8
= 24 1272
imp 1438 8
all 1439
imp 1440 8
+ 1277 22
= 12 1442
imp 1443 8
all 1444
imp 1445 8
imp 1446 8
imp 1441 1447
imp 1448 8
* 134 171
s 1450
= 50 1451
imp 1452 8
all 1453
imp 1454 8
* 2 1451
+ 1456 12
= 450 1457
imp 1458 8
all 1459
imp 1460 8
imp 1461 8
imp 1455 1462
imp 1463 8
imp 1464 1404
imp 1465 8
imp 1466 8
all 1467
imp 1468 8
imp 1469 8
all 1470
imp 1471 8
imp 1472 96
imp 1473 8
imp 1474 8
imp 65 1475
imp 1476 8
imp 1477 8
all 1478
imp 1479 8
imp 1480 8
all 1481
imp 1482 8
imp 1289 1483
all 1484
imp 1485 8
imp 1449 1486
imp 1487 8
imp 1488 8
imp 21 1489
imp 1490 8
imp 1491 8
all 1492
imp 1493 8
imp 1494 8
all 1495
imp 1496 8
= 12 1
+ 2 68
= 4 1499
imp 1498 1500
imp 1498 8
= 4 2
imp 1502 1503
imp 1504 8
imp 1501 1505
imp 1506 8
imp 1497 1507
imp 1437 1508
imp 1270 1509
all 1510
all 1511
all 1512
= 50 154
imp 1514 8
all 1515
imp 1516 8
* 4 136
s 1518
+ 1519 2
= 1520 244
imp 1521 8
all 1522
imp 1523 8
+ 249 1518
= 25 1525
imp 1526 8
all 1527
imp 1528 8
imp 1529 8
imp 1524 1530
imp 1531 8
imp 238 1532
imp 1517 1533
all 1534
all 1535
* 1305 4
s 1537
= 1261 1538
imp 1539 8
all 1540
imp 1541 8
* 2 1538
+ 1543 334
= 12 1544
imp 1545 8
all 1546
imp 1547 8
imp 1548 8
imp 1542 1549
imp 1550 8
imp 1551 8
imp 1536 1552
imp 1553 8
imp 1554 8
imp 217 1555
imp 1556 8
imp 1557 8
all 1558
imp 1559 8
imp 1560 8
all 1561
imp 1562 8
= 44 68
s 68
* 1565 25
* 1566 22
= 2 1567
imp 1564 1568
imp 1564 8
imp 1570 72
imp 1571 8
imp 1569 1572
imp 1573 8
s 1305
* 1575 4
s 1576
= 135 1577
imp 1578 8
all 1579
imp 1580 8
* 2 1577
+ 1582 44
= 12 1583
imp 1584 8
all 1585
imp 1586 8
imp 1587 8
imp 1581 1588
imp 1589 8
= 43 137
imp 1591 8
all 1592
imp 1593 8
+ 22 136
s 1595
+ 1596 2
s 408
= 1597 1598
imp 1599 8
all 1600
imp 1601 8
= 170 179
imp 1603 8
all 1604
imp 1605 8
s 405
= 177 1607
imp 1606 1608
+ 179 2
= 1610 66
imp 1611 8
all 1612
imp 1613 8
imp 1614 187
imp 1615 8
imp 1609 1616
imp 1617 8
s 179
+ 1619 2
= 1620 66
imp 1621 8
all 1622
imp 1623 8
imp 1624 198
s 660
= 200 1626
= 50 816
imp 1628 8
all 1629
imp 1630 8
imp 1631 258
all 1632
all 1633
s 1110
s 1635
* 1636 4
s 1637
= 135 1638
imp 1639 8
all 1640
imp 1641 8
* 2 1638
+ 1643 44
= 12 1644
imp 1645 8
all 1646
imp 1647 8
imp 1648 8
imp 1642 1649
imp 1650 8
imp 1651 8
imp 1634 1652
imp 1653 8
imp 1654 8
imp 217 1655
imp 1656 8
imp 1657 8
all 1658
imp 1659 8
imp 1660 8
all 1661
imp 1662 8
imp 1663 372
imp 1664 8
imp 1665 8
imp 1627 1666
imp 1667 8
imp 1668 8
all 1669
imp 1670 8
imp 1671 8
all 1672
imp 1673 8
imp 1674 8
all 1675
imp 1676 8
imp 1677 8
all 1678
imp 1679 8
imp 1606 1680
imp 1681 8
imp 1625 1682
imp 1683 8
= 135 292
imp 1685 8
all 1686
imp 1687 8
imp 1688 398
+ 292 2
= 1690 44
imp 1691 8
all 1692
imp 1693 8
+ 171 22
= 1695 66
= 50 1110
imp 1697 8
all 1698
imp 1699 8
imp 1700 258
all 1701
all 1702
* 202 4
s 1704
= 129 1705
imp 1706 8
all 1707
imp 1708 8
* 2 1705
+ 1710 25
= 12 1711
imp 1712 8
all 1713
imp 1714 8
imp 1715 8
imp 1709 1716
imp 1717 8
imp 1718 8
imp 1703 1719
imp 1720 8
imp 1721 8
imp 217 1722
imp 1723 8
imp 1724 8
all 1725
imp 1726 8
imp 1727 8
all 1728
imp 1729 8
imp 1730 484
imp 1731 8
imp 1732 8
imp 442 1733
imp 1734 8
imp 1735 8
imp 1696 1736
imp 1737 8
imp 1738 8
all 1739
imp 1740 8
imp 1741 8
all 1742
imp 1743 8
imp 1744 8
all 1745
imp 1746 8
imp 1747 8
all 1748
imp 1749 8
imp 1694 1750
imp 1751 8
imp 1689 1752
imp 1753 8
= 50 450
imp 1755 8
all 1756
imp 1757 8
* 4 660
s 1759
+ 1760 2
= 1761 244
imp 1762 8
all 1763
imp 1764 8
+ 249 1759
= 25 1766
imp 1767 8
all 1768
imp 1769 8
imp 1770 8
imp 1765 1771
imp 1772 8
imp 238 1773
imp 1758 1774
all 1775
all 1776
* 179 4
s 1778
= 129 1779
imp 1780 8
all 1781
imp 1782 8
* 2 1779
+ 1784 25
= 12 1785
imp 1786 8
all 1787
imp 1788 8
imp 1789 8
imp 1783 1790
imp 1791 8
imp 1792 8
imp 1777 1793
imp 1794 8
imp 1795 8
imp 217 1796
imp 1797 8
imp 1798 8
all 1799
imp 1800 8
imp 1801 8
all 1802
imp 1803 8
* 560 660
s 1805
= 43 1806
imp 1807 8
all 1808
imp 1809 8
* 2 1806
+ 1811 4
= 201 1812
imp 1813 8
all 1814
imp 1815 8
imp 1816 8
imp 1810 1817
imp 1818 8
imp 1819 581
imp 1820 8
imp 1821 8
imp 1804 1822
imp 1823 8
imp 1824 8
imp 1754 1825
imp 1826 8
imp 1827 8
imp 1684 1828
imp 1829 8
imp 1830 8
imp 1618 1831
imp 1832 8
imp 1833 8
all 1834
imp 1835 8
imp 1836 8
all 1837
imp 1838 8
imp 1839 8
all 1840
imp 1841 8
imp 1842 8
all 1843
imp 1844 8
imp 1845 8
all 1846
imp 1847 8
imp 1602 1848
imp 1602 8
imp 1850 72
imp 1851 8
imp 1849 1852
imp 1853 8
imp 1854 96
imp 1855 8
imp 1856 8
imp 65 1857
imp 1858 8
imp 1859 8
all 1860
imp 1861 8
imp 1862 8
all 1863
imp 1864 8
imp 1594 1865
all 1866
imp 1867 8
imp 1590 1868
imp 1869 8
imp 1870 8
imp 21 1871
imp 1872 8
imp 1873 8
all 1874
imp 1875 8
imp 1876 8
all 1877
imp 1878 8
= 129 1577
imp 1880 8
all 1881
imp 1882 8
+ 1582 25
= 12 1884
imp 1885 8
all 1886
imp 1887 8
imp 1888 8
imp 1883 1889
imp 1890 8
* 560 171
s 1892
= 43 1893
imp 1894 8
all 1895
imp 1896 8
* 2 1893
+ 1898 4
= 450 1899
imp 1900 8
all 1901
imp 1902 8
imp 1903 8
imp 1897 1904
imp 1905 8
imp 1906 581
imp 1907 8
imp 1908 8
imp 1804 1909
imp 1910 8
imp 1911 8
imp 1754 1912
imp 1913 8
imp 1914 8
imp 1684 1915
imp 1916 8
imp 1917 8
imp 1618 1918
imp 1919 8
imp 1920 8
all 1921
imp 1922 8
imp 1923 8
all 1924
imp 1925 8
imp 1926 8
all 1927
imp 1928 8
imp 1929 8
all 1930
imp 1931 8
imp 1932 8
all 1933
imp 1934 8
imp 1602 1935
imp 1936 1852
imp 1937 8
imp 1938 96
imp 1939 8
imp 1940 8
imp 65 1941
imp 1942 8
imp 1943 8
all 1944
imp 1945 8
imp 1946 8
all 1947
imp 1948 8
imp 1594 1949
all 1950
imp 1951 8
imp 1891 1952
imp 1953 8
imp 1954 8
imp 21 1955
imp 1956 8
imp 1957 8
all 1958
imp 1959 8
imp 1960 8
all 1961
imp 1962 8
imp 1963 738
imp 1879 1964
imp 1574 1965
imp 1563 1966
imp 1513 1967
imp 1265 1968
all 1969
all 1970
all 1971
all 1972
all 1973
all 1974
all 1975
all 1976
all 1977
all 1978
all 1979
all 1980
imp 1981 1981
s 134
* 1983 4
s 1984
= 24 1985
imp 1986 8
all 1987
imp 1988 8
* 2 1985
+ 1990 22
= 12 1991
imp 1992 8
all 1993
imp 1994 8
imp 1995 8
imp 1989 1996
imp 1997 8
= 43 335
imp 1999 8
all 2000
imp 2001 8
= 12 68
= 2 334
imp 2003 2004
imp 2003 8
imp 2006 72
imp 2007 8
imp 2005 2008
imp 2009 8
imp 2010 96
imp 2011 8
imp 2012 8
imp 65 2013
imp 2014 8
imp 2015 8
all 2016
imp 2017 8
imp 2018 8
all 2019
imp 2020 8
imp 2002 2021
all 2022
imp 2023 8
imp 1998 2024
imp 2025 8
imp 2026 8
imp 21 2027
imp 2028 8
imp 2029 8
all 2030
imp 2031 8
imp 2032 8
all 2033
imp 2034 8
= 2 4
imp 2035 2036
all 2037
all 2038
all 2039
imp 2040 2040
s 160
s 2042
* 2043 4
s 2044
= 24 2045
imp 2046 8
all 2047
imp 2048 8
* 2 2045
+ 2050 22
= 12 2051
imp 2052 8
all 2053
imp 2054 8
imp 2055 8
imp 2049 2056
imp 2057 8
= 43 1305
imp 2059 8
all 2060
imp 2061 8
= 12 136
* 137 160
* 2064 66
= 2 2065
imp 2063 2066
imp 2063 8
imp 2068 72
imp 2069 8
imp 2067 2070
imp 2071 8
imp 2072 96
imp 2073 8
imp 2074 8
imp 65 2075
imp 2076 8
imp 2077 8
all 2078
imp 2079 8
imp 2080 8
all 2081
imp 2082 8
imp 2062 2083
all 2084
imp 2085 8
imp 2058 2086
imp 2087 8
imp 2088 8
imp 21 2089
imp 2090 8
imp 2091 8
all 2092
imp 2093 8
imp 2094 8
all 2095
imp 2096 8
imp 2097 8
all 2098
imp 48 1229
all 2100
imp 2101 8
imp 41 2102
imp 2103 8
imp 2104 8
imp 21 2105
imp 2106 8
imp 2107 8
all 2108
imp 2109 8
imp 2110 8
all 2111
imp 2112 8
imp 2113 8
all 2114
imp 2115 8
= 12 408
imp 2117 69
imp 2117 8
imp 2119 72
imp 2120 8
imp 2118 2121
imp 2122 8
imp 2123 96
imp 2124 8
imp 2125 8
imp 65 2126
imp 2127 8
imp 2128 8
all 2129
imp 2130 8
imp 2131 8
all 2132
imp 2133 8
imp 48 2134
all 2135
imp 2136 8
imp 41 2137
imp 2138 8
imp 2139 8
imp 21 2140
imp 2141 8
imp 2142 8
all 2143
imp 2144 8
imp 2145 8
all 2146
imp 2147 8
imp 2148 8
all 2149
imp 2150 8
all 2151
* 134 22
* 2153 12
hyp
mp 127 2155 2155
spec 126 44 2156
spec 2152 2154 2157
spec 2116 134 2158
* 335 25
* 2160 22
+ 4 2161
= 12 2162
= 22 2
+ 12 2
* 1565 44
* 2166 25
+ 12 2167
= 2165 2168
= 24 1577
imp 2170 8
all 2171
imp 2172 8
+ 1582 22
= 12 2174
imp 2175 8
all 2176
imp 2177 8
imp 2178 8
imp 2173 2179
imp 2180 8
imp 1594 1229
all 2182
imp 2183 8
imp 2181 2184
imp 2185 8
imp 2186 8
imp 21 2187
imp 2188 8
imp 2189 8
all 2190
imp 2191 8
imp 2192 8
all 2193
imp 2194 8
= 2 2167
imp 2195 2196
= 24 140
imp 2198 8
all 2199
imp 2200 8
+ 145 22
= 12 2202
imp 2203 8
all 2204
imp 2205 8
imp 2206 8
imp 2201 2207
imp 2208 8
imp 2117 2004
imp 2210 2121
imp 2211 8
imp 2212 96
imp 2213 8
imp 2214 8
imp 65 2215
imp 2216 8
imp 2217 8
all 2218
imp 2219 8
imp 2220 8
all 2221
imp 2222 8
imp 159 2223
all 2224
imp 2225 8
imp 2209 2226
imp 2227 8
imp 2228 8
imp 21 2229
imp 2230 8
imp 2231 8
all 2232
imp 2233 8
imp 2234 8
all 2235
imp 2236 8
imp 2237 2036
all 2238
mp 2040 2155 2155
spec 2039 334 2240
spec 2239 2161 2241
spec 2197 2 2242
mp 2097 2243 2155
refl 2
law 2245
subst 2036 2 2161 2244 2246
refl 2162
law 2248
subst 2169 2161 2 2247 2249
= 129 2045
imp 2251 8
all 2252
imp 2253 8
+ 2050 25
= 12 2255
imp 2256 8
all 2257
imp 2258 8
imp 2259 8
imp 2254 2260
imp 2261 8
s 165
* 2263 4
s 2264
= 24 2265
imp 2266 8
all 2267
imp 2268 8
* 2 2265
+ 2270 22
= 12 2271
imp 2272 8
all 2273
imp 2274 8
imp 2275 8
imp 2269 2276
imp 2277 8
= 43 764
imp 2279 8
all 2280
imp 2281 8
= 787 1607
imp 2283 8
all 2284
imp 2285 8
= 170 202
imp 2287 8
all 2288
imp 2289 8
= 177 1626
imp 2290 2291
+ 202 2
= 2293 66
imp 2294 8
all 2295
imp 2296 8
imp 2297 187
imp 2298 8
imp 2292 2299
imp 2300 8
s 202
+ 2302 2
= 2303 66
imp 2304 8
all 2305
imp 2306 8
imp 2307 198
= 200 263
v n30
s 2310
= 50 2311
imp 2312 8
all 2313
imp 2314 8
imp 2315 258
all 2316
all 2317
v n28
s 2319
s 2320
* 2321 4
s 2322
= 135 2323
imp 2324 8
all 2325
imp 2326 8
* 2 2323
+ 2328 44
= 12 2329
imp 2330 8
all 2331
imp 2332 8
imp 2333 8
imp 2327 2334
imp 2335 8
imp 2336 8
imp 2318 2337
imp 2338 8
imp 2339 8
imp 217 2340
imp 2341 8
imp 2342 8
all 2343
imp 2344 8
imp 2345 8
all 2346
imp 2347 8
imp 2348 372
imp 2349 8
imp 2350 8
imp 2309 2351
imp 2352 8
imp 2353 8
all 2354
imp 2355 8
imp 2356 8
all 2357
imp 2358 8
imp 2359 8
all 2360
imp 2361 8
imp 2362 8
all 2363
imp 2364 8
imp 2290 2365
imp 2366 8
imp 2308 2367
imp 2368 8
* 4 262
s 2370
+ 2371 2
= 2372 244
imp 2373 8
all 2374
imp 2375 8
+ 249 2370
= 25 2377
imp 2378 8
all 2379
imp 2380 8
imp 2381 8
imp 2376 2382
imp 2383 8
imp 238 2384
imp 951 2385
all 2386
all 2387
imp 2388 986
imp 2389 8
imp 2390 8
imp 217 2391
imp 2392 8
imp 2393 8
all 2394
imp 2395 8
imp 2396 8
all 2397
imp 2398 8
* 560 567
s 2400
= 43 2401
imp 2402 8
all 2403
imp 2404 8
* 2 2401
+ 2406 4
= 1110 2407
imp 2408 8
all 2409
imp 2410 8
imp 2411 8
imp 2405 2412
imp 2413 8
imp 2414 581
imp 2415 8
imp 2416 8
imp 2399 2417
imp 2418 8
imp 2419 8
imp 947 2420
imp 2421 8
imp 2422 8
imp 2369 2423
imp 2424 8
imp 2425 8
imp 2301 2426
imp 2427 8
imp 2428 8
all 2429
imp 2430 8
imp 2431 8
all 2432
imp 2433 8
imp 2434 8
all 2435
imp 2436 8
imp 2437 8
all 2438
imp 2439 8
imp 2440 8
all 2441
imp 2442 8
imp 2286 2443
imp 2286 8
imp 2445 72
imp 2446 8
imp 2444 2447
imp 2448 8
imp 2449 96
imp 2450 8
imp 2451 8
imp 65 2452
imp 2453 8
imp 2454 8
all 2455
imp 2456 8
imp 2457 8
all 2458
imp 2459 8
imp 2282 2460
all 2461
imp 2462 8
imp 2278 2463
imp 2464 8
imp 2465 8
imp 21 2466
imp 2467 8
imp 2468 8
all 2469
imp 2470 8
imp 2471 8
all 2472
imp 2473 8
imp 2474 96
imp 2475 8
imp 2476 8
imp 65 2477
imp 2478 8
imp 2479 8
all 2480
imp 2481 8
imp 2482 8
all 2483
imp 2484 8
imp 2062 2485
all 2486
imp 2487 8
imp 2262 2488
imp 2489 8
imp 2490 8
imp 21 2491
imp 2492 8
imp 2493 8
all 2494
imp 2495 8
imp 2496 8
all 2497
imp 2498 8
= 135 2045
imp 2500 8
all 2501
imp 2502 8
+ 2050 44
= 12 2504
imp 2505 8
all 2506
imp 2507 8
imp 2508 8
imp 2503 2509
imp 2510 8
* 560 262
s 2512
= 43 2513
imp 2514 8
all 2515
imp 2516 8
* 2 2513
+ 2518 4
= 815 2519
imp 2520 8
all 2521
imp 2522 8
imp 2523 8
imp 2517 2524
imp 2525 8
imp 2526 581
imp 2527 8
imp 2528 8
imp 2399 2529
imp 2530 8
imp 2531 8
imp 947 2532
imp 2533 8
imp 2534 8
imp 2369 2535
imp 2536 8
imp 2537 8
imp 2301 2538
imp 2539 8
imp 2540 8
all 2541
imp 2542 8
imp 2543 8
all 2544
imp 2545 8
imp 2546 8
all 2547
imp 2548 8
imp 2549 8
all 2550
imp 2551 8
imp 2552 8
all 2553
imp 2554 8
imp 2286 2555
imp 2556 2447
imp 2557 8
imp 2558 96
imp 2559 8
imp 2560 8
imp 65 2561
imp 2562 8
imp 2563 8
all 2564
imp 2565 8
imp 2566 8
all 2567
imp 2568 8
imp 2282 2569
all 2570
imp 2571 8
imp 2278 2572
imp 2573 8
imp 2574 8
imp 21 2575
imp 2576 8
imp 2577 8
all 2578
imp 2579 8
imp 2580 8
all 2581
imp 2582 8
imp 2583 96
imp 2584 8
imp 2585 8
imp 65 2586
imp 2587 8
imp 2588 8
all 2589
imp 2590 8
imp 2591 8
all 2592
imp 2593 8
imp 2062 2594
all 2595
imp 2596 8
imp 2511 2597
imp 2598 8
imp 2599 8
imp 21 2600
imp 2601 8
imp 2602 8
all 2603
imp 2604 8
imp 2605 8
all 2606
imp 2607 8
= 1261 1577
imp 2609 8
all 2610
imp 2611 8
+ 1582 334
= 12 2613
imp 2614 8
all 2615
imp 2616 8
imp 2617 8
imp 2612 2618
imp 2619 8
imp 1594 1083
all 2621
imp 2622 8
imp 2620 2623
imp 2624 8
imp 2625 8
imp 21 2626
imp 2627 8
imp 2628 8
all 2629
imp 2630 8
imp 2631 8
all 2632
imp 2633 8
imp 1594 1193
all 2635
imp 2636 8
imp 1590 2637
imp 2638 8
imp 2639 8
imp 21 2640
imp 2641 8
imp 2642 8
all 2643
imp 2644 8
imp 2645 8
all 2646
imp 2647 8
= 22 2165
imp 2195 2649
imp 2648 2650
imp 2634 2651
+ 1565 2
= 2653 140
imp 2654 8
all 2655
imp 2656 8
+ 145 68
= 12 2658
imp 2659 8
all 2660
imp 2661 8
imp 2662 8
imp 2657 2663
imp 2664 8
s 532
* 2666 4
s 2667
= 24 2668
imp 2669 8
all 2670
imp 2671 8
* 2 2668
+ 2673 22
= 12 2674
imp 2675 8
all 2676
imp 2677 8
imp 2678 8
imp 2672 2679
imp 2680 8
= 43 1607
imp 2682 8
all 2683
imp 2684 8
= 787 172
imp 2686 8
all 2687
imp 2688 8
= 170 1635
imp 2690 8
all 2691
imp 2692 8
= 177 792
imp 2693 2694
+ 1635 2
= 2696 66
imp 2697 8
all 2698
imp 2699 8
imp 2700 187
imp 2701 8
imp 2695 2702
imp 2703 8
+ 1636 2
= 2705 66
imp 2706 8
all 2707
imp 2708 8
imp 2709 198
= 200 219
v n32
s 2712
= 50 2713
imp 2714 8
all 2715
imp 2716 8
imp 2717 258
all 2718
all 2719
s 2311
* 2721 4
s 2722
= 135 2723
imp 2724 8
all 2725
imp 2726 8
* 2 2723
+ 2728 44
= 12 2729
imp 2730 8
all 2731
imp 2732 8
imp 2733 8
imp 2727 2734
imp 2735 8
imp 2736 8
imp 2720 2737
imp 2738 8
imp 2739 8
imp 217 2740
imp 2741 8
imp 2742 8
all 2743
imp 2744 8
imp 2745 8
all 2746
imp 2747 8
imp 2748 372
imp 2749 8
imp 2750 8
imp 2711 2751
imp 2752 8
imp 2753 8
all 2754
imp 2755 8
imp 2756 8
all 2757
imp 2758 8
imp 2759 8
all 2760
imp 2761 8
imp 2762 8
all 2763
imp 2764 8
imp 2693 2765
imp 2766 8
imp 2710 2767
imp 2768 8
* 4 218
s 2770
+ 2771 2
= 2772 244
imp 2773 8
all 2774
imp 2775 8
+ 249 2770
= 25 2777
imp 2778 8
all 2779
imp 2780 8
imp 2781 8
imp 2776 2782
imp 2783 8
imp 238 2784
imp 951 2785
all 2786
all 2787
imp 2788 986
imp 2789 8
imp 2790 8
imp 217 2791
imp 2792 8
imp 2793 8
all 2794
imp 2795 8
imp 2796 8
all 2797
imp 2798 8
* 560 218
s 2800
= 43 2801
imp 2802 8
all 2803
imp 2804 8
* 2 2801
+ 2806 4
= 2319 2807
imp 2808 8
all 2809
imp 2810 8
imp 2811 8
imp 2805 2812
imp 2813 8
imp 2814 581
imp 2815 8
imp 2816 8
imp 2799 2817
imp 2818 8
imp 2819 8
imp 947 2820
imp 2821 8
imp 2822 8
imp 2769 2823
imp 2824 8
imp 2825 8
imp 2704 2826
imp 2827 8
imp 2828 8
all 2829
imp 2830 8
imp 2831 8
all 2832
imp 2833 8
imp 2834 8
all 2835
imp 2836 8
imp 2837 8
all 2838
imp 2839 8
imp 2840 8
all 2841
imp 2842 8
imp 2689 2843
imp 2689 8
imp 2845 72
imp 2846 8
imp 2844 2847
imp 2848 8
imp 2849 96
imp 2850 8
imp 2851 8
imp 65 2852
imp 2853 8
imp 2854 8
all 2855
imp 2856 8
imp 2857 8
all 2858
imp 2859 8
imp 2685 2860
all 2861
imp 2862 8
imp 2681 2863
imp 2864 8
imp 2865 8
imp 21 2866
imp 2867 8
imp 2868 8
all 2869
imp 2870 8
imp 2871 8
all 2872
imp 2873 8
imp 2874 96
imp 2875 8
imp 2876 8
imp 65 2877
imp 2878 8
imp 2879 8
all 2880
imp 2881 8
imp 2882 8
all 2883
imp 2884 8
imp 159 2885
all 2886
imp 2887 8
imp 2665 2888
imp 2889 8
imp 2890 8
imp 21 2891
imp 2892 8
imp 2893 8
all 2894
imp 2895 8
imp 2896 8
all 2897
imp 2898 8
imp 2799 2529
imp 2900 8
imp 2901 8
imp 947 2902
imp 2903 8
imp 2904 8
imp 2769 2905
imp 2906 8
imp 2907 8
imp 2704 2908
imp 2909 8
imp 2910 8
all 2911
imp 2912 8
imp 2913 8
all 2914
imp 2915 8
imp 2916 8
all 2917
imp 2918 8
imp 2919 8
all 2920
imp 2921 8
imp 2922 8
all 2923
imp 2924 8
imp 2689 2925
imp 2926 2847
imp 2927 8
imp 2928 96
imp 2929 8
imp 2930 8
imp 65 2931
imp 2932 8
imp 2933 8
all 2934
imp 2935 8
imp 2936 8
all 2937
imp 2938 8
imp 2685 2939
all 2940
imp 2941 8
imp 2681 2942
imp 2943 8
imp 2944 8
imp 21 2945
imp 2946 8
imp 2947 8
all 2948
imp 2949 8
imp 2950 8
all 2951
imp 2952 8
imp 2953 96
imp 2954 8
imp 2955 8
imp 65 2956
imp 2957 8
imp 2958 8
all 2959
imp 2960 8
imp 2961 8
all 2962
imp 2963 8
imp 159 2964
all 2965
imp 2966 8
imp 653 2967
imp 2968 8
imp 2969 8
imp 21 2970
imp 2971 8
imp 2972 8
all 2973
imp 2974 8
imp 2975 8
all 2976
imp 2977 8
* 1598 136
* 2979 1209
= 2 2980
imp 2117 2981
imp 2982 2121
imp 2983 8
imp 2984 96
imp 2985 8
imp 2986 8
imp 65 2987
imp 2988 8
imp 2989 8
all 2990
imp 2991 8
imp 2992 8
all 2993
imp 2994 8
imp 159 2995
all 2996
imp 2997 8
imp 2209 2998
imp 2999 8
imp 3000 8
imp 21 3001
imp 3002 8
imp 3003 8
all 3004
imp 3005 8
imp 3006 8
all 3007
imp 3008 8
= 25 737
imp 3009 3010
imp 2978 3011
imp 2899 3012
all 3013
s 155
* 3015 4
s 3016
= 135 3017
imp 3018 8
all 3019
imp 3020 8
* 2 3017
+ 3022 44
= 12 3023
imp 3024 8
all 3025
imp 3026 8
imp 3027 8
imp 3021 3028
imp 3029 8
= 43 1598
imp 3031 8
all 3032
imp 3033 8
s 1607
* 3035 4
s 3036
= 24 3037
imp 3038 8
all 3039
imp 3040 8
* 2 3037
+ 3042 22
= 12 3043
imp 3044 8
all 3045
imp 3046 8
imp 3047 8
imp 3041 3048
imp 3049 8
= 43 179
imp 3051 8
all 3052
imp 3053 8
= 787 451
imp 3055 8
all 3056
imp 3057 8
= 170 263
imp 3059 8
all 3060
imp 3061 8
= 177 1635
imp 3062 3063
+ 263 2
= 3065 66
imp 3066 8
all 3067
imp 3068 8
imp 3069 187
imp 3070 8
imp 3064 3071
imp 3072 8
+ 264 2
= 3074 66
imp 3075 8
all 3076
imp 3077 8
imp 3078 198
= 200 2320
v n33
s 3081
= 50 3082
imp 3083 8
all 3084
imp 3085 8
imp 3086 258
all 3087
all 3088
s 819
* 3090 4
s 3091
= 135 3092
imp 3093 8
all 3094
imp 3095 8
* 2 3092
+ 3097 44
= 12 3098
imp 3099 8
all 3100
imp 3101 8
imp 3102 8
imp 3096 3103
imp 3104 8
imp 3105 8
imp 3089 3106
imp 3107 8
imp 3108 8
imp 217 3109
imp 3110 8
imp 3111 8
all 3112
imp 3113 8
imp 3114 8
all 3115
imp 3116 8
imp 3117 372
imp 3118 8
imp 3119 8
imp 3080 3120
imp 3121 8
imp 3122 8
all 3123
imp 3124 8
imp 3125 8
all 3126
imp 3127 8
imp 3128 8
all 3129
imp 3130 8
imp 3131 8
all 3132
imp 3133 8
imp 3062 3134
imp 3135 8
imp 3079 3136
imp 3137 8
* 4 2319
s 3139
+ 3140 2
= 3141 244
imp 3142 8
all 3143
imp 3144 8
+ 249 3139
= 25 3146
imp 3147 8
all 3148
imp 3149 8
imp 3150 8
imp 3145 3151
imp 3152 8
imp 238 3153
imp 951 3154
all 3155
all 3156
imp 3157 986
imp 3158 8
imp 3159 8
imp 217 3160
imp 3161 8
imp 3162 8
all 3163
imp 3164 8
imp 3165 8
all 3166
imp 3167 8
* 560 2319
s 3169
= 43 3170
imp 3171 8
all 3172
imp 3173 8
* 2 3170
+ 3175 4
= 827 3176
imp 3177 8
all 3178
imp 3179 8
imp 3180 8
imp 3174 3181
imp 3182 8
imp 3183 581
imp 3184 8
imp 3185 8
imp 3168 3186
imp 3187 8
imp 3188 8
imp 947 3189
imp 3190 8
imp 3191 8
imp 3138 3192
imp 3193 8
imp 3194 8
imp 3073 3195
imp 3196 8
imp 3197 8
all 3198
imp 3199 8
imp 3200 8
all 3201
imp 3202 8
imp 3203 8
all 3204
imp 3205 8
imp 3206 8
all 3207
imp 3208 8
imp 3209 8
all 3210
imp 3211 8
imp 3058 3212
imp 3058 8
imp 3214 72
imp 3215 8
imp 3213 3216
imp 3217 8
imp 3218 96
imp 3219 8
imp 3220 8
imp 65 3221
imp 3222 8
imp 3223 8
all 3224
imp 3225 8
imp 3226 8
all 3227
imp 3228 8
imp 3054 3229
all 3230
imp 3231 8
imp 3050 3232
imp 3233 8
imp 3234 8
imp 21 3235
imp 3236 8
imp 3237 8
all 3238
imp 3239 8
imp 3240 8
all 3241
imp 3242 8
imp 3243 96
imp 3244 8
imp 3245 8
imp 65 3246
imp 3247 8
imp 3248 8
all 3249
imp 3250 8
imp 3251 8
all 3252
imp 3253 8
imp 3034 3254
all 3255
imp 3256 8
imp 3030 3257
imp 3258 8
imp 3259 8
imp 21 3260
imp 3261 8
imp 3262 8
all 3263
imp 3264 8
imp 3265 8
all 3266
imp 3267 8
= 129 3017
imp 3269 8
all 3270
imp 3271 8
+ 3022 25
= 12 3273
imp 3274 8
all 3275
imp 3276 8
imp 3277 8
imp 3272 3278
imp 3279 8
imp 3168 1015
imp 3281 8
imp 3282 8
imp 947 3283
imp 3284 8
imp 3285 8
imp 3138 3286
imp 3287 8
imp 3288 8
imp 3073 3289
imp 3290 8
imp 3291 8
all 3292
imp 3293 8
imp 3294 8
all 3295
imp 3296 8
imp 3297 8
all 3298
imp 3299 8
imp 3300 8
all 3301
imp 3302 8
imp 3303 8
all 3304
imp 3305 8
imp 3058 3306
imp 3307 3216
imp 3308 8
imp 3309 96
imp 3310 8
imp 3311 8
imp 65 3312
imp 3313 8
imp 3314 8
all 3315
imp 3316 8
imp 3317 8
all 3318
imp 3319 8
imp 3054 3320
all 3321
imp 3322 8
imp 3050 3323
imp 3324 8
imp 3325 8
imp 21 3326
imp 3327 8
imp 3328 8
all 3329
imp 3330 8
imp 3331 8
all 3332
imp 3333 8
imp 3334 96
imp 3335 8
imp 3336 8
imp 65 3337
imp 3338 8
imp 3339 8
all 3340
imp 3341 8
imp 3342 8
all 3343
imp 3344 8
imp 3034 3345
all 3346
imp 3347 8
imp 3280 3348
imp 3349 8
imp 3350 8
imp 21 3351
imp 3352 8
imp 3353 8
all 3354
imp 3355 8
imp 3356 8
all 3357
imp 3358 8
= 24 3017
imp 3360 8
all 3361
imp 3362 8
+ 3022 22
= 12 3364
imp 3365 8
all 3366
imp 3367 8
imp 3368 8
imp 3363 3369
imp 3370 8
= 12 164
* 165 154
* 3373 136
= 2 3374
imp 3372 3375
imp 3372 8
imp 3377 72
imp 3378 8
imp 3376 3379
imp 3380 8
imp 3381 96
imp 3382 8
imp 3383 8
imp 65 3384
imp 3385 8
imp 3386 8
all 3387
imp 3388 8
imp 3389 8
all 3390
imp 3391 8
imp 3034 3392
all 3393
imp 3394 8
imp 3371 3395
imp 3396 8
imp 3397 8
imp 21 3398
imp 3399 8
imp 3400 8
all 3401
imp 3402 8
imp 3403 8
all 3404
imp 3405 8
imp 3406 738
imp 3359 3407
imp 3268 3408
all 3409
all 3410
= 129 137
imp 3412 8
all 3413
imp 3414 8
s 1598
* 3416 4
s 3417
= 135 3418
imp 3419 8
all 3420
imp 3421 8
* 2 3418
+ 3423 44
= 12 3424
imp 3425 8
all 3426
imp 3427 8
imp 3428 8
imp 3422 3429
imp 3430 8
= 43 165
imp 3432 8
all 3433
imp 3434 8
= 163 532
imp 3436 8
all 3437
imp 3438 8
= 170 1626
imp 3440 8
all 3441
imp 3442 8
= 177 451
imp 3443 3444
+ 1626 2
= 3446 66
imp 3447 8
all 3448
imp 3449 8
imp 3450 187
imp 3451 8
imp 3445 3452
imp 3453 8
s 1626
+ 3455 2
= 3456 66
imp 3457 8
all 3458
imp 3459 8
imp 3460 198
= 200 1635
= 50 828
imp 3463 8
all 3464
imp 3465 8
imp 3466 258
all 3467
all 3468
s 219
* 3470 4
s 3471
= 135 3472
imp 3473 8
all 3474
imp 3475 8
* 2 3472
+ 3477 44
= 12 3478
imp 3479 8
all 3480
imp 3481 8
imp 3482 8
imp 3476 3483
imp 3484 8
imp 3485 8
imp 3469 3486
imp 3487 8
imp 3488 8
imp 217 3489
imp 3490 8
imp 3491 8
all 3492
imp 3493 8
imp 3494 8
all 3495
imp 3496 8
imp 3497 372
imp 3498 8
imp 3499 8
imp 3462 3500
imp 3501 8
imp 3502 8
all 3503
imp 3504 8
imp 3505 8
all 3506
imp 3507 8
imp 3508 8
all 3509
imp 3510 8
imp 3511 8
all 3512
imp 3513 8
imp 3443 3514
imp 3515 8
imp 3461 3516
imp 3517 8
* 4 1110
s 3519
+ 3520 2
= 3521 244
imp 3522 8
all 3523
imp 3524 8
+ 249 3519
= 25 3526
imp 3527 8
all 3528
imp 3529 8
imp 3530 8
imp 3525 3531
imp 3532 8
imp 238 3533
imp 512 3534
all 3535
all 3536
imp 3537 548
imp 3538 8
imp 3539 8
imp 217 3540
imp 3541 8
imp 3542 8
all 3543
imp 3544 8
imp 3545 8
all 3546
imp 3547 8
imp 3548 1128
imp 3549 8
imp 3550 8
imp 508 3551
imp 3552 8
imp 3553 8
imp 3518 3554
imp 3555 8
imp 3556 8
imp 3454 3557
imp 3558 8
imp 3559 8
all 3560
imp 3561 8
imp 3562 8
all 3563
imp 3564 8
imp 3565 8
all 3566
imp 3567 8
imp 3568 8
all 3569
imp 3570 8
imp 3571 8
all 3572
imp 3573 8
imp 3439 3574
imp 3439 8
imp 3576 72
imp 3577 8
imp 3575 3578
imp 3579 8
imp 3580 96
imp 3581 8
imp 3582 8
imp 65 3583
imp 3584 8
imp 3585 8
all 3586
imp 3587 8
imp 3588 8
all 3589
imp 3590 8
imp 3435 3591
all 3592
imp 3593 8
imp 3431 3594
imp 3595 8
imp 3596 8
imp 21 3597
imp 3598 8
imp 3599 8
all 3600
imp 3601 8
imp 3602 8
all 3603
imp 3604 8
= 129 3418
imp 3606 8
all 3607
imp 3608 8
+ 3423 25
= 12 3610
imp 3611 8
all 3612
imp 3613 8
imp 3614 8
imp 3609 3615
imp 3616 8
imp 3548 584
imp 3618 8
imp 3619 8
imp 508 3620
imp 3621 8
imp 3622 8
imp 3518 3623
imp 3624 8
imp 3625 8
imp 3454 3626
imp 3627 8
imp 3628 8
all 3629
imp 3630 8
imp 3631 8
all 3632
imp 3633 8
imp 3634 8
all 3635
imp 3636 8
imp 3637 8
all 3638
imp 3639 8
imp 3640 8
all 3641
imp 3642 8
imp 3439 3643
imp 3644 3578
imp 3645 8
imp 3646 96
imp 3647 8
imp 3648 8
imp 65 3649
imp 3650 8
imp 3651 8
all 3652
imp 3653 8
imp 3654 8
all 3655
imp 3656 8
imp 3435 3657
all 3658
imp 3659 8
imp 3617 3660
imp 3661 8
imp 3662 8
imp 21 3663
imp 3664 8
imp 3665 8
all 3666
imp 3667 8
imp 3668 8
all 3669
imp 3670 8
= 22 1209
* 1305 66
* 3673 68
= 2 3674
imp 3672 3675
imp 3672 8
imp 3677 72
imp 3678 8
imp 3676 3679
imp 3680 8
imp 3681 738
imp 3671 3682
imp 3605 3683
imp 3415 3684
all 3685
all 3686
all 3687
all 3688
= 135 2265
imp 3690 8
all 3691
imp 3692 8
+ 2270 44
= 12 3694
imp 3695 8
all 3696
imp 3697 8
imp 3698 8
imp 3693 3699
imp 3700 8
= 163 1607
imp 3702 8
all 3703
imp 3704 8
imp 512 2385
all 3706
all 3707
imp 3708 548
imp 3709 8
imp 3710 8
imp 217 3711
imp 3712 8
imp 3713 8
all 3714
imp 3715 8
imp 3716 8
all 3717
imp 3718 8
imp 3719 2529
imp 3720 8
imp 3721 8
imp 508 3722
imp 3723 8
imp 3724 8
imp 2369 3725
imp 3726 8
imp 3727 8
imp 2301 3728
imp 3729 8
imp 3730 8
all 3731
imp 3732 8
imp 3733 8
all 3734
imp 3735 8
imp 3736 8
all 3737
imp 3738 8
imp 3739 8
all 3740
imp 3741 8
imp 3742 8
all 3743
imp 3744 8
imp 3705 3745
imp 3705 8
imp 3747 72
imp 3748 8
imp 3746 3749
imp 3750 8
imp 3751 96
imp 3752 8
imp 3753 8
imp 65 3754
imp 3755 8
imp 3756 8
all 3757
imp 3758 8
imp 3759 8
all 3760
imp 3761 8
imp 2282 3762
all 3763
imp 3764 8
imp 3701 3765
imp 3766 8
imp 3767 8
imp 21 3768
imp 3769 8
imp 3770 8
all 3771
imp 3772 8
imp 3773 8
all 3774
imp 3775 8
= 129 2265
imp 3777 8
all 3778
imp 3779 8
+ 2270 25
= 12 3781
imp 3782 8
all 3783
imp 3784 8
imp 3785 8
imp 3780 3786
imp 3787 8
imp 3719 2417
imp 3789 8
imp 3790 8
imp 508 3791
imp 3792 8
imp 3793 8
imp 2369 3794
imp 3795 8
imp 3796 8
imp 2301 3797
imp 3798 8
imp 3799 8
all 3800
imp 3801 8
imp 3802 8
all 3803
imp 3804 8
imp 3805 8
all 3806
imp 3807 8
imp 3808 8
all 3809
imp 3810 8
imp 3811 8
all 3812
imp 3813 8
imp 3705 3814
imp 3815 3749
imp 3816 8
imp 3817 96
imp 3818 8
imp 3819 8
imp 65 3820
imp 3821 8
imp 3822 8
all 3823
imp 3824 8
imp 3825 8
all 3826
imp 3827 8
imp 2282 3828
all 3829
imp 3830 8
imp 3788 3831
imp 3832 8
imp 3833 8
imp 21 3834
imp 3835 8
imp 3836 8
all 3837
imp 3838 8
imp 3839 8
all 3840
imp 3841 8
= 22 136
imp 3843 2066
imp 3843 8
imp 3845 72
imp 3846 8
imp 3844 3847
imp 3848 8
imp 3849 738
imp 3842 3850
imp 3776 3851
imp 133 3852
all 3853
all 3854
all 3855
all 3856
* 1619 4
s 3858
= 24 3859
imp 3860 8
all 3861
imp 3862 8
* 2 3859
+ 3864 22
= 12 3865
imp 3866 8
all 3867
imp 3868 8
imp 3869 8
imp 3863 3870
imp 3871 8
= 43 172
imp 3873 8
all 3874
imp 3875 8
= 787 1626
imp 3877 8
all 3878
imp 3879 8
= 170 816
imp 3881 8
all 3882
imp 3883 8
= 177 263
imp 3884 3885
+ 816 2
= 3887 66
imp 3888 8
all 3889
imp 3890 8
imp 3891 187
imp 3892 8
imp 3886 3893
imp 3894 8
s 816
+ 3896 2
= 3897 66
imp 3898 8
all 3899
imp 3900 8
imp 3901 198
= 200 828
v n34
s 3904
= 50 3905
imp 3906 8
all 3907
imp 3908 8
imp 3909 258
all 3910
all 3911
s 2713
* 3913 4
s 3914
= 135 3915
imp 3916 8
all 3917
imp 3918 8
* 2 3915
+ 3920 44
= 12 3921
imp 3922 8
all 3923
imp 3924 8
imp 3925 8
imp 3919 3926
imp 3927 8
imp 3928 8
imp 3912 3929
imp 3930 8
imp 3931 8
imp 217 3932
imp 3933 8
imp 3934 8
all 3935
imp 3936 8
imp 3937 8
all 3938
imp 3939 8
imp 3940 372
imp 3941 8
imp 3942 8
imp 3903 3943
imp 3944 8
imp 3945 8
all 3946
imp 3947 8
imp 3948 8
all 3949
imp 3950 8
imp 3951 8
all 3952
imp 3953 8
imp 3954 8
all 3955
imp 3956 8
imp 3884 3957
imp 3958 8
imp 3902 3959
imp 3960 8
* 4 827
s 3962
+ 3963 2
= 3964 244
imp 3965 8
all 3966
imp 3967 8
+ 249 3962
= 25 3969
imp 3970 8
all 3971
imp 3972 8
imp 3973 8
imp 3968 3974
imp 3975 8
imp 238 3976
imp 951 3977
all 3978
all 3979
imp 3980 986
imp 3981 8
imp 3982 8
imp 217 3983
imp 3984 8
imp 3985 8
all 3986
imp 3987 8
imp 3988 8
all 3989
imp 3990 8
* 560 827
s 3992
= 43 3993
imp 3994 8
all 3995
imp 3996 8
* 2 3993
+ 3998 4
= 2310 3999
imp 4000 8
all 4001
imp 4002 8
imp 4003 8
imp 3997 4004
imp 4005 8
imp 4006 581
imp 4007 8
imp 4008 8
imp 3991 4009
imp 4010 8
imp 4011 8
imp 947 4012
imp 4013 8
imp 4014 8
imp 3961 4015
imp 4016 8
imp 4017 8
imp 3895 4018
imp 4019 8
imp 4020 8
all 4021
imp 4022 8
imp 4023 8
all 4024
imp 4025 8
imp 4026 8
all 4027
imp 4028 8
imp 4029 8
all 4030
imp 4031 8
imp 4032 8
all 4033
imp 4034 8
imp 3880 4035
imp 3880 8
imp 4037 72
imp 4038 8
imp 4036 4039
imp 4040 8
imp 4041 96
imp 4042 8
imp 4043 8
imp 65 4044
imp 4045 8
imp 4046 8
all 4047
imp 4048 8
imp 4049 8
all 4050
imp 4051 8
imp 3876 4052
all 4053
imp 4054 8
imp 3872 4055
imp 4056 8
imp 4057 8
imp 21 4058
imp 4059 8
imp 4060 8
all 4061
imp 4062 8
imp 4063 8
all 4064
imp 4065 8
imp 4066 96
imp 4067 8
imp 4068 8
imp 65 4069
imp 4070 8
imp 4071 8
all 4072
imp 4073 8
imp 4074 8
all 4075
imp 4076 8
imp 762 4077
all 4078
imp 4079 8
imp 758 4080
imp 4081 8
imp 4082 8
imp 21 4083
imp 4084 8
imp 4085 8
all 4086
imp 4087 8
imp 4088 8
all 4089
imp 4090 8
imp 3991 2817
imp 4092 8
imp 4093 8
imp 947 4094
imp 4095 8
imp 4096 8
imp 3961 4097
imp 4098 8
imp 4099 8
imp 3895 4100
imp 4101 8
imp 4102 8
all 4103
imp 4104 8
imp 4105 8
all 4106
imp 4107 8
imp 4108 8
all 4109
imp 4110 8
imp 4111 8
all 4112
imp 4113 8
imp 4114 8
all 4115
imp 4116 8
imp 3880 4117
imp 4118 4039
imp 4119 8
imp 4120 96
imp 4121 8
imp 4122 8
imp 65 4123
imp 4124 8
imp 4125 8
all 4126
imp 4127 8
imp 4128 8
all 4129
imp 4130 8
imp 3876 4131
all 4132
imp 4133 8
imp 3872 4134
imp 4135 8
imp 4136 8
imp 21 4137
imp 4138 8
imp 4139 8
all 4140
imp 4141 8
imp 4142 8
all 4143
imp 4144 8
imp 4145 96
imp 4146 8
imp 4147 8
imp 65 4148
imp 4149 8
imp 4150 8
all 4151
imp 4152 8
imp 4153 8
all 4154
imp 4155 8
imp 762 4156
all 4157
imp 4158 8
imp 1109 4159
imp 4160 8
imp 4161 8
imp 21 4162
imp 4163 8
imp 4164 8
all 4165
imp 4166 8
imp 4167 8
all 4168
imp 4169 8
= 12 763
* 764 408
* 4172 154
= 2 4173
imp 4171 4174
imp 4171 8
imp 4176 72
imp 4177 8
imp 4175 4178
imp 4179 8
imp 4180 96
imp 4181 8
imp 4182 8
imp 65 4183
imp 4184 8
imp 4185 8
all 4186
imp 4187 8
imp 4188 8
all 4189
imp 4190 8
imp 762 4191
all 4192
imp 4193 8
imp 350 4194
imp 4195 8
imp 4196 8
imp 21 4197
imp 4198 8
imp 4199 8
all 4200
imp 4201 8
imp 4202 8
all 4203
imp 4204 8
imp 4205 738
imp 4170 4206
imp 4091 4207
all 4208
all 4209
all 4210
imp 3857 4211
= 135 767
imp 4213 8
all 4214
imp 4215 8
+ 772 44
= 12 4217
imp 4218 8
all 4219
imp 4220 8
imp 4221 8
imp 4216 4222
imp 4223 8
= 163 179
imp 4225 8
all 4226
imp 4227 8
imp 512 967
all 4229
all 4230
imp 4231 548
imp 4232 8
imp 4233 8
imp 217 4234
imp 4235 8
imp 4236 8
all 4237
imp 4238 8
imp 4239 8
all 4240
imp 4241 8
imp 4242 1015
imp 4243 8
imp 4244 8
imp 508 4245
imp 4246 8
imp 4247 8
imp 877 4248
imp 4249 8
imp 4250 8
imp 807 4251
imp 4252 8
imp 4253 8
all 4254
imp 4255 8
imp 4256 8
all 4257
imp 4258 8
imp 4259 8
all 4260
imp 4261 8
imp 4262 8
all 4263
imp 4264 8
imp 4265 8
all 4266
imp 4267 8
imp 4228 4268
imp 4228 8
imp 4270 72
imp 4271 8
imp 4269 4272
imp 4273 8
imp 4274 96
imp 4275 8
imp 4276 8
imp 65 4277
imp 4278 8
imp 4279 8
all 4280
imp 4281 8
imp 4282 8
all 4283
imp 4284 8
imp 784 4285
all 4286
imp 4287 8
imp 4224 4288
imp 4289 8
imp 4290 8
imp 21 4291
imp 4292 8
imp 4293 8
all 4294
imp 4295 8
imp 4296 8
all 4297
imp 4298 8
= 129 767
imp 4300 8
all 4301
imp 4302 8
+ 772 25
= 12 4304
imp 4305 8
all 4306
imp 4307 8
imp 4308 8
imp 4303 4309
imp 4310 8
imp 4242 1128
imp 4312 8
imp 4313 8
imp 508 4314
imp 4315 8
imp 4316 8
imp 877 4317
imp 4318 8
imp 4319 8
imp 807 4320
imp 4321 8
imp 4322 8
all 4323
imp 4324 8
imp 4325 8
all 4326
imp 4327 8
imp 4328 8
all 4329
imp 4330 8
imp 4331 8
all 4332
imp 4333 8
imp 4334 8
all 4335
imp 4336 8
imp 4228 4337
imp 4338 4272
imp 4339 8
imp 4340 96
imp 4341 8
imp 4342 8
imp 65 4343
imp 4344 8
imp 4345 8
all 4346
imp 4347 8
imp 4348 8
all 4349
imp 4350 8
imp 784 4351
all 4352
imp 4353 8
imp 4311 4354
imp 4355 8
imp 4356 8
imp 21 4357
imp 4358 8
imp 4359 8
all 4360
imp 4361 8
imp 4362 8
all 4363
imp 4364 8
= 22 154
* 1210 44
= 2 4367
imp 4366 4368
imp 4366 8
imp 4370 72
imp 4371 8
imp 4369 4372
imp 4373 8
imp 4374 738
imp 4365 4375
imp 4299 4376
imp 133 4377
all 4378
all 4379
all 4380
all 4381
* 192 4
s 4383
= 24 4384
imp 4385 8
all 4386
imp 4387 8
* 2 4384
+ 4389 22
= 12 4390
imp 4391 8
all 4392
imp 4393 8
imp 4394 8
imp 4388 4395
imp 4396 8
= 43 451
imp 4398 8
all 4399
imp 4400 8
= 787 202
imp 4402 8
all 4403
imp 4404 8
= 170 219
imp 4406 8
all 4407
imp 4408 8
= 177 816
imp 4409 4410
+ 219 2
= 4412 66
imp 4413 8
all 4414
imp 4415 8
imp 4416 187
imp 4417 8
imp 4411 4418
imp 4419 8
+ 3470 2
= 4421 66
imp 4422 8
all 4423
imp 4424 8
imp 4425 198
= 200 2311
v n35
s 4428
= 50 4429
imp 4430 8
all 4431
imp 4432 8
imp 4433 258
all 4434
all 4435
s 3082
* 4437 4
s 4438
= 135 4439
imp 4440 8
all 4441
imp 4442 8
* 2 4439
+ 4444 44
= 12 4445
imp 4446 8
all 4447
imp 4448 8
imp 4449 8
imp 4443 4450
imp 4451 8
imp 4452 8
imp 4436 4453
imp 4454 8
imp 4455 8
imp 217 4456
imp 4457 8
imp 4458 8
all 4459
imp 4460 8
imp 4461 8
all 4462
imp 4463 8
imp 4464 372
imp 4465 8
imp 4466 8
imp 4427 4467
imp 4468 8
imp 4469 8
all 4470
imp 4471 8
imp 4472 8
all 4473
imp 4474 8
imp 4475 8
all 4476
imp 4477 8
imp 4478 8
all 4479
imp 4480 8
imp 4409 4481
imp 4482 8
imp 4426 4483
imp 4484 8
* 4 2310
s 4486
+ 4487 2
= 4488 244
imp 4489 8
all 4490
imp 4491 8
+ 249 4486
= 25 4493
imp 4494 8
all 4495
imp 4496 8
imp 4497 8
imp 4492 4498
imp 4499 8
imp 238 4500
imp 951 4501
all 4502
all 4503
imp 4504 986
imp 4505 8
imp 4506 8
imp 217 4507
imp 4508 8
imp 4509 8
all 4510
imp 4511 8
imp 4512 8
all 4513
imp 4514 8
* 560 2310
s 4516
= 43 4517
imp 4518 8
all 4519
imp 4520 8
* 2 4517
+ 4522 4
= 818 4523
imp 4524 8
all 4525
imp 4526 8
imp 4527 8
imp 4521 4528
imp 4529 8
imp 4530 581
imp 4531 8
imp 4532 8
imp 4515 4533
imp 4534 8
imp 4535 8
imp 947 4536
imp 4537 8
imp 4538 8
imp 4485 4539
imp 4540 8
imp 4541 8
imp 4420 4542
imp 4543 8
imp 4544 8
all 4545
imp 4546 8
imp 4547 8
all 4548
imp 4549 8
imp 4550 8
all 4551
imp 4552 8
imp 4553 8
all 4554
imp 4555 8
imp 4556 8
all 4557
imp 4558 8
imp 4405 4559
imp 4405 8
imp 4561 72
imp 4562 8
imp 4560 4563
imp 4564 8
imp 4565 96
imp 4566 8
imp 4567 8
imp 65 4568
imp 4569 8
imp 4570 8
all 4571
imp 4572 8
imp 4573 8
all 4574
imp 4575 8
imp 4401 4576
all 4577
imp 4578 8
imp 4397 4579
imp 4580 8
imp 4581 8
imp 21 4582
imp 4583 8
imp 4584 8
all 4585
imp 4586 8
imp 4587 8
all 4588
imp 4589 8
imp 4590 96
imp 4591 8
imp 4592 8
imp 65 4593
imp 4594 8
imp 4595 8
all 4596
imp 4597 8
imp 4598 8
all 4599
imp 4600 8
imp 762 4601
all 4602
imp 4603 8
imp 758 4604
imp 4605 8
imp 4606 8
imp 21 4607
imp 4608 8
imp 4609 8
all 4610
imp 4611 8
imp 4612 8
all 4613
imp 4614 8
imp 4515 3186
imp 4616 8
imp 4617 8
imp 947 4618
imp 4619 8
imp 4620 8
imp 4485 4621
imp 4622 8
imp 4623 8
imp 4420 4624
imp 4625 8
imp 4626 8
all 4627
imp 4628 8
imp 4629 8
all 4630
imp 4631 8
imp 4632 8
all 4633
imp 4634 8
imp 4635 8
all 4636
imp 4637 8
imp 4638 8
all 4639
imp 4640 8
imp 4405 4641
imp 4642 4563
imp 4643 8
imp 4644 96
imp 4645 8
imp 4646 8
imp 65 4647
imp 4648 8
imp 4649 8
all 4650
imp 4651 8
imp 4652 8
all 4653
imp 4654 8
imp 4401 4655
all 4656
imp 4657 8
imp 4397 4658
imp 4659 8
imp 4660 8
imp 21 4661
imp 4662 8
imp 4663 8
all 4664
imp 4665 8
imp 4666 8
all 4667
imp 4668 8
imp 4669 96
imp 4670 8
imp 4671 8
imp 65 4672
imp 4673 8
imp 4674 8
all 4675
imp 4676 8
imp 4677 8
all 4678
imp 4679 8
imp 762 4680
all 4681
imp 4682 8
imp 1109 4683
imp 4684 8
imp 4685 8
imp 21 4686
imp 4687 8
imp 4688 8
all 4689
imp 4690 8
imp 4691 8
all 4692
imp 4693 8
= 12 292
* 532 164
* 4696 160
= 2 4697
imp 4695 4698
imp 4695 8
imp 4700 72
imp 4701 8
imp 4699 4702
imp 4703 8
imp 4704 96
imp 4705 8
imp 4706 8
imp 65 4707
imp 4708 8
imp 4709 8
all 4710
imp 4711 8
imp 4712 8
all 4713
imp 4714 8
imp 762 4715
all 4716
imp 4717 8
imp 350 4718
imp 4719 8
imp 4720 8
imp 21 4721
imp 4722 8
imp 4723 8
all 4724
imp 4725 8
imp 4726 8
all 4727
imp 4728 8
imp 4729 738
imp 4694 4730
imp 4615 4731
all 4732
all 4733
all 4734
imp 4382 4735
all 4736
= 135 2668
imp 4738 8
all 4739
imp 4740 8
+ 2673 44
= 12 4742
imp 4743 8
all 4744
imp 4745 8
imp 4746 8
imp 4741 4747
imp 4748 8
= 163 172
imp 4750 8
all 4751
imp 4752 8
imp 512 2785
all 4754
all 4755
imp 4756 548
imp 4757 8
imp 4758 8
imp 217 4759
imp 4760 8
imp 4761 8
all 4762
imp 4763 8
imp 4764 8
all 4765
imp 4766 8
imp 4767 2817
imp 4768 8
imp 4769 8
imp 508 4770
imp 4771 8
imp 4772 8
imp 2769 4773
imp 4774 8
imp 4775 8
imp 2704 4776
imp 4777 8
imp 4778 8
all 4779
imp 4780 8
imp 4781 8
all 4782
imp 4783 8
imp 4784 8
all 4785
imp 4786 8
imp 4787 8
all 4788
imp 4789 8
imp 4790 8
all 4791
imp 4792 8
imp 4753 4793
imp 4753 8
imp 4795 72
imp 4796 8
imp 4794 4797
imp 4798 8
imp 4799 96
imp 4800 8
imp 4801 8
imp 65 4802
imp 4803 8
imp 4804 8
all 4805
imp 4806 8
imp 4807 8
all 4808
imp 4809 8
imp 2685 4810
all 4811
imp 4812 8
imp 4749 4813
imp 4814 8
imp 4815 8
imp 21 4816
imp 4817 8
imp 4818 8
all 4819
imp 4820 8
imp 4821 8
all 4822
imp 4823 8
= 129 2668
imp 4825 8
all 4826
imp 4827 8
+ 2673 25
= 12 4829
imp 4830 8
all 4831
imp 4832 8
imp 4833 8
imp 4828 4834
imp 4835 8
imp 4767 2529
imp 4837 8
imp 4838 8
imp 508 4839
imp 4840 8
imp 4841 8
imp 2769 4842
imp 4843 8
imp 4844 8
imp 2704 4845
imp 4846 8
imp 4847 8
all 4848
imp 4849 8
imp 4850 8
all 4851
imp 4852 8
imp 4853 8
all 4854
imp 4855 8
imp 4856 8
all 4857
imp 4858 8
imp 4859 8
all 4860
imp 4861 8
imp 4753 4862
imp 4863 4797
imp 4864 8
imp 4865 96
imp 4866 8
imp 4867 8
imp 65 4868
imp 4869 8
imp 4870 8
all 4871
imp 4872 8
imp 4873 8
all 4874
imp 4875 8
imp 2685 4876
all 4877
imp 4878 8
imp 4836 4879
imp 4880 8
imp 4881 8
imp 21 4882
imp 4883 8
imp 4884 8
all 4885
imp 4886 8
imp 4887 8
all 4888
imp 4889 8
= 22 408
* 1598 334
* 4892 44
= 2 4893
imp 4891 4894
imp 4891 8
imp 4896 72
imp 4897 8
imp 4895 4898
imp 4899 8
imp 4900 738
imp 4890 4901
imp 4824 4902
imp 133 4903
all 4904
all 4905
all 4906
all 4907
s 451
* 4909 4
s 4910
= 24 4911
imp 4912 8
all 4913
imp 4914 8
* 2 4911
+ 4916 22
= 12 4917
imp 4918 8
all 4919
imp 4920 8
imp 4921 8
imp 4915 4922
imp 4923 8
= 43 1626
imp 4925 8
all 4926
imp 4927 8
= 787 792
imp 4929 8
all 4930
imp 4931 8
= 170 2320
imp 4933 8
all 4934
imp 4935 8
= 177 219
imp 4936 4937
+ 2320 2
= 4939 66
imp 4940 8
all 4941
imp 4942 8
imp 4943 187
imp 4944 8
imp 4938 4945
imp 4946 8
+ 2321 2
= 4948 66
imp 4949 8
all 4950
imp 4951 8
imp 4952 198
= 200 819
v n36
s 4955
= 50 4956
imp 4957 8
all 4958
imp 4959 8
imp 4960 258
all 4961
all 4962
s 3905
* 4964 4
s 4965
= 135 4966
imp 4967 8
all 4968
imp 4969 8
* 2 4966
+ 4971 44
= 12 4972
imp 4973 8
all 4974
imp 4975 8
imp 4976 8
imp 4970 4977
imp 4978 8
imp 4979 8
imp 4963 4980
imp 4981 8
imp 4982 8
imp 217 4983
imp 4984 8
imp 4985 8
all 4986
imp 4987 8
imp 4988 8
all 4989
imp 4990 8
imp 4991 372
imp 4992 8
imp 4993 8
imp 4954 4994
imp 4995 8
imp 4996 8
all 4997
imp 4998 8
imp 4999 8
all 5000
imp 5001 8
imp 5002 8
all 5003
imp 5004 8
imp 5005 8
all 5006
imp 5007 8
imp 4936 5008
imp 5009 8
imp 4953 5010
imp 5011 8
* 4 818
s 5013
+ 5014 2
= 5015 244
imp 5016 8
all 5017
imp 5018 8
+ 249 5013
= 25 5020
imp 5021 8
all 5022
imp 5023 8
imp 5024 8
imp 5019 5025
imp 5026 8
imp 238 5027
imp 951 5028
all 5029
all 5030
imp 5031 986
imp 5032 8
imp 5033 8
imp 217 5034
imp 5035 8
imp 5036 8
all 5037
imp 5038 8
imp 5039 8
all 5040
imp 5041 8
* 560 818
s 5043
= 43 5044
imp 5045 8
all 5046
imp 5047 8
* 2 5044
+ 5049 4
= 2712 5050
imp 5051 8
all 5052
imp 5053 8
imp 5054 8
imp 5048 5055
imp 5056 8
imp 5057 581
imp 5058 8
imp 5059 8
imp 5042 5060
imp 5061 8
imp 5062 8
imp 947 5063
imp 5064 8
imp 5065 8
imp 5012 5066
imp 5067 8
imp 5068 8
imp 4947 5069
imp 5070 8
imp 5071 8
all 5072
imp 5073 8
imp 5074 8
all 5075
imp 5076 8
imp 5077 8
all 5078
imp 5079 8
imp 5080 8
all 5081
imp 5082 8
imp 5083 8
all 5084
imp 5085 8
imp 4932 5086
imp 4932 8
imp 5088 72
imp 5089 8
imp 5087 5090
imp 5091 8
imp 5092 96
imp 5093 8
imp 5094 8
imp 65 5095
imp 5096 8
imp 5097 8
all 5098
imp 5099 8
imp 5100 8
all 5101
imp 5102 8
imp 4928 5103
all 5104
imp 5105 8
imp 4924 5106
imp 5107 8
imp 5108 8
imp 21 5109
imp 5110 8
imp 5111 8
all 5112
imp 5113 8
imp 5114 8
all 5115
imp 5116 8
imp 5117 96
imp 5118 8
imp 5119 8
imp 65 5120
imp 5121 8
imp 5122 8
all 5123
imp 5124 8
imp 5125 8
all 5126
imp 5127 8
imp 762 5128
all 5129
imp 5130 8
imp 758 5131
imp 5132 8
imp 5133 8
imp 21 5134
imp 5135 8
imp 5136 8
all 5137
imp 5138 8
imp 5139 8
all 5140
imp 5141 8
imp 5042 4009
imp 5143 8
imp 5144 8
imp 947 5145
imp 5146 8
imp 5147 8
imp 5012 5148
imp 5149 8
imp 5150 8
imp 4947 5151
imp 5152 8
imp 5153 8
all 5154
imp 5155 8
imp 5156 8
all 5157
imp 5158 8
imp 5159 8
all 5160
imp 5161 8
imp 5162 8
all 5163
imp 5164 8
imp 5165 8
all 5166
imp 5167 8
imp 4932 5168
imp 5169 5090
imp 5170 8
imp 5171 96
imp 5172 8
imp 5173 8
imp 65 5174
imp 5175 8
imp 5176 8
all 5177
imp 5178 8
imp 5179 8
all 5180
imp 5181 8
imp 4928 5182
all 5183
imp 5184 8
imp 4924 5185
imp 5186 8
imp 5187 8
imp 21 5188
imp 5189 8
imp 5190 8
all 5191
imp 5192 8
imp 5193 8
all 5194
imp 5195 8
imp 5196 96
imp 5197 8
imp 5198 8
imp 65 5199
imp 5200 8
imp 5201 8
all 5202
imp 5203 8
imp 5204 8
all 5205
imp 5206 8
imp 762 5207
all 5208
imp 5209 8
imp 1109 5210
imp 5211 8
imp 5212 8
imp 21 5213
imp 5214 8
imp 5215 8
all 5216
imp 5217 8
imp 5218 8
all 5219
imp 5220 8
= 12 405
* 1607 1209
* 5223 160
= 2 5224
imp 5222 5225
imp 5222 8
imp 5227 72
imp 5228 8
imp 5226 5229
imp 5230 8
imp 5231 96
imp 5232 8
imp 5233 8
imp 65 5234
imp 5235 8
imp 5236 8
all 5237
imp 5238 8
imp 5239 8
all 5240
imp 5241 8
imp 762 5242
all 5243
imp 5244 8
imp 350 5245
imp 5246 8
imp 5247 8
imp 21 5248
imp 5249 8
imp 5250 8
all 5251
imp 5252 8
imp 5253 8
all 5254
imp 5255 8
imp 5256 738
imp 5221 5257
imp 5142 5258
all 5259
all 5260
all 5261
imp 4908 5262
all 5263
all 5264
= 135 3037
imp 5266 8
all 5267
imp 5268 8
+ 3042 44
= 12 5270
imp 5271 8
all 5272
imp 5273 8
imp 5274 8
imp 5269 5275
imp 5276 8
= 163 451
imp 5278 8
all 5279
imp 5280 8
imp 559 3186
imp 5282 8
imp 5283 8
imp 508 5284
imp 5285 8
imp 5286 8
imp 3138 5287
imp 5288 8
imp 5289 8
imp 3073 5290
imp 5291 8
imp 5292 8
all 5293
imp 5294 8
imp 5295 8
all 5296
imp 5297 8
imp 5298 8
all 5299
imp 5300 8
imp 5301 8
all 5302
imp 5303 8
imp 5304 8
all 5305
imp 5306 8
imp 5281 5307
imp 5281 8
imp 5309 72
imp 5310 8
imp 5308 5311
imp 5312 8
imp 5313 96
imp 5314 8
imp 5315 8
imp 65 5316
imp 5317 8
imp 5318 8
all 5319
imp 5320 8
imp 5321 8
all 5322
imp 5323 8
imp 3054 5324
all 5325
imp 5326 8
imp 5277 5327
imp 5328 8
imp 5329 8
imp 21 5330
imp 5331 8
imp 5332 8
all 5333
imp 5334 8
imp 5335 8
all 5336
imp 5337 8
= 129 3037
imp 5339 8
all 5340
imp 5341 8
+ 3042 25
= 12 5343
imp 5344 8
all 5345
imp 5346 8
imp 5347 8
imp 5342 5348
imp 5349 8
imp 559 1015
imp 5351 8
imp 5352 8
imp 508 5353
imp 5354 8
imp 5355 8
imp 3138 5356
imp 5357 8
imp 5358 8
imp 3073 5359
imp 5360 8
imp 5361 8
all 5362
imp 5363 8
imp 5364 8
all 5365
imp 5366 8
imp 5367 8
all 5368
imp 5369 8
imp 5370 8
all 5371
imp 5372 8
imp 5373 8
all 5374
imp 5375 8
imp 5281 5376
imp 5377 5311
imp 5378 8
imp 5379 96
imp 5380 8
imp 5381 8
imp 65 5382
imp 5383 8
imp 5384 8
all 5385
imp 5386 8
imp 5387 8
all 5388
imp 5389 8
imp 3054 5390
all 5391
imp 5392 8
imp 5350 5393
imp 5394 8
imp 5395 8
imp 21 5396
imp 5397 8
imp 5398 8
all 5399
imp 5400 8
imp 5401 8
all 5402
imp 5403 8
= 22 164
* 165 334
* 5406 44
= 2 5407
imp 5405 5408
imp 5405 8
imp 5410 72
imp 5411 8
imp 5409 5412
imp 5413 8
imp 5414 738
imp 5404 5415
imp 5338 5416
imp 133 5417
all 5418
all 5419
all 5420
all 5421
* 3455 4
s 5423
= 24 5424
imp 5425 8
all 5426
imp 5427 8
* 2 5424
+ 5429 22
= 12 5430
imp 5431 8
all 5432
imp 5433 8
imp 5434 8
imp 5428 5435
imp 5436 8
= 43 202
imp 5438 8
all 5439
imp 5440 8
= 787 1635
imp 5442 8
all 5443
imp 5444 8
= 170 828
imp 5446 8
all 5447
imp 5448 8
= 177 2320
imp 5449 5450
+ 828 2
= 5452 66
imp 5453 8
all 5454
imp 5455 8
imp 5456 187
imp 5457 8
imp 5451 5458
imp 5459 8
+ 829 2
= 5461 66
imp 5462 8
all 5463
imp 5464 8
imp 5465 198
= 200 2713
v n37
s 5468
= 50 5469
imp 5470 8
all 5471
imp 5472 8
imp 5473 258
all 5474
all 5475
s 4429
* 5477 4
s 5478
= 135 5479
imp 5480 8
all 5481
imp 5482 8
* 2 5479
+ 5484 44
= 12 5485
imp 5486 8
all 5487
imp 5488 8
imp 5489 8
imp 5483 5490
imp 5491 8
imp 5492 8
imp 5476 5493
imp 5494 8
imp 5495 8
imp 217 5496
imp 5497 8
imp 5498 8
all 5499
imp 5500 8
imp 5501 8
all 5502
imp 5503 8
imp 5504 372
imp 5505 8
imp 5506 8
imp 5467 5507
imp 5508 8
imp 5509 8
all 5510
imp 5511 8
imp 5512 8
all 5513
imp 5514 8
imp 5515 8
all 5516
imp 5517 8
imp 5518 8
all 5519
imp 5520 8
imp 5449 5521
imp 5522 8
imp 5466 5523
imp 5524 8
* 560 2712
s 5526
= 43 5527
imp 5528 8
all 5529
imp 5530 8
* 2 5527
+ 5532 4
= 3081 5533
imp 5534 8
all 5535
imp 5536 8
imp 5537 8
imp 5531 5538
imp 5539 8
imp 5540 581
imp 5541 8
imp 5542 8
imp 997 5543
imp 5544 8
imp 5545 8
imp 947 5546
imp 5547 8
imp 5548 8
imp 5525 5549
imp 5550 8
imp 5551 8
imp 5460 5552
imp 5553 8
imp 5554 8
all 5555
imp 5556 8
imp 5557 8
all 5558
imp 5559 8
imp 5560 8
all 5561
imp 5562 8
imp 5563 8
all 5564
imp 5565 8
imp 5566 8
all 5567
imp 5568 8
imp 5445 5569
imp 5445 8
imp 5571 72
imp 5572 8
imp 5570 5573
imp 5574 8
imp 5575 96
imp 5576 8
imp 5577 8
imp 65 5578
imp 5579 8
imp 5580 8
all 5581
imp 5582 8
imp 5583 8
all 5584
imp 5585 8
imp 5441 5586
all 5587
imp 5588 8
imp 5437 5589
imp 5590 8
imp 5591 8
imp 21 5592
imp 5593 8
imp 5594 8
all 5595
imp 5596 8
imp 5597 8
all 5598
imp 5599 8
imp 5600 96
imp 5601 8
imp 5602 8
imp 65 5603
imp 5604 8
imp 5605 8
all 5606
imp 5607 8
imp 5608 8
all 5609
imp 5610 8
imp 762 5611
all 5612
imp 5613 8
imp 758 5614
imp 5615 8
imp 5616 8
imp 21 5617
imp 5618 8
imp 5619 8
all 5620
imp 5621 8
imp 5622 8
all 5623
imp 5624 8
imp 997 4533
imp 5626 8
imp 5627 8
imp 947 5628
imp 5629 8
imp 5630 8
imp 5525 5631
imp 5632 8
imp 5633 8
imp 5460 5634
imp 5635 8
imp 5636 8
all 5637
imp 5638 8
imp 5639 8
all 5640
imp 5641 8
imp 5642 8
all 5643
imp 5644 8
imp 5645 8
all 5646
imp 5647 8
imp 5648 8
all 5649
imp 5650 8
imp 5445 5651
imp 5652 5573
imp 5653 8
imp 5654 96
imp 5655 8
imp 5656 8
imp 65 5657
imp 5658 8
imp 5659 8
all 5660
imp 5661 8
imp 5662 8
all 5663
imp 5664 8
imp 5441 5665
all 5666
imp 5667 8
imp 5437 5668
imp 5669 8
imp 5670 8
imp 21 5671
imp 5672 8
imp 5673 8
all 5674
imp 5675 8
imp 5676 8
all 5677
imp 5678 8
imp 5679 96
imp 5680 8
imp 5681 8
imp 65 5682
imp 5683 8
imp 5684 8
all 5685
imp 5686 8
imp 5687 8
all 5688
imp 5689 8
imp 762 5690
all 5691
imp 5692 8
imp 1109 5693
imp 5694 8
imp 5695 8
imp 21 5696
imp 5697 8
imp 5698 8
all 5699
imp 5700 8
imp 5701 8
all 5702
imp 5703 8
= 12 178
* 179 1209
* 5706 160
= 2 5707
imp 5705 5708
imp 5705 8
imp 5710 72
imp 5711 8
imp 5709 5712
imp 5713 8
imp 5714 96
imp 5715 8
imp 5716 8
imp 65 5717
imp 5718 8
imp 5719 8
all 5720
imp 5721 8
imp 5722 8
all 5723
imp 5724 8
imp 762 5725
all 5726
imp 5727 8
imp 350 5728
imp 5729 8
imp 5730 8
imp 21 5731
imp 5732 8
imp 5733 8
all 5734
imp 5735 8
imp 5736 8
all 5737
imp 5738 8
imp 5739 738
imp 5704 5740
imp 5625 5741
all 5742
all 5743
all 5744
imp 5422 5745
all 5746
all 5747
all 5748
imp 559 4009
imp 5750 8
imp 5751 8
imp 508 5752
imp 5753 8
imp 5754 8
imp 393 5755
imp 5756 8
imp 5757 8
imp 191 5758
imp 5759 8
imp 5760 8
all 5761
imp 5762 8
imp 5763 8
all 5764
imp 5765 8
imp 5766 8
all 5767
imp 5768 8
imp 5769 8
all 5770
imp 5771 8
imp 5772 8
all 5773
imp 5774 8
imp 169 5775
imp 5776 614
imp 5777 8
imp 5778 96
imp 5779 8
imp 5780 8
imp 65 5781
imp 5782 8
imp 5783 8
all 5784
imp 5785 8
imp 5786 8
all 5787
imp 5788 8
imp 159 5789
all 5790
imp 5791 8
imp 153 5792
imp 5793 8
imp 5794 8
imp 21 5795
imp 5796 8
imp 5797 8
all 5798
imp 5799 8
imp 5800 8
all 5801
imp 5802 8
imp 559 2817
imp 5804 8
imp 5805 8
imp 508 5806
imp 5807 8
imp 5808 8
imp 393 5809
imp 5810 8
imp 5811 8
imp 191 5812
imp 5813 8
imp 5814 8
all 5815
imp 5816 8
imp 5817 8
all 5818
imp 5819 8
imp 5820 8
all 5821
imp 5822 8
imp 5823 8
all 5824
imp 5825 8
imp 5826 8
all 5827
imp 5828 8
imp 169 5829
imp 5830 614
imp 5831 8
imp 5832 96
imp 5833 8
imp 5834 8
imp 65 5835
imp 5836 8
imp 5837 8
all 5838
imp 5839 8
imp 5840 8
all 5841
imp 5842 8
imp 159 5843
all 5844
imp 5845 8
imp 653 5846
imp 5847 8
imp 5848 8
imp 21 5849
imp 5850 8
imp 5851 8
all 5852
imp 5853 8
imp 5854 8
all 5855
imp 5856 8
imp 5857 739
imp 5803 5858
imp 133 5859
all 5860
all 5861
all 5862
all 5863
* 560 3081
s 5865
= 43 5866
imp 5867 8
all 5868
imp 5869 8
* 2 5866
+ 5871 4
= 3904 5872
imp 5873 8
all 5874
imp 5875 8
imp 5876 8
imp 5870 5877
imp 5878 8
imp 5879 581
imp 5880 8
imp 5881 8
imp 997 5882
imp 5883 8
imp 5884 8
imp 947 5885
imp 5886 8
imp 5887 8
imp 877 5888
imp 5889 8
imp 5890 8
imp 807 5891
imp 5892 8
imp 5893 8
all 5894
imp 5895 8
imp 5896 8
all 5897
imp 5898 8
imp 5899 8
all 5900
imp 5901 8
imp 5902 8
all 5903
imp 5904 8
imp 5905 8
all 5906
imp 5907 8
imp 791 5908
imp 5909 1045
imp 5910 8
imp 5911 96
imp 5912 8
imp 5913 8
imp 65 5914
imp 5915 8
imp 5916 8
all 5917
imp 5918 8
imp 5919 8
all 5920
imp 5921 8
imp 784 5922
all 5923
imp 5924 8
imp 780 5925
imp 5926 8
imp 5927 8
imp 21 5928
imp 5929 8
imp 5930 8
all 5931
imp 5932 8
imp 5933 8
all 5934
imp 5935 8
imp 5936 96
imp 5937 8
imp 5938 8
imp 65 5939
imp 5940 8
imp 5941 8
all 5942
imp 5943 8
imp 5944 8
all 5945
imp 5946 8
imp 762 5947
all 5948
imp 5949 8
imp 758 5950
imp 5951 8
imp 5952 8
imp 21 5953
imp 5954 8
imp 5955 8
all 5956
imp 5957 8
imp 5958 8
all 5959
imp 5960 8
imp 997 5060
imp 5962 8
imp 5963 8
imp 947 5964
imp 5965 8
imp 5966 8
imp 877 5967
imp 5968 8
imp 5969 8
imp 807 5970
imp 5971 8
imp 5972 8
all 5973
imp 5974 8
imp 5975 8
all 5976
imp 5977 8
imp 5978 8
all 5979
imp 5980 8
imp 5981 8
all 5982
imp 5983 8
imp 5984 8
all 5985
imp 5986 8
imp 791 5987
imp 5988 1045
imp 5989 8
imp 5990 96
imp 5991 8
imp 5992 8
imp 65 5993
imp 5994 8
imp 5995 8
all 5996
imp 5997 8
imp 5998 8
all 5999
imp 6000 8
imp 784 6001
all 6002
imp 6003 8
imp 780 6004
imp 6005 8
imp 6006 8
imp 21 6007
imp 6008 8
imp 6009 8
all 6010
imp 6011 8
imp 6012 8
all 6013
imp 6014 8
imp 6015 96
imp 6016 8
imp 6017 8
imp 65 6018
imp 6019 8
imp 6020 8
all 6021
imp 6022 8
imp 6023 8
all 6024
imp 6025 8
imp 762 6026
all 6027
imp 6028 8
imp 1109 6029
imp 6030 8
imp 6031 8
imp 21 6032
imp 6033 8
imp 6034 8
all 6035
imp 6036 8
imp 6037 8
all 6038
imp 6039 8
imp 6040 1244
imp 5961 6041
all 6042
all 6043
all 6044
imp 5864 6045
all 6046
all 6047
all 6048
all 6049
imp 559 4533
imp 6051 8
imp 6052 8
imp 508 6053
imp 6054 8
imp 6055 8
imp 393 6056
imp 6057 8
imp 6058 8
imp 191 6059
imp 6060 8
imp 6061 8
all 6062
imp 6063 8
imp 6064 8
all 6065
imp 6066 8
imp 6067 8
all 6068
imp 6069 8
imp 6070 8
all 6071
imp 6072 8
imp 6073 8
all 6074
imp 6075 8
imp 169 6076
imp 6077 614
imp 6078 8
imp 6079 96
imp 6080 8
imp 6081 8
imp 65 6082
imp 6083 8
imp 6084 8
all 6085
imp 6086 8
imp 6087 8
all 6088
imp 6089 8
imp 159 6090
all 6091
imp 6092 8
imp 153 6093
imp 6094 8
imp 6095 8
imp 21 6096
imp 6097 8
imp 6098 8
all 6099
imp 6100 8
imp 6101 8
all 6102
imp 6103 8
= 827 662
imp 6105 8
all 6106
imp 6107 8
imp 6108 8
imp 659 6109
imp 6110 8
imp 6111 581
imp 6112 8
imp 6113 8
imp 559 6114
imp 6115 8
imp 6116 8
imp 508 6117
imp 6118 8
imp 6119 8
imp 393 6120
imp 6121 8
imp 6122 8
imp 191 6123
imp 6124 8
imp 6125 8
all 6126
imp 6127 8
imp 6128 8
all 6129
imp 6130 8
imp 6131 8
all 6132
imp 6133 8
imp 6134 8
all 6135
imp 6136 8
imp 6137 8
all 6138
imp 6139 8
imp 169 6140
imp 6141 614
imp 6142 8
imp 6143 96
imp 6144 8
imp 6145 8
imp 65 6146
imp 6147 8
imp 6148 8
all 6149
imp 6150 8
imp 6151 8
all 6152
imp 6153 8
imp 159 6154
all 6155
imp 6156 8
imp 653 6157
imp 6158 8
imp 6159 8
imp 21 6160
imp 6161 8
imp 6162 8
all 6163
imp 6164 8
imp 6165 8
all 6166
imp 6167 8
imp 6168 739
imp 6104 6169
imp 133 6170
all 6171
all 6172
all 6173
all 6174
* 560 3904
s 6176
= 43 6177
imp 6178 8
all 6179
imp 6180 8
* 2 6177
+ 6182 4
= 4428 6183
imp 6184 8
all 6185
imp 6186 8
imp 6187 8
imp 6181 6188
imp 6189 8
imp 6190 581
imp 6191 8
imp 6192 8
imp 997 6193
imp 6194 8
imp 6195 8
imp 947 6196
imp 6197 8
imp 6198 8
imp 877 6199
imp 6200 8
imp 6201 8
imp 807 6202
imp 6203 8
imp 6204 8
all 6205
imp 6206 8
imp 6207 8
all 6208
imp 6209 8
imp 6210 8
all 6211
imp 6212 8
imp 6213 8
all 6214
imp 6215 8
imp 6216 8
all 6217
imp 6218 8
imp 791 6219
imp 6220 1045
imp 6221 8
imp 6222 96
imp 6223 8
imp 6224 8
imp 65 6225
imp 6226 8
imp 6227 8
all 6228
imp 6229 8
imp 6230 8
all 6231
imp 6232 8
imp 784 6233
all 6234
imp 6235 8
imp 780 6236
imp 6237 8
imp 6238 8
imp 21 6239
imp 6240 8
imp 6241 8
all 6242
imp 6243 8
imp 6244 8
all 6245
imp 6246 8
imp 6247 96
imp 6248 8
imp 6249 8
imp 65 6250
imp 6251 8
imp 6252 8
all 6253
imp 6254 8
imp 6255 8
all 6256
imp 6257 8
imp 762 6258
all 6259
imp 6260 8
imp 758 6261
imp 6262 8
imp 6263 8
imp 21 6264
imp 6265 8
imp 6266 8
all 6267
imp 6268 8
imp 6269 8
all 6270
imp 6271 8
= 3081 1118
imp 6273 8
all 6274
imp 6275 8
imp 6276 8
imp 1116 6277
imp 6278 8
imp 6279 581
imp 6280 8
imp 6281 8
imp 997 6282
imp 6283 8
imp 6284 8
imp 947 6285
imp 6286 8
imp 6287 8
imp 877 6288
imp 6289 8
imp 6290 8
imp 807 6291
imp 6292 8
imp 6293 8
all 6294
imp 6295 8
imp 6296 8
all 6297
imp 6298 8
imp 6299 8
all 6300
imp 6301 8
imp 6302 8
all 6303
imp 6304 8
imp 6305 8
all 6306
imp 6307 8
imp 791 6308
imp 6309 1045
imp 6310 8
imp 6311 96
imp 6312 8
imp 6313 8
imp 65 6314
imp 6315 8
imp 6316 8
all 6317
imp 6318 8
imp 6319 8
all 6320
imp 6321 8
imp 784 6322
all 6323
imp 6324 8
imp 780 6325
imp 6326 8
imp 6327 8
imp 21 6328
imp 6329 8
imp 6330 8
all 6331
imp 6332 8
imp 6333 8
all 6334
imp 6335 8
imp 6336 96
imp 6337 8
imp 6338 8
imp 65 6339
imp 6340 8
imp 6341 8
all 6342
imp 6343 8
imp 6344 8
all 6345
imp 6346 8
imp 762 6347
all 6348
imp 6349 8
imp 1109 6350
imp 6351 8
imp 6352 8
imp 21 6353
imp 6354 8
imp 6355 8
all 6356
imp 6357 8
imp 6358 8
all 6359
imp 6360 8
imp 6361 1244
imp 6272 6362
all 6363
all 6364
all 6365
imp 6175 6366
all 6367
all 6368
all 6369
all 6370
all 6371
imp 559 5060
imp 6373 8
imp 6374 8
imp 508 6375
imp 6376 8
imp 6377 8
imp 393 6378
imp 6379 8
imp 6380 8
imp 191 6381
imp 6382 8
imp 6383 8
all 6384
imp 6385 8
imp 6386 8
all 6387
imp 6388 8
imp 6389 8
all 6390
imp 6391 8
imp 6392 8
all 6393
imp 6394 8
imp 6395 8
all 6396
imp 6397 8
imp 169 6398
imp 6399 614
imp 6400 8
imp 6401 96
imp 6402 8
imp 6403 8
imp 65 6404
imp 6405 8
imp 6406 8
all 6407
imp 6408 8
imp 6409 8
all 6410
imp 6411 8
imp 159 6412
all 6413
imp 6414 8
imp 153 6415
imp 6416 8
imp 6417 8
imp 21 6418
imp 6419 8
imp 6420 8
all 6421
imp 6422 8
imp 6423 8
all 6424
imp 6425 8
imp 6426 740
imp 133 6427
all 6428
all 6429
all 6430
all 6431
* 560 4428
s 6433
= 43 6434
imp 6435 8
all 6436
imp 6437 8
* 2 6434
+ 6439 4
= 4955 6440
imp 6441 8
all 6442
imp 6443 8
imp 6444 8
imp 6438 6445
imp 6446 8
imp 6447 581
imp 6448 8
imp 6449 8
imp 997 6450
imp 6451 8
imp 6452 8
imp 947 6453
imp 6454 8
imp 6455 8
imp 877 6456
imp 6457 8
imp 6458 8
imp 807 6459
imp 6460 8
imp 6461 8
all 6462
imp 6463 8
imp 6464 8
all 6465
imp 6466 8
imp 6467 8
all 6468
imp 6469 8
imp 6470 8
all 6471
imp 6472 8
imp 6473 8
all 6474
imp 6475 8
imp 791 6476
imp 6477 1045
imp 6478 8
imp 6479 96
imp 6480 8
imp 6481 8
imp 65 6482
imp 6483 8
imp 6484 8
all 6485
imp 6486 8
imp 6487 8
all 6488
imp 6489 8
imp 784 6490
all 6491
imp 6492 8
imp 780 6493
imp 6494 8
imp 6495 8
imp 21 6496
imp 6497 8
imp 6498 8
all 6499
imp 6500 8
imp 6501 8
all 6502
imp 6503 8
imp 6504 96
imp 6505 8
imp 6506 8
imp 65 6507
imp 6508 8
imp 6509 8
all 6510
imp 6511 8
imp 6512 8
all 6513
imp 6514 8
imp 762 6515
all 6516
imp 6517 8
imp 758 6518
imp 6519 8
imp 6520 8
imp 21 6521
imp 6522 8
imp 6523 8
all 6524
imp 6525 8
imp 6526 8
all 6527
imp 6528 8
imp 6529 1245
all 6530
all 6531
all 6532
imp 6432 6533
all 6534
all 6535
all 6536
all 6537
all 6538
all 6539
= 3081 569
imp 6541 8
all 6542
imp 6543 8
imp 6544 8
imp 566 6545
imp 6546 8
imp 6547 581
imp 6548 8
imp 6549 8
imp 559 6550
imp 6551 8
imp 6552 8
imp 508 6553
imp 6554 8
imp 6555 8
imp 393 6556
imp 6557 8
imp 6558 8
imp 191 6559
imp 6560 8
imp 6561 8
all 6562
imp 6563 8
imp 6564 8
all 6565
imp 6566 8
imp 6567 8
all 6568
imp 6569 8
imp 6570 8
all 6571
imp 6572 8
imp 6573 8
all 6574
imp 6575 8
imp 169 6576
imp 6577 614
imp 6578 8
imp 6579 96
imp 6580 8
imp 6581 8
imp 65 6582
imp 6583 8
imp 6584 8
all 6585
imp 6586 8
imp 6587 8
all 6588
imp 6589 8
imp 159 6590
all 6591
imp 6592 8
imp 153 6593
imp 6594 8
imp 6595 8
imp 21 6596
imp 6597 8
imp 6598 8
all 6599
imp 6600 8
imp 6601 8
all 6602
imp 6603 8
imp 6604 740
imp 133 6605
all 6606
all 6607
all 6608
all 6609
= 5468 1005
imp 6611 8
all 6612
imp 6613 8
imp 6614 8
imp 1003 6615
imp 6616 8
imp 6617 581
imp 6618 8
imp 6619 8
imp 997 6620
imp 6621 8
imp 6622 8
imp 947 6623
imp 6624 8
imp 6625 8
imp 877 6626
imp 6627 8
imp 6628 8
imp 807 6629
imp 6630 8
imp 6631 8
all 6632
imp 6633 8
imp 6634 8
all 6635
imp 6636 8
imp 6637 8
all 6638
imp 6639 8
imp 6640 8
all 6641
imp 6642 8
imp 6643 8
all 6644
imp 6645 8
imp 791 6646
imp 6647 1045
imp 6648 8
imp 6649 96
imp 6650 8
imp 6651 8
imp 65 6652
imp 6653 8
imp 6654 8
all 6655
imp 6656 8
imp 6657 8
all 6658
imp 6659 8
imp 784 6660
all 6661
imp 6662 8
imp 780 6663
imp 6664 8
imp 6665 8
imp 21 6666
imp 6667 8
imp 6668 8
all 6669
imp 6670 8
imp 6671 8
all 6672
imp 6673 8
imp 6674 96
imp 6675 8
imp 6676 8
imp 65 6677
imp 6678 8
imp 6679 8
all 6680
imp 6681 8
imp 6682 8
all 6683
imp 6684 8
imp 762 6685
all 6686
imp 6687 8
imp 758 6688
imp 6689 8
imp 6690 8
imp 21 6691
imp 6692 8
imp 6693 8
all 6694
imp 6695 8
imp 6696 8
all 6697
imp 6698 8
imp 6699 1245
all 6700
all 6701
all 6702
imp 6610 6703
all 6704
all 6705
all 6706
all 6707
all 6708
all 6709
all 6710
mp 1259 2155 2155
spec 1258 1209 6712
spec 6711 160 6713
spec 6540 66 6714
spec 6372 68 6715
spec 6050 334 6716
spec 5749 44 6717
spec 5265 25 6718
spec 4737 22 6719
spec 4212 335 6720
= 50 763
imp 6722 8
all 6723
imp 6724 8
* 4 164
s 6726
+ 6727 2
= 6728 244
imp 6729 8
all 6730
imp 6731 8
+ 249 6726
= 25 6733
imp 6734 8
all 6735
imp 6736 8
imp 6737 8
imp 6732 6738
imp 6739 8
imp 238 6740
imp 6725 6741
all 6742
all 6743
* 1598 4
s 6745
= 1306 6746
imp 6747 8
all 6748
imp 6749 8
* 2 6746
+ 6751 1209
= 12 6752
imp 6753 8
all 6754
imp 6755 8
imp 6756 8
imp 6750 6757
imp 6758 8
imp 6759 8
imp 6744 6760
imp 6761 8
imp 6762 8
imp 217 6763
imp 6764 8
imp 6765 8
all 6766
imp 6767 8
imp 6768 8
all 6769
imp 6770 8
= 1266 165
imp 6772 8
all 6773
imp 6774 8
* 134 1110
s 6776
= 50 6777
imp 6778 8
all 6779
imp 6780 8
* 2 6777
+ 6782 12
= 262 6783
imp 6784 8
all 6785
imp 6786 8
imp 6787 8
imp 6781 6788
imp 6789 8
imp 6790 1404
imp 6791 8
imp 6792 8
all 6793
imp 6794 8
imp 6795 8
all 6796
imp 6797 8
imp 6798 96
imp 6799 8
imp 6800 8
imp 65 6801
imp 6802 8
imp 6803 8
all 6804
imp 6805 8
imp 6806 8
all 6807
imp 6808 8
imp 1289 6809
all 6810
imp 6811 8
imp 1285 6812
imp 6813 8
imp 6814 8
imp 21 6815
imp 6816 8
imp 6817 8
all 6818
imp 6819 8
imp 6820 8
all 6821
imp 6822 8
* 134 201
s 6824
= 50 6825
imp 6826 8
all 6827
imp 6828 8
* 2 6825
+ 6830 12
= 567 6831
imp 6832 8
all 6833
imp 6834 8
imp 6835 8
imp 6829 6836
imp 6837 8
imp 6838 1404
imp 6839 8
imp 6840 8
all 6841
imp 6842 8
imp 6843 8
all 6844
imp 6845 8
imp 6846 96
imp 6847 8
imp 6848 8
imp 65 6849
imp 6850 8
imp 6851 8
all 6852
imp 6853 8
imp 6854 8
all 6855
imp 6856 8
imp 1289 6857
all 6858
imp 6859 8
imp 1449 6860
imp 6861 8
imp 6862 8
imp 21 6863
imp 6864 8
imp 6865 8
all 6866
imp 6867 8
imp 6868 8
all 6869
imp 6870 8
+ 2 136
= 4 6872
imp 1498 6873
imp 6874 1505
imp 6875 8
imp 6871 6876
imp 6823 6877
imp 6775 6878
all 6879
all 6880
all 6881
= 135 155
imp 6883 8
all 6884
imp 6885 8
= 1266 764
imp 6887 8
all 6888
imp 6889 8
* 134 262
s 6891
= 50 6892
imp 6893 8
all 6894
imp 6895 8
* 2 6892
+ 6897 12
= 815 6898
imp 6899 8
all 6900
imp 6901 8
imp 6902 8
imp 6896 6903
imp 6904 8
imp 6905 1404
imp 6906 8
imp 6907 8
all 6908
imp 6909 8
imp 6910 8
all 6911
imp 6912 8
imp 6913 96
imp 6914 8
imp 6915 8
imp 65 6916
imp 6917 8
imp 6918 8
all 6919
imp 6920 8
imp 6921 8
all 6922
imp 6923 8
imp 1289 6924
all 6925
imp 6926 8
imp 1285 6927
imp 6928 8
imp 6929 8
imp 21 6930
imp 6931 8
imp 6932 8
all 6933
imp 6934 8
imp 6935 8
all 6936
imp 6937 8
* 134 567
s 6939
= 50 6940
imp 6941 8
all 6942
imp 6943 8
* 2 6940
+ 6945 12
= 1110 6946
imp 6947 8
all 6948
imp 6949 8
imp 6950 8
imp 6944 6951
imp 6952 8
imp 6953 1404
imp 6954 8
imp 6955 8
all 6956
imp 6957 8
imp 6958 8
all 6959
imp 6960 8
imp 6961 96
imp 6962 8
imp 6963 8
imp 65 6964
imp 6965 8
imp 6966 8
all 6967
imp 6968 8
imp 6969 8
all 6970
imp 6971 8
imp 1289 6972
all 6973
imp 6974 8
imp 1449 6975
imp 6976 8
imp 6977 8
imp 21 6978
imp 6979 8
imp 6980 8
all 6981
imp 6982 8
imp 6983 8
all 6984
imp 6985 8
+ 2 154
= 4 6987
imp 1498 6988
imp 6989 1505
imp 6990 8
imp 6986 6991
imp 6938 6992
imp 6890 6993
all 6994
all 6995
all 6996
* 4 763
s 6998
+ 6999 2
= 7000 244
imp 7001 8
all 7002
imp 7003 8
+ 249 6998
= 25 7005
imp 7006 8
all 7007
imp 7008 8
imp 7009 8
imp 7004 7010
imp 7011 8
imp 238 7012
imp 296 7013
all 7014
all 7015
+ 137 2
= 7017 301
imp 7018 8
all 7019
imp 7020 8
+ 306 136
= 12 7022
imp 7023 8
all 7024
imp 7025 8
imp 7026 8
imp 7021 7027
imp 7028 8
imp 7029 8
imp 7016 7030
imp 7031 8
imp 7032 8
imp 217 7033
imp 7034 8
imp 7035 8
all 7036
imp 7037 8
imp 7038 8
all 7039
imp 7040 8
= 25 136
imp 7042 2066
imp 7042 8
imp 7044 72
imp 7045 8
imp 7043 7046
imp 7047 8
= 1261 2265
imp 7049 8
all 7050
imp 7051 8
+ 2270 334
= 12 7053
imp 7054 8
all 7055
imp 7056 8
imp 7057 8
imp 7052 7058
imp 7059 8
+ 22 1209
s 7061
+ 7062 2
= 7063 1607
imp 7064 8
all 7065
imp 7066 8
= 135 763
imp 7068 8
all 7069
imp 7070 8
imp 7071 398
+ 763 2
= 7073 44
imp 7074 8
all 7075
imp 7076 8
+ 178 22
= 7078 66
= 50 567
imp 7080 8
all 7081
imp 7082 8
imp 7083 258
all 7084
all 7085
* 1626 4
s 7087
= 129 7088
imp 7089 8
all 7090
imp 7091 8
* 2 7088
+ 7093 25
= 12 7094
imp 7095 8
all 7096
imp 7097 8
imp 7098 8
imp 7092 7099
imp 7100 8
imp 7101 8
imp 7086 7102
imp 7103 8
imp 7104 8
imp 217 7105
imp 7106 8
imp 7107 8
all 7108
imp 7109 8
imp 7110 8
all 7111
imp 7112 8
imp 7113 484
imp 7114 8
imp 7115 8
imp 442 7116
imp 7117 8
imp 7118 8
imp 7079 7119
imp 7120 8
imp 7121 8
all 7122
imp 7123 8
imp 7124 8
all 7125
imp 7126 8
imp 7127 8
all 7128
imp 7129 8
imp 7130 8
all 7131
imp 7132 8
imp 7077 7133
imp 7134 8
imp 7072 7135
imp 7136 8
= 50 171
imp 7138 8
all 7139
imp 7140 8
imp 7141 2385
all 7142
all 7143
* 1607 4
s 7145
= 129 7146
imp 7147 8
all 7148
imp 7149 8
* 2 7146
+ 7151 25
= 12 7152
imp 7153 8
all 7154
imp 7155 8
imp 7156 8
imp 7150 7157
imp 7158 8
imp 7159 8
imp 7144 7160
imp 7161 8
imp 7162 8
imp 217 7163
imp 7164 8
imp 7165 8
all 7166
imp 7167 8
imp 7168 8
all 7169
imp 7170 8
imp 7171 2529
imp 7172 8
imp 7173 8
imp 7137 7174
imp 7175 8
imp 7176 8
imp 2369 7177
imp 7178 8
imp 7179 8
imp 2301 7180
imp 7181 8
imp 7182 8
all 7183
imp 7184 8
imp 7185 8
all 7186
imp 7187 8
imp 7188 8
all 7189
imp 7190 8
imp 7191 8
all 7192
imp 7193 8
imp 7194 8
all 7195
imp 7196 8
imp 7067 7197
imp 7067 8
imp 7199 72
imp 7200 8
imp 7198 7201
imp 7202 8
imp 7203 96
imp 7204 8
imp 7205 8
imp 65 7206
imp 7207 8
imp 7208 8
all 7209
imp 7210 8
imp 7211 8
all 7212
imp 7213 8
imp 2282 7214
all 7215
imp 7216 8
imp 7060 7217
imp 7218 8
imp 7219 8
imp 21 7220
imp 7221 8
imp 7222 8
all 7223
imp 7224 8
imp 7225 8
all 7226
imp 7227 8
imp 7171 2417
imp 7229 8
imp 7230 8
imp 7137 7231
imp 7232 8
imp 7233 8
imp 2369 7234
imp 7235 8
imp 7236 8
imp 2301 7237
imp 7238 8
imp 7239 8
all 7240
imp 7241 8
imp 7242 8
all 7243
imp 7244 8
imp 7245 8
all 7246
imp 7247 8
imp 7248 8
all 7249
imp 7250 8
imp 7251 8
all 7252
imp 7253 8
imp 7067 7254
imp 7255 7201
imp 7256 8
imp 7257 96
imp 7258 8
imp 7259 8
imp 65 7260
imp 7261 8
imp 7262 8
all 7263
imp 7264 8
imp 7265 8
all 7266
imp 7267 8
imp 2282 7268
all 7269
imp 7270 8
imp 3701 7271
imp 7272 8
imp 7273 8
imp 21 7274
imp 7275 8
imp 7276 8
all 7277
imp 7278 8
imp 7279 8
all 7280
imp 7281 8
imp 7282 2649
imp 7228 7283
imp 7048 7284
imp 7041 7285
imp 6997 7286
imp 6886 7287
= 1261 1598
imp 7289 8
all 7290
imp 7291 8
= 1266 532
imp 7293 8
all 7294
imp 7295 8
* 134 815
s 7297
= 50 7298
imp 7299 8
all 7300
imp 7301 8
* 2 7298
+ 7303 12
= 218 7304
imp 7305 8
all 7306
imp 7307 8
imp 7308 8
imp 7302 7309
imp 7310 8
imp 7311 1404
imp 7312 8
imp 7313 8
all 7314
imp 7315 8
imp 7316 8
all 7317
imp 7318 8
imp 7319 96
imp 7320 8
imp 7321 8
imp 65 7322
imp 7323 8
imp 7324 8
all 7325
imp 7326 8
imp 7327 8
all 7328
imp 7329 8
imp 1289 7330
all 7331
imp 7332 8
imp 1285 7333
imp 7334 8
imp 7335 8
imp 21 7336
imp 7337 8
imp 7338 8
all 7339
imp 7340 8
imp 7341 8
all 7342
imp 7343 8
imp 1449 6812
imp 7345 8
imp 7346 8
imp 21 7347
imp 7348 8
imp 7349 8
all 7350
imp 7351 8
imp 7352 8
all 7353
imp 7354 8
+ 2 408
= 4 7356
imp 1498 7357
imp 7358 1505
imp 7359 8
imp 7355 7360
imp 7344 7361
imp 7296 7362
all 7363
all 7364
all 7365
* 4 292
s 7367
+ 7368 2
= 7369 244
imp 7370 8
all 7371
imp 7372 8
+ 249 7367
= 25 7374
imp 7375 8
all 7376
imp 7377 8
imp 7378 8
imp 7373 7379
imp 7380 8
imp 238 7381
imp 951 7382
all 7383
all 7384
+ 155 2
= 7386 972
imp 7387 8
all 7388
imp 7389 8
+ 977 154
= 12 7391
imp 7392 8
all 7393
imp 7394 8
imp 7395 8
imp 7390 7396
imp 7397 8
imp 7398 8
imp 7385 7399
imp 7400 8
imp 7401 8
imp 217 7402
imp 7403 8
imp 7404 8
all 7405
imp 7406 8
imp 7407 8
all 7408
imp 7409 8
= 44 154
imp 7411 1212
imp 7411 8
imp 7413 72
imp 7414 8
imp 7412 7415
imp 7416 8
= 2653 767
imp 7418 8
all 7419
imp 7420 8
+ 772 68
= 12 7422
imp 7423 8
all 7424
imp 7425 8
imp 7426 8
imp 7421 7427
imp 7428 8
= 1597 179
imp 7430 8
all 7431
imp 7432 8
imp 1758 967
all 7434
all 7435
imp 7436 1793
imp 7437 8
imp 7438 8
imp 217 7439
imp 7440 8
imp 7441 8
all 7442
imp 7443 8
imp 7444 8
all 7445
imp 7446 8
imp 7447 1015
imp 7448 8
imp 7449 8
imp 1754 7450
imp 7451 8
imp 7452 8
imp 877 7453
imp 7454 8
imp 7455 8
imp 807 7456
imp 7457 8
imp 7458 8
all 7459
imp 7460 8
imp 7461 8
all 7462
imp 7463 8
imp 7464 8
all 7465
imp 7466 8
imp 7467 8
all 7468
imp 7469 8
imp 7470 8
all 7471
imp 7472 8
imp 7433 7473
imp 7433 8
imp 7475 72
imp 7476 8
imp 7474 7477
imp 7478 8
imp 7479 96
imp 7480 8
imp 7481 8
imp 65 7482
imp 7483 8
imp 7484 8
all 7485
imp 7486 8
imp 7487 8
all 7488
imp 7489 8
imp 784 7490
all 7491
imp 7492 8
imp 7429 7493
imp 7494 8
imp 7495 8
imp 21 7496
imp 7497 8
imp 7498 8
all 7499
imp 7500 8
imp 7501 8
all 7502
imp 7503 8
imp 7447 1128
imp 7505 8
imp 7506 8
imp 1754 7507
imp 7508 8
imp 7509 8
imp 877 7510
imp 7511 8
imp 7512 8
imp 807 7513
imp 7514 8
imp 7515 8
all 7516
imp 7517 8
imp 7518 8
all 7519
imp 7520 8
imp 7521 8
all 7522
imp 7523 8
imp 7524 8
all 7525
imp 7526 8
imp 7527 8
all 7528
imp 7529 8
imp 7433 7530
imp 7531 7477
imp 7532 8
imp 7533 96
imp 7534 8
imp 7535 8
imp 65 7536
imp 7537 8
imp 7538 8
all 7539
imp 7540 8
imp 7541 8
all 7542
imp 7543 8
imp 784 7544
all 7545
imp 7546 8
imp 4311 7547
imp 7548 8
imp 7549 8
imp 21 7550
imp 7551 8
imp 7552 8
all 7553
imp 7554 8
imp 7555 8
all 7556
imp 7557 8
imp 7558 3010
imp 7504 7559
imp 7417 7560
imp 7410 7561
imp 7366 7562
imp 7292 7563
all 7564
= 2653 165
imp 7566 8
all 7567
imp 7568 8
= 1266 1607
imp 7570 8
all 7571
imp 7572 8
* 134 218
s 7574
= 50 7575
imp 7576 8
all 7577
imp 7578 8
* 2 7575
+ 7580 12
= 2319 7581
imp 7582 8
all 7583
imp 7584 8
imp 7585 8
imp 7579 7586
imp 7587 8
imp 7588 1404
imp 7589 8
imp 7590 8
all 7591
imp 7592 8
imp 7593 8
all 7594
imp 7595 8
imp 7596 96
imp 7597 8
imp 7598 8
imp 65 7599
imp 7600 8
imp 7601 8
all 7602
imp 7603 8
imp 7604 8
all 7605
imp 7606 8
imp 1289 7607
all 7608
imp 7609 8
imp 1285 7610
imp 7611 8
imp 7612 8
imp 21 7613
imp 7614 8
imp 7615 8
all 7616
imp 7617 8
imp 7618 8
all 7619
imp 7620 8
imp 1449 6927
imp 7622 8
imp 7623 8
imp 21 7624
imp 7625 8
imp 7626 8
all 7627
imp 7628 8
imp 7629 8
all 7630
imp 7631 8
+ 2 164
= 4 7633
imp 1498 7634
imp 7635 1505
imp 7636 8
imp 7632 7637
imp 7621 7638
imp 7573 7639
all 7640
all 7641
all 7642
* 4 405
s 7644
+ 7645 2
= 7646 244
imp 7647 8
all 7648
imp 7649 8
+ 249 7644
= 25 7651
imp 7652 8
all 7653
imp 7654 8
imp 7655 8
imp 7650 7656
imp 7657 8
imp 238 7658
imp 512 7659
all 7660
all 7661
+ 1598 2
= 7663 534
imp 7664 8
all 7665
imp 7666 8
+ 539 408
= 12 7668
imp 7669 8
all 7670
imp 7671 8
imp 7672 8
imp 7667 7673
imp 7674 8
imp 7675 8
imp 7662 7676
imp 7677 8
imp 7678 8
imp 217 7679
imp 7680 8
imp 7681 8
all 7682
imp 7683 8
imp 7684 8
all 7685
imp 7686 8
= 334 408
imp 7688 2981
imp 7688 8
imp 7690 72
imp 7691 8
imp 7689 7692
imp 7693 8
+ 22 154
s 7695
+ 7696 2
= 7697 172
imp 7698 8
all 7699
imp 7700 8
= 135 405
imp 7702 8
all 7703
imp 7704 8
imp 7705 398
+ 405 2
= 7707 44
imp 7708 8
all 7709
imp 7710 8
+ 450 22
= 7712 66
= 50 262
imp 7714 8
all 7715
imp 7716 8
imp 7717 258
all 7718
all 7719
* 792 4
s 7721
= 129 7722
imp 7723 8
all 7724
imp 7725 8
* 2 7722
+ 7727 25
= 12 7728
imp 7729 8
all 7730
imp 7731 8
imp 7732 8
imp 7726 7733
imp 7734 8
imp 7735 8
imp 7720 7736
imp 7737 8
imp 7738 8
imp 217 7739
imp 7740 8
imp 7741 8
all 7742
imp 7743 8
imp 7744 8
all 7745
imp 7746 8
imp 7747 484
imp 7748 8
imp 7749 8
imp 442 7750
imp 7751 8
imp 7752 8
imp 7713 7753
imp 7754 8
imp 7755 8
all 7756
imp 7757 8
imp 7758 8
all 7759
imp 7760 8
imp 7761 8
all 7762
imp 7763 8
imp 7764 8
all 7765
imp 7766 8
imp 7711 7767
imp 7768 8
imp 7706 7769
imp 7770 8
imp 893 2785
all 7772
all 7773
imp 7774 912
imp 7775 8
imp 7776 8
imp 217 7777
imp 7778 8
imp 7779 8
all 7780
imp 7781 8
imp 7782 8
all 7783
imp 7784 8
imp 7785 2817
imp 7786 8
imp 7787 8
imp 7771 7788
imp 7789 8
imp 7790 8
imp 2769 7791
imp 7792 8
imp 7793 8
imp 2704 7794
imp 7795 8
imp 7796 8
all 7797
imp 7798 8
imp 7799 8
all 7800
imp 7801 8
imp 7802 8
all 7803
imp 7804 8
imp 7805 8
all 7806
imp 7807 8
imp 7808 8
all 7809
imp 7810 8
imp 7701 7811
imp 7701 8
imp 7813 72
imp 7814 8
imp 7812 7815
imp 7816 8
imp 7817 96
imp 7818 8
imp 7819 8
imp 65 7820
imp 7821 8
imp 7822 8
all 7823
imp 7824 8
imp 7825 8
all 7826
imp 7827 8
imp 2685 7828
all 7829
imp 7830 8
imp 4749 7831
imp 7832 8
imp 7833 8
imp 21 7834
imp 7835 8
imp 7836 8
all 7837
imp 7838 8
imp 7839 8
all 7840
imp 7841 8
imp 7785 2529
imp 7843 8
imp 7844 8
imp 7771 7845
imp 7846 8
imp 7847 8
imp 2769 7848
imp 7849 8
imp 7850 8
imp 2704 7851
imp 7852 8
imp 7853 8
all 7854
imp 7855 8
imp 7856 8
all 7857
imp 7858 8
imp 7859 8
all 7860
imp 7861 8
imp 7862 8
all 7863
imp 7864 8
imp 7865 8
all 7866
imp 7867 8
imp 7701 7868
imp 7869 7815
imp 7870 8
imp 7871 96
imp 7872 8
imp 7873 8
imp 65 7874
imp 7875 8
imp 7876 8
all 7877
imp 7878 8
imp 7879 8
all 7880
imp 7881 8
imp 2685 7882
all 7883
imp 7884 8
imp 4836 7885
imp 7886 8
imp 7887 8
imp 21 7888
imp 7889 8
imp 7890 8
all 7891
imp 7892 8
imp 7893 8
all 7894
imp 7895 8
imp 7896 738
imp 7842 7897
imp 7694 7898
imp 7687 7899
imp 7643 7900
imp 7569 7901
all 7902
all 7903
+ 560 2
= 7905 764
imp 7906 8
all 7907
imp 7908 8
= 1266 179
imp 7910 8
all 7911
imp 7912 8
* 134 2319
s 7914
= 50 7915
imp 7916 8
all 7917
imp 7918 8
* 2 7915
+ 7920 12
= 827 7921
imp 7922 8
all 7923
imp 7924 8
imp 7925 8
imp 7919 7926
imp 7927 8
imp 7928 1404
imp 7929 8
imp 7930 8
all 7931
imp 7932 8
imp 7933 8
all 7934
imp 7935 8
imp 7936 96
imp 7937 8
imp 7938 8
imp 65 7939
imp 7940 8
imp 7941 8
all 7942
imp 7943 8
imp 7944 8
all 7945
imp 7946 8
imp 1289 7947
all 7948
imp 7949 8
imp 1285 7950
imp 7951 8
imp 7952 8
imp 21 7953
imp 7954 8
imp 7955 8
all 7956
imp 7957 8
imp 7958 8
all 7959
imp 7960 8
imp 1449 7333
imp 7962 8
imp 7963 8
imp 21 7964
imp 7965 8
imp 7966 8
all 7967
imp 7968 8
imp 7969 8
all 7970
imp 7971 8
+ 2 763
= 4 7973
imp 1498 7974
imp 7975 1505
imp 7976 8
imp 7972 7977
imp 7961 7978
imp 7913 7979
all 7980
all 7981
all 7982
* 4 178
s 7984
+ 7985 2
= 7986 244
imp 7987 8
all 7988
imp 7989 8
+ 249 7984
= 25 7991
imp 7992 8
all 7993
imp 7994 8
imp 7995 8
imp 7990 7996
imp 7997 8
imp 238 7998
imp 7141 7999
all 8000
all 8001
= 1261 7146
imp 8003 8
all 8004
imp 8005 8
+ 7151 334
= 12 8007
imp 8008 8
all 8009
imp 8010 8
imp 8011 8
imp 8006 8012
imp 8013 8
imp 8014 8
imp 8002 8015
imp 8016 8
imp 8017 8
imp 217 8018
imp 8019 8
imp 8020 8
all 8021
imp 8022 8
imp 8023 8
all 8024
imp 8025 8
= 68 164
* 3373 22
= 2 8028
imp 8027 8029
imp 8027 8
imp 8031 72
imp 8032 8
imp 8030 8033
imp 8034 8
+ 22 408
s 8036
+ 8037 2
= 8038 451
imp 8039 8
all 8040
imp 8041 8
= 135 178
imp 8043 8
all 8044
imp 8045 8
imp 8046 398
+ 178 2
= 8048 44
imp 8049 8
all 8050
imp 8051 8
+ 660 22
= 8053 66
= 50 815
imp 8055 8
all 8056
imp 8057 8
imp 8058 258
all 8059
all 8060
* 1635 4
s 8062
= 129 8063
imp 8064 8
all 8065
imp 8066 8
* 2 8063
+ 8068 25
= 12 8069
imp 8070 8
all 8071
imp 8072 8
imp 8073 8
imp 8067 8074
imp 8075 8
imp 8076 8
imp 8061 8077
imp 8078 8
imp 8079 8
imp 217 8080
imp 8081 8
imp 8082 8
all 8083
imp 8084 8
imp 8085 8
all 8086
imp 8087 8
imp 8088 484
imp 8089 8
imp 8090 8
imp 442 8091
imp 8092 8
imp 8093 8
imp 8054 8094
imp 8095 8
imp 8096 8
all 8097
imp 8098 8
imp 8099 8
all 8100
imp 8101 8
imp 8102 8
all 8103
imp 8104 8
imp 8105 8
all 8106
imp 8107 8
imp 8052 8108
imp 8109 8
imp 8047 8110
imp 8111 8
imp 446 3154
all 8113
all 8114
imp 8115 467
imp 8116 8
imp 8117 8
imp 217 8118
imp 8119 8
imp 8120 8
all 8121
imp 8122 8
imp 8123 8
all 8124
imp 8125 8
imp 8126 3186
imp 8127 8
imp 8128 8
imp 8112 8129
imp 8130 8
imp 8131 8
imp 3138 8132
imp 8133 8
imp 8134 8
imp 3073 8135
imp 8136 8
imp 8137 8
all 8138
imp 8139 8
imp 8140 8
all 8141
imp 8142 8
imp 8143 8
all 8144
imp 8145 8
imp 8146 8
all 8147
imp 8148 8
imp 8149 8
all 8150
imp 8151 8
imp 8042 8152
imp 8042 8
imp 8154 72
imp 8155 8
imp 8153 8156
imp 8157 8
imp 8158 96
imp 8159 8
imp 8160 8
imp 65 8161
imp 8162 8
imp 8163 8
all 8164
imp 8165 8
imp 8166 8
all 8167
imp 8168 8
imp 3054 8169
all 8170
imp 8171 8
imp 5277 8172
imp 8173 8
imp 8174 8
imp 21 8175
imp 8176 8
imp 8177 8
all 8178
imp 8179 8
imp 8180 8
all 8181
imp 8182 8
imp 8126 1015
imp 8184 8
imp 8185 8
imp 8112 8186
imp 8187 8
imp 8188 8
imp 3138 8189
imp 8190 8
imp 8191 8
imp 3073 8192
imp 8193 8
imp 8194 8
all 8195
imp 8196 8
imp 8197 8
all 8198
imp 8199 8
imp 8200 8
all 8201
imp 8202 8
imp 8203 8
all 8204
imp 8205 8
imp 8206 8
all 8207
imp 8208 8
imp 8042 8209
imp 8210 8156
imp 8211 8
imp 8212 96
imp 8213 8
imp 8214 8
imp 65 8215
imp 8216 8
imp 8217 8
all 8218
imp 8219 8
imp 8220 8
all 8221
imp 8222 8
imp 3054 8223
all 8224
imp 8225 8
imp 5350 8226
imp 8227 8
imp 8228 8
imp 21 8229
imp 8230 8
imp 8231 8
all 8232
imp 8233 8
imp 8234 8
all 8235
imp 8236 8
imp 8237 738
imp 8183 8238
imp 8035 8239
imp 8026 8240
imp 7983 8241
imp 7909 8242
all 8243
all 8244
all 8245
+ 2042 2
= 8247 532
imp 8248 8
all 8249
imp 8250 8
= 1266 172
imp 8252 8
all 8253
imp 8254 8
* 134 827
s 8256
= 50 8257
imp 8258 8
all 8259
imp 8260 8
* 2 8257
+ 8262 12
= 2310 8263
imp 8264 8
all 8265
imp 8266 8
imp 8267 8
imp 8261 8268
imp 8269 8
imp 8270 1404
imp 8271 8
imp 8272 8
all 8273
imp 8274 8
imp 8275 8
all 8276
imp 8277 8
imp 8278 96
imp 8279 8
imp 8280 8
imp 65 8281
imp 8282 8
imp 8283 8
all 8284
imp 8285 8
imp 8286 8
all 8287
imp 8288 8
imp 1289 8289
all 8290
imp 8291 8
imp 1285 8292
imp 8293 8
imp 8294 8
imp 21 8295
imp 8296 8
imp 8297 8
all 8298
imp 8299 8
imp 8300 8
all 8301
imp 8302 8
imp 1449 7610
imp 8304 8
imp 8305 8
imp 21 8306
imp 8307 8
imp 8308 8
all 8309
imp 8310 8
imp 8311 8
all 8312
imp 8313 8
imp 8314 1507
imp 8303 8315
imp 8255 8316
all 8317
all 8318
all 8319
* 4 171
s 8321
+ 8322 2
= 8323 244
imp 8324 8
all 8325
imp 8326 8
+ 249 8321
= 25 8328
imp 8329 8
all 8330
imp 8331 8
imp 8332 8
imp 8327 8333
imp 8334 8
imp 238 8335
imp 1758 8336
all 8337
all 8338
= 1261 1779
imp 8340 8
all 8341
imp 8342 8
+ 1784 334
= 12 8344
imp 8345 8
all 8346
imp 8347 8
imp 8348 8
imp 8343 8349
imp 8350 8
imp 8351 8
imp 8339 8352
imp 8353 8
imp 8354 8
imp 217 8355
imp 8356 8
imp 8357 8
all 8358
imp 8359 8
imp 8360 8
all 8361
imp 8362 8
= 66 763
* 764 25
* 8365 22
= 2 8366
imp 8364 8367
imp 8364 8
imp 8369 72
imp 8370 8
imp 8368 8371
imp 8372 8
= 135 3859
imp 8374 8
all 8375
imp 8376 8
+ 3864 44
= 12 8378
imp 8379 8
all 8380
imp 8381 8
imp 8382 8
imp 8377 8383
imp 8384 8
+ 22 164
s 8386
+ 8387 2
= 8388 1626
imp 8389 8
all 8390
imp 8391 8
= 135 171
imp 8393 8
all 8394
imp 8395 8
imp 8396 398
+ 171 2
= 8398 44
imp 8399 8
all 8400
imp 8401 8
+ 201 22
= 8403 66
= 50 218
imp 8405 8
all 8406
imp 8407 8
imp 8408 258
all 8409
all 8410
* 263 4
s 8412
= 129 8413
imp 8414 8
all 8415
imp 8416 8
* 2 8413
+ 8418 25
= 12 8419
imp 8420 8
all 8421
imp 8422 8
imp 8423 8
imp 8417 8424
imp 8425 8
imp 8426 8
imp 8411 8427
imp 8428 8
imp 8429 8
imp 217 8430
imp 8431 8
imp 8432 8
all 8433
imp 8434 8
imp 8435 8
all 8436
imp 8437 8
imp 8438 484
imp 8439 8
imp 8440 8
imp 442 8441
imp 8442 8
imp 8443 8
imp 8404 8444
imp 8445 8
imp 8446 8
all 8447
imp 8448 8
imp 8449 8
all 8450
imp 8451 8
imp 8452 8
all 8453
imp 8454 8
imp 8455 8
all 8456
imp 8457 8
imp 8402 8458
imp 8459 8
imp 8397 8460
imp 8461 8
imp 7083 3977
all 8463
all 8464
imp 8465 7102
imp 8466 8
imp 8467 8
imp 217 8468
imp 8469 8
imp 8470 8
all 8471
imp 8472 8
imp 8473 8
all 8474
imp 8475 8
imp 8476 4009
imp 8477 8
imp 8478 8
imp 8462 8479
imp 8480 8
imp 8481 8
imp 3961 8482
imp 8483 8
imp 8484 8
imp 3895 8485
imp 8486 8
imp 8487 8
all 8488
imp 8489 8
imp 8490 8
all 8491
imp 8492 8
imp 8493 8
all 8494
imp 8495 8
imp 8496 8
all 8497
imp 8498 8
imp 8499 8
all 8500
imp 8501 8
imp 8392 8502
imp 8392 8
imp 8504 72
imp 8505 8
imp 8503 8506
imp 8507 8
imp 8508 96
imp 8509 8
imp 8510 8
imp 65 8511
imp 8512 8
imp 8513 8
all 8514
imp 8515 8
imp 8516 8
all 8517
imp 8518 8
imp 3876 8519
all 8520
imp 8521 8
imp 8385 8522
imp 8523 8
imp 8524 8
imp 21 8525
imp 8526 8
imp 8527 8
all 8528
imp 8529 8
imp 8530 8
all 8531
imp 8532 8
= 129 3859
imp 8534 8
all 8535
imp 8536 8
+ 3864 25
= 12 8538
imp 8539 8
all 8540
imp 8541 8
imp 8542 8
imp 8537 8543
imp 8544 8
imp 8476 2817
imp 8546 8
imp 8547 8
imp 8462 8548
imp 8549 8
imp 8550 8
imp 3961 8551
imp 8552 8
imp 8553 8
imp 3895 8554
imp 8555 8
imp 8556 8
all 8557
imp 8558 8
imp 8559 8
all 8560
imp 8561 8
imp 8562 8
all 8563
imp 8564 8
imp 8565 8
all 8566
imp 8567 8
imp 8568 8
all 8569
imp 8570 8
imp 8392 8571
imp 8572 8506
imp 8573 8
imp 8574 96
imp 8575 8
imp 8576 8
imp 65 8577
imp 8578 8
imp 8579 8
all 8580
imp 8581 8
imp 8582 8
all 8583
imp 8584 8
imp 3876 8585
all 8586
imp 8587 8
imp 8545 8588
imp 8589 8
imp 8590 8
imp 21 8591
imp 8592 8
imp 8593 8
all 8594
imp 8595 8
imp 8596 8
all 8597
imp 8598 8
imp 8599 738
imp 8533 8600
imp 8373 8601
imp 8363 8602
imp 8320 8603
imp 8251 8604
all 8605
all 8606
all 8607
all 8608
= 1261 1607
imp 8610 8
all 8611
imp 8612 8
= 1266 451
imp 8614 8
all 8615
imp 8616 8
* 134 2310
s 8618
= 50 8619
imp 8620 8
all 8621
imp 8622 8
* 2 8619
+ 8624 12
= 818 8625
imp 8626 8
all 8627
imp 8628 8
imp 8629 8
imp 8623 8630
imp 8631 8
imp 8632 1404
imp 8633 8
imp 8634 8
all 8635
imp 8636 8
imp 8637 8
all 8638
imp 8639 8
imp 8640 96
imp 8641 8
imp 8642 8
imp 65 8643
imp 8644 8
imp 8645 8
all 8646
imp 8647 8
imp 8648 8
all 8649
imp 8650 8
imp 1289 8651
all 8652
imp 8653 8
imp 1285 8654
imp 8655 8
imp 8656 8
imp 21 8657
imp 8658 8
imp 8659 8
all 8660
imp 8661 8
imp 8662 8
all 8663
imp 8664 8
imp 1449 7950
imp 8666 8
imp 8667 8
imp 21 8668
imp 8669 8
imp 8670 8
all 8671
imp 8672 8
imp 8673 8
all 8674
imp 8675 8
imp 8676 1507
imp 8665 8677
imp 8617 8678
all 8679
all 8680
all 8681
* 4 450
s 8683
+ 8684 2
= 8685 244
imp 8686 8
all 8687
imp 8688 8
+ 249 8683
= 25 8690
imp 8691 8
all 8692
imp 8693 8
imp 8694 8
imp 8689 8695
imp 8696 8
imp 238 8697
imp 893 8698
all 8699
all 8700
= 1261 898
imp 8702 8
all 8703
imp 8704 8
+ 903 334
= 12 8706
imp 8707 8
all 8708
imp 8709 8
imp 8710 8
imp 8705 8711
imp 8712 8
imp 8713 8
imp 8701 8714
imp 8715 8
imp 8716 8
imp 217 8717
imp 8718 8
imp 8719 8
all 8720
imp 8721 8
imp 8722 8
all 8723
imp 8724 8
= 44 292
* 532 25
* 8727 22
= 2 8728
imp 8726 8729
imp 8726 8
imp 8731 72
imp 8732 8
imp 8730 8733
imp 8734 8
= 135 4384
imp 8736 8
all 8737
imp 8738 8
+ 4389 44
= 12 8740
imp 8741 8
all 8742
imp 8743 8
imp 8744 8
imp 8739 8745
imp 8746 8
= 1597 202
imp 8748 8
all 8749
imp 8750 8
imp 1758 4501
all 8752
all 8753
imp 8754 1793
imp 8755 8
imp 8756 8
imp 217 8757
imp 8758 8
imp 8759 8
all 8760
imp 8761 8
imp 8762 8
all 8763
imp 8764 8
imp 8765 4533
imp 8766 8
imp 8767 8
imp 1754 8768
imp 8769 8
imp 8770 8
imp 4485 8771
imp 8772 8
imp 8773 8
imp 4420 8774
imp 8775 8
imp 8776 8
all 8777
imp 8778 8
imp 8779 8
all 8780
imp 8781 8
imp 8782 8
all 8783
imp 8784 8
imp 8785 8
all 8786
imp 8787 8
imp 8788 8
all 8789
imp 8790 8
imp 8751 8791
imp 8751 8
imp 8793 72
imp 8794 8
imp 8792 8795
imp 8796 8
imp 8797 96
imp 8798 8
imp 8799 8
imp 65 8800
imp 8801 8
imp 8802 8
all 8803
imp 8804 8
imp 8805 8
all 8806
imp 8807 8
imp 4401 8808
all 8809
imp 8810 8
imp 8747 8811
imp 8812 8
imp 8813 8
imp 21 8814
imp 8815 8
imp 8816 8
all 8817
imp 8818 8
imp 8819 8
all 8820
imp 8821 8
= 129 4384
imp 8823 8
all 8824
imp 8825 8
+ 4389 25
= 12 8827
imp 8828 8
all 8829
imp 8830 8
imp 8831 8
imp 8826 8832
imp 8833 8
imp 8765 3186
imp 8835 8
imp 8836 8
imp 1754 8837
imp 8838 8
imp 8839 8
imp 4485 8840
imp 8841 8
imp 8842 8
imp 4420 8843
imp 8844 8
imp 8845 8
all 8846
imp 8847 8
imp 8848 8
all 8849
imp 8850 8
imp 8851 8
all 8852
imp 8853 8
imp 8854 8
all 8855
imp 8856 8
imp 8857 8
all 8858
imp 8859 8
imp 8751 8860
imp 8861 8795
imp 8862 8
imp 8863 96
imp 8864 8
imp 8865 8
imp 65 8866
imp 8867 8
imp 8868 8
all 8869
imp 8870 8
imp 8871 8
all 8872
imp 8873 8
imp 4401 8874
all 8875
imp 8876 8
imp 8834 8877
imp 8878 8
imp 8879 8
imp 21 8880
imp 8881 8
imp 8882 8
all 8883
imp 8884 8
imp 8885 8
all 8886
imp 8887 8
imp 8888 738
imp 8822 8889
imp 8735 8890
imp 8725 8891
imp 8682 8892
imp 8613 8893
all 8894
all 8895
all 8896
all 8897
all 8898
= 1261 179
imp 8900 8
all 8901
imp 8902 8
= 1266 1626
imp 8904 8
all 8905
imp 8906 8
* 134 818
s 8908
= 50 8909
imp 8910 8
all 8911
imp 8912 8
* 2 8909
+ 8914 12
= 2712 8915
imp 8916 8
all 8917
imp 8918 8
imp 8919 8
imp 8913 8920
imp 8921 8
imp 8922 1404
imp 8923 8
imp 8924 8
all 8925
imp 8926 8
imp 8927 8
all 8928
imp 8929 8
imp 8930 96
imp 8931 8
imp 8932 8
imp 65 8933
imp 8934 8
imp 8935 8
all 8936
imp 8937 8
imp 8938 8
all 8939
imp 8940 8
imp 1289 8941
all 8942
imp 8943 8
imp 1285 8944
imp 8945 8
imp 8946 8
imp 21 8947
imp 8948 8
imp 8949 8
all 8950
imp 8951 8
imp 8952 8
all 8953
imp 8954 8
imp 1449 8292
imp 8956 8
imp 8957 8
imp 21 8958
imp 8959 8
imp 8960 8
all 8961
imp 8962 8
imp 8963 8
all 8964
imp 8965 8
imp 8966 1507
imp 8955 8967
imp 8907 8968
all 8969
all 8970
all 8971
imp 446 1533
all 8973
all 8974
= 1261 453
imp 8976 8
all 8977
imp 8978 8
+ 458 334
= 12 8980
imp 8981 8
all 8982
imp 8983 8
imp 8984 8
imp 8979 8985
imp 8986 8
imp 8987 8
imp 8975 8988
imp 8989 8
imp 8990 8
imp 217 8991
imp 8992 8
imp 8993 8
all 8994
imp 8995 8
imp 8996 8
all 8997
imp 8998 8
= 44 405
* 1607 25
* 9001 22
= 2 9002
imp 9000 9003
imp 9000 8
imp 9005 72
imp 9006 8
imp 9004 9007
imp 9008 8
= 135 4911
imp 9010 8
all 9011
imp 9012 8
+ 4916 44
= 12 9014
imp 9015 8
all 9016
imp 9017 8
imp 9018 8
imp 9013 9019
imp 9020 8
= 1597 792
imp 9022 8
all 9023
imp 9024 8
imp 1804 5060
imp 9026 8
imp 9027 8
imp 1754 9028
imp 9029 8
imp 9030 8
imp 5012 9031
imp 9032 8
imp 9033 8
imp 4947 9034
imp 9035 8
imp 9036 8
all 9037
imp 9038 8
imp 9039 8
all 9040
imp 9041 8
imp 9042 8
all 9043
imp 9044 8
imp 9045 8
all 9046
imp 9047 8
imp 9048 8
all 9049
imp 9050 8
imp 9025 9051
imp 9025 8
imp 9053 72
imp 9054 8
imp 9052 9055
imp 9056 8
imp 9057 96
imp 9058 8
imp 9059 8
imp 65 9060
imp 9061 8
imp 9062 8
all 9063
imp 9064 8
imp 9065 8
all 9066
imp 9067 8
imp 4928 9068
all 9069
imp 9070 8
imp 9021 9071
imp 9072 8
imp 9073 8
imp 21 9074
imp 9075 8
imp 9076 8
all 9077
imp 9078 8
imp 9079 8
all 9080
imp 9081 8
= 129 4911
imp 9083 8
all 9084
imp 9085 8
+ 4916 25
= 12 9087
imp 9088 8
all 9089
imp 9090 8
imp 9091 8
imp 9086 9092
imp 9093 8
imp 1804 4009
imp 9095 8
imp 9096 8
imp 1754 9097
imp 9098 8
imp 9099 8
imp 5012 9100
imp 9101 8
imp 9102 8
imp 4947 9103
imp 9104 8
imp 9105 8
all 9106
imp 9107 8
imp 9108 8
all 9109
imp 9110 8
imp 9111 8
all 9112
imp 9113 8
imp 9114 8
all 9115
imp 9116 8
imp 9117 8
all 9118
imp 9119 8
imp 9025 9120
imp 9121 9055
imp 9122 8
imp 9123 96
imp 9124 8
imp 9125 8
imp 65 9126
imp 9127 8
imp 9128 8
all 9129
imp 9130 8
imp 9131 8
all 9132
imp 9133 8
imp 4928 9134
all 9135
imp 9136 8
imp 9094 9137
imp 9138 8
imp 9139 8
imp 21 9140
imp 9141 8
imp 9142 8
all 9143
imp 9144 8
imp 9145 8
all 9146
imp 9147 8
imp 9148 738
imp 9082 9149
imp 9009 9150
imp 8999 9151
imp 8972 9152
imp 8903 9153
all 9154
all 9155
all 9156
all 9157
all 9158
all 9159
* 134 2712
s 9161
= 50 9162
imp 9163 8
all 9164
imp 9165 8
* 2 9162
+ 9167 12
= 3081 9168
imp 9169 8
all 9170
imp 9171 8
imp 9172 8
imp 9166 9173
imp 9174 8
imp 9175 1404
imp 9176 8
imp 9177 8
all 9178
imp 9179 8
imp 9180 8
all 9181
imp 9182 8
imp 9183 96
imp 9184 8
imp 9185 8
imp 65 9186
imp 9187 8
imp 9188 8
all 9189
imp 9190 8
imp 9191 8
all 9192
imp 9193 8
imp 1289 9194
all 9195
imp 9196 8
imp 1285 9197
imp 9198 8
imp 9199 8
imp 21 9200
imp 9201 8
imp 9202 8
all 9203
imp 9204 8
imp 9205 8
all 9206
imp 9207 8
imp 1449 8654
imp 9209 8
imp 9210 8
imp 21 9211
imp 9212 8
imp 9213 8
all 9214
imp 9215 8
imp 9216 8
all 9217
imp 9218 8
imp 9219 1507
imp 9208 9220
imp 1270 9221
all 9222
all 9223
all 9224
imp 1804 5543
imp 9226 8
imp 9227 8
imp 1754 9228
imp 9229 8
imp 9230 8
imp 1684 9231
imp 9232 8
imp 9233 8
imp 1618 9234
imp 9235 8
imp 9236 8
all 9237
imp 9238 8
imp 9239 8
all 9240
imp 9241 8
imp 9242 8
all 9243
imp 9244 8
imp 9245 8
all 9246
imp 9247 8
imp 9248 8
all 9249
imp 9250 8
imp 1602 9251
imp 9252 1852
imp 9253 8
imp 9254 96
imp 9255 8
imp 9256 8
imp 65 9257
imp 9258 8
imp 9259 8
all 9260
imp 9261 8
imp 9262 8
all 9263
imp 9264 8
imp 1594 9265
all 9266
imp 9267 8
imp 1590 9268
imp 9269 8
imp 9270 8
imp 21 9271
imp 9272 8
imp 9273 8
all 9274
imp 9275 8
imp 9276 8
all 9277
imp 9278 8
imp 1804 4533
imp 9280 8
imp 9281 8
imp 1754 9282
imp 9283 8
imp 9284 8
imp 1684 9285
imp 9286 8
imp 9287 8
imp 1618 9288
imp 9289 8
imp 9290 8
all 9291
imp 9292 8
imp 9293 8
all 9294
imp 9295 8
imp 9296 8
all 9297
imp 9298 8
imp 9299 8
all 9300
imp 9301 8
imp 9302 8
all 9303
imp 9304 8
imp 1602 9305
imp 9306 1852
imp 9307 8
imp 9308 96
imp 9309 8
imp 9310 8
imp 65 9311
imp 9312 8
imp 9313 8
all 9314
imp 9315 8
imp 9316 8
all 9317
imp 9318 8
imp 1594 9319
all 9320
imp 9321 8
imp 1891 9322
imp 9323 8
imp 9324 8
imp 21 9325
imp 9326 8
imp 9327 8
all 9328
imp 9329 8
imp 9330 8
all 9331
imp 9332 8
imp 9333 738
imp 9279 9334
imp 1574 9335
imp 1563 9336
imp 9225 9337
imp 1265 9338
all 9339
all 9340
all 9341
all 9342
all 9343
all 9344
all 9345
* 134 3081
s 9347
= 50 9348
imp 9349 8
all 9350
imp 9351 8
* 2 9348
+ 9353 12
= 3904 9354
imp 9355 8
all 9356
imp 9357 8
imp 9358 8
imp 9352 9359
imp 9360 8
imp 9361 1404
imp 9362 8
imp 9363 8
all 9364
imp 9365 8
imp 9366 8
all 9367
imp 9368 8
imp 9369 96
imp 9370 8
imp 9371 8
imp 65 9372
imp 9373 8
imp 9374 8
all 9375
imp 9376 8
imp 9377 8
all 9378
imp 9379 8
imp 1289 9380
all 9381
imp 9382 8
imp 1285 9383
imp 9384 8
imp 9385 8
imp 21 9386
imp 9387 8
imp 9388 8
all 9389
imp 9390 8
imp 9391 8
all 9392
imp 9393 8
= 2712 1457
imp 9395 8
all 9396
imp 9397 8
imp 9398 8
imp 1455 9399
imp 9400 8
imp 9401 1404
imp 9402 8
imp 9403 8
all 9404
imp 9405 8
imp 9406 8
all 9407
imp 9408 8
imp 9409 96
imp 9410 8
imp 9411 8
imp 65 9412
imp 9413 8
imp 9414 8
all 9415
imp 9416 8
imp 9417 8
all 9418
imp 9419 8
imp 1289 9420
all 9421
imp 9422 8
imp 1449 9423
imp 9424 8
imp 9425 8
imp 21 9426
imp 9427 8
imp 9428 8
all 9429
imp 9430 8
imp 9431 8
all 9432
imp 9433 8
imp 9434 1507
imp 9394 9435
imp 1270 9436
all 9437
all 9438
all 9439
imp 1804 5882
imp 9441 8
imp 9442 8
imp 1754 9443
imp 9444 8
imp 9445 8
imp 1684 9446
imp 9447 8
imp 9448 8
imp 1618 9449
imp 9450 8
imp 9451 8
all 9452
imp 9453 8
imp 9454 8
all 9455
imp 9456 8
imp 9457 8
all 9458
imp 9459 8
imp 9460 8
all 9461
imp 9462 8
imp 9463 8
all 9464
imp 9465 8
imp 1602 9466
imp 9467 1852
imp 9468 8
imp 9469 96
imp 9470 8
imp 9471 8
imp 65 9472
imp 9473 8
imp 9474 8
all 9475
imp 9476 8
imp 9477 8
all 9478
imp 9479 8
imp 1594 9480
all 9481
imp 9482 8
imp 1590 9483
imp 9484 8
imp 9485 8
imp 21 9486
imp 9487 8
imp 9488 8
all 9489
imp 9490 8
imp 9491 8
all 9492
imp 9493 8
= 2712 1899
imp 9495 8
all 9496
imp 9497 8
imp 9498 8
imp 1897 9499
imp 9500 8
imp 9501 581
imp 9502 8
imp 9503 8
imp 1804 9504
imp 9505 8
imp 9506 8
imp 1754 9507
imp 9508 8
imp 9509 8
imp 1684 9510
imp 9511 8
imp 9512 8
imp 1618 9513
imp 9514 8
imp 9515 8
all 9516
imp 9517 8
imp 9518 8
all 9519
imp 9520 8
imp 9521 8
all 9522
imp 9523 8
imp 9524 8
all 9525
imp 9526 8
imp 9527 8
all 9528
imp 9529 8
imp 1602 9530
imp 9531 1852
imp 9532 8
imp 9533 96
imp 9534 8
imp 9535 8
imp 65 9536
imp 9537 8
imp 9538 8
all 9539
imp 9540 8
imp 9541 8
all 9542
imp 9543 8
imp 1594 9544
all 9545
imp 9546 8
imp 1891 9547
imp 9548 8
imp 9549 8
imp 21 9550
imp 9551 8
imp 9552 8
all 9553
imp 9554 8
imp 9555 8
all 9556
imp 9557 8
imp 9558 738
imp 9494 9559
imp 1574 9560
imp 1563 9561
imp 9440 9562
imp 1265 9563
all 9564
all 9565
all 9566
all 9567
all 9568
all 9569
all 9570
all 9571
* 134 3904
s 9573
= 50 9574
imp 9575 8
all 9576
imp 9577 8
* 2 9574
+ 9579 12
= 4428 9580
imp 9581 8
all 9582
imp 9583 8
imp 9584 8
imp 9578 9585
imp 9586 8
imp 9587 1404
imp 9588 8
imp 9589 8
all 9590
imp 9591 8
imp 9592 8
all 9593
imp 9594 8
imp 9595 96
imp 9596 8
imp 9597 8
imp 65 9598
imp 9599 8
imp 9600 8
all 9601
imp 9602 8
imp 9603 8
all 9604
imp 9605 8
imp 1289 9606
all 9607
imp 9608 8
imp 1285 9609
imp 9610 8
imp 9611 8
imp 21 9612
imp 9613 8
imp 9614 8
all 9615
imp 9616 8
imp 9617 8
all 9618
imp 9619 8
imp 9620 1508
imp 1270 9621
all 9622
all 9623
all 9624
imp 1804 6193
imp 9626 8
imp 9627 8
imp 1754 9628
imp 9629 8
imp 9630 8
imp 1684 9631
imp 9632 8
imp 9633 8
imp 1618 9634
imp 9635 8
imp 9636 8
all 9637
imp 9638 8
imp 9639 8
all 9640
imp 9641 8
imp 9642 8
all 9643
imp 9644 8
imp 9645 8
all 9646
imp 9647 8
imp 9648 8
all 9649
imp 9650 8
imp 1602 9651
imp 9652 1852
imp 9653 8
imp 9654 96
imp 9655 8
imp 9656 8
imp 65 9657
imp 9658 8
imp 9659 8
all 9660
imp 9661 8
imp 9662 8
all 9663
imp 9664 8
imp 1594 9665
all 9666
imp 9667 8
imp 1590 9668
imp 9669 8
imp 9670 8
imp 21 9671
imp 9672 8
imp 9673 8
all 9674
imp 9675 8
imp 9676 8
all 9677
imp 9678 8
imp 9679 1964
imp 1574 9680
imp 1563 9681
imp 9625 9682
imp 1265 9683
all 9684
all 9685
all 9686
all 9687
all 9688
all 9689
all 9690
all 9691
all 9692
= 4955 1297
imp 9694 8
all 9695
imp 9696 8
imp 9697 8
imp 1295 9698
imp 9699 8
imp 9700 1404
imp 9701 8
imp 9702 8
all 9703
imp 9704 8
imp 9705 8
all 9706
imp 9707 8
imp 9708 96
imp 9709 8
imp 9710 8
imp 65 9711
imp 9712 8
imp 9713 8
all 9714
imp 9715 8
imp 9716 8
all 9717
imp 9718 8
imp 1289 9719
all 9720
imp 9721 8
imp 1285 9722
imp 9723 8
imp 9724 8
imp 21 9725
imp 9726 8
imp 9727 8
all 9728
imp 9729 8
imp 9730 8
all 9731
imp 9732 8
imp 9733 1508
imp 1270 9734
all 9735
all 9736
all 9737
= 4955 1812
imp 9739 8
all 9740
imp 9741 8
imp 9742 8
imp 1810 9743
imp 9744 8
imp 9745 581
imp 9746 8
imp 9747 8
imp 1804 9748
imp 9749 8
imp 9750 8
imp 1754 9751
imp 9752 8
imp 9753 8
imp 1684 9754
imp 9755 8
imp 9756 8
imp 1618 9757
imp 9758 8
imp 9759 8
all 9760
imp 9761 8
imp 9762 8
all 9763
imp 9764 8
imp 9765 8
all 9766
imp 9767 8
imp 9768 8
all 9769
imp 9770 8
imp 9771 8
all 9772
imp 9773 8
imp 1602 9774
imp 9775 1852
imp 9776 8
imp 9777 96
imp 9778 8
imp 9779 8
imp 65 9780
imp 9781 8
imp 9782 8
all 9783
imp 9784 8
imp 9785 8
all 9786
imp 9787 8
imp 1594 9788
all 9789
imp 9790 8
imp 1590 9791
imp 9792 8
imp 9793 8
imp 21 9794
imp 9795 8
imp 9796 8
all 9797
imp 9798 8
imp 9799 8
all 9800
imp 9801 8
imp 9802 1964
imp 1574 9803
imp 1563 9804
imp 9738 9805
imp 1265 9806
all 9807
all 9808
all 9809
all 9810
all 9811
all 9812
all 9813
all 9814
all 9815
all 9816
mp 1981 2155 2155
spec 1980 164 9818
spec 9817 408 9819
spec 9693 154 9820
spec 9572 136 9821
spec 9346 1209 9822
spec 9160 160 9823
spec 8899 22 9824
spec 8609 66 9825
spec 8246 68 9826
spec 7904 12 9827
spec 7565 4 9828
spec 7288 2 9829
mp 3415 9830 2155
mp 6882 9831 2155
mp 6771 9832 2155
mp 3681 9833 2155
mp 3605 9834 2155
mp 3671 9835 2155
intro 9836
intro 9837
intro 9838
intro 9839
gen 9840
gen 9841
gen 9842
gen 9843
mp 3689 6721 9844
spec 3411 12 9845
spec 3014 4 9846
spec 2652 2 9847
mp 2608 9848 2155
mp 2499 9849 2155
mp 2097 9850 2155
subst 2164 737 2162 2250 9851
mp 2163 2155 9852
intro 9853
gen 9854
mp 2099 2159 9855
intro 9856
dne 9857
intro 9858
intro 9859
intro 9860
intro 9861
gen 9862
gen 9863
gen 9864
gen 9865
gen 9866
gen 9867
gen 9868
gen 9869
gen 9870
gen 9871
intro 9872
intro 9873
intro 9874
intro 9875
intro 9876
intro 2155
mp 2041 9877 9878
intro 9879
mp 1982 9880 9878
intro 9881
mp 1260 9882 9878
intro 9883
mp 128 9884 9878"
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
