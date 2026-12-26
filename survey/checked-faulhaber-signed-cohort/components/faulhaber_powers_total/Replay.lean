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
s 1
+ 66 2
= 67 6
imp 68 8
all 69
imp 70 8
+ 13 1
= 12 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 71 77
imp 78 8
v n12
= 50 80
imp 81 8
all 82
imp 83 8
* 49 22
s 85
= 43 86
imp 87 8
all 88
imp 89 8
* 2 86
+ 91 4
= 25 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 90 97
imp 98 8
v n7
* 4 100
s 101
+ 102 2
s 49
* 104 22
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 101
= 25 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 99 119
imp 84 120
all 121
all 122
v n10
s 124
* 125 4
s 126
= 24 127
imp 128 8
all 129
imp 130 8
* 2 127
+ 132 22
= 12 133
imp 134 8
all 135
imp 136 8
imp 137 8
imp 131 138
imp 139 8
imp 140 8
imp 123 141
imp 142 8
imp 143 8
imp 79 144
imp 145 8
imp 146 8
all 147
imp 148 8
imp 149 8
all 150
imp 151 8
+ 12 4
s 153
+ 154 2
s 23
* 156 25
s 157
= 155 158
imp 159 8
all 160
imp 161 8
* 2 158
+ 163 153
= 44 164
imp 165 8
all 166
imp 167 8
imp 168 8
imp 162 169
imp 170 8
imp 171 8
imp 152 172
imp 173 8
imp 174 8
imp 65 175
imp 176 8
imp 177 8
all 178
imp 179 8
imp 180 8
all 181
imp 182 8
imp 48 183
all 184
imp 185 8
imp 41 186
imp 187 8
imp 188 8
imp 21 189
imp 190 8
imp 191 8
all 192
imp 193 8
imp 194 8
all 195
imp 196 8
imp 197 8
all 198
imp 199 8
all 200
all 201"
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
s 51
+ 258 1
= 259 223
imp 260 89
all 261
imp 262 89
+ 228 51
= 17 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
v n10
= 169 272
imp 273 89
all 274
imp 275 89
* 168 112
s 277
= 7 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 5
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
v n7
* 5 292
s 293
+ 294 1
s 168
* 296 112
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 293
= 127 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 291 311
imp 276 312
all 313
all 314
+ 241 1
v n8
s 317
* 318 5
s 319
= 316 320
imp 321 89
all 322
imp 323 89
* 1 320
+ 325 112
= 17 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 324 331
imp 332 89
imp 333 89
imp 315 334
imp 335 89
imp 336 89
imp 271 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
s 18
+ 346 1
s 241
* 348 127
s 349
= 347 350
imp 351 89
all 352
imp 353 89
* 1 350
+ 355 18
= 248 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
imp 363 89
imp 345 364
imp 365 89
imp 366 89
imp 257 367
imp 368 89
imp 369 89
all 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 240 375
all 376
imp 377 89
imp 236 378
imp 379 89
imp 380 89
imp 236 381
imp 382 89
imp 383 89
all 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
= 169 0
imp 391 89
all 392
imp 393 89
* 5 248
s 395
+ 396 1
= 397 298
imp 398 89
all 399
imp 400 89
+ 303 395
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 401 407
imp 408 89
imp 291 409
imp 394 410
all 411
all 412
imp 271 89
imp 413 414
imp 415 89
imp 416 89
imp 271 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
all 425
= 216 17
imp 427 89
all 428
imp 429 89
= 216 5
imp 431 89
all 432
imp 433 89
= 216 69
imp 435 89
all 436
imp 437 89
imp 434 438
imp 430 439
all 440
all 441
* 112 1
= 443 17
imp 444 89
all 445
imp 446 89
= 443 69
imp 448 89
all 449
imp 450 89
imp 447 451
all 452
all 453
all 454
imp 173 108
all 456
all 457
= 25 69
imp 459 89
all 460
imp 461 89
imp 434 462
all 463
all 464
= 8 112
imp 466 89
all 467
imp 468 89
= 59 17
imp 470 89
all 471
imp 472 89
imp 469 473
imp 434 474
all 475
imp 121 89
imp 476 477
imp 478 89
imp 479 89
imp 434 480
imp 481 89
imp 482 89
all 483
imp 484 89
all 485
all 486
= 7 241
imp 488 89
all 489
imp 490 89
* 241 1
+ 492 5
= 493 17
imp 494 89
all 495
imp 496 89
imp 497 89
imp 491 498
imp 499 89
imp 500 89
all 501
imp 502 89
all 503
all 504
* 278 1
+ 506 5
= 507 127
imp 508 89
all 509
imp 510 89
imp 511 89
imp 282 512
imp 513 89
imp 514 291
all 515
all 516
all 517
all 518
imp 291 89
all 520
imp 521 89
all 522
all 523
all 524
imp 434 197
all 526
* 5 5
* 5 528
s 529
= 58 530
imp 531 89
all 532
imp 533 89
imp 434 534
all 535
* 112 17
* 537 59
* 148 70
= 538 539
all 540
all 541
all 542
all 543
= 216 127
imp 545 89
all 546
imp 547 89
= 8 127
imp 549 89
all 550
imp 551 89
= 59 248
imp 553 89
all 554
imp 555 89
imp 552 556
imp 434 557
all 558
= 25 112
imp 560 89
all 561
imp 562 89
= 7 17
imp 564 89
all 565
imp 566 89
* 168 248
s 568
* 569 5
* 241 248
s 571
* 572 1
s 573
= 570 574
imp 575 89
all 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 567 581
imp 563 582
imp 559 583
imp 548 584
all 585
all 586
all 587
all 588
s 70
* 5 590
+ 591 1
* 17 592
s 593
s 69
* 595 590
= 594 596
all 597
all 598
all 599
= 59 112
imp 601 89
all 602
imp 603 89
imp 204 604
imp 434 605
all 606
= 7 112
imp 608 89
all 609
imp 610 89
* 6 127
s 612
* 613 1
* 243 17
s 615
= 614 616
imp 617 89
all 618
imp 619 89
imp 611 620
all 621
imp 622 89
all 623
imp 624 89
imp 607 625
imp 430 626
all 627
all 628
s 492
+ 537 5
* 630 631
+ 17 632
* 1 631
+ 634 17
* 635 241
+ 636 5
= 633 637
all 638
all 639
all 640
all 641
* 243 1
= 643 5
imp 644 89
all 645
imp 646 89
+ 248 5
= 648 250
imp 649 89
all 650
imp 651 89
imp 652 89
imp 247 653
imp 654 89
imp 647 655
imp 257 656
all 657
all 658
all 659
all 660
all 661
= 216 112
imp 663 89
all 664
imp 665 89
= 59 127
imp 667 89
all 668
imp 669 89
imp 469 670
imp 434 671
all 672
= 5 250
imp 674 89
all 675
imp 676 89
imp 677 89
imp 247 678
imp 679 89
= 169 248
imp 681 89
all 682
imp 683 89
v n6
* 168 685
s 686
= 7 687
imp 688 89
all 689
imp 690 89
* 1 687
+ 692 5
= 292 693
imp 694 89
all 695
imp 696 89
imp 697 89
imp 691 698
imp 699 89
= 112 693
imp 701 89
all 702
imp 703 89
imp 704 89
imp 691 705
imp 706 89
imp 700 707
imp 684 708
all 709
all 710
imp 711 89
imp 680 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 469 717
imp 673 718
imp 666 719
all 720
all 721
all 722
all 723
imp 291 552
all 725
all 726
all 727
all 728
imp 200 567
all 730
all 731
s 127
+ 733 1
s 248
= 734 735
imp 736 89
all 737
imp 738 89
* 733 5
+ 740 112
= 741 248
* 733 1
+ 743 17
= 744 248
imp 745 204
imp 742 746
imp 739 747
all 748
all 749
all 750
all 751
all 752
all 753
= 169 241
imp 755 89
all 756
imp 757 89
+ 492 17
= 759 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 758 764
imp 765 89
= 493 127
imp 767 89
all 768
imp 769 89
imp 770 89
imp 491 771
imp 772 89
imp 773 104
imp 766 774
all 775
all 776
all 777
all 778
imp 291 514
all 780
all 781
all 782
all 783
= 7 243
imp 785 89
all 786
imp 787 89
+ 249 5
= 248 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 788 794
imp 795 89
imp 796 104
imp 257 797
all 798
all 799
all 800
all 801
all 802
= 128 5
imp 804 89
all 805
imp 806 89
* 168 127
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 112 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
imp 700 822
imp 684 823
all 824
all 825
imp 826 89
all 827
imp 828 89
imp 807 829
imp 476 830
imp 434 831
all 832
all 833
all 834
all 835
s 740
= 316 837
imp 838 89
all 839
imp 840 89
* 1 837
+ 842 112
= 17 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 841 848
imp 849 89
= 169 685
imp 851 89
all 852
imp 853 89
* 168 292
s 855
= 7 856
imp 857 89
all 858
imp 859 89
* 1 856
+ 861 5
= 317 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 860 867
imp 868 89
imp 869 291
imp 854 870
all 871
all 872
imp 873 89
imp 850 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
all 882
all 883
all 884
all 885
* 168 317
s 887
= 7 888
imp 889 89
all 890
imp 891 89
v n9
* 1 888
+ 894 5
= 893 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 892 900
imp 901 89
imp 902 700
imp 684 903
all 904
all 905
= 169 112
imp 907 89
all 908
imp 909 89
= 248 815
imp 911 89
all 912
imp 913 89
imp 914 89
imp 813 915
imp 916 89
imp 917 700
imp 910 918
imp 906 919
all 920
all 921
all 922
all 923
all 924
all 925
all 926
imp 854 312
all 928
all 929
imp 850 89
imp 930 931
imp 932 89
imp 933 89
imp 271 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
s 685
= 169 943
imp 944 89
all 945
imp 946 89
imp 947 312
all 948
all 949
* 112 248
s 951
+ 952 1
s 733
* 954 5
s 955
= 953 956
imp 957 89
all 958
imp 959 89
* 1 956
+ 961 951
= 17 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 960 967
imp 968 89
imp 969 89
imp 950 970
imp 971 89
imp 972 89
imp 271 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 942 981
all 982
all 983
all 984
imp 942 89
all 986
imp 987 89
all 988
all 989
* 735 5
s 991
= 734 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 127
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 996 1003
imp 1004 89
= 7 685
imp 1006 89
all 1007
imp 1008 89
v n13
= 169 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 312
all 1015
all 1016
v n11
s 1018
* 1019 5
s 1020
= 316 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 112
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
imp 1034 89
imp 1017 1035
imp 1036 89
imp 1037 89
imp 271 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 364
imp 1047 89
imp 1048 89
imp 257 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1009 1057
all 1058
imp 1059 89
imp 1005 1060
imp 1061 89
imp 1062 89
imp 236 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
= 169 317
imp 1072 89
all 1073
imp 1074 89
imp 1075 312
all 1076
all 1077
* 943 5
s 1079
= 316 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 112
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
imp 1093 89
imp 1078 1094
imp 1095 89
imp 1096 89
imp 271 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
+ 127 112
s 1106
+ 1107 1
s 735
* 1109 5
s 1110
= 1108 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 1106
= 17 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
= 7 943
imp 1125 89
all 1126
imp 1127 89
imp 1128 1057
all 1129
imp 1130 89
imp 1124 1131
imp 1132 89
imp 1133 89
imp 236 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1105 1142
imp 1071 1143
all 1144
all 1145
all 1146
all 1147
= 7 248
imp 1149 89
all 1150
imp 1151 89
v n12
= 169 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 312
all 1158
all 1159
s 272
* 1161 5
s 1162
= 316 1163
imp 1164 89
all 1165
imp 1166 89
* 1 1163
+ 1168 112
= 17 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1167 1174
imp 1175 89
imp 1176 89
imp 1160 1177
imp 1178 89
imp 1179 89
imp 271 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 364
imp 1189 89
imp 1190 89
imp 257 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1152 1199
all 1200
imp 1201 89
imp 850 1202
imp 1203 89
imp 1204 89
imp 236 1205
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
= 316 956
imp 1217 89
all 1218
imp 1219 89
+ 961 112
= 17 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1220 1226
imp 1227 89
= 7 735
imp 1229 89
all 1230
imp 1231 89
imp 1232 1199
all 1233
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 236 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1216 1249
all 1250
= 316 223
imp 1252 89
all 1253
imp 1254 89
+ 228 112
= 17 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
= 169 1018
imp 1264 89
all 1265
imp 1266 89
imp 1267 312
all 1268
all 1269
s 893
* 1271 5
s 1272
= 316 1273
imp 1274 89
all 1275
imp 1276 89
* 1 1273
+ 1278 112
= 17 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 1277 1284
imp 1285 89
imp 1286 89
imp 1270 1287
imp 1288 89
imp 1289 89
imp 271 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 364
imp 1299 89
imp 1300 89
imp 257 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 240 1309
all 1310
imp 1311 89
imp 1263 1312
imp 1313 89
imp 1314 89
imp 236 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
ind 1216
hyp
spec 1324 0 1328
spec 389 1 1328
mp 389 1329 1330
intro 1331
mp 1326 1327 1332
= 316 1111
imp 1334 89
all 1335
imp 1336 89
+ 1116 112
= 17 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 1345 1131
imp 1346 89
imp 1347 89
imp 236 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1105 89
all 1360
* 5 317
s 1362
+ 1363 1
= 1364 298
imp 1365 89
all 1366
imp 1367 89
+ 303 1362
= 127 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
imp 291 1376
imp 854 1377
all 1378
all 1379
imp 1380 931
imp 1381 89
imp 1382 89
imp 271 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
spec 989 5 1328
spec 1394 17 1395
= 169 893
imp 1397 89
all 1398
imp 1399 89
imp 1400 1377
all 1401
all 1402
s 292
* 1404 5
s 1405
= 316 1406
imp 1407 89
all 1408
imp 1409 89
* 1 1406
+ 1411 112
= 17 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1410 1417
imp 1418 89
imp 1419 89
imp 1403 1420
imp 1421 89
imp 1422 89
imp 271 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
spec 1432 1 1328
mp 1105 1435 1328
intro 1436
mp 1434 1328 1437
intro 1438
gen 1439
mp 1361 1396 1440
intro 1441
dne 1442
s 943
* 1444 5
s 1445
= 316 1446
imp 1447 89
all 1448
imp 1449 89
* 1 1446
+ 1451 112
= 17 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
= 7 1404
imp 1460 89
all 1461
imp 1462 89
v n14
= 169 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 312
all 1469
all 1470
s 1153
* 1472 5
s 1473
= 316 1474
imp 1475 89
all 1476
imp 1477 89
* 1 1474
+ 1479 112
= 17 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1478 1485
imp 1486 89
imp 1487 89
imp 1471 1488
imp 1489 89
imp 1490 89
imp 271 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 364
imp 1500 89
imp 1501 89
imp 257 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1463 1510
all 1511
imp 1512 89
imp 1459 1513
imp 1514 89
imp 1515 89
imp 236 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
spec 1525 8 1328
+ 735 1
= 1529 1080
imp 1530 89
all 1531
imp 1532 89
+ 1085 248
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
= 7 292
imp 1542 89
all 1543
imp 1544 89
imp 1545 1510
all 1546
imp 1547 89
imp 1541 1548
imp 1549 89
imp 1550 89
imp 236 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
+ 248 112
s 1560
+ 1561 1
= 1562 1446
imp 1563 89
all 1564
imp 1565 89
+ 1451 1560
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
imp 1574 1513
imp 1575 89
imp 1576 89
imp 236 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1431 1585
imp 1559 1586
= 734 1406
imp 1588 89
all 1589
imp 1590 89
+ 1411 127
= 17 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1591 1597
imp 1598 89
= 7 317
imp 1600 89
all 1601
imp 1602 89
v n15
= 169 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 312
all 1609
all 1610
s 1010
* 1612 5
s 1613
= 316 1614
imp 1615 89
all 1616
imp 1617 89
* 1 1614
+ 1619 112
= 17 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1618 1625
imp 1626 89
imp 1627 89
imp 1611 1628
imp 1629 89
imp 1630 89
imp 271 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 364
imp 1640 89
imp 1641 89
imp 257 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1603 1650
all 1651
imp 1652 89
imp 1599 1653
imp 1654 89
imp 1655 89
imp 236 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
* 5 893
s 1665
+ 1666 1
= 1667 298
imp 1668 89
all 1669
imp 1670 89
+ 303 1665
= 127 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
imp 291 1679
imp 276 1680
all 1681
all 1682
imp 1683 334
imp 1684 89
imp 1685 89
imp 271 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
s 1404
* 1695 5
s 1696
= 1108 1697
imp 1698 89
all 1699
imp 1700 89
* 1 1697
+ 1702 1106
= 17 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1701 1708
imp 1709 89
= 7 318
imp 1711 89
all 1712
imp 1713 89
imp 1714 1650
all 1715
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 236 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1694 1728
imp 1664 1729
all 1730
v n16
= 169 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 312
all 1737
all 1738
s 1464
* 1740 5
s 1741
= 316 1742
imp 1743 89
all 1744
imp 1745 89
* 1 1742
+ 1747 112
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
imp 1755 89
imp 1739 1756
imp 1757 89
imp 1758 89
imp 271 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 364
imp 1768 89
imp 1769 89
imp 257 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1009 1778
all 1779
imp 1780 89
imp 1005 1781
imp 1782 89
imp 1783 89
imp 236 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1128 1778
all 1793
imp 1794 89
imp 1124 1795
imp 1796 89
imp 1797 89
imp 236 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1298 1806
imp 1792 1807
all 1808
all 1809
spec 1147 112 1328
spec 1810 17 1811
spec 1731 5 1812
spec 1587 1 1813
mp 1071 1814 1328
mp 1105 1815 1328
mp 1142 1528 1816
intro 1817
mp 1527 1328 1818
intro 1819
gen 1820
mp 1361 1443 1821
intro 1822
dne 1823
mp 1359 1328 1824
intro 1825
gen 1826
mp 1215 1328 1827
intro 1828
dne 1829
intro 1830
gen 1831
mp 1251 1333 1832
gen 1833
intro 1834
+ 248 127
s 1836
+ 1837 1
= 1838 1446
imp 1839 89
all 1840
imp 1841 89
+ 1451 1836
= 17 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1842 1848
imp 1849 89
imp 1850 1513
imp 1851 89
imp 1852 89
imp 236 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
+ 685 248
s 1862
+ 1863 1
= 1864 1697
imp 1865 89
all 1866
imp 1867 89
+ 1702 1862
= 17 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
imp 1876 1717
imp 1877 89
imp 1878 89
imp 236 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
= 169 1271
imp 1888 89
all 1889
imp 1890 89
= 7 569
imp 1892 89
all 1893
imp 1894 89
* 1 569
+ 1896 5
= 685 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1895 1902
imp 1903 89
imp 1904 291
imp 1891 1905
all 1906
all 1907
imp 1908 89
imp 1876 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
s 318
* 1917 5
s 1918
= 316 1919
imp 1920 89
all 1921
imp 1922 89
* 1 1919
+ 1924 112
= 17 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1923 1930
imp 1931 89
= 169 1161
imp 1933 89
all 1934
imp 1935 89
imp 700 291
imp 1936 1937
all 1938
all 1939
imp 1940 89
imp 1932 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
+ 112 17
= 893 862
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 860 1955
imp 1956 89
imp 1957 291
imp 854 1958
all 1959
all 1960
imp 1961 89
imp 850 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
all 1970
all 1971
spec 885 5 1328
spec 1972 1 1973
spec 883 733 1974
spec 1949 1950 1975
+ 292 685
s 1977
+ 1978 1
= 1979 1919
imp 1980 89
all 1981
imp 1982 89
+ 1924 1977
= 17 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1983 1989
imp 1990 89
= 7 1271
imp 1992 89
all 1993
imp 1994 89
imp 1995 1778
all 1996
imp 1997 89
imp 1991 1998
imp 1999 89
imp 2000 89
imp 236 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
+ 317 292
s 2010
+ 2011 1
s 1271
* 2013 5
s 2014
= 2012 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 2010
= 17 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
= 7 1161
imp 2029 89
all 2030
imp 2031 89
v n17
= 169 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 312
all 2038
all 2039
s 1604
* 2041 5
s 2042
= 316 2043
imp 2044 89
all 2045
imp 2046 89
* 1 2043
+ 2048 112
= 17 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2047 2054
imp 2055 89
imp 2056 89
imp 2040 2057
imp 2058 89
imp 2059 89
imp 271 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 364
imp 2069 89
imp 2070 89
imp 257 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2032 2079
all 2080
imp 2081 89
imp 2028 2082
imp 2083 89
imp 2084 89
imp 236 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
= 112 229
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 227 2098
imp 2099 89
= 112 1984
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 1983 2105
imp 2106 89
= 685 250
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 247 2112
imp 2113 89
= 685 356
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 354 2119
imp 2120 89
imp 2121 89
imp 1767 2122
imp 2123 89
imp 2124 89
imp 2114 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 1995 2133
all 2134
imp 2135 89
imp 2107 2136
imp 2137 89
imp 2138 89
imp 2100 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
spec 2091 5 1328
spec 2142 1 1328
* 51 112
s 2147
= 216 2148
imp 2149 89
all 2150
imp 2151 89
* 1 2148
+ 2153 0
= 127 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2152 2159
imp 2160 89
= 216 1404
imp 2162 89
all 2163
imp 2164 89
= 216 318
imp 2166 89
all 2167
imp 2168 89
* 51 127
s 2170
= 7 2171
imp 2172 89
all 2173
imp 2174 89
* 1 2171
+ 2176 5
= 248 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
* 51 17
s 2185
= 7 2186
imp 2187 89
all 2188
imp 2189 89
* 1 2186
+ 2191 5
= 112 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2190 2197
imp 2198 89
imp 2184 2199
imp 2169 2200
spec 1907 0 1328
spec 2201 0 2202
spec 220 685 1328
mp 2165 2203 2204
mp 2161 2205 1328
mp 236 1328 2206
mp 1876 1328 1328
= 1 292
imp 2209 89
* 241 685
s 2211
= 169 2212
imp 2213 89
all 2214
imp 2215 89
* 1 2212
+ 2217 17
= 292 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2216 2223
imp 2224 89
* 348 685
s 2226
= 347 2227
imp 2228 89
all 2229
imp 2230 89
* 1 2227
+ 2232 18
= 292 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2231 2238
imp 2239 89
imp 2240 89
imp 1639 2241
imp 2242 89
imp 2243 89
imp 2225 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
= 7 893
imp 2252 89
all 2253
imp 2254 89
* 241 292
s 2256
= 169 2257
imp 2258 89
all 2259
imp 2260 89
* 1 2257
+ 2262 17
= 317 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2261 2268
imp 2269 89
* 348 292
s 2271
= 347 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 18
= 317 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
imp 2285 89
imp 1767 2286
imp 2287 89
imp 2288 89
imp 2270 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2255 2297
spec 2298 1 1328
mp 1603 2299 1328
* 733 248
s 2301
= 169 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 17
= 685 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
imp 1736 1377
all 2316
all 2317
imp 2318 1756
imp 2319 89
imp 2320 89
imp 271 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
* 954 248
s 2330
= 347 2331
imp 2332 89
all 2333
imp 2334 89
* 1 2331
+ 2336 18
= 685 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2335 2342
imp 2343 89
imp 2344 89
imp 2329 2345
imp 2346 89
imp 2347 89
imp 2315 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
* 735 685
s 2357
= 169 2358
imp 2359 89
all 2360
imp 2361 89
* 1 2358
+ 2363 17
= 292 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
imp 2037 1680
all 2372
all 2373
imp 2374 2057
imp 2375 89
imp 2376 89
imp 271 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
* 1109 685
s 2386
= 347 2387
imp 2388 89
all 2389
imp 2390 89
* 1 2387
+ 2392 18
= 292 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2391 2398
imp 2399 89
imp 2400 89
imp 2385 2401
imp 2402 89
imp 2403 89
imp 2371 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
= 316 2302
imp 2413 89
all 2414
imp 2415 89
+ 2307 112
= 685 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2416 2422
imp 2423 89
s 135
+ 2425 1
= 2426 2331
imp 2427 89
all 2428
imp 2429 89
+ 2336 135
= 685 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 2438 89
imp 2329 2439
imp 2440 89
imp 2441 89
imp 2424 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
spec 2410 5 1328
spec 2445 1 1328
= 316 1161
imp 2450 89
all 2451
imp 2452 89
= 734 1019
imp 2454 89
all 2455
imp 2456 89
* 733 292
s 2458
= 7 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 5
= 317 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
= 7 2302
imp 2473 89
all 2474
imp 2475 89
+ 2307 5
= 685 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 2472 2484
imp 2457 2485
= 169 1472
imp 2487 89
all 2488
imp 2489 89
imp 2490 903
all 2491
spec 2492 17 1328
spec 2486 5 2493
mp 2453 2494 1328
mp 2225 2495 1328
mp 257 1328 2496
mp 1639 1328 1328
+ 348 1
= 2499 1161
imp 2500 89
all 2501
imp 2502 89
+ 954 1
= 2504 1019
imp 2505 89
all 2506
imp 2507 89
* 954 292
s 2509
= 7 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 5
= 317 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
= 7 2331
imp 2524 89
all 2525
imp 2526 89
+ 2336 5
= 685 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 2523 2535
imp 2508 2536
spec 2492 168 1328
spec 2537 8 2538
= 316 272
imp 2540 89
all 2541
imp 2542 89
= 734 5
imp 2544 89
all 2545
imp 2546 89
= 2504 6
imp 2548 89
all 2549
imp 2550 89
imp 2547 2551
spec 175 168 1328
spec 2552 893 2553
mp 2543 2554 1328
mp 2503 2539 2555
mp 2240 2556 1328
mp 363 2498 2557
intro 2558
mp 1641 2497 2559
intro 2560
mp 1644 2449 2561
intro 2562
mp 2447 2448 2563
intro 2564
intro 2565
mp 2240 1328 1328
intro 2567
intro 2568
mp 2242 1328 2569
intro 2570
dne 2571
mp 2240 2566 2572
intro 2573
intro 2498
intro 2575
mp 2242 1328 2576
intro 2577
dne 2578
mp 1639 2574 2579
intro 2580
mp 2243 1328 1328
intro 2582
intro 2583
mp 2245 1328 2584
intro 2585
dne 2586
mp 2243 2581 2587
intro 2588
mp 2225 1328 1328
intro 2590
intro 2591
mp 2245 1328 2592
intro 2593
dne 2594
mp 2225 2589 2595
intro 2596
mp 2246 2597 1328
mp 2412 1328 2598
intro 2599
gen 2600
mp 2248 1328 2601
intro 2602
dne 2603
mp 2356 1328 2604
intro 2605
gen 2606
mp 2251 2300 2607
intro 2608
dne 2609
intro 2610
= 8 317
imp 2612 89
all 2613
imp 2614 89
spec 210 1 1328
spec 209 292 2616
spec 457 1 1328
spec 456 292 2618
mp 1714 2619 1328
mp 2615 2617 2620
mp 2210 2621 1328
mp 1603 2611 2622
mp 1650 1328 2623
intro 2624
= 169 572
imp 2626 89
all 2627
imp 2628 89
* 1 572
+ 2630 17
= 685 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2629 2636
imp 2637 89
* 348 248
s 2639
= 347 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 18
= 685 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
imp 2653 89
imp 1767 2654
imp 2655 89
imp 2656 89
imp 2638 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
= 1 5
refl 1
law 2667
subst 2666 1 292 1328 2668
+ 318 1
* 1271 112
s 2671
= 2670 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 317
= 127 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
* 5 1010
s 2686
+ 2687 1
= 2688 298
imp 2689 89
all 2690
imp 2691 89
+ 303 2686
= 127 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2692 2698
imp 2699 89
imp 291 2700
imp 1468 2701
all 2702
all 2703
imp 2704 1488
imp 2705 89
imp 2706 89
imp 271 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
+ 317 5
s 2716
+ 2717 1
* 2013 112
s 2719
= 2718 2720
imp 2721 89
all 2722
imp 2723 89
* 1 2720
+ 2725 2716
= 127 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2724 2731
imp 2732 89
imp 2733 89
imp 2715 2734
imp 2735 89
imp 2736 89
imp 2685 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
* 1161 127
s 2743
= 169 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 17
= 248 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
* 5 1464
s 2758
+ 2759 1
= 2760 298
imp 2761 89
all 2762
imp 2763 89
+ 303 2758
= 127 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2771 89
imp 291 2772
imp 1608 2773
all 2774
all 2775
imp 2776 1628
imp 2777 89
imp 2778 89
imp 271 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
s 1161
* 2788 127
s 2789
= 347 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 18
= 248 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
imp 2803 89
imp 2787 2804
imp 2805 89
imp 2806 89
imp 2757 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
spec 2813 685 1328
+ 1404 1
* 318 17
s 2816
= 2815 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 292
= 112 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
* 5 1153
s 2831
+ 2832 1
= 2833 298
imp 2834 89
all 2835
imp 2836 89
+ 303 2831
= 127 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 291 2845
imp 1014 2846
all 2847
all 2848
= 2670 1021
imp 2850 89
all 2851
imp 2852 89
+ 1026 317
= 17 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2853 2859
imp 2860 89
imp 2861 89
imp 2849 2862
imp 2863 89
imp 2864 89
imp 271 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
* 1917 17
s 2874
= 1979 2875
imp 2876 89
all 2877
imp 2878 89
* 1 2875
+ 2880 1977
= 112 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2879 2886
imp 2887 89
imp 2888 89
imp 2873 2889
imp 2890 89
imp 2891 89
imp 2830 2892
imp 2893 89
spec 2740 248 1328
* 318 127
s 2896
= 2815 2897
imp 2898 89
all 2899
imp 2900 89
* 1 2897
+ 2902 292
= 248 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2901 2908
imp 2909 89
= 2670 318
imp 2911 89
all 2912
imp 2913 89
+ 1271 1
= 2915 1271
imp 2916 89
all 2917
imp 2918 89
* 1271 248
s 2920
= 7 2921
imp 2922 89
all 2923
imp 2924 89
* 1 2921
+ 2926 5
= 685 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2925 2932
imp 2933 89
= 7 2672
imp 2935 89
all 2936
imp 2937 89
+ 2677 5
= 127 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2938 2944
imp 2945 89
imp 2934 2946
imp 2919 2947
imp 700 917
imp 1936 2949
all 2950
spec 2951 292 1328
spec 2948 685 2952
spec 92 1404 1328
mp 2914 2953 2954
mp 2910 2955 1328
mp 2830 1328 2956
mp 2873 1328 1328
mp 2888 2958 1328
intro 2959
mp 2891 2957 2960
intro 2961
mp 2894 2895 2962
intro 2963
mp 2742 2814 2964
intro 2965
subst 2665 292 1 2669 2966
mp 1650 1328 2967
intro 2968
mp 2210 2625 2969
intro 2970
dne 2971
intro 2972
gen 2973
mp 1716 2208 2974
intro 2975
mp 1878 2207 2976
intro 2977
mp 1881 2146 2978
intro 2979
mp 2144 2145 2980
intro 2981
intro 2982
mp 1908 1328 1328
intro 2984
intro 2985
mp 1910 1328 2986
intro 2987
dne 2988
mp 1908 2983 2989
intro 2990
intro 2208
intro 2992
mp 1910 1328 2993
intro 2994
dne 2995
mp 1876 2991 2996
intro 2997
mp 1911 2998 1328
mp 2093 1328 2999
intro 3000
gen 3001
mp 1913 1328 3002
intro 3003
dne 3004
mp 2009 1328 3005
intro 3006
gen 3007
mp 1916 1976 3008
intro 3009
dne 3010
intro 3011
mp 1059 1328 1328
intro 3013
intro 3014
mp 1061 1328 3015
intro 3016
dne 3017
mp 1059 3012 3018
intro 3019
mp 1005 1328 1328
intro 3021
intro 3022
mp 1061 1328 3023
intro 3024
dne 3025
mp 1005 3020 3026
intro 3027
mp 1062 1328 1328
intro 3029
intro 3030
mp 1064 1328 3031
intro 3032
dne 3033
mp 1062 3028 3034
intro 3035
mp 236 1328 1328
intro 3037
intro 3038
mp 1064 1328 3039
intro 3040
dne 3041
mp 236 3036 3042
intro 3043
mp 1065 3044 1328
mp 1887 1328 3045
intro 3046
gen 3047
mp 1067 1328 3048
intro 3049
dne 3050
mp 1861 1328 3051
intro 3052
gen 3053
mp 1070 1328 3054
intro 3055
dne 3056
intro 3057
intro 3058
gen 3059
gen 3060
gen 3061
gen 3062
mp 1148 1835 3063
intro 3064
imp 1228 89
imp 950 3066
imp 3067 89
imp 3068 89
imp 271 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 988 3080
all 3081
* 5 685
s 3083
+ 3084 1
= 3085 298
imp 3086 89
all 3087
imp 3088 89
+ 303 3083
= 127 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3089 3095
imp 3096 89
imp 291 3097
imp 394 3098
all 3099
all 3100
imp 1263 89
imp 3101 3102
imp 3103 89
imp 3104 89
imp 271 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
ind 988
spec 3114 51 1328
spec 425 1 1328
mp 425 3118 3119
intro 3120
mp 3116 3117 3121
= 169 1404
imp 3123 89
all 3124
imp 3125 89
imp 3126 1377
all 3127
all 3128
imp 1345 89
imp 3129 3130
imp 3131 89
imp 3132 89
imp 271 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
* 1 17
spec 3142 3145 1328
= 169 292
imp 3147 89
all 3148
imp 3149 89
imp 3150 1377
all 3151
all 3152
= 316 992
imp 3154 89
all 3155
imp 3156 89
+ 997 112
= 17 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3157 3163
imp 3164 89
imp 3165 89
imp 3153 3166
imp 3167 89
imp 3168 89
imp 271 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
* 112 685
s 3178
+ 3179 1
= 3180 1111
imp 3181 89
all 3182
imp 3183 89
+ 1116 3178
= 17 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3184 3190
imp 3191 89
imp 3192 89
imp 3129 3193
imp 3194 89
imp 3195 89
imp 271 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3177 3204
imp 854 1680
all 3206
all 3207
imp 3208 931
imp 3209 89
imp 3210 89
imp 271 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 947 1680
all 3220
all 3221
* 112 292
s 3223
+ 3224 1
= 3225 956
imp 3226 89
all 3227
imp 3228 89
+ 961 3223
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3237 89
imp 3222 3238
imp 3239 89
imp 3240 89
imp 271 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3219 3249
all 3250
spec 984 17 1328
spec 3251 5 3252
spec 3205 1 3253
mp 942 3254 1328
mp 981 3146 3255
intro 3256
mp 3144 1328 3257
intro 3258
gen 3259
mp 987 1328 3260
intro 3261
dne 3262
intro 3263
gen 3264
mp 3082 3122 3265
gen 3266
mp 990 3065 3267
intro 3268
* 127 685
s 3270
+ 3271 1
= 3272 1111
imp 3273 89
all 3274
imp 3275 89
+ 1116 3270
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 3284 89
imp 3129 3285
imp 3286 89
imp 3287 89
imp 271 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
= 169 318
imp 3297 89
all 3298
imp 3299 89
imp 3300 1680
all 3301
all 3302
* 248 292
s 3304
+ 3305 1
= 3306 1446
imp 3307 89
all 3308
imp 3309 89
+ 1451 3304
= 17 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
imp 3318 89
imp 3303 3319
imp 3320 89
imp 3321 89
imp 271 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3300 1905
all 3331
all 3332
imp 3333 89
imp 3318 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
= 316 1697
imp 3342 89
all 3343
imp 3344 89
+ 1702 112
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3345 3351
imp 3352 89
imp 1891 1937
all 3354
all 3355
imp 3356 89
imp 3353 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
* 17 127
spec 883 241 1974
spec 3365 3366 3367
* 5 272
s 3369
+ 3370 1
= 3371 298
imp 3372 89
all 3373
imp 3374 89
+ 303 3369
= 127 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
imp 291 3383
imp 1891 3384
all 3385
all 3386
* 685 317
s 3388
+ 3389 1
= 3390 1697
imp 3391 89
all 3392
imp 3393 89
+ 1702 3388
= 17 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3394 3400
imp 3401 89
imp 3402 89
imp 3387 3403
imp 3404 89
imp 3405 89
imp 271 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
* 5 1018
s 3415
+ 3416 1
= 3417 298
imp 3418 89
all 3419
imp 3420 89
+ 303 3415
= 127 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3421 3427
imp 3428 89
imp 291 3429
imp 1936 3430
all 3431
all 3432
* 292 893
s 3434
+ 3435 1
= 3436 1919
imp 3437 89
all 3438
imp 3439 89
+ 1924 3434
= 17 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3440 3446
imp 3447 89
imp 3448 89
imp 3433 3449
imp 3450 89
imp 3451 89
imp 271 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
= 112 264
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 263 3465
imp 3466 89
= 248 284
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 282 3472
imp 3473 89
= 248 3376
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3375 3479
imp 3480 89
imp 3474 3481
imp 1891 3482
all 3483
all 3484
= 112 3395
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3394 3490
imp 3491 89
imp 3492 89
imp 3485 3493
imp 3494 89
imp 3495 89
imp 3467 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
spec 3458 5 1328
spec 3499 1 1328
= 259 2148
imp 3504 89
all 3505
imp 3506 89
+ 2153 51
= 127 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3507 3513
imp 3514 89
= 216 943
imp 3516 89
all 3517
imp 3518 89
imp 2165 2200
spec 3332 0 1328
spec 3520 51 3521
spec 220 248 1328
mp 3519 3522 3523
mp 3515 3524 1328
mp 271 1328 3525
= 5 292
imp 3527 89
* 296 248
s 3529
= 1667 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 1665
= 685 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
+ 296 1
= 3544 318
imp 3545 89
all 3546
imp 3547 89
= 2499 1271
imp 3549 89
all 3550
imp 3551 89
= 7 2227
imp 3553 89
all 3554
imp 3555 89
+ 2232 5
= 292 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3556 3562
imp 3563 89
= 7 350
imp 3565 89
all 3566
imp 3567 89
+ 355 5
= 248 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3568 3574
imp 3575 89
imp 3564 3576
imp 3552 3577
* 1 317
imp 869 1904
imp 1936 3580
all 3581
spec 3582 6 1328
spec 3578 3579 3583
= 316 5
imp 3585 89
all 3586
imp 3587 89
= 2499 6
imp 3589 89
all 3590
imp 3591 89
imp 3588 3592
spec 175 6 1328
spec 3593 292 3594
mp 1075 3595 1328
mp 3548 3584 3596
= 316 893
imp 3598 89
all 3599
imp 3600 89
= 7 2212
imp 3602 89
all 3603
imp 3604 89
+ 2217 5
= 292 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3605 3611
imp 3612 89
= 3371 2227
imp 3614 89
all 3615
imp 3616 89
+ 2232 3369
= 292 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3617 3623
imp 3624 89
imp 3613 3625
imp 3601 3626
* 296 292
s 3628
= 3417 3629
imp 3630 89
all 3631
imp 3632 89
* 1 3629
+ 3634 3415
= 317 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3633 3640
imp 3641 89
imp 869 3642
imp 276 3643
all 3644
spec 3645 5 1328
spec 3627 1 3646
mp 1075 3647 1328
all 3582
= 169 1019
imp 3650 89
all 3651
imp 3652 89
imp 3653 903
all 3654
all 3655
= 316 1271
imp 3657 89
all 3658
imp 3659 89
imp 796 3613
imp 3660 3661
imp 3656 3662
* 168 893
s 3664
= 7 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 5
= 272 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
imp 3678 869
imp 2490 3679
all 3680
all 3681
imp 1904 869
imp 1936 3683
imp 3682 3684
all 3685
* 168 272
s 3687
= 7 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 5
= 1018 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
imp 3701 902
imp 684 3702
all 3703
all 3704
imp 700 902
imp 910 3706
imp 3705 3707
all 3708
all 3709
* 168 1018
s 3711
= 7 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 5
= 1153 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
= 272 693
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 691 3730
imp 3731 89
imp 3725 3732
imp 684 3733
all 3734
all 3735
= 317 815
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 813 3741
imp 3742 89
imp 3743 3678
imp 910 3744
imp 3736 3745
all 3746
all 3747
all 3748
* 168 1153
s 3750
= 7 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 5
= 1010 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
imp 3764 700
imp 684 3765
all 3766
all 3767
imp 917 3701
imp 910 3769
imp 3768 3770
all 3771
all 3772
all 3773
all 3774
= 1464 895
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 892 3780
imp 3781 89
imp 3782 700
imp 684 3783
all 3784
all 3785
= 1153 693
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 691 3791
imp 3792 89
imp 917 3793
imp 910 3794
imp 3786 3795
all 3796
all 3797
all 3798
all 3799
all 3800
spec 926 248 1328
spec 3801 127 3802
spec 3775 112 3803
spec 3749 17 3804
spec 3710 1404 3805
spec 3686 5 3806
spec 3663 1 3807
mp 3649 3808 1328
mp 3300 3809 1328
mp 291 3810 1328
mp 1904 3648 3811
mp 3543 3597 3812
intro 3813
= 25 317
imp 3815 89
all 3816
imp 3817 89
= 17 1
imp 3819 89
imp 3820 3588
imp 121 3821
spec 210 5 1328
spec 3822 292 3823
= 316 6
imp 3825 89
all 3826
imp 3827 89
imp 3828 121
spec 457 5 1328
spec 3829 292 3830
mp 3300 3831 1328
mp 3818 3824 3832
mp 3528 3833 1328
mp 1075 3814 3834
mp 1679 1328 3835
intro 3836
* 17 272
s 3838
+ 3839 1
s 6
* 3841 127
s 3842
= 3840 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 3838
= 248 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
= 1 17
refl 5
law 3858
subst 3857 5 292 1328 3859
* 2013 127
s 3861
= 3371 3862
imp 3863 89
all 3864
imp 3865 89
* 1 3862
+ 3867 3369
= 248 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3866 3873
imp 3874 89
* 318 112
s 3876
= 7 3877
imp 3878 89
all 3879
imp 3880 89
* 1 3877
+ 3882 5
= 127 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3881 3888
imp 3889 89
= 2815 3877
imp 3891 89
all 3892
imp 3893 89
+ 3882 292
= 127 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3894 3900
imp 3901 89
* 1271 127
s 3903
= 2670 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 317
= 248 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
= 7 3904
imp 3918 89
all 3919
imp 3920 89
+ 3909 5
= 248 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3921 3927
imp 3928 89
= 292 1
imp 3929 3930
imp 3917 3931
* 1161 248
s 3933
= 169 3934
imp 3935 89
all 3936
imp 3937 89
* 1 3934
+ 3939 17
= 685 3940
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 3938 3945
imp 3946 89
= 7 3934
imp 3948 89
all 3949
imp 3950 89
+ 3939 5
= 685 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 3959 104
imp 3947 3960
all 3961
imp 3613 104
imp 2225 3963
all 3964
all 3965
= 317 250
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 247 3971
imp 3972 89
= 317 789
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 788 3978
imp 3979 89
imp 3980 104
imp 3973 3981
all 3982
all 3983
all 3984
spec 802 112 1328
spec 3985 17 3986
spec 3966 292 3987
spec 3962 685 3988
spec 3932 1 3989
* 318 248
s 3991
= 2815 3992
imp 3993 89
all 3994
imp 3995 89
* 1 3992
+ 3997 292
= 685 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3996 4003
imp 4004 89
* 1271 685
s 4006
= 7 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 5
= 292 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
imp 4020 3929
imp 2919 4021
spec 3582 292 1328
spec 4022 685 4023
mp 2914 4024 2954
mp 4005 4025 1328
mp 3902 3990 4026
= 169 613
imp 4028 89
all 4029
imp 4030 89
* 1 613
+ 4032 17
= 248 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4031 4038
imp 4039 89
subst 4040 5 292 1328 1328
mp 3890 4027 4041
subst 3875 685 1 4042 1328
subst 3856 292 5 3860 4043
mp 1679 1328 4044
intro 4045
mp 3528 3837 4046
intro 4047
dne 4048
intro 4049
intro 4050
gen 4051
gen 4052
mp 3303 1328 4053
mp 3318 4054 1328
intro 4055
mp 3321 3526 4056
intro 4057
mp 3324 3503 4058
intro 4059
mp 3501 3502 4060
intro 4061
intro 4062
mp 3333 1328 1328
intro 4064
intro 4065
mp 3335 1328 4066
intro 4067
dne 4068
mp 3333 4063 4069
intro 4070
mp 3318 1328 1328
intro 4072
intro 4073
mp 3335 1328 4074
intro 4075
dne 4076
mp 3318 4071 4077
intro 4078
mp 3336 4079 1328
mp 3460 1328 4080
intro 4081
gen 4082
mp 3338 1328 4083
intro 4084
dne 4085
mp 3414 1328 4086
intro 4087
gen 4088
mp 3341 3368 4089
intro 4090
dne 4091
intro 4092
mp 850 1328 1328
intro 4094
intro 4095
mp 932 1328 4096
intro 4097
dne 4098
mp 850 4093 4099
intro 4100
mp 930 1328 1328
intro 4102
intro 4103
mp 932 1328 4104
intro 4105
dne 4106
mp 930 4101 4107
intro 4108
mp 933 1328 1328
intro 4110
intro 4111
mp 935 1328 4112
intro 4113
dne 4114
mp 933 4109 4115
intro 4116
mp 271 1328 1328
intro 4118
intro 4119
mp 935 1328 4120
intro 4121
dne 4122
mp 271 4117 4123
intro 4124
mp 936 4125 1328
mp 3330 1328 4126
intro 4127
gen 4128
mp 938 1328 4129
intro 4130
dne 4131
mp 3296 1328 4132
intro 4133
gen 4134
mp 941 1328 4135
intro 4136
dne 4137
intro 4138
gen 4139
gen 4140
gen 4141
mp 985 3269 4142
intro 4143
= 7 2257
imp 4145 89
all 4146
imp 4147 89
+ 2262 5
= 317 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4148 4154
imp 4155 89
imp 4156 89
all 4157
imp 902 89
all 4159
imp 4160 89
= 272 284
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 282 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
all 4171
spec 524 685 1328
spec 4172 248 4173
spec 4161 5 4174
* 733 317
s 4176
= 7 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 5
= 893 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
= 7 572
imp 4191 89
all 4192
imp 4193 89
+ 2630 5
= 685 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4194 4200
imp 4201 89
* 733 685
s 4203
= 169 4204
imp 4205 89
all 4206
imp 4207 89
* 1 4204
+ 4209 17
= 292 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4208 4215
imp 4216 89
= 7 4204
imp 4218 89
all 4219
imp 4220 89
+ 4209 5
= 292 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4221 4227
imp 4228 89
imp 4229 104
imp 4217 4230
* 735 292
s 4232
= 169 4233
imp 4234 89
all 4235
imp 4236 89
* 1 4233
+ 4238 17
= 317 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4237 4244
imp 4245 89
= 7 4233
imp 4247 89
all 4248
imp 4249 89
+ 4238 5
= 317 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4250 4256
imp 4257 89
imp 4258 104
imp 4246 4259
all 4260
* 241 317
s 4262
= 169 4263
imp 4264 89
all 4265
imp 4266 89
* 1 4263
+ 4268 17
= 893 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4267 4274
imp 4275 89
= 7 4263
imp 4277 89
all 4278
imp 4279 89
+ 4268 5
= 893 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4280 4286
imp 4287 89
imp 4288 104
imp 4276 4289
all 4290
all 4291
= 272 250
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 247 4297
imp 4298 89
= 272 789
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 788 4304
imp 4305 89
imp 4306 104
imp 4299 4307
all 4308
all 4309
all 4310
spec 802 248 1328
spec 4311 127 4312
spec 4292 17 4313
spec 4261 1 4314
spec 4231 5 4315
= 316 127
imp 4317 89
all 4318
imp 4319 89
= 734 248
imp 4321 89
all 4322
imp 4323 89
imp 4190 4229
imp 4324 4325
imp 854 3679
all 4327
spec 4328 17 1328
spec 4326 1 4329
mp 4320 4330 1328
mp 4156 4331 1328
mp 4202 4316 4332
mp 2638 4333 1328
subst 4190 1 5 4334 1328
mp 2270 1328 4335
intro 4336
gen 4337
mp 4158 4175 4338
intro 4339
dne 4340
intro 4341
intro 4342
intro 4343
gen 4344
gen 4345
gen 4346
gen 4347
gen 4348
gen 4349
gen 4350
mp 927 4144 4351
intro 4352
imp 552 473
imp 434 4354
all 4355
+ 248 17
+ 4357 1
= 4358 5
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
imp 4365 89
imp 434 4366
imp 4367 89
imp 4368 89
all 4369
+ 685 112
+ 4371 1
= 4372 5
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 476 4377
imp 4378 89
imp 4379 89
imp 434 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
spec 486 113 1328
spec 4385 5 4386
imp 902 291
imp 3150 4388
all 4389
all 4390
imp 4391 89
imp 1005 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 869 822
imp 854 4401
all 4402
all 4403
imp 4404 89
all 4405
+ 248 1
= 4407 5
imp 4408 89
all 4409
imp 4410 89
= 8 248
imp 4412 89
all 4413
imp 4414 89
imp 4415 473
imp 434 4416
all 4417
+ 685 1
= 4419 5
imp 4420 89
all 4421
imp 4422 89
imp 902 822
imp 3150 4424
all 4425
all 4426
imp 4427 89
all 4428
imp 4429 89
imp 4423 4430
imp 4418 4431
imp 434 4432
+ 292 1
= 4434 5
imp 4435 89
all 4436
imp 4437 89
imp 3678 822
imp 684 4439
all 4440
all 4441
imp 4442 89
all 4443
imp 4444 89
imp 4438 4445
imp 476 4446
imp 434 4447
all 4448
+ 317 1
= 4450 5
imp 4451 89
all 4452
imp 4453 89
= 1018 693
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 691 4459
imp 4460 89
imp 4461 822
imp 684 4462
all 4463
all 4464
imp 4465 89
all 4466
imp 4467 89
imp 4454 4468
imp 476 4469
imp 434 4470
all 4471
all 4472
spec 835 127 1328
spec 4473 112 4474
spec 4449 17 4475
spec 4433 1 4476
mp 434 4477 1328
mp 4356 4478 1328
= 4407 4357
imp 4480 89
all 4481
imp 4482 89
= 4419 4371
imp 4484 89
all 4485
imp 4486 89
imp 4376 4423
imp 4487 4488
= 4434 17
imp 4490 89
all 4491
imp 4492 89
imp 108 4438
imp 4493 4494
all 4495
+ 127 5
spec 125 127 1328
spec 4496 4497 4498
spec 4489 1 4499
= 4497 4497
spec 4481 5 1328
refl 4497
law 4503
mp 4501 4502 4504
intro 4505
mp 4483 4500 4506
mp 4362 4507 1328
mp 4411 4479 4508
imp 3678 291
imp 1075 4510
all 4511
all 4512
imp 4513 89
imp 1541 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
* 735 112
s 4523
= 734 4524
imp 4525 89
all 4526
imp 4527 89
* 1 4524
+ 4529 127
= 5 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4528 4535
imp 4536 89
= 127 1897
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 1895 4542
imp 4543 89
= 112 1897
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 1895 4549
imp 4550 89
imp 4544 4551
imp 3150 4552
all 4553
all 4554
imp 4555 89
imp 4537 4556
imp 4557 89
imp 4558 89
all 4559
imp 4415 604
imp 434 4561
all 4562
= 8 685
imp 4564 89
all 4565
imp 4566 89
imp 4567 670
imp 434 4568
all 4569
* 943 127
s 4571
= 169 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 17
= 5 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
= 248 693
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 691 4590
imp 4591 89
imp 4592 707
imp 1075 4593
all 4594
all 4595
imp 4596 89
imp 4585 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 469 4602
imp 4570 4603
imp 666 4604
imp 469 556
imp 434 4606
all 4607
= 5 2631
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 2629 4613
imp 4614 89
= 685 862
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 860 4620
imp 4621 89
= 112 862
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 860 4627
imp 4628 89
imp 4622 4629
imp 684 4630
all 4631
all 4632
imp 4633 89
imp 4615 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 552 4639
imp 4608 4640
imp 548 4641
all 4642
spec 723 1 1328
spec 722 5 4644
spec 4643 112 4645
spec 4605 17 4646
mp 430 4647 1328
mp 4563 4648 1328
= 4372 17
imp 4650 89
all 4651
imp 4652 89
= 113 4371
imp 4654 89
all 4655
imp 4656 89
+ 292 127
= 128 4658
imp 4659 89
all 4660
imp 4661 89
+ 4658 1
= 4663 5
imp 4664 89
all 4665
imp 4666 89
imp 4667 807
imp 4662 4668
= 4407 17
imp 4670 89
all 4671
imp 4672 89
imp 108 4411
imp 4673 4674
all 4675
spec 125 17 1328
spec 4676 4357 4677
spec 4669 5 4678
+ 17 248
= 4680 4357
spec 4655 248 1328
+ 1 112
= 113 4683
spec 15 17 1328
spec 4684 248 4685
mp 4681 4682 4686
intro 4687
mp 4657 4679 4688
mp 4653 4689 1328
mp 117 4649 4690
+ 943 1
= 4692 1406
imp 4693 89
all 4694
imp 4695 89
+ 1411 685
= 17 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4696 4702
imp 4703 89
imp 3701 291
imp 1400 4705
all 4706
all 4707
imp 4708 89
imp 4704 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
spec 4715 1 1328
imp 902 4551
imp 3150 4719
all 4720
all 4721
imp 4722 89
imp 4537 4723
imp 4724 89
spec 4517 17 1328
mp 4537 1328 1328
= 316 317
imp 4728 89
all 4729
imp 4730 89
= 248 3606
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 3605 4736
imp 4737 89
= 127 3606
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 3605 4743
imp 4744 89
imp 4738 4745
imp 4731 4746
= 248 862
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 860 4752
imp 4753 89
imp 4622 4754
imp 1400 4755
all 4756
spec 4757 5 1328
spec 4747 1 4758
mp 3150 4759 1328
* 241 893
s 4761
= 7 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 5
= 272 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
imp 4775 4738
imp 4731 4776
imp 3701 4622
imp 1400 4778
all 4779
spec 4780 5 1328
spec 4777 1 4781
mp 3150 4782 1328
mp 902 4783 1328
mp 4544 4760 4784
intro 4785
intro 4786
gen 4787
gen 4788
mp 4722 4727 4789
intro 4790
mp 4725 4726 4791
intro 4792
mp 4519 4718 4793
intro 4794
intro 4795
mp 4555 1328 1328
intro 4797
intro 4798
mp 4557 1328 4799
intro 4800
dne 4801
mp 4555 4796 4802
intro 4803
intro 4727
intro 4805
mp 4557 1328 4806
intro 4807
dne 4808
mp 4537 4804 4809
intro 4810
mp 4558 4811 1328
mp 4717 1328 4812
intro 4813
gen 4814
mp 4560 4691 4815
intro 4816
dne 4817
mp 4522 1328 4818
intro 4819
gen 4820
mp 4406 4509 4821
intro 4822
dne 4823
intro 4824
mp 4362 1328 1328
intro 4826
intro 4827
mp 4364 1328 4828
intro 4829
dne 4830
mp 4362 4825 4831
intro 4832
mp 4356 1328 1328
intro 4834
intro 4835
mp 4364 1328 4836
intro 4837
dne 4838
mp 4356 4833 4839
intro 4840
mp 4365 1328 1328
intro 4842
intro 4843
mp 4367 1328 4844
intro 4845
dne 4846
mp 4365 4841 4847
intro 4848
mp 434 1328 1328
intro 4850
intro 4851
mp 4367 1328 4852
intro 4853
dne 4854
mp 434 4849 4855
intro 4856
mp 4368 4857 1328
mp 4400 1328 4858
intro 4859
gen 4860
mp 4370 4387 4861
intro 4862
dne 4863
gen 4864
gen 4865
gen 4866
gen 4867
mp 886 4353 4868
intro 4869
= 169 127
imp 4871 89
all 4872
imp 4873 89
imp 869 4551
imp 4874 4875
all 4876
all 4877
imp 4878 89
all 4879
imp 4880 89
imp 469 4881
all 4882
= 25 17
imp 4884 89
all 4885
imp 4886 89
spec 4882 5 1328
spec 92 5 1328
mp 4887 4888 4889
intro 4890
= 169 733
imp 4892 89
all 4893
imp 4894 89
imp 4895 4875
all 4896
all 4897
imp 4898 89
all 4899
imp 4900 89
imp 611 4901
imp 4882 4902
all 4903
= 2 17
imp 4905 89
all 4906
imp 4907 89
imp 394 823
all 4909
all 4910
imp 4911 89
all 4912
imp 4913 89
imp 4908 4914
ind 4882
= 0 284
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 282 4921
imp 4922 89
imp 1904 4923
imp 394 4924
all 4925
all 4926
spec 4912 0 1328
= 169 17
imp 4929 89
all 4930
imp 4931 89
spec 181 5 1328
= 316 0
imp 4934 89
all 4935
imp 4936 89
imp 97 3588
imp 4937 4938
= 734 17
imp 4940 89
all 4941
imp 4942 89
imp 108 2547
imp 4943 4944
all 4945
spec 125 6 1328
spec 4946 0 4947
spec 4939 5 4948
mp 394 4949 1328
spec 97 5 1328
mp 4908 4950 4951
mp 4932 4933 4952
intro 4953
dne 4954
intro 4955
intro 4956
gen 4957
gen 4958
mp 4927 4928 4959
intro 4960
intro 4961
mp 4915 4916 4962
mp 469 1328 1328
= 169 735
imp 4965 89
all 4966
imp 4967 89
imp 902 707
imp 4968 4969
all 4970
all 4971
imp 4972 89
all 4973
imp 4974 89
imp 3613 89
all 4976
imp 869 89
all 4978
imp 4979 89
= 893 284
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 282 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
all 4990
spec 524 248 1328
spec 4991 127 4992
spec 4980 5 4993
imp 3678 4629
imp 947 4995
all 4996
all 4997
imp 4998 89
all 4999
imp 5000 89
= 5 2308
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 2306 5006
imp 5007 89
imp 4754 4629
imp 854 5009
all 5010
all 5011
imp 5012 89
imp 5008 5013
imp 5014 89
imp 5015 89
all 5016
= 216 248
imp 5018 89
all 5019
imp 5020 89
= 59 685
imp 5022 89
all 5023
imp 5024 89
imp 4415 5025
imp 434 5026
all 5027
= 5 2364
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 2362 5033
imp 5034 89
= 685 895
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 892 5040
imp 5041 89
= 112 895
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 892 5047
imp 5048 89
imp 5042 5049
imp 3150 5050
all 5051
all 5052
imp 5053 89
imp 5035 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 4415 5059
imp 5028 5060
imp 5021 5061
= 216 685
imp 5063 89
all 5064
imp 5065 89
= 59 292
imp 5067 89
all 5068
imp 5069 89
imp 469 5070
imp 434 5071
all 5072
= 5 2263
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 2261 5078
imp 5079 89
= 292 3671
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 3669 5085
imp 5086 89
= 112 3671
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 3669 5092
imp 5093 89
imp 5087 5094
imp 684 5095
all 5096
all 5097
imp 5098 89
imp 5080 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 4567 5104
imp 5073 5105
imp 5066 5106
all 5107
= 317 693
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 691 5113
imp 5114 89
imp 5115 707
imp 684 5116
all 5117
all 5118
imp 5119 89
imp 680 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 469 5125
imp 673 5126
imp 666 5127
all 5128
all 5129
spec 723 5 1328
spec 5130 112 5131
spec 5108 17 5132
spec 5062 1 5133
mp 548 5134 1328
= 8 292
imp 5136 89
all 5137
imp 5138 89
imp 5139 5025
imp 434 5140
spec 5141 1 1328
mp 434 5142 1328
= 128 685
imp 5144 89
all 5145
imp 5146 89
= 25 248
imp 5148 89
all 5149
imp 5150 89
imp 4411 108
imp 5151 5152
spec 125 1 1328
spec 124 112 5154
spec 5153 248 5155
mp 552 5156 1328
mp 5147 5157 1328
mp 4567 5143 5158
intro 5159
intro 5160
gen 5161
mp 559 5135 5162
= 4434 127
imp 5164 89
all 5165
imp 5166 89
imp 4454 108
imp 3818 5168
spec 124 685 5154
spec 5169 112 5170
imp 2472 2615
= 8 893
imp 5173 89
all 5174
imp 5175 89
imp 902 5176
all 5177
= 8 272
imp 5179 89
all 5180
imp 5181 89
imp 4168 5182
all 5183
all 5184
spec 728 685 1328
spec 5185 248 5186
spec 5178 17 5187
spec 5172 1 5188
mp 3613 5189 1328
mp 5139 5171 5190
mp 5167 5191 1328
mp 552 5163 5192
imp 3701 5049
imp 3126 5194
all 5195
all 5196
imp 5197 89
all 5198
imp 5199 89
spec 5198 1 1328
= 5 248
imp 5202 89
= 316 292
imp 5204 89
all 5205
imp 5206 89
= 685 4281
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 4280 5212
imp 5213 89
= 127 4281
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 4280 5219
imp 5220 89
imp 5214 5221
imp 5207 5222
= 248 3671
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 3669 5228
imp 5229 89
imp 5087 5230
imp 1075 5231
all 5232
spec 5233 5 1328
spec 5223 1 5234
mp 854 5235 1328
* 241 272
s 5237
= 7 5238
imp 5239 89
all 5240
imp 5241 89
* 1 5238
+ 5243 5
= 1018 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5242 5249
imp 5250 89
imp 5251 5214
imp 5207 5252
imp 3725 5087
imp 1075 5254
all 5255
spec 5256 5 1328
spec 5253 1 5257
mp 854 5258 1328
mp 3678 5259 1328
mp 4754 5236 5260
intro 5261
= 25 685
imp 5263 89
all 5264
imp 5265 89
spec 3822 248 3823
spec 3829 248 3830
mp 947 5268 1328
mp 5266 5267 5269
mp 5203 5270 1328
mp 854 5262 5271
mp 4629 1328 5272
intro 5273
* 6 317
s 5275
= 169 5276
imp 5277 89
all 5278
imp 5279 89
* 1 5276
+ 5281 17
= 127 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5280 5287
imp 5288 89
subst 3857 5 248 1328 3859
* 943 893
s 5291
= 7 5292
imp 5293 89
all 5294
imp 5295 89
* 1 5292
+ 5297 5
= 272 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5296 5303
imp 5304 89
* 1404 317
s 5306
= 7 5307
imp 5308 89
all 5309
imp 5310 89
* 1 5307
+ 5312 5
= 127 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5311 5318
imp 5319 89
= 734 5292
imp 5321 89
all 5322
imp 5323 89
+ 5297 127
= 272 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5324 5330
imp 5331 89
* 1404 272
s 5333
= 1529 5334
imp 5335 89
all 5336
imp 5337 89
* 1 5334
+ 5339 248
= 1018 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5338 5345
imp 5346 89
= 7 5334
imp 5348 89
all 5349
imp 5350 89
+ 5339 5
= 1018 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
= 127 1
imp 5359 5360
imp 5347 5361
* 318 1018
s 5363
= 169 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 17
= 1153 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
= 7 5364
imp 5378 89
all 5379
imp 5380 89
+ 5369 5
= 1153 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5381 5387
imp 5388 89
imp 5389 104
imp 5377 5390
all 5391
* 241 1153
s 5393
= 169 5394
imp 5395 89
all 5396
imp 5397 89
* 1 5394
+ 5399 17
= 1010 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5398 5405
imp 5406 89
= 7 5394
imp 5408 89
all 5409
imp 5410 89
+ 5399 5
= 1010 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5411 5417
imp 5418 89
imp 5419 104
imp 5407 5420
all 5421
all 5422
= 1464 250
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 247 5428
imp 5429 89
= 1464 789
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 788 5435
imp 5436 89
imp 5437 104
imp 5430 5438
all 5439
all 5440
all 5441
spec 802 893 1328
spec 5442 317 5443
spec 5423 248 5444
spec 5392 112 5445
spec 5362 1 5446
mp 5332 5447 1328
mp 5305 5448 1328
subst 5320 112 1 5449 1328
intro 5450
* 6 272
s 5452
= 169 5453
imp 5454 89
all 5455
imp 5456 89
* 1 5453
+ 5458 17
= 1018 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5457 5464
imp 5465 89
= 1 685
refl 248
law 5468
subst 5467 248 5 5290 5469
subst 5466 5 248 5470 1328
mp 5305 5451 5471
subst 5289 248 5 5290 5472
mp 4629 1328 5473
intro 5474
mp 5203 5274 5475
intro 5476
dne 5477
intro 5478
intro 5479
gen 5480
gen 5481
mp 4998 5201 5482
intro 5483
intro 5484
mp 5012 1328 1328
intro 5486
intro 5487
mp 5014 1328 5488
intro 5489
dne 5490
mp 5012 5485 5491
intro 5492
mp 5008 1328 1328
intro 5494
intro 5495
mp 5014 1328 5496
intro 5497
dne 5498
mp 5008 5493 5499
intro 5500
mp 5015 5501 1328
mp 5200 1328 5502
intro 5503
gen 5504
mp 5017 5193 5505
intro 5506
dne 5507
mp 5001 1328 5508
intro 5509
gen 5510
mp 4977 4994 5511
intro 5512
dne 5513
mp 4975 1328 5514
intro 5515
gen 5516
mp 4880 4964 5517
intro 5518
dne 5519
intro 5520
= 25 168
imp 5522 89
all 5523
imp 5524 89
imp 186 108
imp 5525 5526
spec 124 193 5154
spec 5527 17 5528
spec 102 1 1328
mp 102 5529 5530
mp 611 5531 1328
mp 469 5521 5532
intro 5533
intro 5534
gen 5535
mp 4904 4963 5536
mp 4883 4891 5537
intro 5538
intro 5539
intro 5540
gen 5541
gen 5542
gen 5543
gen 5544
mp 836 4870 5545
intro 5546
+ 643 5
= 5548 248
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 788 5553
imp 5554 89
+ 643 17
= 5556 248
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 247 5561
imp 5562 89
* 2302 1
+ 5564 112
= 5565 685
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 2416 5570
imp 5571 89
+ 5564 5
= 5573 685
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 2476 5578
imp 5579 89
imp 5580 3819
imp 5572 5581
* 2358 1
+ 5583 17
= 5584 292
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 2362 5589
imp 5590 89
= 7 2358
imp 5592 89
all 5593
imp 5594 89
+ 5583 5
= 5596 292
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5595 5601
imp 5602 89
imp 5603 104
imp 5591 5604
all 5605
= 759 317
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 758 5611
imp 5612 89
= 493 317
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 491 5618
imp 5619 89
imp 5620 104
imp 5613 5621
all 5622
all 5623
spec 778 127 1328
spec 5624 277 5625
spec 5606 5 5626
spec 5582 1 5627
imp 2484 5580
* 687 1
+ 5630 5
= 5631 292
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 691 5636
imp 5637 89
imp 700 5638
all 5639
= 317 284
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 282 5645
imp 5646 89
= 507 317
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 282 5652
imp 5653 89
imp 5647 5654
all 5655
all 5656
spec 783 127 1328
spec 5657 112 5658
spec 5640 17 5659
spec 5629 5 5660
mp 257 5661 1328
mp 5563 5628 5662
spec 5629 1 5660
mp 796 5664 1328
mp 5555 5663 5665
intro 5666
intro 5667
gen 5668
gen 5669
gen 5670
gen 5671
gen 5672
mp 803 5547 5673
intro 5674
mp 282 1328 1328
intro 5676
intro 5677
mp 290 1328 5678
intro 5679
dne 5680
mp 282 1328 5681
mp 288 1328 1328
intro 5683
intro 5684
mp 290 1328 5685
intro 5686
dne 5687
spec 5558 1 1328
* 243 5
+ 5690 17
= 5691 1
= 1 248
refl 127
law 5694
subst 5693 127 284 1328 5695
= 5691 42
= 643 249
spec 66 278 1328
spec 5698 1 5699
refl 507
law 5701
subst 5697 506 283 5700 5702
subst 5692 284 127 5696 5703
mp 508 5689 5704
intro 5705
mp 5560 1328 5706
intro 5707
gen 5708
mp 287 5688 5709
intro 5710
dne 5711
mp 511 5682 5712
intro 5713
intro 5714
gen 5715
gen 5716
gen 5717
gen 5718
mp 784 5675 5719
intro 5720
imp 745 89
all 5722
= 112 17
+ 740 17
= 741 5725
+ 1 127
= 5727 4683
= 127 112
imp 5728 5729
+ 1 248
= 5731 13
= 248 5
imp 5732 5733
all 5734
spec 46 112 1328
spec 5735 17 5736
spec 5730 740 5737
* 735 17
+ 5739 127
= 5740 1
= 685 1
* 735 1
+ 5743 112
+ 5739 112
= 5744 5745
imp 469 3819
imp 121 5747
spec 214 5 1328
spec 5748 1 5749
= 316 735
imp 5751 89
all 5752
imp 5753 89
= 734 943
imp 5755 89
all 5756
imp 5757 89
+ 991 112
= 5759 685
+ 5743 127
= 5761 685
imp 5762 204
imp 5760 5763
imp 5758 5764
= 1529 1404
imp 5766 89
all 5767
imp 5768 89
+ 1079 127
= 5770 292
* 943 1
+ 5772 248
= 5773 292
imp 5774 204
imp 5771 5775
imp 5769 5776
all 5777
= 4692 318
imp 5779 89
all 5780
imp 5781 89
+ 1405 248
= 5783 317
* 1404 1
+ 5785 17
= 5786 317
imp 5787 204
imp 5784 5788
imp 5782 5789
all 5790
all 5791
= 734 1271
imp 5793 89
all 5794
imp 5795 89
+ 319 112
= 5797 893
* 318 1
+ 5799 17
= 5800 893
imp 5801 204
imp 5798 5802
imp 5796 5803
all 5804
all 5805
all 5806
= 741 272
= 744 272
imp 5809 204
imp 5808 5810
imp 739 5811
all 5812
all 5813
all 5814
all 5815
spec 753 248 1328
spec 5816 127 5817
spec 5807 17 5818
spec 5792 112 5819
spec 5778 1 5820
spec 5765 5 5821
mp 5754 5822 1328
mp 745 5823 1328
mp 742 5824 1328
mp 108 5750 5825
= 1529 943
imp 5827 89
all 5828
imp 5829 89
= 5740 685
= 5744 685
imp 5832 469
imp 5831 5833
imp 5830 5834
= 4692 1404
imp 5836 89
all 5837
imp 5838 89
+ 1079 248
= 5840 292
+ 5772 127
= 5842 292
imp 5843 204
imp 5841 5844
imp 5839 5845
all 5846
= 2815 318
imp 5848 89
all 5849
imp 5850 89
+ 1405 685
= 5852 317
imp 5853 5788
imp 5851 5854
all 5855
all 5856
spec 5807 112 5818
spec 5857 17 5858
spec 5847 5 5859
spec 5835 1 5860
mp 739 5861 1328
mp 742 5862 1328
mp 745 5863 1328
mp 204 5826 5864
subst 3857 5 1 5865 3859
subst 2666 1 5 5866 2668
refl 5725
law 5868
subst 5746 5 1 5867 5869
= 1 5759
refl 744
law 5872
subst 5871 744 248 1328 5873
subst 5742 744 5725 5870 5874
subst 5741 248 5725 5875 1328
mp 5726 5738 5876
mp 5724 1328 5877
intro 5878
gen 5879
mp 5723 1328 5880
intro 5881
dne 5882
mp 37 1328 5883
intro 5884
gen 5885
mp 762 1328 5886
intro 5887
dne 5888
intro 5889
mp 770 1328 1328
intro 5891
intro 5892
mp 772 1328 5893
intro 5894
dne 5895
mp 770 5890 5896
intro 5897
mp 491 1328 1328
intro 5899
intro 5900
mp 772 1328 5901
intro 5902
dne 5903
mp 491 5898 5904
intro 5905
mp 773 5906 1328
intro 5907
mp 763 1328 1328
intro 5909
intro 5910
mp 765 1328 5911
intro 5912
dne 5913
mp 763 5908 5914
intro 5915
mp 758 1328 1328
intro 5917
intro 5918
mp 765 1328 5919
intro 5920
dne 5921
mp 758 5916 5922
intro 5923
mp 766 5924 1328
intro 5925
intro 5926
gen 5927
gen 5928
gen 5929
gen 5930
mp 779 5721 5931
intro 5932
s 5740
+ 5934 1
= 5935 5740
imp 5936 89
all 5937
imp 5938 89
spec 181 741 1328
+ 5759 1
= 5941 5740
imp 5942 89
all 5943
imp 5944 89
= 5935 5759
imp 5946 89
all 5947
imp 5948 89
* 943 112
+ 5950 248
s 5951
+ 5952 1
* 943 17
+ 5954 127
= 5953 5955
imp 5956 89
all 5957
imp 5958 89
+ 5955 1
= 5960 5
imp 5961 89
all 5962
imp 5963 89
= 5953 5
imp 5965 89
all 5966
imp 5967 89
imp 5964 5968
imp 5959 5969
* 1404 127
+ 5971 685
s 5972
+ 5973 1
= 5974 17
imp 5975 89
all 5976
imp 5977 89
= 5974 5
imp 5979 89
all 5980
imp 5981 89
imp 108 5982
imp 5978 5983
all 5984
s 741
spec 125 5986 1328
spec 5985 744 5987
spec 5970 741 5988
+ 5739 735
+ 5990 1
= 5991 5759
imp 5992 89
all 5993
imp 5994 89
= 5935 5990
imp 5996 89
all 5997
imp 5998 89
+ 5950 943
= 5953 6000
imp 6001 89
all 6002
imp 6003 89
+ 6000 1
= 6005 5
imp 6006 89
all 6007
imp 6008 89
imp 6009 5968
imp 6004 6010
+ 740 733
spec 5985 6012 5987
spec 6011 744 6013
+ 5739 733
+ 6015 1
= 6016 5990
imp 6017 89
all 6018
imp 6019 89
= 5935 6015
imp 6021 89
all 6022
imp 6023 89
+ 5950 735
= 5953 6025
imp 6026 89
all 6027
imp 6028 89
+ 6025 1
= 6030 5
imp 6031 89
all 6032
imp 6033 89
imp 6034 5968
imp 6029 6035
+ 740 241
spec 5985 6037 5987
spec 6036 6012 6038
= 5986 6037
= 5934 1
imp 6041 5968
spec 110 5986 1328
spec 6042 6037 6043
= 1 6015
addS 740 112
law 6046
refl 6037
law 6048
subst 6045 6037 5986 6047 6049
mp 6040 6044 6050
mp 6024 6039 6051
+ 5739 1
= 6053 5739
imp 6054 89
all 6055
imp 6056 89
+ 5950 1
= 6058 5950
imp 6059 89
all 6060
imp 6061 89
= 1529 5
imp 6063 89
all 6064
imp 6065 89
+ 5950 5
= 6030 6067
imp 6068 89
all 6069
imp 6070 89
imp 6066 6071
imp 6062 6072
+ 5971 1
= 6074 5971
imp 6075 89
all 6076
imp 6077 89
+ 5971 17
+ 6079 1
+ 5971 5
= 6080 6081
imp 6082 89
all 6083
imp 6084 89
imp 108 6085
imp 6078 6086
all 6087
+ 3991 1
= 6089 112
imp 6090 89
all 6091
imp 6092 89
+ 3991 17
+ 6094 1
= 6095 135
imp 6096 89
all 6097
imp 6098 89
imp 108 6099
imp 6093 6100
all 6101
all 6102
spec 144 740 1328
spec 6103 740 6104
spec 6088 241 6105
spec 6073 733 6106
spec 92 740 1328
mp 6057 6107 6108
mp 739 6109 1328
mp 6020 6052 6110
mp 5999 6014 6111
+ 991 1
= 6113 5759
imp 6114 89
all 6115
imp 6116 89
= 5991 991
imp 6118 89
all 6119
imp 6120 89
= 6005 5954
imp 6122 89
all 6123
imp 6124 89
+ 5954 1
= 6126 5
imp 6127 89
all 6128
imp 6129 89
imp 6130 6009
imp 6125 6131
+ 5971 1404
+ 6133 1
= 6134 17
imp 6135 89
all 6136
imp 6137 89
= 6134 5
imp 6139 89
all 6140
imp 6141 89
imp 108 6142
imp 6138 6143
all 6144
spec 125 6012 1328
spec 6145 743 6146
spec 6132 744 6147
* 735 168
+ 6149 1
= 6150 991
imp 6151 89
all 6152
imp 6153 89
= 5991 6149
imp 6155 89
all 6156
imp 6157 89
* 943 241
= 6005 6159
imp 6160 89
all 6161
imp 6162 89
+ 6159 1
= 6164 5
imp 6165 89
all 6166
imp 6167 89
imp 6168 6009
imp 6163 6169
* 733 6
spec 6145 6171 6146
spec 6170 743 6172
= 6012 6171
= 5990 1
imp 6175 6009
spec 110 6012 1328
spec 6176 6171 6177
= 1 6149
mulS 733 5
law 6180
refl 6171
law 6182
subst 6179 6171 6012 6181 6183
mp 6174 6178 6184
mp 6158 6173 6185
= 1529 735
imp 6187 89
all 6188
imp 6189 89
= 4692 943
imp 6191 89
all 6192
imp 6193 89
= 6164 1079
imp 6195 89
all 6196
imp 6197 89
imp 3588 6198
imp 6194 6199
= 2815 1404
imp 6201 89
all 6202
imp 6203 89
* 1404 17
+ 6205 1
= 6206 1405
imp 6207 89
all 6208
imp 6209 89
imp 108 6210
imp 6204 6211
all 6212
= 2670 112
imp 6214 89
all 6215
imp 6216 89
+ 2816 1
= 6218 148
imp 6219 89
all 6220
imp 6221 89
imp 108 6222
imp 6217 6223
all 6224
all 6225
spec 157 733 1328
spec 6226 733 6227
spec 6213 6 6228
spec 6200 1 6229
spec 92 733 1328
mp 6190 6230 6231
mp 186 6232 1328
mp 6154 6186 6233
mp 6121 6148 6234
= 744 744
spec 6115 17 1328
mp 6236 6237 5873
intro 6238
mp 6117 6235 6239
mp 5995 6112 6240
mp 5949 5989 6241
= 744 741
= 5759 1
imp 6244 5964
spec 110 744 1328
spec 6245 741 6246
= 1 5740
refl 741
law 6249
subst 6248 741 248 1328 6250
subst 6244 248 741 6251 1328
mp 6243 6247 6252
mp 5945 6242 6253
mp 5939 5940 6254
intro 6255
imp 204 89
spec 731 1 1328
spec 730 5 6258
mp 6257 6259 1328
mp 186 6256 6260
intro 6261
dne 6262
intro 6263
intro 6264
intro 6265
gen 6266
gen 6267
gen 6268
gen 6269
gen 6270
gen 6271
mp 754 5933 6272
intro 6273
imp 2666 89
spec 209 5 2616
imp 477 469
spec 206 5 1328
spec 6277 1 6278
mp 200 6279 1328
mp 204 6276 6280
imp 3819 121
spec 110 5 1328
spec 6282 1 6283
subst 2666 1 5 1328 2668
mp 104 6284 6285
mp 108 1328 6286
intro 6287
mp 6275 6281 6288
intro 6289
gen 6290
gen 6291
mp 732 6274 6292
intro 6293
+ 5 283
= 6295 127
spec 5149 283 1328
* 5 243
+ 17 6298
= 6299 1
= 25 42
spec 15 5 1328
spec 6301 283 6302
subst 6300 284 127 5696 6303
mp 6296 6297 6304
intro 6305
mp 5151 1328 6306
intro 6307
gen 6308
mp 287 5688 6309
intro 6310
dne 6311
intro 6312
gen 6313
gen 6314
gen 6315
gen 6316
mp 729 6294 6317
intro 6318
= 7 127
imp 6320 89
all 6321
imp 6322 89
* 6 248
s 6324
* 6325 1
* 2302 17
s 6327
= 6326 6328
imp 6329 89
all 6330
imp 6331 89
imp 6323 6332
all 6333
imp 6334 89
all 6335
imp 204 556
imp 434 6337
all 6338
* 6 685
s 6340
* 6341 1
* 2212 17
s 6343
= 6342 6344
imp 6345 89
all 6346
imp 6347 89
imp 611 6348
all 6349
imp 6350 89
all 6351
imp 6352 89
imp 6339 6353
imp 548 6354
spec 628 17 1328
spec 6355 5 6356
mp 666 6357 1328
mp 673 6358 1328
= 5 2417
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 2416 6364
imp 6365 89
imp 869 4629
imp 854 6367
all 6368
all 6369
imp 6370 89
imp 6366 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
s 5690
* 242 248
+ 6378 17
* 6377 6379
+ 248 6380
= 6381 250
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 247 6386
imp 6387 89
* 2358 112
s 6389
* 2357 292
+ 6391 127
* 6390 6392
+ 292 6393
= 6394 693
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 691 6399
imp 6400 89
imp 700 6401
imp 684 6402
all 6403
all 6404
imp 6405 89
imp 6388 6406
imp 6407 89
s 506
* 277 127
+ 6410 5
* 6409 6411
+ 127 6412
spec 6374 6413 1328
= 25 242
imp 6415 89
all 6416
imp 6417 89
imp 121 3828
spec 175 5 1328
spec 6419 277 6420
= 128 242
imp 6422 89
all 6423
imp 6424 89
= 25 127
imp 6426 89
all 6427
imp 6428 89
= 113 248
imp 6430 89
all 6431
imp 6432 89
imp 4411 121
imp 6433 6434
= 128 17
imp 6436 89
all 6437
imp 6438 89
imp 108 807
imp 6439 6440
all 6441
spec 125 5 1328
spec 6442 112 6443
spec 6435 277 6444
mp 6429 6445 1328
+ 2170 1
= 6447 242
imp 6448 89
all 6449
imp 6450 89
= 128 2170
imp 6452 89
all 6453
imp 6454 89
* 51 248
= 4407 6456
imp 6457 89
all 6458
imp 6459 89
+ 6456 1
= 6461 5
imp 6462 89
all 6463
imp 6464 89
imp 6465 4411
imp 6460 6466
= 4419 17
imp 6468 89
all 6469
imp 6470 89
imp 108 4423
imp 6471 6472
all 6473
spec 125 112 1328
spec 6474 2147 6475
spec 6467 277 6476
= 112 2147
imp 5360 4411
spec 110 112 1328
spec 6479 2147 6480
= 1 2170
spec 56 112 1328
refl 2147
law 6484
subst 6482 2147 112 6483 6485
mp 6478 6481 6486
mp 6455 6477 6487
= 128 127
imp 6489 89
all 6490
imp 6491 89
= 216 241
imp 6493 89
all 6494
imp 6495 89
= 216 733
imp 6497 89
all 6498
imp 6499 89
= 6461 740
imp 6501 89
all 6502
imp 6503 89
imp 4411 6504
imp 6500 6505
= 216 735
imp 6507 89
all 6508
imp 6509 89
+ 2185 1
= 6511 991
imp 6512 89
all 6513
imp 6514 89
imp 108 6515
imp 6510 6516
all 6517
= 6511 148
imp 6519 89
all 6520
imp 6521 89
imp 108 6522
imp 666 6523
all 6524
all 6525
spec 157 51 1328
spec 6526 168 6527
spec 6518 112 6528
spec 6506 112 6529
spec 220 17 1328
mp 6496 6530 6531
spec 92 112 1328
mp 6492 6532 6533
mp 6451 6488 6534
mp 6425 6446 6535
mp 6418 6421 6536
mp 247 1328 6537
* 1 6411
+ 6539 127
* 6540 278
+ 6541 5
= 6413 6542
spec 6383 6540 1328
s 643
* 6545 6379
+ 248 6546
* 1 6379
+ 6548 248
* 6549 243
+ 6550 17
= 6547 6551
s 5564
* 2301 685
+ 6554 5
* 6553 6555
+ 685 6556
* 1 6555
+ 6558 685
* 6559 2302
+ 6560 5
= 6557 6561
all 6562
s 5583
* 2357 17
+ 6565 5
* 6564 6566
+ 17 6567
* 1 6566
+ 6569 17
* 6570 2358
+ 6571 5
= 6568 6572
all 6573
all 6574
spec 641 277 1328
spec 6575 127 6576
spec 6563 5 6577
spec 6552 1 6578
mp 6543 6544 6579
intro 6580
mp 6385 6538 6581
intro 6582
mp 6388 1328 6583
= 5630 6393
imp 6585 89
all 6586
imp 6587 89
* 2257 1
= 6589 5
imp 6590 89
all 6591
imp 6592 89
= 2716 2263
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
imp 2261 6598
imp 6599 89
imp 6593 6600
imp 2270 6601
+ 6554 112
* 6328 6603
= 169 4177
imp 6605 89
all 6606
imp 6607 89
+ 4182 17
= 893 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6608 6614
imp 6615 89
* 4177 1
= 6617 5
imp 6618 89
all 6619
imp 6620 89
+ 893 5
= 6622 6609
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6608 6627
imp 6628 89
imp 6621 6629
imp 6616 6630
all 6631
= 169 4762
imp 6633 89
all 6634
imp 6635 89
+ 4767 17
= 272 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6636 6642
imp 6643 89
* 4762 1
= 6645 5
imp 6646 89
all 6647
imp 6648 89
+ 272 5
= 6650 6637
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6636 6655
imp 6656 89
imp 6649 6657
imp 6644 6658
all 6659
all 6660
= 1018 250
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 247 6666
imp 6667 89
+ 1018 5
= 6669 250
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 247 6674
imp 6675 89
imp 647 6676
imp 6668 6677
all 6678
all 6679
all 6680
spec 661 685 1328
spec 6681 248 6682
spec 6661 5 6683
spec 6632 1 6684
spec 6602 6604 6685
mp 700 6686 1328
= 5630 6390
imp 6688 89
all 6689
imp 6690 89
* 943 292
s 6692
* 6693 127
s 6694
= 6589 6695
imp 6696 89
all 6697
imp 6698 89
* 6695 5
= 6589 6700
imp 6701 89
all 6702
imp 6703 89
imp 6699 6704
= 6617 17
imp 6706 89
all 6707
imp 6708 89
= 6617 69
imp 6710 89
all 6711
imp 6712 89
imp 6709 6713
all 6714
spec 454 6325 1328
spec 6715 6328 6716
spec 6705 6603 6717
* 6 292
s 6719
* 6720 1
= 6721 6695
imp 6722 89
all 6723
imp 6724 89
imp 1009 6725
spec 6726 5 1328
mp 684 6727 1328
mp 6691 6718 6728
mp 6588 6687 6729
intro 6730
intro 6731
gen 6732
gen 6733
mp 6405 6584 6734
intro 6735
mp 6408 6414 6736
intro 6737
mp 6376 1328 6738
intro 6739
gen 6740
mp 6336 6359 6741
intro 6742
dne 6743
intro 6744
intro 6745
intro 6746
gen 6747
gen 6748
gen 6749
gen 6750
mp 724 6319 6751
intro 6752
mp 247 1328 1328
intro 6754
intro 6755
mp 256 1328 6756
intro 6757
dne 6758
mp 247 1328 6759
mp 254 1328 1328
intro 6761
intro 6762
mp 256 1328 6763
intro 6764
dne 6765
+ 685 17
= 6767 2417
imp 6768 89
all 6769
imp 6770 89
= 5564 17
imp 6772 89
all 6773
+ 292 112
+ 2363 127
= 6775 6776
imp 6777 89
all 6778
imp 6779 89
* 8 2302
+ 6781 112
= 6767 6782
spec 6778 8 1328
* 18 2358
+ 6785 127
= 4683 6786
* 5 2302
+ 6788 112
refl 685
law 6790
subst 2209 685 6789 1328 6791
* 17 2358
+ 6793 127
+ 6794 1
= 6795 6786
= 1 112
* 2358 5
= 1 6798
refl 5564
law 6800
subst 6799 5564 17 1328 6801
refl 17
law 6803
subst 6797 17 5564 6802 6804
+ 6794 6798
= 6806 1
* 127 248
* 1 6808
* 1 248
* 5 6808
+ 395 112
+ 6811 6812
+ 5 6813
+ 6810 6814
+ 6809 6815
+ 1 6816
= 1 6786
= 6786 1
+ 6811 395
+ 5 6820
+ 6810 6821
+ 6809 6822
+ 1 6823
+ 6824 112
* 248 685
* 5 6826
* 17 6826
* 17 685
+ 6828 6829
+ 17 6830
+ 3083 6831
+ 6827 6832
+ 5 6833
+ 6834 127
= 6835 1
+ 6823 112
+ 1 6837
+ 6833 127
+ 5 6839
= 6840 8
= 6839 1
+ 6822 112
+ 6809 6843
+ 6832 127
+ 6827 6845
+ 6827 1
= 6846 6847
= 6845 1
+ 6821 112
+ 6810 6850
+ 6831 127
+ 3083 6852
+ 3083 1
= 6853 6854
= 6852 1
+ 6820 112
+ 5 6857
+ 6830 127
+ 17 6859
= 6860 25
+ 6830 1
+ 6829 1
+ 6828 6863
= 6862 6864
* 685 292
* 112 6866
+ 6867 5
+ 6868 1
+ 6867 8
= 6869 6870
all 6871
spec 23 6811 1328
spec 6872 395 6873
spec 6865 112 6874
refl 6858
law 6876
subst 6861 6857 6813 6875 6877
+ 6831 1
+ 17 6862
= 6879 6880
+ 112 8
= 159 6882
all 6883
spec 23 5 1328
spec 6884 6820 6885
spec 6881 112 6886
subst 6856 6858 6814 6878 6887
refl 6851
law 6889
subst 6855 6850 6814 6888 6890
+ 6832 1
+ 3083 6879
= 6892 6893
* 17 292
+ 6895 5
+ 6896 1
+ 6895 8
= 6897 6898
all 6899
spec 23 6810 1328
spec 6900 6821 6901
spec 6894 112 6902
subst 6849 6851 6815 6891 6903
refl 6844
law 6905
subst 6848 6843 6815 6904 6906
+ 6833 1
+ 6827 6892
= 6908 6909
* 17 6866
+ 6911 5
+ 6912 1
+ 6911 8
= 6913 6914
all 6915
spec 23 6809 1328
spec 6916 6822 6917
spec 6910 112 6918
subst 6842 6844 6816 6907 6919
refl 6838
law 6921
subst 6841 6837 6816 6920 6922
+ 6834 1
+ 5 6908
= 6924 6925
spec 23 1 1328
spec 22 6823 6927
spec 6926 112 6928
subst 6836 6838 6817 6923 6929
= 6786 5727
= 6785 1
+ 6808 248
+ 51 6933
* 13 6934
+ 5 17
+ 6826 685
+ 51 6937
* 6936 6938
= 6939 1
+ 6809 6810
+ 1 6941
+ 6942 6821
+ 6827 3083
+ 5 6944
+ 6945 6831
= 6946 1
+ 6941 6821
+ 1 6948
+ 6944 6831
+ 5 6950
= 6951 8
+ 6944 1
+ 6827 6854
= 6953 6954
spec 6916 6810 6917
spec 6955 6821 6956
refl 6949
law 6958
subst 6952 6948 6823 6957 6959
+ 6945 1
+ 5 6953
= 6961 6962
spec 22 6941 6927
spec 6963 6821 6964
subst 6947 6949 6824 6960 6965
* 1 6934
* 5 6934
+ 6967 6968
* 5 6938
* 17 6938
+ 6970 6971
= 6972 1
+ 6942 6968
+ 6945 6971
= 6975 6961
= 6971 1
* 5 51
* 5 6933
+ 6978 6979
* 17 51
* 17 6937
+ 6981 6982
= 6983 1
+ 5 6979
+ 17 6982
= 6986 25
+ 6826 1
* 17 6988
+ 6828 70
= 6989 6990
* 112 8
+ 148 443
= 6992 6993
all 6994
spec 74 5 1328
spec 6995 6808 6996
spec 6991 248 6997
refl 6985
law 6999
subst 6987 6979 6820 6998 7000
+ 1 6982
= 6983 7002
spec 53 5 1328
refl 6980
law 7005
subst 7003 6978 5 7004 7006
subst 6984 6985 6821 7001 7007
* 17 216
+ 6981 70
= 7009 7010
spec 6995 51 6996
spec 7011 6933 7012
subst 6977 6980 6821 7008 7013
refl 6974
law 7015
subst 6976 6968 6821 7014 7016
+ 1 6971
= 6972 7018
= 6970 1
* 1 6933
+ 52 7021
* 5 6937
+ 6978 7023
= 7024 1
+ 1 7021
+ 5 7023
= 7027 8
* 5 6988
+ 6827 59
= 7029 7030
spec 74 1 1328
spec 73 6808 7032
spec 7031 248 7033
refl 7026
law 7035
subst 7028 7021 6941 7034 7036
+ 1 7023
= 7024 7038
spec 53 1 1328
refl 7022
law 7041
subst 7039 52 1 7040 7042
subst 7025 7026 6942 7037 7043
* 5 216
+ 6978 59
= 7045 7046
spec 73 51 7032
spec 7047 6933 7048
subst 7020 7022 6942 7044 7049
refl 6969
law 7051
subst 7019 6967 6942 7050 7052
subst 6973 6974 6943 7017 7053
* 6936 1
+ 59 70
= 7055 7056
spec 80 1 1328
spec 79 5 7058
spec 7057 6934 7059
subst 6940 6969 6943 7054 7060
subst 6940 6943 6824 6966 7061
* 13 2302
* 6936 2358
= 7064 7055
= 2358 1
+ 6933 51
+ 6937 51
= 7068 1
+ 51 248
+ 6808 7070
+ 6826 216
+ 51 6988
= 7072 7073
+ 6866 8
+ 6866 1
+ 5 7076
= 7075 7077
all 7078
spec 34 6808 1328
spec 7079 51 7080
spec 7074 248 7081
+ 248 51
+ 6808 7083
+ 685 51
+ 6826 7085
= 7086 6988
+ 1 685
= 4419 7088
spec 15 248 1328
spec 7089 51 7090
refl 7084
law 7092
subst 7087 7083 7070 7091 7093
+ 6937 1
+ 6826 4419
= 7095 7096
+ 6866 5
+ 7098 1
= 7099 7075
all 7100
spec 23 6808 1328
spec 7101 248 7102
spec 7097 51 7103
subst 7069 7084 7071 7094 7104
subst 7069 7071 6934 7082 7105
s 6933
= 1 7068
+ 6933 0
s 7109
+ 6937 0
s 7111
= 7112 193
add0 6933
law 7114
refl 7110
law 7116
subst 7113 7109 6933 7115 7117
addS 6933 0
law 7119
subst 7069 7110 7107 7118 7120
refl 7067
law 7122
subst 7108 7067 7107 7121 7123
= 2358 193
= 2357 1
+ 51 127
* 7127 248
* 7070 685
= 7129 1
+ 248 6808
spec 7089 6808 7090
+ 6456 6808
* 51 685
+ 7134 6826
+ 1 6826
= 7135 7136
spec 56 248 1328
refl 7133
law 7139
subst 7137 6456 248 7138 7140
* 7070 1
* 248 1
+ 55 7143
= 7142 7144
+ 51 5
* 7146 1
+ 55 59
= 7147 7148
all 7149
spec 80 51 1328
spec 7150 127 7151
spec 7145 248 7152
subst 7130 7133 7131 7141 7153
subst 7130 7131 6933 7132 7154
* 1 685
= 2357 7156
= 735 1
+ 127 51
= 4407 5731
spec 15 127 1328
spec 7160 51 7161
= 1 7083
= 7083 1
+ 127 0
s 7165
+ 248 0
s 7167
= 7168 193
add0 127
law 7170
refl 7166
law 7172
subst 7169 7165 127 7171 7173
addS 127 0
law 7175
subst 7164 7166 733 7174 7176
refl 7159
law 7178
subst 7163 7159 733 7177 7179
subst 7158 7159 7127 7162 7180
refl 2301
law 7182
subst 7157 733 7127 7181 7183
subst 7126 7128 6933 7155 7184
refl 2302
law 7186
subst 7125 2301 6933 7185 7187
subst 7066 7107 7067 7124 7188
subst 7066 7067 6934 7106 7189
refl 7063
law 7191
subst 7065 2302 6934 7190 7192
= 6785 2363
spec 6301 1 6302
refl 6781
law 7196
subst 7194 8 13 7195 7197
subst 6932 7063 6935 7193 7198
subst 6932 6935 6824 7062 7199
refl 6782
law 7201
subst 6931 6781 6824 7200 7202
subst 6819 6825 6817 6930 7203
subst 6818 6782 6817 7204 7202
+ 6814 6942
+ 6829 127
+ 6828 7207
+ 17 7208
+ 7209 6945
= 7210 1
+ 6810 6813
+ 6809 7212
+ 1 7213
+ 5 7214
+ 3083 7208
+ 6827 7216
+ 5 7217
+ 17 7218
= 7219 1
+ 5 7213
+ 1 7221
+ 17 7217
+ 5 7223
= 7224 8
= 7223 1
+ 5 7212
+ 6809 7227
+ 17 7216
+ 6827 7229
= 7230 6847
+ 17 6854
+ 3083 25
= 7232 7233
+ 5 113
= 6882 7235
all 7236
spec 34 5 1328
spec 7237 6810 7238
spec 7234 6813 7239
refl 7228
law 7241
subst 7231 7227 6815 7240 7242
+ 17 6847
+ 6827 25
= 7244 7245
spec 7237 6809 7238
spec 7246 7212 7247
subst 7226 7228 6816 7243 7248
refl 7222
law 7250
subst 7225 7221 6816 7249 7251
spec 7237 1 7238
spec 32 7213 7253
subst 7220 7222 6817 7252 7254
+ 6813 6942
+ 5 7256
+ 7208 6945
+ 17 7258
= 7259 25
= 7258 1
+ 6810 6812
+ 6809 7262
+ 1 7263
+ 6811 7264
+ 3083 7207
+ 6827 7266
+ 5 7267
+ 6828 7268
= 7269 1
+ 6811 7263
+ 1 7271
+ 6828 7267
+ 5 7273
= 7274 8
= 7273 1
+ 6811 7262
+ 6809 7277
+ 6828 7266
+ 6827 7279
= 7280 6847
+ 6828 6854
+ 6828 1
+ 3083 7283
= 7282 7284
+ 6867 1
+ 5 7286
= 6870 7287
all 7288
spec 34 6811 1328
spec 7289 6810 7290
spec 7285 6812 7291
refl 7278
law 7293
subst 7281 7277 7212 7292 7294
+ 6828 6847
+ 6827 7283
= 7296 7297
spec 7289 6809 7290
spec 7298 7262 7299
subst 7276 7278 7213 7295 7300
refl 7272
law 7302
subst 7275 7271 7213 7301 7303
+ 6828 8
+ 5 7283
= 7305 7306
spec 7289 1 7290
spec 7307 7263 7308
subst 7270 7272 7214 7304 7309
+ 6812 6942
+ 6811 7311
+ 7207 6945
+ 6828 7313
= 7314 7283
= 7313 1
+ 6810 112
+ 6809 7317
+ 1 7318
+ 395 7319
+ 3083 127
+ 6827 7321
+ 5 7322
+ 6829 7323
= 7324 1
+ 395 7318
+ 1 7326
+ 6829 7322
+ 5 7328
= 7329 8
= 7328 1
+ 395 7317
+ 6809 7332
+ 6829 7321
+ 6827 7334
= 7335 6847
+ 6829 6854
+ 3083 6863
= 7337 7338
+ 3223 8
+ 3223 1
+ 5 7341
= 7340 7342
all 7343
spec 34 395 1328
spec 7344 6810 7345
spec 7339 112 7346
refl 7333
law 7348
subst 7336 7332 7262 7347 7349
+ 6829 6847
+ 6827 6863
= 7351 7352
spec 7344 6809 7345
spec 7353 7317 7354
subst 7331 7333 7263 7350 7355
refl 7327
law 7357
subst 7330 7326 7263 7356 7358
+ 6829 8
+ 5 6863
= 7360 7361
spec 7344 1 7345
spec 7362 7318 7363
subst 7325 7327 7264 7359 7364
+ 112 6942
+ 395 7366
+ 127 6945
+ 6829 7368
= 7369 6863
= 7368 1
+ 112 6941
+ 1 7372
+ 127 6944
+ 5 7374
= 7375 8
= 7374 1
+ 112 6810
+ 6809 7378
+ 127 3083
+ 6827 7380
= 7381 6847
= 128 5727
spec 15 112 1328
spec 7383 6810 7384
refl 7379
law 7386
subst 7382 7378 7317 7385 7387
+ 127 6847
+ 6827 128
= 7389 7390
+ 248 8
+ 5 4407
= 7392 7393
all 7394
spec 34 112 1328
spec 7395 6809 7396
spec 7391 6810 7397
subst 7377 7379 7318 7388 7398
refl 7373
law 7400
subst 7376 7372 7318 7399 7401
+ 127 8
+ 5 128
= 7403 7404
spec 7395 1 7396
spec 7405 6941 7406
subst 7371 7373 7319 7402 7407
refl 7367
law 7409
subst 7370 7366 7319 7408 7410
+ 7207 1
+ 6829 128
= 7412 7413
+ 3223 5
+ 7415 1
= 7416 7340
all 7417
spec 23 395 1328
spec 7418 112 7419
spec 7414 6942 7420
subst 7316 7367 7320 7411 7421
subst 7316 7320 7264 7365 7422
refl 7312
law 7424
subst 7315 7311 7264 7423 7425
+ 7208 1
+ 6828 7412
= 7427 7428
spec 6872 6812 6873
spec 7429 6942 7430
subst 7261 7312 7265 7426 7431
subst 7261 7265 7214 7310 7432
refl 7257
law 7434
subst 7260 7256 7214 7433 7435
+ 7209 1
+ 17 7427
= 7437 7438
spec 6884 6813 6885
spec 7439 6942 7440
subst 7211 7257 7215 7436 7441
subst 7211 7215 6817 7255 7442
+ 6814 5564
+ 7209 6798
= 7445 7437
= 6798 1
* 6934 1
* 6938 5
= 7449 1
* 6933 1
+ 55 7451
* 6937 5
+ 222 7453
= 7454 1
+ 1 7451
+ 5 7453
= 7457 8
= 7453 1
* 6808 1
+ 7460 7143
* 6826 5
* 685 5
+ 7462 7463
= 7464 1
+ 6809 7143
+ 6827 7463
= 7467 6847
* 685 1
= 7469 7156
spec 66 248 1328
spec 7470 1 7471
refl 7466
law 7473
subst 7468 7143 6810 7472 7474
+ 1 7463
= 7464 7476
= 7462 1
* 127 6810
* 248 3083
= 7480 1
* 1 127
* 7482 248
* 395 1
* 5 7143
= 7484 7485
spec 86 1 1328
spec 85 127 7487
spec 7486 248 7488
* 127 1
* 7490 248
* 248 5
* 7492 685
= 7493 7156
= 7143 6810
spec 66 127 1328
spec 7495 1 7496
refl 7491
law 7498
subst 7494 7490 7482 7497 7499
= 1 7493
* 7492 1
* 248 59
= 7502 7503
* 7463 1
* 685 59
= 7505 7506
all 7507
spec 86 127 1328
spec 7508 1 7509
spec 7504 248 7510
subst 7501 7491 7479 7511 7499
subst 7481 7491 7483 7500 7512
subst 7481 7483 6809 7489 7513
* 127 7143
* 248 7463
= 7516 7143
refl 7515
law 7518
subst 7517 7143 6810 7472 7519
* 6826 1
* 248 7469
= 7521 7522
spec 7508 248 7509
spec 7523 1 7524
subst 7478 7515 7479 7520 7525
subst 7478 7479 6809 7514 7526
refl 7461
law 7528
subst 7477 7460 6809 7527 7529
subst 7465 7466 6941 7475 7530
* 6937 1
+ 7521 7469
= 7532 7533
* 7098 1
* 6866 1
+ 7536 59
= 7535 7537
all 7538
spec 80 6808 1328
spec 7539 248 7540
spec 7534 1 7541
subst 7459 7461 6941 7531 7542
refl 7456
law 7544
subst 7458 7451 6941 7543 7545
+ 1 7453
= 7454 7547
spec 56 1 1328
refl 7452
law 7550
subst 7548 55 1 7549 7551
subst 7455 7456 6942 7546 7552
* 6938 1
+ 55 7532
= 7554 7555
spec 7150 6933 7151
spec 7556 1 7557
subst 7450 7452 6942 7553 7558
= 6798 64
subst 7560 2302 6934 7190 6801
subst 7447 7448 6942 7559 7561
refl 7444
law 7563
subst 7446 5564 6942 7562 7564
+ 1 6798
= 6806 7566
= 6794 1
= 6794 5727
= 6793 1
= 6793 70
refl 6788
law 7572
subst 7571 2302 6934 7190 7573
subst 7570 6968 6821 7014 7574
refl 6789
law 7576
subst 7569 6788 6821 7575 7577
subst 7568 6850 6814 6888 7578
+ 6789 5564
refl 7580
law 7581
subst 7567 6789 6814 7579 7582
subst 6807 7444 7206 7565 7583
subst 6807 7206 6817 7443 7584
subst 6807 6817 6782 7205 7585
subst 6796 5564 17 6805 7586
subst 6787 6789 685 6792 7587
mp 6783 6784 7588
intro 7589
mp 6780 1328 7590
intro 7591
gen 7592
mp 6774 1328 7593
intro 7594
dne 7595
mp 6771 1328 7596
intro 7597
gen 7598
mp 253 6766 7599
intro 7600
dne 7601
mp 652 6760 7602
intro 7603
intro 7604
intro 7605
gen 7606
gen 7607
gen 7608
gen 7609
gen 7610
mp 662 6753 7611
intro 7612
* 127 112
+ 7614 17
* 837 7615
+ 112 7616
= 7617 1
* 5 112
* 1 7619
* 17 112
* 1 7621
* 112 112
* 17 7623
* 1 7624
+ 17 7621
+ 5 7626
+ 7625 7627
+ 7622 7628
+ 7620 7629
+ 64 7630
* 5 7615
+ 7632 112
* 7633 733
+ 7634 17
= 1 7635
= 7635 1
+ 7625 7626
+ 7622 7638
+ 7620 7639
+ 64 7640
+ 7641 5
* 5 17
* 5 3366
* 112 127
* 5 7645
* 127 127
* 112 7647
* 5 7648
+ 112 7645
+ 7649 7650
+ 7646 7651
+ 7644 7652
+ 7643 7653
+ 7654 17
= 7655 1
+ 7640 5
+ 64 7657
+ 7653 17
+ 7643 7659
+ 7643 1
= 7660 7661
= 7659 1
+ 7639 5
+ 7620 7664
+ 7652 17
+ 7644 7666
+ 7644 1
= 7667 7668
= 7666 1
+ 7638 5
+ 7622 7671
+ 7651 17
+ 7646 7673
+ 7646 1
= 7674 7675
= 7673 1
+ 7626 5
+ 7625 7678
+ 7650 17
+ 7649 7680
+ 7649 1
= 7681 7682
= 7680 1
+ 5 7621
+ 17 7685
+ 112 25
+ 17 113
= 7687 7688
all 7405
spec 34 17 1328
spec 7690 5 7691
spec 7689 7621 7692
+ 7621 5
+ 17 7694
+ 7645 17
+ 112 7696
= 7697 113
+ 7645 1
+ 1 7645
= 7699 7700
spec 15 7621 1328
spec 7701 5 7702
refl 7695
law 7704
subst 7698 7694 7685 7703 7705
+ 7650 1
+ 112 7699
= 7707 7708
+ 4497 1
= 7710 7403
all 7711
spec 23 17 1328
spec 7712 7621 7713
spec 7709 5 7714
subst 7684 7695 7686 7706 7715
subst 7684 7686 7627 7693 7716
refl 7679
law 7718
subst 7683 7678 7627 7717 7719
+ 7651 1
+ 7649 7707
= 7721 7722
* 248 248
* 127 7724
* 17 7725
+ 7726 5
+ 7727 1
+ 7726 8
= 7728 7729
all 7730
spec 23 7625 1328
spec 7731 7626 7732
spec 7723 5 7733
subst 7677 7679 7628 7720 7734
refl 7672
law 7736
subst 7676 7671 7628 7735 7737
+ 7652 1
+ 7646 7721
= 7739 7740
* 17 6808
+ 7742 5
+ 7743 1
+ 7742 8
= 7744 7745
all 7746
spec 23 7622 1328
spec 7747 7638 7748
spec 7741 5 7749
subst 7670 7672 7629 7738 7750
refl 7665
law 7752
subst 7669 7664 7629 7751 7753
+ 7653 1
+ 7644 7739
= 7755 7756
* 17 951
+ 7758 5
+ 7759 1
+ 7758 8
= 7760 7761
all 7762
spec 23 7620 1328
spec 7763 7639 7764
spec 7757 5 7765
subst 7663 7665 7630 7754 7766
refl 7658
law 7768
subst 7662 7657 7630 7767 7769
+ 7654 1
+ 7643 7755
= 7771 7772
+ 7694 1
+ 7621 8
= 7774 7775
all 7776
spec 23 64 1328
spec 7777 7640 7778
spec 7773 5 7779
subst 7656 7658 7631 7770 7780
= 7635 42
= 7634 1
+ 7622 17
+ 64 7784
+ 51 112
* 7785 7786
+ 7646 112
+ 7643 7788
* 7789 7127
= 7790 1
+ 64 7620
+ 7792 7639
+ 7643 7644
+ 7794 1
+ 7643 7668
= 7795 7796
spec 7777 7620 7778
spec 7797 7639 7798
* 64 7786
* 7784 7786
+ 7800 7801
* 7643 7127
* 7788 7127
+ 7803 7804
= 7805 1
+ 7792 7801
+ 7794 7804
= 7808 7795
= 7804 1
+ 7622 7625
+ 7811 7626
+ 7646 7649
+ 7813 1
+ 7646 7682
= 7814 7815
spec 7747 7625 7748
spec 7816 7626 7817
* 7622 7786
* 17 7786
+ 7819 7820
* 7646 7127
* 112 7127
+ 7822 7823
= 7824 1
+ 7811 7820
+ 7813 7823
= 7827 7814
= 7823 1
+ 6981 7621
* 112 51
+ 7831 7645
= 7832 7700
spec 53 17 1328
refl 7830
law 7835
subst 7833 6981 17 7834 7836
* 112 216
+ 7831 443
= 7838 7839
* 127 8
* 127 5
+ 7842 7490
= 7841 7843
all 7844
spec 74 17 1328
spec 7845 51 7846
spec 7840 112 7847
subst 7829 7830 7626 7837 7848
refl 7826
law 7850
subst 7828 7820 7626 7849 7851
+ 1 7823
= 7824 7853
= 7822 1
* 7622 51
* 7622 112
+ 7856 7857
* 7646 51
* 7646 127
+ 7859 7860
= 7861 1
+ 7622 7857
+ 7646 7860
= 7864 7675
= 7860 1
* 7621 112
* 1 7867
* 7645 127
* 5 7869
= 7870 59
* 7645 1
* 112 7490
= 7872 7873
* 7842 1
* 127 59
= 7875 7876
all 7877
spec 86 17 1328
spec 7878 112 7879
spec 7874 112 7880
refl 7868
law 7882
subst 7871 7867 7624 7881 7883
* 7646 1
* 5 7872
= 7885 7886
spec 85 7621 7487
spec 7887 112 7888
subst 7866 7868 7625 7884 7889
refl 7863
law 7891
subst 7865 7857 7625 7890 7892
+ 1 7860
= 7861 7894
spec 53 7622 1328
refl 7858
law 7897
subst 7895 7856 7622 7896 7898
subst 7862 7863 7811 7893 7899
* 7646 216
+ 7859 7885
= 7901 7902
* 7742 8
* 7742 5
* 7742 1
+ 7905 7906
= 7904 7907
all 7908
spec 74 7622 1328
spec 7909 51 7910
spec 7903 112 7911
subst 7855 7858 7811 7900 7912
refl 7821
law 7914
subst 7854 7819 7811 7913 7915
subst 7825 7826 7812 7852 7916
* 7788 1
+ 7885 443
= 7918 7919
* 7743 1
+ 7906 59
= 7921 7922
all 7923
spec 80 7622 1328
spec 7924 17 7925
spec 7920 7786 7926
subst 7810 7821 7812 7917 7927
subst 7810 7812 7639 7818 7928
refl 7807
law 7930
subst 7809 7801 7639 7929 7931
+ 1 7804
= 7805 7933
= 7803 1
* 64 51
* 64 112
+ 7936 7937
* 7643 51
* 7643 127
+ 7939 7940
= 7941 1
+ 64 7937
+ 7643 7940
= 7944 7661
* 7643 1
* 5 70
= 7946 7947
spec 85 5 7487
spec 7948 112 7949
refl 7943
law 7951
subst 7945 7937 7620 7950 7952
+ 1 7940
= 7941 7954
spec 53 64 1328
refl 7938
law 7957
subst 7955 7936 64 7956 7958
subst 7942 7943 7792 7953 7959
* 7643 216
+ 7939 7946
= 7961 7962
* 7621 8
* 7621 5
* 7621 1
+ 7965 7966
= 7964 7967
all 7968
spec 74 64 1328
spec 7969 51 7970
spec 7963 112 7971
subst 7935 7938 7792 7960 7972
refl 7802
law 7974
subst 7934 7800 7792 7973 7975
subst 7806 7807 7793 7932 7976
* 7789 1
+ 7946 7918
= 7978 7979
* 7694 1
+ 7966 59
= 7981 7982
all 7983
spec 80 64 1328
spec 7984 7784 7985
spec 7980 7786 7986
subst 7791 7802 7793 7977 7987
subst 7791 7793 7641 7799 7988
* 7785 241
* 7789 733
= 7991 7978
= 733 1
+ 112 51
spec 7383 51 7384
= 1 7159
= 7159 1
+ 112 0
s 7998
= 7166 193
add0 112
law 8001
refl 7999
law 8003
subst 8000 7998 112 8002 8004
addS 112 0
law 8006
subst 7997 7999 241 8005 8007
refl 7994
law 8009
subst 7996 7994 241 8008 8010
subst 7993 7994 7786 7995 8011
refl 7990
law 8013
subst 7992 241 7786 8012 8014
* 1 733
= 7634 8016
= 7633 1
+ 64 7622
+ 8019 17
+ 7643 7646
+ 8021 1
+ 7643 7675
= 8022 8023
spec 7777 7622 7778
spec 8024 17 8025
= 7633 4683
= 7632 1
* 1 7685
* 5 25
+ 7643 59
= 8030 8031
spec 73 5 7032
spec 8032 7621 8033
= 7632 59
= 7615 1
= 7615 42
= 7490 7482
spec 66 112 1328
spec 8038 17 8039
refl 631
law 8041
subst 8037 537 7621 8040 8042
subst 8036 7694 7685 7703 8043
refl 634
law 8045
subst 8035 631 7685 8044 8046
subst 8028 8029 8019 8034 8047
refl 635
law 8049
subst 8027 634 8019 8048 8050
subst 8018 8020 7785 8026 8051
refl 636
law 8053
subst 8017 635 7785 8052 8054
subst 7783 7990 7787 8015 8055
subst 7783 7787 7641 7989 8056
refl 637
law 8058
subst 7782 636 7641 8057 8059
subst 7637 7642 7631 7781 8060
subst 7636 637 7631 8061 8059
+ 7625 7685
+ 7622 8063
+ 7620 8064
+ 64 8065
+ 17 8066
+ 17 7645
+ 7649 8068
+ 7646 8069
+ 7644 8070
+ 7643 8071
+ 112 8072
= 8073 1
+ 17 8065
+ 64 8075
+ 112 8071
+ 7643 8077
= 8078 7661
= 8077 1
+ 17 8064
+ 7620 8081
+ 112 8070
+ 7644 8083
= 8084 7668
= 8083 1
+ 17 8063
+ 7622 8087
+ 112 8069
+ 7646 8089
= 8090 7675
= 8089 1
+ 7625 7686
+ 112 8068
+ 7649 8094
= 8095 7682
refl 8093
law 8097
subst 8096 7686 7627 7693 8098
+ 112 7682
+ 7649 113
= 8100 8101
spec 7690 7625 7691
spec 8102 7685 8103
subst 8092 8093 7628 8099 8104
refl 8088
law 8106
subst 8091 8087 7628 8105 8107
+ 112 7675
+ 7646 113
= 8109 8110
spec 7690 7622 7691
spec 8111 8063 8112
subst 8086 8088 7629 8108 8113
refl 8082
law 8115
subst 8085 8081 7629 8114 8116
+ 112 7668
+ 7644 113
= 8118 8119
spec 7690 7620 7691
spec 8120 8064 8121
subst 8080 8082 7630 8117 8122
refl 8076
law 8124
subst 8079 8075 7630 8123 8125
+ 112 7661
+ 7643 113
= 8127 8128
spec 7690 64 7691
spec 8129 8065 8130
subst 8074 8076 7631 8126 8131
= 7617 113
= 7616 1
* 1 112
+ 1 8135
+ 51 8136
* 8137 7685
* 5 127
+ 5 8139
+ 51 8140
* 8141 8068
= 8142 1
+ 7620 7811
+ 64 8144
+ 7685 8145
+ 7644 7813
+ 7643 8147
+ 8068 8148
= 8149 1
+ 7625 7621
+ 7622 8151
+ 7620 8152
+ 64 8153
+ 5 8154
+ 7649 7645
+ 7646 8156
+ 7644 8157
+ 7643 8158
+ 17 8159
= 8160 1
+ 5 8153
+ 64 8162
+ 17 8158
+ 7643 8164
= 8165 7661
= 8164 1
+ 5 8152
+ 7620 8168
+ 17 8157
+ 7644 8170
= 8171 7668
= 8170 1
+ 5 8151
+ 7622 8174
+ 17 8156
+ 7646 8176
= 8177 7675
+ 17 7682
+ 7649 25
= 8179 8180
spec 7237 7625 7238
spec 8181 7621 8182
refl 8175
law 8184
subst 8178 8174 8063 8183 8185
+ 17 7675
+ 7646 25
= 8187 8188
spec 7237 7622 7238
spec 8189 8151 8190
subst 8173 8175 8064 8186 8191
refl 8169
law 8193
subst 8172 8168 8064 8192 8194
+ 17 7668
+ 7644 25
= 8196 8197
spec 7237 7620 7238
spec 8198 8152 8199
subst 8167 8169 8065 8195 8200
refl 8163
law 8202
subst 8166 8162 8065 8201 8203
+ 17 7661
+ 7643 25
= 8205 8206
spec 7237 64 7238
spec 8207 8153 8208
subst 8161 8163 8066 8204 8209
+ 7621 8145
+ 5 8211
+ 7645 8148
+ 17 8213
= 8214 25
= 8213 1
+ 7621 8144
+ 64 8217
+ 7645 8147
+ 7643 8219
= 8220 7661
= 8219 1
+ 7621 7811
+ 7620 8223
+ 7645 7813
+ 7644 8225
= 8226 7668
= 8225 1
+ 7621 7625
+ 7622 8229
+ 7645 7649
+ 7646 8231
= 8232 7675
spec 7701 7625 7702
refl 8230
law 8235
subst 8233 8229 8151 8234 8236
+ 7645 7675
+ 7646 7699
= 8238 8239
+ 6808 8
+ 6808 1
+ 5 8242
= 8241 8243
all 8244
spec 34 7621 1328
spec 8245 7622 8246
spec 8240 7625 8247
subst 8228 8230 8152 8237 8248
refl 8224
law 8250
subst 8227 8223 8152 8249 8251
+ 7645 7668
+ 7644 7699
= 8253 8254
spec 8245 7620 8246
spec 8255 7811 8256
subst 8222 8224 8153 8252 8257
refl 8218
law 8259
subst 8221 8217 8153 8258 8260
+ 7645 7661
+ 7643 7699
= 8262 8263
spec 8245 64 8246
spec 8264 8144 8265
subst 8216 8218 8154 8261 8266
refl 8212
law 8268
subst 8215 8211 8154 8267 8269
+ 8068 1
+ 17 7699
= 8271 8272
spec 6884 7621 6885
spec 8273 8145 8274
subst 8150 8212 8155 8270 8275
subst 8150 8155 8066 8210 8276
* 51 7685
* 8136 7685
+ 8278 8279
* 51 8068
* 8140 8068
+ 8281 8282
= 8283 1
+ 7685 8279
+ 8068 8282
= 8286 8271
= 8282 1
+ 7620 7625
+ 8019 8289
+ 7644 7649
+ 8021 8291
= 8292 1
+ 7622 8289
+ 64 8294
+ 7646 8291
+ 7643 8296
= 8297 7661
+ 7646 7668
+ 7644 7675
= 8299 8300
+ 7742 1
+ 5 8302
= 7745 8303
all 8304
spec 34 7622 1328
spec 8305 7620 8306
spec 8301 7625 8307
refl 8295
law 8309
subst 8298 8294 8144 8308 8310
spec 8024 8289 8025
subst 8293 8295 8145 8311 8312
* 8135 7685
+ 8029 8314
* 5 8068
* 8139 8068
+ 8316 8317
= 8318 1
+ 8019 8314
+ 8021 8317
= 8321 8022
= 8317 1
* 8135 5
* 8135 7621
+ 8324 8325
* 8139 17
* 8139 7645
+ 8327 8328
= 8329 1
+ 7620 8325
+ 7644 8328
= 8332 7668
= 8328 1
* 112 7621
* 1 8335
* 127 7645
* 5 8337
= 8338 59
= 8337 1
* 537 112
* 7614 127
= 8342 7482
refl 8341
law 8344
subst 8343 537 7621 8040 8345
= 1 8342
* 7614 1
* 127 443
= 8348 8349
all 7504
spec 86 112 1328
spec 8351 17 8352
spec 8350 112 8353
subst 8347 8341 8335 8354 8345
subst 8340 8341 7867 8346 8355
subst 8340 7867 7624 7881 8356
refl 8336
law 8358
subst 8339 8335 7624 8357 8359
* 8139 1
* 5 7490
= 8361 8362
spec 85 112 7487
spec 8363 7621 8364
subst 8334 8336 7625 8360 8365
refl 8331
law 8367
subst 8333 8325 7625 8366 8368
+ 1 8328
= 8329 8370
= 8327 1
* 1 148
* 5 146
= 8374 59
spec 8038 5 8039
refl 8373
law 8377
subst 8375 148 7619 8376 8378
spec 8363 5 8364
subst 8372 8373 7620 8379 8380
refl 8326
law 8382
subst 8371 8324 7620 8381 8383
subst 8330 8331 8289 8369 8384
* 8139 25
+ 8327 8361
= 8386 8387
* 17 248
* 8389 8
* 8389 5
* 8389 1
+ 8391 8392
= 8390 8393
all 8394
spec 74 8135 1328
spec 8395 5 8396
spec 8388 7621 8397
subst 8323 8326 8289 8385 8398
refl 8320
law 8400
subst 8322 8314 8289 8399 8401
+ 1 8317
= 8318 8403
refl 8315
law 8405
subst 8404 8029 8019 8034 8406
subst 8319 8320 8290 8402 8407
* 8140 1
+ 59 8361
= 8409 8410
spec 79 8135 7058
spec 8411 7685 8412
subst 8288 8315 8290 8408 8413
subst 8288 8290 8145 8313 8414
refl 8285
law 8416
subst 8287 8279 8145 8415 8417
+ 1 8282
= 8283 8419
= 8281 1
* 51 7621
+ 222 8422
* 51 7645
+ 2185 8424
= 8425 1
+ 5 8422
+ 17 8424
= 8428 25
spec 56 7621 1328
refl 8427
law 8431
subst 8429 8422 7621 8430 8432
+ 1 8424
= 8425 8434
spec 56 5 1328
refl 8423
law 8437
subst 8435 222 5 8436 8438
subst 8426 8427 7685 8433 8439
* 51 25
+ 2185 55
= 8441 8442
* 51 8
+ 222 55
= 8444 8445
all 8446
spec 74 51 1328
spec 8447 5 8448
spec 8443 7621 8449
subst 8421 8423 7685 8440 8450
refl 8280
law 8452
subst 8420 8278 7685 8451 8453
subst 8284 8285 8146 8418 8454
* 8141 1
+ 55 8409
= 8456 8457
spec 7150 8136 7151
spec 8458 7685 8459
subst 8143 8280 8146 8455 8460
subst 8143 8146 8066 8277 8461
* 8137 631
* 8141 7615
= 8464 8456
refl 8463
law 8466
subst 8465 631 7685 8044 8467
* 1 7615
= 7616 8469
= 837 1
+ 8136 51
+ 8140 51
= 8473 1
+ 51 8135
+ 1 8475
+ 5 216
+ 51 8
= 8477 8478
spec 34 1 1328
spec 33 51 8480
spec 8479 8135 8481
+ 8135 51
+ 1 8483
+ 8139 51
+ 5 8485
= 8486 8
+ 8139 1
+ 1 8139
= 8488 8489
spec 15 8135 1328
spec 8490 51 8491
refl 8484
law 8493
subst 8487 8483 8475 8492 8494
+ 8140 1
+ 5 8488
= 8496 8497
spec 22 8135 6927
spec 8498 51 8499
subst 8474 8484 8476 8495 8500
subst 8474 8476 8137 8482 8501
s 8136
= 1 8473
+ 8136 0
s 8505
+ 8140 0
s 8507
= 8508 193
add0 8136
law 8510
refl 8506
law 8512
subst 8509 8505 8136 8511 8513
addS 8136 0
law 8515
subst 8474 8506 8503 8514 8516
refl 8472
law 8518
subst 8504 8472 8503 8517 8519
= 837 193
= 740 1
* 7786 1
* 7127 5
= 8524 1
+ 55 443
+ 222 7842
= 8527 1
+ 1 443
+ 5 7842
= 8530 8
spec 8038 1 8039
refl 8529
law 8533
subst 8531 443 8135 8532 8534
+ 1 7842
= 8527 8536
refl 8526
law 8538
subst 8537 55 1 7549 8539
subst 8528 8529 8136 8535 8540
* 7127 1
+ 55 7490
= 8542 8543
spec 7150 112 7151
spec 8544 1 8545
subst 8525 8526 8136 8541 8546
= 740 64
refl 492
law 8549
subst 8548 241 7786 8012 8550
subst 8522 8523 8136 8547 8551
refl 630
law 8553
subst 8521 492 8136 8552 8554
subst 8471 8503 8472 8520 8555
subst 8471 8472 8137 8502 8556
refl 632
law 8558
subst 8470 630 8137 8557 8559
subst 8134 8463 8138 8468 8560
subst 8134 8138 8066 8462 8561
refl 633
law 8563
subst 8133 632 8066 8562 8564
subst 7618 8067 7631 8132 8565
subst 7618 7631 637 8062 8566
gen 8567
gen 8568
gen 8569
gen 8570
mp 642 7613 8571
intro 8572
imp 611 6332
all 8574
imp 8575 89
all 8576
imp 8577 89
imp 204 8578
all 8579
spec 8579 1 1328
spec 92 1 1328
mp 92 8581 8582
intro 8583
imp 491 6332
all 8585
imp 8586 89
all 8587
imp 8588 89
imp 567 8589
imp 8579 8590
all 8591
imp 240 620
all 8593
imp 8594 89
all 8595
imp 8596 89
imp 97 8597
ind 8579
* 6 112
s 8600
* 8601 1
* 278 0
s 8603
= 8602 8604
imp 8605 89
all 8606
imp 8607 89
imp 240 8608
all 8609
spec 8595 0 1328
spec 181 1 1328
imp 97 186
imp 394 8613
= 316 17
imp 8615 89
all 8616
imp 8617 89
imp 108 3588
imp 8618 8619
all 8620
spec 125 193 1328
spec 8621 0 8622
spec 8614 1 8623
mp 240 8624 1328
spec 97 1 1328
mp 97 8625 8626
mp 180 8612 8627
intro 8628
dne 8629
intro 8630
gen 8631
mp 8610 8611 8632
intro 8633
intro 8634
mp 8598 8599 8635
spec 5527 5 5528
mp 102 8637 5530
mp 567 8638 1328
mp 204 1328 8639
= 7 733
imp 8641 89
all 8642
imp 8643 89
* 2358 17
s 8645
= 6342 8646
imp 8647 89
all 8648
imp 8649 89
imp 8644 8650
all 8651
imp 8652 89
all 8653
imp 8654 89
* 572 5
= 8656 6553
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
= 113 112
imp 8663 89
all 8664
imp 8665 89
* 687 5
= 8667 6564
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 6323 8674
imp 6492 8675
imp 5028 8676
imp 5021 8677
imp 4567 5070
imp 434 8679
all 8680
* 856 5
s 6589
= 8682 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 567 8690
imp 5151 8691
imp 8681 8692
imp 5066 8693
all 8694
= 216 292
imp 8696 89
all 8697
imp 8698 89
= 59 317
imp 8700 89
all 8701
imp 8702 89
imp 552 8703
imp 434 8704
all 8705
* 888 5
* 4263 1
s 8708
= 8707 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 567 8716
imp 563 8717
imp 8706 8718
imp 8699 8719
all 8720
all 8721
spec 588 112 1328
spec 8722 17 8723
spec 8695 17 8724
spec 8678 5 8725
mp 548 8726 1328
mp 559 8727 1328
spec 92 17 1328
mp 8666 8728 8729
mp 910 8730 1328
* 6693 17
s 8732
= 6721 8733
imp 8734 89
all 8735
imp 8736 89
imp 1232 8737
all 8738
imp 8739 89
all 8740
imp 8741 89
* 5276 1
* 5307 17
s 8744
= 8743 8745
imp 8746 89
all 8747
imp 8748 89
imp 1128 8749
all 8750
imp 8751 89
all 8752
imp 8753 89
* 127 8733
+ 8755 17
* 6693 8756
s 8757
= 6721 8758
imp 8759 89
all 8760
imp 8761 89
imp 1232 8762
all 8763
* 17 6553
+ 8765 1
spec 8752 8766 1328
* 888 1
= 8768 5
imp 8769 89
all 8770
imp 8771 89
s 6798
* 6390 8773
* 112 8773
+ 8775 5
* 2358 8776
s 8777
= 1 8758
* 6693 1
s 8780
* 127 8781
+ 8782 1
* 6693 8783
s 8784
* 6695 8781
= 8785 8786
* 5307 1
s 8788
* 5 8789
+ 8790 1
* 5307 8791
s 8792
* 5307 5
s 8794
* 8795 8789
= 8793 8796
all 8797
spec 599 2358 1328
spec 8798 112 8799
spec 8787 5 8800
refl 8778
law 8802
subst 8779 8778 8774 8801 8803
= 1 127
imp 8805 89
* 6695 8733
= 6721 8807
imp 8808 89
all 8809
imp 8810 89
* 5307 248
s 8812
= 8768 8813
imp 8814 89
all 8815
imp 8816 89
* 8813 5
= 8768 8818
imp 8819 89
all 8820
imp 8821 89
imp 8817 8822
= 6645 17
imp 8824 89
all 8825
imp 8826 89
= 6645 69
imp 8828 89
all 8829
imp 8830 89
imp 8827 8831
all 8832
* 193 685
s 8834
spec 454 8835 1328
spec 8833 6390 8836
spec 8823 8773 8837
= 8743 8813
imp 8839 89
all 8840
imp 8841 89
imp 1009 8842
spec 8843 1 1328
spec 209 127 2616
spec 456 127 2618
mp 1232 8846 1328
mp 4415 8845 8847
mp 8806 8848 1328
mp 1152 8844 8849
mp 6725 8838 8850
mp 8811 1328 8851
intro 8852
* 5307 112
s 8854
* 8813 8855
= 8743 8856
imp 8857 89
all 8858
imp 8859 89
subst 2666 1 127 1328 2668
* 943 317
s 8862
* 8863 1
= 8864 5
imp 8865 89
all 8866
imp 8867 89
* 8773 6390
= 1 8807
* 6695 1
* 1 6695
= 8871 8872
spec 66 6390 1328
spec 8873 8773 8874
refl 8774
law 8876
subst 8870 8774 8869 8875 8877
* 4233 1
= 8879 8733
imp 8880 89
all 8881
imp 8882 89
= 8864 8855
imp 8884 89
all 8885
imp 8886 89
* 8855 5
= 8864 8888
imp 8889 89
all 8890
imp 8891 89
imp 8887 8892
* 1404 893
s 8894
* 8895 1
= 8896 17
imp 8897 89
all 8898
imp 8899 89
= 8896 69
imp 8901 89
all 8902
imp 8903 89
imp 8900 8904
all 8905
spec 454 4204 1328
spec 8906 8773 8907
spec 8893 6390 8908
* 4204 17
= 8910 8773
spec 8881 17 1328
mp 8911 8912 1328
intro 8913
mp 8883 8909 8914
subst 8868 8869 8774 8878 8915
subst 8860 127 1 8861 8916
mp 8811 1328 8917
intro 8918
mp 8806 8853 8919
intro 8920
dne 8921
subst 8772 8774 8778 8804 8922
intro 8923
gen 8924
mp 8764 8767 8925
intro 8926
mp 8754 1328 8927
intro 8928
gen 8929
mp 8659 1328 8930
intro 8931
dne 8932
mp 8742 1328 8933
intro 8934
gen 8935
mp 8662 8731 8936
intro 8937
dne 8938
mp 8655 1328 8939
intro 8940
gen 8941
mp 8577 8640 8942
intro 8943
dne 8944
intro 8945
intro 8946
gen 8947
mp 8592 8636 8948
mp 8580 8584 8949
intro 8950
intro 8951
gen 8952
gen 8953
mp 629 8573 8954
intro 8955
s 148
* 17 8957
+ 8958 5
* 112 8959
s 8960
= 8961 1
* 17 17
* 5 8963
* 1 8964
+ 3145 7643
+ 8965 8966
+ 51 8967
s 537
* 8969 8957
= 1 8970
= 8970 1
+ 51 7643
+ 51 3145
* 8973 8974
+ 51 7621
+ 51 7619
* 8976 8977
= 8978 1
+ 8965 7643
+ 8974 8980
* 5 7624
+ 8982 7621
+ 8977 8983
= 8984 1
+ 3145 8980
+ 51 8986
+ 7619 8983
+ 51 8988
= 8989 216
+ 8982 1
+ 7619 8991
+ 7619 1
+ 8982 8993
= 8992 8994
+ 3366 8
+ 3366 1
+ 5 8997
= 8996 8998
all 8999
spec 34 3145 1328
spec 9000 8965 9001
spec 8995 7643 9002
refl 8987
law 9004
subst 8990 8986 8967 9003 9005
+ 8977 1
+ 51 8993
= 9007 9008
+ 7146 1
= 9010 8478
all 9011
spec 23 51 1328
spec 9012 3145 9013
spec 9009 8980 9014
subst 8985 8987 8968 9006 9015
* 51 8974
* 7643 8974
+ 9017 9018
* 51 8977
* 7621 8977
+ 9020 9021
= 9022 1
+ 8974 9018
+ 8977 9021
= 9025 9007
= 9021 1
+ 7643 8965
+ 7621 1
+ 1 7621
= 9029 9030
spec 15 7643 1328
spec 9031 8965 9032
* 7643 3145
+ 7939 9034
* 7621 51
* 7621 7619
+ 9036 9037
= 9038 1
+ 7643 9034
+ 7621 9037
= 9041 9029
= 9037 1
* 1 8963
* 5 9044
* 5 7623
* 17 9046
= 9047 1
* 64 8963
spec 7948 8963 7949
* 59 8963
* 69 7623
* 1 7623
= 9052 9053
= 70 3145
spec 66 5 1328
spec 9055 1 9056
refl 9051
law 9058
subst 9054 59 64 9057 9059
= 1 9052
* 148 1
* 112 59
= 9062 9063
all 9064
spec 86 5 1328
spec 9065 1 9066
spec 84 8963 9067
subst 9061 9051 9045 9068 9059
subst 9048 9051 9049 9060 9069
subst 9048 9049 8965 9050 9070
* 17 3145
* 5 9072
* 112 7619
* 17 9074
= 9075 70
= 9074 1
* 3145 17
* 7619 1
* 5 443
= 9079 9080
spec 85 17 7487
spec 9081 17 9082
* 70 17
* 148 112
= 9085 8135
= 443 8135
spec 66 17 1328
spec 9087 1 9088
refl 9084
law 9090
subst 9086 70 3145 9089 9091
= 1 9085
spec 7878 1 7879
spec 9064 17 9094
subst 9093 9084 9072 9095 9091
subst 9077 9084 9078 9092 9096
subst 9077 9078 9044 9083 9097
refl 9073
law 9099
subst 9076 9072 9044 9098 9100
* 17 443
= 7966 9102
spec 9065 17 9066
spec 9103 3145 9104
subst 9043 9073 9045 9101 9105
subst 9043 9045 8965 9071 9106
refl 9040
law 9108
subst 9042 9034 8965 9107 9109
+ 1 9037
= 9038 9111
spec 53 7643 1328
refl 9035
law 9114
subst 9112 7939 7643 9113 9115
subst 9039 9040 9028 9110 9116
* 7621 216
+ 9036 7966
= 9118 9119
* 7645 8
* 7645 5
+ 9122 7872
= 9121 9123
all 9124
spec 74 7643 1328
spec 9125 51 9126
spec 9120 3145 9127
subst 9027 9035 9028 9117 9128
subst 9027 9028 8980 9033 9129
refl 9024
law 9131
subst 9026 9018 8980 9130 9132
+ 1 9021
= 9022 9134
= 9020 1
* 51 51
* 51 3145
+ 9137 9138
* 51 7619
+ 9137 9140
= 9141 1
+ 51 9138
+ 51 9140
= 9144 216
spec 56 3145 1328
refl 9143
law 9147
subst 9145 9138 3145 9146 9148
+ 1 9140
= 9141 9150
spec 56 51 1328
refl 9139
law 9153
subst 9151 9137 51 9152 9154
subst 9142 9143 8974 9149 9155
* 51 216
+ 9137 55
= 9157 9158
spec 8447 51 8448
spec 9159 3145 9160
subst 9136 9139 8974 9156 9161
refl 9019
law 9163
subst 9135 9017 8974 9162 9164
subst 9023 9024 8981 9133 9165
* 8976 1
+ 55 7966
= 9167 9168
spec 7150 7643 7151
spec 9169 8974 9170
subst 8979 9019 8981 9166 9171
subst 8979 8981 8968 9016 9172
* 8973 590
* 8976 8957
= 9175 9167
= 8957 1
+ 3145 51
+ 1 7619
= 8993 9179
spec 15 3145 1328
spec 9180 51 9181
s 3145
+ 7619 51
= 1 9184
= 9184 1
+ 3145 0
s 9187
+ 7619 0
s 9189
= 9190 193
add0 3145
law 9192
refl 9188
law 9194
subst 9191 9187 3145 9193 9195
addS 3145 0
law 9197
subst 9186 9188 9183 9196 9198
refl 9178
law 9200
subst 9185 9178 9183 9199 9201
= 8957 193
refl 590
law 9204
subst 9203 70 3145 9089 9205
subst 9177 9183 9178 9202 9206
subst 9177 9178 8974 9182 9207
refl 9174
law 9209
subst 9176 590 8974 9208 9210
* 1 8957
= 8970 9212
= 8969 1
+ 7643 51
spec 9031 51 9032
s 7643
+ 7621 51
= 1 9218
= 9218 1
+ 7643 0
s 9221
+ 7621 0
s 9223
= 9224 193
add0 7643
law 9226
refl 9222
law 9228
subst 9225 9221 7643 9227 9229
addS 7643 0
law 9231
subst 9220 9222 9217 9230 9232
refl 9215
law 9234
subst 9219 9215 9217 9233 9235
= 8969 193
spec 9087 5 9088
refl 595
law 9239
subst 9237 69 7643 9238 9240
subst 9214 9217 9215 9236 9241
subst 9214 9215 8973 9216 9242
refl 596
law 9244
subst 9213 595 8973 9243 9245
subst 8972 9174 8975 9211 9246
subst 8972 8975 8968 9173 9247
subst 8971 596 8968 9248 9245
+ 8967 51
+ 7619 7621
+ 8982 9251
+ 9252 51
= 9253 1
+ 51 8966
+ 8965 9255
+ 8982 216
+ 51 8991
= 9257 9258
* 17 7648
+ 9260 8
+ 9260 1
+ 5 9262
= 9261 9263
all 9264
spec 34 8965 1328
spec 9265 51 9266
spec 9259 8966 9267
+ 8966 51
+ 8965 9269
+ 9251 51
+ 8982 9271
= 9272 8991
= 9271 1
+ 3145 8973
+ 7619 216
= 9276 9008
spec 9000 51 9001
spec 9277 7643 9278
+ 3145 9215
+ 7619 9218
= 9281 8993
refl 9280
law 9283
subst 9282 9215 8973 9216 9284
+ 9251 1
+ 7619 9029
= 9286 9287
+ 3366 5
+ 9289 1
= 9290 8996
all 9291
spec 23 3145 1328
spec 9292 7643 9293
spec 9288 51 9294
subst 9274 9280 9275 9285 9295
subst 9274 9275 9255 9279 9296
refl 9270
law 9298
subst 9273 9269 9255 9297 9299
+ 9252 1
+ 8982 9286
= 9301 9302
+ 9260 5
+ 9304 1
= 9305 9261
all 9306
spec 23 8965 1328
spec 9307 8966 9308
spec 9303 51 9309
subst 9254 9270 9256 9300 9310
subst 9254 9256 8968 9268 9311
s 8967
= 1 9253
+ 8967 0
s 9315
+ 9252 0
s 9317
= 9318 193
add0 8967
law 9320
refl 9316
law 9322
subst 9319 9315 8967 9321 9323
addS 8967 0
law 9325
subst 9254 9316 9313 9324 9326
refl 9250
law 9328
subst 9314 9250 9313 9327 9329
= 8961 193
= 8960 1
* 1 7643
+ 9333 5
+ 1 9334
* 17 9335
* 5 7621
+ 9337 17
+ 5 9338
* 112 9339
= 9340 1
* 17 9334
+ 70 9342
* 112 9338
+ 148 9344
= 9345 1
+ 3145 9342
+ 7619 9344
= 9348 8993
= 9344 1
* 17 9333
+ 9351 69
* 112 9337
+ 9353 537
= 9354 1
+ 8965 69
+ 8982 537
= 9357 8991
refl 9356
law 9359
subst 9358 69 7643 9238 9360
+ 1 537
= 9354 9362
= 9353 1
* 17 7643
* 1 9365
* 5 8335
= 9367 59
= 8335 1
* 7643 17
spec 9103 17 9104
* 69 17
= 8341 8135
refl 9372
law 9374
subst 9373 69 7643 9238 9375
= 1 8341
* 537 1
* 112 70
= 9378 9379
spec 7878 5 7879
spec 9380 17 9381
subst 9377 9372 9365 9382 9375
subst 9369 9372 9370 9376 9383
subst 9369 9370 8964 9371 9384
refl 9366
law 9386
subst 9368 9365 8964 9385 9387
* 3145 7643
spec 9081 7643 9082
* 70 7643
* 148 7621
= 9392 7622
refl 9391
law 9394
subst 9393 70 3145 9089 9395
= 1 9392
spec 9064 7643 9094
subst 9397 9391 9351 9398 9395
subst 9364 9391 9389 9396 9399
subst 9364 9389 9366 9390 9400
subst 9364 9366 8965 9388 9401
refl 9352
law 9403
subst 9363 9351 8965 9402 9404
subst 9355 9356 8980 9361 9405
+ 9337 1
* 112 9407
+ 9353 443
= 9408 9409
spec 7845 9333 7846
spec 9410 5 9411
subst 9350 9352 8980 9406 9412
refl 9347
law 9414
subst 9349 9342 8980 9413 9415
+ 1 9344
= 9345 9417
refl 9343
law 9419
subst 9418 70 3145 9089 9420
subst 9346 9347 8986 9416 9421
spec 7845 1 7846
spec 6994 9334 9423
subst 9341 9343 8986 9422 9424
subst 9341 8986 8967 9003 9425
= 8960 443
= 8959 1
+ 9334 1
+ 9338 5
= 9430 1
+ 9333 13
+ 9337 8
+ 5 9407
= 9433 9434
* 17 7645
+ 9436 8
+ 9436 1
+ 5 9438
= 9437 9439
all 9440
spec 34 9333 1328
spec 9441 1 9442
spec 9435 5 9443
+ 9333 8
+ 9337 18
= 9446 9407
refl 9445
law 9448
subst 9447 8 13 7195 9449
+ 9338 1
+ 9337 25
= 9451 9452
+ 9436 5
+ 9454 1
= 9455 9437
all 9456
spec 23 9333 1328
spec 9457 5 9458
spec 9453 1 9459
subst 9431 9445 9432 9450 9460
subst 9431 9432 9335 9444 9461
= 8959 13
= 8958 1
* 5 8974
* 17 8977
= 9466 1
+ 5 9333
spec 6301 9333 6302
* 5 3145
+ 6978 9470
* 17 7619
+ 6981 9472
= 9473 1
+ 5 9470
+ 17 9472
= 9476 25
= 9472 1
* 64 17
spec 7948 17 7949
* 59 17
* 69 112
= 9482 8135
refl 9481
law 9484
subst 9483 59 64 9057 9485
= 1 9482
spec 84 17 9067
subst 9487 9481 9470 9488 9485
subst 9478 9481 9479 9486 9489
subst 9478 9479 9333 9480 9490
refl 9475
law 9492
subst 9477 9470 9333 9491 9493
+ 1 9472
= 9473 9495
refl 9471
law 9497
subst 9496 6978 5 7004 9498
subst 9474 9475 9468 9494 9499
spec 7011 3145 7012
subst 9467 9471 9468 9500 9501
subst 9467 9468 9334 9469 9502
= 8958 70
refl 591
law 9505
subst 9504 590 8974 9208 9506
subst 9464 9465 9334 9503 9507
refl 592
law 9509
subst 9463 591 9334 9508 9510
subst 9428 9429 9335 9462 9511
refl 593
law 9513
subst 9427 592 9335 9512 9514
subst 9332 9336 8967 9426 9515
refl 594
law 9517
subst 9331 593 8967 9516 9518
subst 8962 9313 9250 9330 9519
subst 8962 9250 8968 9312 9520
subst 8962 8968 596 9249 9521
gen 9522
gen 9523
gen 9524
mp 600 8956 9525
intro 9526
* 2212 5
* 4204 1
s 9529
= 9528 9530
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
= 58 248
imp 9538 89
all 9539
spec 5027 193 1328
spec 220 1 1328
mp 220 9541 9542
= 113 127
imp 9544 89
all 9545
imp 9546 89
imp 807 186
imp 4874 9548
spec 8621 17 8622
spec 9549 112 9550
+ 193 5
= 9552 17
spec 609 5 1328
+ 6 17
= 9555 1
+ 51 13
+ 168 5
= 1 9558
= 9558 1
+ 51 17
+ 9561 5
= 9562 1
+ 51 18
= 9564 216
refl 8478
law 9566
subst 9565 8 13 7195 9567
+ 9561 1
+ 51 25
= 9569 9570
spec 9012 5 9013
spec 9571 1 9572
subst 9563 8478 9557 9568 9573
= 9558 13
= 168 1
+ 5 51
spec 6301 51 6302
+ 17 51
= 1 9579
= 9579 1
+ 5 0
s 9582
+ 17 0
s 9584
= 9585 193
add0 5
law 9587
refl 9583
law 9589
subst 9586 9582 5 9588 9590
addS 5 0
law 9592
subst 9581 9583 6 9591 9593
refl 9577
law 9595
subst 9580 9577 6 9594 9596
subst 9576 9577 7146 9578 9597
refl 7
law 9599
subst 9575 6 7146 9598 9600
subst 9560 9010 9557 9574 9601
subst 9559 7 9557 9602 9600
+ 216 5
spec 9012 1 9013
spec 9011 5 9605
= 9555 42
= 6 1
+ 1 51
spec 15 1 1328
spec 14 51 9610
= 1 9577
= 9577 1
+ 1 0
s 9614
= 9583 193
add0 1
law 9617
refl 9615
law 9619
subst 9616 9614 1 9618 9620
addS 1 0
law 9622
subst 9613 9615 193 9621 9623
refl 9609
law 9625
subst 9612 9609 193 9624 9626
subst 9608 9609 216 9611 9627
refl 9552
law 9629
subst 9607 193 216 9628 9630
subst 9556 9604 9557 9606 9631
subst 9556 9557 7 9603 9632
subst 9556 7 17 1328 9633
mp 9553 9554 9634
intro 9635
mp 611 9551 9636
mp 9547 9637 1328
mp 6323 9543 9638
* 2459 5
s 8879
= 9640 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
* 2212 1
* 2211 2211
* 2211 9650
s 9651
= 9649 9652
imp 9653 89
all 9654
= 216 2211
imp 9656 89
all 9657
imp 9658 89
spec 535 568 1328
= 216 740
imp 9661 89
all 9662
imp 9663 89
imp 434 9664
imp 6500 9665
spec 441 168 1328
spec 9666 248 9667
mp 6496 9668 6531
mp 5066 9669 1328
mp 9659 9660 9670
* 735 317
s 9672
* 9673 5
s 8864
= 9674 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
* 733 17
* 733 2458
* 9683 9684
+ 9685 5
* 2459 9686
= 9687 9641
imp 9688 89
all 9689
imp 9690 89
* 241 5
* 241 2211
* 9692 9693
+ 9694 1
spec 9680 9695 1328
* 2212 9695
* 4204 9694
s 9698
= 9697 9699
spec 9689 9694 1328
= 9687 1
* 2212 9694
+ 9703 9649
* 2459 9685
+ 9705 9640
= 9706 1
+ 9703 9652
* 2458 2458
* 2458 9709
s 9710
+ 9705 9711
= 9712 1
* 686 9694
s 9714
+ 9703 9715
* 2256 9685
s 9717
+ 9705 9718
= 9719 1
+ 2212 686
* 9721 9694
s 9722
+ 2459 2256
* 9724 9685
s 9725
* 1 9685
s 9727
= 9726 9728
= 1 4233
= 4233 1
+ 241 168
* 9732 685
s 9733
+ 733 241
* 9735 292
s 9736
= 9737 1
+ 2211 686
s 9739
= 1 9724
+ 2459 1
+ 2458 1
s 9743
= 9742 9744
spec 11 2211 1328
spec 9745 686 9746
refl 9721
law 9748
subst 9741 9721 9740 9747 9749
= 9737 193
* 9735 1
+ 743 492
= 9752 9753
+ 735 5
* 9755 1
+ 5743 59
= 9756 9757
all 9758
spec 80 241 1328
spec 9759 168 9760
spec 9754 685 9761
refl 9734
law 9763
subst 9751 9733 9739 9762 9764
subst 9738 9740 9721 9750 9765
* 1 292
s 9767
= 4233 9768
+ 241 17
s 9770
= 1 9735
addS 241 17
law 9773
refl 9732
law 9775
subst 9772 9732 9771 9774 9776
= 735 193
+ 733 112
= 1 9779
refl 9770
law 9781
subst 9780 9770 127 1328 9782
refl 733
law 9784
subst 9778 127 9770 9783 9785
subst 7158 9771 9732 9777 9786
refl 4204
law 9788
subst 9769 733 9732 9787 9789
subst 9731 9734 9721 9766 9790
subst 9730 4204 9721 9791 9789
refl 9723
law 9793
subst 9729 9721 4204 9792 9794
+ 9703 9714
s 9796
+ 9705 9717
s 9798
= 9799 193
= 1 9725
* 9724 1
* 2459 1
* 2256 1
+ 9803 9804
= 9802 9805
+ 9673 5
* 9807 1
* 9673 1
+ 9809 59
= 9808 9810
all 9811
spec 80 2212 1328
spec 9812 686 9813
spec 9806 9694 9814
refl 9722
law 9816
subst 9801 9722 9796 9815 9817
refl 9797
law 9819
subst 9800 9796 9722 9818 9820
addS 9703 9714
law 9822
subst 9720 9797 9723 9821 9823
subst 9720 9723 9699 9795 9824
+ 9705 193
= 9712 9826
= 1 9717
= 9717 1
* 168 9692
* 685 9693
* 9830 9831
* 292 9684
* 1 9833
= 9834 9710
* 241 9683
= 1 9836
= 9836 1
* 168 5
* 241 9839
* 241 17
* 733 9841
= 9842 743
refl 9840
law 9844
subst 9843 9839 685 1328 9845
+ 9337 7619
+ 7643 9847
+ 5 9848
= 1 9842
= 9842 1
+ 5 7643
* 7786 9852
* 7127 7626
= 9854 1
+ 9852 9847
+ 7626 1
+ 17 9029
= 9857 9858
spec 6884 7643 6885
spec 9859 9847 9860
* 51 9852
* 112 9852
+ 9862 9863
* 51 7626
* 127 7626
+ 9865 9866
= 9867 1
+ 9852 9863
+ 7626 9866
= 9870 9857
= 9866 1
+ 7619 9337
+ 1 3366
= 8997 9874
spec 15 7619 1328
spec 9875 9337 9876
* 112 7643
+ 148 9878
* 127 7621
+ 146 9880
= 9881 1
+ 7619 9878
+ 3366 9880
= 9884 8997
= 9880 1
* 5 537
* 17 7614
= 9888 70
refl 9887
law 9890
subst 9889 537 7621 8040 9891
* 7619 17
* 3366 1
* 17 7490
= 9894 9895
spec 9065 112 9066
spec 9896 17 9897
* 148 17
* 146 112
= 9900 8135
refl 9899
law 9902
subst 9901 148 7619 8376 9903
= 1 9900
* 146 1
* 127 70
= 9906 9907
spec 8351 5 8352
spec 9908 17 9909
subst 9905 9899 9878 9910 9903
subst 9886 9899 9893 9904 9911
subst 9886 9893 9887 9898 9912
subst 9886 9887 9337 9892 9913
refl 9883
law 9915
subst 9885 9878 9337 9914 9916
+ 1 9880
= 9881 9918
refl 9879
law 9920
subst 9919 148 7619 8376 9921
subst 9882 9883 9873 9917 9922
* 127 25
+ 146 7490
= 9924 9925
* 248 8
+ 7492 7143
= 9927 9928
all 9929
spec 74 112 1328
spec 9930 5 9931
spec 9926 7643 9932
subst 9872 9879 9873 9923 9933
subst 9872 9873 9847 9877 9934
refl 9869
law 9936
subst 9871 9863 9847 9935 9937
+ 1 9866
= 9867 9939
= 9865 1
* 51 7643
+ 222 9942
+ 2185 8422
= 9944 1
+ 5 9942
+ 17 8422
= 9947 25
spec 56 7643 1328
refl 9946
law 9950
subst 9948 9942 7643 9949 9951
+ 1 8422
= 9944 9953
refl 9943
law 9955
subst 9954 222 5 8436 9956
subst 9945 9946 9852 9952 9957
spec 8443 7643 8449
subst 9941 9943 9852 9958 9959
refl 9864
law 9961
subst 9940 9862 9852 9960 9962
subst 9868 9869 9856 9938 9963
spec 8544 9852 8545
subst 9855 9864 9856 9964 9965
subst 9855 9856 9849 9861 9966
* 7786 9839
* 7127 9841
= 9969 8542
= 9841 1
* 9561 5
* 7786 17
= 9973 1
+ 222 69
+ 2185 537
= 9976 1
+ 5 69
+ 17 537
= 9979 25
refl 9978
law 9981
subst 9980 69 7643 9238 9982
= 9976 9362
refl 9975
law 9985
subst 9984 222 5 8436 9986
subst 9977 9978 9852 9983 9987
= 8523 8526
spec 7150 17 7151
spec 9989 5 9990
subst 9974 9975 9852 9988 9991
= 9841 3145
= 241 1
spec 4684 51 4685
= 1 7994
= 7994 1
= 7999 193
add0 17
law 9999
refl 9585
law 10001
subst 9998 9584 17 10000 10002
addS 17 0
law 10004
subst 9997 9585 168 10003 10005
refl 9579
law 10007
subst 9996 9579 168 10006 10008
subst 9994 9579 9561 9995 10009
refl 9839
law 10011
subst 9993 168 9561 10010 10012
subst 9971 9972 9852 9992 10013
refl 9968
law 10015
subst 9970 9839 9852 10014 10016
* 1 9841
= 9842 10018
subst 10019 241 7786 8012 9845
subst 9851 9968 9853 10017 10020
subst 9851 9853 9849 9967 10021
subst 9850 9840 9849 10022 9845
+ 5 7619
* 9561 10024
+ 17 3366
* 7786 10026
= 10027 1
+ 7643 9337
+ 10024 10029
+ 7621 9436
+ 10026 10031
= 10032 1
+ 7619 10029
+ 5 10034
+ 3366 10031
+ 17 10036
= 10037 25
= 10036 1
+ 7643 9873
+ 3366 9436
+ 7621 10041
= 10042 9029
refl 10040
law 10044
subst 10043 9873 9847 9877 10045
+ 3366 9029
+ 7621 8997
= 10047 10048
+ 951 8
+ 951 1
+ 5 10051
= 10050 10052
all 10053
spec 34 7619 1328
spec 10054 7643 10055
spec 10049 9337 10056
subst 10039 10040 9848 10046 10057
refl 10035
law 10059
subst 10038 10034 9848 10058 10060
+ 10026 1
+ 17 8997
= 10062 10063
spec 6884 7619 6885
spec 10064 10029 10065
subst 10033 10035 9849 10061 10066
* 51 10024
* 17 10024
+ 10068 10069
* 51 10026
* 112 10026
+ 10071 10072
= 10073 1
+ 10024 10069
+ 10026 10072
= 10076 10062
= 10072 1
+ 69 9472
* 112 3366
+ 537 10080
= 10081 1
+ 7643 9472
+ 7621 10080
= 10084 9029
= 10080 1
* 7643 112
spec 9103 112 9104
* 537 127
= 10089 7482
refl 9482
law 10091
subst 10090 69 7643 9238 10092
= 1 10089
spec 9380 112 9381
subst 10094 9482 9472 10095 10092
subst 10086 9482 10087 10093 10096
subst 10086 10087 9337 10088 10097
refl 10083
law 10099
subst 10085 9472 9337 10098 10100
+ 1 10080
= 10081 10102
refl 10079
law 10104
subst 10103 69 7643 9238 10105
subst 10082 10083 10029 10101 10106
* 112 25
+ 537 443
= 10108 10109
spec 7845 5 7846
spec 10110 7619 10111
subst 10078 10079 10029 10107 10112
refl 10075
law 10114
subst 10077 10069 10029 10113 10115
+ 1 10072
= 10073 10117
= 10071 1
+ 222 9140
* 51 3366
+ 2185 10121
= 10122 1
+ 5 9140
+ 17 10121
= 10125 25
spec 56 7619 1328
refl 10124
law 10128
subst 10126 9140 7619 10127 10129
+ 1 10121
= 10122 10131
refl 10120
law 10133
subst 10132 222 5 8436 10134
subst 10123 10124 10024 10130 10135
spec 8443 7619 8449
subst 10119 10120 10024 10136 10137
refl 10070
law 10139
subst 10118 10068 10024 10138 10140
subst 10074 10075 10030 10116 10141
spec 9989 10024 9990
subst 10028 10070 10030 10142 10143
subst 10028 10030 9849 10067 10144
* 9561 9692
* 7786 9683
= 10147 8523
= 9683 1
* 7786 5
* 7127 17
= 10151 1
+ 222 148
+ 2185 146
= 10154 1
+ 5 148
+ 17 146
= 10157 25
refl 10156
law 10159
subst 10158 148 7619 8376 10160
+ 1 146
= 10154 10162
refl 10153
law 10164
subst 10163 222 5 8436 10165
subst 10155 10156 10024 10161 10166
spec 8544 5 8545
subst 10152 10153 10024 10167 10168
= 9683 3145
refl 9692
law 10171
subst 10170 241 7786 8012 10172
subst 10149 10150 10024 10169 10173
refl 10146
law 10175
subst 10148 9692 10024 10174 10176
* 1 9683
= 9836 10178
refl 9830
law 10180
subst 10179 168 9561 10010 10181
subst 9838 10146 10025 10177 10182
subst 9838 10025 9849 10145 10183
subst 9838 9849 9840 10023 10184
subst 9838 9840 2211 9846 10185
subst 9837 9830 2211 10186 10181
* 2458 1
= 10188 9710
= 1 9833
= 9833 1
* 685 241
* 10192 2211
* 292 733
* 10194 2458
* 1 2458
= 10195 10196
* 292 1
= 10198 9767
spec 66 685 1328
spec 10199 241 10200
refl 10193
law 10202
subst 10197 10192 2211 10201 10203
= 1 10195
* 10194 1
* 292 743
= 10206 10207
* 317 5
* 10209 1
* 317 59
= 10210 10211
all 10212
spec 86 685 1328
spec 10213 241 10214
spec 10208 2211 10215
subst 10205 10193 9831 10216 10203
subst 10191 10193 9650 10204 10217
refl 9831
law 10219
subst 10190 9831 9650 10218 10220
refl 9651
law 10222
subst 10189 9650 9831 10221 10223
subst 9835 2211 9830 10187 10224
* 9683 1
* 2256 10226
* 9836 10198
= 10227 10228
* 4176 59
* 317 1
* 740 10231
= 10230 10232
all 10233
* 5739 59
* 991 70
= 10235 10236
all 10237
all 10238
spec 543 168 1328
spec 10239 685 10240
spec 10234 9692 10241
spec 10229 9693 10242
subst 9829 9832 9651 10225 10243
refl 9714
law 10245
subst 9828 9714 9651 10244 10246
refl 9708
law 10248
subst 9827 9651 9714 10247 10249
subst 9713 9716 9699 9825 10250
+ 9705 1
= 9706 10252
refl 9704
law 10254
subst 10253 9649 9652 1328 10255
subst 9707 9708 9699 10251 10256
+ 9685 1
* 2459 10258
+ 9705 9803
= 10259 10260
* 9673 8
+ 9674 9809
= 10262 10263
all 10264
spec 74 2212 1328
spec 10265 9694 10266
spec 10261 1 10267
subst 9702 9704 9699 10257 10268
mp 9700 9701 10269
intro 10270
mp 9691 9696 10271
intro 10272
mp 9682 1328 10273
intro 10274
gen 10275
mp 9655 9671 10276
intro 10277
dne 10278
mp 9648 1328 10279
intro 10280
gen 10281
mp 9540 9639 10282
intro 10283
dne 10284
mp 9537 1328 10285
intro 10286
gen 10287
mp 566 1328 10288
intro 10289
dne 10290
intro 10291
intro 10292
intro 10293
intro 10294
gen 10295
gen 10296
gen 10297
gen 10298
mp 589 9527 10299
intro 10300
* 7614 69
= 10302 1
* 112 83
* 112 69
* 127 10305
= 10306 1
* 112 7947
* 146 148
= 1 10309
spec 9908 70 9909
refl 539
law 10312
subst 10310 539 10308 10311 10313
= 10306 7490
= 10305 1
* 17 148
= 1 10317
= 10317 1
= 10317 70
refl 7947
law 10321
subst 10320 70 3145 9089 10322
subst 10319 9470 9333 9491 10323
subst 10318 7947 9333 10324 10322
* 17 64
= 9878 1
* 1 69
= 9887 59
refl 10328
law 10330
subst 10329 69 7643 9238 10331
* 3145 5
spec 9081 5 9082
* 70 5
= 9899 3145
refl 10335
law 10337
subst 10336 70 3145 9089 10338
= 1 9899
spec 9064 5 9094
subst 10340 10335 10326 10341 10338
subst 10327 10335 10333 10339 10342
subst 10327 10333 10328 10334 10343
subst 10327 10328 9333 10332 10344
= 10305 443
refl 83
law 10347
subst 10346 59 64 9057 10348
subst 10316 10326 9333 10345 10349
subst 10316 9333 7947 10325 10350
refl 10304
law 10352
subst 10315 83 7947 10351 10353
subst 10307 10308 539 10314 10354
spec 8350 59 8353
subst 10303 10304 539 10355 10356
gen 10357
gen 10358
gen 10359
gen 10360
mp 544 10301 10361
intro 10362
spec 526 1 1328
mp 434 10364 1328
* 168 1
* 17 8963
s 10367
= 10366 10368
imp 10369 89
all 10370
imp 10371 89
s 59
* 6 10373
= 10374 530
spec 10370 10373 1328
s 64
* 193 10377
* 1 1
* 1 10379
s 10380
= 10378 10381
subst 3857 5 193 1328 3859
* 6 5
s 10384
* 3841 10385
= 10386 1
+ 10379 10380
+ 10379 10388
+ 10379 10389
+ 1 10390
+ 1 10391
+ 1 10392
+ 51 10393
+ 51 10394
* 193 193
* 193 10396
s 10397
* 6 6
* 6 10399
s 10400
= 1 10401
= 10401 1
+ 10394 51
+ 528 529
+ 528 10405
+ 528 10406
+ 5 10407
+ 5 10408
+ 5 10409
+ 51 10410
+ 10411 51
= 10412 1
+ 10393 51
+ 51 10414
+ 10410 51
+ 51 10416
= 10417 216
= 10416 1
+ 51 10392
+ 1 10420
spec 8479 10392 8481
+ 10392 51
+ 1 10423
+ 10409 51
+ 5 10425
= 10426 8
= 10425 1
+ 51 10391
+ 1 10429
spec 8479 10391 8481
+ 10391 51
+ 1 10432
+ 10408 51
+ 5 10434
= 10435 8
= 10434 1
+ 51 10390
+ 1 10438
spec 8479 10390 8481
+ 10390 51
+ 1 10441
+ 10407 51
+ 5 10443
= 10444 8
= 10443 1
+ 51 10389
+ 10379 10447
+ 528 216
+ 528 1
+ 51 10450
= 10449 10451
+ 8963 8
+ 8963 1
+ 5 10454
= 10453 10455
all 10456
spec 34 10379 1328
spec 10457 51 10458
spec 10452 10389 10459
+ 10389 51
+ 10379 10461
+ 10406 51
+ 528 10463
= 10464 10450
= 10463 1
+ 51 10388
+ 10379 10467
spec 10452 10388 10459
+ 10388 51
+ 10379 10470
+ 10405 51
+ 528 10472
= 10473 10450
= 10472 1
+ 51 10380
+ 10379 10476
spec 10452 10380 10459
+ 10380 51
+ 10379 10479
+ 529 51
+ 528 10481
= 10482 10450
+ 529 1
+ 1 529
= 10484 10485
spec 15 10380 1328
spec 10486 51 10487
refl 10480
law 10489
subst 10483 10479 10476 10488 10490
+ 10405 1
+ 528 10484
= 10492 10493
+ 8963 5
+ 10495 1
= 10496 10453
all 10497
spec 23 10379 1328
spec 10498 10380 10499
spec 10494 51 10500
subst 10475 10480 10477 10491 10501
subst 10475 10477 10467 10478 10502
refl 10471
law 10504
subst 10474 10470 10467 10503 10505
+ 10406 1
+ 528 10492
= 10507 10508
spec 10498 10388 10499
spec 10509 51 10510
subst 10466 10471 10468 10506 10511
subst 10466 10468 10447 10469 10512
refl 10462
law 10514
subst 10465 10461 10447 10513 10515
+ 10407 1
+ 528 10507
= 10517 10518
spec 10498 10389 10499
spec 10519 51 10520
subst 10446 10462 10448 10516 10521
subst 10446 10448 10438 10460 10522
refl 10442
law 10524
subst 10445 10441 10438 10523 10525
+ 10408 1
+ 5 10517
= 10527 10528
spec 22 10390 6927
spec 10529 51 10530
subst 10437 10442 10439 10526 10531
subst 10437 10439 10429 10440 10532
refl 10433
law 10534
subst 10436 10432 10429 10533 10535
+ 10409 1
+ 5 10527
= 10537 10538
spec 22 10391 6927
spec 10539 51 10540
subst 10428 10433 10430 10536 10541
subst 10428 10430 10420 10431 10542
refl 10424
law 10544
subst 10427 10423 10420 10543 10545
+ 10410 1
+ 5 10537
= 10547 10548
spec 22 10392 6927
spec 10549 51 10550
subst 10419 10424 10421 10546 10551
subst 10419 10421 10394 10422 10552
refl 10415
law 10554
subst 10418 10414 10394 10553 10555
+ 10411 1
+ 51 10547
= 10557 10558
spec 9012 10393 9013
spec 10559 51 10560
subst 10413 10415 10395 10556 10561
s 10394
= 1 10412
+ 10394 0
s 10565
+ 10411 0
s 10567
= 10568 193
add0 10394
law 10570
refl 10566
law 10572
subst 10569 10565 10394 10571 10573
addS 10394 0
law 10575
subst 10413 10566 10563 10574 10576
refl 10404
law 10578
subst 10564 10404 10563 10577 10579
= 10401 193
= 10400 1
+ 1 10379
+ 1 10583
+ 51 10584
* 216 10585
+ 5 528
+ 5 10587
+ 51 10588
* 7146 10589
= 10590 1
+ 1 10389
+ 10585 10592
+ 5 10406
+ 10589 10594
= 10595 1
+ 10584 10592
+ 51 10597
+ 10588 10594
+ 51 10599
= 10600 216
= 10599 1
+ 10583 10592
+ 1 10603
+ 10587 10594
+ 5 10605
= 10606 8
= 10605 1
+ 10379 10592
+ 1 10609
+ 528 10594
+ 5 10611
= 10612 8
+ 528 8
+ 5 10450
= 10614 10615
spec 10457 1 10458
spec 10616 10389 10617
refl 10610
law 10619
subst 10613 10609 10391 10618 10620
+ 10587 1
= 10622 10615
spec 22 10379 6927
spec 10623 10592 10624
subst 10608 10610 10392 10621 10625
refl 10604
law 10627
subst 10607 10603 10392 10626 10628
+ 10588 1
+ 5 10622
= 10630 10631
spec 22 10583 6927
spec 10632 10592 10633
subst 10602 10604 10393 10629 10634
refl 10598
law 10636
subst 10601 10597 10393 10635 10637
+ 10589 1
+ 51 10630
= 10639 10640
spec 9012 10584 9013
spec 10641 10592 10642
subst 10596 10598 10394 10638 10643
* 51 10585
* 1 10585
+ 10645 10646
* 51 10589
* 5 10589
+ 10648 10649
= 10650 1
+ 10585 10646
+ 10589 10649
= 10653 10639
= 10649 1
* 1 10584
+ 52 10656
* 5 10588
+ 6978 10658
= 10659 1
+ 1 10656
+ 5 10658
= 10662 8
= 10658 1
* 1 10583
+ 10379 10665
* 5 10587
+ 528 10667
= 10668 10450
* 5 8
+ 528 59
= 10670 10671
spec 73 1 7032
spec 10672 10379 10673
refl 10666
law 10675
subst 10669 10665 10388 10674 10676
spec 10672 10583 10673
subst 10664 10666 10389 10677 10678
refl 10661
law 10680
subst 10663 10656 10389 10679 10681
+ 1 10658
= 10659 10683
refl 10657
law 10685
subst 10684 52 1 7040 10686
subst 10660 10661 10592 10682 10687
spec 7047 10584 7048
subst 10655 10657 10592 10688 10689
refl 10652
law 10691
subst 10654 10646 10592 10690 10692
+ 1 10649
= 10650 10694
= 10648 1
* 51 10584
+ 9137 10697
* 51 10588
+ 9137 10699
= 10700 1
+ 51 10697
+ 51 10699
= 10703 216
= 10699 1
* 51 10583
+ 55 10706
* 51 10587
+ 222 10708
= 10709 1
+ 1 10706
+ 5 10708
= 10712 8
= 10708 1
* 51 10379
+ 55 10715
* 51 528
+ 222 10717
= 10718 1
+ 1 10715
+ 5 10717
= 10721 8
spec 56 10379 1328
refl 10720
law 10724
subst 10722 10715 10379 10723 10725
+ 1 10717
= 10718 10727
refl 10716
law 10729
subst 10728 55 1 7549 10730
subst 10719 10720 10583 10726 10731
spec 8447 1 8448
spec 8446 10379 10733
subst 10714 10716 10583 10732 10734
refl 10711
law 10736
subst 10713 10706 10583 10735 10737
+ 1 10708
= 10709 10739
refl 10707
law 10741
subst 10740 55 1 7549 10742
subst 10710 10711 10584 10738 10743
spec 8446 10583 10733
subst 10705 10707 10584 10744 10745
refl 10702
law 10747
subst 10704 10697 10584 10746 10748
+ 1 10699
= 10700 10750
refl 10698
law 10752
subst 10751 9137 51 9152 10753
subst 10701 10702 10585 10749 10754
spec 9159 10584 9160
subst 10696 10698 10585 10755 10756
refl 10647
law 10758
subst 10695 10645 10585 10757 10759
subst 10651 10652 10593 10693 10760
spec 7150 1 7151
spec 7149 10585 10762
subst 10591 10647 10593 10761 10763
subst 10591 10593 10394 10644 10764
* 216 10396
* 7146 10399
= 10767 7147
= 10399 1
* 216 216
* 7146 7146
= 10771 1
+ 216 10583
spec 9011 10583 9605
* 1 216
+ 9157 10775
* 51 7146
* 5 7146
+ 10777 10778
= 10779 1
+ 216 10775
+ 7146 10778
= 10782 9010
= 10778 1
+ 52 10379
+ 6978 528
+ 1 528
= 10786 10787
refl 10785
law 10789
subst 10788 52 1 7040 10790
spec 7047 1 7048
subst 10784 10785 10583 10791 10792
refl 10781
law 10794
subst 10783 10775 10583 10793 10795
+ 1 10778
= 10779 10797
= 10777 1
+ 9137 222
= 10800 1
+ 51 55
+ 51 222
= 10803 216
refl 10802
law 10805
subst 10804 55 1 7549 10806
+ 1 222
= 10800 10808
refl 9158
law 10810
subst 10809 9137 51 9152 10811
subst 10801 10802 216 10807 10812
spec 9159 1 9160
subst 10799 9158 216 10813 10814
refl 10776
law 10816
subst 10798 9157 216 10815 10817
subst 10780 10781 10773 10796 10818
spec 7149 216 10762
subst 10772 10776 10773 10819 10820
subst 10772 10773 10585 10774 10821
* 216 193
* 7146 6
= 10824 7147
refl 10823
law 10826
subst 10825 193 216 9628 10827
* 1 6
= 10399 10829
refl 10396
law 10831
subst 10830 193 216 9628 10832
subst 10769 10823 10770 10828 10833
subst 10769 10770 10585 10822 10834
refl 10766
law 10836
subst 10768 10396 10585 10835 10837
* 1 10399
= 10400 10839
refl 10397
law 10841
subst 10840 193 216 9628 10842
subst 10582 10766 10586 10838 10843
subst 10582 10586 10394 10765 10844
refl 10398
law 10846
subst 10581 10397 10394 10845 10847
subst 10403 10563 10404 10580 10848
subst 10403 10404 10395 10562 10849
subst 10402 10398 10395 10850 10847
+ 51 216
+ 51 10583
* 10852 10853
+ 51 7146
+ 51 10587
* 10855 10856
= 10857 1
+ 1 10592
+ 51 10859
+ 10853 10860
+ 5 10594
+ 51 10862
+ 10856 10863
= 10864 1
+ 10583 10860
+ 51 10866
+ 10587 10863
+ 51 10868
= 10869 216
= 10868 1
+ 10379 10860
+ 1 10872
+ 528 10863
+ 5 10874
= 10875 8
= 10874 1
+ 10379 10859
+ 51 10878
+ 528 10862
+ 51 10880
= 10881 216
= 10880 1
spec 10616 10592 10617
subst 10883 10610 10392 10621 10884
refl 10879
law 10886
subst 10882 10878 10392 10885 10887
spec 10452 10859 10459
subst 10877 10879 10420 10888 10889
refl 10873
law 10891
subst 10876 10872 10420 10890 10892
spec 10623 10860 10624
subst 10871 10873 10421 10893 10894
subst 10871 10421 10394 10422 10895
refl 10867
law 10897
subst 10870 10866 10394 10896 10898
+ 10856 1
+ 51 10622
= 10900 10901
spec 9012 10583 9013
spec 10902 10860 10903
subst 10865 10867 10395 10899 10904
* 51 10853
* 216 10853
+ 10906 10907
* 51 10856
* 7146 10856
+ 10909 10910
= 10911 1
+ 10853 10907
+ 10856 10910
= 10914 10900
= 10910 1
+ 1 10388
+ 10853 10917
+ 5 10405
+ 10856 10919
= 10920 1
+ 10583 10917
+ 51 10922
+ 10587 10919
+ 51 10924
= 10925 216
= 10924 1
+ 10379 10917
+ 1 10928
+ 528 10919
+ 5 10930
= 10931 8
spec 10616 10388 10617
refl 10929
law 10934
subst 10932 10928 10592 10933 10935
spec 10623 10917 10624
subst 10927 10929 10859 10936 10937
refl 10923
law 10939
subst 10926 10922 10859 10938 10940
spec 10902 10917 10903
subst 10921 10923 10860 10941 10942
* 1 10853
+ 10906 10944
* 5 10856
+ 10909 10946
= 10947 1
+ 10853 10944
+ 10856 10946
= 10950 10900
= 10946 1
+ 52 10665
+ 6978 10667
= 10954 1
+ 1 10665
+ 5 10667
= 10957 8
refl 10956
law 10959
subst 10958 10665 10388 10674 10960
+ 1 10667
= 10954 10962
refl 10953
law 10964
subst 10963 52 1 7040 10965
subst 10955 10956 10917 10961 10966
spec 7047 10583 7048
subst 10952 10953 10917 10967 10968
refl 10949
law 10970
subst 10951 10944 10917 10969 10971
+ 1 10946
= 10947 10973
= 10909 1
+ 9137 10706
+ 9137 10708
= 10977 1
+ 51 10706
+ 51 10708
= 10980 216
refl 10979
law 10982
subst 10981 10706 10583 10735 10983
= 10977 10739
refl 10976
law 10986
subst 10985 9137 51 9152 10987
subst 10978 10979 10853 10984 10988
spec 9159 10583 9160
subst 10975 10976 10853 10989 10990
refl 10945
law 10992
subst 10974 10906 10853 10991 10993
subst 10948 10949 10918 10972 10994
spec 7149 10853 10762
subst 10916 10945 10918 10995 10996
subst 10916 10918 10860 10943 10997
refl 10913
law 10999
subst 10915 10907 10860 10998 11000
+ 1 10910
= 10911 11002
refl 10908
law 11004
subst 11003 10906 10853 10991 11005
subst 10912 10913 10861 11001 11006
* 10855 1
+ 55 7147
= 11008 11009
spec 7150 216 7151
spec 11010 10853 11011
subst 10858 10908 10861 11007 11012
subst 10858 10861 10395 10905 11013
* 193 1
s 11015
* 10852 11016
* 10855 10385
= 11018 11008
= 10385 1
+ 10583 51
+ 10587 51
= 11022 1
+ 51 10379
+ 1 11024
spec 8479 10379 8481
+ 10379 51
+ 1 11027
+ 528 51
+ 5 11029
= 11030 8
= 10450 10787
spec 15 10379 1328
spec 11032 51 11033
refl 11028
law 11035
subst 11031 11027 11024 11034 11036
spec 10623 51 10624
subst 11023 11028 11025 11037 11038
subst 11023 11025 10853 11026 11039
s 10583
= 1 11022
+ 10583 0
s 11043
+ 10587 0
s 11045
= 11046 193
add0 10583
law 11048
refl 11044
law 11050
subst 11047 11043 10583 11049 11051
addS 10583 0
law 11053
subst 11023 11044 11041 11052 11054
refl 11021
law 11056
subst 11042 11021 11041 11055 11057
= 10385 193
= 10384 1
* 216 1
* 7146 5
= 11062 1
+ 55 10379
+ 222 528
= 11065 10787
refl 11064
law 11067
subst 11066 55 1 7549 11068
spec 7149 1 10762
subst 11063 11064 10583 11069 11070
= 10384 64
refl 11015
law 11073
subst 11072 193 216 9628 11074
subst 11060 11061 10583 11071 11075
refl 11016
law 11077
subst 11059 11015 10583 11076 11078
subst 11020 11041 11021 11058 11079
subst 11020 11021 10853 11040 11080
refl 11017
law 11082
subst 11019 11016 10853 11081 11083
* 1 10385
= 10386 11085
s 193
= 3841 1
+ 216 51
+ 7146 51
= 11090 1
+ 51 9609
+ 51 9577
= 11093 216
refl 11092
law 11095
subst 11094 9609 216 9611 11096
spec 9011 51 9605
subst 11091 11092 10852 11097 11098
s 216
= 1 11090
+ 216 0
s 11102
+ 7146 0
s 11104
= 11105 193
add0 216
law 11107
refl 11103
law 11109
subst 11106 11102 216 11108 11110
addS 216 0
law 11112
subst 11091 11103 11100 11111 11113
refl 11089
law 11115
subst 11101 11089 11100 11114 11116
= 3841 193
refl 11087
law 11119
subst 11118 193 216 9628 11120
subst 11088 11100 11089 11117 11121
subst 11088 11089 10852 11099 11122
* 11087 11016
refl 11124
law 11125
subst 11086 11087 10852 11123 11126
subst 10387 11017 10854 11084 11127
subst 10387 10854 10395 11014 11128
subst 10387 10395 10398 10851 11129
subst 10382 193 5 10383 11130
mp 10375 10376 11131
intro 11132
mp 10372 1328 11133
intro 11134
gen 11135
mp 196 10365 11136
intro 11137
dne 11138
intro 11139
gen 11140
mp 536 10363 11141
intro 11142
spec 198 1 1328
= 0 1
imp 11145 89
imp 434 11146
spec 189 0 1328
spec 11147 1 11148
mp 434 11149 1328
subst 2666 1 0 1328 2668
mp 11145 11150 11151
intro 11152
mp 192 11144 11153
intro 11154
gen 11155
mp 527 11143 11156
intro 11157
imp 514 89
all 11159
= 5548 17
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 788 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
* 193 5
spec 504 11171 1328
spec 11170 17 11172
imp 796 89
all 11174
imp 11175 89
spec 11174 1 1328
imp 5555 796
* 569 1
+ 11179 5
= 11180 685
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 1895 11185
imp 11186 89
imp 11187 1904
all 11188
= 507 292
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 282 11194
imp 11195 89
= 292 284
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 282 11201
imp 11202 89
imp 11196 11203
all 11204
all 11205
spec 518 112 1328
spec 11206 17 11207
spec 11189 5 11208
spec 11178 1 11209
mp 514 11210 1328
mp 291 11177 11211
intro 11212
mp 11176 1328 11213
intro 11214
gen 11215
mp 11160 11173 11216
intro 11217
dne 11218
gen 11219
gen 11220
gen 11221
mp 525 11158 11222
intro 11223
mp 513 1328 5678
intro 11225
dne 11226
mp 282 1328 11227
mp 511 1328 1328
intro 11229
intro 11230
mp 513 1328 11231
intro 11232
dne 11233
spec 252 1 1328
= 248 1
= 1 5691
subst 11237 507 127 1328 5702
subst 11236 507 284 5703 11238
mp 285 11235 11239
intro 11240
mp 254 1328 11241
intro 11242
gen 11243
mp 510 11234 11244
intro 11245
dne 11246
mp 288 11228 11247
intro 11248
intro 11249
gen 11250
gen 11251
gen 11252
gen 11253
mp 519 11224 11254
intro 11255
= 493 168
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
imp 491 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 503 11266
all 11267
= 7 168
imp 11269 89
all 11270
imp 11271 89
+ 10366 5
= 11273 0
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11272 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
ind 503
+ 58 0
= 11285 0
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
imp 220 11290
imp 11291 89
spec 11281 0 1328
mp 220 1328 9542
* 193 0
+ 11295 0
= 11296 0
spec 11287 0 1328
* 6 0
+ 11299 0
= 11300 1
mul0 193
law 11302
add0 11295
law 11304
subst 11301 11295 0 11303 11305
mp 11297 11298 11306
intro 11307
mp 11289 11294 11308
intro 11309
mp 11292 11293 11310
intro 11311
mp 11283 11284 11312
+ 743 5
= 11314 241
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
imp 8644 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
mp 497 1328 1328
intro 11325
intro 11326
mp 499 1328 11327
intro 11328
dne 11329
+ 5743 5
= 11331 733
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 1232 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
= 6 241
imp 11342 89
= 3544 733
imp 11344 89
all 11345
imp 11346 89
+ 743 168
= 11348 241
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11347 11353
imp 11354 89
spec 11339 6 1328
imp 9576 89
= 2499 5
imp 11358 89
all 11359
imp 11360 89
imp 11357 11361
imp 3588 11362
spec 210 6 1328
spec 11363 241 11364
mp 4895 11365 1328
mp 11343 11366 1328
mp 11347 1328 11367
+ 492 6
= 11369 168
spec 11350 1 1328
+ 740 168
= 11372 1
s 493
s 5725
= 11375 193
refl 11374
law 11377
subst 11376 493 17 1328 11378
addS 492 5
law 11380
subst 11373 11374 168 11379 11381
mp 11370 11371 11382
intro 11383
mp 11352 11368 11384
intro 11385
mp 11355 11356 11386
intro 11387
mp 11341 1328 11388
intro 11389
+ 743 0
= 11391 241
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 6500 11396
imp 11397 89
spec 11339 0 1328
spec 220 112 1328
mp 6500 1328 11400
* 241 193
+ 11402 0
= 11403 168
spec 11393 193 1328
+ 6171 0
= 11406 1
+ 492 241
= 6012 1
+ 64 1
+ 64 168
= 11410 11411
= 1 733
= 1 168
refl 6
law 11415
subst 11414 6 241 1328 11416
refl 241
law 11418
subst 11413 241 6 11417 11419
+ 58 6
refl 11421
law 11422
subst 11412 6 241 11420 11423
subst 11409 11369 168 11382 11424
mulS 241 1
law 11426
add0 11402
law 11428
subst 11407 11402 11408 11427 11429
subst 11407 11408 168 11425 11430
mp 11404 11405 11431
intro 11432
mp 11395 11401 11433
intro 11434
mp 11398 11399 11435
intro 11436
mp 11341 1328 11437
intro 11438
mp 11343 11390 11439
intro 11440
dne 11441
mp 11341 1328 11442
intro 11443
gen 11444
mp 496 11330 11445
intro 11446
dne 11447
intro 11448
mp 499 1328 5901
intro 11450
dne 11451
mp 491 11449 11452
mp 11324 1328 11453
intro 11454
gen 11455
mp 502 1328 11456
intro 11457
dne 11458
intro 11459
gen 11460
mp 11268 11313 11461
gen 11462
mp 505 11256 11463
intro 11464
= 8 241
imp 11466 89
all 11467
imp 11468 89
imp 11469 473
imp 434 11470
all 11471
imp 11472 477
imp 11473 89
imp 11474 89
imp 434 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 485 11480
all 11481
= 8 0
imp 11483 89
all 11484
imp 11485 89
imp 11486 473
imp 434 11487
all 11488
imp 11489 200
imp 11490 89
imp 11491 89
imp 434 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
ind 485
= 59 168
imp 11499 89
all 11500
imp 11501 89
imp 11486 11502
imp 434 11503
all 11504
imp 102 89
imp 11505 11506
imp 11507 89
imp 11508 89
imp 220 11509
imp 11510 89
spec 11495 193 1328
= 216 0
imp 11513 89
all 11514
imp 11515 89
spec 181 0 1328
imp 108 434
imp 430 11518
all 11519
spec 125 51 1328
spec 11520 1 11521
spec 11519 0 11522
mp 434 11523 1328
mp 11486 11524 1328
mp 11516 11517 11525
intro 11526
dne 11527
intro 11528
intro 11529
gen 11530
mp 11505 1328 11531
mp 102 11532 5530
intro 11533
mp 11508 11294 11534
intro 11535
mp 11511 11512 11536
intro 11537
mp 11497 11498 11538
= 8 733
imp 11540 89
all 11541
imp 11542 89
imp 11543 473
imp 434 11544
all 11545
imp 807 89
imp 11546 11547
imp 11548 89
imp 11549 89
imp 434 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
* 5 168
= 216 11556
imp 11557 89
all 11558
imp 11559 89
* 17 241
= 59 11561
imp 11562 89
all 11563
imp 11564 89
imp 11469 11565
imp 434 11566
all 11567
= 113 11556
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 11568 11573
imp 11574 89
imp 11575 89
imp 11560 11576
imp 11577 89
spec 11553 10829 1328
= 216 168
imp 11580 89
all 11581
imp 11582 89
spec 441 1 1328
spec 440 6 11584
mp 434 11585 1328
spec 220 5 1328
mp 11583 11586 11587
mp 11560 1328 11588
imp 11414 89
= 70 112
imp 11591 89
all 11592
imp 11593 89
= 70 148
imp 11595 89
all 11596
imp 11597 89
imp 11594 11598
spec 454 1 1328
spec 453 5 11600
spec 11599 168 11601
imp 552 604
imp 434 11603
spec 11604 1 1328
mp 434 11605 1328
spec 456 17 2618
spec 209 168 2616
mp 11469 11608 1328
mp 11590 11609 1328
mp 491 11607 11610
mp 469 11606 11611
mp 473 11602 11612
mp 11565 1328 11613
intro 11614
= 64 11556
spec 11563 5 1328
= 3145 11561
subst 2666 1 168 1328 2668
* 1 241
= 492 11620
spec 66 168 1328
spec 11621 5 11622
subst 11618 168 1 11619 11623
mp 11616 11617 11624
intro 11625
mp 11565 1328 11626
intro 11627
mp 11590 11615 11628
intro 11629
dne 11630
intro 11631
intro 11632
gen 11633
mp 11568 1328 11634
= 8 11556
imp 11636 89
all 11637
imp 11638 89
spec 4676 1 4677
spec 6441 10829 11640
mp 121 11641 1328
spec 464 1 1328
spec 463 6 11643
mp 11583 11644 11587
mp 11639 11642 11645
mp 11572 11635 11646
intro 11647
mp 11575 11589 11648
intro 11649
mp 11578 11579 11650
intro 11651
intro 11652
mp 121 1328 1328
intro 11654
intro 11655
mp 478 1328 11656
intro 11657
dne 11658
mp 121 11653 11659
intro 11660
mp 476 1328 1328
intro 11662
intro 11663
mp 478 1328 11664
intro 11665
dne 11666
mp 476 11661 11667
intro 11668
mp 479 1328 1328
intro 11670
intro 11671
mp 481 1328 11672
intro 11673
dne 11674
mp 479 11669 11675
intro 11676
mp 481 1328 4852
intro 11678
dne 11679
mp 434 11677 11680
intro 11681
mp 482 11682 1328
mp 11555 1328 11683
intro 11684
gen 11685
mp 484 1328 11686
intro 11687
dne 11688
intro 11689
gen 11690
mp 11482 11539 11691
gen 11692
mp 487 11465 11693
intro 11694
+ 6981 1
= 11696 69
imp 11697 89
all 11698
imp 11699 89
= 25 6981
imp 11701 89
all 11702
imp 11703 89
= 113 7831
imp 11705 89
all 11706
imp 11707 89
+ 7831 1
= 11709 5
imp 11710 89
all 11711
imp 11712 89
imp 11713 121
imp 11708 11714
spec 6442 6978 6443
spec 11715 59 11716
= 5 6978
spec 6282 6978 6283
= 1 6981
refl 6978
law 11721
subst 11720 6978 5 7004 11722
mp 11718 11719 11723
mp 11704 11717 11724
= 11709 148
imp 11726 89
all 11727
imp 11728 89
imp 434 11729
imp 8666 11730
= 147 7842
imp 11732 89
all 11733
imp 11734 89
imp 108 11735
imp 6492 11736
all 11737
= 4407 112
imp 11739 89
all 11740
imp 11741 89
* 248 17
+ 11743 1
= 11744 148
imp 11745 89
all 11746
imp 11747 89
imp 108 11748
imp 11742 11749
all 11750
all 11751
spec 157 5 1328
spec 11752 5 11753
spec 11738 51 11754
spec 11731 1 11755
mp 4887 11756 4889
mp 434 11757 1328
mp 11700 11725 11758
intro 11759
gen 11760
gen 11761
mp 465 11695 11762
intro 11763
+ 9579 1
= 11765 9577
imp 11766 89
all 11767
imp 11768 89
= 7710 18
imp 11770 89
all 11771
imp 11772 89
imp 11773 6439
all 11774
spec 166 5 1328
spec 11775 1 11776
spec 164 51 11777
= 169 9577
imp 11779 89
all 11780
imp 11781 89
= 11765 168
imp 11783 89
all 11784
imp 11785 89
+ 7994 1
= 11787 241
imp 11788 89
all 11789
imp 11790 89
= 11787 5
imp 11792 89
all 11793
imp 11794 89
imp 3588 11795
imp 11791 11796
+ 7159 1
= 11798 17
imp 11799 89
all 11800
imp 11801 89
= 11798 5
imp 11803 89
all 11804
imp 11805 89
imp 108 11806
imp 11802 11807
all 11808
spec 125 9577 1328
spec 11809 6 11810
spec 11797 9609 11811
= 9577 6
imp 9581 11795
spec 110 9577 1328
spec 11814 6 11815
subst 11414 6 7146 9598 11416
subst 9581 7146 6 11817 9578
mp 11813 11816 11818
mp 11786 11812 11819
= 7 9577
imp 11821 89
all 11822
imp 11823 89
= 316 168
imp 11825 89
all 11826
imp 11827 89
imp 186 3588
imp 11828 11829
spec 4946 193 4947
spec 11830 9609 11831
mp 173 11832 1328
= 193 9609
imp 9608 186
spec 110 193 1328
spec 11835 9609 11836
subst 9612 9609 216 9611 9626
subst 9608 216 9609 11838 9628
mp 11834 11837 11839
mp 11824 11833 11840
mp 11782 11820 11841
mp 11769 11778 11842
intro 11843
gen 11844
gen 11845
mp 458 11764 11846
intro 11847
= 7490 537
imp 11849 89
all 11850
imp 11851 89
* 112 64
= 11853 69
spec 11850 64 1328
* 127 7643
= 11856 1
* 443 5
* 7842 17
= 11859 3145
refl 11858
law 11861
subst 11860 443 17 1328 11862
= 1 11859
spec 8351 1 8352
spec 7877 5 11865
subst 11864 11858 11853 11866 11862
subst 11857 11858 69 11863 11867
mp 11854 11855 11868
intro 11869
mp 11852 1328 11870
intro 11871
gen 11872
mp 446 1328 11873
intro 11874
dne 11875
intro 11876
gen 11877
gen 11878
gen 11879
mp 455 11848 11880
intro 11881
+ 9137 1
= 11883 69
imp 11884 89
all 11885
imp 11886 89
= 216 9137
imp 11888 89
all 11889
imp 11890 89
= 11883 5
imp 11892 89
all 11893
imp 11894 89
imp 11895 434
imp 11891 11896
spec 11520 9137 11521
spec 11897 59 11898
= 51 9137
= 51 1
imp 11901 434
spec 110 51 1328
spec 11902 9137 11903
= 1 9137
refl 9137
law 11906
subst 11905 9137 51 9152 11907
mp 11900 11904 11908
mp 11891 11899 11909
= 11883 148
imp 11911 89
all 11912
imp 11913 89
imp 434 11914
imp 666 11915
= 6511 7842
imp 11917 89
all 11918
imp 11919 89
imp 108 11920
imp 548 11921
all 11922
spec 6526 5 6527
spec 11923 51 11924
spec 11916 1 11925
mp 430 11926 1328
mp 434 11927 1328
mp 11887 11910 11928
intro 11929
intro 11930
gen 11931
gen 11932
mp 442 11882 11933
intro 11934
= 51 264
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 263 11940
imp 11941 89
= 51 284
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 282 11947
imp 11948 89
s 8139
+ 11950 1
= 11951 298
imp 11952 89
all 11953
imp 11954 89
+ 303 8139
= 51 11956
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 11955 11961
imp 11962 89
imp 11949 11963
imp 394 11964
all 11965
all 11966
imp 11942 89
imp 11967 11968
imp 11969 89
imp 11970 89
imp 11942 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
spec 423 51 1328
s 9137
= 259 11978
imp 11979 89
all 11980
imp 11981 89
* 1 11978
+ 11983 51
= 51 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11982 11989
imp 11990 89
* 168 51
s 11992
= 7 11993
imp 11994 89
all 11995
imp 11996 89
* 1 11993
+ 11998 5
= 51 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
imp 11997 12004
imp 12005 89
s 7619
+ 12007 1
* 296 51
s 12009
= 12008 12010
imp 12011 89
all 12012
imp 12013 89
* 1 12010
+ 12015 7619
= 51 12016
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 12014 12021
imp 12022 89
imp 12006 12023
imp 394 12024
all 12025
all 12026
imp 11991 89
imp 12027 12028
imp 12029 89
imp 12030 89
imp 11991 12031
imp 12032 89
spec 11974 51 1328
+ 258 0
= 12035 11978
spec 11980 0 1328
= 12035 1
+ 51 51
= 1 11978
= 11978 1
= 1 12039
= 12039 1
+ 51 0
s 12044
= 12045 193
add0 51
law 12047
refl 12045
law 12049
subst 12046 12044 51 12048 12050
addS 51 0
law 12052
subst 12043 12045 258 12051 12053
refl 12039
law 12055
subst 12042 12039 258 12054 12056
= 11978 193
refl 11978
law 12059
subst 12058 9137 51 9152 12060
subst 12041 258 12039 12057 12061
subst 12040 11978 12039 12062 12060
+ 12039 0
add0 12039
law 12065
= 12035 9614
refl 12035
law 12068
subst 12067 258 12039 12057 12069
subst 12038 12064 12039 12066 12070
subst 12038 12039 11978 12063 12071
mp 12036 12037 12072
intro 12073
mp 11982 1328 12074
* 0 11978
+ 12076 51
= 51 12077
spec 11986 0 1328
= 1 12077
= 12077 1
+ 0 51
spec 3 51 1328
= 12077 9609
= 12076 1
* 0 12039
spec 49 12039 1328
= 12076 48
refl 12076
law 12089
subst 12088 11978 12039 12062 12090
subst 12085 12086 0 12087 12091
refl 12077
law 12093
subst 12084 12076 0 12092 12094
subst 12081 12082 51 12083 12095
subst 12080 12077 51 12096 12094
mp 12078 12079 12097
intro 12098
mp 11988 12075 12099
intro 12100
mp 11991 1328 12101
mp 12027 1328 4959
mp 11991 12103 12101
intro 12104
mp 12030 12102 12105
intro 12106
mp 12033 12034 12107
intro 12108
mp 11976 11977 12109
intro 12110
gen 12111
mp 426 11935 12112
intro 12113
= 0 229
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 227 12119
imp 12120 89
= 0 250
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 247 12126
imp 12127 89
imp 1400 312
all 12129
all 12130
imp 12131 1420
imp 12132 89
imp 12133 89
imp 271 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
= 0 356
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
imp 354 12147
imp 12148 89
imp 12149 89
imp 12142 12150
imp 12151 89
imp 12152 89
imp 12128 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 240 12161
all 12162
imp 12163 89
imp 12121 12164
imp 12165 89
imp 12166 89
imp 12121 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
spec 387 0 1328
* 51 0
s 12174
= 216 12175
imp 12176 89
all 12177
imp 12178 89
* 1 12175
+ 12180 0
= 0 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12179 12186
imp 12187 89
* 241 0
s 12189
= 169 12190
imp 12191 89
all 12192
imp 12193 89
* 1 12190
+ 12195 17
= 0 12196
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 12194 12201
imp 12202 89
* 348 0
s 12204
= 347 12205
imp 12206 89
all 12207
imp 12208 89
* 1 12205
+ 12210 18
= 0 12211
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 12209 12216
imp 12217 89
imp 12218 89
imp 1105 12219
imp 12220 89
imp 12221 89
imp 12203 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 240 12230
all 12231
imp 12232 89
imp 12188 12233
imp 12234 89
imp 12235 89
imp 12188 12236
imp 12237 89
spec 12170 0 1328
spec 220 12174 1328
mp 12179 1328 12240
* 0 12175
+ 12242 0
= 0 12243
spec 12183 0 1328
= 1 12243
= 12243 1
+ 0 0
add0 0
law 12249
= 12243 9614
= 12242 1
* 0 51
spec 49 51 1328
= 12242 48
= 12175 193
mul0 51
law 12257
refl 12175
law 12259
subst 12256 12174 0 12258 12260
refl 12242
law 12262
subst 12255 12175 51 12261 12263
subst 12252 12253 0 12254 12264
refl 12243
law 12266
subst 12251 12242 0 12265 12267
subst 12247 12248 0 12250 12268
subst 12246 12243 0 12269 12267
mp 12244 12245 12270
intro 12271
mp 12185 12241 12272
intro 12273
mp 12188 1328 12274
mp 12232 12275 8632
intro 12276
mp 12235 12275 12277
intro 12278
mp 12238 12239 12279
intro 12280
mp 12172 12173 12281
intro 12282
gen 12283
mp 390 12114 12284
intro 12285
imp 97 220
spec 175 0 1328
spec 12287 1 12288
mp 97 12289 8626
gen 12290
mp 221 12286 12291
intro 12292
spec 4946 1 4947
spec 8620 5 12294
spec 3822 1 3823
mp 108 12296 1328
mp 187 12297 1328
mp 186 12295 12298
mp 204 12299 1328
mp 4932 4933 12300
intro 12301
dne 12302
intro 12303
intro 12304
gen 12305
gen 12306
mp 215 12293 12307
intro 12308
mp 192 11144 1328
= 734 112
imp 12311 89
all 12312
imp 12313 89
spec 12312 1 1328
+ 733 5
= 12316 1
= 1 133
refl 135
law 12319
subst 12318 135 17 1328 12320
subst 6797 17 135 12321 6804
= 12316 128
+ 51 4683
+ 112 193
+ 127 6
= 1 12326
= 12326 1
+ 112 216
+ 127 7146
= 12330 1
+ 51 113
+ 51 4497
= 12333 216
spec 7383 1 7384
refl 12332
law 12336
subst 12334 113 4683 12335 12337
+ 127 216
+ 51 128
= 12339 12340
spec 7395 51 7396
spec 12341 1 12342
subst 12331 12332 12324 12338 12343
= 12326 128
refl 12325
law 12346
subst 12345 193 216 9628 12347
subst 12328 12329 12324 12344 12348
subst 12327 12325 12324 12349 12347
+ 7786 1
+ 7127 5
= 12352 1
+ 7127 1
= 12354 12340
spec 9012 112 9013
spec 12355 1 12356
subst 12353 12332 12324 12338 12357
= 12316 13
refl 316
law 12360
subst 12359 241 7786 8012 12361
subst 12317 12351 12324 12358 12362
subst 12317 12324 12325 12350 12363
subst 12323 193 5 10383 12364
subst 12317 135 17 12322 12365
mp 8615 12315 12366
intro 12367
mp 12314 1328 12368
intro 12369
gen 12370
mp 196 12310 12371
intro 12372
dne 12373
mp 8618 1328 12374
intro 12375
= 112 1
= 112 113
= 1 7998
refl 9584
law 12380
subst 12379 9584 17 10000 12381
subst 12378 0 1 11151 12382
subst 12377 25 5 1328 12383
mp 37 1328 12384
intro 12385
dne 12386
mp 8618 1328 12387
intro 12388
mp 192 12376 12389
intro 12390
dne 12391
mp 8618 1328 12392
intro 12393
gen 12394
mp 107 1328 12395
intro 12396
dne 12397
intro 12398
intro 12399
gen 12400
gen 12401
mp 211 12309 12402
intro 12403
imp 186 89
= 8 168
imp 12406 89
all 12407
imp 12408 89
imp 12405 12409
all 12410
imp 206 12411
all 12412
imp 97 89
imp 12414 11486
all 12415
ind 206
mp 97 1328 8626
intro 12418
dne 12419
intro 12420
gen 12421
mp 12416 12417 12422
= 25 241
imp 12424 89
all 12425
imp 12426 89
spec 175 1 1328
spec 174 17 12428
imp 11547 552
spec 12430 1 1328
= 734 6
imp 12432 89
all 12433
imp 12434 89
imp 807 12435
spec 175 17 1328
spec 12436 1 12437
mp 121 12438 1328
subst 2547 193 5 10383 12439
mp 8618 1328 12440
intro 12441
mp 477 12431 12442
mp 469 12429 12443
subst 11543 193 5 10383 12444
mp 12427 1328 12445
intro 12446
gen 12447
mp 196 12310 12448
intro 12449
dne 12450
mp 12409 1328 12451
intro 12452
spec 97 6 1328
subst 11469 0 1 11151 12454
mp 12409 1328 12455
intro 12456
mp 192 12453 12457
intro 12458
dne 12459
intro 12460
gen 12461
intro 12462
gen 12463
mp 12413 12423 12464
mp 207 12404 12465
intro 12466
= 193 0
imp 12468 89
= 6 193
imp 12470 89
all 12471
imp 12472 89
imp 12469 12473
imp 198 12474
all 12475
= 0 0
imp 12477 89
= 0 193
imp 12479 89
all 12480
imp 12481 89
imp 12478 12482
ind 198
refl 0
law 12485
mp 12477 1328 12486
intro 12487
dne 12488
intro 12489
mp 12483 12484 12490
= 193 193
spec 12471 1 1328
refl 193
law 12494
mp 12492 12493 12495
intro 12496
intro 12497
intro 12498
gen 12499
mp 12476 12491 12500
mp 199 12467 12501
intro 12502
mp 186 12295 1328
spec 110 1 1328
spec 109 5 12505
subst 3857 5 1 1328 3859
mp 2666 12506 12507
mp 204 12504 12508
mp 4932 4933 12509
intro 12510
intro 12511
gen 12512
gen 12513
mp 190 12503 12514
intro 12515
nz 1
law 12517
+ 5 193
= 12519 9582
+ 1 6
= 12521 9614
= 6 0
imp 12522 12523
+ 1 168
= 12525 13
= 168 5
imp 12526 12527
all 12528
spec 46 193 1328
spec 12529 0 12530
spec 12524 5 12531
+ 17 6
= 12533 1
= 1 9584
refl 9582
law 12536
subst 12535 9582 5 9588 12537
subst 9560 5 9582 12538 1328
+ 17 7146
= 12540 1
+ 17 216
= 12542 9570
spec 7237 51 7238
spec 12543 1 12544
subst 12541 8478 9557 9568 12545
= 12533 25
refl 12519
law 12548
subst 12547 193 216 9628 12549
subst 12534 8477 9557 12546 12550
subst 12534 9557 7 9603 12551
subst 12534 7 9582 12539 12552
mp 12520 12532 12553
mp 12468 12518 12554
mp 89 1328 12555
intro 12556
gen 12557
mp 179 1328 12558
intro 12559
dne 12560
intro 12561
gen 12562
mp 182 12516 12563
intro 12564
spec 11826 1 1328
+ 241 5
= 12567 193
= 1 135
refl 25
law 12570
subst 12569 25 5 1328 12571
subst 3857 5 25 12572 3859
= 12567 1
+ 51 42
s 25
= 1 2425
= 2425 1
+ 42 51
+ 5 112
+ 12580 51
= 12581 1
+ 1 9561
spec 8479 17 8481
+ 1 9579
+ 5 7994
= 12586 8
refl 12585
law 12588
subst 12587 9579 9561 9995 12589
+ 12580 1
= 12591 7235
spec 22 17 6927
spec 12592 51 12593
subst 12582 12585 12583 12590 12594
subst 12582 12583 12575 12584 12595
s 42
= 1 12581
+ 42 0
s 12599
+ 12580 0
s 12601
= 12602 193
add0 42
law 12604
refl 12600
law 12606
subst 12603 12599 42 12605 12607
addS 42 0
law 12609
subst 12582 12600 12597 12608 12610
refl 12579
law 12612
subst 12598 12579 12597 12611 12613
= 2425 193
spec 4684 1 4685
refl 12576
law 12617
subst 12615 25 42 12616 12618
subst 12578 12597 12579 12614 12619
subst 12578 12579 12575 12596 12620
subst 12577 12576 12575 12621 12618
+ 7786 5
= 12623 1
+ 51 135
= 12625 216
refl 9570
law 12627
subst 12626 25 42 12616 12628
= 12351 12332
spec 9012 17 9013
spec 12630 1 12631
subst 12624 9570 12575 12629 12632
= 12567 13
refl 169
law 12635
subst 12634 168 9561 10010 12636
subst 12574 9569 12575 12633 12637
subst 12574 12575 12576 12622 12638
subst 12568 25 5 12573 12639
mp 170 12566 12640
intro 12641
mp 11828 1328 12642
intro 12643
gen 12644
mp 107 1328 12645
intro 12646
dne 12647
intro 12648
gen 12649
gen 12650
mp 176 12565 12651
intro 12652
spec 130 1 1328
+ 113 5
= 12655 18
= 7710 113
= 4497 112
imp 12657 12658
= 4358 8
= 4357 5
imp 12660 12661
all 12662
spec 40 113 1328
spec 12663 17 12664
spec 12659 5 12665
+ 4497 17
= 12667 1
+ 1 12580
+ 133 5
= 1 12670
= 12670 1
+ 17 127
+ 12673 5
= 12674 1
+ 5 4683
spec 32 112 7253
+ 17 4497
= 12678 25
refl 7235
law 12680
subst 12679 113 4683 12335 12681
+ 12673 1
+ 17 128
= 12683 12684
spec 6884 112 6885
spec 12685 1 12686
subst 12675 7235 12676 12682 12687
subst 12675 12676 12669 12677 12688
= 12670 13
spec 7383 5 7384
refl 159
law 12692
subst 12690 135 12580 12691 12693
subst 12672 12591 12669 12689 12694
subst 12671 159 12669 12695 12693
+ 4683 5
+ 5 127
+ 12698 17
= 12699 1
+ 1 135
+ 5 133
= 12702 8
refl 12701
law 12704
subst 12703 135 12580 12691 12705
+ 12698 1
= 12707 7404
spec 22 112 6927
spec 12708 5 12709
subst 12700 12701 12669 12706 12710
= 12667 42
refl 12655
law 12713
subst 12712 113 4683 12335 12714
subst 12668 12697 12669 12711 12715
subst 12668 12669 159 12696 12716
subst 12668 159 18 1328 12717
mp 12656 12666 12718
mp 114 12654 12719
intro 12720
mp 132 1328 12721
intro 12722
gen 12723
mp 162 1328 12724
intro 12725
dne 12726
intro 12727
gen 12728
gen 12729
gen 12730
mp 167 12653 12731
intro 12732
* 248 112
+ 12734 1
= 12735 146
imp 12736 89
all 12737
imp 12738 89
* 685 127
+ 12740 1
= 12741 12734
imp 12742 89
all 12743
imp 12744 89
+ 7619 7490
+ 12734 12746
= 12747 146
spec 12743 12746 1328
+ 3366 64
+ 12740 12750
= 12751 8135
= 1 6767
refl 648
law 12754
subst 12753 648 127 1328 12755
subst 5693 127 648 12756 5695
* 6767 5
+ 3366 12758
+ 12740 12759
* 6767 1
= 12760 12761
= 1 4497
refl 113
law 12764
subst 12763 113 17 1328 12765
subst 6797 17 113 12766 6804
= 12760 1
+ 7619 951
+ 6810 12769
+ 64 12770
* 648 113
* 6767 4497
= 1 12773
= 12773 1
+ 5 248
* 12776 4683
+ 17 685
* 12778 12698
= 12779 1
+ 64 7619
+ 6810 951
+ 12781 12782
+ 7643 3366
+ 3083 3270
+ 12784 12785
= 12786 1
+ 7619 12782
+ 64 12788
+ 3366 12785
+ 7643 12790
= 12791 7661
+ 3366 6854
+ 3083 8997
= 12793 12794
spec 10054 6810 10055
spec 12795 951 12796
refl 12789
law 12798
subst 12792 12788 12770 12797 12799
+ 12784 1
+ 7643 8997
= 12801 12802
spec 7777 7619 7778
spec 12803 12782 12804
subst 12787 12789 12771 12800 12805
* 5 4683
* 248 4683
+ 12807 12808
* 17 12698
* 685 12698
+ 12810 12811
= 12812 1
+ 12781 12808
+ 12784 12811
= 12815 12801
= 12811 1
+ 7143 12734
+ 7463 12740
= 12819 1
+ 6810 12734
+ 3083 12740
= 12822 6854
spec 7470 112 7471
refl 12821
law 12825
subst 12823 12734 951 12824 12826
+ 1 12740
= 12819 12828
refl 12818
law 12830
subst 12829 7143 6810 7472 12831
subst 12820 12821 12782 12827 12832
* 685 8
+ 7463 7469
= 12834 12835
* 292 8
* 292 5
+ 12838 10198
= 12837 12839
all 12840
spec 74 248 1328
spec 12841 1 12842
spec 12836 112 12843
subst 12817 12818 12782 12833 12844
refl 12814
law 12846
subst 12816 12808 12782 12845 12847
+ 1 12811
= 12812 12849
= 12810 1
+ 59 7619
+ 69 3366
= 12853 9874
refl 12852
law 12855
subst 12854 59 64 9057 12856
spec 6995 1 6996
spec 72 112 12858
subst 12851 12852 12781 12857 12859
refl 12809
law 12861
subst 12850 12807 12781 12860 12862
subst 12813 12814 12783 12848 12863
* 12778 1
+ 70 7469
= 12865 12866
* 135 1
+ 443 59
= 12868 12869
all 12870
spec 80 5 1328
spec 12871 248 12872
spec 12867 4683 12873
subst 12780 12809 12783 12864 12874
subst 12780 12783 12771 12806 12875
* 12776 113
* 12778 4497
= 12878 12865
refl 12877
law 12880
subst 12879 113 4683 12335 12881
* 1 4497
= 12773 12883
spec 7089 5 7090
refl 12772
law 12886
subst 12884 648 12776 12885 12887
subst 12775 12877 12777 12882 12888
subst 12775 12777 12771 12876 12889
subst 12774 12772 12771 12890 12887
+ 6810 7619
+ 64 12892
+ 951 12893
+ 3083 3366
+ 7643 12895
+ 3270 12896
= 12897 1
+ 951 12892
+ 64 12899
+ 3270 12895
+ 7643 12901
= 12902 7661
= 12901 1
+ 951 7619
+ 6810 12905
+ 3270 3366
+ 3083 12907
= 12908 6854
+ 3270 1
+ 1 3270
= 12910 12911
spec 15 951 1328
spec 12912 7619 12913
refl 12906
law 12915
subst 12909 12905 12769 12914 12916
+ 3270 6854
+ 3083 12910
= 12918 12919
+ 3304 8
+ 3304 1
+ 5 12922
= 12921 12923
all 12924
spec 34 951 1328
spec 12925 6810 12926
spec 12920 7619 12927
subst 12904 12906 12770 12917 12928
refl 12900
law 12930
subst 12903 12899 12770 12929 12931
+ 3270 7661
+ 7643 12910
= 12933 12934
spec 12925 64 12926
spec 12935 12892 12936
subst 12898 12900 12771 12932 12937
* 648 1
+ 7619 12939
+ 951 12940
+ 3270 12759
= 12942 12910
= 12759 1
+ 64 6810
+ 7619 12945
+ 7643 3083
+ 3366 12947
= 12948 1
+ 7619 6810
+ 64 12950
+ 3366 3083
+ 7643 12952
= 12953 7661
spec 9875 6810 9876
refl 12951
law 12956
subst 12954 12950 12892 12955 12957
+ 3366 7661
= 12959 12802
spec 10054 64 10055
spec 12960 6810 12961
subst 12949 12951 12893 12958 12962
= 12759 8997
= 12758 1
* 12776 1
* 12778 5
= 12967 1
+ 59 7143
+ 69 7463
= 12970 1
+ 64 7143
+ 7643 7463
= 12973 7661
refl 12972
law 12975
subst 12974 7143 6810 7472 12976
= 12970 7476
refl 12969
law 12979
subst 12978 59 64 9057 12980
subst 12971 12972 12945 12977 12981
spec 12867 1 12873
subst 12968 12969 12945 12982 12983
= 12758 64
refl 12939
law 12986
subst 12985 648 12776 12885 12987
subst 12965 12966 12945 12984 12988
refl 12940
law 12990
subst 12964 12939 12945 12989 12991
subst 12944 12946 12893 12963 12992
refl 12941
law 12994
subst 12943 12940 12893 12993 12995
+ 1 12759
= 12760 12997
+ 12734 12940
refl 12999
law 13000
subst 12998 12734 951 12824 13001
subst 12768 12941 12894 12996 13002
subst 12768 12894 12771 12938 13003
subst 12768 12771 12772 12891 13004
subst 12762 113 17 12767 13005
subst 12752 648 127 12757 13006
mp 12748 12749 13007
intro 13008
mp 12745 1328 13009
intro 13010
gen 13011
mp 116 1328 13012
intro 13013
dne 13014
mp 12739 1328 13015
intro 13016
gen 13017
mp 131 1328 13018
intro 13019
dne 13020
intro 13021
intro 13022
gen 13023
gen 13024
gen 13025
gen 13026
mp 158 12733 13027
intro 13028
+ 1560 1
= 13030 133
imp 13031 89
all 13032
imp 13033 89
+ 685 127
+ 13035 1
= 13036 1560
imp 13037 89
all 13038
imp 13039 89
+ 1560 8
= 13041 133
spec 13038 8 1328
+ 13035 18
= 13044 4683
+ 6767 1
= 13044 13046
= 13044 1
+ 112 248
+ 5 13049
+ 1 13050
+ 648 113
+ 6767 4497
= 1 13053
= 13053 1
+ 12776 4683
+ 12778 12698
= 13057 1
+ 1 13049
+ 5 13059
spec 32 13049 7253
+ 248 4683
+ 5 13062
+ 685 12698
+ 17 13064
= 13065 25
= 13064 1
+ 1 1560
+ 5 13035
= 13069 8
spec 7089 112 7090
refl 13068
law 13072
subst 13070 1560 13049 13071 13073
+ 685 8
+ 5 4419
= 13075 13076
+ 292 8
+ 5 4434
= 13078 13079
all 13080
spec 34 248 1328
spec 13081 1 13082
spec 13077 112 13083
subst 13067 13068 13059 13074 13084
refl 13063
law 13086
subst 13066 13062 13059 13085 13087
+ 12778 1
+ 17 4419
= 13089 13090
spec 6884 248 6885
spec 13091 4683 13092
subst 13058 13063 13060 13088 13093
subst 13058 13060 13051 13061 13094
+ 12776 113
+ 12778 4497
= 13097 13089
refl 13096
law 13099
subst 13098 113 4683 12335 13100
+ 1 4497
= 13053 13102
refl 13052
law 13104
subst 13103 648 12776 12885 13105
subst 13055 13096 13056 13101 13106
subst 13055 13056 13051 13095 13107
subst 13054 13052 13051 13108 13105
+ 13049 13
+ 127 685
+ 13111 6936
= 13112 1
+ 1 12776
+ 112 13114
+ 5 12778
+ 127 13116
= 13117 1
+ 112 12776
+ 1 13119
+ 127 12778
+ 5 13121
= 13122 8
+ 127 25
= 13124 12684
spec 7395 5 7396
spec 13125 248 13126
refl 13120
law 13128
subst 13123 13119 13050 13127 13129
spec 7405 12776 7406
subst 13118 13120 13051 13130 13131
+ 248 13
+ 112 13133
+ 685 6936
+ 127 13135
= 13136 128
= 13135 1
+ 1 648
+ 5 6767
= 13140 8
refl 13139
law 13142
subst 13141 648 12776 12885 13143
spec 13077 5 13083
subst 13138 13139 13114 13144 13145
refl 13134
law 13147
subst 13137 13133 13114 13146 13148
+ 13111 1
+ 127 4419
= 13150 13151
+ 648 1
= 13153 7392
all 13154
spec 23 112 1328
spec 13155 248 13156
spec 13152 13 13157
subst 13113 13134 13115 13149 13158
subst 13113 13115 13051 13132 13159
+ 13049 8
+ 13111 18
= 13162 13150
refl 13161
law 13164
subst 13163 8 13 7195 13165
+ 1 18
= 13044 13167
refl 13041
law 13169
subst 13168 1560 13049 13071 13170
subst 13048 13161 13110 13166 13171
subst 13048 13110 13051 13160 13172
subst 13048 13051 13052 13109 13173
subst 13047 113 17 12767 13174
subst 13045 648 127 12757 13175
mp 13042 13043 13176
intro 13177
mp 13040 1328 13178
intro 13179
gen 13180
mp 116 1328 13181
intro 13182
dne 13183
mp 13034 1328 13184
intro 13185
gen 13186
mp 131 1328 13187
intro 13188
dne 13189
intro 13190
intro 13191
gen 13192
gen 13193
gen 13194
gen 13195
mp 145 13029 13196
intro 13197
= 7403 17
spec 11740 8 1328
+ 248 18
= 13201 1
= 13201 13
= 1 4357
subst 13204 4497 112 1328 4504
refl 112
law 13206
subst 8805 112 4497 13205 13207
+ 1 12698
+ 4357 5
= 1 13210
= 13210 1
+ 4680 5
= 13213 1
+ 5 5727
spec 32 127 7253
+ 17 648
= 13217 25
spec 7160 1 7161
refl 7404
law 13220
subst 13218 128 5727 13219 13221
+ 4680 1
+ 17 4407
= 13223 13224
spec 6884 127 6885
spec 13225 1 13226
subst 13214 7404 13215 13222 13227
subst 13214 13215 13209 13216 13228
= 13210 13
spec 7160 5 7161
refl 7710
law 13232
subst 13230 4497 12698 13231 13233
subst 13212 12707 13209 13229 13234
subst 13211 7710 13209 13235 13233
+ 127 13
+ 248 6936
= 13238 1
+ 5 4357
= 13240 8
refl 13102
law 13242
subst 13241 4497 12698 13231 13243
all 13077
spec 34 127 1328
spec 13245 1 13246
spec 7394 5 13247
subst 13239 13102 13209 13244 13248
= 13201 4407
refl 7403
law 13251
subst 13250 8 13 7195 13252
subst 13202 13237 13209 13249 13253
subst 13202 13209 7710 13236 13254
subst 13203 4497 112 13208 13255
subst 13202 113 17 12767 13256
mp 13199 13200 13257
intro 13258
mp 11742 1328 13259
intro 13260
gen 13261
mp 116 1328 13262
intro 13263
dne 13264
mp 6439 1328 13265
intro 13266
gen 13267
mp 116 1328 13268
intro 13269
dne 13270
intro 13271
intro 13272
gen 13273
gen 13274
gen 13275
mp 126 13198 13276
intro 13277
= 9582 1
spec 106 0 1328
= 9584 1
subst 13281 5 1 1328 9588
mp 13279 13280 13282
intro 13283
intro 13284
gen 13285
gen 13286
mp 111 13278 13287
intro 13288
= 9609 193
spec 100 51 1328
= 1 6
subst 13292 193 216 9628 12495
subst 9613 216 193 13293 9611
mp 13290 13291 13294
intro 13295
gen 13296
mp 103 13289 13297
intro 13298
spec 95 1 1328
spec 3 1 1328
mp 3 13300 13301
intro 13302
gen 13303
mp 98 13299 13304
intro 13305
= 9614 1
spec 90 0 1328
mp 13307 13308 9618
intro 13309
gen 13310
mp 93 13306 13311
intro 13312
* 69 193
* 5 193
* 17 13315
= 13314 13316
imp 84 13317
all 13318
* 59 0
* 1 0
* 5 13321
= 13320 13322
ind 84
* 69 0
= 13325 1
* 5 0
* 17 0
= 13328 70
= 1 13327
mul0 1
law 13331
refl 13321
law 13333
subst 13330 13321 0 13332 13334
refl 13327
law 13336
subst 13329 0 13321 13335 13337
= 1 13328
mul0 5
law 13340
subst 13339 13327 0 13341 13337
subst 11145 13327 13322 13338 13342
mul0 59
law 13344
subst 13326 0 13322 13343 13345
mp 13323 13324 13346
* 537 6
= 13348 1
+ 82 69
* 537 5
+ 13351 537
= 13352 1
+ 83 69
+ 10305 537
= 13355 1
+ 59 5
* 17 13357
+ 69 17
* 112 13359
= 13360 443
* 17 6
= 1 13362
mulS 5 1
law 13364
refl 13315
law 13366
subst 13363 13315 13357 13365 13367
refl 13358
law 13369
subst 13361 13357 13315 13368 13370
= 1 13360
+ 69 1
* 112 13373
+ 10305 443
= 13374 13375
spec 7845 59 7846
spec 13376 5 13377
subst 13372 13358 13354 13378 13370
subst 13356 13358 13316 13371 13379
= 13352 9362
refl 13350
law 13382
subst 13381 82 83 1328 13383
subst 13353 13354 13316 13380 13384
mulS 69 1
law 13386
subst 13349 13350 13316 13385 13387
intro 13388
gen 13389
mp 13319 13347 13390
gen 13391
gen 13392
mp 87 13313 13393
intro 13394
* 1950 5
= 13396 1
* 1 18
* 5 1950
= 13399 1
+ 3145 64
+ 7619 7643
= 13402 1
+ 70 64
+ 148 7643
+ 148 1
= 13405 13406
spec 66 1 1328
spec 65 5 13408
refl 13404
law 13410
subst 13407 64 59 13409 13411
+ 1 7643
= 13402 13413
spec 65 17 13408
refl 13401
law 13416
subst 13414 3145 70 13415 13417
subst 13403 13404 77 13412 13418
* 5 113
+ 7619 59
= 13420 13421
spec 73 17 7032
spec 13422 5 13423
subst 13400 13401 77 13419 13424
* 1950 1
* 1 1950
= 13426 13427
spec 66 18 1328
spec 13428 1 13429
subst 13397 13398 77 13425 13430
gen 13431
gen 13432
gen 13433
mp 81 13395 13434
intro 13435
* 17 12519
* 17 193
+ 69 13438
= 13437 13439
imp 72 13440
all 13441
* 5 9614
+ 59 13327
= 13443 13444
ind 72
* 17 9582
= 13447 1
= 69 1
+ 59 0
+ 69 0
= 13451 13373
refl 13450
law 13453
subst 13452 0 13327 13342 13454
= 1 13451
add0 59
law 13457
subst 13456 13450 59 13458 13454
subst 13449 13450 13444 13455 13459
= 13447 70
refl 13443
law 13462
subst 13461 9614 1 9618 13463
subst 13448 59 13444 13460 13464
mp 13445 13446 13465
* 112 12533
= 13467 1
* 17 9
* 112 346
= 13470 1
+ 68 17
* 112 18
+ 13473 112
= 13474 1
+ 71 17
+ 537 148
+ 13477 112
= 13478 1
+ 70 17
+ 69 13480
+ 148 112
+ 537 13482
+ 537 1
= 13483 13484
* 112 6
= 1 13486
mulS 17 1
law 13488
refl 13438
law 13490
subst 13487 13438 13480 13489 13491
refl 13481
law 13493
subst 13485 13480 13438 13492 13494
+ 13477 1
+ 537 13406
= 13496 13497
+ 7614 5
+ 13499 1
+ 7614 8
= 13500 13501
all 13502
spec 23 69 1328
spec 13503 70 13504
spec 13498 17 13505
subst 13479 13481 13439 13495 13506
= 13474 4683
refl 13472
law 13509
subst 13508 68 71 1328 13510
subst 13475 13476 13439 13507 13511
mulS 17 8
law 13513
subst 13471 13472 13439 13512 13514
= 13467 443
addS 5 1
law 13517
refl 13437
law 13519
subst 13516 12519 9 13518 13520
subst 13468 13469 13439 13515 13521
intro 13522
gen 13523
mp 13442 13466 13524
gen 13525
gen 13526
mp 75 13436 13527
intro 13528
= 13315 11171
imp 65 13530
all 13531
= 13321 48
ind 65
= 13327 1
* 0 5
= 1 13536
spec 49 1 1328
refl 48
law 13539
subst 13537 48 0 13538 13540
subst 13535 0 48 13541 13332
mp 13533 13534 13542
= 13362 1
= 13359 1
+ 64 5
* 6 17
= 1 13547
spec 62 1 1328
spec 61 5 13549
refl 11171
law 13551
subst 13548 11171 13546 13550 13552
= 13359 42
refl 13357
law 13555
subst 13554 59 64 1328 13556
subst 13545 13546 11171 13553 13557
subst 13544 13357 11171 13558 13365
intro 13559
gen 13560
mp 13532 13543 13561
gen 13562
mp 67 13529 13563
intro 13564
* 6 193
+ 13315 193
= 13566 13567
imp 61 13568
all 13569
+ 13321 0
= 11295 13571
ind 61
= 11299 1
+ 13327 0
= 1 13575
add0 13321
law 13577
refl 13571
law 13579
subst 13576 13571 13321 13578 13580
subst 11145 13321 13571 13581 13335
subst 13574 0 13571 13582 11303
mp 13572 13573 13583
* 168 6
= 13585 1
+ 9839 168
= 13587 1
+ 60 6
+ 69 5
+ 13590 168
= 13591 1
+ 60 5
s 13593
+ 13590 17
s 13595
= 13596 1
+ 13357 1
s 13598
+ 13359 5
s 13600
= 13601 1
+ 13357 193
+ 13359 6
= 13604 12521
refl 13603
law 13606
subst 13605 13357 13315 13368 13607
= 1 13604
addS 13357 1
law 13610
subst 13609 13603 13599 13611 13607
subst 13602 13603 13567 13608 13612
= 13596 193
+ 13590 1
+ 13373 5
= 13615 13616
+ 631 1
+ 13484 5
= 13618 13619
all 13620
spec 29 59 1328
spec 13621 1 13622
spec 13617 5 13623
refl 13594
law 13625
subst 13614 13593 13598 13624 13626
subst 13597 13599 13567 13613 13627
addS 60 5
law 13629
subst 13592 13594 13567 13628 13630
= 13587 12525
subst 13632 58 60 1328 11423
subst 13588 13589 13567 13631 13633
mulS 6 1
law 13635
subst 13586 11421 13567 13634 13636
intro 13637
gen 13638
mp 13570 13584 13639
gen 13640
mp 63 13565 13641
intro 13642
* 51 193
= 13644 193
imp 56 13645
all 13646
= 12174 0
ind 56
mp 13648 13649 12258
* 51 6
= 13651 1
+ 55 51
+ 222 51
= 13654 1
+ 55 0
s 13656
+ 222 0
s 13658
= 13659 1
s 55
= 223 193
refl 13661
law 13663
subst 13662 55 1 1328 13664
= 13659 193
add0 55
law 13667
refl 13657
law 13669
subst 13666 13656 55 13668 13670
subst 13660 13661 193 13665 13671
addS 55 0
law 13673
subst 13655 13657 193 13672 13674
mulS 51 1
law 13676
subst 13652 13653 193 13675 13677
intro 13678
gen 13679
mp 13647 13650 13680
mp 57 13643 13681
intro 13682
= 6978 1
+ 13321 1
+ 13327 5
= 13686 1
= 13686 13
refl 13685
law 13689
subst 13688 13321 0 13332 13690
subst 13687 2 1 13301 13691
mulS 1 0
law 13693
subst 13684 13685 1 13692 13694
gen 13695
mp 54 13683 13696
intro 13697
* 0 193
= 13699 0
imp 49 13700
all 13701
* 0 0
= 13703 0
ind 49
mul0 0
law 13706
mp 13704 13705 13707
* 0 6
= 13709 1
+ 48 0
+ 13536 0
= 13712 1
add0 48
law 13714
subst 13713 48 0 1328 13715
mulS 0 1
law 13717
subst 13710 13711 0 13716 13718
intro 13719
gen 13720
mp 13702 13708 13721
mp 50 13698 13722
intro 13723
= 113 25
imp 13725 5724
= 128 8
= 127 5
imp 13727 13728
all 13729
spec 40 17 1328
spec 13730 5 13731
spec 13726 1 13732
= 135 1
= 12580 1
spec 14 5 9610
subst 13735 13 8 13736 1328
subst 13734 42 8 13737 12616
mp 36 13733 13738
intro 13739
gen 13740
gen 13741
gen 13742
mp 47 13724 13743
intro 13744
+ 17 193
= 13746 12519
imp 13747 37
imp 38 13748
all 13749
= 9582 9614
imp 13751 104
ind 38
subst 13281 9614 1 9618 1328
subst 3819 9582 1 13754 12538
intro 13755
mp 13752 13753 13756
= 12576 9
inj 25 8
law 13759
+ 112 6
= 13761 1
subst 13762 12519 9 13518 1328
= 1 13761
addS 17 1
law 13765
refl 13746
law 13767
subst 13764 13746 12576 13766 13768
subst 12578 13746 9 13763 13769
mp 13758 13760 13770
mp 36 1328 13771
intro 13772
intro 13773
gen 13774
mp 13750 13757 13775
gen 13776
gen 13777
mp 41 13745 13778
intro 13779
+ 112 18
= 13781 1
+ 1950 5
= 13783 1
+ 6936 1
+ 17 112
+ 13786 1
= 13787 7688
spec 6884 17 6885
spec 13788 1 13789
= 13783 13
spec 4684 5 4685
refl 19
law 13793
subst 13791 18 6936 13792 13794
subst 13784 13785 31 13790 13795
= 1 13783
+ 1950 1
= 13798 7687
spec 7712 5 7713
spec 13799 1 13800
subst 13797 19 20 13801 13794
subst 13782 19 31 13796 13802
gen 13803
gen 13804
gen 13805
mp 35 13780 13806
intro 13807
+ 17 13
+ 135 17
= 1 13810
spec 7712 1 7713
spec 6883 5 13812
refl 26
law 13814
subst 13811 26 13809 13813 13815
= 13781 113
refl 20
law 13818
subst 13817 8 13 7195 13819
subst 13782 13809 26 13816 13820
subst 13784 20 26 13821 13801
gen 13822
gen 13823
gen 13824
mp 30 13808 13825
intro 13826
+ 18 193
+ 17 12519
= 13828 13829
imp 21 13830
all 13831
+ 8 0
+ 5 9614
= 13833 13834
ind 21
+ 18 0
= 13837 1
= 18 25
= 1 9582
refl 9614
law 13841
subst 13840 9614 1 9618 13842
refl 8
law 13844
subst 13839 1 9614 13843 13845
add0 8
law 13847
subst 13838 8 13834 13846 13848
mp 13835 13836 13849
+ 1950 6
= 13851 1
s 19
s 13783
= 13854 1
s 20
s 13781
= 13857 1
+ 17 9
+ 112 346
= 13860 113
= 1 12533
subst 13862 12519 9 13518 12549
refl 13859
law 13864
subst 13861 9 12519 13863 13865
= 1 13860
addS 17 8
law 13868
subst 13867 13859 13856 13869 13865
subst 13858 13859 13829 13866 13870
= 13854 193
refl 13853
law 13873
subst 13872 19 20 1328 13874
subst 13855 13856 13829 13871 13875
addS 18 1
law 13877
subst 13852 13853 13829 13876 13878
intro 13879
gen 13880
mp 13832 13850 13881
gen 13882
gen 13883
mp 24 13827 13884
intro 13885
= 12519 9552
imp 14 13887
all 13888
= 9614 2
ind 14
+ 0 5
= 1 13892
refl 2
law 13894
subst 13893 2 1 13301 13895
subst 13279 1 2 13896 9618
mp 13890 13891 13897
= 346 1
s 13
= 1 9555
spec 11 1 1328
spec 10 5 13902
subst 13901 9552 13900 13903 9630
= 346 193
refl 9
law 13906
subst 13905 8 13 1328 13907
subst 13899 13900 9552 13904 13908
subst 12534 9 9552 13909 13518
intro 13910
gen 13911
mp 13889 13898 13912
gen 13913
mp 16 13886 13914
intro 13915
+ 6 193
s 12519
= 13917 13918
imp 10 13919
all 13920
+ 193 0
= 13922 9615
ind 10
+ 6 0
= 13925 1
subst 12470 1 9614 13843 12495
add0 193
law 13928
subst 13926 193 9615 13927 13929
mp 13923 13924 13930
+ 168 6
= 13932 1
s 7
s 9558
= 13935 1
s 9
s 346
= 13938 193
refl 13937
law 13940
subst 13939 9 12519 13863 13941
= 13935 193
refl 13934
law 13944
subst 13943 7 9 1328 13945
subst 13936 13937 13918 13942 13946
addS 6 1
law 13948
subst 13933 13934 13918 13947 13949
intro 13950
gen 13951
mp 13921 13931 13952
gen 13953
mp 12 13916 13954
intro 13955
+ 0 193
= 13957 193
imp 3 13958
all 13959
= 12248 0
ind 3
mp 13961 13962 12250
+ 0 6
= 13964 1
s 2
s 13892
= 13967 193
refl 13966
law 13969
subst 13968 2 1 1328 13970
addS 0 1
law 13972
subst 13965 13966 193 13971 13973
intro 13974
gen 13975
mp 13960 13963 13976
mp 4 13956 13977"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n5))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n7)))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7)))))))))))))))))) :=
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
