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
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
v n4
s 29
+ 30 1
s 3
* 32 12
s 33
= 31 34
imp 35 5
all 36
imp 37 5
* 1 34
+ 39 29
= 19 40
imp 41 5
all 42
imp 43 5
imp 44 5
imp 38 45
imp 46 5
s 12
+ 48 1
v n6
= 49 50
imp 51 5
all 52
imp 53 5
s 19
+ 55 1
s 0
* 57 29
s 58
= 56 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 19
= 3 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
v n15
* 32 73
s 74
= 56 75
imp 76 5
all 77
imp 78 5
v n16
* 1 75
+ 81 19
= 80 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 79 87
imp 88 5
v n10
s 90
+ 91 1
= 92 3
imp 93 5
all 94
imp 95 5
= 1 9
imp 96 97
+ 3 1
= 99 90
imp 100 5
all 101
imp 102 5
v n8
+ 104 0
v n13
= 105 106
s 10
+ 108 1
= 109 14
imp 110 5
all 111
imp 112 5
+ 20 10
= 19 114
imp 115 5
all 116
imp 117 5
imp 118 5
imp 113 119
imp 120 5
v n18
= 56 122
imp 123 5
all 124
imp 125 5
* 55 0
s 127
= 49 128
imp 129 5
all 130
imp 131 5
* 1 128
+ 133 12
= 29 134
imp 135 5
all 136
imp 137 5
imp 138 5
imp 132 139
imp 140 5
* 55 12
s 142
+ 143 1
s 55
* 145 0
s 146
= 144 147
imp 148 5
all 149
imp 150 5
* 1 147
+ 152 142
= 29 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 151 158
imp 159 5
imp 141 160
imp 126 161
all 162
all 163
+ 32 1
s 80
* 166 12
s 167
= 165 168
imp 169 5
all 170
imp 171 5
* 1 168
+ 173 3
= 19 174
imp 175 5
all 176
imp 177 5
imp 178 5
imp 172 179
imp 180 5
imp 181 5
imp 164 182
imp 183 5
imp 184 5
imp 121 185
imp 186 5
imp 187 5
all 188
imp 189 5
imp 190 5
all 191
imp 192 5
= 56 106
imp 194 5
all 195
imp 196 5
imp 197 161
all 198
all 199
v n11
s 201
* 202 12
s 203
= 31 204
imp 205 5
all 206
imp 207 5
* 1 204
+ 209 29
= 19 210
imp 211 5
all 212
imp 213 5
imp 214 5
imp 208 215
imp 216 5
imp 217 5
imp 200 218
imp 219 5
imp 220 5
imp 121 221
imp 222 5
imp 223 5
all 224
imp 225 5
imp 226 5
all 227
imp 228 5
= 56 104
imp 230 5
all 231
imp 232 5
imp 233 161
all 234
all 235
+ 57 1
s 50
* 238 12
s 239
= 237 240
imp 241 5
all 242
imp 243 5
* 1 240
+ 245 0
= 19 246
imp 247 5
all 248
imp 249 5
imp 250 5
imp 244 251
imp 252 5
imp 253 5
imp 236 254
imp 255 5
imp 256 5
imp 121 257
imp 258 5
imp 259 5
all 260
imp 261 5
imp 262 5
all 263
imp 264 5
* 12 1
* 266 29
= 267 19
imp 268 5
imp 265 269
imp 270 5
imp 271 5
imp 229 272
imp 273 5
imp 274 5
imp 193 275
imp 276 5
imp 277 5
imp 107 278
imp 279 5
imp 280 5
all 281
imp 282 5
imp 283 5
all 284
imp 285 5
imp 286 5
all 287
imp 288 5
imp 289 5
all 290
imp 291 5
imp 103 292
imp 293 5
imp 98 294
imp 295 5
= 19 266
imp 297 5
imp 296 298
imp 299 5
imp 300 5
imp 89 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
+ 19 12
s 310
+ 311 1
s 57
* 313 29
s 314
= 312 315
imp 316 5
all 317
imp 318 5
* 1 315
+ 320 310
= 3 321
imp 322 5
all 323
imp 324 5
imp 325 5
imp 319 326
imp 327 5
imp 328 5
imp 309 329
imp 330 5
imp 331 5
imp 72 332
imp 333 5
imp 334 5
all 335
imp 336 5
imp 337 5
all 338
imp 339 5
imp 54 340
all 341
imp 342 5
imp 47 343
imp 344 5
imp 345 5
imp 28 346
imp 347 5
imp 348 5
all 349
imp 350 5
imp 351 5
all 352
imp 353 5
= 237 34
imp 355 5
all 356
imp 357 5
+ 39 0
= 19 359
imp 360 5
all 361
imp 362 5
imp 363 5
imp 358 364
imp 365 5
* 32 106
s 367
= 56 368
imp 369 5
all 370
imp 371 5
v n14
* 1 368
+ 374 19
= 373 375
imp 376 5
all 377
imp 378 5
imp 379 5
imp 372 380
imp 381 5
imp 382 301
imp 383 5
imp 384 5
all 385
imp 386 5
imp 387 5
all 388
imp 389 5
imp 390 329
imp 391 5
imp 392 5
imp 72 393
imp 394 5
imp 395 5
all 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 54 401
all 402
imp 403 5
imp 366 404
imp 405 5
imp 406 5
imp 28 407
imp 408 5
imp 409 5
all 410
imp 411 5
imp 412 5
all 413
imp 414 5
* 19 0
+ 1 416
= 12 417
imp 415 418
imp 354 419
imp 8 420
all 421
all 422
all 423
= 31 240
imp 425 5
all 426
imp 427 5
+ 245 29
= 19 429
imp 430 5
all 431
imp 432 5
imp 433 5
imp 428 434
imp 435 5
v n7
= 49 437
imp 438 5
all 439
imp 440 5
* 32 373
s 442
= 56 443
imp 444 5
all 445
imp 446 5
* 1 443
+ 448 19
= 73 449
imp 450 5
all 451
imp 452 5
imp 453 5
imp 447 454
imp 455 5
+ 202 1
= 457 3
imp 458 5
all 459
imp 460 5
imp 461 97
= 99 201
imp 463 5
all 464
imp 465 5
= 105 373
v n19
= 56 468
imp 469 5
all 470
imp 471 5
imp 472 161
all 473
all 474
v n17
s 476
* 477 12
s 478
= 165 479
imp 480 5
all 481
imp 482 5
* 1 479
+ 484 3
= 19 485
imp 486 5
all 487
imp 488 5
imp 489 5
imp 483 490
imp 491 5
imp 492 5
imp 475 493
imp 494 5
imp 495 5
imp 121 496
imp 497 5
imp 498 5
all 499
imp 500 5
imp 501 5
all 502
imp 503 5
imp 504 275
imp 505 5
imp 506 5
imp 467 507
imp 508 5
imp 509 5
all 510
imp 511 5
imp 512 5
all 513
imp 514 5
imp 515 5
all 516
imp 517 5
imp 518 5
all 519
imp 520 5
imp 466 521
imp 522 5
imp 462 523
imp 524 5
imp 525 298
imp 526 5
imp 527 5
imp 456 528
imp 529 5
imp 530 5
all 531
imp 532 5
imp 533 5
all 534
imp 535 5
imp 536 329
imp 537 5
imp 538 5
imp 72 539
imp 540 5
imp 541 5
all 542
imp 543 5
imp 544 5
all 545
imp 546 5
imp 441 547
all 548
imp 549 5
imp 436 550
imp 551 5
imp 552 5
imp 28 553
imp 554 5
imp 555 5
all 556
imp 557 5
imp 558 5
all 559
imp 560 5
v n12
* 32 562
s 563
= 56 564
imp 565 5
all 566
imp 567 5
* 1 564
+ 569 19
= 106 570
imp 571 5
all 572
imp 573 5
imp 574 5
imp 568 575
imp 576 5
imp 577 528
imp 578 5
imp 579 5
all 580
imp 581 5
imp 582 5
all 583
imp 584 5
imp 585 329
imp 586 5
imp 587 5
imp 72 588
imp 589 5
imp 590 5
all 591
imp 592 5
imp 593 5
all 594
imp 595 5
imp 441 596
all 597
imp 598 5
imp 253 599
imp 600 5
imp 601 5
imp 28 602
imp 603 5
imp 604 5
all 605
imp 606 5
imp 607 5
all 608
imp 609 5
* 0 19
+ 1 611
= 12 612
imp 613 5
imp 610 614
imp 615 5
imp 616 5
imp 561 617
imp 618 5
imp 619 5
all 620
imp 621 5
imp 622 5
all 623
imp 624 5
imp 424 625
all 626
all 627
all 628
all 629
all 630
all 631
= 109 12
imp 633 5
all 634
imp 635 5
+ 1 1
= 12 637
imp 638 5
all 639
imp 640 5
imp 641 5
= 457 50
imp 643 5
all 644
imp 645 5
imp 646 97
+ 50 1
= 648 201
imp 649 5
all 650
imp 651 5
v n9
+ 653 0
= 654 373
= 56 373
imp 656 5
all 657
imp 658 5
imp 659 161
all 660
all 661
s 562
* 663 12
s 664
= 31 665
imp 666 5
all 667
imp 668 5
* 1 665
+ 670 29
= 19 671
imp 672 5
all 673
imp 674 5
imp 675 5
imp 669 676
imp 677 5
imp 678 5
imp 662 679
imp 680 5
imp 681 5
imp 121 682
imp 683 5
imp 684 5
all 685
imp 686 5
imp 687 5
all 688
imp 689 5
imp 690 272
imp 691 5
imp 692 5
imp 504 693
imp 694 5
imp 695 5
imp 655 696
imp 697 5
imp 698 5
all 699
imp 700 5
imp 701 5
all 702
imp 703 5
imp 704 5
all 705
imp 706 5
imp 707 5
all 708
imp 709 5
imp 652 710
imp 711 5
imp 647 712
imp 713 5
= 50 637
imp 715 5
all 716
imp 717 5
= 19 1
imp 718 719
imp 718 5
= 19 9
imp 721 722
imp 723 5
imp 720 724
imp 725 5
imp 726 5
imp 714 727
imp 728 5
imp 729 5
all 730
imp 731 5
= 165 10
imp 733 5
all 734
imp 735 5
imp 736 97
= 11 3
imp 738 5
all 739
imp 740 5
+ 10 0
= 742 104
= 165 204
imp 744 5
all 745
imp 746 5
+ 209 3
= 19 748
imp 749 5
all 750
imp 751 5
imp 752 5
imp 747 753
imp 754 5
imp 755 5
imp 200 756
imp 757 5
imp 758 5
imp 121 759
imp 760 5
imp 761 5
all 762
imp 763 5
imp 764 5
all 765
imp 766 5
= 56 10
imp 768 5
all 769
imp 770 5
imp 771 161
all 772
all 773
* 108 12
s 775
= 31 776
imp 777 5
all 778
imp 779 5
* 1 776
+ 781 29
= 19 782
imp 783 5
all 784
imp 785 5
imp 786 5
imp 780 787
imp 788 5
imp 789 5
imp 774 790
imp 791 5
imp 792 5
imp 121 793
imp 794 5
imp 795 5
all 796
imp 797 5
imp 798 5
all 799
imp 800 5
imp 801 272
imp 802 5
imp 803 5
imp 767 804
imp 805 5
imp 806 5
imp 743 807
imp 808 5
imp 809 5
all 810
imp 811 5
imp 812 5
all 813
imp 814 5
imp 815 5
all 816
imp 817 5
imp 818 5
all 819
imp 820 5
imp 741 821
imp 822 5
imp 737 823
imp 824 5
imp 825 298
imp 826 5
imp 827 5
imp 732 828
imp 829 5
imp 830 5
all 831
imp 832 5
imp 833 5
all 834
imp 835 5
imp 836 329
imp 837 5
imp 838 5
imp 72 839
imp 840 5
imp 841 5
all 842
imp 843 5
imp 844 5
all 845
imp 846 5
imp 54 847
all 848
imp 849 5
imp 47 850
imp 851 5
imp 852 5
imp 28 853
imp 854 5
imp 855 5
all 856
imp 857 5
imp 858 5
all 859
imp 860 5
imp 721 719
imp 718 722
imp 863 5
imp 862 864
imp 865 5
imp 866 5
imp 714 867
imp 868 5
imp 869 5
all 870
imp 871 5
imp 872 828
imp 873 5
imp 874 5
all 875
imp 876 5
imp 877 5
all 878
imp 879 5
imp 880 329
imp 881 5
imp 882 5
imp 72 883
imp 884 5
imp 885 5
all 886
imp 887 5
imp 888 5
all 889
imp 890 5
imp 54 891
all 892
imp 893 5
imp 366 894
imp 895 5
imp 896 5
imp 28 897
imp 898 5
imp 899 5
all 900
imp 901 5
imp 902 5
all 903
imp 904 5
+ 1 19
= 12 906
imp 907 5
imp 905 908
imp 909 5
imp 910 5
imp 861 911
imp 912 5
imp 913 5
all 914
imp 915 5
imp 916 5
all 917
imp 918 5
imp 642 919
imp 636 920
all 921
= 90 637
imp 923 5
all 924
imp 925 5
imp 926 5
= 2 106
imp 928 5
all 929
imp 930 5
v n23
* 32 932
s 933
= 56 934
imp 935 5
all 936
imp 937 5
v n24
* 1 934
+ 940 19
= 939 941
imp 942 5
all 943
imp 944 5
imp 945 5
imp 938 946
imp 947 5
imp 948 301
imp 949 5
imp 950 5
all 951
imp 952 5
imp 953 5
all 954
imp 955 5
imp 956 329
imp 957 5
imp 958 5
imp 72 959
imp 960 5
imp 961 5
all 962
imp 963 5
imp 964 5
all 965
imp 966 5
imp 54 967
all 968
imp 969 5
imp 47 970
imp 971 5
imp 972 5
imp 28 973
imp 974 5
imp 975 5
all 976
imp 977 5
imp 978 5
all 979
imp 980 5
v n21
* 32 982
s 983
= 56 984
imp 985 5
all 986
imp 987 5
v n22
* 1 984
+ 990 19
= 989 991
imp 992 5
all 993
imp 994 5
imp 995 5
imp 988 996
imp 997 5
imp 998 301
imp 999 5
imp 1000 5
all 1001
imp 1002 5
imp 1003 5
all 1004
imp 1005 5
imp 1006 329
imp 1007 5
imp 1008 5
imp 72 1009
imp 1010 5
imp 1011 5
all 1012
imp 1013 5
imp 1014 5
all 1015
imp 1016 5
imp 54 1017
all 1018
imp 1019 5
imp 366 1020
imp 1021 5
imp 1022 5
imp 28 1023
imp 1024 5
imp 1025 5
all 1026
imp 1027 5
imp 1028 5
all 1029
imp 1030 5
* 19 201
+ 1 1032
= 12 1033
imp 1031 1034
imp 981 1035
imp 931 1036
all 1037
all 1038
all 1039
= 92 665
imp 1041 5
all 1042
imp 1043 5
+ 670 90
= 19 1045
imp 1046 5
all 1047
imp 1048 5
imp 1049 5
imp 1044 1050
imp 1051 5
= 49 106
imp 1053 5
all 1054
imp 1055 5
s 122
+ 1057 1
= 1058 50
imp 1059 5
all 1060
imp 1061 5
imp 1062 97
= 648 122
imp 1064 5
all 1065
imp 1066 5
= 654 982
v n26
= 56 1069
imp 1070 5
all 1071
imp 1072 5
imp 1073 161
all 1074
all 1075
s 939
* 1077 12
s 1078
= 165 1079
imp 1080 5
all 1081
imp 1082 5
* 1 1079
+ 1084 3
= 19 1085
imp 1086 5
all 1087
imp 1088 5
imp 1089 5
imp 1083 1090
imp 1091 5
imp 1092 5
imp 1076 1093
imp 1094 5
imp 1095 5
imp 121 1096
imp 1097 5
imp 1098 5
all 1099
imp 1100 5
imp 1101 5
all 1102
imp 1103 5
imp 1104 693
imp 1105 5
imp 1106 5
imp 1068 1107
imp 1108 5
imp 1109 5
all 1110
imp 1111 5
imp 1112 5
all 1113
imp 1114 5
imp 1115 5
all 1116
imp 1117 5
imp 1118 5
all 1119
imp 1120 5
imp 1067 1121
imp 1122 5
imp 1063 1123
imp 1124 5
imp 1125 727
imp 1126 5
imp 1127 5
all 1128
imp 1129 5
v n20
* 32 1131
s 1132
= 49 1133
imp 1134 5
all 1135
imp 1136 5
* 1 1133
+ 1138 12
= 982 1139
imp 1140 5
all 1141
imp 1142 5
imp 1143 5
imp 1137 1144
imp 1145 5
imp 1146 298
imp 1147 5
imp 1148 5
imp 1130 1149
imp 1150 5
imp 1151 5
all 1152
imp 1153 5
imp 1154 5
all 1155
imp 1156 5
imp 1157 329
imp 1158 5
imp 1159 5
imp 72 1160
imp 1161 5
imp 1162 5
all 1163
imp 1164 5
imp 1165 5
all 1166
imp 1167 5
imp 1056 1168
all 1169
imp 1170 5
imp 1052 1171
imp 1172 5
imp 1173 5
imp 28 1174
imp 1175 5
imp 1176 5
all 1177
imp 1178 5
imp 1179 5
all 1180
imp 1181 5
s 653
+ 1183 1
= 1184 665
imp 1185 5
all 1186
imp 1187 5
+ 670 653
= 19 1189
imp 1190 5
all 1191
imp 1192 5
imp 1193 5
imp 1188 1194
imp 1195 5
imp 1125 867
imp 1197 5
imp 1198 5
all 1199
imp 1200 5
imp 1201 1149
imp 1202 5
imp 1203 5
all 1204
imp 1205 5
imp 1206 5
all 1207
imp 1208 5
imp 1209 329
imp 1210 5
imp 1211 5
imp 72 1212
imp 1213 5
imp 1214 5
all 1215
imp 1216 5
imp 1217 5
all 1218
imp 1219 5
imp 1056 1220
all 1221
imp 1222 5
imp 1196 1223
imp 1224 5
imp 1225 5
imp 28 1226
imp 1227 5
imp 1228 5
all 1229
imp 1230 5
imp 1231 5
all 1232
imp 1233 5
s 104
+ 1235 1
= 1236 665
imp 1237 5
all 1238
imp 1239 5
+ 670 104
= 19 1241
imp 1242 5
all 1243
imp 1244 5
imp 1245 5
imp 1240 1246
imp 1247 5
* 32 122
s 1249
= 49 1250
imp 1251 5
all 1252
imp 1253 5
* 1 1250
+ 1255 12
= 468 1256
imp 1257 5
all 1258
imp 1259 5
imp 1260 5
imp 1254 1261
imp 1262 5
imp 1263 298
imp 1264 5
imp 1265 5
imp 1130 1266
imp 1267 5
imp 1268 5
all 1269
imp 1270 5
imp 1271 5
all 1272
imp 1273 5
imp 1274 329
imp 1275 5
imp 1276 5
imp 72 1277
imp 1278 5
imp 1279 5
all 1280
imp 1281 5
imp 1282 5
all 1283
imp 1284 5
imp 1056 1285
all 1286
imp 1287 5
imp 1248 1288
imp 1289 5
imp 1290 5
imp 28 1291
imp 1292 5
imp 1293 5
all 1294
imp 1295 5
imp 1296 5
all 1297
imp 1298 5
s 437
+ 1300 1
= 1301 665
imp 1302 5
all 1303
imp 1304 5
+ 670 437
= 19 1306
imp 1307 5
all 1308
imp 1309 5
imp 1310 5
imp 1305 1311
imp 1312 5
imp 1201 1266
imp 1314 5
imp 1315 5
all 1316
imp 1317 5
imp 1318 5
all 1319
imp 1320 5
imp 1321 329
imp 1322 5
imp 1323 5
imp 72 1324
imp 1325 5
imp 1326 5
all 1327
imp 1328 5
imp 1329 5
all 1330
imp 1331 5
imp 1056 1332
all 1333
imp 1334 5
imp 1313 1335
imp 1336 5
imp 1337 5
imp 28 1338
imp 1339 5
imp 1340 5
all 1341
imp 1342 5
imp 1343 5
all 1344
imp 1345 5
+ 238 1
= 1347 665
imp 1348 5
all 1349
imp 1350 5
+ 670 50
= 19 1352
imp 1353 5
all 1354
imp 1355 5
imp 1356 5
imp 1351 1357
imp 1358 5
= 56 1133
imp 1360 5
all 1361
imp 1362 5
+ 1138 19
= 982 1364
imp 1365 5
all 1366
imp 1367 5
imp 1368 5
imp 1363 1369
imp 1370 5
+ 477 1
= 1372 3
imp 1373 5
all 1374
imp 1375 5
imp 1376 97
= 99 476
imp 1378 5
all 1379
imp 1380 5
= 105 1131
v n25
= 56 1383
imp 1384 5
all 1385
imp 1386 5
imp 1387 161
all 1388
all 1389
s 932
* 1391 12
s 1392
= 165 1393
imp 1394 5
all 1395
imp 1396 5
* 1 1393
+ 1398 3
= 19 1399
imp 1400 5
all 1401
imp 1402 5
imp 1403 5
imp 1397 1404
imp 1405 5
imp 1406 5
imp 1390 1407
imp 1408 5
imp 1409 5
imp 121 1410
imp 1411 5
imp 1412 5
all 1413
imp 1414 5
imp 1415 5
all 1416
imp 1417 5
imp 1418 275
imp 1419 5
imp 1420 5
imp 1382 1421
imp 1422 5
imp 1423 5
all 1424
imp 1425 5
imp 1426 5
all 1427
imp 1428 5
imp 1429 5
all 1430
imp 1431 5
imp 1432 5
all 1433
imp 1434 5
imp 1381 1435
imp 1436 5
imp 1377 1437
imp 1438 5
imp 1439 298
imp 1440 5
imp 1441 5
imp 1371 1442
imp 1443 5
imp 1444 5
all 1445
imp 1446 5
imp 1447 5
all 1448
imp 1449 5
imp 1450 329
imp 1451 5
imp 1452 5
imp 72 1453
imp 1454 5
imp 1455 5
all 1456
imp 1457 5
imp 1458 5
all 1459
imp 1460 5
imp 1056 1461
all 1462
imp 1463 5
imp 1359 1464
imp 1465 5
imp 1466 5
imp 28 1467
imp 1468 5
imp 1469 5
all 1470
imp 1471 5
imp 1472 5
all 1473
imp 1474 5
= 165 665
imp 1476 5
all 1477
imp 1478 5
+ 670 3
= 19 1480
imp 1481 5
all 1482
imp 1483 5
imp 1484 5
imp 1479 1485
imp 1486 5
= 56 1250
imp 1488 5
all 1489
imp 1490 5
+ 1255 19
= 468 1492
imp 1493 5
all 1494
imp 1495 5
imp 1496 5
imp 1491 1497
imp 1498 5
imp 1499 1442
imp 1500 5
imp 1501 5
all 1502
imp 1503 5
imp 1504 5
all 1505
imp 1506 5
imp 1507 329
imp 1508 5
imp 1509 5
imp 72 1510
imp 1511 5
imp 1512 5
all 1513
imp 1514 5
imp 1515 5
all 1516
imp 1517 5
imp 1056 1518
all 1519
imp 1520 5
imp 1487 1521
imp 1522 5
imp 1523 5
imp 28 1524
imp 1525 5
imp 1526 5
all 1527
imp 1528 5
imp 1529 5
all 1530
imp 1531 5
imp 1130 828
imp 1533 5
imp 1534 5
all 1535
imp 1536 5
imp 1537 5
all 1538
imp 1539 5
imp 1540 329
imp 1541 5
imp 1542 5
imp 72 1543
imp 1544 5
imp 1545 5
all 1546
imp 1547 5
imp 1548 5
all 1549
imp 1550 5
imp 1056 1551
all 1552
imp 1553 5
imp 678 1554
imp 1555 5
imp 1556 5
imp 28 1557
imp 1558 5
imp 1559 5
all 1560
imp 1561 5
imp 1562 5
all 1563
imp 1564 5
= 237 665
imp 1566 5
all 1567
imp 1568 5
+ 670 0
= 19 1570
imp 1571 5
all 1572
imp 1573 5
imp 1574 5
imp 1569 1575
imp 1576 5
imp 1201 828
imp 1578 5
imp 1579 5
all 1580
imp 1581 5
imp 1582 5
all 1583
imp 1584 5
imp 1585 329
imp 1586 5
imp 1587 5
imp 72 1588
imp 1589 5
imp 1590 5
all 1591
imp 1592 5
imp 1593 5
all 1594
imp 1595 5
imp 1056 1596
all 1597
imp 1598 5
imp 1577 1599
imp 1600 5
imp 1601 5
imp 28 1602
imp 1603 5
imp 1604 5
all 1605
imp 1606 5
imp 1607 5
all 1608
imp 1609 5
+ 0 653
+ 12 201
* 562 3
+ 1612 1613
= 1611 1614
+ 19 104
+ 1 90
* 562 29
+ 1617 1618
= 1616 1619
+ 19 437
= 0 1621
+ 1 50
= 12 1623
imp 1624 5
imp 1622 1625
imp 1626 5
imp 1627 5
imp 1620 1628
imp 1629 5
imp 1630 5
imp 1615 1631
imp 1632 5
imp 1633 5
all 1634
imp 1635 5
imp 1636 5
all 1637
imp 1638 5
imp 1639 5
all 1640
imp 1641 5
imp 1642 5
all 1643
imp 1644 5
imp 1610 1645
imp 1565 1646
imp 1532 1647
imp 1475 1648
imp 1346 1649
imp 1299 1650
imp 1234 1651
imp 1182 1652
imp 1040 1653
imp 927 1654
all 1655
all 1656
all 1657
all 1658
all 1659
all 1660
all 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
all 1668
* 106 562
+ 90 1670
= 201 1671
+ 437 12
+ 3 0
* 562 653
+ 1674 1675
= 1673 1676
+ 29 19
* 562 104
+ 1678 1679
= 648 1680
+ 104 106
= 653 1682
+ 50 201
= 437 1684
+ 29 90
= 3 1686
+ 12 19
= 2 1688
imp 1687 1689
imp 1685 1690
imp 1683 1691
imp 1681 1692
imp 1677 1693
imp 1672 1694
all 1695
all 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
all 1707
all 1708
= 109 50
imp 1710 5
all 1711
imp 1712 5
= 2 653
imp 1714 5
all 1715
imp 1716 5
* 32 468
s 1718
= 56 1719
imp 1720 5
all 1721
imp 1722 5
* 1 1719
+ 1724 19
= 1131 1725
imp 1726 5
all 1727
imp 1728 5
imp 1729 5
imp 1723 1730
imp 1731 5
imp 1732 301
imp 1733 5
imp 1734 5
all 1735
imp 1736 5
imp 1737 5
all 1738
imp 1739 5
imp 1740 329
imp 1741 5
imp 1742 5
imp 72 1743
imp 1744 5
imp 1745 5
all 1746
imp 1747 5
imp 1748 5
all 1749
imp 1750 5
imp 54 1751
all 1752
imp 1753 5
imp 47 1754
imp 1755 5
imp 1756 5
imp 28 1757
imp 1758 5
imp 1759 5
all 1760
imp 1761 5
imp 1762 5
all 1763
imp 1764 5
* 32 476
s 1766
= 56 1767
imp 1768 5
all 1769
imp 1770 5
* 1 1767
+ 1772 19
= 122 1773
imp 1774 5
all 1775
imp 1776 5
imp 1777 5
imp 1771 1778
imp 1779 5
imp 1780 301
imp 1781 5
imp 1782 5
all 1783
imp 1784 5
imp 1785 5
all 1786
imp 1787 5
imp 1788 329
imp 1789 5
imp 1790 5
imp 72 1791
imp 1792 5
imp 1793 5
all 1794
imp 1795 5
imp 1796 5
all 1797
imp 1798 5
imp 54 1799
all 1800
imp 1801 5
imp 366 1802
imp 1803 5
imp 1804 5
imp 28 1805
imp 1806 5
imp 1807 5
all 1808
imp 1809 5
imp 1810 5
all 1811
imp 1812 5
* 19 437
+ 1 1814
= 12 1815
imp 1813 1816
imp 1765 1817
imp 1717 1818
all 1819
all 1820
all 1821
* 1235 12
s 1823
= 1347 1824
imp 1825 5
all 1826
imp 1827 5
* 1 1824
+ 1829 50
= 19 1830
imp 1831 5
all 1832
imp 1833 5
imp 1834 5
imp 1828 1835
imp 1836 5
= 49 653
imp 1838 5
all 1839
imp 1840 5
s 373
+ 1842 1
= 1843 50
imp 1844 5
all 1845
imp 1846 5
imp 1847 97
= 648 373
imp 1849 5
all 1850
imp 1851 5
= 654 476
= 56 989
imp 1854 5
all 1855
imp 1856 5
imp 1857 161
all 1858
all 1859
s 1131
* 1861 12
s 1862
= 165 1863
imp 1864 5
all 1865
imp 1866 5
* 1 1863
+ 1868 3
= 19 1869
imp 1870 5
all 1871
imp 1872 5
imp 1873 5
imp 1867 1874
imp 1875 5
imp 1876 5
imp 1860 1877
imp 1878 5
imp 1879 5
imp 121 1880
imp 1881 5
imp 1882 5
all 1883
imp 1884 5
imp 1885 5
all 1886
imp 1887 5
imp 1888 693
imp 1889 5
imp 1890 5
imp 1853 1891
imp 1892 5
imp 1893 5
all 1894
imp 1895 5
imp 1896 5
all 1897
imp 1898 5
imp 1899 5
all 1900
imp 1901 5
imp 1902 5
all 1903
imp 1904 5
imp 1852 1905
imp 1906 5
imp 1848 1907
imp 1908 5
imp 1909 727
imp 1910 5
imp 1911 5
all 1912
imp 1913 5
* 32 80
s 1915
= 49 1916
imp 1917 5
all 1918
imp 1919 5
* 1 1916
+ 1921 12
= 476 1922
imp 1923 5
all 1924
imp 1925 5
imp 1926 5
imp 1920 1927
imp 1928 5
imp 1929 298
imp 1930 5
imp 1931 5
imp 1914 1932
imp 1933 5
imp 1934 5
all 1935
imp 1936 5
imp 1937 5
all 1938
imp 1939 5
imp 1940 329
imp 1941 5
imp 1942 5
imp 72 1943
imp 1944 5
imp 1945 5
all 1946
imp 1947 5
imp 1948 5
all 1949
imp 1950 5
imp 1841 1951
all 1952
imp 1953 5
imp 1837 1954
imp 1955 5
imp 1956 5
imp 28 1957
imp 1958 5
imp 1959 5
all 1960
imp 1961 5
imp 1962 5
all 1963
imp 1964 5
= 165 1824
imp 1966 5
all 1967
imp 1968 5
+ 1829 3
= 19 1970
imp 1971 5
all 1972
imp 1973 5
imp 1974 5
imp 1969 1975
imp 1976 5
imp 1909 867
imp 1978 5
imp 1979 5
all 1980
imp 1981 5
imp 1982 1932
imp 1983 5
imp 1984 5
all 1985
imp 1986 5
imp 1987 5
all 1988
imp 1989 5
imp 1990 329
imp 1991 5
imp 1992 5
imp 72 1993
imp 1994 5
imp 1995 5
all 1996
imp 1997 5
imp 1998 5
all 1999
imp 2000 5
imp 1841 2001
all 2002
imp 2003 5
imp 1977 2004
imp 2005 5
imp 2006 5
imp 28 2007
imp 2008 5
imp 2009 5
all 2010
imp 2011 5
imp 2012 5
all 2013
imp 2014 5
= 31 1824
imp 2016 5
all 2017
imp 2018 5
+ 1829 29
= 19 2020
imp 2021 5
all 2022
imp 2023 5
imp 2024 5
imp 2019 2025
imp 2026 5
= 49 443
imp 2028 5
all 2029
imp 2030 5
+ 448 12
= 73 2032
imp 2033 5
all 2034
imp 2035 5
imp 2036 5
imp 2031 2037
imp 2038 5
imp 2039 298
imp 2040 5
imp 2041 5
imp 1914 2042
imp 2043 5
imp 2044 5
all 2045
imp 2046 5
imp 2047 5
all 2048
imp 2049 5
imp 2050 329
imp 2051 5
imp 2052 5
imp 72 2053
imp 2054 5
imp 2055 5
all 2056
imp 2057 5
imp 2058 5
all 2059
imp 2060 5
imp 1841 2061
all 2062
imp 2063 5
imp 2027 2064
imp 2065 5
imp 2066 5
imp 28 2067
imp 2068 5
imp 2069 5
all 2070
imp 2071 5
imp 2072 5
all 2073
imp 2074 5
= 237 1824
imp 2076 5
all 2077
imp 2078 5
+ 1829 0
= 19 2080
imp 2081 5
all 2082
imp 2083 5
imp 2084 5
imp 2079 2085
imp 2086 5
imp 1982 2042
imp 2088 5
imp 2089 5
all 2090
imp 2091 5
imp 2092 5
all 2093
imp 2094 5
imp 2095 329
imp 2096 5
imp 2097 5
imp 72 2098
imp 2099 5
imp 2100 5
all 2101
imp 2102 5
imp 2103 5
all 2104
imp 2105 5
imp 1841 2106
all 2107
imp 2108 5
imp 2087 2109
imp 2110 5
imp 2111 5
imp 28 2112
imp 2113 5
imp 2114 5
all 2115
imp 2116 5
imp 2117 5
all 2118
imp 2119 5
imp 2120 1689
imp 2075 2121
imp 2015 2122
imp 1965 2123
imp 1822 2124
imp 721 2125
imp 1713 2126
all 2127
all 2128
all 2129
all 2130
all 2131
all 2132
all 2133
all 2134
all 2135
all 2136
imp 1709 2137
imp 1669 2138
imp 922 2139
imp 632 2140"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
v n4
s 29
+ 30 1
s 3
* 32 12
s 33
= 31 34
imp 35 5
all 36
imp 37 5
* 1 34
+ 39 29
= 19 40
imp 41 5
all 42
imp 43 5
imp 44 5
imp 38 45
imp 46 5
s 12
+ 48 1
v n6
= 49 50
imp 51 5
all 52
imp 53 5
s 19
+ 55 1
s 0
* 57 29
s 58
= 56 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 19
= 3 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
v n15
* 32 73
s 74
= 56 75
imp 76 5
all 77
imp 78 5
v n16
* 1 75
+ 81 19
= 80 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 79 87
imp 88 5
v n10
s 90
+ 91 1
= 92 3
imp 93 5
all 94
imp 95 5
= 1 9
imp 96 97
+ 3 1
= 99 90
imp 100 5
all 101
imp 102 5
v n8
+ 104 0
v n13
= 105 106
s 10
+ 108 1
= 109 14
imp 110 5
all 111
imp 112 5
+ 20 10
= 19 114
imp 115 5
all 116
imp 117 5
imp 118 5
imp 113 119
imp 120 5
v n18
= 56 122
imp 123 5
all 124
imp 125 5
* 55 0
s 127
= 49 128
imp 129 5
all 130
imp 131 5
* 1 128
+ 133 12
= 29 134
imp 135 5
all 136
imp 137 5
imp 138 5
imp 132 139
imp 140 5
* 55 12
s 142
+ 143 1
s 55
* 145 0
s 146
= 144 147
imp 148 5
all 149
imp 150 5
* 1 147
+ 152 142
= 29 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 151 158
imp 159 5
imp 141 160
imp 126 161
all 162
all 163
+ 32 1
s 80
* 166 12
s 167
= 165 168
imp 169 5
all 170
imp 171 5
* 1 168
+ 173 3
= 19 174
imp 175 5
all 176
imp 177 5
imp 178 5
imp 172 179
imp 180 5
imp 181 5
imp 164 182
imp 183 5
imp 184 5
imp 121 185
imp 186 5
imp 187 5
all 188
imp 189 5
imp 190 5
all 191
imp 192 5
= 56 106
imp 194 5
all 195
imp 196 5
imp 197 161
all 198
all 199
v n11
s 201
* 202 12
s 203
= 31 204
imp 205 5
all 206
imp 207 5
* 1 204
+ 209 29
= 19 210
imp 211 5
all 212
imp 213 5
imp 214 5
imp 208 215
imp 216 5
imp 217 5
imp 200 218
imp 219 5
imp 220 5
imp 121 221
imp 222 5
imp 223 5
all 224
imp 225 5
imp 226 5
all 227
imp 228 5
= 56 104
imp 230 5
all 231
imp 232 5
imp 233 161
all 234
all 235
+ 57 1
s 50
* 238 12
s 239
= 237 240
imp 241 5
all 242
imp 243 5
* 1 240
+ 245 0
= 19 246
imp 247 5
all 248
imp 249 5
imp 250 5
imp 244 251
imp 252 5
imp 253 5
imp 236 254
imp 255 5
imp 256 5
imp 121 257
imp 258 5
imp 259 5
all 260
imp 261 5
imp 262 5
all 263
imp 264 5
* 12 1
* 266 29
= 267 19
imp 268 5
imp 265 269
imp 270 5
imp 271 5
imp 229 272
imp 273 5
imp 274 5
imp 193 275
imp 276 5
imp 277 5
imp 107 278
imp 279 5
imp 280 5
all 281
imp 282 5
imp 283 5
all 284
imp 285 5
imp 286 5
all 287
imp 288 5
imp 289 5
all 290
imp 291 5
imp 103 292
imp 293 5
imp 98 294
imp 295 5
= 19 266
imp 297 5
imp 296 298
imp 299 5
imp 300 5
imp 89 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
+ 19 12
s 310
+ 311 1
s 57
* 313 29
s 314
= 312 315
imp 316 5
all 317
imp 318 5
* 1 315
+ 320 310
= 3 321
imp 322 5
all 323
imp 324 5
imp 325 5
imp 319 326
imp 327 5
imp 328 5
imp 309 329
imp 330 5
imp 331 5
imp 72 332
imp 333 5
imp 334 5
all 335
imp 336 5
imp 337 5
all 338
imp 339 5
imp 54 340
all 341
imp 342 5
imp 47 343
imp 344 5
imp 345 5
imp 28 346
imp 347 5
imp 348 5
all 349
imp 350 5
imp 351 5
all 352
imp 353 5
= 237 34
imp 355 5
all 356
imp 357 5
+ 39 0
= 19 359
imp 360 5
all 361
imp 362 5
imp 363 5
imp 358 364
imp 365 5
* 32 106
s 367
= 56 368
imp 369 5
all 370
imp 371 5
v n14
* 1 368
+ 374 19
= 373 375
imp 376 5
all 377
imp 378 5
imp 379 5
imp 372 380
imp 381 5
imp 382 301
imp 383 5
imp 384 5
all 385
imp 386 5
imp 387 5
all 388
imp 389 5
imp 390 329
imp 391 5
imp 392 5
imp 72 393
imp 394 5
imp 395 5
all 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 54 401
all 402
imp 403 5
imp 366 404
imp 405 5
imp 406 5
imp 28 407
imp 408 5
imp 409 5
all 410
imp 411 5
imp 412 5
all 413
imp 414 5
* 19 0
+ 1 416
= 12 417
imp 415 418
imp 354 419
imp 8 420
all 421
all 422
all 423
= 31 240
imp 425 5
all 426
imp 427 5
+ 245 29
= 19 429
imp 430 5
all 431
imp 432 5
imp 433 5
imp 428 434
imp 435 5
v n7
= 49 437
imp 438 5
all 439
imp 440 5
* 32 373
s 442
= 56 443
imp 444 5
all 445
imp 446 5
* 1 443
+ 448 19
= 73 449
imp 450 5
all 451
imp 452 5
imp 453 5
imp 447 454
imp 455 5
+ 202 1
= 457 3
imp 458 5
all 459
imp 460 5
imp 461 97
= 99 201
imp 463 5
all 464
imp 465 5
= 105 373
v n19
= 56 468
imp 469 5
all 470
imp 471 5
imp 472 161
all 473
all 474
v n17
s 476
* 477 12
s 478
= 165 479
imp 480 5
all 481
imp 482 5
* 1 479
+ 484 3
= 19 485
imp 486 5
all 487
imp 488 5
imp 489 5
imp 483 490
imp 491 5
imp 492 5
imp 475 493
imp 494 5
imp 495 5
imp 121 496
imp 497 5
imp 498 5
all 499
imp 500 5
imp 501 5
all 502
imp 503 5
imp 504 275
imp 505 5
imp 506 5
imp 467 507
imp 508 5
imp 509 5
all 510
imp 511 5
imp 512 5
all 513
imp 514 5
imp 515 5
all 516
imp 517 5
imp 518 5
all 519
imp 520 5
imp 466 521
imp 522 5
imp 462 523
imp 524 5
imp 525 298
imp 526 5
imp 527 5
imp 456 528
imp 529 5
imp 530 5
all 531
imp 532 5
imp 533 5
all 534
imp 535 5
imp 536 329
imp 537 5
imp 538 5
imp 72 539
imp 540 5
imp 541 5
all 542
imp 543 5
imp 544 5
all 545
imp 546 5
imp 441 547
all 548
imp 549 5
imp 436 550
imp 551 5
imp 552 5
imp 28 553
imp 554 5
imp 555 5
all 556
imp 557 5
imp 558 5
all 559
imp 560 5
v n12
* 32 562
s 563
= 56 564
imp 565 5
all 566
imp 567 5
* 1 564
+ 569 19
= 106 570
imp 571 5
all 572
imp 573 5
imp 574 5
imp 568 575
imp 576 5
imp 577 528
imp 578 5
imp 579 5
all 580
imp 581 5
imp 582 5
all 583
imp 584 5
imp 585 329
imp 586 5
imp 587 5
imp 72 588
imp 589 5
imp 590 5
all 591
imp 592 5
imp 593 5
all 594
imp 595 5
imp 441 596
all 597
imp 598 5
imp 253 599
imp 600 5
imp 601 5
imp 28 602
imp 603 5
imp 604 5
all 605
imp 606 5
imp 607 5
all 608
imp 609 5
* 0 19
+ 1 611
= 12 612
imp 613 5
imp 610 614
imp 615 5
imp 616 5
imp 561 617
imp 618 5
imp 619 5
all 620
imp 621 5
imp 622 5
all 623
imp 624 5
imp 424 625
all 626
all 627
all 628
all 629
all 630
all 631
imp 632 632
= 109 12
imp 634 5
all 635
imp 636 5
+ 1 1
= 12 638
imp 639 5
all 640
imp 641 5
imp 642 5
= 457 50
imp 644 5
all 645
imp 646 5
imp 647 97
+ 50 1
= 649 201
imp 650 5
all 651
imp 652 5
v n9
+ 654 0
= 655 373
= 56 373
imp 657 5
all 658
imp 659 5
imp 660 161
all 661
all 662
s 562
* 664 12
s 665
= 31 666
imp 667 5
all 668
imp 669 5
* 1 666
+ 671 29
= 19 672
imp 673 5
all 674
imp 675 5
imp 676 5
imp 670 677
imp 678 5
imp 679 5
imp 663 680
imp 681 5
imp 682 5
imp 121 683
imp 684 5
imp 685 5
all 686
imp 687 5
imp 688 5
all 689
imp 690 5
imp 691 272
imp 692 5
imp 693 5
imp 504 694
imp 695 5
imp 696 5
imp 656 697
imp 698 5
imp 699 5
all 700
imp 701 5
imp 702 5
all 703
imp 704 5
imp 705 5
all 706
imp 707 5
imp 708 5
all 709
imp 710 5
imp 653 711
imp 712 5
imp 648 713
imp 714 5
= 50 638
imp 716 5
all 717
imp 718 5
= 19 1
imp 719 720
imp 719 5
= 19 9
imp 722 723
imp 724 5
imp 721 725
imp 726 5
imp 727 5
imp 715 728
imp 729 5
imp 730 5
all 731
imp 732 5
= 165 10
imp 734 5
all 735
imp 736 5
imp 737 97
= 11 3
imp 739 5
all 740
imp 741 5
+ 10 0
= 743 104
= 165 204
imp 745 5
all 746
imp 747 5
+ 209 3
= 19 749
imp 750 5
all 751
imp 752 5
imp 753 5
imp 748 754
imp 755 5
imp 756 5
imp 200 757
imp 758 5
imp 759 5
imp 121 760
imp 761 5
imp 762 5
all 763
imp 764 5
imp 765 5
all 766
imp 767 5
= 56 10
imp 769 5
all 770
imp 771 5
imp 772 161
all 773
all 774
* 108 12
s 776
= 31 777
imp 778 5
all 779
imp 780 5
* 1 777
+ 782 29
= 19 783
imp 784 5
all 785
imp 786 5
imp 787 5
imp 781 788
imp 789 5
imp 790 5
imp 775 791
imp 792 5
imp 793 5
imp 121 794
imp 795 5
imp 796 5
all 797
imp 798 5
imp 799 5
all 800
imp 801 5
imp 802 272
imp 803 5
imp 804 5
imp 768 805
imp 806 5
imp 807 5
imp 744 808
imp 809 5
imp 810 5
all 811
imp 812 5
imp 813 5
all 814
imp 815 5
imp 816 5
all 817
imp 818 5
imp 819 5
all 820
imp 821 5
imp 742 822
imp 823 5
imp 738 824
imp 825 5
imp 826 298
imp 827 5
imp 828 5
imp 733 829
imp 830 5
imp 831 5
all 832
imp 833 5
imp 834 5
all 835
imp 836 5
imp 837 329
imp 838 5
imp 839 5
imp 72 840
imp 841 5
imp 842 5
all 843
imp 844 5
imp 845 5
all 846
imp 847 5
imp 54 848
all 849
imp 850 5
imp 47 851
imp 852 5
imp 853 5
imp 28 854
imp 855 5
imp 856 5
all 857
imp 858 5
imp 859 5
all 860
imp 861 5
imp 722 720
imp 719 723
imp 864 5
imp 863 865
imp 866 5
imp 867 5
imp 715 868
imp 869 5
imp 870 5
all 871
imp 872 5
imp 873 829
imp 874 5
imp 875 5
all 876
imp 877 5
imp 878 5
all 879
imp 880 5
imp 881 329
imp 882 5
imp 883 5
imp 72 884
imp 885 5
imp 886 5
all 887
imp 888 5
imp 889 5
all 890
imp 891 5
imp 54 892
all 893
imp 894 5
imp 366 895
imp 896 5
imp 897 5
imp 28 898
imp 899 5
imp 900 5
all 901
imp 902 5
imp 903 5
all 904
imp 905 5
+ 1 19
= 12 907
imp 908 5
imp 906 909
imp 910 5
imp 911 5
imp 862 912
imp 913 5
imp 914 5
all 915
imp 916 5
imp 917 5
all 918
imp 919 5
imp 643 920
imp 637 921
all 922
imp 923 923
= 90 638
imp 925 5
all 926
imp 927 5
imp 928 5
= 2 106
imp 930 5
all 931
imp 932 5
v n23
* 32 934
s 935
= 56 936
imp 937 5
all 938
imp 939 5
v n24
* 1 936
+ 942 19
= 941 943
imp 944 5
all 945
imp 946 5
imp 947 5
imp 940 948
imp 949 5
imp 950 301
imp 951 5
imp 952 5
all 953
imp 954 5
imp 955 5
all 956
imp 957 5
imp 958 329
imp 959 5
imp 960 5
imp 72 961
imp 962 5
imp 963 5
all 964
imp 965 5
imp 966 5
all 967
imp 968 5
imp 54 969
all 970
imp 971 5
imp 47 972
imp 973 5
imp 974 5
imp 28 975
imp 976 5
imp 977 5
all 978
imp 979 5
imp 980 5
all 981
imp 982 5
v n21
* 32 984
s 985
= 56 986
imp 987 5
all 988
imp 989 5
v n22
* 1 986
+ 992 19
= 991 993
imp 994 5
all 995
imp 996 5
imp 997 5
imp 990 998
imp 999 5
imp 1000 301
imp 1001 5
imp 1002 5
all 1003
imp 1004 5
imp 1005 5
all 1006
imp 1007 5
imp 1008 329
imp 1009 5
imp 1010 5
imp 72 1011
imp 1012 5
imp 1013 5
all 1014
imp 1015 5
imp 1016 5
all 1017
imp 1018 5
imp 54 1019
all 1020
imp 1021 5
imp 366 1022
imp 1023 5
imp 1024 5
imp 28 1025
imp 1026 5
imp 1027 5
all 1028
imp 1029 5
imp 1030 5
all 1031
imp 1032 5
* 19 201
+ 1 1034
= 12 1035
imp 1033 1036
imp 983 1037
imp 933 1038
all 1039
all 1040
all 1041
= 92 666
imp 1043 5
all 1044
imp 1045 5
+ 671 90
= 19 1047
imp 1048 5
all 1049
imp 1050 5
imp 1051 5
imp 1046 1052
imp 1053 5
= 49 106
imp 1055 5
all 1056
imp 1057 5
s 122
+ 1059 1
= 1060 50
imp 1061 5
all 1062
imp 1063 5
imp 1064 97
= 649 122
imp 1066 5
all 1067
imp 1068 5
= 655 984
v n26
= 56 1071
imp 1072 5
all 1073
imp 1074 5
imp 1075 161
all 1076
all 1077
s 941
* 1079 12
s 1080
= 165 1081
imp 1082 5
all 1083
imp 1084 5
* 1 1081
+ 1086 3
= 19 1087
imp 1088 5
all 1089
imp 1090 5
imp 1091 5
imp 1085 1092
imp 1093 5
imp 1094 5
imp 1078 1095
imp 1096 5
imp 1097 5
imp 121 1098
imp 1099 5
imp 1100 5
all 1101
imp 1102 5
imp 1103 5
all 1104
imp 1105 5
imp 1106 694
imp 1107 5
imp 1108 5
imp 1070 1109
imp 1110 5
imp 1111 5
all 1112
imp 1113 5
imp 1114 5
all 1115
imp 1116 5
imp 1117 5
all 1118
imp 1119 5
imp 1120 5
all 1121
imp 1122 5
imp 1069 1123
imp 1124 5
imp 1065 1125
imp 1126 5
imp 1127 728
imp 1128 5
imp 1129 5
all 1130
imp 1131 5
v n20
* 32 1133
s 1134
= 49 1135
imp 1136 5
all 1137
imp 1138 5
* 1 1135
+ 1140 12
= 984 1141
imp 1142 5
all 1143
imp 1144 5
imp 1145 5
imp 1139 1146
imp 1147 5
imp 1148 298
imp 1149 5
imp 1150 5
imp 1132 1151
imp 1152 5
imp 1153 5
all 1154
imp 1155 5
imp 1156 5
all 1157
imp 1158 5
imp 1159 329
imp 1160 5
imp 1161 5
imp 72 1162
imp 1163 5
imp 1164 5
all 1165
imp 1166 5
imp 1167 5
all 1168
imp 1169 5
imp 1058 1170
all 1171
imp 1172 5
imp 1054 1173
imp 1174 5
imp 1175 5
imp 28 1176
imp 1177 5
imp 1178 5
all 1179
imp 1180 5
imp 1181 5
all 1182
imp 1183 5
s 654
+ 1185 1
= 1186 666
imp 1187 5
all 1188
imp 1189 5
+ 671 654
= 19 1191
imp 1192 5
all 1193
imp 1194 5
imp 1195 5
imp 1190 1196
imp 1197 5
imp 1127 868
imp 1199 5
imp 1200 5
all 1201
imp 1202 5
imp 1203 1151
imp 1204 5
imp 1205 5
all 1206
imp 1207 5
imp 1208 5
all 1209
imp 1210 5
imp 1211 329
imp 1212 5
imp 1213 5
imp 72 1214
imp 1215 5
imp 1216 5
all 1217
imp 1218 5
imp 1219 5
all 1220
imp 1221 5
imp 1058 1222
all 1223
imp 1224 5
imp 1198 1225
imp 1226 5
imp 1227 5
imp 28 1228
imp 1229 5
imp 1230 5
all 1231
imp 1232 5
imp 1233 5
all 1234
imp 1235 5
s 104
+ 1237 1
= 1238 666
imp 1239 5
all 1240
imp 1241 5
+ 671 104
= 19 1243
imp 1244 5
all 1245
imp 1246 5
imp 1247 5
imp 1242 1248
imp 1249 5
* 32 122
s 1251
= 49 1252
imp 1253 5
all 1254
imp 1255 5
* 1 1252
+ 1257 12
= 468 1258
imp 1259 5
all 1260
imp 1261 5
imp 1262 5
imp 1256 1263
imp 1264 5
imp 1265 298
imp 1266 5
imp 1267 5
imp 1132 1268
imp 1269 5
imp 1270 5
all 1271
imp 1272 5
imp 1273 5
all 1274
imp 1275 5
imp 1276 329
imp 1277 5
imp 1278 5
imp 72 1279
imp 1280 5
imp 1281 5
all 1282
imp 1283 5
imp 1284 5
all 1285
imp 1286 5
imp 1058 1287
all 1288
imp 1289 5
imp 1250 1290
imp 1291 5
imp 1292 5
imp 28 1293
imp 1294 5
imp 1295 5
all 1296
imp 1297 5
imp 1298 5
all 1299
imp 1300 5
s 437
+ 1302 1
= 1303 666
imp 1304 5
all 1305
imp 1306 5
+ 671 437
= 19 1308
imp 1309 5
all 1310
imp 1311 5
imp 1312 5
imp 1307 1313
imp 1314 5
imp 1203 1268
imp 1316 5
imp 1317 5
all 1318
imp 1319 5
imp 1320 5
all 1321
imp 1322 5
imp 1323 329
imp 1324 5
imp 1325 5
imp 72 1326
imp 1327 5
imp 1328 5
all 1329
imp 1330 5
imp 1331 5
all 1332
imp 1333 5
imp 1058 1334
all 1335
imp 1336 5
imp 1315 1337
imp 1338 5
imp 1339 5
imp 28 1340
imp 1341 5
imp 1342 5
all 1343
imp 1344 5
imp 1345 5
all 1346
imp 1347 5
+ 238 1
= 1349 666
imp 1350 5
all 1351
imp 1352 5
+ 671 50
= 19 1354
imp 1355 5
all 1356
imp 1357 5
imp 1358 5
imp 1353 1359
imp 1360 5
= 56 1135
imp 1362 5
all 1363
imp 1364 5
+ 1140 19
= 984 1366
imp 1367 5
all 1368
imp 1369 5
imp 1370 5
imp 1365 1371
imp 1372 5
+ 477 1
= 1374 3
imp 1375 5
all 1376
imp 1377 5
imp 1378 97
= 99 476
imp 1380 5
all 1381
imp 1382 5
= 105 1133
v n25
= 56 1385
imp 1386 5
all 1387
imp 1388 5
imp 1389 161
all 1390
all 1391
s 934
* 1393 12
s 1394
= 165 1395
imp 1396 5
all 1397
imp 1398 5
* 1 1395
+ 1400 3
= 19 1401
imp 1402 5
all 1403
imp 1404 5
imp 1405 5
imp 1399 1406
imp 1407 5
imp 1408 5
imp 1392 1409
imp 1410 5
imp 1411 5
imp 121 1412
imp 1413 5
imp 1414 5
all 1415
imp 1416 5
imp 1417 5
all 1418
imp 1419 5
imp 1420 275
imp 1421 5
imp 1422 5
imp 1384 1423
imp 1424 5
imp 1425 5
all 1426
imp 1427 5
imp 1428 5
all 1429
imp 1430 5
imp 1431 5
all 1432
imp 1433 5
imp 1434 5
all 1435
imp 1436 5
imp 1383 1437
imp 1438 5
imp 1379 1439
imp 1440 5
imp 1441 298
imp 1442 5
imp 1443 5
imp 1373 1444
imp 1445 5
imp 1446 5
all 1447
imp 1448 5
imp 1449 5
all 1450
imp 1451 5
imp 1452 329
imp 1453 5
imp 1454 5
imp 72 1455
imp 1456 5
imp 1457 5
all 1458
imp 1459 5
imp 1460 5
all 1461
imp 1462 5
imp 1058 1463
all 1464
imp 1465 5
imp 1361 1466
imp 1467 5
imp 1468 5
imp 28 1469
imp 1470 5
imp 1471 5
all 1472
imp 1473 5
imp 1474 5
all 1475
imp 1476 5
= 165 666
imp 1478 5
all 1479
imp 1480 5
+ 671 3
= 19 1482
imp 1483 5
all 1484
imp 1485 5
imp 1486 5
imp 1481 1487
imp 1488 5
= 56 1252
imp 1490 5
all 1491
imp 1492 5
+ 1257 19
= 468 1494
imp 1495 5
all 1496
imp 1497 5
imp 1498 5
imp 1493 1499
imp 1500 5
imp 1501 1444
imp 1502 5
imp 1503 5
all 1504
imp 1505 5
imp 1506 5
all 1507
imp 1508 5
imp 1509 329
imp 1510 5
imp 1511 5
imp 72 1512
imp 1513 5
imp 1514 5
all 1515
imp 1516 5
imp 1517 5
all 1518
imp 1519 5
imp 1058 1520
all 1521
imp 1522 5
imp 1489 1523
imp 1524 5
imp 1525 5
imp 28 1526
imp 1527 5
imp 1528 5
all 1529
imp 1530 5
imp 1531 5
all 1532
imp 1533 5
imp 1132 829
imp 1535 5
imp 1536 5
all 1537
imp 1538 5
imp 1539 5
all 1540
imp 1541 5
imp 1542 329
imp 1543 5
imp 1544 5
imp 72 1545
imp 1546 5
imp 1547 5
all 1548
imp 1549 5
imp 1550 5
all 1551
imp 1552 5
imp 1058 1553
all 1554
imp 1555 5
imp 679 1556
imp 1557 5
imp 1558 5
imp 28 1559
imp 1560 5
imp 1561 5
all 1562
imp 1563 5
imp 1564 5
all 1565
imp 1566 5
= 237 666
imp 1568 5
all 1569
imp 1570 5
+ 671 0
= 19 1572
imp 1573 5
all 1574
imp 1575 5
imp 1576 5
imp 1571 1577
imp 1578 5
imp 1203 829
imp 1580 5
imp 1581 5
all 1582
imp 1583 5
imp 1584 5
all 1585
imp 1586 5
imp 1587 329
imp 1588 5
imp 1589 5
imp 72 1590
imp 1591 5
imp 1592 5
all 1593
imp 1594 5
imp 1595 5
all 1596
imp 1597 5
imp 1058 1598
all 1599
imp 1600 5
imp 1579 1601
imp 1602 5
imp 1603 5
imp 28 1604
imp 1605 5
imp 1606 5
all 1607
imp 1608 5
imp 1609 5
all 1610
imp 1611 5
+ 0 654
+ 12 201
* 562 3
+ 1614 1615
= 1613 1616
+ 19 104
+ 1 90
* 562 29
+ 1619 1620
= 1618 1621
+ 19 437
= 0 1623
+ 1 50
= 12 1625
imp 1626 5
imp 1624 1627
imp 1628 5
imp 1629 5
imp 1622 1630
imp 1631 5
imp 1632 5
imp 1617 1633
imp 1634 5
imp 1635 5
all 1636
imp 1637 5
imp 1638 5
all 1639
imp 1640 5
imp 1641 5
all 1642
imp 1643 5
imp 1644 5
all 1645
imp 1646 5
imp 1612 1647
imp 1567 1648
imp 1534 1649
imp 1477 1650
imp 1348 1651
imp 1301 1652
imp 1236 1653
imp 1184 1654
imp 1042 1655
imp 929 1656
all 1657
all 1658
all 1659
all 1660
all 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
imp 1671 1671
* 106 562
+ 90 1673
= 201 1674
+ 437 12
+ 3 0
* 562 654
+ 1677 1678
= 1676 1679
+ 29 19
* 562 104
+ 1681 1682
= 649 1683
+ 104 106
= 654 1685
+ 50 201
= 437 1687
+ 29 90
= 3 1689
+ 12 19
= 2 1691
imp 1690 1692
imp 1688 1693
imp 1686 1694
imp 1684 1695
imp 1680 1696
imp 1675 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
all 1707
all 1708
all 1709
all 1710
all 1711
imp 1712 1712
* 91 12
s 1714
= 31 1715
imp 1716 5
all 1717
imp 1718 5
* 1 1715
+ 1720 29
= 19 1721
imp 1722 5
all 1723
imp 1724 5
imp 1725 5
imp 1719 1726
imp 1727 5
= 49 201
imp 1729 5
all 1730
imp 1731 5
s 73
+ 1733 1
= 1734 3
imp 1735 5
all 1736
imp 1737 5
imp 1738 97
= 99 73
imp 1740 5
all 1741
imp 1742 5
= 105 122
= 56 934
imp 1745 5
all 1746
imp 1747 5
imp 1748 161
all 1749
all 1750
s 984
* 1752 12
s 1753
= 165 1754
imp 1755 5
all 1756
imp 1757 5
* 1 1754
+ 1759 3
= 19 1760
imp 1761 5
all 1762
imp 1763 5
imp 1764 5
imp 1758 1765
imp 1766 5
imp 1767 5
imp 1751 1768
imp 1769 5
imp 1770 5
imp 121 1771
imp 1772 5
imp 1773 5
all 1774
imp 1775 5
imp 1776 5
all 1777
imp 1778 5
imp 1779 275
imp 1780 5
imp 1781 5
imp 1744 1782
imp 1783 5
imp 1784 5
all 1785
imp 1786 5
imp 1787 5
all 1788
imp 1789 5
imp 1790 5
all 1791
imp 1792 5
imp 1793 5
all 1794
imp 1795 5
imp 1743 1796
imp 1797 5
imp 1739 1798
imp 1799 5
imp 1800 298
imp 1801 5
imp 1802 5
imp 1501 1803
imp 1804 5
imp 1805 5
all 1806
imp 1807 5
imp 1808 5
all 1809
imp 1810 5
imp 1811 329
imp 1812 5
imp 1813 5
imp 72 1814
imp 1815 5
imp 1816 5
all 1817
imp 1818 5
imp 1819 5
all 1820
imp 1821 5
imp 1732 1822
all 1823
imp 1824 5
imp 1728 1825
imp 1826 5
imp 1827 5
imp 28 1828
imp 1829 5
imp 1830 5
all 1831
imp 1832 5
imp 1833 5
all 1834
imp 1835 5
= 237 1715
imp 1837 5
all 1838
imp 1839 5
+ 1720 0
= 19 1841
imp 1842 5
all 1843
imp 1844 5
imp 1845 5
imp 1840 1846
imp 1847 5
* 32 80
s 1849
= 56 1850
imp 1851 5
all 1852
imp 1853 5
* 1 1850
+ 1855 19
= 476 1856
imp 1857 5
all 1858
imp 1859 5
imp 1860 5
imp 1854 1861
imp 1862 5
imp 1863 1803
imp 1864 5
imp 1865 5
all 1866
imp 1867 5
imp 1868 5
all 1869
imp 1870 5
imp 1871 329
imp 1872 5
imp 1873 5
imp 72 1874
imp 1875 5
imp 1876 5
all 1877
imp 1878 5
imp 1879 5
all 1880
imp 1881 5
imp 1732 1882
all 1883
imp 1884 5
imp 1848 1885
imp 1886 5
imp 1887 5
imp 28 1888
imp 1889 5
imp 1890 5
all 1891
imp 1892 5
imp 1893 5
all 1894
imp 1895 5
* 437 50
+ 1 1897
= 12 1898
imp 1899 5
imp 1896 1900
imp 1901 5
imp 1902 5
imp 1836 1903
imp 1904 5
imp 1905 5
all 1906
imp 1907 5
imp 1908 5
all 1909
= 2 654
imp 1911 5
all 1912
imp 1913 5
* 32 468
s 1915
= 56 1916
imp 1917 5
all 1918
imp 1919 5
* 1 1916
+ 1921 19
= 1133 1922
imp 1923 5
all 1924
imp 1925 5
imp 1926 5
imp 1920 1927
imp 1928 5
imp 1929 301
imp 1930 5
imp 1931 5
all 1932
imp 1933 5
imp 1934 5
all 1935
imp 1936 5
imp 1937 329
imp 1938 5
imp 1939 5
imp 72 1940
imp 1941 5
imp 1942 5
all 1943
imp 1944 5
imp 1945 5
all 1946
imp 1947 5
imp 54 1948
all 1949
imp 1950 5
imp 47 1951
imp 1952 5
imp 1953 5
imp 28 1954
imp 1955 5
imp 1956 5
all 1957
imp 1958 5
imp 1959 5
all 1960
imp 1961 5
* 32 476
s 1963
= 56 1964
imp 1965 5
all 1966
imp 1967 5
* 1 1964
+ 1969 19
= 122 1970
imp 1971 5
all 1972
imp 1973 5
imp 1974 5
imp 1968 1975
imp 1976 5
imp 1977 301
imp 1978 5
imp 1979 5
all 1980
imp 1981 5
imp 1982 5
all 1983
imp 1984 5
imp 1985 329
imp 1986 5
imp 1987 5
imp 72 1988
imp 1989 5
imp 1990 5
all 1991
imp 1992 5
imp 1993 5
all 1994
imp 1995 5
imp 54 1996
all 1997
imp 1998 5
imp 366 1999
imp 2000 5
imp 2001 5
imp 28 2002
imp 2003 5
imp 2004 5
all 2005
imp 2006 5
imp 2007 5
all 2008
imp 2009 5
* 19 437
+ 1 2011
= 12 2012
imp 2010 2013
imp 1962 2014
imp 1914 2015
all 2016
all 2017
all 2018
= 2 90
imp 2020 5
all 2021
imp 2022 5
imp 1373 301
imp 2024 5
imp 2025 5
all 2026
imp 2027 5
imp 2028 5
all 2029
imp 2030 5
imp 2031 329
imp 2032 5
imp 2033 5
imp 72 2034
imp 2035 5
imp 2036 5
all 2037
imp 2038 5
imp 2039 5
all 2040
imp 2041 5
imp 54 2042
all 2043
imp 2044 5
imp 47 2045
imp 2046 5
imp 2047 5
imp 28 2048
imp 2049 5
imp 2050 5
all 2051
imp 2052 5
imp 2053 5
all 2054
imp 2055 5
imp 1501 301
imp 2057 5
imp 2058 5
all 2059
imp 2060 5
imp 2061 5
all 2062
imp 2063 5
imp 2064 329
imp 2065 5
imp 2066 5
imp 72 2067
imp 2068 5
imp 2069 5
all 2070
imp 2071 5
imp 2072 5
all 2073
imp 2074 5
imp 54 2075
all 2076
imp 2077 5
imp 366 2078
imp 2079 5
imp 2080 5
imp 28 2081
imp 2082 5
imp 2083 5
all 2084
imp 2085 5
imp 2086 5
all 2087
imp 2088 5
imp 2089 418
imp 2056 2090
imp 2023 2091
all 2092
all 2093
all 2094
= 49 562
imp 2096 5
all 2097
imp 2098 5
+ 166 1
= 2100 3
imp 2101 5
all 2102
imp 2103 5
imp 2104 97
= 99 80
imp 2106 5
all 2107
imp 2108 5
= 105 468
= 56 941
imp 2111 5
all 2112
imp 2113 5
imp 2114 161
all 2115
all 2116
s 991
* 2118 12
s 2119
= 165 2120
imp 2121 5
all 2122
imp 2123 5
* 1 2120
+ 2125 3
= 19 2126
imp 2127 5
all 2128
imp 2129 5
imp 2130 5
imp 2124 2131
imp 2132 5
imp 2133 5
imp 2117 2134
imp 2135 5
imp 2136 5
imp 121 2137
imp 2138 5
imp 2139 5
all 2140
imp 2141 5
imp 2142 5
all 2143
imp 2144 5
imp 2145 275
imp 2146 5
imp 2147 5
imp 2110 2148
imp 2149 5
imp 2150 5
all 2151
imp 2152 5
imp 2153 5
all 2154
imp 2155 5
imp 2156 5
all 2157
imp 2158 5
imp 2159 5
all 2160
imp 2161 5
imp 2109 2162
imp 2163 5
imp 2105 2164
imp 2165 5
imp 2166 298
imp 2167 5
imp 2168 5
imp 1929 2169
imp 2170 5
imp 2171 5
all 2172
imp 2173 5
imp 2174 5
all 2175
imp 2176 5
imp 2177 329
imp 2178 5
imp 2179 5
imp 72 2180
imp 2181 5
imp 2182 5
all 2183
imp 2184 5
imp 2185 5
all 2186
imp 2187 5
imp 2099 2188
all 2189
imp 2190 5
imp 217 2191
imp 2192 5
imp 2193 5
imp 28 2194
imp 2195 5
imp 2196 5
all 2197
imp 2198 5
imp 2199 5
all 2200
imp 2201 5
= 237 204
imp 2203 5
all 2204
imp 2205 5
+ 209 0
= 19 2207
imp 2208 5
all 2209
imp 2210 5
imp 2211 5
imp 2206 2212
imp 2213 5
imp 1977 2169
imp 2215 5
imp 2216 5
all 2217
imp 2218 5
imp 2219 5
all 2220
imp 2221 5
imp 2222 329
imp 2223 5
imp 2224 5
imp 72 2225
imp 2226 5
imp 2227 5
all 2228
imp 2229 5
imp 2230 5
all 2231
imp 2232 5
imp 2099 2233
all 2234
imp 2235 5
imp 2214 2236
imp 2237 5
imp 2238 5
imp 28 2239
imp 2240 5
imp 2241 5
all 2242
imp 2243 5
imp 2244 5
all 2245
imp 2246 5
* 104 19
+ 1 2248
= 12 2249
imp 2250 5
imp 2247 2251
imp 2252 5
imp 2253 5
imp 2202 2254
imp 2255 5
imp 2256 5
all 2257
imp 2258 5
imp 2259 5
all 2260
imp 2261 5
imp 2095 2262
imp 47 1022
imp 2264 5
imp 2265 5
imp 28 2266
imp 2267 5
imp 2268 5
all 2269
imp 2270 5
imp 2271 5
all 2272
imp 2273 5
imp 366 1951
imp 2275 5
imp 2276 5
imp 28 2277
imp 2278 5
imp 2279 5
all 2280
imp 2281 5
imp 2282 5
all 2283
imp 2284 5
imp 2285 418
imp 2274 2286
imp 8 2287
all 2288
all 2289
all 2290
imp 1373 528
imp 2292 5
imp 2293 5
all 2294
imp 2295 5
imp 2296 5
all 2297
imp 2298 5
imp 2299 329
imp 2300 5
imp 2301 5
imp 72 2302
imp 2303 5
imp 2304 5
all 2305
imp 2306 5
imp 2307 5
all 2308
imp 2309 5
imp 441 2310
all 2311
imp 2312 5
imp 436 2313
imp 2314 5
imp 2315 5
imp 28 2316
imp 2317 5
imp 2318 5
all 2319
imp 2320 5
imp 2321 5
all 2322
imp 2323 5
imp 1501 528
imp 2325 5
imp 2326 5
all 2327
imp 2328 5
imp 2329 5
all 2330
imp 2331 5
imp 2332 329
imp 2333 5
imp 2334 5
imp 72 2335
imp 2336 5
imp 2337 5
all 2338
imp 2339 5
imp 2340 5
all 2341
imp 2342 5
imp 441 2343
all 2344
imp 2345 5
imp 253 2346
imp 2347 5
imp 2348 5
imp 28 2349
imp 2350 5
imp 2351 5
all 2352
imp 2353 5
imp 2354 5
all 2355
imp 2356 5
imp 2357 614
imp 2358 5
imp 2359 5
imp 2324 2360
imp 2361 5
imp 2362 5
all 2363
imp 2364 5
imp 2365 5
all 2366
imp 2367 5
imp 2291 2368
all 2369
* 32 991
s 2371
= 56 2372
imp 2373 5
all 2374
imp 2375 5
* 1 2372
+ 2377 19
= 934 2378
imp 2379 5
all 2380
imp 2381 5
imp 2382 5
imp 2376 2383
imp 2384 5
imp 2385 301
imp 2386 5
imp 2387 5
all 2388
imp 2389 5
imp 2390 5
all 2391
imp 2392 5
imp 2393 329
imp 2394 5
imp 2395 5
imp 72 2396
imp 2397 5
imp 2398 5
all 2399
imp 2400 5
imp 2401 5
all 2402
imp 2403 5
imp 54 2404
all 2405
imp 2406 5
imp 47 2407
imp 2408 5
imp 2409 5
imp 28 2410
imp 2411 5
imp 2412 5
all 2413
imp 2414 5
imp 2415 5
all 2416
imp 2417 5
= 984 375
imp 2419 5
all 2420
imp 2421 5
imp 2422 5
imp 372 2423
imp 2424 5
imp 2425 301
imp 2426 5
imp 2427 5
all 2428
imp 2429 5
imp 2430 5
all 2431
imp 2432 5
imp 2433 329
imp 2434 5
imp 2435 5
imp 72 2436
imp 2437 5
imp 2438 5
all 2439
imp 2440 5
imp 2441 5
all 2442
imp 2443 5
imp 54 2444
all 2445
imp 2446 5
imp 366 2447
imp 2448 5
imp 2449 5
imp 28 2450
imp 2451 5
imp 2452 5
all 2453
imp 2454 5
imp 2455 5
all 2456
imp 2457 5
imp 2458 418
imp 2418 2459
imp 8 2460
all 2461
all 2462
all 2463
imp 1000 528
imp 2465 5
imp 2466 5
all 2467
imp 2468 5
imp 2469 5
all 2470
imp 2471 5
imp 2472 329
imp 2473 5
imp 2474 5
imp 72 2475
imp 2476 5
imp 2477 5
all 2478
imp 2479 5
imp 2480 5
all 2481
imp 2482 5
imp 441 2483
all 2484
imp 2485 5
imp 436 2486
imp 2487 5
imp 2488 5
imp 28 2489
imp 2490 5
imp 2491 5
all 2492
imp 2493 5
imp 2494 5
all 2495
imp 2496 5
= 1133 570
imp 2498 5
all 2499
imp 2500 5
imp 2501 5
imp 568 2502
imp 2503 5
imp 2504 528
imp 2505 5
imp 2506 5
all 2507
imp 2508 5
imp 2509 5
all 2510
imp 2511 5
imp 2512 329
imp 2513 5
imp 2514 5
imp 72 2515
imp 2516 5
imp 2517 5
all 2518
imp 2519 5
imp 2520 5
all 2521
imp 2522 5
imp 441 2523
all 2524
imp 2525 5
imp 253 2526
imp 2527 5
imp 2528 5
imp 28 2529
imp 2530 5
imp 2531 5
all 2532
imp 2533 5
imp 2534 5
all 2535
imp 2536 5
imp 2537 614
imp 2538 5
imp 2539 5
imp 2497 2540
imp 2541 5
imp 2542 5
all 2543
imp 2544 5
imp 2545 5
all 2546
imp 2547 5
imp 2464 2548
all 2549
all 2550
imp 983 419
imp 8 2552
all 2553
all 2554
all 2555
imp 2385 528
imp 2557 5
imp 2558 5
all 2559
imp 2560 5
imp 2561 5
all 2562
imp 2563 5
imp 2564 329
imp 2565 5
imp 2566 5
imp 72 2567
imp 2568 5
imp 2569 5
all 2570
imp 2571 5
imp 2572 5
all 2573
imp 2574 5
imp 441 2575
all 2576
imp 2577 5
imp 436 2578
imp 2579 5
imp 2580 5
imp 28 2581
imp 2582 5
imp 2583 5
all 2584
imp 2585 5
imp 2586 5
all 2587
imp 2588 5
imp 2589 617
imp 2590 5
imp 2591 5
all 2592
imp 2593 5
imp 2594 5
all 2595
imp 2596 5
imp 2556 2597
all 2598
all 2599
all 2600
= 1385 82
imp 2602 5
all 2603
imp 2604 5
imp 2605 5
imp 79 2606
imp 2607 5
imp 2608 301
imp 2609 5
imp 2610 5
all 2611
imp 2612 5
imp 2613 5
all 2614
imp 2615 5
imp 2616 329
imp 2617 5
imp 2618 5
imp 72 2619
imp 2620 5
imp 2621 5
all 2622
imp 2623 5
imp 2624 5
all 2625
imp 2626 5
imp 54 2627
all 2628
imp 2629 5
imp 47 2630
imp 2631 5
imp 2632 5
imp 28 2633
imp 2634 5
imp 2635 5
all 2636
imp 2637 5
imp 2638 5
all 2639
imp 2640 5
imp 2641 419
imp 8 2642
all 2643
all 2644
all 2645
= 941 449
imp 2647 5
all 2648
imp 2649 5
imp 2650 5
imp 447 2651
imp 2652 5
imp 2653 528
imp 2654 5
imp 2655 5
all 2656
imp 2657 5
imp 2658 5
all 2659
imp 2660 5
imp 2661 329
imp 2662 5
imp 2663 5
imp 72 2664
imp 2665 5
imp 2666 5
all 2667
imp 2668 5
imp 2669 5
all 2670
imp 2671 5
imp 441 2672
all 2673
imp 2674 5
imp 436 2675
imp 2676 5
imp 2677 5
imp 28 2678
imp 2679 5
imp 2680 5
all 2681
imp 2682 5
imp 2683 5
all 2684
imp 2685 5
imp 2686 617
imp 2687 5
imp 2688 5
all 2689
imp 2690 5
imp 2691 5
all 2692
imp 2693 5
imp 2646 2694
all 2695
all 2696
all 2697
all 2698
hyp
mp 632 2700 2700
spec 631 654 2701
spec 2699 104 2702
spec 2601 437 2703
spec 2551 50 2704
spec 2370 3 2705
spec 2263 29 2706
mp 2019 2707 2700
+ 29 12
+ 19 0
= 2709 2710
+ 3 19
+ 0 29
= 2712 2713
+ 1 654
= 12 2715
imp 2716 5
imp 1612 2717
imp 2718 5
imp 2719 5
imp 1567 2720
imp 2721 5
imp 2722 5
all 2723
imp 2724 5
imp 2725 5
all 2726
= 104 638
imp 2728 5
all 2729
imp 2730 5
imp 2731 5
= 109 104
imp 2733 5
all 2734
imp 2735 5
mp 923 2700 2700
spec 922 437 2737
mp 2736 2738 2700
mp 2732 2739 2700
+ 50 0
+ 29 3
= 2741 2742
+ 437 29
+ 3 50
= 2744 2745
= 201 638
imp 2747 5
all 2748
imp 2749 5
imp 2750 5
= 2 373
imp 2752 5
all 2753
imp 2754 5
* 32 941
s 2756
= 56 2757
imp 2758 5
all 2759
imp 2760 5
* 1 2757
+ 2762 19
= 1385 2763
imp 2764 5
all 2765
imp 2766 5
imp 2767 5
imp 2761 2768
imp 2769 5
imp 2770 301
imp 2771 5
imp 2772 5
all 2773
imp 2774 5
imp 2775 5
all 2776
imp 2777 5
imp 2778 329
imp 2779 5
imp 2780 5
imp 72 2781
imp 2782 5
imp 2783 5
all 2784
imp 2785 5
imp 2786 5
all 2787
imp 2788 5
imp 54 2789
all 2790
imp 2791 5
imp 47 2792
imp 2793 5
imp 2794 5
imp 28 2795
imp 2796 5
imp 2797 5
all 2798
imp 2799 5
imp 2800 5
all 2801
imp 2802 5
imp 366 2407
imp 2804 5
imp 2805 5
imp 28 2806
imp 2807 5
imp 2808 5
all 2809
imp 2810 5
imp 2811 5
all 2812
imp 2813 5
* 19 562
+ 1 2815
= 12 2816
imp 2814 2817
imp 2803 2818
imp 2755 2819
all 2820
all 2821
all 2822
s 106
* 2824 12
s 2825
= 457 2826
imp 2827 5
all 2828
imp 2829 5
* 1 2826
+ 2831 201
= 19 2832
imp 2833 5
all 2834
imp 2835 5
imp 2836 5
imp 2830 2837
imp 2838 5
= 49 373
imp 2840 5
all 2841
imp 2842 5
s 468
+ 2844 1
= 2845 50
imp 2846 5
all 2847
imp 2848 5
imp 2849 97
= 649 468
imp 2851 5
all 2852
imp 2853 5
= 655 991
v n27
= 56 2856
imp 2857 5
all 2858
imp 2859 5
imp 2860 161
all 2861
all 2862
s 1385
* 2864 12
s 2865
= 165 2866
imp 2867 5
all 2868
imp 2869 5
* 1 2866
+ 2871 3
= 19 2872
imp 2873 5
all 2874
imp 2875 5
imp 2876 5
imp 2870 2877
imp 2878 5
imp 2879 5
imp 2863 2880
imp 2881 5
imp 2882 5
imp 121 2883
imp 2884 5
imp 2885 5
all 2886
imp 2887 5
imp 2888 5
all 2889
imp 2890 5
imp 2891 694
imp 2892 5
imp 2893 5
imp 2855 2894
imp 2895 5
imp 2896 5
all 2897
imp 2898 5
imp 2899 5
all 2900
imp 2901 5
imp 2902 5
all 2903
imp 2904 5
imp 2905 5
all 2906
imp 2907 5
imp 2854 2908
imp 2909 5
imp 2850 2910
imp 2911 5
imp 2912 728
imp 2913 5
imp 2914 5
all 2915
imp 2916 5
= 49 986
imp 2918 5
all 2919
imp 2920 5
+ 992 12
= 991 2922
imp 2923 5
all 2924
imp 2925 5
imp 2926 5
imp 2921 2927
imp 2928 5
imp 2929 298
imp 2930 5
imp 2931 5
imp 2917 2932
imp 2933 5
imp 2934 5
all 2935
imp 2936 5
imp 2937 5
all 2938
imp 2939 5
imp 2940 329
imp 2941 5
imp 2942 5
imp 72 2943
imp 2944 5
imp 2945 5
all 2946
imp 2947 5
imp 2948 5
all 2949
imp 2950 5
imp 2843 2951
all 2952
imp 2953 5
imp 2839 2954
imp 2955 5
imp 2956 5
imp 28 2957
imp 2958 5
imp 2959 5
all 2960
imp 2961 5
imp 2962 5
all 2963
imp 2964 5
= 92 2826
imp 2966 5
all 2967
imp 2968 5
+ 2831 90
= 19 2970
imp 2971 5
all 2972
imp 2973 5
imp 2974 5
imp 2969 2975
imp 2976 5
imp 2912 868
imp 2978 5
imp 2979 5
all 2980
imp 2981 5
imp 2982 2932
imp 2983 5
imp 2984 5
all 2985
imp 2986 5
imp 2987 5
all 2988
imp 2989 5
imp 2990 329
imp 2991 5
imp 2992 5
imp 72 2993
imp 2994 5
imp 2995 5
all 2996
imp 2997 5
imp 2998 5
all 2999
imp 3000 5
imp 2843 3001
all 3002
imp 3003 5
imp 2977 3004
imp 3005 5
imp 3006 5
imp 28 3007
imp 3008 5
imp 3009 5
all 3010
imp 3011 5
imp 3012 5
all 3013
imp 3014 5
= 1186 2826
imp 3016 5
all 3017
imp 3018 5
+ 2831 654
= 19 3020
imp 3021 5
all 3022
imp 3023 5
imp 3024 5
imp 3019 3025
imp 3026 5
= 49 1916
imp 3028 5
all 3029
imp 3030 5
+ 1921 12
= 1133 3032
imp 3033 5
all 3034
imp 3035 5
imp 3036 5
imp 3031 3037
imp 3038 5
imp 3039 298
imp 3040 5
imp 3041 5
imp 2917 3042
imp 3043 5
imp 3044 5
all 3045
imp 3046 5
imp 3047 5
all 3048
imp 3049 5
imp 3050 329
imp 3051 5
imp 3052 5
imp 72 3053
imp 3054 5
imp 3055 5
all 3056
imp 3057 5
imp 3058 5
all 3059
imp 3060 5
imp 2843 3061
all 3062
imp 3063 5
imp 3027 3064
imp 3065 5
imp 3066 5
imp 28 3067
imp 3068 5
imp 3069 5
all 3070
imp 3071 5
imp 3072 5
all 3073
imp 3074 5
= 1238 2826
imp 3076 5
all 3077
imp 3078 5
+ 2831 104
= 19 3080
imp 3081 5
all 3082
imp 3083 5
imp 3084 5
imp 3079 3085
imp 3086 5
imp 2982 3042
imp 3088 5
imp 3089 5
all 3090
imp 3091 5
imp 3092 5
all 3093
imp 3094 5
imp 3095 329
imp 3096 5
imp 3097 5
imp 72 3098
imp 3099 5
imp 3100 5
all 3101
imp 3102 5
imp 3103 5
all 3104
imp 3105 5
imp 2843 3106
all 3107
imp 3108 5
imp 3087 3109
imp 3110 5
imp 3111 5
imp 28 3112
imp 3113 5
imp 3114 5
all 3115
imp 3116 5
imp 3117 5
all 3118
imp 3119 5
= 1303 2826
imp 3121 5
all 3122
imp 3123 5
+ 2831 437
= 19 3125
imp 3126 5
all 3127
imp 3128 5
imp 3129 5
imp 3124 3130
imp 3131 5
= 1060 3
imp 3133 5
all 3134
imp 3135 5
imp 3136 97
= 99 122
imp 3138 5
all 3139
imp 3140 5
= 105 984
imp 1106 275
imp 3143 5
imp 3144 5
imp 3142 3145
imp 3146 5
imp 3147 5
all 3148
imp 3149 5
imp 3150 5
all 3151
imp 3152 5
imp 3153 5
all 3154
imp 3155 5
imp 3156 5
all 3157
imp 3158 5
imp 3141 3159
imp 3160 5
imp 3137 3161
imp 3162 5
imp 3163 298
imp 3164 5
imp 3165 5
imp 1000 3166
imp 3167 5
imp 3168 5
all 3169
imp 3170 5
imp 3171 5
all 3172
imp 3173 5
imp 3174 329
imp 3175 5
imp 3176 5
imp 72 3177
imp 3178 5
imp 3179 5
all 3180
imp 3181 5
imp 3182 5
all 3183
imp 3184 5
imp 2843 3185
all 3186
imp 3187 5
imp 3132 3188
imp 3189 5
imp 3190 5
imp 28 3191
imp 3192 5
imp 3193 5
all 3194
imp 3195 5
imp 3196 5
all 3197
imp 3198 5
= 1349 2826
imp 3200 5
all 3201
imp 3202 5
+ 2831 50
= 19 3204
imp 3205 5
all 3206
imp 3207 5
imp 3208 5
imp 3203 3209
imp 3210 5
imp 1929 3166
imp 3212 5
imp 3213 5
all 3214
imp 3215 5
imp 3216 5
all 3217
imp 3218 5
imp 3219 329
imp 3220 5
imp 3221 5
imp 72 3222
imp 3223 5
imp 3224 5
all 3225
imp 3226 5
imp 3227 5
all 3228
imp 3229 5
imp 2843 3230
all 3231
imp 3232 5
imp 3211 3233
imp 3234 5
imp 3235 5
imp 28 3236
imp 3237 5
imp 3238 5
all 3239
imp 3240 5
imp 3241 5
all 3242
imp 3243 5
= 165 2826
imp 3245 5
all 3246
imp 3247 5
+ 2831 3
= 19 3249
imp 3250 5
all 3251
imp 3252 5
imp 3253 5
imp 3248 3254
imp 3255 5
imp 2917 829
imp 3257 5
imp 3258 5
all 3259
imp 3260 5
imp 3261 5
all 3262
imp 3263 5
imp 3264 329
imp 3265 5
imp 3266 5
imp 72 3267
imp 3268 5
imp 3269 5
all 3270
imp 3271 5
imp 3272 5
all 3273
imp 3274 5
imp 2843 3275
all 3276
imp 3277 5
imp 3256 3278
imp 3279 5
imp 3280 5
imp 28 3281
imp 3282 5
imp 3283 5
all 3284
imp 3285 5
imp 3286 5
all 3287
imp 3288 5
= 237 2826
imp 3290 5
all 3291
imp 3292 5
+ 2831 0
= 19 3294
imp 3295 5
all 3296
imp 3297 5
imp 3298 5
imp 3293 3299
imp 3300 5
imp 2982 829
imp 3302 5
imp 3303 5
all 3304
imp 3305 5
imp 3306 5
all 3307
imp 3308 5
imp 3309 329
imp 3310 5
imp 3311 5
imp 72 3312
imp 3313 5
imp 3314 5
all 3315
imp 3316 5
imp 3317 5
all 3318
imp 3319 5
imp 2843 3320
all 3321
imp 3322 5
imp 3301 3323
imp 3324 5
imp 3325 5
imp 28 3326
imp 3327 5
imp 3328 5
all 3329
imp 3330 5
imp 3331 5
all 3332
imp 3333 5
+ 0 90
+ 12 562
* 106 50
+ 3336 3337
= 3335 3338
+ 19 654
+ 1 201
* 106 29
+ 3341 3342
= 3340 3343
= 0 1618
+ 1 437
= 12 3346
imp 3347 5
imp 3345 3348
imp 3349 5
imp 3350 5
imp 3344 3351
imp 3352 5
imp 3353 5
imp 3339 3354
imp 3355 5
imp 3356 5
all 3357
imp 3358 5
imp 3359 5
all 3360
imp 3361 5
imp 3362 5
all 3363
imp 3364 5
imp 3365 5
all 3366
imp 3367 5
imp 3334 3368
imp 3289 3369
imp 3244 3370
imp 3199 3371
imp 3120 3372
imp 3075 3373
imp 3015 3374
imp 2965 3375
imp 2823 3376
imp 2751 3377
= 562 638
imp 3379 5
all 3380
imp 3381 5
imp 3382 5
= 2 73
imp 3384 5
all 3385
imp 3386 5
* 32 1385
s 3388
= 56 3389
imp 3390 5
all 3391
imp 3392 5
* 1 3389
+ 3394 19
= 1071 3395
imp 3396 5
all 3397
imp 3398 5
imp 3399 5
imp 3393 3400
imp 3401 5
imp 3402 301
imp 3403 5
imp 3404 5
all 3405
imp 3406 5
imp 3407 5
all 3408
imp 3409 5
imp 3410 329
imp 3411 5
imp 3412 5
imp 72 3413
imp 3414 5
imp 3415 5
all 3416
imp 3417 5
imp 3418 5
all 3419
imp 3420 5
imp 54 3421
all 3422
imp 3423 5
imp 47 3424
imp 3425 5
imp 3426 5
imp 28 3427
imp 3428 5
imp 3429 5
all 3430
imp 3431 5
imp 3432 5
all 3433
imp 3434 5
imp 366 972
imp 3436 5
imp 3437 5
imp 28 3438
imp 3439 5
imp 3440 5
all 3441
imp 3442 5
imp 3443 5
all 3444
imp 3445 5
* 19 106
+ 1 3447
= 12 3448
imp 3446 3449
imp 3435 3450
imp 3387 3451
all 3452
all 3453
all 3454
+ 664 1
s 373
* 3457 12
s 3458
= 3456 3459
imp 3460 5
all 3461
imp 3462 5
* 1 3459
+ 3464 562
= 19 3465
imp 3466 5
all 3467
imp 3468 5
imp 3469 5
imp 3463 3470
imp 3471 5
= 49 73
imp 3473 5
all 3474
imp 3475 5
s 1133
+ 3477 1
= 3478 50
imp 3479 5
all 3480
imp 3481 5
imp 3482 97
= 649 1133
imp 3484 5
all 3485
imp 3486 5
= 655 934
v n28
= 56 3489
imp 3490 5
all 3491
imp 3492 5
imp 3493 161
all 3494
all 3495
s 1071
* 3497 12
s 3498
= 165 3499
imp 3500 5
all 3501
imp 3502 5
* 1 3499
+ 3504 3
= 19 3505
imp 3506 5
all 3507
imp 3508 5
imp 3509 5
imp 3503 3510
imp 3511 5
imp 3512 5
imp 3496 3513
imp 3514 5
imp 3515 5
imp 121 3516
imp 3517 5
imp 3518 5
all 3519
imp 3520 5
imp 3521 5
all 3522
imp 3523 5
imp 3524 694
imp 3525 5
imp 3526 5
imp 3488 3527
imp 3528 5
imp 3529 5
all 3530
imp 3531 5
imp 3532 5
all 3533
imp 3534 5
imp 3535 5
all 3536
imp 3537 5
imp 3538 5
all 3539
imp 3540 5
imp 3487 3541
imp 3542 5
imp 3483 3543
imp 3544 5
imp 3545 728
imp 3546 5
imp 3547 5
all 3548
imp 3549 5
= 49 2372
imp 3551 5
all 3552
imp 3553 5
+ 2377 12
= 934 3555
imp 3556 5
all 3557
imp 3558 5
imp 3559 5
imp 3554 3560
imp 3561 5
imp 3562 298
imp 3563 5
imp 3564 5
imp 3550 3565
imp 3566 5
imp 3567 5
all 3568
imp 3569 5
imp 3570 5
all 3571
imp 3572 5
imp 3573 329
imp 3574 5
imp 3575 5
imp 72 3576
imp 3577 5
imp 3578 5
all 3579
imp 3580 5
imp 3581 5
all 3582
imp 3583 5
imp 3476 3584
all 3585
imp 3586 5
imp 3472 3587
imp 3588 5
imp 3589 5
imp 28 3590
imp 3591 5
imp 3592 5
all 3593
imp 3594 5
imp 3595 5
all 3596
imp 3597 5
= 457 3459
imp 3599 5
all 3600
imp 3601 5
+ 3464 201
= 19 3603
imp 3604 5
all 3605
imp 3606 5
imp 3607 5
imp 3602 3608
imp 3609 5
imp 3545 868
imp 3611 5
imp 3612 5
all 3613
imp 3614 5
imp 3615 3565
imp 3616 5
imp 3617 5
all 3618
imp 3619 5
imp 3620 5
all 3621
imp 3622 5
imp 3623 329
imp 3624 5
imp 3625 5
imp 72 3626
imp 3627 5
imp 3628 5
all 3629
imp 3630 5
imp 3631 5
all 3632
imp 3633 5
imp 3476 3634
all 3635
imp 3636 5
imp 3610 3637
imp 3638 5
imp 3639 5
imp 28 3640
imp 3641 5
imp 3642 5
all 3643
imp 3644 5
imp 3645 5
all 3646
imp 3647 5
= 92 3459
imp 3649 5
all 3650
imp 3651 5
+ 3464 90
= 19 3653
imp 3654 5
all 3655
imp 3656 5
imp 3657 5
imp 3652 3658
imp 3659 5
imp 3550 1151
imp 3661 5
imp 3662 5
all 3663
imp 3664 5
imp 3665 5
all 3666
imp 3667 5
imp 3668 329
imp 3669 5
imp 3670 5
imp 72 3671
imp 3672 5
imp 3673 5
all 3674
imp 3675 5
imp 3676 5
all 3677
imp 3678 5
imp 3476 3679
all 3680
imp 3681 5
imp 3660 3682
imp 3683 5
imp 3684 5
imp 28 3685
imp 3686 5
imp 3687 5
all 3688
imp 3689 5
imp 3690 5
all 3691
imp 3692 5
= 1186 3459
imp 3694 5
all 3695
imp 3696 5
+ 3464 654
= 19 3698
imp 3699 5
all 3700
imp 3701 5
imp 3702 5
imp 3697 3703
imp 3704 5
imp 3615 1151
imp 3706 5
imp 3707 5
all 3708
imp 3709 5
imp 3710 5
all 3711
imp 3712 5
imp 3713 329
imp 3714 5
imp 3715 5
imp 72 3716
imp 3717 5
imp 3718 5
all 3719
imp 3720 5
imp 3721 5
all 3722
imp 3723 5
imp 3476 3724
all 3725
imp 3726 5
imp 3705 3727
imp 3728 5
imp 3729 5
imp 28 3730
imp 3731 5
imp 3732 5
all 3733
imp 3734 5
imp 3735 5
all 3736
imp 3737 5
= 1238 3459
imp 3739 5
all 3740
imp 3741 5
+ 3464 104
= 19 3743
imp 3744 5
all 3745
imp 3746 5
imp 3747 5
imp 3742 3748
imp 3749 5
= 2845 3
imp 3751 5
all 3752
imp 3753 5
imp 3754 97
= 99 468
imp 3756 5
all 3757
imp 3758 5
= 105 991
imp 2891 275
imp 3761 5
imp 3762 5
imp 3760 3763
imp 3764 5
imp 3765 5
all 3766
imp 3767 5
imp 3768 5
all 3769
imp 3770 5
imp 3771 5
all 3772
imp 3773 5
imp 3774 5
all 3775
imp 3776 5
imp 3759 3777
imp 3778 5
imp 3755 3779
imp 3780 5
imp 3781 298
imp 3782 5
imp 3783 5
imp 2385 3784
imp 3785 5
imp 3786 5
all 3787
imp 3788 5
imp 3789 5
all 3790
imp 3791 5
imp 3792 329
imp 3793 5
imp 3794 5
imp 72 3795
imp 3796 5
imp 3797 5
all 3798
imp 3799 5
imp 3800 5
all 3801
imp 3802 5
imp 3476 3803
all 3804
imp 3805 5
imp 3750 3806
imp 3807 5
imp 3808 5
imp 28 3809
imp 3810 5
imp 3811 5
all 3812
imp 3813 5
imp 3814 5
all 3815
imp 3816 5
= 1303 3459
imp 3818 5
all 3819
imp 3820 5
+ 3464 437
= 19 3822
imp 3823 5
all 3824
imp 3825 5
imp 3826 5
imp 3821 3827
imp 3828 5
imp 1373 3784
imp 3830 5
imp 3831 5
all 3832
imp 3833 5
imp 3834 5
all 3835
imp 3836 5
imp 3837 329
imp 3838 5
imp 3839 5
imp 72 3840
imp 3841 5
imp 3842 5
all 3843
imp 3844 5
imp 3845 5
all 3846
imp 3847 5
imp 3476 3848
all 3849
imp 3850 5
imp 3829 3851
imp 3852 5
imp 3853 5
imp 28 3854
imp 3855 5
imp 3856 5
all 3857
imp 3858 5
imp 3859 5
all 3860
imp 3861 5
= 31 3459
imp 3863 5
all 3864
imp 3865 5
+ 3464 29
= 19 3867
imp 3868 5
all 3869
imp 3870 5
imp 3871 5
imp 3866 3872
imp 3873 5
imp 3550 829
imp 3875 5
imp 3876 5
all 3877
imp 3878 5
imp 3879 5
all 3880
imp 3881 5
imp 3882 329
imp 3883 5
imp 3884 5
imp 72 3885
imp 3886 5
imp 3887 5
all 3888
imp 3889 5
imp 3890 5
all 3891
imp 3892 5
imp 3476 3893
all 3894
imp 3895 5
imp 3874 3896
imp 3897 5
imp 3898 5
imp 28 3899
imp 3900 5
imp 3901 5
all 3902
imp 3903 5
imp 3904 5
all 3905
imp 3906 5
= 237 3459
imp 3908 5
all 3909
imp 3910 5
+ 3464 0
= 19 3912
imp 3913 5
all 3914
imp 3915 5
imp 3916 5
imp 3911 3917
imp 3918 5
imp 3615 829
imp 3920 5
imp 3921 5
all 3922
imp 3923 5
imp 3924 5
all 3925
imp 3926 5
imp 3927 329
imp 3928 5
imp 3929 5
imp 72 3930
imp 3931 5
imp 3932 5
all 3933
imp 3934 5
imp 3935 5
all 3936
imp 3937 5
imp 3476 3938
all 3939
imp 3940 5
imp 3919 3941
imp 3942 5
imp 3943 5
imp 28 3944
imp 3945 5
imp 3946 5
all 3947
imp 3948 5
imp 3949 5
all 3950
imp 3951 5
+ 0 201
+ 12 106
* 373 3
+ 3954 3955
= 3953 3956
+ 19 90
+ 1 562
* 373 29
+ 3959 3960
= 3958 3961
= 0 3340
+ 1 104
= 12 3964
imp 3965 5
imp 3963 3966
imp 3967 5
imp 3968 5
imp 3962 3969
imp 3970 5
imp 3971 5
imp 3957 3972
imp 3973 5
imp 3974 5
all 3975
imp 3976 5
imp 3977 5
all 3978
imp 3979 5
imp 3980 5
all 3981
imp 3982 5
imp 3983 5
all 3984
imp 3985 5
imp 3952 3986
imp 3907 3987
imp 3862 3988
imp 3817 3989
imp 3738 3990
imp 3693 3991
imp 3648 3992
imp 3598 3993
imp 3455 3994
imp 3383 3995
all 3996
= 106 638
imp 3998 5
all 3999
imp 4000 5
imp 4001 5
= 2 80
imp 4003 5
all 4004
imp 4005 5
* 32 1071
s 4007
= 56 4008
imp 4009 5
all 4010
imp 4011 5
* 1 4008
+ 4013 19
= 2856 4014
imp 4015 5
all 4016
imp 4017 5
imp 4018 5
imp 4012 4019
imp 4020 5
imp 4021 301
imp 4022 5
imp 4023 5
all 4024
imp 4025 5
imp 4026 5
all 4027
imp 4028 5
imp 4029 329
imp 4030 5
imp 4031 5
imp 72 4032
imp 4033 5
imp 4034 5
all 4035
imp 4036 5
imp 4037 5
all 4038
imp 4039 5
imp 54 4040
all 4041
imp 4042 5
imp 47 4043
imp 4044 5
imp 4045 5
imp 28 4046
imp 4047 5
imp 4048 5
all 4049
imp 4050 5
imp 4051 5
all 4052
imp 4053 5
imp 366 2792
imp 4055 5
imp 4056 5
imp 28 4057
imp 4058 5
imp 4059 5
all 4060
imp 4061 5
imp 4062 5
all 4063
imp 4064 5
* 19 373
+ 1 4066
= 12 4067
imp 4065 4068
imp 4054 4069
imp 4006 4070
all 4071
all 4072
all 4073
+ 2824 1
* 1733 12
s 4076
= 4075 4077
imp 4078 5
all 4079
imp 4080 5
* 1 4077
+ 4082 106
= 19 4083
imp 4084 5
all 4085
imp 4086 5
imp 4087 5
imp 4081 4088
imp 4089 5
= 49 80
imp 4091 5
all 4092
imp 4093 5
+ 1752 1
= 4095 50
imp 4096 5
all 4097
imp 4098 5
imp 4099 97
= 649 984
imp 4101 5
all 4102
imp 4103 5
= 655 941
v n29
= 56 4106
imp 4107 5
all 4108
imp 4109 5
imp 4110 161
all 4111
all 4112
s 2856
* 4114 12
s 4115
= 165 4116
imp 4117 5
all 4118
imp 4119 5
* 1 4116
+ 4121 3
= 19 4122
imp 4123 5
all 4124
imp 4125 5
imp 4126 5
imp 4120 4127
imp 4128 5
imp 4129 5
imp 4113 4130
imp 4131 5
imp 4132 5
imp 121 4133
imp 4134 5
imp 4135 5
all 4136
imp 4137 5
imp 4138 5
all 4139
imp 4140 5
imp 4141 694
imp 4142 5
imp 4143 5
imp 4105 4144
imp 4145 5
imp 4146 5
all 4147
imp 4148 5
imp 4149 5
all 4150
imp 4151 5
imp 4152 5
all 4153
imp 4154 5
imp 4155 5
all 4156
imp 4157 5
imp 4104 4158
imp 4159 5
imp 4100 4160
imp 4161 5
imp 4162 728
imp 4163 5
imp 4164 5
all 4165
imp 4166 5
= 49 936
imp 4168 5
all 4169
imp 4170 5
+ 942 12
= 941 4172
imp 4173 5
all 4174
imp 4175 5
imp 4176 5
imp 4171 4177
imp 4178 5
imp 4179 298
imp 4180 5
imp 4181 5
imp 4167 4182
imp 4183 5
imp 4184 5
all 4185
imp 4186 5
imp 4187 5
all 4188
imp 4189 5
imp 4190 329
imp 4191 5
imp 4192 5
imp 72 4193
imp 4194 5
imp 4195 5
all 4196
imp 4197 5
imp 4198 5
all 4199
imp 4200 5
imp 4094 4201
all 4202
imp 4203 5
imp 4090 4204
imp 4205 5
imp 4206 5
imp 28 4207
imp 4208 5
imp 4209 5
all 4210
imp 4211 5
imp 4212 5
all 4213
imp 4214 5
= 3456 4077
imp 4216 5
all 4217
imp 4218 5
+ 4082 562
= 19 4220
imp 4221 5
all 4222
imp 4223 5
imp 4224 5
imp 4219 4225
imp 4226 5
imp 4162 868
imp 4228 5
imp 4229 5
all 4230
imp 4231 5
imp 4232 4182
imp 4233 5
imp 4234 5
all 4235
imp 4236 5
imp 4237 5
all 4238
imp 4239 5
imp 4240 329
imp 4241 5
imp 4242 5
imp 72 4243
imp 4244 5
imp 4245 5
all 4246
imp 4247 5
imp 4248 5
all 4249
imp 4250 5
imp 4094 4251
all 4252
imp 4253 5
imp 4227 4254
imp 4255 5
imp 4256 5
imp 28 4257
imp 4258 5
imp 4259 5
all 4260
imp 4261 5
imp 4262 5
all 4263
imp 4264 5
= 457 4077
imp 4266 5
all 4267
imp 4268 5
+ 4082 201
= 19 4270
imp 4271 5
all 4272
imp 4273 5
imp 4274 5
imp 4269 4275
imp 4276 5
imp 4167 2932
imp 4278 5
imp 4279 5
all 4280
imp 4281 5
imp 4282 5
all 4283
imp 4284 5
imp 4285 329
imp 4286 5
imp 4287 5
imp 72 4288
imp 4289 5
imp 4290 5
all 4291
imp 4292 5
imp 4293 5
all 4294
imp 4295 5
imp 4094 4296
all 4297
imp 4298 5
imp 4277 4299
imp 4300 5
imp 4301 5
imp 28 4302
imp 4303 5
imp 4304 5
all 4305
imp 4306 5
imp 4307 5
all 4308
imp 4309 5
= 92 4077
imp 4311 5
all 4312
imp 4313 5
+ 4082 90
= 19 4315
imp 4316 5
all 4317
imp 4318 5
imp 4319 5
imp 4314 4320
imp 4321 5
imp 4232 2932
imp 4323 5
imp 4324 5
all 4325
imp 4326 5
imp 4327 5
all 4328
imp 4329 5
imp 4330 329
imp 4331 5
imp 4332 5
imp 72 4333
imp 4334 5
imp 4335 5
all 4336
imp 4337 5
imp 4338 5
all 4339
imp 4340 5
imp 4094 4341
all 4342
imp 4343 5
imp 4322 4344
imp 4345 5
imp 4346 5
imp 28 4347
imp 4348 5
imp 4349 5
all 4350
imp 4351 5
imp 4352 5
all 4353
imp 4354 5
= 1186 4077
imp 4356 5
all 4357
imp 4358 5
+ 4082 654
= 19 4360
imp 4361 5
all 4362
imp 4363 5
imp 4364 5
imp 4359 4365
imp 4366 5
= 3478 3
imp 4368 5
all 4369
imp 4370 5
imp 4371 97
= 99 1133
imp 4373 5
all 4374
imp 4375 5
= 105 934
imp 3524 275
imp 4378 5
imp 4379 5
imp 4377 4380
imp 4381 5
imp 4382 5
all 4383
imp 4384 5
imp 4385 5
all 4386
imp 4387 5
imp 4388 5
all 4389
imp 4390 5
imp 4391 5
all 4392
imp 4393 5
imp 4376 4394
imp 4395 5
imp 4372 4396
imp 4397 5
imp 4398 298
imp 4399 5
imp 4400 5
imp 950 4401
imp 4402 5
imp 4403 5
all 4404
imp 4405 5
imp 4406 5
all 4407
imp 4408 5
imp 4409 329
imp 4410 5
imp 4411 5
imp 72 4412
imp 4413 5
imp 4414 5
all 4415
imp 4416 5
imp 4417 5
all 4418
imp 4419 5
imp 4094 4420
all 4421
imp 4422 5
imp 4367 4423
imp 4424 5
imp 4425 5
imp 28 4426
imp 4427 5
imp 4428 5
all 4429
imp 4430 5
imp 4431 5
all 4432
imp 4433 5
= 165 4077
imp 4435 5
all 4436
imp 4437 5
+ 4082 3
= 19 4439
imp 4440 5
all 4441
imp 4442 5
imp 4443 5
imp 4438 4444
imp 4445 5
imp 1000 4401
imp 4447 5
imp 4448 5
all 4449
imp 4450 5
imp 4451 5
all 4452
imp 4453 5
imp 4454 329
imp 4455 5
imp 4456 5
imp 72 4457
imp 4458 5
imp 4459 5
all 4460
imp 4461 5
imp 4462 5
all 4463
imp 4464 5
imp 4094 4465
all 4466
imp 4467 5
imp 4446 4468
imp 4469 5
imp 4470 5
imp 28 4471
imp 4472 5
imp 4473 5
all 4474
imp 4475 5
imp 4476 5
all 4477
imp 4478 5
= 31 4077
imp 4480 5
all 4481
imp 4482 5
+ 4082 29
= 19 4484
imp 4485 5
all 4486
imp 4487 5
imp 4488 5
imp 4483 4489
imp 4490 5
imp 4167 829
imp 4492 5
imp 4493 5
all 4494
imp 4495 5
imp 4496 5
all 4497
imp 4498 5
imp 4499 329
imp 4500 5
imp 4501 5
imp 72 4502
imp 4503 5
imp 4504 5
all 4505
imp 4506 5
imp 4507 5
all 4508
imp 4509 5
imp 4094 4510
all 4511
imp 4512 5
imp 4491 4513
imp 4514 5
imp 4515 5
imp 28 4516
imp 4517 5
imp 4518 5
all 4519
imp 4520 5
imp 4521 5
all 4522
imp 4523 5
= 237 4077
imp 4525 5
all 4526
imp 4527 5
+ 4082 0
= 19 4529
imp 4530 5
all 4531
imp 4532 5
imp 4533 5
imp 4528 4534
imp 4535 5
imp 4232 829
imp 4537 5
imp 4538 5
all 4539
imp 4540 5
imp 4541 5
all 4542
imp 4543 5
imp 4544 329
imp 4545 5
imp 4546 5
imp 72 4547
imp 4548 5
imp 4549 5
all 4550
imp 4551 5
imp 4552 5
all 4553
imp 4554 5
imp 4094 4555
all 4556
imp 4557 5
imp 4536 4558
imp 4559 5
imp 4560 5
imp 28 4561
imp 4562 5
imp 4563 5
all 4564
imp 4565 5
imp 4566 5
all 4567
imp 4568 5
+ 0 562
+ 12 373
* 73 3
+ 4571 4572
= 4570 4573
+ 19 201
+ 1 106
* 73 29
+ 4576 4577
= 4575 4578
= 0 3958
imp 4580 1627
imp 4581 5
imp 4582 5
imp 4579 4583
imp 4584 5
imp 4585 5
imp 4574 4586
imp 4587 5
imp 4588 5
all 4589
imp 4590 5
imp 4591 5
all 4592
imp 4593 5
imp 4594 5
all 4595
imp 4596 5
imp 4597 5
all 4598
imp 4599 5
imp 4569 4600
imp 4524 4601
imp 4479 4602
imp 4434 4603
imp 4355 4604
imp 4310 4605
imp 4265 4606
imp 4215 4607
imp 4074 4608
imp 4002 4609
all 4610
all 4611
= 373 638
imp 4613 5
all 4614
imp 4615 5
imp 4616 5
= 2 476
imp 4618 5
all 4619
imp 4620 5
* 32 2856
s 4622
= 56 4623
imp 4624 5
all 4625
imp 4626 5
* 1 4623
+ 4628 19
= 3489 4629
imp 4630 5
all 4631
imp 4632 5
imp 4633 5
imp 4627 4634
imp 4635 5
imp 4636 301
imp 4637 5
imp 4638 5
all 4639
imp 4640 5
imp 4641 5
all 4642
imp 4643 5
imp 4644 329
imp 4645 5
imp 4646 5
imp 72 4647
imp 4648 5
imp 4649 5
all 4650
imp 4651 5
imp 4652 5
all 4653
imp 4654 5
imp 54 4655
all 4656
imp 4657 5
imp 47 4658
imp 4659 5
imp 4660 5
imp 28 4661
imp 4662 5
imp 4663 5
all 4664
imp 4665 5
imp 4666 5
all 4667
imp 4668 5
imp 366 3424
imp 4670 5
imp 4671 5
imp 28 4672
imp 4673 5
imp 4674 5
all 4675
imp 4676 5
imp 4677 5
all 4678
imp 4679 5
* 19 73
+ 1 4681
= 12 4682
imp 4680 4683
imp 4669 4684
imp 4621 4685
all 4686
all 4687
all 4688
+ 3457 1
= 4690 168
imp 4691 5
all 4692
imp 4693 5
+ 173 373
= 19 4695
imp 4696 5
all 4697
imp 4698 5
imp 4699 5
imp 4694 4700
imp 4701 5
= 49 476
imp 4703 5
all 4704
imp 4705 5
+ 2118 1
= 4707 50
imp 4708 5
all 4709
imp 4710 5
imp 4711 97
= 649 991
imp 4713 5
all 4714
imp 4715 5
= 655 1385
v n30
= 56 4718
imp 4719 5
all 4720
imp 4721 5
imp 4722 161
all 4723
all 4724
s 3489
* 4726 12
s 4727
= 165 4728
imp 4729 5
all 4730
imp 4731 5
* 1 4728
+ 4733 3
= 19 4734
imp 4735 5
all 4736
imp 4737 5
imp 4738 5
imp 4732 4739
imp 4740 5
imp 4741 5
imp 4725 4742
imp 4743 5
imp 4744 5
imp 121 4745
imp 4746 5
imp 4747 5
all 4748
imp 4749 5
imp 4750 5
all 4751
imp 4752 5
imp 4753 694
imp 4754 5
imp 4755 5
imp 4717 4756
imp 4757 5
imp 4758 5
all 4759
imp 4760 5
imp 4761 5
all 4762
imp 4763 5
imp 4764 5
all 4765
imp 4766 5
imp 4767 5
all 4768
imp 4769 5
imp 4716 4770
imp 4771 5
imp 4712 4772
imp 4773 5
imp 4774 728
imp 4775 5
imp 4776 5
all 4777
imp 4778 5
= 49 2757
imp 4780 5
all 4781
imp 4782 5
+ 2762 12
= 1385 4784
imp 4785 5
all 4786
imp 4787 5
imp 4788 5
imp 4783 4789
imp 4790 5
imp 4791 298
imp 4792 5
imp 4793 5
imp 4779 4794
imp 4795 5
imp 4796 5
all 4797
imp 4798 5
imp 4799 5
all 4800
imp 4801 5
imp 4802 329
imp 4803 5
imp 4804 5
imp 72 4805
imp 4806 5
imp 4807 5
all 4808
imp 4809 5
imp 4810 5
all 4811
imp 4812 5
imp 4706 4813
all 4814
imp 4815 5
imp 4702 4816
imp 4817 5
imp 4818 5
imp 28 4819
imp 4820 5
imp 4821 5
all 4822
imp 4823 5
imp 4824 5
all 4825
imp 4826 5
= 4075 168
imp 4828 5
all 4829
imp 4830 5
+ 173 106
= 19 4832
imp 4833 5
all 4834
imp 4835 5
imp 4836 5
imp 4831 4837
imp 4838 5
imp 4774 868
imp 4840 5
imp 4841 5
all 4842
imp 4843 5
imp 4844 4794
imp 4845 5
imp 4846 5
all 4847
imp 4848 5
imp 4849 5
all 4850
imp 4851 5
imp 4852 329
imp 4853 5
imp 4854 5
imp 72 4855
imp 4856 5
imp 4857 5
all 4858
imp 4859 5
imp 4860 5
all 4861
imp 4862 5
imp 4706 4863
all 4864
imp 4865 5
imp 4839 4866
imp 4867 5
imp 4868 5
imp 28 4869
imp 4870 5
imp 4871 5
all 4872
imp 4873 5
imp 4874 5
all 4875
imp 4876 5
= 3456 168
imp 4878 5
all 4879
imp 4880 5
+ 173 562
= 19 4882
imp 4883 5
all 4884
imp 4885 5
imp 4886 5
imp 4881 4887
imp 4888 5
imp 4779 3565
imp 4890 5
imp 4891 5
all 4892
imp 4893 5
imp 4894 5
all 4895
imp 4896 5
imp 4897 329
imp 4898 5
imp 4899 5
imp 72 4900
imp 4901 5
imp 4902 5
all 4903
imp 4904 5
imp 4905 5
all 4906
imp 4907 5
imp 4706 4908
all 4909
imp 4910 5
imp 4889 4911
imp 4912 5
imp 4913 5
imp 28 4914
imp 4915 5
imp 4916 5
all 4917
imp 4918 5
imp 4919 5
all 4920
imp 4921 5
= 457 168
imp 4923 5
all 4924
imp 4925 5
+ 173 201
= 19 4927
imp 4928 5
all 4929
imp 4930 5
imp 4931 5
imp 4926 4932
imp 4933 5
imp 4844 3565
imp 4935 5
imp 4936 5
all 4937
imp 4938 5
imp 4939 5
all 4940
imp 4941 5
imp 4942 329
imp 4943 5
imp 4944 5
imp 72 4945
imp 4946 5
imp 4947 5
all 4948
imp 4949 5
imp 4950 5
all 4951
imp 4952 5
imp 4706 4953
all 4954
imp 4955 5
imp 4934 4956
imp 4957 5
imp 4958 5
imp 28 4959
imp 4960 5
imp 4961 5
all 4962
imp 4963 5
imp 4964 5
all 4965
imp 4966 5
= 1349 168
imp 4968 5
all 4969
imp 4970 5
+ 173 50
= 19 4972
imp 4973 5
all 4974
imp 4975 5
imp 4976 5
imp 4971 4977
imp 4978 5
= 4095 3
imp 4980 5
all 4981
imp 4982 5
imp 4983 97
= 99 984
imp 4985 5
all 4986
imp 4987 5
= 105 941
imp 4141 275
imp 4990 5
imp 4991 5
imp 4989 4992
imp 4993 5
imp 4994 5
all 4995
imp 4996 5
imp 4997 5
all 4998
imp 4999 5
imp 5000 5
all 5001
imp 5002 5
imp 5003 5
all 5004
imp 5005 5
imp 4988 5006
imp 5007 5
imp 4984 5008
imp 5009 5
imp 5010 298
imp 5011 5
imp 5012 5
imp 2770 5013
imp 5014 5
imp 5015 5
all 5016
imp 5017 5
imp 5018 5
all 5019
imp 5020 5
imp 5021 329
imp 5022 5
imp 5023 5
imp 72 5024
imp 5025 5
imp 5026 5
all 5027
imp 5028 5
imp 5029 5
all 5030
imp 5031 5
imp 4706 5032
all 5033
imp 5034 5
imp 4979 5035
imp 5036 5
imp 5037 5
imp 28 5038
imp 5039 5
imp 5040 5
all 5041
imp 5042 5
imp 5043 5
all 5044
imp 5045 5
imp 2385 5013
imp 5047 5
imp 5048 5
all 5049
imp 5050 5
imp 5051 5
all 5052
imp 5053 5
imp 5054 329
imp 5055 5
imp 5056 5
imp 72 5057
imp 5058 5
imp 5059 5
all 5060
imp 5061 5
imp 5062 5
all 5063
imp 5064 5
imp 4706 5065
all 5066
imp 5067 5
imp 181 5068
imp 5069 5
imp 5070 5
imp 28 5071
imp 5072 5
imp 5073 5
all 5074
imp 5075 5
imp 5076 5
all 5077
imp 5078 5
= 31 168
imp 5080 5
all 5081
imp 5082 5
+ 173 29
= 19 5084
imp 5085 5
all 5086
imp 5087 5
imp 5088 5
imp 5083 5089
imp 5090 5
imp 4779 829
imp 5092 5
imp 5093 5
all 5094
imp 5095 5
imp 5096 5
all 5097
imp 5098 5
imp 5099 329
imp 5100 5
imp 5101 5
imp 72 5102
imp 5103 5
imp 5104 5
all 5105
imp 5106 5
imp 5107 5
all 5108
imp 5109 5
imp 4706 5110
all 5111
imp 5112 5
imp 5091 5113
imp 5114 5
imp 5115 5
imp 28 5116
imp 5117 5
imp 5118 5
all 5119
imp 5120 5
imp 5121 5
all 5122
imp 5123 5
= 237 168
imp 5125 5
all 5126
imp 5127 5
+ 173 0
= 19 5129
imp 5130 5
all 5131
imp 5132 5
imp 5133 5
imp 5128 5134
imp 5135 5
imp 4844 829
imp 5137 5
imp 5138 5
all 5139
imp 5140 5
imp 5141 5
all 5142
imp 5143 5
imp 5144 329
imp 5145 5
imp 5146 5
imp 72 5147
imp 5148 5
imp 5149 5
all 5150
imp 5151 5
imp 5152 5
all 5153
imp 5154 5
imp 4706 5155
all 5156
imp 5157 5
imp 5136 5158
imp 5159 5
imp 5160 5
imp 28 5161
imp 5162 5
imp 5163 5
all 5164
imp 5165 5
imp 5166 5
all 5167
imp 5168 5
+ 0 106
+ 12 73
* 80 3
+ 5171 5172
= 5170 5173
+ 19 562
+ 1 373
* 80 29
+ 5176 5177
= 5175 5178
imp 5179 1630
imp 5180 5
imp 5181 5
imp 5174 5182
imp 5183 5
imp 5184 5
all 5185
imp 5186 5
imp 5187 5
all 5188
imp 5189 5
imp 5190 5
all 5191
imp 5192 5
imp 5193 5
all 5194
imp 5195 5
imp 5169 5196
imp 5124 5197
imp 5079 5198
imp 5046 5199
imp 4967 5200
imp 4922 5201
imp 4877 5202
imp 4827 5203
imp 4689 5204
imp 4617 5205
all 5206
all 5207
all 5208
= 73 638
imp 5210 5
all 5211
imp 5212 5
imp 5213 5
= 2 122
imp 5215 5
all 5216
imp 5217 5
* 32 3489
s 5219
= 56 5220
imp 5221 5
all 5222
imp 5223 5
* 1 5220
+ 5225 19
= 4106 5226
imp 5227 5
all 5228
imp 5229 5
imp 5230 5
imp 5224 5231
imp 5232 5
imp 5233 301
imp 5234 5
imp 5235 5
all 5236
imp 5237 5
imp 5238 5
all 5239
imp 5240 5
imp 5241 329
imp 5242 5
imp 5243 5
imp 72 5244
imp 5245 5
imp 5246 5
all 5247
imp 5248 5
imp 5249 5
all 5250
imp 5251 5
imp 54 5252
all 5253
imp 5254 5
imp 47 5255
imp 5256 5
imp 5257 5
imp 28 5258
imp 5259 5
imp 5260 5
all 5261
imp 5262 5
imp 5263 5
all 5264
imp 5265 5
imp 366 4043
imp 5267 5
imp 5268 5
imp 28 5269
imp 5270 5
imp 5271 5
all 5272
imp 5273 5
imp 5274 5
all 5275
imp 5276 5
* 19 80
+ 1 5278
= 12 5279
imp 5277 5280
imp 5266 5281
imp 5218 5282
all 5283
all 5284
all 5285
= 1734 479
imp 5287 5
all 5288
imp 5289 5
+ 484 73
= 19 5291
imp 5292 5
all 5293
imp 5294 5
imp 5295 5
imp 5290 5296
imp 5297 5
= 49 122
imp 5299 5
all 5300
imp 5301 5
+ 1393 1
= 5303 50
imp 5304 5
all 5305
imp 5306 5
imp 5307 97
= 649 934
imp 5309 5
all 5310
imp 5311 5
= 655 1071
v n31
= 56 5314
imp 5315 5
all 5316
imp 5317 5
imp 5318 161
all 5319
all 5320
s 4106
* 5322 12
s 5323
= 165 5324
imp 5325 5
all 5326
imp 5327 5
* 1 5324
+ 5329 3
= 19 5330
imp 5331 5
all 5332
imp 5333 5
imp 5334 5
imp 5328 5335
imp 5336 5
imp 5337 5
imp 5321 5338
imp 5339 5
imp 5340 5
imp 121 5341
imp 5342 5
imp 5343 5
all 5344
imp 5345 5
imp 5346 5
all 5347
imp 5348 5
imp 5349 694
imp 5350 5
imp 5351 5
imp 5313 5352
imp 5353 5
imp 5354 5
all 5355
imp 5356 5
imp 5357 5
all 5358
imp 5359 5
imp 5360 5
all 5361
imp 5362 5
imp 5363 5
all 5364
imp 5365 5
imp 5312 5366
imp 5367 5
imp 5308 5368
imp 5369 5
imp 5370 728
imp 5371 5
imp 5372 5
all 5373
imp 5374 5
= 49 3389
imp 5376 5
all 5377
imp 5378 5
+ 3394 12
= 1071 5380
imp 5381 5
all 5382
imp 5383 5
imp 5384 5
imp 5379 5385
imp 5386 5
imp 5387 298
imp 5388 5
imp 5389 5
imp 5375 5390
imp 5391 5
imp 5392 5
all 5393
imp 5394 5
imp 5395 5
all 5396
imp 5397 5
imp 5398 329
imp 5399 5
imp 5400 5
imp 72 5401
imp 5402 5
imp 5403 5
all 5404
imp 5405 5
imp 5406 5
all 5407
imp 5408 5
imp 5302 5409
all 5410
imp 5411 5
imp 5298 5412
imp 5413 5
imp 5414 5
imp 28 5415
imp 5416 5
imp 5417 5
all 5418
imp 5419 5
imp 5420 5
all 5421
imp 5422 5
= 4690 479
imp 5424 5
all 5425
imp 5426 5
+ 484 373
= 19 5428
imp 5429 5
all 5430
imp 5431 5
imp 5432 5
imp 5427 5433
imp 5434 5
imp 5370 868
imp 5436 5
imp 5437 5
all 5438
imp 5439 5
imp 5440 5390
imp 5441 5
imp 5442 5
all 5443
imp 5444 5
imp 5445 5
all 5446
imp 5447 5
imp 5448 329
imp 5449 5
imp 5450 5
imp 72 5451
imp 5452 5
imp 5453 5
all 5454
imp 5455 5
imp 5456 5
all 5457
imp 5458 5
imp 5302 5459
all 5460
imp 5461 5
imp 5435 5462
imp 5463 5
imp 5464 5
imp 28 5465
imp 5466 5
imp 5467 5
all 5468
imp 5469 5
imp 5470 5
all 5471
imp 5472 5
= 4075 479
imp 5474 5
all 5475
imp 5476 5
+ 484 106
= 19 5478
imp 5479 5
all 5480
imp 5481 5
imp 5482 5
imp 5477 5483
imp 5484 5
imp 5375 4182
imp 5486 5
imp 5487 5
all 5488
imp 5489 5
imp 5490 5
all 5491
imp 5492 5
imp 5493 329
imp 5494 5
imp 5495 5
imp 72 5496
imp 5497 5
imp 5498 5
all 5499
imp 5500 5
imp 5501 5
all 5502
imp 5503 5
imp 5302 5504
all 5505
imp 5506 5
imp 5485 5507
imp 5508 5
imp 5509 5
imp 28 5510
imp 5511 5
imp 5512 5
all 5513
imp 5514 5
imp 5515 5
all 5516
imp 5517 5
= 1303 479
imp 5519 5
all 5520
imp 5521 5
+ 484 437
= 19 5523
imp 5524 5
all 5525
imp 5526 5
imp 5527 5
imp 5522 5528
imp 5529 5
imp 5440 4182
imp 5531 5
imp 5532 5
all 5533
imp 5534 5
imp 5535 5
all 5536
imp 5537 5
imp 5538 329
imp 5539 5
imp 5540 5
imp 72 5541
imp 5542 5
imp 5543 5
all 5544
imp 5545 5
imp 5546 5
all 5547
imp 5548 5
imp 5302 5549
all 5550
imp 5551 5
imp 5530 5552
imp 5553 5
imp 5554 5
imp 28 5555
imp 5556 5
imp 5557 5
all 5558
imp 5559 5
imp 5560 5
all 5561
imp 5562 5
= 1349 479
imp 5564 5
all 5565
imp 5566 5
+ 484 50
= 19 5568
imp 5569 5
all 5570
imp 5571 5
imp 5572 5
imp 5567 5573
imp 5574 5
= 4707 3
imp 5576 5
all 5577
imp 5578 5
imp 5579 97
= 99 991
imp 5581 5
all 5582
imp 5583 5
= 105 1385
imp 4753 275
imp 5586 5
imp 5587 5
imp 5585 5588
imp 5589 5
imp 5590 5
all 5591
imp 5592 5
imp 5593 5
all 5594
imp 5595 5
imp 5596 5
all 5597
imp 5598 5
imp 5599 5
all 5600
imp 5601 5
imp 5584 5602
imp 5603 5
imp 5580 5604
imp 5605 5
imp 5606 298
imp 5607 5
imp 5608 5
imp 3402 5609
imp 5610 5
imp 5611 5
all 5612
imp 5613 5
imp 5614 5
all 5615
imp 5616 5
imp 5617 329
imp 5618 5
imp 5619 5
imp 72 5620
imp 5621 5
imp 5622 5
all 5623
imp 5624 5
imp 5625 5
all 5626
imp 5627 5
imp 5302 5628
all 5629
imp 5630 5
imp 5575 5631
imp 5632 5
imp 5633 5
imp 28 5634
imp 5635 5
imp 5636 5
all 5637
imp 5638 5
imp 5639 5
all 5640
imp 5641 5
imp 950 5609
imp 5643 5
imp 5644 5
all 5645
imp 5646 5
imp 5647 5
all 5648
imp 5649 5
imp 5650 329
imp 5651 5
imp 5652 5
imp 72 5653
imp 5654 5
imp 5655 5
all 5656
imp 5657 5
imp 5658 5
all 5659
imp 5660 5
imp 5302 5661
all 5662
imp 5663 5
imp 492 5664
imp 5665 5
imp 5666 5
imp 28 5667
imp 5668 5
imp 5669 5
all 5670
imp 5671 5
imp 5672 5
all 5673
imp 5674 5
= 31 479
imp 5676 5
all 5677
imp 5678 5
+ 484 29
= 19 5680
imp 5681 5
all 5682
imp 5683 5
imp 5684 5
imp 5679 5685
imp 5686 5
imp 5375 829
imp 5688 5
imp 5689 5
all 5690
imp 5691 5
imp 5692 5
all 5693
imp 5694 5
imp 5695 329
imp 5696 5
imp 5697 5
imp 72 5698
imp 5699 5
imp 5700 5
all 5701
imp 5702 5
imp 5703 5
all 5704
imp 5705 5
imp 5302 5706
all 5707
imp 5708 5
imp 5687 5709
imp 5710 5
imp 5711 5
imp 28 5712
imp 5713 5
imp 5714 5
all 5715
imp 5716 5
imp 5717 5
all 5718
imp 5719 5
= 237 479
imp 5721 5
all 5722
imp 5723 5
+ 484 0
= 19 5725
imp 5726 5
all 5727
imp 5728 5
imp 5729 5
imp 5724 5730
imp 5731 5
imp 5440 829
imp 5733 5
imp 5734 5
all 5735
imp 5736 5
imp 5737 5
all 5738
imp 5739 5
imp 5740 329
imp 5741 5
imp 5742 5
imp 72 5743
imp 5744 5
imp 5745 5
all 5746
imp 5747 5
imp 5748 5
all 5749
imp 5750 5
imp 5302 5751
all 5752
imp 5753 5
imp 5732 5754
imp 5755 5
imp 5756 5
imp 28 5757
imp 5758 5
imp 5759 5
all 5760
imp 5761 5
imp 5762 5
all 5763
imp 5764 5
+ 0 373
+ 12 80
* 476 3
+ 5767 5768
= 5766 5769
+ 1 73
* 476 29
+ 5771 5772
= 1618 5773
imp 5774 1630
imp 5775 5
imp 5776 5
imp 5770 5777
imp 5778 5
imp 5779 5
all 5780
imp 5781 5
imp 5782 5
all 5783
imp 5784 5
imp 5785 5
all 5786
imp 5787 5
imp 5788 5
all 5789
imp 5790 5
imp 5765 5791
imp 5720 5792
imp 5675 5793
imp 5642 5794
imp 5563 5795
imp 5518 5796
imp 5473 5797
imp 5423 5798
imp 5286 5799
imp 5214 5800
all 5801
all 5802
all 5803
all 5804
= 80 638
imp 5806 5
all 5807
imp 5808 5
imp 5809 5
= 2 468
imp 5811 5
all 5812
imp 5813 5
* 32 4106
s 5815
= 56 5816
imp 5817 5
all 5818
imp 5819 5
* 1 5816
+ 5821 19
= 4718 5822
imp 5823 5
all 5824
imp 5825 5
imp 5826 5
imp 5820 5827
imp 5828 5
imp 5829 301
imp 5830 5
imp 5831 5
all 5832
imp 5833 5
imp 5834 5
all 5835
imp 5836 5
imp 5837 329
imp 5838 5
imp 5839 5
imp 72 5840
imp 5841 5
imp 5842 5
all 5843
imp 5844 5
imp 5845 5
all 5846
imp 5847 5
imp 54 5848
all 5849
imp 5850 5
imp 47 5851
imp 5852 5
imp 5853 5
imp 28 5854
imp 5855 5
imp 5856 5
all 5857
imp 5858 5
imp 5859 5
all 5860
imp 5861 5
imp 366 4658
imp 5863 5
imp 5864 5
imp 28 5865
imp 5866 5
imp 5867 5
all 5868
imp 5869 5
imp 5870 5
all 5871
imp 5872 5
* 19 476
+ 1 5874
= 12 5875
imp 5873 5876
imp 5862 5877
imp 5814 5878
all 5879
all 5880
all 5881
* 1059 12
s 5883
= 2100 5884
imp 5885 5
all 5886
imp 5887 5
* 1 5884
+ 5889 80
= 19 5890
imp 5891 5
all 5892
imp 5893 5
imp 5894 5
imp 5888 5895
imp 5896 5
= 49 468
imp 5898 5
all 5899
imp 5900 5
+ 1079 1
= 5902 50
imp 5903 5
all 5904
imp 5905 5
imp 5906 97
= 649 941
imp 5908 5
all 5909
imp 5910 5
= 655 2856
v n32
= 56 5913
imp 5914 5
all 5915
imp 5916 5
imp 5917 161
all 5918
all 5919
s 4718
* 5921 12
s 5922
= 165 5923
imp 5924 5
all 5925
imp 5926 5
* 1 5923
+ 5928 3
= 19 5929
imp 5930 5
all 5931
imp 5932 5
imp 5933 5
imp 5927 5934
imp 5935 5
imp 5936 5
imp 5920 5937
imp 5938 5
imp 5939 5
imp 121 5940
imp 5941 5
imp 5942 5
all 5943
imp 5944 5
imp 5945 5
all 5946
imp 5947 5
imp 5948 694
imp 5949 5
imp 5950 5
imp 5912 5951
imp 5952 5
imp 5953 5
all 5954
imp 5955 5
imp 5956 5
all 5957
imp 5958 5
imp 5959 5
all 5960
imp 5961 5
imp 5962 5
all 5963
imp 5964 5
imp 5911 5965
imp 5966 5
imp 5907 5967
imp 5968 5
imp 5969 728
imp 5970 5
imp 5971 5
all 5972
imp 5973 5
= 49 4008
imp 5975 5
all 5976
imp 5977 5
+ 4013 12
= 2856 5979
imp 5980 5
all 5981
imp 5982 5
imp 5983 5
imp 5978 5984
imp 5985 5
imp 5986 298
imp 5987 5
imp 5988 5
imp 5974 5989
imp 5990 5
imp 5991 5
all 5992
imp 5993 5
imp 5994 5
all 5995
imp 5996 5
imp 5997 329
imp 5998 5
imp 5999 5
imp 72 6000
imp 6001 5
imp 6002 5
all 6003
imp 6004 5
imp 6005 5
all 6006
imp 6007 5
imp 5901 6008
all 6009
imp 6010 5
imp 5897 6011
imp 6012 5
imp 6013 5
imp 28 6014
imp 6015 5
imp 6016 5
all 6017
imp 6018 5
imp 6019 5
all 6020
imp 6021 5
= 1734 5884
imp 6023 5
all 6024
imp 6025 5
+ 5889 73
= 19 6027
imp 6028 5
all 6029
imp 6030 5
imp 6031 5
imp 6026 6032
imp 6033 5
imp 5969 868
imp 6035 5
imp 6036 5
all 6037
imp 6038 5
imp 6039 5989
imp 6040 5
imp 6041 5
all 6042
imp 6043 5
imp 6044 5
all 6045
imp 6046 5
imp 6047 329
imp 6048 5
imp 6049 5
imp 72 6050
imp 6051 5
imp 6052 5
all 6053
imp 6054 5
imp 6055 5
all 6056
imp 6057 5
imp 5901 6058
all 6059
imp 6060 5
imp 6034 6061
imp 6062 5
imp 6063 5
imp 28 6064
imp 6065 5
imp 6066 5
all 6067
imp 6068 5
imp 6069 5
all 6070
imp 6071 5
= 1238 5884
imp 6073 5
all 6074
imp 6075 5
+ 5889 104
= 19 6077
imp 6078 5
all 6079
imp 6080 5
imp 6081 5
imp 6076 6082
imp 6083 5
imp 5974 4794
imp 6085 5
imp 6086 5
all 6087
imp 6088 5
imp 6089 5
all 6090
imp 6091 5
imp 6092 329
imp 6093 5
imp 6094 5
imp 72 6095
imp 6096 5
imp 6097 5
all 6098
imp 6099 5
imp 6100 5
all 6101
imp 6102 5
imp 5901 6103
all 6104
imp 6105 5
imp 6084 6106
imp 6107 5
imp 6108 5
imp 28 6109
imp 6110 5
imp 6111 5
all 6112
imp 6113 5
imp 6114 5
all 6115
imp 6116 5
= 1303 5884
imp 6118 5
all 6119
imp 6120 5
+ 5889 437
= 19 6122
imp 6123 5
all 6124
imp 6125 5
imp 6126 5
imp 6121 6127
imp 6128 5
imp 6039 4794
imp 6130 5
imp 6131 5
all 6132
imp 6133 5
imp 6134 5
all 6135
imp 6136 5
imp 6137 329
imp 6138 5
imp 6139 5
imp 72 6140
imp 6141 5
imp 6142 5
all 6143
imp 6144 5
imp 6145 5
all 6146
imp 6147 5
imp 5901 6148
all 6149
imp 6150 5
imp 6129 6151
imp 6152 5
imp 6153 5
imp 28 6154
imp 6155 5
imp 6156 5
all 6157
imp 6158 5
imp 6159 5
all 6160
imp 6161 5
= 1349 5884
imp 6163 5
all 6164
imp 6165 5
+ 5889 50
= 19 6167
imp 6168 5
all 6169
imp 6170 5
imp 6171 5
imp 6166 6172
imp 6173 5
= 5303 3
imp 6175 5
all 6176
imp 6177 5
imp 6178 97
= 99 934
imp 6180 5
all 6181
imp 6182 5
= 105 1071
imp 5349 275
imp 6185 5
imp 6186 5
imp 6184 6187
imp 6188 5
imp 6189 5
all 6190
imp 6191 5
imp 6192 5
all 6193
imp 6194 5
imp 6195 5
all 6196
imp 6197 5
imp 6198 5
all 6199
imp 6200 5
imp 6183 6201
imp 6202 5
imp 6179 6203
imp 6204 5
imp 6205 298
imp 6206 5
imp 6207 5
imp 4021 6208
imp 6209 5
imp 6210 5
all 6211
imp 6212 5
imp 6213 5
all 6214
imp 6215 5
imp 6216 329
imp 6217 5
imp 6218 5
imp 72 6219
imp 6220 5
imp 6221 5
all 6222
imp 6223 5
imp 6224 5
all 6225
imp 6226 5
imp 5901 6227
all 6228
imp 6229 5
imp 6174 6230
imp 6231 5
imp 6232 5
imp 28 6233
imp 6234 5
imp 6235 5
all 6236
imp 6237 5
imp 6238 5
all 6239
imp 6240 5
= 165 5884
imp 6242 5
all 6243
imp 6244 5
+ 5889 3
= 19 6246
imp 6247 5
all 6248
imp 6249 5
imp 6250 5
imp 6245 6251
imp 6252 5
imp 2770 6208
imp 6254 5
imp 6255 5
all 6256
imp 6257 5
imp 6258 5
all 6259
imp 6260 5
imp 6261 329
imp 6262 5
imp 6263 5
imp 72 6264
imp 6265 5
imp 6266 5
all 6267
imp 6268 5
imp 6269 5
all 6270
imp 6271 5
imp 5901 6272
all 6273
imp 6274 5
imp 6253 6275
imp 6276 5
imp 6277 5
imp 28 6278
imp 6279 5
imp 6280 5
all 6281
imp 6282 5
imp 6283 5
all 6284
imp 6285 5
= 31 5884
imp 6287 5
all 6288
imp 6289 5
+ 5889 29
= 19 6291
imp 6292 5
all 6293
imp 6294 5
imp 6295 5
imp 6290 6296
imp 6297 5
imp 5974 829
imp 6299 5
imp 6300 5
all 6301
imp 6302 5
imp 6303 5
all 6304
imp 6305 5
imp 6306 329
imp 6307 5
imp 6308 5
imp 72 6309
imp 6310 5
imp 6311 5
all 6312
imp 6313 5
imp 6314 5
all 6315
imp 6316 5
imp 5901 6317
all 6318
imp 6319 5
imp 6298 6320
imp 6321 5
imp 6322 5
imp 28 6323
imp 6324 5
imp 6325 5
all 6326
imp 6327 5
imp 6328 5
all 6329
imp 6330 5
= 237 5884
imp 6332 5
all 6333
imp 6334 5
+ 5889 0
= 19 6336
imp 6337 5
all 6338
imp 6339 5
imp 6340 5
imp 6335 6341
imp 6342 5
imp 6039 829
imp 6344 5
imp 6345 5
all 6346
imp 6347 5
imp 6348 5
all 6349
imp 6350 5
imp 6351 329
imp 6352 5
imp 6353 5
imp 72 6354
imp 6355 5
imp 6356 5
all 6357
imp 6358 5
imp 6359 5
all 6360
imp 6361 5
imp 5901 6362
all 6363
imp 6364 5
imp 6343 6365
imp 6366 5
imp 6367 5
imp 28 6368
imp 6369 5
imp 6370 5
all 6371
imp 6372 5
imp 6373 5
all 6374
imp 6375 5
+ 12 476
* 122 3
+ 6377 6378
= 1613 6379
+ 1 80
* 122 29
+ 6381 6382
= 1618 6383
imp 6384 1630
imp 6385 5
imp 6386 5
imp 6380 6387
imp 6388 5
imp 6389 5
all 6390
imp 6391 5
imp 6392 5
all 6393
imp 6394 5
imp 6395 5
all 6396
imp 6397 5
imp 6398 5
all 6399
imp 6400 5
imp 6376 6401
imp 6331 6402
imp 6286 6403
imp 6241 6404
imp 6162 6405
imp 6117 6406
imp 6072 6407
imp 6022 6408
imp 5882 6409
imp 5810 6410
all 6411
all 6412
all 6413
all 6414
all 6415
= 476 638
imp 6417 5
all 6418
imp 6419 5
imp 6420 5
= 2 1133
imp 6422 5
all 6423
imp 6424 5
* 32 4718
s 6426
= 56 6427
imp 6428 5
all 6429
imp 6430 5
* 1 6427
+ 6432 19
= 5314 6433
imp 6434 5
all 6435
imp 6436 5
imp 6437 5
imp 6431 6438
imp 6439 5
imp 6440 301
imp 6441 5
imp 6442 5
all 6443
imp 6444 5
imp 6445 5
all 6446
imp 6447 5
imp 6448 329
imp 6449 5
imp 6450 5
imp 72 6451
imp 6452 5
imp 6453 5
all 6454
imp 6455 5
imp 6456 5
all 6457
imp 6458 5
imp 54 6459
all 6460
imp 6461 5
imp 47 6462
imp 6463 5
imp 6464 5
imp 28 6465
imp 6466 5
imp 6467 5
all 6468
imp 6469 5
imp 6470 5
all 6471
imp 6472 5
imp 366 5255
imp 6474 5
imp 6475 5
imp 28 6476
imp 6477 5
imp 6478 5
all 6479
imp 6480 5
imp 6481 5
all 6482
imp 6483 5
* 19 122
+ 1 6485
= 12 6486
imp 6484 6487
imp 6473 6488
imp 6425 6489
all 6490
all 6491
all 6492
* 2844 12
s 6494
= 1374 6495
imp 6496 5
all 6497
imp 6498 5
* 1 6495
+ 6500 476
= 19 6501
imp 6502 5
all 6503
imp 6504 5
imp 6505 5
imp 6499 6506
imp 6507 5
= 49 1133
imp 6509 5
all 6510
imp 6511 5
+ 2864 1
= 6513 50
imp 6514 5
all 6515
imp 6516 5
imp 6517 97
= 649 1385
imp 6519 5
all 6520
imp 6521 5
= 655 3489
v n33
= 56 6524
imp 6525 5
all 6526
imp 6527 5
imp 6528 161
all 6529
all 6530
s 5314
* 6532 12
s 6533
= 165 6534
imp 6535 5
all 6536
imp 6537 5
* 1 6534
+ 6539 3
= 19 6540
imp 6541 5
all 6542
imp 6543 5
imp 6544 5
imp 6538 6545
imp 6546 5
imp 6547 5
imp 6531 6548
imp 6549 5
imp 6550 5
imp 121 6551
imp 6552 5
imp 6553 5
all 6554
imp 6555 5
imp 6556 5
all 6557
imp 6558 5
imp 6559 694
imp 6560 5
imp 6561 5
imp 6523 6562
imp 6563 5
imp 6564 5
all 6565
imp 6566 5
imp 6567 5
all 6568
imp 6569 5
imp 6570 5
all 6571
imp 6572 5
imp 6573 5
all 6574
imp 6575 5
imp 6522 6576
imp 6577 5
imp 6518 6578
imp 6579 5
imp 6580 728
imp 6581 5
imp 6582 5
all 6583
imp 6584 5
= 49 4623
imp 6586 5
all 6587
imp 6588 5
+ 4628 12
= 3489 6590
imp 6591 5
all 6592
imp 6593 5
imp 6594 5
imp 6589 6595
imp 6596 5
imp 6597 298
imp 6598 5
imp 6599 5
imp 6585 6600
imp 6601 5
imp 6602 5
all 6603
imp 6604 5
imp 6605 5
all 6606
imp 6607 5
imp 6608 329
imp 6609 5
imp 6610 5
imp 72 6611
imp 6612 5
imp 6613 5
all 6614
imp 6615 5
imp 6616 5
all 6617
imp 6618 5
imp 6512 6619
all 6620
imp 6621 5
imp 6508 6622
imp 6623 5
imp 6624 5
imp 28 6625
imp 6626 5
imp 6627 5
all 6628
imp 6629 5
imp 6630 5
all 6631
imp 6632 5
= 1186 6495
imp 6634 5
all 6635
imp 6636 5
+ 6500 654
= 19 6638
imp 6639 5
all 6640
imp 6641 5
imp 6642 5
imp 6637 6643
imp 6644 5
imp 6580 868
imp 6646 5
imp 6647 5
all 6648
imp 6649 5
imp 6650 6600
imp 6651 5
imp 6652 5
all 6653
imp 6654 5
imp 6655 5
all 6656
imp 6657 5
imp 6658 329
imp 6659 5
imp 6660 5
imp 72 6661
imp 6662 5
imp 6663 5
all 6664
imp 6665 5
imp 6666 5
all 6667
imp 6668 5
imp 6512 6669
all 6670
imp 6671 5
imp 6645 6672
imp 6673 5
imp 6674 5
imp 28 6675
imp 6676 5
imp 6677 5
all 6678
imp 6679 5
imp 6680 5
all 6681
imp 6682 5
= 1238 6495
imp 6684 5
all 6685
imp 6686 5
+ 6500 104
= 19 6688
imp 6689 5
all 6690
imp 6691 5
imp 6692 5
imp 6687 6693
imp 6694 5
imp 6585 5390
imp 6696 5
imp 6697 5
all 6698
imp 6699 5
imp 6700 5
all 6701
imp 6702 5
imp 6703 329
imp 6704 5
imp 6705 5
imp 72 6706
imp 6707 5
imp 6708 5
all 6709
imp 6710 5
imp 6711 5
all 6712
imp 6713 5
imp 6512 6714
all 6715
imp 6716 5
imp 6695 6717
imp 6718 5
imp 6719 5
imp 28 6720
imp 6721 5
imp 6722 5
all 6723
imp 6724 5
imp 6725 5
all 6726
imp 6727 5
= 1303 6495
imp 6729 5
all 6730
imp 6731 5
+ 6500 437
= 19 6733
imp 6734 5
all 6735
imp 6736 5
imp 6737 5
imp 6732 6738
imp 6739 5
imp 6650 5390
imp 6741 5
imp 6742 5
all 6743
imp 6744 5
imp 6745 5
all 6746
imp 6747 5
imp 6748 329
imp 6749 5
imp 6750 5
imp 72 6751
imp 6752 5
imp 6753 5
all 6754
imp 6755 5
imp 6756 5
all 6757
imp 6758 5
imp 6512 6759
all 6760
imp 6761 5
imp 6740 6762
imp 6763 5
imp 6764 5
imp 28 6765
imp 6766 5
imp 6767 5
all 6768
imp 6769 5
imp 6770 5
all 6771
imp 6772 5
= 1349 6495
imp 6774 5
all 6775
imp 6776 5
+ 6500 50
= 19 6778
imp 6779 5
all 6780
imp 6781 5
imp 6782 5
imp 6777 6783
imp 6784 5
= 5902 3
imp 6786 5
all 6787
imp 6788 5
imp 6789 97
= 99 941
imp 6791 5
all 6792
imp 6793 5
= 105 2856
imp 5948 275
imp 6796 5
imp 6797 5
imp 6795 6798
imp 6799 5
imp 6800 5
all 6801
imp 6802 5
imp 6803 5
all 6804
imp 6805 5
imp 6806 5
all 6807
imp 6808 5
imp 6809 5
all 6810
imp 6811 5
imp 6794 6812
imp 6813 5
imp 6790 6814
imp 6815 5
imp 6816 298
imp 6817 5
imp 6818 5
imp 4636 6819
imp 6820 5
imp 6821 5
all 6822
imp 6823 5
imp 6824 5
all 6825
imp 6826 5
imp 6827 329
imp 6828 5
imp 6829 5
imp 72 6830
imp 6831 5
imp 6832 5
all 6833
imp 6834 5
imp 6835 5
all 6836
imp 6837 5
imp 6512 6838
all 6839
imp 6840 5
imp 6785 6841
imp 6842 5
imp 6843 5
imp 28 6844
imp 6845 5
imp 6846 5
all 6847
imp 6848 5
imp 6849 5
all 6850
imp 6851 5
= 165 6495
imp 6853 5
all 6854
imp 6855 5
+ 6500 3
= 19 6857
imp 6858 5
all 6859
imp 6860 5
imp 6861 5
imp 6856 6862
imp 6863 5
imp 3402 6819
imp 6865 5
imp 6866 5
all 6867
imp 6868 5
imp 6869 5
all 6870
imp 6871 5
imp 6872 329
imp 6873 5
imp 6874 5
imp 72 6875
imp 6876 5
imp 6877 5
all 6878
imp 6879 5
imp 6880 5
all 6881
imp 6882 5
imp 6512 6883
all 6884
imp 6885 5
imp 6864 6886
imp 6887 5
imp 6888 5
imp 28 6889
imp 6890 5
imp 6891 5
all 6892
imp 6893 5
imp 6894 5
all 6895
imp 6896 5
= 31 6495
imp 6898 5
all 6899
imp 6900 5
+ 6500 29
= 19 6902
imp 6903 5
all 6904
imp 6905 5
imp 6906 5
imp 6901 6907
imp 6908 5
imp 6585 829
imp 6910 5
imp 6911 5
all 6912
imp 6913 5
imp 6914 5
all 6915
imp 6916 5
imp 6917 329
imp 6918 5
imp 6919 5
imp 72 6920
imp 6921 5
imp 6922 5
all 6923
imp 6924 5
imp 6925 5
all 6926
imp 6927 5
imp 6512 6928
all 6929
imp 6930 5
imp 6909 6931
imp 6932 5
imp 6933 5
imp 28 6934
imp 6935 5
imp 6936 5
all 6937
imp 6938 5
imp 6939 5
all 6940
imp 6941 5
= 237 6495
imp 6943 5
all 6944
imp 6945 5
+ 6500 0
= 19 6947
imp 6948 5
all 6949
imp 6950 5
imp 6951 5
imp 6946 6952
imp 6953 5
imp 6650 829
imp 6955 5
imp 6956 5
all 6957
imp 6958 5
imp 6959 5
all 6960
imp 6961 5
imp 6962 329
imp 6963 5
imp 6964 5
imp 72 6965
imp 6966 5
imp 6967 5
all 6968
imp 6969 5
imp 6970 5
all 6971
imp 6972 5
imp 6512 6973
all 6974
imp 6975 5
imp 6954 6976
imp 6977 5
imp 6978 5
imp 28 6979
imp 6980 5
imp 6981 5
all 6982
imp 6983 5
imp 6984 5
all 6985
imp 6986 5
+ 12 122
* 468 3
+ 6988 6989
= 1613 6990
* 468 29
+ 1619 6992
= 1618 6993
imp 6994 1630
imp 6995 5
imp 6996 5
imp 6991 6997
imp 6998 5
imp 6999 5
all 7000
imp 7001 5
imp 7002 5
all 7003
imp 7004 5
imp 7005 5
all 7006
imp 7007 5
imp 7008 5
all 7009
imp 7010 5
imp 6987 7011
imp 6942 7012
imp 6897 7013
imp 6852 7014
imp 6773 7015
imp 6728 7016
imp 6683 7017
imp 6633 7018
imp 6493 7019
imp 6421 7020
all 7021
all 7022
all 7023
all 7024
all 7025
all 7026
= 122 638
imp 7028 5
all 7029
imp 7030 5
imp 7031 5
= 2 984
imp 7033 5
all 7034
imp 7035 5
* 32 5314
s 7037
= 56 7038
imp 7039 5
all 7040
imp 7041 5
* 1 7038
+ 7043 19
= 5913 7044
imp 7045 5
all 7046
imp 7047 5
imp 7048 5
imp 7042 7049
imp 7050 5
imp 7051 301
imp 7052 5
imp 7053 5
all 7054
imp 7055 5
imp 7056 5
all 7057
imp 7058 5
imp 7059 329
imp 7060 5
imp 7061 5
imp 72 7062
imp 7063 5
imp 7064 5
all 7065
imp 7066 5
imp 7067 5
all 7068
imp 7069 5
imp 54 7070
all 7071
imp 7072 5
imp 47 7073
imp 7074 5
imp 7075 5
imp 28 7076
imp 7077 5
imp 7078 5
all 7079
imp 7080 5
imp 7081 5
all 7082
imp 7083 5
imp 366 5851
imp 7085 5
imp 7086 5
imp 28 7087
imp 7088 5
imp 7089 5
all 7090
imp 7091 5
imp 7092 5
all 7093
imp 7094 5
* 19 468
+ 1 7096
= 12 7097
imp 7095 7098
imp 7084 7099
imp 7036 7100
all 7101
all 7102
all 7103
* 3477 12
s 7105
= 92 7106
imp 7107 5
all 7108
imp 7109 5
* 1 7106
+ 7111 90
= 19 7112
imp 7113 5
all 7114
imp 7115 5
imp 7116 5
imp 7110 7117
imp 7118 5
= 49 984
imp 7120 5
all 7121
imp 7122 5
+ 3497 1
= 7124 50
imp 7125 5
all 7126
imp 7127 5
imp 7128 97
= 649 1071
imp 7130 5
all 7131
imp 7132 5
= 655 4106
v n34
= 56 7135
imp 7136 5
all 7137
imp 7138 5
imp 7139 161
all 7140
all 7141
s 5913
* 7143 12
s 7144
= 165 7145
imp 7146 5
all 7147
imp 7148 5
* 1 7145
+ 7150 3
= 19 7151
imp 7152 5
all 7153
imp 7154 5
imp 7155 5
imp 7149 7156
imp 7157 5
imp 7158 5
imp 7142 7159
imp 7160 5
imp 7161 5
imp 121 7162
imp 7163 5
imp 7164 5
all 7165
imp 7166 5
imp 7167 5
all 7168
imp 7169 5
imp 7170 694
imp 7171 5
imp 7172 5
imp 7134 7173
imp 7174 5
imp 7175 5
all 7176
imp 7177 5
imp 7178 5
all 7179
imp 7180 5
imp 7181 5
all 7182
imp 7183 5
imp 7184 5
all 7185
imp 7186 5
imp 7133 7187
imp 7188 5
imp 7129 7189
imp 7190 5
imp 7191 728
imp 7192 5
imp 7193 5
all 7194
imp 7195 5
= 49 5220
imp 7197 5
all 7198
imp 7199 5
+ 5225 12
= 4106 7201
imp 7202 5
all 7203
imp 7204 5
imp 7205 5
imp 7200 7206
imp 7207 5
imp 7208 298
imp 7209 5
imp 7210 5
imp 7196 7211
imp 7212 5
imp 7213 5
all 7214
imp 7215 5
imp 7216 5
all 7217
imp 7218 5
imp 7219 329
imp 7220 5
imp 7221 5
imp 72 7222
imp 7223 5
imp 7224 5
all 7225
imp 7226 5
imp 7227 5
all 7228
imp 7229 5
imp 7123 7230
all 7231
imp 7232 5
imp 7119 7233
imp 7234 5
imp 7235 5
imp 28 7236
imp 7237 5
imp 7238 5
all 7239
imp 7240 5
imp 7241 5
all 7242
imp 7243 5
= 1186 7106
imp 7245 5
all 7246
imp 7247 5
+ 7111 654
= 19 7249
imp 7250 5
all 7251
imp 7252 5
imp 7253 5
imp 7248 7254
imp 7255 5
imp 7191 868
imp 7257 5
imp 7258 5
all 7259
imp 7260 5
imp 7261 7211
imp 7262 5
imp 7263 5
all 7264
imp 7265 5
imp 7266 5
all 7267
imp 7268 5
imp 7269 329
imp 7270 5
imp 7271 5
imp 72 7272
imp 7273 5
imp 7274 5
all 7275
imp 7276 5
imp 7277 5
all 7278
imp 7279 5
imp 7123 7280
all 7281
imp 7282 5
imp 7256 7283
imp 7284 5
imp 7285 5
imp 28 7286
imp 7287 5
imp 7288 5
all 7289
imp 7290 5
imp 7291 5
all 7292
imp 7293 5
= 1238 7106
imp 7295 5
all 7296
imp 7297 5
+ 7111 104
= 19 7299
imp 7300 5
all 7301
imp 7302 5
imp 7303 5
imp 7298 7304
imp 7305 5
imp 7196 5989
imp 7307 5
imp 7308 5
all 7309
imp 7310 5
imp 7311 5
all 7312
imp 7313 5
imp 7314 329
imp 7315 5
imp 7316 5
imp 72 7317
imp 7318 5
imp 7319 5
all 7320
imp 7321 5
imp 7322 5
all 7323
imp 7324 5
imp 7123 7325
all 7326
imp 7327 5
imp 7306 7328
imp 7329 5
imp 7330 5
imp 28 7331
imp 7332 5
imp 7333 5
all 7334
imp 7335 5
imp 7336 5
all 7337
imp 7338 5
= 1303 7106
imp 7340 5
all 7341
imp 7342 5
+ 7111 437
= 19 7344
imp 7345 5
all 7346
imp 7347 5
imp 7348 5
imp 7343 7349
imp 7350 5
imp 7261 5989
imp 7352 5
imp 7353 5
all 7354
imp 7355 5
imp 7356 5
all 7357
imp 7358 5
imp 7359 329
imp 7360 5
imp 7361 5
imp 72 7362
imp 7363 5
imp 7364 5
all 7365
imp 7366 5
imp 7367 5
all 7368
imp 7369 5
imp 7123 7370
all 7371
imp 7372 5
imp 7351 7373
imp 7374 5
imp 7375 5
imp 28 7376
imp 7377 5
imp 7378 5
all 7379
imp 7380 5
imp 7381 5
all 7382
imp 7383 5
= 1349 7106
imp 7385 5
all 7386
imp 7387 5
+ 7111 50
= 19 7389
imp 7390 5
all 7391
imp 7392 5
imp 7393 5
imp 7388 7394
imp 7395 5
= 6513 3
imp 7397 5
all 7398
imp 7399 5
imp 7400 97
= 99 1385
imp 7402 5
all 7403
imp 7404 5
= 105 3489
imp 6559 275
imp 7407 5
imp 7408 5
imp 7406 7409
imp 7410 5
imp 7411 5
all 7412
imp 7413 5
imp 7414 5
all 7415
imp 7416 5
imp 7417 5
all 7418
imp 7419 5
imp 7420 5
all 7421
imp 7422 5
imp 7405 7423
imp 7424 5
imp 7401 7425
imp 7426 5
imp 7427 298
imp 7428 5
imp 7429 5
imp 5233 7430
imp 7431 5
imp 7432 5
all 7433
imp 7434 5
imp 7435 5
all 7436
imp 7437 5
imp 7438 329
imp 7439 5
imp 7440 5
imp 72 7441
imp 7442 5
imp 7443 5
all 7444
imp 7445 5
imp 7446 5
all 7447
imp 7448 5
imp 7123 7449
all 7450
imp 7451 5
imp 7396 7452
imp 7453 5
imp 7454 5
imp 28 7455
imp 7456 5
imp 7457 5
all 7458
imp 7459 5
imp 7460 5
all 7461
imp 7462 5
= 165 7106
imp 7464 5
all 7465
imp 7466 5
+ 7111 3
= 19 7468
imp 7469 5
all 7470
imp 7471 5
imp 7472 5
imp 7467 7473
imp 7474 5
imp 4021 7430
imp 7476 5
imp 7477 5
all 7478
imp 7479 5
imp 7480 5
all 7481
imp 7482 5
imp 7483 329
imp 7484 5
imp 7485 5
imp 72 7486
imp 7487 5
imp 7488 5
all 7489
imp 7490 5
imp 7491 5
all 7492
imp 7493 5
imp 7123 7494
all 7495
imp 7496 5
imp 7475 7497
imp 7498 5
imp 7499 5
imp 28 7500
imp 7501 5
imp 7502 5
all 7503
imp 7504 5
imp 7505 5
all 7506
imp 7507 5
= 31 7106
imp 7509 5
all 7510
imp 7511 5
+ 7111 29
= 19 7513
imp 7514 5
all 7515
imp 7516 5
imp 7517 5
imp 7512 7518
imp 7519 5
imp 7196 829
imp 7521 5
imp 7522 5
all 7523
imp 7524 5
imp 7525 5
all 7526
imp 7527 5
imp 7528 329
imp 7529 5
imp 7530 5
imp 72 7531
imp 7532 5
imp 7533 5
all 7534
imp 7535 5
imp 7536 5
all 7537
imp 7538 5
imp 7123 7539
all 7540
imp 7541 5
imp 7520 7542
imp 7543 5
imp 7544 5
imp 28 7545
imp 7546 5
imp 7547 5
all 7548
imp 7549 5
imp 7550 5
all 7551
imp 7552 5
= 237 7106
imp 7554 5
all 7555
imp 7556 5
+ 7111 0
= 19 7558
imp 7559 5
all 7560
imp 7561 5
imp 7562 5
imp 7557 7563
imp 7564 5
imp 7261 829
imp 7566 5
imp 7567 5
all 7568
imp 7569 5
imp 7570 5
all 7571
imp 7572 5
imp 7573 329
imp 7574 5
imp 7575 5
imp 72 7576
imp 7577 5
imp 7578 5
all 7579
imp 7580 5
imp 7581 5
all 7582
imp 7583 5
imp 7123 7584
all 7585
imp 7586 5
imp 7565 7587
imp 7588 5
imp 7589 5
imp 28 7590
imp 7591 5
imp 7592 5
all 7593
imp 7594 5
imp 7595 5
all 7596
imp 7597 5
* 1133 3
+ 1614 7599
= 1613 7600
* 1133 29
+ 1619 7602
= 1618 7603
imp 7604 1630
imp 7605 5
imp 7606 5
imp 7601 7607
imp 7608 5
imp 7609 5
all 7610
imp 7611 5
imp 7612 5
all 7613
imp 7614 5
imp 7615 5
all 7616
imp 7617 5
imp 7618 5
all 7619
imp 7620 5
imp 7598 7621
imp 7553 7622
imp 7508 7623
imp 7463 7624
imp 7384 7625
imp 7339 7626
imp 7294 7627
imp 7244 7628
imp 7104 7629
imp 7032 7630
all 7631
all 7632
all 7633
all 7634
all 7635
all 7636
all 7637
= 468 638
imp 7639 5
all 7640
imp 7641 5
imp 7642 5
= 2 991
imp 7644 5
all 7645
imp 7646 5
* 32 5913
s 7648
= 56 7649
imp 7650 5
all 7651
imp 7652 5
* 1 7649
+ 7654 19
= 6524 7655
imp 7656 5
all 7657
imp 7658 5
imp 7659 5
imp 7653 7660
imp 7661 5
imp 7662 301
imp 7663 5
imp 7664 5
all 7665
imp 7666 5
imp 7667 5
all 7668
imp 7669 5
imp 7670 329
imp 7671 5
imp 7672 5
imp 72 7673
imp 7674 5
imp 7675 5
all 7676
imp 7677 5
imp 7678 5
all 7679
imp 7680 5
imp 54 7681
all 7682
imp 7683 5
imp 47 7684
imp 7685 5
imp 7686 5
imp 28 7687
imp 7688 5
imp 7689 5
all 7690
imp 7691 5
imp 7692 5
all 7693
imp 7694 5
imp 366 6462
imp 7696 5
imp 7697 5
imp 28 7698
imp 7699 5
imp 7700 5
all 7701
imp 7702 5
imp 7703 5
all 7704
imp 7705 5
imp 7706 1036
imp 7695 7707
imp 7647 7708
all 7709
all 7710
all 7711
= 92 1754
imp 7713 5
all 7714
imp 7715 5
+ 1759 90
= 19 7717
imp 7718 5
all 7719
imp 7720 5
imp 7721 5
imp 7716 7722
imp 7723 5
= 49 991
imp 7725 5
all 7726
imp 7727 5
+ 4114 1
= 7729 50
imp 7730 5
all 7731
imp 7732 5
imp 7733 97
= 649 2856
imp 7735 5
all 7736
imp 7737 5
= 655 4718
v n35
= 56 7740
imp 7741 5
all 7742
imp 7743 5
imp 7744 161
all 7745
all 7746
s 6524
* 7748 12
s 7749
= 165 7750
imp 7751 5
all 7752
imp 7753 5
* 1 7750
+ 7755 3
= 19 7756
imp 7757 5
all 7758
imp 7759 5
imp 7760 5
imp 7754 7761
imp 7762 5
imp 7763 5
imp 7747 7764
imp 7765 5
imp 7766 5
imp 121 7767
imp 7768 5
imp 7769 5
all 7770
imp 7771 5
imp 7772 5
all 7773
imp 7774 5
imp 7775 694
imp 7776 5
imp 7777 5
imp 7739 7778
imp 7779 5
imp 7780 5
all 7781
imp 7782 5
imp 7783 5
all 7784
imp 7785 5
imp 7786 5
all 7787
imp 7788 5
imp 7789 5
all 7790
imp 7791 5
imp 7738 7792
imp 7793 5
imp 7734 7794
imp 7795 5
imp 7796 728
imp 7797 5
imp 7798 5
all 7799
imp 7800 5
= 49 5816
imp 7802 5
all 7803
imp 7804 5
+ 5821 12
= 4718 7806
imp 7807 5
all 7808
imp 7809 5
imp 7810 5
imp 7805 7811
imp 7812 5
imp 7813 298
imp 7814 5
imp 7815 5
imp 7801 7816
imp 7817 5
imp 7818 5
all 7819
imp 7820 5
imp 7821 5
all 7822
imp 7823 5
imp 7824 329
imp 7825 5
imp 7826 5
imp 72 7827
imp 7828 5
imp 7829 5
all 7830
imp 7831 5
imp 7832 5
all 7833
imp 7834 5
imp 7728 7835
all 7836
imp 7837 5
imp 7724 7838
imp 7839 5
imp 7840 5
imp 28 7841
imp 7842 5
imp 7843 5
all 7844
imp 7845 5
imp 7846 5
all 7847
imp 7848 5
= 1186 1754
imp 7850 5
all 7851
imp 7852 5
+ 1759 654
= 19 7854
imp 7855 5
all 7856
imp 7857 5
imp 7858 5
imp 7853 7859
imp 7860 5
imp 7796 868
imp 7862 5
imp 7863 5
all 7864
imp 7865 5
imp 7866 7816
imp 7867 5
imp 7868 5
all 7869
imp 7870 5
imp 7871 5
all 7872
imp 7873 5
imp 7874 329
imp 7875 5
imp 7876 5
imp 72 7877
imp 7878 5
imp 7879 5
all 7880
imp 7881 5
imp 7882 5
all 7883
imp 7884 5
imp 7728 7885
all 7886
imp 7887 5
imp 7861 7888
imp 7889 5
imp 7890 5
imp 28 7891
imp 7892 5
imp 7893 5
all 7894
imp 7895 5
imp 7896 5
all 7897
imp 7898 5
= 1238 1754
imp 7900 5
all 7901
imp 7902 5
+ 1759 104
= 19 7904
imp 7905 5
all 7906
imp 7907 5
imp 7908 5
imp 7903 7909
imp 7910 5
imp 7801 6600
imp 7912 5
imp 7913 5
all 7914
imp 7915 5
imp 7916 5
all 7917
imp 7918 5
imp 7919 329
imp 7920 5
imp 7921 5
imp 72 7922
imp 7923 5
imp 7924 5
all 7925
imp 7926 5
imp 7927 5
all 7928
imp 7929 5
imp 7728 7930
all 7931
imp 7932 5
imp 7911 7933
imp 7934 5
imp 7935 5
imp 28 7936
imp 7937 5
imp 7938 5
all 7939
imp 7940 5
imp 7941 5
all 7942
imp 7943 5
= 1303 1754
imp 7945 5
all 7946
imp 7947 5
+ 1759 437
= 19 7949
imp 7950 5
all 7951
imp 7952 5
imp 7953 5
imp 7948 7954
imp 7955 5
imp 7866 6600
imp 7957 5
imp 7958 5
all 7959
imp 7960 5
imp 7961 5
all 7962
imp 7963 5
imp 7964 329
imp 7965 5
imp 7966 5
imp 72 7967
imp 7968 5
imp 7969 5
all 7970
imp 7971 5
imp 7972 5
all 7973
imp 7974 5
imp 7728 7975
all 7976
imp 7977 5
imp 7956 7978
imp 7979 5
imp 7980 5
imp 28 7981
imp 7982 5
imp 7983 5
all 7984
imp 7985 5
imp 7986 5
all 7987
imp 7988 5
= 1349 1754
imp 7990 5
all 7991
imp 7992 5
+ 1759 50
= 19 7994
imp 7995 5
all 7996
imp 7997 5
imp 7998 5
imp 7993 7999
imp 8000 5
= 7124 3
imp 8002 5
all 8003
imp 8004 5
imp 8005 97
= 99 1071
imp 8007 5
all 8008
imp 8009 5
= 105 4106
imp 7170 275
imp 8012 5
imp 8013 5
imp 8011 8014
imp 8015 5
imp 8016 5
all 8017
imp 8018 5
imp 8019 5
all 8020
imp 8021 5
imp 8022 5
all 8023
imp 8024 5
imp 8025 5
all 8026
imp 8027 5
imp 8010 8028
imp 8029 5
imp 8006 8030
imp 8031 5
imp 8032 298
imp 8033 5
imp 8034 5
imp 5829 8035
imp 8036 5
imp 8037 5
all 8038
imp 8039 5
imp 8040 5
all 8041
imp 8042 5
imp 8043 329
imp 8044 5
imp 8045 5
imp 72 8046
imp 8047 5
imp 8048 5
all 8049
imp 8050 5
imp 8051 5
all 8052
imp 8053 5
imp 7728 8054
all 8055
imp 8056 5
imp 8001 8057
imp 8058 5
imp 8059 5
imp 28 8060
imp 8061 5
imp 8062 5
all 8063
imp 8064 5
imp 8065 5
all 8066
imp 8067 5
imp 4636 8035
imp 8069 5
imp 8070 5
all 8071
imp 8072 5
imp 8073 5
all 8074
imp 8075 5
imp 8076 329
imp 8077 5
imp 8078 5
imp 72 8079
imp 8080 5
imp 8081 5
all 8082
imp 8083 5
imp 8084 5
all 8085
imp 8086 5
imp 7728 8087
all 8088
imp 8089 5
imp 1767 8090
imp 8091 5
imp 8092 5
imp 28 8093
imp 8094 5
imp 8095 5
all 8096
imp 8097 5
imp 8098 5
all 8099
imp 8100 5
= 31 1754
imp 8102 5
all 8103
imp 8104 5
+ 1759 29
= 19 8106
imp 8107 5
all 8108
imp 8109 5
imp 8110 5
imp 8105 8111
imp 8112 5
imp 7801 829
imp 8114 5
imp 8115 5
all 8116
imp 8117 5
imp 8118 5
all 8119
imp 8120 5
imp 8121 329
imp 8122 5
imp 8123 5
imp 72 8124
imp 8125 5
imp 8126 5
all 8127
imp 8128 5
imp 8129 5
all 8130
imp 8131 5
imp 7728 8132
all 8133
imp 8134 5
imp 8113 8135
imp 8136 5
imp 8137 5
imp 28 8138
imp 8139 5
imp 8140 5
all 8141
imp 8142 5
imp 8143 5
all 8144
imp 8145 5
= 237 1754
imp 8147 5
all 8148
imp 8149 5
+ 1759 0
= 19 8151
imp 8152 5
all 8153
imp 8154 5
imp 8155 5
imp 8150 8156
imp 8157 5
imp 7866 829
imp 8159 5
imp 8160 5
all 8161
imp 8162 5
imp 8163 5
all 8164
imp 8165 5
imp 8166 329
imp 8167 5
imp 8168 5
imp 72 8169
imp 8170 5
imp 8171 5
all 8172
imp 8173 5
imp 8174 5
all 8175
imp 8176 5
imp 7728 8177
all 8178
imp 8179 5
imp 8158 8180
imp 8181 5
imp 8182 5
imp 28 8183
imp 8184 5
imp 8185 5
all 8186
imp 8187 5
imp 8188 5
all 8189
imp 8190 5
imp 8191 1647
imp 8146 8192
imp 8101 8193
imp 8068 8194
imp 7989 8195
imp 7944 8196
imp 7899 8197
imp 7849 8198
imp 7712 8199
imp 7643 8200
all 8201
all 8202
all 8203
all 8204
all 8205
all 8206
all 8207
all 8208
* 32 6524
s 8210
= 56 8211
imp 8212 5
all 8213
imp 8214 5
* 1 8211
+ 8216 19
= 7135 8217
imp 8218 5
all 8219
imp 8220 5
imp 8221 5
imp 8215 8222
imp 8223 5
imp 8224 301
imp 8225 5
imp 8226 5
all 8227
imp 8228 5
imp 8229 5
all 8230
imp 8231 5
imp 8232 329
imp 8233 5
imp 8234 5
imp 72 8235
imp 8236 5
imp 8237 5
all 8238
imp 8239 5
imp 8240 5
all 8241
imp 8242 5
imp 54 8243
all 8244
imp 8245 5
imp 47 8246
imp 8247 5
imp 8248 5
imp 28 8249
imp 8250 5
imp 8251 5
all 8252
imp 8253 5
imp 8254 5
all 8255
imp 8256 5
imp 366 7073
imp 8258 5
imp 8259 5
imp 28 8260
imp 8261 5
imp 8262 5
all 8263
imp 8264 5
imp 8265 5
all 8266
imp 8267 5
imp 8268 1036
imp 8257 8269
imp 933 8270
all 8271
all 8272
all 8273
= 49 6427
imp 8275 5
all 8276
imp 8277 5
+ 6432 12
= 5314 8279
imp 8280 5
all 8281
imp 8282 5
imp 8283 5
imp 8278 8284
imp 8285 5
imp 8286 298
imp 8287 5
imp 8288 5
imp 1132 8289
imp 8290 5
imp 8291 5
all 8292
imp 8293 5
imp 8294 5
all 8295
imp 8296 5
imp 8297 329
imp 8298 5
imp 8299 5
imp 72 8300
imp 8301 5
imp 8302 5
all 8303
imp 8304 5
imp 8305 5
all 8306
imp 8307 5
imp 1058 8308
all 8309
imp 8310 5
imp 1054 8311
imp 8312 5
imp 8313 5
imp 28 8314
imp 8315 5
imp 8316 5
all 8317
imp 8318 5
imp 8319 5
all 8320
imp 8321 5
imp 1203 8289
imp 8323 5
imp 8324 5
all 8325
imp 8326 5
imp 8327 5
all 8328
imp 8329 5
imp 8330 329
imp 8331 5
imp 8332 5
imp 72 8333
imp 8334 5
imp 8335 5
all 8336
imp 8337 5
imp 8338 5
all 8339
imp 8340 5
imp 1058 8341
all 8342
imp 8343 5
imp 1198 8344
imp 8345 5
imp 8346 5
imp 28 8347
imp 8348 5
imp 8349 5
all 8350
imp 8351 5
imp 8352 5
all 8353
imp 8354 5
imp 1132 7211
imp 8356 5
imp 8357 5
all 8358
imp 8359 5
imp 8360 5
all 8361
imp 8362 5
imp 8363 329
imp 8364 5
imp 8365 5
imp 72 8366
imp 8367 5
imp 8368 5
all 8369
imp 8370 5
imp 8371 5
all 8372
imp 8373 5
imp 1058 8374
all 8375
imp 8376 5
imp 1250 8377
imp 8378 5
imp 8379 5
imp 28 8380
imp 8381 5
imp 8382 5
all 8383
imp 8384 5
imp 8385 5
all 8386
imp 8387 5
imp 1203 7211
imp 8389 5
imp 8390 5
all 8391
imp 8392 5
imp 8393 5
all 8394
imp 8395 5
imp 8396 329
imp 8397 5
imp 8398 5
imp 72 8399
imp 8400 5
imp 8401 5
all 8402
imp 8403 5
imp 8404 5
all 8405
imp 8406 5
imp 1058 8407
all 8408
imp 8409 5
imp 1315 8410
imp 8411 5
imp 8412 5
imp 28 8413
imp 8414 5
imp 8415 5
all 8416
imp 8417 5
imp 8418 5
all 8419
imp 8420 5
imp 6440 1444
imp 8422 5
imp 8423 5
all 8424
imp 8425 5
imp 8426 5
all 8427
imp 8428 5
imp 8429 329
imp 8430 5
imp 8431 5
imp 72 8432
imp 8433 5
imp 8434 5
all 8435
imp 8436 5
imp 8437 5
all 8438
imp 8439 5
imp 1058 8440
all 8441
imp 8442 5
imp 1361 8443
imp 8444 5
imp 8445 5
imp 28 8446
imp 8447 5
imp 8448 5
all 8449
imp 8450 5
imp 8451 5
all 8452
imp 8453 5
imp 5233 1444
imp 8455 5
imp 8456 5
all 8457
imp 8458 5
imp 8459 5
all 8460
imp 8461 5
imp 8462 329
imp 8463 5
imp 8464 5
imp 72 8465
imp 8466 5
imp 8467 5
all 8468
imp 8469 5
imp 8470 5
all 8471
imp 8472 5
imp 1058 8473
all 8474
imp 8475 5
imp 1489 8476
imp 8477 5
imp 8478 5
imp 28 8479
imp 8480 5
imp 8481 5
all 8482
imp 8483 5
imp 8484 5
all 8485
imp 8486 5
imp 8487 1649
imp 8454 8488
imp 8421 8489
imp 8388 8490
imp 8355 8491
imp 8322 8492
imp 8274 8493
imp 929 8494
all 8495
all 8496
all 8497
all 8498
all 8499
all 8500
all 8501
all 8502
all 8503
* 32 7135
s 8505
= 56 8506
imp 8507 5
all 8508
imp 8509 5
* 1 8506
+ 8511 19
= 7740 8512
imp 8513 5
all 8514
imp 8515 5
imp 8516 5
imp 8510 8517
imp 8518 5
imp 8519 301
imp 8520 5
imp 8521 5
all 8522
imp 8523 5
imp 8524 5
all 8525
imp 8526 5
imp 8527 329
imp 8528 5
imp 8529 5
imp 72 8530
imp 8531 5
imp 8532 5
all 8533
imp 8534 5
imp 8535 5
all 8536
imp 8537 5
imp 54 8538
all 8539
imp 8540 5
imp 47 8541
imp 8542 5
imp 8543 5
imp 28 8544
imp 8545 5
imp 8546 5
all 8547
imp 8548 5
imp 8549 5
all 8550
imp 8551 5
= 6524 993
imp 8553 5
all 8554
imp 8555 5
imp 8556 5
imp 990 8557
imp 8558 5
imp 8559 301
imp 8560 5
imp 8561 5
all 8562
imp 8563 5
imp 8564 5
all 8565
imp 8566 5
imp 8567 329
imp 8568 5
imp 8569 5
imp 72 8570
imp 8571 5
imp 8572 5
all 8573
imp 8574 5
imp 8575 5
all 8576
imp 8577 5
imp 54 8578
all 8579
imp 8580 5
imp 366 8581
imp 8582 5
imp 8583 5
imp 28 8584
imp 8585 5
imp 8586 5
all 8587
imp 8588 5
imp 8589 5
all 8590
imp 8591 5
imp 8592 1036
imp 8552 8593
imp 933 8594
all 8595
all 8596
all 8597
= 49 7038
imp 8599 5
all 8600
imp 8601 5
+ 7043 12
= 5913 8603
imp 8604 5
all 8605
imp 8606 5
imp 8607 5
imp 8602 8608
imp 8609 5
imp 8610 298
imp 8611 5
imp 8612 5
imp 1132 8613
imp 8614 5
imp 8615 5
all 8616
imp 8617 5
imp 8618 5
all 8619
imp 8620 5
imp 8621 329
imp 8622 5
imp 8623 5
imp 72 8624
imp 8625 5
imp 8626 5
all 8627
imp 8628 5
imp 8629 5
all 8630
imp 8631 5
imp 1058 8632
all 8633
imp 8634 5
imp 1054 8635
imp 8636 5
imp 8637 5
imp 28 8638
imp 8639 5
imp 8640 5
all 8641
imp 8642 5
imp 8643 5
all 8644
imp 8645 5
imp 1203 8613
imp 8647 5
imp 8648 5
all 8649
imp 8650 5
imp 8651 5
all 8652
imp 8653 5
imp 8654 329
imp 8655 5
imp 8656 5
imp 72 8657
imp 8658 5
imp 8659 5
all 8660
imp 8661 5
imp 8662 5
all 8663
imp 8664 5
imp 1058 8665
all 8666
imp 8667 5
imp 1198 8668
imp 8669 5
imp 8670 5
imp 28 8671
imp 8672 5
imp 8673 5
all 8674
imp 8675 5
imp 8676 5
all 8677
imp 8678 5
= 4718 1258
imp 8680 5
all 8681
imp 8682 5
imp 8683 5
imp 1256 8684
imp 8685 5
imp 8686 298
imp 8687 5
imp 8688 5
imp 1132 8689
imp 8690 5
imp 8691 5
all 8692
imp 8693 5
imp 8694 5
all 8695
imp 8696 5
imp 8697 329
imp 8698 5
imp 8699 5
imp 72 8700
imp 8701 5
imp 8702 5
all 8703
imp 8704 5
imp 8705 5
all 8706
imp 8707 5
imp 1058 8708
all 8709
imp 8710 5
imp 1250 8711
imp 8712 5
imp 8713 5
imp 28 8714
imp 8715 5
imp 8716 5
all 8717
imp 8718 5
imp 8719 5
all 8720
imp 8721 5
imp 1203 8689
imp 8723 5
imp 8724 5
all 8725
imp 8726 5
imp 8727 5
all 8728
imp 8729 5
imp 8730 329
imp 8731 5
imp 8732 5
imp 72 8733
imp 8734 5
imp 8735 5
all 8736
imp 8737 5
imp 8738 5
all 8739
imp 8740 5
imp 1058 8741
all 8742
imp 8743 5
imp 1315 8744
imp 8745 5
imp 8746 5
imp 28 8747
imp 8748 5
imp 8749 5
all 8750
imp 8751 5
imp 8752 5
all 8753
imp 8754 5
imp 7051 1444
imp 8756 5
imp 8757 5
all 8758
imp 8759 5
imp 8760 5
all 8761
imp 8762 5
imp 8763 329
imp 8764 5
imp 8765 5
imp 72 8766
imp 8767 5
imp 8768 5
all 8769
imp 8770 5
imp 8771 5
all 8772
imp 8773 5
imp 1058 8774
all 8775
imp 8776 5
imp 1361 8777
imp 8778 5
imp 8779 5
imp 28 8780
imp 8781 5
imp 8782 5
all 8783
imp 8784 5
imp 8785 5
all 8786
imp 8787 5
= 4718 1494
imp 8789 5
all 8790
imp 8791 5
imp 8792 5
imp 1493 8793
imp 8794 5
imp 8795 1444
imp 8796 5
imp 8797 5
all 8798
imp 8799 5
imp 8800 5
all 8801
imp 8802 5
imp 8803 329
imp 8804 5
imp 8805 5
imp 72 8806
imp 8807 5
imp 8808 5
all 8809
imp 8810 5
imp 8811 5
all 8812
imp 8813 5
imp 1058 8814
all 8815
imp 8816 5
imp 1489 8817
imp 8818 5
imp 8819 5
imp 28 8820
imp 8821 5
imp 8822 5
all 8823
imp 8824 5
imp 8825 5
all 8826
imp 8827 5
imp 8828 1649
imp 8788 8829
imp 8755 8830
imp 8722 8831
imp 8679 8832
imp 8646 8833
imp 8598 8834
imp 929 8835
all 8836
all 8837
all 8838
all 8839
all 8840
all 8841
all 8842
all 8843
all 8844
all 8845
* 32 7740
s 8847
= 56 8848
imp 8849 5
all 8850
imp 8851 5
v n36
* 1 8848
+ 8854 19
= 8853 8855
imp 8856 5
all 8857
imp 8858 5
imp 8859 5
imp 8852 8860
imp 8861 5
imp 8862 301
imp 8863 5
imp 8864 5
all 8865
imp 8866 5
imp 8867 5
all 8868
imp 8869 5
imp 8870 329
imp 8871 5
imp 8872 5
imp 72 8873
imp 8874 5
imp 8875 5
all 8876
imp 8877 5
imp 8878 5
all 8879
imp 8880 5
imp 54 8881
all 8882
imp 8883 5
imp 47 8884
imp 8885 5
imp 8886 5
imp 28 8887
imp 8888 5
imp 8889 5
all 8890
imp 8891 5
imp 8892 5
all 8893
imp 8894 5
imp 8895 1037
imp 933 8896
all 8897
all 8898
all 8899
= 49 7649
imp 8901 5
all 8902
imp 8903 5
+ 7654 12
= 6524 8905
imp 8906 5
all 8907
imp 8908 5
imp 8909 5
imp 8904 8910
imp 8911 5
imp 8912 298
imp 8913 5
imp 8914 5
imp 1132 8915
imp 8916 5
imp 8917 5
all 8918
imp 8919 5
imp 8920 5
all 8921
imp 8922 5
imp 8923 329
imp 8924 5
imp 8925 5
imp 72 8926
imp 8927 5
imp 8928 5
all 8929
imp 8930 5
imp 8931 5
all 8932
imp 8933 5
imp 1058 8934
all 8935
imp 8936 5
imp 1054 8937
imp 8938 5
imp 8939 5
imp 28 8940
imp 8941 5
imp 8942 5
all 8943
imp 8944 5
imp 8945 5
all 8946
imp 8947 5
imp 1203 8915
imp 8949 5
imp 8950 5
all 8951
imp 8952 5
imp 8953 5
all 8954
imp 8955 5
imp 8956 329
imp 8957 5
imp 8958 5
imp 72 8959
imp 8960 5
imp 8961 5
all 8962
imp 8963 5
imp 8964 5
all 8965
imp 8966 5
imp 1058 8967
all 8968
imp 8969 5
imp 1198 8970
imp 8971 5
imp 8972 5
imp 28 8973
imp 8974 5
imp 8975 5
all 8976
imp 8977 5
imp 8978 5
all 8979
imp 8980 5
imp 7662 1444
imp 8982 5
imp 8983 5
all 8984
imp 8985 5
imp 8986 5
all 8987
imp 8988 5
imp 8989 329
imp 8990 5
imp 8991 5
imp 72 8992
imp 8993 5
imp 8994 5
all 8995
imp 8996 5
imp 8997 5
all 8998
imp 8999 5
imp 1058 9000
all 9001
imp 9002 5
imp 1361 9003
imp 9004 5
imp 9005 5
imp 28 9006
imp 9007 5
imp 9008 5
all 9009
imp 9010 5
imp 9011 5
all 9012
imp 9013 5
imp 9014 1650
imp 1348 9015
imp 1301 9016
imp 8981 9017
imp 8948 9018
imp 8900 9019
imp 929 9020
all 9021
all 9022
all 9023
all 9024
all 9025
all 9026
all 9027
all 9028
all 9029
all 9030
all 9031
v n37
= 9033 943
imp 9034 5
all 9035
imp 9036 5
imp 9037 5
imp 940 9038
imp 9039 5
imp 9040 301
imp 9041 5
imp 9042 5
all 9043
imp 9044 5
imp 9045 5
all 9046
imp 9047 5
imp 9048 329
imp 9049 5
imp 9050 5
imp 72 9051
imp 9052 5
imp 9053 5
all 9054
imp 9055 5
imp 9056 5
all 9057
imp 9058 5
imp 54 9059
all 9060
imp 9061 5
imp 47 9062
imp 9063 5
imp 9064 5
imp 28 9065
imp 9066 5
imp 9067 5
all 9068
imp 9069 5
imp 9070 5
all 9071
imp 9072 5
imp 9073 1037
imp 933 9074
all 9075
all 9076
all 9077
= 7135 1141
imp 9079 5
all 9080
imp 9081 5
imp 9082 5
imp 1139 9083
imp 9084 5
imp 9085 298
imp 9086 5
imp 9087 5
imp 1132 9088
imp 9089 5
imp 9090 5
all 9091
imp 9092 5
imp 9093 5
all 9094
imp 9095 5
imp 9096 329
imp 9097 5
imp 9098 5
imp 72 9099
imp 9100 5
imp 9101 5
all 9102
imp 9103 5
imp 9104 5
all 9105
imp 9106 5
imp 1058 9107
all 9108
imp 9109 5
imp 1054 9110
imp 9111 5
imp 9112 5
imp 28 9113
imp 9114 5
imp 9115 5
all 9116
imp 9117 5
imp 9118 5
all 9119
imp 9120 5
imp 1203 9088
imp 9122 5
imp 9123 5
all 9124
imp 9125 5
imp 9126 5
all 9127
imp 9128 5
imp 9129 329
imp 9130 5
imp 9131 5
imp 72 9132
imp 9133 5
imp 9134 5
all 9135
imp 9136 5
imp 9137 5
all 9138
imp 9139 5
imp 1058 9140
all 9141
imp 9142 5
imp 1198 9143
imp 9144 5
imp 9145 5
imp 28 9146
imp 9147 5
imp 9148 5
all 9149
imp 9150 5
imp 9151 5
all 9152
imp 9153 5
= 7135 1366
imp 9155 5
all 9156
imp 9157 5
imp 9158 5
imp 1365 9159
imp 9160 5
imp 9161 1444
imp 9162 5
imp 9163 5
all 9164
imp 9165 5
imp 9166 5
all 9167
imp 9168 5
imp 9169 329
imp 9170 5
imp 9171 5
imp 72 9172
imp 9173 5
imp 9174 5
all 9175
imp 9176 5
imp 9177 5
all 9178
imp 9179 5
imp 1058 9180
all 9181
imp 9182 5
imp 1361 9183
imp 9184 5
imp 9185 5
imp 28 9186
imp 9187 5
imp 9188 5
all 9189
imp 9190 5
imp 9191 5
all 9192
imp 9193 5
imp 9194 1650
imp 1348 9195
imp 1301 9196
imp 9154 9197
imp 9121 9198
imp 9078 9199
imp 929 9200
all 9201
all 9202
all 9203
all 9204
all 9205
all 9206
all 9207
all 9208
all 9209
all 9210
all 9211
all 9212
mp 1671 2700 2700
spec 1670 106 9214
spec 9213 562 9215
spec 9032 201 9216
spec 8846 90 9217
spec 8504 654 9218
spec 8209 104 9219
spec 7638 437 9220
spec 7027 50 9221
spec 6416 3 9222
spec 5805 29 9223
spec 5209 0 9224
spec 4612 19 9225
spec 3997 12 9226
spec 3378 1 9227
mp 929 9228 2700
mp 1042 9229 2700
mp 1184 9230 2700
mp 1236 9231 2700
mp 1301 9232 2700
mp 1348 9233 2700
mp 1477 9234 2700
mp 1534 9235 2700
mp 1567 9236 2700
mp 1612 9237 2700
+ 104 3
+ 50 437
= 9239 9240
+ 654 50
+ 437 104
= 9242 9243
+ 90 437
+ 104 654
= 9245 9246
+ 201 104
+ 654 90
= 9248 9249
+ 29 106
= 3 9251
+ 50 1673
= 437 9253
* 373 106
+ 437 9255
= 104 9256
+ 5175 3337
= 1689 9258
* 106 3
+ 1614 9260
= 2 9261
+ 3 373
= 50 9263
+ 0 104
= 29 9265
+ 12 437
= 19 9267
+ 562 1
+ 90 201
= 9269 9270
imp 9268 9271
imp 9266 9272
imp 9264 9273
imp 9262 9274
imp 9259 9275
imp 9257 9276
* 73 373
+ 104 9278
= 654 9279
+ 3 12
* 373 437
+ 5170 9282
= 9281 9283
+ 29 1
* 373 50
+ 5175 9286
= 9285 9287
+ 50 73
= 437 9289
+ 29 654
= 3 9291
+ 106 1
= 9293 3336
imp 3345 9294
imp 9292 9295
imp 9290 9296
imp 9288 9297
imp 9284 9298
imp 9280 9299
all 9300
* 80 73
+ 654 9302
= 90 9303
+ 50 12
+ 29 373
* 73 104
+ 9306 9307
= 9305 9308
+ 0 19
* 73 437
+ 9310 9311
= 99 9312
+ 437 80
= 104 9314
+ 3 90
= 50 9316
= 29 1613
+ 373 1
= 9319 1691
imp 9318 9320
imp 9317 9321
imp 9315 9322
imp 9313 9323
imp 9309 9324
imp 9304 9325
all 9326
all 9327
* 476 80
+ 90 9329
= 201 9330
* 80 654
+ 1677 9332
= 1676 9333
* 80 104
+ 1681 9335
= 649 9336
+ 104 476
= 654 9338
imp 9339 1694
imp 9337 9340
imp 9334 9341
imp 9331 9342
all 9343
all 9344
all 9345
* 122 476
+ 201 9347
= 562 9348
+ 104 12
* 476 90
+ 2741 9351
= 9350 9352
+ 437 1
* 476 654
+ 1681 9355
= 9354 9356
+ 654 122
= 90 9358
+ 437 562
= 104 9360
+ 29 201
= 50 9362
imp 9363 1692
imp 9361 9364
imp 9359 9365
imp 9357 9366
imp 9353 9367
imp 9349 9368
all 9369
all 9370
all 9371
all 9372
* 468 122
+ 562 9374
= 106 9375
+ 654 12
* 122 201
+ 1677 9378
= 9377 9379
+ 104 1
* 122 90
+ 1681 9382
= 9381 9383
+ 90 468
= 201 9385
+ 29 562
= 3 9387
imp 9388 1692
imp 1686 9389
imp 9386 9390
imp 9384 9391
imp 9380 9392
imp 9376 9393
all 9394
all 9395
all 9396
all 9397
all 9398
* 1133 468
+ 106 9400
= 373 9401
+ 90 12
* 468 562
+ 1677 9404
= 9403 9405
* 468 201
+ 1681 9407
= 649 9408
+ 201 1133
= 562 9410
+ 50 373
= 90 9412
imp 9252 1692
imp 9413 9414
imp 9411 9415
imp 9409 9416
imp 9406 9417
imp 9402 9418
all 9419
all 9420
all 9421
all 9422
all 9423
all 9424
* 984 1133
+ 373 9426
= 73 9427
* 1133 106
+ 1677 9429
= 1676 9430
* 1133 562
+ 1681 9432
= 649 9433
+ 562 984
= 106 9435
= 3 9306
imp 9437 1692
imp 9290 9438
imp 9436 9439
imp 9434 9440
imp 9431 9441
imp 9428 9442
all 9443
all 9444
all 9445
all 9446
all 9447
all 9448
all 9449
* 991 984
+ 73 9451
= 80 9452
* 984 373
+ 1677 9454
= 1676 9455
* 984 104
+ 1681 9457
= 649 9458
+ 104 991
= 373 9460
+ 50 80
= 437 9462
+ 29 73
= 3 9464
imp 9465 1692
imp 9463 9466
imp 9461 9467
imp 9459 9468
imp 9456 9469
imp 9453 9470
all 9471
all 9472
all 9473
all 9474
all 9475
all 9476
all 9477
all 9478
* 934 991
+ 80 9480
= 476 9481
* 991 654
+ 1677 9483
= 1676 9484
* 991 104
+ 1681 9486
= 649 9487
+ 104 934
= 654 9489
+ 50 476
= 437 9491
+ 29 80
= 3 9493
imp 9494 1692
imp 9492 9495
imp 9490 9496
imp 9488 9497
imp 9485 9498
imp 9482 9499
all 9500
all 9501
all 9502
all 9503
all 9504
all 9505
all 9506
all 9507
all 9508
* 941 934
+ 90 9510
= 122 9511
* 934 654
+ 1677 9513
= 1676 9514
* 934 104
+ 1681 9516
= 649 9517
+ 104 941
= 654 9519
+ 50 122
= 437 9521
imp 9522 1693
imp 9520 9523
imp 9518 9524
imp 9515 9525
imp 9512 9526
all 9527
all 9528
all 9529
all 9530
all 9531
all 9532
all 9533
all 9534
all 9535
all 9536
* 1385 941
+ 90 9538
= 201 9539
* 941 654
+ 1677 9541
= 1676 9542
* 941 104
+ 1681 9544
= 649 9545
+ 104 1385
= 654 9547
imp 9548 1694
imp 9546 9549
imp 9543 9550
imp 9540 9551
all 9552
all 9553
all 9554
all 9555
all 9556
all 9557
all 9558
all 9559
all 9560
all 9561
all 9562
* 1071 562
+ 90 9564
= 201 9565
+ 104 1071
= 654 9567
imp 9568 1694
imp 1684 9569
imp 1680 9570
imp 9566 9571
all 9572
all 9573
all 9574
all 9575
all 9576
all 9577
all 9578
all 9579
all 9580
all 9581
all 9582
all 9583
mp 1712 2700 2700
spec 1711 106 9585
spec 9584 562 9586
spec 9563 437 9587
spec 9537 50 9588
spec 9509 3 9589
spec 9479 29 9590
spec 9450 0 9591
spec 9425 19 9592
spec 9399 12 9593
spec 9373 1 9594
spec 9346 201 9595
spec 9328 90 9596
spec 9301 654 9597
spec 9277 104 9598
mp 9254 9599 2700
mp 1617 9600 2700
mp 1622 9601 2700
mp 9252 9602 2700
mp 1624 9603 2700
mp 1626 9604 2700
intro 9605
mp 1626 2700 2700
intro 9607
intro 9608
mp 1628 2700 9609
intro 9610
dne 9611
mp 1626 9606 9612
intro 9613
mp 1624 2700 2700
intro 9615
intro 9616
mp 1628 2700 9617
intro 9618
dne 9619
mp 1624 9614 9620
intro 9621
mp 1629 2700 2700
intro 9623
intro 9624
mp 1631 2700 9625
intro 9626
dne 9627
mp 1629 9622 9628
intro 9629
mp 1622 2700 2700
intro 9631
intro 9632
mp 1631 2700 9633
intro 9634
dne 9635
mp 1622 9630 9636
intro 9637
mp 1632 2700 2700
intro 9639
intro 9640
mp 1634 2700 9641
intro 9642
dne 9643
mp 1632 9638 9644
intro 9645
mp 1617 2700 2700
intro 9647
intro 9648
mp 1634 2700 9649
intro 9650
dne 9651
mp 1617 9646 9652
intro 9653
mp 1635 9654 2700
mp 9250 2700 9655
intro 9656
gen 9657
mp 1637 2700 9658
intro 9659
dne 9660
mp 9247 2700 9661
intro 9662
gen 9663
mp 1640 2700 9664
intro 9665
dne 9666
mp 9244 2700 9667
intro 9668
gen 9669
mp 1643 2700 9670
intro 9671
dne 9672
mp 9241 2700 9673
intro 9674
gen 9675
mp 1646 9238 9676
intro 9677
dne 9678
intro 9679
mp 2716 2700 2700
intro 9681
intro 9682
mp 2718 2700 9683
intro 9684
dne 9685
mp 2716 9680 9686
intro 9687
mp 1612 2700 2700
intro 9689
intro 9690
mp 2718 2700 9691
intro 9692
dne 9693
mp 1612 9688 9694
intro 9695
mp 2719 2700 2700
intro 9697
intro 9698
mp 2721 2700 9699
intro 9700
dne 9701
mp 2719 9696 9702
intro 9703
mp 1567 2700 2700
intro 9705
intro 9706
mp 2721 2700 9707
intro 9708
dne 9709
mp 1567 9704 9710
intro 9711
mp 2722 9712 2700
mp 2746 2700 9713
intro 9714
gen 9715
mp 2724 2700 9716
intro 9717
dne 9718
mp 2743 2700 9719
intro 9720
gen 9721
mp 2727 2740 9722
intro 9723
dne 9724
intro 9725
mp 1899 2700 2700
intro 9727
intro 9728
mp 1901 2700 9729
intro 9730
dne 9731
mp 1899 9726 9732
intro 9733
mp 1896 2700 2700
intro 9735
intro 9736
mp 1901 2700 9737
intro 9738
dne 9739
mp 1896 9734 9740
intro 9741
mp 1902 2700 2700
intro 9743
intro 9744
mp 1904 2700 9745
intro 9746
dne 9747
mp 1902 9742 9748
intro 9749
mp 1836 2700 2700
intro 9751
intro 9752
mp 1904 2700 9753
intro 9754
dne 9755
mp 1836 9750 9756
intro 9757
mp 1905 9758 2700
mp 2714 2700 9759
intro 9760
gen 9761
mp 1907 2700 9762
intro 9763
dne 9764
mp 2711 2700 9765
intro 9766
gen 9767
mp 1910 2708 9768
intro 9769
dne 9770
intro 9771
intro 9772
intro 9773
intro 9774
intro 9775
intro 9776
intro 9777
gen 9778
gen 9779
gen 9780
gen 9781
gen 9782
gen 9783
gen 9784
gen 9785
gen 9786
gen 9787
intro 9788
intro 9789
intro 9790
intro 9791
intro 9792
intro 2700
mp 1713 9793 9794
intro 9795
mp 1672 9796 9794
intro 9797
mp 924 9798 9794
intro 9799
mp 633 9800 9794"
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
