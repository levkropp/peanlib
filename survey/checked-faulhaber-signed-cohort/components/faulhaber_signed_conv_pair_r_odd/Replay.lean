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
v n10
s 66
* 67 4
s 68
= 24 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 22
= 12 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
v n11
= 43 83
imp 84 8
all 85
imp 86 8
v n19
s 88
+ 89 2
v n13
= 90 91
imp 92 8
all 93
imp 94 8
= 2 0
imp 95 96
+ 91 2
= 98 88
imp 99 8
all 100
imp 101 8
v n16
+ 103 22
v n22
= 104 105
s 1
+ 107 2
= 108 6
imp 109 8
all 110
imp 111 8
+ 13 1
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 112 118
imp 119 8
v n27
= 50 121
imp 122 8
all 123
imp 124 8
* 49 22
s 126
= 43 127
imp 128 8
all 129
imp 130 8
* 2 127
+ 132 4
= 25 133
imp 134 8
all 135
imp 136 8
imp 137 8
imp 131 138
imp 139 8
* 49 4
s 141
+ 142 2
s 49
* 144 22
s 145
= 143 146
imp 147 8
all 148
imp 149 8
* 2 146
+ 151 141
= 25 152
imp 153 8
all 154
imp 155 8
imp 156 8
imp 150 157
imp 158 8
imp 140 159
imp 125 160
all 161
all 162
s 44
+ 164 2
v n25
s 166
* 167 4
s 168
= 165 169
imp 170 8
all 171
imp 172 8
* 2 169
+ 174 44
= 12 175
imp 176 8
all 177
imp 178 8
imp 179 8
imp 173 180
imp 181 8
imp 182 8
imp 163 183
imp 184 8
imp 185 8
imp 120 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 191 8
all 192
imp 193 8
v n21
= 50 195
imp 196 8
all 197
imp 198 8
imp 199 160
all 200
all 201
+ 26 2
* 89 4
s 204
= 203 205
imp 206 8
all 207
imp 208 8
* 2 205
+ 210 25
= 12 211
imp 212 8
all 213
imp 214 8
imp 215 8
imp 209 216
imp 217 8
imp 218 8
imp 202 219
imp 220 8
imp 221 8
imp 120 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 227 8
all 228
imp 229 8
v n8
= 50 231
imp 232 8
all 233
imp 234 8
imp 235 160
all 236
all 237
v n6
s 239
* 240 4
s 241
= 24 242
imp 243 8
all 244
imp 245 8
* 2 242
+ 247 22
= 12 248
imp 249 8
all 250
imp 251 8
imp 252 8
imp 246 253
imp 254 8
imp 255 8
imp 238 256
imp 257 8
imp 258 8
imp 120 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
* 4 2
* 268 25
= 269 12
imp 270 8
imp 267 271
imp 272 8
imp 273 8
imp 230 274
imp 275 8
imp 276 8
imp 194 277
imp 278 8
imp 279 8
imp 106 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 102 294
imp 295 8
imp 97 296
imp 297 8
+ 2 2
= 91 299
imp 300 8
all 301
imp 302 8
= 12 2
imp 303 304
imp 303 8
= 12 0
imp 306 307
imp 308 8
imp 305 309
imp 310 8
imp 311 8
imp 298 312
imp 313 8
imp 314 8
all 315
imp 316 8
v n12
s 318
+ 319 2
v n7
= 320 321
imp 322 8
all 323
imp 324 8
imp 325 96
+ 321 2
= 327 318
imp 328 8
all 329
imp 330 8
+ 66 22
v n15
= 332 333
v n20
= 50 335
imp 336 8
all 337
imp 338 8
imp 339 160
all 340
all 341
v n18
s 343
* 344 4
s 345
= 165 346
imp 347 8
all 348
imp 349 8
* 2 346
+ 351 44
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 350 357
imp 358 8
imp 359 8
imp 342 360
imp 361 8
imp 362 8
imp 120 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
= 50 333
imp 372 8
all 373
imp 374 8
imp 375 160
all 376
all 377
s 91
* 379 4
s 380
= 203 381
imp 382 8
all 383
imp 384 8
* 2 381
+ 386 25
= 12 387
imp 388 8
all 389
imp 390 8
imp 391 8
imp 385 392
imp 393 8
imp 394 8
imp 378 395
imp 396 8
imp 397 8
imp 120 398
imp 399 8
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
imp 406 274
imp 407 8
imp 408 8
imp 371 409
imp 410 8
imp 411 8
imp 334 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
imp 420 8
all 421
imp 422 8
imp 423 8
all 424
imp 425 8
imp 331 426
imp 427 8
imp 326 428
imp 429 8
= 22 268
imp 431 8
imp 430 432
imp 433 8
imp 434 8
imp 317 435
imp 436 8
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
v n17
* 164 444
s 445
= 43 446
imp 447 8
all 448
imp 449 8
* 2 446
+ 451 4
= 343 452
imp 453 8
all 454
imp 455 8
imp 456 8
imp 450 457
imp 458 8
= 12 268
imp 460 8
imp 459 461
imp 462 8
imp 463 8
imp 443 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
+ 12 4
s 473
+ 474 2
s 23
* 476 25
s 477
= 475 478
imp 479 8
all 480
imp 481 8
* 2 478
+ 483 473
= 44 484
imp 485 8
all 486
imp 487 8
imp 488 8
imp 482 489
imp 490 8
imp 491 8
imp 472 492
imp 493 8
imp 494 8
imp 65 495
imp 496 8
imp 497 8
all 498
imp 499 8
imp 500 8
all 501
imp 502 8
imp 87 503
all 504
imp 505 8
imp 82 506
imp 507 8
imp 508 8
imp 21 509
imp 510 8
imp 511 8
all 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 492
imp 518 8
imp 519 8
imp 65 520
imp 521 8
imp 522 8
all 523
imp 524 8
imp 525 8
all 526
imp 527 8
imp 48 528
all 529
imp 530 8
imp 41 531
imp 532 8
imp 533 8
imp 21 534
imp 535 8
imp 536 8
all 537
imp 538 8
imp 539 8
all 540
imp 541 8
imp 542 8
all 543
imp 544 8
all 545
all 546
all 547
all 548
all 549
imp 306 304
imp 303 307
imp 552 8
imp 551 553
imp 554 8
imp 555 8
imp 298 556
imp 557 8
imp 558 8
all 559
imp 560 8
imp 561 435
imp 562 8
imp 563 8
all 564
imp 565 8
imp 566 8
all 567
imp 568 8
imp 569 464
imp 570 8
imp 571 8
all 572
imp 573 8
imp 574 8
all 575
imp 576 8
imp 577 492
imp 578 8
imp 579 8
imp 65 580
imp 581 8
imp 582 8
all 583
imp 584 8
imp 585 8
all 586
imp 587 8
imp 87 588
all 589
imp 590 8
imp 82 591
imp 592 8
imp 593 8
imp 21 594
imp 595 8
imp 596 8
all 597
imp 598 8
imp 599 8
all 600
imp 601 8
imp 602 492
imp 603 8
imp 604 8
imp 65 605
imp 606 8
imp 607 8
all 608
imp 609 8
imp 610 8
all 611
imp 612 8
imp 48 613
all 614
imp 615 8
imp 41 616
imp 617 8
imp 618 8
imp 21 619
imp 620 8
imp 621 8
all 622
imp 623 8
imp 624 8
all 625
imp 626 8
imp 627 8
all 628
imp 629 8
all 630
all 631
all 632
all 633
all 634
= 25 299
imp 636 8
all 637
imp 638 8
imp 639 8
= 165 242
imp 641 8
all 642
imp 643 8
+ 247 44
= 12 645
imp 646 8
all 647
imp 648 8
imp 649 8
imp 644 650
imp 651 8
= 43 321
imp 653 8
all 654
imp 655 8
s 83
* 657 4
s 658
= 24 659
imp 660 8
all 661
imp 662 8
* 2 659
+ 664 22
= 12 665
imp 666 8
all 667
imp 668 8
imp 669 8
imp 663 670
imp 671 8
= 43 318
imp 673 8
all 674
imp 675 8
imp 676 503
all 677
imp 678 8
imp 672 679
imp 680 8
imp 681 8
imp 21 682
imp 683 8
imp 684 8
all 685
imp 686 8
imp 687 8
all 688
imp 689 8
imp 690 492
imp 691 8
imp 692 8
imp 65 693
imp 694 8
imp 695 8
all 696
imp 697 8
imp 698 8
all 699
imp 700 8
imp 656 701
all 702
imp 703 8
imp 652 704
imp 705 8
imp 706 8
imp 21 707
imp 708 8
imp 709 8
all 710
imp 711 8
imp 712 8
all 713
imp 714 8
= 203 242
imp 716 8
all 717
imp 718 8
+ 247 25
= 12 720
imp 721 8
all 722
imp 723 8
imp 724 8
imp 719 725
imp 726 8
imp 676 588
all 728
imp 729 8
imp 672 730
imp 731 8
imp 732 8
imp 21 733
imp 734 8
imp 735 8
all 736
imp 737 8
imp 738 8
all 739
imp 740 8
imp 741 492
imp 742 8
imp 743 8
imp 65 744
imp 745 8
imp 746 8
all 747
imp 748 8
imp 749 8
all 750
imp 751 8
imp 656 752
all 753
imp 754 8
imp 727 755
imp 756 8
imp 757 8
imp 21 758
imp 759 8
imp 760 8
all 761
imp 762 8
imp 763 8
all 764
imp 765 8
* 164 318
s 767
= 50 768
imp 769 8
all 770
imp 771 8
* 2 768
+ 773 12
= 91 774
imp 775 8
all 776
imp 777 8
imp 778 8
imp 772 779
imp 780 8
+ 657 2
= 782 44
imp 783 8
all 784
imp 785 8
imp 786 96
+ 44 2
= 788 83
imp 789 8
all 790
imp 791 8
+ 231 22
v n14
= 793 794
= 50 88
imp 796 8
all 797
imp 798 8
imp 799 160
all 800
all 801
s 444
* 803 4
s 804
= 165 805
imp 806 8
all 807
imp 808 8
* 2 805
+ 810 44
= 12 811
imp 812 8
all 813
imp 814 8
imp 815 8
imp 809 816
imp 817 8
imp 818 8
imp 802 819
imp 820 8
imp 821 8
imp 120 822
imp 823 8
imp 824 8
all 825
imp 826 8
imp 827 8
all 828
imp 829 8
= 50 91
imp 831 8
all 832
imp 833 8
imp 834 160
all 835
all 836
= 203 659
imp 838 8
all 839
imp 840 8
+ 664 25
= 12 842
imp 843 8
all 844
imp 845 8
imp 846 8
imp 841 847
imp 848 8
imp 849 8
imp 837 850
imp 851 8
imp 852 8
imp 120 853
imp 854 8
imp 855 8
all 856
imp 857 8
imp 858 8
all 859
imp 860 8
imp 861 274
imp 862 8
imp 863 8
imp 830 864
imp 865 8
imp 866 8
imp 795 867
imp 868 8
imp 869 8
all 870
imp 871 8
imp 872 8
all 873
imp 874 8
imp 875 8
all 876
imp 877 8
imp 878 8
all 879
imp 880 8
imp 792 881
imp 882 8
imp 787 883
imp 884 8
imp 885 461
imp 886 8
imp 887 8
imp 781 888
imp 889 8
imp 890 8
all 891
imp 892 8
imp 893 8
all 894
imp 895 8
imp 896 492
imp 897 8
imp 898 8
imp 65 899
imp 900 8
imp 901 8
all 902
imp 903 8
imp 904 8
all 905
imp 906 8
imp 656 907
all 908
imp 909 8
imp 255 910
imp 911 8
imp 912 8
imp 21 913
imp 914 8
imp 915 8
all 916
imp 917 8
imp 918 8
all 919
imp 920 8
+ 4 2
= 12 922
imp 921 923
imp 766 924
imp 715 925
imp 640 926
all 927
all 928
all 929
all 930
all 931
all 932
= 12 299
imp 934 8
all 935
imp 936 8
imp 937 8
* 164 66
s 939
= 50 940
imp 941 8
all 942
imp 943 8
* 2 940
+ 945 12
= 83 946
imp 947 8
all 948
imp 949 8
imp 950 8
imp 944 951
imp 952 8
v n9
s 954
+ 955 2
= 956 44
imp 957 8
all 958
imp 959 8
imp 960 96
= 788 954
imp 962 8
all 963
imp 964 8
= 793 318
= 50 444
imp 967 8
all 968
imp 969 8
imp 970 160
all 971
all 972
s 333
* 974 4
s 975
= 165 976
imp 977 8
all 978
imp 979 8
* 2 976
+ 981 44
= 12 982
imp 983 8
all 984
imp 985 8
imp 986 8
imp 980 987
imp 988 8
imp 989 8
imp 973 990
imp 991 8
imp 992 8
imp 120 993
imp 994 8
imp 995 8
all 996
imp 997 8
imp 998 8
all 999
imp 1000 8
imp 1001 864
imp 1002 8
imp 1003 8
imp 966 1004
imp 1005 8
imp 1006 8
all 1007
imp 1008 8
imp 1009 8
all 1010
imp 1011 8
imp 1012 8
all 1013
imp 1014 8
imp 1015 8
all 1016
imp 1017 8
imp 965 1018
imp 1019 8
imp 961 1020
imp 1021 8
imp 1022 461
imp 1023 8
imp 1024 8
imp 953 1025
imp 1026 8
imp 1027 8
all 1028
imp 1029 8
imp 1030 8
all 1031
imp 1032 8
imp 1033 492
imp 1034 8
imp 1035 8
imp 65 1036
imp 1037 8
imp 1038 8
all 1039
imp 1040 8
imp 1041 8
all 1042
imp 1043 8
imp 48 1044
all 1045
imp 1046 8
imp 41 1047
imp 1048 8
imp 1049 8
imp 21 1050
imp 1051 8
imp 1052 8
all 1053
imp 1054 8
imp 1055 8
all 1056
imp 1057 8
imp 727 704
imp 1059 8
imp 1060 8
imp 21 1061
imp 1062 8
imp 1063 8
all 1064
imp 1065 8
imp 1066 8
all 1067
imp 1068 8
imp 255 755
imp 1070 8
imp 1071 8
imp 21 1072
imp 1073 8
imp 1074 8
all 1075
imp 1076 8
imp 1077 8
all 1078
imp 1079 8
+ 2 12
= 4 1081
imp 1082 8
imp 1080 1083
imp 1084 8
imp 1085 8
imp 1069 1086
imp 1087 8
imp 1088 8
all 1089
imp 1090 8
imp 1091 8
all 1092
imp 1093 8
imp 1058 1094
imp 938 1095
all 1096
all 1097
all 1098
all 1099
imp 933 1100
imp 635 1101
imp 550 1102"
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
v n10
s 66
* 67 4
s 68
= 24 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 22
= 12 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
v n11
= 43 83
imp 84 8
all 85
imp 86 8
v n19
s 88
+ 89 2
v n13
= 90 91
imp 92 8
all 93
imp 94 8
= 2 0
imp 95 96
+ 91 2
= 98 88
imp 99 8
all 100
imp 101 8
v n16
+ 103 22
v n22
= 104 105
s 1
+ 107 2
= 108 6
imp 109 8
all 110
imp 111 8
+ 13 1
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 112 118
imp 119 8
v n27
= 50 121
imp 122 8
all 123
imp 124 8
* 49 22
s 126
= 43 127
imp 128 8
all 129
imp 130 8
* 2 127
+ 132 4
= 25 133
imp 134 8
all 135
imp 136 8
imp 137 8
imp 131 138
imp 139 8
* 49 4
s 141
+ 142 2
s 49
* 144 22
s 145
= 143 146
imp 147 8
all 148
imp 149 8
* 2 146
+ 151 141
= 25 152
imp 153 8
all 154
imp 155 8
imp 156 8
imp 150 157
imp 158 8
imp 140 159
imp 125 160
all 161
all 162
s 44
+ 164 2
v n25
s 166
* 167 4
s 168
= 165 169
imp 170 8
all 171
imp 172 8
* 2 169
+ 174 44
= 12 175
imp 176 8
all 177
imp 178 8
imp 179 8
imp 173 180
imp 181 8
imp 182 8
imp 163 183
imp 184 8
imp 185 8
imp 120 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 191 8
all 192
imp 193 8
v n21
= 50 195
imp 196 8
all 197
imp 198 8
imp 199 160
all 200
all 201
+ 26 2
* 89 4
s 204
= 203 205
imp 206 8
all 207
imp 208 8
* 2 205
+ 210 25
= 12 211
imp 212 8
all 213
imp 214 8
imp 215 8
imp 209 216
imp 217 8
imp 218 8
imp 202 219
imp 220 8
imp 221 8
imp 120 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 227 8
all 228
imp 229 8
v n8
= 50 231
imp 232 8
all 233
imp 234 8
imp 235 160
all 236
all 237
v n6
s 239
* 240 4
s 241
= 24 242
imp 243 8
all 244
imp 245 8
* 2 242
+ 247 22
= 12 248
imp 249 8
all 250
imp 251 8
imp 252 8
imp 246 253
imp 254 8
imp 255 8
imp 238 256
imp 257 8
imp 258 8
imp 120 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
* 4 2
* 268 25
= 269 12
imp 270 8
imp 267 271
imp 272 8
imp 273 8
imp 230 274
imp 275 8
imp 276 8
imp 194 277
imp 278 8
imp 279 8
imp 106 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 102 294
imp 295 8
imp 97 296
imp 297 8
+ 2 2
= 91 299
imp 300 8
all 301
imp 302 8
= 12 2
imp 303 304
imp 303 8
= 12 0
imp 306 307
imp 308 8
imp 305 309
imp 310 8
imp 311 8
imp 298 312
imp 313 8
imp 314 8
all 315
imp 316 8
v n12
s 318
+ 319 2
v n7
= 320 321
imp 322 8
all 323
imp 324 8
imp 325 96
+ 321 2
= 327 318
imp 328 8
all 329
imp 330 8
+ 66 22
v n15
= 332 333
v n20
= 50 335
imp 336 8
all 337
imp 338 8
imp 339 160
all 340
all 341
v n18
s 343
* 344 4
s 345
= 165 346
imp 347 8
all 348
imp 349 8
* 2 346
+ 351 44
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 350 357
imp 358 8
imp 359 8
imp 342 360
imp 361 8
imp 362 8
imp 120 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
= 50 333
imp 372 8
all 373
imp 374 8
imp 375 160
all 376
all 377
s 91
* 379 4
s 380
= 203 381
imp 382 8
all 383
imp 384 8
* 2 381
+ 386 25
= 12 387
imp 388 8
all 389
imp 390 8
imp 391 8
imp 385 392
imp 393 8
imp 394 8
imp 378 395
imp 396 8
imp 397 8
imp 120 398
imp 399 8
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
imp 406 274
imp 407 8
imp 408 8
imp 371 409
imp 410 8
imp 411 8
imp 334 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
imp 420 8
all 421
imp 422 8
imp 423 8
all 424
imp 425 8
imp 331 426
imp 427 8
imp 326 428
imp 429 8
= 22 268
imp 431 8
imp 430 432
imp 433 8
imp 434 8
imp 317 435
imp 436 8
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
v n17
* 164 444
s 445
= 43 446
imp 447 8
all 448
imp 449 8
* 2 446
+ 451 4
= 343 452
imp 453 8
all 454
imp 455 8
imp 456 8
imp 450 457
imp 458 8
= 12 268
imp 460 8
imp 459 461
imp 462 8
imp 463 8
imp 443 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
+ 12 4
s 473
+ 474 2
s 23
* 476 25
s 477
= 475 478
imp 479 8
all 480
imp 481 8
* 2 478
+ 483 473
= 44 484
imp 485 8
all 486
imp 487 8
imp 488 8
imp 482 489
imp 490 8
imp 491 8
imp 472 492
imp 493 8
imp 494 8
imp 65 495
imp 496 8
imp 497 8
all 498
imp 499 8
imp 500 8
all 501
imp 502 8
imp 87 503
all 504
imp 505 8
imp 82 506
imp 507 8
imp 508 8
imp 21 509
imp 510 8
imp 511 8
all 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 492
imp 518 8
imp 519 8
imp 65 520
imp 521 8
imp 522 8
all 523
imp 524 8
imp 525 8
all 526
imp 527 8
imp 48 528
all 529
imp 530 8
imp 41 531
imp 532 8
imp 533 8
imp 21 534
imp 535 8
imp 536 8
all 537
imp 538 8
imp 539 8
all 540
imp 541 8
imp 542 8
all 543
imp 544 8
all 545
all 546
all 547
all 548
all 549
imp 550 550
imp 306 304
imp 303 307
imp 553 8
imp 552 554
imp 555 8
imp 556 8
imp 298 557
imp 558 8
imp 559 8
all 560
imp 561 8
imp 562 435
imp 563 8
imp 564 8
all 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 464
imp 571 8
imp 572 8
all 573
imp 574 8
imp 575 8
all 576
imp 577 8
imp 578 492
imp 579 8
imp 580 8
imp 65 581
imp 582 8
imp 583 8
all 584
imp 585 8
imp 586 8
all 587
imp 588 8
imp 87 589
all 590
imp 591 8
imp 82 592
imp 593 8
imp 594 8
imp 21 595
imp 596 8
imp 597 8
all 598
imp 599 8
imp 600 8
all 601
imp 602 8
imp 603 492
imp 604 8
imp 605 8
imp 65 606
imp 607 8
imp 608 8
all 609
imp 610 8
imp 611 8
all 612
imp 613 8
imp 48 614
all 615
imp 616 8
imp 41 617
imp 618 8
imp 619 8
imp 21 620
imp 621 8
imp 622 8
all 623
imp 624 8
imp 625 8
all 626
imp 627 8
imp 628 8
all 629
imp 630 8
all 631
all 632
all 633
all 634
all 635
imp 636 636
= 25 299
imp 638 8
all 639
imp 640 8
imp 641 8
= 165 242
imp 643 8
all 644
imp 645 8
+ 247 44
= 12 647
imp 648 8
all 649
imp 650 8
imp 651 8
imp 646 652
imp 653 8
= 43 321
imp 655 8
all 656
imp 657 8
s 83
* 659 4
s 660
= 24 661
imp 662 8
all 663
imp 664 8
* 2 661
+ 666 22
= 12 667
imp 668 8
all 669
imp 670 8
imp 671 8
imp 665 672
imp 673 8
= 43 318
imp 675 8
all 676
imp 677 8
imp 678 503
all 679
imp 680 8
imp 674 681
imp 682 8
imp 683 8
imp 21 684
imp 685 8
imp 686 8
all 687
imp 688 8
imp 689 8
all 690
imp 691 8
imp 692 492
imp 693 8
imp 694 8
imp 65 695
imp 696 8
imp 697 8
all 698
imp 699 8
imp 700 8
all 701
imp 702 8
imp 658 703
all 704
imp 705 8
imp 654 706
imp 707 8
imp 708 8
imp 21 709
imp 710 8
imp 711 8
all 712
imp 713 8
imp 714 8
all 715
imp 716 8
= 203 242
imp 718 8
all 719
imp 720 8
+ 247 25
= 12 722
imp 723 8
all 724
imp 725 8
imp 726 8
imp 721 727
imp 728 8
imp 678 589
all 730
imp 731 8
imp 674 732
imp 733 8
imp 734 8
imp 21 735
imp 736 8
imp 737 8
all 738
imp 739 8
imp 740 8
all 741
imp 742 8
imp 743 492
imp 744 8
imp 745 8
imp 65 746
imp 747 8
imp 748 8
all 749
imp 750 8
imp 751 8
all 752
imp 753 8
imp 658 754
all 755
imp 756 8
imp 729 757
imp 758 8
imp 759 8
imp 21 760
imp 761 8
imp 762 8
all 763
imp 764 8
imp 765 8
all 766
imp 767 8
* 164 318
s 769
= 50 770
imp 771 8
all 772
imp 773 8
* 2 770
+ 775 12
= 91 776
imp 777 8
all 778
imp 779 8
imp 780 8
imp 774 781
imp 782 8
+ 659 2
= 784 44
imp 785 8
all 786
imp 787 8
imp 788 96
+ 44 2
= 790 83
imp 791 8
all 792
imp 793 8
+ 231 22
v n14
= 795 796
= 50 88
imp 798 8
all 799
imp 800 8
imp 801 160
all 802
all 803
s 444
* 805 4
s 806
= 165 807
imp 808 8
all 809
imp 810 8
* 2 807
+ 812 44
= 12 813
imp 814 8
all 815
imp 816 8
imp 817 8
imp 811 818
imp 819 8
imp 820 8
imp 804 821
imp 822 8
imp 823 8
imp 120 824
imp 825 8
imp 826 8
all 827
imp 828 8
imp 829 8
all 830
imp 831 8
= 50 91
imp 833 8
all 834
imp 835 8
imp 836 160
all 837
all 838
= 203 661
imp 840 8
all 841
imp 842 8
+ 666 25
= 12 844
imp 845 8
all 846
imp 847 8
imp 848 8
imp 843 849
imp 850 8
imp 851 8
imp 839 852
imp 853 8
imp 854 8
imp 120 855
imp 856 8
imp 857 8
all 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 274
imp 864 8
imp 865 8
imp 832 866
imp 867 8
imp 868 8
imp 797 869
imp 870 8
imp 871 8
all 872
imp 873 8
imp 874 8
all 875
imp 876 8
imp 877 8
all 878
imp 879 8
imp 880 8
all 881
imp 882 8
imp 794 883
imp 884 8
imp 789 885
imp 886 8
imp 887 461
imp 888 8
imp 889 8
imp 783 890
imp 891 8
imp 892 8
all 893
imp 894 8
imp 895 8
all 896
imp 897 8
imp 898 492
imp 899 8
imp 900 8
imp 65 901
imp 902 8
imp 903 8
all 904
imp 905 8
imp 906 8
all 907
imp 908 8
imp 658 909
all 910
imp 911 8
imp 255 912
imp 913 8
imp 914 8
imp 21 915
imp 916 8
imp 917 8
all 918
imp 919 8
imp 920 8
all 921
imp 922 8
+ 4 2
= 12 924
imp 923 925
imp 768 926
imp 717 927
imp 642 928
all 929
all 930
all 931
all 932
all 933
all 934
imp 935 935
* 164 4
s 937
= 24 938
imp 939 8
all 940
imp 941 8
* 2 938
+ 943 22
= 12 944
imp 945 8
all 946
imp 947 8
imp 948 8
imp 942 949
imp 950 8
= 43 239
imp 952 8
all 953
imp 954 8
+ 344 2
= 956 91
imp 957 8
all 958
imp 959 8
imp 960 96
= 98 343
imp 962 8
all 963
imp 964 8
= 104 195
v n26
= 50 967
imp 968 8
all 969
imp 970 8
imp 971 160
all 972
all 973
v n24
s 975
* 976 4
s 977
= 165 978
imp 979 8
all 980
imp 981 8
* 2 978
+ 983 44
= 12 984
imp 985 8
all 986
imp 987 8
imp 988 8
imp 982 989
imp 990 8
imp 991 8
imp 974 992
imp 993 8
imp 994 8
imp 120 995
imp 996 8
imp 997 8
all 998
imp 999 8
imp 1000 8
all 1001
imp 1002 8
imp 1003 277
imp 1004 8
imp 1005 8
imp 966 1006
imp 1007 8
imp 1008 8
all 1009
imp 1010 8
imp 1011 8
all 1012
imp 1013 8
imp 1014 8
all 1015
imp 1016 8
imp 1017 8
all 1018
imp 1019 8
imp 965 1020
imp 1021 8
imp 961 1022
imp 1023 8
imp 1024 312
imp 1025 8
imp 1026 8
all 1027
imp 1028 8
imp 1029 435
imp 1030 8
imp 1031 8
all 1032
imp 1033 8
imp 1034 8
all 1035
imp 1036 8
* 164 103
s 1038
= 43 1039
imp 1040 8
all 1041
imp 1042 8
* 2 1039
+ 1044 4
= 444 1045
imp 1046 8
all 1047
imp 1048 8
imp 1049 8
imp 1043 1050
imp 1051 8
imp 1052 461
imp 1053 8
imp 1054 8
imp 1037 1055
imp 1056 8
imp 1057 8
all 1058
imp 1059 8
imp 1060 8
all 1061
imp 1062 8
imp 1063 492
imp 1064 8
imp 1065 8
imp 65 1066
imp 1067 8
imp 1068 8
all 1069
imp 1070 8
imp 1071 8
all 1072
imp 1073 8
imp 87 1074
all 1075
imp 1076 8
imp 82 1077
imp 1078 8
imp 1079 8
imp 21 1080
imp 1081 8
imp 1082 8
all 1083
imp 1084 8
imp 1085 8
all 1086
imp 1087 8
imp 1088 492
imp 1089 8
imp 1090 8
imp 65 1091
imp 1092 8
imp 1093 8
all 1094
imp 1095 8
imp 1096 8
all 1097
imp 1098 8
imp 955 1099
all 1100
imp 1101 8
imp 951 1102
imp 1103 8
imp 1104 8
imp 21 1105
imp 1106 8
imp 1107 8
all 1108
imp 1109 8
imp 1110 8
all 1111
imp 1112 8
imp 1113 8
all 1114
imp 48 703
all 1116
imp 1117 8
imp 41 1118
imp 1119 8
imp 1120 8
imp 21 1121
imp 1122 8
imp 1123 8
all 1124
imp 1125 8
imp 1126 8
all 1127
imp 1128 8
imp 1129 8
all 1130
imp 1131 8
s 335
+ 1133 2
= 1134 91
imp 1135 8
all 1136
imp 1137 8
imp 1138 96
= 98 335
imp 1140 8
all 1141
imp 1142 8
v n23
= 104 1144
v n28
= 50 1146
imp 1147 8
all 1148
imp 1149 8
imp 1150 160
all 1151
all 1152
s 967
* 1154 4
s 1155
= 165 1156
imp 1157 8
all 1158
imp 1159 8
* 2 1156
+ 1161 44
= 12 1162
imp 1163 8
all 1164
imp 1165 8
imp 1166 8
imp 1160 1167
imp 1168 8
imp 1169 8
imp 1153 1170
imp 1171 8
imp 1172 8
imp 120 1173
imp 1174 8
imp 1175 8
all 1176
imp 1177 8
imp 1178 8
all 1179
imp 1180 8
imp 1181 277
imp 1182 8
imp 1183 8
imp 1145 1184
imp 1185 8
imp 1186 8
all 1187
imp 1188 8
imp 1189 8
all 1190
imp 1191 8
imp 1192 8
all 1193
imp 1194 8
imp 1195 8
all 1196
imp 1197 8
imp 1143 1198
imp 1199 8
imp 1139 1200
imp 1201 8
imp 1202 312
imp 1203 8
imp 1204 8
all 1205
imp 1206 8
imp 1207 435
imp 1208 8
imp 1209 8
all 1210
imp 1211 8
imp 1212 8
all 1213
imp 1214 8
* 164 343
s 1216
= 43 1217
imp 1218 8
all 1219
imp 1220 8
* 2 1217
+ 1222 4
= 88 1223
imp 1224 8
all 1225
imp 1226 8
imp 1227 8
imp 1221 1228
imp 1229 8
imp 1230 461
imp 1231 8
imp 1232 8
imp 1215 1233
imp 1234 8
imp 1235 8
all 1236
imp 1237 8
imp 1238 8
all 1239
imp 1240 8
imp 1241 492
imp 1242 8
imp 1243 8
imp 65 1244
imp 1245 8
imp 1246 8
all 1247
imp 1248 8
imp 1249 8
all 1250
imp 1251 8
imp 87 1252
all 1253
imp 1254 8
imp 82 1255
imp 1256 8
imp 1257 8
imp 21 1258
imp 1259 8
imp 1260 8
all 1261
imp 1262 8
imp 1263 8
all 1264
imp 1265 8
imp 1266 492
imp 1267 8
imp 1268 8
imp 65 1269
imp 1270 8
imp 1271 8
all 1272
imp 1273 8
imp 1274 8
all 1275
imp 1276 8
imp 48 1277
all 1278
imp 1279 8
imp 41 1280
imp 1281 8
imp 1282 8
imp 21 1283
imp 1284 8
imp 1285 8
all 1286
imp 1287 8
imp 1288 8
all 1289
imp 1290 8
imp 1291 8
all 1292
imp 1293 8
all 1294
* 164 88
s 1296
= 43 1297
imp 1298 8
all 1299
imp 1300 8
* 2 1297
+ 1302 4
= 335 1303
imp 1304 8
all 1305
imp 1306 8
imp 1307 8
imp 1301 1308
imp 1309 8
imp 1310 461
imp 1311 8
imp 1312 8
imp 443 1313
imp 1314 8
imp 1315 8
all 1316
imp 1317 8
imp 1318 8
all 1319
imp 1320 8
imp 1321 492
imp 1322 8
imp 1323 8
imp 65 1324
imp 1325 8
imp 1326 8
all 1327
imp 1328 8
imp 1329 8
all 1330
imp 1331 8
imp 87 1332
all 1333
imp 1334 8
imp 82 1335
imp 1336 8
imp 1337 8
imp 21 1338
imp 1339 8
imp 1340 8
all 1341
imp 1342 8
imp 1343 8
all 1344
imp 1345 8
imp 1346 492
imp 1347 8
imp 1348 8
imp 65 1349
imp 1350 8
imp 1351 8
all 1352
imp 1353 8
imp 1354 8
all 1355
imp 1356 8
imp 48 1357
all 1358
imp 1359 8
imp 41 1360
imp 1361 8
imp 1362 8
imp 21 1363
imp 1364 8
imp 1365 8
all 1366
imp 1367 8
imp 1368 8
all 1369
imp 1370 8
imp 1371 8
all 1372
imp 1373 8
all 1374
all 1375
= 195 452
imp 1377 8
all 1378
imp 1379 8
imp 1380 8
imp 450 1381
imp 1382 8
imp 1383 461
imp 1384 8
imp 1385 8
imp 443 1386
imp 1387 8
imp 1388 8
all 1389
imp 1390 8
imp 1391 8
all 1392
imp 1393 8
imp 1394 492
imp 1395 8
imp 1396 8
imp 65 1397
imp 1398 8
imp 1399 8
all 1400
imp 1401 8
imp 1402 8
all 1403
imp 1404 8
imp 87 1405
all 1406
imp 1407 8
imp 82 1408
imp 1409 8
imp 1410 8
imp 21 1411
imp 1412 8
imp 1413 8
all 1414
imp 1415 8
imp 1416 8
all 1417
imp 1418 8
imp 1419 492
imp 1420 8
imp 1421 8
imp 65 1422
imp 1423 8
imp 1424 8
all 1425
imp 1426 8
imp 1427 8
all 1428
imp 1429 8
imp 48 1430
all 1431
imp 1432 8
imp 41 1433
imp 1434 8
imp 1435 8
imp 21 1436
imp 1437 8
imp 1438 8
all 1439
imp 1440 8
imp 1441 8
all 1442
imp 1443 8
imp 1444 8
all 1445
imp 1446 8
all 1447
all 1448
all 1449
hyp
mp 550 1451 1451
spec 549 22 1452
spec 1450 12 1453
spec 1376 4 1454
spec 1295 4 1455
spec 1132 4 1456
s 321
* 1458 4
s 1459
= 203 1460
imp 1461 8
all 1462
imp 1463 8
* 2 1460
+ 1465 25
= 12 1466
imp 1467 8
all 1468
imp 1469 8
imp 1470 8
imp 1464 1471
imp 1472 8
= 43 231
imp 1474 8
all 1475
imp 1476 8
* 319 4
s 1478
= 24 1479
imp 1480 8
all 1481
imp 1482 8
* 2 1479
+ 1484 22
= 12 1485
imp 1486 8
all 1487
imp 1488 8
imp 1489 8
imp 1483 1490
imp 1491 8
= 43 91
imp 1493 8
all 1494
imp 1495 8
imp 1496 1252
all 1497
imp 1498 8
imp 1492 1499
imp 1500 8
imp 1501 8
imp 21 1502
imp 1503 8
imp 1504 8
all 1505
imp 1506 8
imp 1507 8
all 1508
imp 1509 8
imp 1510 492
imp 1511 8
imp 1512 8
imp 65 1513
imp 1514 8
imp 1515 8
all 1516
imp 1517 8
imp 1518 8
all 1519
imp 1520 8
imp 1477 1521
all 1522
imp 1523 8
imp 1473 1524
imp 1525 8
imp 1526 8
imp 21 1527
imp 1528 8
imp 1529 8
all 1530
imp 1531 8
imp 1532 8
all 1533
imp 1534 8
= 24 1460
imp 1536 8
all 1537
imp 1538 8
+ 1465 22
= 12 1540
imp 1541 8
all 1542
imp 1543 8
imp 1544 8
imp 1539 1545
imp 1546 8
imp 1202 557
imp 1548 8
imp 1549 8
all 1550
imp 1551 8
imp 1552 435
imp 1553 8
imp 1554 8
all 1555
imp 1556 8
imp 1557 8
all 1558
imp 1559 8
imp 1560 1233
imp 1561 8
imp 1562 8
all 1563
imp 1564 8
imp 1565 8
all 1566
imp 1567 8
imp 1568 492
imp 1569 8
imp 1570 8
imp 65 1571
imp 1572 8
imp 1573 8
all 1574
imp 1575 8
imp 1576 8
all 1577
imp 1578 8
imp 1496 1579
all 1580
imp 1581 8
imp 1492 1582
imp 1583 8
imp 1584 8
imp 21 1585
imp 1586 8
imp 1587 8
all 1588
imp 1589 8
imp 1590 8
all 1591
imp 1592 8
imp 1593 492
imp 1594 8
imp 1595 8
imp 65 1596
imp 1597 8
imp 1598 8
all 1599
imp 1600 8
imp 1601 8
all 1602
imp 1603 8
imp 1477 1604
all 1605
imp 1606 8
imp 1547 1607
imp 1608 8
imp 1609 8
imp 21 1610
imp 1611 8
imp 1612 8
all 1613
imp 1614 8
imp 1615 8
all 1616
imp 1617 8
+ 2 22
= 4 1619
imp 1620 8
imp 1618 1621
imp 1622 8
imp 1623 8
imp 1535 1624
imp 1625 8
imp 1626 8
all 1627
imp 1628 8
imp 1629 8
all 1630
imp 1631 8
imp 255 757
imp 1633 8
imp 1634 8
imp 21 1635
imp 1636 8
imp 1637 8
all 1638
imp 1639 8
imp 1640 8
all 1641
imp 1642 8
imp 1643 8
all 1644
imp 48 1604
all 1646
imp 1647 8
imp 41 1648
imp 1649 8
imp 1650 8
imp 21 1651
imp 1652 8
imp 1653 8
all 1654
imp 1655 8
imp 1656 8
all 1657
imp 1658 8
imp 1659 8
all 1660
imp 1661 8
s 195
+ 1663 2
= 1664 91
imp 1665 8
all 1666
imp 1667 8
imp 1668 96
= 98 195
imp 1670 8
all 1671
imp 1672 8
= 104 975
v n29
= 50 1675
imp 1676 8
all 1677
imp 1678 8
imp 1679 160
all 1680
all 1681
s 121
* 1683 4
s 1684
= 165 1685
imp 1686 8
all 1687
imp 1688 8
* 2 1685
+ 1690 44
= 12 1691
imp 1692 8
all 1693
imp 1694 8
imp 1695 8
imp 1689 1696
imp 1697 8
imp 1698 8
imp 1682 1699
imp 1700 8
imp 1701 8
imp 120 1702
imp 1703 8
imp 1704 8
all 1705
imp 1706 8
imp 1707 8
all 1708
imp 1709 8
imp 1710 277
imp 1711 8
imp 1712 8
imp 1674 1713
imp 1714 8
imp 1715 8
all 1716
imp 1717 8
imp 1718 8
all 1719
imp 1720 8
imp 1721 8
all 1722
imp 1723 8
imp 1724 8
all 1725
imp 1726 8
imp 1673 1727
imp 1728 8
imp 1669 1729
imp 1730 8
imp 1731 557
imp 1732 8
imp 1733 8
all 1734
imp 1735 8
imp 1736 435
imp 1737 8
imp 1738 8
all 1739
imp 1740 8
imp 1741 8
all 1742
imp 1743 8
imp 1744 1313
imp 1745 8
imp 1746 8
all 1747
imp 1748 8
imp 1749 8
all 1750
imp 1751 8
imp 1752 492
imp 1753 8
imp 1754 8
imp 65 1755
imp 1756 8
imp 1757 8
all 1758
imp 1759 8
imp 1760 8
all 1761
imp 1762 8
imp 87 1763
all 1764
imp 1765 8
imp 82 1766
imp 1767 8
imp 1768 8
imp 21 1769
imp 1770 8
imp 1771 8
all 1772
imp 1773 8
imp 1774 8
all 1775
imp 1776 8
imp 1777 492
imp 1778 8
imp 1779 8
imp 65 1780
imp 1781 8
imp 1782 8
all 1783
imp 1784 8
imp 1785 8
all 1786
imp 1787 8
imp 48 1788
all 1789
imp 1790 8
imp 41 1791
imp 1792 8
imp 1793 8
imp 21 1794
imp 1795 8
imp 1796 8
all 1797
imp 1798 8
imp 1799 8
all 1800
imp 1801 8
imp 1802 8
all 1803
imp 1804 8
all 1805
* 164 335
s 1807
= 43 1808
imp 1809 8
all 1810
imp 1811 8
* 2 1808
+ 1813 4
= 195 1814
imp 1815 8
all 1816
imp 1817 8
imp 1818 8
imp 1812 1819
imp 1820 8
imp 1821 461
imp 1822 8
imp 1823 8
imp 570 1824
imp 1825 8
imp 1826 8
all 1827
imp 1828 8
imp 1829 8
all 1830
imp 1831 8
imp 1832 492
imp 1833 8
imp 1834 8
imp 65 1835
imp 1836 8
imp 1837 8
all 1838
imp 1839 8
imp 1840 8
all 1841
imp 1842 8
imp 87 1843
all 1844
imp 1845 8
imp 82 1846
imp 1847 8
imp 1848 8
imp 21 1849
imp 1850 8
imp 1851 8
all 1852
imp 1853 8
imp 1854 8
all 1855
imp 1856 8
imp 1857 492
imp 1858 8
imp 1859 8
imp 65 1860
imp 1861 8
imp 1862 8
all 1863
imp 1864 8
imp 1865 8
all 1866
imp 1867 8
imp 48 1868
all 1869
imp 1870 8
imp 41 1871
imp 1872 8
imp 1873 8
imp 21 1874
imp 1875 8
imp 1876 8
all 1877
imp 1878 8
imp 1879 8
all 1880
imp 1881 8
imp 1882 8
all 1883
imp 1884 8
all 1885
all 1886
= 105 452
imp 1888 8
all 1889
imp 1890 8
imp 1891 8
imp 450 1892
imp 1893 8
imp 1894 461
imp 1895 8
imp 1896 8
imp 570 1897
imp 1898 8
imp 1899 8
all 1900
imp 1901 8
imp 1902 8
all 1903
imp 1904 8
imp 1905 492
imp 1906 8
imp 1907 8
imp 65 1908
imp 1909 8
imp 1910 8
all 1911
imp 1912 8
imp 1913 8
all 1914
imp 1915 8
imp 87 1916
all 1917
imp 1918 8
imp 82 1919
imp 1920 8
imp 1921 8
imp 21 1922
imp 1923 8
imp 1924 8
all 1925
imp 1926 8
imp 1927 8
all 1928
imp 1929 8
imp 1930 492
imp 1931 8
imp 1932 8
imp 65 1933
imp 1934 8
imp 1935 8
all 1936
imp 1937 8
imp 1938 8
all 1939
imp 1940 8
imp 48 1941
all 1942
imp 1943 8
imp 41 1944
imp 1945 8
imp 1946 8
imp 21 1947
imp 1948 8
imp 1949 8
all 1950
imp 1951 8
imp 1952 8
all 1953
imp 1954 8
imp 1955 8
all 1956
imp 1957 8
all 1958
all 1959
all 1960
mp 636 1451 1451
spec 635 25 1962
spec 1961 22 1963
spec 1887 12 1964
spec 1806 12 1965
spec 1662 12 1966
s 231
* 1968 4
s 1969
= 203 1970
imp 1971 8
all 1972
imp 1973 8
* 2 1970
+ 1975 25
= 12 1976
imp 1977 8
all 1978
imp 1979 8
imp 1980 8
imp 1974 1981
imp 1982 8
v n9
= 43 1984
imp 1985 8
all 1986
imp 1987 8
= 24 381
imp 1989 8
all 1990
imp 1991 8
+ 386 22
= 12 1993
imp 1994 8
all 1995
imp 1996 8
imp 1997 8
imp 1992 1998
imp 1999 8
= 43 796
imp 2001 8
all 2002
imp 2003 8
imp 1731 312
imp 2005 8
imp 2006 8
all 2007
imp 2008 8
imp 2009 435
imp 2010 8
imp 2011 8
all 2012
imp 2013 8
imp 2014 8
all 2015
imp 2016 8
imp 2017 1313
imp 2018 8
imp 2019 8
all 2020
imp 2021 8
imp 2022 8
all 2023
imp 2024 8
imp 2025 492
imp 2026 8
imp 2027 8
imp 65 2028
imp 2029 8
imp 2030 8
all 2031
imp 2032 8
imp 2033 8
all 2034
imp 2035 8
imp 2004 2036
all 2037
imp 2038 8
imp 2000 2039
imp 2040 8
imp 2041 8
imp 21 2042
imp 2043 8
imp 2044 8
all 2045
imp 2046 8
imp 2047 8
all 2048
imp 2049 8
imp 2050 492
imp 2051 8
imp 2052 8
imp 65 2053
imp 2054 8
imp 2055 8
all 2056
imp 2057 8
imp 2058 8
all 2059
imp 2060 8
imp 1988 2061
all 2062
imp 2063 8
imp 1983 2064
imp 2065 8
imp 2066 8
imp 21 2067
imp 2068 8
imp 2069 8
all 2070
imp 2071 8
imp 2072 8
all 2073
imp 2074 8
= 24 1970
imp 2076 8
all 2077
imp 2078 8
+ 1975 22
= 12 2080
imp 2081 8
all 2082
imp 2083 8
imp 2084 8
imp 2079 2085
imp 2086 8
imp 2004 1763
all 2088
imp 2089 8
imp 2000 2090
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
imp 2101 492
imp 2102 8
imp 2103 8
imp 65 2104
imp 2105 8
imp 2106 8
all 2107
imp 2108 8
imp 2109 8
all 2110
imp 2111 8
imp 1988 2112
all 2113
imp 2114 8
imp 2087 2115
imp 2116 8
imp 2117 8
imp 21 2118
imp 2119 8
imp 2120 8
all 2121
imp 2122 8
imp 2123 8
all 2124
imp 2125 8
+ 2 25
= 4 2127
imp 2128 8
imp 2126 2129
imp 2130 8
imp 2131 8
imp 2075 2132
imp 2133 8
imp 2134 8
all 2135
imp 2136 8
imp 2137 8
all 2138
imp 2139 8
= 165 1460
imp 2141 8
all 2142
imp 2143 8
+ 1465 44
= 12 2145
imp 2146 8
all 2147
imp 2148 8
imp 2149 8
imp 2144 2150
imp 2151 8
imp 2152 1524
imp 2153 8
imp 2154 8
imp 21 2155
imp 2156 8
imp 2157 8
all 2158
imp 2159 8
imp 2160 8
all 2161
imp 2162 8
= 12 1619
imp 2164 8
imp 1618 2165
imp 2166 8
imp 2167 8
imp 2163 2168
imp 2169 8
imp 2170 8
all 2171
imp 2172 8
spec 2138 4 1451
imp 729 706
imp 2175 8
imp 2176 8
imp 21 2177
imp 2178 8
imp 2179 8
all 2180
imp 2181 8
imp 2182 8
all 2183
imp 2184 8
+ 2 12
= 4 2186
imp 2187 8
imp 1643 2188
imp 2189 8
imp 2190 8
imp 2185 2191
imp 2192 8
spec 2171 2 1451
mp 2185 1451 1451
mp 1643 1451 1451
imp 654 912
imp 2197 8
imp 2198 8
imp 21 2199
imp 2200 8
imp 2201 8
all 2202
imp 2203 8
imp 2204 8
all 2205
imp 2206 8
= 44 299
imp 2208 8
all 2209
imp 2210 8
imp 2211 8
imp 1473 1607
imp 2213 8
imp 2214 8
imp 21 2215
imp 2216 8
imp 2217 8
all 2218
imp 2219 8
imp 2220 8
all 2221
imp 2222 8
* 164 91
s 2224
= 50 2225
imp 2226 8
all 2227
imp 2228 8
* 2 2225
+ 2230 12
= 796 2231
imp 2232 8
all 2233
imp 2234 8
imp 2235 8
imp 2229 2236
imp 2237 8
= 320 44
imp 2239 8
all 2240
imp 2241 8
imp 2242 96
= 790 318
imp 2244 8
all 2245
imp 2246 8
= 795 333
imp 371 866
imp 2249 8
imp 2250 8
imp 2248 2251
imp 2252 8
imp 2253 8
all 2254
imp 2255 8
imp 2256 8
all 2257
imp 2258 8
imp 2259 8
all 2260
imp 2261 8
imp 2262 8
all 2263
imp 2264 8
imp 2247 2265
imp 2266 8
imp 2243 2267
imp 2268 8
imp 2269 461
imp 2270 8
imp 2271 8
imp 2238 2272
imp 2273 8
imp 2274 8
all 2275
imp 2276 8
imp 2277 8
all 2278
imp 2279 8
imp 2280 492
imp 2281 8
imp 2282 8
imp 65 2283
imp 2284 8
imp 2285 8
all 2286
imp 2287 8
imp 2288 8
all 2289
imp 2290 8
imp 1477 2291
all 2292
imp 2293 8
imp 1547 2294
imp 2295 8
imp 2296 8
imp 21 2297
imp 2298 8
imp 2299 8
all 2300
imp 2301 8
imp 2302 8
all 2303
imp 2304 8
imp 2305 925
imp 2223 2306
imp 2163 2307
imp 2212 2308
= 239 299
imp 2310 8
all 2311
imp 2312 8
imp 2313 8
+ 240 2
= 2315 1970
imp 2316 8
all 2317
imp 2318 8
+ 1975 239
= 12 2320
imp 2321 8
all 2322
imp 2323 8
imp 2324 8
imp 2319 2325
imp 2326 8
imp 2327 2064
imp 2328 8
imp 2329 8
imp 21 2330
imp 2331 8
imp 2332 8
all 2333
imp 2334 8
imp 2335 8
all 2336
imp 2337 8
imp 1983 2115
imp 2339 8
imp 2340 8
imp 21 2341
imp 2342 8
imp 2343 8
all 2344
imp 2345 8
imp 2346 8
all 2347
imp 2348 8
* 164 796
s 2350
= 50 2351
imp 2352 8
all 2353
imp 2354 8
* 2 2351
+ 2356 12
= 333 2357
imp 2358 8
all 2359
imp 2360 8
imp 2361 8
imp 2355 2362
imp 2363 8
+ 379 2
= 2365 44
imp 2366 8
all 2367
imp 2368 8
imp 2369 96
= 790 91
imp 2371 8
all 2372
imp 2373 8
= 795 103
= 165 205
imp 2376 8
all 2377
imp 2378 8
+ 210 44
= 12 2380
imp 2381 8
all 2382
imp 2383 8
imp 2384 8
imp 2379 2385
imp 2386 8
imp 2387 8
imp 202 2388
imp 2389 8
imp 2390 8
imp 120 2391
imp 2392 8
imp 2393 8
all 2394
imp 2395 8
imp 2396 8
all 2397
imp 2398 8
imp 2399 866
imp 2400 8
imp 2401 8
imp 2375 2402
imp 2403 8
imp 2404 8
all 2405
imp 2406 8
imp 2407 8
all 2408
imp 2409 8
imp 2410 8
all 2411
imp 2412 8
imp 2413 8
all 2414
imp 2415 8
imp 2374 2416
imp 2417 8
imp 2370 2418
imp 2419 8
imp 2420 461
imp 2421 8
imp 2422 8
imp 2364 2423
imp 2424 8
imp 2425 8
all 2426
imp 2427 8
imp 2428 8
all 2429
imp 2430 8
imp 2431 492
imp 2432 8
imp 2433 8
imp 65 2434
imp 2435 8
imp 2436 8
all 2437
imp 2438 8
imp 2439 8
all 2440
imp 2441 8
imp 1988 2442
all 2443
imp 2444 8
imp 2087 2445
imp 2446 8
imp 2447 8
imp 21 2448
imp 2449 8
imp 2450 8
all 2451
imp 2452 8
imp 2453 8
all 2454
imp 2455 8
= 22 924
imp 2456 2457
imp 2349 2458
imp 2338 2459
imp 2314 2460
all 2461
= 321 299
imp 2463 8
all 2464
imp 2465 8
imp 2466 8
s 1984
* 2468 4
s 2469
= 165 2470
imp 2471 8
all 2472
imp 2473 8
* 2 2470
+ 2475 44
= 12 2476
imp 2477 8
all 2478
imp 2479 8
imp 2480 8
imp 2474 2481
imp 2482 8
= 43 66
imp 2484 8
all 2485
imp 2486 8
s 796
* 2488 4
s 2489
= 24 2490
imp 2491 8
all 2492
imp 2493 8
* 2 2490
+ 2495 22
= 12 2496
imp 2497 8
all 2498
imp 2499 8
imp 2500 8
imp 2494 2501
imp 2502 8
= 43 333
imp 2504 8
all 2505
imp 2506 8
s 105
+ 2508 2
= 2509 91
imp 2510 8
all 2511
imp 2512 8
imp 2513 96
= 98 105
imp 2515 8
all 2516
imp 2517 8
= 104 166
v n30
= 50 2520
imp 2521 8
all 2522
imp 2523 8
imp 2524 160
all 2525
all 2526
s 1146
* 2528 4
s 2529
= 165 2530
imp 2531 8
all 2532
imp 2533 8
* 2 2530
+ 2535 44
= 12 2536
imp 2537 8
all 2538
imp 2539 8
imp 2540 8
imp 2534 2541
imp 2542 8
imp 2543 8
imp 2527 2544
imp 2545 8
imp 2546 8
imp 120 2547
imp 2548 8
imp 2549 8
all 2550
imp 2551 8
imp 2552 8
all 2553
imp 2554 8
imp 2555 277
imp 2556 8
imp 2557 8
imp 2519 2558
imp 2559 8
imp 2560 8
all 2561
imp 2562 8
imp 2563 8
all 2564
imp 2565 8
imp 2566 8
all 2567
imp 2568 8
imp 2569 8
all 2570
imp 2571 8
imp 2518 2572
imp 2573 8
imp 2514 2574
imp 2575 8
imp 2576 312
imp 2577 8
imp 2578 8
all 2579
imp 2580 8
imp 2581 435
imp 2582 8
imp 2583 8
all 2584
imp 2585 8
imp 2586 8
all 2587
imp 2588 8
imp 2589 1824
imp 2590 8
imp 2591 8
all 2592
imp 2593 8
imp 2594 8
all 2595
imp 2596 8
imp 2597 492
imp 2598 8
imp 2599 8
imp 65 2600
imp 2601 8
imp 2602 8
all 2603
imp 2604 8
imp 2605 8
all 2606
imp 2607 8
imp 2507 2608
all 2609
imp 2610 8
imp 2503 2611
imp 2612 8
imp 2613 8
imp 21 2614
imp 2615 8
imp 2616 8
all 2617
imp 2618 8
imp 2619 8
all 2620
imp 2621 8
imp 2622 492
imp 2623 8
imp 2624 8
imp 65 2625
imp 2626 8
imp 2627 8
all 2628
imp 2629 8
imp 2630 8
all 2631
imp 2632 8
imp 2487 2633
all 2634
imp 2635 8
imp 2483 2636
imp 2637 8
imp 2638 8
imp 21 2639
imp 2640 8
imp 2641 8
all 2642
imp 2643 8
imp 2644 8
all 2645
imp 2646 8
= 203 2470
imp 2648 8
all 2649
imp 2650 8
+ 2475 25
= 12 2652
imp 2653 8
all 2654
imp 2655 8
imp 2656 8
imp 2651 2657
imp 2658 8
imp 2576 557
imp 2660 8
imp 2661 8
all 2662
imp 2663 8
imp 2664 435
imp 2665 8
imp 2666 8
all 2667
imp 2668 8
imp 2669 8
all 2670
imp 2671 8
imp 2672 1824
imp 2673 8
imp 2674 8
all 2675
imp 2676 8
imp 2677 8
all 2678
imp 2679 8
imp 2680 492
imp 2681 8
imp 2682 8
imp 65 2683
imp 2684 8
imp 2685 8
all 2686
imp 2687 8
imp 2688 8
all 2689
imp 2690 8
imp 2507 2691
all 2692
imp 2693 8
imp 2503 2694
imp 2695 8
imp 2696 8
imp 21 2697
imp 2698 8
imp 2699 8
all 2700
imp 2701 8
imp 2702 8
all 2703
imp 2704 8
imp 2705 492
imp 2706 8
imp 2707 8
imp 65 2708
imp 2709 8
imp 2710 8
all 2711
imp 2712 8
imp 2713 8
all 2714
imp 2715 8
imp 2487 2716
all 2717
imp 2718 8
imp 2659 2719
imp 2720 8
imp 2721 8
imp 21 2722
imp 2723 8
imp 2724 8
all 2725
imp 2726 8
imp 2727 8
all 2728
imp 2729 8
= 24 2470
imp 2731 8
all 2732
imp 2733 8
+ 2475 22
= 12 2735
imp 2736 8
all 2737
imp 2738 8
imp 2739 8
imp 2734 2740
imp 2741 8
* 164 333
s 2743
= 50 2744
imp 2745 8
all 2746
imp 2747 8
* 2 2744
+ 2749 12
= 103 2750
imp 2751 8
all 2752
imp 2753 8
imp 2754 8
imp 2748 2755
imp 2756 8
+ 2488 2
= 2758 44
imp 2759 8
all 2760
imp 2761 8
imp 2762 96
= 790 796
imp 2764 8
all 2765
imp 2766 8
= 795 444
= 50 105
imp 2769 8
all 2770
imp 2771 8
imp 2772 160
all 2773
all 2774
* 1133 4
s 2776
= 165 2777
imp 2778 8
all 2779
imp 2780 8
* 2 2777
+ 2782 44
= 12 2783
imp 2784 8
all 2785
imp 2786 8
imp 2787 8
imp 2781 2788
imp 2789 8
imp 2790 8
imp 2775 2791
imp 2792 8
imp 2793 8
imp 120 2794
imp 2795 8
imp 2796 8
all 2797
imp 2798 8
imp 2799 8
all 2800
imp 2801 8
imp 2802 866
imp 2803 8
imp 2804 8
imp 2768 2805
imp 2806 8
imp 2807 8
all 2808
imp 2809 8
imp 2810 8
all 2811
imp 2812 8
imp 2813 8
all 2814
imp 2815 8
imp 2816 8
all 2817
imp 2818 8
imp 2767 2819
imp 2820 8
imp 2763 2821
imp 2822 8
imp 2823 461
imp 2824 8
imp 2825 8
imp 2757 2826
imp 2827 8
imp 2828 8
all 2829
imp 2830 8
imp 2831 8
all 2832
imp 2833 8
imp 2834 492
imp 2835 8
imp 2836 8
imp 65 2837
imp 2838 8
imp 2839 8
all 2840
imp 2841 8
imp 2842 8
all 2843
imp 2844 8
imp 2487 2845
all 2846
imp 2847 8
imp 2742 2848
imp 2849 8
imp 2850 8
imp 21 2851
imp 2852 8
imp 2853 8
all 2854
imp 2855 8
imp 2856 8
all 2857
imp 2858 8
imp 2859 925
imp 2730 2860
imp 2647 2861
imp 2467 2862
all 2863
all 2864
* 164 195
s 2866
= 43 2867
imp 2868 8
all 2869
imp 2870 8
* 2 2867
+ 2872 4
= 105 2873
imp 2874 8
all 2875
imp 2876 8
imp 2877 8
imp 2871 2878
imp 2879 8
imp 2880 461
imp 2881 8
imp 2882 8
imp 443 2883
imp 2884 8
imp 2885 8
all 2886
imp 2887 8
imp 2888 8
all 2889
imp 2890 8
imp 2891 492
imp 2892 8
imp 2893 8
imp 65 2894
imp 2895 8
imp 2896 8
all 2897
imp 2898 8
imp 2899 8
all 2900
imp 2901 8
imp 678 2902
all 2903
imp 2904 8
imp 674 2905
imp 2906 8
imp 2907 8
imp 21 2908
imp 2909 8
imp 2910 8
all 2911
imp 2912 8
imp 2913 8
all 2914
imp 2915 8
imp 2916 492
imp 2917 8
imp 2918 8
imp 65 2919
imp 2920 8
imp 2921 8
all 2922
imp 2923 8
imp 2924 8
all 2925
imp 2926 8
imp 658 2927
all 2928
imp 2929 8
imp 654 2930
imp 2931 8
imp 2932 8
imp 21 2933
imp 2934 8
imp 2935 8
all 2936
imp 2937 8
imp 2938 8
all 2939
imp 2940 8
imp 570 2883
imp 2942 8
imp 2943 8
all 2944
imp 2945 8
imp 2946 8
all 2947
imp 2948 8
imp 2949 492
imp 2950 8
imp 2951 8
imp 65 2952
imp 2953 8
imp 2954 8
all 2955
imp 2956 8
imp 2957 8
all 2958
imp 2959 8
imp 678 2960
all 2961
imp 2962 8
imp 674 2963
imp 2964 8
imp 2965 8
imp 21 2966
imp 2967 8
imp 2968 8
all 2969
imp 2970 8
imp 2971 8
all 2972
imp 2973 8
imp 2974 492
imp 2975 8
imp 2976 8
imp 65 2977
imp 2978 8
imp 2979 8
all 2980
imp 2981 8
imp 2982 8
all 2983
imp 2984 8
imp 658 2985
all 2986
imp 2987 8
imp 729 2988
imp 2989 8
imp 2990 8
imp 21 2991
imp 2992 8
imp 2993 8
all 2994
imp 2995 8
imp 2996 8
all 2997
imp 2998 8
= 50 1039
imp 3000 8
all 3001
imp 3002 8
+ 1044 12
= 444 3004
imp 3005 8
all 3006
imp 3007 8
imp 3008 8
imp 3003 3009
imp 3010 8
imp 3011 890
imp 3012 8
imp 3013 8
all 3014
imp 3015 8
imp 3016 8
all 3017
imp 3018 8
imp 3019 492
imp 3020 8
imp 3021 8
imp 65 3022
imp 3023 8
imp 3024 8
all 3025
imp 3026 8
imp 3027 8
all 3028
imp 3029 8
imp 658 3030
all 3031
imp 3032 8
imp 255 3033
imp 3034 8
imp 3035 8
imp 21 3036
imp 3037 8
imp 3038 8
all 3039
imp 3040 8
imp 3041 8
all 3042
imp 3043 8
imp 3044 925
imp 2999 3045
imp 2941 3046
imp 642 3047
all 3048
all 3049
all 3050
= 1144 452
imp 3052 8
all 3053
imp 3054 8
imp 3055 8
imp 450 3056
imp 3057 8
imp 3058 461
imp 3059 8
imp 3060 8
imp 443 3061
imp 3062 8
imp 3063 8
all 3064
imp 3065 8
imp 3066 8
all 3067
imp 3068 8
imp 3069 492
imp 3070 8
imp 3071 8
imp 65 3072
imp 3073 8
imp 3074 8
all 3075
imp 3076 8
imp 3077 8
all 3078
imp 3079 8
imp 678 3080
all 3081
imp 3082 8
imp 674 3083
imp 3084 8
imp 3085 8
imp 21 3086
imp 3087 8
imp 3088 8
all 3089
imp 3090 8
imp 3091 8
all 3092
imp 3093 8
imp 3094 492
imp 3095 8
imp 3096 8
imp 65 3097
imp 3098 8
imp 3099 8
all 3100
imp 3101 8
imp 3102 8
all 3103
imp 3104 8
imp 658 3105
all 3106
imp 3107 8
imp 654 3108
imp 3109 8
imp 3110 8
imp 21 3111
imp 3112 8
imp 3113 8
all 3114
imp 3115 8
imp 3116 8
all 3117
imp 3118 8
imp 570 3061
imp 3120 8
imp 3121 8
all 3122
imp 3123 8
imp 3124 8
all 3125
imp 3126 8
imp 3127 492
imp 3128 8
imp 3129 8
imp 65 3130
imp 3131 8
imp 3132 8
all 3133
imp 3134 8
imp 3135 8
all 3136
imp 3137 8
imp 678 3138
all 3139
imp 3140 8
imp 674 3141
imp 3142 8
imp 3143 8
imp 21 3144
imp 3145 8
imp 3146 8
all 3147
imp 3148 8
imp 3149 8
all 3150
imp 3151 8
imp 3152 492
imp 3153 8
imp 3154 8
imp 65 3155
imp 3156 8
imp 3157 8
all 3158
imp 3159 8
imp 3160 8
all 3161
imp 3162 8
imp 658 3163
all 3164
imp 3165 8
imp 729 3166
imp 3167 8
imp 3168 8
imp 21 3169
imp 3170 8
imp 3171 8
all 3172
imp 3173 8
imp 3174 8
all 3175
imp 3176 8
= 343 776
imp 3178 8
all 3179
imp 3180 8
imp 3181 8
imp 774 3182
imp 3183 8
imp 3184 890
imp 3185 8
imp 3186 8
all 3187
imp 3188 8
imp 3189 8
all 3190
imp 3191 8
imp 3192 492
imp 3193 8
imp 3194 8
imp 65 3195
imp 3196 8
imp 3197 8
all 3198
imp 3199 8
imp 3200 8
all 3201
imp 3202 8
imp 658 3203
all 3204
imp 3205 8
imp 255 3206
imp 3207 8
imp 3208 8
imp 21 3209
imp 3210 8
imp 3211 8
all 3212
imp 3213 8
imp 3214 8
all 3215
imp 3216 8
imp 3217 925
imp 3177 3218
imp 3119 3219
imp 642 3220
all 3221
all 3222
all 3223
all 3224
mp 935 1451 1451
spec 934 44 3226
spec 3225 25 3227
spec 3051 22 3228
spec 2865 4 3229
spec 2462 2 3230
spec 2309 12 3231
mp 642 3232 1451
mp 2185 3233 1451
mp 1643 3234 1451
mp 2207 3235 1451
mp 2187 2196 3236
intro 3237
mp 2190 2195 3238
intro 3239
mp 2193 2194 3240
intro 3241
mp 2173 2174 3242
intro 3243
mp 2140 1451 3244
intro 3245
gen 3246
mp 1645 1967 3247
intro 3248
dne 3249
mp 1632 1451 3250
intro 3251
gen 3252
mp 1115 1457 3253
intro 3254
dne 3255
intro 3256
intro 3257
gen 3258
gen 3259
gen 3260
gen 3261
intro 3262
intro 3263
intro 3264
intro 3265
intro 1451
mp 936 3266 3267
intro 3268
mp 637 3269 3267
intro 3270
mp 551 3271 3267"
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
