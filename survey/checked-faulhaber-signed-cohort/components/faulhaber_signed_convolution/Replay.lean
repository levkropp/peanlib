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
v n12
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
v n5
s 32
* 33 12
s 34
= 31 35
imp 36 5
all 37
imp 38 5
* 1 35
+ 40 29
= 19 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 39 46
imp 47 5
s 12
+ 49 1
v n6
= 50 51
imp 52 5
all 53
imp 54 5
s 19
+ 56 1
s 0
* 58 29
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 19
= 32 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
v n22
* 33 74
s 75
= 57 76
imp 77 5
all 78
imp 79 5
v n23
* 1 76
+ 82 19
= 81 83
imp 84 5
all 85
imp 86 5
imp 87 5
imp 80 88
imp 89 5
v n10
s 91
+ 92 1
= 93 32
imp 94 5
all 95
imp 96 5
= 1 9
imp 97 98
+ 32 1
= 100 91
imp 101 5
all 102
imp 103 5
v n8
+ 105 0
v n13
= 106 107
s 10
+ 109 1
= 110 14
imp 111 5
all 112
imp 113 5
+ 20 10
= 19 115
imp 116 5
all 117
imp 118 5
imp 119 5
imp 114 120
imp 121 5
v n18
= 57 123
imp 124 5
all 125
imp 126 5
* 56 0
s 128
= 50 129
imp 130 5
all 131
imp 132 5
* 1 129
+ 134 12
= 29 135
imp 136 5
all 137
imp 138 5
imp 139 5
imp 133 140
imp 141 5
* 56 12
s 143
+ 144 1
s 56
* 146 0
s 147
= 145 148
imp 149 5
all 150
imp 151 5
* 1 148
+ 153 143
= 29 154
imp 155 5
all 156
imp 157 5
imp 158 5
imp 152 159
imp 160 5
imp 142 161
imp 127 162
all 163
all 164
+ 33 1
v n16
s 167
* 168 12
s 169
= 166 170
imp 171 5
all 172
imp 173 5
* 1 170
+ 175 32
= 19 176
imp 177 5
all 178
imp 179 5
imp 180 5
imp 174 181
imp 182 5
imp 183 5
imp 165 184
imp 185 5
imp 186 5
imp 122 187
imp 188 5
imp 189 5
all 190
imp 191 5
imp 192 5
all 193
imp 194 5
= 57 107
imp 196 5
all 197
imp 198 5
imp 199 162
all 200
all 201
v n11
s 203
* 204 12
s 205
= 31 206
imp 207 5
all 208
imp 209 5
* 1 206
+ 211 29
= 19 212
imp 213 5
all 214
imp 215 5
imp 216 5
imp 210 217
imp 218 5
imp 219 5
imp 202 220
imp 221 5
imp 222 5
imp 122 223
imp 224 5
imp 225 5
all 226
imp 227 5
imp 228 5
all 229
imp 230 5
= 57 105
imp 232 5
all 233
imp 234 5
imp 235 162
all 236
all 237
+ 58 1
s 51
* 240 12
s 241
= 239 242
imp 243 5
all 244
imp 245 5
* 1 242
+ 247 0
= 19 248
imp 249 5
all 250
imp 251 5
imp 252 5
imp 246 253
imp 254 5
imp 255 5
imp 238 256
imp 257 5
imp 258 5
imp 122 259
imp 260 5
imp 261 5
all 262
imp 263 5
imp 264 5
all 265
imp 266 5
* 12 1
* 268 29
= 269 19
imp 270 5
imp 267 271
imp 272 5
imp 273 5
imp 231 274
imp 275 5
imp 276 5
imp 195 277
imp 278 5
imp 279 5
imp 108 280
imp 281 5
imp 282 5
all 283
imp 284 5
imp 285 5
all 286
imp 287 5
imp 288 5
all 289
imp 290 5
imp 291 5
all 292
imp 293 5
imp 104 294
imp 295 5
imp 99 296
imp 297 5
= 19 268
imp 299 5
imp 298 300
imp 301 5
imp 302 5
imp 90 303
imp 304 5
imp 305 5
all 306
imp 307 5
imp 308 5
all 309
imp 310 5
+ 19 12
s 312
+ 313 1
s 58
* 315 29
s 316
= 314 317
imp 318 5
all 319
imp 320 5
* 1 317
+ 322 312
= 32 323
imp 324 5
all 325
imp 326 5
imp 327 5
imp 321 328
imp 329 5
imp 330 5
imp 311 331
imp 332 5
imp 333 5
imp 73 334
imp 335 5
imp 336 5
all 337
imp 338 5
imp 339 5
all 340
imp 341 5
imp 55 342
all 343
imp 344 5
imp 48 345
imp 346 5
imp 347 5
imp 28 348
imp 349 5
imp 350 5
all 351
imp 352 5
imp 353 5
all 354
imp 355 5
= 239 35
imp 357 5
all 358
imp 359 5
+ 40 0
= 19 361
imp 362 5
all 363
imp 364 5
imp 365 5
imp 360 366
imp 367 5
v n20
* 33 369
s 370
= 57 371
imp 372 5
all 373
imp 374 5
v n21
* 1 371
+ 377 19
= 376 378
imp 379 5
all 380
imp 381 5
imp 382 5
imp 375 383
imp 384 5
imp 385 303
imp 386 5
imp 387 5
all 388
imp 389 5
imp 390 5
all 391
imp 392 5
imp 393 331
imp 394 5
imp 395 5
imp 73 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 401 5
all 402
imp 403 5
imp 55 404
all 405
imp 406 5
imp 368 407
imp 408 5
imp 409 5
imp 28 410
imp 411 5
imp 412 5
all 413
imp 414 5
imp 415 5
all 416
imp 417 5
* 19 91
+ 1 419
= 12 420
imp 418 421
imp 356 422
imp 8 423
all 424
all 425
all 426
= 57 203
imp 428 5
all 429
imp 430 5
* 56 105
s 432
= 50 433
imp 434 5
all 435
imp 436 5
v n9
* 1 433
+ 439 12
= 438 440
imp 441 5
all 442
imp 443 5
imp 444 5
imp 437 445
imp 446 5
* 30 167
s 448
= 57 449
imp 450 5
all 451
imp 452 5
v n17
* 1 449
+ 455 19
= 454 456
imp 457 5
all 458
imp 459 5
imp 460 5
imp 453 461
imp 462 5
v n14
* 30 464
s 465
= 50 466
imp 467 5
all 468
imp 469 5
v n15
* 1 466
+ 472 12
= 471 473
imp 474 5
all 475
imp 476 5
imp 477 5
imp 470 478
imp 479 5
+ 1 1
= 29 481
imp 482 5
all 483
imp 484 5
= 19 12
imp 485 486
imp 485 5
= 19 1
imp 488 489
imp 490 5
imp 487 491
imp 492 5
imp 493 5
imp 480 494
imp 495 5
imp 496 5
imp 463 497
imp 498 5
imp 499 5
all 500
imp 501 5
imp 502 5
all 503
imp 504 5
imp 447 505
imp 431 506
all 507
all 508
* 56 51
s 510
= 50 511
imp 512 5
all 513
imp 514 5
v n7
* 1 511
+ 517 12
= 516 518
imp 519 5
all 520
imp 521 5
imp 522 5
imp 515 523
imp 524 5
= 57 466
imp 526 5
all 527
imp 528 5
+ 472 19
= 471 530
imp 531 5
all 532
imp 533 5
imp 534 5
imp 529 535
imp 536 5
= 50 449
imp 538 5
all 539
imp 540 5
+ 455 12
= 454 542
imp 543 5
all 544
imp 545 5
imp 546 5
imp 541 547
imp 548 5
imp 549 494
imp 550 5
imp 551 5
imp 537 552
imp 553 5
imp 554 5
all 555
imp 556 5
imp 557 5
all 558
imp 559 5
imp 525 560
imp 431 561
all 562
all 563
= 110 0
imp 565 5
all 566
imp 567 5
= 2 438
imp 569 5
all 570
imp 571 5
* 33 107
s 573
= 57 574
imp 575 5
all 576
imp 577 5
* 1 574
+ 579 19
= 464 580
imp 581 5
all 582
imp 583 5
imp 584 5
imp 578 585
imp 586 5
imp 587 303
imp 588 5
imp 589 5
all 590
imp 591 5
imp 592 5
all 593
imp 594 5
imp 595 331
imp 596 5
imp 597 5
imp 73 598
imp 599 5
imp 600 5
all 601
imp 602 5
imp 603 5
all 604
imp 605 5
imp 55 606
all 607
imp 608 5
imp 48 609
imp 610 5
imp 611 5
imp 28 612
imp 613 5
imp 614 5
all 615
imp 616 5
imp 617 5
all 618
imp 619 5
* 33 203
s 621
= 57 622
imp 623 5
all 624
imp 625 5
* 1 622
+ 627 19
= 3 628
imp 629 5
all 630
imp 631 5
imp 632 5
imp 626 633
imp 634 5
imp 635 303
imp 636 5
imp 637 5
all 638
imp 639 5
imp 640 5
all 641
imp 642 5
imp 643 331
imp 644 5
imp 645 5
imp 73 646
imp 647 5
imp 648 5
all 649
imp 650 5
imp 651 5
all 652
imp 653 5
imp 55 654
all 655
imp 656 5
imp 368 657
imp 658 5
imp 659 5
imp 28 660
imp 661 5
imp 662 5
all 663
imp 664 5
imp 665 5
all 666
imp 667 5
= 12 1
imp 668 669
imp 620 670
imp 572 671
imp 568 672
imp 564 673
imp 509 674
imp 427 675
all 676
all 677
all 678
all 679
all 680
all 681
all 682
all 683
all 684
all 685
all 686
all 687
all 688
= 2 203
imp 690 5
all 691
imp 692 5
* 33 376
s 694
= 57 695
imp 696 5
all 697
imp 698 5
* 1 695
+ 700 19
= 74 701
imp 702 5
all 703
imp 704 5
imp 705 5
imp 699 706
imp 707 5
imp 708 303
imp 709 5
imp 710 5
all 711
imp 712 5
imp 713 5
all 714
imp 715 5
imp 716 331
imp 717 5
imp 718 5
imp 73 719
imp 720 5
imp 721 5
all 722
imp 723 5
imp 724 5
all 725
imp 726 5
imp 55 727
all 728
imp 729 5
imp 48 730
imp 731 5
imp 732 5
imp 28 733
imp 734 5
imp 735 5
all 736
imp 737 5
imp 738 5
all 739
imp 740 5
v n19
* 33 742
s 743
= 57 744
imp 745 5
all 746
imp 747 5
* 1 744
+ 749 19
= 369 750
imp 751 5
all 752
imp 753 5
imp 754 5
imp 748 755
imp 756 5
imp 757 303
imp 758 5
imp 759 5
all 760
imp 761 5
imp 762 5
all 763
imp 764 5
imp 765 331
imp 766 5
imp 767 5
imp 73 768
imp 769 5
imp 770 5
all 771
imp 772 5
imp 773 5
all 774
imp 775 5
imp 55 776
all 777
imp 778 5
imp 368 779
imp 780 5
imp 781 5
imp 28 782
imp 783 5
imp 784 5
all 785
imp 786 5
imp 787 5
all 788
imp 789 5
* 19 438
+ 1 791
= 12 792
imp 790 793
imp 741 794
imp 693 795
all 796
all 797
all 798
= 57 91
imp 800 5
all 801
imp 802 5
* 56 516
s 804
= 50 805
imp 806 5
all 807
imp 808 5
* 1 805
+ 810 12
= 105 811
imp 812 5
all 813
imp 814 5
imp 815 5
imp 809 816
imp 817 5
* 30 471
s 819
= 57 820
imp 821 5
all 822
imp 823 5
* 1 820
+ 825 19
= 167 826
imp 827 5
all 828
imp 829 5
imp 830 5
imp 824 831
imp 832 5
* 30 107
s 834
= 50 835
imp 836 5
all 837
imp 838 5
* 1 835
+ 840 12
= 464 841
imp 842 5
all 843
imp 844 5
imp 845 5
imp 839 846
imp 847 5
imp 848 494
imp 849 5
imp 850 5
imp 833 851
imp 852 5
imp 853 5
all 854
imp 855 5
imp 856 5
all 857
imp 858 5
imp 818 859
imp 803 860
all 861
all 862
* 56 32
s 864
= 50 865
imp 866 5
all 867
imp 868 5
* 1 865
+ 870 12
= 51 871
imp 872 5
all 873
imp 874 5
imp 875 5
imp 869 876
imp 877 5
= 57 835
imp 879 5
all 880
imp 881 5
+ 840 19
= 464 883
imp 884 5
all 885
imp 886 5
imp 887 5
imp 882 888
imp 889 5
= 50 820
imp 891 5
all 892
imp 893 5
+ 825 12
= 167 895
imp 896 5
all 897
imp 898 5
imp 899 5
imp 894 900
imp 901 5
imp 902 494
imp 903 5
imp 904 5
imp 890 905
imp 906 5
imp 907 5
all 908
imp 909 5
imp 910 5
all 911
imp 912 5
imp 878 913
imp 803 914
all 915
all 916
= 11 105
imp 918 5
all 919
imp 920 5
* 109 12
s 922
= 31 923
imp 924 5
all 925
imp 926 5
* 1 923
+ 928 29
= 19 929
imp 930 5
all 931
imp 932 5
imp 933 5
imp 927 934
imp 935 5
= 50 10
imp 937 5
all 938
imp 939 5
* 33 3
s 941
= 57 942
imp 943 5
all 944
imp 945 5
* 1 942
+ 947 19
= 107 948
imp 949 5
all 950
imp 951 5
imp 952 5
imp 946 953
imp 954 5
= 110 32
imp 956 5
all 957
imp 958 5
imp 959 98
= 100 10
imp 961 5
all 962
imp 963 5
= 106 10
= 57 10
imp 966 5
all 967
imp 968 5
imp 969 162
all 970
all 971
= 166 923
imp 973 5
all 974
imp 975 5
+ 928 32
= 19 977
imp 978 5
all 979
imp 980 5
imp 981 5
imp 976 982
imp 983 5
imp 984 5
imp 972 985
imp 986 5
imp 987 5
imp 122 988
imp 989 5
imp 990 5
all 991
imp 992 5
imp 993 5
all 994
imp 995 5
imp 996 277
imp 997 5
imp 998 5
imp 965 999
imp 1000 5
imp 1001 5
all 1002
imp 1003 5
imp 1004 5
all 1005
imp 1006 5
imp 1007 5
all 1008
imp 1009 5
imp 1010 5
all 1011
imp 1012 5
imp 964 1013
imp 1014 5
imp 960 1015
imp 1016 5
imp 1017 300
imp 1018 5
imp 1019 5
imp 955 1020
imp 1021 5
imp 1022 5
all 1023
imp 1024 5
imp 1025 5
all 1026
imp 1027 5
imp 1028 331
imp 1029 5
imp 1030 5
imp 73 1031
imp 1032 5
imp 1033 5
all 1034
imp 1035 5
imp 1036 5
all 1037
imp 1038 5
imp 940 1039
all 1040
imp 1041 5
imp 936 1042
imp 1043 5
imp 1044 5
imp 28 1045
imp 1046 5
imp 1047 5
all 1048
imp 1049 5
imp 1050 5
all 1051
imp 1052 5
= 239 923
imp 1054 5
all 1055
imp 1056 5
+ 928 0
= 19 1058
imp 1059 5
all 1060
imp 1061 5
imp 1062 5
imp 1057 1063
imp 1064 5
* 33 91
s 1066
= 57 1067
imp 1068 5
all 1069
imp 1070 5
* 1 1067
+ 1072 19
= 203 1073
imp 1074 5
all 1075
imp 1076 5
imp 1077 5
imp 1071 1078
imp 1079 5
imp 1080 1020
imp 1081 5
imp 1082 5
all 1083
imp 1084 5
imp 1085 5
all 1086
imp 1087 5
imp 1088 331
imp 1089 5
imp 1090 5
imp 73 1091
imp 1092 5
imp 1093 5
all 1094
imp 1095 5
imp 1096 5
all 1097
imp 1098 5
imp 940 1099
all 1100
imp 1101 5
imp 1065 1102
imp 1103 5
imp 1104 5
imp 28 1105
imp 1106 5
imp 1107 5
all 1108
imp 1109 5
imp 1110 5
all 1111
imp 1112 5
+ 1 51
= 12 1114
imp 1113 1115
imp 1053 1116
imp 921 1117
imp 917 1118
imp 863 1119
imp 799 1120
all 1121
all 1122
all 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129
all 1130
all 1131
all 1132
= 239 14
imp 1134 5
all 1135
imp 1136 5
+ 20 0
= 19 1138
imp 1139 5
all 1140
imp 1141 5
imp 1142 5
imp 1137 1143
imp 1144 5
= 50 9
imp 1146 5
all 1147
imp 1148 5
s 438
+ 1150 1
= 1151 32
imp 1152 5
all 1153
imp 1154 5
imp 1155 98
= 100 438
imp 1157 5
all 1158
imp 1159 5
= 106 3
= 57 454
imp 1162 5
all 1163
imp 1164 5
imp 1165 162
all 1166
all 1167
s 471
* 1169 12
s 1170
= 166 1171
imp 1172 5
all 1173
imp 1174 5
* 1 1171
+ 1176 32
= 19 1177
imp 1178 5
all 1179
imp 1180 5
imp 1181 5
imp 1175 1182
imp 1183 5
imp 1184 5
imp 1168 1185
imp 1186 5
imp 1187 5
imp 122 1188
imp 1189 5
imp 1190 5
all 1191
imp 1192 5
imp 1193 5
all 1194
imp 1195 5
imp 1196 277
imp 1197 5
imp 1198 5
imp 1161 1199
imp 1200 5
imp 1201 5
all 1202
imp 1203 5
imp 1204 5
all 1205
imp 1206 5
imp 1207 5
all 1208
imp 1209 5
imp 1210 5
all 1211
imp 1212 5
imp 1160 1213
imp 1214 5
imp 1156 1215
imp 1216 5
imp 1217 300
imp 1218 5
imp 1219 5
imp 1080 1220
imp 1221 5
imp 1222 5
all 1223
imp 1224 5
imp 1225 5
all 1226
imp 1227 5
imp 1228 331
imp 1229 5
imp 1230 5
imp 73 1231
imp 1232 5
imp 1233 5
all 1234
imp 1235 5
imp 1236 5
all 1237
imp 1238 5
imp 1149 1239
all 1240
imp 1241 5
imp 1145 1242
imp 1243 5
imp 1244 5
imp 28 1245
imp 1246 5
imp 1247 5
all 1248
imp 1249 5
imp 1250 5
all 1251
imp 1252 5
imp 1253 98
all 1254
all 1255
all 1256
all 1257
imp 48 779
imp 1259 5
imp 1260 5
imp 28 1261
imp 1262 5
imp 1263 5
all 1264
imp 1265 5
imp 1266 5
all 1267
imp 1268 5
* 33 454
s 1270
= 57 1271
imp 1272 5
all 1273
imp 1274 5
* 1 1271
+ 1276 19
= 123 1277
imp 1278 5
all 1279
imp 1280 5
imp 1281 5
imp 1275 1282
imp 1283 5
imp 1284 303
imp 1285 5
imp 1286 5
all 1287
imp 1288 5
imp 1289 5
all 1290
imp 1291 5
imp 1292 331
imp 1293 5
imp 1294 5
imp 73 1295
imp 1296 5
imp 1297 5
all 1298
imp 1299 5
imp 1300 5
all 1301
imp 1302 5
imp 55 1303
all 1304
imp 1305 5
imp 368 1306
imp 1307 5
imp 1308 5
imp 28 1309
imp 1310 5
imp 1311 5
all 1312
imp 1313 5
imp 1314 5
all 1315
imp 1316 5
* 19 516
+ 1 1318
= 12 1319
imp 1317 1320
imp 1269 1321
imp 572 1322
all 1323
all 1324
all 1325
* 30 203
s 1327
= 50 1328
imp 1329 5
all 1330
imp 1331 5
* 1 1328
+ 1333 12
= 3 1334
imp 1335 5
all 1336
imp 1337 5
imp 1338 5
imp 1332 1339
imp 1340 5
imp 1341 494
imp 1342 5
imp 1343 5
imp 890 1344
imp 1345 5
imp 1346 5
all 1347
imp 1348 5
imp 1349 5
all 1350
imp 1351 5
imp 878 1352
imp 235 1353
all 1354
all 1355
= 57 1328
imp 1357 5
all 1358
imp 1359 5
+ 1333 19
= 3 1361
imp 1362 5
all 1363
imp 1364 5
imp 1365 5
imp 1360 1366
imp 1367 5
imp 1368 851
imp 1369 5
imp 1370 5
all 1371
imp 1372 5
imp 1373 5
all 1374
imp 1375 5
imp 142 1376
imp 235 1377
all 1378
all 1379
= 19 10
+ 1 516
= 12 1382
imp 1381 1383
imp 1381 5
imp 1385 669
imp 1386 5
imp 1384 1387
imp 1388 5
imp 668 1389
imp 620 1390
imp 572 1391
all 1392
all 1393
all 1394
imp 1380 1395
imp 1356 1396
imp 1326 1397
all 1398
all 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
all 1406
all 1407
imp 1258 1408
imp 1133 1409
imp 689 1410"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
imp 98 89
= 8 17
imp 150 89
all 151
imp 152 89
imp 149 153
all 154
all 155
imp 136 135
imp 98 157
all 158
all 159
imp 153 94
imp 98 161
all 162
all 163
= 7 17
imp 165 89
all 166
imp 167 89
imp 149 168
all 169
all 170
v n12
= 103 172
imp 173 89
all 174
imp 175 89
+ 51 1
* 51 5
s 178
= 177 179
imp 180 89
all 181
imp 182 89
* 1 179
+ 184 0
= 17 185
imp 186 89
all 187
imp 188 89
imp 189 89
imp 183 190
imp 191 89
v n4
s 193
+ 194 1
v n5
s 196
* 197 5
s 198
= 195 199
imp 200 89
all 201
imp 202 89
* 1 199
+ 204 193
= 17 205
imp 206 89
all 207
imp 208 89
imp 209 89
imp 203 210
imp 211 89
v n6
= 7 213
imp 214 89
all 215
imp 216 89
s 102
* 218 193
s 219
= 118 220
imp 221 89
all 222
imp 223 89
* 1 220
+ 225 17
= 196 226
imp 227 89
all 228
imp 229 89
imp 230 89
imp 224 231
imp 232 89
v n22
* 197 234
s 235
= 118 236
imp 237 89
all 238
imp 239 89
v n23
* 1 236
+ 242 17
= 241 243
imp 244 89
all 245
imp 246 89
imp 247 89
imp 240 248
imp 249 89
v n10
s 251
+ 252 1
= 253 196
imp 254 89
all 255
imp 256 89
imp 257 140
+ 196 1
= 259 251
imp 260 89
all 261
imp 262 89
v n8
+ 264 102
v n13
= 265 266
s 51
+ 268 1
= 269 179
imp 270 89
all 271
imp 272 89
+ 184 51
= 17 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 273 279
imp 280 89
v n18
= 118 282
imp 283 89
all 284
imp 285 89
* 117 102
s 287
= 7 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 5
= 193 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
* 117 5
s 302
+ 303 1
s 117
* 305 102
s 306
= 304 307
imp 308 89
all 309
imp 310 89
* 1 307
+ 312 302
= 193 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 311 318
imp 319 89
imp 301 320
imp 286 321
all 322
all 323
+ 197 1
v n16
s 326
* 327 5
s 328
= 325 329
imp 330 89
all 331
imp 332 89
* 1 329
+ 334 196
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 333 340
imp 341 89
imp 342 89
imp 324 343
imp 344 89
imp 345 89
imp 281 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
= 118 266
imp 355 89
all 356
imp 357 89
imp 358 321
all 359
all 360
v n11
s 362
* 363 5
s 364
= 195 365
imp 366 89
all 367
imp 368 89
* 1 365
+ 370 193
= 17 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 369 376
imp 377 89
imp 378 89
imp 361 379
imp 380 89
imp 381 89
imp 281 382
imp 383 89
imp 384 89
all 385
imp 386 89
imp 387 89
all 388
imp 389 89
= 118 264
imp 391 89
all 392
imp 393 89
imp 394 321
all 395
all 396
+ 218 1
s 213
* 399 5
s 400
= 398 401
imp 402 89
all 403
imp 404 89
* 1 401
+ 406 102
= 17 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 405 412
imp 413 89
imp 414 89
imp 397 415
imp 416 89
imp 417 89
imp 281 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
* 59 193
= 427 17
imp 428 89
imp 426 429
imp 430 89
imp 431 89
imp 390 432
imp 433 89
imp 434 89
imp 354 435
imp 436 89
imp 437 89
imp 267 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 263 452
imp 453 89
imp 258 454
imp 455 89
= 17 59
imp 457 89
imp 456 458
imp 459 89
imp 460 89
imp 250 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
s 18
+ 470 1
s 218
* 472 193
s 473
= 471 474
imp 475 89
all 476
imp 477 89
* 1 474
+ 479 18
= 196 480
imp 481 89
all 482
imp 483 89
imp 484 89
imp 478 485
imp 486 89
imp 487 89
imp 469 488
imp 489 89
imp 490 89
imp 233 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 217 499
all 500
imp 501 89
imp 212 502
imp 503 89
imp 504 89
imp 192 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
= 398 199
imp 514 89
all 515
imp 516 89
+ 204 102
= 17 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 517 523
imp 524 89
v n20
* 197 526
s 527
= 118 528
imp 529 89
all 530
imp 531 89
v n21
* 1 528
+ 534 17
= 533 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 532 540
imp 541 89
imp 542 461
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 488
imp 551 89
imp 552 89
imp 233 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 217 561
all 562
imp 563 89
imp 525 564
imp 565 89
imp 566 89
imp 192 567
imp 568 89
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
* 17 251
+ 1 576
= 5 577
imp 575 578
imp 513 579
imp 176 580
all 581
all 582
all 583
= 118 362
imp 585 89
all 586
imp 587 89
* 117 264
s 589
= 7 590
imp 591 89
all 592
imp 593 89
v n9
* 1 590
+ 596 5
= 595 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 594 602
imp 603 89
* 194 326
s 605
= 118 606
imp 607 89
all 608
imp 609 89
v n17
* 1 606
+ 612 17
= 611 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 610 618
imp 619 89
v n14
* 194 621
s 622
= 7 623
imp 624 89
all 625
imp 626 89
v n15
* 1 623
+ 629 5
= 628 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 627 635
imp 636 89
+ 1 1
= 193 638
imp 639 89
all 640
imp 641 89
imp 642 37
imp 642 89
= 17 1
imp 644 645
imp 646 89
imp 643 647
imp 648 89
imp 649 89
imp 637 650
imp 651 89
imp 652 89
imp 620 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 658 89
all 659
imp 660 89
imp 604 661
imp 588 662
all 663
all 664
* 117 213
s 666
= 7 667
imp 668 89
all 669
imp 670 89
v n7
* 1 667
+ 673 5
= 672 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 671 679
imp 680 89
= 118 623
imp 682 89
all 683
imp 684 89
+ 629 17
= 628 686
imp 687 89
all 688
imp 689 89
imp 690 89
imp 685 691
imp 692 89
= 7 606
imp 694 89
all 695
imp 696 89
+ 612 5
= 611 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 705 650
imp 706 89
imp 707 89
imp 693 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 681 716
imp 588 717
all 718
all 719
= 269 102
imp 721 89
all 722
imp 723 89
= 103 595
imp 725 89
all 726
imp 727 89
* 197 266
s 729
= 118 730
imp 731 89
all 732
imp 733 89
* 1 730
+ 735 17
= 621 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 734 741
imp 742 89
imp 743 461
imp 744 89
imp 745 89
all 746
imp 747 89
imp 748 89
all 749
imp 750 89
imp 751 488
imp 752 89
imp 753 89
imp 233 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
imp 217 762
all 763
imp 764 89
imp 212 765
imp 766 89
imp 767 89
imp 192 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 773 89
all 774
imp 775 89
* 197 362
s 777
= 118 778
imp 779 89
all 780
imp 781 89
* 1 778
+ 783 17
= 172 784
imp 785 89
all 786
imp 787 89
imp 788 89
imp 782 789
imp 790 89
imp 791 461
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 488
imp 800 89
imp 801 89
imp 233 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 217 810
all 811
imp 812 89
imp 525 813
imp 814 89
imp 815 89
imp 192 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 94
imp 776 825
imp 728 826
imp 724 827
imp 720 828
imp 665 829
imp 584 830
all 831
all 832
all 833
all 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
imp 844 844
= 103 362
imp 846 89
all 847
imp 848 89
* 197 533
s 850
= 118 851
imp 852 89
all 853
imp 854 89
* 1 851
+ 856 17
= 234 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 855 862
imp 863 89
imp 864 461
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 488
imp 873 89
imp 874 89
imp 233 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 217 883
all 884
imp 885 89
imp 212 886
imp 887 89
imp 888 89
imp 192 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
v n19
* 197 898
s 899
= 118 900
imp 901 89
all 902
imp 903 89
* 1 900
+ 905 17
= 526 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 904 911
imp 912 89
imp 913 461
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 488
imp 922 89
imp 923 89
imp 233 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 217 932
all 933
imp 934 89
imp 525 935
imp 936 89
imp 937 89
imp 192 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
* 17 595
+ 1 947
= 5 948
imp 946 949
imp 897 950
imp 849 951
all 952
all 953
all 954
= 118 251
imp 956 89
all 957
imp 958 89
* 117 672
s 960
= 7 961
imp 962 89
all 963
imp 964 89
* 1 961
+ 966 5
= 264 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 965 972
imp 973 89
* 194 628
s 975
= 118 976
imp 977 89
all 978
imp 979 89
* 1 976
+ 981 17
= 326 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 980 987
imp 988 89
* 194 266
s 990
= 7 991
imp 992 89
all 993
imp 994 89
* 1 991
+ 996 5
= 621 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 995 1002
imp 1003 89
imp 1004 650
imp 1005 89
imp 1006 89
imp 989 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 974 1015
imp 959 1016
all 1017
all 1018
* 117 196
s 1020
= 7 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 5
= 213 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
= 118 991
imp 1035 89
all 1036
imp 1037 89
+ 996 17
= 621 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
= 7 976
imp 1047 89
all 1048
imp 1049 89
+ 981 5
= 326 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
imp 1058 650
imp 1059 89
imp 1060 89
imp 1046 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1034 1069
imp 959 1070
all 1071
all 1072
= 177 264
imp 1074 89
all 1075
imp 1076 89
* 268 5
s 1078
= 195 1079
imp 1080 89
all 1081
imp 1082 89
* 1 1079
+ 1084 193
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1083 1090
imp 1091 89
= 7 51
imp 1093 89
all 1094
imp 1095 89
* 197 172
s 1097
= 118 1098
imp 1099 89
all 1100
imp 1101 89
* 1 1098
+ 1103 17
= 266 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1102 1109
imp 1110 89
= 269 196
imp 1112 89
all 1113
imp 1114 89
imp 1115 140
= 259 51
imp 1117 89
all 1118
imp 1119 89
= 265 51
= 118 51
imp 1122 89
all 1123
imp 1124 89
imp 1125 321
all 1126
all 1127
= 325 1079
imp 1129 89
all 1130
imp 1131 89
+ 1084 196
= 17 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1132 1138
imp 1139 89
imp 1140 89
imp 1128 1141
imp 1142 89
imp 1143 89
imp 281 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 435
imp 1153 89
imp 1154 89
imp 1121 1155
imp 1156 89
imp 1157 89
all 1158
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
imp 1120 1169
imp 1170 89
imp 1116 1171
imp 1172 89
imp 1173 458
imp 1174 89
imp 1175 89
imp 1111 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 488
imp 1185 89
imp 1186 89
imp 233 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1096 1195
all 1196
imp 1197 89
imp 1092 1198
imp 1199 89
imp 1200 89
imp 192 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
= 398 1079
imp 1210 89
all 1211
imp 1212 89
+ 1084 102
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1213 1219
imp 1220 89
* 197 251
s 1222
= 118 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 17
= 362 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 1176
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 488
imp 1245 89
imp 1246 89
imp 233 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1096 1255
all 1256
imp 1257 89
imp 1221 1258
imp 1259 89
imp 1260 89
imp 192 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
+ 1 213
= 5 1270
imp 1269 1271
imp 1209 1272
imp 1077 1273
imp 1073 1274
imp 1019 1275
imp 955 1276
all 1277
all 1278
all 1279
all 1280
all 1281
all 1282
all 1283
all 1284
all 1285
all 1286
all 1287
all 1288
imp 1289 1289
= 177 6
imp 1291 89
all 1292
imp 1293 89
all 1294
= 398 179
imp 1296 89
all 1297
imp 1298 89
+ 184 102
= 17 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1299 1305
imp 1306 89
= 7 0
imp 1308 89
all 1309
imp 1310 89
s 595
+ 1312 1
= 1313 196
imp 1314 89
all 1315
imp 1316 89
imp 1317 140
= 259 595
imp 1319 89
all 1320
imp 1321 89
= 265 172
= 118 611
imp 1324 89
all 1325
imp 1326 89
imp 1327 321
all 1328
all 1329
s 628
* 1331 5
s 1332
= 325 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 196
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
imp 1346 89
imp 1330 1347
imp 1348 89
imp 1349 89
imp 281 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 435
imp 1359 89
imp 1360 89
imp 1323 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1322 1375
imp 1376 89
imp 1318 1377
imp 1378 89
imp 1379 458
imp 1380 89
imp 1381 89
imp 1236 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 488
imp 1391 89
imp 1392 89
imp 233 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1311 1401
all 1402
imp 1403 89
imp 1307 1404
imp 1405 89
imp 1406 89
imp 192 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 140
all 1416
all 1417
all 1418
all 1419
imp 1420 1420
= 17 0
imp 1422 89
= 17 51
+ 1 672
= 5 1425
imp 1424 1426
imp 1424 89
imp 1428 94
imp 1429 89
imp 1427 1430
imp 1431 89
hyp
mp 1424 1433 1433
intro 1434
dne 1435
intro 1436
mp 1427 1433 1437
= 103 266
imp 1439 89
all 1440
imp 1441 89
* 197 241
s 1443
= 118 1444
imp 1445 89
all 1446
imp 1447 89
v n24
* 1 1444
+ 1450 17
= 1449 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1448 1456
imp 1457 89
imp 1458 461
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 488
imp 1467 89
imp 1468 89
imp 233 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 217 1477
all 1478
imp 1479 89
imp 212 1480
imp 1481 89
imp 1482 89
imp 192 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 525 886
imp 1492 89
imp 1493 89
imp 192 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
* 17 362
+ 1 1503
= 5 1504
imp 1502 1505
imp 1491 1506
imp 1442 1507
all 1508
all 1509
all 1510
= 118 172
imp 1512 89
all 1513
imp 1514 89
* 117 595
s 1516
= 7 1517
imp 1518 89
all 1519
imp 1520 89
* 1 1517
+ 1522 5
= 251 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1521 1528
imp 1529 89
* 194 611
s 1531
= 118 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 17
= 282 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
imp 1545 1061
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1530 1553
imp 1515 1554
all 1555
all 1556
= 7 1532
imp 1558 89
all 1559
imp 1560 89
+ 1537 5
= 282 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 1569 650
imp 1570 89
imp 1571 89
imp 989 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 974 1580
imp 1515 1581
all 1582
all 1583
= 269 193
imp 1585 89
all 1586
imp 1587 89
+ 193 1
= 1589 251
imp 1590 89
all 1591
imp 1592 89
= 325 401
imp 1594 89
all 1595
imp 1596 89
+ 406 196
= 17 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1597 1603
imp 1604 89
= 7 672
imp 1606 89
all 1607
imp 1608 89
* 197 621
s 1610
= 118 1611
imp 1612 89
all 1613
imp 1614 89
* 1 1611
+ 1616 17
= 628 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1615 1622
imp 1623 89
+ 363 1
= 1625 196
imp 1626 89
all 1627
imp 1628 89
imp 1629 140
= 259 362
imp 1631 89
all 1632
imp 1633 89
= 265 621
= 118 898
imp 1636 89
all 1637
imp 1638 89
imp 1639 321
all 1640
all 1641
s 611
* 1643 5
s 1644
= 325 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 196
= 17 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
imp 1658 89
imp 1642 1659
imp 1660 89
imp 1661 89
imp 281 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 435
imp 1671 89
imp 1672 89
imp 1635 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1634 1687
imp 1688 89
imp 1630 1689
imp 1690 89
imp 1691 458
imp 1692 89
imp 1693 89
imp 1624 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 488
imp 1703 89
imp 1704 89
imp 233 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1609 1713
all 1714
imp 1715 89
imp 1605 1716
imp 1717 89
imp 1718 89
imp 192 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1111 1694
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 488
imp 1736 89
imp 1737 89
imp 233 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1609 1746
all 1747
imp 1748 89
imp 414 1749
imp 1750 89
imp 1751 89
imp 192 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 645
imp 1727 1761
imp 1593 1762
imp 1588 1763
imp 1584 1764
imp 1557 1765
imp 1511 1766
= 103 621
imp 1768 89
all 1769
imp 1770 89
* 197 1449
s 1772
= 118 1773
imp 1774 89
all 1775
imp 1776 89
v n25
* 1 1773
+ 1779 17
= 1778 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1777 1785
imp 1786 89
imp 1787 461
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 488
imp 1796 89
imp 1797 89
imp 233 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 217 1806
all 1807
imp 1808 89
imp 212 1809
imp 1810 89
imp 1811 89
imp 192 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 525 502
imp 1821 89
imp 1822 89
imp 192 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
* 17 172
+ 1 1832
= 5 1833
imp 1831 1834
imp 1820 1835
imp 1771 1836
all 1837
all 1838
all 1839
* 117 251
s 1841
= 7 1842
imp 1843 89
all 1844
imp 1845 89
* 1 1842
+ 1847 5
= 362 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1846 1853
imp 1854 89
* 194 282
s 1856
= 118 1857
imp 1858 89
all 1859
imp 1860 89
* 1 1857
+ 1862 17
= 898 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1861 1868
imp 1869 89
imp 1870 708
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1855 1878
imp 358 1879
all 1880
all 1881
= 7 1857
imp 1883 89
all 1884
imp 1885 89
+ 1862 5
= 898 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1886 1892
imp 1893 89
imp 1894 650
imp 1895 89
imp 1896 89
imp 620 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 604 1905
imp 358 1906
all 1907
all 1908
s 672
* 1910 5
s 1911
= 195 1912
imp 1913 89
all 1914
imp 1915 89
* 1 1912
+ 1917 193
= 17 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1916 1923
imp 1924 89
= 7 264
imp 1926 89
all 1927
imp 1928 89
* 197 628
s 1930
= 118 1931
imp 1932 89
all 1933
imp 1934 89
* 1 1931
+ 1936 17
= 326 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1935 1942
imp 1943 89
s 172
+ 1945 1
= 1946 196
imp 1947 89
all 1948
imp 1949 89
imp 1950 140
= 259 172
imp 1952 89
all 1953
imp 1954 89
= 265 628
= 118 526
imp 1957 89
all 1958
imp 1959 89
imp 1960 321
all 1961
all 1962
s 282
* 1964 5
s 1965
= 325 1966
imp 1967 89
all 1968
imp 1969 89
* 1 1966
+ 1971 196
= 17 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1970 1977
imp 1978 89
imp 1979 89
imp 1963 1980
imp 1981 89
imp 1982 89
imp 281 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 435
imp 1992 89
imp 1993 89
imp 1956 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 1955 2008
imp 2009 89
imp 1951 2010
imp 2011 89
imp 2012 458
imp 2013 89
imp 2014 89
imp 1944 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 488
imp 2024 89
imp 2025 89
imp 233 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 1929 2034
all 2035
imp 2036 89
imp 1925 2037
imp 2038 89
imp 2039 89
imp 192 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
= 398 1912
imp 2049 89
all 2050
imp 2051 89
+ 1917 102
= 17 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2052 2058
imp 2059 89
imp 743 2015
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 488
imp 2069 89
imp 2070 89
imp 233 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 1929 2079
all 2080
imp 2081 89
imp 2060 2082
imp 2083 89
imp 2084 89
imp 192 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 94
imp 2048 2094
imp 1634 2095
imp 1115 2096
imp 1909 2097
imp 1882 2098
imp 1840 2099
all 2100
= 103 628
imp 2102 89
all 2103
imp 2104 89
* 197 1778
s 2106
= 118 2107
imp 2108 89
all 2109
imp 2110 89
v n26
* 1 2107
+ 2113 17
= 2112 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2111 2119
imp 2120 89
imp 2121 461
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 488
imp 2130 89
imp 2131 89
imp 233 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 217 2140
all 2141
imp 2142 89
imp 212 2143
imp 2144 89
imp 2145 89
imp 192 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 525 1480
imp 2155 89
imp 2156 89
imp 192 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
* 17 266
+ 1 2166
= 5 2167
imp 2165 2168
imp 2154 2169
imp 2105 2170
all 2171
all 2172
all 2173
= 118 621
imp 2175 89
all 2176
imp 2177 89
* 117 362
s 2179
= 7 2180
imp 2181 89
all 2182
imp 2183 89
* 1 2180
+ 2185 5
= 172 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2184 2191
imp 2192 89
* 194 898
s 2194
= 118 2195
imp 2196 89
all 2197
imp 2198 89
* 1 2195
+ 2200 17
= 526 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2199 2206
imp 2207 89
imp 2208 1572
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2193 2216
imp 2178 2217
all 2218
all 2219
= 7 2195
imp 2221 89
all 2222
imp 2223 89
+ 2200 5
= 526 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 650
imp 2233 89
imp 2234 89
imp 1545 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 1530 2243
imp 2178 2244
all 2245
all 2246
* 197 326
s 2248
= 118 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 17
= 611 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
imp 2262 461
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 488
imp 2271 89
imp 2272 89
imp 233 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 217 2281
all 2282
imp 2283 89
imp 212 2284
imp 2285 89
imp 2286 89
imp 192 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 1624 461
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 488
imp 2304 89
imp 2305 89
imp 233 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 217 2314
all 2315
imp 2316 89
imp 525 2317
imp 2318 89
imp 2319 89
imp 192 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 94
imp 2295 2329
imp 176 2330
imp 724 2331
imp 2247 2332
imp 2220 2333
imp 2174 2334
all 2335
all 2336
= 103 326
imp 2338 89
all 2339
imp 2340 89
* 197 2112
s 2342
= 118 2343
imp 2344 89
all 2345
imp 2346 89
v n27
* 1 2343
+ 2349 17
= 2348 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2347 2355
imp 2356 89
imp 2357 461
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 488
imp 2366 89
imp 2367 89
imp 233 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 217 2376
all 2377
imp 2378 89
imp 212 2379
imp 2380 89
imp 2381 89
imp 192 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 525 1809
imp 2391 89
imp 2392 89
imp 192 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
* 17 621
+ 1 2402
= 5 2403
imp 2401 2404
imp 2390 2405
imp 2341 2406
all 2407
all 2408
all 2409
= 118 628
imp 2411 89
all 2412
imp 2413 89
* 117 172
s 2415
= 7 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 5
= 266 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
* 194 526
s 2430
= 118 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 17
= 533 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 1897
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2429 2452
imp 2414 2453
all 2454
all 2455
= 362 674
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 671 2461
imp 2462 89
= 7 2431
imp 2464 89
all 2465
imp 2466 89
+ 2436 5
= 533 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2467 2473
imp 2474 89
imp 2475 650
imp 2476 89
imp 2477 89
imp 1870 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2463 2486
imp 2414 2487
all 2488
all 2489
* 197 611
s 2491
= 118 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 17
= 282 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
imp 2505 461
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 488
imp 2514 89
imp 2515 89
imp 233 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 217 2524
all 2525
imp 2526 89
imp 212 2527
imp 2528 89
imp 2529 89
imp 192 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
= 326 784
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 782 2543
imp 2544 89
imp 2545 461
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 488
imp 2554 89
imp 2555 89
imp 233 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 217 2564
all 2565
imp 2566 89
imp 525 2567
imp 2568 89
imp 2569 89
imp 192 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 94
imp 2538 2579
imp 1442 2580
imp 724 2581
imp 2490 2582
imp 2456 2583
imp 2410 2584
all 2585
all 2586
all 2587
= 103 611
imp 2589 89
all 2590
imp 2591 89
* 197 2348
s 2593
= 118 2594
imp 2595 89
all 2596
imp 2597 89
v n28
* 1 2594
+ 2600 17
= 2599 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2598 2606
imp 2607 89
imp 2608 461
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 488
imp 2617 89
imp 2618 89
imp 233 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 217 2627
all 2628
imp 2629 89
imp 212 2630
imp 2631 89
imp 2632 89
imp 192 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 525 2143
imp 2642 89
imp 2643 89
imp 192 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
* 17 628
+ 1 2653
= 5 2654
imp 2652 2655
imp 2641 2656
imp 2592 2657
all 2658
all 2659
all 2660
= 118 326
imp 2662 89
all 2663
imp 2664 89
* 117 266
s 2666
= 7 2667
imp 2668 89
all 2669
imp 2670 89
* 1 2667
+ 2672 5
= 621 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2671 2678
imp 2679 89
* 194 533
s 2681
= 118 2682
imp 2683 89
all 2684
imp 2685 89
* 1 2682
+ 2687 17
= 234 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
imp 2695 2235
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2680 2703
imp 2665 2704
all 2705
all 2706
= 7 2682
imp 2708 89
all 2709
imp 2710 89
+ 2687 5
= 234 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
imp 2719 650
imp 2720 89
imp 2721 89
imp 2208 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 681 2730
imp 2665 2731
all 2732
all 2733
* 197 282
s 2735
= 118 2736
imp 2737 89
all 2738
imp 2739 89
* 1 2736
+ 2741 17
= 898 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2740 2747
imp 2748 89
imp 2749 461
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 488
imp 2758 89
imp 2759 89
imp 233 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 217 2768
all 2769
imp 2770 89
imp 212 2771
imp 2772 89
imp 2773 89
imp 192 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 825
imp 1771 2783
imp 724 2784
imp 2734 2785
imp 2707 2786
imp 2661 2787
all 2788
all 2789
all 2790
all 2791
= 103 282
imp 2793 89
all 2794
imp 2795 89
* 197 2599
s 2797
= 118 2798
imp 2799 89
all 2800
imp 2801 89
v n29
* 1 2798
+ 2804 17
= 2803 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2802 2810
imp 2811 89
imp 2812 461
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 488
imp 2821 89
imp 2822 89
imp 233 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 217 2831
all 2832
imp 2833 89
imp 212 2834
imp 2835 89
imp 2836 89
imp 192 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 525 2379
imp 2846 89
imp 2847 89
imp 192 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
* 17 326
+ 1 2857
= 5 2858
imp 2856 2859
imp 2845 2860
imp 2796 2861
all 2862
all 2863
all 2864
= 628 597
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 594 2870
imp 2871 89
* 194 234
s 2873
= 118 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 17
= 241 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 2478
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2872 2895
imp 1327 2896
all 2897
all 2898
= 7 2874
imp 2900 89
all 2901
imp 2902 89
+ 2879 5
= 241 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 2911 650
imp 2912 89
imp 2913 89
imp 2444 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 681 2922
imp 1327 2923
all 2924
all 2925
= 526 736
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 734 2931
imp 2932 89
imp 2933 461
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 488
imp 2942 89
imp 2943 89
imp 233 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 217 2952
all 2953
imp 2954 89
imp 212 2955
imp 2956 89
imp 2957 89
imp 192 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 825
imp 2105 2967
imp 724 2968
imp 2926 2969
imp 2899 2970
imp 2865 2971
all 2972
all 2973
all 2974
all 2975
all 2976
= 103 898
imp 2978 89
all 2979
imp 2980 89
* 197 2803
s 2982
= 118 2983
imp 2984 89
all 2985
imp 2986 89
v n30
* 1 2983
+ 2989 17
= 2988 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2987 2995
imp 2996 89
imp 2997 461
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 488
imp 3006 89
imp 3007 89
imp 233 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 217 3016
all 3017
imp 3018 89
imp 212 3019
imp 3020 89
imp 3021 89
imp 192 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 525 2630
imp 3031 89
imp 3032 89
imp 192 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
* 17 611
+ 1 3042
= 5 3043
imp 3041 3044
imp 3030 3045
imp 2981 3046
all 3047
all 3048
all 3049
* 194 241
s 3051
= 118 3052
imp 3053 89
all 3054
imp 3055 89
* 1 3052
+ 3057 17
= 1449 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3056 3063
imp 3064 89
imp 3065 2722
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 604 3073
imp 286 3074
all 3075
all 3076
= 7 3052
imp 3078 89
all 3079
imp 3080 89
+ 3057 5
= 1449 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
imp 3089 650
imp 3090 89
imp 3091 89
imp 2695 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 681 3100
imp 286 3101
all 3102
all 3103
imp 2341 826
imp 724 3105
imp 3104 3106
imp 3077 3107
imp 3050 3108
all 3109
all 3110
all 3111
all 3112
all 3113
all 3114
= 103 526
imp 3116 89
all 3117
imp 3118 89
* 197 2988
s 3120
= 118 3121
imp 3122 89
all 3123
imp 3124 89
v n31
* 1 3121
+ 3127 17
= 3126 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3125 3133
imp 3134 89
imp 3135 461
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 488
imp 3144 89
imp 3145 89
imp 233 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 217 3154
all 3155
imp 3156 89
imp 212 3157
imp 3158 89
imp 3159 89
imp 192 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 525 2834
imp 3169 89
imp 3170 89
imp 192 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 578
imp 3168 3180
imp 3119 3181
all 3182
all 3183
all 3184
* 194 1449
s 3186
= 118 3187
imp 3188 89
all 3189
imp 3190 89
* 1 3187
+ 3192 17
= 1778 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3191 3198
imp 3199 89
imp 3200 2914
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 604 3208
imp 1639 3209
all 3210
all 3211
= 7 3187
imp 3213 89
all 3214
imp 3215 89
+ 3192 5
= 1778 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3216 3222
imp 3223 89
imp 3224 650
imp 3225 89
imp 3226 89
imp 2887 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 681 3235
imp 1639 3236
all 3237
all 3238
imp 2592 826
imp 724 3240
imp 3239 3241
imp 3212 3242
imp 3185 3243
all 3244
all 3245
all 3246
all 3247
all 3248
all 3249
all 3250
* 197 3126
s 3252
= 118 3253
imp 3254 89
all 3255
imp 3256 89
v n32
* 1 3253
+ 3259 17
= 3258 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3257 3265
imp 3266 89
imp 3267 461
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 488
imp 3276 89
imp 3277 89
imp 233 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 217 3286
all 3287
imp 3288 89
imp 212 3289
imp 3290 89
imp 3291 89
imp 192 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 525 3019
imp 3301 89
imp 3302 89
imp 192 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 578
imp 3300 3312
imp 176 3313
all 3314
all 3315
all 3316
* 194 1778
s 3318
= 118 3319
imp 3320 89
all 3321
imp 3322 89
* 1 3319
+ 3324 17
= 2112 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 3092
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 604 3340
imp 588 3341
all 3342
all 3343
= 7 3319
imp 3345 89
all 3346
imp 3347 89
+ 3324 5
= 2112 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3348 3354
imp 3355 89
imp 3356 650
imp 3357 89
imp 3358 89
imp 3065 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 681 3367
imp 588 3368
all 3369
all 3370
imp 3371 828
imp 3344 3372
imp 3317 3373
all 3374
all 3375
all 3376
all 3377
all 3378
all 3379
all 3380
all 3381
* 197 3258
s 3383
= 118 3384
imp 3385 89
all 3386
imp 3387 89
v n33
* 1 3384
+ 3390 17
= 3389 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3388 3396
imp 3397 89
imp 3398 461
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 488
imp 3407 89
imp 3408 89
imp 233 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 217 3417
all 3418
imp 3419 89
imp 212 3420
imp 3421 89
imp 3422 89
imp 192 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
= 3126 535
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 532 3436
imp 3437 89
imp 3438 461
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 488
imp 3447 89
imp 3448 89
imp 233 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 217 3457
all 3458
imp 3459 89
imp 525 3460
imp 3461 89
imp 3462 89
imp 192 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 578
imp 3431 3472
imp 176 3473
all 3474
all 3475
all 3476
* 194 2112
s 3478
= 118 3479
imp 3480 89
all 3481
imp 3482 89
* 1 3479
+ 3484 17
= 2348 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3483 3490
imp 3491 89
= 1778 630
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 627 3497
imp 3498 89
imp 3499 650
imp 3500 89
imp 3501 89
imp 3492 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 604 3510
imp 588 3511
all 3512
all 3513
= 1778 686
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 685 3519
imp 3520 89
= 7 3479
imp 3522 89
all 3523
imp 3524 89
+ 3484 5
= 2348 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3525 3531
imp 3532 89
imp 3533 650
imp 3534 89
imp 3535 89
imp 3521 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 681 3544
imp 588 3545
all 3546
all 3547
imp 3548 828
imp 3514 3549
imp 3477 3550
all 3551
all 3552
all 3553
all 3554
all 3555
all 3556
all 3557
all 3558
all 3559
* 197 3389
s 3561
= 118 3562
imp 3563 89
all 3564
imp 3565 89
v n34
* 1 3562
+ 3568 17
= 3567 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3566 3574
imp 3575 89
imp 3576 461
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 488
imp 3585 89
imp 3586 89
imp 233 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 217 3595
all 3596
imp 3597 89
imp 212 3598
imp 3599 89
imp 3600 89
imp 192 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 579
imp 176 3610
all 3611
all 3612
all 3613
* 194 2348
s 3615
= 118 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 17
= 2599 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3629 653
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 604 3637
imp 588 3638
all 3639
all 3640
= 7 3616
imp 3642 89
all 3643
imp 3644 89
+ 3621 5
= 2599 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3645 3651
imp 3652 89
imp 3653 650
imp 3654 89
imp 3655 89
imp 693 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 681 3664
imp 588 3665
all 3666
all 3667
imp 3668 828
imp 3641 3669
imp 3614 3670
all 3671
all 3672
all 3673
all 3674
all 3675
all 3676
all 3677
all 3678
all 3679
all 3680
v n35
= 3682 243
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 240 3687
imp 3688 89
imp 3689 461
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 488
imp 3698 89
imp 3699 89
imp 233 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 217 3708
all 3709
imp 3710 89
imp 212 3711
imp 3712 89
imp 3713 89
imp 192 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 579
imp 176 3723
all 3724
all 3725
all 3726
= 2803 613
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 610 3732
imp 3733 89
imp 3734 653
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 604 3742
imp 588 3743
all 3744
all 3745
= 2803 698
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 697 3751
imp 3752 89
imp 3753 650
imp 3754 89
imp 3755 89
imp 693 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 681 3764
imp 588 3765
all 3766
all 3767
imp 3768 828
imp 3746 3769
imp 3727 3770
all 3771
all 3772
all 3773
all 3774
all 3775
all 3776
all 3777
all 3778
all 3779
all 3780
all 3781
mp 844 1433 1433
spec 843 172 3783
spec 3782 362 3784
spec 3681 251 3785
spec 3560 595 3786
spec 3382 264 3787
spec 3251 672 3788
spec 3115 213 3789
spec 2977 196 3790
spec 2792 193 3791
spec 2588 102 3792
spec 2337 17 3793
spec 2101 5 3794
spec 1767 1 3795
mp 584 3796 1433
mp 665 3797 1433
mp 720 3798 1433
mp 724 3799 1433
mp 728 3800 1433
mp 776 3801 1433
mp 824 3802 1433
intro 3803
mp 1429 1438 3804
intro 3805
intro 3806
= 103 51
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
= 1589 5
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
= 7 193
imp 3818 89
all 3819
imp 3820 89
imp 3817 3821
spec 170 17 1433
spec 3822 51 3823
= 177 102
imp 3825 89
all 3826
imp 3827 89
= 8 193
imp 3829 89
all 3830
imp 3831 89
= 102 1
imp 3832 3833
imp 3816 3834
spec 163 17 1433
spec 3835 51 3836
mp 3811 3837 1433
= 0 17
imp 3839 89
= 2 102
imp 3841 89
all 3842
imp 3843 89
= 0 1
imp 3845 89
= 177 5
imp 3847 89
all 3848
imp 3849 89
imp 3846 3850
imp 92 3851
spec 159 0 1433
spec 3852 17 3853
spec 92 17 1433
mp 3844 3854 3855
refl 0
law 3857
subst 140 0 17 1433 3858
mp 1422 1433 3859
intro 3860
mp 3840 3856 3861
mp 3828 3838 3862
mp 1424 1433 3863
intro 3864
mp 3812 3824 3865
mp 724 3807 3866
mp 1432 1433 3867
intro 3868
imp 791 1176
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 488
imp 3878 89
imp 3879 89
imp 233 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 1096 3888
all 3889
imp 3890 89
imp 1221 3891
imp 3892 89
imp 3893 89
imp 192 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 743 1176
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 488
imp 3911 89
imp 3912 89
imp 233 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 1096 3921
all 3922
imp 3923 89
imp 1092 3924
imp 3925 89
imp 3926 89
imp 192 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
= 177 595
imp 3936 89
all 3937
imp 3938 89
= 177 251
imp 3940 89
all 3941
imp 3942 89
imp 1624 1176
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 488
imp 3952 89
imp 3953 89
imp 233 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 1096 3962
all 3963
imp 3964 89
imp 1140 3965
imp 3966 89
imp 3967 89
imp 192 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 1221 1198
imp 3977 89
imp 3978 89
imp 192 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
+ 1 264
= 17 3988
imp 3987 3989
imp 3976 3990
imp 3943 3991
imp 1584 3992
imp 1557 3993
imp 1511 3994
= 177 362
imp 3996 89
all 3997
imp 3998 89
imp 1944 1176
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 488
imp 4008 89
imp 4009 89
imp 233 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 1096 4018
all 4019
imp 4020 89
imp 1092 4021
imp 4022 89
imp 4023 89
imp 192 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 1221 3924
imp 4033 89
imp 4034 89
imp 192 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
+ 1 595
= 5 4044
imp 4043 4045
imp 4032 4046
imp 3999 4047
imp 1909 4048
imp 1882 4049
imp 1840 4050
all 4051
= 251 1027
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 1025 4057
imp 4058 89
imp 4059 2243
imp 2178 4060
all 4061
all 4062
= 177 172
imp 4064 89
all 4065
imp 4066 89
imp 2262 1176
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 488
imp 4076 89
imp 4077 89
imp 233 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 1096 4086
all 4087
imp 4088 89
imp 1092 4089
imp 4090 89
imp 4091 89
imp 192 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
= 628 1229
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 1227 4105
imp 4106 89
imp 4107 1176
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 488
imp 4116 89
imp 4117 89
imp 233 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 1096 4126
all 4127
imp 4128 89
imp 1221 4129
imp 4130 89
imp 4131 89
imp 192 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
+ 1 251
= 5 4141
imp 4140 4142
imp 4100 4143
imp 4067 4144
imp 4063 4145
imp 2220 4146
imp 2174 4147
all 4148
all 4149
imp 1034 2486
imp 2414 4151
all 4152
all 4153
= 177 266
imp 4155 89
all 4156
imp 4157 89
imp 2505 1176
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 488
imp 4167 89
imp 4168 89
imp 233 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 1096 4177
all 4178
imp 4179 89
imp 1092 4180
imp 4181 89
imp 4182 89
imp 192 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
+ 1 362
= 5 4192
imp 1269 4193
imp 4191 4194
imp 4158 4195
imp 4154 4196
imp 2456 4197
imp 2410 4198
all 4199
all 4200
all 4201
= 621 967
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 965 4207
imp 4208 89
imp 4209 2703
imp 2665 4210
all 4211
all 4212
imp 1034 2730
imp 2665 4214
all 4215
all 4216
= 177 621
imp 4218 89
all 4219
imp 4220 89
= 898 1104
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 1102 4226
imp 4227 89
imp 4228 1176
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 488
imp 4237 89
imp 4238 89
imp 233 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 1096 4247
all 4248
imp 4249 89
imp 1092 4250
imp 4251 89
imp 4252 89
imp 192 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
+ 1 172
= 5 4262
imp 1269 4263
imp 4261 4264
imp 4221 4265
imp 4217 4266
imp 4213 4267
imp 2661 4268
all 4269
all 4270
all 4271
all 4272
imp 974 2895
imp 1327 4274
all 4275
all 4276
imp 1034 2922
imp 1327 4278
all 4279
all 4280
= 177 628
imp 4282 89
all 4283
imp 4284 89
+ 1 266
= 5 4286
imp 1269 4287
imp 1209 4288
imp 4285 4289
imp 4281 4290
imp 4277 4291
imp 2865 4292
all 4293
all 4294
all 4295
all 4296
all 4297
imp 3041 949
imp 3030 4299
imp 2981 4300
all 4301
all 4302
all 4303
imp 974 3073
imp 286 4305
all 4306
all 4307
imp 1034 3100
imp 286 4309
all 4310
all 4311
= 177 326
imp 4313 89
all 4314
imp 4315 89
imp 4316 1273
imp 4312 4317
imp 4308 4318
imp 4304 4319
all 4320
all 4321
all 4322
all 4323
all 4324
all 4325
imp 3179 949
imp 3168 4327
imp 849 4328
all 4329
all 4330
all 4331
imp 974 3208
imp 959 4333
all 4334
all 4335
imp 1034 3235
imp 959 4337
all 4338
all 4339
imp 4340 1274
imp 4336 4341
imp 4332 4342
all 4343
all 4344
all 4345
all 4346
all 4347
all 4348
all 4349
= 2988 906
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 904 4355
imp 4356 89
imp 4357 461
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 488
imp 4366 89
imp 4367 89
imp 233 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 217 4376
all 4377
imp 4378 89
imp 525 4379
imp 4380 89
imp 4381 89
imp 192 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 949
imp 3300 4391
imp 849 4392
all 4393
all 4394
all 4395
= 1449 997
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 995 4401
imp 4402 89
imp 4403 650
imp 4404 89
imp 4405 89
imp 3332 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 974 4414
imp 959 4415
all 4416
all 4417
= 1449 1039
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 1038 4423
imp 4424 89
imp 4425 3359
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 1034 4433
imp 959 4434
all 4435
all 4436
imp 4437 1274
imp 4418 4438
imp 4396 4439
all 4440
all 4441
all 4442
all 4443
all 4444
all 4445
all 4446
all 4447
imp 3431 950
imp 849 4449
all 4450
all 4451
all 4452
imp 3492 1007
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 974 4461
imp 959 4462
all 4463
all 4464
imp 1046 3536
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 1034 4473
imp 959 4474
all 4475
all 4476
imp 4477 1274
imp 4465 4478
imp 4453 4479
all 4480
all 4481
all 4482
all 4483
all 4484
all 4485
all 4486
all 4487
all 4488
= 3567 857
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 855 4494
imp 4495 89
imp 4496 461
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 488
imp 4505 89
imp 4506 89
imp 233 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 217 4515
all 4516
imp 4517 89
imp 212 4518
imp 4519 89
imp 4520 89
imp 192 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 950
imp 849 4530
all 4531
all 4532
all 4533
= 2599 982
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 980 4539
imp 4540 89
imp 4541 1007
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 974 4549
imp 959 4550
all 4551
all 4552
= 2599 1051
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 1050 4558
imp 4559 89
imp 4560 650
imp 4561 89
imp 4562 89
imp 1046 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 1034 4571
imp 959 4572
all 4573
all 4574
imp 4575 1274
imp 4553 4576
imp 4534 4577
all 4578
all 4579
all 4580
all 4581
all 4582
all 4583
all 4584
all 4585
all 4586
all 4587
mp 1289 1433 1433
spec 1288 172 4589
spec 4588 362 4590
spec 4489 251 4591
spec 4448 595 4592
spec 4350 264 4593
spec 4326 672 4594
spec 4298 213 4595
spec 4273 196 4596
spec 4202 193 4597
spec 4150 102 4598
spec 4052 5 4599
spec 3995 1 4600
mp 584 4601 1433
mp 665 4602 1433
mp 720 4603 1433
= 8 251
imp 4605 89
all 4606
imp 4607 89
subst 4608 17 51 1433 1433
mp 3939 4604 4609
* 218 5
s 4611
= 325 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 196
= 17 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
s 264
+ 4626 1
= 4627 196
imp 4628 89
all 4629
imp 4630 89
imp 4631 140
= 259 264
imp 4633 89
all 4634
imp 4635 89
= 265 362
imp 2665 321
all 4638
all 4639
s 621
* 4641 5
s 4642
= 325 4643
imp 4644 89
all 4645
imp 4646 89
* 1 4643
+ 4648 196
= 17 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4647 4654
imp 4655 89
imp 4656 89
imp 4640 4657
imp 4658 89
imp 4659 89
imp 281 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 435
imp 4669 89
imp 4670 89
imp 4637 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4636 4685
imp 4686 89
imp 4632 4687
imp 4688 89
imp 4689 458
imp 4690 89
imp 4691 89
imp 1624 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 488
imp 4701 89
imp 4702 89
imp 233 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 3821 4711
all 4712
imp 4713 89
imp 4625 4714
imp 4715 89
imp 4716 89
imp 192 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
subst 4725 17 51 1433 1433
mp 3935 4610 4726
= 195 4612
imp 4728 89
all 4729
imp 4730 89
+ 4617 193
= 17 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4731 4737
imp 4738 89
imp 1111 4692
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 488
imp 4748 89
imp 4749 89
imp 233 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 3821 4758
all 4759
imp 4760 89
imp 4739 4761
imp 4762 89
imp 4763 89
imp 192 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
subst 4772 17 51 1433 1433
mp 3902 4727 4773
intro 4774
mp 1427 1433 4775
mp 1429 4776 1437
intro 4777
mp 1432 1433 4778
intro 4779
mp 1428 3869 4780
intro 4781
dne 4782
mp 1432 1433 4783
intro 4784
= 0 51
= 177 51
imp 4787 89
all 4788
imp 4789 89
imp 3850 3846
spec 138 0 1433
spec 4791 51 4792
spec 1294 0 1433
mp 4790 4793 4794
= 1 102
refl 17
law 4797
subst 4796 17 0 1433 4798
subst 3845 17 51 1433 4799
mp 4786 4795 4800
intro 4801
dne 4802
intro 4803
mp 1427 1433 4804
= 1 5
= 177 196
imp 4807 89
all 4808
imp 4809 89
imp 4810 140
= 259 0
imp 4812 89
all 4813
imp 4814 89
= 265 0
= 118 0
imp 4817 89
all 4818
imp 4819 89
imp 4820 321
all 4821
all 4822
= 325 179
imp 4824 89
all 4825
imp 4826 89
+ 184 196
= 17 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 4835 89
imp 4823 4836
imp 4837 89
imp 4838 89
imp 281 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 435
imp 4848 89
imp 4849 89
imp 4816 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4815 4864
imp 4865 89
imp 4811 4866
imp 4867 89
imp 4868 458
imp 4869 89
imp 4870 89
imp 791 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 488
imp 4880 89
imp 4881 89
imp 233 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 1311 4890
all 4891
imp 4892 89
imp 1307 4893
imp 4894 89
imp 4895 89
imp 192 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 1111 4871
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 488
imp 4913 89
imp 4914 89
imp 233 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 1311 4923
all 4924
imp 4925 89
imp 1307 4926
imp 4927 89
imp 4928 89
imp 192 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 140
imp 743 1382
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 488
imp 4947 89
imp 4948 89
imp 233 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 1311 4957
all 4958
imp 4959 89
imp 1307 4960
imp 4961 89
imp 4962 89
imp 192 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 140
all 4972
imp 4107 1382
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 488
imp 4982 89
imp 4983 89
imp 233 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 1311 4992
all 4993
imp 4994 89
imp 1307 4995
imp 4996 89
imp 4997 89
imp 192 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 140
all 5007
all 5008
mp 1420 1433 1433
spec 1419 193 5010
spec 5009 102 5011
spec 4973 0 5012
spec 4938 1 5013
subst 4772 17 0 1433 1433
mp 4904 5014 5015
refl 1
law 5017
subst 4806 1 0 5016 5018
= 195 179
imp 5020 89
all 5021
imp 5022 89
+ 184 193
= 17 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5023 5029
imp 5030 89
imp 743 4871
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 488
imp 5040 89
imp 5041 89
imp 233 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 1311 5050
all 5051
imp 5052 89
imp 5031 5053
imp 5054 89
imp 5055 89
imp 192 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 1624 4871
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 488
imp 5073 89
imp 5074 89
imp 233 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 1311 5083
all 5084
imp 5085 89
imp 1307 5086
imp 5087 89
imp 5088 89
imp 192 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 140
imp 1944 1382
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 488
imp 5107 89
imp 5108 89
imp 233 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 1311 5117
all 5118
imp 5119 89
imp 1307 5120
imp 5121 89
imp 5122 89
imp 192 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 140
all 5132
= 611 1229
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 1227 5138
imp 5139 89
imp 5140 1382
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 488
imp 5149 89
imp 5150 89
imp 233 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 1311 5159
all 5160
imp 5161 89
imp 1307 5162
imp 5163 89
imp 5164 89
imp 192 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 140
all 5174
all 5175
spec 1419 213 5010
spec 5176 196 5177
spec 5133 0 5178
spec 5098 5 5179
subst 4725 17 0 1433 1433
mp 5064 5180 5181
subst 645 0 1 5019 5182
intro 5183
mp 1429 4805 5184
intro 5185
mp 1432 1433 5186
intro 5187
mp 1423 4785 5188
intro 5189
dne 5190
intro 5191
intro 5192
intro 5193
gen 5194
gen 5195
gen 5196
intro 5197
intro 5198
intro 5199
gen 5200
gen 5201
gen 5202
gen 5203
gen 5204
gen 5205
gen 5206
gen 5207
gen 5208
gen 5209
intro 5210
intro 5211
intro 5212
intro 5213
intro 1433
mp 1421 5214 5215
intro 5216
imp 92 1294
spec 124 0 1433
spec 5218 1 5219
spec 92 1 1433
mp 92 5220 5221
gen 5222
mp 1295 5217 5223
intro 5224
mp 1290 5225 5215
intro 5226
mp 845 5227 5215
intro 5228
imp 4806 89
spec 159 1 1433
spec 158 5 5231
imp 111 89
= 8 102
imp 5234 89
all 5235
imp 5236 89
imp 5233 5237
spec 155 5 1433
spec 5238 1 5239
mp 149 5240 1433
mp 153 5232 5241
imp 645 111
spec 100 5 1433
spec 5243 1 5244
subst 4806 1 5 1433 5018
mp 94 5245 5246
mp 98 1433 5247
intro 5248
mp 5230 5242 5249
intro 5250
gen 5251
gen 5252
mp 171 5229 5253
intro 5254
= 118 17
imp 5256 89
all 5257
imp 5258 89
spec 130 5 1433
= 398 17
imp 5261 89
all 5262
imp 5263 89
= 398 5
imp 5265 89
all 5266
imp 5267 89
imp 98 5268
imp 5264 5269
= 195 17
imp 5271 89
all 5272
imp 5273 89
= 195 5
imp 5275 89
all 5276
imp 5277 89
imp 98 5278
imp 5274 5279
all 5280
spec 115 6 1433
spec 5281 1 5282
spec 5270 5 5283
imp 645 89
imp 5285 5268
imp 111 5286
spec 159 5 1433
spec 5287 1 5288
mp 98 5289 1433
mp 136 5290 1433
mp 135 5284 5291
mp 153 5292 1433
mp 5259 5260 5293
intro 5294
dne 5295
intro 5296
intro 5297
gen 5298
gen 5299
mp 164 5255 5300
intro 5301
spec 147 1 1433
mp 141 5303 1433
= 195 102
imp 5305 89
all 5306
imp 5307 89
spec 5306 1 1433
+ 194 5
= 5310 1
+ 102 5
+ 193 17
= 1 5313
refl 5312
law 5315
subst 5314 5312 17 1433 5316
subst 4796 17 5312 5317 4798
= 5310 1589
= 1 17
refl 5
law 5321
subst 5320 5 142 1433 5322
+ 1 102
+ 51 5324
+ 102 142
+ 193 6
= 1 5327
= 5327 1
+ 102 177
+ 51 5
+ 193 5331
= 5332 1
+ 51 103
+ 193 5
+ 51 5335
= 5336 177
+ 1 193
= 1589 5338
spec 15 102 1433
spec 5339 1 5340
refl 5334
law 5342
subst 5337 103 5324 5341 5343
+ 193 177
+ 51 1589
= 5345 5346
+ 196 8
+ 5 259
= 5348 5349
all 5350
spec 34 102 1433
spec 5351 51 5352
spec 5347 1 5353
subst 5333 5334 5325 5344 5354
= 5327 1589
= 6 1
+ 1 51
spec 15 1 1433
spec 14 51 5359
+ 5 51
= 1 5361
= 5361 1
+ 1 0
s 5364
+ 5 0
s 5366
= 5367 142
add0 1
law 5369
refl 5365
law 5371
subst 5368 5364 1 5370 5372
addS 1 0
law 5374
subst 5363 5365 142 5373 5375
refl 5358
law 5377
subst 5362 5358 142 5376 5378
subst 5357 5358 177 5360 5379
refl 5326
law 5381
subst 5356 142 177 5380 5382
subst 5329 5330 5325 5355 5383
subst 5328 5326 5325 5384 5382
+ 51 102
+ 5386 1
+ 51 193
+ 5388 5
= 5389 1
+ 5388 1
= 5391 5346
+ 5331 1
+ 51 8
= 5393 5394
all 5395
spec 23 51 1433
spec 5396 102 5397
spec 5392 1 5398
subst 5390 5334 5325 5344 5399
= 5310 13
= 194 1
+ 102 51
spec 5339 51 5340
+ 193 51
= 1 5405
= 5405 1
+ 102 0
s 5408
+ 193 0
s 5410
= 5411 142
add0 102
law 5413
refl 5409
law 5415
subst 5412 5408 102 5414 5416
addS 102 0
law 5418
subst 5407 5409 218 5417 5419
refl 5403
law 5421
subst 5406 5403 218 5420 5422
subst 5402 5403 5386 5404 5423
refl 398
law 5425
subst 5401 218 5386 5424 5426
subst 5311 5387 5325 5400 5427
subst 5311 5325 5326 5385 5428
subst 5319 142 5 5323 5429
subst 5311 5312 17 5318 5430
mp 5261 5309 5431
intro 5432
mp 5308 1433 5433
intro 5434
gen 5435
mp 145 5304 5436
intro 5437
dne 5438
mp 5264 1433 5439
intro 5440
= 102 103
subst 4806 1 0 1433 5018
= 1 5408
+ 17 0
add0 17
law 5446
refl 5445
law 5448
subst 5444 5445 17 5447 5449
subst 5442 0 1 5443 5450
subst 3833 25 5 1433 5451
mp 37 1433 5452
intro 5453
dne 5454
mp 5264 1433 5455
intro 5456
mp 141 5441 5457
intro 5458
dne 5459
mp 5264 1433 5460
intro 5461
gen 5462
mp 97 1433 5463
intro 5464
dne 5465
intro 5466
intro 5467
gen 5468
gen 5469
mp 160 5302 5470
intro 5471
imp 135 89
= 8 117
imp 5474 89
all 5475
imp 5476 89
imp 5473 5477
all 5478
imp 155 5479
all 5480
imp 92 89
= 8 0
imp 5483 89
all 5484
imp 5485 89
imp 5482 5486
all 5487
ind 155
mp 92 1433 5221
intro 5490
dne 5491
intro 5492
gen 5493
mp 5488 5489 5494
= 25 218
imp 5496 89
all 5497
imp 5498 89
= 8 194
imp 5500 89
all 5501
imp 5502 89
spec 124 1 1433
spec 123 17 5504
imp 3817 3832
spec 5506 1 1433
= 195 6
imp 5508 89
all 5509
imp 5510 89
imp 3816 5511
spec 124 17 1433
spec 5512 1 5513
mp 111 5514 1433
subst 5278 142 5 5323 5515
mp 5264 1433 5516
intro 5517
mp 5233 5507 5518
mp 5237 5505 5519
subst 5503 142 5 5323 5520
mp 5499 1433 5521
intro 5522
gen 5523
mp 145 5304 5524
intro 5525
dne 5526
mp 5477 1433 5527
intro 5528
= 8 218
imp 5530 89
all 5531
imp 5532 89
spec 92 6 1433
subst 5533 0 1 5443 5534
mp 5477 1433 5535
intro 5536
mp 141 5529 5537
intro 5538
dne 5539
intro 5540
gen 5541
intro 5542
gen 5543
mp 5481 5495 5544
mp 156 5472 5545
intro 5546
= 142 0
imp 5548 89
= 6 142
imp 5550 89
all 5551
imp 5552 89
imp 5549 5553
imp 147 5554
all 5555
= 0 0
imp 5557 89
= 0 142
imp 5559 89
all 5560
imp 5561 89
imp 5558 5562
ind 147
mp 5557 1433 3858
intro 5565
dne 5566
intro 5567
mp 5563 5564 5568
= 142 142
spec 5551 1 1433
refl 142
law 5572
mp 5570 5571 5573
intro 5574
intro 5575
intro 5576
gen 5577
mp 5556 5569 5578
mp 148 5547 5579
intro 5580
mp 135 5284 1433
spec 100 1 1433
spec 99 5 5583
subst 5320 5 1 1433 5322
mp 4806 5584 5585
mp 153 5582 5586
mp 5259 5260 5587
intro 5588
intro 5589
gen 5590
gen 5591
mp 139 5581 5592
intro 5593
nz 1
law 5595
+ 5 142
= 5597 5366
+ 1 6
= 5599 5364
= 6 0
imp 5600 5601
+ 1 117
= 5603 13
= 117 5
imp 5604 5605
all 5606
spec 46 142 1433
spec 5607 0 5608
spec 5602 5 5609
+ 17 6
= 5611 1
+ 117 5
= 5613 1
= 1 5445
add0 5
law 5616
refl 5366
law 5618
subst 5615 5366 5 5617 5619
subst 5614 5 5366 5620 1433
+ 51 13
= 1 5613
+ 51 17
+ 5624 5
= 5625 1
+ 51 18
= 5627 177
= 25 42
spec 15 5 1433
spec 5629 1 5630
refl 5394
law 5632
subst 5628 8 13 5631 5633
+ 5624 1
+ 51 25
= 5635 5636
spec 5396 5 5397
spec 5637 1 5638
subst 5626 5394 5622 5634 5639
= 5613 13
= 117 1
spec 5629 51 5630
+ 17 51
= 1 5644
= 5644 1
s 5445
= 5647 142
refl 5367
law 5649
subst 5648 5366 5 5617 5650
addS 5 0
law 5652
subst 5646 5367 6 5651 5653
refl 5361
law 5655
subst 5645 5361 6 5654 5656
subst 5642 5361 5331 5643 5657
refl 7
law 5659
subst 5641 6 5331 5658 5660
subst 5614 5393 5622 5640 5661
subst 5623 7 5622 5662 5660
+ 5 177
+ 17 5331
= 5665 1
+ 17 177
= 5667 5636
+ 102 8
+ 5 103
= 5669 5670
all 5671
spec 34 5 1433
spec 5672 51 5673
spec 5668 1 5674
subst 5666 5394 5622 5634 5675
= 5611 25
refl 5597
law 5678
subst 5677 142 177 5380 5679
subst 5612 5664 5622 5676 5680
subst 5612 5622 7 5663 5681
subst 5612 7 5366 5621 5682
mp 5598 5610 5683
mp 5548 5596 5684
mp 89 1433 5685
intro 5686
gen 5687
mp 128 1433 5688
intro 5689
dne 5690
intro 5691
gen 5692
mp 131 5594 5693
intro 5694
= 398 117
imp 5696 89
all 5697
imp 5698 89
spec 5697 1 1433
+ 218 5
= 5701 142
= 1 5312
refl 25
law 5704
subst 5703 25 5 1433 5705
subst 5320 5 25 5706 5322
= 5701 1
+ 51 42
s 25
s 5312
= 1 5711
= 5711 1
+ 42 51
+ 5 102
+ 5715 51
= 5716 1
+ 1 5624
= 5664 5394
spec 34 1 1433
spec 33 51 5720
spec 5719 17 5721
+ 1 5644
+ 5 5403
= 5724 8
= 103 5324
spec 15 17 1433
spec 5726 51 5727
refl 5723
law 5729
subst 5725 5644 5624 5728 5730
+ 5715 1
= 5732 5670
spec 23 1 1433
spec 22 17 5734
spec 5733 51 5735
subst 5717 5723 5718 5731 5736
subst 5717 5718 5709 5722 5737
s 42
= 1 5716
+ 42 0
s 5741
+ 5715 0
s 5743
= 5744 142
add0 42
law 5746
refl 5742
law 5748
subst 5745 5741 42 5747 5749
addS 42 0
law 5751
subst 5717 5742 5739 5750 5752
refl 5714
law 5754
subst 5740 5714 5739 5753 5755
= 5711 142
spec 5726 1 5727
refl 5710
law 5759
subst 5757 25 42 5758 5760
subst 5713 5739 5714 5756 5761
subst 5713 5714 5709 5738 5762
subst 5712 5710 5709 5763 5760
+ 5386 5
= 5765 1
+ 51 5312
= 5767 177
refl 5636
law 5769
subst 5768 25 42 5758 5770
= 5387 5334
spec 5396 17 5397
spec 5772 1 5773
subst 5766 5636 5709 5771 5774
= 5701 13
= 218 1
= 1 5403
= 5403 1
= 5409 142
refl 5647
law 5781
subst 5780 5445 17 5447 5782
addS 17 0
law 5784
subst 5779 5647 117 5783 5785
refl 5644
law 5787
subst 5778 5644 117 5786 5788
subst 5777 5644 5624 5728 5789
refl 118
law 5791
subst 5776 117 5624 5790 5792
subst 5708 5635 5709 5775 5793
subst 5708 5709 5710 5764 5794
subst 5702 25 5 5707 5795
mp 119 5700 5796
intro 5797
mp 5699 1433 5798
intro 5799
gen 5800
mp 97 1433 5801
intro 5802
dne 5803
intro 5804
gen 5805
gen 5806
mp 125 5695 5807
intro 5808
= 1589 17
imp 5810 89
all 5811
imp 5812 89
= 259 102
imp 5814 89
all 5815
imp 5816 89
+ 193 8
= 5818 17
spec 5815 8 1433
+ 196 18
= 5821 1
= 1 5335
refl 103
law 5824
subst 5823 103 17 1433 5825
subst 4796 17 103 5826 4798
= 5821 13
= 1 193
+ 196 17
= 1 5830
refl 5335
law 5832
subst 5831 5335 102 1433 5833
refl 102
law 5835
subst 5829 102 5335 5834 5836
+ 5 193
+ 1 5838
+ 5335 1
+ 5830 5
= 1 5841
= 5841 1
+ 5838 1
+ 17 196
+ 5845 5
= 5846 1
+ 5 5338
spec 5672 1 5673
spec 32 193 5849
+ 5 1589
+ 196 5
+ 17 5852
= 5853 25
+ 1 196
= 259 5855
spec 15 193 1433
spec 5856 1 5857
refl 5851
law 5859
subst 5854 1589 5338 5858 5860
+ 5845 1
+ 17 259
= 5862 5863
+ 5312 1
= 5865 5669
all 5866
spec 23 5 1433
spec 5867 193 5868
spec 5864 1 5869
subst 5847 5851 5848 5861 5870
subst 5847 5848 5839 5850 5871
= 5841 13
spec 5856 5 5857
refl 5840
law 5875
subst 5873 5335 5838 5874 5876
subst 5843 5844 5839 5872 5877
subst 5842 5840 5839 5878 5876
+ 193 13
+ 5 17
+ 196 5881
= 5882 1
+ 1 5335
+ 5 5830
= 5885 8
refl 5884
law 5887
subst 5886 5335 5838 5874 5888
+ 213 8
+ 213 1
+ 5 5891
= 5890 5892
all 5893
spec 34 193 1433
spec 5894 1 5895
spec 5350 5 5896
subst 5883 5884 5839 5889 5897
= 5821 259
refl 5818
law 5900
subst 5899 8 13 5631 5901
subst 5822 5880 5839 5898 5902
subst 5822 5839 5840 5879 5903
subst 5828 5335 102 5837 5904
subst 5822 103 17 5827 5905
mp 5819 5820 5906
intro 5907
mp 5817 1433 5908
intro 5909
gen 5910
mp 106 1433 5911
intro 5912
dne 5913
mp 5813 1433 5914
intro 5915
gen 5916
mp 106 1433 5917
intro 5918
dne 5919
intro 5920
intro 5921
gen 5922
gen 5923
gen 5924
mp 116 5809 5925
intro 5926
= 5366 1
spec 96 0 1433
= 5445 1
subst 5930 5 1 1433 5617
mp 5928 5929 5931
intro 5932
intro 5933
gen 5934
gen 5935
mp 101 5927 5936
intro 5937
spec 90 1 1433
spec 3 1 1433
mp 3 5939 5940
intro 5941
gen 5942
mp 93 5938 5943
intro 5944
* 69 142
* 5 142
* 17 5947
= 5946 5948
imp 84 5949
all 5950
* 59 0
* 1 0
* 5 5953
= 5952 5954
ind 84
* 69 0
= 5957 1
* 5 0
* 17 0
= 5960 70
= 1 5959
mul0 1
law 5963
refl 5953
law 5965
subst 5962 5953 0 5964 5966
refl 5959
law 5968
subst 5961 0 5953 5967 5969
= 1 5960
mul0 5
law 5972
subst 5971 5959 0 5973 5969
subst 3845 5959 5954 5970 5974
mul0 59
law 5976
subst 5958 0 5954 5975 5977
mp 5955 5956 5978
* 102 17
* 5980 6
= 5981 1
+ 82 69
* 5980 5
+ 5984 5980
= 5985 1
+ 83 69
* 102 69
+ 5988 5980
= 5989 1
+ 59 5
* 17 5991
+ 69 17
* 102 5993
* 102 1
= 5994 5995
* 17 6
= 1 5997
mulS 5 1
law 5999
refl 5947
law 6001
subst 5998 5947 5991 6000 6002
refl 5992
law 6004
subst 5996 5991 5947 6003 6005
= 1 5994
+ 69 1
* 102 6008
+ 5988 5995
= 6009 6010
* 193 8
* 193 5
* 193 1
+ 6013 6014
= 6012 6015
all 6016
spec 74 17 1433
spec 6017 59 6018
spec 6011 5 6019
subst 6007 5992 5987 6020 6005
subst 5990 5992 5948 6006 6021
+ 1 5980
= 5985 6023
refl 5983
law 6025
subst 6024 82 83 1433 6026
subst 5986 5987 5948 6022 6027
mulS 69 1
law 6029
subst 5982 5983 5948 6028 6030
intro 6031
gen 6032
mp 5951 5979 6033
gen 6034
gen 6035
mp 87 5945 6036
intro 6037
+ 102 17
* 6039 5
= 6040 1
* 1 18
* 5 6039
= 6043 1
* 1 17
+ 6045 64
* 5 102
* 5 17
+ 6047 6048
= 6049 1
+ 70 64
* 102 5
+ 6052 6048
+ 6052 1
= 6053 6054
spec 66 1 1433
spec 65 5 6056
refl 6051
law 6058
subst 6055 64 59 6057 6059
+ 1 6048
= 6049 6061
spec 65 17 6056
refl 6046
law 6064
subst 6062 6045 70 6063 6065
subst 6050 6051 77 6060 6066
* 5 103
+ 6047 59
= 6068 6069
spec 74 1 1433
spec 73 17 6071
spec 6070 5 6072
subst 6044 6046 77 6067 6073
* 6039 1
* 1 6039
= 6075 6076
spec 66 18 1433
spec 6077 1 6078
subst 6041 6042 77 6074 6079
gen 6080
gen 6081
gen 6082
mp 81 6038 6083
intro 6084
* 17 5597
* 17 142
+ 69 6087
= 6086 6088
imp 72 6089
all 6090
* 5 5364
+ 59 5959
= 6092 6093
ind 72
* 17 5366
= 6096 1
= 69 1
+ 59 0
+ 69 0
= 6100 6008
refl 6099
law 6102
subst 6101 0 5959 5974 6103
= 1 6100
add0 59
law 6106
subst 6105 6099 59 6107 6103
subst 6098 6099 6093 6104 6108
= 6096 70
refl 6092
law 6111
subst 6110 5364 1 5370 6112
subst 6097 59 6093 6109 6113
mp 6094 6095 6114
* 102 5611
= 6116 1
* 17 9
* 102 470
= 6119 1
+ 68 17
* 102 18
+ 6122 102
= 6123 1
+ 71 17
+ 5980 6052
+ 6126 102
= 6127 1
+ 70 17
+ 69 6129
+ 6052 102
+ 5980 6131
+ 5980 1
= 6132 6133
* 102 6
= 1 6135
mulS 17 1
law 6137
refl 6087
law 6139
subst 6136 6087 6129 6138 6140
refl 6130
law 6142
subst 6134 6129 6087 6141 6143
+ 6126 1
+ 5980 6054
= 6145 6146
* 193 102
+ 6148 5
+ 6149 1
+ 6148 8
= 6150 6151
all 6152
spec 23 69 1433
spec 6153 70 6154
spec 6147 17 6155
subst 6128 6130 6088 6144 6156
= 6123 5324
refl 6121
law 6159
subst 6158 68 71 1433 6160
subst 6124 6125 6088 6157 6161
mulS 17 8
law 6163
subst 6120 6121 6088 6162 6164
= 6116 5995
addS 5 1
law 6167
refl 6086
law 6169
subst 6166 5597 9 6168 6170
subst 6117 6118 6088 6165 6171
intro 6172
gen 6173
mp 6091 6115 6174
gen 6175
gen 6176
mp 75 6085 6177
intro 6178
* 142 5
= 5947 6180
imp 65 6181
all 6182
= 5953 48
ind 65
= 5959 1
* 0 5
= 1 6187
spec 49 1 1433
refl 48
law 6190
subst 6188 48 0 6189 6191
subst 6186 0 48 6192 5964
mp 6184 6185 6193
= 5997 1
= 5993 1
+ 64 5
* 6 17
= 1 6198
spec 62 1 1433
spec 61 5 6200
refl 6180
law 6202
subst 6199 6180 6197 6201 6203
= 5993 42
refl 5991
law 6206
subst 6205 59 64 1433 6207
subst 6196 6197 6180 6204 6208
subst 6195 5991 6180 6209 6000
intro 6210
gen 6211
mp 6183 6194 6212
gen 6213
mp 67 6179 6214
intro 6215
* 6 142
+ 5947 142
= 6217 6218
imp 61 6219
all 6220
* 142 0
+ 5953 0
= 6222 6223
ind 61
* 6 0
= 6226 1
+ 5959 0
= 1 6228
add0 5953
law 6230
refl 6223
law 6232
subst 6229 6223 5953 6231 6233
subst 3845 5953 6223 6234 5967
mul0 142
law 6236
subst 6227 0 6223 6235 6237
mp 6224 6225 6238
* 117 6
= 6240 1
+ 58 6
+ 302 117
= 6243 1
+ 60 6
+ 69 5
+ 6246 117
= 6247 1
+ 60 5
s 6249
+ 6246 17
s 6251
= 6252 1
+ 5991 1
s 6254
+ 5993 5
s 6256
= 6257 1
+ 5991 142
+ 5993 6
= 6260 5599
refl 6259
law 6262
subst 6261 5991 5947 6003 6263
= 1 6260
addS 5991 1
law 6266
subst 6265 6259 6255 6267 6263
subst 6258 6259 6218 6264 6268
= 6252 142
+ 6246 1
+ 6008 5
= 6271 6272
+ 5980 5
+ 6274 1
+ 6133 5
= 6275 6276
all 6277
spec 29 59 1433
spec 6278 1 6279
spec 6273 5 6280
refl 6250
law 6282
subst 6270 6249 6254 6281 6283
subst 6253 6255 6218 6269 6284
addS 60 5
law 6286
subst 6248 6250 6218 6285 6287
= 6243 5603
refl 6242
law 6290
subst 6289 58 60 1433 6291
subst 6244 6245 6218 6288 6292
mulS 6 1
law 6294
subst 6241 6242 6218 6293 6295
intro 6296
gen 6297
mp 6221 6239 6298
gen 6299
mp 63 6216 6300
intro 6301
* 51 142
= 6303 142
imp 56 6304
all 6305
* 51 0
= 6307 0
ind 56
mul0 51
law 6310
mp 6308 6309 6311
* 51 6
= 6313 1
+ 55 51
+ 178 51
= 6316 1
+ 55 0
s 6318
+ 178 0
s 6320
= 6321 1
s 55
= 179 142
refl 6323
law 6325
subst 6324 55 1 1433 6326
= 6321 142
add0 55
law 6329
refl 6319
law 6331
subst 6328 6318 55 6330 6332
subst 6322 6323 142 6327 6333
addS 55 0
law 6335
subst 6317 6319 142 6334 6336
mulS 51 1
law 6338
subst 6314 6315 142 6337 6339
intro 6340
gen 6341
mp 6306 6312 6342
mp 57 6302 6343
intro 6344
* 5 51
= 6346 1
+ 5953 1
+ 5959 5
= 6349 1
= 6349 13
refl 6348
law 6352
subst 6351 5953 0 5964 6353
subst 6350 2 1 5940 6354
mulS 1 0
law 6356
subst 6347 6348 1 6355 6357
gen 6358
mp 54 6345 6359
intro 6360
* 0 142
= 6362 0
imp 49 6363
all 6364
* 0 0
= 6366 0
ind 49
mul0 0
law 6369
mp 6367 6368 6370
* 0 6
= 6372 1
+ 48 0
+ 6187 0
= 6375 1
add0 48
law 6377
subst 6376 48 0 1433 6378
mulS 0 1
law 6380
subst 6373 6374 0 6379 6381
intro 6382
gen 6383
mp 6365 6371 6384
mp 50 6361 6385
intro 6386
= 103 25
= 102 17
imp 6388 6389
= 1589 8
= 193 5
imp 6391 6392
all 6393
spec 40 17 1433
spec 6394 5 6395
spec 6390 1 6396
= 5312 1
= 5715 1
spec 14 5 5359
subst 6399 13 8 6400 1433
subst 6398 42 8 6401 5758
mp 36 6397 6402
intro 6403
gen 6404
gen 6405
gen 6406
mp 47 6387 6407
intro 6408
+ 17 142
= 6410 5597
imp 6411 37
imp 38 6412
all 6413
= 5366 5364
imp 6415 94
ind 38
subst 5930 5364 1 5370 1433
subst 645 5366 1 6418 5620
intro 6419
mp 6416 6417 6420
= 5710 9
inj 25 8
law 6423
+ 102 6
= 6425 1
subst 6426 5597 9 6168 1433
= 1 6425
addS 17 1
law 6429
refl 6410
law 6431
subst 6428 6410 5710 6430 6432
subst 5713 6410 9 6427 6433
mp 6422 6424 6434
mp 36 1433 6435
intro 6436
intro 6437
gen 6438
mp 6414 6421 6439
gen 6440
gen 6441
mp 41 6409 6442
intro 6443
+ 102 18
= 6445 1
+ 6039 5
= 6447 1
+ 5881 1
+ 17 102
+ 6450 1
+ 17 103
= 6451 6452
spec 5867 17 5868
spec 6453 1 6454
= 6447 13
spec 5726 5 5727
refl 19
law 6458
subst 6456 18 5881 6457 6459
subst 6448 6449 31 6455 6460
= 1 6447
+ 6039 1
+ 102 25
= 6463 6464
= 5840 5818
all 6466
spec 23 17 1433
spec 6467 5 6468
spec 6465 1 6469
subst 6462 19 20 6470 6459
subst 6446 19 31 6461 6471
gen 6472
gen 6473
gen 6474
mp 35 6444 6475
intro 6476
+ 17 13
+ 5312 17
= 1 6479
spec 6467 1 6468
spec 5866 5 6481
refl 26
law 6483
subst 6480 26 6478 6482 6484
= 6445 103
refl 20
law 6487
subst 6486 8 13 5631 6488
subst 6446 6478 26 6485 6489
subst 6448 20 26 6490 6470
gen 6491
gen 6492
gen 6493
mp 30 6477 6494
intro 6495
+ 18 142
+ 17 5597
= 6497 6498
imp 21 6499
all 6500
+ 8 0
+ 5 5364
= 6502 6503
ind 21
+ 18 0
= 6506 1
= 18 25
= 1 5366
refl 5364
law 6510
subst 6509 5364 1 5370 6511
refl 8
law 6513
subst 6508 1 5364 6512 6514
add0 8
law 6516
subst 6507 8 6503 6515 6517
mp 6504 6505 6518
+ 6039 6
= 6520 1
s 19
s 6447
= 6523 1
s 20
s 6445
= 6526 1
+ 17 9
+ 102 470
= 6529 103
= 1 5611
subst 6531 5597 9 6168 5679
refl 6528
law 6533
subst 6530 9 5597 6532 6534
= 1 6529
addS 17 8
law 6537
subst 6536 6528 6525 6538 6534
subst 6527 6528 6498 6535 6539
= 6523 142
refl 6522
law 6542
subst 6541 19 20 1433 6543
subst 6524 6525 6498 6540 6544
addS 18 1
law 6546
subst 6521 6522 6498 6545 6547
intro 6548
gen 6549
mp 6501 6519 6550
gen 6551
gen 6552
mp 24 6496 6553
intro 6554
+ 142 5
= 5597 6556
imp 14 6557
all 6558
= 5364 2
ind 14
+ 0 5
= 1 6562
refl 2
law 6564
subst 6563 2 1 5940 6565
subst 5928 1 2 6566 5370
mp 6560 6561 6567
= 470 1
s 13
+ 6 17
= 1 6571
spec 11 1 1433
spec 10 5 6573
refl 6556
law 6575
subst 6572 6556 6570 6574 6576
= 470 142
refl 9
law 6579
subst 6578 8 13 1433 6580
subst 6569 6570 6556 6577 6581
subst 5612 9 6556 6582 6168
intro 6583
gen 6584
mp 6559 6568 6585
gen 6586
mp 16 6555 6587
intro 6588
+ 6 142
s 5597
= 6590 6591
imp 10 6592
all 6593
+ 142 0
= 6595 5365
ind 10
+ 6 0
= 6598 1
subst 5550 1 5364 6512 5573
add0 142
law 6601
subst 6599 142 5365 6600 6602
mp 6596 6597 6603
+ 117 6
= 6605 1
s 7
s 5613
= 6608 1
s 9
s 470
= 6611 142
refl 6610
law 6613
subst 6612 9 5597 6532 6614
= 6608 142
refl 6607
law 6617
subst 6616 7 9 1433 6618
subst 6609 6610 6591 6615 6619
addS 6 1
law 6621
subst 6606 6607 6591 6620 6622
intro 6623
gen 6624
mp 6594 6604 6625
gen 6626
mp 12 6589 6627
intro 6628
+ 0 142
= 6630 142
imp 3 6631
all 6632
+ 0 0
= 6634 0
ind 3
add0 0
law 6637
mp 6635 6636 6638
+ 0 6
= 6640 1
s 2
s 6562
= 6643 142
refl 6642
law 6645
subst 6644 2 1 1433 6646
addS 0 1
law 6648
subst 6641 6642 142 6647 6649
intro 6650
gen 6651
mp 6633 6639 6652
mp 4 6629 6653"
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
