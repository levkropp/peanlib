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
+ 0 1
v n8
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
s 9
+ 10 1
v n10
= 11 12
imp 13 5
all 14
imp 15 5
v n1
s 17
+ 18 1
* 10 3
s 20
= 19 21
imp 22 5
all 23
imp 24 5
v n9
* 1 21
+ 27 17
= 26 28
imp 29 5
all 30
imp 31 5
imp 32 5
imp 25 33
imp 34 5
s 0
v n15
* 36 37
s 38
= 11 39
imp 40 5
all 41
imp 42 5
v n16
* 1 39
+ 45 9
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
v n13
* 36 54
s 55
= 19 56
imp 57 5
all 58
imp 59 5
v n14
* 1 56
+ 62 17
= 61 63
imp 64 5
all 65
imp 66 5
imp 67 5
imp 60 68
imp 69 5
+ 1 1
= 0 71
imp 72 5
all 73
imp 74 5
= 9 17
imp 75 76
imp 75 5
= 9 1
imp 78 79
imp 80 5
imp 77 81
imp 82 5
imp 83 5
imp 70 84
imp 85 5
imp 86 5
imp 53 87
imp 88 5
imp 89 5
all 90
imp 91 5
imp 92 5
all 93
imp 94 5
imp 35 95
imp 16 96
all 97
all 98
z
s 100
+ 101 1
* 101 17
s 103
= 102 104
imp 105 5
all 106
imp 107 5
* 1 104
+ 109 100
= 9 110
imp 111 5
all 112
imp 113 5
imp 114 5
imp 108 115
imp 116 5
v n5
s 118
+ 119 1
v n6
s 121
* 122 17
s 123
= 120 124
imp 125 5
all 126
imp 127 5
* 1 124
+ 129 118
= 9 130
imp 131 5
all 132
imp 133 5
imp 134 5
imp 128 135
imp 136 5
v n7
= 19 138
imp 139 5
all 140
imp 141 5
v n3
s 143
* 144 0
s 145
= 11 146
imp 147 5
all 148
imp 149 5
* 1 146
+ 151 9
= 118 152
imp 153 5
all 154
imp 155 5
imp 156 5
imp 150 157
imp 158 5
* 119 54
s 160
= 11 161
imp 162 5
all 163
imp 164 5
* 1 161
+ 166 9
= 61 167
imp 168 5
all 169
imp 170 5
imp 171 5
imp 165 172
imp 173 5
v n12
s 175
+ 176 1
= 177 118
imp 178 5
all 179
imp 180 5
= 1 100
imp 181 182
+ 118 1
= 184 175
imp 185 5
all 186
imp 187 5
+ 3 143
= 189 37
s 101
+ 191 1
= 192 104
imp 193 5
all 194
imp 195 5
+ 109 101
= 9 197
imp 198 5
all 199
imp 200 5
imp 201 5
imp 196 202
imp 203 5
v n20
= 11 205
imp 206 5
all 207
imp 208 5
* 10 143
s 210
= 19 211
imp 212 5
all 213
imp 214 5
* 1 211
+ 216 17
= 0 217
imp 218 5
all 219
imp 220 5
imp 221 5
imp 215 222
imp 223 5
* 10 17
s 225
+ 226 1
s 10
* 228 143
s 229
= 227 230
imp 231 5
all 232
imp 233 5
* 1 230
+ 235 225
= 0 236
imp 237 5
all 238
imp 239 5
imp 240 5
imp 234 241
imp 242 5
imp 224 243
imp 209 244
all 245
all 246
v n18
s 248
* 249 17
s 250
= 120 251
imp 252 5
all 253
imp 254 5
* 1 251
+ 256 118
= 9 257
imp 258 5
all 259
imp 260 5
imp 261 5
imp 255 262
imp 263 5
imp 264 5
imp 247 265
imp 266 5
imp 267 5
imp 204 268
imp 269 5
imp 270 5
all 271
imp 272 5
imp 273 5
all 274
imp 275 5
= 11 54
imp 277 5
all 278
imp 279 5
imp 280 244
all 281
all 282
+ 36 1
v n11
s 285
* 286 17
s 287
= 284 288
imp 289 5
all 290
imp 291 5
* 1 288
+ 293 0
= 9 294
imp 295 5
all 296
imp 297 5
imp 298 5
imp 292 299
imp 300 5
imp 301 5
imp 283 302
imp 303 5
imp 304 5
imp 204 305
imp 306 5
imp 307 5
all 308
imp 309 5
imp 310 5
all 311
imp 312 5
= 11 3
imp 314 5
all 315
imp 316 5
imp 317 244
all 318
all 319
+ 144 1
= 321 124
imp 322 5
all 323
imp 324 5
+ 129 143
= 9 326
imp 327 5
all 328
imp 329 5
imp 330 5
imp 325 331
imp 332 5
imp 333 5
imp 320 334
imp 335 5
imp 336 5
imp 204 337
imp 338 5
imp 339 5
all 340
imp 341 5
imp 342 5
all 343
imp 344 5
* 17 1
* 346 0
= 347 9
imp 348 5
imp 345 349
imp 350 5
imp 351 5
imp 313 352
imp 353 5
imp 354 5
imp 276 355
imp 356 5
imp 357 5
imp 190 358
imp 359 5
imp 360 5
all 361
imp 362 5
imp 363 5
all 364
imp 365 5
imp 366 5
all 367
imp 368 5
imp 369 5
all 370
imp 371 5
imp 188 372
imp 373 5
imp 183 374
imp 375 5
= 9 346
imp 377 5
imp 376 378
imp 379 5
imp 380 5
imp 174 381
imp 382 5
imp 383 5
all 384
imp 385 5
imp 386 5
all 387
imp 388 5
+ 9 17
s 390
+ 391 1
s 144
* 393 0
s 394
= 392 395
imp 396 5
all 397
imp 398 5
* 1 395
+ 400 390
= 118 401
imp 402 5
all 403
imp 404 5
imp 405 5
imp 399 406
imp 407 5
imp 408 5
imp 389 409
imp 410 5
imp 411 5
imp 159 412
imp 413 5
imp 414 5
all 415
imp 416 5
imp 417 5
all 418
imp 419 5
imp 142 420
all 421
imp 422 5
imp 137 423
imp 424 5
imp 425 5
imp 117 426
imp 427 5
imp 428 5
all 429
imp 430 5
imp 431 5
all 432
imp 433 5
= 284 124
imp 435 5
all 436
imp 437 5
+ 129 0
= 9 439
imp 440 5
all 441
imp 442 5
imp 443 5
imp 438 444
imp 445 5
s 54
+ 447 1
= 448 121
imp 449 5
all 450
imp 451 5
imp 452 182
+ 121 1
= 454 54
imp 455 5
all 456
imp 457 5
+ 26 143
= 459 44
v n21
= 11 461
imp 462 5
all 463
imp 464 5
imp 465 244
all 466
all 467
v n19
s 469
* 470 17
s 471
= 120 472
imp 473 5
all 474
imp 475 5
* 1 472
+ 477 118
= 9 478
imp 479 5
all 480
imp 481 5
imp 482 5
imp 476 483
imp 484 5
imp 485 5
imp 468 486
imp 487 5
imp 488 5
imp 204 489
imp 490 5
imp 491 5
all 492
imp 493 5
imp 494 5
all 495
imp 496 5
= 11 61
imp 498 5
all 499
imp 500 5
imp 501 244
all 502
all 503
* 176 17
s 505
= 284 506
imp 507 5
all 508
imp 509 5
* 1 506
+ 511 0
= 9 512
imp 513 5
all 514
imp 515 5
imp 516 5
imp 510 517
imp 518 5
imp 519 5
imp 504 520
imp 521 5
imp 522 5
imp 204 523
imp 524 5
imp 525 5
all 526
imp 527 5
imp 528 5
all 529
imp 530 5
imp 531 352
imp 532 5
imp 533 5
imp 497 534
imp 535 5
imp 536 5
imp 460 537
imp 538 5
imp 539 5
all 540
imp 541 5
imp 542 5
all 543
imp 544 5
imp 545 5
all 546
imp 547 5
imp 548 5
all 549
imp 550 5
imp 458 551
imp 552 5
imp 453 553
imp 554 5
= 121 71
imp 556 5
all 557
imp 558 5
imp 559 79
imp 559 5
= 9 100
imp 561 562
imp 563 5
imp 560 564
imp 565 5
imp 566 5
imp 555 567
imp 568 5
imp 569 5
all 570
imp 571 5
* 119 248
s 573
= 19 574
imp 575 5
all 576
imp 577 5
* 1 574
+ 579 17
= 469 580
imp 581 5
all 582
imp 583 5
imp 584 5
imp 578 585
imp 586 5
imp 587 378
imp 588 5
imp 589 5
imp 572 590
imp 591 5
imp 592 5
all 593
imp 594 5
imp 595 5
all 596
imp 597 5
imp 598 409
imp 599 5
imp 600 5
imp 159 601
imp 602 5
imp 603 5
all 604
imp 605 5
imp 606 5
all 607
imp 608 5
imp 142 609
all 610
imp 611 5
imp 446 612
imp 613 5
imp 614 5
imp 117 615
imp 616 5
imp 617 5
all 618
imp 619 5
imp 620 5
all 621
imp 622 5
imp 561 79
imp 559 562
imp 625 5
imp 624 626
imp 627 5
imp 628 5
imp 555 629
imp 630 5
imp 631 5
all 632
imp 633 5
* 119 44
s 635
= 19 636
imp 637 5
all 638
imp 639 5
v n17
* 1 636
+ 642 17
= 641 643
imp 644 5
all 645
imp 646 5
imp 647 5
imp 640 648
imp 649 5
imp 650 378
imp 651 5
imp 652 5
imp 634 653
imp 654 5
imp 655 5
all 656
imp 657 5
imp 658 5
all 659
imp 660 5
imp 661 409
imp 662 5
imp 663 5
imp 159 664
imp 665 5
imp 666 5
all 667
imp 668 5
imp 669 5
all 670
imp 671 5
imp 142 672
all 673
imp 674 5
imp 333 675
imp 676 5
imp 677 5
imp 117 678
imp 679 5
imp 680 5
all 681
imp 682 5
imp 683 5
all 684
imp 685 5
+ 17 1
= 9 687
imp 686 688
imp 623 689
imp 434 690
imp 99 691
imp 8 692
all 693
all 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
all 704"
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
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
+ 261 1
= 372 358
imp 373 89
all 374
imp 375 89
+ 363 112
= 17 377
imp 378 89
all 379
imp 380 89
imp 381 89
imp 376 382
imp 383 89
= 7 0
imp 385 89
all 386
imp 387 89
v n10
* 241 389
s 390
= 169 391
imp 392 89
all 393
imp 394 89
v n11
* 1 391
+ 397 17
= 396 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 395 403
imp 404 89
v n9
s 406
+ 407 1
= 408 240
imp 409 89
all 410
imp 411 89
imp 412 191
+ 240 1
= 414 406
imp 415 89
all 416
imp 417 89
v n8
+ 419 112
v n12
= 420 421
s 51
+ 423 1
= 424 358
imp 425 89
all 426
imp 427 89
+ 363 51
= 17 429
imp 430 89
all 431
imp 432 89
imp 433 89
imp 428 434
imp 435 89
v n17
= 169 437
imp 438 89
all 439
imp 440 89
* 168 5
s 442
+ 443 1
s 168
* 445 112
s 446
= 444 447
imp 448 89
all 449
imp 450 89
* 1 447
+ 452 442
= 127 453
imp 454 89
all 455
imp 456 89
imp 457 89
imp 451 458
imp 459 89
imp 307 460
imp 441 461
all 462
all 463
+ 241 1
v n15
s 466
* 467 5
s 468
= 465 469
imp 470 89
all 471
imp 472 89
* 1 469
+ 474 240
= 17 475
imp 476 89
all 477
imp 478 89
imp 479 89
imp 473 480
imp 481 89
imp 482 89
imp 464 483
imp 484 89
imp 485 89
imp 436 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
v n13
= 169 495
imp 496 89
all 497
imp 498 89
imp 499 461
all 500
all 501
s 396
* 503 5
s 504
= 239 505
imp 506 89
all 507
imp 508 89
* 1 505
+ 510 127
= 17 511
imp 512 89
all 513
imp 514 89
imp 515 89
imp 509 516
imp 517 89
imp 518 89
imp 502 519
imp 520 89
imp 521 89
imp 436 522
imp 523 89
imp 524 89
all 525
imp 526 89
imp 527 89
all 528
imp 529 89
= 169 419
imp 531 89
all 532
imp 533 89
imp 534 461
all 535
all 536
v n6
s 538
* 539 5
s 540
= 372 541
imp 542 89
all 543
imp 544 89
* 1 541
+ 546 112
= 17 547
imp 548 89
all 549
imp 550 89
imp 551 89
imp 545 552
imp 553 89
imp 554 89
imp 537 555
imp 556 89
imp 557 89
imp 436 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 563 89
all 564
imp 565 89
* 59 127
= 567 17
imp 568 89
imp 566 569
imp 570 89
imp 571 89
imp 530 572
imp 573 89
imp 574 89
imp 494 575
imp 576 89
imp 577 89
imp 422 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
imp 589 89
all 590
imp 591 89
imp 418 592
imp 593 89
imp 413 594
imp 595 89
= 17 59
imp 597 89
imp 596 598
imp 599 89
imp 600 89
imp 405 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
s 18
+ 610 1
s 261
* 612 127
s 613
= 611 614
imp 615 89
all 616
imp 617 89
* 1 614
+ 619 18
= 240 620
imp 621 89
all 622
imp 623 89
imp 624 89
imp 618 625
imp 626 89
imp 627 89
imp 609 628
imp 629 89
imp 630 89
imp 336 631
imp 632 89
imp 633 89
all 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 388 639
all 640
imp 641 89
imp 384 642
imp 643 89
imp 644 89
imp 371 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
imp 653 191
all 654
all 655
all 656
all 657
s 389
+ 659 1
= 660 538
imp 661 89
all 662
imp 663 89
imp 664 191
+ 538 1
= 666 389
imp 667 89
all 668
imp 669 89
+ 406 112
= 671 495
v n18
= 169 673
imp 674 89
all 675
imp 676 89
imp 677 461
all 678
all 679
v n16
s 681
* 682 5
s 683
= 465 684
imp 685 89
all 686
imp 687 89
* 1 684
+ 689 240
= 17 690
imp 691 89
all 692
imp 693 89
imp 694 89
imp 688 695
imp 696 89
imp 697 89
imp 680 698
imp 699 89
imp 700 89
imp 436 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 89
all 707
imp 708 89
v n14
= 169 710
imp 711 89
all 712
imp 713 89
imp 714 461
all 715
all 716
s 421
* 718 5
s 719
= 239 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 127
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
imp 733 89
imp 717 734
imp 735 89
imp 736 89
imp 436 737
imp 738 89
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 572
imp 746 89
imp 747 89
imp 709 748
imp 749 89
imp 750 89
imp 672 751
imp 752 89
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 670 765
imp 766 89
imp 665 767
imp 768 89
+ 1 1
= 538 770
imp 771 89
all 772
imp 773 89
= 17 1
imp 774 775
imp 774 89
= 17 0
imp 777 778
imp 779 89
imp 776 780
imp 781 89
imp 782 89
imp 769 783
imp 784 89
imp 785 89
all 786
imp 787 89
= 7 391
imp 789 89
all 790
imp 791 89
+ 397 5
= 396 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 792 798
imp 799 89
imp 800 598
imp 801 89
imp 802 89
imp 788 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 628
imp 812 89
imp 813 89
imp 336 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 388 822
all 823
imp 824 89
imp 384 825
imp 826 89
imp 827 89
imp 371 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 191
all 837
all 838
all 839
all 840
imp 777 775
imp 774 778
imp 843 89
imp 842 844
imp 845 89
imp 846 89
imp 769 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 803
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 860 628
imp 861 89
imp 862 89
imp 336 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 388 871
all 872
imp 873 89
imp 384 874
imp 875 89
imp 876 89
imp 371 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 885 191
all 886
all 887
all 888
all 889
s 238
* 891 5
s 892
= 372 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 112
= 17 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
= 7 241
imp 907 89
all 908
imp 909 89
* 241 396
s 911
= 169 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 17
= 421 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
= 660 240
imp 926 89
all 927
imp 928 89
imp 929 191
= 414 389
imp 931 89
all 932
imp 933 89
= 420 495
imp 709 575
imp 936 89
imp 937 89
imp 935 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 934 952
imp 953 89
imp 930 954
imp 955 89
imp 956 598
imp 957 89
imp 958 89
imp 925 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 628
imp 968 89
imp 969 89
imp 336 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 910 978
all 979
imp 980 89
imp 906 981
imp 982 89
imp 983 89
imp 371 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 239 541
imp 993 89
all 994
imp 995 89
+ 546 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
v n7
= 7 1005
imp 1006 89
all 1007
imp 1008 89
* 241 495
s 1010
= 169 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 17
= 710 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
+ 718 1
= 1025 240
imp 1026 89
all 1027
imp 1028 89
imp 1029 191
= 414 421
imp 1031 89
all 1032
imp 1033 89
= 420 466
v n20
= 169 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 461
all 1041
all 1042
s 673
* 1044 5
s 1045
= 465 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 240
= 17 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
imp 1059 89
imp 1043 1060
imp 1061 89
imp 1062 89
imp 436 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 575
imp 1072 89
imp 1073 89
imp 1035 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1034 1088
imp 1089 89
imp 1030 1090
imp 1091 89
imp 1092 598
imp 1093 89
imp 1094 89
imp 1024 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 628
imp 1104 89
imp 1105 89
imp 336 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1009 1114
all 1115
imp 1116 89
imp 1004 1117
imp 1118 89
imp 1119 89
imp 371 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
* 539 419
s 1129
= 169 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 17
= 406 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
s 1005
+ 1144 1
= 1145 538
imp 1146 89
all 1147
imp 1148 89
imp 1149 191
= 666 1005
imp 1151 89
all 1152
imp 1153 89
= 671 389
= 169 466
imp 1156 89
all 1157
imp 1158 89
imp 1159 461
all 1160
all 1161
s 495
* 1163 5
s 1164
= 465 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 240
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1162 1179
imp 1180 89
imp 1181 89
imp 436 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 748
imp 1191 89
imp 1192 89
imp 1155 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1154 1207
imp 1208 89
imp 1150 1209
imp 1210 89
imp 1211 598
imp 1212 89
imp 1213 89
imp 1143 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
= 17 8
imp 1223 89
imp 1222 1224
imp 1225 89
imp 1226 89
imp 1128 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 992 1235
all 1236
all 1237
all 1238
all 1239
all 1240
+ 503 1
= 1242 538
imp 1243 89
all 1244
imp 1245 89
imp 1246 191
= 666 396
imp 1248 89
all 1249
imp 1250 89
= 671 710
v n19
= 169 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 461
all 1258
all 1259
s 437
* 1261 5
s 1262
= 465 1263
imp 1264 89
all 1265
imp 1266 89
* 1 1263
+ 1268 240
= 17 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1267 1274
imp 1275 89
imp 1276 89
imp 1260 1277
imp 1278 89
imp 1279 89
imp 436 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 748
imp 1289 89
imp 1290 89
imp 1252 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1251 1305
imp 1306 89
imp 1247 1307
imp 1308 89
imp 1309 783
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
= 7 912
imp 1315 89
all 1316
imp 1317 89
+ 917 5
= 421 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1318 1324
imp 1325 89
imp 1326 598
imp 1327 89
imp 1328 89
imp 1314 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 628
imp 1338 89
imp 1339 89
imp 336 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 910 1348
all 1349
imp 1350 89
imp 906 1351
imp 1352 89
imp 1353 89
imp 371 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
+ 1163 1
= 1363 538
imp 1364 89
all 1365
imp 1366 89
imp 1367 191
= 666 495
imp 1369 89
all 1370
imp 1371 89
= 671 681
v n21
= 169 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 461
all 1379
all 1380
s 1253
* 1382 5
s 1383
= 465 1384
imp 1385 89
all 1386
imp 1387 89
* 1 1384
+ 1389 240
= 17 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1388 1395
imp 1396 89
imp 1397 89
imp 1381 1398
imp 1399 89
imp 1400 89
imp 436 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 748
imp 1410 89
imp 1411 89
imp 1373 1412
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
imp 1423 89
all 1424
imp 1425 89
imp 1372 1426
imp 1427 89
imp 1368 1428
imp 1429 89
imp 1430 783
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
= 7 1011
imp 1436 89
all 1437
imp 1438 89
+ 1016 5
= 710 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1439 1445
imp 1446 89
imp 1447 598
imp 1448 89
imp 1449 89
imp 1435 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 628
imp 1459 89
imp 1460 89
imp 336 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1009 1469
all 1470
imp 1471 89
imp 1004 1472
imp 1473 89
imp 1474 89
imp 371 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
s 419
+ 1484 1
= 1485 1005
imp 1486 89
all 1487
imp 1488 89
imp 1489 191
+ 1005 1
= 1491 419
imp 1492 89
all 1493
imp 1494 89
+ 389 112
= 1496 396
= 169 681
imp 1498 89
all 1499
imp 1500 89
imp 1501 461
all 1502
all 1503
s 710
* 1505 5
s 1506
= 465 1507
imp 1508 89
all 1509
imp 1510 89
* 1 1507
+ 1512 240
= 17 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1511 1518
imp 1519 89
imp 1520 89
imp 1504 1521
imp 1522 89
imp 1523 89
imp 436 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
= 239 1165
imp 1533 89
all 1534
imp 1535 89
+ 1170 127
= 17 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1536 1542
imp 1543 89
imp 1544 89
imp 1162 1545
imp 1546 89
imp 1547 89
imp 436 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 572
imp 1557 89
imp 1558 89
imp 1532 1559
imp 1560 89
imp 1561 89
imp 1497 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1495 1576
imp 1577 89
imp 1490 1578
imp 1579 89
= 1005 770
imp 1581 89
all 1582
imp 1583 89
imp 1584 775
imp 1584 89
imp 1586 778
imp 1587 89
imp 1585 1588
imp 1589 89
imp 1590 89
imp 1580 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
= 7 1130
imp 1597 89
all 1598
imp 1599 89
+ 1135 5
= 406 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
imp 1608 598
imp 1609 89
imp 1610 89
imp 1596 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 1224
imp 1620 89
imp 1621 89
imp 1483 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1362 1630
all 1631
all 1632
all 1633
all 1634
all 1635
imp 1309 847
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 1329
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 628
imp 1650 89
imp 1651 89
imp 336 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 910 1660
all 1661
imp 1662 89
imp 906 1663
imp 1664 89
imp 1665 89
imp 371 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1430 847
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 1450
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 628
imp 1688 89
imp 1689 89
imp 336 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1009 1698
all 1699
imp 1700 89
imp 1004 1701
imp 1702 89
imp 1703 89
imp 371 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1586 775
imp 1584 778
imp 1714 89
imp 1713 1715
imp 1716 89
imp 1717 89
imp 1580 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 1611
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 1224
imp 1732 89
imp 1733 89
imp 1712 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1674 1742
all 1743
all 1744
all 1745
all 1746
all 1747
= 239 240
imp 1749 89
all 1750
imp 1751 89
* 539 406
s 1753
= 169 1754
imp 1755 89
all 1756
imp 1757 89
* 1 1754
+ 1759 17
= 389 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1758 1765
imp 1766 89
= 1485 538
imp 1768 89
all 1769
imp 1770 89
imp 1771 191
= 666 419
imp 1773 89
all 1774
imp 1775 89
= 671 396
imp 1532 748
imp 1778 89
imp 1779 89
imp 1777 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1776 1794
imp 1795 89
imp 1772 1796
imp 1797 89
= 127 59
imp 1799 89
imp 1798 1800
imp 1801 89
imp 1802 89
imp 1767 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
= 408 1005
imp 1812 89
all 1813
imp 1814 89
imp 1815 191
= 1491 406
imp 1817 89
all 1818
imp 1819 89
= 1496 421
imp 494 1559
imp 1822 89
imp 1823 89
imp 1821 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1820 1838
imp 1839 89
imp 1816 1840
imp 1841 89
imp 1842 1591
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
* 539 495
s 1848
= 7 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 5
= 710 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
= 112 59
imp 1863 89
imp 1862 1864
imp 1865 89
imp 1866 89
imp 1847 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1842 1718
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
* 539 396
s 1881
= 7 1882
imp 1883 89
all 1884
imp 1885 89
* 1 1882
+ 1887 5
= 421 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1886 1893
imp 1894 89
imp 1895 598
imp 1896 89
imp 1897 89
imp 1880 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 1223
imp 1875 1907
imp 1811 1908
imp 1752 1909
all 1910
all 1911
all 1912
all 1913
= 465 541
imp 1915 89
all 1916
imp 1917 89
+ 546 240
= 17 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
imp 1926 1117
imp 1927 89
imp 1928 89
imp 371 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
* 241 437
s 1938
= 7 1939
imp 1940 89
all 1941
imp 1942 89
* 1 1939
+ 1944 5
= 673 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1943 1950
imp 1951 89
imp 1952 598
imp 1953 89
imp 1954 89
imp 1435 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 628
imp 1964 89
imp 1965 89
imp 336 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1009 1974
all 1975
imp 1976 89
imp 1004 1977
imp 1978 89
imp 1979 89
imp 371 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
* 241 466
s 1989
= 7 1990
imp 1991 89
all 1992
imp 1993 89
* 1 1990
+ 1995 5
= 681 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1994 2001
imp 2002 89
imp 2003 598
imp 2004 89
imp 2005 89
imp 1679 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 628
imp 2015 89
imp 2016 89
imp 336 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1009 2025
all 2026
imp 2027 89
imp 554 2028
imp 2029 89
imp 2030 89
imp 371 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 1223
imp 1988 2040
imp 1937 2041
all 2042
all 2043
all 2044
imp 1914 2045
all 2046
all 2047
all 2048
all 2049
all 2050
all 2051
all 2052
all 2053
imp 186 89
imp 2055 204
all 2056
all 2057
= 169 0
imp 2059 89
all 2060
imp 2061 89
imp 2062 461
all 2063
all 2064
imp 436 89
imp 2065 2066
imp 2067 89
imp 2068 89
imp 436 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
= 356 6
imp 2078 89
all 2079
imp 2080 89
all 2081
= 356 17
imp 2083 89
all 2084
imp 2085 89
= 356 5
imp 2087 89
all 2088
imp 2089 89
= 356 69
imp 2091 89
all 2092
imp 2093 89
imp 2090 2094
imp 2086 2095
all 2096
all 2097
* 112 1
= 2099 17
imp 2100 89
all 2101
imp 2102 89
= 2099 69
imp 2104 89
all 2105
imp 2106 89
imp 2103 2107
all 2108
all 2109
all 2110
imp 173 108
all 2112
all 2113
= 25 69
imp 2115 89
all 2116
imp 2117 89
imp 2090 2118
all 2119
all 2120
= 8 112
imp 2122 89
all 2123
imp 2124 89
= 59 17
imp 2126 89
all 2127
imp 2128 89
imp 2125 2129
imp 2090 2130
all 2131
imp 121 89
imp 2132 2133
imp 2134 89
imp 2135 89
imp 2090 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
all 2141
all 2142
= 279 17
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 278 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
all 2153
all 2154
imp 316 307
all 2156
all 2157
all 2158
all 2159
imp 307 89
all 2161
imp 2162 89
all 2163
all 2164
all 2165
imp 2090 197
all 2167
* 5 5
* 5 2169
s 2170
= 58 2171
imp 2172 89
all 2173
imp 2174 89
imp 2090 2175
all 2176
* 112 17
* 2178 59
* 148 70
= 2179 2180
all 2181
all 2182
all 2183
all 2184
= 356 127
imp 2186 89
all 2187
imp 2188 89
= 8 127
imp 2190 89
all 2191
imp 2192 89
= 59 240
imp 2194 89
all 2195
imp 2196 89
imp 2193 2197
imp 2090 2198
all 2199
= 25 112
imp 2201 89
all 2202
imp 2203 89
* 168 240
s 2205
* 2206 5
* 261 240
s 2208
* 2209 1
s 2210
= 2207 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 234 2218
imp 2204 2219
imp 2200 2220
imp 2189 2221
all 2222
all 2223
all 2224
all 2225
s 70
* 5 2227
+ 2228 1
* 17 2229
s 2230
s 69
* 2232 2227
= 2231 2233
all 2234
all 2235
all 2236
= 59 112
imp 2238 89
all 2239
imp 2240 89
imp 204 2241
imp 2090 2242
all 2243
= 7 112
imp 2245 89
all 2246
imp 2247 89
* 6 127
s 2249
* 2250 1
* 323 17
s 2252
= 2251 2253
imp 2254 89
all 2255
imp 2256 89
imp 2248 2257
all 2258
imp 2259 89
all 2260
imp 2261 89
imp 2244 2262
imp 2086 2263
all 2264
all 2265
s 266
+ 2178 5
* 2267 2268
+ 17 2269
* 1 2268
+ 2271 17
* 2272 261
+ 2273 5
= 2270 2274
all 2275
all 2276
all 2277
all 2278
* 323 1
= 2280 5
imp 2281 89
all 2282
imp 2283 89
+ 240 5
= 2285 329
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 327 2290
imp 2291 89
imp 2284 2292
imp 336 2293
all 2294
all 2295
all 2296
all 2297
all 2298
= 356 112
imp 2300 89
all 2301
imp 2302 89
= 59 127
imp 2304 89
all 2305
imp 2306 89
imp 2125 2307
imp 2090 2308
all 2309
= 5 329
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 327 2315
imp 2316 89
= 169 240
imp 2318 89
all 2319
imp 2320 89
* 168 538
s 2322
= 7 2323
imp 2324 89
all 2325
imp 2326 89
* 1 2323
+ 2328 5
= 1005 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2327 2334
imp 2335 89
= 112 2329
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2327 2341
imp 2342 89
imp 2336 2343
imp 2321 2344
all 2345
all 2346
imp 2347 89
imp 2317 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2125 2353
imp 2310 2354
imp 2303 2355
all 2356
all 2357
all 2358
all 2359
imp 307 2193
all 2361
all 2362
all 2363
all 2364
= 128 5
imp 2366 89
all 2367
imp 2368 89
* 168 127
s 2370
= 7 2371
imp 2372 89
all 2373
imp 2374 89
* 1 2371
+ 2376 5
= 112 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2375 2382
imp 2383 89
imp 2336 2384
imp 2321 2385
all 2386
all 2387
imp 2388 89
all 2389
imp 2390 89
imp 2369 2391
imp 2132 2392
imp 2090 2393
all 2394
all 2395
all 2396
all 2397
s 246
= 372 2399
imp 2400 89
all 2401
imp 2402 89
* 1 2399
+ 2404 112
= 17 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2403 2410
imp 2411 89
= 169 538
imp 2413 89
all 2414
imp 2415 89
* 168 1005
s 2417
= 7 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 5
= 419 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
imp 2431 307
imp 2416 2432
all 2433
all 2434
imp 2435 89
imp 2412 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
all 2444
all 2445
all 2446
all 2447
* 168 419
s 2449
= 7 2450
imp 2451 89
all 2452
imp 2453 89
* 1 2450
+ 2455 5
= 406 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2454 2461
imp 2462 89
imp 2463 2336
imp 2321 2464
all 2465
all 2466
= 169 112
imp 2468 89
all 2469
imp 2470 89
= 240 2377
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2375 2476
imp 2477 89
imp 2478 2336
imp 2471 2479
imp 2467 2480
all 2481
all 2482
all 2483
all 2484
all 2485
all 2486
all 2487
imp 2416 461
all 2489
all 2490
imp 2412 89
imp 2491 2492
imp 2493 89
imp 2494 89
imp 436 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
= 169 539
imp 2504 89
all 2505
imp 2506 89
imp 2507 461
all 2508
all 2509
* 238 112
s 2511
+ 2512 1
= 2513 893
imp 2514 89
all 2515
imp 2516 89
+ 898 2511
= 17 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2517 2523
imp 2524 89
imp 2525 89
imp 2510 2526
imp 2527 89
imp 2528 89
imp 436 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2503 2537
all 2538
all 2539
imp 2503 89
all 2541
imp 2542 89
all 2543
imp 384 89
imp 2065 2545
imp 2546 89
imp 2547 89
imp 436 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
= 1 51
imp 2556 2557
all 2558
imp 906 89
imp 2510 2560
imp 2561 89
imp 2562 89
imp 436 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
= 169 1005
imp 2572 89
all 2573
imp 2574 89
imp 2575 461
all 2576
all 2577
* 241 5
s 2579
= 372 2580
imp 2581 89
all 2582
imp 2583 89
* 1 2580
+ 2585 112
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2584 2591
imp 2592 89
imp 2593 89
imp 2578 2594
imp 2595 89
imp 2596 89
imp 436 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
* 168 1
= 5 2606
imp 2607 89
imp 2605 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2571 2613
all 2614
all 2615
imp 2503 2090
all 2617
all 2618
= 239 2580
imp 2620 89
all 2621
imp 2622 89
+ 2585 127
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2631 89
imp 2578 2632
imp 2633 89
imp 2634 89
imp 436 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2605 104
imp 2643 2644
all 2645
all 2646
all 2647
= 127 0
imp 1149 2649
* 59 419
= 2651 17
imp 2652 89
imp 566 2653
imp 2654 89
imp 2655 89
imp 745 2656
imp 2657 89
imp 2658 89
imp 1190 2659
imp 2660 89
imp 2661 89
imp 1155 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 1154 2676
imp 2677 89
imp 2650 2678
imp 2679 89
+ 240 112
= 2681 538
= 169 396
imp 2683 89
all 2684
imp 2685 89
imp 2686 461
all 2687
all 2688
* 407 5
s 2690
= 465 2691
imp 2692 89
all 2693
imp 2694 89
* 1 2691
+ 2696 240
= 17 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2695 2702
imp 2703 89
imp 2704 89
imp 2689 2705
imp 2706 89
imp 2707 89
imp 436 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
= 169 389
imp 2717 89
all 2718
imp 2719 89
imp 2720 461
all 2721
all 2722
* 1484 5
s 2724
= 239 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 127
= 17 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
imp 2738 89
imp 2723 2739
imp 2740 89
imp 2741 89
imp 436 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 566 568
imp 2750 2751
imp 2716 2752
imp 2682 2753
imp 2680 2754
all 2755
all 2756
all 2757
all 2758
all 2759
all 2760
all 2761
= 372 17
imp 2763 89
all 2764
imp 2765 89
imp 2766 191
imp 2750 572
imp 2768 89
imp 2769 89
imp 2716 2770
imp 2771 89
imp 2772 89
imp 2682 2773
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
imp 2204 2787
imp 2788 89
imp 2767 2789
imp 2790 89
imp 2791 191
imp 2766 2792
all 2793
all 2794
all 2795
= 239 112
imp 2797 89
all 2798
imp 2799 89
= 5 0
imp 2800 2801
= 113 127
imp 2803 89
all 2804
imp 2805 89
+ 538 112
= 2807 1005
= 169 421
imp 2809 89
all 2810
imp 2811 89
imp 2812 461
all 2813
all 2814
* 659 5
s 2816
= 465 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 240
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2815 2831
imp 2832 89
imp 2833 89
imp 436 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
= 239 2691
imp 2843 89
all 2844
imp 2845 89
+ 2696 127
= 17 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2846 2852
imp 2853 89
imp 2854 89
imp 2689 2855
imp 2856 89
imp 2857 89
imp 436 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
* 59 240
= 2867 17
imp 2868 89
imp 566 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 89
imp 2842 2875
imp 2876 89
imp 2877 89
imp 2808 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2806 2892
imp 2893 89
imp 2802 2894
imp 2895 89
imp 2800 191
imp 2866 572
imp 2898 89
imp 2899 89
imp 2842 2900
imp 2901 89
imp 2902 89
imp 2808 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2806 2917
imp 2918 89
imp 2897 2919
imp 2920 89
imp 2921 104
imp 2896 2922
all 2923
all 2924
all 2925
all 2926
= 239 419
imp 2928 89
all 2929
imp 2930 89
* 238 466
s 2932
= 169 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 17
= 681 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
* 238 495
s 2947
= 7 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 5
= 710 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
= 127 770
imp 2962 89
all 2963
imp 2964 89
imp 2965 37
imp 2965 89
imp 2967 775
imp 2968 89
imp 2966 2969
imp 2970 89
imp 2971 89
imp 2961 2972
imp 2973 89
imp 2974 89
imp 2946 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2463 2983
imp 2720 2984
all 2985
all 2986
imp 1211 1800
imp 2988 89
imp 2989 89
imp 1143 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 1596 1867
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 1723 1898
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 1223
imp 3006 3015
imp 2998 3016
imp 2987 3017
imp 2931 3018
all 3019
all 3020
all 3021
all 3022
all 3023
all 3024
all 3025
all 3026
all 3027
all 3028
all 3029
all 3030
* 241 681
s 3032
= 7 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 5
= 437 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
imp 3046 598
imp 3047 89
imp 3048 89
imp 1679 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 628
imp 3058 89
imp 3059 89
imp 336 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 1009 3068
all 3069
imp 3070 89
imp 554 3071
imp 3072 89
imp 3073 89
imp 371 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
* 241 673
s 3083
= 7 3084
imp 3085 89
all 3086
imp 3087 89
* 1 3084
+ 3089 5
= 1253 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3088 3095
imp 3096 89
imp 3097 598
imp 3098 89
imp 3099 89
imp 1435 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 628
imp 3109 89
imp 3110 89
imp 336 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 1009 3119
all 3120
imp 3121 89
imp 1004 3122
imp 3123 89
imp 3124 89
imp 371 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
+ 539 1
* 1144 5
s 3135
= 3134 3136
imp 3137 89
all 3138
imp 3139 89
* 1 3136
+ 3141 538
= 17 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3140 3147
imp 3148 89
= 7 419
imp 3150 89
all 3151
imp 3152 89
* 241 710
s 3154
= 169 3155
imp 3156 89
all 3157
imp 3158 89
* 1 3155
+ 3160 17
= 466 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3159 3166
imp 3167 89
= 1363 240
imp 3169 89
all 3170
imp 3171 89
imp 3172 191
= 414 495
imp 3174 89
all 3175
imp 3176 89
= 420 681
imp 1409 575
imp 3179 89
imp 3180 89
imp 3178 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3177 3195
imp 3196 89
imp 3173 3197
imp 3198 89
imp 3199 598
imp 3200 89
imp 3201 89
imp 3168 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 628
imp 3211 89
imp 3212 89
imp 336 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3153 3221
all 3222
imp 3223 89
imp 3149 3224
imp 3225 89
imp 3226 89
imp 371 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
= 465 3136
imp 3236 89
all 3237
imp 3238 89
+ 3141 240
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3239 3245
imp 3246 89
+ 1505 1
= 3248 538
imp 3249 89
all 3250
imp 3251 89
imp 3252 191
= 666 710
imp 3254 89
all 3255
imp 3256 89
= 671 437
v n22
= 169 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 461
all 3264
all 3265
s 1036
* 3267 5
s 3268
= 465 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 240
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3266 3283
imp 3284 89
imp 3285 89
imp 436 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 748
imp 3295 89
imp 3296 89
imp 3258 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3257 3311
imp 3312 89
imp 3253 3313
imp 3314 89
imp 3315 783
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
* 241 1253
s 3321
= 7 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 5
= 1036 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
imp 3335 598
imp 3336 89
imp 3337 89
imp 3320 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 628
imp 3347 89
imp 3348 89
imp 336 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3153 3357
all 3358
imp 3359 89
imp 3247 3360
imp 3361 89
imp 3362 89
imp 371 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
= 372 3136
imp 3372 89
all 3373
imp 3374 89
+ 3141 112
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
imp 3315 847
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 1955
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 628
imp 3397 89
imp 3398 89
imp 336 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3153 3407
all 3408
imp 3409 89
imp 3383 3410
imp 3411 89
imp 3412 89
imp 371 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
= 112 25
imp 3421 3422
imp 3371 3423
imp 3235 3424
= 1145 2725
imp 3426 89
all 3427
imp 3428 89
+ 2730 1005
= 17 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3429 3435
imp 3436 89
= 7 406
imp 3438 89
all 3439
imp 3440 89
= 169 1990
imp 3442 89
all 3443
imp 3444 89
+ 1995 17
= 681 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3445 3451
imp 3452 89
= 3248 240
imp 3454 89
all 3455
imp 3456 89
imp 3457 191
= 414 710
imp 3459 89
all 3460
imp 3461 89
= 420 437
imp 3294 575
imp 3464 89
imp 3465 89
imp 3463 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3462 3480
imp 3481 89
imp 3458 3482
imp 3483 89
imp 3484 598
imp 3485 89
imp 3486 89
imp 3453 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 628
imp 3496 89
imp 3497 89
imp 336 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3441 3506
all 3507
imp 3508 89
imp 3437 3509
imp 3510 89
imp 3511 89
imp 371 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
+ 467 1
= 3521 538
imp 3522 89
all 3523
imp 3524 89
imp 3525 191
= 666 466
imp 3527 89
all 3528
imp 3529 89
= 671 673
v n23
= 169 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 461
all 3537
all 3538
s 1374
* 3540 5
s 3541
= 465 3542
imp 3543 89
all 3544
imp 3545 89
* 1 3542
+ 3547 240
= 17 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3546 3553
imp 3554 89
imp 3555 89
imp 3539 3556
imp 3557 89
imp 3558 89
imp 436 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 748
imp 3568 89
imp 3569 89
imp 3531 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3530 3584
imp 3585 89
imp 3526 3586
imp 3587 89
imp 3588 783
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
* 241 1036
s 3594
= 7 3595
imp 3596 89
all 3597
imp 3598 89
* 1 3595
+ 3600 5
= 1374 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3599 3606
imp 3607 89
imp 3608 598
imp 3609 89
imp 3610 89
imp 3593 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 628
imp 3620 89
imp 3621 89
imp 336 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3441 3630
all 3631
imp 3632 89
imp 2738 3633
imp 3634 89
imp 3635 89
imp 371 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
= 372 2725
imp 3645 89
all 3646
imp 3647 89
+ 2730 112
= 17 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3648 3654
imp 3655 89
imp 3588 847
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 3100
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 628
imp 3670 89
imp 3671 89
imp 336 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3441 3680
all 3681
imp 3682 89
imp 3656 3683
imp 3684 89
imp 3685 89
imp 371 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
= 127 8
imp 3694 3695
imp 3644 3696
imp 3520 3697
all 3698
= 7 389
imp 3700 89
all 3701
imp 3702 89
= 169 3033
imp 3704 89
all 3705
imp 3706 89
+ 3038 17
= 437 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3707 3713
imp 3714 89
= 3521 240
imp 3716 89
all 3717
imp 3718 89
imp 3719 191
= 414 466
imp 3721 89
all 3722
imp 3723 89
= 420 673
imp 3567 575
imp 3726 89
imp 3727 89
imp 3725 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3724 3742
imp 3743 89
imp 3720 3744
imp 3745 89
imp 3746 598
imp 3747 89
imp 3748 89
imp 3715 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 628
imp 3758 89
imp 3759 89
imp 336 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3703 3768
all 3769
imp 3770 89
imp 2704 3771
imp 3772 89
imp 3773 89
imp 371 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
+ 682 1
= 3783 538
imp 3784 89
all 3785
imp 3786 89
imp 3787 191
= 666 681
imp 3789 89
all 3790
imp 3791 89
= 671 1253
v n24
= 169 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 461
all 3799
all 3800
s 3259
* 3802 5
s 3803
= 465 3804
imp 3805 89
all 3806
imp 3807 89
* 1 3804
+ 3809 240
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3808 3815
imp 3816 89
imp 3817 89
imp 3801 3818
imp 3819 89
imp 3820 89
imp 436 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 748
imp 3830 89
imp 3831 89
imp 3793 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3792 3846
imp 3847 89
imp 3788 3848
imp 3849 89
imp 3850 783
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
* 241 1374
s 3856
= 7 3857
imp 3858 89
all 3859
imp 3860 89
* 1 3857
+ 3862 5
= 3259 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3861 3868
imp 3869 89
imp 3870 598
imp 3871 89
imp 3872 89
imp 3855 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 628
imp 3882 89
imp 3883 89
imp 336 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3703 3892
all 3893
imp 3894 89
imp 2854 3895
imp 3896 89
imp 3897 89
imp 371 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
= 372 2691
imp 3907 89
all 3908
imp 3909 89
+ 2696 112
= 17 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3910 3916
imp 3917 89
imp 3850 847
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 3338
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 628
imp 3932 89
imp 3933 89
imp 336 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3703 3942
all 3943
imp 3944 89
imp 3918 3945
imp 3946 89
imp 3947 89
imp 371 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 1223
imp 3906 3957
imp 3782 3958
all 3959
all 3960
* 539 421
s 3962
= 169 3963
imp 3964 89
all 3965
imp 3966 89
* 1 3963
+ 3968 17
= 495 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3967 3974
imp 3975 89
imp 1309 1800
imp 3977 89
imp 3978 89
imp 3976 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
= 1025 1005
imp 3988 89
all 3989
imp 3990 89
imp 3991 191
= 1491 421
imp 3993 89
all 3994
imp 3995 89
= 1496 466
imp 1071 1559
imp 3998 89
imp 3999 89
imp 3997 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 3996 4014
imp 4015 89
imp 3992 4016
imp 4017 89
imp 4018 1591
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
* 539 437
s 4024
= 7 4025
imp 4026 89
all 4027
imp 4028 89
* 1 4025
+ 4030 5
= 673 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4029 4036
imp 4037 89
imp 4038 1864
imp 4039 89
imp 4040 89
imp 4023 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4018 1718
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
* 539 466
s 4055
= 7 4056
imp 4057 89
all 4058
imp 4059 89
* 1 4056
+ 4061 5
= 681 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4060 4067
imp 4068 89
imp 4069 598
imp 4070 89
imp 4071 89
imp 4054 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 1223
imp 4049 4081
imp 3987 4082
imp 2931 4083
all 4084
all 4085
all 4086
all 4087
= 169 1849
imp 4089 89
all 4090
imp 4091 89
+ 1854 17
= 710 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4092 4098
imp 4099 89
= 1025 538
imp 4101 89
all 4102
imp 4103 89
imp 4104 191
= 666 421
imp 4106 89
all 4107
imp 4108 89
= 671 466
imp 1071 748
imp 4111 89
imp 4112 89
imp 4110 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4109 4127
imp 4128 89
imp 4105 4129
imp 4130 89
imp 4131 1800
imp 4132 89
imp 4133 89
imp 4100 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
= 1363 1005
imp 4143 89
all 4144
imp 4145 89
imp 4146 191
= 1491 495
imp 4148 89
all 4149
imp 4150 89
= 1496 681
imp 1409 1559
imp 4153 89
imp 4154 89
imp 4152 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4151 4169
imp 4170 89
imp 4147 4171
imp 4172 89
imp 4173 1591
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
* 539 673
s 4179
= 7 4180
imp 4181 89
all 4182
imp 4183 89
* 1 4180
+ 4185 5
= 1253 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4184 4191
imp 4192 89
imp 4193 1864
imp 4194 89
imp 4195 89
imp 4178 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4173 1718
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
* 539 681
s 4210
= 7 4211
imp 4212 89
all 4213
imp 4214 89
* 1 4211
+ 4216 5
= 437 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
imp 4224 598
imp 4225 89
imp 4226 89
imp 4209 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 1223
imp 4204 4236
imp 4142 4237
imp 1752 4238
all 4239
all 4240
all 4241
all 4242
= 169 1939
imp 4244 89
all 4245
imp 4246 89
+ 1944 17
= 673 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4247 4253
imp 4254 89
= 3783 240
imp 4256 89
all 4257
imp 4258 89
imp 4259 191
= 414 681
imp 4261 89
all 4262
imp 4263 89
= 420 1253
imp 3829 575
imp 4266 89
imp 4267 89
imp 4265 4268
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
imp 4264 4282
imp 4283 89
imp 4260 4284
imp 4285 89
imp 4286 598
imp 4287 89
imp 4288 89
imp 4255 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 628
imp 4298 89
imp 4299 89
imp 336 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 1009 4308
all 4309
imp 4310 89
imp 1926 4311
imp 4312 89
imp 4313 89
imp 371 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
+ 1261 1
= 4323 538
imp 4324 89
all 4325
imp 4326 89
imp 4327 191
= 666 437
imp 4329 89
all 4330
imp 4331 89
= 671 1036
v n25
= 169 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 461
all 4339
all 4340
s 3532
* 4342 5
s 4343
= 465 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 240
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
imp 4357 89
imp 4341 4358
imp 4359 89
imp 4360 89
imp 436 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 748
imp 4370 89
imp 4371 89
imp 4333 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4332 4386
imp 4387 89
imp 4328 4388
imp 4389 89
imp 4390 783
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
* 241 3259
s 4396
= 7 4397
imp 4398 89
all 4399
imp 4400 89
* 1 4397
+ 4402 5
= 3532 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4401 4408
imp 4409 89
imp 4410 598
imp 4411 89
imp 4412 89
imp 4395 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 628
imp 4422 89
imp 4423 89
imp 336 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 1009 4432
all 4433
imp 4434 89
imp 1004 4435
imp 4436 89
imp 4437 89
imp 371 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4390 847
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 3611
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 628
imp 4460 89
imp 4461 89
imp 336 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 1009 4470
all 4471
imp 4472 89
imp 554 4473
imp 4474 89
imp 4475 89
imp 371 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 1223
imp 4446 4485
imp 4322 4486
all 4487
all 4488
all 4489
imp 4243 4490
* 539 710
s 4492
= 169 4493
imp 4494 89
all 4495
imp 4496 89
* 1 4493
+ 4498 17
= 466 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4497 4504
imp 4505 89
imp 4506 1803
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
* 539 1253
s 4515
= 7 4516
imp 4517 89
all 4518
imp 4519 89
* 1 4516
+ 4521 5
= 1036 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4520 4527
imp 4528 89
imp 4529 1864
imp 4530 89
imp 4531 89
imp 1847 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4038 598
imp 4541 89
imp 4542 89
imp 1880 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 1223
imp 4540 4552
imp 4514 4553
imp 1752 4554
all 4555
all 4556
all 4557
all 4558
= 169 3084
imp 4560 89
all 4561
imp 4562 89
+ 3089 17
= 1253 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4563 4569
imp 4570 89
imp 4571 1095
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 628
imp 4580 89
imp 4581 89
imp 336 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 1009 4590
all 4591
imp 4592 89
imp 1926 4593
imp 4594 89
imp 4595 89
imp 371 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
* 241 3532
s 4605
= 7 4606
imp 4607 89
all 4608
imp 4609 89
* 1 4606
+ 4611 5
= 3794 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4610 4617
imp 4618 89
imp 4619 598
imp 4620 89
imp 4621 89
imp 1435 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 628
imp 4631 89
imp 4632 89
imp 336 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 1009 4641
all 4642
imp 4643 89
imp 1004 4644
imp 4645 89
imp 4646 89
imp 371 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 1679 3873
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 628
imp 4664 89
imp 4665 89
imp 336 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 1009 4674
all 4675
imp 4676 89
imp 554 4677
imp 4678 89
imp 4679 89
imp 371 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 1223
imp 4655 4689
imp 4604 4690
all 4691
all 4692
all 4693
imp 4559 4694
all 4695
= 681 1760
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 1758 4701
imp 4702 89
imp 4703 1803
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
* 539 1036
s 4712
= 7 4713
imp 4714 89
all 4715
imp 4716 89
* 1 4713
+ 4718 5
= 1374 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4717 4724
imp 4725 89
imp 4726 1864
imp 4727 89
imp 4728 89
imp 1847 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4193 598
imp 4738 89
imp 4739 89
imp 1880 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 1223
imp 4737 4749
imp 4711 4750
imp 1752 4751
all 4752
all 4753
all 4754
all 4755
= 1036 1017
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 1015 4761
imp 4762 89
imp 4763 1095
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 628
imp 4772 89
imp 4773 89
imp 336 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 1009 4782
all 4783
imp 4784 89
imp 1926 4785
imp 4786 89
imp 4787 89
imp 371 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
* 241 3794
s 4797
= 7 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 5
= 4334 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
imp 4811 598
imp 4812 89
imp 4813 89
imp 1435 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 628
imp 4823 89
imp 4824 89
imp 336 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 1009 4833
all 4834
imp 4835 89
imp 1004 4836
imp 4837 89
imp 4838 89
imp 371 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 1679 4413
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 628
imp 4856 89
imp 4857 89
imp 336 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 1009 4866
all 4867
imp 4868 89
imp 554 4869
imp 4870 89
imp 4871 89
imp 371 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 1223
imp 4847 4881
imp 4796 4882
all 4883
all 4884
all 4885
imp 4756 4886
all 4887
all 4888
* 539 1374
s 4890
= 7 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 5
= 3259 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
imp 4904 1864
imp 4905 89
imp 4906 89
imp 1847 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4529 598
imp 4916 89
imp 4917 89
imp 1880 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 1223
imp 4915 4927
imp 1811 4928
imp 1752 4929
all 4930
all 4931
all 4932
all 4933
* 241 4334
s 4935
= 7 4936
imp 4937 89
all 4938
imp 4939 89
v n26
* 1 4936
+ 4942 5
= 4941 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4940 4948
imp 4949 89
imp 4950 598
imp 4951 89
imp 4952 89
imp 1435 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 628
imp 4962 89
imp 4963 89
imp 336 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 1009 4972
all 4973
imp 4974 89
imp 1004 4975
imp 4976 89
imp 4977 89
imp 371 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 1679 4622
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 628
imp 4995 89
imp 4996 89
imp 336 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 1009 5005
all 5006
imp 5007 89
imp 554 5008
imp 5009 89
imp 5010 89
imp 371 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 1223
imp 4986 5020
imp 1937 5021
all 5022
all 5023
all 5024
imp 4934 5025
all 5026
all 5027
all 5028
* 539 3259
s 5030
= 7 5031
imp 5032 89
all 5033
imp 5034 89
* 1 5031
+ 5036 5
= 3532 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5035 5042
imp 5043 89
imp 5044 1864
imp 5045 89
imp 5046 89
imp 1847 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
= 1374 1888
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 1886 5060
imp 5061 89
imp 5062 598
imp 5063 89
imp 5064 89
imp 1880 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 1223
imp 5055 5074
imp 1811 5075
imp 1752 5076
all 5077
all 5078
all 5079
all 5080
* 241 4941
s 5082
= 7 5083
imp 5084 89
all 5085
imp 5086 89
v n27
* 1 5083
+ 5089 5
= 5088 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5087 5095
imp 5096 89
imp 5097 598
imp 5098 89
imp 5099 89
imp 1435 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 628
imp 5109 89
imp 5110 89
imp 336 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 1009 5119
all 5120
imp 5121 89
imp 1004 5122
imp 5123 89
imp 5124 89
imp 371 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
= 4334 1996
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 1994 5138
imp 5139 89
imp 5140 598
imp 5141 89
imp 5142 89
imp 1679 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 628
imp 5152 89
imp 5153 89
imp 336 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 1009 5162
all 5163
imp 5164 89
imp 554 5165
imp 5166 89
imp 5167 89
imp 371 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 1223
imp 5133 5177
imp 1937 5178
all 5179
all 5180
all 5181
imp 5081 5182
all 5183
all 5184
all 5185
all 5186
* 539 3532
s 5188
= 7 5189
imp 5190 89
all 5191
imp 5192 89
* 1 5189
+ 5194 5
= 3794 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 5193 5200
imp 5201 89
imp 5202 1864
imp 5203 89
imp 5204 89
imp 1847 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 1907
imp 1811 5214
imp 1752 5215
all 5216
all 5217
all 5218
all 5219
* 241 5088
s 5221
= 7 5222
imp 5223 89
all 5224
imp 5225 89
v n28
* 1 5222
+ 5228 5
= 5227 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5226 5234
imp 5235 89
imp 5236 598
imp 5237 89
imp 5238 89
imp 1435 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 628
imp 5248 89
imp 5249 89
imp 336 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 1009 5258
all 5259
imp 5260 89
imp 1004 5261
imp 5262 89
imp 5263 89
imp 371 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 2040
imp 1937 5273
all 5274
all 5275
all 5276
imp 5220 5277
all 5278
all 5279
all 5280
all 5281
all 5282
= 4334 1855
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 1853 5288
imp 5289 89
imp 5290 1864
imp 5291 89
imp 5292 89
imp 1847 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 1907
imp 1811 5302
imp 1752 5303
all 5304
all 5305
all 5306
all 5307
v n29
= 5309 1945
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 1943 5314
imp 5315 89
imp 5316 598
imp 5317 89
imp 5318 89
imp 1435 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 628
imp 5328 89
imp 5329 89
imp 336 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 1009 5338
all 5339
imp 5340 89
imp 1004 5341
imp 5342 89
imp 5343 89
imp 371 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 2040
imp 1937 5353
all 5354
all 5355
all 5356
imp 5308 5357
all 5358
all 5359
all 5360
all 5361
all 5362
all 5363
hyp
spec 2053 396 5365
spec 5364 389 5366
spec 5283 406 5367
spec 5187 419 5368
spec 5029 538 5369
spec 4889 240 5370
spec 4696 127 5371
spec 4491 112 5372
* 168 421
s 5374
= 7 5375
imp 5376 89
all 5377
imp 5378 89
* 1 5375
+ 5380 5
= 495 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5379 5386
imp 5387 89
* 238 1253
s 5389
= 169 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 17
= 1036 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
* 238 437
s 5404
= 7 5405
imp 5406 89
all 5407
imp 5408 89
* 1 5405
+ 5410 5
= 673 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5409 5416
imp 5417 89
imp 5418 2972
imp 5419 89
imp 5420 89
imp 5403 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5388 5429
imp 714 5430
all 5431
all 5432
= 239 421
imp 5434 89
all 5435
imp 5436 89
= 465 495
imp 5438 89
all 5439
imp 5440 89
* 168 495
s 5442
= 7 5443
imp 5444 89
all 5445
imp 5446 89
* 1 5443
+ 5448 5
= 710 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5447 5454
imp 5455 89
* 238 1036
s 5457
= 169 5458
imp 5459 89
all 5460
imp 5461 89
* 1 5458
+ 5463 17
= 1374 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5462 5469
imp 5470 89
* 238 673
s 5472
= 7 5473
imp 5474 89
all 5475
imp 5476 89
* 1 5473
+ 5478 5
= 1253 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5477 5484
imp 5485 89
imp 5486 2972
imp 5487 89
imp 5488 89
imp 5471 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5456 5497
imp 1159 5498
all 5499
all 5500
* 1144 495
s 5502
= 169 5503
imp 5504 89
all 5505
imp 5506 89
* 1 5503
+ 5508 17
= 710 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5507 5514
imp 5515 89
= 240 59
imp 5517 89
imp 4018 5518
imp 5519 89
imp 5520 89
imp 5516 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
= 1363 419
imp 5530 89
all 5531
imp 5532 89
imp 5533 191
+ 419 1
= 5535 495
imp 5536 89
all 5537
imp 5538 89
+ 396 112
= 5540 681
= 239 1507
imp 5542 89
all 5543
imp 5544 89
+ 1512 127
= 17 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5545 5551
imp 5552 89
imp 5553 89
imp 1504 5554
imp 5555 89
imp 5556 89
imp 436 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 572
imp 5566 89
imp 5567 89
imp 1409 5568
imp 5569 89
imp 5570 89
imp 5541 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5539 5585
imp 5586 89
imp 5534 5587
imp 5588 89
= 419 770
imp 5590 89
all 5591
imp 5592 89
imp 5593 775
imp 5593 89
imp 5595 778
imp 5596 89
imp 5594 5597
imp 5598 89
imp 5599 89
imp 5589 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
* 1144 673
s 5606
= 7 5607
imp 5608 89
all 5609
imp 5610 89
* 1 5607
+ 5612 5
= 1253 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 5611 5618
imp 5619 89
imp 5620 1800
imp 5621 89
imp 5622 89
imp 5605 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5595 775
imp 5593 778
imp 5633 89
imp 5632 5634
imp 5635 89
imp 5636 89
imp 5589 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
* 1144 681
s 5643
= 7 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 5
= 437 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
imp 5657 598
imp 5658 89
imp 5659 89
imp 5642 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 3422
imp 5631 5669
imp 5529 5670
imp 5501 5671
imp 5441 5672
= 3134 710
imp 5674 89
all 5675
imp 5676 89
* 168 710
s 5678
= 7 5679
imp 5680 89
all 5681
imp 5682 89
* 1 5679
+ 5684 5
= 466 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5683 5690
imp 5691 89
* 238 1374
s 5693
= 169 5694
imp 5695 89
all 5696
imp 5697 89
* 1 5694
+ 5699 17
= 3259 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5698 5705
imp 5706 89
= 7 5390
imp 5708 89
all 5709
imp 5710 89
+ 5395 5
= 1036 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5711 5717
imp 5718 89
imp 5719 2972
imp 5720 89
imp 5721 89
imp 5707 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5692 5730
imp 1501 5731
all 5732
all 5733
* 1484 710
s 5735
= 169 5736
imp 5737 89
all 5738
imp 5739 89
* 1 5736
+ 5741 17
= 466 5742
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 5740 5747
imp 5748 89
= 538 59
imp 5750 89
imp 5589 5751
imp 5752 89
imp 5753 89
imp 5749 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
= 3248 406
imp 5763 89
all 5764
imp 5765 89
imp 5766 191
+ 406 1
= 5768 710
imp 5769 89
all 5770
imp 5771 89
+ 421 112
= 5773 437
= 239 469
imp 5775 89
all 5776
imp 5777 89
+ 474 127
= 17 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5778 5784
imp 5785 89
imp 5786 89
imp 464 5787
imp 5788 89
imp 5789 89
imp 436 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 572
imp 5799 89
imp 5800 89
imp 3294 5801
imp 5802 89
imp 5803 89
imp 5774 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5772 5818
imp 5819 89
imp 5767 5820
imp 5821 89
= 406 770
imp 5823 89
all 5824
imp 5825 89
imp 5826 775
imp 5826 89
imp 5828 778
imp 5829 89
imp 5827 5830
imp 5831 89
imp 5832 89
imp 5822 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
* 1484 1253
s 5839
= 7 5840
imp 5841 89
all 5842
imp 5843 89
* 1 5840
+ 5845 5
= 1036 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5844 5851
imp 5852 89
imp 5853 1864
imp 5854 89
imp 5855 89
imp 5838 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5828 775
imp 5826 778
imp 5866 89
imp 5865 5867
imp 5868 89
imp 5869 89
imp 5822 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
* 1484 437
s 5876
= 7 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 5
= 673 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
imp 5890 598
imp 5891 89
imp 5892 89
imp 5875 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 3695
imp 5864 5902
imp 5762 5903
imp 5734 5904
imp 5677 5905
all 5906
= 1145 466
imp 5908 89
all 5909
imp 5910 89
* 168 466
s 5912
= 7 5913
imp 5914 89
all 5915
imp 5916 89
* 1 5913
+ 5918 5
= 681 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5917 5924
imp 5925 89
* 238 3259
s 5927
= 169 5928
imp 5929 89
all 5930
imp 5931 89
* 1 5928
+ 5933 17
= 3532 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5932 5939
imp 5940 89
= 7 5458
imp 5942 89
all 5943
imp 5944 89
+ 5463 5
= 1374 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5945 5951
imp 5952 89
imp 5953 2972
imp 5954 89
imp 5955 89
imp 5941 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5926 5964
imp 441 5965
all 5966
all 5967
* 407 466
s 5969
= 169 5970
imp 5971 89
all 5972
imp 5973 89
* 1 5970
+ 5975 17
= 681 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5974 5981
imp 5982 89
imp 5822 1800
imp 5984 89
imp 5985 89
imp 5983 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
= 3521 389
imp 5995 89
all 5996
imp 5997 89
imp 5998 191
+ 389 1
= 6000 466
imp 6001 89
all 6002
imp 6003 89
+ 495 112
= 6005 673
= 239 684
imp 6007 89
all 6008
imp 6009 89
+ 689 127
= 17 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 89
imp 680 6019
imp 6020 89
imp 6021 89
imp 436 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 572
imp 6031 89
imp 6032 89
imp 3567 6033
imp 6034 89
imp 6035 89
imp 6006 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6004 6050
imp 6051 89
imp 5999 6052
imp 6053 89
= 389 770
imp 6055 89
all 6056
imp 6057 89
imp 6058 775
imp 6058 89
imp 6060 778
imp 6061 89
imp 6059 6062
imp 6063 89
imp 6064 89
imp 6054 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
* 407 1036
s 6071
= 7 6072
imp 6073 89
all 6074
imp 6075 89
* 1 6072
+ 6077 5
= 1374 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6076 6083
imp 6084 89
imp 6085 1864
imp 6086 89
imp 6087 89
imp 6070 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6060 775
imp 6058 778
imp 6098 89
imp 6097 6099
imp 6100 89
imp 6101 89
imp 6054 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
* 407 673
s 6108
= 7 6109
imp 6110 89
all 6111
imp 6112 89
* 1 6109
+ 6114 5
= 1253 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6113 6120
imp 6121 89
imp 6122 598
imp 6123 89
imp 6124 89
imp 6107 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 1223
imp 6096 6134
imp 5994 6135
imp 5968 6136
imp 5911 6137
all 6138
all 6139
= 239 681
imp 6141 89
all 6142
imp 6143 89
* 168 681
s 6145
= 7 6146
imp 6147 89
all 6148
imp 6149 89
* 1 6146
+ 6151 5
= 437 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6150 6157
imp 6158 89
* 238 3532
s 6160
= 169 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 17
= 3794 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
= 7 5694
imp 6175 89
all 6176
imp 6177 89
+ 5699 5
= 3259 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6178 6184
imp 6185 89
imp 6186 2972
imp 6187 89
imp 6188 89
imp 6174 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6159 6197
imp 677 6198
all 6199
all 6200
= 169 4211
imp 6202 89
all 6203
imp 6204 89
+ 4216 17
= 437 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6205 6211
imp 6212 89
imp 3588 1800
imp 6214 89
imp 6215 89
imp 6213 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
= 3783 1005
imp 6225 89
all 6226
imp 6227 89
imp 6228 191
= 1491 681
imp 6230 89
all 6231
imp 6232 89
= 1496 1253
imp 3829 1559
imp 6235 89
imp 6236 89
imp 6234 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6233 6251
imp 6252 89
imp 6229 6253
imp 6254 89
imp 6255 1591
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 4907
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6255 1718
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 4918
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 1223
imp 6268 6282
imp 6224 6283
imp 6201 6284
imp 6144 6285
all 6286
all 6287
all 6288
= 239 437
imp 6290 89
all 6291
imp 6292 89
* 168 437
s 6294
= 7 6295
imp 6296 89
all 6297
imp 6298 89
* 1 6295
+ 6300 5
= 673 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6299 6306
imp 6307 89
* 238 3794
s 6309
= 169 6310
imp 6311 89
all 6312
imp 6313 89
* 1 6310
+ 6315 17
= 4334 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6314 6321
imp 6322 89
= 7 5928
imp 6324 89
all 6325
imp 6326 89
+ 5933 5
= 3532 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6327 6333
imp 6334 89
imp 6335 2972
imp 6336 89
imp 6337 89
imp 6323 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6308 6346
imp 1257 6347
all 6348
all 6349
= 169 4025
imp 6351 89
all 6352
imp 6353 89
+ 4030 17
= 673 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6354 6360
imp 6361 89
imp 6362 2990
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 1596 5047
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 4726 598
imp 6379 89
imp 6380 89
imp 1723 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 1223
imp 6378 6390
imp 6370 6391
imp 6350 6392
imp 6293 6393
all 6394
all 6395
all 6396
all 6397
= 239 673
imp 6399 89
all 6400
imp 6401 89
= 1253 2456
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 2454 6407
imp 6408 89
* 238 4334
s 6410
= 169 6411
imp 6412 89
all 6413
imp 6414 89
* 1 6411
+ 6416 17
= 4941 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6415 6422
imp 6423 89
= 7 6161
imp 6425 89
all 6426
imp 6427 89
+ 6166 5
= 3794 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6428 6434
imp 6435 89
imp 6436 2972
imp 6437 89
imp 6438 89
imp 6424 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6409 6447
imp 1040 6448
all 6449
all 6450
= 1253 1136
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 1134 6456
imp 6457 89
imp 6458 2990
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 1596 5205
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 4904 598
imp 6475 89
imp 6476 89
imp 1723 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 1223
imp 6474 6486
imp 6466 6487
imp 6451 6488
imp 6402 6489
all 6490
all 6491
all 6492
all 6493
all 6494
= 239 1253
imp 6496 89
all 6497
imp 6498 89
* 238 4941
s 6500
= 169 6501
imp 6502 89
all 6503
imp 6504 89
* 1 6501
+ 6506 17
= 5088 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6505 6512
imp 6513 89
= 7 6310
imp 6515 89
all 6516
imp 6517 89
+ 6315 5
= 4334 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6518 6524
imp 6525 89
imp 6526 2972
imp 6527 89
imp 6528 89
imp 6514 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 2463 6537
imp 1378 6538
all 6539
all 6540
* 539 3794
s 6542
= 7 6543
imp 6544 89
all 6545
imp 6546 89
* 1 6543
+ 6548 5
= 4334 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6547 6554
imp 6555 89
imp 6556 1864
imp 6557 89
imp 6558 89
imp 1596 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 5044 598
imp 6568 89
imp 6569 89
imp 1723 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 1223
imp 6567 6579
imp 2998 6580
imp 6541 6581
imp 6499 6582
all 6583
all 6584
all 6585
all 6586
all 6587
all 6588
* 238 5088
s 6590
= 169 6591
imp 6592 89
all 6593
imp 6594 89
* 1 6591
+ 6596 17
= 5227 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6595 6602
imp 6603 89
= 7 6411
imp 6605 89
all 6606
imp 6607 89
+ 6416 5
= 4941 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6608 6614
imp 6615 89
imp 6616 2972
imp 6617 89
imp 6618 89
imp 6604 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 2463 6627
imp 2720 6628
all 6629
all 6630
* 539 4334
s 6632
= 7 6633
imp 6634 89
all 6635
imp 6636 89
* 1 6633
+ 6638 5
= 4941 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6637 6644
imp 6645 89
imp 6646 1864
imp 6647 89
imp 6648 89
imp 1596 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 5202 598
imp 6658 89
imp 6659 89
imp 1723 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 1223
imp 6657 6669
imp 2998 6670
imp 6631 6671
imp 2931 6672
all 6673
all 6674
all 6675
all 6676
all 6677
all 6678
all 6679
* 238 5227
s 6681
= 169 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 17
= 5309 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
= 5088 2954
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 2952 6700
imp 6701 89
imp 6702 2972
imp 6703 89
imp 6704 89
imp 6695 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 2463 6713
imp 2720 6714
all 6715
all 6716
* 539 4941
s 6718
= 7 6719
imp 6720 89
all 6721
imp 6722 89
* 1 6719
+ 6724 5
= 5088 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6723 6730
imp 6731 89
imp 6732 1864
imp 6733 89
imp 6734 89
imp 1596 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
= 4334 1888
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 1886 6748
imp 6749 89
imp 6750 598
imp 6751 89
imp 6752 89
imp 1723 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 1223
imp 6743 6762
imp 2998 6763
imp 6717 6764
imp 2931 6765
all 6766
all 6767
all 6768
all 6769
all 6770
all 6771
all 6772
all 6773
* 238 5309
s 6775
= 169 6776
imp 6777 89
all 6778
imp 6779 89
v n30
* 1 6776
+ 6782 17
= 6781 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6780 6788
imp 6789 89
imp 6790 2975
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 2463 6798
imp 2720 6799
all 6800
all 6801
* 539 5088
s 6803
= 7 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 5
= 5227 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
imp 6817 1864
imp 6818 89
imp 6819 89
imp 1596 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 3015
imp 2998 6829
imp 6802 6830
imp 2931 6831
all 6832
all 6833
all 6834
all 6835
all 6836
all 6837
all 6838
all 6839
all 6840
v n31
= 6842 2939
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 2937 6847
imp 6848 89
imp 6849 2975
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 2463 6857
imp 2720 6858
all 6859
all 6860
= 5309 1855
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 1853 6866
imp 6867 89
imp 6868 1864
imp 6869 89
imp 6870 89
imp 1596 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 3015
imp 2998 6880
imp 6861 6881
imp 2931 6882
all 6883
all 6884
all 6885
all 6886
all 6887
all 6888
all 6889
all 6890
all 6891
all 6892
spec 3030 466 5365
spec 6893 710 6894
spec 6841 495 6895
spec 6774 421 6896
spec 6680 396 6897
spec 6589 389 6898
spec 6495 406 6899
spec 6398 419 6900
spec 6289 112 6901
spec 6140 17 6902
spec 5907 5 6903
spec 5673 1 6904
= 5535 421
imp 6906 89
all 6907
imp 6908 89
= 465 406
imp 6910 89
all 6911
imp 6912 89
= 5768 5
imp 6914 89
all 6915
imp 6916 89
= 465 5
imp 6918 89
all 6919
imp 6920 89
imp 6917 6921
imp 6913 6922
= 3134 17
imp 6924 89
all 6925
imp 6926 89
= 3134 5
imp 6928 89
all 6929
imp 6930 89
imp 108 6931
imp 6927 6932
all 6933
spec 125 261 5365
spec 6934 1005 6935
spec 6923 396 6936
mp 2931 6937 5365
mp 6909 6938 5365
mp 5437 6905 6939
mp 5433 6940 5365
mp 3987 6941 5365
mp 4049 6942 5365
mp 4080 6943 5365
intro 6944
intro 6945
intro 6946
intro 6947
gen 6948
gen 6949
gen 6950
gen 6951
mp 4088 5373 6952
spec 3961 17 6953
spec 3699 5 6954
spec 3425 1 6955
mp 1937 6956 5365
mp 3133 6957 5365
mp 3082 6958 5365
intro 6959
intro 6960
intro 6961
intro 6962
intro 6963
gen 6964
gen 6965
gen 6966
gen 6967
gen 6968
gen 6969
gen 6970
gen 6971
gen 6972
gen 6973
gen 6974
gen 6975
intro 6976
= 112 18
+ 112 17
= 127 6979
* 1484 466
s 6981
= 169 6982
imp 6983 89
all 6984
imp 6985 89
* 1 6982
+ 6987 17
= 681 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
* 1484 495
s 6996
= 7 6997
imp 6998 89
all 6999
imp 7000 89
* 1 6997
+ 7002 5
= 710 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7001 7008
imp 7009 89
= 112 5
imp 5593 7011
= 112 1
imp 5595 7013
imp 7014 89
imp 7012 7015
imp 7016 89
imp 7017 89
imp 7010 7018
imp 7019 89
imp 7020 89
imp 6995 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
= 3134 389
imp 7029 89
all 7030
imp 7031 89
= 1145 396
imp 7033 89
all 7034
imp 7035 89
* 1144 406
s 7037
= 7 7038
imp 7039 89
all 7040
imp 7041 89
* 1 7038
+ 7043 5
= 389 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
* 407 681
s 7052
= 169 7053
imp 7054 89
all 7055
imp 7056 89
* 1 7053
+ 7058 17
= 437 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7057 7064
imp 7065 89
* 407 710
s 7067
= 7 7068
imp 7069 89
all 7070
imp 7071 89
* 1 7068
+ 7073 5
= 466 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 7072 7079
imp 7080 89
imp 5826 37
imp 5865 89
imp 7082 7083
imp 7084 89
imp 7085 89
imp 7081 7086
imp 7087 89
imp 7088 89
imp 7066 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7051 7097
imp 7036 7098
* 168 389
s 7100
= 7 7101
imp 7102 89
all 7103
imp 7104 89
* 1 7101
+ 7106 5
= 396 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
= 169 5405
imp 7115 89
all 7116
imp 7117 89
+ 5410 17
= 673 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
= 7 2933
imp 7127 89
all 7128
imp 7129 89
+ 2938 5
= 681 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7130 7136
imp 7137 89
imp 7138 2972
imp 7139 89
imp 7140 89
imp 7126 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7114 7149
imp 2812 7150
all 7151
spec 7152 240 5365
spec 7099 5 7153
mp 7032 7154 5365
mp 1143 7155 5365
+ 127 112
= 240 7157
+ 240 127
= 538 7159
= 1025 396
imp 7161 89
all 7162
imp 7163 89
imp 7164 191
+ 396 1
= 7166 421
imp 7167 89
all 7168
imp 7169 89
+ 710 112
= 7171 466
= 239 1263
imp 7173 89
all 7174
imp 7175 89
+ 1268 127
= 17 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7176 7182
imp 7183 89
imp 7184 89
imp 1260 7185
imp 7186 89
imp 7187 89
imp 436 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 572
imp 7197 89
imp 7198 89
imp 1071 7199
imp 7200 89
imp 7201 89
imp 7172 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7170 7216
imp 7217 89
imp 7165 7218
imp 7219 89
= 396 770
imp 7221 89
all 7222
imp 7223 89
imp 7224 775
imp 7224 89
imp 7226 778
imp 7227 89
imp 7225 7228
imp 7229 89
imp 7230 89
imp 7220 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
* 659 437
s 7237
= 7 7238
imp 7239 89
all 7240
imp 7241 89
* 1 7238
+ 7243 5
= 673 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7242 7249
imp 7250 89
= 1005 59
imp 7252 89
imp 7251 7253
imp 7254 89
imp 7255 89
imp 7236 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
+ 538 240
= 1005 7264
+ 1005 538
= 419 7266
+ 419 1005
= 406 7268
= 3521 710
imp 7270 89
all 7271
imp 7272 89
imp 7273 191
+ 710 1
= 7275 466
imp 7276 89
all 7277
imp 7278 89
+ 437 112
= 7280 673
= 239 3269
imp 7282 89
all 7283
imp 7284 89
+ 3274 127
= 17 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7285 7291
imp 7292 89
imp 7293 89
imp 3266 7294
imp 7295 89
imp 7296 89
imp 436 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 572
imp 7306 89
imp 7307 89
imp 3567 7308
imp 7309 89
imp 7310 89
imp 7281 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7279 7325
imp 7326 89
imp 7274 7327
imp 7328 89
= 710 770
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 7334 775
imp 7333 778
imp 7336 89
imp 7335 7337
imp 7338 89
imp 7339 89
imp 7329 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
* 1163 673
s 7346
= 7 7347
imp 7348 89
all 7349
imp 7350 89
* 1 7347
+ 7352 5
= 1253 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7351 7358
imp 7359 89
= 406 59
imp 7361 89
imp 7360 7362
imp 7363 89
imp 7364 89
imp 7345 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
+ 406 419
= 389 7373
+ 389 406
= 396 7375
+ 396 389
= 421 7377
= 406 538
= 240 0
= 495 1
* 406 419
* 389 406
= 7383 1
* 538 419
* 1005 406
= 7386 1
= 69 1
= 2178 1
= 396 1
+ 0 389
+ 1 396
+ 421 396
= 7392 7393
= 1 421
= 421 1
* 240 127
* 1 240
= 7398 0
= 1 538
mp 7334 5365 5365
refl 240
law 7402
subst 7400 240 0 7401 7403
spec 49 127 5365
subst 7399 0 240 7404 7405
subst 7396 7397 0 7406 5365
refl 396
law 7408
subst 7395 396 0 7407 7409
refl 0
law 7411
subst 191 0 396 7410 7412
refl 7377
law 7414
subst 7394 396 0 7413 7415
+ 0 396
= 1 7417
spec 3 389 5365
refl 7391
law 7420
subst 7418 7391 389 7419 7421
subst 7390 7391 7377 7416 7422
= 1 396
refl 389
law 7425
subst 7424 389 69 5365 7426
subst 7389 389 7377 7423 7427
= 70 2178
= 1 5
= 1 112
refl 17
law 7432
subst 7431 17 1 7401 7433
refl 1
law 7435
subst 7430 1 17 7434 7436
= 1 2178
* 5 17
* 1 112
= 2099 7440
spec 66 17 5365
spec 7441 5 7442
refl 69
law 7444
subst 7438 69 7439 7443 7445
subst 7429 17 1 7437 7446
subst 7388 69 7377 7428 7447
* 1 406
= 7449 69
= 1 1005
* 1505 1253
s 7452
= 169 7453
imp 7454 89
all 7455
imp 7456 89
* 1 7453
+ 7458 17
= 1036 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7457 7464
imp 7465 89
= 1145 7453
imp 7467 89
all 7468
imp 7469 89
+ 7458 1005
= 1036 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
* 467 1036
s 7479
= 1485 7480
imp 7481 89
all 7482
imp 7483 89
* 1 7480
+ 7485 419
= 1374 7486
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 7484 7491
imp 7492 89
= 7 7480
imp 7494 89
all 7495
imp 7496 89
+ 7485 5
= 1374 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 7497 7503
imp 7504 89
= 1005 1
imp 7505 7506
imp 7493 7507
* 682 1374
s 7509
= 169 7510
imp 7511 89
all 7512
imp 7513 89
* 1 7510
+ 7515 17
= 3259 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7514 7521
imp 7522 89
= 7 7510
imp 7524 89
all 7525
imp 7526 89
+ 7515 5
= 3259 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7527 7533
imp 7534 89
imp 7535 104
imp 7523 7536
all 7537
* 261 3259
s 7539
= 169 7540
imp 7541 89
all 7542
imp 7543 89
* 1 7540
+ 7545 17
= 3532 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7544 7551
imp 7552 89
= 7 7540
imp 7554 89
all 7555
imp 7556 89
+ 7545 5
= 3532 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7557 7563
imp 7564 89
imp 7565 104
imp 7553 7566
all 7567
all 7568
= 3794 329
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 327 7574
imp 7575 89
= 3794 341
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 340 7581
imp 7582 89
imp 7583 104
imp 7576 7584
all 7585
all 7586
all 7587
spec 354 1253 5365
spec 7588 673 7589
spec 7569 495 7590
spec 7538 538 7591
spec 7508 5 7592
mp 7478 7593 5365
mp 7466 7594 5365
refl 538
law 7596
subst 7451 538 5 7595 7597
= 70 69
= 1 406
= 419 0
imp 7273 7601
* 59 421
= 7603 17
imp 7604 89
imp 566 7605
imp 7606 89
imp 7607 89
imp 7305 7608
imp 7609 89
imp 7610 89
imp 3567 7611
imp 7612 89
imp 7613 89
imp 7281 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7279 7628
imp 7629 89
imp 7602 7630
imp 7631 89
= 3783 466
imp 7633 89
all 7634
imp 7635 89
imp 7636 2801
+ 466 1
= 7638 681
imp 7639 89
all 7640
imp 7641 89
+ 673 112
= 7643 1253
= 239 3542
imp 7645 89
all 7646
imp 7647 89
+ 3547 127
= 17 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 7648 7654
imp 7655 89
imp 7656 89
imp 3539 7657
imp 7658 89
imp 7659 89
imp 436 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 2872
imp 7669 89
imp 7670 89
imp 3829 7671
imp 7672 89
imp 7673 89
imp 7644 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7642 7688
imp 7689 89
imp 7637 7690
imp 7691 89
imp 7636 191
imp 7668 572
imp 7694 89
imp 7695 89
imp 3829 7696
imp 7697 89
imp 7698 89
imp 7644 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7642 7713
imp 7714 89
imp 7693 7715
imp 7716 89
imp 7717 104
imp 7692 7718
= 4323 681
imp 7720 89
all 7721
imp 7722 89
imp 7723 2801
+ 681 1
= 7725 437
imp 7726 89
all 7727
imp 7728 89
+ 1253 112
= 7730 1036
= 239 3804
imp 7732 89
all 7733
imp 7734 89
+ 3809 127
= 17 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 7743 89
imp 3801 7744
imp 7745 89
imp 7746 89
imp 436 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 2872
imp 7756 89
imp 7757 89
imp 4369 7758
imp 7759 89
imp 7760 89
imp 7731 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7729 7775
imp 7776 89
imp 7724 7777
imp 7778 89
imp 7723 191
imp 7755 572
imp 7781 89
imp 7782 89
imp 4369 7783
imp 7784 89
imp 7785 89
imp 7731 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7729 7800
imp 7801 89
imp 7780 7802
imp 7803 89
imp 7804 104
imp 7779 7805
all 7806
+ 1044 1
= 7808 112
imp 7809 89
all 7810
imp 7811 89
imp 7812 2801
= 113 673
imp 7814 89
all 7815
imp 7816 89
= 2807 1374
= 169 4941
imp 7819 89
all 7820
imp 7821 89
imp 7822 461
all 7823
all 7824
s 3794
* 7826 5
s 7827
= 465 7828
imp 7829 89
all 7830
imp 7831 89
* 1 7828
+ 7833 240
= 17 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7832 7839
imp 7840 89
imp 7841 89
imp 7825 7842
imp 7843 89
imp 7844 89
imp 436 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 2875
imp 7854 89
imp 7855 89
imp 7818 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7817 7870
imp 7871 89
imp 7813 7872
imp 7873 89
imp 7812 191
imp 7853 2900
imp 7876 89
imp 7877 89
imp 7818 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7817 7892
imp 7893 89
imp 7875 7894
imp 7895 89
imp 7896 104
imp 7874 7897
all 7898
all 7899
spec 2926 710 5365
spec 7900 495 7901
spec 7807 1 7902
spec 7719 419 7903
mp 7329 7904 5365
mp 7632 7905 5365
subst 7430 1 419 7906 7436
refl 419
law 7908
subst 7600 419 1 7907 7909
refl 59
law 7911
subst 7599 1 419 7910 7912
subst 7450 5 538 7598 7913
subst 7387 59 7377 7448 7914
= 7449 7386
= 1 389
refl 406
law 7918
subst 7917 406 538 7401 7919
refl 7385
law 7921
subst 7916 538 406 7920 7922
subst 7384 7385 7377 7915 7923
subst 7381 7382 7377 7924 5365
intro 7925
mp 775 7926 7401
intro 7927
mp 7380 7928 7401
intro 7929
mp 7379 7930 7401
mp 7378 5365 7931
intro 7932
= 406 1005
= 240 112
* 1005 419
* 419 406
= 7937 1
* 127 112
= 7397 1
* 538 240
= 7941 1
+ 396 0
+ 421 1
= 7944 7393
* 1 17
= 7946 0
mp 7333 5365 5365
subst 7431 17 0 7948 7433
spec 49 5 5365
subst 7947 0 17 7949 7950
subst 7390 69 0 7951 5365
subst 7424 389 0 7952 7426
subst 191 0 389 7953 7412
subst 7945 389 0 7954 7415
+ 421 0
= 1 7956
add0 396
law 7958
refl 7943
law 7960
subst 7957 7943 396 7959 7961
subst 7396 7943 7377 7955 7962
subst 7395 396 7397 5365 7409
subst 7942 396 7377 7963 7964
* 240 1
= 7966 7941
= 1 127
subst 7400 240 112 7948 7403
refl 112
law 7970
subst 7968 112 240 7969 7971
= 1 7941
* 127 240
* 538 1
* 1 538
= 7975 7976
spec 66 240 5365
spec 7977 127 7978
refl 7397
law 7980
subst 7973 7397 7974 7979 7981
subst 7967 240 112 7972 7982
subst 7940 7397 7377 7965 7983
= 7449 7397
= 1 419
* 1505 1374
s 7987
= 465 7988
imp 7989 89
all 7990
imp 7991 89
* 1 7988
+ 7993 240
= 3259 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7992 7999
imp 8000 89
= 1485 7988
imp 8002 89
all 8003
imp 8004 89
+ 7993 419
= 3259 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8005 8011
imp 8012 89
* 467 3259
s 8014
= 408 8015
imp 8016 89
all 8017
imp 8018 89
* 1 8015
+ 8020 406
= 3532 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8019 8026
imp 8027 89
= 7 8015
imp 8029 89
all 8030
imp 8031 89
+ 8020 5
= 3532 8033
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8032 8038
imp 8039 89
= 419 1
imp 8040 8041
imp 8028 8042
* 682 3532
s 8044
= 169 8045
imp 8046 89
all 8047
imp 8048 89
* 1 8045
+ 8050 17
= 3794 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8049 8056
imp 8057 89
= 7 8045
imp 8059 89
all 8060
imp 8061 89
+ 8050 5
= 3794 8063
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 8062 8068
imp 8069 89
imp 8070 104
imp 8058 8071
all 8072
* 261 3794
s 8074
= 169 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 17
= 4334 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
= 7 8075
imp 8089 89
all 8090
imp 8091 89
+ 8080 5
= 4334 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 8092 8098
imp 8099 89
imp 8100 104
imp 8088 8101
all 8102
all 8103
= 4941 329
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 327 8109
imp 8110 89
= 4941 341
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 340 8116
imp 8117 89
imp 8118 104
imp 8111 8119
all 8120
all 8121
all 8122
spec 354 1374 5365
spec 8123 1036 8124
spec 8104 495 8125
spec 8073 1005 8126
spec 8043 127 8127
mp 8013 8128 5365
mp 8001 8129 5365
refl 1005
law 8131
subst 7986 1005 127 8130 8132
= 7966 7397
= 112 0
imp 7273 8135
* 59 1005
= 8137 17
imp 8138 89
imp 566 8139
imp 8140 89
imp 8141 89
imp 7305 8142
imp 8143 89
imp 8144 89
imp 3567 8145
imp 8146 89
imp 8147 89
imp 7281 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 7279 8162
imp 8163 89
imp 8136 8164
imp 8165 89
imp 7636 2649
imp 7668 2656
imp 8168 89
imp 8169 89
imp 3829 8170
imp 8171 89
imp 8172 89
imp 7644 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 7642 8187
imp 8188 89
imp 8167 8189
imp 8190 89
= 127 1
imp 7717 8192
imp 8191 8193
spec 7807 112 7902
spec 8194 419 8195
mp 8166 8196 5365
mp 7632 8197 5365
subst 7968 112 419 8198 7971
subst 7600 419 112 8199 7909
refl 7939
law 8201
subst 8134 112 419 8200 8202
subst 7985 127 1005 8133 8203
subst 7938 7939 7377 7984 8204
= 7449 7937
subst 7917 406 1005 7948 7919
refl 7936
law 8208
subst 8206 1005 406 8207 8209
subst 7384 7936 7377 8205 8210
subst 7381 7382 7377 8211 5365
intro 8212
mp 778 8213 7948
intro 8214
mp 7935 8215 7948
intro 8216
mp 7934 8217 7948
mp 7378 5365 8218
intro 8219
mp 7334 7933 8220
intro 8221
dne 8222
intro 8223
mp 7336 5365 5365
intro 8225
intro 8226
mp 7338 5365 8227
intro 8228
dne 8229
mp 7336 8224 8230
intro 8231
mp 7335 5365 5365
intro 8233
intro 8234
mp 7338 5365 8235
intro 8236
dne 8237
mp 7335 8232 8238
intro 8239
mp 7339 5365 5365
intro 8241
intro 8242
mp 7341 5365 8243
intro 8244
dne 8245
mp 7339 8240 8246
intro 8247
mp 7329 5365 5365
intro 8249
intro 8250
mp 7341 5365 8251
intro 8252
dne 8253
mp 7329 8248 8254
intro 8255
mp 7342 8256 5365
mp 7378 5365 8257
intro 8258
gen 8259
mp 7344 5365 8260
intro 8261
dne 8262
intro 8263
mp 7361 5365 5365
intro 8265
intro 8266
mp 7363 5365 8267
intro 8268
dne 8269
mp 7361 8264 8270
intro 8271
mp 7360 5365 5365
intro 8273
intro 8274
mp 7363 5365 8275
intro 8276
dne 8277
mp 7360 8272 8278
intro 8279
mp 7364 5365 5365
intro 8281
intro 8282
mp 7366 5365 8283
intro 8284
dne 8285
mp 7364 8280 8286
intro 8287
mp 7345 5365 5365
intro 8289
intro 8290
mp 7366 5365 8291
intro 8292
dne 8293
mp 7345 8288 8294
intro 8295
mp 7367 8296 5365
mp 7376 5365 8297
intro 8298
gen 8299
mp 7369 5365 8300
intro 8301
dne 8302
mp 7374 5365 8303
intro 8304
gen 8305
mp 7372 5365 8306
intro 8307
dne 8308
intro 8309
mp 7227 5365 5365
intro 8311
intro 8312
mp 7229 5365 8313
intro 8314
dne 8315
mp 7227 8310 8316
intro 8317
mp 7225 5365 5365
intro 8319
intro 8320
mp 7229 5365 8321
intro 8322
dne 8323
mp 7225 8318 8324
intro 8325
mp 7230 5365 5365
intro 8327
intro 8328
mp 7232 5365 8329
intro 8330
dne 8331
mp 7230 8326 8332
intro 8333
mp 7220 5365 5365
intro 8335
intro 8336
mp 7232 5365 8337
intro 8338
dne 8339
mp 7220 8334 8340
intro 8341
mp 7233 8342 5365
mp 7269 5365 8343
intro 8344
gen 8345
mp 7235 5365 8346
intro 8347
dne 8348
intro 8349
mp 7252 5365 5365
intro 8351
intro 8352
mp 7254 5365 8353
intro 8354
dne 8355
mp 7252 8350 8356
intro 8357
mp 7251 5365 5365
intro 8359
intro 8360
mp 7254 5365 8361
intro 8362
dne 8363
mp 7251 8358 8364
intro 8365
mp 7255 5365 5365
intro 8367
intro 8368
mp 7257 5365 8369
intro 8370
dne 8371
mp 7255 8366 8372
intro 8373
mp 7236 5365 5365
intro 8375
intro 8376
mp 7257 5365 8377
intro 8378
dne 8379
mp 7236 8374 8380
intro 8381
mp 7258 8382 5365
mp 7267 5365 8383
intro 8384
gen 8385
mp 7260 5365 8386
intro 8387
dne 8388
mp 7265 5365 8389
intro 8390
gen 8391
mp 7263 5365 8392
intro 8393
dne 8394
intro 8395
mp 7014 5365 5365
intro 8397
intro 8398
mp 7016 5365 8399
intro 8400
dne 8401
mp 7014 8396 8402
intro 8403
mp 7012 5365 5365
intro 8405
intro 8406
mp 7016 5365 8407
intro 8408
dne 8409
mp 7012 8404 8410
intro 8411
mp 7017 5365 5365
intro 8413
intro 8414
mp 7019 5365 8415
intro 8416
dne 8417
mp 7017 8412 8418
intro 8419
mp 7010 5365 5365
intro 8421
intro 8422
mp 7019 5365 8423
intro 8424
dne 8425
mp 7010 8420 8426
intro 8427
mp 7020 5365 5365
intro 8429
intro 8430
mp 7022 5365 8431
intro 8432
dne 8433
mp 7020 8428 8434
intro 8435
mp 6995 5365 5365
intro 8437
intro 8438
mp 7022 5365 8439
intro 8440
dne 8441
mp 6995 8436 8442
intro 8443
mp 7023 8444 5365
mp 7160 5365 8445
intro 8446
gen 8447
mp 7025 5365 8448
intro 8449
dne 8450
mp 7158 5365 8451
intro 8452
gen 8453
mp 7028 7156 8454
intro 8455
dne 8456
intro 8457
mp 1799 5365 5365
intro 8459
intro 8460
mp 2988 5365 8461
intro 8462
dne 8463
mp 1799 8458 8464
intro 8465
mp 1211 5365 5365
intro 8467
intro 8468
mp 2988 5365 8469
intro 8470
dne 8471
mp 1211 8466 8472
intro 8473
mp 2989 5365 5365
intro 8475
intro 8476
mp 2991 5365 8477
intro 8478
dne 8479
mp 2989 8474 8480
intro 8481
mp 1143 5365 5365
intro 8483
intro 8484
mp 2991 5365 8485
intro 8486
dne 8487
mp 1143 8482 8488
intro 8489
mp 2992 8490 5365
mp 6980 5365 8491
intro 8492
gen 8493
mp 2994 5365 8494
intro 8495
dne 8496
mp 6978 5365 8497
intro 8498
gen 8499
mp 2997 5365 8500
intro 8501
dne 8502
intro 8503
intro 8504
intro 8505
intro 8506
intro 8507
gen 8508
gen 8509
gen 8510
gen 8511
gen 8512
gen 8513
gen 8514
gen 8515
gen 8516
gen 8517
gen 8518
gen 8519
mp 3031 6977 8520
intro 8521
imp 2800 89
imp 6921 89
= 8 240
imp 8525 89
all 8526
imp 8527 89
imp 8524 8528
spec 2057 112 5365
spec 8529 17 8530
mp 8523 8531 5365
imp 3656 89
imp 2723 8533
imp 8534 89
imp 8535 89
imp 436 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
spec 2543 127 5365
= 112 17
= 127 112
imp 566 89
all 8550
spec 2543 17 5365
= 240 127
= 69 193
imp 8554 89
all 8555
= 59 0
imp 8557 89
spec 198 59 5365
= 0 59
= 0 1
imp 8561 89
imp 2090 8562
spec 189 0 5365
spec 8563 59 8564
= 356 148
imp 8566 89
all 8567
imp 8568 89
imp 2090 8569
imp 2303 8570
spec 2097 5 5365
spec 8571 1 8572
= 372 2817
imp 8574 89
all 8575
imp 8576 89
+ 2822 112
= 17 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8577 8583
imp 8584 89
imp 8585 89
imp 2815 8586
imp 8587 89
imp 8588 89
imp 436 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 2090
spec 2618 538 5365
spec 8598 5 8599
mp 2866 8600 5365
mp 2086 8573 8601
= 169 406
imp 8603 89
all 8604
imp 8605 89
imp 8606 461
all 8607
all 8608
imp 3383 89
imp 8609 8610
imp 8611 89
imp 8612 89
imp 436 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 2090
spec 2618 112 5365
spec 8622 1 8623
mp 566 8624 5365
mp 2090 8602 8625
mp 2094 8565 8626
= 1 69
subst 8628 59 0 5365 7912
mp 8560 8627 8629
intro 8630
mp 8558 8559 8631
= 538 240
* 538 193
* 240 193
= 8634 8635
* 1005 193
= 8637 8634
= 1005 538
imp 8638 8639
* 419 193
= 8641 221
= 419 5
imp 8642 8643
all 8644
spec 229 538 5365
spec 8645 240 8646
spec 8640 1 8647
* 1005 1
= 8649 7975
* 1005 2178
= 8651 1
* 69 538
* 240 69
* 2178 1005
= 8655 1
* 69 240
* 2178 538
= 8658 1
* 17 240
* 5 8660
* 538 2178
= 1 8662
= 8662 1
* 240 7439
* 17 112
* 538 8666
= 8667 1
* 240 17
* 5 8669
* 538 112
* 17 8671
= 8672 70
spec 7977 17 7978
refl 8670
law 8675
subst 8673 8669 8660 8674 8676
* 5 240
* 8678 17
* 17 538
* 8680 1
* 17 7975
= 8681 8682
* 148 1
* 112 59
= 8684 8685
all 8686
spec 86 5 5365
spec 8687 240 8688
spec 8683 17 8689
* 240 5
* 8691 17
* 538 17
* 8693 112
= 8694 7440
spec 7977 5 7978
refl 8692
law 8697
subst 8695 8691 8678 8696 8698
= 1 8694
* 8693 1
* 538 70
= 8701 8702
* 1005 5
* 8704 1
* 1005 59
= 8705 8706
all 8707
spec 86 240 5365
spec 8708 5 8709
spec 8703 17 8710
subst 8700 8692 8665 8711 8698
subst 8668 8692 8679 8699 8712
subst 8668 8679 8670 8690 8713
subst 8668 8670 8661 8677 8714
= 8662 7975
refl 8654
law 8717
subst 8716 69 7439 7443 8718
subst 8664 8665 8661 8715 8719
subst 8663 8654 8661 8720 8718
* 7439 240
* 8666 1
* 17 2099
= 8723 8724
spec 8687 17 8688
spec 8725 240 8726
= 8658 7976
refl 8657
law 8729
subst 8728 69 7439 7443 8730
subst 8659 8722 8661 8727 8731
subst 8659 8661 8654 8721 8732
= 1 8658
= 239 3136
imp 8735 89
all 8736
imp 8737 89
+ 3141 127
= 17 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8738 8744
imp 8745 89
imp 8746 89
imp 8609 8747
imp 8748 89
imp 8749 89
imp 436 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
= 3134 505
imp 8759 89
all 8760
imp 8761 89
+ 510 538
= 17 8763
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
imp 8762 8768
imp 8769 89
imp 8770 89
imp 502 8771
imp 8772 89
imp 8773 89
imp 436 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
+ 1005 127
= 8783 419
= 408 419
imp 8785 89
all 8786
imp 8787 89
imp 8788 7380
= 5535 406
imp 8790 89
all 8791
imp 8792 89
= 5540 421
* 59 406
= 8795 17
imp 8796 89
imp 566 8797
imp 8798 89
imp 8799 89
imp 5565 8800
imp 8801 89
imp 8802 89
imp 494 8803
imp 8804 89
imp 8805 89
imp 8794 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8793 8820
imp 8821 89
imp 8789 8822
imp 8823 89
= 660 406
imp 8825 89
all 8826
imp 8827 89
= 538 0
imp 8828 8829
= 5768 389
imp 8831 89
all 8832
imp 8833 89
= 5773 495
* 59 389
= 8836 17
imp 8837 89
imp 566 8838
imp 8839 89
imp 8840 89
imp 5798 8841
imp 8842 89
imp 8843 89
imp 709 8844
imp 8845 89
imp 8846 89
imp 8835 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8834 8861
imp 8862 89
imp 8830 8863
imp 8864 89
+ 419 240
= 8866 406
= 1145 720
imp 8868 89
all 8869
imp 8870 89
+ 725 1005
= 17 8872
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 8871 8877
imp 8878 89
imp 8879 89
imp 717 8880
imp 8881 89
imp 8882 89
imp 436 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
* 2099 538
= 8892 127
imp 8544 8893
imp 8782 8894
imp 8891 8895
imp 8867 8896
imp 8865 8897
= 1242 389
imp 8899 89
all 8900
imp 8901 89
= 1005 0
imp 8902 8903
= 6000 396
imp 8905 89
all 8906
imp 8907 89
= 6005 710
* 59 396
= 8910 17
imp 8911 89
imp 566 8912
imp 8913 89
imp 8914 89
imp 6030 8915
imp 8916 89
imp 8917 89
imp 1288 8918
imp 8919 89
imp 8920 89
imp 8909 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8908 8935
imp 8936 89
imp 8904 8937
imp 8938 89
+ 406 538
= 8940 389
= 1485 1165
imp 8942 89
all 8943
imp 8944 89
+ 1170 419
= 17 8946
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8945 8951
imp 8952 89
imp 8953 89
imp 1162 8954
imp 8955 89
imp 8956 89
imp 436 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 3918 89
imp 2689 8966
imp 8967 89
imp 8968 89
imp 436 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
= 8137 240
imp 8977 8978
imp 745 8979
imp 8965 8980
imp 8941 8981
imp 8939 8982
all 8983
imp 7164 7601
imp 7196 7608
imp 8986 89
imp 8987 89
imp 1071 8988
imp 8989 89
imp 8990 89
imp 7172 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 7170 9005
imp 9006 89
imp 8985 9007
imp 9008 89
+ 389 1005
= 9010 396
imp 8597 2652
imp 1556 9012
imp 1532 9013
imp 9011 9014
imp 9009 9015
all 9016
all 9017
= 1363 421
imp 9019 89
all 9020
imp 9021 89
= 406 0
imp 9022 9023
= 7944 495
imp 9025 89
all 9026
imp 9027 89
+ 466 112
= 9029 681
= 239 1046
imp 9031 89
all 9032
imp 9033 89
+ 1051 127
= 17 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9034 9040
imp 9041 89
imp 9042 89
imp 1043 9043
imp 9044 89
imp 9045 89
imp 436 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
* 59 495
= 9055 17
imp 9056 89
imp 566 9057
imp 9058 89
imp 9059 89
imp 9054 9060
imp 9061 89
imp 9062 89
imp 1409 9063
imp 9064 89
imp 9065 89
imp 9030 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9028 9080
imp 9081 89
imp 9024 9082
imp 9083 89
imp 566 8796
imp 5565 9085
imp 494 9086
imp 8794 9087
imp 9084 9088
all 9089
all 9090
all 9091
= 3248 495
imp 9093 89
all 9094
imp 9095 89
imp 9096 2649
+ 495 1
= 9098 710
imp 9099 89
all 9100
imp 9101 89
+ 681 112
= 9103 437
= 239 1384
imp 9105 89
all 9106
imp 9107 89
+ 1389 127
= 17 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 9108 9114
imp 9115 89
imp 9116 89
imp 1381 9117
imp 9118 89
imp 9119 89
imp 436 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9128 2656
imp 9129 89
imp 9130 89
imp 3294 9131
imp 9132 89
imp 9133 89
imp 9104 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9102 9148
imp 9149 89
imp 9097 9150
imp 9151 89
imp 5798 2751
imp 709 9153
imp 8835 9154
imp 9152 9155
all 9156
all 9157
all 9158
all 9159
imp 3525 2649
imp 3567 2659
imp 9162 89
imp 9163 89
imp 3531 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 3530 9178
imp 9179 89
imp 9161 9180
imp 9181 89
= 2681 710
imp 1288 2752
imp 9183 9184
imp 9182 9185
all 9186
all 9187
all 9188
all 9189
all 9190
spec 2761 419 5365
spec 9191 1005 9192
spec 9160 240 9193
spec 9092 127 9194
spec 9018 112 9195
spec 8984 17 9196
spec 8898 5 9197
mp 8824 9198 5365
mp 8784 9199 5365
mp 8782 9200 5365
mp 2842 9201 5365
mp 8758 9202 5365
subst 8734 8657 112 9203 8730
subst 8192 8657 8654 8733 9204
imp 8788 8829
imp 5565 8841
imp 9207 89
imp 9208 89
imp 494 9209
imp 9210 89
imp 9211 89
imp 8794 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 8793 9226
imp 9227 89
imp 9206 9228
imp 9229 89
imp 8828 8903
imp 5798 8915
imp 9232 89
imp 9233 89
imp 709 9234
imp 9235 89
imp 9236 89
imp 8835 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 8834 9251
imp 9252 89
imp 9231 9253
imp 9254 89
* 2099 1005
= 9256 127
imp 8544 9257
imp 8782 9258
imp 8891 9259
imp 8867 9260
imp 9255 9261
imp 8902 7601
imp 6030 7608
imp 9264 89
imp 9265 89
imp 1288 9266
imp 9267 89
imp 9268 89
imp 8909 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 8908 9283
imp 9284 89
imp 9263 9285
imp 9286 89
= 2651 240
imp 8977 9288
imp 745 9289
imp 8965 9290
imp 8941 9291
imp 9287 9292
all 9293
imp 7164 9023
imp 7196 9060
imp 9296 89
imp 9297 89
imp 1071 9298
imp 9299 89
imp 9300 89
imp 7172 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 7170 9315
imp 9316 89
imp 9295 9317
imp 9318 89
imp 8597 8796
imp 1556 9320
imp 1532 9321
imp 9011 9322
imp 9319 9323
all 9324
all 9325
= 389 0
imp 9022 9327
* 59 710
= 9329 17
imp 9330 89
imp 566 9331
imp 9332 89
imp 9333 89
imp 9054 9334
imp 9335 89
imp 9336 89
imp 1409 9337
imp 9338 89
imp 9339 89
imp 9030 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9028 9354
imp 9355 89
imp 9328 9356
imp 9357 89
imp 566 8837
imp 5565 9359
imp 494 9360
imp 8794 9361
imp 9358 9362
all 9363
all 9364
all 9365
spec 9160 538 9193
spec 9366 127 9367
spec 9326 112 9368
spec 9294 17 9369
spec 9262 5 9370
mp 9230 9371 5365
mp 8784 9372 5365
mp 8782 9373 5365
mp 2842 9374 5365
mp 8758 9375 5365
subst 8656 112 8654 9205 9376
* 5 8680
= 1 8655
* 7439 538
spec 8725 538 8726
* 1 1005
= 8655 9382
refl 8653
law 9384
subst 9383 69 7439 7443 9385
subst 8656 9380 9378 9381 9386
subst 9379 8653 9378 9387 9385
* 538 7439
* 1005 8666
= 9390 1
* 5 8693
* 1005 112
* 17 9393
= 9394 70
= 8649 9382
spec 66 538 5365
spec 9396 17 9397
refl 9392
law 9399
subst 9395 8693 8680 9398 9400
* 5 538
* 9402 17
* 17 1005
* 9404 1
* 17 8649
= 9405 9406
spec 8687 538 8688
spec 9407 17 9408
* 538 5
* 9410 17
* 1005 17
* 9412 112
= 9413 7440
spec 9396 5 9397
refl 9411
law 9416
subst 9414 9410 9402 9415 9417
= 1 9413
* 9412 1
* 1005 70
= 9420 9421
* 419 5
* 9423 1
* 419 59
= 9424 9425
all 9426
spec 86 538 5365
spec 9427 5 9428
spec 9422 17 9429
subst 9419 9411 9389 9430 9417
subst 9391 9411 9403 9418 9431
subst 9391 9403 9392 9409 9432
subst 9391 9392 9378 9401 9433
= 8651 8649
* 538 69
refl 9436
law 9437
subst 9435 69 7439 7443 9438
subst 8652 9389 9378 9434 9439
subst 8652 9378 8653 9388 9440
subst 8652 8653 8654 9377 9441
subst 8650 69 193 5365 9442
mp 8636 8648 9443
mp 8633 5365 9444
intro 9445
gen 9446
mp 8556 8632 9447
intro 9448
dne 9449
mp 8553 5365 9450
intro 9451
gen 9452
mp 8551 8552 9453
intro 9454
dne 9455
mp 8549 5365 9456
intro 9457
gen 9458
mp 8546 8547 9459
intro 9460
dne 9461
mp 8548 5365 9462
intro 9463
gen 9464
mp 8546 8547 9465
intro 9466
dne 9467
mp 37 5365 9468
intro 9469
gen 9470
mp 2805 8532 9471
intro 9472
dne 9473
mp 104 5365 9474
intro 9475
= 465 127
imp 9477 89
all 9478
imp 9479 89
imp 9480 191
= 128 240
imp 9482 89
all 9483
imp 9484 89
+ 1005 112
= 9486 419
= 465 505
imp 9488 89
all 9489
imp 9490 89
+ 510 240
= 17 9492
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
imp 9491 9497
imp 9498 89
imp 9499 89
imp 502 9500
imp 9501 89
imp 9502 89
imp 436 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
= 239 2817
imp 9512 89
all 9513
imp 9514 89
+ 2822 127
= 17 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 9515 9521
imp 9522 89
imp 9523 89
imp 2815 9524
imp 9525 89
imp 9526 89
imp 436 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 572
imp 9536 89
imp 9537 89
imp 9511 9538
imp 9539 89
imp 9540 89
imp 9487 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9485 9555
imp 9556 89
imp 9481 9557
imp 9558 89
imp 9559 191
imp 9480 9560
imp 6927 191
= 25 538
imp 9563 89
all 9564
imp 9565 89
= 2681 406
= 465 720
imp 9568 89
all 9569
imp 9570 89
+ 725 240
= 17 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9571 9577
imp 9578 89
imp 9579 89
imp 717 9580
imp 9581 89
imp 9582 89
imp 436 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 2770
imp 9592 89
imp 9593 89
imp 9567 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9566 9608
imp 9609 89
imp 9562 9610
imp 9611 89
imp 9612 191
imp 6927 9613
all 9614
spec 2795 112 5365
spec 9615 17 9616
spec 9561 1 9617
mp 2800 9618 5365
mp 2921 9619 5365
subst 7430 1 0 9620 7436
spec 9561 5 9617
mp 2800 9622 5365
mp 2896 9623 5365
subst 775 0 1 9621 9624
mp 104 5365 9625
intro 9626
mp 8523 9476 9627
intro 9628
dne 9629
intro 9630
intro 9631
gen 9632
gen 9633
gen 9634
gen 9635
mp 2927 8522 9636
intro 9637
mp 2767 5365 5365
intro 9639
intro 9640
mp 2790 5365 9641
intro 9642
dne 9643
mp 2766 9644 5365
intro 9645
intro 9646
gen 9647
gen 9648
gen 9649
mp 2796 9638 9650
intro 9651
mp 2677 5365 5365
intro 9653
intro 9654
mp 2679 5365 9655
intro 9656
dne 9657
spec 1152 112 5365
mp 2682 9659 5365
intro 9660
mp 1154 9658 9661
= 8657 112
= 8658 127
* 7939 1005
= 9665 240
* 7397 419
= 9667 538
* 7941 406
= 9669 1
= 408 1165
imp 9671 89
all 9672
imp 9673 89
+ 1170 406
= 17 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9674 9680
imp 9681 89
imp 9682 89
imp 1162 9683
imp 9684 89
imp 9685 89
imp 436 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
= 660 1507
imp 9695 89
all 9696
imp 9697 89
+ 1512 389
= 17 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9698 9704
imp 9705 89
imp 9706 89
imp 1504 9707
imp 9708 89
imp 9709 89
imp 436 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
= 372 1507
imp 9719 89
all 9720
imp 9721 89
+ 1512 112
= 17 9723
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
imp 9722 9728
imp 9729 89
imp 9730 89
imp 1504 9731
imp 9732 89
imp 9733 89
imp 436 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 7506
imp 9718 9743
= 372 469
imp 9745 89
all 9746
imp 9747 89
+ 474 112
= 17 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9748 9754
imp 9755 89
imp 9756 89
imp 464 9757
imp 9758 89
imp 9759 89
imp 436 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 104
imp 5798 9769
all 9770
spec 2647 389 5365
spec 9771 538 9772
spec 9744 17 9773
mp 9694 9774 5365
mp 1190 9775 5365
subst 7451 538 17 9776 7597
* 7398 406
= 9778 112
= 1485 720
imp 9780 89
all 9781
imp 9782 89
+ 725 419
= 17 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9783 9789
imp 9790 89
imp 9791 89
imp 717 9792
imp 9793 89
imp 9794 89
imp 436 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
= 372 1165
imp 9804 89
all 9805
imp 9806 89
+ 1170 112
= 17 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9807 9813
imp 9814 89
imp 9815 89
imp 1162 9816
imp 9817 89
imp 9818 89
imp 436 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
= 538 1
imp 9827 9828
imp 9694 9829
imp 9742 104
imp 5565 9831
all 9832
spec 2647 406 5365
spec 9833 240 9834
spec 9830 5 9835
mp 9803 9836 5365
mp 745 9837 5365
subst 7400 240 5 9838 7403
* 70 406
= 9840 112
= 1 240
= 1145 2817
imp 9843 89
all 9844
imp 9845 89
+ 2822 1005
= 17 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 9846 9852
imp 9853 89
imp 9854 89
imp 2815 9855
imp 9856 89
imp 9857 89
imp 436 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
= 1485 505
imp 9867 89
all 9868
imp 9869 89
+ 510 419
= 17 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9870 9876
imp 9877 89
imp 9878 89
imp 502 9879
imp 9880 89
imp 9881 89
imp 436 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
= 372 505
imp 9891 89
all 9892
imp 9893 89
+ 510 112
= 17 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9894 9900
imp 9901 89
imp 9902 89
imp 502 9903
imp 9904 89
imp 9905 89
imp 436 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
= 240 1
imp 9914 9915
imp 9890 9916
= 372 720
imp 9918 89
all 9919
imp 9920 89
+ 725 112
= 17 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 9921 9927
imp 9928 89
imp 9929 89
imp 717 9930
imp 9931 89
imp 9932 89
imp 436 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 104
imp 745 9942
all 9943
spec 2647 1005 5365
spec 9944 127 9945
spec 9917 1 9946
mp 9866 9947 5365
imp 2321 461
all 9949
all 9950
* 261 5
s 9952
= 239 9953
imp 9954 89
all 9955
imp 9956 89
* 1 9953
+ 9958 127
= 17 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9957 9964
imp 9965 89
imp 9966 89
imp 9951 9967
imp 9968 89
imp 9969 89
imp 436 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
+ 406 1005
= 671 9979
+ 1 127
+ 1 419
= 9981 9982
= 127 419
imp 9983 9984
+ 1 240
= 9986 13
= 240 5
imp 9987 9988
all 9989
spec 46 112 5365
spec 9990 1005 9991
spec 9985 406 9992
+ 389 127
= 9994 1
+ 389 419
= 1 9996
refl 9979
law 9998
subst 9997 9979 389 5365 9999
subst 9995 389 9979 10000 5365
mp 9980 9993 10001
subst 9978 112 1005 10002 5365
mp 8597 9948 10003
refl 127
law 10005
subst 9842 127 1 10004 10006
subst 9841 1 127 10007 5365
subst 9779 5 240 9839 10008
subst 9670 17 538 9777 10009
intro 10010
mp 2652 5365 5365
intro 10012
intro 10013
mp 2654 5365 10014
intro 10015
dne 10016
mp 2652 10011 10017
intro 10018
mp 566 5365 5365
intro 10020
intro 10021
mp 2654 5365 10022
intro 10023
dne 10024
mp 566 10019 10025
intro 10026
mp 2655 5365 5365
intro 10028
intro 10029
mp 2657 5365 10030
intro 10031
dne 10032
mp 2655 10027 10033
intro 10034
mp 745 5365 5365
intro 10036
intro 10037
mp 2657 5365 10038
intro 10039
dne 10040
mp 745 10035 10041
intro 10042
mp 2658 5365 5365
intro 10044
intro 10045
mp 2660 5365 10046
intro 10047
dne 10048
mp 2658 10043 10049
intro 10050
mp 1190 5365 5365
intro 10052
intro 10053
mp 2660 5365 10054
intro 10055
dne 10056
mp 1190 10051 10057
intro 10058
mp 2661 5365 5365
intro 10060
intro 10061
mp 2663 5365 10062
intro 10063
dne 10064
mp 2661 10059 10065
intro 10066
mp 1155 5365 5365
intro 10068
intro 10069
mp 2663 5365 10070
intro 10071
dne 10072
mp 1155 10067 10073
intro 10074
mp 2664 10075 5365
mp 9668 5365 10076
intro 10077
gen 10078
mp 2666 5365 10079
intro 10080
dne 10081
mp 9666 5365 10082
intro 10083
gen 10084
mp 2669 5365 10085
intro 10086
dne 10087
mp 9664 5365 10088
intro 10089
gen 10090
mp 2672 5365 10091
intro 10092
dne 10093
mp 9663 5365 10094
intro 10095
gen 10096
mp 2675 9662 10097
intro 10098
dne 10099
intro 10100
intro 10101
intro 10102
intro 10103
intro 10104
gen 10105
gen 10106
gen 10107
gen 10108
gen 10109
gen 10110
gen 10111
mp 2762 9652 10112
intro 10113
= 169 1144
imp 10115 89
all 10116
imp 10117 89
imp 10118 461
all 10119
all 10120
s 241
* 10122 5
s 10123
= 239 10124
imp 10125 89
all 10126
imp 10127 89
* 1 10124
+ 10129 127
= 17 10130
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
imp 10128 10135
imp 10136 89
imp 10137 89
imp 10121 10138
imp 10139 89
imp 10140 89
imp 436 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
= 372 10124
imp 10150 89
all 10151
imp 10152 89
+ 10129 112
= 17 10154
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 10153 10159
imp 10160 89
imp 10161 89
imp 10121 10162
imp 10163 89
imp 10164 89
imp 436 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 104
imp 10149 10174
all 10175
all 10176
imp 2647 10177
all 10178
= 239 358
imp 10180 89
all 10181
imp 10182 89
+ 363 127
= 17 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10183 10189
imp 10190 89
imp 10191 89
imp 2065 10192
imp 10193 89
imp 10194 89
imp 436 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 2556 104
imp 10203 10204
all 10205
all 10206
ind 2647
spec 2558 1 5365
mp 2556 10209 5365
subst 7430 1 51 10210 7436
spec 2558 5 5365
mp 10203 10212 5365
subst 775 51 1 10211 10213
intro 10214
intro 10215
gen 10216
gen 10217
mp 10207 10208 10218
= 17 266
imp 10220 89
imp 566 10221
imp 10222 89
imp 10223 89
all 10224
= 169 1484
imp 10226 89
all 10227
imp 10228 89
imp 10229 461
all 10230
all 10231
s 539
* 10233 5
s 10234
= 372 10235
imp 10236 89
all 10237
imp 10238 89
* 1 10235
+ 10240 112
= 17 10241
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 10239 10246
imp 10247 89
imp 10248 89
imp 10232 10249
imp 10250 89
imp 10251 89
imp 436 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
= 5 249
imp 10261 89
imp 8621 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10260 10267
spec 2615 17 5365
spec 10268 5 10269
mp 10149 10270 5365
= 17 249
imp 10272 89
imp 8621 10273
imp 10274 89
imp 10275 89
all 10276
= 239 10235
imp 10278 89
all 10279
imp 10280 89
+ 10240 127
= 17 10282
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 10281 10287
imp 10288 89
imp 10289 89
imp 10232 10290
imp 10291 89
imp 10292 89
imp 436 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
= 169 407
imp 10302 89
all 10303
imp 10304 89
imp 10305 461
all 10306
all 10307
s 1144
* 10309 5
s 10310
= 372 10311
imp 10312 89
all 10313
imp 10314 89
* 1 10311
+ 10316 112
= 17 10317
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 10315 10322
imp 10323 89
imp 10324 89
imp 10308 10325
imp 10326 89
imp 10327 89
imp 436 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
* 241 1
= 5 10337
imp 10338 89
imp 8544 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10336 10344
spec 2615 112 5365
spec 10345 5 10346
mp 10301 10347 5365
* 241 17
= 10349 1
mp 10272 5365 5365
intro 10351
intro 10352
mp 10274 5365 10353
intro 10354
dne 10355
subst 7431 17 249 10356 7433
= 10349 10337
= 465 2725
imp 10359 89
all 10360
imp 10361 89
+ 2730 240
= 17 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10362 10368
imp 10369 89
imp 10370 89
imp 2723 10371
imp 10372 89
imp 10373 89
imp 436 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 8544 775
imp 10382 10383
imp 8977 104
imp 2866 10385
all 10386
spec 10387 5 5365
spec 10384 1 10388
= 112 246
imp 10390 89
imp 8758 10391
mp 8758 5365 5365
intro 10393
intro 10394
mp 10392 5365 10395
intro 10396
dne 10397
mp 8758 10389 10398
mp 8621 5365 5365
intro 10400
intro 10401
mp 10274 5365 10402
intro 10403
dne 10404
mp 8621 10399 10405
refl 246
law 10407
subst 10358 5 1 10406 10408
subst 10350 249 17 10357 10409
mp 10390 5365 5365
intro 10411
intro 10412
mp 10392 5365 10413
intro 10414
dne 10415
subst 8192 246 17 10410 10416
mp 8548 5365 10417
intro 10418
gen 10419
mp 10277 10348 10420
intro 10421
dne 10422
mp 37 5365 10423
intro 10424
gen 10425
mp 10225 10271 10426
intro 10427
dne 10428
intro 10429
intro 10430
gen 10431
gen 10432
intro 10433
gen 10434
mp 10179 10219 10435
mp 2648 10114 10436
intro 10437
imp 2571 2090
all 10439
imp 2618 10440
all 10441
imp 2556 2090
all 10443
ind 2618
spec 2081 0 5365
subst 2090 51 1 10211 10446
intro 10447
gen 10448
mp 10444 10445 10449
= 5 266
imp 10451 89
imp 566 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10173 10457
spec 2615 5 5365
spec 10458 1 10459
mp 2571 10460 5365
= 1 17
refl 5
law 10463
subst 10462 5 2606 5365 10464
= 356 261
imp 10466 89
all 10467
imp 10468 89
= 356 238
imp 10470 89
all 10471
imp 10472 89
= 356 246
imp 10474 89
all 10475
imp 10476 89
imp 2090 10477
imp 10473 10478
spec 2097 168 5365
spec 10479 1 10480
spec 2081 17 5365
mp 10469 10481 10482
imp 566 2090
spec 10484 1 5365
mp 2605 10485 5365
mp 2090 10483 10486
subst 2090 2606 5 10465 10487
intro 10488
mp 2607 5365 5365
intro 10490
intro 10491
mp 2609 5365 10492
intro 10493
dne 10494
mp 2607 10489 10495
intro 10496
mp 2605 5365 5365
intro 10498
intro 10499
mp 2609 5365 10500
intro 10501
dne 10502
mp 2605 10497 10503
intro 10504
mp 2610 10505 5365
mp 2086 5365 10506
intro 10507
gen 10508
mp 2612 10461 10509
intro 10510
dne 10511
intro 10512
gen 10513
intro 10514
gen 10515
mp 10442 10450 10516
mp 2619 10438 10517
intro 10518
imp 10225 89
= 112 249
imp 10521 89
imp 8621 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
s 10349
= 7 10528
imp 10529 89
all 10530
imp 10531 89
* 1 10528
+ 10533 5
= 112 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10532 10539
imp 10540 89
imp 10541 89
all 10542
= 240 300
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 298 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
all 10553
spec 2165 5 5365
spec 10554 1 10555
spec 2163 112 10556
= 127 10337
imp 10558 89
imp 8544 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
spec 10562 1 5365
= 127 429
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
imp 428 10570
imp 10571 89
= 538 300
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 298 10577
imp 10578 89
= 538 453
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 451 10584
imp 10585 89
imp 10579 10586
imp 534 10587
all 10588
all 10589
= 169 541
imp 10591 89
all 10592
imp 10593 89
+ 546 17
= 127 10595
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
imp 10594 10600
imp 10601 89
imp 10602 89
imp 10590 10603
imp 10604 89
imp 10605 89
imp 10572 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
spec 8619 17 5365
* 51 17
s 10613
= 424 10614
imp 10615 89
all 10616
imp 10617 89
* 1 10614
+ 10619 51
= 112 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 10618 10625
imp 10626 89
* 445 127
s 10628
= 444 10629
imp 10630 89
all 10631
imp 10632 89
* 1 10629
+ 10634 442
= 240 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10633 10640
imp 10641 89
imp 2478 10642
imp 2575 10643
all 10644
all 10645
imp 10646 10542
imp 10647 89
imp 10648 89
imp 10627 10649
imp 10650 89
spec 10609 5 5365
mp 10627 5365 5365
= 372 1484
imp 10654 89
all 10655
imp 10656 89
= 7 2209
imp 10658 89
all 10659
imp 10660 89
* 1 2209
+ 10662 5
= 538 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10661 10668
imp 10669 89
+ 9953 1
* 612 240
s 10672
= 10671 10673
imp 10674 89
all 10675
imp 10676 89
* 1 10673
+ 10678 9952
= 538 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10677 10684
imp 10685 89
imp 10670 10686
imp 10657 10687
* 445 538
s 10689
= 444 10690
imp 10691 89
all 10692
imp 10693 89
* 1 10690
+ 10695 442
= 1005 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10694 10701
imp 10702 89
imp 2336 10703
imp 10305 10704
all 10705
spec 10706 5 5365
spec 10688 1 10707
= 1491 1144
imp 10709 89
all 10710
imp 10711 89
= 372 419
imp 10713 89
all 10714
imp 10715 89
= 5535 5
imp 10717 89
all 10718
imp 10719 89
= 372 5
imp 10721 89
all 10722
imp 10723 89
imp 10720 10724
imp 10716 10725
= 239 17
imp 10727 89
all 10728
imp 10729 89
= 239 5
imp 10731 89
all 10732
imp 10733 89
imp 108 10734
imp 10730 10735
all 10736
spec 125 6 5365
spec 10737 538 10738
spec 10726 539 10739
mp 2575 10740 5365
spec 102 538 5365
mp 10712 10741 10742
mp 10118 10708 10743
mp 2478 10744 5365
intro 10745
intro 10746
gen 10747
gen 10748
mp 10646 5365 10749
mp 10541 10750 5365
intro 10751
mp 10648 10653 10752
intro 10753
mp 10651 10652 10754
intro 10755
mp 10611 10612 10756
intro 10757
mp 8621 5365 10758
+ 2580 1
* 10122 17
s 10761
= 10760 10762
imp 10763 89
all 10764
imp 10765 89
* 1 10762
+ 10767 2579
= 112 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 10766 10773
imp 10774 89
= 239 10762
imp 10776 89
all 10777
imp 10778 89
+ 10767 127
= 112 10780
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
imp 10779 10785
imp 10786 89
* 10233 112
s 10788
= 465 10789
imp 10790 89
all 10791
imp 10792 89
* 1 10789
+ 10794 240
= 127 10795
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 10793 10800
imp 10801 89
= 7 10789
imp 10803 89
all 10804
imp 10805 89
+ 10794 5
= 127 10807
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
imp 10806 10812
imp 10813 89
imp 10814 8192
imp 10802 10815
* 10309 127
s 10817
= 169 10818
imp 10819 89
all 10820
imp 10821 89
* 1 10818
+ 10823 17
= 240 10824
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 10822 10829
imp 10830 89
= 7 10818
imp 10832 89
all 10833
imp 10834 89
+ 10823 5
= 240 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10835 10841
imp 10842 89
imp 10843 104
imp 10831 10844
all 10845
= 169 2209
imp 10847 89
all 10848
imp 10849 89
+ 10662 17
= 538 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 10850 10856
imp 10857 89
imp 10670 104
imp 10858 10859
all 10860
all 10861
= 1005 329
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 327 10867
imp 10868 89
= 1005 341
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 340 10874
imp 10875 89
imp 10876 104
imp 10869 10877
all 10878
all 10879
all 10880
spec 354 17 5365
spec 10881 5 10882
spec 10862 238 10883
spec 10846 112 10884
spec 10816 249 10885
mp 10787 10886 5365
= 465 241
imp 10888 89
all 10889
imp 10890 89
= 3134 539
imp 10892 89
all 10893
imp 10894 89
* 539 112
s 10896
= 7 10897
imp 10898 89
all 10899
imp 10900 89
* 1 10897
+ 10902 5
= 127 10903
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10901 10908
imp 10909 89
+ 541 1
= 10911 10789
imp 10912 89
all 10913
imp 10914 89
+ 10794 540
= 127 10916
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 10915 10921
imp 10922 89
imp 10910 10923
imp 10895 10924
imp 10118 10643
all 10926
spec 10927 127 5365
spec 10925 1 10928
spec 92 238 5365
mp 10891 10929 10930
mp 10541 10931 5365
mp 10775 10887 10932
mp 10521 10759 10933
intro 10934
mp 10524 10565 10935
intro 10936
mp 10564 5365 10937
intro 10938
gen 10939
mp 10543 10557 10940
intro 10941
dne 10942
intro 10943
mp 906 5365 5365
intro 10945
intro 10946
mp 2561 5365 10947
intro 10948
dne 10949
mp 906 10944 10950
intro 10951
mp 2510 5365 5365
intro 10953
intro 10954
mp 2561 5365 10955
intro 10956
dne 10957
mp 2510 10952 10958
intro 10959
mp 2562 5365 5365
intro 10961
intro 10962
mp 2564 5365 10963
intro 10964
dne 10965
mp 2562 10960 10966
intro 10967
mp 436 5365 5365
intro 10969
intro 10970
mp 2564 5365 10971
intro 10972
dne 10973
mp 436 10968 10974
intro 10975
mp 2565 10976 5365
mp 10527 5365 10977
intro 10978
gen 10979
mp 2567 5365 10980
intro 10981
dne 10982
mp 10520 5365 10983
intro 10984
gen 10985
mp 2570 5365 10986
intro 10987
dne 10988
intro 10989
gen 10990
gen 10991
mp 2616 10519 10992
intro 10993
= 5 51
= 17 51
= 239 10614
imp 10997 89
all 10998
imp 10999 89
+ 10619 127
= 112 11001
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
imp 11000 11006
imp 11007 89
= 7 10614
imp 11009 89
all 11010
imp 11011 89
+ 10619 5
= 112 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
imp 11020 7013
imp 11008 11021
* 51 112
s 11023
= 169 11024
imp 11025 89
all 11026
imp 11027 89
* 1 11024
+ 11029 17
= 127 11030
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 11028 11035
imp 11036 89
= 7 11024
imp 11038 89
all 11039
imp 11040 89
+ 11029 5
= 127 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11041 11047
imp 11048 89
imp 11049 104
imp 11037 11050
all 11051
= 538 329
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 327 11057
imp 11058 89
= 538 341
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 340 11064
imp 11065 89
imp 11066 104
imp 11059 11067
all 11068
all 11069
all 11070
spec 354 5 5365
spec 11071 1 11072
spec 352 0 11073
spec 11052 17 11074
spec 11022 51 11075
mp 384 11076 5365
mp 436 11077 5365
intro 11078
mp 384 5365 5365
intro 11080
intro 11081
mp 2546 5365 11082
intro 11083
dne 11084
mp 384 11079 11085
intro 11086
mp 2065 5365 5365
intro 11088
intro 11089
mp 2546 5365 11090
intro 11091
dne 11092
mp 2065 11087 11093
intro 11094
mp 2547 5365 5365
intro 11096
intro 11097
mp 2549 5365 11098
intro 11099
dne 11100
mp 2547 11095 11101
intro 11102
mp 2549 5365 10971
intro 11104
dne 11105
mp 436 11103 11106
intro 11107
mp 2550 11108 5365
mp 10996 5365 11109
intro 11110
gen 11111
mp 2552 5365 11112
intro 11113
dne 11114
mp 10995 5365 11115
intro 11116
gen 11117
mp 2555 5365 11118
intro 11119
dne 11120
intro 11121
gen 11122
mp 2559 10994 11123
intro 11124
imp 2571 89
all 11126
imp 11127 89
imp 2543 11128
all 11129
imp 2556 89
all 11131
imp 11132 89
ind 2543
spec 11131 51 5365
mp 2077 11135 5365
intro 11136
mp 11133 11134 11137
imp 10173 89
all 11139
imp 11140 89
spec 11139 58 5365
* 241 112
s 11143
+ 11144 1
= 11145 10124
imp 11146 89
all 11147
imp 11148 89
+ 10129 11143
= 17 11150
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
imp 11149 11155
imp 11156 89
imp 11157 89
imp 10121 11158
imp 11159 89
imp 11160 89
imp 436 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 2605 11169
spec 2539 5 5365
spec 11170 1 11171
mp 2503 11172 5365
mp 2537 11142 11173
intro 11174
mp 11141 5365 11175
intro 11176
gen 11177
mp 2542 5365 11178
intro 11179
dne 11180
intro 11181
gen 11182
mp 11130 11138 11183
mp 2544 11125 11184
intro 11185
* 241 127
s 11187
+ 11188 1
= 11189 10124
imp 11190 89
all 11191
imp 11192 89
+ 10129 11187
= 17 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 11193 11199
imp 11200 89
imp 11201 89
imp 10121 11202
imp 11203 89
imp 11204 89
imp 436 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
* 539 240
s 11214
+ 11215 1
= 11216 10235
imp 11217 89
all 11218
imp 11219 89
+ 10240 11214
= 17 11221
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 11220 11226
imp 11227 89
imp 11228 89
imp 10232 11229
imp 11230 89
imp 11231 89
imp 436 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
= 7 2206
imp 11241 89
all 11242
imp 11243 89
* 1 2206
+ 11245 5
= 538 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11244 11251
imp 11252 89
imp 11253 307
imp 10229 11254
all 11255
all 11256
imp 11257 89
imp 11228 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
all 11264
imp 2336 307
imp 10305 11266
all 11267
all 11268
imp 11269 89
imp 10324 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
* 261 17
= 406 2424
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 2422 11284
imp 11285 89
imp 11286 307
imp 2416 11287
all 11288
all 11289
imp 11290 89
imp 2412 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
all 11299
all 11300
spec 2447 5 5365
spec 11301 1 11302
spec 2445 261 11303
spec 11278 11279 11304
* 1144 538
s 11306
+ 11307 1
= 11308 10311
imp 11309 89
all 11310
imp 11311 89
+ 10316 11306
= 17 11313
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 11312 11318
imp 11319 89
imp 11320 89
imp 10308 11321
imp 11322 89
imp 11323 89
imp 436 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
= 169 659
imp 11333 89
all 11334
imp 11335 89
imp 11336 461
all 11337
all 11338
* 1484 1005
s 11340
+ 11341 1
s 1484
* 11343 5
s 11344
= 11342 11345
imp 11346 89
all 11347
imp 11348 89
* 1 11345
+ 11350 11340
= 17 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11349 11356
imp 11357 89
imp 11358 89
imp 11339 11359
imp 11360 89
imp 11361 89
imp 436 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
= 112 429
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
imp 428 11375
imp 11376 89
= 240 453
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 451 11382
imp 11383 89
imp 10550 11384
imp 10305 11385
all 11386
all 11387
= 112 11313
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11312 11393
imp 11394 89
imp 11395 89
imp 11388 11396
imp 11397 89
imp 11398 89
imp 11377 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
spec 11368 5 5365
spec 11402 1 5365
= 424 11024
imp 11407 89
all 11408
imp 11409 89
+ 11029 51
= 127 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11410 11416
imp 11417 89
= 356 539
imp 11419 89
all 11420
imp 11421 89
= 356 1144
imp 11423 89
all 11424
imp 11425 89
* 51 127
s 11427
= 7 11428
imp 11429 89
all 11430
imp 11431 89
* 1 11428
+ 11433 5
= 240 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11432 11439
imp 11440 89
imp 11441 11020
imp 11426 11442
spec 11256 0 5365
spec 11443 51 11444
spec 2081 240 5365
mp 11422 11445 11446
mp 11418 11447 5365
mp 436 5365 11448
= 5 1005
imp 11450 89
* 445 240
s 11452
= 444 11453
imp 11454 89
all 11455
imp 11456 89
* 1 11453
+ 11458 442
= 538 11459
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 11457 11464
imp 11465 89
+ 445 1
= 11467 1484
imp 11468 89
all 11469
imp 11470 89
+ 612 1
= 11472 407
imp 11473 89
all 11474
imp 11475 89
* 612 538
s 11477
= 7 11478
imp 11479 89
all 11480
imp 11481 89
* 1 11478
+ 11483 5
= 1005 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11482 11489
imp 11490 89
= 7 614
imp 11492 89
all 11493
imp 11494 89
+ 619 5
= 240 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 11495 11501
imp 11502 89
imp 11491 11503
imp 11476 11504
imp 2431 11253
imp 11336 11506
all 11507
spec 11508 6 5365
spec 11505 58 11509
= 11472 6
imp 11511 89
all 11512
imp 11513 89
imp 10724 11514
spec 175 6 5365
spec 11515 1005 11516
mp 534 11517 5365
mp 11471 11510 11518
= 372 406
imp 11520 89
all 11521
imp 11522 89
* 261 538
s 11524
= 7 11525
imp 11526 89
all 11527
imp 11528 89
* 1 11525
+ 11530 5
= 1005 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 11529 11536
imp 11537 89
= 10671 11478
imp 11539 89
all 11540
imp 11541 89
+ 11483 9952
= 1005 11543
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
imp 11542 11548
imp 11549 89
imp 11538 11550
imp 11523 11551
* 445 1005
s 11553
= 444 11554
imp 11555 89
all 11556
imp 11557 89
* 1 11554
+ 11559 442
= 419 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11558 11565
imp 11566 89
imp 2431 11567
imp 2720 11568
all 11569
spec 11570 5 5365
spec 11552 1 11571
mp 534 11572 5365
all 11508
= 169 503
imp 11575 89
all 11576
imp 11577 89
imp 11578 2464
all 11579
all 11580
= 372 407
imp 11582 89
all 11583
imp 11584 89
imp 348 11538
imp 11585 11586
imp 11581 11587
= 169 718
imp 11589 89
all 11590
imp 11591 89
* 168 406
s 11593
= 7 11594
imp 11595 89
all 11596
imp 11597 89
* 1 11594
+ 11599 5
= 389 11600
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
imp 11598 11605
imp 11606 89
imp 11607 2431
imp 11592 11608
all 11609
all 11610
imp 11253 2431
imp 11336 11612
imp 11611 11613
all 11614
imp 7114 2463
imp 2321 11616
all 11617
all 11618
imp 2336 2463
imp 2471 11620
imp 11619 11621
all 11622
all 11623
* 168 396
s 11625
= 7 11626
imp 11627 89
all 11628
imp 11629 89
* 1 11626
+ 11631 5
= 421 11632
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 11630 11637
imp 11638 89
= 389 2329
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 2327 11644
imp 11645 89
imp 11639 11646
imp 2321 11647
all 11648
all 11649
= 419 2377
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 2375 11655
imp 11656 89
imp 11657 11607
imp 2471 11658
imp 11650 11659
all 11660
all 11661
all 11662
imp 5388 2336
imp 2321 11664
all 11665
all 11666
imp 2478 7114
imp 2471 11668
imp 11667 11669
all 11670
all 11671
all 11672
all 11673
= 710 2456
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
imp 2454 11679
imp 11680 89
imp 11681 2336
imp 2321 11682
all 11683
all 11684
= 421 2329
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 2327 11690
imp 11691 89
imp 2478 11692
imp 2471 11693
imp 11685 11694
all 11695
all 11696
all 11697
all 11698
all 11699
spec 2487 240 5365
spec 11700 127 11701
spec 11674 112 11702
spec 11663 17 11703
spec 11624 1144 11704
spec 11615 5 11705
spec 11588 1 11706
mp 11574 11707 5365
mp 10229 11708 5365
mp 307 11709 5365
mp 11253 11573 11710
mp 11466 11519 11711
intro 11712
= 25 419
imp 11714 89
all 11715
imp 11716 89
imp 775 89
imp 11718 10724
imp 121 11719
spec 210 5 5365
spec 11720 1005 11721
= 372 6
imp 11723 89
all 11724
imp 11725 89
imp 11726 121
spec 2113 5 5365
spec 11727 1005 11728
mp 10229 11729 5365
mp 11717 11722 11730
mp 11451 11731 5365
mp 534 11713 11732
mp 460 5365 11733
intro 11734
* 6 17
s 11736
+ 11737 1
s 6
* 11739 127
s 11740
= 11738 11741
imp 11742 89
all 11743
imp 11744 89
* 1 11741
+ 11746 11736
= 240 11747
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 11745 11752
imp 11753 89
subst 10462 5 1005 5365 10464
+ 2691 1
s 407
* 11757 127
s 11758
= 11756 11759
imp 11760 89
all 11761
imp 11762 89
* 1 11759
+ 11764 2690
= 240 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11763 11770
imp 11771 89
* 1484 112
s 11773
= 7 11774
imp 11775 89
all 11776
imp 11777 89
* 1 11774
+ 11779 5
= 127 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11778 11785
imp 11786 89
= 1145 11774
imp 11788 89
all 11789
imp 11790 89
+ 11779 1005
= 127 11792
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 11791 11797
imp 11798 89
* 407 127
s 11800
= 1485 11801
imp 11802 89
all 11803
imp 11804 89
* 1 11801
+ 11806 419
= 240 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11805 11812
imp 11813 89
= 7 11801
imp 11815 89
all 11816
imp 11817 89
+ 11806 5
= 240 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11818 11824
imp 11825 89
imp 11826 7506
imp 11814 11827
* 659 240
s 11829
= 169 11830
imp 11831 89
all 11832
imp 11833 89
* 1 11830
+ 11835 17
= 538 11836
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
imp 11834 11841
imp 11842 89
= 7 11830
imp 11844 89
all 11845
imp 11846 89
+ 11835 5
= 538 11848
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 11847 11853
imp 11854 89
imp 11855 104
imp 11843 11856
all 11857
= 169 11525
imp 11859 89
all 11860
imp 11861 89
+ 11530 17
= 1005 11863
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 11862 11868
imp 11869 89
imp 11538 104
imp 11870 11871
all 11872
all 11873
= 419 329
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 327 11879
imp 11880 89
= 419 341
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 340 11886
imp 11887 89
imp 11888 104
imp 11881 11889
all 11890
all 11891
all 11892
spec 354 112 5365
spec 11893 17 11894
spec 11874 1005 11895
spec 11858 538 11896
spec 11828 1 11897
* 1484 240
s 11899
= 1145 11900
imp 11901 89
all 11902
imp 11903 89
* 1 11900
+ 11905 1005
= 538 11906
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
imp 11904 11911
imp 11912 89
= 1485 1484
imp 11914 89
all 11915
imp 11916 89
= 408 407
imp 11918 89
all 11919
imp 11920 89
* 407 538
s 11922
= 7 11923
imp 11924 89
all 11925
imp 11926 89
* 1 11923
+ 11928 5
= 1005 11929
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
imp 11927 11934
imp 11935 89
imp 11936 11826
imp 11921 11937
spec 11508 1005 5365
spec 11938 538 11939
spec 92 1144 5365
mp 11917 11940 11941
mp 11913 11942 5365
mp 11799 11898 11943
= 169 2250
imp 11945 89
all 11946
imp 11947 89
* 1 2250
+ 11949 17
= 240 11950
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 11948 11955
imp 11956 89
subst 11957 5 1005 5365 5365
mp 11787 11944 11958
subst 11772 538 1 11959 5365
subst 11754 1005 5 11755 11960
mp 460 5365 11961
intro 11962
mp 11451 11735 11963
intro 11964
dne 11965
intro 11966
intro 11967
gen 11968
gen 11969
mp 10232 5365 11970
mp 11228 11971 5365
intro 11972
mp 11231 11449 11973
intro 11974
mp 11234 11406 11975
intro 11976
mp 11404 11405 11977
intro 11978
intro 11979
mp 11257 5365 5365
intro 11981
intro 11982
mp 11259 5365 11983
intro 11984
dne 11985
mp 11257 11980 11986
intro 11987
mp 11228 5365 5365
intro 11989
intro 11990
mp 11259 5365 11991
intro 11992
dne 11993
mp 11228 11988 11994
intro 11995
mp 11260 11996 5365
mp 11370 5365 11997
intro 11998
gen 11999
mp 11262 5365 12000
intro 12001
dne 12002
mp 11332 5365 12003
intro 12004
gen 12005
mp 11265 11305 12006
intro 12007
dne 12008
intro 12009
mp 2412 5365 5365
intro 12011
intro 12012
mp 2493 5365 12013
intro 12014
dne 12015
mp 2412 12010 12016
intro 12017
mp 2491 5365 5365
intro 12019
intro 12020
mp 2493 5365 12021
intro 12022
dne 12023
mp 2491 12018 12024
intro 12025
mp 2494 5365 5365
intro 12027
intro 12028
mp 2496 5365 12029
intro 12030
dne 12031
mp 2494 12026 12032
intro 12033
mp 2496 5365 10971
intro 12035
dne 12036
mp 436 12034 12037
intro 12038
mp 2497 12039 5365
mp 11240 5365 12040
intro 12041
gen 12042
mp 2499 5365 12043
intro 12044
dne 12045
mp 11213 5365 12046
intro 12047
gen 12048
mp 2502 5365 12049
intro 12050
dne 12051
intro 12052
gen 12053
gen 12054
mp 2540 11186 12055
intro 12056
* 261 1005
s 12058
= 7 12059
imp 12060 89
all 12061
imp 12062 89
* 1 12059
+ 12064 5
= 419 12065
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 12063 12070
imp 12071 89
imp 12072 89
all 12073
imp 2463 89
all 12075
imp 12076 89
= 389 300
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 298 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
all 12087
spec 2165 538 5365
spec 12088 240 12089
spec 12077 5 12090
= 169 12059
imp 12092 89
all 12093
imp 12094 89
+ 12064 17
= 419 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12095 12101
imp 12102 89
* 238 419
s 12104
= 7 12105
imp 12106 89
all 12107
imp 12108 89
* 1 12105
+ 12110 5
= 406 12111
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12109 12116
imp 12117 89
* 238 538
s 12119
= 169 12120
imp 12121 89
all 12122
imp 12123 89
* 1 12120
+ 12125 17
= 1005 12126
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
imp 12124 12131
imp 12132 89
= 7 12120
imp 12134 89
all 12135
imp 12136 89
+ 12125 5
= 1005 12138
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12137 12143
imp 12144 89
imp 12145 104
imp 12133 12146
* 241 1005
s 12148
= 169 12149
imp 12150 89
all 12151
imp 12152 89
* 1 12149
+ 12154 17
= 419 12155
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 12153 12160
imp 12161 89
= 7 12149
imp 12163 89
all 12164
imp 12165 89
+ 12154 5
= 419 12167
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 12166 12172
imp 12173 89
imp 12174 104
imp 12162 12175
all 12176
* 261 419
s 12178
= 169 12179
imp 12180 89
all 12181
imp 12182 89
* 1 12179
+ 12184 17
= 406 12185
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 12183 12190
imp 12191 89
= 7 12179
imp 12193 89
all 12194
imp 12195 89
+ 12184 5
= 406 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 12196 12202
imp 12203 89
imp 12204 104
imp 12192 12205
all 12206
all 12207
= 389 329
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 327 12213
imp 12214 89
= 389 341
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 340 12220
imp 12221 89
imp 12222 104
imp 12215 12223
all 12224
all 12225
all 12226
spec 354 240 5365
spec 12227 127 12228
spec 12208 17 12229
spec 12177 1 12230
spec 12147 5 12231
= 372 127
imp 12233 89
all 12234
imp 12235 89
imp 12118 12145
imp 1752 12237
imp 2416 11608
all 12239
spec 12240 17 5365
spec 12238 1 12241
mp 12236 12242 5365
mp 12072 12243 5365
mp 10670 12232 12244
mp 10858 12245 5365
subst 12118 1 5 12246 5365
mp 12103 5365 12247
intro 12248
gen 12249
mp 12074 12091 12250
intro 12251
dne 12252
intro 12253
intro 12254
intro 12255
gen 12256
gen 12257
gen 12258
gen 12259
gen 12260
gen 12261
gen 12262
mp 2488 12057 12263
intro 12264
imp 2193 2129
imp 2090 12266
all 12267
+ 240 17
+ 12269 1
= 12270 5
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
imp 12268 12275
imp 12276 89
imp 12277 89
imp 2090 12278
imp 12279 89
imp 12280 89
all 12281
+ 2807 1
= 12283 5
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 2132 12288
imp 12289 89
imp 12290 89
imp 2090 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
spec 2142 113 5365
spec 12296 5 12297
imp 2463 307
imp 2575 12299
all 12300
all 12301
imp 12302 89
imp 2631 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 2431 2384
imp 2416 12312
all 12313
all 12314
imp 12315 89
all 12316
= 414 5
imp 12318 89
all 12319
imp 12320 89
imp 8528 2129
imp 2090 12322
all 12323
= 666 5
imp 12325 89
all 12326
imp 12327 89
imp 2463 2384
imp 2575 12329
all 12330
all 12331
imp 12332 89
all 12333
imp 12334 89
imp 12328 12335
imp 12324 12336
imp 2090 12337
= 1491 5
imp 12339 89
all 12340
imp 12341 89
imp 11607 2384
imp 2321 12343
all 12344
all 12345
imp 12346 89
all 12347
imp 12348 89
imp 12342 12349
imp 2132 12350
imp 2090 12351
all 12352
= 396 2329
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 2327 12358
imp 12359 89
imp 12360 2384
imp 2321 12361
all 12362
all 12363
imp 12364 89
all 12365
imp 12366 89
imp 10720 12367
imp 2132 12368
imp 2090 12369
all 12370
all 12371
spec 2397 127 5365
spec 12372 112 12373
spec 12353 17 12374
spec 12338 1 12375
mp 2090 12376 5365
mp 12268 12377 5365
= 414 12269
imp 12379 89
all 12380
imp 12381 89
= 666 2807
imp 12383 89
all 12384
imp 12385 89
imp 12287 12328
imp 12386 12387
= 1491 17
imp 12389 89
all 12390
imp 12391 89
imp 108 12342
imp 12392 12393
all 12394
+ 127 5
spec 125 127 5365
spec 12395 12396 12397
spec 12388 1 12398
= 12396 12396
spec 12380 5 5365
refl 12396
law 12402
mp 12400 12401 12403
intro 12404
mp 12382 12399 12405
mp 12274 12406 5365
mp 12321 12378 12407
imp 11607 307
imp 534 12409
all 12410
all 12411
imp 12412 89
imp 1926 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
= 239 11144
imp 12422 89
all 12423
imp 12424 89
* 1 11144
+ 12426 127
= 5 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12425 12432
imp 12433 89
= 127 11246
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 11244 12439
imp 12440 89
= 112 11246
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
imp 11244 12446
imp 12447 89
imp 12441 12448
imp 2575 12449
all 12450
all 12451
imp 12452 89
imp 12434 12453
imp 12454 89
imp 12455 89
all 12456
imp 8528 2241
imp 2090 12458
all 12459
= 8 538
imp 12461 89
all 12462
imp 12463 89
imp 12464 2307
imp 2090 12465
all 12466
* 539 127
s 12468
= 169 12469
imp 12470 89
all 12471
imp 12472 89
* 1 12469
+ 12474 17
= 5 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12473 12480
imp 12481 89
= 240 2329
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 2327 12487
imp 12488 89
imp 12489 2343
imp 534 12490
all 12491
all 12492
imp 12493 89
imp 12482 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 2125 12499
imp 12467 12500
imp 2303 12501
imp 2125 2197
imp 2090 12503
all 12504
= 5 10851
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 10850 12510
imp 12511 89
= 538 2424
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 2422 12517
imp 12518 89
= 112 2424
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 2422 12524
imp 12525 89
imp 12519 12526
imp 2321 12527
all 12528
all 12529
imp 12530 89
imp 12512 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 2193 12536
imp 12505 12537
imp 2189 12538
all 12539
spec 2359 1 5365
spec 2358 5 12541
spec 12540 112 12542
spec 12502 17 12543
mp 2086 12544 5365
mp 12460 12545 5365
= 12283 17
imp 12547 89
all 12548
imp 12549 89
= 113 2807
imp 12551 89
all 12552
imp 12553 89
= 128 8783
imp 12555 89
all 12556
imp 12557 89
+ 8783 1
= 12559 5
imp 12560 89
all 12561
imp 12562 89
imp 12563 2369
imp 12558 12564
= 414 17
imp 12566 89
all 12567
imp 12568 89
imp 108 12321
imp 12569 12570
all 12571
spec 125 17 5365
spec 12572 12269 12573
spec 12565 5 12574
+ 17 240
= 12576 12269
spec 12552 240 5365
+ 1 112
= 113 12579
spec 15 17 5365
spec 12580 240 12581
mp 12577 12578 12582
intro 12583
mp 12554 12575 12584
mp 12550 12585 5365
mp 117 12546 12586
imp 7114 307
imp 8606 12588
all 12589
all 12590
imp 12591 89
imp 3149 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
spec 12598 1 5365
imp 2463 12448
imp 2575 12602
all 12603
all 12604
imp 12605 89
imp 12434 12606
imp 12607 89
spec 12416 17 5365
mp 12434 5365 5365
= 240 11531
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 11529 12615
imp 12616 89
= 127 11531
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 11529 12622
imp 12623 89
imp 12617 12624
imp 10716 12625
= 240 2424
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
imp 2422 12631
imp 12632 89
imp 12519 12633
imp 8606 12634
all 12635
spec 12636 5 5365
spec 12626 1 12637
mp 2575 12638 5365
* 261 406
s 12640
= 7 12641
imp 12642 89
all 12643
imp 12644 89
* 1 12641
+ 12646 5
= 389 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12645 12652
imp 12653 89
imp 12654 12617
imp 10716 12655
imp 7114 12519
imp 8606 12657
all 12658
spec 12659 5 5365
spec 12656 1 12660
mp 2575 12661 5365
mp 2463 12662 5365
mp 12441 12639 12663
intro 12664
intro 12665
gen 12666
gen 12667
mp 12605 12610 12668
intro 12669
mp 12608 12609 12670
intro 12671
mp 12418 12601 12672
intro 12673
intro 12674
mp 12452 5365 5365
intro 12676
intro 12677
mp 12454 5365 12678
intro 12679
dne 12680
mp 12452 12675 12681
intro 12682
intro 12610
intro 12684
mp 12454 5365 12685
intro 12686
dne 12687
mp 12434 12683 12688
intro 12689
mp 12455 12690 5365
mp 12600 5365 12691
intro 12692
gen 12693
mp 12457 12587 12694
intro 12695
dne 12696
mp 12421 5365 12697
intro 12698
gen 12699
mp 12317 12408 12700
intro 12701
dne 12702
intro 12703
mp 12274 5365 5365
intro 12705
intro 12706
mp 12276 5365 12707
intro 12708
dne 12709
mp 12274 12704 12710
intro 12711
mp 12268 5365 5365
intro 12713
intro 12714
mp 12276 5365 12715
intro 12716
dne 12717
mp 12268 12712 12718
intro 12719
mp 12277 5365 5365
intro 12721
intro 12722
mp 12279 5365 12723
intro 12724
dne 12725
mp 12277 12720 12726
intro 12727
mp 2090 5365 5365
intro 12729
intro 12730
mp 12279 5365 12731
intro 12732
dne 12733
mp 2090 12728 12734
intro 12735
mp 12280 12736 5365
mp 12311 5365 12737
intro 12738
gen 12739
mp 12282 12298 12740
intro 12741
dne 12742
gen 12743
gen 12744
gen 12745
gen 12746
mp 2448 12265 12747
intro 12748
= 169 127
imp 12750 89
all 12751
imp 12752 89
imp 2431 12448
imp 12753 12754
all 12755
all 12756
imp 12757 89
all 12758
imp 12759 89
imp 2125 12760
all 12761
= 25 17
imp 12763 89
all 12764
imp 12765 89
spec 12761 5 5365
spec 92 5 5365
mp 12766 12767 12768
intro 12769
= 169 238
imp 12771 89
all 12772
imp 12773 89
imp 12774 12754
all 12775
all 12776
imp 12777 89
all 12778
imp 12779 89
imp 2248 12780
imp 12761 12781
all 12782
= 2 17
imp 12784 89
all 12785
imp 12786 89
imp 2062 2385
all 12788
all 12789
imp 12790 89
all 12791
imp 12792 89
imp 12787 12793
ind 12761
= 0 300
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 298 12800
imp 12801 89
imp 11253 12802
imp 2062 12803
all 12804
all 12805
spec 12791 0 5365
= 169 17
imp 12808 89
all 12809
imp 12810 89
spec 181 5 5365
= 372 0
imp 12813 89
all 12814
imp 12815 89
imp 97 10724
imp 12816 12817
spec 10737 0 10738
spec 12818 5 12819
mp 2062 12820 5365
spec 97 5 5365
mp 12787 12821 12822
mp 12811 12812 12823
intro 12824
dne 12825
intro 12826
intro 12827
gen 12828
gen 12829
mp 12806 12807 12830
intro 12831
intro 12832
mp 12794 12795 12833
mp 2125 5365 5365
= 169 241
imp 12836 89
all 12837
imp 12838 89
imp 2463 2343
imp 12839 12840
all 12841
all 12842
imp 12843 89
all 12844
imp 12845 89
imp 11538 89
all 12847
imp 2431 89
all 12849
imp 12850 89
= 406 300
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 298 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
all 12861
spec 2165 240 5365
spec 12862 127 12863
spec 12851 5 12864
imp 11607 12526
imp 2507 12866
all 12867
all 12868
imp 12869 89
all 12870
imp 12871 89
* 238 240
s 12873
= 169 12874
imp 12875 89
all 12876
imp 12877 89
* 1 12874
+ 12879 17
= 5 12880
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 12878 12885
imp 12886 89
imp 12633 12526
imp 2416 12888
all 12889
all 12890
imp 12891 89
imp 12887 12892
imp 12893 89
imp 12894 89
all 12895
= 356 240
imp 12897 89
all 12898
imp 12899 89
= 59 538
imp 12901 89
all 12902
imp 12903 89
imp 8528 12904
imp 2090 12905
all 12906
* 241 538
s 12908
= 169 12909
imp 12910 89
all 12911
imp 12912 89
* 1 12909
+ 12914 17
= 5 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12913 12920
imp 12921 89
= 538 2456
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 2454 12927
imp 12928 89
= 112 2456
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 2454 12934
imp 12935 89
imp 12929 12936
imp 2575 12937
all 12938
all 12939
imp 12940 89
imp 12922 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 8528 12946
imp 12907 12947
imp 12900 12948
= 356 538
imp 12950 89
all 12951
imp 12952 89
= 59 1005
imp 12954 89
all 12955
imp 12956 89
imp 2125 12957
imp 2090 12958
all 12959
= 5 12096
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 12095 12965
imp 12966 89
= 1005 11600
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 11598 12972
imp 12973 89
= 112 11600
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 11598 12979
imp 12980 89
imp 12974 12981
imp 2321 12982
all 12983
all 12984
imp 12985 89
imp 12967 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12464 12991
imp 12960 12992
imp 12953 12993
all 12994
= 419 2329
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 2327 13000
imp 13001 89
imp 13002 2343
imp 2321 13003
all 13004
all 13005
imp 13006 89
imp 2317 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 2125 13012
imp 2310 13013
imp 2303 13014
all 13015
all 13016
spec 2359 5 5365
spec 13017 112 13018
spec 12995 17 13019
spec 12949 1 13020
mp 2189 13021 5365
= 8 1005
imp 13023 89
all 13024
imp 13025 89
imp 13026 12904
imp 2090 13027
spec 13028 1 5365
mp 2090 13029 5365
= 128 538
imp 13031 89
all 13032
imp 13033 89
= 25 240
imp 13035 89
all 13036
imp 13037 89
imp 12321 108
imp 13038 13039
spec 125 1 5365
spec 124 112 13041
spec 13040 240 13042
mp 2193 13043 5365
mp 13034 13044 5365
mp 12464 13030 13045
intro 13046
intro 13047
gen 13048
mp 2200 13022 13049
= 1491 127
imp 13051 89
all 13052
imp 13053 89
imp 10720 108
imp 11717 13055
spec 124 538 13041
spec 13056 112 13057
* 238 1005
s 13059
= 7 13060
imp 13061 89
all 13062
imp 13063 89
* 1 13060
+ 13065 5
= 419 13066
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13064 13071
imp 13072 89
= 8 419
imp 13074 89
all 13075
imp 13076 89
imp 13073 13077
= 8 406
imp 13079 89
all 13080
imp 13081 89
imp 2463 13082
all 13083
= 8 389
imp 13085 89
all 13086
imp 13087 89
imp 12084 13088
all 13089
all 13090
spec 2364 538 5365
spec 13091 240 13092
spec 13084 17 13093
spec 13078 1 13094
mp 11538 13095 5365
mp 13026 13058 13096
mp 13054 13097 5365
mp 2193 13050 13098
imp 7114 12936
imp 10118 13100
all 13101
all 13102
imp 13103 89
all 13104
imp 13105 89
spec 13104 1 5365
= 5 240
imp 13108 89
= 372 1005
imp 13110 89
all 13111
imp 13112 89
= 538 12197
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 12196 13118
imp 13119 89
= 127 12197
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
imp 12196 13125
imp 13126 89
imp 13120 13127
imp 13113 13128
= 240 11600
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
imp 11598 13134
imp 13135 89
imp 12974 13136
imp 534 13137
all 13138
spec 13139 5 5365
spec 13129 1 13140
mp 2416 13141 5365
* 261 389
s 13143
= 7 13144
imp 13145 89
all 13146
imp 13147 89
* 1 13144
+ 13149 5
= 396 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13148 13155
imp 13156 89
imp 13157 13120
imp 13113 13158
imp 11639 12974
imp 534 13160
all 13161
spec 13162 5 5365
spec 13159 1 13163
mp 2416 13164 5365
mp 11607 13165 5365
mp 12633 13142 13166
intro 13167
spec 11720 240 11721
spec 11727 240 11728
mp 2507 13170 5365
mp 9566 13169 13171
mp 13109 13172 5365
mp 2416 13168 13173
mp 12526 5365 13174
intro 13175
* 6 419
s 13177
= 169 13178
imp 13179 89
all 13180
imp 13181 89
* 1 13178
+ 13183 17
= 127 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13182 13189
imp 13190 89
subst 10462 5 240 5365 10464
= 7 1754
imp 13193 89
all 13194
imp 13195 89
+ 1759 5
= 389 13197
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 13196 13202
imp 13203 89
* 1144 419
s 13205
= 7 13206
imp 13207 89
all 13208
imp 13209 89
* 1 13206
+ 13211 5
= 127 13212
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
imp 13210 13217
imp 13218 89
= 239 1754
imp 13220 89
all 13221
imp 13222 89
+ 1759 127
= 389 13224
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 13223 13229
imp 13230 89
* 1144 389
s 13232
= 465 13233
imp 13234 89
all 13235
imp 13236 89
* 1 13233
+ 13238 240
= 396 13239
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 13237 13244
imp 13245 89
= 7 13233
imp 13247 89
all 13248
imp 13249 89
+ 13238 5
= 396 13251
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 13250 13256
imp 13257 89
imp 13258 8192
imp 13246 13259
* 1484 396
s 13261
= 169 13262
imp 13263 89
all 13264
imp 13265 89
* 1 13262
+ 13267 17
= 421 13268
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 13266 13273
imp 13274 89
= 7 13262
imp 13276 89
all 13277
imp 13278 89
+ 13267 5
= 421 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 13279 13285
imp 13286 89
imp 13287 104
imp 13275 13288
all 13289
* 261 421
s 13291
= 169 13292
imp 13293 89
all 13294
imp 13295 89
* 1 13292
+ 13297 17
= 495 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 13296 13303
imp 13304 89
= 7 13292
imp 13306 89
all 13307
imp 13308 89
+ 13297 5
= 495 13310
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 13309 13315
imp 13316 89
imp 13317 104
imp 13305 13318
all 13319
all 13320
= 710 329
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 327 13326
imp 13327 89
= 710 341
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 340 13333
imp 13334 89
imp 13335 104
imp 13328 13336
all 13337
all 13338
all 13339
spec 354 406 5365
spec 13340 419 13341
spec 13321 240 13342
spec 13290 112 13343
spec 13260 1 13344
mp 13231 13345 5365
mp 13204 13346 5365
subst 13219 112 1 13347 5365
intro 13348
* 6 389
s 13350
= 169 13351
imp 13352 89
all 13353
imp 13354 89
* 1 13351
+ 13356 17
= 396 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13355 13362
imp 13363 89
subst 7400 240 5 13192 7403
subst 13364 5 240 13365 5365
mp 13204 13349 13366
subst 13191 240 5 13192 13367
mp 12526 5365 13368
intro 13369
mp 13109 13176 13370
intro 13371
dne 13372
intro 13373
intro 13374
gen 13375
gen 13376
mp 12869 13107 13377
intro 13378
intro 13379
mp 12891 5365 5365
intro 13381
intro 13382
mp 12893 5365 13383
intro 13384
dne 13385
mp 12891 13380 13386
intro 13387
mp 12887 5365 5365
intro 13389
intro 13390
mp 12893 5365 13391
intro 13392
dne 13393
mp 12887 13388 13394
intro 13395
mp 12894 13396 5365
mp 13106 5365 13397
intro 13398
gen 13399
mp 12896 13099 13400
intro 13401
dne 13402
mp 12872 5365 13403
intro 13404
gen 13405
mp 12848 12865 13406
intro 13407
dne 13408
mp 12846 5365 13409
intro 13410
gen 13411
mp 12759 12835 13412
intro 13413
dne 13414
intro 13415
= 25 168
imp 13417 89
all 13418
imp 13419 89
imp 186 108
imp 13420 13421
spec 124 193 13041
spec 13422 17 13423
spec 102 1 5365
mp 102 13424 13425
mp 2248 13426 5365
mp 2125 13416 13427
intro 13428
intro 13429
gen 13430
mp 12783 12834 13431
mp 12762 12770 13432
intro 13433
intro 13434
intro 13435
gen 13436
gen 13437
gen 13438
gen 13439
mp 2398 12749 13440
intro 13441
mp 304 5365 5365
intro 13443
intro 13444
mp 306 5365 13445
intro 13446
dne 13447
+ 5 299
= 13449 127
spec 13036 299 5365
* 5 323
+ 17 13452
= 13453 1
subst 9842 127 300 5365 10006
= 25 42
spec 15 5 5365
spec 13456 299 13457
subst 13454 300 127 13455 13458
mp 13450 13451 13459
intro 13460
mp 13038 5365 13461
intro 13462
gen 13463
mp 303 13448 13464
intro 13465
dne 13466
intro 13467
gen 13468
gen 13469
gen 13470
gen 13471
mp 2365 13442 13472
intro 13473
= 7 127
imp 13475 89
all 13476
imp 13477 89
* 6 240
s 13479
* 13480 1
* 12874 17
s 13482
= 13481 13483
imp 13484 89
all 13485
imp 13486 89
imp 13478 13487
all 13488
imp 13489 89
all 13490
imp 204 2197
imp 2090 13492
all 13493
* 6 538
s 13495
* 13496 1
* 11525 17
s 13498
= 13497 13499
imp 13500 89
all 13501
imp 13502 89
imp 2248 13503
all 13504
imp 13505 89
all 13506
imp 13507 89
imp 13494 13508
imp 2189 13509
spec 2265 17 5365
spec 13510 5 13511
mp 2303 13512 5365
mp 2310 13513 5365
= 372 12874
imp 13515 89
all 13516
imp 13517 89
+ 12879 112
= 5 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13518 13524
imp 13525 89
imp 2431 12526
imp 2416 13527
all 13528
all 13529
imp 13530 89
imp 13526 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
* 323 5
s 13537
* 322 240
+ 13539 17
* 13538 13540
+ 240 13541
= 13542 329
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 327 13547
imp 13548 89
* 12909 112
s 13550
* 12908 1005
+ 13552 127
* 13551 13553
+ 1005 13554
= 13555 2329
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 2327 13560
imp 13561 89
imp 2336 13562
imp 2321 13563
all 13564
all 13565
imp 13566 89
imp 13549 13567
imp 13568 89
s 308
* 293 127
+ 13571 5
* 13570 13572
+ 127 13573
spec 13534 13574 5365
= 25 322
imp 13576 89
all 13577
imp 13578 89
imp 121 11726
spec 175 5 5365
spec 13580 293 13581
= 128 322
imp 13583 89
all 13584
imp 13585 89
= 25 127
imp 13587 89
all 13588
imp 13589 89
= 113 240
imp 13591 89
all 13592
imp 13593 89
imp 12321 121
imp 13594 13595
= 128 17
imp 13597 89
all 13598
imp 13599 89
imp 108 2369
imp 13600 13601
all 13602
spec 125 5 5365
spec 13603 112 13604
spec 13596 293 13605
mp 13590 13606 5365
+ 11427 1
= 13608 322
imp 13609 89
all 13610
imp 13611 89
= 128 11427
imp 13613 89
all 13614
imp 13615 89
* 51 240
= 414 13617
imp 13618 89
all 13619
imp 13620 89
+ 13617 1
= 13622 5
imp 13623 89
all 13624
imp 13625 89
imp 13626 12321
imp 13621 13627
= 666 17
imp 13629 89
all 13630
imp 13631 89
imp 108 12328
imp 13632 13633
all 13634
spec 125 112 5365
spec 13635 11023 13636
spec 13628 293 13637
= 112 11023
imp 8192 12321
spec 110 112 5365
spec 13640 11023 13641
= 1 11427
spec 56 112 5365
refl 11023
law 13645
subst 13643 11023 112 13644 13646
mp 13639 13642 13647
mp 13616 13638 13648
= 128 127
imp 13650 89
all 13651
imp 13652 89
= 13622 246
imp 13654 89
all 13655
imp 13656 89
imp 12321 13657
imp 10473 13658
= 356 241
imp 13660 89
all 13661
imp 13662 89
+ 10613 1
= 13664 2579
imp 13665 89
all 13666
imp 13667 89
imp 108 13668
imp 13663 13669
all 13670
= 13664 148
imp 13672 89
all 13673
imp 13674 89
imp 108 13675
imp 2303 13676
all 13677
all 13678
spec 157 51 5365
spec 13679 168 13680
spec 13671 112 13681
spec 13659 112 13682
mp 10469 13683 10482
spec 92 112 5365
mp 13653 13684 13685
mp 13612 13649 13686
mp 13586 13607 13687
mp 13579 13582 13688
mp 327 5365 13689
* 1 13572
+ 13691 127
* 13692 294
+ 13693 5
= 13574 13694
spec 13544 13692 5365
s 2280
* 13697 13540
+ 240 13698
* 1 13540
+ 13700 240
* 13701 323
+ 13702 17
= 13699 13703
* 12874 1
s 13705
* 12873 538
+ 13707 5
* 13706 13708
+ 538 13709
* 1 13708
+ 13711 538
* 13712 12874
+ 13713 5
= 13710 13714
all 13715
* 12909 1
s 13717
* 12908 17
+ 13719 5
* 13718 13720
+ 17 13721
* 1 13720
+ 13723 17
* 13724 12909
+ 13725 5
= 13722 13726
all 13727
all 13728
spec 2278 293 5365
spec 13729 127 13730
spec 13716 5 13731
spec 13704 1 13732
mp 13695 13696 13733
intro 13734
mp 13546 13690 13735
intro 13736
mp 13549 5365 13737
* 2323 1
= 13739 13554
imp 13740 89
all 13741
imp 13742 89
* 12059 1
= 13744 5
imp 13745 89
all 13746
imp 13747 89
+ 419 5
= 13749 12096
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 12095 13754
imp 13755 89
imp 13748 13756
imp 12103 13757
+ 13707 112
* 13483 13759
= 169 12105
imp 13761 89
all 13762
imp 13763 89
+ 12110 17
= 406 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13764 13770
imp 13771 89
* 12105 1
= 13773 5
imp 13774 89
all 13775
imp 13776 89
+ 406 5
= 13778 13765
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
imp 13764 13783
imp 13784 89
imp 13777 13785
imp 13772 13786
all 13787
= 169 12641
imp 13789 89
all 13790
imp 13791 89
+ 12646 17
= 389 13793
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 13792 13798
imp 13799 89
* 12641 1
= 13801 5
imp 13802 89
all 13803
imp 13804 89
+ 389 5
= 13806 13793
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
imp 13792 13811
imp 13812 89
imp 13805 13813
imp 13800 13814
all 13815
all 13816
= 396 329
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 327 13822
imp 13823 89
+ 396 5
= 13825 329
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 327 13830
imp 13831 89
imp 2284 13832
imp 13824 13833
all 13834
all 13835
all 13836
spec 2298 538 5365
spec 13837 240 13838
spec 13817 5 13839
spec 13788 1 13840
spec 13758 13760 13841
mp 2336 13842 5365
= 13739 13551
imp 13844 89
all 13845
imp 13846 89
* 539 1005
s 13848
* 13849 127
s 13850
= 13744 13851
imp 13852 89
all 13853
imp 13854 89
* 13851 5
= 13744 13856
imp 13857 89
all 13858
imp 13859 89
imp 13855 13860
= 13773 17
imp 13862 89
all 13863
imp 13864 89
= 13773 69
imp 13866 89
all 13867
imp 13868 89
imp 13865 13869
all 13870
spec 2110 13480 5365
spec 13871 13483 13872
spec 13861 13759 13873
= 7 538
imp 13875 89
all 13876
imp 13877 89
* 6 1005
s 13879
* 13880 1
= 13881 13851
imp 13882 89
all 13883
imp 13884 89
imp 13878 13885
spec 13886 5 5365
mp 2321 13887 5365
mp 13847 13874 13888
mp 13743 13843 13889
intro 13890
intro 13891
gen 13892
gen 13893
mp 13566 13738 13894
intro 13895
mp 13569 13575 13896
intro 13897
mp 13536 5365 13898
intro 13899
gen 13900
mp 13491 13514 13901
intro 13902
dne 13903
intro 13904
intro 13905
intro 13906
gen 13907
gen 13908
gen 13909
gen 13910
mp 2360 13474 13911
intro 13912
mp 327 5365 5365
intro 13914
intro 13915
mp 335 5365 13916
intro 13917
dne 13918
mp 327 5365 13919
mp 333 5365 5365
intro 13921
intro 13922
mp 335 5365 13923
intro 13924
dne 13925
+ 538 17
= 13927 13519
imp 13928 89
all 13929
imp 13930 89
= 13705 17
imp 13932 89
all 13933
+ 12914 127
= 9486 13935
imp 13936 89
all 13937
imp 13938 89
* 8 12874
+ 13940 112
= 13927 13941
spec 13937 8 5365
* 18 12909
+ 13944 127
= 12579 13945
* 5 12874
+ 13947 112
subst 7451 538 13948 5365 7597
* 17 12909
+ 13950 127
+ 13951 1
= 13952 13945
* 12909 5
= 1 13954
refl 13705
law 13956
subst 13955 13705 17 5365 13957
subst 7431 17 13705 13958 7433
+ 13951 13954
= 13960 1
* 1 7974
* 5 7974
+ 8678 112
+ 13963 13964
+ 5 13965
+ 7398 13966
+ 13962 13967
+ 1 13968
= 1 13945
= 13945 1
+ 13963 8678
+ 5 13972
+ 7398 13973
+ 13962 13974
+ 1 13975
+ 13976 112
* 240 538
* 5 13978
* 17 13978
+ 13980 8680
+ 17 13981
+ 9402 13982
+ 13979 13983
+ 5 13984
+ 13985 127
= 13986 1
+ 13975 112
+ 1 13988
+ 13984 127
+ 5 13990
= 13991 8
= 13990 1
+ 13974 112
+ 13962 13994
+ 13983 127
+ 13979 13996
+ 13979 1
= 13997 13998
= 13996 1
+ 13973 112
+ 7398 14001
+ 13982 127
+ 9402 14003
+ 9402 1
= 14004 14005
= 14003 1
+ 13972 112
+ 5 14008
+ 13981 127
+ 17 14010
= 14011 25
+ 13981 1
+ 8680 1
+ 13980 14014
= 14013 14015
* 538 1005
* 112 14017
+ 14018 5
+ 14019 1
+ 14018 8
= 14020 14021
all 14022
spec 23 13963 5365
spec 14023 8678 14024
spec 14016 112 14025
refl 14009
law 14027
subst 14012 14008 13965 14026 14028
+ 13982 1
+ 17 14013
= 14030 14031
+ 112 8
= 159 14033
all 14034
spec 23 5 5365
spec 14035 13972 14036
spec 14032 112 14037
subst 14007 14009 13966 14029 14038
refl 14002
law 14040
subst 14006 14001 13966 14039 14041
+ 13983 1
+ 9402 14030
= 14043 14044
+ 9404 5
+ 14046 1
+ 9404 8
= 14047 14048
all 14049
spec 23 7398 5365
spec 14050 13973 14051
spec 14045 112 14052
subst 14000 14002 13967 14042 14053
refl 13995
law 14055
subst 13999 13994 13967 14054 14056
+ 13984 1
+ 13979 14043
= 14058 14059
* 17 14017
+ 14061 5
+ 14062 1
+ 14061 8
= 14063 14064
all 14065
spec 23 13962 5365
spec 14066 13974 14067
spec 14060 112 14068
subst 13993 13995 13968 14057 14069
refl 13989
law 14071
subst 13992 13988 13968 14070 14072
+ 13985 1
+ 5 14058
= 14074 14075
spec 23 1 5365
spec 22 13975 14077
spec 14076 112 14078
subst 13987 13989 13969 14073 14079
= 13945 9981
= 13944 1
+ 7974 240
+ 51 14083
* 13 14084
+ 5 17
+ 13978 538
+ 51 14087
* 14086 14088
= 14089 1
+ 13962 7398
+ 1 14091
+ 14092 13973
+ 13979 9402
+ 5 14094
+ 14095 13982
= 14096 1
+ 14091 13973
+ 1 14098
+ 14094 13982
+ 5 14100
= 14101 8
+ 14094 1
+ 13979 14005
= 14103 14104
spec 14066 7398 14067
spec 14105 13973 14106
refl 14099
law 14108
subst 14102 14098 13975 14107 14109
+ 14095 1
+ 5 14103
= 14111 14112
spec 22 14091 14077
spec 14113 13973 14114
subst 14097 14099 13976 14110 14115
* 1 14084
* 5 14084
+ 14117 14118
* 5 14088
* 17 14088
+ 14120 14121
= 14122 1
+ 14092 14118
+ 14095 14121
= 14125 14111
= 14121 1
* 5 51
* 5 14083
+ 14128 14129
* 17 51
* 17 14087
+ 14131 14132
= 14133 1
+ 5 14129
+ 17 14132
= 14136 25
+ 13978 1
* 17 14138
+ 13980 70
= 14139 14140
* 112 8
+ 148 2099
= 14142 14143
all 14144
spec 74 5 5365
spec 14145 7974 14146
spec 14141 240 14147
refl 14135
law 14149
subst 14137 14129 13972 14148 14150
+ 1 14132
= 14133 14152
spec 53 5 5365
refl 14130
law 14155
subst 14153 14128 5 14154 14156
subst 14134 14135 13973 14151 14157
* 17 356
+ 14131 70
= 14159 14160
spec 14145 51 14146
spec 14161 14083 14162
subst 14127 14130 13973 14158 14163
refl 14124
law 14165
subst 14126 14118 13973 14164 14166
+ 1 14121
= 14122 14168
= 14120 1
* 1 14083
+ 52 14171
* 5 14087
+ 14128 14173
= 14174 1
+ 1 14171
+ 5 14173
= 14177 8
* 5 14138
+ 13979 59
= 14179 14180
spec 74 1 5365
spec 73 7974 14182
spec 14181 240 14183
refl 14176
law 14185
subst 14178 14171 14091 14184 14186
+ 1 14173
= 14174 14188
spec 53 1 5365
refl 14172
law 14191
subst 14189 52 1 14190 14192
subst 14175 14176 14092 14187 14193
* 5 356
+ 14128 59
= 14195 14196
spec 73 51 14182
spec 14197 14083 14198
subst 14170 14172 14092 14194 14199
refl 14119
law 14201
subst 14169 14117 14092 14200 14202
subst 14123 14124 14093 14167 14203
* 14086 1
+ 59 70
= 14205 14206
spec 80 1 5365
spec 79 5 14208
spec 14207 14084 14209
subst 14090 14119 14093 14204 14210
subst 14090 14093 13976 14116 14211
* 13 12874
* 14086 12909
= 14214 14205
= 12909 1
+ 14083 51
+ 14087 51
= 14218 1
+ 51 240
+ 7974 14220
+ 13978 356
+ 51 14138
= 14222 14223
+ 14017 8
+ 14017 1
+ 5 14226
= 14225 14227
all 14228
spec 34 7974 5365
spec 14229 51 14230
spec 14224 240 14231
+ 240 51
+ 7974 14233
+ 538 51
+ 13978 14235
= 14236 14138
+ 1 538
= 666 14238
spec 15 240 5365
spec 14239 51 14240
refl 14234
law 14242
subst 14237 14233 14220 14241 14243
+ 14087 1
+ 13978 666
= 14245 14246
+ 14017 5
+ 14248 1
= 14249 14225
all 14250
spec 23 7974 5365
spec 14251 240 14252
spec 14247 51 14253
subst 14219 14234 14221 14244 14254
subst 14219 14221 14084 14232 14255
s 14083
= 1 14218
+ 14083 0
s 14259
+ 14087 0
s 14261
= 14262 193
add0 14083
law 14264
refl 14260
law 14266
subst 14263 14259 14083 14265 14267
addS 14083 0
law 14269
subst 14219 14260 14257 14268 14270
refl 14217
law 14272
subst 14258 14217 14257 14271 14273
= 12909 193
= 12908 1
+ 51 127
* 14277 240
* 14220 538
= 14279 1
+ 240 7974
spec 14239 7974 14240
+ 13617 7974
* 51 538
+ 14284 13978
+ 1 13978
= 14285 14286
spec 56 240 5365
refl 14283
law 14289
subst 14287 13617 240 14288 14290
* 14220 1
+ 55 7966
= 14292 14293
+ 51 5
* 14295 1
+ 55 59
= 14296 14297
all 14298
spec 80 51 5365
spec 14299 127 14300
spec 14294 240 14301
subst 14280 14283 14281 14291 14302
subst 14280 14281 14083 14282 14303
= 12908 7976
= 241 1
+ 127 51
= 414 9986
spec 15 127 5365
spec 14308 51 14309
= 1 14233
= 14233 1
+ 127 0
s 14313
+ 240 0
s 14315
= 14316 193
add0 127
law 14318
refl 14314
law 14320
subst 14317 14313 127 14319 14321
addS 127 0
law 14323
subst 14312 14314 238 14322 14324
refl 14307
law 14326
subst 14311 14307 238 14325 14327
subst 14306 14307 14277 14310 14328
refl 12873
law 14330
subst 14305 238 14277 14329 14331
subst 14276 14278 14083 14304 14332
refl 12874
law 14334
subst 14275 12873 14083 14333 14335
subst 14216 14257 14217 14274 14336
subst 14216 14217 14084 14256 14337
refl 14213
law 14339
subst 14215 12874 14084 14338 14340
= 13944 12914
spec 13456 1 13457
refl 13940
law 14344
subst 14342 8 13 14343 14345
subst 14082 14213 14085 14341 14346
subst 14082 14085 13976 14212 14347
refl 13941
law 14349
subst 14081 13940 13976 14348 14350
subst 13971 13977 13969 14080 14351
subst 13970 13941 13969 14352 14350
+ 13966 14092
+ 8680 127
+ 13980 14355
+ 17 14356
+ 14357 14095
= 14358 1
+ 7398 13965
+ 13962 14360
+ 1 14361
+ 5 14362
+ 9402 14356
+ 13979 14364
+ 5 14365
+ 17 14366
= 14367 1
+ 5 14361
+ 1 14369
+ 17 14365
+ 5 14371
= 14372 8
= 14371 1
+ 5 14360
+ 13962 14375
+ 17 14364
+ 13979 14377
= 14378 13998
+ 17 14005
+ 9402 25
= 14380 14381
+ 5 113
= 14033 14383
all 14384
spec 34 5 5365
spec 14385 7398 14386
spec 14382 13965 14387
refl 14376
law 14389
subst 14379 14375 13967 14388 14390
+ 17 13998
+ 13979 25
= 14392 14393
spec 14385 13962 14386
spec 14394 14360 14395
subst 14374 14376 13968 14391 14396
refl 14370
law 14398
subst 14373 14369 13968 14397 14399
spec 14385 1 14386
spec 32 14361 14401
subst 14368 14370 13969 14400 14402
+ 13965 14092
+ 5 14404
+ 14356 14095
+ 17 14406
= 14407 25
= 14406 1
+ 7398 13964
+ 13962 14410
+ 1 14411
+ 13963 14412
+ 9402 14355
+ 13979 14414
+ 5 14415
+ 13980 14416
= 14417 1
+ 13963 14411
+ 1 14419
+ 13980 14415
+ 5 14421
= 14422 8
= 14421 1
+ 13963 14410
+ 13962 14425
+ 13980 14414
+ 13979 14427
= 14428 13998
+ 13980 14005
+ 13980 1
+ 9402 14431
= 14430 14432
+ 14018 1
+ 5 14434
= 14021 14435
all 14436
spec 34 13963 5365
spec 14437 7398 14438
spec 14433 13964 14439
refl 14426
law 14441
subst 14429 14425 14360 14440 14442
+ 13980 13998
+ 13979 14431
= 14444 14445
spec 14437 13962 14438
spec 14446 14410 14447
subst 14424 14426 14361 14443 14448
refl 14420
law 14450
subst 14423 14419 14361 14449 14451
+ 13980 8
+ 5 14431
= 14453 14454
spec 14437 1 14438
spec 14455 14411 14456
subst 14418 14420 14362 14452 14457
+ 13964 14092
+ 13963 14459
+ 14355 14095
+ 13980 14461
= 14462 14431
= 14461 1
+ 7398 112
+ 13962 14465
+ 1 14466
+ 8678 14467
+ 9402 127
+ 13979 14469
+ 5 14470
+ 8680 14471
= 14472 1
+ 8678 14466
+ 1 14474
+ 8680 14470
+ 5 14476
= 14477 8
= 14476 1
+ 8678 14465
+ 13962 14480
+ 8680 14469
+ 13979 14482
= 14483 13998
+ 8680 14005
+ 9402 14014
= 14485 14486
* 112 1005
+ 14488 8
+ 14488 1
+ 5 14490
= 14489 14491
all 14492
spec 34 8678 5365
spec 14493 7398 14494
spec 14487 112 14495
refl 14481
law 14497
subst 14484 14480 14410 14496 14498
+ 8680 13998
+ 13979 14014
= 14500 14501
spec 14493 13962 14494
spec 14502 14465 14503
subst 14479 14481 14411 14499 14504
refl 14475
law 14506
subst 14478 14474 14411 14505 14507
+ 8680 8
+ 5 14014
= 14509 14510
spec 14493 1 14494
spec 14511 14466 14512
subst 14473 14475 14412 14508 14513
+ 112 14092
+ 8678 14515
+ 127 14095
+ 8680 14517
= 14518 14014
= 14517 1
+ 112 14091
+ 1 14521
+ 127 14094
+ 5 14523
= 14524 8
= 14523 1
+ 112 7398
+ 13962 14527
+ 127 9402
+ 13979 14529
= 14530 13998
= 128 9981
spec 15 112 5365
spec 14532 7398 14533
refl 14528
law 14535
subst 14531 14527 14465 14534 14536
+ 127 13998
+ 13979 128
= 14538 14539
+ 240 8
+ 5 414
= 14541 14542
all 14543
spec 34 112 5365
spec 14544 13962 14545
spec 14540 7398 14546
subst 14526 14528 14466 14537 14547
refl 14522
law 14549
subst 14525 14521 14466 14548 14550
+ 127 8
+ 5 128
= 14552 14553
spec 14544 1 14545
spec 14554 14091 14555
subst 14520 14522 14467 14551 14556
refl 14516
law 14558
subst 14519 14515 14467 14557 14559
+ 14355 1
+ 8680 128
= 14561 14562
+ 14488 5
+ 14564 1
= 14565 14489
all 14566
spec 23 8678 5365
spec 14567 112 14568
spec 14563 14092 14569
subst 14464 14516 14468 14560 14570
subst 14464 14468 14412 14514 14571
refl 14460
law 14573
subst 14463 14459 14412 14572 14574
+ 14356 1
+ 13980 14561
= 14576 14577
spec 14023 13964 14024
spec 14578 14092 14579
subst 14409 14460 14413 14575 14580
subst 14409 14413 14362 14458 14581
refl 14405
law 14583
subst 14408 14404 14362 14582 14584
+ 14357 1
+ 17 14576
= 14586 14587
spec 14035 13965 14036
spec 14588 14092 14589
subst 14359 14405 14363 14585 14590
subst 14359 14363 13969 14403 14591
+ 13966 13705
+ 14357 13954
= 14594 14586
= 13954 1
* 14084 1
* 14088 5
= 14598 1
* 14083 1
+ 55 14600
* 14087 5
+ 357 14602
= 14603 1
+ 1 14600
+ 5 14602
= 14606 8
= 14602 1
* 7974 1
+ 14609 7966
* 13978 5
+ 14611 9410
= 14612 1
+ 13962 7966
+ 13979 9410
= 14615 13998
spec 7977 1 7978
refl 14614
law 14618
subst 14616 7966 7398 14617 14619
+ 1 9410
= 14612 14621
= 14611 1
* 127 7398
* 240 9402
= 14625 1
* 1 127
* 14627 240
* 8678 1
* 5 7966
= 14629 14630
spec 86 1 5365
spec 85 127 14632
spec 14631 240 14633
* 127 1
* 14635 240
* 8691 538
= 14637 7976
= 7966 7398
spec 66 127 5365
spec 14639 1 14640
refl 14636
law 14642
subst 14638 14635 14627 14641 14643
= 1 14637
* 8691 1
* 240 59
= 14646 14647
* 9410 1
* 538 59
= 14649 14650
all 14651
spec 86 127 5365
spec 14652 1 14653
spec 14648 240 14654
subst 14645 14636 14624 14655 14643
subst 14626 14636 14628 14644 14656
subst 14626 14628 13962 14634 14657
* 127 7966
* 240 9410
= 14660 7966
refl 14659
law 14662
subst 14661 7966 7398 14617 14663
* 13978 1
* 240 7975
= 14665 14666
spec 14652 240 14653
spec 14667 1 14668
subst 14623 14659 14624 14664 14669
subst 14623 14624 13962 14658 14670
refl 14610
law 14672
subst 14622 14609 13962 14671 14673
subst 14613 14614 14091 14620 14674
* 14087 1
+ 14665 7975
= 14676 14677
* 14248 1
* 14017 1
+ 14680 59
= 14679 14681
all 14682
spec 80 7974 5365
spec 14683 240 14684
spec 14678 1 14685
subst 14608 14610 14091 14675 14686
refl 14605
law 14688
subst 14607 14600 14091 14687 14689
+ 1 14602
= 14603 14691
spec 56 1 5365
refl 14601
law 14694
subst 14692 55 1 14693 14695
subst 14604 14605 14092 14690 14696
* 14088 1
+ 55 14676
= 14698 14699
spec 14299 14083 14300
spec 14700 1 14701
subst 14599 14601 14092 14697 14702
= 13954 64
subst 14704 12874 14084 14338 13957
subst 14596 14597 14092 14703 14705
refl 14593
law 14707
subst 14595 13705 14092 14706 14708
+ 1 13954
= 13960 14710
= 13951 1
= 13951 9981
= 13950 1
= 13950 70
refl 13947
law 14716
subst 14715 12874 14084 14338 14717
subst 14714 14118 13973 14164 14718
refl 13948
law 14720
subst 14713 13947 13973 14719 14721
subst 14712 14001 13966 14039 14722
+ 13948 13705
refl 14724
law 14725
subst 14711 13948 13966 14723 14726
subst 13961 14593 14354 14709 14727
subst 13961 14354 13969 14592 14728
subst 13961 13969 13941 14353 14729
subst 13953 13705 17 13959 14730
subst 13946 13948 538 13949 14731
mp 13942 13943 14732
intro 14733
mp 13939 5365 14734
intro 14735
gen 14736
mp 13934 5365 14737
intro 14738
dne 14739
mp 13931 5365 14740
intro 14741
gen 14742
mp 332 13926 14743
intro 14744
dne 14745
mp 2289 13920 14746
intro 14747
intro 14748
intro 14749
gen 14750
gen 14751
gen 14752
gen 14753
gen 14754
mp 2299 13913 14755
intro 14756
+ 7939 17
* 2399 14758
+ 112 14759
= 14760 1
* 5 112
* 1 14762
* 1 8666
* 112 112
* 17 14765
* 1 14766
+ 17 8666
+ 5 14768
+ 14767 14769
+ 14764 14770
+ 14763 14771
+ 64 14772
* 5 14758
+ 14774 112
* 14775 238
+ 14776 17
= 1 14777
= 14777 1
+ 14767 14768
+ 14764 14780
+ 14763 14781
+ 64 14782
+ 14783 5
* 17 127
* 5 14785
* 112 127
* 5 14787
* 127 127
* 112 14789
* 5 14790
+ 112 14787
+ 14791 14792
+ 14788 14793
+ 14786 14794
+ 7439 14795
+ 14796 17
= 14797 1
+ 14782 5
+ 64 14799
+ 14795 17
+ 7439 14801
+ 7439 1
= 14802 14803
= 14801 1
+ 14781 5
+ 14763 14806
+ 14794 17
+ 14786 14808
+ 14786 1
= 14809 14810
= 14808 1
+ 14780 5
+ 14764 14813
+ 14793 17
+ 14788 14815
+ 14788 1
= 14816 14817
= 14815 1
+ 14768 5
+ 14767 14820
+ 14792 17
+ 14791 14822
+ 14791 1
= 14823 14824
= 14822 1
+ 5 8666
+ 17 14827
+ 112 25
+ 17 113
= 14829 14830
all 14554
spec 34 17 5365
spec 14832 5 14833
spec 14831 8666 14834
+ 8666 5
+ 17 14836
+ 14787 17
+ 112 14838
= 14839 113
+ 14787 1
+ 1 14787
= 14841 14842
spec 15 8666 5365
spec 14843 5 14844
refl 14837
law 14846
subst 14840 14836 14827 14845 14847
+ 14792 1
+ 112 14841
= 14849 14850
+ 12396 1
= 14852 14552
all 14853
spec 23 17 5365
spec 14854 8666 14855
spec 14851 5 14856
subst 14826 14837 14828 14848 14857
subst 14826 14828 14769 14835 14858
refl 14821
law 14860
subst 14825 14820 14769 14859 14861
+ 14793 1
+ 14791 14849
= 14863 14864
* 240 240
* 127 14866
* 17 14867
+ 14868 5
+ 14869 1
+ 14868 8
= 14870 14871
all 14872
spec 23 14767 5365
spec 14873 14768 14874
spec 14865 5 14875
subst 14819 14821 14770 14862 14876
refl 14814
law 14878
subst 14818 14813 14770 14877 14879
+ 14794 1
+ 14788 14863
= 14881 14882
* 17 7974
+ 14884 5
+ 14885 1
+ 14884 8
= 14886 14887
all 14888
spec 23 14764 5365
spec 14889 14780 14890
spec 14883 5 14891
subst 14812 14814 14771 14880 14892
refl 14807
law 14894
subst 14811 14806 14771 14893 14895
+ 14795 1
+ 14786 14881
= 14897 14898
* 112 240
* 17 14900
+ 14901 5
+ 14902 1
+ 14901 8
= 14903 14904
all 14905
spec 23 14763 5365
spec 14906 14781 14907
spec 14899 5 14908
subst 14805 14807 14772 14896 14909
refl 14800
law 14911
subst 14804 14799 14772 14910 14912
+ 14796 1
+ 7439 14897
= 14914 14915
+ 14836 1
+ 8666 8
= 14917 14918
all 14919
spec 23 64 5365
spec 14920 14782 14921
spec 14916 5 14922
subst 14798 14800 14773 14913 14923
= 14777 42
= 14776 1
+ 14764 17
+ 64 14927
+ 51 112
* 14928 14929
+ 14788 112
+ 7439 14931
* 14932 14277
= 14933 1
+ 64 14763
+ 14935 14781
+ 7439 14786
+ 14937 1
+ 7439 14810
= 14938 14939
spec 14920 14763 14921
spec 14940 14781 14941
* 64 14929
* 14927 14929
+ 14943 14944
* 7439 14277
* 14931 14277
+ 14946 14947
= 14948 1
+ 14935 14944
+ 14937 14947
= 14951 14938
= 14947 1
+ 14764 14767
+ 14954 14768
+ 14788 14791
+ 14956 1
+ 14788 14824
= 14957 14958
spec 14889 14767 14890
spec 14959 14768 14960
* 14764 14929
* 17 14929
+ 14962 14963
* 14788 14277
* 112 14277
+ 14965 14966
= 14967 1
+ 14954 14963
+ 14956 14966
= 14970 14957
= 14966 1
+ 14131 8666
* 112 51
+ 14974 14787
= 14975 14842
spec 53 17 5365
refl 14973
law 14978
subst 14976 14131 17 14977 14979
* 112 356
+ 14974 2099
= 14981 14982
* 127 8
* 127 5
+ 14985 14635
= 14984 14986
all 14987
spec 74 17 5365
spec 14988 51 14989
spec 14983 112 14990
subst 14972 14973 14768 14980 14991
refl 14969
law 14993
subst 14971 14963 14768 14992 14994
+ 1 14966
= 14967 14996
= 14965 1
* 14764 51
* 14764 112
+ 14999 15000
* 14788 51
* 14788 127
+ 15002 15003
= 15004 1
+ 14764 15000
+ 14788 15003
= 15007 14817
= 15003 1
* 8666 112
* 1 15010
* 14787 127
* 5 15012
= 15013 59
* 14787 1
* 112 14635
= 15015 15016
* 14985 1
* 127 59
= 15018 15019
all 15020
spec 86 17 5365
spec 15021 112 15022
spec 15017 112 15023
refl 15011
law 15025
subst 15014 15010 14766 15024 15026
* 14788 1
* 5 15015
= 15028 15029
spec 85 8666 14632
spec 15030 112 15031
subst 15009 15011 14767 15027 15032
refl 15006
law 15034
subst 15008 15000 14767 15033 15035
+ 1 15003
= 15004 15037
spec 53 14764 5365
refl 15001
law 15040
subst 15038 14999 14764 15039 15041
subst 15005 15006 14954 15036 15042
* 14788 356
+ 15002 15028
= 15044 15045
* 14884 8
* 14884 5
* 14884 1
+ 15048 15049
= 15047 15050
all 15051
spec 74 14764 5365
spec 15052 51 15053
spec 15046 112 15054
subst 14998 15001 14954 15043 15055
refl 14964
law 15057
subst 14997 14962 14954 15056 15058
subst 14968 14969 14955 14995 15059
* 14931 1
+ 15028 2099
= 15061 15062
* 14885 1
+ 15049 59
= 15064 15065
all 15066
spec 80 14764 5365
spec 15067 17 15068
spec 15063 14929 15069
subst 14953 14964 14955 15060 15070
subst 14953 14955 14781 14961 15071
refl 14950
law 15073
subst 14952 14944 14781 15072 15074
+ 1 14947
= 14948 15076
= 14946 1
* 64 51
* 64 112
+ 15079 15080
* 7439 51
* 7439 127
+ 15082 15083
= 15084 1
+ 64 15080
+ 7439 15083
= 15087 14803
* 7439 1
* 5 70
= 15089 15090
spec 85 5 14632
spec 15091 112 15092
refl 15086
law 15094
subst 15088 15080 14763 15093 15095
+ 1 15083
= 15084 15097
spec 53 64 5365
refl 15081
law 15100
subst 15098 15079 64 15099 15101
subst 15085 15086 14935 15096 15102
* 7439 356
+ 15082 15089
= 15104 15105
* 8666 8
* 8666 5
+ 15108 8723
= 15107 15109
all 15110
spec 74 64 5365
spec 15111 51 15112
spec 15106 112 15113
subst 15078 15081 14935 15103 15114
refl 14945
law 15116
subst 15077 14943 14935 15115 15117
subst 14949 14950 14936 15075 15118
* 14932 1
+ 15089 15061
= 15120 15121
* 14836 1
+ 8723 59
= 15123 15124
all 15125
spec 80 64 5365
spec 15126 14927 15127
spec 15122 14929 15128
subst 14934 14945 14936 15119 15129
subst 14934 14936 14783 14942 15130
* 14928 261
* 14932 238
= 15133 15120
= 238 1
+ 112 51
spec 14532 51 14533
= 1 14307
= 14307 1
+ 112 0
s 15140
= 14314 193
add0 112
law 15143
refl 15141
law 15145
subst 15142 15140 112 15144 15146
addS 112 0
law 15148
subst 15139 15141 261 15147 15149
refl 15136
law 15151
subst 15138 15136 261 15150 15152
subst 15135 15136 14929 15137 15153
refl 15132
law 15155
subst 15134 261 14929 15154 15156
* 1 238
= 14776 15158
= 14775 1
+ 64 14764
+ 15161 17
+ 7439 14788
+ 15163 1
+ 7439 14817
= 15164 15165
spec 14920 14764 14921
spec 15166 17 15167
= 14775 12579
= 14774 1
* 1 14827
* 5 25
+ 7439 59
= 15172 15173
spec 73 5 14182
spec 15174 8666 15175
= 14774 59
= 14758 1
= 14758 42
= 14635 14627
spec 66 112 5365
spec 15180 17 15181
refl 2268
law 15183
subst 15179 2178 8666 15182 15184
subst 15178 14836 14827 14845 15185
refl 2271
law 15187
subst 15177 2268 14827 15186 15188
subst 15170 15171 15161 15176 15189
refl 2272
law 15191
subst 15169 2271 15161 15190 15192
subst 15160 15162 14928 15168 15193
refl 2273
law 15195
subst 15159 2272 14928 15194 15196
subst 14926 15132 14930 15157 15197
subst 14926 14930 14783 15131 15198
refl 2274
law 15200
subst 14925 2273 14783 15199 15201
subst 14779 14784 14773 14924 15202
subst 14778 2274 14773 15203 15201
+ 14767 14827
+ 14764 15205
+ 14763 15206
+ 64 15207
+ 17 15208
+ 17 14787
+ 14791 15210
+ 14788 15211
+ 14786 15212
+ 7439 15213
+ 112 15214
= 15215 1
+ 17 15207
+ 64 15217
+ 112 15213
+ 7439 15219
= 15220 14803
= 15219 1
+ 17 15206
+ 14763 15223
+ 112 15212
+ 14786 15225
= 15226 14810
= 15225 1
+ 17 15205
+ 14764 15229
+ 112 15211
+ 14788 15231
= 15232 14817
= 15231 1
+ 14767 14828
+ 112 15210
+ 14791 15236
= 15237 14824
refl 15235
law 15239
subst 15238 14828 14769 14835 15240
+ 112 14824
+ 14791 113
= 15242 15243
spec 14832 14767 14833
spec 15244 14827 15245
subst 15234 15235 14770 15241 15246
refl 15230
law 15248
subst 15233 15229 14770 15247 15249
+ 112 14817
+ 14788 113
= 15251 15252
spec 14832 14764 14833
spec 15253 15205 15254
subst 15228 15230 14771 15250 15255
refl 15224
law 15257
subst 15227 15223 14771 15256 15258
+ 112 14810
+ 14786 113
= 15260 15261
spec 14832 14763 14833
spec 15262 15206 15263
subst 15222 15224 14772 15259 15264
refl 15218
law 15266
subst 15221 15217 14772 15265 15267
+ 112 14803
+ 7439 113
= 15269 15270
spec 14832 64 14833
spec 15271 15207 15272
subst 15216 15218 14773 15268 15273
= 14760 113
= 14759 1
+ 1 7440
+ 51 15277
* 15278 14827
* 5 127
+ 5 15280
+ 51 15281
* 15282 15210
= 15283 1
+ 14763 14954
+ 64 15285
+ 14827 15286
+ 14786 14956
+ 7439 15288
+ 15210 15289
= 15290 1
+ 14767 8666
+ 14764 15292
+ 14763 15293
+ 64 15294
+ 5 15295
+ 14791 14787
+ 14788 15297
+ 14786 15298
+ 7439 15299
+ 17 15300
= 15301 1
+ 5 15294
+ 64 15303
+ 17 15299
+ 7439 15305
= 15306 14803
= 15305 1
+ 5 15293
+ 14763 15309
+ 17 15298
+ 14786 15311
= 15312 14810
= 15311 1
+ 5 15292
+ 14764 15315
+ 17 15297
+ 14788 15317
= 15318 14817
+ 17 14824
+ 14791 25
= 15320 15321
spec 14385 14767 14386
spec 15322 8666 15323
refl 15316
law 15325
subst 15319 15315 15205 15324 15326
+ 17 14817
+ 14788 25
= 15328 15329
spec 14385 14764 14386
spec 15330 15292 15331
subst 15314 15316 15206 15327 15332
refl 15310
law 15334
subst 15313 15309 15206 15333 15335
+ 17 14810
+ 14786 25
= 15337 15338
spec 14385 14763 14386
spec 15339 15293 15340
subst 15308 15310 15207 15336 15341
refl 15304
law 15343
subst 15307 15303 15207 15342 15344
+ 17 14803
+ 7439 25
= 15346 15347
spec 14385 64 14386
spec 15348 15294 15349
subst 15302 15304 15208 15345 15350
+ 8666 15286
+ 5 15352
+ 14787 15289
+ 17 15354
= 15355 25
= 15354 1
+ 8666 15285
+ 64 15358
+ 14787 15288
+ 7439 15360
= 15361 14803
= 15360 1
+ 8666 14954
+ 14763 15364
+ 14787 14956
+ 14786 15366
= 15367 14810
= 15366 1
+ 8666 14767
+ 14764 15370
+ 14787 14791
+ 14788 15372
= 15373 14817
spec 14843 14767 14844
refl 15371
law 15376
subst 15374 15370 15292 15375 15377
+ 14787 14817
+ 14788 14841
= 15379 15380
+ 7974 8
+ 7974 1
+ 5 15383
= 15382 15384
all 15385
spec 34 8666 5365
spec 15386 14764 15387
spec 15381 14767 15388
subst 15369 15371 15293 15378 15389
refl 15365
law 15391
subst 15368 15364 15293 15390 15392
+ 14787 14810
+ 14786 14841
= 15394 15395
spec 15386 14763 15387
spec 15396 14954 15397
subst 15363 15365 15294 15393 15398
refl 15359
law 15400
subst 15362 15358 15294 15399 15401
+ 14787 14803
+ 7439 14841
= 15403 15404
spec 15386 64 15387
spec 15405 15285 15406
subst 15357 15359 15295 15402 15407
refl 15353
law 15409
subst 15356 15352 15295 15408 15410
+ 15210 1
+ 17 14841
= 15412 15413
spec 14035 8666 14036
spec 15414 15286 15415
subst 15291 15353 15296 15411 15416
subst 15291 15296 15208 15351 15417
* 51 14827
* 15277 14827
+ 15419 15420
* 51 15210
* 15281 15210
+ 15422 15423
= 15424 1
+ 14827 15420
+ 15210 15423
= 15427 15412
= 15423 1
+ 14763 14767
+ 15161 15430
+ 14786 14791
+ 15163 15432
= 15433 1
+ 14764 15430
+ 64 15435
+ 14788 15432
+ 7439 15437
= 15438 14803
+ 14788 14810
+ 14786 14817
= 15440 15441
+ 14884 1
+ 5 15443
= 14887 15444
all 15445
spec 34 14764 5365
spec 15446 14763 15447
spec 15442 14767 15448
refl 15436
law 15450
subst 15439 15435 15285 15449 15451
spec 15166 15430 15167
subst 15434 15436 15286 15452 15453
* 7440 14827
+ 15171 15455
* 5 15210
* 15280 15210
+ 15457 15458
= 15459 1
+ 15161 15455
+ 15163 15458
= 15462 15164
= 15458 1
* 7440 5
* 7440 8666
+ 15465 15466
* 15280 17
* 15280 14787
+ 15468 15469
= 15470 1
+ 14763 15466
+ 14786 15469
= 15473 14810
= 15469 1
* 112 8666
* 1 15476
* 127 14787
* 5 15478
= 15479 59
= 15478 1
* 2178 112
* 7939 127
= 15483 14627
refl 15482
law 15485
subst 15484 2178 8666 15182 15486
= 1 15483
* 7939 1
* 127 2099
= 15489 15490
all 14648
spec 86 112 5365
spec 15492 17 15493
spec 15491 112 15494
subst 15488 15482 15476 15495 15486
subst 15481 15482 15010 15487 15496
subst 15481 15010 14766 15024 15497
refl 15477
law 15499
subst 15480 15476 14766 15498 15500
* 15280 1
* 5 14635
= 15502 15503
spec 85 112 14632
spec 15504 8666 15505
subst 15475 15477 14767 15501 15506
refl 15472
law 15508
subst 15474 15466 14767 15507 15509
+ 1 15469
= 15470 15511
= 15468 1
* 1 148
* 5 146
= 15515 59
spec 15180 5 15181
refl 15514
law 15518
subst 15516 148 14762 15517 15519
spec 15504 5 15505
subst 15513 15514 14763 15520 15521
refl 15467
law 15523
subst 15512 15465 14763 15522 15524
subst 15471 15472 15430 15510 15525
* 15280 25
+ 15468 15502
= 15527 15528
* 8660 8
* 8660 5
* 8660 1
+ 15531 15532
= 15530 15533
all 15534
spec 74 7440 5365
spec 15535 5 15536
spec 15529 8666 15537
subst 15464 15467 15430 15526 15538
refl 15461
law 15540
subst 15463 15455 15430 15539 15541
+ 1 15458
= 15459 15543
refl 15456
law 15545
subst 15544 15171 15161 15176 15546
subst 15460 15461 15431 15542 15547
* 15281 1
+ 59 15502
= 15549 15550
spec 79 7440 14208
spec 15551 14827 15552
subst 15429 15456 15431 15548 15553
subst 15429 15431 15286 15454 15554
refl 15426
law 15556
subst 15428 15420 15286 15555 15557
+ 1 15423
= 15424 15559
= 15422 1
* 51 8666
+ 357 15562
* 51 14787
+ 10613 15564
= 15565 1
+ 5 15562
+ 17 15564
= 15568 25
spec 56 8666 5365
refl 15567
law 15571
subst 15569 15562 8666 15570 15572
+ 1 15564
= 15565 15574
spec 56 5 5365
refl 15563
law 15577
subst 15575 357 5 15576 15578
subst 15566 15567 14827 15573 15579
* 51 25
+ 10613 55
= 15581 15582
* 51 8
+ 357 55
= 15584 15585
all 15586
spec 74 51 5365
spec 15587 5 15588
spec 15583 8666 15589
subst 15561 15563 14827 15580 15590
refl 15421
law 15592
subst 15560 15419 14827 15591 15593
subst 15425 15426 15287 15558 15594
* 15282 1
+ 55 15549
= 15596 15597
spec 14299 15277 14300
spec 15598 14827 15599
subst 15284 15421 15287 15595 15600
subst 15284 15287 15208 15418 15601
* 15278 2268
* 15282 14758
= 15604 15596
refl 15603
law 15606
subst 15605 2268 14827 15186 15607
* 1 14758
= 14759 15609
= 2399 1
+ 15277 51
+ 15281 51
= 15613 1
+ 51 7440
+ 1 15615
+ 5 356
+ 51 8
= 15617 15618
spec 34 1 5365
spec 33 51 15620
spec 15619 7440 15621
+ 7440 51
+ 1 15623
+ 15280 51
+ 5 15625
= 15626 8
+ 15280 1
+ 1 15280
= 15628 15629
spec 15 7440 5365
spec 15630 51 15631
refl 15624
law 15633
subst 15627 15623 15615 15632 15634
+ 15281 1
+ 5 15628
= 15636 15637
spec 22 7440 14077
spec 15638 51 15639
subst 15614 15624 15616 15635 15640
subst 15614 15616 15278 15622 15641
s 15277
= 1 15613
+ 15277 0
s 15645
+ 15281 0
s 15647
= 15648 193
add0 15277
law 15650
refl 15646
law 15652
subst 15649 15645 15277 15651 15653
addS 15277 0
law 15655
subst 15614 15646 15643 15654 15656
refl 15612
law 15658
subst 15644 15612 15643 15657 15659
= 2399 193
= 246 1
* 14929 1
* 14277 5
= 15664 1
+ 55 2099
+ 357 14985
= 15667 1
+ 1 2099
+ 5 14985
= 15670 8
spec 15180 1 15181
refl 15669
law 15673
subst 15671 2099 7440 15672 15674
+ 1 14985
= 15667 15676
refl 15666
law 15678
subst 15677 55 1 14693 15679
subst 15668 15669 15277 15675 15680
* 14277 1
+ 55 14635
= 15682 15683
spec 14299 112 14300
spec 15684 1 15685
subst 15665 15666 15277 15681 15686
= 246 64
refl 266
law 15689
subst 15688 261 14929 15154 15690
subst 15662 15663 15277 15687 15691
refl 2267
law 15693
subst 15661 266 15277 15692 15694
subst 15611 15643 15612 15660 15695
subst 15611 15612 15278 15642 15696
refl 2269
law 15698
subst 15610 2267 15278 15697 15699
subst 15276 15603 15279 15608 15700
subst 15276 15279 15208 15602 15701
refl 2270
law 15703
subst 15275 2269 15208 15702 15704
subst 14761 15209 14773 15274 15705
subst 14761 14773 2274 15204 15706
gen 15707
gen 15708
gen 15709
gen 15710
mp 2279 14757 15711
intro 15712
imp 2248 13487
all 15714
imp 15715 89
all 15716
imp 15717 89
imp 204 15718
all 15719
spec 15719 1 5365
spec 92 1 5365
mp 92 15721 15722
intro 15723
imp 278 13487
all 15725
imp 15726 89
all 15727
imp 15728 89
imp 234 15729
imp 15719 15730
all 15731
imp 388 2257
all 15733
imp 15734 89
all 15735
imp 15736 89
imp 97 15737
ind 15719
* 6 112
s 15740
* 15741 1
* 294 0
s 15743
= 15742 15744
imp 15745 89
all 15746
imp 15747 89
imp 388 15748
all 15749
spec 15735 0 5365
spec 181 1 5365
imp 97 186
imp 2062 15753
imp 108 10724
imp 2766 15755
all 15756
spec 125 193 5365
spec 15757 0 15758
spec 15754 1 15759
mp 388 15760 5365
spec 97 1 5365
mp 97 15761 15762
mp 180 15752 15763
intro 15764
dne 15765
intro 15766
gen 15767
mp 15750 15751 15768
intro 15769
intro 15770
mp 15738 15739 15771
spec 13422 5 13423
mp 102 15773 13425
mp 234 15774 5365
mp 204 5365 15775
= 7 238
imp 15777 89
all 15778
imp 15779 89
* 12909 17
s 15781
= 13497 15782
imp 15783 89
all 15784
imp 15785 89
imp 15780 15786
all 15787
imp 15788 89
all 15789
imp 15790 89
* 2209 5
= 15792 13706
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
all 15797
= 113 112
imp 15799 89
all 15800
imp 15801 89
* 2323 5
= 15803 13718
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 13478 15810
imp 13653 15811
imp 12907 15812
imp 12900 15813
imp 12464 12957
imp 2090 15815
all 15816
* 2418 5
s 13744
= 15818 15819
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
imp 234 15826
imp 13038 15827
imp 15817 15828
imp 12953 15829
all 15830
= 356 1005
imp 15832 89
all 15833
imp 15834 89
= 59 419
imp 15836 89
all 15837
imp 15838 89
imp 2193 15839
imp 2090 15840
all 15841
* 2450 5
* 12179 1
s 15844
= 15843 15845
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 234 15852
imp 2204 15853
imp 15842 15854
imp 15835 15855
all 15856
all 15857
spec 2225 112 5365
spec 15858 17 15859
spec 15831 17 15860
spec 15814 5 15861
mp 2189 15862 5365
mp 2200 15863 5365
spec 92 17 5365
mp 15802 15864 15865
mp 2471 15866 5365
* 13849 17
s 15868
= 13881 15869
imp 15870 89
all 15871
imp 15872 89
imp 910 15873
all 15874
imp 15875 89
all 15876
imp 15877 89
= 7 539
imp 15879 89
all 15880
imp 15881 89
* 13178 1
* 13206 17
s 15884
= 15883 15885
imp 15886 89
all 15887
imp 15888 89
imp 15882 15889
all 15890
imp 15891 89
all 15892
imp 15893 89
* 127 15869
+ 15895 17
* 13849 15896
s 15897
= 13881 15898
imp 15899 89
all 15900
imp 15901 89
imp 910 15902
all 15903
* 17 13706
+ 15905 1
spec 15892 15906 5365
* 2450 1
= 15908 5
imp 15909 89
all 15910
imp 15911 89
s 13954
* 13551 15913
* 112 15913
+ 15915 5
* 12909 15916
s 15917
= 1 15898
* 13849 1
s 15920
* 127 15921
+ 15922 1
* 13849 15923
s 15924
* 13851 15921
= 15925 15926
* 13206 1
s 15928
* 5 15929
+ 15930 1
* 13206 15931
s 15932
* 13206 5
s 15934
* 15935 15929
= 15933 15936
all 15937
spec 2236 12909 5365
spec 15938 112 15939
spec 15927 5 15940
refl 15918
law 15942
subst 15919 15918 15914 15941 15943
imp 7968 89
* 13851 15869
= 13881 15946
imp 15947 89
all 15948
imp 15949 89
* 13206 240
s 15951
= 15908 15952
imp 15953 89
all 15954
imp 15955 89
* 15952 5
= 15908 15957
imp 15958 89
all 15959
imp 15960 89
imp 15956 15961
= 13801 17
imp 15963 89
all 15964
imp 15965 89
= 13801 69
imp 15967 89
all 15968
imp 15969 89
imp 15966 15970
all 15971
* 193 538
s 15973
spec 2110 15974 5365
spec 15972 13551 15975
spec 15962 15913 15976
= 7 240
imp 15978 89
all 15979
imp 15980 89
= 15883 15952
imp 15982 89
all 15983
imp 15984 89
imp 13878 15985
spec 15986 1 5365
spec 210 1 5365
spec 209 127 15988
spec 2113 1 5365
spec 2112 127 15990
mp 910 15991 5365
mp 8528 15989 15992
mp 15945 15993 5365
mp 15981 15987 15994
mp 13885 15977 15995
mp 15950 5365 15996
intro 15997
* 13206 112
s 15999
* 15952 16000
= 15883 16001
imp 16002 89
all 16003
imp 16004 89
subst 7430 1 127 5365 7436
* 1130 1
= 16007 5
imp 16008 89
all 16009
imp 16010 89
* 15913 13551
= 1 15946
* 13851 1
* 1 13851
= 16014 16015
spec 66 13551 5365
spec 16016 15913 16017
refl 15914
law 16019
subst 16013 15914 16012 16018 16020
* 12149 1
= 16022 15869
imp 16023 89
all 16024
imp 16025 89
= 16007 16000
imp 16027 89
all 16028
imp 16029 89
* 16000 5
= 16007 16031
imp 16032 89
all 16033
imp 16034 89
imp 16030 16035
* 7038 1
= 16037 17
imp 16038 89
all 16039
imp 16040 89
= 16037 69
imp 16042 89
all 16043
imp 16044 89
imp 16041 16045
all 16046
spec 2110 12120 5365
spec 16047 15913 16048
spec 16036 13551 16049
* 12120 17
= 16051 15913
spec 16024 17 5365
mp 16052 16053 5365
intro 16054
mp 16026 16050 16055
subst 16011 16012 15914 16021 16056
subst 16005 127 1 16006 16057
mp 15950 5365 16058
intro 16059
mp 15945 15998 16060
intro 16061
dne 16062
subst 15912 15914 15918 15944 16063
intro 16064
gen 16065
mp 15904 15907 16066
intro 16067
mp 15894 5365 16068
intro 16069
gen 16070
mp 15795 5365 16071
intro 16072
dne 16073
mp 15878 5365 16074
intro 16075
gen 16076
mp 15798 15867 16077
intro 16078
dne 16079
mp 15791 5365 16080
intro 16081
gen 16082
mp 15717 15776 16083
intro 16084
dne 16085
intro 16086
intro 16087
gen 16088
mp 15732 15772 16089
mp 15720 15724 16090
intro 16091
intro 16092
gen 16093
gen 16094
mp 2266 15713 16095
intro 16096
s 148
* 17 16098
+ 16099 5
* 112 16100
s 16101
= 16102 1
* 17 17
* 5 16104
* 1 16105
+ 7946 7439
+ 16106 16107
+ 51 16108
s 2178
* 16110 16098
= 1 16111
= 16111 1
+ 51 7439
+ 51 7946
* 16114 16115
+ 51 8666
+ 51 14762
* 16117 16118
= 16119 1
+ 16106 7439
+ 16115 16121
* 5 14766
+ 16123 8666
+ 16118 16124
= 16125 1
+ 7946 16121
+ 51 16127
+ 14762 16124
+ 51 16129
= 16130 356
+ 16123 1
+ 14762 16132
+ 14762 1
+ 16123 16134
= 16133 16135
+ 14785 8
+ 14785 1
+ 5 16138
= 16137 16139
all 16140
spec 34 7946 5365
spec 16141 16106 16142
spec 16136 7439 16143
refl 16128
law 16145
subst 16131 16127 16108 16144 16146
+ 16118 1
+ 51 16134
= 16148 16149
+ 14295 1
= 16151 15618
all 16152
spec 23 51 5365
spec 16153 7946 16154
spec 16150 16121 16155
subst 16126 16128 16109 16147 16156
* 51 16115
* 7439 16115
+ 16158 16159
* 51 16118
* 8666 16118
+ 16161 16162
= 16163 1
+ 16115 16159
+ 16118 16162
= 16166 16148
= 16162 1
+ 7439 16106
+ 8666 1
+ 1 8666
= 16170 16171
spec 15 7439 5365
spec 16172 16106 16173
* 7439 7946
+ 15082 16175
* 8666 51
* 8666 14762
+ 16177 16178
= 16179 1
+ 7439 16175
+ 8666 16178
= 16182 16170
= 16178 1
* 1 16104
* 5 16185
* 5 14765
* 17 16187
= 16188 1
* 64 16104
spec 15091 16104 15092
* 59 16104
* 69 14765
* 1 14765
= 16193 16194
= 70 7946
spec 66 5 5365
spec 16196 1 16197
refl 16192
law 16199
subst 16195 59 64 16198 16200
= 1 16193
spec 8687 1 8688
spec 84 16104 16203
subst 16202 16192 16186 16204 16200
subst 16189 16192 16190 16201 16205
subst 16189 16190 16106 16191 16206
* 17 7946
* 5 16208
* 112 14762
* 17 16210
= 16211 70
= 16210 1
* 7946 17
* 14762 1
* 5 2099
= 16215 16216
spec 85 17 14632
spec 16217 17 16218
* 70 17
* 148 112
= 16221 7440
spec 7441 1 7442
refl 16220
law 16224
subst 16222 70 7946 16223 16225
= 1 16221
spec 15021 1 15022
spec 8686 17 16228
subst 16227 16220 16208 16229 16225
subst 16213 16220 16214 16226 16230
subst 16213 16214 16185 16219 16231
refl 16209
law 16233
subst 16212 16208 16185 16232 16234
spec 8725 7946 8726
subst 16184 16209 16186 16235 16236
subst 16184 16186 16106 16207 16237
refl 16181
law 16239
subst 16183 16175 16106 16238 16240
+ 1 16178
= 16179 16242
spec 53 7439 5365
refl 16176
law 16245
subst 16243 15082 7439 16244 16246
subst 16180 16181 16169 16241 16247
* 8666 356
+ 16177 8723
= 16249 16250
* 14787 8
* 14787 5
+ 16253 15015
= 16252 16254
all 16255
spec 74 7439 5365
spec 16256 51 16257
spec 16251 7946 16258
subst 16168 16176 16169 16248 16259
subst 16168 16169 16121 16174 16260
refl 16165
law 16262
subst 16167 16159 16121 16261 16263
+ 1 16162
= 16163 16265
= 16161 1
* 51 51
* 51 7946
+ 16268 16269
* 51 14762
+ 16268 16271
= 16272 1
+ 51 16269
+ 51 16271
= 16275 356
spec 56 7946 5365
refl 16274
law 16278
subst 16276 16269 7946 16277 16279
+ 1 16271
= 16272 16281
spec 56 51 5365
refl 16270
law 16284
subst 16282 16268 51 16283 16285
subst 16273 16274 16115 16280 16286
* 51 356
+ 16268 55
= 16288 16289
spec 15587 51 15588
spec 16290 7946 16291
subst 16267 16270 16115 16287 16292
refl 16160
law 16294
subst 16266 16158 16115 16293 16295
subst 16164 16165 16122 16264 16296
* 16117 1
+ 55 8723
= 16298 16299
spec 14299 7439 14300
spec 16300 16115 16301
subst 16120 16160 16122 16297 16302
subst 16120 16122 16109 16157 16303
* 16114 2227
* 16117 16098
= 16306 16298
= 16098 1
+ 7946 51
+ 1 14762
= 16134 16310
spec 15 7946 5365
spec 16311 51 16312
s 7946
+ 14762 51
= 1 16315
= 16315 1
+ 7946 0
s 16318
+ 14762 0
s 16320
= 16321 193
add0 7946
law 16323
refl 16319
law 16325
subst 16322 16318 7946 16324 16326
addS 7946 0
law 16328
subst 16317 16319 16314 16327 16329
refl 16309
law 16331
subst 16316 16309 16314 16330 16332
= 16098 193
refl 2227
law 16335
subst 16334 70 7946 16223 16336
subst 16308 16314 16309 16333 16337
subst 16308 16309 16115 16313 16338
refl 16305
law 16340
subst 16307 2227 16115 16339 16341
* 1 16098
= 16111 16343
= 16110 1
+ 7439 51
spec 16172 51 16173
s 7439
+ 8666 51
= 1 16349
= 16349 1
+ 7439 0
s 16352
+ 8666 0
s 16354
= 16355 193
add0 7439
law 16357
refl 16353
law 16359
subst 16356 16352 7439 16358 16360
addS 7439 0
law 16362
subst 16351 16353 16348 16361 16363
refl 16346
law 16365
subst 16350 16346 16348 16364 16366
= 16110 193
refl 2232
law 16369
subst 16368 69 7439 7443 16370
subst 16345 16348 16346 16367 16371
subst 16345 16346 16114 16347 16372
refl 2233
law 16374
subst 16344 2232 16114 16373 16375
subst 16113 16305 16116 16342 16376
subst 16113 16116 16109 16304 16377
subst 16112 2233 16109 16378 16375
+ 16108 51
+ 14762 8666
+ 16123 16381
+ 16382 51
= 16383 1
+ 51 16107
+ 16106 16385
+ 16123 356
+ 51 16132
= 16387 16388
* 17 14790
+ 16390 8
+ 16390 1
+ 5 16392
= 16391 16393
all 16394
spec 34 16106 5365
spec 16395 51 16396
spec 16389 16107 16397
+ 16107 51
+ 16106 16399
+ 16381 51
+ 16123 16401
= 16402 16132
= 16401 1
+ 7946 16114
+ 14762 356
= 16406 16149
spec 16141 51 16142
spec 16407 7439 16408
+ 7946 16346
+ 14762 16349
= 16411 16134
refl 16410
law 16413
subst 16412 16346 16114 16347 16414
+ 16381 1
+ 14762 16170
= 16416 16417
+ 14785 5
+ 16419 1
= 16420 16137
all 16421
spec 23 7946 5365
spec 16422 7439 16423
spec 16418 51 16424
subst 16404 16410 16405 16415 16425
subst 16404 16405 16385 16409 16426
refl 16400
law 16428
subst 16403 16399 16385 16427 16429
+ 16382 1
+ 16123 16416
= 16431 16432
+ 16390 5
+ 16434 1
= 16435 16391
all 16436
spec 23 16106 5365
spec 16437 16107 16438
spec 16433 51 16439
subst 16384 16400 16386 16430 16440
subst 16384 16386 16109 16398 16441
s 16108
= 1 16383
+ 16108 0
s 16445
+ 16382 0
s 16447
= 16448 193
add0 16108
law 16450
refl 16446
law 16452
subst 16449 16445 16108 16451 16453
addS 16108 0
law 16455
subst 16384 16446 16443 16454 16456
refl 16380
law 16458
subst 16444 16380 16443 16457 16459
= 16102 193
= 16101 1
* 1 7439
+ 16463 5
+ 1 16464
* 17 16465
* 5 8666
+ 16467 17
+ 5 16468
* 112 16469
= 16470 1
* 17 16464
+ 70 16472
* 112 16468
+ 148 16474
= 16475 1
+ 7946 16472
+ 14762 16474
= 16478 16134
= 16474 1
* 17 16463
+ 16481 69
* 112 16467
+ 16483 2178
= 16484 1
+ 16106 69
+ 16123 2178
= 16487 16132
refl 16486
law 16489
subst 16488 69 7439 7443 16490
+ 1 2178
= 16484 16492
= 16483 1
* 17 7439
* 1 16495
* 5 15476
= 16497 59
= 15476 1
* 7439 17
spec 8725 17 8726
* 69 17
= 15482 7440
refl 16502
law 16504
subst 16503 69 7439 7443 16505
= 1 15482
* 2178 1
* 112 70
= 16508 16509
spec 15021 5 15022
spec 16510 17 16511
subst 16507 16502 16495 16512 16505
subst 16499 16502 16500 16506 16513
subst 16499 16500 16105 16501 16514
refl 16496
law 16516
subst 16498 16495 16105 16515 16517
* 7946 7439
spec 16217 7439 16218
* 70 7439
* 148 8666
= 16522 14764
refl 16521
law 16524
subst 16523 70 7946 16223 16525
= 1 16522
spec 8686 7439 16228
subst 16527 16521 16481 16528 16525
subst 16494 16521 16519 16526 16529
subst 16494 16519 16496 16520 16530
subst 16494 16496 16106 16518 16531
refl 16482
law 16533
subst 16493 16481 16106 16532 16534
subst 16485 16486 16121 16491 16535
+ 16467 1
* 112 16537
+ 16483 2099
= 16538 16539
spec 14988 16463 14989
spec 16540 5 16541
subst 16480 16482 16121 16536 16542
refl 16477
law 16544
subst 16479 16472 16121 16543 16545
+ 1 16474
= 16475 16547
refl 16473
law 16549
subst 16548 70 7946 16223 16550
subst 16476 16477 16127 16546 16551
spec 14988 1 14989
spec 14144 16464 16553
subst 16471 16473 16127 16552 16554
subst 16471 16127 16108 16144 16555
= 16101 2099
= 16100 1
+ 16464 1
+ 16468 5
= 16560 1
+ 16463 13
+ 16467 8
+ 5 16537
= 16563 16564
* 17 14787
+ 16566 8
+ 16566 1
+ 5 16568
= 16567 16569
all 16570
spec 34 16463 5365
spec 16571 1 16572
spec 16565 5 16573
+ 16463 8
+ 16467 18
= 16576 16537
refl 16575
law 16578
subst 16577 8 13 14343 16579
+ 16468 1
+ 16467 25
= 16581 16582
+ 16566 5
+ 16584 1
= 16585 16567
all 16586
spec 23 16463 5365
spec 16587 5 16588
spec 16583 1 16589
subst 16561 16575 16562 16580 16590
subst 16561 16562 16465 16574 16591
= 16100 13
= 16099 1
* 5 16115
* 17 16118
= 16596 1
+ 5 16463
spec 13456 16463 13457
* 5 7946
+ 14128 16600
* 17 14762
+ 14131 16602
= 16603 1
+ 5 16600
+ 17 16602
= 16606 25
= 16602 1
* 64 17
spec 15091 17 15092
* 59 17
* 69 112
= 16612 7440
refl 16611
law 16614
subst 16613 59 64 16198 16615
= 1 16612
spec 84 17 16203
subst 16617 16611 16600 16618 16615
subst 16608 16611 16609 16616 16619
subst 16608 16609 16463 16610 16620
refl 16605
law 16622
subst 16607 16600 16463 16621 16623
+ 1 16602
= 16603 16625
refl 16601
law 16627
subst 16626 14128 5 14154 16628
subst 16604 16605 16598 16624 16629
spec 14161 7946 14162
subst 16597 16601 16598 16630 16631
subst 16597 16598 16464 16599 16632
= 16099 70
refl 2228
law 16635
subst 16634 2227 16115 16339 16636
subst 16594 16595 16464 16633 16637
refl 2229
law 16639
subst 16593 2228 16464 16638 16640
subst 16558 16559 16465 16592 16641
refl 2230
law 16643
subst 16557 2229 16465 16642 16644
subst 16462 16466 16108 16556 16645
refl 2231
law 16647
subst 16461 2230 16108 16646 16648
subst 16103 16443 16380 16460 16649
subst 16103 16380 16109 16442 16650
subst 16103 16109 2233 16379 16651
gen 16652
gen 16653
gen 16654
mp 2237 16097 16655
intro 16656
* 11525 5
* 12120 1
s 16659
= 16658 16660
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
= 58 240
imp 16668 89
all 16669
spec 12906 193 5365
spec 2081 1 5365
mp 2081 16671 16672
imp 2369 186
imp 12753 16674
spec 15757 17 15758
spec 16675 112 16676
+ 193 5
= 16678 17
spec 2246 5 5365
+ 6 17
= 16681 1
+ 51 13
+ 168 5
= 1 16684
= 16684 1
+ 51 17
+ 16687 5
= 16688 1
+ 51 18
= 16690 356
refl 15618
law 16692
subst 16691 8 13 14343 16693
+ 16687 1
+ 51 25
= 16695 16696
spec 16153 5 16154
spec 16697 1 16698
subst 16689 15618 16683 16694 16699
= 16684 13
= 168 1
+ 5 51
spec 13456 51 13457
+ 17 51
= 1 16705
= 16705 1
+ 5 0
s 16708
+ 17 0
s 16710
= 16711 193
add0 5
law 16713
refl 16709
law 16715
subst 16712 16708 5 16714 16716
addS 5 0
law 16718
subst 16707 16709 6 16717 16719
refl 16703
law 16721
subst 16706 16703 6 16720 16722
subst 16702 16703 14295 16704 16723
refl 7
law 16725
subst 16701 6 14295 16724 16726
subst 16686 16151 16683 16700 16727
subst 16685 7 16683 16728 16726
+ 356 5
spec 16153 1 16154
spec 16152 5 16731
= 16681 42
= 6 1
+ 1 51
spec 15 1 5365
spec 14 51 16736
= 1 16703
= 16703 1
+ 1 0
s 16740
= 16709 193
add0 1
law 16743
refl 16741
law 16745
subst 16742 16740 1 16744 16746
addS 1 0
law 16748
subst 16739 16741 193 16747 16749
refl 16735
law 16751
subst 16738 16735 193 16750 16752
subst 16734 16735 356 16737 16753
refl 16678
law 16755
subst 16733 193 356 16754 16756
subst 16682 16730 16683 16732 16757
subst 16682 16683 7 16729 16758
subst 16682 7 17 5365 16759
mp 16679 16680 16760
intro 16761
mp 2248 16677 16762
mp 2806 16763 5365
mp 13478 16673 16764
* 13060 5
s 16022
= 16766 16767
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
* 11525 1
* 11524 11524
* 11524 16776
s 16777
= 16775 16778
imp 16779 89
all 16780
= 356 11524
imp 16782 89
all 16783
imp 16784 89
spec 2176 2205 5365
spec 10479 240 10480
mp 10469 16787 10482
mp 12953 16788 5365
mp 16785 16786 16789
* 241 419
s 16791
* 16792 5
s 16007
= 16793 16794
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
* 238 17
* 238 13059
* 16802 16803
+ 16804 5
* 13060 16805
= 16806 16767
imp 16807 89
all 16808
imp 16809 89
* 261 11524
* 9952 16811
+ 16812 1
spec 16799 16813 5365
* 11525 16813
* 12120 16812
s 16816
= 16815 16817
spec 16808 16812 5365
= 16806 1
* 11525 16812
+ 16821 16775
* 13060 16804
+ 16823 16766
= 16824 1
+ 16821 16778
* 13059 13059
* 13059 16827
s 16828
+ 16823 16829
= 16830 1
* 2322 16812
s 16832
+ 16821 16833
* 12058 16804
s 16835
+ 16823 16836
= 16837 1
+ 11525 2322
* 16839 16812
s 16840
+ 13060 12058
* 16842 16804
s 16843
* 1 16804
s 16845
= 16844 16846
= 1 12149
= 12149 1
+ 261 168
* 16850 538
s 16851
+ 238 261
* 16853 1005
s 16854
= 16855 1
+ 11524 2322
s 16857
= 1 16842
+ 13060 1
+ 13059 1
s 16861
= 16860 16862
spec 11 11524 5365
spec 16863 2322 16864
refl 16839
law 16866
subst 16859 16839 16858 16865 16867
= 16855 193
* 16853 1
+ 249 266
= 16870 16871
+ 241 5
* 16873 1
+ 10337 59
= 16874 16875
all 16876
spec 80 261 5365
spec 16877 168 16878
spec 16872 538 16879
refl 16852
law 16881
subst 16869 16851 16857 16880 16882
subst 16856 16858 16839 16868 16883
s 9382
= 12149 16885
+ 261 17
s 16887
= 1 16853
addS 261 17
law 16890
refl 16850
law 16892
subst 16889 16850 16888 16891 16893
= 241 193
+ 238 112
= 1 16896
refl 16887
law 16898
subst 16897 16887 127 5365 16899
refl 238
law 16901
subst 16895 127 16887 16900 16902
subst 14306 16888 16850 16894 16903
refl 12120
law 16905
subst 16886 238 16850 16904 16906
subst 16849 16852 16839 16884 16907
subst 16848 12120 16839 16908 16906
refl 16841
law 16910
subst 16847 16839 12120 16909 16911
+ 16821 16832
s 16913
+ 16823 16835
s 16915
= 16916 193
= 1 16843
* 16842 1
* 13060 1
* 12058 1
+ 16920 16921
= 16919 16922
+ 16792 5
* 16924 1
* 16792 1
+ 16926 59
= 16925 16927
all 16928
spec 80 11525 5365
spec 16929 2322 16930
spec 16923 16812 16931
refl 16840
law 16933
subst 16918 16840 16913 16932 16934
refl 16914
law 16936
subst 16917 16913 16840 16935 16937
addS 16821 16832
law 16939
subst 16838 16914 16841 16938 16940
subst 16838 16841 16817 16912 16941
+ 16823 193
= 16830 16943
= 1 16835
= 16835 1
* 168 9952
* 538 16811
* 16947 16948
* 1005 16803
* 1 16950
= 16951 16828
* 261 16802
= 1 16953
= 16953 1
* 261 442
* 238 11279
= 16957 249
refl 16956
law 16959
subst 16958 442 538 5365 16960
+ 16467 14762
+ 7439 16962
+ 5 16963
= 1 16957
= 16957 1
+ 5 7439
* 14929 16967
* 14277 14768
= 16969 1
+ 16967 16962
+ 14768 1
+ 17 16170
= 16972 16973
spec 14035 7439 14036
spec 16974 16962 16975
* 51 16967
* 112 16967
+ 16977 16978
* 51 14768
* 127 14768
+ 16980 16981
= 16982 1
+ 16967 16978
+ 14768 16981
= 16985 16972
= 16981 1
+ 14762 16467
+ 1 14785
= 16138 16989
spec 15 14762 5365
spec 16990 16467 16991
* 112 7439
+ 148 16993
* 127 8666
+ 146 16995
= 16996 1
+ 14762 16993
+ 14785 16995
= 16999 16138
= 16995 1
* 5 2178
* 17 7939
= 17003 70
refl 17002
law 17005
subst 17004 2178 8666 15182 17006
* 14762 17
* 14785 1
* 17 14635
= 17009 17010
spec 8687 112 8688
spec 17011 17 17012
* 148 17
* 146 112
= 17015 7440
refl 17014
law 17017
subst 17016 148 14762 15517 17018
= 1 17015
* 146 1
* 127 70
= 17021 17022
spec 15492 5 15493
spec 17023 17 17024
subst 17020 17014 16993 17025 17018
subst 17001 17014 17008 17019 17026
subst 17001 17008 17002 17013 17027
subst 17001 17002 16467 17007 17028
refl 16998
law 17030
subst 17000 16993 16467 17029 17031
+ 1 16995
= 16996 17033
refl 16994
law 17035
subst 17034 148 14762 15517 17036
subst 16997 16998 16988 17032 17037
* 127 25
+ 146 14635
= 17039 17040
* 240 8
+ 8691 7966
= 17042 17043
all 17044
spec 74 112 5365
spec 17045 5 17046
spec 17041 7439 17047
subst 16987 16994 16988 17038 17048
subst 16987 16988 16962 16992 17049
refl 16984
law 17051
subst 16986 16978 16962 17050 17052
+ 1 16981
= 16982 17054
= 16980 1
* 51 7439
+ 357 17057
+ 10613 15562
= 17059 1
+ 5 17057
+ 17 15562
= 17062 25
spec 56 7439 5365
refl 17061
law 17065
subst 17063 17057 7439 17064 17066
+ 1 15562
= 17059 17068
refl 17058
law 17070
subst 17069 357 5 15576 17071
subst 17060 17061 16967 17067 17072
spec 15583 7439 15589
subst 17056 17058 16967 17073 17074
refl 16979
law 17076
subst 17055 16977 16967 17075 17077
subst 16983 16984 16971 17053 17078
spec 15684 16967 15685
subst 16970 16979 16971 17079 17080
subst 16970 16971 16964 16976 17081
* 14929 442
* 14277 11279
= 17084 15682
= 11279 1
* 16687 5
* 14929 17
= 17088 1
+ 357 69
+ 10613 2178
= 17091 1
+ 5 69
+ 17 2178
= 17094 25
refl 17093
law 17096
subst 17095 69 7439 7443 17097
= 17091 16492
refl 17090
law 17100
subst 17099 357 5 15576 17101
subst 17092 17093 16967 17098 17102
= 15663 15666
spec 14299 17 14300
spec 17104 5 17105
subst 17089 17090 16967 17103 17106
= 11279 7946
= 261 1
spec 12580 51 12581
= 1 15136
= 15136 1
= 15141 193
add0 17
law 17114
refl 16711
law 17116
subst 17113 16710 17 17115 17117
addS 17 0
law 17119
subst 17112 16711 168 17118 17120
refl 16705
law 17122
subst 17111 16705 168 17121 17123
subst 17109 16705 16687 17110 17124
refl 442
law 17126
subst 17108 168 16687 17125 17127
subst 17086 17087 16967 17107 17128
refl 17083
law 17130
subst 17085 442 16967 17129 17131
* 1 11279
= 16957 17133
subst 17134 261 14929 15154 16960
subst 16966 17083 16968 17132 17135
subst 16966 16968 16964 17082 17136
subst 16965 16956 16964 17137 16960
+ 5 14762
* 16687 17139
+ 17 14785
* 14929 17141
= 17142 1
+ 7439 16467
+ 17139 17144
+ 8666 16566
+ 17141 17146
= 17147 1
+ 14762 17144
+ 5 17149
+ 14785 17146
+ 17 17151
= 17152 25
= 17151 1
+ 7439 16988
+ 14785 16566
+ 8666 17156
= 17157 16170
refl 17155
law 17159
subst 17158 16988 16962 16992 17160
+ 14785 16170
+ 8666 16138
= 17162 17163
+ 14900 8
+ 14900 1
+ 5 17166
= 17165 17167
all 17168
spec 34 14762 5365
spec 17169 7439 17170
spec 17164 16467 17171
subst 17154 17155 16963 17161 17172
refl 17150
law 17174
subst 17153 17149 16963 17173 17175
+ 17141 1
+ 17 16138
= 17177 17178
spec 14035 14762 14036
spec 17179 17144 17180
subst 17148 17150 16964 17176 17181
* 51 17139
* 17 17139
+ 17183 17184
* 51 17141
* 112 17141
+ 17186 17187
= 17188 1
+ 17139 17184
+ 17141 17187
= 17191 17177
= 17187 1
+ 69 16602
* 112 14785
+ 2178 17195
= 17196 1
+ 7439 16602
+ 8666 17195
= 17199 16170
= 17195 1
* 7439 112
spec 8725 112 8726
* 2178 127
= 17204 14627
refl 16612
law 17206
subst 17205 69 7439 7443 17207
= 1 17204
spec 16510 112 16511
subst 17209 16612 16602 17210 17207
subst 17201 16612 17202 17208 17211
subst 17201 17202 16467 17203 17212
refl 17198
law 17214
subst 17200 16602 16467 17213 17215
+ 1 17195
= 17196 17217
refl 17194
law 17219
subst 17218 69 7439 7443 17220
subst 17197 17198 17144 17216 17221
* 112 25
+ 2178 2099
= 17223 17224
spec 14988 5 14989
spec 17225 14762 17226
subst 17193 17194 17144 17222 17227
refl 17190
law 17229
subst 17192 17184 17144 17228 17230
+ 1 17187
= 17188 17232
= 17186 1
+ 357 16271
* 51 14785
+ 10613 17236
= 17237 1
+ 5 16271
+ 17 17236
= 17240 25
spec 56 14762 5365
refl 17239
law 17243
subst 17241 16271 14762 17242 17244
+ 1 17236
= 17237 17246
refl 17235
law 17248
subst 17247 357 5 15576 17249
subst 17238 17239 17139 17245 17250
spec 15583 14762 15589
subst 17234 17235 17139 17251 17252
refl 17185
law 17254
subst 17233 17183 17139 17253 17255
subst 17189 17190 17145 17231 17256
spec 17104 17139 17105
subst 17143 17185 17145 17257 17258
subst 17143 17145 16964 17182 17259
* 16687 9952
* 14929 16802
= 17262 15663
= 16802 1
* 14929 5
* 14277 17
= 17266 1
+ 357 148
+ 10613 146
= 17269 1
+ 5 148
+ 17 146
= 17272 25
refl 17271
law 17274
subst 17273 148 14762 15517 17275
+ 1 146
= 17269 17277
refl 17268
law 17279
subst 17278 357 5 15576 17280
subst 17270 17271 17139 17276 17281
spec 15684 5 15685
subst 17267 17268 17139 17282 17283
= 16802 7946
refl 9952
law 17286
subst 17285 261 14929 15154 17287
subst 17264 17265 17139 17284 17288
refl 17261
law 17290
subst 17263 9952 17139 17289 17291
* 1 16802
= 16953 17293
refl 16947
law 17295
subst 17294 168 16687 17125 17296
subst 16955 17261 17140 17292 17297
subst 16955 17140 16964 17260 17298
subst 16955 16964 16956 17138 17299
subst 16955 16956 11524 16961 17300
subst 16954 16947 11524 17301 17296
* 13059 1
= 17303 16828
= 1 16950
= 16950 1
* 538 261
* 17307 11524
* 1005 238
* 17309 13059
* 1 13059
= 17310 17311
spec 9396 261 9397
refl 17308
law 17314
subst 17312 17307 11524 17313 17315
= 1 17310
* 17309 1
* 1005 249
= 17318 17319
spec 9427 261 9428
spec 17320 11524 17321
subst 17317 17308 16948 17322 17315
subst 17306 17308 16776 17316 17323
refl 16948
law 17325
subst 17305 16948 16776 17324 17326
refl 16777
law 17328
subst 17304 16776 16948 17327 17329
subst 16952 11524 16947 17302 17330
* 16802 1
* 12058 17332
* 16953 8649
= 17333 17334
* 12104 59
* 419 1
* 246 17337
= 17336 17338
all 17339
* 10349 59
* 2579 70
= 17341 17342
all 17343
all 17344
spec 2184 168 5365
spec 17345 538 17346
spec 17340 9952 17347
spec 17335 16811 17348
subst 16946 16949 16777 17331 17349
refl 16832
law 17351
subst 16945 16832 16777 17350 17352
refl 16826
law 17354
subst 16944 16777 16832 17353 17355
subst 16831 16834 16817 16942 17356
+ 16823 1
= 16824 17358
refl 16822
law 17360
subst 17359 16775 16778 5365 17361
subst 16825 16826 16817 17357 17362
+ 16804 1
* 13060 17364
+ 16823 16920
= 17365 17366
* 16792 8
+ 16793 16926
= 17368 17369
all 17370
spec 74 11525 5365
spec 17371 16812 17372
spec 17367 1 17373
subst 16820 16822 16817 17363 17374
mp 16818 16819 17375
intro 17376
mp 16810 16814 17377
intro 17378
mp 16801 5365 17379
intro 17380
gen 17381
mp 16781 16790 17382
intro 17383
dne 17384
mp 16774 5365 17385
intro 17386
gen 17387
mp 16670 16765 17388
intro 17389
dne 17390
mp 16667 5365 17391
intro 17392
gen 17393
mp 233 5365 17394
intro 17395
dne 17396
intro 17397
intro 17398
intro 17399
intro 17400
gen 17401
gen 17402
gen 17403
gen 17404
mp 2226 16657 17405
intro 17406
* 7939 69
= 17408 1
* 112 83
* 112 69
* 127 17411
= 17412 1
* 112 15090
* 146 148
= 1 17415
spec 17023 70 17024
refl 2180
law 17418
subst 17416 2180 17414 17417 17419
= 17412 14635
= 17411 1
* 17 148
= 1 17423
= 17423 1
= 17423 70
refl 15090
law 17427
subst 17426 70 7946 16223 17428
subst 17425 16600 16463 16621 17429
subst 17424 15090 16463 17430 17428
* 17 64
= 16993 1
* 1 69
= 17002 59
refl 17434
law 17436
subst 17435 69 7439 7443 17437
* 7946 5
spec 16217 5 16218
* 70 5
= 17014 7946
refl 17441
law 17443
subst 17442 70 7946 16223 17444
= 1 17014
spec 8686 5 16228
subst 17446 17441 17432 17447 17444
subst 17433 17441 17439 17445 17448
subst 17433 17439 17434 17440 17449
subst 17433 17434 16463 17438 17450
= 17411 2099
refl 83
law 17453
subst 17452 59 64 16198 17454
subst 17422 17432 16463 17451 17455
subst 17422 16463 15090 17431 17456
refl 17410
law 17458
subst 17421 83 15090 17457 17459
subst 17413 17414 2180 17420 17460
spec 15491 59 15494
subst 17409 17410 2180 17461 17462
gen 17463
gen 17464
gen 17465
gen 17466
mp 2185 17407 17467
intro 17468
spec 2167 1 5365
mp 2090 17470 5365
* 17 16104
s 17472
= 2606 17473
imp 17474 89
all 17475
imp 17476 89
s 59
* 6 17478
= 17479 2171
spec 17475 17478 5365
s 64
* 193 17482
* 1 1
* 1 17484
s 17485
= 17483 17486
subst 10462 5 193 5365 10464
* 6 5
s 17489
* 11739 17490
= 17491 1
+ 17484 17485
+ 17484 17493
+ 17484 17494
+ 1 17495
+ 1 17496
+ 1 17497
+ 51 17498
+ 51 17499
* 193 193
* 193 17501
s 17502
* 6 6
* 6 17504
s 17505
= 1 17506
= 17506 1
+ 17499 51
+ 2169 2170
+ 2169 17510
+ 2169 17511
+ 5 17512
+ 5 17513
+ 5 17514
+ 51 17515
+ 17516 51
= 17517 1
+ 17498 51
+ 51 17519
+ 17515 51
+ 51 17521
= 17522 356
= 17521 1
+ 51 17497
+ 1 17525
spec 15619 17497 15621
+ 17497 51
+ 1 17528
+ 17514 51
+ 5 17530
= 17531 8
= 17530 1
+ 51 17496
+ 1 17534
spec 15619 17496 15621
+ 17496 51
+ 1 17537
+ 17513 51
+ 5 17539
= 17540 8
= 17539 1
+ 51 17495
+ 1 17543
spec 15619 17495 15621
+ 17495 51
+ 1 17546
+ 17512 51
+ 5 17548
= 17549 8
= 17548 1
+ 51 17494
+ 17484 17552
+ 2169 356
+ 2169 1
+ 51 17555
= 17554 17556
+ 16104 8
+ 16104 1
+ 5 17559
= 17558 17560
all 17561
spec 34 17484 5365
spec 17562 51 17563
spec 17557 17494 17564
+ 17494 51
+ 17484 17566
+ 17511 51
+ 2169 17568
= 17569 17555
= 17568 1
+ 51 17493
+ 17484 17572
spec 17557 17493 17564
+ 17493 51
+ 17484 17575
+ 17510 51
+ 2169 17577
= 17578 17555
= 17577 1
+ 51 17485
+ 17484 17581
spec 17557 17485 17564
+ 17485 51
+ 17484 17584
+ 2170 51
+ 2169 17586
= 17587 17555
+ 2170 1
+ 1 2170
= 17589 17590
spec 15 17485 5365
spec 17591 51 17592
refl 17585
law 17594
subst 17588 17584 17581 17593 17595
+ 17510 1
+ 2169 17589
= 17597 17598
+ 16104 5
+ 17600 1
= 17601 17558
all 17602
spec 23 17484 5365
spec 17603 17485 17604
spec 17599 51 17605
subst 17580 17585 17582 17596 17606
subst 17580 17582 17572 17583 17607
refl 17576
law 17609
subst 17579 17575 17572 17608 17610
+ 17511 1
+ 2169 17597
= 17612 17613
spec 17603 17493 17604
spec 17614 51 17615
subst 17571 17576 17573 17611 17616
subst 17571 17573 17552 17574 17617
refl 17567
law 17619
subst 17570 17566 17552 17618 17620
+ 17512 1
+ 2169 17612
= 17622 17623
spec 17603 17494 17604
spec 17624 51 17625
subst 17551 17567 17553 17621 17626
subst 17551 17553 17543 17565 17627
refl 17547
law 17629
subst 17550 17546 17543 17628 17630
+ 17513 1
+ 5 17622
= 17632 17633
spec 22 17495 14077
spec 17634 51 17635
subst 17542 17547 17544 17631 17636
subst 17542 17544 17534 17545 17637
refl 17538
law 17639
subst 17541 17537 17534 17638 17640
+ 17514 1
+ 5 17632
= 17642 17643
spec 22 17496 14077
spec 17644 51 17645
subst 17533 17538 17535 17641 17646
subst 17533 17535 17525 17536 17647
refl 17529
law 17649
subst 17532 17528 17525 17648 17650
+ 17515 1
+ 5 17642
= 17652 17653
spec 22 17497 14077
spec 17654 51 17655
subst 17524 17529 17526 17651 17656
subst 17524 17526 17499 17527 17657
refl 17520
law 17659
subst 17523 17519 17499 17658 17660
+ 17516 1
+ 51 17652
= 17662 17663
spec 16153 17498 16154
spec 17664 51 17665
subst 17518 17520 17500 17661 17666
s 17499
= 1 17517
+ 17499 0
s 17670
+ 17516 0
s 17672
= 17673 193
add0 17499
law 17675
refl 17671
law 17677
subst 17674 17670 17499 17676 17678
addS 17499 0
law 17680
subst 17518 17671 17668 17679 17681
refl 17509
law 17683
subst 17669 17509 17668 17682 17684
= 17506 193
= 17505 1
+ 1 17484
+ 1 17688
+ 51 17689
* 356 17690
+ 5 2169
+ 5 17692
+ 51 17693
* 14295 17694
= 17695 1
+ 1 17494
+ 17690 17697
+ 5 17511
+ 17694 17699
= 17700 1
+ 17689 17697
+ 51 17702
+ 17693 17699
+ 51 17704
= 17705 356
= 17704 1
+ 17688 17697
+ 1 17708
+ 17692 17699
+ 5 17710
= 17711 8
= 17710 1
+ 17484 17697
+ 1 17714
+ 2169 17699
+ 5 17716
= 17717 8
+ 2169 8
+ 5 17555
= 17719 17720
spec 17562 1 17563
spec 17721 17494 17722
refl 17715
law 17724
subst 17718 17714 17496 17723 17725
+ 17692 1
= 17727 17720
spec 22 17484 14077
spec 17728 17697 17729
subst 17713 17715 17497 17726 17730
refl 17709
law 17732
subst 17712 17708 17497 17731 17733
+ 17693 1
+ 5 17727
= 17735 17736
spec 22 17688 14077
spec 17737 17697 17738
subst 17707 17709 17498 17734 17739
refl 17703
law 17741
subst 17706 17702 17498 17740 17742
+ 17694 1
+ 51 17735
= 17744 17745
spec 16153 17689 16154
spec 17746 17697 17747
subst 17701 17703 17499 17743 17748
* 51 17690
* 1 17690
+ 17750 17751
* 51 17694
* 5 17694
+ 17753 17754
= 17755 1
+ 17690 17751
+ 17694 17754
= 17758 17744
= 17754 1
* 1 17689
+ 52 17761
* 5 17693
+ 14128 17763
= 17764 1
+ 1 17761
+ 5 17763
= 17767 8
= 17763 1
* 1 17688
+ 17484 17770
* 5 17692
+ 2169 17772
= 17773 17555
* 5 8
+ 2169 59
= 17775 17776
spec 73 1 14182
spec 17777 17484 17778
refl 17771
law 17780
subst 17774 17770 17493 17779 17781
spec 17777 17688 17778
subst 17769 17771 17494 17782 17783
refl 17766
law 17785
subst 17768 17761 17494 17784 17786
+ 1 17763
= 17764 17788
refl 17762
law 17790
subst 17789 52 1 14190 17791
subst 17765 17766 17697 17787 17792
spec 14197 17689 14198
subst 17760 17762 17697 17793 17794
refl 17757
law 17796
subst 17759 17751 17697 17795 17797
+ 1 17754
= 17755 17799
= 17753 1
* 51 17689
+ 16268 17802
* 51 17693
+ 16268 17804
= 17805 1
+ 51 17802
+ 51 17804
= 17808 356
= 17804 1
* 51 17688
+ 55 17811
* 51 17692
+ 357 17813
= 17814 1
+ 1 17811
+ 5 17813
= 17817 8
= 17813 1
* 51 17484
+ 55 17820
* 51 2169
+ 357 17822
= 17823 1
+ 1 17820
+ 5 17822
= 17826 8
spec 56 17484 5365
refl 17825
law 17829
subst 17827 17820 17484 17828 17830
+ 1 17822
= 17823 17832
refl 17821
law 17834
subst 17833 55 1 14693 17835
subst 17824 17825 17688 17831 17836
spec 15587 1 15588
spec 15586 17484 17838
subst 17819 17821 17688 17837 17839
refl 17816
law 17841
subst 17818 17811 17688 17840 17842
+ 1 17813
= 17814 17844
refl 17812
law 17846
subst 17845 55 1 14693 17847
subst 17815 17816 17689 17843 17848
spec 15586 17688 17838
subst 17810 17812 17689 17849 17850
refl 17807
law 17852
subst 17809 17802 17689 17851 17853
+ 1 17804
= 17805 17855
refl 17803
law 17857
subst 17856 16268 51 16283 17858
subst 17806 17807 17690 17854 17859
spec 16290 17689 16291
subst 17801 17803 17690 17860 17861
refl 17752
law 17863
subst 17800 17750 17690 17862 17864
subst 17756 17757 17698 17798 17865
spec 14299 1 14300
spec 14298 17690 17867
subst 17696 17752 17698 17866 17868
subst 17696 17698 17499 17749 17869
* 356 17501
* 14295 17504
= 17872 14296
= 17504 1
* 356 356
* 14295 14295
= 17876 1
+ 356 17688
spec 16152 17688 16731
* 1 356
+ 16288 17880
* 51 14295
* 5 14295
+ 17882 17883
= 17884 1
+ 356 17880
+ 14295 17883
= 17887 16151
= 17883 1
+ 52 17484
+ 14128 2169
+ 1 2169
= 17891 17892
refl 17890
law 17894
subst 17893 52 1 14190 17895
spec 14197 1 14198
subst 17889 17890 17688 17896 17897
refl 17886
law 17899
subst 17888 17880 17688 17898 17900
+ 1 17883
= 17884 17902
= 17882 1
+ 16268 357
= 17905 1
+ 51 55
+ 51 357
= 17908 356
refl 17907
law 17910
subst 17909 55 1 14693 17911
+ 1 357
= 17905 17913
refl 16289
law 17915
subst 17914 16268 51 16283 17916
subst 17906 17907 356 17912 17917
spec 16290 1 16291
subst 17904 16289 356 17918 17919
refl 17881
law 17921
subst 17903 16288 356 17920 17922
subst 17885 17886 17878 17901 17923
spec 14298 356 17867
subst 17877 17881 17878 17924 17925
subst 17877 17878 17690 17879 17926
* 356 193
* 14295 6
= 17929 14296
refl 17928
law 17931
subst 17930 193 356 16754 17932
* 1 6
= 17504 17934
refl 17501
law 17936
subst 17935 193 356 16754 17937
subst 17874 17928 17875 17933 17938
subst 17874 17875 17690 17927 17939
refl 17871
law 17941
subst 17873 17501 17690 17940 17942
* 1 17504
= 17505 17944
refl 17502
law 17946
subst 17945 193 356 16754 17947
subst 17687 17871 17691 17943 17948
subst 17687 17691 17499 17870 17949
refl 17503
law 17951
subst 17686 17502 17499 17950 17952
subst 17508 17668 17509 17685 17953
subst 17508 17509 17500 17667 17954
subst 17507 17503 17500 17955 17952
+ 51 356
+ 51 17688
* 17957 17958
+ 51 14295
+ 51 17692
* 17960 17961
= 17962 1
+ 1 17697
+ 51 17964
+ 17958 17965
+ 5 17699
+ 51 17967
+ 17961 17968
= 17969 1
+ 17688 17965
+ 51 17971
+ 17692 17968
+ 51 17973
= 17974 356
= 17973 1
+ 17484 17965
+ 1 17977
+ 2169 17968
+ 5 17979
= 17980 8
= 17979 1
+ 17484 17964
+ 51 17983
+ 2169 17967
+ 51 17985
= 17986 356
= 17985 1
spec 17721 17697 17722
subst 17988 17715 17497 17726 17989
refl 17984
law 17991
subst 17987 17983 17497 17990 17992
spec 17557 17964 17564
subst 17982 17984 17525 17993 17994
refl 17978
law 17996
subst 17981 17977 17525 17995 17997
spec 17728 17965 17729
subst 17976 17978 17526 17998 17999
subst 17976 17526 17499 17527 18000
refl 17972
law 18002
subst 17975 17971 17499 18001 18003
+ 17961 1
+ 51 17727
= 18005 18006
spec 16153 17688 16154
spec 18007 17965 18008
subst 17970 17972 17500 18004 18009
* 51 17958
* 356 17958
+ 18011 18012
* 51 17961
* 14295 17961
+ 18014 18015
= 18016 1
+ 17958 18012
+ 17961 18015
= 18019 18005
= 18015 1
+ 1 17493
+ 17958 18022
+ 5 17510
+ 17961 18024
= 18025 1
+ 17688 18022
+ 51 18027
+ 17692 18024
+ 51 18029
= 18030 356
= 18029 1
+ 17484 18022
+ 1 18033
+ 2169 18024
+ 5 18035
= 18036 8
spec 17721 17493 17722
refl 18034
law 18039
subst 18037 18033 17697 18038 18040
spec 17728 18022 17729
subst 18032 18034 17964 18041 18042
refl 18028
law 18044
subst 18031 18027 17964 18043 18045
spec 18007 18022 18008
subst 18026 18028 17965 18046 18047
* 1 17958
+ 18011 18049
* 5 17961
+ 18014 18051
= 18052 1
+ 17958 18049
+ 17961 18051
= 18055 18005
= 18051 1
+ 52 17770
+ 14128 17772
= 18059 1
+ 1 17770
+ 5 17772
= 18062 8
refl 18061
law 18064
subst 18063 17770 17493 17779 18065
+ 1 17772
= 18059 18067
refl 18058
law 18069
subst 18068 52 1 14190 18070
subst 18060 18061 18022 18066 18071
spec 14197 17688 14198
subst 18057 18058 18022 18072 18073
refl 18054
law 18075
subst 18056 18049 18022 18074 18076
+ 1 18051
= 18052 18078
= 18014 1
+ 16268 17811
+ 16268 17813
= 18082 1
+ 51 17811
+ 51 17813
= 18085 356
refl 18084
law 18087
subst 18086 17811 17688 17840 18088
= 18082 17844
refl 18081
law 18091
subst 18090 16268 51 16283 18092
subst 18083 18084 17958 18089 18093
spec 16290 17688 16291
subst 18080 18081 17958 18094 18095
refl 18050
law 18097
subst 18079 18011 17958 18096 18098
subst 18053 18054 18023 18077 18099
spec 14298 17958 17867
subst 18021 18050 18023 18100 18101
subst 18021 18023 17965 18048 18102
refl 18018
law 18104
subst 18020 18012 17965 18103 18105
+ 1 18015
= 18016 18107
refl 18013
law 18109
subst 18108 18011 17958 18096 18110
subst 18017 18018 17966 18106 18111
* 17960 1
+ 55 14296
= 18113 18114
spec 14299 356 14300
spec 18115 17958 18116
subst 17963 18013 17966 18112 18117
subst 17963 17966 17500 18010 18118
* 193 1
s 18120
* 17957 18121
* 17960 17490
= 18123 18113
= 17490 1
+ 17688 51
+ 17692 51
= 18127 1
+ 51 17484
+ 1 18129
spec 15619 17484 15621
+ 17484 51
+ 1 18132
+ 2169 51
+ 5 18134
= 18135 8
= 17555 17892
spec 15 17484 5365
spec 18137 51 18138
refl 18133
law 18140
subst 18136 18132 18129 18139 18141
spec 17728 51 17729
subst 18128 18133 18130 18142 18143
subst 18128 18130 17958 18131 18144
s 17688
= 1 18127
+ 17688 0
s 18148
+ 17692 0
s 18150
= 18151 193
add0 17688
law 18153
refl 18149
law 18155
subst 18152 18148 17688 18154 18156
addS 17688 0
law 18158
subst 18128 18149 18146 18157 18159
refl 18126
law 18161
subst 18147 18126 18146 18160 18162
= 17490 193
= 17489 1
* 356 1
* 14295 5
= 18167 1
+ 55 17484
+ 357 2169
= 18170 17892
refl 18169
law 18172
subst 18171 55 1 14693 18173
spec 14298 1 17867
subst 18168 18169 17688 18174 18175
= 17489 64
refl 18120
law 18178
subst 18177 193 356 16754 18179
subst 18165 18166 17688 18176 18180
refl 18121
law 18182
subst 18164 18120 17688 18181 18183
subst 18125 18146 18126 18163 18184
subst 18125 18126 17958 18145 18185
refl 18122
law 18187
subst 18124 18121 17958 18186 18188
* 1 17490
= 17491 18190
s 193
= 11739 1
+ 356 51
+ 14295 51
= 18195 1
+ 51 16735
+ 51 16703
= 18198 356
refl 18197
law 18200
subst 18199 16735 356 16737 18201
spec 16152 51 16731
subst 18196 18197 17957 18202 18203
s 356
= 1 18195
+ 356 0
s 18207
+ 14295 0
s 18209
= 18210 193
add0 356
law 18212
refl 18208
law 18214
subst 18211 18207 356 18213 18215
addS 356 0
law 18217
subst 18196 18208 18205 18216 18218
refl 18194
law 18220
subst 18206 18194 18205 18219 18221
= 11739 193
refl 18192
law 18224
subst 18223 193 356 16754 18225
subst 18193 18205 18194 18222 18226
subst 18193 18194 17957 18204 18227
* 18192 18121
refl 18229
law 18230
subst 18191 18192 17957 18228 18231
subst 17492 18122 17959 18189 18232
subst 17492 17959 17500 18119 18233
subst 17492 17500 17503 17956 18234
subst 17487 193 5 17488 18235
mp 17480 17481 18236
intro 18237
mp 17477 5365 18238
intro 18239
gen 18240
mp 196 17471 18241
intro 18242
dne 18243
intro 18244
gen 18245
mp 2177 17469 18246
intro 18247
spec 198 1 5365
spec 8563 1 8564
mp 2090 18250 5365
subst 7430 1 0 5365 7436
mp 8561 18251 18252
intro 18253
mp 192 18249 18254
intro 18255
gen 18256
mp 2168 18248 18257
intro 18258
imp 316 89
all 18260
+ 2280 5
= 18262 17
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
imp 340 18267
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
* 193 5
spec 2154 18273 5365
spec 18272 17 18274
imp 348 89
all 18276
imp 18277 89
spec 18276 1 5365
= 18262 240
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
imp 340 18284
imp 18285 89
imp 18286 348
* 2206 1
+ 18288 5
= 18289 538
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
imp 11244 18294
imp 18295 89
imp 18296 11253
all 18297
= 309 1005
imp 18299 89
all 18300
imp 18301 89
imp 18302 89
imp 298 18303
imp 18304 89
= 1005 300
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
imp 298 18310
imp 18311 89
imp 18305 18312
all 18313
all 18314
spec 2159 112 5365
spec 18315 17 18316
spec 18298 5 18317
spec 18287 1 18318
mp 316 18319 5365
mp 307 18279 18320
intro 18321
mp 18278 5365 18322
intro 18323
gen 18324
mp 18261 18275 18325
intro 18326
dne 18327
gen 18328
gen 18329
gen 18330
mp 2166 18259 18331
intro 18332
mp 298 5365 5365
intro 18334
intro 18335
mp 315 5365 18336
intro 18337
dne 18338
mp 298 5365 18339
mp 313 5365 5365
intro 18341
intro 18342
mp 315 5365 18343
intro 18344
dne 18345
spec 331 1 5365
+ 13537 17
= 18348 42
= 2280 328
spec 66 294 5365
spec 18350 1 18351
refl 309
law 18353
subst 18349 308 299 18352 18354
= 1 18348
subst 18356 309 127 5365 18354
subst 9915 309 300 18355 18357
mp 301 18347 18358
intro 18359
mp 333 5365 18360
intro 18361
gen 18362
mp 312 18346 18363
intro 18364
dne 18365
mp 304 18340 18366
intro 18367
intro 18368
gen 18369
gen 18370
gen 18371
gen 18372
mp 2160 18333 18373
intro 18374
= 279 168
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
imp 278 18380
imp 18381 89
imp 18382 89
all 18383
imp 18384 89
imp 2153 18385
all 18386
= 7 168
imp 18388 89
all 18389
imp 18390 89
+ 2606 5
= 18392 0
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
imp 18391 18397
imp 18398 89
imp 18399 89
all 18400
imp 18401 89
ind 2153
+ 58 0
= 18404 0
imp 18405 89
all 18406
imp 18407 89
imp 18408 89
imp 2081 18409
imp 18410 89
spec 18400 0 5365
mp 2081 5365 16672
* 193 0
+ 18414 0
= 18415 0
spec 18406 0 5365
* 6 0
+ 18418 0
= 18419 1
mul0 193
law 18421
add0 18414
law 18423
subst 18420 18414 0 18422 18424
mp 18416 18417 18425
intro 18426
mp 18408 18413 18427
intro 18428
mp 18411 18412 18429
intro 18430
mp 18402 18403 18431
+ 249 5
= 18433 261
imp 18434 89
all 18435
imp 18436 89
imp 18437 89
imp 15780 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
mp 2147 5365 5365
intro 18444
intro 18445
mp 2149 5365 18446
intro 18447
dne 18448
+ 10337 5
= 18450 238
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 910 18455
imp 18456 89
imp 18457 89
all 18458
imp 18459 89
= 6 261
imp 18461 89
= 11467 238
imp 18463 89
all 18464
imp 18465 89
+ 249 168
= 18467 261
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
imp 18466 18472
imp 18473 89
spec 18458 6 5365
imp 16702 89
= 11472 5
imp 18477 89
all 18478
imp 18479 89
imp 18476 18480
imp 10724 18481
spec 210 6 5365
spec 18482 261 18483
mp 12774 18484 5365
mp 18462 18485 5365
mp 18466 5365 18486
+ 266 6
= 18488 168
spec 18469 1 5365
+ 246 168
= 18491 1
s 279
+ 246 17
s 18494
= 18495 193
refl 18493
law 18497
subst 18496 279 17 5365 18498
addS 266 5
law 18500
subst 18492 18493 168 18499 18501
mp 18489 18490 18502
intro 18503
mp 18471 18487 18504
intro 18505
mp 18474 18475 18506
intro 18507
mp 18460 5365 18508
intro 18509
+ 249 0
= 18511 261
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 10473 18516
imp 18517 89
spec 18458 0 5365
spec 2081 112 5365
mp 10473 5365 18520
* 261 193
+ 18522 0
= 18523 168
spec 18513 193 5365
* 238 6
+ 18526 0
= 18527 1
+ 266 261
+ 246 238
= 18530 1
+ 64 1
+ 64 168
= 18532 18533
= 1 238
= 1 168
refl 6
law 18537
subst 18536 6 261 5365 18538
refl 261
law 18540
subst 18535 261 6 18539 18541
+ 58 6
refl 18543
law 18544
subst 18534 6 261 18542 18545
subst 18531 18488 168 18502 18546
mulS 261 1
law 18548
add0 18522
law 18550
subst 18528 18522 18529 18549 18551
subst 18528 18529 168 18547 18552
mp 18524 18525 18553
intro 18554
mp 18515 18521 18555
intro 18556
mp 18518 18519 18557
intro 18558
mp 18460 5365 18559
intro 18560
mp 18462 18510 18561
intro 18562
dne 18563
mp 18460 5365 18564
intro 18565
gen 18566
mp 2146 18449 18567
intro 18568
dne 18569
intro 18570
mp 278 5365 5365
intro 18572
intro 18573
mp 2149 5365 18574
intro 18575
dne 18576
mp 278 18571 18577
mp 18443 5365 18578
intro 18579
gen 18580
mp 2152 5365 18581
intro 18582
dne 18583
intro 18584
gen 18585
mp 18387 18432 18586
gen 18587
mp 2155 18375 18588
intro 18589
= 8 261
imp 18591 89
all 18592
imp 18593 89
imp 18594 2129
imp 2090 18595
all 18596
imp 18597 2133
imp 18598 89
imp 18599 89
imp 2090 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 2141 18605
all 18606
imp 216 89
all 18608
imp 18609 89
imp 18610 2129
imp 2090 18611
all 18612
imp 18613 200
imp 18614 89
imp 18615 89
imp 2090 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
ind 2141
= 59 168
imp 18623 89
all 18624
imp 18625 89
imp 18610 18626
imp 2090 18627
all 18628
imp 102 89
imp 18629 18630
imp 18631 89
imp 18632 89
imp 2081 18633
imp 18634 89
spec 18619 193 5365
= 356 0
imp 18637 89
all 18638
imp 18639 89
spec 181 0 5365
imp 108 2090
imp 2086 18642
all 18643
spec 125 51 5365
spec 18644 1 18645
spec 18643 0 18646
mp 2090 18647 5365
mp 18610 18648 5365
mp 18640 18641 18649
intro 18650
dne 18651
intro 18652
intro 18653
gen 18654
mp 18629 5365 18655
mp 102 18656 13425
intro 18657
mp 18632 18413 18658
intro 18659
mp 18635 18636 18660
intro 18661
mp 18621 18622 18662
= 8 238
imp 18664 89
all 18665
imp 18666 89
imp 18667 2129
imp 2090 18668
all 18669
imp 2369 89
imp 18670 18671
imp 18672 89
imp 18673 89
imp 2090 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
* 5 168
= 356 18680
imp 18681 89
all 18682
imp 18683 89
* 17 261
= 59 18685
imp 18686 89
all 18687
imp 18688 89
imp 18594 18689
imp 2090 18690
all 18691
= 113 18680
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
imp 18692 18697
imp 18698 89
imp 18699 89
imp 18684 18700
imp 18701 89
spec 18677 17934 5365
= 356 168
imp 18704 89
all 18705
imp 18706 89
spec 2097 1 5365
spec 2096 6 18708
mp 2090 18709 5365
spec 2081 5 5365
mp 18707 18710 18711
mp 18684 5365 18712
imp 18536 89
= 70 112
imp 18715 89
all 18716
imp 18717 89
= 70 148
imp 18719 89
all 18720
imp 18721 89
imp 18718 18722
spec 2110 1 5365
spec 2109 5 18724
spec 18723 168 18725
imp 2193 2241
imp 2090 18727
spec 18728 1 5365
mp 2090 18729 5365
spec 2112 17 15990
spec 209 168 15988
mp 18594 18732 5365
mp 18714 18733 5365
mp 278 18731 18734
mp 2125 18730 18735
mp 2129 18726 18736
mp 18689 5365 18737
intro 18738
= 64 18680
spec 18687 5 5365
= 7946 18685
subst 7430 1 168 5365 7436
* 1 261
= 266 18744
spec 66 168 5365
spec 18745 5 18746
subst 18742 168 1 18743 18747
mp 18740 18741 18748
intro 18749
mp 18689 5365 18750
intro 18751
mp 18714 18739 18752
intro 18753
dne 18754
intro 18755
intro 18756
gen 18757
mp 18692 5365 18758
= 8 18680
imp 18760 89
all 18761
imp 18762 89
spec 12572 1 12573
spec 13602 17934 18764
mp 121 18765 5365
spec 2120 1 5365
spec 2119 6 18767
mp 18707 18768 18711
mp 18763 18766 18769
mp 18696 18759 18770
intro 18771
mp 18699 18713 18772
intro 18773
mp 18702 18703 18774
intro 18775
intro 18776
mp 121 5365 5365
intro 18778
intro 18779
mp 2134 5365 18780
intro 18781
dne 18782
mp 121 18777 18783
intro 18784
mp 2132 5365 5365
intro 18786
intro 18787
mp 2134 5365 18788
intro 18789
dne 18790
mp 2132 18785 18791
intro 18792
mp 2135 5365 5365
intro 18794
intro 18795
mp 2137 5365 18796
intro 18797
dne 18798
mp 2135 18793 18799
intro 18800
mp 2137 5365 12731
intro 18802
dne 18803
mp 2090 18801 18804
intro 18805
mp 2138 18806 5365
mp 18679 5365 18807
intro 18808
gen 18809
mp 2140 5365 18810
intro 18811
dne 18812
intro 18813
gen 18814
mp 18607 18663 18815
gen 18816
mp 2143 18590 18817
intro 18818
+ 14131 1
= 18820 69
imp 18821 89
all 18822
imp 18823 89
= 25 14131
imp 18825 89
all 18826
imp 18827 89
= 113 14974
imp 18829 89
all 18830
imp 18831 89
+ 14974 1
= 18833 5
imp 18834 89
all 18835
imp 18836 89
imp 18837 121
imp 18832 18838
spec 13603 14128 13604
spec 18839 59 18840
= 5 14128
imp 775 121
spec 110 5 5365
spec 18843 14128 18844
= 1 14131
refl 14128
law 18847
subst 18846 14128 5 14154 18848
mp 18842 18845 18849
mp 18828 18841 18850
= 18833 148
imp 18852 89
all 18853
imp 18854 89
imp 2090 18855
imp 15802 18856
= 147 14985
imp 18858 89
all 18859
imp 18860 89
imp 108 18861
imp 13653 18862
all 18863
= 414 112
imp 18865 89
all 18866
imp 18867 89
+ 8669 1
= 18869 148
imp 18870 89
all 18871
imp 18872 89
imp 108 18873
imp 18868 18874
all 18875
all 18876
spec 157 5 5365
spec 18877 5 18878
spec 18864 51 18879
spec 18857 1 18880
mp 12766 18881 12768
mp 2090 18882 5365
mp 18824 18851 18883
intro 18884
gen 18885
gen 18886
mp 2121 18819 18887
intro 18888
+ 16705 1
= 18890 16703
imp 18891 89
all 18892
imp 18893 89
= 14852 18
imp 18895 89
all 18896
imp 18897 89
imp 18898 13600
all 18899
spec 166 5 5365
spec 18900 1 18901
spec 164 51 18902
= 169 16703
imp 18904 89
all 18905
imp 18906 89
= 18890 168
imp 18908 89
all 18909
imp 18910 89
+ 15136 1
= 18912 261
imp 18913 89
all 18914
imp 18915 89
= 18912 5
imp 18917 89
all 18918
imp 18919 89
imp 10724 18920
imp 18916 18921
+ 14307 1
= 18923 17
imp 18924 89
all 18925
imp 18926 89
= 18923 5
imp 18928 89
all 18929
imp 18930 89
imp 108 18931
imp 18927 18932
all 18933
spec 125 16703 5365
spec 18934 6 18935
spec 18922 16735 18936
= 16703 6
imp 16707 18920
spec 110 16703 5365
spec 18939 6 18940
subst 18536 6 14295 16724 18538
subst 16707 14295 6 18942 16704
mp 18938 18941 18943
mp 18911 18937 18944
= 7 16703
imp 18946 89
all 18947
imp 18948 89
= 372 168
imp 18950 89
all 18951
imp 18952 89
imp 186 10724
imp 18953 18954
spec 10737 193 10738
spec 18955 16735 18956
mp 173 18957 5365
= 193 16735
imp 16734 186
spec 110 193 5365
spec 18960 16735 18961
subst 16738 16735 356 16737 16752
subst 16734 356 16735 18963 16754
mp 18959 18962 18964
mp 18949 18958 18965
mp 18907 18945 18966
mp 18894 18903 18967
intro 18968
gen 18969
gen 18970
mp 2114 18889 18971
intro 18972
= 14635 2178
imp 18974 89
all 18975
imp 18976 89
* 112 64
= 18978 69
spec 18975 64 5365
* 127 7439
= 18981 1
* 2099 5
* 14985 17
= 18984 7946
refl 18983
law 18986
subst 18985 2099 17 5365 18987
= 1 18984
spec 15492 1 15493
spec 15020 5 18990
subst 18989 18983 18978 18991 18987
subst 18982 18983 69 18988 18992
mp 18979 18980 18993
intro 18994
mp 18977 5365 18995
intro 18996
gen 18997
mp 2102 5365 18998
intro 18999
dne 19000
intro 19001
gen 19002
gen 19003
gen 19004
mp 2111 18973 19005
intro 19006
+ 16268 1
= 19008 69
imp 19009 89
all 19010
imp 19011 89
= 356 16268
imp 19013 89
all 19014
imp 19015 89
= 19008 5
imp 19017 89
all 19018
imp 19019 89
imp 19020 2090
imp 19016 19021
spec 18644 16268 18645
spec 19022 59 19023
= 51 16268
= 51 1
imp 19026 2090
spec 110 51 5365
spec 19027 16268 19028
= 1 16268
refl 16268
law 19031
subst 19030 16268 51 16283 19032
mp 19025 19029 19033
mp 19016 19024 19034
= 19008 148
imp 19036 89
all 19037
imp 19038 89
imp 2090 19039
imp 2303 19040
= 13664 14985
imp 19042 89
all 19043
imp 19044 89
imp 108 19045
imp 2189 19046
all 19047
spec 13679 5 13680
spec 19048 51 19049
spec 19041 1 19050
mp 2086 19051 5365
mp 2090 19052 5365
mp 19012 19035 19053
intro 19054
intro 19055
gen 19056
gen 19057
mp 2098 19007 19058
intro 19059
imp 97 2081
spec 175 0 5365
spec 19061 1 19062
mp 97 19063 15762
gen 19064
mp 2082 19060 19065
intro 19066
= 51 429
imp 19068 89
all 19069
imp 19070 89
imp 19071 89
imp 428 19072
imp 19073 89
= 51 300
imp 19075 89
all 19076
imp 19077 89
imp 19078 89
imp 298 19079
imp 19080 89
= 51 453
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
imp 451 19086
imp 19087 89
imp 19081 19088
imp 2062 19089
all 19090
all 19091
imp 19074 89
imp 19092 19093
imp 19094 89
imp 19095 89
imp 19074 19096
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
spec 2075 51 5365
s 16268
= 424 19103
imp 19104 89
all 19105
imp 19106 89
* 1 19103
+ 19108 51
= 51 19109
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
imp 19107 19114
imp 19115 89
* 168 51
s 19117
= 7 19118
imp 19119 89
all 19120
imp 19121 89
* 1 19118
+ 19123 5
= 51 19124
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
imp 19122 19129
imp 19130 89
* 445 51
s 19132
= 444 19133
imp 19134 89
all 19135
imp 19136 89
* 1 19133
+ 19138 442
= 51 19139
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
imp 19137 19144
imp 19145 89
imp 19131 19146
imp 2062 19147
all 19148
all 19149
imp 19116 89
imp 19150 19151
imp 19152 89
imp 19153 89
imp 19116 19154
imp 19155 89
spec 19099 51 5365
+ 423 0
= 19158 19103
spec 19105 0 5365
= 19158 1
+ 51 51
= 1 19103
= 19103 1
= 1 19162
= 19162 1
+ 51 0
s 19167
= 19168 193
add0 51
law 19170
refl 19168
law 19172
subst 19169 19167 51 19171 19173
addS 51 0
law 19175
subst 19166 19168 423 19174 19176
refl 19162
law 19178
subst 19165 19162 423 19177 19179
= 19103 193
refl 19103
law 19182
subst 19181 16268 51 16283 19183
subst 19164 423 19162 19180 19184
subst 19163 19103 19162 19185 19183
+ 19162 0
add0 19162
law 19188
= 19158 16740
refl 19158
law 19191
subst 19190 423 19162 19180 19192
subst 19161 19187 19162 19189 19193
subst 19161 19162 19103 19186 19194
mp 19159 19160 19195
intro 19196
mp 19107 5365 19197
* 0 19103
+ 19199 51
= 51 19200
spec 19111 0 5365
= 1 19200
= 19200 1
+ 0 51
spec 3 51 5365
= 19200 16735
= 19199 1
* 0 19162
spec 49 19162 5365
= 19199 48
refl 19199
law 19212
subst 19211 19103 19162 19185 19213
subst 19208 19209 0 19210 19214
refl 19200
law 19216
subst 19207 19199 0 19215 19217
subst 19204 19205 51 19206 19218
subst 19203 19200 51 19219 19217
mp 19201 19202 19220
intro 19221
mp 19113 19198 19222
intro 19223
mp 19116 5365 19224
mp 19150 5365 12830
mp 19116 19226 19224
intro 19227
mp 19153 19225 19228
intro 19229
mp 19156 19157 19230
intro 19231
mp 19101 19102 19232
intro 19233
mp 2077 19067 19234
intro 19235
imp 204 89
spec 236 1 5365
spec 235 5 19238
mp 19237 19239 5365
mp 186 5365 19240
intro 19241
dne 19242
intro 19243
gen 19244
gen 19245
mp 2058 19236 19246
intro 19247
imp 245 1909
all 19249
all 19250
all 19251
all 19252
= 465 10235
imp 19254 89
all 19255
imp 19256 89
+ 10240 240
= 17 19258
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
imp 19257 19263
imp 19264 89
= 7 1144
imp 19266 89
all 19267
imp 19268 89
imp 19269 1114
all 19270
imp 19271 89
imp 19265 19272
imp 19273 89
imp 19274 89
imp 371 19275
imp 19276 89
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 19269 1974
all 19284
imp 19285 89
imp 10289 19286
imp 19287 89
imp 19288 89
imp 371 19289
imp 19290 89
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 19269 2025
all 19298
imp 19299 89
imp 10248 19300
imp 19301 89
imp 19302 89
imp 371 19303
imp 19304 89
imp 19305 89
all 19306
imp 19307 89
imp 19308 89
all 19309
imp 19310 89
imp 19311 1223
imp 19297 19312
imp 19283 19313
all 19314
all 19315
all 19316
imp 19253 19317
imp 2046 19318
all 19319
= 239 0
imp 19321 89
all 19322
imp 19323 89
= 7 3963
imp 19325 89
all 19326
imp 19327 89
+ 3968 5
= 495 19329
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
imp 19328 19334
imp 19335 89
imp 19336 1864
imp 19337 89
imp 19338 89
imp 1596 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
* 539 389
s 19348
= 7 19349
imp 19350 89
all 19351
imp 19352 89
* 1 19349
+ 19354 5
= 396 19355
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 19353 19360
imp 19361 89
imp 19362 598
imp 19363 89
imp 19364 89
imp 1723 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
imp 19370 89
all 19371
imp 19372 89
imp 19373 1223
imp 19347 19374
imp 2998 19375
imp 19324 19376
all 19377
all 19378
all 19379
all 19380
= 465 358
imp 19382 89
all 19383
imp 19384 89
+ 363 240
= 17 19386
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
imp 19385 19391
imp 19392 89
* 241 421
s 19394
= 169 19395
imp 19396 89
all 19397
imp 19398 89
* 1 19395
+ 19400 17
= 495 19401
imp 19402 89
all 19403
imp 19404 89
imp 19405 89
imp 19399 19406
imp 19407 89
= 1242 240
imp 19409 89
all 19410
imp 19411 89
imp 19412 191
= 414 396
imp 19414 89
all 19415
imp 19416 89
= 420 710
imp 1288 575
imp 19419 89
imp 19420 89
imp 19418 19421
imp 19422 89
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
all 19433
imp 19434 89
imp 19417 19435
imp 19436 89
imp 19413 19437
imp 19438 89
imp 19439 598
imp 19440 89
imp 19441 89
imp 19408 19442
imp 19443 89
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
all 19448
imp 19449 89
imp 19450 628
imp 19451 89
imp 19452 89
imp 336 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 388 19461
all 19462
imp 19463 89
imp 19393 19464
imp 19465 89
imp 19466 89
imp 371 19467
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 4131 783
imp 19476 89
imp 19477 89
all 19478
imp 19479 89
imp 19480 3049
imp 19481 89
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
all 19486
imp 19487 89
imp 19488 628
imp 19489 89
imp 19490 89
imp 336 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 388 19499
all 19500
imp 19501 89
imp 10191 19502
imp 19503 89
imp 19504 89
imp 371 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 4131 847
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
= 7 3155
imp 19519 89
all 19520
imp 19521 89
+ 3160 5
= 466 19523
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
imp 19522 19528
imp 19529 89
imp 19530 598
imp 19531 89
imp 19532 89
imp 19518 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19541 628
imp 19542 89
imp 19543 89
imp 336 19544
imp 19545 89
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
imp 388 19552
all 19553
imp 19554 89
imp 384 19555
imp 19556 89
imp 19557 89
imp 371 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
all 19564
imp 19565 89
imp 19566 1223
imp 19513 19567
imp 19475 19568
all 19569
all 19570
all 19571
imp 19381 19572
ind 2046
= 1 18
imp 388 1114
all 19576
imp 19577 89
imp 384 19578
imp 19579 89
imp 19580 89
imp 371 19581
imp 19582 89
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 191
imp 3168 601
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19598 628
imp 19599 89
imp 19600 89
imp 336 19601
imp 19602 89
imp 19603 89
all 19604
imp 19605 89
imp 19606 89
all 19607
imp 19608 89
imp 388 19609
all 19610
imp 19611 89
imp 384 19612
imp 19613 89
imp 19614 89
imp 371 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 19620 89
all 19621
imp 19622 89
imp 19623 191
all 19624
= 681 398
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
imp 395 19630
imp 19631 89
imp 19632 601
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
imp 19637 89
all 19638
imp 19639 89
imp 19640 628
imp 19641 89
imp 19642 89
imp 336 19643
imp 19644 89
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
imp 388 19651
all 19652
imp 19653 89
imp 384 19654
imp 19655 89
imp 19656 89
imp 371 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
imp 19665 191
all 19666
all 19667
spec 657 240 5365
spec 19668 127 19669
spec 19625 112 19670
spec 19590 17 19671
mp 19475 19672 5365
subst 7431 17 0 19673 7433
= 0 13
imp 388 1974
all 19676
imp 19677 89
imp 384 19678
imp 19679 89
imp 19680 89
imp 371 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
all 19687
imp 19688 89
imp 19689 191
imp 788 3100
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19698 628
imp 19699 89
imp 19700 89
imp 336 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 388 19709
all 19710
imp 19711 89
imp 384 19712
imp 19713 89
imp 19714 89
imp 371 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19723 191
all 19724
= 1036 793
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 792 19730
imp 19731 89
imp 19732 598
imp 19733 89
imp 19734 89
imp 788 19735
imp 19736 89
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
all 19741
imp 19742 89
imp 19743 628
imp 19744 89
imp 19745 89
imp 336 19746
imp 19747 89
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
all 19752
imp 19753 89
imp 388 19754
all 19755
imp 19756 89
imp 384 19757
imp 19758 89
imp 19759 89
imp 371 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
imp 19768 191
all 19769
all 19770
spec 840 406 5365
spec 19771 419 19772
spec 19725 112 19773
spec 19690 5 19774
mp 19513 19775 5365
subst 10462 5 0 19776 10464
= 0 2
imp 388 2025
all 19779
imp 19780 89
imp 384 19781
imp 19782 89
imp 19783 89
imp 371 19784
imp 19785 89
imp 19786 89
all 19787
imp 19788 89
imp 19789 89
all 19790
imp 19791 89
imp 19792 191
imp 852 3049
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
imp 19801 628
imp 19802 89
imp 19803 89
imp 336 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 388 19812
all 19813
imp 19814 89
imp 384 19815
imp 19816 89
imp 19817 89
imp 371 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 19826 191
all 19827
= 673 793
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
imp 792 19833
imp 19834 89
imp 19835 598
imp 19836 89
imp 19837 89
imp 852 19838
imp 19839 89
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
all 19844
imp 19845 89
imp 19846 628
imp 19847 89
imp 19848 89
imp 336 19849
imp 19850 89
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
all 19855
imp 19856 89
imp 388 19857
all 19858
imp 19859 89
imp 384 19860
imp 19861 89
imp 19862 89
imp 371 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 19868 89
all 19869
imp 19870 89
imp 19871 191
all 19872
all 19873
spec 889 1005 5365
spec 19874 538 19875
spec 19828 112 19876
spec 19793 1 19877
mp 19566 19878 5365
subst 7430 1 0 19879 7436
+ 0 0
= 1 19881
add0 0
law 19883
refl 19881
law 19885
subst 19882 19881 0 19884 19886
subst 19778 0 1 19880 19887
subst 19675 0 5 19777 19888
subst 19575 0 17 19674 19889
intro 19890
intro 19891
intro 19892
gen 19893
gen 19894
gen 19895
intro 19896
mp 19573 19574 19897
imp 2738 3509
imp 19899 89
imp 19900 89
imp 371 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
* 1484 389
s 19910
= 169 19911
imp 19912 89
all 19913
imp 19914 89
* 1 19911
+ 19916 17
= 396 19917
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
imp 19915 19922
imp 19923 89
imp 8788 191
imp 494 5568
imp 19926 89
imp 19927 89
imp 8794 19928
imp 19929 89
imp 19930 89
all 19931
imp 19932 89
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 8793 19942
imp 19943 89
imp 19925 19944
imp 19945 89
imp 19946 598
imp 19947 89
imp 19948 89
imp 19924 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
imp 3695 89
imp 19957 19958
imp 19959 89
imp 19960 89
imp 19909 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
all 19967
= 7 1484
imp 19969 89
all 19970
imp 19971 89
imp 19972 3221
all 19973
imp 19974 89
imp 10324 19975
imp 19976 89
imp 19977 89
imp 371 19978
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
imp 2854 3771
imp 19987 89
imp 19988 89
imp 371 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
* 407 396
s 19998
= 169 19999
imp 20000 89
all 20001
imp 20002 89
* 1 19999
+ 20004 17
= 421 20005
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
imp 20003 20010
imp 20011 89
imp 8828 191
imp 709 5801
imp 20014 89
imp 20015 89
imp 8835 20016
imp 20017 89
imp 20018 89
all 20019
imp 20020 89
imp 20021 89
all 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 8834 20030
imp 20031 89
imp 20013 20032
imp 20033 89
imp 20034 598
imp 20035 89
imp 20036 89
imp 20012 20037
imp 20038 89
imp 20039 89
all 20040
imp 20041 89
imp 20042 89
all 20043
imp 20044 89
imp 20045 1224
imp 20046 89
imp 20047 89
imp 19997 20048
imp 20049 89
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
all 20054
imp 20055 89
imp 19986 20056
imp 910 3506
all 20058
imp 20059 89
imp 906 20060
imp 20061 89
imp 20062 89
imp 371 20063
imp 20064 89
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
all 20069
imp 20070 89
imp 1004 4311
imp 20072 89
imp 20073 89
imp 371 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
imp 1309 598
imp 20083 89
imp 20084 89
imp 3976 20085
imp 20086 89
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
all 20091
imp 20092 89
imp 20093 1224
imp 20094 89
imp 20095 89
imp 20082 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
imp 20071 20104
all 20105
imp 3715 959
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 20114 628
imp 20115 89
imp 20116 89
imp 336 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 910 20125
all 20126
imp 20127 89
imp 906 20128
imp 20129 89
imp 20130 89
imp 371 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 1004 4593
imp 20140 89
imp 20141 89
imp 371 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 4100 1214
imp 20151 89
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
all 20156
imp 20157 89
imp 20158 1224
imp 20159 89
imp 20160 89
imp 20150 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
imp 20139 20169
all 20170
all 20171
= 673 918
imp 20173 89
all 20174
imp 20175 89
imp 20176 89
imp 916 20177
imp 20178 89
imp 20179 959
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 20187 628
imp 20188 89
imp 20189 89
imp 336 20190
imp 20191 89
imp 20192 89
all 20193
imp 20194 89
imp 20195 89
all 20196
imp 20197 89
imp 910 20198
all 20199
imp 20200 89
imp 906 20201
imp 20202 89
imp 20203 89
imp 371 20204
imp 20205 89
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
all 20210
imp 20211 89
imp 1004 4785
imp 20213 89
imp 20214 89
imp 371 20215
imp 20216 89
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
= 466 1136
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
imp 1134 20228
imp 20229 89
imp 20230 1214
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
all 20236
imp 20237 89
imp 20238 1224
imp 20239 89
imp 20240 89
imp 20223 20241
imp 20242 89
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 20212 20249
all 20250
all 20251
all 20252
spec 1240 538 5365
spec 20253 240 20254
spec 20172 127 20255
spec 20106 112 20256
spec 20057 17 20257
mp 19283 20258 5365
= 7 396
imp 20260 89
all 20261
imp 20262 89
imp 4395 3873
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 20271 628
imp 20272 89
imp 20273 89
imp 336 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
imp 20263 20282
all 20283
imp 20284 89
imp 9523 20285
imp 20286 89
imp 20287 89
imp 371 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
all 20294
imp 20295 89
* 659 681
s 20297
= 7 20298
imp 20299 89
all 20300
imp 20301 89
* 1 20298
+ 20303 5
= 437 20304
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
imp 20302 20309
imp 20310 89
imp 20311 598
imp 20312 89
imp 20313 89
imp 7236 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
= 240 8
imp 20323 89
imp 20322 20324
imp 20325 89
imp 20326 89
imp 20296 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
all 20333
= 3134 11345
imp 20335 89
all 20336
imp 20337 89
+ 11350 538
= 17 20339
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
imp 20338 20344
imp 20345 89
= 7 407
imp 20347 89
all 20348
imp 20349 89
imp 3593 3338
imp 20351 89
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
all 20356
imp 20357 89
imp 20358 628
imp 20359 89
imp 20360 89
imp 336 20361
imp 20362 89
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 20350 20369
all 20370
imp 20371 89
imp 20346 20372
imp 20373 89
imp 20374 89
imp 371 20375
imp 20376 89
imp 20377 89
all 20378
imp 20379 89
imp 20380 89
all 20381
imp 20382 89
* 11757 5
s 20384
= 372 20385
imp 20386 89
all 20387
imp 20388 89
* 1 20385
+ 20390 112
= 17 20391
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
imp 20389 20396
imp 20397 89
= 7 659
imp 20399 89
all 20400
imp 20401 89
imp 3855 3611
imp 20403 89
imp 20404 89
all 20405
imp 20406 89
imp 20407 89
all 20408
imp 20409 89
imp 20410 628
imp 20411 89
imp 20412 89
imp 336 20413
imp 20414 89
imp 20415 89
all 20416
imp 20417 89
imp 20418 89
all 20419
imp 20420 89
imp 20402 20421
all 20422
imp 20423 89
imp 20398 20424
imp 20425 89
imp 20426 89
imp 371 20427
imp 20428 89
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
all 20433
imp 20434 89
= 7 421
imp 20436 89
all 20437
imp 20438 89
= 7808 538
imp 20440 89
all 20441
imp 20442 89
imp 20443 191
= 666 673
imp 20445 89
all 20446
imp 20447 89
= 671 1374
imp 7853 748
imp 20450 89
imp 20451 89
imp 20449 20452
imp 20453 89
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
all 20464
imp 20465 89
imp 20448 20466
imp 20467 89
imp 20444 20468
imp 20469 89
imp 20470 783
imp 20471 89
imp 20472 89
all 20473
imp 20474 89
imp 20475 4413
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
imp 20483 628
imp 20484 89
imp 20485 89
imp 336 20486
imp 20487 89
imp 20488 89
all 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 20439 20494
all 20495
imp 20496 89
imp 518 20497
imp 20498 89
imp 20499 89
imp 371 20500
imp 20501 89
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
all 20506
imp 20507 89
imp 9022 191
imp 9054 572
imp 20510 89
imp 20511 89
imp 1409 20512
imp 20513 89
imp 20514 89
imp 9030 20515
imp 20516 89
imp 20517 89
all 20518
imp 20519 89
imp 20520 89
all 20521
imp 20522 89
imp 20523 89
all 20524
imp 20525 89
imp 20526 89
all 20527
imp 20528 89
imp 9028 20529
imp 20530 89
imp 20509 20531
imp 20532 89
= 421 770
imp 20534 89
all 20535
imp 20536 89
imp 20537 775
imp 20537 89
imp 20539 778
imp 20540 89
imp 20538 20541
imp 20542 89
imp 20543 89
imp 20533 20544
imp 20545 89
imp 20546 89
all 20547
imp 20548 89
* 503 437
s 20550
= 7 20551
imp 20552 89
all 20553
imp 20554 89
* 1 20551
+ 20556 5
= 673 20557
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
imp 20555 20562
imp 20563 89
imp 20564 598
imp 20565 89
imp 20566 89
imp 20549 20567
imp 20568 89
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
all 20573
imp 20574 89
imp 20575 1224
imp 20576 89
imp 20577 89
imp 20508 20578
imp 20579 89
imp 20580 89
all 20581
imp 20582 89
imp 20583 89
all 20584
imp 20585 89
imp 20435 20586
imp 910 20282
all 20588
imp 20589 89
imp 906 20590
imp 20591 89
imp 20592 89
imp 371 20593
imp 20594 89
imp 20595 89
all 20596
imp 20597 89
imp 20598 89
all 20599
imp 20600 89
+ 1382 1
= 20602 538
imp 20603 89
all 20604
imp 20605 89
imp 20606 191
= 666 1253
imp 20608 89
all 20609
imp 20610 89
= 671 3259
= 169 5088
imp 20613 89
all 20614
imp 20615 89
imp 20616 461
all 20617
all 20618
s 4334
* 20620 5
s 20621
= 465 20622
imp 20623 89
all 20624
imp 20625 89
* 1 20622
+ 20627 240
= 17 20628
imp 20629 89
all 20630
imp 20631 89
imp 20632 89
imp 20626 20633
imp 20634 89
imp 20635 89
imp 20619 20636
imp 20637 89
imp 20638 89
imp 436 20639
imp 20640 89
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
imp 20647 748
imp 20648 89
imp 20649 89
imp 20612 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
all 20659
imp 20660 89
imp 20661 89
all 20662
imp 20663 89
imp 20611 20664
imp 20665 89
imp 20607 20666
imp 20667 89
imp 20668 783
imp 20669 89
imp 20670 89
all 20671
imp 20672 89
imp 20673 4622
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 628
imp 20682 89
imp 20683 89
imp 336 20684
imp 20685 89
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
all 20690
imp 20691 89
imp 1009 20692
all 20693
imp 20694 89
imp 1004 20695
imp 20696 89
imp 20697 89
imp 371 20698
imp 20699 89
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
all 20704
imp 20705 89
= 3248 1005
imp 20707 89
all 20708
imp 20709 89
imp 20710 191
= 1491 710
imp 20712 89
all 20713
imp 20714 89
= 1496 437
imp 3294 1559
imp 20717 89
imp 20718 89
imp 20716 20719
imp 20720 89
imp 20721 89
all 20722
imp 20723 89
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
all 20728
imp 20729 89
imp 20730 89
all 20731
imp 20732 89
imp 20715 20733
imp 20734 89
imp 20711 20735
imp 20736 89
imp 20737 1591
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
imp 20742 4740
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
imp 20750 1224
imp 20751 89
imp 20752 89
imp 20706 20753
imp 20754 89
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
all 20759
imp 20760 89
imp 20601 20761
all 20762
imp 1314 4413
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 20771 628
imp 20772 89
imp 20773 89
imp 336 20774
imp 20775 89
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
imp 910 20782
all 20783
imp 20784 89
imp 906 20785
imp 20786 89
imp 20787 89
imp 371 20788
imp 20789 89
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
imp 1596 4918
imp 20797 89
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20804 1224
imp 20805 89
imp 20806 89
imp 4847 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20796 20815
all 20816
all 20817
= 3794 1319
imp 20819 89
all 20820
imp 20821 89
imp 20822 89
imp 1318 20823
imp 20824 89
imp 20825 598
imp 20826 89
imp 20827 89
imp 1314 20828
imp 20829 89
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
imp 20836 628
imp 20837 89
imp 20838 89
imp 336 20839
imp 20840 89
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
imp 910 20847
all 20848
imp 20849 89
imp 906 20850
imp 20851 89
imp 20852 89
imp 371 20853
imp 20854 89
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
all 20859
imp 20860 89
= 4941 1440
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
imp 1439 20866
imp 20867 89
imp 20868 598
imp 20869 89
imp 20870 89
imp 1435 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
all 20877
imp 20878 89
imp 20879 628
imp 20880 89
imp 20881 89
imp 336 20882
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
imp 20887 89
all 20888
imp 20889 89
imp 1009 20890
all 20891
imp 20892 89
imp 1004 20893
imp 20894 89
imp 20895 89
imp 371 20896
imp 20897 89
imp 20898 89
all 20899
imp 20900 89
imp 20901 89
all 20902
imp 20903 89
= 1374 1601
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
imp 1600 20909
imp 20910 89
imp 20911 598
imp 20912 89
imp 20913 89
imp 1596 20914
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
all 20920
imp 20921 89
imp 20922 1224
imp 20923 89
imp 20924 89
imp 20904 20925
imp 20926 89
imp 20927 89
all 20928
imp 20929 89
imp 20930 89
all 20931
imp 20932 89
imp 20861 20933
all 20934
all 20935
all 20936
spec 1635 421 5365
spec 20937 396 20938
spec 20818 538 20939
spec 20763 240 20940
spec 20587 112 20941
mp 20383 20942 5365
= 7 495
imp 20944 89
all 20945
imp 20946 89
imp 20668 847
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
imp 20952 3873
imp 20953 89
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
imp 20960 628
imp 20961 89
imp 20962 89
imp 336 20963
imp 20964 89
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
all 20969
imp 20970 89
imp 20947 20971
all 20972
imp 20973 89
imp 733 20974
imp 20975 89
imp 20976 89
imp 371 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
all 20983
imp 20984 89
imp 9096 191
imp 9128 572
imp 20987 89
imp 20988 89
imp 3294 20989
imp 20990 89
imp 20991 89
imp 9104 20992
imp 20993 89
imp 20994 89
all 20995
imp 20996 89
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 9102 21006
imp 21007 89
imp 20986 21008
imp 21009 89
= 495 770
imp 21011 89
all 21012
imp 21013 89
imp 21014 89
imp 21015 775
imp 21014 778
imp 21017 89
imp 21016 21018
imp 21019 89
imp 21020 89
imp 21010 21021
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
* 718 681
s 21027
= 7 21028
imp 21029 89
all 21030
imp 21031 89
* 1 21028
+ 21033 5
= 437 21034
imp 21035 89
all 21036
imp 21037 89
imp 21038 89
imp 21032 21039
imp 21040 89
imp 21041 598
imp 21042 89
imp 21043 89
imp 21026 21044
imp 21045 89
imp 21046 89
all 21047
imp 21048 89
imp 21049 89
all 21050
imp 21051 89
= 538 8
imp 21053 89
imp 21052 21054
imp 21055 89
imp 21056 89
imp 20985 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
all 21063
s 659
* 21065 5
s 21066
= 1145 21067
imp 21068 89
all 21069
imp 21070 89
* 1 21067
+ 21072 1005
= 17 21073
imp 21074 89
all 21075
imp 21076 89
imp 21077 89
imp 21071 21078
imp 21079 89
= 7 503
imp 21081 89
all 21082
imp 21083 89
imp 4451 3338
imp 21085 89
imp 21086 89
all 21087
imp 21088 89
imp 21089 89
all 21090
imp 21091 89
imp 21092 628
imp 21093 89
imp 21094 89
imp 336 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
imp 21100 89
all 21101
imp 21102 89
imp 21084 21103
all 21104
imp 21105 89
imp 21080 21106
imp 21107 89
imp 21108 89
imp 371 21109
imp 21110 89
imp 21111 89
all 21112
imp 21113 89
imp 21114 89
all 21115
imp 21116 89
s 503
* 21118 5
s 21119
= 372 21120
imp 21121 89
all 21122
imp 21123 89
* 1 21120
+ 21125 112
= 17 21126
imp 21127 89
all 21128
imp 21129 89
imp 21130 89
imp 21124 21131
imp 21132 89
= 7 718
imp 21134 89
all 21135
imp 21136 89
imp 20470 847
imp 21138 89
imp 21139 89
all 21140
imp 21141 89
imp 21142 3611
imp 21143 89
imp 21144 89
all 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 21150 628
imp 21151 89
imp 21152 89
imp 336 21153
imp 21154 89
imp 21155 89
all 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
imp 21137 21161
all 21162
imp 21163 89
imp 21133 21164
imp 21165 89
imp 21166 89
imp 371 21167
imp 21168 89
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
all 21173
imp 21174 89
= 7 710
imp 21176 89
all 21177
imp 21178 89
+ 3267 1
= 21180 538
imp 21181 89
all 21182
imp 21183 89
imp 21184 191
= 666 1036
imp 21186 89
all 21187
imp 21188 89
= 671 3532
= 169 5227
imp 21191 89
all 21192
imp 21193 89
imp 21194 461
all 21195
all 21196
s 4941
* 21198 5
s 21199
= 465 21200
imp 21201 89
all 21202
imp 21203 89
* 1 21200
+ 21205 240
= 17 21206
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
imp 21204 21211
imp 21212 89
imp 21213 89
imp 21197 21214
imp 21215 89
imp 21216 89
imp 436 21217
imp 21218 89
imp 21219 89
all 21220
imp 21221 89
imp 21222 89
all 21223
imp 21224 89
imp 21225 748
imp 21226 89
imp 21227 89
imp 21190 21228
imp 21229 89
imp 21230 89
all 21231
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
all 21240
imp 21241 89
imp 21189 21242
imp 21243 89
imp 21185 21244
imp 21245 89
imp 21246 847
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 21251 4413
imp 21252 89
imp 21253 89
all 21254
imp 21255 89
imp 21256 89
all 21257
imp 21258 89
imp 21259 628
imp 21260 89
imp 21261 89
imp 336 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
imp 21179 21270
all 21271
imp 21272 89
imp 1544 21273
imp 21274 89
imp 21275 89
imp 371 21276
imp 21277 89
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
* 1163 437
s 21285
= 7 21286
imp 21287 89
all 21288
imp 21289 89
* 1 21286
+ 21291 5
= 673 21292
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
imp 21290 21297
imp 21298 89
imp 21299 598
imp 21300 89
imp 21301 89
imp 7345 21302
imp 21303 89
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
imp 21310 1224
imp 21311 89
imp 21312 89
imp 21284 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
imp 21175 21321
imp 910 20971
all 21323
imp 21324 89
imp 906 21325
imp 21326 89
imp 21327 89
imp 371 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
all 21334
imp 21335 89
+ 3540 1
= 21337 538
imp 21338 89
all 21339
imp 21340 89
imp 21341 191
= 666 1374
imp 21343 89
all 21344
imp 21345 89
= 671 3794
= 169 5309
imp 21348 89
all 21349
imp 21350 89
imp 21351 461
all 21352
all 21353
s 5088
* 21355 5
s 21356
= 465 21357
imp 21358 89
all 21359
imp 21360 89
* 1 21357
+ 21362 240
= 17 21363
imp 21364 89
all 21365
imp 21366 89
imp 21367 89
imp 21361 21368
imp 21369 89
imp 21370 89
imp 21354 21371
imp 21372 89
imp 21373 89
imp 436 21374
imp 21375 89
imp 21376 89
all 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 21382 748
imp 21383 89
imp 21384 89
imp 21347 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 21346 21399
imp 21400 89
imp 21342 21401
imp 21402 89
imp 21403 847
imp 21404 89
imp 21405 89
all 21406
imp 21407 89
imp 21408 4622
imp 21409 89
imp 21410 89
all 21411
imp 21412 89
imp 21413 89
all 21414
imp 21415 89
imp 21416 628
imp 21417 89
imp 21418 89
imp 336 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
all 21425
imp 21426 89
imp 1009 21427
all 21428
imp 21429 89
imp 1004 21430
imp 21431 89
imp 21432 89
imp 371 21433
imp 21434 89
imp 21435 89
all 21436
imp 21437 89
imp 21438 89
all 21439
imp 21440 89
imp 6273 4740
imp 21442 89
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 21449 1224
imp 21450 89
imp 21451 89
imp 21441 21452
imp 21453 89
imp 21454 89
all 21455
imp 21456 89
imp 21457 89
all 21458
imp 21459 89
imp 21336 21460
all 21461
imp 1641 4413
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 21470 628
imp 21471 89
imp 21472 89
imp 336 21473
imp 21474 89
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
all 21479
imp 21480 89
imp 910 21481
all 21482
imp 21483 89
imp 906 21484
imp 21485 89
imp 21486 89
imp 371 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 1679 4814
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
imp 21503 628
imp 21504 89
imp 21505 89
imp 336 21506
imp 21507 89
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
all 21512
imp 21513 89
imp 1009 21514
all 21515
imp 21516 89
imp 1004 21517
imp 21518 89
imp 21519 89
imp 371 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 1723 4918
imp 21529 89
imp 21530 89
all 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 21536 1224
imp 21537 89
imp 21538 89
imp 21528 21539
imp 21540 89
imp 21541 89
all 21542
imp 21543 89
imp 21544 89
all 21545
imp 21546 89
imp 21495 21547
all 21548
all 21549
imp 1641 20828
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
imp 21555 89
all 21556
imp 21557 89
imp 21558 628
imp 21559 89
imp 21560 89
imp 336 21561
imp 21562 89
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
all 21567
imp 21568 89
imp 910 21569
all 21570
imp 21571 89
imp 906 21572
imp 21573 89
imp 21574 89
imp 371 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 1679 20871
imp 21584 89
imp 21585 89
all 21586
imp 21587 89
imp 21588 89
all 21589
imp 21590 89
imp 21591 628
imp 21592 89
imp 21593 89
imp 336 21594
imp 21595 89
imp 21596 89
all 21597
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
imp 1009 21602
all 21603
imp 21604 89
imp 1004 21605
imp 21606 89
imp 21607 89
imp 371 21608
imp 21609 89
imp 21610 89
all 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 1723 20914
imp 21617 89
imp 21618 89
all 21619
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
imp 21624 1224
imp 21625 89
imp 21626 89
imp 21616 21627
imp 21628 89
imp 21629 89
all 21630
imp 21631 89
imp 21632 89
all 21633
imp 21634 89
imp 21583 21635
all 21636
all 21637
all 21638
spec 1747 421 5365
spec 21639 396 21640
spec 21550 419 21641
spec 21462 1005 21642
spec 21322 127 21643
mp 21117 21644 5365
= 240 135
= 127 25
= 1 7268
subst 7600 419 7159 5365 7909
+ 1 1005
= 7264 21650
subst 7986 1005 6979 5365 8132
+ 7157 1
= 7264 21653
subst 7451 538 8 5365 7597
= 7264 1
+ 6979 8
+ 135 25
+ 133 135
= 21659 1
+ 17 112
+ 5 21661
+ 1 21662
+ 7157 18
= 1 21664
= 21664 1
+ 21661 13
+ 112 127
+ 21668 14086
= 21669 1
+ 5 112
+ 1 21671
+ 17 21672
+ 17 127
+ 5 21674
+ 112 21675
= 21676 1
+ 17 21671
+ 1 21678
+ 112 21674
+ 5 21680
= 21681 8
spec 14831 112 14834
refl 21679
law 21684
subst 21682 21678 21662 21683 21685
spec 14832 1 14833
spec 14384 21671 21687
subst 21677 21679 21663 21686 21688
+ 112 13
+ 17 21690
+ 127 14086
+ 112 21692
= 21693 113
= 21692 1
+ 1 135
+ 5 133
= 21697 8
spec 14532 5 14533
refl 21696
law 21700
subst 21698 135 21671 21699 21701
spec 14554 5 14555
subst 21695 21696 21672 21702 21703
refl 21691
law 21705
subst 21694 21690 21672 21704 21706
+ 21668 1
+ 112 128
= 21708 21709
spec 14854 112 14855
spec 21710 13 21711
subst 21670 21691 21673 21707 21712
subst 21670 21673 21663 21689 21713
+ 21661 8
+ 21668 18
= 21716 21708
refl 21715
law 21718
subst 21717 8 13 14343 21719
+ 1 18
= 21664 21721
spec 14532 17 14533
refl 21657
law 21724
subst 21722 6979 21661 21723 21725
subst 21666 21715 21667 21720 21726
subst 21666 21667 21663 21714 21727
subst 21665 21657 21663 21728 21725
+ 21671 42
+ 21674 21671
= 21731 1
+ 1 21661
+ 5 21733
spec 32 21661 14401
+ 112 42
+ 5 21736
+ 127 21671
+ 17 21738
= 21739 25
= 21738 1
+ 1 6979
+ 5 7157
= 21743 8
refl 21742
law 21745
subst 21744 6979 21661 21723 21746
spec 14554 17 14555
subst 21741 21742 21733 21747 21748
refl 21737
law 21750
subst 21740 21736 21733 21749 21751
+ 21674 1
+ 17 128
= 21753 21754
spec 14035 112 14036
spec 21755 42 21756
subst 21732 21737 21734 21752 21757
subst 21732 21734 21663 21735 21758
+ 21671 25
+ 21674 135
= 21761 21753
spec 12580 1 12581
refl 21760
law 21764
subst 21762 25 42 21763 21765
= 21659 21696
refl 21658
law 21768
subst 21767 135 21671 21699 21769
subst 21660 21760 21730 21766 21770
subst 21660 21730 21663 21759 21771
subst 21660 21663 21657 21729 21772
= 9986 21659
subst 7400 240 135 5365 7403
= 134 21659
subst 9842 127 25 5365 10006
subst 21776 25 127 21777 21769
subst 21774 135 240 21775 21778
subst 21656 21658 21657 21773 21779
refl 7159
law 21781
subst 21656 7159 21657 21780 21782
subst 21654 8 538 21655 21783
subst 21651 6979 1005 21652 21784
subst 21648 7159 419 21649 21785
intro 21786
imp 21014 775
imp 21015 778
imp 21789 89
imp 21788 21790
imp 21791 89
imp 21792 89
imp 21010 21793
imp 21794 89
imp 21795 89
all 21796
imp 21797 89
* 718 673
s 21799
= 7 21800
imp 21801 89
all 21802
imp 21803 89
* 1 21800
+ 21805 5
= 1253 21806
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 21804 21811
imp 21812 89
imp 21813 1800
imp 21814 89
imp 21815 89
imp 21798 21816
imp 21817 89
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
all 21822
imp 21823 89
* 718 710
s 21825
= 169 21826
imp 21827 89
all 21828
imp 21829 89
* 1 21826
+ 21831 17
= 466 21832
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
imp 21830 21837
imp 21838 89
imp 20533 5751
imp 21840 89
imp 21841 89
imp 21839 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
= 660 659
imp 21851 89
all 21852
imp 21853 89
= 1242 503
imp 21855 89
all 21856
imp 21857 89
* 1163 466
s 21859
= 169 21860
imp 21861 89
all 21862
imp 21863 89
* 1 21860
+ 21865 17
= 681 21866
imp 21867 89
all 21868
imp 21869 89
imp 21870 89
imp 21864 21871
imp 21872 89
imp 21010 7253
imp 21874 89
imp 21875 89
imp 21873 21876
imp 21877 89
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
imp 7333 775
imp 7334 778
imp 21886 89
imp 21885 21887
imp 21888 89
imp 21889 89
imp 7329 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
* 1163 1253
s 21896
= 7 21897
imp 21898 89
all 21899
imp 21900 89
* 1 21897
+ 21902 5
= 1036 21903
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
imp 21901 21908
imp 21909 89
imp 21910 5518
imp 21911 89
imp 21912 89
imp 21895 21913
imp 21914 89
imp 21915 89
all 21916
imp 21917 89
imp 21918 89
all 21919
imp 21920 89
= 240 113
imp 21310 21922
imp 21921 21923
imp 21884 21924
imp 21858 21925
= 1025 718
imp 21927 89
all 21928
imp 21929 89
* 1505 681
s 21931
= 169 21932
imp 21933 89
all 21934
imp 21935 89
* 1 21932
+ 21937 17
= 437 21938
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
imp 21936 21943
imp 21944 89
= 419 59
imp 21946 89
imp 7329 21947
imp 21948 89
imp 21949 89
imp 21945 21950
imp 21951 89
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
= 466 770
imp 21959 89
all 21960
imp 21961 89
imp 21962 775
imp 21962 89
imp 21964 778
imp 21965 89
imp 21963 21966
imp 21967 89
imp 21968 89
imp 7717 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
* 1505 1036
s 21975
= 7 21976
imp 21977 89
all 21978
imp 21979 89
* 1 21976
+ 21981 5
= 1374 21982
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
imp 21980 21987
imp 21988 89
imp 21989 1864
imp 21990 89
imp 21991 89
imp 21974 21992
imp 21993 89
imp 21994 89
all 21995
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
imp 21964 775
imp 21962 778
imp 22002 89
imp 22001 22003
imp 22004 89
imp 22005 89
imp 7717 22006
imp 22007 89
imp 22008 89
all 22009
imp 22010 89
* 1505 673
s 22012
= 7 22013
imp 22014 89
all 22015
imp 22016 89
* 1 22013
+ 22018 5
= 1253 22019
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
imp 22017 22024
imp 22025 89
imp 22026 598
imp 22027 89
imp 22028 89
imp 22011 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
imp 22037 21053
imp 22000 22038
imp 21958 22039
imp 21930 22040
all 22041
= 1363 1163
imp 22043 89
all 22044
imp 22045 89
* 467 437
s 22047
= 169 22048
imp 22049 89
all 22050
imp 22051 89
* 1 22048
+ 22053 17
= 673 22054
imp 22055 89
all 22056
imp 22057 89
imp 22058 89
imp 22052 22059
imp 22060 89
imp 7717 1800
imp 22062 89
imp 22063 89
imp 22061 22064
imp 22065 89
imp 22066 89
all 22067
imp 22068 89
imp 22069 89
all 22070
imp 22071 89
= 681 770
imp 22073 89
all 22074
imp 22075 89
imp 22076 775
imp 22076 89
imp 22078 778
imp 22079 89
imp 22077 22080
imp 22081 89
imp 22082 89
imp 7804 22083
imp 22084 89
imp 22085 89
all 22086
imp 22087 89
* 467 1374
s 22089
= 7 22090
imp 22091 89
all 22092
imp 22093 89
* 1 22090
+ 22095 5
= 3259 22096
imp 22097 89
all 22098
imp 22099 89
imp 22100 89
imp 22094 22101
imp 22102 89
imp 22103 1864
imp 22104 89
imp 22105 89
imp 22088 22106
imp 22107 89
imp 22108 89
all 22109
imp 22110 89
imp 22111 89
all 22112
imp 22113 89
imp 22078 775
imp 22076 778
imp 22116 89
imp 22115 22117
imp 22118 89
imp 22119 89
imp 7804 22120
imp 22121 89
imp 22122 89
all 22123
imp 22124 89
* 467 1253
s 22126
= 7 22127
imp 22128 89
all 22129
imp 22130 89
* 1 22127
+ 22132 5
= 1036 22133
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
imp 22131 22138
imp 22139 89
imp 22140 598
imp 22141 89
imp 22142 89
imp 22125 22143
imp 22144 89
imp 22145 89
all 22146
imp 22147 89
imp 22148 89
all 22149
imp 22150 89
imp 22151 1223
imp 22114 22152
imp 22072 22153
imp 22046 22154
all 22155
all 22156
= 239 1505
imp 22158 89
all 22159
imp 22160 89
= 169 4180
imp 22162 89
all 22163
imp 22164 89
+ 4185 17
= 1253 22166
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
imp 22165 22171
imp 22172 89
imp 4390 1800
imp 22174 89
imp 22175 89
imp 22173 22176
imp 22177 89
imp 22178 89
all 22179
imp 22180 89
imp 22181 89
all 22182
imp 22183 89
= 7808 1005
imp 22185 89
all 22186
imp 22187 89
imp 22188 191
= 1491 673
imp 22190 89
all 22191
imp 22192 89
= 1496 1374
imp 7853 1559
imp 22195 89
imp 22196 89
imp 22194 22197
imp 22198 89
imp 22199 89
all 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
all 22209
imp 22210 89
imp 22193 22211
imp 22212 89
imp 22189 22213
imp 22214 89
imp 22215 1591
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 22220 5047
imp 22221 89
imp 22222 89
all 22223
imp 22224 89
imp 22225 89
all 22226
imp 22227 89
imp 22215 1718
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 22233 6381
imp 22234 89
imp 22235 89
all 22236
imp 22237 89
imp 22238 89
all 22239
imp 22240 89
imp 22241 1223
imp 22228 22242
imp 22184 22243
imp 22161 22244
all 22245
all 22246
all 22247
spec 22248 406 5365
spec 22157 127 22249
spec 22042 17 22250
spec 21926 1 22251
spec 92 407 5365
mp 21854 22252 22253
mp 21850 22254 5365
mp 21824 22255 5365
mp 21052 22256 5365
mp 21647 21787 22257
intro 22258
= 3134 720
imp 22260 89
all 22261
imp 22262 89
+ 725 538
= 17 22264
imp 22265 89
all 22266
imp 22267 89
imp 22268 89
imp 22263 22269
imp 22270 89
imp 20947 20692
all 22272
imp 22273 89
imp 22271 22274
imp 22275 89
imp 22276 89
imp 371 22277
imp 22278 89
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
= 169 3322
imp 22286 89
all 22287
imp 22288 89
+ 3327 17
= 1036 22290
imp 22291 89
all 22292
imp 22293 89
imp 22294 89
imp 22289 22295
imp 22296 89
= 7808 240
imp 22298 89
all 22299
imp 22300 89
imp 22301 191
= 414 673
imp 22303 89
all 22304
imp 22305 89
= 420 1374
imp 7853 575
imp 22308 89
imp 22309 89
imp 22307 22310
imp 22311 89
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 22318 89
all 22319
imp 22320 89
imp 22321 89
all 22322
imp 22323 89
imp 22306 22324
imp 22325 89
imp 22302 22326
imp 22327 89
imp 22328 598
imp 22329 89
imp 22330 89
imp 22297 22331
imp 22332 89
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
imp 22339 628
imp 22340 89
imp 22341 89
imp 336 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
imp 22347 89
all 22348
imp 22349 89
imp 20947 22350
all 22351
imp 22352 89
imp 9791 22353
imp 22354 89
imp 22355 89
imp 371 22356
imp 22357 89
imp 22358 89
all 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
= 169 3595
imp 22365 89
all 22366
imp 22367 89
+ 3600 17
= 1374 22369
imp 22370 89
all 22371
imp 22372 89
imp 22373 89
imp 22368 22374
imp 22375 89
= 20602 240
imp 22377 89
all 22378
imp 22379 89
imp 22380 191
= 414 1253
imp 22382 89
all 22383
imp 22384 89
= 420 3259
imp 20647 575
imp 22387 89
imp 22388 89
imp 22386 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
imp 22400 89
all 22401
imp 22402 89
imp 22385 22403
imp 22404 89
imp 22381 22405
imp 22406 89
imp 22407 598
imp 22408 89
imp 22409 89
imp 22376 22410
imp 22411 89
imp 22412 89
all 22413
imp 22414 89
imp 22415 89
all 22416
imp 22417 89
imp 22418 628
imp 22419 89
imp 22420 89
imp 336 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
imp 22426 89
all 22427
imp 22428 89
imp 21179 22429
all 22430
imp 22431 89
imp 9682 22432
imp 22433 89
imp 22434 89
imp 371 22435
imp 22436 89
imp 22437 89
all 22438
imp 22439 89
imp 22440 89
all 22441
imp 22442 89
= 1145 1165
imp 22444 89
all 22445
imp 22446 89
+ 1170 1005
= 17 22448
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
imp 22447 22453
imp 22454 89
imp 21246 783
imp 22456 89
imp 22457 89
all 22458
imp 22459 89
imp 22460 4814
imp 22461 89
imp 22462 89
all 22463
imp 22464 89
imp 22465 89
all 22466
imp 22467 89
imp 22468 628
imp 22469 89
imp 22470 89
imp 336 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 21179 22479
all 22480
imp 22481 89
imp 22455 22482
imp 22483 89
imp 22484 89
imp 371 22485
imp 22486 89
imp 22487 89
all 22488
imp 22489 89
imp 22490 89
all 22491
imp 22492 89
imp 9815 21273
imp 22494 89
imp 22495 89
imp 371 22496
imp 22497 89
imp 22498 89
all 22499
imp 22500 89
imp 22501 89
all 22502
imp 22503 89
= 538 128
imp 22504 22505
imp 22493 22506
imp 22443 22507
= 7 466
imp 22509 89
all 22510
imp 22511 89
= 169 3857
imp 22513 89
all 22514
imp 22515 89
+ 3862 17
= 3259 22517
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
imp 22516 22522
imp 22523 89
= 21180 240
imp 22525 89
all 22526
imp 22527 89
imp 22528 191
= 414 1036
imp 22530 89
all 22531
imp 22532 89
= 420 3532
imp 21225 575
imp 22535 89
imp 22536 89
imp 22534 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
imp 22533 22551
imp 22552 89
imp 22529 22553
imp 22554 89
imp 22555 598
imp 22556 89
imp 22557 89
imp 22524 22558
imp 22559 89
imp 22560 89
all 22561
imp 22562 89
imp 22563 89
all 22564
imp 22565 89
imp 22566 628
imp 22567 89
imp 22568 89
imp 336 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 22574 89
all 22575
imp 22576 89
imp 22512 22577
all 22578
imp 22579 89
imp 9706 22580
imp 22581 89
imp 22582 89
imp 371 22583
imp 22584 89
imp 22585 89
all 22586
imp 22587 89
imp 22588 89
all 22589
imp 22590 89
imp 21403 783
imp 22592 89
imp 22593 89
all 22594
imp 22595 89
imp 22596 4953
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
imp 22601 89
all 22602
imp 22603 89
imp 22604 628
imp 22605 89
imp 22606 89
imp 336 22607
imp 22608 89
imp 22609 89
all 22610
imp 22611 89
imp 22612 89
all 22613
imp 22614 89
imp 22512 22615
all 22616
imp 22617 89
imp 5553 22618
imp 22619 89
imp 22620 89
imp 371 22621
imp 22622 89
imp 22623 89
all 22624
imp 22625 89
imp 22626 89
all 22627
imp 22628 89
imp 22512 21427
all 22630
imp 22631 89
imp 9730 22632
imp 22633 89
imp 22634 89
imp 371 22635
imp 22636 89
imp 22637 89
all 22638
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
= 1005 8
imp 22643 22644
imp 22629 22645
imp 22591 22646
all 22647
= 7 681
imp 22649 89
all 22650
imp 22651 89
= 169 4397
imp 22653 89
all 22654
imp 22655 89
+ 4402 17
= 3532 22657
imp 22658 89
all 22659
imp 22660 89
imp 22661 89
imp 22656 22662
imp 22663 89
= 21337 240
imp 22665 89
all 22666
imp 22667 89
imp 22668 191
= 414 1374
imp 22670 89
all 22671
imp 22672 89
= 420 3794
imp 21382 575
imp 22675 89
imp 22676 89
imp 22674 22677
imp 22678 89
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
all 22689
imp 22690 89
imp 22673 22691
imp 22692 89
imp 22669 22693
imp 22694 89
imp 22695 598
imp 22696 89
imp 22697 89
imp 22664 22698
imp 22699 89
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
imp 22706 628
imp 22707 89
imp 22708 89
imp 336 22709
imp 22710 89
imp 22711 89
all 22712
imp 22713 89
imp 22714 89
all 22715
imp 22716 89
imp 22652 22717
all 22718
imp 22719 89
imp 482 22720
imp 22721 89
imp 22722 89
imp 371 22723
imp 22724 89
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
all 22729
imp 22730 89
+ 3802 1
= 22732 538
imp 22733 89
all 22734
imp 22735 89
imp 22736 191
= 666 3259
imp 22738 89
all 22739
imp 22740 89
= 671 4334
= 169 6781
imp 22743 89
all 22744
imp 22745 89
imp 22746 461
all 22747
all 22748
s 5227
* 22750 5
s 22751
= 465 22752
imp 22753 89
all 22754
imp 22755 89
* 1 22752
+ 22757 240
= 17 22758
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
imp 22756 22763
imp 22764 89
imp 22765 89
imp 22749 22766
imp 22767 89
imp 22768 89
imp 436 22769
imp 22770 89
imp 22771 89
all 22772
imp 22773 89
imp 22774 89
all 22775
imp 22776 89
imp 22777 748
imp 22778 89
imp 22779 89
imp 22742 22780
imp 22781 89
imp 22782 89
all 22783
imp 22784 89
imp 22785 89
all 22786
imp 22787 89
imp 22788 89
all 22789
imp 22790 89
imp 22791 89
all 22792
imp 22793 89
imp 22741 22794
imp 22795 89
imp 22737 22796
imp 22797 89
imp 22798 783
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
imp 22803 5100
imp 22804 89
imp 22805 89
all 22806
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
imp 22811 628
imp 22812 89
imp 22813 89
imp 336 22814
imp 22815 89
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
all 22820
imp 22821 89
imp 22652 22822
all 22823
imp 22824 89
imp 5786 22825
imp 22826 89
imp 22827 89
imp 371 22828
imp 22829 89
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
all 22834
imp 22835 89
imp 22798 847
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 22841 4814
imp 22842 89
imp 22843 89
all 22844
imp 22845 89
imp 22846 89
all 22847
imp 22848 89
imp 22849 628
imp 22850 89
imp 22851 89
imp 336 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
all 22858
imp 22859 89
imp 22652 22860
all 22861
imp 22862 89
imp 9756 22863
imp 22864 89
imp 22865 89
imp 371 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
imp 22871 89
all 22872
imp 22873 89
imp 22874 1223
imp 22836 22875
imp 22731 22876
all 22877
all 22878
= 239 710
imp 22880 89
all 22881
imp 22882 89
imp 22883 22244
all 22884
all 22885
all 22886
all 22887
= 465 467
imp 22889 89
all 22890
imp 22891 89
* 1144 1253
s 22893
= 169 22894
imp 22895 89
all 22896
imp 22897 89
* 1 22894
+ 22899 17
= 1036 22900
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
imp 22898 22905
imp 22906 89
imp 22215 5518
imp 22908 89
imp 22909 89
imp 22907 22910
imp 22911 89
imp 22912 89
all 22913
imp 22914 89
imp 22915 89
all 22916
imp 22917 89
= 20602 419
imp 22919 89
all 22920
imp 22921 89
imp 22922 191
= 5535 1253
imp 22924 89
all 22925
imp 22926 89
= 5540 3259
imp 20647 5568
imp 22929 89
imp 22930 89
imp 22928 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
all 22943
imp 22944 89
imp 22927 22945
imp 22946 89
imp 22923 22947
imp 22948 89
imp 22949 5600
imp 22950 89
imp 22951 89
all 22952
imp 22953 89
* 1144 3532
s 22955
= 7 22956
imp 22957 89
all 22958
imp 22959 89
* 1 22956
+ 22961 5
= 3794 22962
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
imp 22960 22967
imp 22968 89
imp 22969 1800
imp 22970 89
imp 22971 89
imp 22954 22972
imp 22973 89
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
all 22978
imp 22979 89
imp 22949 5637
imp 22981 89
imp 22982 89
all 22983
imp 22984 89
* 1144 1374
s 22986
= 7 22987
imp 22988 89
all 22989
imp 22990 89
* 1 22987
+ 22992 5
= 3259 22993
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
imp 22991 22998
imp 22999 89
imp 23000 598
imp 23001 89
imp 23002 89
imp 22985 23003
imp 23004 89
imp 23005 89
all 23006
imp 23007 89
imp 23008 89
all 23009
imp 23010 89
imp 23011 3422
imp 22980 23012
imp 22918 23013
imp 22892 23014
= 3134 682
imp 23016 89
all 23017
imp 23018 89
* 1484 1036
s 23020
= 169 23021
imp 23022 89
all 23023
imp 23024 89
* 1 23021
+ 23026 17
= 1374 23027
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
imp 23025 23032
imp 23033 89
imp 22949 5751
imp 23035 89
imp 23036 89
imp 23034 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
= 21180 406
imp 23046 89
all 23047
imp 23048 89
imp 23049 191
= 5768 1036
imp 23051 89
all 23052
imp 23053 89
= 5773 3532
imp 21225 5801
imp 23056 89
imp 23057 89
imp 23055 23058
imp 23059 89
imp 23060 89
all 23061
imp 23062 89
imp 23063 89
all 23064
imp 23065 89
imp 23066 89
all 23067
imp 23068 89
imp 23069 89
all 23070
imp 23071 89
imp 23054 23072
imp 23073 89
imp 23050 23074
imp 23075 89
imp 23076 5833
imp 23077 89
imp 23078 89
all 23079
imp 23080 89
* 1484 3794
s 23082
= 7 23083
imp 23084 89
all 23085
imp 23086 89
* 1 23083
+ 23088 5
= 4334 23089
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
imp 23087 23094
imp 23095 89
imp 23096 1864
imp 23097 89
imp 23098 89
imp 23081 23099
imp 23100 89
imp 23101 89
all 23102
imp 23103 89
imp 23104 89
all 23105
imp 23106 89
imp 23076 5870
imp 23108 89
imp 23109 89
all 23110
imp 23111 89
* 1484 3259
s 23113
= 7 23114
imp 23115 89
all 23116
imp 23117 89
* 1 23114
+ 23119 5
= 3532 23120
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
imp 23118 23125
imp 23126 89
imp 23127 598
imp 23128 89
imp 23129 89
imp 23112 23130
imp 23131 89
imp 23132 89
all 23133
imp 23134 89
imp 23135 89
all 23136
imp 23137 89
imp 23138 3695
imp 23107 23139
imp 23045 23140
imp 23019 23141
all 23142
= 1145 1261
imp 23144 89
all 23145
imp 23146 89
* 407 1374
s 23148
= 169 23149
imp 23150 89
all 23151
imp 23152 89
* 1 23149
+ 23154 17
= 3259 23155
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
imp 23153 23160
imp 23161 89
imp 23076 1800
imp 23163 89
imp 23164 89
imp 23162 23165
imp 23166 89
imp 23167 89
all 23168
imp 23169 89
imp 23170 89
all 23171
imp 23172 89
= 21337 389
imp 23174 89
all 23175
imp 23176 89
imp 23177 191
= 6000 1374
imp 23179 89
all 23180
imp 23181 89
= 6005 3794
imp 21382 6033
imp 23184 89
imp 23185 89
imp 23183 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
all 23195
imp 23196 89
imp 23197 89
all 23198
imp 23199 89
imp 23182 23200
imp 23201 89
imp 23178 23202
imp 23203 89
imp 23204 6065
imp 23205 89
imp 23206 89
all 23207
imp 23208 89
* 407 4334
s 23210
= 7 23211
imp 23212 89
all 23213
imp 23214 89
* 1 23211
+ 23216 5
= 4941 23217
imp 23218 89
all 23219
imp 23220 89
imp 23221 89
imp 23215 23222
imp 23223 89
imp 23224 1864
imp 23225 89
imp 23226 89
imp 23209 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
all 23233
imp 23234 89
imp 23204 6102
imp 23236 89
imp 23237 89
all 23238
imp 23239 89
* 407 3532
s 23241
= 7 23242
imp 23243 89
all 23244
imp 23245 89
* 1 23242
+ 23247 5
= 3794 23248
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
imp 23246 23253
imp 23254 89
imp 23255 598
imp 23256 89
imp 23257 89
imp 23240 23258
imp 23259 89
imp 23260 89
all 23261
imp 23262 89
imp 23263 89
all 23264
imp 23265 89
imp 23266 1223
imp 23235 23267
imp 23173 23268
imp 23147 23269
all 23270
all 23271
= 239 1044
imp 23273 89
all 23274
imp 23275 89
= 169 5031
imp 23277 89
all 23278
imp 23279 89
+ 5036 17
= 3532 23281
imp 23282 89
all 23283
imp 23284 89
imp 23285 89
imp 23280 23286
imp 23287 89
imp 21403 1800
imp 23289 89
imp 23290 89
imp 23288 23291
imp 23292 89
imp 23293 89
all 23294
imp 23295 89
imp 23296 89
all 23297
imp 23298 89
= 22732 1005
imp 23300 89
all 23301
imp 23302 89
imp 23303 191
= 1491 3259
imp 23305 89
all 23306
imp 23307 89
= 1496 4334
imp 22777 1559
imp 23310 89
imp 23311 89
imp 23309 23312
imp 23313 89
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
all 23318
imp 23319 89
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
imp 23308 23326
imp 23327 89
imp 23304 23328
imp 23329 89
imp 23330 1591
imp 23331 89
imp 23332 89
all 23333
imp 23334 89
imp 23335 6735
imp 23336 89
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
all 23341
imp 23342 89
imp 23330 1718
imp 23344 89
imp 23345 89
all 23346
imp 23347 89
imp 6556 598
imp 23349 89
imp 23350 89
imp 23348 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
all 23357
imp 23358 89
imp 23359 1223
imp 23343 23360
imp 23299 23361
imp 23276 23362
all 23363
all 23364
all 23365
spec 23366 112 5365
spec 23272 17 23367
spec 23143 5 23368
spec 23015 1 23369
= 7275 1505
imp 23371 89
all 23372
imp 23373 89
= 465 466
imp 23375 89
all 23376
imp 23377 89
= 7638 5
imp 23379 89
all 23380
imp 23381 89
imp 23382 6921
imp 23378 23383
spec 6934 495 6935
spec 23384 1163 23385
mp 22883 23386 5365
spec 102 495 5365
mp 23374 23387 23388
mp 22161 23370 23389
mp 22184 23390 5365
mp 22228 23391 5365
mp 22241 23392 5365
intro 23393
intro 23394
intro 23395
intro 23396
gen 23397
gen 23398
gen 23399
gen 23400
mp 22888 5365 23401
spec 22879 240 23402
spec 22648 112 23403
spec 22508 5 23404
mp 22364 23405 5365
mp 22285 23406 5365
mp 20985 23407 5365
mp 21646 22259 23408
intro 23409
mp 21053 5365 5365
intro 23411
intro 23412
mp 21055 5365 23413
intro 23414
dne 23415
mp 21053 23410 23416
intro 23417
mp 21052 5365 5365
intro 23419
intro 23420
mp 21055 5365 23421
intro 23422
dne 23423
mp 21052 23418 23424
intro 23425
mp 21056 5365 5365
intro 23427
intro 23428
mp 21058 5365 23429
intro 23430
dne 23431
mp 21056 23426 23432
intro 23433
mp 20985 5365 5365
intro 23435
intro 23436
mp 21058 5365 23437
intro 23438
dne 23439
mp 20985 23434 23440
intro 23441
mp 21059 23442 5365
mp 7267 5365 23443
intro 23444
gen 23445
mp 21061 5365 23446
intro 23447
dne 23448
mp 7265 5365 23449
intro 23450
gen 23451
mp 21064 21645 23452
intro 23453
dne 23454
intro 23455
mp 20323 5365 5365
intro 23457
intro 23458
mp 20325 5365 23459
intro 23460
dne 23461
mp 20323 23456 23462
intro 23463
mp 20322 5365 5365
intro 23465
intro 23466
mp 20325 5365 23467
intro 23468
dne 23469
mp 20322 23464 23470
intro 23471
mp 20326 5365 5365
intro 23473
intro 23474
mp 20328 5365 23475
intro 23476
dne 23477
mp 20326 23472 23478
intro 23479
mp 20296 5365 5365
intro 23481
intro 23482
mp 20328 5365 23483
intro 23484
dne 23485
mp 20296 23480 23486
intro 23487
mp 20329 23488 5365
mp 7160 5365 23489
intro 23490
gen 23491
mp 20331 5365 23492
intro 23493
dne 23494
mp 7158 5365 23495
intro 23496
gen 23497
mp 20334 20943 23498
intro 23499
dne 23500
intro 23501
mp 3695 5365 5365
intro 23503
intro 23504
mp 19959 5365 23505
intro 23506
dne 23507
mp 3695 23502 23508
intro 23509
mp 19957 5365 5365
intro 23511
intro 23512
mp 19959 5365 23513
intro 23514
dne 23515
mp 19957 23510 23516
intro 23517
mp 19960 5365 5365
intro 23519
intro 23520
mp 19962 5365 23521
intro 23522
dne 23523
mp 19960 23518 23524
intro 23525
mp 19909 5365 5365
intro 23527
intro 23528
mp 19962 5365 23529
intro 23530
dne 23531
mp 19909 23526 23532
intro 23533
mp 19963 23534 5365
mp 6980 5365 23535
intro 23536
gen 23537
mp 19965 5365 23538
intro 23539
dne 23540
mp 6978 5365 23541
intro 23542
gen 23543
mp 19968 20259 23544
intro 23545
dne 23546
intro 23547
intro 23548
intro 23549
gen 23550
gen 23551
gen 23552
intro 23553
intro 23554
gen 23555
mp 19320 19898 23556
gen 23557
gen 23558
gen 23559
gen 23560
gen 23561
gen 23562
gen 23563
mp 2054 19248 23564
intro 23565
imp 3388 19533
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
imp 23571 89
all 23572
imp 23573 89
imp 23574 628
imp 23575 89
imp 23576 89
imp 336 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
all 23583
imp 23584 89
imp 3153 23585
all 23586
imp 23587 89
imp 8746 23588
imp 23589 89
imp 23590 89
imp 371 23591
imp 23592 89
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 19946 5637
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 7051 598
imp 23605 89
imp 23606 89
imp 23604 23607
imp 23608 89
imp 23609 89
all 23610
imp 23611 89
imp 23612 89
all 23613
imp 23614 89
= 112 8
imp 23616 89
imp 23615 23617
imp 23618 89
imp 23619 89
imp 23599 23620
imp 23621 89
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
all 23626
imp 23627 89
imp 3661 2006
imp 23629 89
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
imp 23636 628
imp 23637 89
imp 23638 89
imp 336 23639
imp 23640 89
imp 23641 89
all 23642
imp 23643 89
imp 23644 89
all 23645
imp 23646 89
imp 3441 23647
all 23648
imp 23649 89
imp 2738 23650
imp 23651 89
imp 23652 89
imp 371 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
imp 20034 5870
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
= 7 19911
imp 23667 89
all 23668
imp 23669 89
+ 19916 5
= 396 23671
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
imp 23670 23676
imp 23677 89
imp 23678 598
imp 23679 89
imp 23680 89
imp 23666 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 23689 19958
imp 23690 89
imp 23691 89
imp 23661 23692
imp 23693 89
imp 23694 89
all 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
= 169 10897
imp 23701 89
all 23702
imp 23703 89
+ 10902 17
= 127 23705
imp 23706 89
all 23707
imp 23708 89
imp 23709 89
imp 23704 23710
imp 23711 89
= 611 10789
imp 23713 89
all 23714
imp 23715 89
+ 10794 18
= 127 23717
imp 23718 89
all 23719
imp 23720 89
imp 23721 89
imp 23716 23722
imp 23723 89
imp 23724 89
imp 23689 23725
imp 23726 89
imp 23727 89
imp 23712 23728
imp 23729 89
imp 23730 89
all 23731
imp 23732 89
imp 23733 89
all 23734
= 239 238
imp 23736 89
all 23737
imp 23738 89
spec 1661 112 5365
spec 92 261 5365
mp 23739 23740 23741
imp 3923 3049
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 628
imp 23751 89
imp 23752 89
imp 336 23753
imp 23754 89
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
imp 3703 23761
all 23762
imp 23763 89
imp 2854 23764
imp 23765 89
imp 23766 89
imp 371 23767
imp 23768 89
imp 23769 89
all 23770
imp 23771 89
imp 23772 89
all 23773
imp 23774 89
imp 8902 191
imp 1288 6033
imp 23777 89
imp 23778 89
imp 8909 23779
imp 23780 89
imp 23781 89
all 23782
imp 23783 89
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
all 23788
imp 23789 89
imp 23790 89
all 23791
imp 23792 89
imp 8908 23793
imp 23794 89
imp 23776 23795
imp 23796 89
imp 23797 6102
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
= 7 19999
imp 23803 89
all 23804
imp 23805 89
+ 20004 5
= 421 23807
imp 23808 89
all 23809
imp 23810 89
imp 23811 89
imp 23806 23812
imp 23813 89
imp 23814 598
imp 23815 89
imp 23816 89
imp 23802 23817
imp 23818 89
imp 23819 89
all 23820
imp 23821 89
imp 23822 89
all 23823
imp 23824 89
imp 23825 20324
imp 23826 89
imp 23827 89
imp 23775 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 23833 89
all 23834
imp 23835 89
imp 4451 1955
imp 23837 89
imp 23838 89
all 23839
imp 23840 89
imp 23841 89
all 23842
imp 23843 89
imp 23844 628
imp 23845 89
imp 23846 89
imp 336 23847
imp 23848 89
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
imp 20263 23855
all 23856
imp 23857 89
imp 9523 23858
imp 23859 89
imp 23860 89
imp 371 23861
imp 23862 89
imp 23863 89
all 23864
imp 23865 89
imp 23866 89
all 23867
imp 23868 89
imp 7226 775
imp 7224 778
imp 23871 89
imp 23870 23872
imp 23873 89
imp 23874 89
imp 7220 23875
imp 23876 89
imp 23877 89
all 23878
imp 23879 89
* 659 421
s 23881
= 7 23882
imp 23883 89
all 23884
imp 23885 89
* 1 23882
+ 23887 5
= 495 23888
imp 23889 89
all 23890
imp 23891 89
imp 23892 89
imp 23886 23893
imp 23894 89
imp 23895 598
imp 23896 89
imp 23897 89
imp 23880 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
imp 23906 21054
imp 23907 89
imp 23908 89
imp 23869 23909
imp 23910 89
imp 23911 89
all 23912
imp 23913 89
imp 23914 89
all 23915
imp 23916 89
imp 2704 23764
imp 23918 89
imp 23919 89
imp 371 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
= 240 25
imp 23929 89
imp 23825 23930
imp 23931 89
imp 23932 89
imp 23928 23933
imp 23934 89
imp 23935 89
all 23936
imp 23937 89
spec 23915 5 5365
spec 23936 1 5365
= 240 364
imp 23941 89
all 23942
imp 23943 89
imp 23944 89
imp 362 23945
imp 23946 89
= 240 3376
imp 23948 89
all 23949
imp 23950 89
imp 23951 89
imp 3375 23952
imp 23953 89
= 419 620
imp 23955 89
all 23956
imp 23957 89
imp 23958 89
imp 618 23959
imp 23960 89
imp 23961 89
imp 23574 23962
imp 23963 89
imp 23964 89
imp 11881 23965
imp 23966 89
imp 23967 89
all 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
imp 3153 23973
all 23974
imp 23975 89
imp 23954 23976
imp 23977 89
imp 23978 89
imp 23947 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
spec 23659 112 5365
= 356 11024
imp 23986 89
all 23987
imp 23988 89
+ 11029 0
= 127 23990
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
imp 23989 23995
imp 23996 89
= 611 11478
imp 23998 89
all 23999
imp 24000 89
+ 11483 18
= 1005 24002
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 24001 24007
imp 24008 89
imp 24009 89
imp 1687 24010
imp 24011 89
imp 24012 89
imp 11870 24013
imp 24014 89
imp 24015 89
all 24016
imp 24017 89
imp 24018 89
all 24019
imp 24020 89
imp 1009 24021
all 24022
imp 24023 89
imp 23712 24024
imp 24025 89
imp 24026 89
imp 23997 24027
imp 24028 89
spec 23982 17 5365
mp 23997 5365 5365
mp 23712 5365 5365
* 612 1005
s 24033
= 611 24034
imp 24035 89
all 24036
imp 24037 89
* 1 24034
+ 24039 18
= 419 24040
imp 24041 89
all 24042
imp 24043 89
imp 24044 89
imp 24038 24045
imp 24046 89
imp 24047 89
imp 23574 24048
imp 24049 89
imp 24050 89
imp 12103 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
imp 24056 89
all 24057
imp 24058 89
imp 19972 24059
spec 24060 1 5365
imp 10720 186
imp 534 24062
spec 15757 538 15758
spec 24063 539 24064
mp 1009 24065 5365
mp 10712 24066 10742
mp 19269 24061 24067
intro 24068
gen 24069
mp 24023 24032 24070
intro 24071
mp 24026 24031 24072
intro 24073
mp 24029 24030 24074
intro 24075
mp 23984 23985 24076
intro 24077
mp 23661 5365 24078
mp 23689 5365 5365
= 3134 10818
imp 24081 89
all 24082
imp 24083 89
+ 10823 538
= 240 24085
imp 24086 89
all 24087
imp 24088 89
imp 24089 89
imp 24084 24090
imp 24091 89
imp 10843 9915
imp 24092 24093
* 11343 240
s 24095
= 169 24096
imp 24097 89
all 24098
imp 24099 89
* 1 24096
+ 24101 17
= 538 24102
imp 24103 89
all 24104
imp 24105 89
imp 24106 89
imp 24100 24107
imp 24108 89
= 7 24096
imp 24110 89
all 24111
imp 24112 89
+ 24101 5
= 538 24114
imp 24115 89
all 24116
imp 24117 89
imp 24118 89
imp 24113 24119
imp 24120 89
imp 24121 104
imp 24109 24122
all 24123
spec 11874 241 11895
spec 24124 127 24125
spec 24094 8 24126
mp 10802 24127 5365
mp 23724 24128 5365
mp 3695 24080 24129
intro 24130
mp 23691 24079 24131
intro 24132
mp 23694 23940 24133
intro 24134
mp 23938 23939 24135
intro 24136
intro 24137
mp 23724 5365 5365
intro 24139
intro 24140
mp 23726 5365 24141
intro 24142
dne 24143
mp 23724 24138 24144
intro 24145
intro 24080
intro 24147
mp 23726 5365 24148
intro 24149
dne 24150
mp 23689 24146 24151
intro 24152
mp 23727 5365 5365
intro 24154
intro 24155
mp 23729 5365 24156
intro 24157
dne 24158
mp 23727 24153 24159
intro 24160
intro 24032
intro 24162
mp 23729 5365 24163
intro 24164
dne 24165
mp 23712 24161 24166
intro 24167
mp 23730 24168 5365
mp 23917 5365 24169
intro 24170
gen 24171
mp 23732 5365 24172
intro 24173
dne 24174
mp 23836 5365 24175
intro 24176
gen 24177
mp 23735 23742 24178
intro 24179
dne 24180
intro 24181
mp 1662 5365 5365
intro 24183
intro 24184
mp 1664 5365 24185
intro 24186
dne 24187
mp 1662 24182 24188
intro 24189
mp 1664 5365 10947
intro 24191
dne 24192
mp 906 24190 24193
intro 24194
mp 1665 5365 5365
intro 24196
intro 24197
mp 1667 5365 24198
intro 24199
dne 24200
mp 1665 24195 24201
intro 24202
mp 371 5365 5365
intro 24204
intro 24205
mp 1667 5365 24206
intro 24207
dne 24208
mp 371 24203 24209
intro 24210
mp 1668 24211 5365
mp 23700 5365 24212
intro 24213
gen 24214
mp 1670 5365 24215
intro 24216
dne 24217
mp 23628 5365 24218
intro 24219
gen 24220
mp 1673 5365 24221
intro 24222
dne 24223
intro 24224
gen 24225
gen 24226
gen 24227
gen 24228
gen 24229
mp 1748 23566 24230
intro 24231
imp 3320 19533
imp 24233 89
imp 24234 89
all 24235
imp 24236 89
imp 24237 89
all 24238
imp 24239 89
imp 24240 628
imp 24241 89
imp 24242 89
imp 336 24243
imp 24244 89
imp 24245 89
all 24246
imp 24247 89
imp 24248 89
all 24249
imp 24250 89
imp 3153 24251
all 24252
imp 24253 89
imp 8746 24254
imp 24255 89
imp 24256 89
imp 371 24257
imp 24258 89
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 19946 5600
imp 24266 89
imp 24267 89
all 24268
imp 24269 89
imp 24270 23607
imp 24271 89
imp 24272 89
all 24273
imp 24274 89
imp 24275 89
all 24276
imp 24277 89
imp 24278 23617
imp 24279 89
imp 24280 89
imp 24265 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 3593 2006
imp 24290 89
imp 24291 89
all 24292
imp 24293 89
imp 24294 89
all 24295
imp 24296 89
imp 24297 628
imp 24298 89
imp 24299 89
imp 336 24300
imp 24301 89
imp 24302 89
all 24303
imp 24304 89
imp 24305 89
all 24306
imp 24307 89
imp 3441 24308
all 24309
imp 24310 89
imp 2738 24311
imp 24312 89
imp 24313 89
imp 371 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 24319 89
all 24320
imp 24321 89
imp 20034 5833
imp 24323 89
imp 24324 89
all 24325
imp 24326 89
imp 24327 23681
imp 24328 89
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
imp 24335 19958
imp 24336 89
imp 24337 89
imp 24322 24338
imp 24339 89
imp 24340 89
all 24341
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
imp 24335 23725
imp 24347 89
imp 24348 89
imp 23712 24349
imp 24350 89
imp 24351 89
all 24352
imp 24353 89
imp 24354 89
all 24355
spec 1349 112 5365
mp 23739 24357 23741
imp 3855 3049
imp 24359 89
imp 24360 89
all 24361
imp 24362 89
imp 24363 89
all 24364
imp 24365 89
imp 24366 628
imp 24367 89
imp 24368 89
imp 336 24369
imp 24370 89
imp 24371 89
all 24372
imp 24373 89
imp 24374 89
all 24375
imp 24376 89
imp 3703 24377
all 24378
imp 24379 89
imp 2854 24380
imp 24381 89
imp 24382 89
imp 371 24383
imp 24384 89
imp 24385 89
all 24386
imp 24387 89
imp 24388 89
all 24389
imp 24390 89
imp 23797 6065
imp 24392 89
imp 24393 89
all 24394
imp 24395 89
imp 24396 23817
imp 24397 89
imp 24398 89
all 24399
imp 24400 89
imp 24401 89
all 24402
imp 24403 89
imp 24404 20324
imp 24405 89
imp 24406 89
imp 24391 24407
imp 24408 89
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 4395 1955
imp 24416 89
imp 24417 89
all 24418
imp 24419 89
imp 24420 89
all 24421
imp 24422 89
imp 24423 628
imp 24424 89
imp 24425 89
imp 336 24426
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
imp 24431 89
all 24432
imp 24433 89
imp 20263 24434
all 24435
imp 24436 89
imp 9523 24437
imp 24438 89
imp 24439 89
imp 371 24440
imp 24441 89
imp 24442 89
all 24443
imp 24444 89
imp 24445 89
all 24446
imp 24447 89
imp 7236 23898
imp 24449 89
imp 24450 89
all 24451
imp 24452 89
imp 24453 89
all 24454
imp 24455 89
imp 24456 21054
imp 24457 89
imp 24458 89
imp 24448 24459
imp 24460 89
imp 24461 89
all 24462
imp 24463 89
imp 24464 89
all 24465
imp 24466 89
imp 2704 24380
imp 24468 89
imp 24469 89
imp 371 24470
imp 24471 89
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
all 24476
imp 24477 89
imp 24404 23930
imp 24479 89
imp 24480 89
imp 24478 24481
imp 24482 89
imp 24483 89
all 24484
imp 24485 89
spec 24465 5 5365
spec 24484 1 5365
imp 24240 23962
imp 24489 89
imp 24490 89
imp 11881 24491
imp 24492 89
imp 24493 89
all 24494
imp 24495 89
imp 24496 89
all 24497
imp 24498 89
imp 3153 24499
all 24500
imp 24501 89
imp 23954 24502
imp 24503 89
imp 24504 89
imp 23947 24505
imp 24506 89
imp 24507 89
all 24508
imp 24509 89
spec 24320 112 5365
imp 1458 24010
imp 24512 89
imp 24513 89
imp 11870 24514
imp 24515 89
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
all 24520
imp 24521 89
imp 1009 24522
all 24523
imp 24524 89
imp 23712 24525
imp 24526 89
imp 24527 89
imp 23997 24528
imp 24529 89
spec 24508 17 5365
imp 24240 24048
imp 24532 89
imp 24533 89
imp 12103 24534
imp 24535 89
imp 24536 89
all 24537
imp 24538 89
imp 24539 89
all 24540
imp 24541 89
imp 19972 24542
spec 24543 1 5365
mp 19269 24544 24067
intro 24545
gen 24546
mp 24524 24032 24547
intro 24548
mp 24527 24031 24549
intro 24550
mp 24530 24531 24551
intro 24552
mp 24510 24511 24553
intro 24554
mp 24322 5365 24555
mp 24335 5365 5365
mp 3695 24557 24129
intro 24558
mp 24337 24556 24559
intro 24560
mp 24340 24488 24561
intro 24562
mp 24486 24487 24563
intro 24564
intro 24565
mp 24347 5365 24141
intro 24567
dne 24568
mp 23724 24566 24569
intro 24570
intro 24557
intro 24572
mp 24347 5365 24573
intro 24574
dne 24575
mp 24335 24571 24576
intro 24577
mp 24348 5365 5365
intro 24579
intro 24580
mp 24350 5365 24581
intro 24582
dne 24583
mp 24348 24578 24584
intro 24585
mp 24350 5365 24163
intro 24587
dne 24588
mp 23712 24586 24589
intro 24590
mp 24351 24591 5365
mp 24467 5365 24592
intro 24593
gen 24594
mp 24353 5365 24595
intro 24596
dne 24597
mp 24415 5365 24598
intro 24599
gen 24600
mp 24356 24358 24601
intro 24602
dne 24603
intro 24604
mp 1350 5365 5365
intro 24606
intro 24607
mp 1352 5365 24608
intro 24609
dne 24610
mp 1350 24605 24611
intro 24612
mp 1352 5365 10947
intro 24614
dne 24615
mp 906 24613 24616
intro 24617
mp 1353 5365 5365
intro 24619
intro 24620
mp 1355 5365 24621
intro 24622
dne 24623
mp 1353 24618 24624
intro 24625
mp 1355 5365 24206
intro 24627
dne 24628
mp 371 24626 24629
intro 24630
mp 1356 24631 5365
mp 24346 5365 24632
intro 24633
gen 24634
mp 1358 5365 24635
intro 24636
dne 24637
mp 24289 5365 24638
intro 24639
gen 24640
mp 1361 5365 24641
intro 24642
dne 24643
intro 24644
gen 24645
gen 24646
gen 24647
gen 24648
gen 24649
mp 1636 24232 24650
intro 24651
imp 8746 3224
imp 24653 89
imp 24654 89
imp 371 24655
imp 24656 89
imp 24657 89
all 24658
imp 24659 89
imp 24660 89
all 24661
imp 24662 89
= 169 7038
imp 24664 89
all 24665
imp 24666 89
+ 7043 17
= 389 24668
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
imp 24667 24673
imp 24674 89
imp 1580 598
imp 24676 89
imp 24677 89
imp 24675 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
imp 24686 23617
imp 24687 89
imp 24688 89
imp 24663 24689
imp 24690 89
imp 24691 89
all 24692
imp 24693 89
imp 24694 89
all 24695
imp 24696 89
imp 19968 89
imp 19957 23725
imp 24699 89
imp 24700 89
imp 23712 24701
imp 24702 89
imp 24703 89
all 24704
imp 24705 89
imp 24706 89
all 24707
spec 979 112 5365
mp 23739 24709 23741
imp 20045 20324
imp 24711 89
imp 24712 89
imp 19997 24713
imp 24714 89
imp 24715 89
all 24716
imp 24717 89
imp 24718 89
all 24719
imp 24720 89
imp 20263 4308
all 24722
imp 24723 89
imp 9523 24724
imp 24725 89
imp 24726 89
imp 371 24727
imp 24728 89
imp 24729 89
all 24730
imp 24731 89
imp 24732 89
all 24733
imp 24734 89
= 169 23882
imp 24736 89
all 24737
imp 24738 89
+ 23887 17
= 495 24740
imp 24741 89
all 24742
imp 24743 89
imp 24744 89
imp 24739 24745
imp 24746 89
imp 23797 598
imp 24748 89
imp 24749 89
imp 24747 24750
imp 24751 89
imp 24752 89
all 24753
imp 24754 89
imp 24755 89
all 24756
imp 24757 89
imp 24758 21054
imp 24759 89
imp 24760 89
imp 24735 24761
imp 24762 89
imp 24763 89
all 24764
imp 24765 89
imp 24766 89
all 24767
imp 24768 89
imp 20045 23930
imp 24770 89
imp 24771 89
imp 3782 24772
imp 24773 89
imp 24774 89
all 24775
imp 24776 89
spec 24767 5 5365
spec 24775 1 5365
imp 3210 23962
imp 24780 89
imp 24781 89
imp 11881 24782
imp 24783 89
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
imp 3153 24790
all 24791
imp 24792 89
imp 23954 24793
imp 24794 89
imp 24795 89
imp 23947 24796
imp 24797 89
imp 24798 89
all 24799
imp 24800 89
spec 19907 112 5365
imp 1103 24010
imp 24803 89
imp 24804 89
imp 11870 24805
imp 24806 89
imp 24807 89
all 24808
imp 24809 89
imp 24810 89
all 24811
imp 24812 89
imp 1009 24813
all 24814
imp 24815 89
imp 23712 24816
imp 24817 89
imp 24818 89
imp 23997 24819
imp 24820 89
spec 24799 17 5365
imp 3210 24048
imp 24823 89
imp 24824 89
imp 12103 24825
imp 24826 89
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
all 24831
imp 24832 89
imp 19972 24833
spec 24834 1 5365
mp 19269 24835 24067
intro 24836
gen 24837
mp 24815 24032 24838
intro 24839
mp 24818 24031 24840
intro 24841
mp 24821 24822 24842
intro 24843
mp 24801 24802 24844
intro 24845
mp 19909 5365 24846
mp 3695 23511 24129
intro 24848
mp 19960 24847 24849
intro 24850
mp 19963 24779 24851
intro 24852
mp 24777 24778 24853
intro 24854
intro 24855
mp 24699 5365 24141
intro 24857
dne 24858
mp 23724 24856 24859
intro 24860
mp 24699 5365 23513
intro 24862
dne 24863
mp 19957 24861 24864
intro 24865
mp 24700 5365 5365
intro 24867
intro 24868
mp 24702 5365 24869
intro 24870
dne 24871
mp 24700 24866 24872
intro 24873
mp 24702 5365 24163
intro 24875
dne 24876
mp 23712 24874 24877
intro 24878
mp 24703 24879 5365
mp 24769 5365 24880
intro 24881
gen 24882
mp 24705 5365 24883
intro 24884
dne 24885
mp 24721 5365 24886
intro 24887
gen 24888
mp 24708 24710 24889
intro 24890
dne 24891
intro 24892
mp 980 5365 5365
intro 24894
intro 24895
mp 982 5365 24896
intro 24897
dne 24898
mp 980 24893 24899
intro 24900
mp 982 5365 10947
intro 24902
dne 24903
mp 906 24901 24904
intro 24905
mp 983 5365 5365
intro 24907
intro 24908
mp 985 5365 24909
intro 24910
dne 24911
mp 983 24906 24912
intro 24913
mp 985 5365 24206
intro 24915
dne 24916
mp 371 24914 24917
intro 24918
mp 986 24919 5365
mp 24698 5365 24920
intro 24921
gen 24922
mp 988 5365 24923
intro 24924
dne 24925
mp 24697 5365 24926
intro 24927
gen 24928
mp 991 5365 24929
intro 24930
dne 24931
intro 24932
gen 24933
gen 24934
gen 24935
gen 24936
gen 24937
mp 1241 24652 24938
intro 24939
spec 11022 0 11075
mp 384 24941 5365
mp 371 24942 5365
intro 24943
mp 873 5365 5365
intro 24945
intro 24946
mp 875 5365 24947
intro 24948
dne 24949
mp 873 24944 24950
intro 24951
mp 875 5365 11082
intro 24953
dne 24954
mp 384 24952 24955
intro 24956
mp 876 5365 5365
intro 24958
intro 24959
mp 878 5365 24960
intro 24961
dne 24962
mp 876 24957 24963
intro 24964
mp 878 5365 24206
intro 24966
dne 24967
mp 371 24965 24968
intro 24969
mp 879 24970 5365
mp 778 5365 24971
intro 24972
gen 24973
mp 881 5365 24974
intro 24975
dne 24976
mp 2801 5365 24977
intro 24978
gen 24979
mp 884 5365 24980
intro 24981
dne 24982
intro 24983
gen 24984
gen 24985
gen 24986
gen 24987
mp 890 24940 24988
intro 24989
mp 824 5365 5365
intro 24991
intro 24992
mp 826 5365 24993
intro 24994
dne 24995
mp 824 24944 24996
intro 24997
mp 826 5365 11082
intro 24999
dne 25000
mp 384 24998 25001
intro 25002
mp 827 5365 5365
intro 25004
intro 25005
mp 829 5365 25006
intro 25007
dne 25008
mp 827 25003 25009
intro 25010
mp 829 5365 24206
intro 25012
dne 25013
mp 371 25011 25014
intro 25015
mp 830 25016 5365
mp 778 5365 25017
intro 25018
gen 25019
mp 832 5365 25020
intro 25021
dne 25022
mp 2801 5365 25023
intro 25024
gen 25025
mp 835 5365 25026
intro 25027
dne 25028
intro 25029
gen 25030
gen 25031
gen 25032
gen 25033
mp 841 24990 25034
intro 25035
mp 641 5365 5365
intro 25037
intro 25038
mp 643 5365 25039
intro 25040
dne 25041
mp 641 24944 25042
intro 25043
mp 643 5365 11082
intro 25045
dne 25046
mp 384 25044 25047
intro 25048
mp 644 5365 5365
intro 25050
intro 25051
mp 646 5365 25052
intro 25053
dne 25054
mp 644 25049 25055
intro 25056
mp 646 5365 24206
intro 25058
dne 25059
mp 371 25057 25060
intro 25061
mp 647 25062 5365
mp 778 5365 25063
intro 25064
gen 25065
mp 649 5365 25066
intro 25067
dne 25068
mp 2801 5365 25069
intro 25070
gen 25071
mp 652 5365 25072
intro 25073
dne 25074
intro 25075
gen 25076
gen 25077
gen 25078
gen 25079
mp 658 25036 25080
intro 25081
+ 2280 17
= 25083 240
imp 25084 89
all 25085
imp 25086 89
imp 25087 89
imp 327 25088
imp 25089 89
+ 13705 112
= 25091 538
imp 25092 89
all 25093
imp 25094 89
imp 25095 89
imp 13518 25096
imp 25097 89
= 7 12874
imp 25099 89
all 25100
imp 25101 89
+ 13705 5
= 25103 538
imp 25104 89
all 25105
imp 25106 89
imp 25107 89
imp 25102 25108
imp 25109 89
imp 25110 775
imp 25098 25111
+ 13717 17
= 25113 1005
imp 25114 89
all 25115
imp 25116 89
imp 25117 89
imp 12913 25118
imp 25119 89
= 7 12909
imp 25121 89
all 25122
imp 25123 89
+ 13717 5
= 25125 1005
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
imp 25124 25130
imp 25131 89
imp 25132 104
imp 25120 25133
all 25134
= 267 419
imp 25136 89
all 25137
imp 25138 89
imp 25139 89
imp 265 25140
imp 25141 89
= 279 419
imp 25143 89
all 25144
imp 25145 89
imp 25146 89
imp 278 25147
imp 25148 89
imp 25149 104
imp 25142 25150
all 25151
all 25152
spec 291 127 5365
spec 25153 293 25154
spec 25135 5 25155
spec 25112 1 25156
+ 12879 5
= 538 25158
imp 25159 89
all 25160
imp 25161 89
imp 25162 89
imp 25102 25163
imp 25164 89
imp 25165 25110
+ 13739 5
= 25167 1005
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
imp 2327 25172
imp 25173 89
imp 2336 25174
all 25175
= 419 300
imp 25177 89
all 25178
imp 25179 89
imp 25180 89
imp 298 25181
imp 25182 89
= 309 419
imp 25184 89
all 25185
imp 25186 89
imp 25187 89
imp 298 25188
imp 25189 89
imp 25183 25190
all 25191
all 25192
spec 320 127 5365
spec 25193 112 25194
spec 25176 17 25195
spec 25166 5 25196
mp 336 25197 5365
mp 25090 25157 25198
spec 25166 1 25196
mp 348 25200 5365
mp 18286 25199 25201
intro 25202
intro 25203
gen 25204
gen 25205
gen 25206
gen 25207
gen 25208
mp 355 25082 25209
intro 25210
mp 306 5365 18336
intro 25212
dne 25213
mp 298 5365 25214
spec 25085 1 5365
= 18348 1
subst 25217 300 127 13455 18355
mp 310 25216 25218
intro 25219
mp 25087 5365 25220
intro 25221
gen 25222
mp 303 13448 25223
intro 25224
dne 25225
mp 313 25215 25226
intro 25227
intro 25228
gen 25229
gen 25230
gen 25231
gen 25232
mp 321 25211 25233
intro 25234
imp 251 89
all 25236
= 247 18494
= 9981 12579
imp 25239 8549
spec 9990 17 9991
spec 25240 246 25241
+ 10349 127
= 25243 1
+ 10337 112
+ 10349 112
= 25245 25246
imp 2125 775
imp 121 25248
spec 214 5 5365
spec 25249 1 25250
= 372 241
imp 25252 89
all 25253
imp 25254 89
= 239 539
imp 25256 89
all 25257
imp 25258 89
+ 2579 112
= 25260 538
+ 10337 127
= 25262 538
imp 25263 204
imp 25261 25264
imp 25259 25265
= 465 1144
imp 25267 89
all 25268
imp 25269 89
+ 540 127
= 25271 1005
* 539 1
+ 25273 240
= 25274 1005
imp 25275 204
imp 25272 25276
imp 25270 25277
all 25278
= 3134 1484
imp 25280 89
all 25281
imp 25282 89
+ 3135 240
= 25284 419
* 1144 1
+ 25286 17
= 25287 419
imp 25288 204
imp 25285 25289
imp 25283 25290
all 25291
all 25292
= 239 407
imp 25294 89
all 25295
imp 25296 89
+ 2724 112
= 25298 406
* 1484 1
+ 25300 17
= 25301 406
imp 25302 204
imp 25299 25303
imp 25297 25304
all 25305
all 25306
all 25307
= 247 389
= 250 389
imp 25310 204
imp 25309 25311
imp 245 25312
all 25313
all 25314
all 25315
all 25316
spec 259 240 5365
spec 25317 127 25318
spec 25308 17 25319
spec 25293 112 25320
spec 25279 1 25321
spec 25266 5 25322
mp 25255 25323 5365
mp 251 25324 5365
mp 248 25325 5365
mp 108 25251 25326
= 465 539
imp 25328 89
all 25329
imp 25330 89
= 25243 538
= 25245 538
imp 25333 2125
imp 25332 25334
imp 25331 25335
= 3134 1144
imp 25337 89
all 25338
imp 25339 89
+ 540 240
= 25341 1005
+ 25273 127
= 25343 1005
imp 25344 204
imp 25342 25345
imp 25340 25346
all 25347
= 1145 1484
imp 25349 89
all 25350
imp 25351 89
+ 3135 538
= 25353 419
imp 25354 25289
imp 25352 25355
all 25356
all 25357
spec 25308 112 25319
spec 25358 17 25359
spec 25348 5 25360
spec 25336 1 25361
mp 245 25362 5365
mp 248 25363 5365
mp 251 25364 5365
mp 204 25327 25365
subst 10462 5 1 25366 10464
subst 7430 1 5 25367 7436
refl 18494
law 25369
subst 25247 5 1 25368 25370
= 1 25260
refl 250
law 25373
subst 25372 250 240 5365 25374
subst 9828 250 18494 25371 25375
subst 25244 240 18494 25376 5365
mp 25238 25242 25377
mp 8548 5365 25378
intro 25379
gen 25380
mp 25237 5365 25381
intro 25382
dne 25383
mp 37 5365 25384
intro 25385
gen 25386
mp 270 5365 25387
intro 25388
dne 25389
intro 25390
mp 283 5365 5365
intro 25392
intro 25393
mp 285 5365 25394
intro 25395
dne 25396
mp 283 25391 25397
intro 25398
mp 285 5365 18574
intro 25400
dne 25401
mp 278 25399 25402
intro 25403
mp 286 25404 5365
intro 25405
mp 271 5365 5365
intro 25407
intro 25408
mp 273 5365 25409
intro 25410
dne 25411
mp 271 25406 25412
intro 25413
mp 265 5365 5365
intro 25415
intro 25416
mp 273 5365 25417
intro 25418
dne 25419
mp 265 25414 25420
intro 25421
mp 274 25422 5365
intro 25423
intro 25424
gen 25425
gen 25426
gen 25427
gen 25428
mp 292 25235 25429
intro 25430
s 25243
+ 25432 1
= 25433 25243
imp 25434 89
all 25435
imp 25436 89
spec 181 247 5365
+ 25260 1
= 25439 25243
imp 25440 89
all 25441
imp 25442 89
= 25433 25260
imp 25444 89
all 25445
imp 25446 89
+ 10896 240
s 25448
+ 25449 1
* 539 17
+ 25451 127
= 25450 25452
imp 25453 89
all 25454
imp 25455 89
+ 25452 1
= 25457 5
imp 25458 89
all 25459
imp 25460 89
= 25450 5
imp 25462 89
all 25463
imp 25464 89
imp 25461 25465
imp 25456 25466
* 1144 127
+ 25468 538
s 25469
+ 25470 1
= 25471 17
imp 25472 89
all 25473
imp 25474 89
= 25471 5
imp 25476 89
all 25477
imp 25478 89
imp 108 25479
imp 25475 25480
all 25481
s 247
spec 125 25483 5365
spec 25482 250 25484
spec 25467 247 25485
+ 10349 241
+ 25487 1
= 25488 25260
imp 25489 89
all 25490
imp 25491 89
= 25433 25487
imp 25493 89
all 25494
imp 25495 89
+ 10896 539
= 25450 25497
imp 25498 89
all 25499
imp 25500 89
+ 25497 1
= 25502 5
imp 25503 89
all 25504
imp 25505 89
imp 25506 25465
imp 25501 25507
spec 25482 18530 25484
spec 25508 250 25509
+ 10349 238
+ 25511 1
= 25512 25487
imp 25513 89
all 25514
imp 25515 89
= 25433 25511
imp 25517 89
all 25518
imp 25519 89
+ 10896 241
= 25450 25521
imp 25522 89
all 25523
imp 25524 89
+ 25521 1
= 25526 5
imp 25527 89
all 25528
imp 25529 89
imp 25530 25465
imp 25525 25531
+ 246 261
spec 25482 25533 25484
spec 25532 18530 25534
= 25483 25533
= 25432 1
imp 25537 25465
spec 110 25483 5365
spec 25538 25533 25539
= 1 25511
addS 246 112
law 25542
refl 25533
law 25544
subst 25541 25533 25483 25543 25545
mp 25536 25540 25546
mp 25520 25535 25547
+ 10349 1
= 25549 10349
imp 25550 89
all 25551
imp 25552 89
+ 10896 1
= 25554 10896
imp 25555 89
all 25556
imp 25557 89
+ 10896 5
= 25526 25559
imp 25560 89
all 25561
imp 25562 89
imp 6921 25563
imp 25558 25564
+ 25468 1
= 25566 25468
imp 25567 89
all 25568
imp 25569 89
+ 25468 17
+ 25571 1
+ 25468 5
= 25572 25573
imp 25574 89
all 25575
imp 25576 89
imp 108 25577
imp 25570 25578
all 25579
+ 11899 1
= 25581 112
imp 25582 89
all 25583
imp 25584 89
+ 11899 17
+ 25586 1
= 25587 135
imp 25588 89
all 25589
imp 25590 89
imp 108 25591
imp 25585 25592
all 25593
all 25594
spec 144 246 5365
spec 25595 246 25596
spec 25580 261 25597
spec 25565 238 25598
spec 92 246 5365
mp 25553 25599 25600
mp 245 25601 5365
mp 25516 25548 25602
mp 25496 25510 25603
+ 2579 1
= 25605 25260
imp 25606 89
all 25607
imp 25608 89
= 25488 2579
imp 25610 89
all 25611
imp 25612 89
= 25502 25451
imp 25614 89
all 25615
imp 25616 89
+ 25451 1
= 25618 5
imp 25619 89
all 25620
imp 25621 89
imp 25622 25506
imp 25617 25623
+ 25468 1144
+ 25625 1
= 25626 17
imp 25627 89
all 25628
imp 25629 89
= 25626 5
imp 25631 89
all 25632
imp 25633 89
imp 108 25634
imp 25630 25635
all 25636
spec 125 18530 5365
spec 25637 249 25638
spec 25624 250 25639
* 241 168
+ 25641 1
= 25642 2579
imp 25643 89
all 25644
imp 25645 89
= 25488 25641
imp 25647 89
all 25648
imp 25649 89
* 539 261
= 25502 25651
imp 25652 89
all 25653
imp 25654 89
+ 25651 1
= 25656 5
imp 25657 89
all 25658
imp 25659 89
imp 25660 25506
imp 25655 25661
spec 25637 18526 25638
spec 25662 249 25663
= 18530 18526
= 25487 1
imp 25666 25506
spec 110 18530 5365
spec 25667 18526 25668
= 1 25641
mulS 238 5
law 25671
refl 18526
law 25673
subst 25670 18526 18530 25672 25674
mp 25665 25669 25675
mp 25650 25664 25676
= 25656 540
imp 25678 89
all 25679
imp 25680 89
imp 10724 25681
imp 10895 25682
= 1145 1144
imp 25684 89
all 25685
imp 25686 89
* 1144 17
+ 25688 1
= 25689 3135
imp 25690 89
all 25691
imp 25692 89
imp 108 25693
imp 25687 25694
all 25695
= 1485 112
imp 25697 89
all 25698
imp 25699 89
* 1484 17
+ 25701 1
= 25702 148
imp 25703 89
all 25704
imp 25705 89
imp 108 25706
imp 25700 25707
all 25708
all 25709
spec 157 238 5365
spec 25710 238 25711
spec 25696 6 25712
spec 25683 1 25713
mp 10891 25714 10930
mp 186 25715 5365
mp 25646 25677 25716
mp 25613 25640 25717
= 250 250
spec 25607 17 5365
mp 25719 25720 25374
intro 25721
mp 25609 25718 25722
mp 25492 25604 25723
mp 25447 25486 25724
= 250 247
= 25260 1
imp 25727 25461
spec 110 250 5365
spec 25728 247 25729
= 1 25243
refl 247
law 25732
subst 25731 247 240 5365 25733
subst 25727 240 247 25734 5365
mp 25726 25730 25735
mp 25443 25725 25736
mp 25437 25438 25737
intro 25738
mp 186 25739 19240
intro 25740
dne 25741
intro 25742
intro 25743
intro 25744
gen 25745
gen 25746
gen 25747
gen 25748
gen 25749
gen 25750
mp 260 25431 25751
intro 25752
imp 7430 89
spec 209 5 15988
imp 2133 2125
spec 206 5 5365
spec 25756 1 25757
mp 200 25758 5365
mp 204 25755 25759
spec 18843 1 18844
subst 7430 1 5 5365 7436
mp 104 25761 25762
mp 108 5365 25763
intro 25764
mp 25754 25760 25765
intro 25766
gen 25767
gen 25768
mp 237 25753 25769
intro 25770
imp 117 89
= 221 220
* 112 193
= 220 25774
= 17 112
imp 25775 25776
imp 2806 25777
= 25774 221
imp 25779 7011
imp 13600 25780
all 25781
spec 226 5 5365
spec 25782 17 25783
spec 25778 1 25784
imp 18671 2193
spec 206 17 5365
spec 25786 5 25787
mp 25772 25788 5365
mp 2204 25785 25789
* 112 6
= 1 25791
refl 220
law 25793
subst 25792 220 221 5365 25794
mp 25773 25790 25795
subst 10462 5 17 25796 10464
mp 37 5365 25797
intro 25798
= 25774 220
imp 25800 8548
imp 132 25801
* 127 193
= 25803 221
= 127 5
imp 25804 25805
imp 12569 25806
all 25807
spec 226 17 5365
spec 25808 5 25809
spec 25802 1 25810
mp 117 25811 5365
mp 222 25812 5365
mp 37 5365 25813
intro 25814
mp 25772 25799 25815
intro 25816
dne 25817
intro 25818
gen 25819
gen 25820
gen 25821
mp 230 25771 25822
intro 25823
= 17934 0
= 127 128
= 1 14313
refl 15140
law 25828
subst 25827 15140 112 15144 25829
subst 25826 0 1 18252 25830
subst 8192 113 17 5365 25831
intro 25832
= 18532 0
= 14803 0
imp 25835 191
spec 218 64 5365
spec 25836 1 25837
+ 7439 5
= 25839 1
= 1 18680
mulS 1 5
law 25842
refl 17934
law 25844
subst 25841 17934 18532 25843 25845
subst 25840 17934 0 5365 25846
mp 25834 25838 25847
mp 191 25833 25848
intro 25849
+ 25791 17934
+ 25791 0
= 25851 25852
+ 1 18680
= 25854 16740
= 18680 0
imp 25855 25856
+ 1 18685
= 25858 13
= 18685 5
imp 25859 25860
all 25861
spec 46 17934 5365
spec 25862 0 25863
spec 25857 25791 25864
* 127 168
+ 25866 18680
= 25867 1
* 113 6
* 12396 168
= 25870 1
* 17 6
* 112 168
= 25873 1
+ 25866 0
= 1 25875
add0 25791
law 25877
refl 25852
law 25879
subst 25876 25852 25791 25878 25880
= 1 25866
refl 25791
law 25883
subst 25882 25791 25872 5365 25884
subst 25874 25791 25852 25881 25885
* 1 168
= 25870 25887
refl 25869
law 25889
subst 25888 113 17 5365 25890
subst 25871 25872 25852 25886 25891
+ 14762 112
+ 64 25893
+ 1 25894
= 1 25870
* 12579 14295
+ 5 127
* 25898 16687
= 25899 1
+ 1 64
+ 25901 25893
+ 16967 1
+ 5 14803
= 25903 25904
spec 22 64 14077
spec 25905 25893 25906
* 1 14295
* 112 14295
+ 25908 25909
* 5 16687
* 127 16687
+ 25911 25912
= 25913 1
+ 25901 25909
+ 16967 25912
= 25916 25903
= 25912 1
+ 112 14762
spec 14532 14762 14533
+ 14974 148
* 127 51
+ 25922 146
= 25923 1
+ 112 148
+ 127 146
= 25926 128
refl 25925
law 25928
subst 25927 148 14762 15517 25929
= 25923 17277
spec 53 112 5365
refl 25921
law 25933
subst 25931 14974 112 25932 25934
subst 25924 25925 25919 25930 25935
* 127 356
+ 25922 14635
= 25937 25938
spec 17045 51 17046
spec 25939 5 25940
subst 25918 25921 25919 25936 25941
subst 25918 25919 25893 25920 25942
refl 25915
law 25944
subst 25917 25909 25893 25943 25945
+ 1 25912
= 25913 25947
= 25911 1
+ 52 64
+ 14128 7439
+ 1 7439
= 25951 25952
refl 25950
law 25954
subst 25953 52 1 14190 25955
spec 14197 5 14198
subst 25949 25950 25901 25956 25957
refl 25910
law 25959
subst 25948 25908 25901 25958 25960
subst 25914 25915 25902 25946 25961
* 25898 1
+ 59 14635
= 25963 25964
spec 79 112 14208
spec 25965 14295 25966
subst 25900 25910 25902 25962 25967
subst 25900 25902 25895 25907 25968
* 12579 6
* 25898 168
= 25971 25963
refl 25970
law 25973
subst 25972 6 14295 16724 25974
spec 14532 1 14533
subst 25888 113 12579 25976 25890
subst 25871 25970 25897 25975 25977
subst 25871 25897 25895 25969 25978
subst 25896 25869 25895 25979 25890
+ 25893 25901
+ 14785 127
+ 25982 16967
= 25983 1
+ 64 112
+ 1 25985
+ 14762 25986
+ 7439 127
+ 5 25988
+ 14785 25989
= 25990 1
+ 14762 25985
+ 1 25992
+ 14785 25988
+ 5 25994
= 25995 8
+ 14785 14803
+ 7439 16138
= 25997 25998
spec 17169 64 17170
spec 25999 112 26000
refl 25993
law 26002
subst 25996 25992 25894 26001 26003
spec 17169 1 17170
spec 16140 25985 26005
subst 25991 25993 25895 26004 26006
+ 112 25901
+ 14762 26008
+ 127 16967
+ 14785 26010
= 26011 16138
= 26010 1
+ 112 64
+ 1 26014
+ 127 7439
+ 5 26016
= 26017 8
spec 14532 64 14533
refl 26015
law 26020
subst 26018 26014 25985 26019 26021
spec 14554 64 14555
subst 26013 26015 25986 26022 26023
refl 26009
law 26025
subst 26012 26008 25986 26024 26026
+ 25982 1
+ 14785 128
= 26028 26029
+ 14900 5
+ 26031 1
= 26032 17165
all 26033
spec 23 14762 5365
spec 26034 112 26035
spec 26030 25901 26036
subst 25984 26009 25987 26027 26037
subst 25984 25987 25895 26007 26038
+ 25893 17934
+ 25982 18680
= 26041 26028
= 18680 1
= 18680 59
subst 26044 6 14295 16724 25845
subst 26043 25908 25901 25958 26045
refl 26040
law 26047
subst 26042 17934 25901 26046 26048
= 25867 25854
= 25866 1
= 25866 14635
subst 26052 6 14295 16724 25884
subst 26051 25909 25893 25943 26053
refl 25851
law 26055
subst 26050 25791 25893 26054 26056
subst 25868 26040 25981 26049 26057
subst 25868 25981 25895 26039 26058
subst 25868 25895 25869 25980 26059
subst 25868 25869 25852 25892 26060
mp 25853 25865 26061
mp 25825 25850 26062
mp 8548 5365 26063
intro 26064
gen 26065
mp 116 5365 26066
intro 26067
dne 26068
intro 26069
intro 26070
gen 26071
gen 26072
gen 26073
mp 227 25824 26074
intro 26075
+ 5 193
= 26077 0
= 193 0
imp 26078 26079
imp 217 26080
all 26081
= 16740 0
= 0 0
imp 26083 26084
ind 217
intro 7412
mp 26085 26086 26087
= 9 0
nz 8
law 26090
= 610 1
+ 17 6
= 1 26093
addS 5 1
law 26095
refl 26077
law 26097
subst 26094 26077 9 26096 26098
subst 26092 26077 0 5365 26099
mp 26089 26091 26100
intro 26101
dne 26102
intro 26103
intro 26104
gen 26105
mp 26082 26088 26106
gen 26107
mp 219 26076 26108
intro 26109
spec 10737 1 10738
spec 15756 5 26111
spec 11720 1 11721
mp 108 26113 5365
mp 187 26114 5365
mp 186 26112 26115
mp 204 26116 5365
mp 12811 12812 26117
intro 26118
dne 26119
intro 26120
intro 26121
gen 26122
gen 26123
mp 215 26110 26124
intro 26125
mp 192 18249 5365
spec 2798 1 5365
+ 238 5
= 26129 1
= 1 133
refl 135
law 26132
subst 26131 135 17 5365 26133
subst 7431 17 135 26134 7433
= 26129 128
+ 51 12579
+ 112 193
+ 127 6
= 1 26139
= 26139 1
+ 112 356
+ 127 14295
= 26143 1
+ 51 113
+ 51 12396
= 26146 356
refl 26145
law 26148
subst 26147 113 12579 25976 26149
+ 127 356
+ 51 128
= 26151 26152
spec 14544 51 14545
spec 26153 1 26154
subst 26144 26145 26137 26150 26155
= 26139 128
refl 26138
law 26158
subst 26157 193 356 16754 26159
subst 26141 26142 26137 26156 26160
subst 26140 26138 26137 26161 26159
+ 14929 1
+ 14277 5
= 26164 1
+ 14277 1
= 26166 26152
spec 16153 112 16154
spec 26167 1 26168
subst 26165 26145 26137 26150 26169
= 26129 13
refl 372
law 26172
subst 26171 261 14929 15154 26173
subst 26130 26163 26137 26170 26174
subst 26130 26137 26138 26162 26175
subst 26136 193 5 17488 26176
subst 26130 135 17 26135 26177
mp 2763 26128 26178
intro 26179
mp 2800 5365 26180
intro 26181
gen 26182
mp 196 26127 26183
intro 26184
dne 26185
mp 2766 5365 26186
intro 26187
= 112 113
= 1 15140
refl 16710
law 26191
subst 26190 16710 17 17115 26192
subst 26189 0 1 18252 26193
subst 7013 25 5 5365 26194
mp 37 5365 26195
intro 26196
dne 26197
mp 2766 5365 26198
intro 26199
mp 192 26188 26200
intro 26201
dne 26202
mp 2766 5365 26203
intro 26204
gen 26205
mp 107 5365 26206
intro 26207
dne 26208
intro 26209
intro 26210
gen 26211
gen 26212
mp 211 26126 26213
intro 26214
= 8 168
imp 26216 89
all 26217
imp 26218 89
imp 2055 26219
all 26220
imp 206 26221
all 26222
imp 97 89
imp 26224 18610
all 26225
ind 206
mp 97 5365 15762
intro 26228
dne 26229
intro 26230
gen 26231
mp 26226 26227 26232
= 25 261
imp 26234 89
all 26235
imp 26236 89
spec 175 1 5365
spec 174 17 26238
spec 25786 1 5365
= 239 6
imp 26241 89
all 26242
imp 26243 89
imp 2369 26244
spec 175 17 5365
spec 26245 1 26246
mp 121 26247 5365
subst 10734 193 5 17488 26248
mp 2766 5365 26249
intro 26250
mp 2133 26240 26251
mp 2125 26239 26252
subst 18667 193 5 17488 26253
mp 26237 5365 26254
intro 26255
gen 26256
mp 196 26127 26257
intro 26258
dne 26259
mp 26219 5365 26260
intro 26261
spec 97 6 5365
subst 18594 0 1 18252 26263
mp 26219 5365 26264
intro 26265
mp 192 26262 26266
intro 26267
dne 26268
intro 26269
gen 26270
intro 26271
gen 26272
mp 26223 26233 26273
mp 207 26215 26274
intro 26275
imp 26079 89
= 6 193
imp 26278 89
all 26279
imp 26280 89
imp 26277 26281
imp 198 26282
all 26283
imp 26084 89
= 0 193
imp 26286 89
all 26287
imp 26288 89
imp 26285 26289
ind 198
mp 26084 5365 7412
intro 26292
dne 26293
intro 26294
mp 26290 26291 26295
= 193 193
spec 26279 1 5365
refl 193
law 26299
mp 26297 26298 26300
intro 26301
intro 26302
intro 26303
gen 26304
mp 26284 26296 26305
mp 199 26276 26306
intro 26307
mp 186 26112 5365
spec 110 1 5365
spec 109 5 26310
subst 10462 5 1 5365 10464
mp 7430 26311 26312
mp 204 26309 26313
mp 12811 12812 26314
intro 26315
intro 26316
gen 26317
gen 26318
mp 190 26308 26319
intro 26320
nz 1
law 26322
= 26077 16708
+ 1 6
= 26325 16740
= 6 0
imp 26326 26327
+ 1 168
= 26329 13
= 168 5
imp 26330 26331
all 26332
spec 46 193 5365
spec 26333 0 26334
spec 26328 5 26335
= 26093 1
= 1 16710
refl 16708
law 26339
subst 26338 16708 5 16714 26340
subst 16686 5 16708 26341 5365
+ 17 14295
= 26343 1
+ 17 356
= 26345 16696
spec 14385 51 14386
spec 26346 1 26347
subst 26344 15618 16683 16694 26348
= 26093 25
subst 26350 193 356 16754 26098
subst 26337 15617 16683 26349 26351
subst 26337 16683 7 16729 26352
subst 26337 7 16708 26342 26353
mp 26324 26336 26354
mp 26079 26323 26355
mp 89 5365 26356
intro 26357
gen 26358
mp 179 5365 26359
intro 26360
dne 26361
intro 26362
gen 26363
mp 182 26321 26364
intro 26365
spec 18951 1 5365
+ 261 5
= 26368 193
= 1 135
refl 25
law 26371
subst 26370 25 5 5365 26372
subst 10462 5 25 26373 10464
= 26368 1
+ 51 42
s 25
s 135
= 1 26378
= 26378 1
+ 42 51
+ 21671 51
= 26382 1
+ 1 16687
spec 15619 17 15621
+ 1 16705
+ 5 15136
= 26387 8
refl 26386
law 26389
subst 26388 16705 16687 17110 26390
+ 21671 1
= 26392 14383
spec 22 17 14077
spec 26393 51 26394
subst 26383 26386 26384 26391 26395
subst 26383 26384 26376 26385 26396
s 42
= 1 26382
+ 42 0
s 26400
+ 21671 0
s 26402
= 26403 193
add0 42
law 26405
refl 26401
law 26407
subst 26404 26400 42 26406 26408
addS 42 0
law 26410
subst 26383 26401 26398 26409 26411
refl 26381
law 26413
subst 26399 26381 26398 26412 26414
= 26378 193
refl 26377
law 26417
subst 26416 25 42 21763 26418
subst 26380 26398 26381 26415 26419
subst 26380 26381 26376 26397 26420
subst 26379 26377 26376 26421 26418
+ 14929 5
= 26423 1
+ 51 135
= 26425 356
refl 16696
law 26427
subst 26426 25 42 21763 26428
= 26163 26145
spec 16153 17 16154
spec 26430 1 26431
subst 26424 16696 26376 26429 26432
= 26368 13
refl 169
law 26435
subst 26434 168 16687 17125 26436
subst 26375 16695 26376 26433 26437
subst 26375 26376 26377 26422 26438
subst 26369 25 5 26374 26439
mp 170 26367 26440
intro 26441
mp 18953 5365 26442
intro 26443
gen 26444
mp 107 5365 26445
intro 26446
dne 26447
intro 26448
gen 26449
gen 26450
mp 176 26366 26451
intro 26452
spec 130 1 5365
+ 113 5
= 26455 18
= 14852 113
= 12396 112
imp 26457 26458
= 12270 8
= 12269 5
imp 26460 26461
all 26462
spec 40 113 5365
spec 26463 17 26464
spec 26459 5 26465
+ 12396 17
= 26467 1
+ 133 5
= 1 26469
= 26469 1
+ 21674 5
= 26472 1
+ 5 12579
spec 32 112 14401
+ 17 12396
= 26476 25
refl 14383
law 26478
subst 26477 113 12579 25976 26479
spec 21755 1 21756
subst 26473 14383 26474 26480 26481
subst 26473 26474 21672 26475 26482
= 26469 13
refl 159
law 26485
subst 26484 135 21671 21699 26486
subst 26471 26392 21672 26483 26487
subst 26470 159 21672 26488 26486
+ 12579 5
+ 25898 17
= 26491 1
+ 25898 1
= 26493 14553
spec 22 112 14077
spec 26494 5 26495
subst 26492 21696 21672 21702 26496
= 26467 42
refl 26455
law 26499
subst 26498 113 12579 25976 26500
subst 26468 26490 21672 26497 26501
subst 26468 21672 159 26489 26502
subst 26468 159 18 5365 26503
mp 26456 26466 26504
mp 114 26454 26505
intro 26506
mp 132 5365 26507
intro 26508
gen 26509
mp 162 5365 26510
intro 26511
dne 26512
intro 26513
gen 26514
gen 26515
gen 26516
mp 167 26453 26517
intro 26518
* 240 112
+ 26520 1
= 26521 146
imp 26522 89
all 26523
imp 26524 89
* 538 127
+ 26526 1
= 26527 26520
imp 26528 89
all 26529
imp 26530 89
+ 14762 14635
+ 26520 26532
= 26533 146
spec 26529 26532 5365
+ 14785 64
+ 26526 26536
= 26537 7440
= 1 13927
refl 2285
law 26540
subst 26539 2285 127 5365 26541
subst 9842 127 2285 26542 10006
* 13927 5
+ 14785 26544
+ 26526 26545
* 13927 1
= 26546 26547
= 1 12396
refl 113
law 26550
subst 26549 113 17 5365 26551
subst 7431 17 113 26552 7433
= 26546 1
+ 14762 14900
+ 7398 26555
+ 64 26556
* 2285 113
* 13927 12396
= 1 26559
= 26559 1
+ 5 240
* 26562 12579
+ 17 538
* 26564 25898
= 26565 1
+ 64 14762
+ 7398 14900
+ 26567 26568
+ 7439 14785
* 127 538
+ 9402 26571
+ 26570 26572
= 26573 1
+ 14762 26568
+ 64 26575
+ 14785 26572
+ 7439 26577
= 26578 14803
+ 14785 14005
+ 9402 16138
= 26580 26581
spec 17169 7398 17170
spec 26582 14900 26583
refl 26576
law 26585
subst 26579 26575 26556 26584 26586
+ 26570 1
= 26588 25998
spec 14920 14762 14921
spec 26589 26568 26590
subst 26574 26576 26557 26587 26591
* 5 12579
* 240 12579
+ 26593 26594
* 17 25898
* 538 25898
+ 26596 26597
= 26598 1
+ 26567 26594
+ 26570 26597
= 26601 26588
= 26597 1
+ 7966 26520
+ 9410 26526
= 26605 1
+ 7398 26520
+ 9402 26526
= 26608 14005
spec 7977 112 7978
refl 26607
law 26611
subst 26609 26520 14900 26610 26612
+ 1 26526
= 26605 26614
refl 26604
law 26616
subst 26615 7966 7398 14617 26617
subst 26606 26607 26568 26613 26618
* 538 8
+ 9410 7975
= 26620 26621
* 1005 8
+ 8704 8649
= 26623 26624
all 26625
spec 74 240 5365
spec 26626 1 26627
spec 26622 112 26628
subst 26603 26604 26568 26619 26629
refl 26600
law 26631
subst 26602 26594 26568 26630 26632
+ 1 26597
= 26598 26634
= 26596 1
+ 59 14762
+ 69 14785
= 26638 16989
refl 26637
law 26640
subst 26639 59 64 16198 26641
spec 14145 1 14146
spec 72 112 26643
subst 26636 26637 26567 26642 26644
refl 26595
law 26646
subst 26635 26593 26567 26645 26647
subst 26599 26600 26569 26633 26648
* 26564 1
+ 70 7975
= 26650 26651
* 135 1
+ 2099 59
= 26653 26654
all 26655
spec 80 5 5365
spec 26656 240 26657
spec 26652 12579 26658
subst 26566 26595 26569 26649 26659
subst 26566 26569 26557 26592 26660
* 26562 113
* 26564 12396
= 26663 26650
refl 26662
law 26665
subst 26664 113 12579 25976 26666
* 1 12396
= 26559 26668
spec 14239 5 14240
refl 26558
law 26671
subst 26669 2285 26562 26670 26672
subst 26561 26662 26563 26667 26673
subst 26561 26563 26557 26661 26674
subst 26560 26558 26557 26675 26672
+ 7398 14762
+ 64 26677
+ 14900 26678
+ 9402 14785
+ 7439 26680
+ 26571 26681
= 26682 1
+ 14900 26677
+ 64 26684
+ 26571 26680
+ 7439 26686
= 26687 14803
= 26686 1
+ 14900 14762
+ 7398 26690
+ 26571 14785
+ 9402 26692
= 26693 14005
+ 26571 1
+ 1 26571
= 26695 26696
spec 15 14900 5365
spec 26697 14762 26698
refl 26691
law 26700
subst 26694 26690 26555 26699 26701
+ 26571 14005
+ 9402 26695
= 26703 26704
* 240 1005
+ 26706 8
+ 26706 1
+ 5 26708
= 26707 26709
all 26710
spec 34 14900 5365
spec 26711 7398 26712
spec 26705 14762 26713
subst 26689 26691 26556 26702 26714
refl 26685
law 26716
subst 26688 26684 26556 26715 26717
+ 26571 14803
+ 7439 26695
= 26719 26720
spec 26711 64 26712
spec 26721 26677 26722
subst 26683 26685 26557 26718 26723
* 2285 1
+ 14762 26725
+ 14900 26726
+ 26571 26545
= 26728 26695
= 26545 1
+ 64 7398
+ 14762 26731
+ 7439 9402
+ 14785 26733
= 26734 1
+ 14762 7398
+ 64 26736
+ 14785 9402
+ 7439 26738
= 26739 14803
spec 16990 7398 16991
refl 26737
law 26742
subst 26740 26736 26677 26741 26743
spec 25999 7398 26000
subst 26735 26737 26678 26744 26745
= 26545 16138
= 26544 1
* 26562 1
* 26564 5
= 26750 1
+ 59 7966
+ 69 9410
= 26753 1
+ 64 7966
+ 7439 9410
= 26756 14803
refl 26755
law 26758
subst 26757 7966 7398 14617 26759
= 26753 14621
refl 26752
law 26762
subst 26761 59 64 16198 26763
subst 26754 26755 26731 26760 26764
spec 26652 1 26658
subst 26751 26752 26731 26765 26766
= 26544 64
refl 26725
law 26769
subst 26768 2285 26562 26670 26770
subst 26748 26749 26731 26767 26771
refl 26726
law 26773
subst 26747 26725 26731 26772 26774
subst 26730 26732 26678 26746 26775
refl 26727
law 26777
subst 26729 26726 26678 26776 26778
+ 1 26545
= 26546 26780
+ 26520 26726
refl 26782
law 26783
subst 26781 26520 14900 26610 26784
subst 26554 26727 26679 26779 26785
subst 26554 26679 26557 26724 26786
subst 26554 26557 26558 26676 26787
subst 26548 113 17 26553 26788
subst 26538 2285 127 26543 26789
mp 26534 26535 26790
intro 26791
mp 26531 5365 26792
intro 26793
gen 26794
mp 116 5365 26795
intro 26796
dne 26797
mp 26525 5365 26798
intro 26799
gen 26800
mp 131 5365 26801
intro 26802
dne 26803
intro 26804
intro 26805
gen 26806
gen 26807
gen 26808
gen 26809
mp 158 26519 26810
intro 26811
+ 2681 1
= 26813 133
imp 26814 89
all 26815
imp 26816 89
+ 538 127
+ 26818 1
= 26819 2681
imp 26820 89
all 26821
imp 26822 89
+ 2681 8
= 26824 133
spec 26821 8 5365
+ 26818 18
= 26827 12579
+ 13927 1
= 26827 26829
= 26827 1
+ 112 240
+ 5 26832
+ 1 26833
+ 2285 113
+ 13927 12396
= 1 26836
= 26836 1
+ 26562 12579
+ 26564 25898
= 26840 1
+ 1 26832
+ 5 26842
spec 32 26832 14401
+ 240 12579
+ 5 26845
+ 538 25898
+ 17 26847
= 26848 25
= 26847 1
+ 1 2681
+ 5 26818
= 26852 8
spec 14239 112 14240
refl 26851
law 26855
subst 26853 2681 26832 26854 26856
+ 538 8
+ 5 666
= 26858 26859
+ 1005 8
+ 5 1491
= 26861 26862
all 26863
spec 34 240 5365
spec 26864 1 26865
spec 26860 112 26866
subst 26850 26851 26842 26857 26867
refl 26846
law 26869
subst 26849 26845 26842 26868 26870
+ 26564 1
+ 17 666
= 26872 26873
spec 14035 240 14036
spec 26874 12579 26875
subst 26841 26846 26843 26871 26876
subst 26841 26843 26834 26844 26877
+ 26562 113
+ 26564 12396
= 26880 26872
refl 26879
law 26882
subst 26881 113 12579 25976 26883
+ 1 12396
= 26836 26885
refl 26835
law 26887
subst 26886 2285 26562 26670 26888
subst 26838 26879 26839 26884 26889
subst 26838 26839 26834 26878 26890
subst 26837 26835 26834 26891 26888
+ 26832 13
+ 127 538
+ 26894 14086
= 26895 1
+ 1 26562
+ 112 26897
+ 5 26564
+ 127 26899
= 26900 1
+ 112 26562
+ 1 26902
+ 127 26564
+ 5 26904
= 26905 8
+ 127 25
= 26907 21754
spec 14544 5 14545
spec 26908 240 26909
refl 26903
law 26911
subst 26906 26902 26833 26910 26912
spec 14554 26562 14555
subst 26901 26903 26834 26913 26914
+ 240 13
+ 112 26916
+ 538 14086
+ 127 26918
= 26919 128
= 26918 1
+ 1 2285
+ 5 13927
= 26923 8
refl 26922
law 26925
subst 26924 2285 26562 26670 26926
spec 26860 5 26866
subst 26921 26922 26897 26927 26928
refl 26917
law 26930
subst 26920 26916 26897 26929 26931
+ 26894 1
+ 127 666
= 26933 26934
+ 2285 1
= 26936 14541
all 26937
spec 23 112 5365
spec 26938 240 26939
spec 26935 13 26940
subst 26896 26917 26898 26932 26941
subst 26896 26898 26834 26915 26942
+ 26832 8
+ 26894 18
= 26945 26933
refl 26944
law 26947
subst 26946 8 13 14343 26948
= 26827 21721
refl 26824
law 26951
subst 26950 2681 26832 26854 26952
subst 26831 26944 26893 26949 26953
subst 26831 26893 26834 26943 26954
subst 26831 26834 26835 26892 26955
subst 26830 113 17 26553 26956
subst 26828 2285 127 26543 26957
mp 26825 26826 26958
intro 26959
mp 26823 5365 26960
intro 26961
gen 26962
mp 116 5365 26963
intro 26964
dne 26965
mp 26817 5365 26966
intro 26967
gen 26968
mp 131 5365 26969
intro 26970
dne 26971
intro 26972
intro 26973
gen 26974
gen 26975
gen 26976
gen 26977
mp 145 26812 26978
intro 26979
= 14552 17
spec 18866 8 5365
+ 240 18
= 26983 1
= 26983 13
= 1 12269
subst 26986 12396 112 5365 12403
subst 7968 112 12396 26987 7971
+ 1 25898
+ 12269 5
= 1 26990
= 26990 1
+ 12576 5
= 26993 1
+ 5 9981
spec 32 127 14401
+ 17 2285
= 26997 25
spec 14308 1 14309
refl 14553
law 27000
subst 26998 128 9981 26999 27001
+ 12576 1
+ 17 414
= 27003 27004
spec 14035 127 14036
spec 27005 1 27006
subst 26994 14553 26995 27002 27007
subst 26994 26995 26989 26996 27008
= 26990 13
spec 14308 5 14309
refl 14852
law 27012
subst 27010 12396 25898 27011 27013
subst 26992 26493 26989 27009 27014
subst 26991 14852 26989 27015 27013
+ 127 13
+ 240 14086
= 27018 1
+ 5 12269
= 27020 8
refl 26885
law 27022
subst 27021 12396 25898 27011 27023
all 26860
spec 34 127 5365
spec 27025 1 27026
spec 14543 5 27027
subst 27019 26885 26989 27024 27028
= 26983 414
refl 14552
law 27031
subst 27030 8 13 14343 27032
subst 26984 27017 26989 27029 27033
subst 26984 26989 14852 27016 27034
subst 26985 12396 112 26988 27035
subst 26984 113 17 26553 27036
mp 26981 26982 27037
intro 27038
mp 18868 5365 27039
intro 27040
gen 27041
mp 116 5365 27042
intro 27043
dne 27044
mp 13600 5365 27045
intro 27046
gen 27047
mp 116 5365 27048
intro 27049
dne 27050
intro 27051
intro 27052
gen 27053
gen 27054
gen 27055
mp 126 26980 27056
intro 27057
= 16708 1
spec 106 0 5365
= 16710 1
subst 27061 5 1 5365 16714
mp 27059 27060 27062
intro 27063
intro 27064
gen 27065
gen 27066
mp 111 27058 27067
intro 27068
= 16735 193
spec 100 51 5365
= 1 6
subst 27072 193 356 16754 26300
subst 16739 356 193 27073 16737
mp 27070 27071 27074
intro 27075
gen 27076
mp 103 27069 27077
intro 27078
spec 95 1 5365
spec 3 1 5365
mp 3 27080 27081
intro 27082
gen 27083
mp 98 27079 27084
intro 27085
= 16740 1
spec 90 0 5365
mp 27087 27088 16744
intro 27089
gen 27090
mp 93 27086 27091
intro 27092
* 69 193
* 17 221
= 27094 27095
imp 84 27096
all 27097
* 59 0
* 1 0
* 5 27100
= 27099 27101
ind 84
* 69 0
= 27104 1
* 5 0
* 17 0
= 27107 70
= 1 27106
mul0 1
law 27110
refl 27100
law 27112
subst 27109 27100 0 27111 27113
refl 27106
law 27115
subst 27108 0 27100 27114 27116
= 1 27107
mul0 5
law 27119
subst 27118 27106 0 27120 27116
subst 8561 27106 27101 27117 27121
mul0 59
law 27123
subst 27105 0 27101 27122 27124
mp 27102 27103 27125
* 2178 6
= 27127 1
+ 82 69
* 2178 5
+ 27130 2178
= 27131 1
+ 83 69
+ 17411 2178
= 27134 1
+ 59 5
* 17 27136
+ 69 17
* 112 27138
= 27139 2099
= 1 25872
mulS 5 1
law 27142
refl 221
law 27144
subst 27141 221 27136 27143 27145
refl 27137
law 27147
subst 27140 27136 221 27146 27148
= 1 27139
+ 69 1
* 112 27151
+ 17411 2099
= 27152 27153
spec 14988 59 14989
spec 27154 5 27155
subst 27150 27137 27133 27156 27148
subst 27135 27137 27095 27149 27157
= 27131 16492
refl 27129
law 27160
subst 27159 82 83 5365 27161
subst 27132 27133 27095 27158 27162
mulS 69 1
law 27164
subst 27128 27129 27095 27163 27165
intro 27166
gen 27167
mp 27098 27126 27168
gen 27169
gen 27170
mp 87 27093 27171
intro 27172
* 6979 5
= 27174 1
* 1 18
* 5 6979
= 27177 1
+ 7946 64
+ 14762 7439
= 27180 1
+ 70 64
+ 148 7439
+ 148 1
= 27183 27184
spec 66 1 5365
spec 65 5 27186
refl 27182
law 27188
subst 27185 64 59 27187 27189
= 27180 25952
spec 65 17 27186
refl 27179
law 27193
subst 27191 7946 70 27192 27194
subst 27181 27182 77 27190 27195
* 5 113
+ 14762 59
= 27197 27198
spec 73 17 14182
spec 27199 5 27200
subst 27178 27179 77 27196 27201
* 6979 1
* 1 6979
= 27203 27204
spec 66 18 5365
spec 27205 1 27206
subst 27175 27176 77 27202 27207
gen 27208
gen 27209
gen 27210
mp 81 27173 27211
intro 27212
* 17 26077
+ 69 220
= 27214 27215
imp 72 27216
all 27217
* 5 16740
+ 59 27106
= 27219 27220
ind 72
* 17 16708
= 27223 1
+ 59 0
+ 69 0
= 27226 27151
refl 27225
law 27228
subst 27227 0 27106 27121 27229
= 1 27226
add0 59
law 27232
subst 27231 27225 59 27233 27229
subst 7388 27225 27220 27230 27234
= 27223 70
refl 27219
law 27237
subst 27236 16740 1 16744 27238
subst 27224 59 27220 27235 27239
mp 27221 27222 27240
* 112 26093
= 27242 1
* 17 9
* 112 610
= 27245 1
+ 68 17
* 112 18
+ 27248 112
= 27249 1
+ 71 17
+ 2178 148
+ 27252 112
= 27253 1
+ 70 17
+ 69 27255
+ 148 112
+ 2178 27257
+ 2178 1
= 27258 27259
mulS 17 1
law 27261
subst 25792 220 27255 27262 25794
refl 27256
law 27264
subst 27260 27255 220 27263 27265
+ 27252 1
+ 2178 27184
= 27267 27268
+ 7939 5
+ 27270 1
+ 7939 8
= 27271 27272
all 27273
spec 23 69 5365
spec 27274 70 27275
spec 27269 17 27276
subst 27254 27256 27215 27266 27277
= 27249 12579
refl 27247
law 27280
subst 27279 68 71 5365 27281
subst 27250 27251 27215 27278 27282
mulS 17 8
law 27284
subst 27246 27247 27215 27283 27285
= 27242 2099
refl 27214
law 27288
subst 27287 26077 9 26096 27289
subst 27243 27244 27215 27286 27290
intro 27291
gen 27292
mp 27218 27241 27293
gen 27294
gen 27295
mp 75 27213 27296
intro 27297
= 221 18273
imp 65 27299
all 27300
= 27100 48
ind 65
= 27106 1
* 0 5
= 1 27305
spec 49 1 5365
refl 48
law 27308
subst 27306 48 0 27307 27309
subst 27304 0 48 27310 27111
mp 27302 27303 27311
= 25872 1
= 27138 1
+ 64 5
= 1 11736
spec 62 1 5365
spec 61 5 27317
refl 18273
law 27319
subst 27316 18273 27315 27318 27320
= 27138 42
refl 27136
law 27323
subst 27322 59 64 5365 27324
subst 27314 27315 18273 27321 27325
subst 27313 27136 18273 27326 27143
intro 27327
gen 27328
mp 27301 27312 27329
gen 27330
mp 67 27298 27331
intro 27332
* 6 193
+ 221 193
= 27334 27335
imp 61 27336
all 27337
+ 27100 0
= 18414 27339
ind 61
= 18418 1
+ 27106 0
= 1 27343
add0 27100
law 27345
refl 27339
law 27347
subst 27344 27339 27100 27346 27348
subst 8561 27100 27339 27349 27114
subst 27342 0 27339 27350 18422
mp 27340 27341 27351
* 168 6
= 27353 1
+ 442 168
= 27355 1
+ 60 6
+ 69 5
+ 27358 168
= 27359 1
+ 60 5
s 27361
+ 27358 17
s 27363
= 27364 1
+ 27136 1
s 27366
+ 27138 5
s 27368
= 27369 1
+ 27136 193
+ 27138 6
= 27372 26325
refl 27371
law 27374
subst 27373 27136 221 27146 27375
= 1 27372
addS 27136 1
law 27378
subst 27377 27371 27367 27379 27375
subst 27370 27371 27335 27376 27380
= 27364 193
+ 27358 1
+ 27151 5
= 27383 27384
+ 2268 1
+ 27259 5
= 27386 27387
all 27388
spec 29 59 5365
spec 27389 1 27390
spec 27385 5 27391
refl 27362
law 27393
subst 27382 27361 27366 27392 27394
subst 27365 27367 27335 27381 27395
addS 60 5
law 27397
subst 27360 27362 27335 27396 27398
= 27355 26329
subst 27400 58 60 5365 18545
subst 27356 27357 27335 27399 27401
mulS 6 1
law 27403
subst 27354 18543 27335 27402 27404
intro 27405
gen 27406
mp 27338 27352 27407
gen 27408
mp 63 27333 27409
intro 27410
* 51 193
= 27412 193
imp 56 27413
all 27414
* 51 0
= 27416 0
ind 56
mul0 51
law 27419
mp 27417 27418 27420
* 51 6
= 27422 1
+ 55 51
+ 357 51
= 27425 1
+ 55 0
s 27427
+ 357 0
s 27429
= 27430 1
s 55
= 358 193
refl 27432
law 27434
subst 27433 55 1 5365 27435
= 27430 193
add0 55
law 27438
refl 27428
law 27440
subst 27437 27427 55 27439 27441
subst 27431 27432 193 27436 27442
addS 55 0
law 27444
subst 27426 27428 193 27443 27445
mulS 51 1
law 27447
subst 27423 27424 193 27446 27448
intro 27449
gen 27450
mp 27415 27421 27451
mp 57 27411 27452
intro 27453
= 14128 1
+ 27100 1
+ 27106 5
= 27457 1
= 27457 13
refl 27456
law 27460
subst 27459 27100 0 27111 27461
subst 27458 2 1 27081 27462
mulS 1 0
law 27464
subst 27455 27456 1 27463 27465
gen 27466
mp 54 27454 27467
intro 27468
* 0 193
= 27470 0
imp 49 27471
all 27472
* 0 0
= 27474 0
ind 49
mul0 0
law 27477
mp 27475 27476 27478
* 0 6
= 27480 1
+ 48 0
+ 27305 0
= 27483 1
add0 48
law 27485
subst 27484 48 0 5365 27486
mulS 0 1
law 27488
subst 27481 27482 0 27487 27489
intro 27490
gen 27491
mp 27473 27479 27492
mp 50 27469 27493
intro 27494
= 113 25
imp 27496 8548
= 128 8
imp 27498 25805
all 27499
spec 40 17 5365
spec 27500 5 27501
spec 27497 1 27502
= 135 1
= 21671 1
spec 14 5 16736
subst 27505 13 8 27506 5365
subst 27504 42 8 27507 21763
mp 36 27503 27508
intro 27509
gen 27510
gen 27511
gen 27512
mp 47 27495 27513
intro 27514
+ 17 193
= 27516 26077
imp 27517 37
imp 38 27518
all 27519
= 16708 16740
imp 27521 104
ind 38
subst 27061 16740 1 16744 5365
subst 775 16708 1 27524 26341
intro 27525
mp 27522 27523 27526
= 26377 9
inj 25 8
law 27529
+ 112 6
= 27531 1
subst 27532 26077 9 26096 5365
= 1 27531
addS 17 1
law 27535
refl 27516
law 27537
subst 27534 27516 26377 27536 27538
subst 26380 27516 9 27533 27539
mp 27528 27530 27540
mp 36 5365 27541
intro 27542
intro 27543
gen 27544
mp 27520 27527 27545
gen 27546
gen 27547
mp 41 27515 27548
intro 27549
+ 112 18
= 27551 1
+ 6979 5
= 27553 1
+ 14086 1
+ 21661 1
= 27556 14830
spec 14035 17 14036
spec 27557 1 27558
= 27553 13
spec 12580 5 12581
refl 19
law 27562
subst 27560 18 14086 27561 27563
subst 27554 27555 31 27559 27564
= 1 27553
+ 6979 1
= 27567 14829
spec 14854 5 14855
spec 27568 1 27569
subst 27566 19 20 27570 27563
subst 27552 19 31 27565 27571
gen 27572
gen 27573
gen 27574
mp 35 27550 27575
intro 27576
+ 17 13
+ 135 17
= 1 27579
spec 14854 1 14855
spec 14034 5 27581
refl 26
law 27583
subst 27580 26 27578 27582 27584
= 27551 113
refl 20
law 27587
subst 27586 8 13 14343 27588
subst 27552 27578 26 27585 27589
subst 27554 20 26 27590 27570
gen 27591
gen 27592
gen 27593
mp 30 27577 27594
intro 27595
+ 18 193
+ 17 26077
= 27597 27598
imp 21 27599
all 27600
+ 8 0
+ 5 16740
= 27602 27603
ind 21
+ 18 0
= 27606 1
= 18 25
= 1 16708
refl 16740
law 27610
subst 27609 16740 1 16744 27611
refl 8
law 27613
subst 27608 1 16740 27612 27614
add0 8
law 27616
subst 27607 8 27603 27615 27617
mp 27604 27605 27618
+ 6979 6
= 27620 1
s 19
s 27553
= 27623 1
s 20
s 27551
= 27626 1
+ 17 9
+ 112 610
= 27629 113
refl 27628
law 27631
subst 27630 9 26077 26099 27632
= 1 27629
addS 17 8
law 27635
subst 27634 27628 27625 27636 27632
subst 27627 27628 27598 27633 27637
= 27623 193
refl 27622
law 27640
subst 27639 19 20 5365 27641
subst 27624 27625 27598 27638 27642
addS 18 1
law 27644
subst 27621 27622 27598 27643 27645
intro 27646
gen 27647
mp 27601 27619 27648
gen 27649
gen 27650
mp 24 27596 27651
intro 27652
= 26077 16678
imp 14 27654
all 27655
= 16740 2
ind 14
+ 0 5
= 1 27659
refl 2
law 27661
subst 27660 2 1 27081 27662
subst 27059 1 2 27663 16744
mp 27657 27658 27664
s 13
= 1 16681
spec 11 1 5365
spec 10 5 27668
subst 27667 16678 27666 27669 16756
= 610 193
refl 9
law 27672
subst 27671 8 13 5365 27673
subst 26092 27666 16678 27670 27674
subst 26337 9 16678 27675 26096
intro 27676
gen 27677
mp 27656 27665 27678
gen 27679
mp 16 27653 27680
intro 27681
+ 6 193
s 26077
= 27683 27684
imp 10 27685
all 27686
+ 193 0
= 27688 16741
ind 10
+ 6 0
= 27691 1
subst 26278 1 16740 27612 26300
add0 193
law 27694
subst 27692 193 16741 27693 27695
mp 27689 27690 27696
+ 168 6
= 27698 1
s 7
s 16684
= 27701 1
s 9
s 610
= 27704 193
refl 27703
law 27706
subst 27705 9 26077 26099 27707
= 27701 193
refl 27700
law 27710
subst 27709 7 9 5365 27711
subst 27702 27703 27684 27708 27712
addS 6 1
law 27714
subst 27699 27700 27684 27713 27715
intro 27716
gen 27717
mp 27687 27697 27718
gen 27719
mp 12 27682 27720
intro 27721
+ 0 193
= 27723 193
imp 3 27724
all 27725
= 19881 0
ind 3
mp 27727 27728 19884
+ 0 6
= 27730 1
s 2
s 27659
= 27733 193
refl 27732
law 27735
subst 27734 2 1 5365 27736
addS 0 1
law 27738
subst 27731 27732 193 27737 27739
intro 27740
gen 27741
mp 27726 27729 27742
mp 4 27722 27743"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n8 + n12) = n4) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n12) * n6))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((n12 = (n16 + n16)) → False)) → False) → (n13 = n14)) → (((((∀ n16 : Nat, ((n12 = (n16 + n16)) → False)) → False) → False) → (n13 = n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n9)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n6))) → False)) → False) → (((∀ n19 : Nat, ((n5 = ((n19 * (Nat.succ ((Nat.succ n14) * n6))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n7) + n19) = n14) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n14 + n19) = n7) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n14 + n19) = n7) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n7) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n7) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n14) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n14) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n10)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, ((((((((∀ n20 : Nat, ((((Nat.succ n7) + n20) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n14 + n20) = n7) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n14 + n20) = n7) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n7) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n7) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n7) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n14) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n14) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n14) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n20 : Nat, ((n14 = (n20 + n20)) → False)) → False) → (n17 = n19)) → (((((∀ n20 : Nat, ((n14 = (n20 + n20)) → False)) → False) → False) → (n17 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n18)) → False)) → False) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, ((((((((∀ n20 : Nat, ((((Nat.succ n7) + n20) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n14 + n20) = n7) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n14 + n20) = n7) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n7) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n7) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n7) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n14) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n14) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n14) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n20 : Nat, ((n14 = (n20 + n20)) → False)) → False) → False) → (n17 = n19)) → ((((∀ n20 : Nat, ((n14 = (n20 + n20)) → False)) → False) → (n17 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n19 : Nat, ((n2 = ((n19 * (Nat.succ ((Nat.succ n14) * n3))) + n18)) → False)) → False) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n9 = (n10 + n11))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n8 + n12) = n4)) → ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n12) * n6))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n15)))) ∧ (((∃ n16 : Nat, (n12 = (n16 + n16))) → (n13 = n14)) ∧ (((∃ n16 : Nat, (n12 = (n16 + n16))) → False) → (n13 = n15))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n9)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n8)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n6)))) ∧ (∃ n19 : Nat, (n5 = ((n19 * (Nat.succ ((Nat.succ n14) * n6))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ n7) + n19) = n14)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n14 + n19) = n7)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n14 + n19) = n7) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n7) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n7) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n14)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n14) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n10)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n8)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, ((((∃ n20 : Nat, (((Nat.succ n7) + n20) = n14)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n14 + n20) = n7)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n14 + n20) = n7) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n7)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n7) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n7) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n14)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n14) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n14) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (((∃ n20 : Nat, (n14 = (n20 + n20))) → (n17 = n19)) ∧ (((∃ n20 : Nat, (n14 = (n20 + n20))) → False) → (n17 = 0))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n18)))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n8)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, ((((∃ n20 : Nat, (((Nat.succ n7) + n20) = n14)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n14 + n20) = n7)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n14 + n20) = n7) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n7)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n7) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n7) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n14)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n14) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n14) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ ((((∃ n20 : Nat, (n14 = (n20 + n20))) → False) → (n17 = n19)) ∧ ((∃ n20 : Nat, (n14 = (n20 + n20))) → (n17 = 0))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n19 : Nat, (n2 = ((n19 * (Nat.succ ((Nat.succ n14) * n3))) + n18)))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → (n9 = (n10 + n11))))))))))))))))))) :=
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
