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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n3
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n4
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
s 20
v n10
* 30 31
s 32
= 3 33
imp 34 6
all 35
imp 36 6
v n11
* 2 33
+ 39 0
= 38 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 37 45
imp 46 6
v n8
* 30 48
s 49
= 12 50
imp 51 6
all 52
imp 53 6
v n9
* 2 50
+ 56 10
= 55 57
imp 58 6
all 59
imp 60 6
imp 61 6
imp 54 62
imp 63 6
+ 2 2
= 20 65
imp 66 6
all 67
imp 68 6
= 0 10
imp 69 70
imp 69 6
= 0 2
imp 72 73
imp 74 6
imp 71 75
imp 76 6
imp 77 6
imp 64 78
imp 79 6
imp 80 6
imp 47 81
imp 82 6
imp 83 6
all 84
imp 85 6
imp 86 6
all 87
imp 88 6
imp 29 89
imp 9 90
all 91
all 92
imp 93 6
all 94
imp 95 6
imp 96 6
all 97
imp 98 6
all 99
all 100
all 101
all 102
all 103"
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
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
* 561 690
s 758
= 169 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 17
= 723 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
* 561 512
s 773
= 7 774
imp 775 89
all 776
imp 777 89
* 1 774
+ 779 5
= 519 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 778 785
imp 786 89
+ 1 1
= 127 788
imp 789 89
all 790
imp 791 89
imp 792 37
imp 792 89
= 17 1
imp 794 795
imp 796 89
imp 793 797
imp 798 89
imp 799 89
imp 787 800
imp 801 89
imp 802 89
imp 772 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 379 814
all 815
v n10
* 561 817
s 818
= 169 819
imp 820 89
all 821
imp 822 89
v n11
* 1 819
+ 825 17
= 824 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 823 831
imp 832 89
= 7 759
imp 834 89
all 835
imp 836 89
+ 764 5
= 723 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 837 843
imp 844 89
imp 845 800
imp 846 89
imp 847 89
imp 833 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 325 856
imp 511 857
all 858
all 859
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 816 866
all 867
all 868
all 869
all 870
all 871
* 561 519
s 873
= 169 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 17
= 690 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
* 561 364
s 888
= 7 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 5
= 512 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 800
imp 903 89
imp 904 89
imp 887 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
all 916
all 917
all 918
all 919
all 920
* 561 723
s 922
= 169 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 17
= 817 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
= 7 874
imp 937 89
all 938
imp 939 89
+ 879 5
= 690 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 940 946
imp 947 89
imp 948 800
imp 949 89
imp 950 89
imp 936 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 379 962
all 963
* 561 824
s 965
= 169 966
imp 967 89
all 968
imp 969 89
v n12
* 1 966
+ 972 17
= 971 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 970 978
imp 979 89
= 7 923
imp 981 89
all 982
imp 983 89
+ 928 5
= 817 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 984 990
imp 991 89
imp 992 800
imp 993 89
imp 994 89
imp 980 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 325 1003
imp 511 1004
all 1005
all 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 964 1013
= 723 780
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 778 1019
imp 1020 89
imp 1021 800
imp 1022 89
imp 1023 89
imp 833 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 379 1035
all 1036
* 561 971
s 1038
= 169 1039
imp 1040 89
all 1041
imp 1042 89
v n13
* 1 1039
+ 1045 17
= 1044 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1043 1051
imp 1052 89
= 824 838
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 837 1058
imp 1059 89
imp 1060 800
imp 1061 89
imp 1062 89
imp 1053 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 325 1071
imp 511 1072
all 1073
all 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1037 1081
all 1082
imp 980 803
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 379 1094
all 1095
* 561 1044
s 1097
= 169 1098
imp 1099 89
all 1100
imp 1101 89
v n14
* 1 1098
+ 1104 17
= 1103 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1102 1110
imp 1111 89
imp 1112 848
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 325 1120
imp 511 1121
all 1122
all 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1096 1130
all 1131
all 1132
= 1044 765
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 763 1138
imp 1139 89
imp 1140 803
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 379 1151
all 1152
v n15
= 1154 826
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 823 1159
imp 1160 89
imp 1161 848
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 325 1169
imp 511 1170
all 1171
all 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1153 1179
all 1180
all 1181
all 1182
hyp
spec 871 127 1184
spec 1183 112 1185
spec 1133 17 1186
spec 1083 5 1187
spec 1014 1 1188
= 723 895
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 893 1194
imp 1195 89
imp 1196 800
imp 1197 89
imp 1198 89
imp 833 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
all 1210
imp 980 905
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
all 1222
all 1223
= 1044 880
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 878 1229
imp 1230 89
imp 1231 905
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
all 1242
all 1243
all 1244
spec 920 364 1184
spec 1245 127 1246
spec 1224 112 1247
spec 1211 17 1248
spec 962 1 1249
intro 1250
gen 1251
mp 816 1189 1252
gen 1253
gen 1254
gen 1255
gen 1256
gen 1257
intro 1258
= 7 381
imp 1260 89
all 1261
imp 1262 89
* 1 381
+ 1264 5
= 512 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
all 1273
imp 528 89
all 1275
imp 1276 89
= 690 318
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 307 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
all 1287
spec 335 127 1184
spec 1288 112 1289
spec 1277 1 1290
* 563 690
s 1292
= 169 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 17
= 723 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
* 563 512
s 1307
= 7 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 5
= 519 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
= 364 788
imp 1322 89
all 1323
imp 1324 89
imp 1325 37
imp 1325 89
imp 1327 795
imp 1328 89
imp 1326 1329
imp 1330 89
imp 1331 89
imp 1321 1332
imp 1333 89
imp 1334 89
imp 1306 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 624 89
all 1347
imp 1274 89
= 519 318
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 307 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
all 1359
spec 335 112 1184
spec 1360 17 1361
spec 1349 5 1362
s 512
* 1364 723
s 1365
= 169 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 17
= 817 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
* 1364 519
s 1380
= 7 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 5
= 690 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
= 512 788
imp 1395 89
all 1396
imp 1397 89
imp 1398 37
imp 1398 89
imp 1400 795
imp 1401 89
imp 1399 1402
imp 1403 89
imp 1404 89
imp 1394 1405
imp 1406 89
imp 1407 89
imp 1379 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
= 112 788
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
spec 1417 1 1184
= 665 874
imp 1426 89
all 1427
imp 1428 89
+ 879 112
= 690 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1429 1435
imp 1436 89
= 5 17
imp 792 1438
imp 794 104
imp 1440 89
imp 1439 1441
imp 1442 89
imp 1443 89
imp 902 1444
imp 1445 89
imp 1446 89
imp 1437 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
spec 1341 5 1184
* 283 512
s 1454
= 169 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 17
= 519 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
= 1 5
imp 1423 1469
= 1 1
imp 1424 1471
imp 1472 89
imp 1470 1473
imp 1474 89
imp 1475 89
imp 624 1476
imp 1477 89
imp 1478 89
imp 1468 1479
imp 1480 89
spec 1450 1 1184
mp 1468 1184 1184
mp 624 1184 1184
mp 1423 1184 1184
intro 1485
dne 1486
intro 1487
mp 1470 1184 1488
refl 1
law 1490
intro 1491
mp 1472 1489 1492
intro 1493
mp 1475 1484 1494
intro 1495
mp 1478 1483 1496
intro 1497
mp 1481 1482 1498
intro 1499
mp 1452 1453 1500
intro 1501
mp 1343 1425 1502
intro 1503
mp 1419 1184 1504
intro 1505
= 112 5
imp 1325 1507
= 112 1
imp 1327 1509
imp 1510 89
imp 1508 1511
imp 1512 89
imp 1513 89
imp 1321 1514
imp 1515 89
imp 1516 89
imp 1306 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
spec 1417 5 1184
= 17 17
imp 792 1527
imp 1528 797
imp 1529 89
imp 1530 89
imp 902 1531
imp 1532 89
imp 1533 89
imp 1437 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
spec 1523 5 1184
= 5 5
imp 1423 1541
imp 1424 104
imp 1543 89
imp 1542 1544
imp 1545 89
imp 1546 89
imp 624 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
spec 1537 1 1184
refl 5
law 1554
intro 1555
mp 1542 1184 1556
mp 1543 1557 1488
intro 1558
mp 1546 1484 1559
intro 1560
mp 1549 1483 1561
intro 1562
mp 1552 1553 1563
intro 1564
mp 1539 1540 1565
intro 1566
mp 1525 1526 1567
intro 1568
mp 1419 1184 1569
intro 1570
mp 1424 1506 1571
intro 1572
dne 1573
mp 1419 1184 1574
intro 1575
gen 1576
mp 1348 1363 1577
intro 1578
dne 1579
mp 1346 1184 1580
intro 1581
gen 1582
mp 1274 1291 1583
intro 1584
dne 1585
gen 1586
gen 1587
gen 1588
gen 1589
gen 1590
mp 921 1259 1591
intro 1592
= 7 168
imp 1594 89
all 1595
imp 1596 89
imp 1597 814
all 1598
= 169 563
imp 1600 89
all 1601
imp 1602 89
imp 1603 857
all 1604
all 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1599 1612
imp 867 1613
all 1614
= 7 0
imp 1616 89
all 1617
imp 1618 89
imp 1619 916
all 1620
= 169 0
imp 1622 89
all 1623
imp 1624 89
imp 325 959
imp 1625 1626
all 1627
all 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1621 1635
ind 867
= 0 318
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 307 1642
imp 1643 89
imp 1644 811
imp 1625 1645
all 1646
all 1647
imp 1648 89
all 1649
imp 1650 89
spec 1633 0 1184
* 168 0
s 1653
= 7 1654
imp 1655 89
all 1656
imp 1657 89
* 1 1654
+ 1659 5
= 0 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1658 1665
imp 1666 89
imp 1667 913
imp 1625 1668
all 1669
all 1670
spec 1649 0 1184
= 169 17
imp 1673 89
all 1674
imp 1675 89
spec 181 5 1184
= 2 17
imp 1678 89
all 1679
imp 1680 89
= 665 0
imp 1682 89
all 1683
imp 1684 89
= 665 5
imp 1686 89
all 1687
imp 1688 89
imp 97 1689
imp 1685 1690
= 562 17
imp 1692 89
all 1693
imp 1694 89
= 562 5
imp 1696 89
all 1697
imp 1698 89
imp 108 1699
imp 1695 1700
all 1701
spec 125 6 1184
spec 1702 0 1703
spec 1691 5 1704
mp 1625 1705 1184
spec 97 5 1184
mp 1681 1706 1707
mp 1676 1677 1708
intro 1709
dne 1710
intro 1711
intro 1712
gen 1713
gen 1714
mp 1671 1672 1715
intro 1716
mp 1651 1652 1717
intro 1718
intro 1719
mp 1636 1637 1720
imp 287 962
spec 1722 1 1184
= 25 168
imp 1724 89
all 1725
imp 1726 89
imp 121 186
imp 740 1728
= 665 17
imp 1730 89
all 1731
imp 1732 89
imp 108 1689
imp 1733 1734
all 1735
spec 125 193 1184
spec 1736 5 1737
spec 1729 6 1738
mp 379 1739 1184
spec 102 5 1184
mp 1727 1740 1741
mp 1597 1723 1742
intro 1743
gen 1744
mp 816 1184 1745
= 169 1364
imp 1747 89
all 1748
imp 1749 89
imp 1750 1004
all 1751
all 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
s 519
= 169 1760
imp 1761 89
all 1762
imp 1763 89
= 7 819
imp 1765 89
all 1766
imp 1767 89
+ 825 5
= 824 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1768 1774
imp 1775 89
imp 1776 800
imp 1777 89
imp 1778 89
imp 1053 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 325 1787
imp 1764 1788
all 1789
all 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
= 665 283
imp 1798 89
all 1799
imp 1800 89
= 7 561
imp 1802 89
all 1803
imp 1804 89
imp 856 89
all 1806
imp 1807 89
imp 1805 1808
spec 1809 17 1184
spec 92 168 1184
mp 1801 1810 1811
s 690
= 169 1813
imp 1814 89
all 1815
imp 1816 89
= 7 966
imp 1818 89
all 1819
imp 1820 89
+ 972 5
= 971 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1821 1827
imp 1828 89
imp 1829 800
imp 1830 89
imp 1831 89
imp 1112 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 325 1840
imp 1817 1841
all 1842
all 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
* 1364 5
s 1851
= 665 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 112
= 17 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
= 169 690
imp 1866 89
all 1867
imp 1868 89
imp 528 325
imp 1869 1870
all 1871
all 1872
imp 1873 89
imp 1865 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
* 1760 5
s 1882
= 665 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 112
= 17 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
= 169 723
imp 1897 89
all 1898
imp 1899 89
imp 1900 700
all 1901
all 1902
imp 1903 89
imp 1896 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 732 325
imp 683 1913
all 1914
all 1915
imp 1916 89
imp 679 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
all 1925
= 817 692
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 689 1931
imp 1932 89
imp 1933 325
imp 683 1934
all 1935
all 1936
imp 1937 89
imp 679 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
all 1946
all 1947
spec 715 17 1184
spec 1948 5 1949
spec 1926 112 1950
spec 1912 1 1951
s 723
= 169 1953
imp 1954 89
all 1955
imp 1956 89
* 561 1103
s 1958
= 169 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 17
= 1154 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
= 7 1039
imp 1973 89
all 1974
imp 1975 89
+ 1045 5
= 1044 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 1984 800
imp 1985 89
imp 1986 89
imp 1972 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 325 1995
imp 1957 1996
all 1997
all 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
s 817
= 169 2006
imp 2007 89
all 2008
imp 2009 89
* 561 1154
s 2011
= 169 2012
imp 2013 89
all 2014
imp 2015 89
v n16
* 1 2012
+ 2018 17
= 2017 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2016 2024
imp 2025 89
= 7 1098
imp 2027 89
all 2028
imp 2029 89
+ 1104 5
= 1103 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 800
imp 2039 89
imp 2040 89
imp 2026 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 325 2049
imp 2010 2050
all 2051
all 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
= 364 318
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 307 2064
imp 2065 89
imp 2066 1995
imp 1957 2067
all 2068
all 2069
imp 2070 89
all 2071
imp 2072 89
spec 2057 5 1184
spec 2071 1 1184
= 5 519
imp 2076 89
= 665 723
imp 2078 89
all 2079
imp 2080 89
* 283 519
s 2082
= 7 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 5
= 690 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
* 563 1103
s 2097
= 169 2098
imp 2099 89
all 2100
imp 2101 89
* 1 2098
+ 2103 17
= 1154 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
* 563 971
s 2112
= 7 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 5
= 1044 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
imp 2126 1332
imp 2127 89
imp 2128 89
imp 2111 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2096 2137
imp 2081 2138
= 169 817
imp 2140 89
all 2141
imp 2142 89
imp 732 2049
imp 2143 2144
all 2145
spec 2146 5 1184
spec 2139 1 2147
mp 1869 2148 1184
imp 732 1272
imp 2143 2150
all 2151
all 2152
= 169 824
imp 2154 89
all 2155
imp 2156 89
* 168 723
s 2158
= 7 2159
imp 2160 89
all 2161
imp 2162 89
* 1 2159
+ 2164 5
= 817 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2163 2170
imp 2171 89
imp 2172 528
imp 2157 2173
all 2174
all 2175
imp 624 2096
imp 2081 2177
imp 2176 2178
= 169 971
imp 2180 89
all 2181
imp 2182 89
* 168 817
s 2184
= 7 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 5
= 824 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 699
imp 2183 2199
all 2200
all 2201
imp 1272 732
imp 2143 2203
imp 2202 2204
all 2205
* 168 824
s 2207
= 7 2208
imp 2209 89
all 2210
imp 2211 89
* 1 2208
+ 2213 5
= 971 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2212 2219
imp 2220 89
imp 2221 732
imp 511 2222
all 2223
all 2224
imp 528 2172
imp 740 2226
imp 2225 2227
all 2228
all 2229
* 168 971
s 2231
= 7 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 5
= 1044 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
= 817 521
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 518 2250
imp 2251 89
imp 2245 2252
imp 511 2253
all 2254
all 2255
= 690 643
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 641 2261
imp 2262 89
imp 2263 2198
imp 740 2264
imp 2256 2265
all 2266
all 2267
all 2268
* 168 1044
s 2270
= 7 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 5
= 1103 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
imp 2284 528
imp 511 2285
all 2286
all 2287
imp 747 2221
imp 740 2289
imp 2288 2290
all 2291
all 2292
all 2293
all 2294
= 1154 725
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 722 2300
imp 2301 89
imp 2302 528
imp 511 2303
all 2304
all 2305
= 1044 521
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 518 2311
imp 2312 89
imp 747 2313
imp 740 2314
imp 2306 2315
all 2316
all 2317
all 2318
all 2319
all 2320
spec 756 512 1184
spec 2321 364 2322
spec 2295 112 2323
spec 2269 17 2324
spec 2230 519 2325
spec 2206 5 2326
spec 2179 1 2327
mp 2153 2328 1184
mp 1869 2329 1184
mp 325 2330 1184
mp 528 2149 2331
intro 2332
= 25 690
imp 2334 89
all 2335
imp 2336 89
imp 795 89
imp 2338 1689
imp 121 2339
spec 210 5 1184
spec 2340 519 2341
= 665 6
imp 2343 89
all 2344
imp 2345 89
imp 2346 121
spec 252 5 1184
spec 2347 519 2348
mp 1817 2349 1184
mp 2337 2342 2350
mp 2077 2351 1184
mp 1869 2333 2352
mp 1840 1184 2353
intro 2354
* 283 1103
s 2356
= 169 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 17
= 1154 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
* 283 971
s 2371
= 7 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 5
= 1044 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
imp 1423 1507
imp 1424 1509
imp 2387 89
imp 2386 2388
imp 2389 89
imp 2390 89
imp 2385 2391
imp 2392 89
imp 2393 89
imp 2370 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
= 1 17
subst 2403 5 519 1184 1555
s 824
* 2405 1103
s 2406
= 169 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 17
= 1154 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
* 2405 971
s 2421
= 7 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 5
= 1044 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
= 824 788
imp 2436 89
all 2437
imp 2438 89
imp 2439 37
imp 2439 89
imp 2441 795
imp 2442 89
imp 2440 2443
imp 2444 89
imp 2445 89
imp 2435 2446
imp 2447 89
imp 2448 89
imp 2420 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
* 1813 112
s 2458
= 7 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 5
= 127 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
+ 563 1
= 2473 2459
imp 2474 89
all 2475
imp 2476 89
+ 2464 364
= 127 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
+ 1364 1
* 1953 127
s 2487
= 2486 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 512
= 364 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
= 7 2488
imp 2502 89
all 2503
imp 2504 89
+ 2493 5
= 364 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2505 2511
imp 2512 89
= 364 1
imp 2513 2514
imp 2501 2515
* 2006 364
s 2517
= 169 2518
imp 2519 89
all 2520
imp 2521 89
* 1 2518
+ 2523 17
= 512 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2522 2529
imp 2530 89
= 7 2518
imp 2532 89
all 2533
imp 2534 89
+ 2523 5
= 512 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2535 2541
imp 2542 89
imp 2543 104
imp 2531 2544
all 2545
= 7 1455
imp 2547 89
all 2548
imp 2549 89
+ 1460 5
= 519 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2558 104
imp 1468 2559
all 2560
all 2561
= 690 462
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 460 2567
imp 2568 89
= 690 617
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 616 2574
imp 2575 89
imp 2576 104
imp 2569 2577
all 2578
all 2579
all 2580
spec 630 112 1184
spec 2581 17 2582
spec 2562 519 2583
spec 2546 127 2584
spec 2516 1 2585
mp 2485 2586 1184
= 169 425
imp 2588 89
all 2589
imp 2590 89
* 1 425
+ 2592 17
= 364 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
subst 2600 5 519 1184 1184
mp 2472 2587 2601
subst 2457 127 1 2602 1184
subst 2402 519 5 2404 2603
mp 1840 1184 2604
intro 2605
mp 2077 2355 2606
intro 2607
dne 2608
intro 2609
intro 2610
gen 2611
gen 2612
mp 1844 2075 2613
intro 2614
mp 2073 2074 2615
intro 2616
intro 2617
mp 1873 1184 1184
intro 2619
intro 2620
mp 1875 1184 2621
intro 2622
dne 2623
mp 1873 2618 2624
intro 2625
mp 1865 1184 1184
intro 2627
intro 2628
mp 1875 1184 2629
intro 2630
dne 2631
mp 1865 2626 2632
intro 2633
mp 1876 2634 1184
mp 2059 1184 2635
intro 2636
gen 2637
mp 1878 1184 2638
intro 2639
dne 2640
mp 2005 1184 2641
intro 2642
gen 2643
mp 1881 1952 2644
intro 2645
dne 2646
mp 1850 1184 2647
intro 2648
gen 2649
mp 1418 1812 2650
intro 2651
dne 2652
mp 1797 1184 2653
intro 2654
gen 2655
mp 862 1184 2656
intro 2657
dne 2658
mp 1759 1184 2659
intro 2660
gen 2661
mp 865 1746 2662
intro 2663
dne 2664
intro 2665
intro 2666
gen 2667
mp 1615 1721 2668
gen 2669
gen 2670
gen 2671
gen 2672
mp 872 1593 2673
intro 2674
imp 2096 89
all 2676
imp 732 89
all 2678
imp 2679 89
= 817 318
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 307 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
all 2690
spec 335 512 1184
spec 2691 364 2692
spec 2680 5 2693
= 169 2083
imp 2695 89
all 2696
imp 2697 89
+ 2088 17
= 690 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2698 2704
imp 2705 89
= 169 384
imp 2707 89
all 2708
imp 2709 89
* 1 384
+ 2711 17
= 512 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2710 2717
imp 2718 89
= 7 384
imp 2720 89
all 2721
imp 2722 89
+ 2711 5
= 512 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2723 2729
imp 2730 89
= 169 774
imp 2732 89
all 2733
imp 2734 89
+ 779 17
= 519 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
imp 787 104
imp 2743 2744
* 563 519
s 2746
= 169 2747
imp 2748 89
all 2749
imp 2750 89
* 1 2747
+ 2752 17
= 690 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2751 2758
imp 2759 89
= 7 2747
imp 2761 89
all 2762
imp 2763 89
+ 2752 5
= 690 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2771 89
imp 2772 104
imp 2760 2773
all 2774
* 283 690
s 2776
= 169 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 17
= 723 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
= 7 2777
imp 2791 89
all 2792
imp 2793 89
+ 2782 5
= 723 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
imp 2802 104
imp 2790 2803
all 2804
all 2805
= 817 462
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 460 2811
imp 2812 89
= 817 617
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 616 2818
imp 2819 89
imp 2820 104
imp 2813 2821
all 2822
all 2823
all 2824
spec 630 364 1184
spec 2825 127 2826
spec 2806 17 2827
spec 2775 1 2828
spec 2745 5 2829
= 665 127
imp 2831 89
all 2832
imp 2833 89
= 562 364
imp 2835 89
all 2836
imp 2837 89
imp 845 787
imp 2838 2839
imp 2172 699
imp 683 2841
all 2842
spec 2843 17 1184
spec 2840 1 2844
mp 2834 2845 1184
mp 2096 2846 1184
mp 2731 2830 2847
mp 2719 2848 1184
subst 845 1 5 2849 1184
mp 2706 1184 2850
intro 2851
gen 2852
mp 2677 2694 2853
intro 2854
dne 2855
intro 2856
intro 2857
intro 2858
gen 2859
gen 2860
gen 2861
gen 2862
gen 2863
gen 2864
gen 2865
mp 757 2675 2866
intro 2867
imp 363 268
imp 229 2869
all 2870
+ 364 17
+ 2872 1
= 2873 5
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2871 2878
imp 2879 89
imp 2880 89
imp 229 2881
imp 2882 89
imp 2883 89
all 2884
+ 512 112
+ 2886 1
= 2887 5
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 271 2892
imp 2893 89
imp 2894 89
imp 229 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
spec 281 113 1184
spec 2900 5 2901
* 563 5
s 2903
= 562 2904
imp 2905 89
all 2906
imp 2907 89
* 1 2904
+ 2909 127
= 17 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
= 169 519
imp 2918 89
all 2919
imp 2920 89
imp 2921 1913
all 2922
all 2923
imp 2924 89
imp 2917 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 699 650
imp 683 2934
all 2935
all 2936
imp 2937 89
all 2938
+ 364 1
= 2940 5
imp 2941 89
all 2942
imp 2943 89
= 8 364
imp 2945 89
all 2946
imp 2947 89
imp 2948 268
imp 229 2949
all 2950
+ 512 1
= 2952 5
imp 2953 89
all 2954
imp 2955 89
imp 732 650
imp 2921 2957
all 2958
all 2959
imp 2960 89
all 2961
imp 2962 89
imp 2956 2963
imp 2951 2964
imp 229 2965
+ 519 1
= 2967 5
imp 2968 89
all 2969
imp 2970 89
imp 2172 650
imp 511 2972
all 2973
all 2974
imp 2975 89
all 2976
imp 2977 89
imp 2971 2978
imp 271 2979
imp 229 2980
all 2981
+ 690 1
= 2983 5
imp 2984 89
all 2985
imp 2986 89
= 824 521
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 518 2992
imp 2993 89
imp 2994 650
imp 511 2995
all 2996
all 2997
imp 2998 89
all 2999
imp 3000 89
imp 2987 3001
imp 271 3002
imp 229 3003
all 3004
all 3005
spec 663 127 1184
spec 3006 112 3007
spec 2982 17 3008
spec 2966 1 3009
mp 229 3010 1184
mp 2871 3011 1184
= 2940 2872
imp 3013 89
all 3014
imp 3015 89
= 2952 2886
imp 3017 89
all 3018
imp 3019 89
imp 2891 2956
imp 3020 3021
= 2967 17
imp 3023 89
all 3024
imp 3025 89
imp 108 2971
imp 3026 3027
all 3028
+ 127 5
spec 125 127 1184
spec 3029 3030 3031
spec 3022 1 3032
= 3030 3030
spec 3014 5 1184
refl 3030
law 3036
mp 3034 3035 3037
intro 3038
mp 3016 3033 3039
mp 2877 3040 1184
mp 2944 3012 3041
= 2473 1852
imp 3043 89
all 3044
imp 3045 89
+ 1857 364
= 17 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3046 3052
imp 3053 89
imp 2172 325
imp 1869 3055
all 3056
all 3057
imp 3058 89
imp 3054 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
* 563 112
s 3068
= 562 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 127
= 5 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
= 127 1265
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 1263 3087
imp 3088 89
= 112 1265
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 1263 3094
imp 3095 89
imp 3089 3096
imp 2921 3097
all 3098
all 3099
imp 3100 89
imp 3082 3101
imp 3102 89
imp 3103 89
all 3104
imp 2948 416
imp 229 3106
all 3107
= 8 512
imp 3109 89
all 3110
imp 3111 89
imp 3112 497
imp 229 3113
all 3114
* 1364 127
s 3116
= 169 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 17
= 5 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
= 364 521
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 518 3135
imp 3136 89
imp 3137 535
imp 1869 3138
all 3139
all 3140
imp 3141 89
imp 3130 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 264 3147
imp 3115 3148
imp 493 3149
imp 264 368
imp 229 3151
all 3152
= 5 2712
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 2710 3158
imp 3159 89
= 512 692
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 689 3165
imp 3166 89
= 112 692
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 689 3172
imp 3173 89
imp 3167 3174
imp 511 3175
all 3176
all 3177
imp 3178 89
imp 3160 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 363 3184
imp 3153 3185
imp 359 3186
all 3187
spec 551 1 1184
spec 550 5 3189
spec 3188 112 3190
spec 3150 17 3191
mp 225 3192 1184
mp 3108 3193 1184
= 2887 17
imp 3195 89
all 3196
imp 3197 89
= 113 2886
imp 3199 89
all 3200
imp 3201 89
+ 519 127
= 128 3203
imp 3204 89
all 3205
imp 3206 89
+ 3203 1
= 3208 5
imp 3209 89
all 3210
imp 3211 89
imp 3212 635
imp 3207 3213
= 2940 17
imp 3215 89
all 3216
imp 3217 89
imp 108 2944
imp 3218 3219
all 3220
spec 125 17 1184
spec 3221 2872 3222
spec 3214 5 3223
+ 17 364
= 3225 2872
spec 3200 364 1184
+ 1 112
= 113 3228
spec 15 17 1184
spec 3229 364 3230
mp 3226 3227 3231
intro 3232
mp 3202 3224 3233
mp 3198 3234 1184
mp 117 3194 3235
= 2486 1883
imp 3237 89
all 3238
imp 3239 89
+ 1888 512
= 17 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3240 3246
imp 3247 89
imp 2198 325
imp 1900 3249
all 3250
all 3251
imp 3252 89
imp 3248 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
spec 3259 1 1184
imp 732 3096
imp 2921 3263
all 3264
all 3265
imp 3266 89
imp 3082 3267
imp 3268 89
spec 3062 17 1184
mp 3082 1184 1184
= 665 690
imp 3272 89
all 3273
imp 3274 89
= 364 2551
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 2550 3280
imp 3281 89
= 127 2551
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 2550 3287
imp 3288 89
imp 3282 3289
imp 3275 3290
= 364 692
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 689 3296
imp 3297 89
imp 3167 3298
imp 1900 3299
all 3300
spec 3301 5 1184
spec 3291 1 3302
mp 2921 3303 1184
* 283 723
s 3305
= 7 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 5
= 817 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
imp 3319 3282
imp 3275 3320
imp 2198 3167
imp 1900 3322
all 3323
spec 3324 5 1184
spec 3321 1 3325
mp 2921 3326 1184
mp 732 3327 1184
mp 3089 3304 3328
intro 3329
intro 3330
gen 3331
gen 3332
mp 3266 3271 3333
intro 3334
mp 3269 3270 3335
intro 3336
mp 3064 3262 3337
intro 3338
intro 3339
mp 3100 1184 1184
intro 3341
intro 3342
mp 3102 1184 3343
intro 3344
dne 3345
mp 3100 3340 3346
intro 3347
intro 3271
intro 3349
mp 3102 1184 3350
intro 3351
dne 3352
mp 3082 3348 3353
intro 3354
mp 3103 3355 1184
mp 3261 1184 3356
intro 3357
gen 3358
mp 3105 3236 3359
intro 3360
dne 3361
mp 3067 1184 3362
intro 3363
gen 3364
mp 2939 3042 3365
intro 3366
dne 3367
intro 3368
mp 2877 1184 1184
intro 3370
intro 3371
mp 2879 1184 3372
intro 3373
dne 3374
mp 2877 3369 3375
intro 3376
mp 2871 1184 1184
intro 3378
intro 3379
mp 2879 1184 3380
intro 3381
dne 3382
mp 2871 3377 3383
intro 3384
mp 2880 1184 1184
intro 3386
intro 3387
mp 2882 1184 3388
intro 3389
dne 3390
mp 2880 3385 3391
intro 3392
mp 229 1184 1184
intro 3394
intro 3395
mp 2882 1184 3396
intro 3397
dne 3398
mp 229 3393 3399
intro 3400
mp 2883 3401 1184
mp 2933 1184 3402
intro 3403
gen 3404
mp 2885 2902 3405
intro 3406
dne 3407
gen 3408
gen 3409
gen 3410
gen 3411
mp 716 2868 3412
intro 3413
= 169 127
imp 3415 89
all 3416
imp 3417 89
imp 699 3096
imp 3418 3419
all 3420
all 3421
imp 3422 89
all 3423
imp 3424 89
imp 264 3425
all 3426
= 25 17
imp 3428 89
all 3429
imp 3430 89
spec 3426 5 1184
spec 92 5 1184
mp 3431 3432 3433
intro 3434
= 169 561
imp 3436 89
all 3437
imp 3438 89
imp 3439 3419
all 3440
all 3441
imp 3442 89
all 3443
imp 3444 89
imp 423 3445
imp 3426 3446
all 3447
imp 1625 651
all 3449
all 3450
imp 3451 89
all 3452
imp 3453 89
imp 1681 3454
ind 3426
imp 1272 1644
imp 1625 3457
all 3458
all 3459
spec 3452 0 1184
mp 3460 3461 1715
intro 3462
intro 3463
mp 3455 3456 3464
mp 264 1184 1184
imp 732 535
imp 1603 3467
all 3468
all 3469
imp 3470 89
all 3471
imp 3472 89
imp 2558 89
all 3474
imp 699 89
all 3476
imp 3477 89
= 723 318
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 307 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
all 3488
spec 335 364 1184
spec 3489 127 3490
spec 3478 5 3491
imp 2172 3174
imp 1750 3493
all 3494
all 3495
imp 3496 89
all 3497
imp 3498 89
= 169 889
imp 3500 89
all 3501
imp 3502 89
+ 894 17
= 5 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3503 3509
imp 3510 89
imp 3298 3174
imp 683 3512
all 3513
all 3514
imp 3515 89
imp 3511 3516
imp 3517 89
imp 3518 89
all 3519
= 216 364
imp 3521 89
all 3522
imp 3523 89
= 59 512
imp 3525 89
all 3526
imp 3527 89
imp 2948 3528
imp 229 3529
all 3530
= 169 1308
imp 3532 89
all 3533
imp 3534 89
+ 1313 17
= 5 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3535 3541
imp 3542 89
= 512 725
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 722 3548
imp 3549 89
= 112 725
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 722 3555
imp 3556 89
imp 3550 3557
imp 2921 3558
all 3559
all 3560
imp 3561 89
imp 3543 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 2948 3567
imp 3531 3568
imp 3524 3569
= 216 512
imp 3571 89
all 3572
imp 3573 89
= 59 519
imp 3575 89
all 3576
imp 3577 89
imp 264 3578
imp 229 3579
all 3580
= 5 2699
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 2698 3586
imp 3587 89
= 519 2165
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 2163 3593
imp 3594 89
= 112 2165
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 2163 3600
imp 3601 89
imp 3595 3602
imp 511 3603
all 3604
all 3605
imp 3606 89
imp 3588 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3112 3612
imp 3581 3613
imp 3574 3614
all 3615
= 690 521
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 518 3621
imp 3622 89
imp 3623 535
imp 511 3624
all 3625
all 3626
imp 3627 89
imp 507 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 264 3633
imp 500 3634
imp 493 3635
all 3636
all 3637
spec 551 5 1184
spec 3638 112 3639
spec 3616 17 3640
spec 3570 1 3641
mp 359 3642 1184
= 8 519
imp 3644 89
all 3645
imp 3646 89
imp 3647 3528
imp 229 3648
spec 3649 1 1184
mp 229 3650 1184
= 128 512
imp 3652 89
all 3653
imp 3654 89
= 25 364
imp 3656 89
all 3657
imp 3658 89
imp 2944 108
imp 3659 3660
spec 125 1 1184
spec 124 112 3662
spec 3661 364 3663
mp 363 3664 1184
mp 3655 3665 1184
mp 3112 3651 3666
intro 3667
intro 3668
gen 3669
mp 371 3643 3670
= 2967 127
imp 3672 89
all 3673
imp 3674 89
imp 2987 108
imp 2337 3676
spec 124 512 3662
spec 3677 112 3678
= 8 690
imp 3680 89
all 3681
imp 3682 89
imp 948 3683
= 8 723
imp 3685 89
all 3686
imp 3687 89
imp 732 3688
all 3689
= 8 817
imp 3691 89
all 3692
imp 3693 89
imp 2687 3694
all 3695
all 3696
spec 556 512 1184
spec 3697 364 3698
spec 3690 17 3699
spec 3684 1 3700
mp 2558 3701 1184
mp 3647 3679 3702
mp 3675 3703 1184
mp 363 3671 3704
imp 2198 3557
imp 1764 3706
all 3707
all 3708
imp 3709 89
all 3710
imp 3711 89
spec 3710 1 1184
= 5 364
imp 3714 89
= 665 519
imp 3716 89
all 3717
imp 3718 89
= 512 2795
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 2794 3724
imp 3725 89
= 127 2795
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 2794 3731
imp 3732 89
imp 3726 3733
imp 3719 3734
= 364 2165
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 2163 3740
imp 3741 89
imp 3595 3742
imp 1869 3743
all 3744
spec 3745 5 1184
spec 3735 1 3746
mp 683 3747 1184
* 283 817
s 3749
= 7 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 5
= 824 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3763 3726
imp 3719 3764
imp 2221 3595
imp 1869 3766
all 3767
spec 3768 5 1184
spec 3765 1 3769
mp 683 3770 1184
mp 2172 3771 1184
mp 3298 3748 3772
intro 3773
= 25 512
imp 3775 89
all 3776
imp 3777 89
spec 2340 364 2341
spec 2347 364 2348
mp 1750 3780 1184
mp 3778 3779 3781
mp 3715 3782 1184
mp 683 3774 3783
mp 3174 1184 3784
intro 3785
* 6 690
s 3787
= 169 3788
imp 3789 89
all 3790
imp 3791 89
* 1 3788
+ 3793 17
= 127 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3792 3799
imp 3800 89
subst 2403 5 364 1184 1555
= 7 1366
imp 3803 89
all 3804
imp 3805 89
+ 1371 5
= 817 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3806 3812
imp 3813 89
* 1760 690
s 3815
= 7 3816
imp 3817 89
all 3818
imp 3819 89
* 1 3816
+ 3821 5
= 127 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3820 3827
imp 3828 89
= 562 1366
imp 3830 89
all 3831
imp 3832 89
+ 1371 127
= 817 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3833 3839
imp 3840 89
* 1760 817
s 3842
= 2473 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 364
= 824 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
= 7 3843
imp 3857 89
all 3858
imp 3859 89
+ 3848 5
= 824 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
= 127 1
imp 3868 3869
imp 3856 3870
* 1813 824
s 3872
= 169 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 17
= 971 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
= 7 3873
imp 3887 89
all 3888
imp 3889 89
+ 3878 5
= 971 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3890 3896
imp 3897 89
imp 3898 104
imp 3886 3899
all 3900
= 169 2372
imp 3902 89
all 3903
imp 3904 89
+ 2377 17
= 1044 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 2385 104
imp 3913 3914
all 3915
all 3916
= 1103 462
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 460 3922
imp 3923 89
= 1103 617
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 616 3929
imp 3930 89
imp 3931 104
imp 3924 3932
all 3933
all 3934
all 3935
spec 630 723 1184
spec 3936 690 3937
spec 3917 364 3938
spec 3901 112 3939
spec 3871 1 3940
mp 3841 3941 1184
mp 3814 3942 1184
subst 3829 112 1 3943 1184
intro 3944
* 6 817
s 3946
= 169 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 17
= 824 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
= 1 512
refl 364
law 3962
subst 3961 364 5 3802 3963
subst 3960 5 364 3964 1184
mp 3814 3945 3965
subst 3801 364 5 3802 3966
mp 3174 1184 3967
intro 3968
mp 3715 3786 3969
intro 3970
dne 3971
intro 3972
intro 3973
gen 3974
gen 3975
mp 3496 3713 3976
intro 3977
intro 3978
mp 3515 1184 1184
intro 3980
intro 3981
mp 3517 1184 3982
intro 3983
dne 3984
mp 3515 3979 3985
intro 3986
mp 3511 1184 1184
intro 3988
intro 3989
mp 3517 1184 3990
intro 3991
dne 3992
mp 3511 3987 3993
intro 3994
mp 3518 3995 1184
mp 3712 1184 3996
intro 3997
gen 3998
mp 3520 3705 3999
intro 4000
dne 4001
mp 3499 1184 4002
intro 4003
gen 4004
mp 3475 3492 4005
intro 4006
dne 4007
mp 3473 1184 4008
intro 4009
gen 4010
mp 3424 3466 4011
intro 4012
dne 4013
intro 4014
imp 186 108
imp 1727 4016
spec 124 193 3662
spec 4017 17 4018
spec 102 1 1184
mp 102 4019 4020
mp 423 4021 1184
mp 264 4015 4022
intro 4023
intro 4024
gen 4025
mp 3448 3465 4026
mp 3427 3435 4027
intro 4028
intro 4029
intro 4030
gen 4031
gen 4032
gen 4033
gen 4034
mp 664 3414 4035
intro 4036
+ 470 5
= 4038 364
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 616 4043
imp 4044 89
+ 470 17
= 4046 364
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 460 4051
imp 4052 89
= 665 889
imp 4054 89
all 4055
imp 4056 89
* 889 1
+ 4058 112
= 4059 512
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 4057 4064
imp 4065 89
+ 4058 5
= 4067 512
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 893 4072
imp 4073 89
imp 4074 795
imp 4066 4075
* 1308 1
+ 4077 17
= 4078 519
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 3535 4083
imp 4084 89
+ 4077 5
= 4086 519
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 1312 4091
imp 4092 89
imp 4093 104
imp 4085 4094
all 4095
= 587 690
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 586 4101
imp 4102 89
= 289 690
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 287 4108
imp 4109 89
imp 4110 104
imp 4103 4111
all 4112
all 4113
spec 606 127 1184
spec 4114 302 4115
spec 4096 5 4116
spec 4076 1 4117
imp 902 4074
* 514 1
+ 4120 5
= 4121 519
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 518 4126
imp 4127 89
imp 528 4128
all 4129
= 309 690
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 307 4135
imp 4136 89
imp 1284 4137
all 4138
all 4139
spec 611 127 1184
spec 4140 112 4141
spec 4130 17 4142
spec 4119 5 4143
mp 469 4144 1184
mp 4053 4118 4145
spec 4119 1 4143
mp 624 4147 1184
mp 4045 4146 4148
intro 4149
intro 4150
gen 4151
gen 4152
gen 4153
gen 4154
gen 4155
mp 631 4037 4156
intro 4157
mp 307 1184 1184
intro 4159
intro 4160
mp 324 1184 4161
intro 4162
dne 4163
mp 307 1184 4164
mp 322 1184 1184
intro 4166
intro 4167
mp 324 1184 4168
intro 4169
dne 4170
spec 4048 1 1184
* 428 5
+ 4173 17
= 4174 1
= 1 364
refl 127
law 4177
subst 4176 127 318 1184 4178
= 4174 42
= 470 461
spec 66 303 1184
spec 4181 1 4182
refl 309
law 4184
subst 4180 308 317 4183 4185
subst 4175 318 127 4179 4186
mp 310 4172 4187
intro 4188
mp 4050 1184 4189
intro 4190
gen 4191
mp 321 4171 4192
intro 4193
dne 4194
mp 313 4165 4195
intro 4196
intro 4197
gen 4198
gen 4199
gen 4200
gen 4201
mp 612 4158 4202
intro 4203
imp 573 89
all 4205
= 112 17
+ 568 17
= 569 4208
+ 1 127
= 4210 3228
= 127 112
imp 4211 4212
+ 1 364
= 4214 13
= 364 5
imp 4215 4216
all 4217
spec 46 112 1184
spec 4218 17 4219
spec 4213 568 4220
* 563 17
+ 4222 127
= 4223 1
= 512 1
* 563 1
+ 4226 112
+ 4222 112
= 4227 4228
imp 264 795
imp 121 4230
spec 214 5 1184
spec 4231 1 4232
= 665 563
imp 4234 89
all 4235
imp 4236 89
= 562 1364
imp 4238 89
all 4239
imp 4240 89
+ 2903 112
= 4242 512
+ 4226 127
= 4244 512
imp 4245 204
imp 4243 4246
imp 4241 4247
= 2473 1760
imp 4249 89
all 4250
imp 4251 89
+ 1851 127
= 4253 519
* 1364 1
+ 4255 364
= 4256 519
imp 4257 204
imp 4254 4258
imp 4252 4259
all 4260
= 2486 1813
imp 4262 89
all 4263
imp 4264 89
+ 1882 364
= 4266 690
* 1760 1
+ 4268 17
= 4269 690
imp 4270 204
imp 4267 4271
imp 4265 4272
all 4273
all 4274
= 562 1953
imp 4276 89
all 4277
imp 4278 89
* 1813 5
+ 4280 112
= 4281 723
* 1813 1
+ 4283 17
= 4284 723
imp 4285 204
imp 4282 4286
imp 4279 4287
all 4288
all 4289
all 4290
= 569 817
= 572 817
imp 4293 204
imp 4292 4294
imp 567 4295
all 4296
all 4297
all 4298
all 4299
spec 581 364 1184
spec 4300 127 4301
spec 4291 17 4302
spec 4275 112 4303
spec 4261 1 4304
spec 4248 5 4305
mp 4237 4306 1184
mp 573 4307 1184
mp 570 4308 1184
mp 108 4233 4309
= 2473 1364
imp 4311 89
all 4312
imp 4313 89
= 4223 512
= 4227 512
imp 4316 264
imp 4315 4317
imp 4314 4318
= 2486 1760
imp 4320 89
all 4321
imp 4322 89
+ 1851 364
= 4324 519
+ 4255 127
= 4326 519
imp 4327 204
imp 4325 4328
imp 4323 4329
all 4330
+ 1760 1
= 4332 1813
imp 4333 89
all 4334
imp 4335 89
+ 1882 512
= 4337 690
imp 4338 4271
imp 4336 4339
all 4340
all 4341
spec 4291 112 4302
spec 4342 17 4343
spec 4331 5 4344
spec 4319 1 4345
mp 567 4346 1184
mp 570 4347 1184
mp 573 4348 1184
mp 204 4310 4349
subst 2403 5 1 4350 1555
subst 1469 1 5 4351 1491
refl 4208
law 4353
subst 4229 5 1 4352 4354
= 1 4242
refl 572
law 4357
subst 4356 572 364 1184 4358
subst 4225 572 4208 4355 4359
subst 4224 364 4208 4360 1184
mp 4209 4221 4361
mp 4207 1184 4362
intro 4363
gen 4364
mp 4206 1184 4365
intro 4366
dne 4367
mp 37 1184 4368
intro 4369
gen 4370
mp 590 1184 4371
intro 4372
dne 4373
intro 4374
mp 598 1184 1184
intro 4376
intro 4377
mp 600 1184 4378
intro 4379
dne 4380
mp 598 4375 4381
intro 4382
mp 287 1184 1184
intro 4384
intro 4385
mp 600 1184 4386
intro 4387
dne 4388
mp 287 4383 4389
intro 4390
mp 601 4391 1184
intro 4392
mp 591 1184 1184
intro 4394
intro 4395
mp 593 1184 4396
intro 4397
dne 4398
mp 591 4393 4399
intro 4400
mp 586 1184 1184
intro 4402
intro 4403
mp 593 1184 4404
intro 4405
dne 4406
mp 586 4401 4407
intro 4408
mp 594 4409 1184
intro 4410
intro 4411
gen 4412
gen 4413
gen 4414
gen 4415
mp 607 4204 4416
intro 4417
s 4223
+ 4419 1
= 4420 4223
imp 4421 89
all 4422
imp 4423 89
spec 181 569 1184
+ 4242 1
= 4426 4223
imp 4427 89
all 4428
imp 4429 89
= 4420 4242
imp 4431 89
all 4432
imp 4433 89
* 1364 112
+ 4435 364
s 4436
+ 4437 1
* 1364 17
+ 4439 127
= 4438 4440
imp 4441 89
all 4442
imp 4443 89
+ 4440 1
= 4445 5
imp 4446 89
all 4447
imp 4448 89
= 4438 5
imp 4450 89
all 4451
imp 4452 89
imp 4449 4453
imp 4444 4454
* 1760 127
+ 4456 512
s 4457
+ 4458 1
= 4459 17
imp 4460 89
all 4461
imp 4462 89
= 4459 5
imp 4464 89
all 4465
imp 4466 89
imp 108 4467
imp 4463 4468
all 4469
s 569
spec 125 4471 1184
spec 4470 572 4472
spec 4455 569 4473
+ 4222 563
+ 4475 1
= 4476 4242
imp 4477 89
all 4478
imp 4479 89
= 4420 4475
imp 4481 89
all 4482
imp 4483 89
+ 4435 1364
= 4438 4485
imp 4486 89
all 4487
imp 4488 89
+ 4485 1
= 4490 5
imp 4491 89
all 4492
imp 4493 89
imp 4494 4453
imp 4489 4495
+ 568 561
spec 4470 4497 4472
spec 4496 572 4498
+ 4222 561
+ 4500 1
= 4501 4475
imp 4502 89
all 4503
imp 4504 89
= 4420 4500
imp 4506 89
all 4507
imp 4508 89
+ 4435 563
= 4438 4510
imp 4511 89
all 4512
imp 4513 89
+ 4510 1
= 4515 5
imp 4516 89
all 4517
imp 4518 89
imp 4519 4453
imp 4514 4520
+ 568 283
spec 4470 4522 4472
spec 4521 4497 4523
= 4471 4522
= 4419 1
imp 4526 4453
spec 110 4471 1184
spec 4527 4522 4528
= 1 4500
addS 568 112
law 4531
refl 4522
law 4533
subst 4530 4522 4471 4532 4534
mp 4525 4529 4535
mp 4509 4524 4536
+ 4222 1
= 4538 4222
imp 4539 89
all 4540
imp 4541 89
+ 4435 1
= 4543 4435
imp 4544 89
all 4545
imp 4546 89
= 2473 5
imp 4548 89
all 4549
imp 4550 89
+ 4435 5
= 4515 4552
imp 4553 89
all 4554
imp 4555 89
imp 4551 4556
imp 4547 4557
+ 4456 1
= 4559 4456
imp 4560 89
all 4561
imp 4562 89
+ 4456 17
+ 4564 1
+ 4456 5
= 4565 4566
imp 4567 89
all 4568
imp 4569 89
imp 108 4570
imp 4563 4571
all 4572
* 1813 364
+ 4574 1
= 4575 112
imp 4576 89
all 4577
imp 4578 89
+ 4574 17
+ 4580 1
= 4581 135
imp 4582 89
all 4583
imp 4584 89
imp 108 4585
imp 4579 4586
all 4587
all 4588
spec 144 568 1184
spec 4589 568 4590
spec 4573 283 4591
spec 4558 561 4592
spec 92 568 1184
mp 4542 4593 4594
mp 567 4595 1184
mp 4505 4537 4596
mp 4484 4499 4597
+ 2903 1
= 4599 4242
imp 4600 89
all 4601
imp 4602 89
= 4476 2903
imp 4604 89
all 4605
imp 4606 89
= 4490 4439
imp 4608 89
all 4609
imp 4610 89
+ 4439 1
= 4612 5
imp 4613 89
all 4614
imp 4615 89
imp 4616 4494
imp 4611 4617
+ 4456 1760
+ 4619 1
= 4620 17
imp 4621 89
all 4622
imp 4623 89
= 4620 5
imp 4625 89
all 4626
imp 4627 89
imp 108 4628
imp 4624 4629
all 4630
spec 125 4497 1184
spec 4631 571 4632
spec 4618 572 4633
* 563 168
+ 4635 1
= 4636 2903
imp 4637 89
all 4638
imp 4639 89
= 4476 4635
imp 4641 89
all 4642
imp 4643 89
* 1364 283
= 4490 4645
imp 4646 89
all 4647
imp 4648 89
+ 4645 1
= 4650 5
imp 4651 89
all 4652
imp 4653 89
imp 4654 4494
imp 4649 4655
* 561 6
spec 4631 4657 4632
spec 4656 571 4658
= 4497 4657
= 4475 1
imp 4661 4494
spec 110 4497 1184
spec 4662 4657 4663
= 1 4635
mulS 561 5
law 4666
refl 4657
law 4668
subst 4665 4657 4497 4667 4669
mp 4660 4664 4670
mp 4644 4659 4671
= 2473 563
imp 4673 89
all 4674
imp 4675 89
= 2486 1364
imp 4677 89
all 4678
imp 4679 89
= 4650 1851
imp 4681 89
all 4682
imp 4683 89
imp 1689 4684
imp 4680 4685
= 4332 1760
imp 4687 89
all 4688
imp 4689 89
* 1760 17
+ 4691 1
= 4692 1882
imp 4693 89
all 4694
imp 4695 89
imp 108 4696
imp 4690 4697
all 4698
+ 1813 1
= 4700 112
imp 4701 89
all 4702
imp 4703 89
* 1813 17
+ 4705 1
= 4706 148
imp 4707 89
all 4708
imp 4709 89
imp 108 4710
imp 4704 4711
all 4712
all 4713
spec 157 561 1184
spec 4714 561 4715
spec 4699 6 4716
spec 4686 1 4717
spec 92 561 1184
mp 4676 4718 4719
mp 186 4720 1184
mp 4640 4672 4721
mp 4607 4634 4722
= 572 572
spec 4601 17 1184
mp 4724 4725 4358
intro 4726
mp 4603 4723 4727
mp 4480 4598 4728
mp 4434 4474 4729
= 572 569
= 4242 1
imp 4732 4449
spec 110 572 1184
spec 4733 569 4734
= 1 4223
refl 569
law 4737
subst 4736 569 364 1184 4738
subst 4732 364 569 4739 1184
mp 4731 4735 4740
mp 4430 4730 4741
mp 4424 4425 4742
intro 4743
imp 204 89
spec 559 1 1184
spec 558 5 4746
mp 4745 4747 1184
mp 186 4744 4748
intro 4749
dne 4750
intro 4751
intro 4752
intro 4753
gen 4754
gen 4755
gen 4756
gen 4757
gen 4758
gen 4759
mp 582 4418 4760
intro 4761
imp 1469 89
spec 210 1 1184
spec 209 5 4764
imp 272 264
spec 206 5 1184
spec 4766 1 4767
mp 200 4768 1184
mp 204 4765 4769
imp 795 121
spec 110 5 1184
spec 4771 1 4772
subst 1469 1 5 1184 1491
mp 104 4773 4774
mp 108 1184 4775
intro 4776
mp 4763 4770 4777
intro 4778
gen 4779
gen 4780
mp 560 4762 4781
intro 4782
+ 5 317
= 4784 127
spec 3657 317 1184
* 5 428
+ 17 4787
= 4788 1
= 25 42
spec 15 5 1184
spec 4790 317 4791
subst 4789 318 127 4179 4792
mp 4785 4786 4793
intro 4794
mp 3659 1184 4795
intro 4796
gen 4797
mp 321 4171 4798
intro 4799
dne 4800
intro 4801
gen 4802
gen 4803
gen 4804
gen 4805
mp 557 4783 4806
intro 4807
= 7 127
imp 4809 89
all 4810
imp 4811 89
* 6 364
s 4813
* 4814 1
* 889 17
s 4816
= 4815 4817
imp 4818 89
all 4819
imp 4820 89
imp 4812 4821
all 4822
imp 4823 89
all 4824
imp 204 368
imp 229 4826
all 4827
* 6 512
s 4829
* 4830 1
* 1455 17
s 4832
= 4831 4833
imp 4834 89
all 4835
imp 4836 89
imp 423 4837
all 4838
imp 4839 89
all 4840
imp 4841 89
imp 4828 4842
imp 359 4843
spec 442 17 1184
spec 4844 5 4845
mp 493 4846 1184
mp 500 4847 1184
+ 894 112
= 5 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4057 4854
imp 4855 89
imp 699 3174
imp 683 4857
all 4858
all 4859
imp 4860 89
imp 4856 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
s 4173
* 427 364
+ 4868 17
* 4867 4869
+ 364 4870
= 4871 462
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 460 4876
imp 4877 89
* 1308 112
s 4879
* 1307 519
+ 4881 127
* 4880 4882
+ 519 4883
= 4884 521
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 518 4889
imp 4890 89
imp 528 4891
imp 511 4892
all 4893
all 4894
imp 4895 89
imp 4878 4896
imp 4897 89
s 308
* 302 127
+ 4900 5
* 4899 4901
+ 127 4902
spec 4864 4903 1184
= 25 427
imp 4905 89
all 4906
imp 4907 89
imp 121 2346
spec 175 5 1184
spec 4909 302 4910
= 128 427
imp 4912 89
all 4913
imp 4914 89
= 25 127
imp 4916 89
all 4917
imp 4918 89
= 113 364
imp 4920 89
all 4921
imp 4922 89
imp 2944 121
imp 4923 4924
= 128 17
imp 4926 89
all 4927
imp 4928 89
imp 108 635
imp 4929 4930
all 4931
spec 125 5 1184
spec 4932 112 4933
spec 4925 302 4934
mp 4919 4935 1184
* 51 127
+ 4937 1
= 4938 427
imp 4939 89
all 4940
imp 4941 89
= 128 4937
imp 4943 89
all 4944
imp 4945 89
* 51 364
= 2940 4947
imp 4948 89
all 4949
imp 4950 89
+ 4947 1
= 4952 5
imp 4953 89
all 4954
imp 4955 89
imp 4956 2944
imp 4951 4957
= 2952 17
imp 4959 89
all 4960
imp 4961 89
imp 108 2956
imp 4962 4963
all 4964
* 51 112
spec 125 112 1184
spec 4965 4966 4967
spec 4958 302 4968
= 112 4966
imp 3869 2944
spec 110 112 1184
spec 4971 4966 4972
= 1 4937
spec 56 112 1184
refl 4966
law 4976
subst 4974 4966 112 4975 4977
mp 4970 4973 4978
mp 4946 4969 4979
= 128 127
imp 4981 89
all 4982
imp 4983 89
= 216 283
imp 4985 89
all 4986
imp 4987 89
= 216 561
imp 4989 89
all 4990
imp 4991 89
= 4952 568
imp 4993 89
all 4994
imp 4995 89
imp 2944 4996
imp 4992 4997
= 216 563
imp 4999 89
all 5000
imp 5001 89
* 51 17
+ 5003 1
= 5004 2903
imp 5005 89
all 5006
imp 5007 89
imp 108 5008
imp 5002 5009
all 5010
= 5004 148
imp 5012 89
all 5013
imp 5014 89
imp 108 5015
imp 493 5016
all 5017
all 5018
spec 157 51 1184
spec 5019 168 5020
spec 5011 112 5021
spec 4998 112 5022
spec 220 17 1184
mp 4988 5023 5024
spec 92 112 1184
mp 4984 5025 5026
mp 4942 4980 5027
mp 4915 4936 5028
mp 4908 4911 5029
mp 460 1184 5030
* 1 4901
+ 5032 127
* 5033 303
+ 5034 5
= 4903 5035
spec 4873 5033 1184
s 470
* 5038 4869
+ 364 5039
* 1 4869
+ 5041 364
* 5042 428
+ 5043 17
= 5040 5044
s 4058
* 888 512
+ 5047 5
* 5046 5048
+ 512 5049
* 1 5048
+ 5051 512
* 5052 889
+ 5053 5
= 5050 5054
all 5055
s 4077
* 1307 17
+ 5058 5
* 5057 5059
+ 17 5060
* 1 5059
+ 5062 17
* 5063 1308
+ 5064 5
= 5061 5065
all 5066
all 5067
spec 455 302 1184
spec 5068 127 5069
spec 5056 5 5070
spec 5045 1 5071
mp 5036 5037 5072
intro 5073
mp 4875 5031 5074
intro 5075
mp 4878 1184 5076
= 4120 4883
imp 5078 89
all 5079
imp 5080 89
* 2083 1
= 5082 5
imp 5083 89
all 5084
imp 5085 89
+ 690 5
= 5087 2699
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 2698 5092
imp 5093 89
imp 5086 5094
imp 2706 5095
+ 5047 112
* 4817 5097
* 759 1
= 5099 5
imp 5100 89
all 5101
imp 5102 89
+ 723 5
= 5104 765
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 763 5109
imp 5110 89
imp 5103 5111
imp 772 5112
all 5113
= 169 3306
imp 5115 89
all 5116
imp 5117 89
+ 3311 17
= 817 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
* 3306 1
= 5127 5
imp 5128 89
all 5129
imp 5130 89
+ 817 5
= 5132 5119
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5118 5137
imp 5138 89
imp 5131 5139
imp 5126 5140
all 5141
all 5142
= 824 462
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 460 5148
imp 5149 89
+ 824 5
= 5151 462
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 460 5156
imp 5157 89
imp 474 5158
imp 5150 5159
all 5160
all 5161
all 5162
spec 488 512 1184
spec 5163 364 5164
spec 5143 5 5165
spec 5114 1 5166
spec 5096 5098 5167
mp 528 5168 1184
= 4120 4880
imp 5170 89
all 5171
imp 5172 89
* 1381 127
s 5174
= 5082 5175
imp 5176 89
all 5177
imp 5178 89
* 5175 5
= 5082 5180
imp 5181 89
all 5182
imp 5183 89
imp 5179 5184
= 5099 17
imp 5186 89
all 5187
imp 5188 89
= 5099 69
imp 5190 89
all 5191
imp 5192 89
imp 5189 5193
all 5194
spec 249 4814 1184
spec 5195 4817 5196
spec 5185 5097 5197
= 7 512
imp 5199 89
all 5200
imp 5201 89
* 6 519
s 5203
* 5204 1
= 5205 5175
imp 5206 89
all 5207
imp 5208 89
imp 5202 5209
spec 5210 5 1184
mp 511 5211 1184
mp 5173 5198 5212
mp 5081 5169 5213
intro 5214
intro 5215
gen 5216
gen 5217
mp 4895 5077 5218
intro 5219
mp 4898 4904 5220
intro 5221
mp 4866 1184 5222
intro 5223
gen 5224
mp 4825 4848 5225
intro 5226
dne 5227
intro 5228
intro 5229
intro 5230
gen 5231
gen 5232
gen 5233
gen 5234
mp 552 4808 5235
intro 5236
mp 460 1184 1184
intro 5238
intro 5239
mp 468 1184 5240
intro 5241
dne 5242
mp 460 1184 5243
mp 466 1184 1184
intro 5245
intro 5246
mp 468 1184 5247
intro 5248
dne 5249
+ 512 17
= 5251 4849
imp 5252 89
all 5253
imp 5254 89
= 4058 17
imp 5256 89
all 5257
+ 519 112
+ 1313 127
= 5259 5260
imp 5261 89
all 5262
imp 5263 89
* 8 889
+ 5265 112
= 5251 5266
spec 5262 8 1184
* 18 1308
+ 5269 127
= 3228 5270
* 5 889
+ 5272 112
= 1 519
refl 512
law 5275
subst 5274 512 5273 1184 5276
* 17 1308
+ 5278 127
+ 5279 1
= 5280 5270
= 1 112
* 1308 5
= 1 5283
refl 4058
law 5285
subst 5284 4058 17 1184 5286
refl 17
law 5288
subst 5282 17 4058 5287 5289
+ 5279 5283
= 5291 1
* 127 364
* 1 5293
* 1 364
* 5 5293
* 5 364
+ 5297 112
+ 5296 5298
+ 5 5299
+ 5295 5300
+ 5294 5301
+ 1 5302
= 1 5270
= 5270 1
+ 5296 5297
+ 5 5306
+ 5295 5307
+ 5294 5308
+ 1 5309
+ 5310 112
* 364 512
* 5 5312
* 5 512
* 17 5312
* 17 512
+ 5315 5316
+ 17 5317
+ 5314 5318
+ 5313 5319
+ 5 5320
+ 5321 127
= 5322 1
+ 5309 112
+ 1 5324
+ 5320 127
+ 5 5326
= 5327 8
= 5326 1
+ 5308 112
+ 5294 5330
+ 5319 127
+ 5313 5332
+ 5313 1
= 5333 5334
= 5332 1
+ 5307 112
+ 5295 5337
+ 5318 127
+ 5314 5339
+ 5314 1
= 5340 5341
= 5339 1
+ 5306 112
+ 5 5344
+ 5317 127
+ 17 5346
= 5347 25
+ 5317 1
+ 5316 1
+ 5315 5350
= 5349 5351
* 512 519
* 112 5353
+ 5354 5
+ 5355 1
+ 5354 8
= 5356 5357
all 5358
spec 23 5296 1184
spec 5359 5297 5360
spec 5352 112 5361
refl 5345
law 5363
subst 5348 5344 5299 5362 5364
+ 5318 1
+ 17 5349
= 5366 5367
+ 112 8
= 159 5369
all 5370
spec 23 5 1184
spec 5371 5306 5372
spec 5368 112 5373
subst 5343 5345 5300 5365 5374
refl 5338
law 5376
subst 5342 5337 5300 5375 5377
+ 5319 1
+ 5314 5366
= 5379 5380
* 17 519
+ 5382 5
+ 5383 1
+ 5382 8
= 5384 5385
all 5386
spec 23 5295 1184
spec 5387 5307 5388
spec 5381 112 5389
subst 5336 5338 5301 5378 5390
refl 5331
law 5392
subst 5335 5330 5301 5391 5393
+ 5320 1
+ 5313 5379
= 5395 5396
* 17 5353
+ 5398 5
+ 5399 1
+ 5398 8
= 5400 5401
all 5402
spec 23 5294 1184
spec 5403 5308 5404
spec 5397 112 5405
subst 5329 5331 5302 5394 5406
refl 5325
law 5408
subst 5328 5324 5302 5407 5409
+ 5321 1
+ 5 5395
= 5411 5412
spec 23 1 1184
spec 22 5309 5414
spec 5413 112 5415
subst 5323 5325 5303 5410 5416
= 5270 4210
= 5269 1
+ 5293 364
+ 51 5420
* 13 5421
+ 5 17
+ 5312 512
+ 51 5424
* 5423 5425
= 5426 1
+ 5294 5295
+ 1 5428
+ 5429 5307
+ 5313 5314
+ 5 5431
+ 5432 5318
= 5433 1
+ 5428 5307
+ 1 5435
+ 5431 5318
+ 5 5437
= 5438 8
+ 5431 1
+ 5313 5341
= 5440 5441
spec 5403 5295 5404
spec 5442 5307 5443
refl 5436
law 5445
subst 5439 5435 5309 5444 5446
+ 5432 1
+ 5 5440
= 5448 5449
spec 22 5428 5414
spec 5450 5307 5451
subst 5434 5436 5310 5447 5452
* 1 5421
* 5 5421
+ 5454 5455
* 5 5425
* 17 5425
+ 5457 5458
= 5459 1
+ 5429 5455
+ 5432 5458
= 5462 5448
= 5458 1
* 5 51
* 5 5420
+ 5465 5466
* 17 51
* 17 5424
+ 5468 5469
= 5470 1
+ 5 5466
+ 17 5469
= 5473 25
+ 5312 1
* 17 5475
+ 5315 70
= 5476 5477
* 112 8
+ 148 238
= 5479 5480
all 5481
spec 74 5 1184
spec 5482 5293 5483
spec 5478 364 5484
refl 5472
law 5486
subst 5474 5466 5306 5485 5487
+ 1 5469
= 5470 5489
spec 53 5 1184
refl 5467
law 5492
subst 5490 5465 5 5491 5493
subst 5471 5472 5307 5488 5494
* 17 216
+ 5468 70
= 5496 5497
spec 5482 51 5483
spec 5498 5420 5499
subst 5464 5467 5307 5495 5500
refl 5461
law 5502
subst 5463 5455 5307 5501 5503
+ 1 5458
= 5459 5505
= 5457 1
* 1 5420
+ 52 5508
* 5 5424
+ 5465 5510
= 5511 1
+ 1 5508
+ 5 5510
= 5514 8
* 5 5475
+ 5313 59
= 5516 5517
spec 74 1 1184
spec 73 5293 5519
spec 5518 364 5520
refl 5513
law 5522
subst 5515 5508 5428 5521 5523
+ 1 5510
= 5511 5525
spec 53 1 1184
refl 5509
law 5528
subst 5526 52 1 5527 5529
subst 5512 5513 5429 5524 5530
* 5 216
+ 5465 59
= 5532 5533
spec 73 51 5519
spec 5534 5420 5535
subst 5507 5509 5429 5531 5536
refl 5456
law 5538
subst 5506 5454 5429 5537 5539
subst 5460 5461 5430 5504 5540
* 5423 1
+ 59 70
= 5542 5543
spec 80 1 1184
spec 79 5 5545
spec 5544 5421 5546
subst 5427 5456 5430 5541 5547
subst 5427 5430 5310 5453 5548
* 13 889
* 5423 1308
= 5551 5542
= 1308 1
+ 5420 51
+ 5424 51
= 5555 1
+ 51 364
+ 5293 5557
+ 5312 216
+ 51 5475
= 5559 5560
+ 5353 8
+ 5353 1
+ 5 5563
= 5562 5564
all 5565
spec 34 5293 1184
spec 5566 51 5567
spec 5561 364 5568
+ 364 51
+ 5293 5570
+ 512 51
+ 5312 5572
= 5573 5475
+ 1 512
= 2952 5575
spec 15 364 1184
spec 5576 51 5577
refl 5571
law 5579
subst 5574 5570 5557 5578 5580
+ 5424 1
+ 5312 2952
= 5582 5583
+ 5353 5
+ 5585 1
= 5586 5562
all 5587
spec 23 5293 1184
spec 5588 364 5589
spec 5584 51 5590
subst 5556 5571 5558 5581 5591
subst 5556 5558 5421 5569 5592
s 5420
= 1 5555
+ 5420 0
s 5596
+ 5424 0
s 5598
= 5599 193
add0 5420
law 5601
refl 5597
law 5603
subst 5600 5596 5420 5602 5604
addS 5420 0
law 5606
subst 5556 5597 5594 5605 5607
refl 5554
law 5609
subst 5595 5554 5594 5608 5610
= 1308 193
= 1307 1
+ 51 127
* 5614 364
* 5557 512
= 5616 1
+ 364 5293
spec 5576 5293 5577
+ 4947 5293
* 51 512
+ 5621 5312
+ 1 5312
= 5622 5623
spec 56 364 1184
refl 5620
law 5626
subst 5624 4947 364 5625 5627
* 5557 1
* 364 1
+ 55 5630
= 5629 5631
+ 51 5
* 5633 1
+ 55 59
= 5634 5635
all 5636
spec 80 51 1184
spec 5637 127 5638
spec 5632 364 5639
subst 5617 5620 5618 5628 5640
subst 5617 5618 5420 5619 5641
* 1 512
= 1307 5643
= 563 1
+ 127 51
= 2940 4214
spec 15 127 1184
spec 5647 51 5648
= 1 5570
= 5570 1
+ 127 0
s 5652
+ 364 0
s 5654
= 5655 193
add0 127
law 5657
refl 5653
law 5659
subst 5656 5652 127 5658 5660
addS 127 0
law 5662
subst 5651 5653 561 5661 5663
refl 5646
law 5665
subst 5650 5646 561 5664 5666
subst 5645 5646 5614 5649 5667
refl 888
law 5669
subst 5644 561 5614 5668 5670
subst 5613 5615 5420 5642 5671
refl 889
law 5673
subst 5612 888 5420 5672 5674
subst 5553 5594 5554 5611 5675
subst 5553 5554 5421 5593 5676
refl 5550
law 5678
subst 5552 889 5421 5677 5679
= 5269 1313
spec 4790 1 4791
refl 5265
law 5683
subst 5681 8 13 5682 5684
subst 5419 5550 5422 5680 5685
subst 5419 5422 5310 5549 5686
refl 5266
law 5688
subst 5418 5265 5310 5687 5689
subst 5305 5311 5303 5417 5690
subst 5304 5266 5303 5691 5689
+ 5300 5429
+ 5316 127
+ 5315 5694
+ 17 5695
+ 5696 5432
= 5697 1
+ 5295 5299
+ 5294 5699
+ 1 5700
+ 5 5701
+ 5314 5695
+ 5313 5703
+ 5 5704
+ 17 5705
= 5706 1
+ 5 5700
+ 1 5708
+ 17 5704
+ 5 5710
= 5711 8
= 5710 1
+ 5 5699
+ 5294 5714
+ 17 5703
+ 5313 5716
= 5717 5334
+ 17 5341
+ 5314 25
= 5719 5720
+ 5 113
= 5369 5722
all 5723
spec 34 5 1184
spec 5724 5295 5725
spec 5721 5299 5726
refl 5715
law 5728
subst 5718 5714 5301 5727 5729
+ 17 5334
+ 5313 25
= 5731 5732
spec 5724 5294 5725
spec 5733 5699 5734
subst 5713 5715 5302 5730 5735
refl 5709
law 5737
subst 5712 5708 5302 5736 5738
spec 5724 1 5725
spec 32 5700 5740
subst 5707 5709 5303 5739 5741
+ 5299 5429
+ 5 5743
+ 5695 5432
+ 17 5745
= 5746 25
= 5745 1
+ 5295 5298
+ 5294 5749
+ 1 5750
+ 5296 5751
+ 5314 5694
+ 5313 5753
+ 5 5754
+ 5315 5755
= 5756 1
+ 5296 5750
+ 1 5758
+ 5315 5754
+ 5 5760
= 5761 8
= 5760 1
+ 5296 5749
+ 5294 5764
+ 5315 5753
+ 5313 5766
= 5767 5334
+ 5315 5341
+ 5315 1
+ 5314 5770
= 5769 5771
+ 5354 1
+ 5 5773
= 5357 5774
all 5775
spec 34 5296 1184
spec 5776 5295 5777
spec 5772 5298 5778
refl 5765
law 5780
subst 5768 5764 5699 5779 5781
+ 5315 5334
+ 5313 5770
= 5783 5784
spec 5776 5294 5777
spec 5785 5749 5786
subst 5763 5765 5700 5782 5787
refl 5759
law 5789
subst 5762 5758 5700 5788 5790
+ 5315 8
+ 5 5770
= 5792 5793
spec 5776 1 5777
spec 5794 5750 5795
subst 5757 5759 5701 5791 5796
+ 5298 5429
+ 5296 5798
+ 5694 5432
+ 5315 5800
= 5801 5770
= 5800 1
+ 5295 112
+ 5294 5804
+ 1 5805
+ 5297 5806
+ 5314 127
+ 5313 5808
+ 5 5809
+ 5316 5810
= 5811 1
+ 5297 5805
+ 1 5813
+ 5316 5809
+ 5 5815
= 5816 8
= 5815 1
+ 5297 5804
+ 5294 5819
+ 5316 5808
+ 5313 5821
= 5822 5334
+ 5316 5341
+ 5314 5350
= 5824 5825
* 112 519
+ 5827 8
+ 5827 1
+ 5 5829
= 5828 5830
all 5831
spec 34 5297 1184
spec 5832 5295 5833
spec 5826 112 5834
refl 5820
law 5836
subst 5823 5819 5749 5835 5837
+ 5316 5334
+ 5313 5350
= 5839 5840
spec 5832 5294 5833
spec 5841 5804 5842
subst 5818 5820 5750 5838 5843
refl 5814
law 5845
subst 5817 5813 5750 5844 5846
+ 5316 8
+ 5 5350
= 5848 5849
spec 5832 1 5833
spec 5850 5805 5851
subst 5812 5814 5751 5847 5852
+ 112 5429
+ 5297 5854
+ 127 5432
+ 5316 5856
= 5857 5350
= 5856 1
+ 112 5428
+ 1 5860
+ 127 5431
+ 5 5862
= 5863 8
= 5862 1
+ 112 5295
+ 5294 5866
+ 127 5314
+ 5313 5868
= 5869 5334
= 128 4210
spec 15 112 1184
spec 5871 5295 5872
refl 5867
law 5874
subst 5870 5866 5804 5873 5875
+ 127 5334
+ 5313 128
= 5877 5878
+ 364 8
+ 5 2940
= 5880 5881
all 5882
spec 34 112 1184
spec 5883 5294 5884
spec 5879 5295 5885
subst 5865 5867 5805 5876 5886
refl 5861
law 5888
subst 5864 5860 5805 5887 5889
+ 127 8
+ 5 128
= 5891 5892
spec 5883 1 5884
spec 5893 5428 5894
subst 5859 5861 5806 5890 5895
refl 5855
law 5897
subst 5858 5854 5806 5896 5898
+ 5694 1
+ 5316 128
= 5900 5901
+ 5827 5
+ 5903 1
= 5904 5828
all 5905
spec 23 5297 1184
spec 5906 112 5907
spec 5902 5429 5908
subst 5803 5855 5807 5899 5909
subst 5803 5807 5751 5853 5910
refl 5799
law 5912
subst 5802 5798 5751 5911 5913
+ 5695 1
+ 5315 5900
= 5915 5916
spec 5359 5298 5360
spec 5917 5429 5918
subst 5748 5799 5752 5914 5919
subst 5748 5752 5701 5797 5920
refl 5744
law 5922
subst 5747 5743 5701 5921 5923
+ 5696 1
+ 17 5915
= 5925 5926
spec 5371 5299 5372
spec 5927 5429 5928
subst 5698 5744 5702 5924 5929
subst 5698 5702 5303 5742 5930
+ 5300 4058
+ 5696 5283
= 5933 5925
= 5283 1
* 5421 1
* 5425 5
= 5937 1
* 5420 1
+ 55 5939
* 51 5
* 5424 5
+ 5941 5942
= 5943 1
+ 1 5939
+ 5 5942
= 5946 8
= 5942 1
* 5293 1
+ 5949 5630
* 5312 5
* 512 5
+ 5951 5952
= 5953 1
+ 5294 5630
+ 5313 5952
= 5956 5334
* 512 1
= 5958 5643
spec 66 364 1184
spec 5959 1 5960
refl 5955
law 5962
subst 5957 5630 5295 5961 5963
+ 1 5952
= 5953 5965
= 5951 1
* 127 5295
* 364 5314
= 5969 1
* 1 127
* 5971 364
* 5297 1
* 5 5630
= 5973 5974
spec 86 1 1184
spec 85 127 5976
spec 5975 364 5977
* 127 1
* 5979 364
* 364 5
* 5981 512
= 5982 5643
= 5630 5295
spec 66 127 1184
spec 5984 1 5985
refl 5980
law 5987
subst 5983 5979 5971 5986 5988
= 1 5982
* 5981 1
* 364 59
= 5991 5992
* 5952 1
* 512 59
= 5994 5995
all 5996
spec 86 127 1184
spec 5997 1 5998
spec 5993 364 5999
subst 5990 5980 5968 6000 5988
subst 5970 5980 5972 5989 6001
subst 5970 5972 5294 5978 6002
* 127 5630
* 364 5952
= 6005 5630
refl 6004
law 6007
subst 6006 5630 5295 5961 6008
* 5312 1
* 364 5958
= 6010 6011
spec 5997 364 5998
spec 6012 1 6013
subst 5967 6004 5968 6009 6014
subst 5967 5968 5294 6003 6015
refl 5950
law 6017
subst 5966 5949 5294 6016 6018
subst 5954 5955 5428 5964 6019
* 5424 1
+ 6010 5958
= 6021 6022
* 5585 1
* 5353 1
+ 6025 59
= 6024 6026
all 6027
spec 80 5293 1184
spec 6028 364 6029
spec 6023 1 6030
subst 5948 5950 5428 6020 6031
refl 5945
law 6033
subst 5947 5939 5428 6032 6034
+ 1 5942
= 5943 6036
spec 56 1 1184
refl 5940
law 6039
subst 6037 55 1 6038 6040
subst 5944 5945 5429 6035 6041
* 5425 1
+ 55 6021
= 6043 6044
spec 5637 5420 5638
spec 6045 1 6046
subst 5938 5940 5429 6042 6047
= 5283 64
subst 6049 889 5421 5677 5286
subst 5935 5936 5429 6048 6050
refl 5932
law 6052
subst 5934 4058 5429 6051 6053
+ 1 5283
= 5291 6055
= 5279 1
= 5279 4210
= 5278 1
= 5278 70
refl 5272
law 6061
subst 6060 889 5421 5677 6062
subst 6059 5455 5307 5501 6063
refl 5273
law 6065
subst 6058 5272 5307 6064 6066
subst 6057 5337 5300 5375 6067
+ 5273 4058
refl 6069
law 6070
subst 6056 5273 5300 6068 6071
subst 5292 5932 5693 6054 6072
subst 5292 5693 5303 5931 6073
subst 5292 5303 5266 5692 6074
subst 5281 4058 17 5290 6075
subst 5271 5273 512 5277 6076
mp 5267 5268 6077
intro 6078
mp 5264 1184 6079
intro 6080
gen 6081
mp 5258 1184 6082
intro 6083
dne 6084
mp 5255 1184 6085
intro 6086
gen 6087
mp 465 5250 6088
intro 6089
dne 6090
mp 479 5244 6091
intro 6092
intro 6093
intro 6094
gen 6095
gen 6096
gen 6097
gen 6098
gen 6099
mp 489 5237 6100
intro 6101
* 127 112
+ 6103 17
* 666 6104
+ 112 6105
= 6106 1
* 5 112
* 1 6108
* 17 112
* 1 6110
* 112 112
* 17 6112
* 1 6113
+ 17 6110
+ 5 6115
+ 6114 6116
+ 6111 6117
+ 6109 6118
+ 64 6119
* 5 6104
+ 6121 112
* 6122 561
+ 6123 17
= 1 6124
= 6124 1
+ 6114 6115
+ 6111 6127
+ 6109 6128
+ 64 6129
+ 6130 5
* 5 17
* 17 127
* 5 6133
* 112 127
* 5 6135
* 127 127
* 112 6137
* 5 6138
+ 112 6135
+ 6139 6140
+ 6136 6141
+ 6134 6142
+ 6132 6143
+ 6144 17
= 6145 1
+ 6129 5
+ 64 6147
+ 6143 17
+ 6132 6149
+ 6132 1
= 6150 6151
= 6149 1
+ 6128 5
+ 6109 6154
+ 6142 17
+ 6134 6156
+ 6134 1
= 6157 6158
= 6156 1
+ 6127 5
+ 6111 6161
+ 6141 17
+ 6136 6163
+ 6136 1
= 6164 6165
= 6163 1
+ 6115 5
+ 6114 6168
+ 6140 17
+ 6139 6170
+ 6139 1
= 6171 6172
= 6170 1
+ 5 6110
+ 17 6175
+ 112 25
+ 17 113
= 6177 6178
all 5893
spec 34 17 1184
spec 6180 5 6181
spec 6179 6110 6182
+ 6110 5
+ 17 6184
+ 6135 17
+ 112 6186
= 6187 113
+ 6135 1
+ 1 6135
= 6189 6190
spec 15 6110 1184
spec 6191 5 6192
refl 6185
law 6194
subst 6188 6184 6175 6193 6195
+ 6140 1
+ 112 6189
= 6197 6198
+ 3030 1
= 6200 5891
all 6201
spec 23 17 1184
spec 6202 6110 6203
spec 6199 5 6204
subst 6174 6185 6176 6196 6205
subst 6174 6176 6116 6183 6206
refl 6169
law 6208
subst 6173 6168 6116 6207 6209
+ 6141 1
+ 6139 6197
= 6211 6212
* 364 364
* 127 6214
* 17 6215
+ 6216 5
+ 6217 1
+ 6216 8
= 6218 6219
all 6220
spec 23 6114 1184
spec 6221 6115 6222
spec 6213 5 6223
subst 6167 6169 6117 6210 6224
refl 6162
law 6226
subst 6166 6161 6117 6225 6227
+ 6142 1
+ 6136 6211
= 6229 6230
* 17 5293
+ 6232 5
+ 6233 1
+ 6232 8
= 6234 6235
all 6236
spec 23 6111 1184
spec 6237 6127 6238
spec 6231 5 6239
subst 6160 6162 6118 6228 6240
refl 6155
law 6242
subst 6159 6154 6118 6241 6243
+ 6143 1
+ 6134 6229
= 6245 6246
* 112 364
* 17 6248
+ 6249 5
+ 6250 1
+ 6249 8
= 6251 6252
all 6253
spec 23 6109 1184
spec 6254 6128 6255
spec 6247 5 6256
subst 6153 6155 6119 6244 6257
refl 6148
law 6259
subst 6152 6147 6119 6258 6260
+ 6144 1
+ 6132 6245
= 6262 6263
+ 6184 1
+ 6110 8
= 6265 6266
all 6267
spec 23 64 1184
spec 6268 6129 6269
spec 6264 5 6270
subst 6146 6148 6120 6261 6271
= 6124 42
= 6123 1
+ 6111 17
+ 64 6275
+ 51 112
* 6276 6277
+ 6136 112
+ 6132 6279
* 6280 5614
= 6281 1
+ 64 6109
+ 6283 6128
+ 6132 6134
+ 6285 1
+ 6132 6158
= 6286 6287
spec 6268 6109 6269
spec 6288 6128 6289
* 64 6277
* 6275 6277
+ 6291 6292
* 6132 5614
* 6279 5614
+ 6294 6295
= 6296 1
+ 6283 6292
+ 6285 6295
= 6299 6286
= 6295 1
+ 6111 6114
+ 6302 6115
+ 6136 6139
+ 6304 1
+ 6136 6172
= 6305 6306
spec 6237 6114 6238
spec 6307 6115 6308
* 6111 6277
* 17 6277
+ 6310 6311
* 6136 5614
* 112 5614
+ 6313 6314
= 6315 1
+ 6302 6311
+ 6304 6314
= 6318 6305
= 6314 1
+ 5468 6110
* 112 51
+ 6322 6135
= 6323 6190
spec 53 17 1184
refl 6321
law 6326
subst 6324 5468 17 6325 6327
* 112 216
+ 6322 238
= 6329 6330
* 127 8
* 127 5
+ 6333 5979
= 6332 6334
all 6335
spec 74 17 1184
spec 6336 51 6337
spec 6331 112 6338
subst 6320 6321 6115 6328 6339
refl 6317
law 6341
subst 6319 6311 6115 6340 6342
+ 1 6314
= 6315 6344
= 6313 1
* 6111 51
* 6111 112
+ 6347 6348
* 6136 51
* 6136 127
+ 6350 6351
= 6352 1
+ 6111 6348
+ 6136 6351
= 6355 6165
= 6351 1
* 6110 112
* 1 6358
* 6135 127
* 5 6360
= 6361 59
* 6135 1
* 112 5979
= 6363 6364
* 6333 1
* 127 59
= 6366 6367
all 6368
spec 86 17 1184
spec 6369 112 6370
spec 6365 112 6371
refl 6359
law 6373
subst 6362 6358 6113 6372 6374
* 6136 1
* 5 6363
= 6376 6377
spec 85 6110 5976
spec 6378 112 6379
subst 6357 6359 6114 6375 6380
refl 6354
law 6382
subst 6356 6348 6114 6381 6383
+ 1 6351
= 6352 6385
spec 53 6111 1184
refl 6349
law 6388
subst 6386 6347 6111 6387 6389
subst 6353 6354 6302 6384 6390
* 6136 216
+ 6350 6376
= 6392 6393
* 6232 8
* 6232 5
* 6232 1
+ 6396 6397
= 6395 6398
all 6399
spec 74 6111 1184
spec 6400 51 6401
spec 6394 112 6402
subst 6346 6349 6302 6391 6403
refl 6312
law 6405
subst 6345 6310 6302 6404 6406
subst 6316 6317 6303 6343 6407
* 6279 1
+ 6376 238
= 6409 6410
* 6233 1
+ 6397 59
= 6412 6413
all 6414
spec 80 6111 1184
spec 6415 17 6416
spec 6411 6277 6417
subst 6301 6312 6303 6408 6418
subst 6301 6303 6128 6309 6419
refl 6298
law 6421
subst 6300 6292 6128 6420 6422
+ 1 6295
= 6296 6424
= 6294 1
* 64 51
* 64 112
+ 6427 6428
* 6132 51
* 6132 127
+ 6430 6431
= 6432 1
+ 64 6428
+ 6132 6431
= 6435 6151
* 6132 1
* 5 70
= 6437 6438
spec 85 5 5976
spec 6439 112 6440
refl 6434
law 6442
subst 6436 6428 6109 6441 6443
+ 1 6431
= 6432 6445
spec 53 64 1184
refl 6429
law 6448
subst 6446 6427 64 6447 6449
subst 6433 6434 6283 6444 6450
* 6132 216
+ 6430 6437
= 6452 6453
* 6110 8
* 6110 5
* 6110 1
+ 6456 6457
= 6455 6458
all 6459
spec 74 64 1184
spec 6460 51 6461
spec 6454 112 6462
subst 6426 6429 6283 6451 6463
refl 6293
law 6465
subst 6425 6291 6283 6464 6466
subst 6297 6298 6284 6423 6467
* 6280 1
+ 6437 6409
= 6469 6470
* 6184 1
+ 6457 59
= 6472 6473
all 6474
spec 80 64 1184
spec 6475 6275 6476
spec 6471 6277 6477
subst 6282 6293 6284 6468 6478
subst 6282 6284 6130 6290 6479
* 6276 283
* 6280 561
= 6482 6469
= 561 1
+ 112 51
spec 5871 51 5872
= 1 5646
= 5646 1
+ 112 0
s 6489
= 5653 193
add0 112
law 6492
refl 6490
law 6494
subst 6491 6489 112 6493 6495
addS 112 0
law 6497
subst 6488 6490 283 6496 6498
refl 6485
law 6500
subst 6487 6485 283 6499 6501
subst 6484 6485 6277 6486 6502
refl 6481
law 6504
subst 6483 283 6277 6503 6505
* 1 561
= 6123 6507
= 6122 1
+ 64 6111
+ 6510 17
+ 6132 6136
+ 6512 1
+ 6132 6165
= 6513 6514
spec 6268 6111 6269
spec 6515 17 6516
= 6122 3228
= 6121 1
* 1 6175
* 5 25
+ 6132 59
= 6521 6522
spec 73 5 5519
spec 6523 6110 6524
= 6121 59
= 6104 1
= 6104 42
= 5979 5971
spec 66 112 1184
spec 6529 17 6530
refl 445
law 6532
subst 6528 348 6110 6531 6533
subst 6527 6184 6175 6193 6534
refl 448
law 6536
subst 6526 445 6175 6535 6537
subst 6519 6520 6510 6525 6538
refl 449
law 6540
subst 6518 448 6510 6539 6541
subst 6509 6511 6276 6517 6542
refl 450
law 6544
subst 6508 449 6276 6543 6545
subst 6274 6481 6278 6506 6546
subst 6274 6278 6130 6480 6547
refl 451
law 6549
subst 6273 450 6130 6548 6550
subst 6126 6131 6120 6272 6551
subst 6125 451 6120 6552 6550
+ 6114 6175
+ 6111 6554
+ 6109 6555
+ 64 6556
+ 17 6557
+ 17 6135
+ 6139 6559
+ 6136 6560
+ 6134 6561
+ 6132 6562
+ 112 6563
= 6564 1
+ 17 6556
+ 64 6566
+ 112 6562
+ 6132 6568
= 6569 6151
= 6568 1
+ 17 6555
+ 6109 6572
+ 112 6561
+ 6134 6574
= 6575 6158
= 6574 1
+ 17 6554
+ 6111 6578
+ 112 6560
+ 6136 6580
= 6581 6165
= 6580 1
+ 6114 6176
+ 112 6559
+ 6139 6585
= 6586 6172
refl 6584
law 6588
subst 6587 6176 6116 6183 6589
+ 112 6172
+ 6139 113
= 6591 6592
spec 6180 6114 6181
spec 6593 6175 6594
subst 6583 6584 6117 6590 6595
refl 6579
law 6597
subst 6582 6578 6117 6596 6598
+ 112 6165
+ 6136 113
= 6600 6601
spec 6180 6111 6181
spec 6602 6554 6603
subst 6577 6579 6118 6599 6604
refl 6573
law 6606
subst 6576 6572 6118 6605 6607
+ 112 6158
+ 6134 113
= 6609 6610
spec 6180 6109 6181
spec 6611 6555 6612
subst 6571 6573 6119 6608 6613
refl 6567
law 6615
subst 6570 6566 6119 6614 6616
+ 112 6151
+ 6132 113
= 6618 6619
spec 6180 64 6181
spec 6620 6556 6621
subst 6565 6567 6120 6617 6622
= 6106 113
= 6105 1
* 1 112
+ 1 6626
+ 51 6627
* 6628 6175
* 5 127
+ 5 6630
+ 51 6631
* 6632 6559
= 6633 1
+ 6109 6302
+ 64 6635
+ 6175 6636
+ 6134 6304
+ 6132 6638
+ 6559 6639
= 6640 1
+ 6114 6110
+ 6111 6642
+ 6109 6643
+ 64 6644
+ 5 6645
+ 6139 6135
+ 6136 6647
+ 6134 6648
+ 6132 6649
+ 17 6650
= 6651 1
+ 5 6644
+ 64 6653
+ 17 6649
+ 6132 6655
= 6656 6151
= 6655 1
+ 5 6643
+ 6109 6659
+ 17 6648
+ 6134 6661
= 6662 6158
= 6661 1
+ 5 6642
+ 6111 6665
+ 17 6647
+ 6136 6667
= 6668 6165
+ 17 6172
+ 6139 25
= 6670 6671
spec 5724 6114 5725
spec 6672 6110 6673
refl 6666
law 6675
subst 6669 6665 6554 6674 6676
+ 17 6165
+ 6136 25
= 6678 6679
spec 5724 6111 5725
spec 6680 6642 6681
subst 6664 6666 6555 6677 6682
refl 6660
law 6684
subst 6663 6659 6555 6683 6685
+ 17 6158
+ 6134 25
= 6687 6688
spec 5724 6109 5725
spec 6689 6643 6690
subst 6658 6660 6556 6686 6691
refl 6654
law 6693
subst 6657 6653 6556 6692 6694
+ 17 6151
+ 6132 25
= 6696 6697
spec 5724 64 5725
spec 6698 6644 6699
subst 6652 6654 6557 6695 6700
+ 6110 6636
+ 5 6702
+ 6135 6639
+ 17 6704
= 6705 25
= 6704 1
+ 6110 6635
+ 64 6708
+ 6135 6638
+ 6132 6710
= 6711 6151
= 6710 1
+ 6110 6302
+ 6109 6714
+ 6135 6304
+ 6134 6716
= 6717 6158
= 6716 1
+ 6110 6114
+ 6111 6720
+ 6135 6139
+ 6136 6722
= 6723 6165
spec 6191 6114 6192
refl 6721
law 6726
subst 6724 6720 6642 6725 6727
+ 6135 6165
+ 6136 6189
= 6729 6730
+ 5293 8
+ 5293 1
+ 5 6733
= 6732 6734
all 6735
spec 34 6110 1184
spec 6736 6111 6737
spec 6731 6114 6738
subst 6719 6721 6643 6728 6739
refl 6715
law 6741
subst 6718 6714 6643 6740 6742
+ 6135 6158
+ 6134 6189
= 6744 6745
spec 6736 6109 6737
spec 6746 6302 6747
subst 6713 6715 6644 6743 6748
refl 6709
law 6750
subst 6712 6708 6644 6749 6751
+ 6135 6151
+ 6132 6189
= 6753 6754
spec 6736 64 6737
spec 6755 6635 6756
subst 6707 6709 6645 6752 6757
refl 6703
law 6759
subst 6706 6702 6645 6758 6760
+ 6559 1
+ 17 6189
= 6762 6763
spec 5371 6110 5372
spec 6764 6636 6765
subst 6641 6703 6646 6761 6766
subst 6641 6646 6557 6701 6767
* 51 6175
* 6627 6175
+ 6769 6770
* 51 6559
* 6631 6559
+ 6772 6773
= 6774 1
+ 6175 6770
+ 6559 6773
= 6777 6762
= 6773 1
+ 6109 6114
+ 6510 6780
+ 6134 6139
+ 6512 6782
= 6783 1
+ 6111 6780
+ 64 6785
+ 6136 6782
+ 6132 6787
= 6788 6151
+ 6136 6158
+ 6134 6165
= 6790 6791
+ 6232 1
+ 5 6793
= 6235 6794
all 6795
spec 34 6111 1184
spec 6796 6109 6797
spec 6792 6114 6798
refl 6786
law 6800
subst 6789 6785 6635 6799 6801
spec 6515 6780 6516
subst 6784 6786 6636 6802 6803
* 6626 6175
+ 6520 6805
* 5 6559
* 6630 6559
+ 6807 6808
= 6809 1
+ 6510 6805
+ 6512 6808
= 6812 6513
= 6808 1
* 6626 5
* 6626 6110
+ 6815 6816
* 6630 17
* 6630 6135
+ 6818 6819
= 6820 1
+ 6109 6816
+ 6134 6819
= 6823 6158
= 6819 1
* 112 6110
* 1 6826
* 127 6135
* 5 6828
= 6829 59
= 6828 1
* 348 112
* 6103 127
= 6833 5971
refl 6832
law 6835
subst 6834 348 6110 6531 6836
= 1 6833
* 6103 1
* 127 238
= 6839 6840
all 5993
spec 86 112 1184
spec 6842 17 6843
spec 6841 112 6844
subst 6838 6832 6826 6845 6836
subst 6831 6832 6358 6837 6846
subst 6831 6358 6113 6372 6847
refl 6827
law 6849
subst 6830 6826 6113 6848 6850
* 6630 1
* 5 5979
= 6852 6853
spec 85 112 5976
spec 6854 6110 6855
subst 6825 6827 6114 6851 6856
refl 6822
law 6858
subst 6824 6816 6114 6857 6859
+ 1 6819
= 6820 6861
= 6818 1
* 1 148
* 5 146
= 6865 59
spec 6529 5 6530
refl 6864
law 6868
subst 6866 148 6108 6867 6869
spec 6854 5 6855
subst 6863 6864 6109 6870 6871
refl 6817
law 6873
subst 6862 6815 6109 6872 6874
subst 6821 6822 6780 6860 6875
* 6630 25
+ 6818 6852
= 6877 6878
* 17 364
* 6880 8
* 6880 5
* 6880 1
+ 6882 6883
= 6881 6884
all 6885
spec 74 6626 1184
spec 6886 5 6887
spec 6879 6110 6888
subst 6814 6817 6780 6876 6889
refl 6811
law 6891
subst 6813 6805 6780 6890 6892
+ 1 6808
= 6809 6894
refl 6806
law 6896
subst 6895 6520 6510 6525 6897
subst 6810 6811 6781 6893 6898
* 6631 1
+ 59 6852
= 6900 6901
spec 79 6626 5545
spec 6902 6175 6903
subst 6779 6806 6781 6899 6904
subst 6779 6781 6636 6804 6905
refl 6776
law 6907
subst 6778 6770 6636 6906 6908
+ 1 6773
= 6774 6910
= 6772 1
* 51 6110
+ 5941 6913
* 51 6135
+ 5003 6915
= 6916 1
+ 5 6913
+ 17 6915
= 6919 25
spec 56 6110 1184
refl 6918
law 6922
subst 6920 6913 6110 6921 6923
+ 1 6915
= 6916 6925
spec 56 5 1184
refl 6914
law 6928
subst 6926 5941 5 6927 6929
subst 6917 6918 6175 6924 6930
* 51 25
+ 5003 55
= 6932 6933
* 51 8
+ 5941 55
= 6935 6936
all 6937
spec 74 51 1184
spec 6938 5 6939
spec 6934 6110 6940
subst 6912 6914 6175 6931 6941
refl 6771
law 6943
subst 6911 6769 6175 6942 6944
subst 6775 6776 6637 6909 6945
* 6632 1
+ 55 6900
= 6947 6948
spec 5637 6627 5638
spec 6949 6175 6950
subst 6634 6771 6637 6946 6951
subst 6634 6637 6557 6768 6952
* 6628 445
* 6632 6104
= 6955 6947
refl 6954
law 6957
subst 6956 445 6175 6535 6958
* 1 6104
= 6105 6960
= 666 1
+ 6627 51
+ 6631 51
= 6964 1
+ 51 6626
+ 1 6966
+ 5 216
+ 51 8
= 6968 6969
spec 34 1 1184
spec 33 51 6971
spec 6970 6626 6972
+ 6626 51
+ 1 6974
+ 6630 51
+ 5 6976
= 6977 8
+ 6630 1
+ 1 6630
= 6979 6980
spec 15 6626 1184
spec 6981 51 6982
refl 6975
law 6984
subst 6978 6974 6966 6983 6985
+ 6631 1
+ 5 6979
= 6987 6988
spec 22 6626 5414
spec 6989 51 6990
subst 6965 6975 6967 6986 6991
subst 6965 6967 6628 6973 6992
s 6627
= 1 6964
+ 6627 0
s 6996
+ 6631 0
s 6998
= 6999 193
add0 6627
law 7001
refl 6997
law 7003
subst 7000 6996 6627 7002 7004
addS 6627 0
law 7006
subst 6965 6997 6994 7005 7007
refl 6963
law 7009
subst 6995 6963 6994 7008 7010
= 666 193
= 568 1
* 6277 1
* 5614 5
= 7015 1
+ 55 238
+ 5941 6333
= 7018 1
+ 1 238
+ 5 6333
= 7021 8
spec 6529 1 6530
refl 7020
law 7024
subst 7022 238 6626 7023 7025
+ 1 6333
= 7018 7027
refl 7017
law 7029
subst 7028 55 1 6038 7030
subst 7019 7020 6627 7026 7031
* 5614 1
+ 55 5979
= 7033 7034
spec 5637 112 5638
spec 7035 1 7036
subst 7016 7017 6627 7032 7037
= 568 64
refl 288
law 7040
subst 7039 283 6277 6503 7041
subst 7013 7014 6627 7038 7042
refl 444
law 7044
subst 7012 288 6627 7043 7045
subst 6962 6994 6963 7011 7046
subst 6962 6963 6628 6993 7047
refl 446
law 7049
subst 6961 444 6628 7048 7050
subst 6625 6954 6629 6959 7051
subst 6625 6629 6557 6953 7052
refl 447
law 7054
subst 6624 446 6557 7053 7055
subst 6107 6558 6120 6623 7056
subst 6107 6120 451 6553 7057
gen 7058
gen 7059
gen 7060
gen 7061
mp 456 6102 7062
intro 7063
imp 423 4821
all 7065
imp 7066 89
all 7067
imp 7068 89
imp 204 7069
all 7070
spec 7070 1 1184
spec 92 1 1184
mp 92 7072 7073
intro 7074
imp 287 4821
all 7076
imp 7077 89
all 7078
imp 7079 89
imp 379 7080
imp 7070 7081
all 7082
imp 1619 434
all 7084
imp 7085 89
all 7086
imp 7087 89
imp 97 7088
ind 7070
* 6 112
s 7091
* 7092 1
* 303 0
s 7094
= 7093 7095
imp 7096 89
all 7097
imp 7098 89
imp 1619 7099
all 7100
spec 7086 0 1184
spec 181 1 1184
imp 97 186
imp 1625 7104
spec 1736 0 1737
spec 7105 1 7106
mp 1619 7107 1184
spec 97 1 1184
mp 97 7108 7109
mp 180 7103 7110
intro 7111
dne 7112
intro 7113
gen 7114
mp 7101 7102 7115
intro 7116
intro 7117
mp 7089 7090 7118
spec 4017 5 4018
mp 102 7120 4020
mp 379 7121 1184
mp 204 1184 7122
* 1308 17
s 7124
= 4831 7125
imp 7126 89
all 7127
imp 7128 89
imp 1805 7129
all 7130
imp 7131 89
all 7132
imp 7133 89
* 384 5
= 7135 5046
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
= 113 112
imp 7142 89
all 7143
imp 7144 89
* 514 5
= 7146 5057
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 4812 7153
imp 4984 7154
imp 3531 7155
imp 3524 7156
imp 3112 3578
imp 229 7158
all 7159
* 685 5
s 5082
= 7161 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 379 7169
imp 3659 7170
imp 7160 7171
imp 3574 7172
all 7173
= 216 519
imp 7175 89
all 7176
imp 7177 89
= 59 690
imp 7179 89
all 7180
imp 7181 89
imp 363 7182
imp 229 7183
all 7184
* 718 5
* 2777 1
s 7187
= 7186 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 379 7195
imp 375 7196
imp 7185 7197
imp 7178 7198
all 7199
all 7200
spec 400 112 1184
spec 7201 17 7202
spec 7174 17 7203
spec 7157 5 7204
mp 359 7205 1184
mp 371 7206 1184
spec 92 17 1184
mp 7145 7207 7208
mp 740 7209 1184
= 7 563
imp 7211 89
all 7212
imp 7213 89
* 1381 17
s 7215
= 5205 7216
imp 7217 89
all 7218
imp 7219 89
imp 7214 7220
all 7221
imp 7222 89
all 7223
imp 7224 89
= 7 1364
imp 7226 89
all 7227
imp 7228 89
* 3788 1
* 3816 17
s 7231
= 7230 7232
imp 7233 89
all 7234
imp 7235 89
imp 7229 7236
all 7237
imp 7238 89
all 7239
imp 7240 89
* 127 7216
+ 7242 17
* 1381 7243
s 7244
= 5205 7245
imp 7246 89
all 7247
imp 7248 89
imp 7214 7249
all 7250
* 17 5046
+ 7252 1
spec 7239 7253 1184
* 718 1
= 7255 5
imp 7256 89
all 7257
imp 7258 89
s 5283
* 4880 7260
* 112 7260
+ 7262 5
* 1308 7263
s 7264
= 1 7245
* 1381 1
s 7267
* 127 7268
+ 7269 1
* 1381 7270
s 7271
* 5175 7268
= 7272 7273
* 3816 1
s 7275
* 5 7276
+ 7277 1
* 3816 7278
s 7279
* 3816 5
s 7281
* 7282 7276
= 7280 7283
all 7284
spec 411 1308 1184
spec 7285 112 7286
spec 7274 5 7287
refl 7265
law 7289
subst 7266 7265 7261 7288 7290
= 1 127
imp 7292 89
* 5175 7216
= 5205 7294
imp 7295 89
all 7296
imp 7297 89
* 3816 364
s 7299
= 7255 7300
imp 7301 89
all 7302
imp 7303 89
* 7300 5
= 7255 7305
imp 7306 89
all 7307
imp 7308 89
imp 7304 7309
= 5127 17
imp 7311 89
all 7312
imp 7313 89
= 5127 69
imp 7315 89
all 7316
imp 7317 89
imp 7314 7318
all 7319
* 193 512
s 7321
spec 249 7322 1184
spec 7320 4880 7323
spec 7310 7260 7324
= 7 364
imp 7326 89
all 7327
imp 7328 89
= 7230 7300
imp 7330 89
all 7331
imp 7332 89
imp 5202 7333
spec 7334 1 1184
spec 209 127 4764
spec 252 1 1184
spec 251 127 7337
mp 7214 7338 1184
mp 2948 7336 7339
mp 7293 7340 1184
mp 7329 7335 7341
mp 5209 7325 7342
mp 7298 1184 7343
intro 7344
* 3816 112
s 7346
* 7300 7347
= 7230 7348
imp 7349 89
all 7350
imp 7351 89
subst 1469 1 127 1184 1491
* 1364 690
s 7354
* 7355 1
= 7356 5
imp 7357 89
all 7358
imp 7359 89
* 7260 4880
= 1 7294
* 5175 1
* 1 5175
= 7363 7364
spec 66 4880 1184
spec 7365 7260 7366
refl 7261
law 7368
subst 7362 7261 7361 7367 7369
* 2747 1
= 7371 7216
imp 7372 89
all 7373
imp 7374 89
= 7356 7347
imp 7376 89
all 7377
imp 7378 89
* 7347 5
= 7356 7380
imp 7381 89
all 7382
imp 7383 89
imp 7379 7384
* 1760 723
s 7386
* 7387 1
= 7388 17
imp 7389 89
all 7390
imp 7391 89
= 7388 69
imp 7393 89
all 7394
imp 7395 89
imp 7392 7396
all 7397
spec 249 774 1184
spec 7398 7260 7399
spec 7385 4880 7400
* 774 17
= 7402 7260
spec 7373 17 1184
mp 7403 7404 1184
intro 7405
mp 7375 7401 7406
subst 7360 7361 7261 7370 7407
subst 7352 127 1 7353 7408
mp 7298 1184 7409
intro 7410
mp 7293 7345 7411
intro 7412
dne 7413
subst 7259 7261 7265 7291 7414
intro 7415
gen 7416
mp 7251 7254 7417
intro 7418
mp 7241 1184 7419
intro 7420
gen 7421
mp 7138 1184 7422
intro 7423
dne 7424
mp 7225 1184 7425
intro 7426
gen 7427
mp 7141 7210 7428
intro 7429
dne 7430
mp 7134 1184 7431
intro 7432
gen 7433
mp 7068 7123 7434
intro 7435
dne 7436
intro 7437
intro 7438
gen 7439
mp 7083 7119 7440
mp 7071 7075 7441
intro 7442
intro 7443
gen 7444
gen 7445
mp 443 7064 7446
intro 7447
s 148
* 17 7449
+ 7450 5
* 112 7451
s 7452
= 7453 1
* 17 17
* 5 7455
* 1 7456
* 1 17
+ 7458 6132
+ 7457 7459
+ 51 7460
s 348
* 7462 7449
= 1 7463
= 7463 1
+ 51 6132
+ 51 7458
* 7466 7467
+ 51 6110
+ 51 6108
* 7469 7470
= 7471 1
+ 7457 6132
+ 7467 7473
* 5 6113
+ 7475 6110
+ 7470 7476
= 7477 1
+ 7458 7473
+ 51 7479
+ 6108 7476
+ 51 7481
= 7482 216
+ 7475 1
+ 6108 7484
+ 6108 1
+ 7475 7486
= 7485 7487
+ 6133 8
+ 6133 1
+ 5 7490
= 7489 7491
all 7492
spec 34 7458 1184
spec 7493 7457 7494
spec 7488 6132 7495
refl 7480
law 7497
subst 7483 7479 7460 7496 7498
+ 7470 1
+ 51 7486
= 7500 7501
+ 5633 1
= 7503 6969
all 7504
spec 23 51 1184
spec 7505 7458 7506
spec 7502 7473 7507
subst 7478 7480 7461 7499 7508
* 51 7467
* 6132 7467
+ 7510 7511
* 51 7470
* 6110 7470
+ 7513 7514
= 7515 1
+ 7467 7511
+ 7470 7514
= 7518 7500
= 7514 1
+ 6132 7457
+ 6110 1
+ 1 6110
= 7522 7523
spec 15 6132 1184
spec 7524 7457 7525
* 6132 7458
+ 6430 7527
* 6110 51
* 6110 6108
+ 7529 7530
= 7531 1
+ 6132 7527
+ 6110 7530
= 7534 7522
= 7530 1
* 1 7455
* 5 7537
* 5 6112
* 17 7539
= 7540 1
* 64 7455
spec 6439 7455 6440
* 59 7455
* 69 6112
* 1 6112
= 7545 7546
= 70 7458
spec 66 5 1184
spec 7548 1 7549
refl 7544
law 7551
subst 7547 59 64 7550 7552
= 1 7545
* 148 1
* 112 59
= 7555 7556
all 7557
spec 86 5 1184
spec 7558 1 7559
spec 84 7455 7560
subst 7554 7544 7538 7561 7552
subst 7541 7544 7542 7553 7562
subst 7541 7542 7457 7543 7563
* 17 7458
* 5 7565
* 112 6108
* 17 7567
= 7568 70
= 7567 1
* 7458 17
* 6108 1
* 5 238
= 7572 7573
spec 85 17 5976
spec 7574 17 7575
* 70 17
* 148 112
= 7578 6626
= 238 6626
spec 66 17 1184
spec 7580 1 7581
refl 7577
law 7583
subst 7579 70 7458 7582 7584
= 1 7578
spec 6369 1 6370
spec 7557 17 7587
subst 7586 7577 7565 7588 7584
subst 7570 7577 7571 7585 7589
subst 7570 7571 7537 7576 7590
refl 7566
law 7592
subst 7569 7565 7537 7591 7593
* 17 238
= 6457 7595
spec 7558 17 7559
spec 7596 7458 7597
subst 7536 7566 7538 7594 7598
subst 7536 7538 7457 7564 7599
refl 7533
law 7601
subst 7535 7527 7457 7600 7602
+ 1 7530
= 7531 7604
spec 53 6132 1184
refl 7528
law 7607
subst 7605 6430 6132 7606 7608
subst 7532 7533 7521 7603 7609
* 6110 216
+ 7529 6457
= 7611 7612
* 6135 8
* 6135 5
+ 7615 6363
= 7614 7616
all 7617
spec 74 6132 1184
spec 7618 51 7619
spec 7613 7458 7620
subst 7520 7528 7521 7610 7621
subst 7520 7521 7473 7526 7622
refl 7517
law 7624
subst 7519 7511 7473 7623 7625
+ 1 7514
= 7515 7627
= 7513 1
* 51 51
* 51 7458
+ 7630 7631
* 51 6108
+ 7630 7633
= 7634 1
+ 51 7631
+ 51 7633
= 7637 216
spec 56 7458 1184
refl 7636
law 7640
subst 7638 7631 7458 7639 7641
+ 1 7633
= 7634 7643
spec 56 51 1184
refl 7632
law 7646
subst 7644 7630 51 7645 7647
subst 7635 7636 7467 7642 7648
* 51 216
+ 7630 55
= 7650 7651
spec 6938 51 6939
spec 7652 7458 7653
subst 7629 7632 7467 7649 7654
refl 7512
law 7656
subst 7628 7510 7467 7655 7657
subst 7516 7517 7474 7626 7658
* 7469 1
+ 55 6457
= 7660 7661
spec 5637 6132 5638
spec 7662 7467 7663
subst 7472 7512 7474 7659 7664
subst 7472 7474 7461 7509 7665
* 7466 402
* 7469 7449
= 7668 7660
= 7449 1
+ 7458 51
+ 1 6108
= 7486 7672
spec 15 7458 1184
spec 7673 51 7674
s 7458
+ 6108 51
= 1 7677
= 7677 1
+ 7458 0
s 7680
+ 6108 0
s 7682
= 7683 193
add0 7458
law 7685
refl 7681
law 7687
subst 7684 7680 7458 7686 7688
addS 7458 0
law 7690
subst 7679 7681 7676 7689 7691
refl 7671
law 7693
subst 7678 7671 7676 7692 7694
= 7449 193
refl 402
law 7697
subst 7696 70 7458 7582 7698
subst 7670 7676 7671 7695 7699
subst 7670 7671 7467 7675 7700
refl 7667
law 7702
subst 7669 402 7467 7701 7703
* 1 7449
= 7463 7705
= 7462 1
+ 6132 51
spec 7524 51 7525
s 6132
+ 6110 51
= 1 7711
= 7711 1
+ 6132 0
s 7714
+ 6110 0
s 7716
= 7717 193
add0 6132
law 7719
refl 7715
law 7721
subst 7718 7714 6132 7720 7722
addS 6132 0
law 7724
subst 7713 7715 7710 7723 7725
refl 7708
law 7727
subst 7712 7708 7710 7726 7728
= 7462 193
spec 7580 5 7581
refl 407
law 7732
subst 7730 69 6132 7731 7733
subst 7707 7710 7708 7729 7734
subst 7707 7708 7466 7709 7735
refl 408
law 7737
subst 7706 407 7466 7736 7738
subst 7465 7667 7468 7704 7739
subst 7465 7468 7461 7666 7740
subst 7464 408 7461 7741 7738
+ 7460 51
+ 6108 6110
+ 7475 7744
+ 7745 51
= 7746 1
+ 51 7459
+ 7457 7748
+ 7475 216
+ 51 7484
= 7750 7751
* 17 6138
+ 7753 8
+ 7753 1
+ 5 7755
= 7754 7756
all 7757
spec 34 7457 1184
spec 7758 51 7759
spec 7752 7459 7760
+ 7459 51
+ 7457 7762
+ 7744 51
+ 7475 7764
= 7765 7484
= 7764 1
+ 7458 7466
+ 6108 216
= 7769 7501
spec 7493 51 7494
spec 7770 6132 7771
+ 7458 7708
+ 6108 7711
= 7774 7486
refl 7773
law 7776
subst 7775 7708 7466 7709 7777
+ 7744 1
+ 6108 7522
= 7779 7780
+ 6133 5
+ 7782 1
= 7783 7489
all 7784
spec 23 7458 1184
spec 7785 6132 7786
spec 7781 51 7787
subst 7767 7773 7768 7778 7788
subst 7767 7768 7748 7772 7789
refl 7763
law 7791
subst 7766 7762 7748 7790 7792
+ 7745 1
+ 7475 7779
= 7794 7795
+ 7753 5
+ 7797 1
= 7798 7754
all 7799
spec 23 7457 1184
spec 7800 7459 7801
spec 7796 51 7802
subst 7747 7763 7749 7793 7803
subst 7747 7749 7461 7761 7804
s 7460
= 1 7746
+ 7460 0
s 7808
+ 7745 0
s 7810
= 7811 193
add0 7460
law 7813
refl 7809
law 7815
subst 7812 7808 7460 7814 7816
addS 7460 0
law 7818
subst 7747 7809 7806 7817 7819
refl 7743
law 7821
subst 7807 7743 7806 7820 7822
= 7453 193
= 7452 1
* 1 6132
+ 7826 5
+ 1 7827
* 17 7828
* 5 6110
+ 7830 17
+ 5 7831
* 112 7832
= 7833 1
* 17 7827
+ 70 7835
* 112 7831
+ 148 7837
= 7838 1
+ 7458 7835
+ 6108 7837
= 7841 7486
= 7837 1
* 17 7826
+ 7844 69
* 112 7830
+ 7846 348
= 7847 1
+ 7457 69
+ 7475 348
= 7850 7484
refl 7849
law 7852
subst 7851 69 6132 7731 7853
+ 1 348
= 7847 7855
= 7846 1
* 17 6132
* 1 7858
* 5 6826
= 7860 59
= 6826 1
* 6132 17
spec 7596 17 7597
* 69 17
= 6832 6626
refl 7865
law 7867
subst 7866 69 6132 7731 7868
= 1 6832
* 348 1
* 112 70
= 7871 7872
spec 6369 5 6370
spec 7873 17 7874
subst 7870 7865 7858 7875 7868
subst 7862 7865 7863 7869 7876
subst 7862 7863 7456 7864 7877
refl 7859
law 7879
subst 7861 7858 7456 7878 7880
* 7458 6132
spec 7574 6132 7575
* 70 6132
* 148 6110
= 7885 6111
refl 7884
law 7887
subst 7886 70 7458 7582 7888
= 1 7885
spec 7557 6132 7587
subst 7890 7884 7844 7891 7888
subst 7857 7884 7882 7889 7892
subst 7857 7882 7859 7883 7893
subst 7857 7859 7457 7881 7894
refl 7845
law 7896
subst 7856 7844 7457 7895 7897
subst 7848 7849 7473 7854 7898
+ 7830 1
* 112 7900
+ 7846 238
= 7901 7902
spec 6336 7826 6337
spec 7903 5 7904
subst 7843 7845 7473 7899 7905
refl 7840
law 7907
subst 7842 7835 7473 7906 7908
+ 1 7837
= 7838 7910
refl 7836
law 7912
subst 7911 70 7458 7582 7913
subst 7839 7840 7479 7909 7914
spec 6336 1 6337
spec 5481 7827 7916
subst 7834 7836 7479 7915 7917
subst 7834 7479 7460 7496 7918
= 7452 238
= 7451 1
+ 7827 1
+ 7831 5
= 7923 1
+ 7826 13
+ 7830 8
+ 5 7900
= 7926 7927
* 17 6135
+ 7929 8
+ 7929 1
+ 5 7931
= 7930 7932
all 7933
spec 34 7826 1184
spec 7934 1 7935
spec 7928 5 7936
+ 7826 8
+ 7830 18
= 7939 7900
refl 7938
law 7941
subst 7940 8 13 5682 7942
+ 7831 1
+ 7830 25
= 7944 7945
+ 7929 5
+ 7947 1
= 7948 7930
all 7949
spec 23 7826 1184
spec 7950 5 7951
spec 7946 1 7952
subst 7924 7938 7925 7943 7953
subst 7924 7925 7828 7937 7954
= 7451 13
= 7450 1
* 5 7467
* 17 7470
= 7959 1
+ 5 7826
spec 4790 7826 4791
* 5 7458
+ 5465 7963
* 17 6108
+ 5468 7965
= 7966 1
+ 5 7963
+ 17 7965
= 7969 25
= 7965 1
* 64 17
spec 6439 17 6440
* 59 17
* 69 112
= 7975 6626
refl 7974
law 7977
subst 7976 59 64 7550 7978
= 1 7975
spec 84 17 7560
subst 7980 7974 7963 7981 7978
subst 7971 7974 7972 7979 7982
subst 7971 7972 7826 7973 7983
refl 7968
law 7985
subst 7970 7963 7826 7984 7986
+ 1 7965
= 7966 7988
refl 7964
law 7990
subst 7989 5465 5 5491 7991
subst 7967 7968 7961 7987 7992
spec 5498 7458 5499
subst 7960 7964 7961 7993 7994
subst 7960 7961 7827 7962 7995
= 7450 70
refl 403
law 7998
subst 7997 402 7467 7701 7999
subst 7957 7958 7827 7996 8000
refl 404
law 8002
subst 7956 403 7827 8001 8003
subst 7921 7922 7828 7955 8004
refl 405
law 8006
subst 7920 404 7828 8005 8007
subst 7825 7829 7460 7919 8008
refl 406
law 8010
subst 7824 405 7460 8009 8011
subst 7454 7806 7743 7823 8012
subst 7454 7743 7461 7805 8013
subst 7454 7461 408 7742 8014
gen 8015
gen 8016
gen 8017
mp 412 7448 8018
intro 8019
* 1455 5
* 774 1
s 8022
= 8021 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
= 58 364
imp 8031 89
all 8032
spec 3530 193 1184
spec 220 1 1184
mp 220 8034 8035
= 113 127
imp 8037 89
all 8038
imp 8039 89
imp 635 186
imp 3418 8041
spec 1736 17 1737
spec 8042 112 8043
+ 193 5
= 8045 17
spec 421 5 1184
+ 6 17
= 8048 1
+ 51 13
+ 168 5
= 1 8051
= 8051 1
+ 51 17
+ 8054 5
= 8055 1
+ 51 18
= 8057 216
refl 6969
law 8059
subst 8058 8 13 5682 8060
+ 8054 1
+ 51 25
= 8062 8063
spec 7505 5 7506
spec 8064 1 8065
subst 8056 6969 8050 8061 8066
= 8051 13
= 168 1
+ 5 51
spec 4790 51 4791
+ 17 51
= 1 8072
= 8072 1
+ 5 0
s 8075
+ 17 0
s 8077
= 8078 193
add0 5
law 8080
refl 8076
law 8082
subst 8079 8075 5 8081 8083
addS 5 0
law 8085
subst 8074 8076 6 8084 8086
refl 8070
law 8088
subst 8073 8070 6 8087 8089
subst 8069 8070 5633 8071 8090
refl 7
law 8092
subst 8068 6 5633 8091 8093
subst 8053 7503 8050 8067 8094
subst 8052 7 8050 8095 8093
+ 216 5
spec 7505 1 7506
spec 7504 5 8098
= 8048 42
= 6 1
+ 1 51
spec 15 1 1184
spec 14 51 8103
= 1 8070
= 8070 1
+ 1 0
s 8107
= 8076 193
add0 1
law 8110
refl 8108
law 8112
subst 8109 8107 1 8111 8113
addS 1 0
law 8115
subst 8106 8108 193 8114 8116
refl 8102
law 8118
subst 8105 8102 193 8117 8119
subst 8101 8102 216 8104 8120
refl 8045
law 8122
subst 8100 193 216 8121 8123
subst 8049 8097 8050 8099 8124
subst 8049 8050 7 8096 8125
subst 8049 7 17 1184 8126
mp 8046 8047 8127
intro 8128
mp 423 8044 8129
mp 8040 8130 1184
mp 4812 8036 8131
* 874 5
s 7371
= 8133 8134
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
* 1455 1
* 1454 1454
* 1454 8143
s 8144
= 8142 8145
imp 8146 89
all 8147
= 216 1454
imp 8149 89
all 8150
imp 8151 89
spec 346 380 1184
= 216 568
imp 8154 89
all 8155
imp 8156 89
imp 229 8157
imp 4992 8158
spec 236 168 1184
spec 8159 364 8160
mp 4988 8161 5024
mp 3574 8162 1184
mp 8152 8153 8163
* 1293 5
s 7356
= 8165 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
* 561 17
* 561 873
* 8174 8175
+ 8176 5
* 874 8177
= 8178 8134
imp 8179 89
all 8180
imp 8181 89
* 283 5
* 283 1454
* 8183 8184
+ 8185 1
spec 8171 8186 1184
* 1455 8186
* 774 8185
s 8189
= 8188 8190
spec 8180 8185 1184
= 8178 1
* 1455 8185
+ 8194 8142
* 874 8176
+ 8196 8133
= 8197 1
+ 8194 8145
* 873 873
* 873 8200
s 8201
+ 8196 8202
= 8203 1
* 513 8185
s 8205
+ 8194 8206
* 2082 8176
s 8208
+ 8196 8209
= 8210 1
+ 1455 513
* 8212 8185
s 8213
+ 874 2082
* 8215 8176
s 8216
* 1 8176
s 8218
= 8217 8219
= 1 2747
= 2747 1
+ 283 168
* 8223 512
s 8224
+ 561 283
* 8226 519
s 8227
= 8228 1
+ 1454 513
s 8230
= 1 8215
+ 874 1
+ 873 1
s 8234
= 8233 8235
spec 11 1454 1184
spec 8236 513 8237
refl 8212
law 8239
subst 8232 8212 8231 8238 8240
= 8228 193
* 8226 1
+ 571 288
= 8243 8244
+ 563 5
* 8246 1
+ 4226 59
= 8247 8248
all 8249
spec 80 283 1184
spec 8250 168 8251
spec 8245 512 8252
refl 8225
law 8254
subst 8242 8224 8230 8253 8255
subst 8229 8231 8212 8241 8256
* 1 519
s 8258
= 2747 8259
+ 283 17
s 8261
= 1 8226
addS 283 17
law 8264
refl 8223
law 8266
subst 8263 8223 8262 8265 8267
= 563 193
+ 561 112
= 1 8270
refl 8261
law 8272
subst 8271 8261 127 1184 8273
refl 561
law 8275
subst 8269 127 8261 8274 8276
subst 5645 8262 8223 8268 8277
refl 774
law 8279
subst 8260 561 8223 8278 8280
subst 8222 8225 8212 8257 8281
subst 8221 774 8212 8282 8280
refl 8214
law 8284
subst 8220 8212 774 8283 8285
+ 8194 8205
s 8287
+ 8196 8208
s 8289
= 8290 193
= 1 8216
* 8215 1
* 874 1
* 2082 1
+ 8294 8295
= 8293 8296
+ 1293 5
* 8298 1
* 1293 1
+ 8300 59
= 8299 8301
all 8302
spec 80 1455 1184
spec 8303 513 8304
spec 8297 8185 8305
refl 8213
law 8307
subst 8292 8213 8287 8306 8308
refl 8288
law 8310
subst 8291 8287 8213 8309 8311
addS 8194 8205
law 8313
subst 8211 8288 8214 8312 8314
subst 8211 8214 8190 8286 8315
+ 8196 193
= 8203 8317
= 1 8208
= 8208 1
* 168 8183
* 512 8184
* 8321 8322
* 519 8175
* 1 8324
= 8325 8201
* 283 8174
= 1 8327
= 8327 1
* 168 5
* 283 8330
* 283 17
* 561 8332
= 8333 571
refl 8331
law 8335
subst 8334 8330 512 1184 8336
+ 7830 6108
+ 6132 8338
+ 5 8339
= 1 8333
= 8333 1
+ 5 6132
* 6277 8343
* 5614 6115
= 8345 1
+ 8343 8338
+ 6115 1
+ 17 7522
= 8348 8349
spec 5371 6132 5372
spec 8350 8338 8351
* 51 8343
* 112 8343
+ 8353 8354
* 51 6115
* 127 6115
+ 8356 8357
= 8358 1
+ 8343 8354
+ 6115 8357
= 8361 8348
= 8357 1
+ 6108 7830
+ 1 6133
= 7490 8365
spec 15 6108 1184
spec 8366 7830 8367
* 112 6132
+ 148 8369
* 127 6110
+ 146 8371
= 8372 1
+ 6108 8369
+ 6133 8371
= 8375 7490
= 8371 1
* 5 348
* 17 6103
= 8379 70
refl 8378
law 8381
subst 8380 348 6110 6531 8382
* 6108 17
* 6133 1
* 17 5979
= 8385 8386
spec 7558 112 7559
spec 8387 17 8388
* 148 17
* 146 112
= 8391 6626
refl 8390
law 8393
subst 8392 148 6108 6867 8394
= 1 8391
* 146 1
* 127 70
= 8397 8398
spec 6842 5 6843
spec 8399 17 8400
subst 8396 8390 8369 8401 8394
subst 8377 8390 8384 8395 8402
subst 8377 8384 8378 8389 8403
subst 8377 8378 7830 8383 8404
refl 8374
law 8406
subst 8376 8369 7830 8405 8407
+ 1 8371
= 8372 8409
refl 8370
law 8411
subst 8410 148 6108 6867 8412
subst 8373 8374 8364 8408 8413
* 127 25
+ 146 5979
= 8415 8416
* 364 8
+ 5981 5630
= 8418 8419
all 8420
spec 74 112 1184
spec 8421 5 8422
spec 8417 6132 8423
subst 8363 8370 8364 8414 8424
subst 8363 8364 8338 8368 8425
refl 8360
law 8427
subst 8362 8354 8338 8426 8428
+ 1 8357
= 8358 8430
= 8356 1
* 51 6132
+ 5941 8433
+ 5003 6913
= 8435 1
+ 5 8433
+ 17 6913
= 8438 25
spec 56 6132 1184
refl 8437
law 8441
subst 8439 8433 6132 8440 8442
+ 1 6913
= 8435 8444
refl 8434
law 8446
subst 8445 5941 5 6927 8447
subst 8436 8437 8343 8443 8448
spec 6934 6132 6940
subst 8432 8434 8343 8449 8450
refl 8355
law 8452
subst 8431 8353 8343 8451 8453
subst 8359 8360 8347 8429 8454
spec 7035 8343 7036
subst 8346 8355 8347 8455 8456
subst 8346 8347 8340 8352 8457
* 6277 8330
* 5614 8332
= 8460 7033
= 8332 1
* 8054 5
* 6277 17
= 8464 1
+ 5941 69
+ 5003 348
= 8467 1
+ 5 69
+ 17 348
= 8470 25
refl 8469
law 8472
subst 8471 69 6132 7731 8473
= 8467 7855
refl 8466
law 8476
subst 8475 5941 5 6927 8477
subst 8468 8469 8343 8474 8478
= 7014 7017
spec 5637 17 5638
spec 8480 5 8481
subst 8465 8466 8343 8479 8482
= 8332 7458
= 283 1
spec 3229 51 3230
= 1 6485
= 6485 1
= 6490 193
add0 17
law 8490
refl 8078
law 8492
subst 8489 8077 17 8491 8493
addS 17 0
law 8495
subst 8488 8078 168 8494 8496
refl 8072
law 8498
subst 8487 8072 168 8497 8499
subst 8485 8072 8054 8486 8500
refl 8330
law 8502
subst 8484 168 8054 8501 8503
subst 8462 8463 8343 8483 8504
refl 8459
law 8506
subst 8461 8330 8343 8505 8507
* 1 8332
= 8333 8509
subst 8510 283 6277 6503 8336
subst 8342 8459 8344 8508 8511
subst 8342 8344 8340 8458 8512
subst 8341 8331 8340 8513 8336
+ 5 6108
* 8054 8515
+ 17 6133
* 6277 8517
= 8518 1
+ 6132 7830
+ 8515 8520
+ 6110 7929
+ 8517 8522
= 8523 1
+ 6108 8520
+ 5 8525
+ 6133 8522
+ 17 8527
= 8528 25
= 8527 1
+ 6132 8364
+ 6133 7929
+ 6110 8532
= 8533 7522
refl 8531
law 8535
subst 8534 8364 8338 8368 8536
+ 6133 7522
+ 6110 7490
= 8538 8539
+ 6248 8
+ 6248 1
+ 5 8542
= 8541 8543
all 8544
spec 34 6108 1184
spec 8545 6132 8546
spec 8540 7830 8547
subst 8530 8531 8339 8537 8548
refl 8526
law 8550
subst 8529 8525 8339 8549 8551
+ 8517 1
+ 17 7490
= 8553 8554
spec 5371 6108 5372
spec 8555 8520 8556
subst 8524 8526 8340 8552 8557
* 51 8515
* 17 8515
+ 8559 8560
* 51 8517
* 112 8517
+ 8562 8563
= 8564 1
+ 8515 8560
+ 8517 8563
= 8567 8553
= 8563 1
+ 69 7965
* 112 6133
+ 348 8571
= 8572 1
+ 6132 7965
+ 6110 8571
= 8575 7522
= 8571 1
* 6132 112
spec 7596 112 7597
* 348 127
= 8580 5971
refl 7975
law 8582
subst 8581 69 6132 7731 8583
= 1 8580
spec 7873 112 7874
subst 8585 7975 7965 8586 8583
subst 8577 7975 8578 8584 8587
subst 8577 8578 7830 8579 8588
refl 8574
law 8590
subst 8576 7965 7830 8589 8591
+ 1 8571
= 8572 8593
refl 8570
law 8595
subst 8594 69 6132 7731 8596
subst 8573 8574 8520 8592 8597
* 112 25
+ 348 238
= 8599 8600
spec 6336 5 6337
spec 8601 6108 8602
subst 8569 8570 8520 8598 8603
refl 8566
law 8605
subst 8568 8560 8520 8604 8606
+ 1 8563
= 8564 8608
= 8562 1
+ 5941 7633
* 51 6133
+ 5003 8612
= 8613 1
+ 5 7633
+ 17 8612
= 8616 25
spec 56 6108 1184
refl 8615
law 8619
subst 8617 7633 6108 8618 8620
+ 1 8612
= 8613 8622
refl 8611
law 8624
subst 8623 5941 5 6927 8625
subst 8614 8615 8515 8621 8626
spec 6934 6108 6940
subst 8610 8611 8515 8627 8628
refl 8561
law 8630
subst 8609 8559 8515 8629 8631
subst 8565 8566 8521 8607 8632
spec 8480 8515 8481
subst 8519 8561 8521 8633 8634
subst 8519 8521 8340 8558 8635
* 8054 8183
* 6277 8174
= 8638 7014
= 8174 1
* 6277 5
* 5614 17
= 8642 1
+ 5941 148
+ 5003 146
= 8645 1
+ 5 148
+ 17 146
= 8648 25
refl 8647
law 8650
subst 8649 148 6108 6867 8651
+ 1 146
= 8645 8653
refl 8644
law 8655
subst 8654 5941 5 6927 8656
subst 8646 8647 8515 8652 8657
spec 7035 5 7036
subst 8643 8644 8515 8658 8659
= 8174 7458
refl 8183
law 8662
subst 8661 283 6277 6503 8663
subst 8640 8641 8515 8660 8664
refl 8637
law 8666
subst 8639 8183 8515 8665 8667
* 1 8174
= 8327 8669
refl 8321
law 8671
subst 8670 168 8054 8501 8672
subst 8329 8637 8516 8668 8673
subst 8329 8516 8340 8636 8674
subst 8329 8340 8331 8514 8675
subst 8329 8331 1454 8337 8676
subst 8328 8321 1454 8677 8672
* 873 1
= 8679 8201
= 1 8324
= 8324 1
* 512 283
* 8683 1454
* 519 561
* 8685 873
* 1 873
= 8686 8687
* 519 1
= 8689 8258
spec 66 512 1184
spec 8690 283 8691
refl 8684
law 8693
subst 8688 8683 1454 8692 8694
= 1 8686
* 8685 1
* 519 571
= 8697 8698
* 690 5
* 8700 1
* 690 59
= 8701 8702
all 8703
spec 86 512 1184
spec 8704 283 8705
spec 8699 1454 8706
subst 8696 8684 8322 8707 8694
subst 8682 8684 8143 8695 8708
refl 8322
law 8710
subst 8681 8322 8143 8709 8711
refl 8144
law 8713
subst 8680 8143 8322 8712 8714
subst 8326 1454 8321 8678 8715
* 8174 1
* 2082 8717
* 8327 8689
= 8718 8719
* 758 59
* 690 1
* 568 8722
= 8721 8723
all 8724
* 4222 59
* 2903 70
= 8726 8727
all 8728
all 8729
spec 354 168 1184
spec 8730 512 8731
spec 8725 8183 8732
spec 8720 8184 8733
subst 8320 8323 8144 8716 8734
refl 8205
law 8736
subst 8319 8205 8144 8735 8737
refl 8199
law 8739
subst 8318 8144 8205 8738 8740
subst 8204 8207 8190 8316 8741
+ 8196 1
= 8197 8743
refl 8195
law 8745
subst 8744 8142 8145 1184 8746
subst 8198 8199 8190 8742 8747
+ 8176 1
* 874 8749
+ 8196 8294
= 8750 8751
* 1293 8
+ 8165 8300
= 8753 8754
all 8755
spec 74 1455 1184
spec 8756 8185 8757
spec 8752 1 8758
subst 8193 8195 8190 8748 8759
mp 8191 8192 8760
intro 8761
mp 8182 8187 8762
intro 8763
mp 8173 1184 8764
intro 8765
gen 8766
mp 8148 8164 8767
intro 8768
dne 8769
mp 8141 1184 8770
intro 8771
gen 8772
mp 8033 8132 8773
intro 8774
dne 8775
mp 8030 1184 8776
intro 8777
gen 8778
mp 378 1184 8779
intro 8780
dne 8781
intro 8782
intro 8783
intro 8784
intro 8785
gen 8786
gen 8787
gen 8788
gen 8789
mp 401 8020 8790
intro 8791
* 6103 69
= 8793 1
* 112 83
* 112 69
* 127 8796
= 8797 1
* 112 6438
* 146 148
= 1 8800
spec 8399 70 8400
refl 350
law 8803
subst 8801 350 8799 8802 8804
= 8797 5979
= 8796 1
* 17 148
= 1 8808
= 8808 1
= 8808 70
refl 6438
law 8812
subst 8811 70 7458 7582 8813
subst 8810 7963 7826 7984 8814
subst 8809 6438 7826 8815 8813
* 17 64
= 8369 1
* 1 69
= 8378 59
refl 8819
law 8821
subst 8820 69 6132 7731 8822
* 7458 5
spec 7574 5 7575
* 70 5
= 8390 7458
refl 8826
law 8828
subst 8827 70 7458 7582 8829
= 1 8390
spec 7557 5 7587
subst 8831 8826 8817 8832 8829
subst 8818 8826 8824 8830 8833
subst 8818 8824 8819 8825 8834
subst 8818 8819 7826 8823 8835
= 8796 238
refl 83
law 8838
subst 8837 59 64 7550 8839
subst 8807 8817 7826 8836 8840
subst 8807 7826 6438 8816 8841
refl 8795
law 8843
subst 8806 83 6438 8842 8844
subst 8798 8799 350 8805 8845
spec 6841 59 6844
subst 8794 8795 350 8846 8847
gen 8848
gen 8849
gen 8850
gen 8851
mp 355 8792 8852
intro 8853
spec 337 1 1184
mp 229 8855 1184
* 168 1
* 17 7455
s 8858
= 8857 8859
imp 8860 89
all 8861
imp 8862 89
s 59
* 6 8864
= 8865 341
spec 8861 8864 1184
s 64
* 193 8868
* 1 1
* 1 8870
s 8871
= 8869 8872
subst 2403 5 193 1184 1555
s 6
* 6 5
s 8876
* 8875 8877
= 8878 1
+ 8870 8871
+ 8870 8880
+ 8870 8881
+ 1 8882
+ 1 8883
+ 1 8884
+ 51 8885
+ 51 8886
* 193 193
* 193 8888
s 8889
* 6 6
* 6 8891
s 8892
= 1 8893
= 8893 1
+ 8886 51
+ 339 340
+ 339 8897
+ 339 8898
+ 5 8899
+ 5 8900
+ 5 8901
+ 51 8902
+ 8903 51
= 8904 1
+ 8885 51
+ 51 8906
+ 8902 51
+ 51 8908
= 8909 216
= 8908 1
+ 51 8884
+ 1 8912
spec 6970 8884 6972
+ 8884 51
+ 1 8915
+ 8901 51
+ 5 8917
= 8918 8
= 8917 1
+ 51 8883
+ 1 8921
spec 6970 8883 6972
+ 8883 51
+ 1 8924
+ 8900 51
+ 5 8926
= 8927 8
= 8926 1
+ 51 8882
+ 1 8930
spec 6970 8882 6972
+ 8882 51
+ 1 8933
+ 8899 51
+ 5 8935
= 8936 8
= 8935 1
+ 51 8881
+ 8870 8939
+ 339 216
+ 339 1
+ 51 8942
= 8941 8943
+ 7455 8
+ 7455 1
+ 5 8946
= 8945 8947
all 8948
spec 34 8870 1184
spec 8949 51 8950
spec 8944 8881 8951
+ 8881 51
+ 8870 8953
+ 8898 51
+ 339 8955
= 8956 8942
= 8955 1
+ 51 8880
+ 8870 8959
spec 8944 8880 8951
+ 8880 51
+ 8870 8962
+ 8897 51
+ 339 8964
= 8965 8942
= 8964 1
+ 51 8871
+ 8870 8968
spec 8944 8871 8951
+ 8871 51
+ 8870 8971
+ 340 51
+ 339 8973
= 8974 8942
+ 340 1
+ 1 340
= 8976 8977
spec 15 8871 1184
spec 8978 51 8979
refl 8972
law 8981
subst 8975 8971 8968 8980 8982
+ 8897 1
+ 339 8976
= 8984 8985
+ 7455 5
+ 8987 1
= 8988 8945
all 8989
spec 23 8870 1184
spec 8990 8871 8991
spec 8986 51 8992
subst 8967 8972 8969 8983 8993
subst 8967 8969 8959 8970 8994
refl 8963
law 8996
subst 8966 8962 8959 8995 8997
+ 8898 1
+ 339 8984
= 8999 9000
spec 8990 8880 8991
spec 9001 51 9002
subst 8958 8963 8960 8998 9003
subst 8958 8960 8939 8961 9004
refl 8954
law 9006
subst 8957 8953 8939 9005 9007
+ 8899 1
+ 339 8999
= 9009 9010
spec 8990 8881 8991
spec 9011 51 9012
subst 8938 8954 8940 9008 9013
subst 8938 8940 8930 8952 9014
refl 8934
law 9016
subst 8937 8933 8930 9015 9017
+ 8900 1
+ 5 9009
= 9019 9020
spec 22 8882 5414
spec 9021 51 9022
subst 8929 8934 8931 9018 9023
subst 8929 8931 8921 8932 9024
refl 8925
law 9026
subst 8928 8924 8921 9025 9027
+ 8901 1
+ 5 9019
= 9029 9030
spec 22 8883 5414
spec 9031 51 9032
subst 8920 8925 8922 9028 9033
subst 8920 8922 8912 8923 9034
refl 8916
law 9036
subst 8919 8915 8912 9035 9037
+ 8902 1
+ 5 9029
= 9039 9040
spec 22 8884 5414
spec 9041 51 9042
subst 8911 8916 8913 9038 9043
subst 8911 8913 8886 8914 9044
refl 8907
law 9046
subst 8910 8906 8886 9045 9047
+ 8903 1
+ 51 9039
= 9049 9050
spec 7505 8885 7506
spec 9051 51 9052
subst 8905 8907 8887 9048 9053
s 8886
= 1 8904
+ 8886 0
s 9057
+ 8903 0
s 9059
= 9060 193
add0 8886
law 9062
refl 9058
law 9064
subst 9061 9057 8886 9063 9065
addS 8886 0
law 9067
subst 8905 9058 9055 9066 9068
refl 8896
law 9070
subst 9056 8896 9055 9069 9071
= 8893 193
= 8892 1
+ 1 8870
+ 1 9075
+ 51 9076
* 216 9077
+ 5 339
+ 5 9079
+ 51 9080
* 5633 9081
= 9082 1
+ 1 8881
+ 9077 9084
+ 5 8898
+ 9081 9086
= 9087 1
+ 9076 9084
+ 51 9089
+ 9080 9086
+ 51 9091
= 9092 216
= 9091 1
+ 9075 9084
+ 1 9095
+ 9079 9086
+ 5 9097
= 9098 8
= 9097 1
+ 8870 9084
+ 1 9101
+ 339 9086
+ 5 9103
= 9104 8
+ 339 8
+ 5 8942
= 9106 9107
spec 8949 1 8950
spec 9108 8881 9109
refl 9102
law 9111
subst 9105 9101 8883 9110 9112
+ 9079 1
= 9114 9107
spec 22 8870 5414
spec 9115 9084 9116
subst 9100 9102 8884 9113 9117
refl 9096
law 9119
subst 9099 9095 8884 9118 9120
+ 9080 1
+ 5 9114
= 9122 9123
spec 22 9075 5414
spec 9124 9084 9125
subst 9094 9096 8885 9121 9126
refl 9090
law 9128
subst 9093 9089 8885 9127 9129
+ 9081 1
+ 51 9122
= 9131 9132
spec 7505 9076 7506
spec 9133 9084 9134
subst 9088 9090 8886 9130 9135
* 51 9077
* 1 9077
+ 9137 9138
* 51 9081
* 5 9081
+ 9140 9141
= 9142 1
+ 9077 9138
+ 9081 9141
= 9145 9131
= 9141 1
* 1 9076
+ 52 9148
* 5 9080
+ 5465 9150
= 9151 1
+ 1 9148
+ 5 9150
= 9154 8
= 9150 1
* 1 9075
+ 8870 9157
* 5 9079
+ 339 9159
= 9160 8942
* 5 8
+ 339 59
= 9162 9163
spec 73 1 5519
spec 9164 8870 9165
refl 9158
law 9167
subst 9161 9157 8880 9166 9168
spec 9164 9075 9165
subst 9156 9158 8881 9169 9170
refl 9153
law 9172
subst 9155 9148 8881 9171 9173
+ 1 9150
= 9151 9175
refl 9149
law 9177
subst 9176 52 1 5527 9178
subst 9152 9153 9084 9174 9179
spec 5534 9076 5535
subst 9147 9149 9084 9180 9181
refl 9144
law 9183
subst 9146 9138 9084 9182 9184
+ 1 9141
= 9142 9186
= 9140 1
* 51 9076
+ 7630 9189
* 51 9080
+ 7630 9191
= 9192 1
+ 51 9189
+ 51 9191
= 9195 216
= 9191 1
* 51 9075
+ 55 9198
* 51 9079
+ 5941 9200
= 9201 1
+ 1 9198
+ 5 9200
= 9204 8
= 9200 1
* 51 8870
+ 55 9207
* 51 339
+ 5941 9209
= 9210 1
+ 1 9207
+ 5 9209
= 9213 8
spec 56 8870 1184
refl 9212
law 9216
subst 9214 9207 8870 9215 9217
+ 1 9209
= 9210 9219
refl 9208
law 9221
subst 9220 55 1 6038 9222
subst 9211 9212 9075 9218 9223
spec 6938 1 6939
spec 6937 8870 9225
subst 9206 9208 9075 9224 9226
refl 9203
law 9228
subst 9205 9198 9075 9227 9229
+ 1 9200
= 9201 9231
refl 9199
law 9233
subst 9232 55 1 6038 9234
subst 9202 9203 9076 9230 9235
spec 6937 9075 9225
subst 9197 9199 9076 9236 9237
refl 9194
law 9239
subst 9196 9189 9076 9238 9240
+ 1 9191
= 9192 9242
refl 9190
law 9244
subst 9243 7630 51 7645 9245
subst 9193 9194 9077 9241 9246
spec 7652 9076 7653
subst 9188 9190 9077 9247 9248
refl 9139
law 9250
subst 9187 9137 9077 9249 9251
subst 9143 9144 9085 9185 9252
spec 5637 1 5638
spec 5636 9077 9254
subst 9083 9139 9085 9253 9255
subst 9083 9085 8886 9136 9256
* 216 8888
* 5633 8891
= 9259 5634
= 8891 1
* 216 216
* 5633 5633
= 9263 1
+ 216 9075
spec 7504 9075 8098
* 1 216
+ 7650 9267
* 51 5633
* 5 5633
+ 9269 9270
= 9271 1
+ 216 9267
+ 5633 9270
= 9274 7503
= 9270 1
+ 52 8870
+ 5465 339
+ 1 339
= 9278 9279
refl 9277
law 9281
subst 9280 52 1 5527 9282
spec 5534 1 5535
subst 9276 9277 9075 9283 9284
refl 9273
law 9286
subst 9275 9267 9075 9285 9287
+ 1 9270
= 9271 9289
= 9269 1
+ 7630 5941
= 9292 1
+ 51 55
+ 51 5941
= 9295 216
refl 9294
law 9297
subst 9296 55 1 6038 9298
+ 1 5941
= 9292 9300
refl 7651
law 9302
subst 9301 7630 51 7645 9303
subst 9293 9294 216 9299 9304
spec 7652 1 7653
subst 9291 7651 216 9305 9306
refl 9268
law 9308
subst 9290 7650 216 9307 9309
subst 9272 9273 9265 9288 9310
spec 5636 216 9254
subst 9264 9268 9265 9311 9312
subst 9264 9265 9077 9266 9313
* 216 193
* 5633 6
= 9316 5634
refl 9315
law 9318
subst 9317 193 216 8121 9319
* 1 6
= 8891 9321
refl 8888
law 9323
subst 9322 193 216 8121 9324
subst 9261 9315 9262 9320 9325
subst 9261 9262 9077 9314 9326
refl 9258
law 9328
subst 9260 8888 9077 9327 9329
* 1 8891
= 8892 9331
refl 8889
law 9333
subst 9332 193 216 8121 9334
subst 9074 9258 9078 9330 9335
subst 9074 9078 8886 9257 9336
refl 8890
law 9338
subst 9073 8889 8886 9337 9339
subst 8895 9055 8896 9072 9340
subst 8895 8896 8887 9054 9341
subst 8894 8890 8887 9342 9339
+ 51 216
+ 51 9075
* 9344 9345
+ 51 5633
+ 51 9079
* 9347 9348
= 9349 1
+ 1 9084
+ 51 9351
+ 9345 9352
+ 5 9086
+ 51 9354
+ 9348 9355
= 9356 1
+ 9075 9352
+ 51 9358
+ 9079 9355
+ 51 9360
= 9361 216
= 9360 1
+ 8870 9352
+ 1 9364
+ 339 9355
+ 5 9366
= 9367 8
= 9366 1
+ 8870 9351
+ 51 9370
+ 339 9354
+ 51 9372
= 9373 216
= 9372 1
spec 9108 9084 9109
subst 9375 9102 8884 9113 9376
refl 9371
law 9378
subst 9374 9370 8884 9377 9379
spec 8944 9351 8951
subst 9369 9371 8912 9380 9381
refl 9365
law 9383
subst 9368 9364 8912 9382 9384
spec 9115 9352 9116
subst 9363 9365 8913 9385 9386
subst 9363 8913 8886 8914 9387
refl 9359
law 9389
subst 9362 9358 8886 9388 9390
+ 9348 1
+ 51 9114
= 9392 9393
spec 7505 9075 7506
spec 9394 9352 9395
subst 9357 9359 8887 9391 9396
* 51 9345
* 216 9345
+ 9398 9399
* 51 9348
* 5633 9348
+ 9401 9402
= 9403 1
+ 9345 9399
+ 9348 9402
= 9406 9392
= 9402 1
+ 1 8880
+ 9345 9409
+ 5 8897
+ 9348 9411
= 9412 1
+ 9075 9409
+ 51 9414
+ 9079 9411
+ 51 9416
= 9417 216
= 9416 1
+ 8870 9409
+ 1 9420
+ 339 9411
+ 5 9422
= 9423 8
spec 9108 8880 9109
refl 9421
law 9426
subst 9424 9420 9084 9425 9427
spec 9115 9409 9116
subst 9419 9421 9351 9428 9429
refl 9415
law 9431
subst 9418 9414 9351 9430 9432
spec 9394 9409 9395
subst 9413 9415 9352 9433 9434
* 1 9345
+ 9398 9436
* 5 9348
+ 9401 9438
= 9439 1
+ 9345 9436
+ 9348 9438
= 9442 9392
= 9438 1
+ 52 9157
+ 5465 9159
= 9446 1
+ 1 9157
+ 5 9159
= 9449 8
refl 9448
law 9451
subst 9450 9157 8880 9166 9452
+ 1 9159
= 9446 9454
refl 9445
law 9456
subst 9455 52 1 5527 9457
subst 9447 9448 9409 9453 9458
spec 5534 9075 5535
subst 9444 9445 9409 9459 9460
refl 9441
law 9462
subst 9443 9436 9409 9461 9463
+ 1 9438
= 9439 9465
= 9401 1
+ 7630 9198
+ 7630 9200
= 9469 1
+ 51 9198
+ 51 9200
= 9472 216
refl 9471
law 9474
subst 9473 9198 9075 9227 9475
= 9469 9231
refl 9468
law 9478
subst 9477 7630 51 7645 9479
subst 9470 9471 9345 9476 9480
spec 7652 9075 7653
subst 9467 9468 9345 9481 9482
refl 9437
law 9484
subst 9466 9398 9345 9483 9485
subst 9440 9441 9410 9464 9486
spec 5636 9345 9254
subst 9408 9437 9410 9487 9488
subst 9408 9410 9352 9435 9489
refl 9405
law 9491
subst 9407 9399 9352 9490 9492
+ 1 9402
= 9403 9494
refl 9400
law 9496
subst 9495 9398 9345 9483 9497
subst 9404 9405 9353 9493 9498
* 9347 1
+ 55 5634
= 9500 9501
spec 5637 216 5638
spec 9502 9345 9503
subst 9350 9400 9353 9499 9504
subst 9350 9353 8887 9397 9505
* 193 1
s 9507
* 9344 9508
* 9347 8877
= 9510 9500
= 8877 1
+ 9075 51
+ 9079 51
= 9514 1
+ 51 8870
+ 1 9516
spec 6970 8870 6972
+ 8870 51
+ 1 9519
+ 339 51
+ 5 9521
= 9522 8
= 8942 9279
spec 15 8870 1184
spec 9524 51 9525
refl 9520
law 9527
subst 9523 9519 9516 9526 9528
spec 9115 51 9116
subst 9515 9520 9517 9529 9530
subst 9515 9517 9345 9518 9531
s 9075
= 1 9514
+ 9075 0
s 9535
+ 9079 0
s 9537
= 9538 193
add0 9075
law 9540
refl 9536
law 9542
subst 9539 9535 9075 9541 9543
addS 9075 0
law 9545
subst 9515 9536 9533 9544 9546
refl 9513
law 9548
subst 9534 9513 9533 9547 9549
= 8877 193
= 8876 1
* 216 1
* 5633 5
= 9554 1
+ 55 8870
+ 5941 339
= 9557 9279
refl 9556
law 9559
subst 9558 55 1 6038 9560
spec 5636 1 9254
subst 9555 9556 9075 9561 9562
= 8876 64
refl 9507
law 9565
subst 9564 193 216 8121 9566
subst 9552 9553 9075 9563 9567
refl 9508
law 9569
subst 9551 9507 9075 9568 9570
subst 9512 9533 9513 9550 9571
subst 9512 9513 9345 9532 9572
refl 9509
law 9574
subst 9511 9508 9345 9573 9575
* 1 8877
= 8878 9577
s 193
= 8875 1
+ 216 51
+ 5633 51
= 9582 1
+ 51 8102
+ 51 8070
= 9585 216
refl 9584
law 9587
subst 9586 8102 216 8104 9588
spec 7504 51 8098
subst 9583 9584 9344 9589 9590
s 216
= 1 9582
+ 216 0
s 9594
+ 5633 0
s 9596
= 9597 193
add0 216
law 9599
refl 9595
law 9601
subst 9598 9594 216 9600 9602
addS 216 0
law 9604
subst 9583 9595 9592 9603 9605
refl 9581
law 9607
subst 9593 9581 9592 9606 9608
= 8875 193
refl 9579
law 9611
subst 9610 193 216 8121 9612
subst 9580 9592 9581 9609 9613
subst 9580 9581 9344 9591 9614
* 9579 9508
refl 9616
law 9617
subst 9578 9579 9344 9615 9618
subst 8879 9509 9346 9576 9619
subst 8879 9346 8887 9506 9620
subst 8879 8887 8890 9343 9621
subst 8873 193 5 8874 9622
mp 8866 8867 9623
intro 9624
mp 8863 1184 9625
intro 9626
gen 9627
mp 196 8856 9628
intro 9629
dne 9630
intro 9631
gen 9632
mp 347 8854 9633
intro 9634
spec 198 1 1184
= 0 1
imp 9637 89
imp 229 9638
spec 189 0 1184
spec 9639 1 9640
mp 229 9641 1184
subst 1469 1 0 1184 1491
mp 9637 9642 9643
intro 9644
mp 192 9636 9645
intro 9646
gen 9647
mp 338 9635 9648
intro 9649
imp 316 89
all 9651
= 4038 17
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
imp 616 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
* 193 5
spec 300 9663 1184
spec 9662 17 9664
imp 1348 89
spec 1347 1 1184
imp 4045 624
* 381 1
+ 9669 5
= 9670 512
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 1263 9675
imp 9676 89
imp 9677 1272
all 9678
= 309 519
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 307 9684
imp 9685 89
imp 9686 1356
all 9687
all 9688
spec 329 112 1184
spec 9689 17 9690
spec 9679 5 9691
spec 9668 1 9692
mp 316 9693 1184
mp 325 9667 9694
intro 9695
mp 9666 1184 9696
intro 9697
gen 9698
mp 9652 9665 9699
intro 9700
dne 9701
gen 9702
gen 9703
gen 9704
mp 336 9650 9705
intro 9706
mp 315 1184 4161
intro 9708
dne 9709
mp 307 1184 9710
mp 313 1184 1184
intro 9712
intro 9713
mp 315 1184 9714
intro 9715
dne 9716
spec 464 1 1184
= 1 4174
subst 9719 309 127 1184 4185
subst 2514 309 318 4186 9720
mp 319 9718 9721
intro 9722
mp 466 1184 9723
intro 9724
gen 9725
mp 312 9717 9726
intro 9727
dne 9728
mp 322 9711 9729
intro 9730
intro 9731
gen 9732
gen 9733
gen 9734
gen 9735
mp 330 9707 9736
intro 9737
= 289 168
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 287 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 299 9748
all 9749
+ 8857 5
= 9751 0
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 1597 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
ind 299
+ 58 0
= 9763 0
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 220 9768
imp 9769 89
spec 9759 0 1184
mp 220 1184 8035
* 193 0
+ 9773 0
= 9774 0
spec 9765 0 1184
* 6 0
+ 9777 0
= 9778 1
mul0 193
law 9780
add0 9773
law 9782
subst 9779 9773 0 9781 9783
mp 9775 9776 9784
intro 9785
mp 9767 9772 9786
intro 9787
mp 9770 9771 9788
intro 9789
mp 9761 9762 9790
+ 571 5
= 9792 283
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 1805 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
mp 293 1184 1184
intro 9803
intro 9804
mp 295 1184 9805
intro 9806
dne 9807
+ 4226 5
= 9809 561
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 7214 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
= 6 283
imp 9820 89
s 168
+ 9822 1
= 9823 561
imp 9824 89
all 9825
imp 9826 89
+ 571 168
= 9828 283
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
imp 9827 9833
imp 9834 89
spec 9817 6 1184
imp 8069 89
s 283
+ 9838 1
= 9839 5
imp 9840 89
all 9841
imp 9842 89
imp 9837 9843
imp 1689 9844
spec 210 6 1184
spec 9845 283 9846
mp 3439 9847 1184
mp 9821 9848 1184
mp 9827 1184 9849
+ 288 6
= 9851 168
spec 9830 1 1184
+ 568 168
= 9854 1
s 289
s 4208
= 9857 193
refl 9856
law 9859
subst 9858 289 17 1184 9860
addS 288 5
law 9862
subst 9855 9856 168 9861 9863
mp 9852 9853 9864
intro 9865
mp 9832 9850 9866
intro 9867
mp 9835 9836 9868
intro 9869
mp 9819 1184 9870
intro 9871
+ 571 0
= 9873 283
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 4992 9878
imp 9879 89
spec 9817 0 1184
spec 220 112 1184
mp 4992 1184 9882
* 283 193
+ 9884 0
= 9885 168
spec 9875 193 1184
+ 4657 0
= 9888 1
+ 288 283
= 4497 1
+ 64 1
+ 64 168
= 9892 9893
= 1 561
= 1 168
refl 6
law 9897
subst 9896 6 283 1184 9898
refl 283
law 9900
subst 9895 283 6 9899 9901
+ 58 6
refl 9903
law 9904
subst 9894 6 283 9902 9905
subst 9891 9851 168 9864 9906
mulS 283 1
law 9908
add0 9884
law 9910
subst 9889 9884 9890 9909 9911
subst 9889 9890 168 9907 9912
mp 9886 9887 9913
intro 9914
mp 9877 9883 9915
intro 9916
mp 9880 9881 9917
intro 9918
mp 9819 1184 9919
intro 9920
mp 9821 9872 9921
intro 9922
dne 9923
mp 9819 1184 9924
intro 9925
gen 9926
mp 292 9808 9927
intro 9928
dne 9929
intro 9930
mp 295 1184 4386
intro 9932
dne 9933
mp 287 9931 9934
mp 9802 1184 9935
intro 9936
gen 9937
mp 298 1184 9938
intro 9939
dne 9940
intro 9941
gen 9942
mp 9750 9791 9943
gen 9944
mp 301 9738 9945
intro 9946
= 8 283
imp 9948 89
all 9949
imp 9950 89
imp 9951 268
imp 229 9952
all 9953
imp 9954 272
imp 9955 89
imp 9956 89
imp 229 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 280 9962
all 9963
= 8 0
imp 9965 89
all 9966
imp 9967 89
imp 9968 268
imp 229 9969
all 9970
imp 9971 200
imp 9972 89
imp 9973 89
imp 229 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
ind 280
= 59 168
imp 9981 89
all 9982
imp 9983 89
imp 9968 9984
imp 229 9985
all 9986
imp 102 89
imp 9987 9988
imp 9989 89
imp 9990 89
imp 220 9991
imp 9992 89
spec 9977 193 1184
= 216 0
imp 9995 89
all 9996
imp 9997 89
spec 181 0 1184
imp 108 229
imp 225 10000
all 10001
spec 125 51 1184
spec 10002 1 10003
spec 10001 0 10004
mp 229 10005 1184
mp 9968 10006 1184
mp 9998 9999 10007
intro 10008
dne 10009
intro 10010
intro 10011
gen 10012
mp 9987 1184 10013
mp 102 10014 4020
intro 10015
mp 9990 9772 10016
intro 10017
mp 9993 9994 10018
intro 10019
mp 9979 9980 10020
= 8 561
imp 10022 89
all 10023
imp 10024 89
imp 10025 268
imp 229 10026
all 10027
imp 635 89
imp 10028 10029
imp 10030 89
imp 10031 89
imp 229 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
* 5 168
= 216 10038
imp 10039 89
all 10040
imp 10041 89
* 17 283
= 59 10043
imp 10044 89
all 10045
imp 10046 89
imp 9951 10047
imp 229 10048
all 10049
= 113 10038
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 10050 10055
imp 10056 89
imp 10057 89
imp 10042 10058
imp 10059 89
spec 10035 9321 1184
= 216 168
imp 10062 89
all 10063
imp 10064 89
spec 236 1 1184
spec 235 6 10066
mp 229 10067 1184
spec 220 5 1184
mp 10065 10068 10069
mp 10042 1184 10070
imp 9896 89
= 70 112
imp 10073 89
all 10074
imp 10075 89
= 70 148
imp 10077 89
all 10078
imp 10079 89
imp 10076 10080
spec 249 1 1184
spec 248 5 10082
spec 10081 168 10083
imp 363 416
imp 229 10085
spec 10086 1 1184
mp 229 10087 1184
spec 251 17 7337
spec 209 168 4764
mp 9951 10090 1184
mp 10072 10091 1184
mp 287 10089 10092
mp 264 10088 10093
mp 268 10084 10094
mp 10047 1184 10095
intro 10096
= 64 10038
spec 10045 5 1184
= 7458 10043
subst 1469 1 168 1184 1491
* 1 283
= 288 10102
spec 66 168 1184
spec 10103 5 10104
subst 10100 168 1 10101 10105
mp 10098 10099 10106
intro 10107
mp 10047 1184 10108
intro 10109
mp 10072 10097 10110
intro 10111
dne 10112
intro 10113
intro 10114
gen 10115
mp 10050 1184 10116
= 8 10038
imp 10118 89
all 10119
imp 10120 89
spec 3221 1 3222
spec 4931 9321 10122
mp 121 10123 1184
spec 259 1 1184
spec 258 6 10125
mp 10065 10126 10069
mp 10121 10124 10127
mp 10054 10117 10128
intro 10129
mp 10057 10071 10130
intro 10131
mp 10060 10061 10132
intro 10133
intro 10134
mp 121 1184 1184
intro 10136
intro 10137
mp 273 1184 10138
intro 10139
dne 10140
mp 121 10135 10141
intro 10142
mp 271 1184 1184
intro 10144
intro 10145
mp 273 1184 10146
intro 10147
dne 10148
mp 271 10143 10149
intro 10150
mp 274 1184 1184
intro 10152
intro 10153
mp 276 1184 10154
intro 10155
dne 10156
mp 274 10151 10157
intro 10158
mp 276 1184 3396
intro 10160
dne 10161
mp 229 10159 10162
intro 10163
mp 277 10164 1184
mp 10037 1184 10165
intro 10166
gen 10167
mp 279 1184 10168
intro 10169
dne 10170
intro 10171
gen 10172
mp 9964 10021 10173
gen 10174
mp 282 9947 10175
intro 10176
+ 5468 1
= 10178 69
imp 10179 89
all 10180
imp 10181 89
= 25 5468
imp 10183 89
all 10184
imp 10185 89
= 113 6322
imp 10187 89
all 10188
imp 10189 89
+ 6322 1
= 10191 5
imp 10192 89
all 10193
imp 10194 89
imp 10195 121
imp 10190 10196
spec 4932 5465 4933
spec 10197 59 10198
= 5 5465
spec 4771 5465 4772
= 1 5468
refl 5465
law 10203
subst 10202 5465 5 5491 10204
mp 10200 10201 10205
mp 10186 10199 10206
= 10191 148
imp 10208 89
all 10209
imp 10210 89
imp 229 10211
imp 7145 10212
= 147 6333
imp 10214 89
all 10215
imp 10216 89
imp 108 10217
imp 4984 10218
all 10219
= 2940 112
imp 10221 89
all 10222
imp 10223 89
* 364 17
+ 10225 1
= 10226 148
imp 10227 89
all 10228
imp 10229 89
imp 108 10230
imp 10224 10231
all 10232
all 10233
spec 157 5 1184
spec 10234 5 10235
spec 10220 51 10236
spec 10213 1 10237
mp 3431 10238 3433
mp 229 10239 1184
mp 10182 10207 10240
intro 10241
gen 10242
gen 10243
mp 260 10177 10244
intro 10245
+ 8072 1
= 10247 8070
imp 10248 89
all 10249
imp 10250 89
= 6200 18
imp 10252 89
all 10253
imp 10254 89
imp 10255 4929
all 10256
spec 166 5 1184
spec 10257 1 10258
spec 164 51 10259
= 169 8070
imp 10261 89
all 10262
imp 10263 89
= 10247 168
imp 10265 89
all 10266
imp 10267 89
+ 6485 1
= 10269 283
imp 10270 89
all 10271
imp 10272 89
= 10269 5
imp 10274 89
all 10275
imp 10276 89
imp 1689 10277
imp 10273 10278
+ 5646 1
= 10280 17
imp 10281 89
all 10282
imp 10283 89
= 10280 5
imp 10285 89
all 10286
imp 10287 89
imp 108 10288
imp 10284 10289
all 10290
spec 125 8070 1184
spec 10291 6 10292
spec 10279 8102 10293
= 8070 6
imp 8074 10277
spec 110 8070 1184
spec 10296 6 10297
subst 9896 6 5633 8091 9898
subst 8074 5633 6 10299 8071
mp 10295 10298 10300
mp 10268 10294 10301
= 7 8070
imp 10303 89
all 10304
imp 10305 89
= 665 168
imp 10307 89
all 10308
imp 10309 89
imp 186 1689
imp 10310 10311
spec 1702 193 1703
spec 10312 8102 10313
mp 173 10314 1184
= 193 8102
imp 8101 186
spec 110 193 1184
spec 10317 8102 10318
subst 8105 8102 216 8104 8119
subst 8101 216 8102 10320 8121
mp 10316 10319 10321
mp 10306 10315 10322
mp 10264 10302 10323
mp 10251 10260 10324
intro 10325
gen 10326
gen 10327
mp 253 10246 10328
intro 10329
= 5979 348
imp 10331 89
all 10332
imp 10333 89
* 112 64
= 10335 69
spec 10332 64 1184
* 127 6132
= 10338 1
* 238 5
* 6333 17
= 10341 7458
refl 10340
law 10343
subst 10342 238 17 1184 10344
= 1 10341
spec 6842 1 6843
spec 6368 5 10347
subst 10346 10340 10335 10348 10344
subst 10339 10340 69 10345 10349
mp 10336 10337 10350
intro 10351
mp 10334 1184 10352
intro 10353
gen 10354
mp 241 1184 10355
intro 10356
dne 10357
intro 10358
gen 10359
gen 10360
gen 10361
mp 250 10330 10362
intro 10363
+ 7630 1
= 10365 69
imp 10366 89
all 10367
imp 10368 89
= 216 7630
imp 10370 89
all 10371
imp 10372 89
= 10365 5
imp 10374 89
all 10375
imp 10376 89
imp 10377 229
imp 10373 10378
spec 10002 7630 10003
spec 10379 59 10380
= 51 7630
= 51 1
imp 10383 229
spec 110 51 1184
spec 10384 7630 10385
= 1 7630
refl 7630
law 10388
subst 10387 7630 51 7645 10389
mp 10382 10386 10390
mp 10373 10381 10391
= 10365 148
imp 10393 89
all 10394
imp 10395 89
imp 229 10396
imp 493 10397
= 5004 6333
imp 10399 89
all 10400
imp 10401 89
imp 108 10402
imp 359 10403
all 10404
spec 5019 5 5020
spec 10405 51 10406
spec 10398 1 10407
mp 225 10408 1184
mp 229 10409 1184
mp 10369 10392 10410
intro 10411
intro 10412
gen 10413
gen 10414
mp 237 10364 10415
intro 10416
imp 97 220
spec 175 0 1184
spec 10418 1 10419
mp 97 10420 7109
gen 10421
mp 221 10417 10422
intro 10423
spec 1702 1 1703
spec 1735 5 10425
spec 2340 1 2341
mp 108 10427 1184
mp 187 10428 1184
mp 186 10426 10429
mp 204 10430 1184
mp 1676 1677 10431
intro 10432
dne 10433
intro 10434
intro 10435
gen 10436
gen 10437
mp 215 10424 10438
intro 10439
mp 192 9636 1184
= 562 112
imp 10442 89
all 10443
imp 10444 89
spec 10443 1 1184
+ 561 5
= 10447 1
= 1 133
refl 135
law 10450
subst 10449 135 17 1184 10451
subst 5282 17 135 10452 5289
= 10447 128
+ 51 3228
+ 112 193
+ 127 6
= 1 10457
= 10457 1
+ 112 216
+ 127 5633
= 10461 1
+ 51 113
+ 51 3030
= 10464 216
spec 5871 1 5872
refl 10463
law 10467
subst 10465 113 3228 10466 10468
+ 127 216
+ 51 128
= 10470 10471
spec 5883 51 5884
spec 10472 1 10473
subst 10462 10463 10455 10469 10474
= 10457 128
refl 10456
law 10477
subst 10476 193 216 8121 10478
subst 10459 10460 10455 10475 10479
subst 10458 10456 10455 10480 10478
+ 6277 1
+ 5614 5
= 10483 1
+ 5614 1
= 10485 10471
spec 7505 112 7506
spec 10486 1 10487
subst 10484 10463 10455 10469 10488
= 10447 13
refl 665
law 10491
subst 10490 283 6277 6503 10492
subst 10448 10482 10455 10489 10493
subst 10448 10455 10456 10481 10494
subst 10454 193 5 8874 10495
subst 10448 135 17 10453 10496
mp 1730 10446 10497
intro 10498
mp 10445 1184 10499
intro 10500
gen 10501
mp 196 10441 10502
intro 10503
dne 10504
mp 1733 1184 10505
intro 10506
= 112 113
= 1 6489
refl 8077
law 10510
subst 10509 8077 17 8491 10511
subst 10508 0 1 9643 10512
subst 1509 25 5 1184 10513
mp 37 1184 10514
intro 10515
dne 10516
mp 1733 1184 10517
intro 10518
mp 192 10507 10519
intro 10520
dne 10521
mp 1733 1184 10522
intro 10523
gen 10524
mp 107 1184 10525
intro 10526
dne 10527
intro 10528
intro 10529
gen 10530
gen 10531
mp 211 10440 10532
intro 10533
imp 186 89
= 8 168
imp 10536 89
all 10537
imp 10538 89
imp 10535 10539
all 10540
imp 206 10541
all 10542
imp 97 89
imp 10544 9968
all 10545
ind 206
mp 97 1184 7109
intro 10548
dne 10549
intro 10550
gen 10551
mp 10546 10547 10552
= 25 283
imp 10554 89
all 10555
imp 10556 89
spec 175 1 1184
spec 174 17 10558
imp 10029 363
spec 10560 1 1184
= 562 6
imp 10562 89
all 10563
imp 10564 89
imp 635 10565
spec 175 17 1184
spec 10566 1 10567
mp 121 10568 1184
subst 1699 193 5 8874 10569
mp 1733 1184 10570
intro 10571
mp 272 10561 10572
mp 264 10559 10573
subst 10025 193 5 8874 10574
mp 10557 1184 10575
intro 10576
gen 10577
mp 196 10441 10578
intro 10579
dne 10580
mp 10539 1184 10581
intro 10582
spec 97 6 1184
subst 9951 0 1 9643 10584
mp 10539 1184 10585
intro 10586
mp 192 10583 10587
intro 10588
dne 10589
intro 10590
gen 10591
intro 10592
gen 10593
mp 10543 10553 10594
mp 207 10534 10595
intro 10596
= 193 0
imp 10598 89
= 6 193
imp 10600 89
all 10601
imp 10602 89
imp 10599 10603
imp 198 10604
all 10605
= 0 0
imp 10607 89
= 0 193
imp 10609 89
all 10610
imp 10611 89
imp 10608 10612
ind 198
refl 0
law 10615
mp 10607 1184 10616
intro 10617
dne 10618
intro 10619
mp 10613 10614 10620
= 193 193
spec 10601 1 1184
refl 193
law 10624
mp 10622 10623 10625
intro 10626
intro 10627
intro 10628
gen 10629
mp 10606 10621 10630
mp 199 10597 10631
intro 10632
mp 186 10426 1184
spec 110 1 1184
spec 109 5 10635
subst 2403 5 1 1184 1555
mp 1469 10636 10637
mp 204 10634 10638
mp 1676 1677 10639
intro 10640
intro 10641
gen 10642
gen 10643
mp 190 10633 10644
intro 10645
nz 1
law 10647
+ 5 193
= 10649 8075
+ 1 6
= 10651 8107
= 6 0
imp 10652 10653
+ 1 168
= 10655 13
= 168 5
imp 10656 10657
all 10658
spec 46 193 1184
spec 10659 0 10660
spec 10654 5 10661
+ 17 6
= 10663 1
= 1 8077
refl 8075
law 10666
subst 10665 8075 5 8081 10667
subst 8053 5 8075 10668 1184
+ 17 5633
= 10670 1
+ 17 216
= 10672 8063
spec 5724 51 5725
spec 10673 1 10674
subst 10671 6969 8050 8061 10675
= 10663 25
refl 10649
law 10678
subst 10677 193 216 8121 10679
subst 10664 6968 8050 10676 10680
subst 10664 8050 7 8096 10681
subst 10664 7 8075 10669 10682
mp 10650 10662 10683
mp 10598 10648 10684
mp 89 1184 10685
intro 10686
gen 10687
mp 179 1184 10688
intro 10689
dne 10690
intro 10691
gen 10692
mp 182 10646 10693
intro 10694
spec 10308 1 1184
+ 283 5
= 10697 193
= 1 135
refl 25
law 10700
subst 10699 25 5 1184 10701
subst 2403 5 25 10702 1555
= 10697 1
+ 51 42
s 25
s 135
= 1 10707
= 10707 1
+ 42 51
+ 5 112
+ 10711 51
= 10712 1
+ 1 8054
spec 6970 17 6972
+ 1 8072
+ 5 6485
= 10717 8
refl 10716
law 10719
subst 10718 8072 8054 8486 10720
+ 10711 1
= 10722 5722
spec 22 17 5414
spec 10723 51 10724
subst 10713 10716 10714 10721 10725
subst 10713 10714 10705 10715 10726
s 42
= 1 10712
+ 42 0
s 10730
+ 10711 0
s 10732
= 10733 193
add0 42
law 10735
refl 10731
law 10737
subst 10734 10730 42 10736 10738
addS 42 0
law 10740
subst 10713 10731 10728 10739 10741
refl 10710
law 10743
subst 10729 10710 10728 10742 10744
= 10707 193
spec 3229 1 3230
refl 10706
law 10748
subst 10746 25 42 10747 10749
subst 10709 10728 10710 10745 10750
subst 10709 10710 10705 10727 10751
subst 10708 10706 10705 10752 10749
+ 6277 5
= 10754 1
+ 51 135
= 10756 216
refl 8063
law 10758
subst 10757 25 42 10747 10759
= 10482 10463
spec 7505 17 7506
spec 10761 1 10762
subst 10755 8063 10705 10760 10763
= 10697 13
refl 169
law 10766
subst 10765 168 8054 8501 10767
subst 10704 8062 10705 10764 10768
subst 10704 10705 10706 10753 10769
subst 10698 25 5 10703 10770
mp 170 10696 10771
intro 10772
mp 10310 1184 10773
intro 10774
gen 10775
mp 107 1184 10776
intro 10777
dne 10778
intro 10779
gen 10780
gen 10781
mp 176 10695 10782
intro 10783
spec 130 1 1184
+ 113 5
= 10786 18
= 6200 113
= 3030 112
imp 10788 10789
= 2873 8
= 2872 5
imp 10791 10792
all 10793
spec 40 113 1184
spec 10794 17 10795
spec 10790 5 10796
+ 3030 17
= 10798 1
+ 1 10711
+ 133 5
= 1 10801
= 10801 1
+ 17 127
+ 10804 5
= 10805 1
+ 5 3228
spec 32 112 5740
+ 17 3030
= 10809 25
refl 5722
law 10811
subst 10810 113 3228 10466 10812
+ 10804 1
+ 17 128
= 10814 10815
spec 5371 112 5372
spec 10816 1 10817
subst 10806 5722 10807 10813 10818
subst 10806 10807 10800 10808 10819
= 10801 13
spec 5871 5 5872
refl 159
law 10823
subst 10821 135 10711 10822 10824
subst 10803 10722 10800 10820 10825
subst 10802 159 10800 10826 10824
+ 3228 5
+ 5 127
+ 10829 17
= 10830 1
+ 1 135
+ 5 133
= 10833 8
refl 10832
law 10835
subst 10834 135 10711 10822 10836
+ 10829 1
= 10838 5892
spec 22 112 5414
spec 10839 5 10840
subst 10831 10832 10800 10837 10841
= 10798 42
refl 10786
law 10844
subst 10843 113 3228 10466 10845
subst 10799 10828 10800 10842 10846
subst 10799 10800 159 10827 10847
subst 10799 159 18 1184 10848
mp 10787 10797 10849
mp 114 10785 10850
intro 10851
mp 132 1184 10852
intro 10853
gen 10854
mp 162 1184 10855
intro 10856
dne 10857
intro 10858
gen 10859
gen 10860
gen 10861
mp 167 10784 10862
intro 10863
* 364 112
+ 10865 1
= 10866 146
imp 10867 89
all 10868
imp 10869 89
* 512 127
+ 10871 1
= 10872 10865
imp 10873 89
all 10874
imp 10875 89
+ 6108 5979
+ 10865 10877
= 10878 146
spec 10874 10877 1184
+ 6133 64
+ 10871 10881
= 10882 6626
= 1 5251
refl 475
law 10885
subst 10884 475 127 1184 10886
subst 4176 127 475 10887 4178
* 5251 5
+ 6133 10889
+ 10871 10890
* 5251 1
= 10891 10892
= 1 3030
refl 113
law 10895
subst 10894 113 17 1184 10896
subst 5282 17 113 10897 5289
= 10891 1
+ 6108 6248
+ 5295 10900
+ 64 10901
* 475 113
* 5251 3030
= 1 10904
= 10904 1
+ 5 364
* 10907 3228
+ 17 512
* 10909 10829
= 10910 1
+ 64 6108
+ 5295 6248
+ 10912 10913
+ 6132 6133
* 127 512
+ 5314 10916
+ 10915 10917
= 10918 1
+ 6108 10913
+ 64 10920
+ 6133 10917
+ 6132 10922
= 10923 6151
+ 6133 5341
+ 5314 7490
= 10925 10926
spec 8545 5295 8546
spec 10927 6248 10928
refl 10921
law 10930
subst 10924 10920 10901 10929 10931
+ 10915 1
+ 6132 7490
= 10933 10934
spec 6268 6108 6269
spec 10935 10913 10936
subst 10919 10921 10902 10932 10937
* 5 3228
* 364 3228
+ 10939 10940
* 17 10829
* 512 10829
+ 10942 10943
= 10944 1
+ 10912 10940
+ 10915 10943
= 10947 10933
= 10943 1
+ 5630 10865
+ 5952 10871
= 10951 1
+ 5295 10865
+ 5314 10871
= 10954 5341
spec 5959 112 5960
refl 10953
law 10957
subst 10955 10865 6248 10956 10958
+ 1 10871
= 10951 10960
refl 10950
law 10962
subst 10961 5630 5295 5961 10963
subst 10952 10953 10913 10959 10964
* 512 8
+ 5952 5958
= 10966 10967
* 519 8
* 519 5
+ 10970 8689
= 10969 10971
all 10972
spec 74 364 1184
spec 10973 1 10974
spec 10968 112 10975
subst 10949 10950 10913 10965 10976
refl 10946
law 10978
subst 10948 10940 10913 10977 10979
+ 1 10943
= 10944 10981
= 10942 1
+ 59 6108
+ 69 6133
= 10985 8365
refl 10984
law 10987
subst 10986 59 64 7550 10988
spec 5482 1 5483
spec 72 112 10990
subst 10983 10984 10912 10989 10991
refl 10941
law 10993
subst 10982 10939 10912 10992 10994
subst 10945 10946 10914 10980 10995
* 10909 1
+ 70 5958
= 10997 10998
* 135 1
+ 238 59
= 11000 11001
all 11002
spec 80 5 1184
spec 11003 364 11004
spec 10999 3228 11005
subst 10911 10941 10914 10996 11006
subst 10911 10914 10902 10938 11007
* 10907 113
* 10909 3030
= 11010 10997
refl 11009
law 11012
subst 11011 113 3228 10466 11013
* 1 3030
= 10904 11015
spec 5576 5 5577
refl 10903
law 11018
subst 11016 475 10907 11017 11019
subst 10906 11009 10908 11014 11020
subst 10906 10908 10902 11008 11021
subst 10905 10903 10902 11022 11019
+ 5295 6108
+ 64 11024
+ 6248 11025
+ 5314 6133
+ 6132 11027
+ 10916 11028
= 11029 1
+ 6248 11024
+ 64 11031
+ 10916 11027
+ 6132 11033
= 11034 6151
= 11033 1
+ 6248 6108
+ 5295 11037
+ 10916 6133
+ 5314 11039
= 11040 5341
+ 10916 1
+ 1 10916
= 11042 11043
spec 15 6248 1184
spec 11044 6108 11045
refl 11038
law 11047
subst 11041 11037 10900 11046 11048
+ 10916 5341
+ 5314 11042
= 11050 11051
* 364 519
+ 11053 8
+ 11053 1
+ 5 11055
= 11054 11056
all 11057
spec 34 6248 1184
spec 11058 5295 11059
spec 11052 6108 11060
subst 11036 11038 10901 11049 11061
refl 11032
law 11063
subst 11035 11031 10901 11062 11064
+ 10916 6151
+ 6132 11042
= 11066 11067
spec 11058 64 11059
spec 11068 11024 11069
subst 11030 11032 10902 11065 11070
* 475 1
+ 6108 11072
+ 6248 11073
+ 10916 10890
= 11075 11042
= 10890 1
+ 64 5295
+ 6108 11078
+ 6132 5314
+ 6133 11080
= 11081 1
+ 6108 5295
+ 64 11083
+ 6133 5314
+ 6132 11085
= 11086 6151
spec 8366 5295 8367
refl 11084
law 11089
subst 11087 11083 11024 11088 11090
+ 6133 6151
= 11092 10934
spec 8545 64 8546
spec 11093 5295 11094
subst 11082 11084 11025 11091 11095
= 10890 7490
= 10889 1
* 10907 1
* 10909 5
= 11100 1
+ 59 5630
+ 69 5952
= 11103 1
+ 64 5630
+ 6132 5952
= 11106 6151
refl 11105
law 11108
subst 11107 5630 5295 5961 11109
= 11103 5965
refl 11102
law 11112
subst 11111 59 64 7550 11113
subst 11104 11105 11078 11110 11114
spec 10999 1 11005
subst 11101 11102 11078 11115 11116
= 10889 64
refl 11072
law 11119
subst 11118 475 10907 11017 11120
subst 11098 11099 11078 11117 11121
refl 11073
law 11123
subst 11097 11072 11078 11122 11124
subst 11077 11079 11025 11096 11125
refl 11074
law 11127
subst 11076 11073 11025 11126 11128
+ 1 10890
= 10891 11130
+ 10865 11073
refl 11132
law 11133
subst 11131 10865 6248 10956 11134
subst 10899 11074 11026 11129 11135
subst 10899 11026 10902 11071 11136
subst 10899 10902 10903 11023 11137
subst 10893 113 17 10898 11138
subst 10883 475 127 10888 11139
mp 10879 10880 11140
intro 11141
mp 10876 1184 11142
intro 11143
gen 11144
mp 116 1184 11145
intro 11146
dne 11147
mp 10870 1184 11148
intro 11149
gen 11150
mp 131 1184 11151
intro 11152
dne 11153
intro 11154
intro 11155
gen 11156
gen 11157
gen 11158
gen 11159
mp 158 10864 11160
intro 11161
+ 364 112
+ 11163 1
= 11164 133
imp 11165 89
all 11166
imp 11167 89
+ 512 127
+ 11169 1
= 11170 11163
imp 11171 89
all 11172
imp 11173 89
+ 11163 8
= 11175 133
spec 11172 8 1184
+ 11169 18
= 11178 3228
+ 5251 1
= 11178 11180
= 11178 1
+ 112 364
+ 5 11183
+ 1 11184
+ 475 113
+ 5251 3030
= 1 11187
= 11187 1
+ 10907 3228
+ 10909 10829
= 11191 1
+ 1 11183
+ 5 11193
spec 32 11183 5740
+ 364 3228
+ 5 11196
+ 512 10829
+ 17 11198
= 11199 25
= 11198 1
+ 1 11163
+ 5 11169
= 11203 8
spec 5576 112 5577
refl 11202
law 11206
subst 11204 11163 11183 11205 11207
+ 512 8
+ 5 2952
= 11209 11210
+ 519 8
+ 5 2967
= 11212 11213
all 11214
spec 34 364 1184
spec 11215 1 11216
spec 11211 112 11217
subst 11201 11202 11193 11208 11218
refl 11197
law 11220
subst 11200 11196 11193 11219 11221
+ 10909 1
+ 17 2952
= 11223 11224
spec 5371 364 5372
spec 11225 3228 11226
subst 11192 11197 11194 11222 11227
subst 11192 11194 11185 11195 11228
+ 10907 113
+ 10909 3030
= 11231 11223
refl 11230
law 11233
subst 11232 113 3228 10466 11234
+ 1 3030
= 11187 11236
refl 11186
law 11238
subst 11237 475 10907 11017 11239
subst 11189 11230 11190 11235 11240
subst 11189 11190 11185 11229 11241
subst 11188 11186 11185 11242 11239
+ 11183 13
+ 127 512
+ 11245 5423
= 11246 1
+ 1 10907
+ 112 11248
+ 5 10909
+ 127 11250
= 11251 1
+ 112 10907
+ 1 11253
+ 127 10909
+ 5 11255
= 11256 8
+ 127 25
= 11258 10815
spec 5883 5 5884
spec 11259 364 11260
refl 11254
law 11262
subst 11257 11253 11184 11261 11263
spec 5893 10907 5894
subst 11252 11254 11185 11264 11265
+ 364 13
+ 112 11267
+ 512 5423
+ 127 11269
= 11270 128
= 11269 1
+ 1 475
+ 5 5251
= 11274 8
refl 11273
law 11276
subst 11275 475 10907 11017 11277
spec 11211 5 11217
subst 11272 11273 11248 11278 11279
refl 11268
law 11281
subst 11271 11267 11248 11280 11282
+ 11245 1
+ 127 2952
= 11284 11285
+ 475 1
= 11287 5880
all 11288
spec 23 112 1184
spec 11289 364 11290
spec 11286 13 11291
subst 11247 11268 11249 11283 11292
subst 11247 11249 11185 11266 11293
+ 11183 8
+ 11245 18
= 11296 11284
refl 11295
law 11298
subst 11297 8 13 5682 11299
+ 1 18
= 11178 11301
refl 11175
law 11303
subst 11302 11163 11183 11205 11304
subst 11182 11295 11244 11300 11305
subst 11182 11244 11185 11294 11306
subst 11182 11185 11186 11243 11307
subst 11181 113 17 10898 11308
subst 11179 475 127 10888 11309
mp 11176 11177 11310
intro 11311
mp 11174 1184 11312
intro 11313
gen 11314
mp 116 1184 11315
intro 11316
dne 11317
mp 11168 1184 11318
intro 11319
gen 11320
mp 131 1184 11321
intro 11322
dne 11323
intro 11324
intro 11325
gen 11326
gen 11327
gen 11328
gen 11329
mp 145 11162 11330
intro 11331
= 5891 17
spec 10222 8 1184
+ 364 18
= 11335 1
= 11335 13
= 1 2872
subst 11338 3030 112 1184 3037
refl 112
law 11340
subst 7292 112 3030 11339 11341
+ 1 10829
+ 2872 5
= 1 11344
= 11344 1
+ 3225 5
= 11347 1
+ 5 4210
spec 32 127 5740
+ 17 475
= 11351 25
spec 5647 1 5648
refl 5892
law 11354
subst 11352 128 4210 11353 11355
+ 3225 1
+ 17 2940
= 11357 11358
spec 5371 127 5372
spec 11359 1 11360
subst 11348 5892 11349 11356 11361
subst 11348 11349 11343 11350 11362
= 11344 13
spec 5647 5 5648
refl 6200
law 11366
subst 11364 3030 10829 11365 11367
subst 11346 10838 11343 11363 11368
subst 11345 6200 11343 11369 11367
+ 127 13
+ 364 5423
= 11372 1
+ 5 2872
= 11374 8
refl 11236
law 11376
subst 11375 3030 10829 11365 11377
all 11211
spec 34 127 1184
spec 11379 1 11380
spec 5882 5 11381
subst 11373 11236 11343 11378 11382
= 11335 2940
refl 5891
law 11385
subst 11384 8 13 5682 11386
subst 11336 11371 11343 11383 11387
subst 11336 11343 6200 11370 11388
subst 11337 3030 112 11342 11389
subst 11336 113 17 10898 11390
mp 11333 11334 11391
intro 11392
mp 10224 1184 11393
intro 11394
gen 11395
mp 116 1184 11396
intro 11397
dne 11398
mp 4929 1184 11399
intro 11400
gen 11401
mp 116 1184 11402
intro 11403
dne 11404
intro 11405
intro 11406
gen 11407
gen 11408
gen 11409
mp 126 11332 11410
intro 11411
= 8075 1
spec 106 0 1184
= 8077 1
subst 11415 5 1 1184 8081
mp 11413 11414 11416
intro 11417
intro 11418
gen 11419
gen 11420
mp 111 11412 11421
intro 11422
= 8102 193
spec 100 51 1184
= 1 6
subst 11426 193 216 8121 10625
subst 8106 216 193 11427 8104
mp 11424 11425 11428
intro 11429
gen 11430
mp 103 11423 11431
intro 11432
spec 95 1 1184
spec 3 1 1184
mp 3 11434 11435
intro 11436
gen 11437
mp 98 11433 11438
intro 11439
= 8107 1
spec 90 0 1184
mp 11441 11442 8111
intro 11443
gen 11444
mp 93 11440 11445
intro 11446
* 69 193
* 5 193
* 17 11449
= 11448 11450
imp 84 11451
all 11452
* 59 0
* 1 0
* 5 11455
= 11454 11456
ind 84
* 69 0
= 11459 1
* 5 0
* 17 0
= 11462 70
= 1 11461
mul0 1
law 11465
refl 11455
law 11467
subst 11464 11455 0 11466 11468
refl 11461
law 11470
subst 11463 0 11455 11469 11471
= 1 11462
mul0 5
law 11474
subst 11473 11461 0 11475 11471
subst 9637 11461 11456 11472 11476
mul0 59
law 11478
subst 11460 0 11456 11477 11479
mp 11457 11458 11480
* 348 6
= 11482 1
+ 82 69
* 348 5
+ 11485 348
= 11486 1
+ 83 69
+ 8796 348
= 11489 1
+ 59 5
* 17 11491
+ 69 17
* 112 11493
= 11494 238
* 17 6
= 1 11496
mulS 5 1
law 11498
refl 11449
law 11500
subst 11497 11449 11491 11499 11501
refl 11492
law 11503
subst 11495 11491 11449 11502 11504
= 1 11494
+ 69 1
* 112 11507
+ 8796 238
= 11508 11509
spec 6336 59 6337
spec 11510 5 11511
subst 11506 11492 11488 11512 11504
subst 11490 11492 11450 11505 11513
= 11486 7855
refl 11484
law 11516
subst 11515 82 83 1184 11517
subst 11487 11488 11450 11514 11518
mulS 69 1
law 11520
subst 11483 11484 11450 11519 11521
intro 11522
gen 11523
mp 11453 11481 11524
gen 11525
gen 11526
mp 87 11447 11527
intro 11528
+ 112 17
* 11530 5
= 11531 1
* 1 18
* 5 11530
= 11534 1
+ 7458 64
+ 6108 6132
= 11537 1
+ 70 64
+ 148 6132
+ 148 1
= 11540 11541
spec 66 1 1184
spec 65 5 11543
refl 11539
law 11545
subst 11542 64 59 11544 11546
+ 1 6132
= 11537 11548
spec 65 17 11543
refl 11536
law 11551
subst 11549 7458 70 11550 11552
subst 11538 11539 77 11547 11553
* 5 113
+ 6108 59
= 11555 11556
spec 73 17 5519
spec 11557 5 11558
subst 11535 11536 77 11554 11559
* 11530 1
* 1 11530
= 11561 11562
spec 66 18 1184
spec 11563 1 11564
subst 11532 11533 77 11560 11565
gen 11566
gen 11567
gen 11568
mp 81 11529 11569
intro 11570
* 17 10649
* 17 193
+ 69 11573
= 11572 11574
imp 72 11575
all 11576
* 5 8107
+ 59 11461
= 11578 11579
ind 72
* 17 8075
= 11582 1
= 69 1
+ 59 0
+ 69 0
= 11586 11507
refl 11585
law 11588
subst 11587 0 11461 11476 11589
= 1 11586
add0 59
law 11592
subst 11591 11585 59 11593 11589
subst 11584 11585 11579 11590 11594
= 11582 70
refl 11578
law 11597
subst 11596 8107 1 8111 11598
subst 11583 59 11579 11595 11599
mp 11580 11581 11600
* 112 10663
= 11602 1
* 17 9
s 18
* 112 11605
= 11606 1
+ 68 17
* 112 18
+ 11609 112
= 11610 1
+ 71 17
+ 348 148
+ 11613 112
= 11614 1
+ 70 17
+ 69 11616
+ 148 112
+ 348 11618
+ 348 1
= 11619 11620
* 112 6
= 1 11622
mulS 17 1
law 11624
refl 11573
law 11626
subst 11623 11573 11616 11625 11627
refl 11617
law 11629
subst 11621 11616 11573 11628 11630
+ 11613 1
+ 348 11541
= 11632 11633
+ 6103 5
+ 11635 1
+ 6103 8
= 11636 11637
all 11638
spec 23 69 1184
spec 11639 70 11640
spec 11634 17 11641
subst 11615 11617 11574 11631 11642
= 11610 3228
refl 11608
law 11645
subst 11644 68 71 1184 11646
subst 11611 11612 11574 11643 11647
mulS 17 8
law 11649
subst 11607 11608 11574 11648 11650
= 11602 238
addS 5 1
law 11653
refl 11572
law 11655
subst 11652 10649 9 11654 11656
subst 11603 11604 11574 11651 11657
intro 11658
gen 11659
mp 11577 11601 11660
gen 11661
gen 11662
mp 75 11571 11663
intro 11664
= 11449 9663
imp 65 11666
all 11667
= 11455 48
ind 65
= 11461 1
* 0 5
= 1 11672
spec 49 1 1184
refl 48
law 11675
subst 11673 48 0 11674 11676
subst 11671 0 48 11677 11466
mp 11669 11670 11678
= 11496 1
= 11493 1
+ 64 5
* 6 17
= 1 11683
spec 62 1 1184
spec 61 5 11685
refl 9663
law 11687
subst 11684 9663 11682 11686 11688
= 11493 42
refl 11491
law 11691
subst 11690 59 64 1184 11692
subst 11681 11682 9663 11689 11693
subst 11680 11491 9663 11694 11499
intro 11695
gen 11696
mp 11668 11679 11697
gen 11698
mp 67 11665 11699
intro 11700
* 6 193
+ 11449 193
= 11702 11703
imp 61 11704
all 11705
+ 11455 0
= 9773 11707
ind 61
= 9777 1
+ 11461 0
= 1 11711
add0 11455
law 11713
refl 11707
law 11715
subst 11712 11707 11455 11714 11716
subst 9637 11455 11707 11717 11469
subst 11710 0 11707 11718 9781
mp 11708 11709 11719
* 168 6
= 11721 1
+ 8330 168
= 11723 1
+ 60 6
+ 69 5
+ 11726 168
= 11727 1
+ 60 5
s 11729
+ 11726 17
s 11731
= 11732 1
+ 11491 1
s 11734
+ 11493 5
s 11736
= 11737 1
+ 11491 193
+ 11493 6
= 11740 10651
refl 11739
law 11742
subst 11741 11491 11449 11502 11743
= 1 11740
addS 11491 1
law 11746
subst 11745 11739 11735 11747 11743
subst 11738 11739 11703 11744 11748
= 11732 193
+ 11726 1
+ 11507 5
= 11751 11752
+ 445 1
+ 11620 5
= 11754 11755
all 11756
spec 29 59 1184
spec 11757 1 11758
spec 11753 5 11759
refl 11730
law 11761
subst 11750 11729 11734 11760 11762
subst 11733 11735 11703 11749 11763
addS 60 5
law 11765
subst 11728 11730 11703 11764 11766
= 11723 10655
subst 11768 58 60 1184 9905
subst 11724 11725 11703 11767 11769
mulS 6 1
law 11771
subst 11722 9903 11703 11770 11772
intro 11773
gen 11774
mp 11706 11720 11775
gen 11776
mp 63 11701 11777
intro 11778
* 51 193
= 11780 193
imp 56 11781
all 11782
* 51 0
= 11784 0
ind 56
mul0 51
law 11787
mp 11785 11786 11788
* 51 6
= 11790 1
+ 55 51
+ 5941 51
= 11793 1
+ 55 0
s 11795
+ 5941 0
s 11797
= 11798 1
s 55
s 5941
= 11801 193
refl 11800
law 11803
subst 11802 55 1 1184 11804
= 11798 193
add0 55
law 11807
refl 11796
law 11809
subst 11806 11795 55 11808 11810
subst 11799 11800 193 11805 11811
addS 55 0
law 11813
subst 11794 11796 193 11812 11814
mulS 51 1
law 11816
subst 11791 11792 193 11815 11817
intro 11818
gen 11819
mp 11783 11789 11820
mp 57 11779 11821
intro 11822
= 5465 1
+ 11455 1
+ 11461 5
= 11826 1
= 11826 13
refl 11825
law 11829
subst 11828 11455 0 11466 11830
subst 11827 2 1 11435 11831
mulS 1 0
law 11833
subst 11824 11825 1 11832 11834
gen 11835
mp 54 11823 11836
intro 11837
* 0 193
= 11839 0
imp 49 11840
all 11841
* 0 0
= 11843 0
ind 49
mul0 0
law 11846
mp 11844 11845 11847
* 0 6
= 11849 1
+ 48 0
+ 11672 0
= 11852 1
add0 48
law 11854
subst 11853 48 0 1184 11855
mulS 0 1
law 11857
subst 11850 11851 0 11856 11858
intro 11859
gen 11860
mp 11842 11848 11861
mp 50 11838 11862
intro 11863
= 113 25
imp 11865 4207
= 128 8
= 127 5
imp 11867 11868
all 11869
spec 40 17 1184
spec 11870 5 11871
spec 11866 1 11872
= 135 1
= 10711 1
spec 14 5 8103
subst 11875 13 8 11876 1184
subst 11874 42 8 11877 10747
mp 36 11873 11878
intro 11879
gen 11880
gen 11881
gen 11882
mp 47 11864 11883
intro 11884
+ 17 193
= 11886 10649
imp 11887 37
imp 38 11888
all 11889
= 8075 8107
imp 11891 104
ind 38
subst 11415 8107 1 8111 1184
subst 795 8075 1 11894 10668
intro 11895
mp 11892 11893 11896
= 10706 9
inj 25 8
law 11899
+ 112 6
= 11901 1
subst 11902 10649 9 11654 1184
= 1 11901
addS 17 1
law 11905
refl 11886
law 11907
subst 11904 11886 10706 11906 11908
subst 10709 11886 9 11903 11909
mp 11898 11900 11910
mp 36 1184 11911
intro 11912
intro 11913
gen 11914
mp 11890 11897 11915
gen 11916
gen 11917
mp 41 11885 11918
intro 11919
+ 112 18
= 11921 1
+ 11530 5
= 11923 1
+ 5423 1
+ 17 112
+ 11926 1
= 11927 6178
spec 5371 17 5372
spec 11928 1 11929
= 11923 13
spec 3229 5 3230
refl 19
law 11933
subst 11931 18 5423 11932 11934
subst 11924 11925 31 11930 11935
= 1 11923
+ 11530 1
= 11938 6177
spec 6202 5 6203
spec 11939 1 11940
subst 11937 19 20 11941 11934
subst 11922 19 31 11936 11942
gen 11943
gen 11944
gen 11945
mp 35 11920 11946
intro 11947
+ 17 13
+ 135 17
= 1 11950
spec 6202 1 6203
spec 5370 5 11952
refl 26
law 11954
subst 11951 26 11949 11953 11955
= 11921 113
refl 20
law 11958
subst 11957 8 13 5682 11959
subst 11922 11949 26 11956 11960
subst 11924 20 26 11961 11941
gen 11962
gen 11963
gen 11964
mp 30 11948 11965
intro 11966
+ 18 193
+ 17 10649
= 11968 11969
imp 21 11970
all 11971
+ 8 0
+ 5 8107
= 11973 11974
ind 21
+ 18 0
= 11977 1
= 18 25
= 1 8075
refl 8107
law 11981
subst 11980 8107 1 8111 11982
refl 8
law 11984
subst 11979 1 8107 11983 11985
add0 8
law 11987
subst 11978 8 11974 11986 11988
mp 11975 11976 11989
+ 11530 6
= 11991 1
s 19
s 11923
= 11994 1
s 20
s 11921
= 11997 1
+ 17 9
+ 112 11605
= 12000 113
= 1 10663
subst 12002 10649 9 11654 10679
refl 11999
law 12004
subst 12001 9 10649 12003 12005
= 1 12000
addS 17 8
law 12008
subst 12007 11999 11996 12009 12005
subst 11998 11999 11969 12006 12010
= 11994 193
refl 11993
law 12013
subst 12012 19 20 1184 12014
subst 11995 11996 11969 12011 12015
addS 18 1
law 12017
subst 11992 11993 11969 12016 12018
intro 12019
gen 12020
mp 11972 11990 12021
gen 12022
gen 12023
mp 24 11967 12024
intro 12025
= 10649 8045
imp 14 12027
all 12028
= 8107 2
ind 14
+ 0 5
= 1 12032
refl 2
law 12034
subst 12033 2 1 11435 12035
subst 11413 1 2 12036 8111
mp 12030 12031 12037
= 11605 1
s 13
= 1 8048
spec 11 1 1184
spec 10 5 12042
subst 12041 8045 12040 12043 8123
= 11605 193
refl 9
law 12046
subst 12045 8 13 1184 12047
subst 12039 12040 8045 12044 12048
subst 10664 9 8045 12049 11654
intro 12050
gen 12051
mp 12029 12038 12052
gen 12053
mp 16 12026 12054
intro 12055
+ 6 193
s 10649
= 12057 12058
imp 10 12059
all 12060
+ 193 0
= 12062 8108
ind 10
+ 6 0
= 12065 1
subst 10600 1 8107 11983 10625
add0 193
law 12068
subst 12066 193 8108 12067 12069
mp 12063 12064 12070
+ 168 6
= 12072 1
s 7
s 8051
= 12075 1
s 9
s 11605
= 12078 193
refl 12077
law 12080
subst 12079 9 10649 12003 12081
= 12075 193
refl 12074
law 12084
subst 12083 7 9 1184 12085
subst 12076 12077 12058 12082 12086
addS 6 1
law 12088
subst 12073 12074 12058 12087 12089
intro 12090
gen 12091
mp 12061 12071 12092
gen 12093
mp 12 12056 12094
intro 12095
+ 0 193
= 12097 193
imp 3 12098
all 12099
+ 0 0
= 12101 0
ind 3
add0 0
law 12104
mp 12102 12103 12105
+ 0 6
= 12107 1
s 2
s 12032
= 12110 193
refl 12109
law 12112
subst 12111 2 1 1184 12113
addS 0 1
law 12115
subst 12108 12109 193 12114 12116
intro 12117
gen 12118
mp 12100 12106 12119
mp 4 12096 12120"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n8 = n9)) → (((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n8 = n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n10)))) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → (n8 = n9)) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n8 = n10)))))))))))))))))) :=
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
