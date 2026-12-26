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
v n12
s 66
+ 67 2
v n6
= 68 69
imp 70 8
all 71
imp 72 8
= 2 0
imp 73 74
+ 69 2
= 76 66
imp 77 8
all 78
imp 79 8
v n9
+ 81 22
v n15
= 82 83
s 1
+ 85 2
= 86 6
imp 87 8
all 88
imp 89 8
+ 13 1
= 12 91
imp 92 8
all 93
imp 94 8
imp 95 8
imp 90 96
imp 97 8
v n20
= 50 99
imp 100 8
all 101
imp 102 8
* 49 22
s 104
= 43 105
imp 106 8
all 107
imp 108 8
* 2 105
+ 110 4
= 25 111
imp 112 8
all 113
imp 114 8
imp 115 8
imp 109 116
imp 117 8
* 49 4
s 119
+ 120 2
s 49
* 122 22
s 123
= 121 124
imp 125 8
all 126
imp 127 8
* 2 124
+ 129 119
= 25 130
imp 131 8
all 132
imp 133 8
imp 134 8
imp 128 135
imp 136 8
imp 118 137
imp 103 138
all 139
all 140
s 44
+ 142 2
v n18
s 144
* 145 4
s 146
= 143 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 44
= 12 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 160 8
imp 141 161
imp 162 8
imp 163 8
imp 98 164
imp 165 8
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
v n14
= 50 173
imp 174 8
all 175
imp 176 8
imp 177 138
all 178
all 179
+ 26 2
* 67 4
s 182
= 181 183
imp 184 8
all 185
imp 186 8
* 2 183
+ 188 25
= 12 189
imp 190 8
all 191
imp 192 8
imp 193 8
imp 187 194
imp 195 8
imp 196 8
imp 180 197
imp 198 8
imp 199 8
imp 98 200
imp 201 8
imp 202 8
all 203
imp 204 8
imp 205 8
all 206
imp 207 8
v n8
= 50 209
imp 210 8
all 211
imp 212 8
imp 213 138
all 214
all 215
s 69
* 217 4
s 218
= 24 219
imp 220 8
all 221
imp 222 8
* 2 219
+ 224 22
= 12 225
imp 226 8
all 227
imp 228 8
imp 229 8
imp 223 230
imp 231 8
imp 232 8
imp 216 233
imp 234 8
imp 235 8
imp 98 236
imp 237 8
imp 238 8
all 239
imp 240 8
imp 241 8
all 242
imp 243 8
* 4 2
* 245 25
= 246 12
imp 247 8
imp 244 248
imp 249 8
imp 250 8
imp 208 251
imp 252 8
imp 253 8
imp 172 254
imp 255 8
imp 256 8
imp 84 257
imp 258 8
imp 259 8
all 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
imp 268 8
all 269
imp 270 8
imp 80 271
imp 272 8
imp 75 273
imp 274 8
+ 2 2
= 69 276
imp 277 8
all 278
imp 279 8
= 12 2
imp 280 281
imp 280 8
= 12 0
imp 283 284
imp 285 8
imp 282 286
imp 287 8
imp 288 8
imp 275 289
imp 290 8
imp 291 8
all 292
imp 293 8
v n10
= 143 295
imp 296 8
all 297
imp 298 8
imp 299 74
+ 295 2
= 301 44
imp 302 8
all 303
imp 304 8
v n13
+ 306 22
= 307 209
= 50 306
imp 309 8
all 310
imp 311 8
imp 312 138
all 313
all 314
v n11
s 316
* 317 4
s 318
= 143 319
imp 320 8
all 321
imp 322 8
* 2 319
+ 324 44
= 12 325
imp 326 8
all 327
imp 328 8
imp 329 8
imp 323 330
imp 331 8
imp 332 8
imp 315 333
imp 334 8
imp 335 8
imp 98 336
imp 337 8
imp 338 8
all 339
imp 340 8
imp 341 8
all 342
imp 343 8
= 50 144
imp 345 8
all 346
imp 347 8
imp 348 138
all 349
all 350
v n16
s 352
* 353 4
s 354
= 181 355
imp 356 8
all 357
imp 358 8
* 2 355
+ 360 25
= 12 361
imp 362 8
all 363
imp 364 8
imp 365 8
imp 359 366
imp 367 8
imp 368 8
imp 351 369
imp 370 8
imp 371 8
imp 98 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 377 8
all 378
imp 379 8
imp 380 251
imp 381 8
imp 382 8
imp 344 383
imp 384 8
imp 385 8
imp 308 386
imp 387 8
imp 388 8
all 389
imp 390 8
imp 391 8
all 392
imp 393 8
imp 394 8
all 395
imp 396 8
imp 397 8
all 398
imp 399 8
imp 305 400
imp 401 8
imp 300 402
imp 403 8
= 12 245
imp 405 8
imp 404 406
imp 407 8
imp 408 8
imp 294 409
imp 410 8
imp 411 8
all 412
imp 413 8
imp 414 8
all 415
imp 416 8
+ 12 4
s 418
+ 419 2
s 23
* 421 25
s 422
= 420 423
imp 424 8
all 425
imp 426 8
* 2 423
+ 428 418
= 44 429
imp 430 8
all 431
imp 432 8
imp 433 8
imp 427 434
imp 435 8
imp 436 8
imp 417 437
imp 438 8
imp 439 8
imp 65 440
imp 441 8
imp 442 8
all 443
imp 444 8
imp 445 8
all 446
imp 447 8
imp 48 448
all 449
imp 450 8
imp 41 451
imp 452 8
imp 453 8
imp 21 454
imp 455 8
imp 456 8
all 457
imp 458 8
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
all 465
all 466
all 467
imp 283 281
imp 280 284
imp 470 8
imp 469 471
imp 472 8
imp 473 8
imp 275 474
imp 475 8
imp 476 8
all 477
imp 478 8
imp 479 409
imp 480 8
imp 481 8
all 482
imp 483 8
imp 484 8
all 485
imp 486 8
imp 487 437
imp 488 8
imp 489 8
imp 65 490
imp 491 8
imp 492 8
all 493
imp 494 8
imp 495 8
all 496
imp 497 8
imp 48 498
all 499
imp 500 8
imp 41 501
imp 502 8
imp 503 8
imp 21 504
imp 505 8
imp 506 8
all 507
imp 508 8
imp 509 8
all 510
imp 511 8
imp 512 8
all 513
imp 514 8
all 515
all 516
all 517
v n7
* 142 519
s 520
= 24 521
imp 522 8
all 523
imp 524 8
* 2 521
+ 526 22
= 209 527
imp 528 8
all 529
imp 530 8
imp 531 8
imp 525 532
imp 533 8
= 181 219
imp 535 8
all 536
imp 537 8
+ 224 25
= 12 539
imp 540 8
all 541
imp 542 8
imp 543 8
imp 538 544
imp 545 8
= 43 519
imp 547 8
all 548
imp 549 8
+ 353 2
= 551 209
imp 552 8
all 553
imp 554 8
imp 555 74
+ 209 2
= 557 352
imp 558 8
all 559
imp 560 8
+ 316 22
v n19
= 562 563
v n24
= 50 565
imp 566 8
all 567
imp 568 8
imp 569 138
all 570
all 571
v n22
s 573
* 574 4
s 575
= 143 576
imp 577 8
all 578
imp 579 8
* 2 576
+ 581 44
= 12 582
imp 583 8
all 584
imp 585 8
imp 586 8
imp 580 587
imp 588 8
imp 589 8
imp 572 590
imp 591 8
imp 592 8
imp 98 593
imp 594 8
imp 595 8
all 596
imp 597 8
imp 598 8
all 599
imp 600 8
= 50 352
imp 602 8
all 603
imp 604 8
imp 605 138
all 606
all 607
s 173
* 609 4
s 610
= 181 611
imp 612 8
all 613
imp 614 8
* 2 611
+ 616 25
= 12 617
imp 618 8
all 619
imp 620 8
imp 621 8
imp 615 622
imp 623 8
imp 624 8
imp 608 625
imp 626 8
imp 627 8
imp 98 628
imp 629 8
imp 630 8
all 631
imp 632 8
imp 633 8
all 634
imp 635 8
imp 636 251
imp 637 8
imp 638 8
imp 601 639
imp 640 8
imp 641 8
imp 564 642
imp 643 8
imp 644 8
all 645
imp 646 8
imp 647 8
all 648
imp 649 8
imp 650 8
all 651
imp 652 8
imp 653 8
all 654
imp 655 8
imp 561 656
imp 657 8
imp 556 658
imp 659 8
= 209 276
imp 661 8
all 662
imp 663 8
imp 664 281
imp 664 8
imp 666 284
imp 667 8
imp 665 668
imp 669 8
imp 670 8
imp 660 671
imp 672 8
imp 673 8
all 674
imp 675 8
s 519
+ 677 2
= 678 173
imp 679 8
all 680
imp 681 8
imp 682 74
+ 173 2
= 684 519
imp 685 8
all 686
imp 687 8
v n17
+ 689 22
= 690 295
= 50 83
imp 692 8
all 693
imp 694 8
imp 695 138
all 696
all 697
s 306
* 699 4
s 700
= 143 701
imp 702 8
all 703
imp 704 8
* 2 701
+ 706 44
= 12 707
imp 708 8
all 709
imp 710 8
imp 711 8
imp 705 712
imp 713 8
imp 714 8
imp 698 715
imp 716 8
imp 717 8
imp 98 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 723 8
all 724
imp 725 8
= 50 573
imp 727 8
all 728
imp 729 8
imp 730 138
all 731
all 732
s 99
* 734 4
s 735
= 181 736
imp 737 8
all 738
imp 739 8
* 2 736
+ 741 25
= 12 742
imp 743 8
all 744
imp 745 8
imp 746 8
imp 740 747
imp 748 8
imp 749 8
imp 733 750
imp 751 8
imp 752 8
imp 98 753
imp 754 8
imp 755 8
all 756
imp 757 8
imp 758 8
all 759
imp 760 8
imp 761 251
imp 762 8
imp 763 8
imp 726 764
imp 765 8
imp 766 8
imp 691 767
imp 768 8
imp 769 8
all 770
imp 771 8
imp 772 8
all 773
imp 774 8
imp 775 8
all 776
imp 777 8
imp 778 8
all 779
imp 780 8
imp 688 781
imp 782 8
imp 683 783
imp 784 8
= 22 245
imp 786 8
imp 785 787
imp 788 8
imp 789 8
imp 676 790
imp 791 8
imp 792 8
all 793
imp 794 8
imp 795 8
all 796
imp 797 8
* 67 173
s 799
= 43 800
imp 801 8
all 802
imp 803 8
* 2 800
+ 805 4
= 83 806
imp 807 8
all 808
imp 809 8
imp 810 8
imp 804 811
imp 812 8
imp 813 406
imp 814 8
imp 815 8
imp 798 816
imp 817 8
imp 818 8
all 819
imp 820 8
imp 821 8
all 822
imp 823 8
imp 824 437
imp 825 8
imp 826 8
imp 65 827
imp 828 8
imp 829 8
all 830
imp 831 8
imp 832 8
all 833
imp 834 8
imp 550 835
all 836
imp 837 8
imp 546 838
imp 839 8
imp 840 8
imp 21 841
imp 842 8
imp 843 8
all 844
imp 845 8
imp 846 8
all 847
imp 848 8
+ 609 2
= 850 69
imp 851 8
all 852
imp 853 8
imp 854 74
= 76 173
imp 856 8
all 857
imp 858 8
= 82 689
= 143 736
imp 861 8
all 862
imp 863 8
+ 741 44
= 12 865
imp 866 8
all 867
imp 868 8
imp 869 8
imp 864 870
imp 871 8
imp 872 8
imp 733 873
imp 874 8
imp 875 8
imp 98 876
imp 877 8
imp 878 8
all 879
imp 880 8
imp 881 8
all 882
imp 883 8
imp 884 254
imp 885 8
imp 886 8
imp 860 887
imp 888 8
imp 889 8
all 890
imp 891 8
imp 892 8
all 893
imp 894 8
imp 895 8
all 896
imp 897 8
imp 898 8
all 899
imp 900 8
imp 859 901
imp 902 8
imp 855 903
imp 904 8
imp 905 289
imp 906 8
imp 907 8
all 908
imp 909 8
= 143 66
imp 911 8
all 912
imp 913 8
imp 914 74
+ 66 2
= 916 44
imp 917 8
all 918
imp 919 8
+ 83 22
= 921 209
= 181 147
imp 923 8
all 924
imp 925 8
+ 152 25
= 12 927
imp 928 8
all 929
imp 930 8
imp 931 8
imp 926 932
imp 933 8
imp 934 8
imp 141 935
imp 936 8
imp 937 8
imp 98 938
imp 939 8
imp 940 8
all 941
imp 942 8
imp 943 8
all 944
imp 945 8
imp 946 251
imp 947 8
imp 948 8
imp 344 949
imp 950 8
imp 951 8
imp 922 952
imp 953 8
imp 954 8
all 955
imp 956 8
imp 957 8
all 958
imp 959 8
imp 960 8
all 961
imp 962 8
imp 963 8
all 964
imp 965 8
imp 920 966
imp 967 8
imp 915 968
imp 969 8
imp 970 406
imp 971 8
imp 972 8
imp 910 973
imp 974 8
imp 975 8
all 976
imp 977 8
imp 978 8
all 979
imp 980 8
imp 981 437
imp 982 8
imp 983 8
imp 65 984
imp 985 8
imp 986 8
all 987
imp 988 8
imp 989 8
all 990
imp 991 8
imp 550 992
all 993
imp 994 8
imp 232 995
imp 996 8
imp 997 8
imp 21 998
imp 999 8
imp 1000 8
all 1001
imp 1002 8
imp 1003 8
all 1004
imp 1005 8
* 12 2
= 4 1007
imp 1006 1008
imp 849 1009
imp 534 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
= 181 44
imp 1020 8
all 1021
imp 1022 8
= 44 276
imp 1024 8
all 1025
imp 1026 8
imp 1027 8
= 143 25
imp 1029 8
all 1030
imp 1031 8
imp 1032 284
+ 25 2
= 1034 44
imp 1035 8
all 1036
imp 1037 8
+ 519 22
= 1039 209
= 50 66
imp 1041 8
all 1042
imp 1043 8
imp 1044 138
all 1045
all 1046
s 295
* 1048 4
s 1049
= 181 1050
imp 1051 8
all 1052
imp 1053 8
* 2 1050
+ 1055 25
= 12 1056
imp 1057 8
all 1058
imp 1059 8
imp 1060 8
imp 1054 1061
imp 1062 8
imp 1063 8
imp 1047 1064
imp 1065 8
imp 1066 8
imp 98 1067
imp 1068 8
imp 1069 8
all 1070
imp 1071 8
imp 1072 8
all 1073
imp 1074 8
* 245 69
= 1076 12
imp 1077 8
imp 244 1078
imp 1079 8
imp 1080 8
imp 1075 1081
imp 1082 8
imp 1083 8
imp 344 1084
imp 1085 8
imp 1086 8
imp 1040 1087
imp 1088 8
imp 1089 8
all 1090
imp 1091 8
imp 1092 8
all 1093
imp 1094 8
imp 1095 8
all 1096
imp 1097 8
imp 1098 8
all 1099
imp 1100 8
imp 1038 1101
imp 1102 8
imp 1033 1103
imp 1104 8
* 677 4
s 1106
= 181 1107
imp 1108 8
all 1109
imp 1110 8
* 2 1107
+ 1112 25
= 12 1113
imp 1114 8
all 1115
imp 1116 8
imp 1117 8
imp 1111 1118
imp 1119 8
= 43 209
imp 1121 8
all 1122
imp 1123 8
+ 699 2
= 1125 69
imp 1126 8
all 1127
imp 1128 8
imp 1129 74
= 76 306
imp 1131 8
all 1132
imp 1133 8
= 82 352
v n21
= 50 1136
imp 1137 8
all 1138
imp 1139 8
imp 1140 138
all 1141
all 1142
s 563
* 1144 4
s 1145
= 143 1146
imp 1147 8
all 1148
imp 1149 8
* 2 1146
+ 1151 44
= 12 1152
imp 1153 8
all 1154
imp 1155 8
imp 1156 8
imp 1150 1157
imp 1158 8
imp 1159 8
imp 1143 1160
imp 1161 8
imp 1162 8
imp 98 1163
imp 1164 8
imp 1165 8
all 1166
imp 1167 8
imp 1168 8
all 1169
imp 1170 8
imp 1171 254
imp 1172 8
imp 1173 8
imp 1135 1174
imp 1175 8
imp 1176 8
all 1177
imp 1178 8
imp 1179 8
all 1180
imp 1181 8
imp 1182 8
all 1183
imp 1184 8
imp 1185 8
all 1186
imp 1187 8
imp 1134 1188
imp 1189 8
imp 1130 1190
imp 1191 8
imp 1192 289
imp 1193 8
imp 1194 8
all 1195
imp 1196 8
= 143 316
imp 1198 8
all 1199
imp 1200 8
imp 1201 74
+ 316 2
= 1203 44
imp 1204 8
all 1205
imp 1206 8
+ 173 22
= 1208 209
= 50 563
imp 1210 8
all 1211
imp 1212 8
imp 1213 138
all 1214
all 1215
s 689
* 1217 4
s 1218
= 181 1219
imp 1220 8
all 1221
imp 1222 8
* 2 1219
+ 1224 25
= 12 1225
imp 1226 8
all 1227
imp 1228 8
imp 1229 8
imp 1223 1230
imp 1231 8
imp 1232 8
imp 1216 1233
imp 1234 8
imp 1235 8
imp 98 1236
imp 1237 8
imp 1238 8
all 1239
imp 1240 8
imp 1241 8
all 1242
imp 1243 8
imp 1244 251
imp 1245 8
imp 1246 8
imp 344 1247
imp 1248 8
imp 1249 8
imp 1209 1250
imp 1251 8
imp 1252 8
all 1253
imp 1254 8
imp 1255 8
all 1256
imp 1257 8
imp 1258 8
all 1259
imp 1260 8
imp 1261 8
all 1262
imp 1263 8
imp 1207 1264
imp 1265 8
imp 1202 1266
imp 1267 8
imp 1268 406
imp 1269 8
imp 1270 8
imp 1197 1271
imp 1272 8
imp 1273 8
all 1274
imp 1275 8
imp 1276 8
all 1277
imp 1278 8
imp 1279 437
imp 1280 8
imp 1281 8
imp 65 1282
imp 1283 8
imp 1284 8
all 1285
imp 1286 8
imp 1287 8
all 1288
imp 1289 8
imp 1124 1290
all 1291
imp 1292 8
imp 1120 1293
imp 1294 8
imp 1295 8
imp 21 1296
imp 1297 8
imp 1298 8
all 1299
imp 1300 8
imp 1301 8
all 1302
imp 1303 8
= 24 1107
imp 1305 8
all 1306
imp 1307 8
+ 1112 22
= 12 1309
imp 1310 8
all 1311
imp 1312 8
imp 1313 8
imp 1308 1314
imp 1315 8
imp 1192 474
imp 1317 8
imp 1318 8
all 1319
imp 1320 8
imp 1321 1271
imp 1322 8
imp 1323 8
all 1324
imp 1325 8
imp 1326 8
all 1327
imp 1328 8
imp 1329 437
imp 1330 8
imp 1331 8
imp 65 1332
imp 1333 8
imp 1334 8
all 1335
imp 1336 8
imp 1337 8
all 1338
imp 1339 8
imp 1124 1340
all 1341
imp 1342 8
imp 1316 1343
imp 1344 8
imp 1345 8
imp 21 1346
imp 1347 8
imp 1348 8
all 1349
imp 1350 8
imp 1351 8
all 1352
imp 1353 8
+ 2 12
= 4 1355
imp 1354 1356
imp 1304 1357
imp 1105 1358
imp 1028 1359
imp 1023 1360
all 1361
all 1362
all 1363
all 1364
all 1365
imp 666 281
imp 664 284
imp 1368 8
imp 1367 1369
imp 1370 8
imp 1371 8
imp 660 1372
imp 1373 8
imp 1374 8
all 1375
imp 1376 8
imp 1377 790
imp 1378 8
imp 1379 8
all 1380
imp 1381 8
imp 1382 8
all 1383
imp 1384 8
imp 1385 816
imp 1386 8
imp 1387 8
all 1388
imp 1389 8
imp 1390 8
all 1391
imp 1392 8
imp 1393 437
imp 1394 8
imp 1395 8
imp 65 1396
imp 1397 8
imp 1398 8
all 1399
imp 1400 8
imp 1401 8
all 1402
imp 1403 8
imp 550 1404
all 1405
imp 1406 8
imp 546 1407
imp 1408 8
imp 1409 8
imp 21 1410
imp 1411 8
imp 1412 8
all 1413
imp 1414 8
imp 1415 8
all 1416
imp 1417 8
imp 905 474
imp 1419 8
imp 1420 8
all 1421
imp 1422 8
imp 1423 973
imp 1424 8
imp 1425 8
all 1426
imp 1427 8
imp 1428 8
all 1429
imp 1430 8
imp 1431 437
imp 1432 8
imp 1433 8
imp 65 1434
imp 1435 8
imp 1436 8
all 1437
imp 1438 8
imp 1439 8
all 1440
imp 1441 8
imp 550 1442
all 1443
imp 1444 8
imp 232 1445
imp 1446 8
imp 1447 8
imp 21 1448
imp 1449 8
imp 1450 8
all 1451
imp 1452 8
imp 1453 8
all 1454
imp 1455 8
imp 1456 1008
imp 1418 1457
imp 534 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
all 1465
all 1466
= 143 1107
imp 1468 8
all 1469
imp 1470 8
+ 1112 44
= 12 1472
imp 1473 8
all 1474
imp 1475 8
imp 1476 8
imp 1471 1477
imp 1478 8
s 83
+ 1480 2
= 1481 209
imp 1482 8
all 1483
imp 1484 8
imp 1485 74
= 557 83
imp 1487 8
all 1488
imp 1489 8
= 562 144
v n23
= 50 1492
imp 1493 8
all 1494
imp 1495 8
imp 1496 138
all 1497
all 1498
s 1136
* 1500 4
s 1501
= 143 1502
imp 1503 8
all 1504
imp 1505 8
* 2 1502
+ 1507 44
= 12 1508
imp 1509 8
all 1510
imp 1511 8
imp 1512 8
imp 1506 1513
imp 1514 8
imp 1515 8
imp 1499 1516
imp 1517 8
imp 1518 8
imp 98 1519
imp 1520 8
imp 1521 8
all 1522
imp 1523 8
imp 1524 8
all 1525
imp 1526 8
imp 1527 639
imp 1528 8
imp 1529 8
imp 1491 1530
imp 1531 8
imp 1532 8
all 1533
imp 1534 8
imp 1535 8
all 1536
imp 1537 8
imp 1538 8
all 1539
imp 1540 8
imp 1541 8
all 1542
imp 1543 8
imp 1490 1544
imp 1545 8
imp 1486 1546
imp 1547 8
imp 1548 671
imp 1549 8
imp 1550 8
all 1551
imp 1552 8
= 678 306
imp 1554 8
all 1555
imp 1556 8
imp 1557 74
+ 306 2
= 1559 519
imp 1560 8
all 1561
imp 1562 8
+ 352 22
= 1564 295
= 181 1146
imp 1566 8
all 1567
imp 1568 8
+ 1151 25
= 12 1570
imp 1571 8
all 1572
imp 1573 8
imp 1574 8
imp 1569 1575
imp 1576 8
imp 1577 8
imp 1143 1578
imp 1579 8
imp 1580 8
imp 98 1581
imp 1582 8
imp 1583 8
all 1584
imp 1585 8
imp 1586 8
all 1587
imp 1588 8
imp 1589 251
imp 1590 8
imp 1591 8
imp 726 1592
imp 1593 8
imp 1594 8
imp 1565 1595
imp 1596 8
imp 1597 8
all 1598
imp 1599 8
imp 1600 8
all 1601
imp 1602 8
imp 1603 8
all 1604
imp 1605 8
imp 1606 8
all 1607
imp 1608 8
imp 1563 1609
imp 1610 8
imp 1558 1611
imp 1612 8
imp 1613 787
imp 1614 8
imp 1615 8
imp 1553 1616
imp 1617 8
imp 1618 8
all 1619
imp 1620 8
imp 1621 8
all 1622
imp 1623 8
* 317 306
s 1625
= 43 1626
imp 1627 8
all 1628
imp 1629 8
* 2 1626
+ 1631 4
= 173 1632
imp 1633 8
all 1634
imp 1635 8
imp 1636 8
imp 1630 1637
imp 1638 8
imp 1639 406
imp 1640 8
imp 1641 8
imp 1624 1642
imp 1643 8
imp 1644 8
all 1645
imp 1646 8
imp 1647 8
all 1648
imp 1649 8
imp 1650 437
imp 1651 8
imp 1652 8
imp 65 1653
imp 1654 8
imp 1655 8
all 1656
imp 1657 8
imp 1658 8
all 1659
imp 1660 8
imp 1124 1661
all 1662
imp 1663 8
imp 1479 1664
imp 1665 8
imp 1666 8
imp 21 1667
imp 1668 8
imp 1669 8
all 1670
imp 1671 8
imp 1672 8
all 1673
imp 1674 8
imp 1548 1372
imp 1676 8
imp 1677 8
all 1678
imp 1679 8
imp 1680 1616
imp 1681 8
imp 1682 8
all 1683
imp 1684 8
imp 1685 8
all 1686
imp 1687 8
imp 1688 1642
imp 1689 8
imp 1690 8
all 1691
imp 1692 8
imp 1693 8
all 1694
imp 1695 8
imp 1696 437
imp 1697 8
imp 1698 8
imp 65 1699
imp 1700 8
imp 1701 8
all 1702
imp 1703 8
imp 1704 8
all 1705
imp 1706 8
imp 1124 1707
all 1708
imp 1709 8
imp 1120 1710
imp 1711 8
imp 1712 8
imp 21 1713
imp 1714 8
imp 1715 8
all 1716
imp 1717 8
imp 1718 8
all 1719
imp 1720 8
* 217 209
s 1722
= 50 1723
imp 1724 8
all 1725
imp 1726 8
* 2 1723
+ 1728 12
= 81 1729
imp 1730 8
all 1731
imp 1732 8
imp 1733 8
imp 1727 1734
imp 1735 8
= 678 69
imp 1737 8
all 1738
imp 1739 8
imp 1740 74
= 76 519
imp 1742 8
all 1743
imp 1744 8
= 82 295
imp 726 254
imp 1747 8
imp 1748 8
imp 1746 1749
imp 1750 8
imp 1751 8
all 1752
imp 1753 8
imp 1754 8
all 1755
imp 1756 8
imp 1757 8
all 1758
imp 1759 8
imp 1760 8
all 1761
imp 1762 8
imp 1745 1763
imp 1764 8
imp 1741 1765
imp 1766 8
imp 1767 406
imp 1768 8
imp 1769 8
imp 1736 1770
imp 1771 8
imp 1772 8
all 1773
imp 1774 8
imp 1775 8
all 1776
imp 1777 8
+ 4 2
= 12 1779
imp 1778 1780
imp 1721 1781
imp 1675 1782
imp 1028 1783
imp 1023 1784
all 1785
all 1786
all 1787
all 1788
all 1789
all 1790
all 1791
imp 1467 1792
imp 1366 1793
imp 1019 1794
imp 518 1795
imp 468 1796"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
* 17 8
* 17 5
* 17 1
+ 45 46
= 44 47
all 48
all 49
all 50
s 0
+ 52 1
* 52 5
s 54
= 53 55
bot
imp 56 57
all 58
imp 59 57
* 1 55
+ 61 0
= 17 62
imp 63 57
all 64
imp 65 57
imp 66 57
imp 60 67
imp 68 57
v n3
s 70
+ 71 1
v n4
s 73
* 74 5
s 75
= 72 76
imp 77 57
all 78
imp 79 57
* 1 76
+ 81 70
= 17 82
imp 83 57
all 84
imp 85 57
imp 86 57
imp 80 87
imp 88 57
v n5
= 7 90
imp 91 57
all 92
imp 93 57
s 17
+ 95 1
* 71 73
s 97
= 96 98
imp 99 57
all 100
imp 101 57
* 1 98
+ 103 17
= 90 104
imp 105 57
all 106
imp 107 57
imp 108 57
imp 102 109
imp 110 57
v n12
s 112
+ 113 1
v n6
= 114 115
imp 116 57
all 117
imp 118 57
= 1 0
imp 119 120
+ 115 1
= 122 112
imp 123 57
all 124
imp 125 57
v n9
+ 127 70
v n15
= 128 129
s 52
+ 131 1
= 132 55
imp 133 57
all 134
imp 135 57
+ 61 52
= 17 137
imp 138 57
all 139
imp 140 57
imp 141 57
imp 136 142
imp 143 57
v n20
= 96 145
imp 146 57
all 147
imp 148 57
* 95 70
s 150
= 7 151
imp 152 57
all 153
imp 154 57
* 1 151
+ 156 5
= 73 157
imp 158 57
all 159
imp 160 57
imp 161 57
imp 155 162
imp 163 57
* 95 5
s 165
+ 166 1
s 95
* 168 70
s 169
= 167 170
imp 171 57
all 172
imp 173 57
* 1 170
+ 175 165
= 73 176
imp 177 57
all 178
imp 179 57
imp 180 57
imp 174 181
imp 182 57
imp 164 183
imp 149 184
all 185
all 186
s 90
+ 188 1
v n18
s 190
* 191 5
s 192
= 189 193
imp 194 57
all 195
imp 196 57
* 1 193
+ 198 90
= 17 199
imp 200 57
all 201
imp 202 57
imp 203 57
imp 197 204
imp 205 57
imp 206 57
imp 187 207
imp 208 57
imp 209 57
imp 144 210
imp 211 57
imp 212 57
all 213
imp 214 57
imp 215 57
all 216
imp 217 57
v n14
= 96 219
imp 220 57
all 221
imp 222 57
imp 223 184
all 224
all 225
+ 74 1
* 113 5
s 228
= 227 229
imp 230 57
all 231
imp 232 57
* 1 229
+ 234 73
= 17 235
imp 236 57
all 237
imp 238 57
imp 239 57
imp 233 240
imp 241 57
imp 242 57
imp 226 243
imp 244 57
imp 245 57
imp 144 246
imp 247 57
imp 248 57
all 249
imp 250 57
imp 251 57
all 252
imp 253 57
v n8
= 96 255
imp 256 57
all 257
imp 258 57
imp 259 184
all 260
all 261
s 115
* 263 5
s 264
= 72 265
imp 266 57
all 267
imp 268 57
* 1 265
+ 270 70
= 17 271
imp 272 57
all 273
imp 274 57
imp 275 57
imp 269 276
imp 277 57
imp 278 57
imp 262 279
imp 280 57
imp 281 57
imp 144 282
imp 283 57
imp 284 57
all 285
imp 286 57
imp 287 57
all 288
imp 289 57
* 35 73
= 291 17
imp 292 57
imp 290 293
imp 294 57
imp 295 57
imp 254 296
imp 297 57
imp 298 57
imp 218 299
imp 300 57
imp 301 57
imp 130 302
imp 303 57
imp 304 57
all 305
imp 306 57
imp 307 57
all 308
imp 309 57
imp 310 57
all 311
imp 312 57
imp 313 57
all 314
imp 315 57
imp 126 316
imp 317 57
imp 121 318
imp 319 57
+ 1 1
= 115 321
imp 322 57
all 323
imp 324 57
= 17 1
imp 325 326
imp 325 57
= 17 0
imp 328 329
imp 330 57
imp 327 331
imp 332 57
imp 333 57
imp 320 334
imp 335 57
imp 336 57
all 337
imp 338 57
v n10
= 189 340
imp 341 57
all 342
imp 343 57
imp 344 120
+ 340 1
= 346 90
imp 347 57
all 348
imp 349 57
v n13
+ 351 70
= 352 255
= 96 351
imp 354 57
all 355
imp 356 57
imp 357 184
all 358
all 359
v n11
s 361
* 362 5
s 363
= 189 364
imp 365 57
all 366
imp 367 57
* 1 364
+ 369 90
= 17 370
imp 371 57
all 372
imp 373 57
imp 374 57
imp 368 375
imp 376 57
imp 377 57
imp 360 378
imp 379 57
imp 380 57
imp 144 381
imp 382 57
imp 383 57
all 384
imp 385 57
imp 386 57
all 387
imp 388 57
= 96 190
imp 390 57
all 391
imp 392 57
imp 393 184
all 394
all 395
v n16
s 397
* 398 5
s 399
= 227 400
imp 401 57
all 402
imp 403 57
* 1 400
+ 405 73
= 17 406
imp 407 57
all 408
imp 409 57
imp 410 57
imp 404 411
imp 412 57
imp 413 57
imp 396 414
imp 415 57
imp 416 57
imp 144 417
imp 418 57
imp 419 57
all 420
imp 421 57
imp 422 57
all 423
imp 424 57
imp 425 296
imp 426 57
imp 427 57
imp 389 428
imp 429 57
imp 430 57
imp 353 431
imp 432 57
imp 433 57
all 434
imp 435 57
imp 436 57
all 437
imp 438 57
imp 439 57
all 440
imp 441 57
imp 442 57
all 443
imp 444 57
imp 350 445
imp 446 57
imp 345 447
imp 448 57
= 17 35
imp 450 57
imp 449 451
imp 452 57
imp 453 57
imp 339 454
imp 455 57
imp 456 57
all 457
imp 458 57
imp 459 57
all 460
imp 461 57
s 18
+ 463 1
s 71
* 465 73
s 466
= 464 467
imp 468 57
all 469
imp 470 57
* 1 467
+ 472 18
= 90 473
imp 474 57
all 475
imp 476 57
imp 477 57
imp 471 478
imp 479 57
imp 480 57
imp 462 481
imp 482 57
imp 483 57
imp 111 484
imp 485 57
imp 486 57
all 487
imp 488 57
imp 489 57
all 490
imp 491 57
imp 94 492
all 493
imp 494 57
imp 89 495
imp 496 57
imp 497 57
imp 69 498
imp 499 57
imp 500 57
all 501
imp 502 57
imp 503 57
all 504
imp 505 57
imp 506 57
all 507
imp 508 57
all 509
all 510
all 511
imp 512 512
imp 328 326
imp 325 329
imp 515 57
imp 514 516
imp 517 57
imp 518 57
imp 320 519
imp 520 57
imp 521 57
all 522
imp 523 57
imp 524 454
imp 525 57
imp 526 57
all 527
imp 528 57
imp 529 57
all 530
imp 531 57
imp 532 481
imp 533 57
imp 534 57
imp 111 535
imp 536 57
imp 537 57
all 538
imp 539 57
imp 540 57
all 541
imp 542 57
imp 94 543
all 544
imp 545 57
imp 89 546
imp 547 57
imp 548 57
imp 69 549
imp 550 57
imp 551 57
all 552
imp 553 57
imp 554 57
all 555
imp 556 57
imp 557 57
all 558
imp 559 57
all 560
all 561
all 562
imp 563 563
v n7
* 188 565
s 566
= 72 567
imp 568 57
all 569
imp 570 57
* 1 567
+ 572 70
= 255 573
imp 574 57
all 575
imp 576 57
imp 577 57
imp 571 578
imp 579 57
= 227 265
imp 581 57
all 582
imp 583 57
+ 270 73
= 17 585
imp 586 57
all 587
imp 588 57
imp 589 57
imp 584 590
imp 591 57
= 7 565
imp 593 57
all 594
imp 595 57
+ 398 1
= 597 255
imp 598 57
all 599
imp 600 57
imp 601 120
+ 255 1
= 603 397
imp 604 57
all 605
imp 606 57
+ 361 70
v n19
= 608 609
v n24
= 96 611
imp 612 57
all 613
imp 614 57
imp 615 184
all 616
all 617
v n22
s 619
* 620 5
s 621
= 189 622
imp 623 57
all 624
imp 625 57
* 1 622
+ 627 90
= 17 628
imp 629 57
all 630
imp 631 57
imp 632 57
imp 626 633
imp 634 57
imp 635 57
imp 618 636
imp 637 57
imp 638 57
imp 144 639
imp 640 57
imp 641 57
all 642
imp 643 57
imp 644 57
all 645
imp 646 57
= 96 397
imp 648 57
all 649
imp 650 57
imp 651 184
all 652
all 653
s 219
* 655 5
s 656
= 227 657
imp 658 57
all 659
imp 660 57
* 1 657
+ 662 73
= 17 663
imp 664 57
all 665
imp 666 57
imp 667 57
imp 661 668
imp 669 57
imp 670 57
imp 654 671
imp 672 57
imp 673 57
imp 144 674
imp 675 57
imp 676 57
all 677
imp 678 57
imp 679 57
all 680
imp 681 57
imp 682 296
imp 683 57
imp 684 57
imp 647 685
imp 686 57
imp 687 57
imp 610 688
imp 689 57
imp 690 57
all 691
imp 692 57
imp 693 57
all 694
imp 695 57
imp 696 57
all 697
imp 698 57
imp 699 57
all 700
imp 701 57
imp 607 702
imp 703 57
imp 602 704
imp 705 57
= 255 321
imp 707 57
all 708
imp 709 57
imp 710 326
imp 710 57
imp 712 329
imp 713 57
imp 711 714
imp 715 57
imp 716 57
imp 706 717
imp 718 57
imp 719 57
all 720
imp 721 57
s 565
+ 723 1
= 724 219
imp 725 57
all 726
imp 727 57
imp 728 120
+ 219 1
= 730 565
imp 731 57
all 732
imp 733 57
v n17
+ 735 70
= 736 340
= 96 129
imp 738 57
all 739
imp 740 57
imp 741 184
all 742
all 743
s 351
* 745 5
s 746
= 189 747
imp 748 57
all 749
imp 750 57
* 1 747
+ 752 90
= 17 753
imp 754 57
all 755
imp 756 57
imp 757 57
imp 751 758
imp 759 57
imp 760 57
imp 744 761
imp 762 57
imp 763 57
imp 144 764
imp 765 57
imp 766 57
all 767
imp 768 57
imp 769 57
all 770
imp 771 57
= 96 619
imp 773 57
all 774
imp 775 57
imp 776 184
all 777
all 778
s 145
* 780 5
s 781
= 227 782
imp 783 57
all 784
imp 785 57
* 1 782
+ 787 73
= 17 788
imp 789 57
all 790
imp 791 57
imp 792 57
imp 786 793
imp 794 57
imp 795 57
imp 779 796
imp 797 57
imp 798 57
imp 144 799
imp 800 57
imp 801 57
all 802
imp 803 57
imp 804 57
all 805
imp 806 57
imp 807 296
imp 808 57
imp 809 57
imp 772 810
imp 811 57
imp 812 57
imp 737 813
imp 814 57
imp 815 57
all 816
imp 817 57
imp 818 57
all 819
imp 820 57
imp 821 57
all 822
imp 823 57
imp 824 57
all 825
imp 826 57
imp 734 827
imp 828 57
imp 729 829
imp 830 57
= 70 35
imp 832 57
imp 831 833
imp 834 57
imp 835 57
imp 722 836
imp 837 57
imp 838 57
all 839
imp 840 57
imp 841 57
all 842
imp 843 57
* 113 219
s 845
= 7 846
imp 847 57
all 848
imp 849 57
* 1 846
+ 851 5
= 129 852
imp 853 57
all 854
imp 855 57
imp 856 57
imp 850 857
imp 858 57
imp 859 451
imp 860 57
imp 861 57
imp 844 862
imp 863 57
imp 864 57
all 865
imp 866 57
imp 867 57
all 868
imp 869 57
imp 870 481
imp 871 57
imp 872 57
imp 111 873
imp 874 57
imp 875 57
all 876
imp 877 57
imp 878 57
all 879
imp 880 57
imp 596 881
all 882
imp 883 57
imp 592 884
imp 885 57
imp 886 57
imp 69 887
imp 888 57
imp 889 57
all 890
imp 891 57
imp 892 57
all 893
imp 894 57
+ 655 1
= 896 115
imp 897 57
all 898
imp 899 57
imp 900 120
= 122 219
imp 902 57
all 903
imp 904 57
= 128 735
= 189 782
imp 907 57
all 908
imp 909 57
+ 787 90
= 17 911
imp 912 57
all 913
imp 914 57
imp 915 57
imp 910 916
imp 917 57
imp 918 57
imp 779 919
imp 920 57
imp 921 57
imp 144 922
imp 923 57
imp 924 57
all 925
imp 926 57
imp 927 57
all 928
imp 929 57
imp 930 299
imp 931 57
imp 932 57
imp 906 933
imp 934 57
imp 935 57
all 936
imp 937 57
imp 938 57
all 939
imp 940 57
imp 941 57
all 942
imp 943 57
imp 944 57
all 945
imp 946 57
imp 905 947
imp 948 57
imp 901 949
imp 950 57
imp 951 334
imp 952 57
imp 953 57
all 954
imp 955 57
= 189 112
imp 957 57
all 958
imp 959 57
imp 960 120
+ 112 1
= 962 90
imp 963 57
all 964
imp 965 57
+ 129 70
= 967 255
= 227 193
imp 969 57
all 970
imp 971 57
+ 198 73
= 17 973
imp 974 57
all 975
imp 976 57
imp 977 57
imp 972 978
imp 979 57
imp 980 57
imp 187 981
imp 982 57
imp 983 57
imp 144 984
imp 985 57
imp 986 57
all 987
imp 988 57
imp 989 57
all 990
imp 991 57
imp 992 296
imp 993 57
imp 994 57
imp 389 995
imp 996 57
imp 997 57
imp 968 998
imp 999 57
imp 1000 57
all 1001
imp 1002 57
imp 1003 57
all 1004
imp 1005 57
imp 1006 57
all 1007
imp 1008 57
imp 1009 57
all 1010
imp 1011 57
imp 966 1012
imp 1013 57
imp 961 1014
imp 1015 57
imp 1016 451
imp 1017 57
imp 1018 57
imp 956 1019
imp 1020 57
imp 1021 57
all 1022
imp 1023 57
imp 1024 57
all 1025
imp 1026 57
imp 1027 481
imp 1028 57
imp 1029 57
imp 111 1030
imp 1031 57
imp 1032 57
all 1033
imp 1034 57
imp 1035 57
all 1036
imp 1037 57
imp 596 1038
all 1039
imp 1040 57
imp 278 1041
imp 1042 57
imp 1043 57
imp 69 1044
imp 1045 57
imp 1046 57
all 1047
imp 1048 57
imp 1049 57
all 1050
imp 1051 57
= 5 46
imp 1052 1053
imp 895 1054
imp 580 1055
all 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
imp 1064 1064
= 227 90
imp 1066 57
all 1067
imp 1068 57
= 90 321
imp 1070 57
all 1071
imp 1072 57
imp 1073 57
= 189 73
imp 1075 57
all 1076
imp 1077 57
imp 1078 329
+ 73 1
= 1080 90
imp 1081 57
all 1082
imp 1083 57
+ 565 70
= 1085 255
= 96 112
imp 1087 57
all 1088
imp 1089 57
imp 1090 184
all 1091
all 1092
s 340
* 1094 5
s 1095
= 227 1096
imp 1097 57
all 1098
imp 1099 57
* 1 1096
+ 1101 73
= 17 1102
imp 1103 57
all 1104
imp 1105 57
imp 1106 57
imp 1100 1107
imp 1108 57
imp 1109 57
imp 1093 1110
imp 1111 57
imp 1112 57
imp 144 1113
imp 1114 57
imp 1115 57
all 1116
imp 1117 57
imp 1118 57
all 1119
imp 1120 57
* 35 115
= 1122 17
imp 1123 57
imp 290 1124
imp 1125 57
imp 1126 57
imp 1121 1127
imp 1128 57
imp 1129 57
imp 389 1130
imp 1131 57
imp 1132 57
imp 1086 1133
imp 1134 57
imp 1135 57
all 1136
imp 1137 57
imp 1138 57
all 1139
imp 1140 57
imp 1141 57
all 1142
imp 1143 57
imp 1144 57
all 1145
imp 1146 57
imp 1084 1147
imp 1148 57
imp 1079 1149
imp 1150 57
* 723 5
s 1152
= 227 1153
imp 1154 57
all 1155
imp 1156 57
* 1 1153
+ 1158 73
= 17 1159
imp 1160 57
all 1161
imp 1162 57
imp 1163 57
imp 1157 1164
imp 1165 57
= 7 255
imp 1167 57
all 1168
imp 1169 57
+ 745 1
= 1171 115
imp 1172 57
all 1173
imp 1174 57
imp 1175 120
= 122 351
imp 1177 57
all 1178
imp 1179 57
= 128 397
v n21
= 96 1182
imp 1183 57
all 1184
imp 1185 57
imp 1186 184
all 1187
all 1188
s 609
* 1190 5
s 1191
= 189 1192
imp 1193 57
all 1194
imp 1195 57
* 1 1192
+ 1197 90
= 17 1198
imp 1199 57
all 1200
imp 1201 57
imp 1202 57
imp 1196 1203
imp 1204 57
imp 1205 57
imp 1189 1206
imp 1207 57
imp 1208 57
imp 144 1209
imp 1210 57
imp 1211 57
all 1212
imp 1213 57
imp 1214 57
all 1215
imp 1216 57
imp 1217 299
imp 1218 57
imp 1219 57
imp 1181 1220
imp 1221 57
imp 1222 57
all 1223
imp 1224 57
imp 1225 57
all 1226
imp 1227 57
imp 1228 57
all 1229
imp 1230 57
imp 1231 57
all 1232
imp 1233 57
imp 1180 1234
imp 1235 57
imp 1176 1236
imp 1237 57
imp 1238 334
imp 1239 57
imp 1240 57
all 1241
imp 1242 57
= 189 361
imp 1244 57
all 1245
imp 1246 57
imp 1247 120
+ 361 1
= 1249 90
imp 1250 57
all 1251
imp 1252 57
+ 219 70
= 1254 255
= 96 609
imp 1256 57
all 1257
imp 1258 57
imp 1259 184
all 1260
all 1261
s 735
* 1263 5
s 1264
= 227 1265
imp 1266 57
all 1267
imp 1268 57
* 1 1265
+ 1270 73
= 17 1271
imp 1272 57
all 1273
imp 1274 57
imp 1275 57
imp 1269 1276
imp 1277 57
imp 1278 57
imp 1262 1279
imp 1280 57
imp 1281 57
imp 144 1282
imp 1283 57
imp 1284 57
all 1285
imp 1286 57
imp 1287 57
all 1288
imp 1289 57
imp 1290 296
imp 1291 57
imp 1292 57
imp 389 1293
imp 1294 57
imp 1295 57
imp 1255 1296
imp 1297 57
imp 1298 57
all 1299
imp 1300 57
imp 1301 57
all 1302
imp 1303 57
imp 1304 57
all 1305
imp 1306 57
imp 1307 57
all 1308
imp 1309 57
imp 1253 1310
imp 1311 57
imp 1248 1312
imp 1313 57
imp 1314 451
imp 1315 57
imp 1316 57
imp 1243 1317
imp 1318 57
imp 1319 57
all 1320
imp 1321 57
imp 1322 57
all 1323
imp 1324 57
imp 1325 481
imp 1326 57
imp 1327 57
imp 111 1328
imp 1329 57
imp 1330 57
all 1331
imp 1332 57
imp 1333 57
all 1334
imp 1335 57
imp 1170 1336
all 1337
imp 1338 57
imp 1166 1339
imp 1340 57
imp 1341 57
imp 69 1342
imp 1343 57
imp 1344 57
all 1345
imp 1346 57
imp 1347 57
all 1348
imp 1349 57
= 72 1153
imp 1351 57
all 1352
imp 1353 57
+ 1158 70
= 17 1355
imp 1356 57
all 1357
imp 1358 57
imp 1359 57
imp 1354 1360
imp 1361 57
imp 1238 519
imp 1363 57
imp 1364 57
all 1365
imp 1366 57
imp 1367 1317
imp 1368 57
imp 1369 57
all 1370
imp 1371 57
imp 1372 57
all 1373
imp 1374 57
imp 1375 481
imp 1376 57
imp 1377 57
imp 111 1378
imp 1379 57
imp 1380 57
all 1381
imp 1382 57
imp 1383 57
all 1384
imp 1385 57
imp 1170 1386
all 1387
imp 1388 57
imp 1362 1389
imp 1390 57
imp 1391 57
imp 69 1392
imp 1393 57
imp 1394 57
all 1395
imp 1396 57
imp 1397 57
all 1398
imp 1399 57
+ 1 17
= 5 1401
imp 1400 1402
imp 1350 1403
imp 1151 1404
imp 1074 1405
imp 1069 1406
all 1407
all 1408
all 1409
all 1410
all 1411
imp 1412 1412
imp 712 326
imp 710 329
imp 1415 57
imp 1414 1416
imp 1417 57
imp 1418 57
imp 706 1419
imp 1420 57
imp 1421 57
all 1422
imp 1423 57
imp 1424 836
imp 1425 57
imp 1426 57
all 1427
imp 1428 57
imp 1429 57
all 1430
imp 1431 57
imp 1432 862
imp 1433 57
imp 1434 57
all 1435
imp 1436 57
imp 1437 57
all 1438
imp 1439 57
imp 1440 481
imp 1441 57
imp 1442 57
imp 111 1443
imp 1444 57
imp 1445 57
all 1446
imp 1447 57
imp 1448 57
all 1449
imp 1450 57
imp 596 1451
all 1452
imp 1453 57
imp 592 1454
imp 1455 57
imp 1456 57
imp 69 1457
imp 1458 57
imp 1459 57
all 1460
imp 1461 57
imp 1462 57
all 1463
imp 1464 57
imp 951 519
imp 1466 57
imp 1467 57
all 1468
imp 1469 57
imp 1470 1019
imp 1471 57
imp 1472 57
all 1473
imp 1474 57
imp 1475 57
all 1476
imp 1477 57
imp 1478 481
imp 1479 57
imp 1480 57
imp 111 1481
imp 1482 57
imp 1483 57
all 1484
imp 1485 57
imp 1486 57
all 1487
imp 1488 57
imp 596 1489
all 1490
imp 1491 57
imp 278 1492
imp 1493 57
imp 1494 57
imp 69 1495
imp 1496 57
imp 1497 57
all 1498
imp 1499 57
imp 1500 57
all 1501
imp 1502 57
imp 1503 1053
imp 1465 1504
imp 580 1505
all 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
all 1513
imp 1514 1514
* 263 255
s 1516
= 96 1517
imp 1518 57
all 1519
imp 1520 57
* 1 1517
+ 1522 17
= 127 1523
imp 1524 57
all 1525
imp 1526 57
imp 1527 57
imp 1521 1528
imp 1529 57
= 724 115
imp 1531 57
all 1532
imp 1533 57
imp 1534 120
= 122 565
imp 1536 57
all 1537
imp 1538 57
= 128 340
imp 772 299
imp 1541 57
imp 1542 57
imp 1540 1543
imp 1544 57
imp 1545 57
all 1546
imp 1547 57
imp 1548 57
all 1549
imp 1550 57
imp 1551 57
all 1552
imp 1553 57
imp 1554 57
all 1555
imp 1556 57
imp 1539 1557
imp 1558 57
imp 1535 1559
imp 1560 57
imp 1561 451
imp 1562 57
imp 1563 57
imp 1530 1564
imp 1565 57
imp 1566 57
all 1567
imp 1568 57
imp 1569 57
all 1570
hyp
= 70 18
+ 70 17
= 73 1574
= 72 1096
imp 1576 57
all 1577
imp 1578 57
+ 1101 70
= 17 1580
imp 1581 57
all 1582
imp 1583 57
imp 1584 57
imp 1579 1585
imp 1586 57
= 7 361
imp 1588 57
all 1589
imp 1590 57
= 597 115
imp 1592 57
all 1593
imp 1594 57
imp 1595 120
= 122 397
imp 1597 57
all 1598
imp 1599 57
= 128 609
imp 647 299
imp 1602 57
imp 1603 57
imp 1601 1604
imp 1605 57
imp 1606 57
all 1607
imp 1608 57
imp 1609 57
all 1610
imp 1611 57
imp 1612 57
all 1613
imp 1614 57
imp 1615 57
all 1616
imp 1617 57
imp 1600 1618
imp 1619 57
imp 1596 1620
imp 1621 57
imp 1622 334
imp 1623 57
imp 1624 57
all 1625
imp 1626 57
= 189 219
imp 1628 57
all 1629
imp 1630 57
imp 1631 120
= 730 90
imp 1633 57
all 1634
imp 1635 57
= 736 255
imp 389 810
imp 1638 57
imp 1639 57
imp 1637 1640
imp 1641 57
imp 1642 57
all 1643
imp 1644 57
imp 1645 57
all 1646
imp 1647 57
imp 1648 57
all 1649
imp 1650 57
imp 1651 57
all 1652
imp 1653 57
imp 1636 1654
imp 1655 57
imp 1632 1656
imp 1657 57
imp 1658 451
imp 1659 57
imp 1660 57
imp 1627 1661
imp 1662 57
imp 1663 57
all 1664
imp 1665 57
imp 1666 57
all 1667
imp 1668 57
imp 1669 481
imp 1670 57
imp 1671 57
imp 111 1672
imp 1673 57
imp 1674 57
all 1675
imp 1676 57
imp 1677 57
all 1678
imp 1679 57
imp 1591 1680
all 1681
imp 1682 57
imp 1587 1683
imp 1684 57
imp 1685 57
imp 69 1686
imp 1687 57
imp 1688 57
all 1689
imp 1690 57
imp 1691 57
all 1692
imp 1693 57
imp 1694 57
all 1695
+ 1263 1
= 1697 115
imp 1698 57
all 1699
imp 1700 57
imp 1701 120
= 122 735
imp 1703 57
all 1704
imp 1705 57
= 128 145
v n25
= 96 1708
imp 1709 57
all 1710
imp 1711 57
imp 1712 184
all 1713
all 1714
v n23
s 1716
* 1717 5
s 1718
= 189 1719
imp 1720 57
all 1721
imp 1722 57
* 1 1719
+ 1724 90
= 17 1725
imp 1726 57
all 1727
imp 1728 57
imp 1729 57
imp 1723 1730
imp 1731 57
imp 1732 57
imp 1715 1733
imp 1734 57
imp 1735 57
imp 144 1736
imp 1737 57
imp 1738 57
all 1739
imp 1740 57
imp 1741 57
all 1742
imp 1743 57
imp 1744 299
imp 1745 57
imp 1746 57
imp 1707 1747
imp 1748 57
imp 1749 57
all 1750
imp 1751 57
imp 1752 57
all 1753
imp 1754 57
imp 1755 57
all 1756
imp 1757 57
imp 1758 57
all 1759
imp 1760 57
imp 1706 1761
imp 1762 57
imp 1702 1763
imp 1764 57
imp 1765 334
imp 1766 57
imp 1767 57
all 1768
imp 1769 57
= 189 129
imp 1771 57
all 1772
imp 1773 57
imp 1774 120
+ 129 1
= 1776 90
imp 1777 57
all 1778
imp 1779 57
+ 190 70
= 1781 255
= 96 1716
imp 1783 57
all 1784
imp 1785 57
imp 1786 184
all 1787
all 1788
s 1182
* 1790 5
s 1791
= 227 1792
imp 1793 57
all 1794
imp 1795 57
* 1 1792
+ 1797 73
= 17 1798
imp 1799 57
all 1800
imp 1801 57
imp 1802 57
imp 1796 1803
imp 1804 57
imp 1805 57
imp 1789 1806
imp 1807 57
imp 1808 57
imp 144 1809
imp 1810 57
imp 1811 57
all 1812
imp 1813 57
imp 1814 57
all 1815
imp 1816 57
imp 1817 296
imp 1818 57
imp 1819 57
imp 389 1820
imp 1821 57
imp 1822 57
imp 1782 1823
imp 1824 57
imp 1825 57
all 1826
imp 1827 57
imp 1828 57
all 1829
imp 1830 57
imp 1831 57
all 1832
imp 1833 57
imp 1834 57
all 1835
imp 1836 57
imp 1780 1837
imp 1838 57
imp 1775 1839
imp 1840 57
imp 1841 451
imp 1842 57
imp 1843 57
imp 1770 1844
imp 1845 57
imp 1846 57
all 1847
imp 1848 57
imp 1849 57
all 1850
imp 1851 57
imp 1852 481
imp 1853 57
imp 1854 57
imp 111 1855
imp 1856 57
imp 1857 57
all 1858
imp 1859 57
imp 1860 57
all 1861
imp 1862 57
imp 94 1863
all 1864
imp 1865 57
imp 89 1866
imp 1867 57
imp 1868 57
imp 69 1869
imp 1870 57
imp 1871 57
all 1872
imp 1873 57
imp 1874 57
all 1875
imp 1876 57
imp 1877 57
all 1878
imp 1879 57
+ 191 1
= 1881 115
imp 1882 57
all 1883
imp 1884 57
imp 1885 120
= 122 190
imp 1887 57
all 1888
imp 1889 57
= 128 1182
v n26
= 96 1892
imp 1893 57
all 1894
imp 1895 57
imp 1896 184
all 1897
all 1898
s 611
* 1900 5
s 1901
= 189 1902
imp 1903 57
all 1904
imp 1905 57
* 1 1902
+ 1907 90
= 17 1908
imp 1909 57
all 1910
imp 1911 57
imp 1912 57
imp 1906 1913
imp 1914 57
imp 1915 57
imp 1899 1916
imp 1917 57
imp 1918 57
imp 144 1919
imp 1920 57
imp 1921 57
all 1922
imp 1923 57
imp 1924 57
all 1925
imp 1926 57
imp 1927 299
imp 1928 57
imp 1929 57
imp 1891 1930
imp 1931 57
imp 1932 57
all 1933
imp 1934 57
imp 1935 57
all 1936
imp 1937 57
imp 1938 57
all 1939
imp 1940 57
imp 1941 57
all 1942
imp 1943 57
imp 1890 1944
imp 1945 57
imp 1886 1946
imp 1947 57
imp 1948 334
imp 1949 57
imp 1950 57
all 1951
imp 1952 57
imp 1953 454
imp 1954 57
imp 1955 57
all 1956
imp 1957 57
imp 1958 57
all 1959
imp 1960 57
imp 1961 481
imp 1962 57
imp 1963 57
imp 111 1964
imp 1965 57
imp 1966 57
all 1967
imp 1968 57
imp 1969 57
all 1970
imp 1971 57
imp 94 1972
all 1973
imp 1974 57
imp 89 1975
imp 1976 57
imp 1977 57
imp 69 1978
imp 1979 57
imp 1980 57
all 1981
imp 1982 57
imp 1983 57
all 1984
imp 1985 57
imp 1986 57
all 1987
imp 1988 57
all 1989
mp 512 1572 1572
spec 511 115 1991
spec 1990 90 1992
spec 1880 115 1993
+ 73 70
= 90 1995
= 72 364
imp 1997 57
all 1998
imp 1999 57
+ 369 70
= 17 2001
imp 2002 57
all 2003
imp 2004 57
imp 2005 57
imp 2000 2006
imp 2007 57
= 7 112
imp 2009 57
all 2010
imp 2011 57
imp 1765 519
imp 2013 57
imp 2014 57
all 2015
imp 2016 57
imp 2017 1844
imp 2018 57
imp 2019 57
all 2020
imp 2021 57
imp 2022 57
all 2023
imp 2024 57
imp 2025 481
imp 2026 57
imp 2027 57
imp 111 2028
imp 2029 57
imp 2030 57
all 2031
imp 2032 57
imp 2033 57
all 2034
imp 2035 57
imp 2012 2036
all 2037
imp 2038 57
imp 2008 2039
imp 2040 57
imp 2041 57
imp 69 2042
imp 2043 57
imp 2044 57
all 2045
imp 2046 57
imp 2047 57
all 2048
imp 2049 57
imp 2050 57
all 2051
imp 1948 519
imp 2053 57
imp 2054 57
all 2055
imp 2056 57
= 189 397
imp 2058 57
all 2059
imp 2060 57
imp 2061 120
+ 397 1
= 2063 90
imp 2064 57
all 2065
imp 2066 57
+ 609 70
= 2068 255
= 227 622
imp 2070 57
all 2071
imp 2072 57
+ 627 73
= 17 2074
imp 2075 57
all 2076
imp 2077 57
imp 2078 57
imp 2073 2079
imp 2080 57
imp 2081 57
imp 618 2082
imp 2083 57
imp 2084 57
imp 144 2085
imp 2086 57
imp 2087 57
all 2088
imp 2089 57
imp 2090 57
all 2091
imp 2092 57
imp 2093 296
imp 2094 57
imp 2095 57
imp 389 2096
imp 2097 57
imp 2098 57
imp 2069 2099
imp 2100 57
imp 2101 57
all 2102
imp 2103 57
imp 2104 57
all 2105
imp 2106 57
imp 2107 57
all 2108
imp 2109 57
imp 2110 57
all 2111
imp 2112 57
imp 2067 2113
imp 2114 57
imp 2062 2115
imp 2116 57
imp 2117 451
imp 2118 57
imp 2119 57
imp 2057 2120
imp 2121 57
imp 2122 57
all 2123
imp 2124 57
imp 2125 57
all 2126
imp 2127 57
imp 2128 481
imp 2129 57
imp 2130 57
imp 111 2131
imp 2132 57
imp 2133 57
all 2134
imp 2135 57
imp 2136 57
all 2137
imp 2138 57
imp 94 2139
all 2140
imp 2141 57
imp 89 2142
imp 2143 57
imp 2144 57
imp 69 2145
imp 2146 57
imp 2147 57
all 2148
imp 2149 57
imp 2150 57
all 2151
imp 2152 57
imp 2153 57
all 2154
imp 2155 57
+ 1190 1
= 2157 115
imp 2158 57
all 2159
imp 2160 57
imp 2161 120
= 122 609
imp 2163 57
all 2164
imp 2165 57
= 128 619
v n27
= 96 2168
imp 2169 57
all 2170
imp 2171 57
imp 2172 184
all 2173
all 2174
s 1708
* 2176 5
s 2177
= 189 2178
imp 2179 57
all 2180
imp 2181 57
* 1 2178
+ 2183 90
= 17 2184
imp 2185 57
all 2186
imp 2187 57
imp 2188 57
imp 2182 2189
imp 2190 57
imp 2191 57
imp 2175 2192
imp 2193 57
imp 2194 57
imp 144 2195
imp 2196 57
imp 2197 57
all 2198
imp 2199 57
imp 2200 57
all 2201
imp 2202 57
imp 2203 299
imp 2204 57
imp 2205 57
imp 2167 2206
imp 2207 57
imp 2208 57
all 2209
imp 2210 57
imp 2211 57
all 2212
imp 2213 57
imp 2214 57
all 2215
imp 2216 57
imp 2217 57
all 2218
imp 2219 57
imp 2166 2220
imp 2221 57
imp 2162 2222
imp 2223 57
imp 2224 519
imp 2225 57
imp 2226 57
all 2227
imp 2228 57
imp 2229 454
imp 2230 57
imp 2231 57
all 2232
imp 2233 57
imp 2234 57
all 2235
imp 2236 57
imp 2237 481
imp 2238 57
imp 2239 57
imp 111 2240
imp 2241 57
imp 2242 57
all 2243
imp 2244 57
imp 2245 57
all 2246
imp 2247 57
imp 94 2248
all 2249
imp 2250 57
imp 89 2251
imp 2252 57
imp 2253 57
imp 69 2254
imp 2255 57
imp 2256 57
all 2257
imp 2258 57
imp 2259 57
all 2260
imp 2261 57
imp 2262 57
all 2263
imp 2264 57
all 2265
mp 563 1572 1572
spec 562 565 2267
spec 2266 115 2268
spec 2156 565 2269
+ 90 73
= 115 2271
= 565 1
* 70 5
* 73 17
= 2275 1
* 70 1401
+ 5 70
* 73 2278
= 2279 1
* 70 1
* 70 17
+ 2281 2282
* 73 70
+ 1 2284
+ 115 90
= 2285 2286
* 73 5
= 1 2288
= 1 115
s 255
+ 2291 1
= 2292 364
imp 2293 57
all 2294
imp 2295 57
+ 369 255
= 17 2297
imp 2298 57
all 2299
imp 2300 57
imp 2301 57
imp 2296 2302
imp 2303 57
= 2157 255
imp 2305 57
all 2306
imp 2307 57
imp 2308 120
= 603 609
imp 2310 57
all 2311
imp 2312 57
= 608 619
imp 2203 685
imp 2315 57
imp 2316 57
imp 2314 2317
imp 2318 57
imp 2319 57
all 2320
imp 2321 57
imp 2322 57
all 2323
imp 2324 57
imp 2325 57
all 2326
imp 2327 57
imp 2328 57
all 2329
imp 2330 57
imp 2313 2331
imp 2332 57
imp 2309 2333
imp 2334 57
imp 2335 1419
imp 2336 57
imp 2337 57
all 2338
imp 2339 57
= 724 735
imp 2341 57
all 2342
imp 2343 57
imp 2344 120
+ 735 1
= 2346 565
imp 2347 57
all 2348
imp 2349 57
+ 145 70
= 2351 340
= 227 1719
imp 2353 57
all 2354
imp 2355 57
+ 1724 73
= 17 2357
imp 2358 57
all 2359
imp 2360 57
imp 2361 57
imp 2356 2362
imp 2363 57
imp 2364 57
imp 1715 2365
imp 2366 57
imp 2367 57
imp 144 2368
imp 2369 57
imp 2370 57
all 2371
imp 2372 57
imp 2373 57
all 2374
imp 2375 57
imp 2376 296
imp 2377 57
imp 2378 57
imp 772 2379
imp 2380 57
imp 2381 57
imp 2352 2382
imp 2383 57
imp 2384 57
all 2385
imp 2386 57
imp 2387 57
all 2388
imp 2389 57
imp 2390 57
all 2391
imp 2392 57
imp 2393 57
all 2394
imp 2395 57
imp 2350 2396
imp 2397 57
imp 2345 2398
imp 2399 57
imp 2400 833
imp 2401 57
imp 2402 57
imp 2340 2403
imp 2404 57
imp 2405 57
all 2406
imp 2407 57
imp 2408 57
all 2409
imp 2410 57
s 129
* 2412 735
s 2413
= 7 2414
imp 2415 57
all 2416
imp 2417 57
* 1 2414
+ 2419 5
= 190 2420
imp 2421 57
all 2422
imp 2423 57
imp 2424 57
imp 2418 2425
imp 2426 57
imp 2427 451
imp 2428 57
imp 2429 57
imp 2411 2430
imp 2431 57
imp 2432 57
all 2433
imp 2434 57
imp 2435 57
all 2436
imp 2437 57
imp 2438 481
imp 2439 57
imp 2440 57
imp 111 2441
imp 2442 57
imp 2443 57
all 2444
imp 2445 57
imp 2446 57
all 2447
imp 2448 57
imp 2012 2449
all 2450
imp 2451 57
imp 2304 2452
imp 2453 57
imp 2454 57
imp 69 2455
imp 2456 57
imp 2457 57
all 2458
imp 2459 57
imp 2460 57
all 2461
imp 2462 57
* 2291 340
s 2464
= 227 2465
imp 2466 57
all 2467
imp 2468 57
* 1 2465
+ 2470 73
= 361 2471
imp 2472 57
all 2473
imp 2474 57
imp 2475 57
imp 2469 2476
imp 2477 57
s 127
* 2479 361
s 2480
= 189 2481
imp 2482 57
all 2483
imp 2484 57
* 1 2481
+ 2486 90
= 112 2487
imp 2488 57
all 2489
imp 2490 57
imp 2491 57
imp 2485 2492
imp 2493 57
+ 2479 1
= 2495 229
imp 2496 57
all 2497
imp 2498 57
+ 234 127
= 17 2500
imp 2501 57
all 2502
imp 2503 57
imp 2504 57
imp 2499 2505
imp 2506 57
= 7 351
imp 2508 57
all 2509
imp 2510 57
+ 780 1
= 2512 255
imp 2513 57
all 2514
imp 2515 57
imp 2516 120
= 603 145
imp 2518 57
all 2519
imp 2520 57
= 608 1716
v n28
= 96 2523
imp 2524 57
all 2525
imp 2526 57
imp 2527 184
all 2528
all 2529
s 1892
* 2531 5
s 2532
= 189 2533
imp 2534 57
all 2535
imp 2536 57
* 1 2533
+ 2538 90
= 17 2539
imp 2540 57
all 2541
imp 2542 57
imp 2543 57
imp 2537 2544
imp 2545 57
imp 2546 57
imp 2530 2547
imp 2548 57
imp 2549 57
imp 144 2550
imp 2551 57
imp 2552 57
all 2553
imp 2554 57
imp 2555 57
all 2556
imp 2557 57
imp 2558 685
imp 2559 57
imp 2560 57
imp 2522 2561
imp 2562 57
imp 2563 57
all 2564
imp 2565 57
imp 2566 57
all 2567
imp 2568 57
imp 2569 57
all 2570
imp 2571 57
imp 2572 57
all 2573
imp 2574 57
imp 2521 2575
imp 2576 57
imp 2517 2577
imp 2578 57
imp 2579 1419
imp 2580 57
imp 2581 57
all 2582
imp 2583 57
= 724 190
imp 2585 57
all 2586
imp 2587 57
imp 2588 120
+ 190 1
= 2590 565
imp 2591 57
all 2592
imp 2593 57
+ 1182 70
= 2595 340
= 227 1902
imp 2597 57
all 2598
imp 2599 57
+ 1907 73
= 17 2601
imp 2602 57
all 2603
imp 2604 57
imp 2605 57
imp 2600 2606
imp 2607 57
imp 2608 57
imp 1899 2609
imp 2610 57
imp 2611 57
imp 144 2612
imp 2613 57
imp 2614 57
all 2615
imp 2616 57
imp 2617 57
all 2618
imp 2619 57
imp 2620 296
imp 2621 57
imp 2622 57
imp 772 2623
imp 2624 57
imp 2625 57
imp 2596 2626
imp 2627 57
imp 2628 57
all 2629
imp 2630 57
imp 2631 57
all 2632
imp 2633 57
imp 2634 57
all 2635
imp 2636 57
imp 2637 57
all 2638
imp 2639 57
imp 2594 2640
imp 2641 57
imp 2589 2642
imp 2643 57
imp 2644 833
imp 2645 57
imp 2646 57
imp 2584 2647
imp 2648 57
imp 2649 57
all 2650
imp 2651 57
imp 2652 57
all 2653
imp 2654 57
* 398 190
s 2656
= 7 2657
imp 2658 57
all 2659
imp 2660 57
* 1 2657
+ 2662 5
= 609 2663
imp 2664 57
all 2665
imp 2666 57
imp 2667 57
imp 2661 2668
imp 2669 57
imp 2670 451
imp 2671 57
imp 2672 57
imp 2655 2673
imp 2674 57
imp 2675 57
all 2676
imp 2677 57
imp 2678 57
all 2679
imp 2680 57
imp 2681 481
imp 2682 57
imp 2683 57
imp 111 2684
imp 2685 57
imp 2686 57
all 2687
imp 2688 57
imp 2689 57
all 2690
imp 2691 57
imp 2511 2692
all 2693
imp 2694 57
imp 2507 2695
imp 2696 57
imp 2697 57
imp 69 2698
imp 2699 57
imp 2700 57
all 2701
imp 2702 57
imp 2703 57
all 2704
imp 2705 57
= 72 229
imp 2707 57
all 2708
imp 2709 57
+ 234 70
= 17 2711
imp 2712 57
all 2713
imp 2714 57
imp 2715 57
imp 2710 2716
imp 2717 57
imp 2511 2139
all 2719
imp 2720 57
imp 2718 2721
imp 2722 57
imp 2723 57
imp 69 2724
imp 2725 57
imp 2726 57
all 2727
imp 2728 57
imp 2729 57
all 2730
imp 2731 57
* 73 1
= 115 2733
imp 2732 2734
imp 2706 2735
imp 2494 2736
+ 263 1
* 1094 112
s 2739
= 2738 2740
imp 2741 57
all 2742
imp 2743 57
* 1 2740
+ 2745 115
= 351 2746
imp 2747 57
all 2748
imp 2749 57
imp 2750 57
imp 2744 2751
imp 2752 57
= 227 747
imp 2754 57
all 2755
imp 2756 57
+ 752 73
= 17 2758
imp 2759 57
all 2760
imp 2761 57
imp 2762 57
imp 2757 2763
imp 2764 57
= 7 219
imp 2766 57
all 2767
imp 2768 57
+ 1790 1
= 2770 255
imp 2771 57
all 2772
imp 2773 57
imp 2774 120
= 603 1182
imp 2776 57
all 2777
imp 2778 57
= 608 611
v n29
= 96 2781
imp 2782 57
all 2783
imp 2784 57
imp 2785 184
all 2786
all 2787
s 2168
* 2789 5
s 2790
= 189 2791
imp 2792 57
all 2793
imp 2794 57
* 1 2791
+ 2796 90
= 17 2797
imp 2798 57
all 2799
imp 2800 57
imp 2801 57
imp 2795 2802
imp 2803 57
imp 2804 57
imp 2788 2805
imp 2806 57
imp 2807 57
imp 144 2808
imp 2809 57
imp 2810 57
all 2811
imp 2812 57
imp 2813 57
all 2814
imp 2815 57
imp 2816 685
imp 2817 57
imp 2818 57
imp 2780 2819
imp 2820 57
imp 2821 57
all 2822
imp 2823 57
imp 2824 57
all 2825
imp 2826 57
imp 2827 57
all 2828
imp 2829 57
imp 2830 57
all 2831
imp 2832 57
imp 2779 2833
imp 2834 57
imp 2775 2835
imp 2836 57
imp 2837 1419
imp 2838 57
imp 2839 57
all 2840
imp 2841 57
= 724 609
imp 2843 57
all 2844
imp 2845 57
imp 2846 120
+ 609 1
= 2848 565
imp 2849 57
all 2850
imp 2851 57
+ 619 70
= 2853 340
= 227 2178
imp 2855 57
all 2856
imp 2857 57
+ 2183 73
= 17 2859
imp 2860 57
all 2861
imp 2862 57
imp 2863 57
imp 2858 2864
imp 2865 57
imp 2866 57
imp 2175 2867
imp 2868 57
imp 2869 57
imp 144 2870
imp 2871 57
imp 2872 57
all 2873
imp 2874 57
imp 2875 57
all 2876
imp 2877 57
imp 2878 296
imp 2879 57
imp 2880 57
imp 772 2881
imp 2882 57
imp 2883 57
imp 2854 2884
imp 2885 57
imp 2886 57
all 2887
imp 2888 57
imp 2889 57
all 2890
imp 2891 57
imp 2892 57
all 2893
imp 2894 57
imp 2895 57
all 2896
imp 2897 57
imp 2852 2898
imp 2899 57
imp 2847 2900
imp 2901 57
imp 2902 833
imp 2903 57
imp 2904 57
imp 2842 2905
imp 2906 57
imp 2907 57
all 2908
imp 2909 57
imp 2910 57
all 2911
imp 2912 57
* 1263 609
s 2914
= 7 2915
imp 2916 57
all 2917
imp 2918 57
* 1 2915
+ 2920 5
= 145 2921
imp 2922 57
all 2923
imp 2924 57
imp 2925 57
imp 2919 2926
imp 2927 57
imp 2928 451
imp 2929 57
imp 2930 57
imp 2913 2931
imp 2932 57
imp 2933 57
all 2934
imp 2935 57
imp 2936 57
all 2937
imp 2938 57
imp 2939 481
imp 2940 57
imp 2941 57
imp 111 2942
imp 2943 57
imp 2944 57
all 2945
imp 2946 57
imp 2947 57
all 2948
imp 2949 57
imp 2769 2950
all 2951
imp 2952 57
imp 2765 2953
imp 2954 57
imp 2955 57
imp 69 2956
imp 2957 57
imp 2958 57
all 2959
imp 2960 57
imp 2961 57
all 2962
imp 2963 57
= 72 747
imp 2965 57
all 2966
imp 2967 57
+ 752 70
= 17 2969
imp 2970 57
all 2971
imp 2972 57
imp 2973 57
imp 2968 2974
imp 2975 57
= 189 735
imp 2977 57
all 2978
imp 2979 57
imp 2980 120
= 2346 90
imp 2982 57
all 2983
imp 2984 57
= 2351 255
imp 389 2379
imp 2987 57
imp 2988 57
imp 2986 2989
imp 2990 57
imp 2991 57
all 2992
imp 2993 57
imp 2994 57
all 2995
imp 2996 57
imp 2997 57
all 2998
imp 2999 57
imp 3000 57
all 3001
imp 3002 57
imp 2985 3003
imp 3004 57
imp 2981 3005
imp 3006 57
imp 3007 451
imp 3008 57
imp 3009 57
imp 2229 3010
imp 3011 57
imp 3012 57
all 3013
imp 3014 57
imp 3015 57
all 3016
imp 3017 57
imp 3018 481
imp 3019 57
imp 3020 57
imp 111 3021
imp 3022 57
imp 3023 57
all 3024
imp 3025 57
imp 3026 57
all 3027
imp 3028 57
imp 2769 3029
all 3030
imp 3031 57
imp 2976 3032
imp 3033 57
imp 3034 57
imp 69 3035
imp 3036 57
imp 3037 57
all 3038
imp 3039 57
imp 3040 57
all 3041
imp 3042 57
* 90 1
= 5 3044
imp 3043 3045
imp 2964 3046
imp 2753 3047
all 3048
* 362 351
s 3050
= 72 3051
imp 3052 57
all 3053
imp 3054 57
* 1 3051
+ 3056 70
= 219 3057
imp 3058 57
all 3059
imp 3060 57
imp 3061 57
imp 3055 3062
imp 3063 57
= 7 129
imp 3065 57
all 3066
imp 3067 57
+ 620 1
= 3069 255
imp 3070 57
all 3071
imp 3072 57
imp 3073 120
= 603 619
imp 3075 57
all 3076
imp 3077 57
= 608 1708
v n30
= 96 3080
imp 3081 57
all 3082
imp 3083 57
imp 3084 184
all 3085
all 3086
s 2523
* 3088 5
s 3089
= 189 3090
imp 3091 57
all 3092
imp 3093 57
* 1 3090
+ 3095 90
= 17 3096
imp 3097 57
all 3098
imp 3099 57
imp 3100 57
imp 3094 3101
imp 3102 57
imp 3103 57
imp 3087 3104
imp 3105 57
imp 3106 57
imp 144 3107
imp 3108 57
imp 3109 57
all 3110
imp 3111 57
imp 3112 57
all 3113
imp 3114 57
imp 3115 685
imp 3116 57
imp 3117 57
imp 3079 3118
imp 3119 57
imp 3120 57
all 3121
imp 3122 57
imp 3123 57
all 3124
imp 3125 57
imp 3126 57
all 3127
imp 3128 57
imp 3129 57
all 3130
imp 3131 57
imp 3078 3132
imp 3133 57
imp 3074 3134
imp 3135 57
imp 3136 1419
imp 3137 57
imp 3138 57
all 3139
imp 3140 57
= 724 145
imp 3142 57
all 3143
imp 3144 57
imp 3145 120
+ 145 1
= 3147 565
imp 3148 57
all 3149
imp 3150 57
+ 1716 70
= 3152 340
= 227 2533
imp 3154 57
all 3155
imp 3156 57
+ 2538 73
= 17 3158
imp 3159 57
all 3160
imp 3161 57
imp 3162 57
imp 3157 3163
imp 3164 57
imp 3165 57
imp 2530 3166
imp 3167 57
imp 3168 57
imp 144 3169
imp 3170 57
imp 3171 57
all 3172
imp 3173 57
imp 3174 57
all 3175
imp 3176 57
imp 3177 296
imp 3178 57
imp 3179 57
imp 772 3180
imp 3181 57
imp 3182 57
imp 3153 3183
imp 3184 57
imp 3185 57
all 3186
imp 3187 57
imp 3188 57
all 3189
imp 3190 57
imp 3191 57
all 3192
imp 3193 57
imp 3194 57
all 3195
imp 3196 57
imp 3151 3197
imp 3198 57
imp 3146 3199
imp 3200 57
imp 3201 833
imp 3202 57
imp 3203 57
imp 3141 3204
imp 3205 57
imp 3206 57
all 3207
imp 3208 57
imp 3209 57
all 3210
imp 3211 57
* 191 145
s 3213
= 7 3214
imp 3215 57
all 3216
imp 3217 57
* 1 3214
+ 3219 5
= 1182 3220
imp 3221 57
all 3222
imp 3223 57
imp 3224 57
imp 3218 3225
imp 3226 57
imp 3227 451
imp 3228 57
imp 3229 57
imp 3212 3230
imp 3231 57
imp 3232 57
all 3233
imp 3234 57
imp 3235 57
all 3236
imp 3237 57
imp 3238 481
imp 3239 57
imp 3240 57
imp 111 3241
imp 3242 57
imp 3243 57
all 3244
imp 3245 57
imp 3246 57
all 3247
imp 3248 57
imp 3068 3249
all 3250
imp 3251 57
imp 670 3252
imp 3253 57
imp 3254 57
imp 69 3255
imp 3256 57
imp 3257 57
all 3258
imp 3259 57
imp 3260 57
all 3261
imp 3262 57
= 72 657
imp 3264 57
all 3265
imp 3266 57
+ 662 70
= 17 3268
imp 3269 57
all 3270
imp 3271 57
imp 3272 57
imp 3267 3273
imp 3274 57
= 2512 115
imp 3276 57
all 3277
imp 3278 57
imp 3279 120
= 122 145
imp 3281 57
all 3282
imp 3283 57
= 128 1716
imp 2558 299
imp 3286 57
imp 3287 57
imp 3285 3288
imp 3289 57
imp 3290 57
all 3291
imp 3292 57
imp 3293 57
all 3294
imp 3295 57
imp 3296 57
all 3297
imp 3298 57
imp 3299 57
all 3300
imp 3301 57
imp 3284 3302
imp 3303 57
imp 3280 3304
imp 3305 57
imp 3306 519
imp 3307 57
imp 3308 57
all 3309
imp 3310 57
= 189 190
imp 3312 57
all 3313
imp 3314 57
imp 3315 120
= 2590 90
imp 3317 57
all 3318
imp 3319 57
= 2595 255
imp 389 2623
imp 3322 57
imp 3323 57
imp 3321 3324
imp 3325 57
imp 3326 57
all 3327
imp 3328 57
imp 3329 57
all 3330
imp 3331 57
imp 3332 57
all 3333
imp 3334 57
imp 3335 57
all 3336
imp 3337 57
imp 3320 3338
imp 3339 57
imp 3316 3340
imp 3341 57
imp 3342 451
imp 3343 57
imp 3344 57
imp 3311 3345
imp 3346 57
imp 3347 57
all 3348
imp 3349 57
imp 3350 57
all 3351
imp 3352 57
imp 3353 481
imp 3354 57
imp 3355 57
imp 111 3356
imp 3357 57
imp 3358 57
all 3359
imp 3360 57
imp 3361 57
all 3362
imp 3363 57
imp 3068 3364
all 3365
imp 3366 57
imp 3275 3367
imp 3368 57
imp 3369 57
imp 69 3370
imp 3371 57
imp 3372 57
all 3373
imp 3374 57
imp 3375 57
all 3376
imp 3377 57
imp 3378 1053
imp 3263 3379
imp 3064 3380
all 3381
all 3382
= 72 846
imp 3384 57
all 3385
imp 3386 57
+ 851 70
= 129 3388
imp 3389 57
all 3390
imp 3391 57
imp 3392 57
imp 3387 3393
imp 3394 57
+ 1717 1
= 3396 255
imp 3397 57
all 3398
imp 3399 57
imp 3400 120
= 603 1716
imp 3402 57
all 3403
imp 3404 57
= 608 1892
v n31
= 96 3407
imp 3408 57
all 3409
imp 3410 57
imp 3411 184
all 3412
all 3413
s 2781
* 3415 5
s 3416
= 189 3417
imp 3418 57
all 3419
imp 3420 57
* 1 3417
+ 3422 90
= 17 3423
imp 3424 57
all 3425
imp 3426 57
imp 3427 57
imp 3421 3428
imp 3429 57
imp 3430 57
imp 3414 3431
imp 3432 57
imp 3433 57
imp 144 3434
imp 3435 57
imp 3436 57
all 3437
imp 3438 57
imp 3439 57
all 3440
imp 3441 57
imp 3442 685
imp 3443 57
imp 3444 57
imp 3406 3445
imp 3446 57
imp 3447 57
all 3448
imp 3449 57
imp 3450 57
all 3451
imp 3452 57
imp 3453 57
all 3454
imp 3455 57
imp 3456 57
all 3457
imp 3458 57
imp 3405 3459
imp 3460 57
imp 3401 3461
imp 3462 57
imp 3463 1419
imp 3464 57
imp 3465 57
all 3466
imp 3467 57
= 724 1182
imp 3469 57
all 3470
imp 3471 57
imp 3472 120
+ 1182 1
= 3474 565
imp 3475 57
all 3476
imp 3477 57
+ 611 70
= 3479 340
= 227 2791
imp 3481 57
all 3482
imp 3483 57
+ 2796 73
= 17 3485
imp 3486 57
all 3487
imp 3488 57
imp 3489 57
imp 3484 3490
imp 3491 57
imp 3492 57
imp 2788 3493
imp 3494 57
imp 3495 57
imp 144 3496
imp 3497 57
imp 3498 57
all 3499
imp 3500 57
imp 3501 57
all 3502
imp 3503 57
imp 3504 296
imp 3505 57
imp 3506 57
imp 772 3507
imp 3508 57
imp 3509 57
imp 3480 3510
imp 3511 57
imp 3512 57
all 3513
imp 3514 57
imp 3515 57
all 3516
imp 3517 57
imp 3518 57
all 3519
imp 3520 57
imp 3521 57
all 3522
imp 3523 57
imp 3478 3524
imp 3525 57
imp 3473 3526
imp 3527 57
imp 3528 833
imp 3529 57
imp 3530 57
imp 3468 3531
imp 3532 57
imp 3533 57
all 3534
imp 3535 57
imp 3536 57
all 3537
imp 3538 57
* 1190 1182
s 3540
= 7 3541
imp 3542 57
all 3543
imp 3544 57
* 1 3541
+ 3546 5
= 619 3547
imp 3548 57
all 3549
imp 3550 57
imp 3551 57
imp 3545 3552
imp 3553 57
imp 3554 451
imp 3555 57
imp 3556 57
imp 3539 3557
imp 3558 57
imp 3559 57
all 3560
imp 3561 57
imp 3562 57
all 3563
imp 3564 57
imp 3565 481
imp 3566 57
imp 3567 57
imp 111 3568
imp 3569 57
imp 3570 57
all 3571
imp 3572 57
imp 3573 57
all 3574
imp 3575 57
imp 596 3576
all 3577
imp 3578 57
imp 592 3579
imp 3580 57
imp 3581 57
imp 69 3582
imp 3583 57
imp 3584 57
all 3585
imp 3586 57
imp 3587 57
all 3588
imp 3589 57
= 2770 115
imp 3591 57
all 3592
imp 3593 57
imp 3594 120
= 122 1182
imp 3596 57
all 3597
imp 3598 57
= 128 611
imp 2816 299
imp 3601 57
imp 3602 57
imp 3600 3603
imp 3604 57
imp 3605 57
all 3606
imp 3607 57
imp 3608 57
all 3609
imp 3610 57
imp 3611 57
all 3612
imp 3613 57
imp 3614 57
all 3615
imp 3616 57
imp 3599 3617
imp 3618 57
imp 3595 3619
imp 3620 57
imp 3621 519
imp 3622 57
imp 3623 57
all 3624
imp 3625 57
= 189 609
imp 3627 57
all 3628
imp 3629 57
imp 3630 120
= 2848 90
imp 3632 57
all 3633
imp 3634 57
= 2853 255
imp 389 2881
imp 3637 57
imp 3638 57
imp 3636 3639
imp 3640 57
imp 3641 57
all 3642
imp 3643 57
imp 3644 57
all 3645
imp 3646 57
imp 3647 57
all 3648
imp 3649 57
imp 3650 57
all 3651
imp 3652 57
imp 3635 3653
imp 3654 57
imp 3631 3655
imp 3656 57
imp 3657 451
imp 3658 57
imp 3659 57
imp 3626 3660
imp 3661 57
imp 3662 57
all 3663
imp 3664 57
imp 3665 57
all 3666
imp 3667 57
imp 3668 481
imp 3669 57
imp 3670 57
imp 111 3671
imp 3672 57
imp 3673 57
all 3674
imp 3675 57
imp 3676 57
all 3677
imp 3678 57
imp 596 3679
all 3680
imp 3681 57
imp 278 3682
imp 3683 57
imp 3684 57
imp 69 3685
imp 3686 57
imp 3687 57
all 3688
imp 3689 57
imp 3690 57
all 3691
imp 3692 57
imp 3693 1053
imp 3590 3694
imp 3395 3695
all 3696
all 3697
all 3698
* 188 129
s 3700
= 72 3701
imp 3702 57
all 3703
imp 3704 57
* 1 3701
+ 3706 70
= 397 3707
imp 3708 57
all 3709
imp 3710 57
imp 3711 57
imp 3705 3712
imp 3713 57
+ 1900 1
= 3715 255
imp 3716 57
all 3717
imp 3718 57
imp 3719 120
= 603 611
imp 3721 57
all 3722
imp 3723 57
= 608 2168
v n32
= 96 3726
imp 3727 57
all 3728
imp 3729 57
imp 3730 184
all 3731
all 3732
s 3080
* 3734 5
s 3735
= 189 3736
imp 3737 57
all 3738
imp 3739 57
* 1 3736
+ 3741 90
= 17 3742
imp 3743 57
all 3744
imp 3745 57
imp 3746 57
imp 3740 3747
imp 3748 57
imp 3749 57
imp 3733 3750
imp 3751 57
imp 3752 57
imp 144 3753
imp 3754 57
imp 3755 57
all 3756
imp 3757 57
imp 3758 57
all 3759
imp 3760 57
imp 3761 685
imp 3762 57
imp 3763 57
imp 3725 3764
imp 3765 57
imp 3766 57
all 3767
imp 3768 57
imp 3769 57
all 3770
imp 3771 57
imp 3772 57
all 3773
imp 3774 57
imp 3775 57
all 3776
imp 3777 57
imp 3724 3778
imp 3779 57
imp 3720 3780
imp 3781 57
imp 3782 1419
imp 3783 57
imp 3784 57
all 3785
imp 3786 57
imp 3787 836
imp 3788 57
imp 3789 57
all 3790
imp 3791 57
imp 3792 57
all 3793
imp 3794 57
* 113 619
s 3796
= 7 3797
imp 3798 57
all 3799
imp 3800 57
* 1 3797
+ 3802 5
= 1716 3803
imp 3804 57
all 3805
imp 3806 57
imp 3807 57
imp 3801 3808
imp 3809 57
imp 3810 451
imp 3811 57
imp 3812 57
imp 3795 3813
imp 3814 57
imp 3815 57
all 3816
imp 3817 57
imp 3818 57
all 3819
imp 3820 57
imp 3821 481
imp 3822 57
imp 3823 57
imp 111 3824
imp 3825 57
imp 3826 57
all 3827
imp 3828 57
imp 3829 57
all 3830
imp 3831 57
imp 596 3832
all 3833
imp 3834 57
imp 592 3835
imp 3836 57
imp 3837 57
imp 69 3838
imp 3839 57
imp 3840 57
all 3841
imp 3842 57
imp 3843 57
all 3844
imp 3845 57
= 3069 115
imp 3847 57
all 3848
imp 3849 57
imp 3850 120
= 122 619
imp 3852 57
all 3853
imp 3854 57
= 128 1708
imp 3115 299
imp 3857 57
imp 3858 57
imp 3856 3859
imp 3860 57
imp 3861 57
all 3862
imp 3863 57
imp 3864 57
all 3865
imp 3866 57
imp 3867 57
all 3868
imp 3869 57
imp 3870 57
all 3871
imp 3872 57
imp 3855 3873
imp 3874 57
imp 3851 3875
imp 3876 57
imp 3877 519
imp 3878 57
imp 3879 57
all 3880
imp 3881 57
imp 3882 1019
imp 3883 57
imp 3884 57
all 3885
imp 3886 57
imp 3887 57
all 3888
imp 3889 57
imp 3890 481
imp 3891 57
imp 3892 57
imp 111 3893
imp 3894 57
imp 3895 57
all 3896
imp 3897 57
imp 3898 57
all 3899
imp 3900 57
imp 596 3901
all 3902
imp 3903 57
imp 278 3904
imp 3905 57
imp 3906 57
imp 69 3907
imp 3908 57
imp 3909 57
all 3910
imp 3911 57
imp 3912 57
all 3913
imp 3914 57
imp 3915 1053
imp 3846 3916
imp 3714 3917
all 3918
all 3919
all 3920
all 3921
* 188 397
s 3923
= 72 3924
imp 3925 57
all 3926
imp 3927 57
* 1 3924
+ 3929 70
= 735 3930
imp 3931 57
all 3932
imp 3933 57
imp 3934 57
imp 3928 3935
imp 3936 57
* 113 1716
s 3938
= 7 3939
imp 3940 57
all 3941
imp 3942 57
* 1 3939
+ 3944 5
= 611 3945
imp 3946 57
all 3947
imp 3948 57
imp 3949 57
imp 3943 3950
imp 3951 57
imp 3952 451
imp 3953 57
imp 3954 57
imp 1432 3955
imp 3956 57
imp 3957 57
all 3958
imp 3959 57
imp 3960 57
all 3961
imp 3962 57
imp 3963 481
imp 3964 57
imp 3965 57
imp 111 3966
imp 3967 57
imp 3968 57
all 3969
imp 3970 57
imp 3971 57
all 3972
imp 3973 57
imp 596 3974
all 3975
imp 3976 57
imp 592 3977
imp 3978 57
imp 3979 57
imp 69 3980
imp 3981 57
imp 3982 57
all 3983
imp 3984 57
imp 3985 57
all 3986
imp 3987 57
imp 3988 1504
imp 3937 3989
all 3990
all 3991
all 3992
all 3993
all 3994
= 190 573
imp 3996 57
all 3997
imp 3998 57
imp 3999 57
imp 571 4000
imp 4001 57
= 1708 852
imp 4003 57
all 4004
imp 4005 57
imp 4006 57
imp 850 4007
imp 4008 57
imp 4009 451
imp 4010 57
imp 4011 57
imp 1432 4012
imp 4013 57
imp 4014 57
all 4015
imp 4016 57
imp 4017 57
all 4018
imp 4019 57
imp 4020 481
imp 4021 57
imp 4022 57
imp 111 4023
imp 4024 57
imp 4025 57
all 4026
imp 4027 57
imp 4028 57
all 4029
imp 4030 57
imp 596 4031
all 4032
imp 4033 57
imp 592 4034
imp 4035 57
imp 4036 57
imp 69 4037
imp 4038 57
imp 4039 57
all 4040
imp 4041 57
imp 4042 57
all 4043
imp 4044 57
imp 4045 1504
imp 4002 4046
all 4047
all 4048
all 4049
all 4050
all 4051
all 4052
mp 1514 1572 1572
spec 1513 340 4054
spec 4053 127 4055
spec 3995 255 4056
spec 3922 565 4057
spec 3699 255 4058
spec 3383 70 4059
spec 3049 90 4060
spec 2737 1 4061
mp 2478 4062 1572
mp 2463 4063 1572
mp 2050 4064 1572
refl 90
law 4066
subst 2290 90 2281 4065 4067
refl 2281
law 4069
subst 2289 2281 90 4068 4070
= 122 2286
= 1 2284
= 1 90
refl 73
law 4075
subst 4074 73 2282 1572 4076
refl 2282
law 4078
subst 4073 2282 73 4077 4079
refl 2271
law 4081
subst 4072 73 2282 4080 4082
subst 2287 90 2281 4071 4083
* 1 70
* 17 70
+ 4085 4086
+ 2288 2284
= 1 4088
= 4088 1
+ 4085 2282
* 5 73
+ 4092 2284
+ 4092 1
= 4093 4094
* 1 73
= 2733 4096
spec 42 70 1572
spec 4097 17 4098
refl 4091
law 4100
subst 4095 2282 4086 4099 4101
= 4088 2285
spec 4097 1 4098
refl 2283
law 4105
subst 4103 2281 4085 4104 4106
subst 4090 4091 4087 4102 4107
subst 4089 2283 4087 4108 4106
* 73 8
+ 2288 2733
= 4110 4111
* 90 8
* 90 5
+ 4114 3044
= 4113 4115
all 4116
spec 50 70 1572
spec 4117 1 4118
spec 4112 17 4119
subst 2280 2283 4087 4108 4120
subst 2280 4087 2283 4109 4121
subst 2280 2283 2271 4084 4122
= 2733 2279
= 1 17
= 227 364
imp 4126 57
all 4127
imp 4128 57
+ 369 73
= 17 4130
imp 4131 57
all 4132
imp 4133 57
imp 4134 57
imp 4129 4135
imp 4136 57
imp 2012 1863
all 4138
imp 4139 57
imp 4137 4140
imp 4141 57
imp 4142 57
imp 69 4143
imp 4144 57
imp 4145 57
all 4146
imp 4147 57
imp 4148 57
all 4149
imp 4150 57
= 2495 255
imp 4152 57
all 4153
imp 4154 57
imp 4155 329
= 603 127
imp 4157 57
all 4158
imp 4159 57
= 608 112
= 96 735
imp 4162 57
all 4163
imp 4164 57
imp 4165 184
all 4166
all 4167
* 2412 5
s 4169
= 189 4170
imp 4171 57
all 4172
imp 4173 57
* 1 4170
+ 4175 90
= 17 4176
imp 4177 57
all 4178
imp 4179 57
imp 4180 57
imp 4174 4181
imp 4182 57
imp 4183 57
imp 4168 4184
imp 4185 57
imp 4186 57
imp 144 4187
imp 4188 57
imp 4189 57
all 4190
imp 4191 57
imp 4192 57
all 4193
imp 4194 57
imp 682 1127
imp 4196 57
imp 4197 57
imp 4195 4198
imp 4199 57
imp 4200 57
imp 4161 4201
imp 4202 57
imp 4203 57
all 4204
imp 4205 57
imp 4206 57
all 4207
imp 4208 57
imp 4209 57
all 4210
imp 4211 57
imp 4212 57
all 4213
imp 4214 57
imp 4160 4215
imp 4216 57
imp 4156 4217
imp 4218 57
= 127 321
imp 4220 57
all 4221
imp 4222 57
imp 4223 57
= 2292 127
imp 4225 57
all 4226
imp 4227 57
= 2495 340
imp 4229 57
all 4230
imp 4231 57
= 340 321
imp 4233 57
all 4234
imp 4235 57
imp 4236 57
+ 1094 1
= 4238 127
imp 4239 57
all 4240
imp 4241 57
= 70 0
imp 4242 4243
+ 127 1
= 4245 340
imp 4246 57
all 4247
imp 4248 57
+ 112 70
= 4250 351
= 189 400
imp 4252 57
all 4253
imp 4254 57
+ 405 90
= 17 4256
imp 4257 57
all 4258
imp 4259 57
imp 4260 57
imp 4255 4261
imp 4262 57
imp 4263 57
imp 396 4264
imp 4265 57
imp 4266 57
imp 144 4267
imp 4268 57
imp 4269 57
all 4270
imp 4271 57
imp 4272 57
all 4273
imp 4274 57
= 227 4170
imp 4276 57
all 4277
imp 4278 57
+ 4175 73
= 17 4280
imp 4281 57
all 4282
imp 4283 57
imp 4284 57
imp 4279 4285
imp 4286 57
imp 4287 57
imp 4168 4288
imp 4289 57
imp 4290 57
imp 144 4291
imp 4292 57
imp 4293 57
all 4294
imp 4295 57
imp 4296 57
all 4297
imp 4298 57
* 35 565
= 4300 17
imp 4301 57
imp 290 4302
imp 4303 57
imp 4304 57
imp 4299 4305
imp 4306 57
imp 4307 57
imp 4275 4308
imp 4309 57
imp 4310 57
imp 4251 4311
imp 4312 57
imp 4313 57
all 4314
imp 4315 57
imp 4316 57
all 4317
imp 4318 57
imp 4319 57
all 4320
imp 4321 57
imp 4322 57
all 4323
imp 4324 57
imp 4249 4325
imp 4326 57
imp 4244 4327
imp 4328 57
= 189 229
imp 4330 57
all 4331
imp 4332 57
+ 234 90
= 17 4334
imp 4335 57
all 4336
imp 4337 57
imp 4338 57
imp 4333 4339
imp 4340 57
imp 1953 2120
imp 4342 57
imp 4343 57
all 4344
imp 4345 57
imp 4346 57
all 4347
imp 4348 57
imp 4349 481
imp 4350 57
imp 4351 57
imp 111 4352
imp 4353 57
imp 4354 57
all 4355
imp 4356 57
imp 4357 57
all 4358
imp 4359 57
imp 2511 4360
all 4361
imp 4362 57
imp 4341 4363
imp 4364 57
imp 4365 57
imp 69 4366
imp 4367 57
imp 4368 57
all 4369
imp 4370 57
imp 4371 57
all 4372
imp 4373 57
+ 1 70
= 17 4375
imp 2732 4376
imp 4374 4377
imp 4329 4378
imp 4237 4379
imp 4232 4380
= 4238 361
imp 4382 57
all 4383
imp 4384 57
= 361 321
imp 4386 57
all 4387
imp 4388 57
imp 4389 57
+ 362 1
= 4391 340
imp 4392 57
all 4393
imp 4394 57
= 73 0
imp 4395 4396
= 346 361
imp 4398 57
all 4399
imp 4400 57
= 352 219
= 189 1265
imp 4403 57
all 4404
imp 4405 57
+ 1270 90
= 17 4407
imp 4408 57
all 4409
imp 4410 57
imp 4411 57
imp 4406 4412
imp 4413 57
imp 4414 57
imp 1262 4415
imp 4416 57
imp 4417 57
imp 144 4418
imp 4419 57
imp 4420 57
all 4421
imp 4422 57
imp 4423 57
all 4424
imp 4425 57
* 35 255
= 4427 17
imp 4428 57
imp 290 4429
imp 4430 57
imp 4431 57
imp 425 4432
imp 4433 57
imp 4434 57
imp 4426 4435
imp 4436 57
imp 4437 57
imp 4402 4438
imp 4439 57
imp 4440 57
all 4441
imp 4442 57
imp 4443 57
all 4444
imp 4445 57
imp 4446 57
all 4447
imp 4448 57
imp 4449 57
all 4450
imp 4451 57
imp 4401 4452
imp 4453 57
imp 4397 4454
imp 4455 57
imp 2224 334
imp 4457 57
imp 4458 57
all 4459
imp 4460 57
imp 4461 3010
imp 4462 57
imp 4463 57
all 4464
imp 4465 57
imp 4466 57
all 4467
imp 4468 57
imp 4469 481
imp 4470 57
imp 4471 57
imp 111 4472
imp 4473 57
imp 4474 57
all 4475
imp 4476 57
imp 4477 57
all 4478
imp 4479 57
imp 2769 4480
all 4481
imp 4482 57
imp 2765 4483
imp 4484 57
imp 4485 57
imp 69 4486
imp 4487 57
imp 4488 57
all 4489
imp 4490 57
imp 4491 57
all 4492
imp 4493 57
+ 1 73
= 5 4495
imp 3043 4496
imp 4494 4497
imp 4456 4498
imp 4390 4499
imp 4385 4500
all 4501
= 4391 112
imp 4503 57
all 4504
imp 4505 57
= 112 321
imp 4507 57
all 4508
imp 4509 57
imp 4510 57
= 114 361
imp 4512 57
all 4513
imp 4514 57
imp 4515 329
= 1249 112
imp 4517 57
all 4518
imp 4519 57
= 1254 129
imp 1290 1127
imp 4522 57
imp 4523 57
imp 218 4524
imp 4525 57
imp 4526 57
imp 4521 4527
imp 4528 57
imp 4529 57
all 4530
imp 4531 57
imp 4532 57
all 4533
imp 4534 57
imp 4535 57
all 4536
imp 4537 57
imp 4538 57
all 4539
imp 4540 57
imp 4520 4541
imp 4542 57
imp 4516 4543
imp 4544 57
imp 3306 334
imp 4546 57
imp 4547 57
all 4548
imp 4549 57
imp 4550 3345
imp 4551 57
imp 4552 57
all 4553
imp 4554 57
imp 4555 57
all 4556
imp 4557 57
imp 4558 481
imp 4559 57
imp 4560 57
imp 111 4561
imp 4562 57
imp 4563 57
all 4564
imp 4565 57
imp 4566 57
all 4567
imp 4568 57
imp 3068 4569
all 4570
imp 4571 57
imp 670 4572
imp 4573 57
imp 4574 57
imp 69 4575
imp 4576 57
imp 4577 57
all 4578
imp 4579 57
imp 4580 57
all 4581
imp 4582 57
imp 3378 1402
imp 4583 4584
imp 4545 4585
imp 4511 4586
imp 4506 4587
all 4588
all 4589
= 227 351
imp 4591 57
all 4592
imp 4593 57
= 351 321
imp 4595 57
all 4596
imp 4597 57
imp 4598 57
= 1171 73
imp 4600 57
all 4601
imp 4602 57
imp 4603 329
= 1080 351
imp 4605 57
all 4606
imp 4607 57
= 1085 397
imp 1217 1130
imp 4610 57
imp 4611 57
imp 4609 4612
imp 4613 57
imp 4614 57
all 4615
imp 4616 57
imp 4617 57
all 4618
imp 4619 57
imp 4620 57
all 4621
imp 4622 57
imp 4623 57
all 4624
imp 4625 57
imp 4608 4626
imp 4627 57
imp 4604 4628
imp 4629 57
= 7 397
imp 4631 57
all 4632
imp 4633 57
imp 3621 334
imp 4635 57
imp 4636 57
all 4637
imp 4638 57
imp 4639 1317
imp 4640 57
imp 4641 57
all 4642
imp 4643 57
imp 4644 57
all 4645
imp 4646 57
imp 4647 481
imp 4648 57
imp 4649 57
imp 111 4650
imp 4651 57
imp 4652 57
all 4653
imp 4654 57
imp 4655 57
all 4656
imp 4657 57
imp 4634 4658
all 4659
imp 4660 57
imp 4287 4661
imp 4662 57
imp 4663 57
imp 69 4664
imp 4665 57
imp 4666 57
all 4667
imp 4668 57
imp 4669 57
all 4670
imp 4671 57
= 72 4170
imp 4673 57
all 4674
imp 4675 57
+ 4175 70
= 17 4677
imp 4678 57
all 4679
imp 4680 57
imp 4681 57
imp 4676 4682
imp 4683 57
imp 3626 1317
imp 4685 57
imp 4686 57
all 4687
imp 4688 57
imp 4689 57
all 4690
imp 4691 57
imp 4692 481
imp 4693 57
imp 4694 57
imp 111 4695
imp 4696 57
imp 4697 57
all 4698
imp 4699 57
imp 4700 57
all 4701
imp 4702 57
imp 4634 4703
all 4704
imp 4705 57
imp 4684 4706
imp 4707 57
imp 4708 57
imp 69 4709
imp 4710 57
imp 4711 57
all 4712
imp 4713 57
imp 4714 57
all 4715
imp 4716 57
imp 4717 1402
imp 4672 4718
imp 4630 4719
imp 4599 4720
imp 4594 4721
all 4722
all 4723
all 4724
mp 1412 1572 1572
spec 1411 255 4726
spec 4725 565 4727
spec 4590 17 4728
spec 4502 5 4729
spec 4381 1 4730
mp 4228 4731 1572
mp 4224 4732 1572
mp 4219 4733 1572
mp 4151 4734 1572
mp 2050 4735 1572
refl 5
law 4737
subst 4125 5 1401 4736 4738
refl 2277
law 4740
subst 4124 1401 5 4739 4741
subst 2276 2277 2271 4123 4742
= 2495 364
imp 4744 57
all 4745
imp 4746 57
+ 369 127
= 17 4748
imp 4749 57
all 4750
imp 4751 57
imp 4752 57
imp 4747 4753
imp 4754 57
imp 2335 717
imp 4756 57
imp 4757 57
all 4758
imp 4759 57
imp 4760 2403
imp 4761 57
imp 4762 57
all 4763
imp 4764 57
imp 4765 57
all 4766
imp 4767 57
imp 4768 2430
imp 4769 57
imp 4770 57
all 4771
imp 4772 57
imp 4773 57
all 4774
imp 4775 57
imp 4776 481
imp 4777 57
imp 4778 57
imp 111 4779
imp 4780 57
imp 4781 57
all 4782
imp 4783 57
imp 4784 57
all 4785
imp 4786 57
imp 2012 4787
all 4788
imp 4789 57
imp 4755 4790
imp 4791 57
imp 4792 57
imp 69 4793
imp 4794 57
imp 4795 57
all 4796
imp 4797 57
imp 4798 57
all 4799
imp 4800 57
= 4238 229
imp 4802 57
all 4803
imp 4804 57
+ 234 340
= 17 4806
imp 4807 57
all 4808
imp 4809 57
imp 4810 57
imp 4805 4811
imp 4812 57
imp 2579 717
imp 4814 57
imp 4815 57
all 4816
imp 4817 57
imp 4818 2647
imp 4819 57
imp 4820 57
all 4821
imp 4822 57
imp 4823 57
all 4824
imp 4825 57
imp 4826 2673
imp 4827 57
imp 4828 57
all 4829
imp 4830 57
imp 4831 57
all 4832
imp 4833 57
imp 4834 481
imp 4835 57
imp 4836 57
imp 111 4837
imp 4838 57
imp 4839 57
all 4840
imp 4841 57
imp 4842 57
all 4843
imp 4844 57
imp 2511 4845
all 4846
imp 4847 57
imp 4813 4848
imp 4849 57
imp 4850 57
imp 69 4851
imp 4852 57
imp 4853 57
all 4854
imp 4855 57
imp 4856 57
all 4857
imp 4858 57
imp 2718 4363
imp 4860 57
imp 4861 57
imp 69 4862
imp 4863 57
imp 4864 57
all 4865
imp 4866 57
imp 4867 57
all 4868
imp 4869 57
= 565 2733
imp 4870 4871
imp 4859 4872
imp 2494 4873
imp 2837 717
imp 4875 57
imp 4876 57
all 4877
imp 4878 57
imp 4879 2905
imp 4880 57
imp 4881 57
all 4882
imp 4883 57
imp 4884 57
all 4885
imp 4886 57
imp 4887 2931
imp 4888 57
imp 4889 57
all 4890
imp 4891 57
imp 4892 57
all 4893
imp 4894 57
imp 4895 481
imp 4896 57
imp 4897 57
imp 111 4898
imp 4899 57
imp 4900 57
all 4901
imp 4902 57
imp 4903 57
all 4904
imp 4905 57
imp 2769 4906
all 4907
imp 4908 57
imp 2765 4909
imp 4910 57
imp 4911 57
imp 69 4912
imp 4913 57
imp 4914 57
all 4915
imp 4916 57
imp 4917 57
all 4918
imp 4919 57
imp 2976 4483
imp 4921 57
imp 4922 57
imp 69 4923
imp 4924 57
imp 4925 57
all 4926
imp 4927 57
imp 4928 57
all 4929
imp 4930 57
imp 4931 3045
imp 4920 4932
imp 2753 4933
all 4934
imp 3136 717
imp 4936 57
imp 4937 57
all 4938
imp 4939 57
imp 4940 3204
imp 4941 57
imp 4942 57
all 4943
imp 4944 57
imp 4945 57
all 4946
imp 4947 57
imp 4948 3230
imp 4949 57
imp 4950 57
all 4951
imp 4952 57
imp 4953 57
all 4954
imp 4955 57
imp 4956 481
imp 4957 57
imp 4958 57
imp 111 4959
imp 4960 57
imp 4961 57
all 4962
imp 4963 57
imp 4964 57
all 4965
imp 4966 57
imp 3068 4967
all 4968
imp 4969 57
imp 670 4970
imp 4971 57
imp 4972 57
imp 69 4973
imp 4974 57
imp 4975 57
all 4976
imp 4977 57
imp 4978 57
all 4979
imp 4980 57
imp 3275 4572
imp 4982 57
imp 4983 57
imp 69 4984
imp 4985 57
imp 4986 57
all 4987
imp 4988 57
imp 4989 57
all 4990
imp 4991 57
imp 4992 1053
imp 4981 4993
imp 3064 4994
all 4995
all 4996
imp 3463 717
imp 4998 57
imp 4999 57
all 5000
imp 5001 57
imp 5002 3531
imp 5003 57
imp 5004 57
all 5005
imp 5006 57
imp 5007 57
all 5008
imp 5009 57
imp 5010 3557
imp 5011 57
imp 5012 57
all 5013
imp 5014 57
imp 5015 57
all 5016
imp 5017 57
imp 5018 481
imp 5019 57
imp 5020 57
imp 111 5021
imp 5022 57
imp 5023 57
all 5024
imp 5025 57
imp 5026 57
all 5027
imp 5028 57
imp 596 5029
all 5030
imp 5031 57
imp 592 5032
imp 5033 57
imp 5034 57
imp 69 5035
imp 5036 57
imp 5037 57
all 5038
imp 5039 57
imp 5040 57
all 5041
imp 5042 57
imp 4639 3660
imp 5044 57
imp 5045 57
all 5046
imp 5047 57
imp 5048 57
all 5049
imp 5050 57
imp 5051 481
imp 5052 57
imp 5053 57
imp 111 5054
imp 5055 57
imp 5056 57
all 5057
imp 5058 57
imp 5059 57
all 5060
imp 5061 57
imp 596 5062
all 5063
imp 5064 57
imp 278 5065
imp 5066 57
imp 5067 57
imp 69 5068
imp 5069 57
imp 5070 57
all 5071
imp 5072 57
imp 5073 57
all 5074
imp 5075 57
imp 5076 1053
imp 5043 5077
imp 3395 5078
all 5079
all 5080
all 5081
imp 3782 717
imp 5083 57
imp 5084 57
all 5085
imp 5086 57
imp 5087 836
imp 5088 57
imp 5089 57
all 5090
imp 5091 57
imp 5092 57
all 5093
imp 5094 57
imp 5095 3813
imp 5096 57
imp 5097 57
all 5098
imp 5099 57
imp 5100 57
all 5101
imp 5102 57
imp 5103 481
imp 5104 57
imp 5105 57
imp 111 5106
imp 5107 57
imp 5108 57
all 5109
imp 5110 57
imp 5111 57
all 5112
imp 5113 57
imp 596 5114
all 5115
imp 5116 57
imp 592 5117
imp 5118 57
imp 5119 57
imp 69 5120
imp 5121 57
imp 5122 57
all 5123
imp 5124 57
imp 5125 57
all 5126
imp 5127 57
imp 3877 334
imp 5129 57
imp 5130 57
all 5131
imp 5132 57
imp 5133 1019
imp 5134 57
imp 5135 57
all 5136
imp 5137 57
imp 5138 57
all 5139
imp 5140 57
imp 5141 481
imp 5142 57
imp 5143 57
imp 111 5144
imp 5145 57
imp 5146 57
all 5147
imp 5148 57
imp 5149 57
all 5150
imp 5151 57
imp 596 5152
all 5153
imp 5154 57
imp 278 5155
imp 5156 57
imp 5157 57
imp 69 5158
imp 5159 57
imp 5160 57
all 5161
imp 5162 57
imp 5163 57
all 5164
imp 5165 57
imp 5166 1053
imp 5128 5167
imp 3714 5168
all 5169
all 5170
all 5171
all 5172
imp 844 3955
imp 5174 57
imp 5175 57
all 5176
imp 5177 57
imp 5178 57
all 5179
imp 5180 57
imp 5181 481
imp 5182 57
imp 5183 57
imp 111 5184
imp 5185 57
imp 5186 57
all 5187
imp 5188 57
imp 5189 57
all 5190
imp 5191 57
imp 596 5192
all 5193
imp 5194 57
imp 592 5195
imp 5196 57
imp 5197 57
imp 69 5198
imp 5199 57
imp 5200 57
all 5201
imp 5202 57
imp 5203 57
all 5204
imp 5205 57
imp 5206 1054
imp 3937 5207
all 5208
all 5209
all 5210
all 5211
all 5212
imp 844 4012
imp 5214 57
imp 5215 57
all 5216
imp 5217 57
imp 5218 57
all 5219
imp 5220 57
imp 5221 481
imp 5222 57
imp 5223 57
imp 111 5224
imp 5225 57
imp 5226 57
all 5227
imp 5228 57
imp 5229 57
all 5230
imp 5231 57
imp 596 5232
all 5233
imp 5234 57
imp 592 5235
imp 5236 57
imp 5237 57
imp 69 5238
imp 5239 57
imp 5240 57
all 5241
imp 5242 57
imp 5243 57
all 5244
imp 5245 57
imp 5246 1054
imp 4002 5247
all 5248
all 5249
all 5250
all 5251
all 5252
all 5253
mp 1064 1572 1572
spec 1063 340 5255
spec 5254 127 5256
spec 5213 255 5257
spec 5173 565 5258
spec 5082 255 5259
spec 4997 70 5260
spec 4935 115 5261
spec 4874 5 5262
mp 2478 5263 1572
mp 4801 5264 1572
mp 4151 5265 1572
subst 2273 2274 2271 4743 5266
mp 2272 1572 5267
intro 5268
gen 5269
mp 2052 2270 5270
intro 5271
dne 5272
mp 1996 1572 5273
intro 5274
gen 5275
mp 1696 1994 5276
intro 5277
dne 5278
intro 5279
mp 450 1572 1572
intro 5281
intro 5282
mp 1562 1572 5283
intro 5284
dne 5285
mp 450 5280 5286
intro 5287
mp 1561 1572 1572
intro 5289
intro 5290
mp 1562 1572 5291
intro 5292
dne 5293
mp 1561 5288 5294
intro 5295
mp 1563 1572 1572
intro 5297
intro 5298
mp 1565 1572 5299
intro 5300
dne 5301
mp 1563 5296 5302
intro 5303
mp 1530 1572 1572
intro 5305
intro 5306
mp 1565 1572 5307
intro 5308
dne 5309
mp 1530 5304 5310
intro 5311
mp 1566 5312 1572
mp 1575 1572 5313
intro 5314
gen 5315
mp 1568 1572 5316
intro 5317
dne 5318
mp 1573 1572 5319
intro 5320
gen 5321
mp 1571 1572 5322
intro 5323
dne 5324
intro 5325
intro 5326
intro 5327
intro 5328
intro 5329
gen 5330
gen 5331
gen 5332
gen 5333
gen 5334
gen 5335
gen 5336
intro 5337
intro 5338
intro 5339
intro 5340
intro 5341
intro 5342
intro 1572
mp 1515 5343 5344
intro 5345
mp 1413 5346 5344
intro 5347
mp 1065 5348 5344
intro 5349
mp 564 5350 5344
intro 5351
mp 513 5352 5344
intro 5353
s 1
+ 5 5355
* 17 5356
* 17 5355
+ 45 5358
= 5357 5359
imp 48 5360
all 5361
+ 1 0
* 5 5363
* 5 0
+ 35 5365
= 5364 5366
ind 48
+ 5 0
* 17 5369
= 5370 1
= 45 1
+ 35 0
+ 45 0
+ 45 1
= 5374 5375
* 17 0
= 1 5377
mul0 5
law 5379
refl 5365
law 5381
subst 5378 5365 0 5380 5382
refl 5373
law 5384
subst 5376 0 5365 5383 5385
= 1 5374
add0 35
law 5388
subst 5387 5373 35 5389 5385
subst 5372 5373 5366 5386 5390
= 5370 46
add0 1
law 5393
refl 5364
law 5395
subst 5392 5363 1 5394 5396
subst 5371 35 5366 5391 5397
mp 5367 5368 5398
+ 17 6
* 70 5400
= 5401 1
* 17 9
* 70 463
= 5404 1
+ 44 17
* 70 18
+ 5407 70
= 5408 1
+ 47 17
+ 2282 2274
+ 5411 70
= 5412 1
+ 46 17
+ 45 5414
+ 2274 70
+ 2282 5416
+ 2282 1
= 5417 5418
* 70 6
= 1 5420
mulS 17 1
law 5422
refl 5358
law 5424
subst 5421 5358 5414 5423 5425
refl 5415
law 5427
subst 5419 5414 5358 5426 5428
+ 5411 1
+ 2274 1
+ 2282 5431
= 5430 5432
+ 2284 5
+ 5434 1
+ 2284 8
= 5435 5436
all 5437
spec 23 45 1572
spec 5438 46 5439
spec 5433 17 5440
subst 5413 5415 5359 5429 5441
= 5408 4375
refl 5406
law 5444
subst 5443 44 47 1572 5445
subst 5409 5410 5359 5442 5446
mulS 17 8
law 5448
subst 5405 5406 5359 5447 5449
= 5401 2281
addS 5 1
law 5452
refl 5357
law 5454
subst 5451 5356 9 5453 5455
subst 5402 5403 5359 5450 5456
intro 5457
gen 5458
mp 5362 5399 5459
gen 5460
gen 5461
mp 51 5354 5462
intro 5463
* 5 5355
* 5355 5
= 5465 5466
imp 41 5467
all 5468
* 1 0
= 5470 31
ind 41
= 5365 1
* 0 5
= 1 5474
spec 32 1 1572
refl 31
law 5477
subst 5475 31 0 5476 5478
mul0 1
law 5480
subst 5473 0 31 5479 5481
mp 5471 5472 5482
* 17 6
= 5484 1
+ 35 5
+ 45 17
= 5487 1
+ 40 5
* 6 17
= 1 5490
spec 38 1 1572
spec 37 5 5492
refl 5466
law 5494
subst 5491 5466 5489 5493 5495
= 5487 1401
refl 5486
law 5498
subst 5497 35 40 1572 5499
subst 5488 5489 5466 5496 5500
mulS 5 1
law 5502
subst 5485 5486 5466 5501 5503
intro 5504
gen 5505
mp 5469 5483 5506
gen 5507
mp 43 5464 5508
intro 5509
* 6 5355
+ 5465 5355
= 5511 5512
imp 37 5513
all 5514
* 5355 0
+ 5470 0
= 5516 5517
ind 37
* 6 0
= 5520 1
= 0 1
+ 5365 0
= 1 5523
add0 5470
law 5525
refl 5517
law 5527
subst 5524 5517 5470 5526 5528
= 1 5365
refl 5470
law 5531
subst 5530 5470 0 5481 5532
subst 5522 5470 5517 5529 5533
mul0 5355
law 5535
subst 5521 0 5517 5534 5536
mp 5518 5519 5537
* 95 6
= 5539 1
+ 34 6
+ 165 95
= 5542 1
+ 36 6
+ 45 5
+ 5545 95
= 5546 1
+ 36 5
s 5548
+ 5545 17
s 5550
= 5551 1
+ 5486 1
s 5553
+ 5487 5
s 5555
= 5556 1
+ 5486 5355
+ 5487 6
+ 1 6
= 5559 5560
= 1 5484
refl 5465
law 5563
subst 5562 5465 5486 5503 5564
refl 5558
law 5566
subst 5561 5486 5465 5565 5567
= 1 5559
addS 5486 1
law 5570
subst 5569 5558 5554 5571 5567
subst 5557 5558 5512 5568 5572
= 5551 5355
+ 5545 1
+ 5375 5
= 5575 5576
+ 2282 5
+ 5578 1
+ 5418 5
= 5579 5580
all 5581
spec 29 35 1572
spec 5582 1 5583
spec 5577 5 5584
refl 5549
law 5586
subst 5574 5548 5553 5585 5587
subst 5552 5554 5512 5573 5588
addS 36 5
law 5590
subst 5547 5549 5512 5589 5591
+ 1 95
= 5542 5593
refl 5541
law 5595
subst 5594 34 36 1572 5596
subst 5543 5544 5512 5592 5597
mulS 6 1
law 5599
subst 5540 5541 5512 5598 5600
intro 5601
gen 5602
mp 5515 5538 5603
gen 5604
mp 39 5510 5605
intro 5606
* 0 5355
= 5608 0
imp 32 5609
all 5610
* 0 0
= 5612 0
ind 32
mul0 0
law 5615
mp 5613 5614 5616
* 0 6
= 5618 1
+ 31 0
+ 5474 0
= 5621 1
add0 31
law 5623
subst 5622 31 0 1572 5624
mulS 0 1
law 5626
subst 5619 5620 0 5625 5627
intro 5628
gen 5629
mp 5611 5617 5630
mp 33 5607 5631
intro 5632
+ 1574 5
= 5634 1
+ 70 18
= 5636 1
+ 17 13
+ 70 5
+ 5639 17
= 1 5640
+ 5639 1
+ 70 8
= 5642 5643
+ 73 5
+ 5645 1
+ 73 8
= 5646 5647
all 5648
spec 23 17 1572
spec 5649 1 5650
spec 5644 5 5651
refl 26
law 5653
subst 5641 26 5638 5652 5654
+ 70 1
= 5636 5656
= 25 1401
spec 15 5 1572
spec 5658 1 5659
refl 20
law 5661
subst 5657 8 13 5660 5662
subst 5637 5638 26 5655 5663
+ 1574 1
+ 70 25
= 5665 5666
spec 5649 5 5650
spec 5667 1 5668
subst 5635 20 26 5664 5669
gen 5670
gen 5671
gen 5672
mp 30 5633 5673
intro 5674
+ 18 5355
+ 17 5356
= 5676 5677
imp 21 5678
all 5679
+ 8 0
+ 5 5363
= 5681 5682
ind 21
+ 18 0
= 5685 1
= 18 25
= 1 5369
refl 5363
law 5689
subst 5688 5363 1 5394 5690
refl 8
law 5692
subst 5687 1 5363 5691 5693
add0 8
law 5695
subst 5686 8 5682 5694 5696
mp 5683 5684 5697
+ 1574 6
= 5699 1
s 19
s 5634
= 5702 1
s 20
s 5636
= 5705 1
+ 17 9
+ 70 463
= 5708 5656
= 1 5400
refl 5356
law 5711
subst 5710 5356 9 5453 5712
refl 5707
law 5714
subst 5709 9 5356 5713 5715
= 1 5708
addS 17 8
law 5718
subst 5717 5707 5704 5719 5715
subst 5706 5707 5677 5716 5720
= 5702 5355
refl 5701
law 5723
subst 5722 19 20 1572 5724
subst 5703 5704 5677 5721 5725
addS 18 1
law 5727
subst 5700 5701 5677 5726 5728
intro 5729
gen 5730
mp 5680 5698 5731
gen 5732
gen 5733
mp 24 5675 5734
intro 5735
+ 5355 5
= 5356 5737
imp 14 5738
all 5739
= 5363 2
ind 14
= 5369 1
+ 0 5
= 1 5744
spec 3 1 1572
refl 2
law 5747
subst 5745 2 1 5746 5748
subst 5743 1 2 5749 5394
mp 5741 5742 5750
= 5400 1
= 463 1
s 13
+ 6 17
= 1 5755
spec 11 1 1572
spec 10 5 5757
refl 5737
law 5759
subst 5756 5737 5754 5758 5760
= 463 5355
refl 9
law 5763
subst 5762 8 13 1572 5764
subst 5753 5754 5737 5761 5765
subst 5752 9 5737 5766 5453
intro 5767
gen 5768
mp 5740 5751 5769
gen 5770
mp 16 5736 5771
intro 5772
+ 6 5355
s 5356
= 5774 5775
imp 10 5776
all 5777
+ 5355 0
s 5363
= 5779 5780
ind 10
+ 6 0
= 5783 1
= 6 5355
refl 5355
law 5786
subst 5785 1 5363 5691 5787
add0 5355
law 5789
subst 5784 5355 5780 5788 5790
mp 5781 5782 5791
+ 95 6
= 5793 1
s 7
+ 95 5
s 5796
= 5797 1
s 9
s 463
= 5800 5355
refl 5799
law 5802
subst 5801 9 5356 5713 5803
= 5797 5355
refl 5795
law 5806
subst 5805 7 9 1572 5807
subst 5798 5799 5775 5804 5808
addS 6 1
law 5810
subst 5794 5795 5775 5809 5811
intro 5812
gen 5813
mp 5778 5792 5814
gen 5815
mp 12 5773 5816
intro 5817
+ 0 5355
= 5819 5355
imp 3 5820
all 5821
+ 0 0
= 5823 0
ind 3
add0 0
law 5826
mp 5824 5825 5827
+ 0 6
= 5829 1
s 2
s 5744
= 5832 5355
refl 5831
law 5834
subst 5833 2 1 1572 5835
addS 0 1
law 5837
subst 5830 5831 5355 5836 5838
intro 5839
gen 5840
mp 5822 5828 5841
mp 4 5818 5842"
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
