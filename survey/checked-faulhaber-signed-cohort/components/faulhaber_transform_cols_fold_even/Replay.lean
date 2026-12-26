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
s 10
+ 11 2
v n1
* 11 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n2
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
s 4
+ 30 2
v n8
s 32
* 33 13
s 34
= 31 35
imp 36 6
all 37
imp 38 6
* 2 35
+ 40 4
= 20 41
imp 42 6
all 43
imp 44 6
imp 45 6
imp 39 46
imp 47 6
s 13
+ 49 2
v n9
= 50 51
imp 52 6
all 53
imp 54 6
s 20
+ 56 2
v n3
s 58
* 59 0
s 60
= 57 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 20
= 4 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
v n16
s 75
+ 76 2
= 77 32
imp 78 6
all 79
imp 80 6
= 2 10
imp 81 82
+ 32 2
= 84 75
imp 85 6
all 86
imp 87 6
v n11
+ 89 58
v n19
= 90 91
s 11
+ 93 2
= 94 15
imp 95 6
all 96
imp 97 6
+ 21 11
= 20 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 98 104
imp 105 6
v n24
= 57 107
imp 108 6
all 109
imp 110 6
* 56 58
s 112
= 50 113
imp 114 6
all 115
imp 116 6
* 2 113
+ 118 13
= 0 119
imp 120 6
all 121
imp 122 6
imp 123 6
imp 117 124
imp 125 6
* 56 13
s 127
+ 128 2
s 56
* 130 58
s 131
= 129 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 127
= 0 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 126 145
imp 111 146
all 147
all 148
v n22
s 150
* 151 13
s 152
= 31 153
imp 154 6
all 155
imp 156 6
* 2 153
+ 158 4
= 20 159
imp 160 6
all 161
imp 162 6
imp 163 6
imp 157 164
imp 165 6
imp 166 6
imp 149 167
imp 168 6
imp 169 6
imp 106 170
imp 171 6
imp 172 6
all 173
imp 174 6
imp 175 6
all 176
imp 177 6
= 57 75
imp 179 6
all 180
imp 181 6
imp 182 146
all 183
all 184
v n14
s 186
* 187 13
s 188
= 3 189
imp 190 6
all 191
imp 192 6
* 2 189
+ 194 0
= 20 195
imp 196 6
all 197
imp 198 6
imp 199 6
imp 193 200
imp 201 6
imp 202 6
imp 185 203
imp 204 6
imp 205 6
imp 106 206
imp 207 6
imp 208 6
all 209
imp 210 6
imp 211 6
all 212
imp 213 6
= 57 32
imp 215 6
all 216
imp 217 6
imp 218 146
all 219
all 220
+ 59 2
v n6
s 223
* 224 13
s 225
= 222 226
imp 227 6
all 228
imp 229 6
* 2 226
+ 231 58
= 20 232
imp 233 6
all 234
imp 235 6
imp 236 6
imp 230 237
imp 238 6
imp 239 6
imp 221 240
imp 241 6
imp 242 6
imp 106 243
imp 244 6
imp 245 6
all 246
imp 247 6
imp 248 6
all 249
imp 250 6
* 13 2
* 252 0
= 253 20
imp 254 6
imp 251 255
imp 256 6
imp 257 6
imp 214 258
imp 259 6
imp 260 6
imp 178 261
imp 262 6
imp 263 6
imp 92 264
imp 265 6
imp 266 6
all 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 272 6
all 273
imp 274 6
imp 275 6
all 276
imp 277 6
imp 88 278
imp 279 6
imp 83 280
imp 281 6
+ 2 2
= 32 283
imp 284 6
all 285
imp 286 6
= 20 2
imp 287 288
imp 287 6
= 20 10
imp 290 291
imp 292 6
imp 289 293
imp 294 6
imp 295 6
imp 282 296
imp 297 6
imp 298 6
all 299
imp 300 6
v n7
s 302
+ 303 2
v n13
= 304 305
imp 306 6
all 307
imp 308 6
imp 309 82
+ 305 2
= 311 302
imp 312 6
all 313
imp 314 6
+ 75 58
v n10
= 316 317
v n15
= 57 319
imp 320 6
all 321
imp 322 6
imp 323 146
all 324
all 325
s 305
* 327 13
s 328
= 31 329
imp 330 6
all 331
imp 332 6
* 2 329
+ 334 4
= 20 335
imp 336 6
all 337
imp 338 6
imp 339 6
imp 333 340
imp 341 6
imp 342 6
imp 326 343
imp 344 6
imp 345 6
imp 106 346
imp 347 6
imp 348 6
all 349
imp 350 6
imp 351 6
all 352
imp 353 6
v n21
= 57 355
imp 356 6
all 357
imp 358 6
imp 359 146
all 360
all 361
s 91
* 363 13
s 364
= 3 365
imp 366 6
all 367
imp 368 6
* 2 365
+ 370 0
= 20 371
imp 372 6
all 373
imp 374 6
imp 375 6
imp 369 376
imp 377 6
imp 378 6
imp 362 379
imp 380 6
imp 381 6
imp 106 382
imp 383 6
imp 384 6
all 385
imp 386 6
imp 387 6
all 388
imp 389 6
imp 390 258
imp 391 6
imp 392 6
imp 354 393
imp 394 6
imp 395 6
imp 318 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 315 410
imp 411 6
imp 310 412
imp 413 6
= 58 252
imp 415 6
imp 414 416
imp 417 6
imp 418 6
imp 301 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
s 89
* 428 186
s 429
= 50 430
imp 431 6
all 432
imp 433 6
* 2 430
+ 435 13
= 319 436
imp 437 6
all 438
imp 439 6
imp 440 6
imp 434 441
imp 442 6
= 20 252
imp 444 6
imp 443 445
imp 446 6
imp 447 6
imp 427 448
imp 449 6
imp 450 6
all 451
imp 452 6
imp 453 6
all 454
imp 455 6
+ 20 13
s 457
+ 458 2
s 59
* 460 0
s 461
= 459 462
imp 463 6
all 464
imp 465 6
* 2 462
+ 467 457
= 4 468
imp 469 6
all 470
imp 471 6
imp 472 6
imp 466 473
imp 474 6
imp 475 6
imp 456 476
imp 477 6
imp 478 6
imp 74 479
imp 480 6
imp 481 6
all 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 55 487
all 488
imp 489 6
imp 48 490
imp 491 6
imp 492 6
imp 29 493
imp 494 6
imp 495 6
all 496
imp 497 6
imp 498 6
all 499
imp 500 6
= 3 35
imp 502 6
all 503
imp 504 6
+ 40 0
= 20 506
imp 507 6
all 508
imp 509 6
imp 510 6
imp 505 511
imp 512 6
imp 290 288
imp 287 291
imp 515 6
imp 514 516
imp 517 6
imp 518 6
imp 282 519
imp 520 6
imp 521 6
all 522
imp 523 6
imp 524 419
imp 525 6
imp 526 6
all 527
imp 528 6
imp 529 6
all 530
imp 531 6
imp 532 448
imp 533 6
imp 534 6
all 535
imp 536 6
imp 537 6
all 538
imp 539 6
imp 540 476
imp 541 6
imp 542 6
imp 74 543
imp 544 6
imp 545 6
all 546
imp 547 6
imp 548 6
all 549
imp 550 6
imp 55 551
all 552
imp 553 6
imp 513 554
imp 555 6
imp 556 6
imp 29 557
imp 558 6
imp 559 6
all 560
imp 561 6
imp 562 6
all 563
imp 564 6
* 224 51
s 566
= 57 567
imp 568 6
all 569
imp 570 6
* 2 567
+ 572 20
= 317 573
imp 574 6
all 575
imp 576 6
imp 577 6
imp 571 578
imp 579 6
+ 33 2
= 581 223
imp 582 6
all 583
imp 584 6
imp 585 82
+ 223 2
= 587 32
imp 588 6
all 589
imp 590 6
+ 51 58
= 592 89
= 31 189
imp 594 6
all 595
imp 596 6
+ 194 4
= 20 598
imp 599 6
all 600
imp 601 6
imp 602 6
imp 597 603
imp 604 6
imp 605 6
imp 185 606
imp 607 6
imp 608 6
imp 106 609
imp 610 6
imp 611 6
all 612
imp 613 6
imp 614 6
all 615
imp 616 6
= 57 186
imp 618 6
all 619
imp 620 6
imp 621 146
all 622
all 623
v n12
s 625
* 626 13
s 627
= 3 628
imp 629 6
all 630
imp 631 6
* 2 628
+ 633 0
= 20 634
imp 635 6
all 636
imp 637 6
imp 638 6
imp 632 639
imp 640 6
imp 641 6
imp 624 642
imp 643 6
imp 644 6
imp 106 645
imp 646 6
imp 647 6
all 648
imp 649 6
imp 650 6
all 651
imp 652 6
imp 653 258
imp 654 6
imp 655 6
imp 617 656
imp 657 6
imp 658 6
imp 593 659
imp 660 6
imp 661 6
all 662
imp 663 6
imp 664 6
all 665
imp 666 6
imp 667 6
all 668
imp 669 6
imp 670 6
all 671
imp 672 6
imp 591 673
imp 674 6
imp 586 675
imp 676 6
imp 677 445
imp 678 6
imp 679 6
imp 580 680
imp 681 6
imp 682 6
all 683
imp 684 6
imp 685 6
all 686
imp 687 6
+ 20 2
= 689 13
imp 688 690
imp 565 691
imp 501 692
imp 9 693
all 694
all 695
all 696
all 697
= 31 226
imp 699 6
all 700
imp 701 6
+ 231 4
= 20 703
imp 704 6
all 705
imp 706 6
imp 707 6
imp 702 708
imp 709 6
= 50 302
imp 711 6
all 712
imp 713 6
= 222 628
imp 715 6
all 716
imp 717 6
+ 633 58
= 20 719
imp 720 6
all 721
imp 722 6
imp 723 6
imp 718 724
imp 725 6
= 50 305
imp 727 6
all 728
imp 729 6
v n20
s 731
+ 732 2
= 733 32
imp 734 6
all 735
imp 736 6
imp 737 82
= 84 731
imp 739 6
all 740
imp 741 6
v n23
= 90 743
v n28
= 57 745
imp 746 6
all 747
imp 748 6
imp 749 146
all 750
all 751
v n26
s 753
* 754 13
s 755
= 31 756
imp 757 6
all 758
imp 759 6
* 2 756
+ 761 4
= 20 762
imp 763 6
all 764
imp 765 6
imp 766 6
imp 760 767
imp 768 6
imp 769 6
imp 752 770
imp 771 6
imp 772 6
imp 106 773
imp 774 6
imp 775 6
all 776
imp 777 6
imp 778 6
all 779
imp 780 6
imp 781 261
imp 782 6
imp 783 6
imp 744 784
imp 785 6
imp 786 6
all 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
imp 795 6
all 796
imp 797 6
imp 742 798
imp 799 6
imp 738 800
imp 801 6
imp 802 296
imp 803 6
imp 804 6
all 805
imp 806 6
= 304 625
imp 808 6
all 809
imp 810 6
imp 811 82
+ 625 2
= 813 302
imp 814 6
all 815
imp 816 6
+ 319 58
= 818 317
= 57 731
imp 820 6
all 821
imp 822 6
imp 823 146
all 824
all 825
v n18
s 827
* 828 13
s 829
= 3 830
imp 831 6
all 832
imp 833 6
* 2 830
+ 835 0
= 20 836
imp 837 6
all 838
imp 839 6
imp 840 6
imp 834 841
imp 842 6
imp 843 6
imp 826 844
imp 845 6
imp 846 6
imp 106 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 855 258
imp 856 6
imp 857 6
imp 354 858
imp 859 6
imp 860 6
imp 819 861
imp 862 6
imp 863 6
all 864
imp 865 6
imp 866 6
all 867
imp 868 6
imp 869 6
all 870
imp 871 6
imp 872 6
all 873
imp 874 6
imp 817 875
imp 876 6
imp 812 877
imp 878 6
imp 879 416
imp 880 6
imp 881 6
imp 807 882
imp 883 6
imp 884 6
all 885
imp 886 6
imp 887 6
all 888
imp 889 6
s 317
* 891 827
s 892
= 50 893
imp 894 6
all 895
imp 896 6
* 2 893
+ 898 13
= 91 899
imp 900 6
all 901
imp 902 6
imp 903 6
imp 897 904
imp 905 6
imp 906 445
imp 907 6
imp 908 6
imp 890 909
imp 910 6
imp 911 6
all 912
imp 913 6
imp 914 6
all 915
imp 916 6
imp 917 476
imp 918 6
imp 919 6
imp 74 920
imp 921 6
imp 922 6
all 923
imp 924 6
imp 925 6
all 926
imp 927 6
imp 730 928
all 929
imp 930 6
imp 726 931
imp 932 6
imp 933 6
imp 29 934
imp 935 6
imp 936 6
all 937
imp 938 6
imp 939 6
all 940
imp 941 6
imp 942 476
imp 943 6
imp 944 6
imp 74 945
imp 946 6
imp 947 6
all 948
imp 949 6
imp 950 6
all 951
imp 952 6
imp 714 953
all 954
imp 955 6
imp 710 956
imp 957 6
imp 958 6
imp 29 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
= 3 226
imp 968 6
all 969
imp 970 6
+ 231 0
= 20 972
imp 973 6
all 974
imp 975 6
imp 976 6
imp 971 977
imp 978 6
imp 802 519
imp 980 6
imp 981 6
all 982
imp 983 6
imp 984 882
imp 985 6
imp 986 6
all 987
imp 988 6
imp 989 6
all 990
imp 991 6
imp 992 909
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
imp 1000 476
imp 1001 6
imp 1002 6
imp 74 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
imp 730 1011
all 1012
imp 1013 6
imp 726 1014
imp 1015 6
imp 1016 6
imp 29 1017
imp 1018 6
imp 1019 6
all 1020
imp 1021 6
imp 1022 6
all 1023
imp 1024 6
imp 1025 476
imp 1026 6
imp 1027 6
imp 74 1028
imp 1029 6
imp 1030 6
all 1031
imp 1032 6
imp 1033 6
all 1034
imp 1035 6
imp 714 1036
all 1037
imp 1038 6
imp 979 1039
imp 1040 6
imp 1041 6
imp 29 1042
imp 1043 6
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
all 1048
imp 1049 6
* 30 305
s 1051
= 57 1052
imp 1053 6
all 1054
imp 1055 6
* 2 1052
+ 1057 20
= 186 1058
imp 1059 6
all 1060
imp 1061 6
imp 1062 6
imp 1056 1063
imp 1064 6
+ 626 2
= 1066 4
imp 1067 6
all 1068
imp 1069 6
imp 1070 82
+ 4 2
= 1072 625
imp 1073 6
all 1074
imp 1075 6
+ 32 58
= 1077 319
= 31 830
imp 1079 6
all 1080
imp 1081 6
+ 835 4
= 20 1083
imp 1084 6
all 1085
imp 1086 6
imp 1087 6
imp 1082 1088
imp 1089 6
imp 1090 6
imp 826 1091
imp 1092 6
imp 1093 6
imp 106 1094
imp 1095 6
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
all 1100
imp 1101 6
= 57 305
imp 1103 6
all 1104
imp 1105 6
imp 1106 146
all 1107
all 1108
* 428 13
s 1110
= 3 1111
imp 1112 6
all 1113
imp 1114 6
* 2 1111
+ 1116 0
= 20 1117
imp 1118 6
all 1119
imp 1120 6
imp 1121 6
imp 1115 1122
imp 1123 6
imp 1124 6
imp 1109 1125
imp 1126 6
imp 1127 6
imp 106 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 258
imp 1137 6
imp 1138 6
imp 1102 1139
imp 1140 6
imp 1141 6
imp 1078 1142
imp 1143 6
imp 1144 6
all 1145
imp 1146 6
imp 1147 6
all 1148
imp 1149 6
imp 1150 6
all 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1076 1156
imp 1157 6
imp 1071 1158
imp 1159 6
imp 1160 445
imp 1161 6
imp 1162 6
imp 1065 1163
imp 1164 6
imp 1165 6
all 1166
imp 1167 6
imp 1168 6
all 1169
imp 1170 6
imp 1171 476
imp 1172 6
imp 1173 6
imp 74 1174
imp 1175 6
imp 1176 6
all 1177
imp 1178 6
imp 1179 6
all 1180
imp 1181 6
imp 714 1182
all 1183
imp 1184 6
imp 239 1185
imp 1186 6
imp 1187 6
imp 29 1188
imp 1189 6
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
all 1194
imp 1195 6
imp 1196 690
imp 1050 1197
imp 967 1198
all 1199
all 1200
all 1201
imp 698 1202
all 1203
all 1204
all 1205
all 1206"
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
= 7 17
imp 191 76
all 192
imp 193 76
imp 170 194
all 195
all 196
s 114
+ 198 1
v n5
s 200
= 199 201
imp 202 76
all 203
imp 204 76
* 198 5
+ 206 99
= 207 200
* 198 1
+ 209 17
= 210 200
imp 211 174
imp 208 212
imp 205 213
all 214
all 215
all 216
all 217
all 218
all 219
s 99
= 147 221
imp 222 76
all 223
imp 224 76
* 221 1
+ 226 17
= 227 114
imp 228 76
all 229
imp 230 76
imp 231 76
imp 225 232
imp 233 76
= 7 221
imp 235 76
all 236
imp 237 76
+ 226 5
= 239 114
imp 240 76
all 241
imp 242 76
imp 243 76
imp 238 244
imp 245 76
imp 246 91
imp 234 247
all 248
all 249
all 250
all 251
* 146 99
s 253
= 7 254
imp 255 76
all 256
imp 257 76
* 1 254
+ 259 5
= 114 260
imp 261 76
all 262
imp 263 76
imp 264 76
imp 258 265
imp 266 76
* 254 1
+ 268 5
= 269 114
imp 270 76
all 271
imp 272 76
imp 273 76
imp 258 274
imp 275 76
imp 267 276
all 277
all 278
all 279
all 280
* 221 114
s 282
= 147 283
imp 284 76
all 285
imp 286 76
* 1 283
+ 288 17
= 200 289
imp 290 76
all 291
imp 292 76
imp 293 76
imp 287 294
imp 295 76
= 7 283
imp 297 76
all 298
imp 299 76
+ 288 5
= 200 301
imp 302 76
all 303
imp 304 76
imp 305 76
imp 300 306
imp 307 76
imp 308 91
imp 296 309
all 310
all 311
all 312
all 313
all 314
s 0
+ 316 1
* 316 5
s 318
= 317 319
imp 320 76
all 321
imp 322 76
* 1 319
+ 324 0
= 17 325
imp 326 76
all 327
imp 328 76
imp 329 76
imp 323 330
imp 331 76
+ 221 1
= 333 319
imp 334 76
all 335
imp 336 76
+ 324 99
= 17 338
imp 339 76
all 340
imp 341 76
imp 342 76
imp 337 343
imp 344 76
= 7 0
imp 346 76
all 347
imp 348 76
v n9
s 350
* 351 5
s 352
= 333 353
imp 354 76
all 355
imp 356 76
* 1 353
+ 358 99
= 17 359
imp 360 76
all 361
imp 362 76
imp 363 76
imp 357 364
imp 365 76
v n10
= 7 367
imp 368 76
all 369
imp 370 76
v n18
s 372
+ 373 1
v n8
= 374 375
imp 376 76
all 377
imp 378 76
imp 379 161
+ 375 1
= 381 372
imp 382 76
all 383
imp 384 76
v n11
+ 386 99
v n21
= 387 388
s 316
+ 390 1
= 391 319
imp 392 76
all 393
imp 394 76
+ 324 316
= 17 396
imp 397 76
all 398
imp 399 76
imp 400 76
imp 395 401
imp 402 76
v n26
= 147 404
imp 405 76
all 406
imp 407 76
* 146 5
s 409
+ 410 1
s 146
* 412 99
s 413
= 411 414
imp 415 76
all 416
imp 417 76
* 1 414
+ 419 409
= 114 420
imp 421 76
all 422
imp 423 76
imp 424 76
imp 418 425
imp 426 76
imp 267 427
imp 408 428
all 429
all 430
+ 201 1
v n24
s 433
* 434 5
s 435
= 432 436
imp 437 76
all 438
imp 439 76
* 1 436
+ 441 200
= 17 442
imp 443 76
all 444
imp 445 76
imp 446 76
imp 440 447
imp 448 76
imp 449 76
imp 431 450
imp 451 76
imp 452 76
imp 403 453
imp 454 76
imp 455 76
all 456
imp 457 76
imp 458 76
all 459
imp 460 76
v n16
= 147 462
imp 463 76
all 464
imp 465 76
imp 466 428
all 467
all 468
v n14
s 470
* 471 5
s 472
= 199 473
imp 474 76
all 475
imp 476 76
* 1 473
+ 478 114
= 17 479
imp 480 76
all 481
imp 482 76
imp 483 76
imp 477 484
imp 485 76
imp 486 76
imp 469 487
imp 488 76
imp 489 76
imp 403 490
imp 491 76
imp 492 76
all 493
imp 494 76
imp 495 76
all 496
imp 497 76
= 147 375
imp 499 76
all 500
imp 501 76
imp 502 428
all 503
all 504
v n6
s 506
* 507 5
s 508
= 333 509
imp 510 76
all 511
imp 512 76
* 1 509
+ 514 99
= 17 515
imp 516 76
all 517
imp 518 76
imp 519 76
imp 513 520
imp 521 76
imp 522 76
imp 505 523
imp 524 76
imp 525 76
imp 403 526
imp 527 76
imp 528 76
all 529
imp 530 76
imp 531 76
all 532
imp 533 76
* 52 114
= 535 17
imp 536 76
imp 534 537
imp 538 76
imp 539 76
imp 498 540
imp 541 76
imp 542 76
imp 461 543
imp 544 76
imp 545 76
imp 389 546
imp 547 76
imp 548 76
all 549
imp 550 76
imp 551 76
all 552
imp 553 76
imp 554 76
all 555
imp 556 76
imp 557 76
all 558
imp 559 76
imp 385 560
imp 561 76
imp 380 562
imp 563 76
+ 1 1
= 375 565
imp 566 76
all 567
imp 568 76
= 17 1
imp 569 570
imp 569 76
= 17 0
imp 572 573
imp 574 76
imp 571 575
imp 576 76
imp 577 76
imp 564 578
imp 579 76
imp 580 76
all 581
imp 582 76
v n7
s 584
+ 585 1
v n12
= 586 587
imp 588 76
all 589
imp 590 76
imp 591 161
+ 587 1
= 593 584
imp 594 76
all 595
imp 596 76
v n15
+ 598 99
= 599 367
= 147 598
imp 601 76
all 602
imp 603 76
imp 604 428
all 605
all 606
v n13
s 608
* 609 5
s 610
= 432 611
imp 612 76
all 613
imp 614 76
* 1 611
+ 616 200
= 17 617
imp 618 76
all 619
imp 620 76
imp 621 76
imp 615 622
imp 623 76
imp 624 76
imp 607 625
imp 626 76
imp 627 76
imp 403 628
imp 629 76
imp 630 76
all 631
imp 632 76
imp 633 76
all 634
imp 635 76
v n20
= 147 637
imp 638 76
all 639
imp 640 76
imp 641 428
all 642
all 643
* 373 5
s 645
= 199 646
imp 647 76
all 648
imp 649 76
* 1 646
+ 651 114
= 17 652
imp 653 76
all 654
imp 655 76
imp 656 76
imp 650 657
imp 658 76
imp 659 76
imp 644 660
imp 661 76
imp 662 76
imp 403 663
imp 664 76
imp 665 76
all 666
imp 667 76
imp 668 76
all 669
imp 670 76
imp 671 540
imp 672 76
imp 673 76
imp 636 674
imp 675 76
imp 676 76
imp 600 677
imp 678 76
imp 679 76
all 680
imp 681 76
imp 682 76
all 683
imp 684 76
imp 685 76
all 686
imp 687 76
imp 688 76
all 689
imp 690 76
imp 597 691
imp 692 76
imp 592 693
imp 694 76
= 99 52
imp 696 76
imp 695 697
imp 698 76
imp 699 76
imp 583 700
imp 701 76
imp 702 76
all 703
imp 704 76
imp 705 76
all 706
imp 707 76
s 367
* 709 462
s 710
= 7 711
imp 712 76
all 713
imp 714 76
v n17
* 1 711
+ 717 5
= 716 718
imp 719 76
all 720
imp 721 76
imp 722 76
imp 715 723
imp 724 76
= 17 52
imp 726 76
imp 725 727
imp 728 76
imp 729 76
imp 708 730
imp 731 76
imp 732 76
all 733
imp 734 76
imp 735 76
all 736
imp 737 76
s 18
+ 739 1
s 221
* 741 114
s 742
= 740 743
imp 744 76
all 745
imp 746 76
* 1 743
+ 748 18
= 200 749
imp 750 76
all 751
imp 752 76
imp 753 76
imp 747 754
imp 755 76
imp 756 76
imp 738 757
imp 758 76
imp 759 76
imp 296 760
imp 761 76
imp 762 76
all 763
imp 764 76
imp 765 76
all 766
imp 767 76
imp 371 768
all 769
imp 770 76
imp 366 771
imp 772 76
imp 773 76
imp 332 774
imp 775 76
imp 776 76
all 777
imp 778 76
imp 779 76
all 780
imp 781 76
imp 782 757
imp 783 76
imp 784 76
imp 296 785
imp 786 76
imp 787 76
all 788
imp 789 76
imp 790 76
all 791
imp 792 76
imp 349 793
all 794
imp 795 76
imp 345 796
imp 797 76
imp 798 76
imp 332 799
imp 800 76
imp 801 76
all 802
imp 803 76
imp 804 76
all 805
imp 806 76
imp 807 161
all 808
all 809
all 810
all 811
all 812
imp 572 570
imp 569 573
imp 815 76
imp 814 816
imp 817 76
imp 818 76
imp 564 819
imp 820 76
imp 821 76
all 822
imp 823 76
imp 824 700
imp 825 76
imp 826 76
all 827
imp 828 76
imp 829 76
all 830
imp 831 76
imp 832 730
imp 833 76
imp 834 76
all 835
imp 836 76
imp 837 76
all 838
imp 839 76
imp 840 757
imp 841 76
imp 842 76
imp 296 843
imp 844 76
imp 845 76
all 846
imp 847 76
imp 848 76
all 849
imp 850 76
imp 371 851
all 852
imp 853 76
imp 366 854
imp 855 76
imp 856 76
imp 332 857
imp 858 76
imp 859 76
all 860
imp 861 76
imp 862 76
all 863
imp 864 76
imp 865 757
imp 866 76
imp 867 76
imp 296 868
imp 869 76
imp 870 76
all 871
imp 872 76
imp 873 76
all 874
imp 875 76
imp 349 876
all 877
imp 878 76
imp 345 879
imp 880 76
imp 881 76
imp 332 882
imp 883 76
imp 884 76
all 885
imp 886 76
imp 887 76
all 888
imp 889 76
imp 890 161
all 891
all 892
all 893
all 894
all 895
* 201 367
s 897
= 147 898
imp 899 76
all 900
imp 901 76
* 1 898
+ 903 17
= 386 904
imp 905 76
all 906
imp 907 76
imp 908 76
imp 902 909
imp 910 76
+ 351 1
= 912 200
imp 913 76
all 914
imp 915 76
imp 916 161
+ 200 1
= 918 350
imp 919 76
all 920
imp 921 76
+ 375 99
= 923 587
= 147 716
imp 925 76
all 926
imp 927 76
imp 928 428
all 929
all 930
s 598
* 932 5
s 933
= 432 934
imp 935 76
all 936
imp 937 76
* 1 934
+ 939 200
= 17 940
imp 941 76
all 942
imp 943 76
imp 944 76
imp 938 945
imp 946 76
imp 947 76
imp 931 948
imp 949 76
imp 950 76
imp 403 951
imp 952 76
imp 953 76
all 954
imp 955 76
imp 956 76
all 957
imp 958 76
= 147 608
imp 960 76
all 961
imp 962 76
imp 963 428
all 964
all 965
s 386
* 967 5
s 968
= 199 969
imp 970 76
all 971
imp 972 76
* 1 969
+ 974 114
= 17 975
imp 976 76
all 977
imp 978 76
imp 979 76
imp 973 980
imp 981 76
imp 982 76
imp 966 983
imp 984 76
imp 985 76
imp 403 986
imp 987 76
imp 988 76
all 989
imp 990 76
imp 991 76
all 992
imp 993 76
imp 994 540
imp 995 76
imp 996 76
imp 959 997
imp 998 76
imp 999 76
imp 924 1000
imp 1001 76
imp 1002 76
all 1003
imp 1004 76
imp 1005 76
all 1006
imp 1007 76
imp 1008 76
all 1009
imp 1010 76
imp 1011 76
all 1012
imp 1013 76
imp 922 1014
imp 1015 76
imp 917 1016
imp 1017 76
imp 1018 727
imp 1019 76
imp 1020 76
imp 911 1021
imp 1022 76
imp 1023 76
all 1024
imp 1025 76
imp 1026 76
all 1027
imp 1028 76
imp 1029 757
imp 1030 76
imp 1031 76
imp 296 1032
imp 1033 76
imp 1034 76
all 1035
imp 1036 76
imp 1037 76
all 1038
imp 1039 76
imp 349 1040
all 1041
imp 1042 76
imp 345 1043
imp 1044 76
imp 1045 76
imp 332 1046
imp 1047 76
imp 1048 76
all 1049
imp 1050 76
imp 1051 76
all 1052
imp 1053 76
imp 1054 161
all 1055
all 1056
all 1057
all 1058
s 198
* 1060 5
s 1061
= 333 1062
imp 1063 76
all 1064
imp 1065 76
* 1 1062
+ 1067 99
= 17 1068
imp 1069 76
all 1070
imp 1071 76
imp 1072 76
imp 1066 1073
imp 1074 76
= 7 201
imp 1076 76
all 1077
imp 1078 76
* 709 5
s 1080
= 333 1081
imp 1082 76
all 1083
imp 1084 76
* 1 1081
+ 1086 99
= 17 1087
imp 1088 76
all 1089
imp 1090 76
imp 1091 76
imp 1085 1092
imp 1093 76
= 7 386
imp 1095 76
all 1096
imp 1097 76
v n19
s 1099
+ 1100 1
= 1101 375
imp 1102 76
all 1103
imp 1104 76
imp 1105 161
= 381 1099
imp 1107 76
all 1108
imp 1109 76
v n22
= 387 1111
v n27
= 147 1113
imp 1114 76
all 1115
imp 1116 76
imp 1117 428
all 1118
all 1119
v n25
s 1121
* 1122 5
s 1123
= 432 1124
imp 1125 76
all 1126
imp 1127 76
* 1 1124
+ 1129 200
= 17 1130
imp 1131 76
all 1132
imp 1133 76
imp 1134 76
imp 1128 1135
imp 1136 76
imp 1137 76
imp 1120 1138
imp 1139 76
imp 1140 76
imp 403 1141
imp 1142 76
imp 1143 76
all 1144
imp 1145 76
imp 1146 76
all 1147
imp 1148 76
imp 1149 543
imp 1150 76
imp 1151 76
imp 1112 1152
imp 1153 76
imp 1154 76
all 1155
imp 1156 76
imp 1157 76
all 1158
imp 1159 76
imp 1160 76
all 1161
imp 1162 76
imp 1163 76
all 1164
imp 1165 76
imp 1110 1166
imp 1167 76
imp 1106 1168
imp 1169 76
imp 1170 578
imp 1171 76
imp 1172 76
all 1173
imp 1174 76
imp 1175 700
imp 1176 76
imp 1177 76
all 1178
imp 1179 76
imp 1180 76
all 1181
imp 1182 76
* 709 716
s 1184
= 7 1185
imp 1186 76
all 1187
imp 1188 76
* 1 1185
+ 1190 5
= 372 1191
imp 1192 76
all 1193
imp 1194 76
imp 1195 76
imp 1189 1196
imp 1197 76
imp 1198 727
imp 1199 76
imp 1200 76
imp 1183 1201
imp 1202 76
imp 1203 76
all 1204
imp 1205 76
imp 1206 76
all 1207
imp 1208 76
imp 1209 757
imp 1210 76
imp 1211 76
imp 296 1212
imp 1213 76
imp 1214 76
all 1215
imp 1216 76
imp 1217 76
all 1218
imp 1219 76
imp 1098 1220
all 1221
imp 1222 76
imp 1094 1223
imp 1224 76
imp 1225 76
imp 332 1226
imp 1227 76
imp 1228 76
all 1229
imp 1230 76
imp 1231 76
all 1232
imp 1233 76
imp 1234 757
imp 1235 76
imp 1236 76
imp 296 1237
imp 1238 76
imp 1239 76
all 1240
imp 1241 76
imp 1242 76
all 1243
imp 1244 76
imp 1079 1245
all 1246
imp 1247 76
imp 1075 1248
imp 1249 76
imp 1250 76
imp 332 1251
imp 1252 76
imp 1253 76
all 1254
imp 1255 76
imp 1256 76
all 1257
imp 1258 76
= 199 509
imp 1260 76
all 1261
imp 1262 76
+ 514 114
= 17 1264
imp 1265 76
all 1266
imp 1267 76
imp 1268 76
imp 1263 1269
imp 1270 76
= 7 584
imp 1272 76
all 1273
imp 1274 76
s 587
* 1276 5
s 1277
= 333 1278
imp 1279 76
all 1280
imp 1281 76
* 1 1278
+ 1283 99
= 17 1284
imp 1285 76
all 1286
imp 1287 76
imp 1288 76
imp 1282 1289
imp 1290 76
= 7 608
imp 1292 76
all 1293
imp 1294 76
s 388
+ 1296 1
= 1297 375
imp 1298 76
all 1299
imp 1300 76
imp 1301 161
= 381 388
imp 1303 76
all 1304
imp 1305 76
= 387 433
v n29
= 147 1308
imp 1309 76
all 1310
imp 1311 76
imp 1312 428
all 1313
all 1314
s 1113
* 1316 5
s 1317
= 432 1318
imp 1319 76
all 1320
imp 1321 76
* 1 1318
+ 1323 200
= 17 1324
imp 1325 76
all 1326
imp 1327 76
imp 1328 76
imp 1322 1329
imp 1330 76
imp 1331 76
imp 1315 1332
imp 1333 76
imp 1334 76
imp 403 1335
imp 1336 76
imp 1337 76
all 1338
imp 1339 76
imp 1340 76
all 1341
imp 1342 76
imp 1343 543
imp 1344 76
imp 1345 76
imp 1307 1346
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
imp 1306 1360
imp 1361 76
imp 1302 1362
imp 1363 76
imp 1364 578
imp 1365 76
imp 1366 76
all 1367
imp 1368 76
imp 1369 700
imp 1370 76
imp 1371 76
all 1372
imp 1373 76
imp 1374 76
all 1375
imp 1376 76
* 709 1099
s 1378
= 7 1379
imp 1380 76
all 1381
imp 1382 76
* 1 1379
+ 1384 5
= 637 1385
imp 1386 76
all 1387
imp 1388 76
imp 1389 76
imp 1383 1390
imp 1391 76
imp 1392 727
imp 1393 76
imp 1394 76
imp 1377 1395
imp 1396 76
imp 1397 76
all 1398
imp 1399 76
imp 1400 76
all 1401
imp 1402 76
imp 1403 757
imp 1404 76
imp 1405 76
imp 296 1406
imp 1407 76
imp 1408 76
all 1409
imp 1410 76
imp 1411 76
all 1412
imp 1413 76
imp 1295 1414
all 1415
imp 1416 76
imp 1291 1417
imp 1418 76
imp 1419 76
imp 332 1420
imp 1421 76
imp 1422 76
all 1423
imp 1424 76
imp 1425 76
all 1426
imp 1427 76
imp 1428 757
imp 1429 76
imp 1430 76
imp 296 1431
imp 1432 76
imp 1433 76
all 1434
imp 1435 76
imp 1436 76
all 1437
imp 1438 76
imp 1275 1439
all 1440
imp 1441 76
imp 1271 1442
imp 1443 76
imp 1444 76
imp 332 1445
imp 1446 76
imp 1447 76
all 1448
imp 1449 76
imp 1450 76
all 1451
imp 1452 76
* 585 5
s 1454
= 333 1455
imp 1456 76
all 1457
imp 1458 76
* 1 1455
+ 1460 99
= 17 1461
imp 1462 76
all 1463
imp 1464 76
imp 1465 76
imp 1459 1466
imp 1467 76
= 7 375
imp 1469 76
all 1470
imp 1471 76
s 462
+ 1473 1
= 1474 375
imp 1475 76
all 1476
imp 1477 76
imp 1478 161
= 381 462
imp 1480 76
all 1481
imp 1482 76
= 387 1099
= 147 433
imp 1485 76
all 1486
imp 1487 76
imp 1488 428
all 1489
all 1490
s 1111
* 1492 5
s 1493
= 432 1494
imp 1495 76
all 1496
imp 1497 76
* 1 1494
+ 1499 200
= 17 1500
imp 1501 76
all 1502
imp 1503 76
imp 1504 76
imp 1498 1505
imp 1506 76
imp 1507 76
imp 1491 1508
imp 1509 76
imp 1510 76
imp 403 1511
imp 1512 76
imp 1513 76
all 1514
imp 1515 76
imp 1516 76
all 1517
imp 1518 76
imp 1519 543
imp 1520 76
imp 1521 76
imp 1484 1522
imp 1523 76
imp 1524 76
all 1525
imp 1526 76
imp 1527 76
all 1528
imp 1529 76
imp 1530 76
all 1531
imp 1532 76
imp 1533 76
all 1534
imp 1535 76
imp 1483 1536
imp 1537 76
imp 1479 1538
imp 1539 76
imp 1540 578
imp 1541 76
imp 1542 76
all 1543
imp 1544 76
= 586 608
imp 1546 76
all 1547
imp 1548 76
imp 1549 161
+ 608 1
= 1551 584
imp 1552 76
all 1553
imp 1554 76
+ 462 99
= 1556 367
= 147 388
imp 1558 76
all 1559
imp 1560 76
imp 1561 428
all 1562
all 1563
* 1100 5
s 1565
= 199 1566
imp 1567 76
all 1568
imp 1569 76
* 1 1566
+ 1571 114
= 17 1572
imp 1573 76
all 1574
imp 1575 76
imp 1576 76
imp 1570 1577
imp 1578 76
imp 1579 76
imp 1564 1580
imp 1581 76
imp 1582 76
imp 403 1583
imp 1584 76
imp 1585 76
all 1586
imp 1587 76
imp 1588 76
all 1589
imp 1590 76
imp 1591 540
imp 1592 76
imp 1593 76
imp 636 1594
imp 1595 76
imp 1596 76
imp 1557 1597
imp 1598 76
imp 1599 76
all 1600
imp 1601 76
imp 1602 76
all 1603
imp 1604 76
imp 1605 76
all 1606
imp 1607 76
imp 1608 76
all 1609
imp 1610 76
imp 1555 1611
imp 1612 76
imp 1550 1613
imp 1614 76
imp 1615 697
imp 1616 76
imp 1617 76
imp 1545 1618
imp 1619 76
imp 1620 76
all 1621
imp 1622 76
imp 1623 76
all 1624
imp 1625 76
* 967 470
s 1627
= 7 1628
imp 1629 76
all 1630
imp 1631 76
* 1 1628
+ 1633 5
= 598 1634
imp 1635 76
all 1636
imp 1637 76
imp 1638 76
imp 1632 1639
imp 1640 76
imp 1641 727
imp 1642 76
imp 1643 76
imp 1626 1644
imp 1645 76
imp 1646 76
all 1647
imp 1648 76
imp 1649 76
all 1650
imp 1651 76
imp 1652 757
imp 1653 76
imp 1654 76
imp 296 1655
imp 1656 76
imp 1657 76
all 1658
imp 1659 76
imp 1660 76
all 1661
imp 1662 76
imp 1472 1663
all 1664
imp 1665 76
imp 1468 1666
imp 1667 76
imp 1668 76
imp 332 1669
imp 1670 76
imp 1671 76
all 1672
imp 1673 76
imp 1674 76
all 1675
imp 1676 76
= 17 8
imp 1678 76
imp 1677 1679
imp 1680 76
imp 1681 76
imp 1453 1682
imp 1683 76
imp 1684 76
all 1685
imp 1686 76
imp 1687 76
all 1688
imp 1689 76
imp 1259 1690
all 1691
all 1692
all 1693
all 1694
all 1695
all 1696
imp 1170 819
imp 1698 76
imp 1699 76
all 1700
imp 1701 76
imp 1702 700
imp 1703 76
imp 1704 76
all 1705
imp 1706 76
imp 1707 76
all 1708
imp 1709 76
imp 1710 1201
imp 1711 76
imp 1712 76
all 1713
imp 1714 76
imp 1715 76
all 1716
imp 1717 76
imp 1718 757
imp 1719 76
imp 1720 76
imp 296 1721
imp 1722 76
imp 1723 76
all 1724
imp 1725 76
imp 1726 76
all 1727
imp 1728 76
imp 1098 1729
all 1730
imp 1731 76
imp 1094 1732
imp 1733 76
imp 1734 76
imp 332 1735
imp 1736 76
imp 1737 76
all 1738
imp 1739 76
imp 1740 76
all 1741
imp 1742 76
imp 1743 757
imp 1744 76
imp 1745 76
imp 296 1746
imp 1747 76
imp 1748 76
all 1749
imp 1750 76
imp 1751 76
all 1752
imp 1753 76
imp 1079 1754
all 1755
imp 1756 76
imp 1075 1757
imp 1758 76
imp 1759 76
imp 332 1760
imp 1761 76
imp 1762 76
all 1763
imp 1764 76
imp 1765 76
all 1766
imp 1767 76
imp 1364 819
imp 1769 76
imp 1770 76
all 1771
imp 1772 76
imp 1773 700
imp 1774 76
imp 1775 76
all 1776
imp 1777 76
imp 1778 76
all 1779
imp 1780 76
imp 1781 1395
imp 1782 76
imp 1783 76
all 1784
imp 1785 76
imp 1786 76
all 1787
imp 1788 76
imp 1789 757
imp 1790 76
imp 1791 76
imp 296 1792
imp 1793 76
imp 1794 76
all 1795
imp 1796 76
imp 1797 76
all 1798
imp 1799 76
imp 1295 1800
all 1801
imp 1802 76
imp 1291 1803
imp 1804 76
imp 1805 76
imp 332 1806
imp 1807 76
imp 1808 76
all 1809
imp 1810 76
imp 1811 76
all 1812
imp 1813 76
imp 1814 757
imp 1815 76
imp 1816 76
imp 296 1817
imp 1818 76
imp 1819 76
all 1820
imp 1821 76
imp 1822 76
all 1823
imp 1824 76
imp 1275 1825
all 1826
imp 1827 76
imp 1271 1828
imp 1829 76
imp 1830 76
imp 332 1831
imp 1832 76
imp 1833 76
all 1834
imp 1835 76
imp 1836 76
all 1837
imp 1838 76
imp 1540 819
imp 1840 76
imp 1841 76
all 1842
imp 1843 76
imp 1844 1618
imp 1845 76
imp 1846 76
all 1847
imp 1848 76
imp 1849 76
all 1850
imp 1851 76
imp 1852 1644
imp 1853 76
imp 1854 76
all 1855
imp 1856 76
imp 1857 76
all 1858
imp 1859 76
imp 1860 757
imp 1861 76
imp 1862 76
imp 296 1863
imp 1864 76
imp 1865 76
all 1866
imp 1867 76
imp 1868 76
all 1869
imp 1870 76
imp 1472 1871
all 1872
imp 1873 76
imp 1468 1874
imp 1875 76
imp 1876 76
imp 332 1877
imp 1878 76
imp 1879 76
all 1880
imp 1881 76
imp 1882 76
all 1883
imp 1884 76
imp 1885 1679
imp 1886 76
imp 1887 76
imp 1839 1888
imp 1889 76
imp 1890 76
all 1891
imp 1892 76
imp 1893 76
all 1894
imp 1895 76
imp 1768 1896
all 1897
all 1898
all 1899
all 1900
all 1901
all 1902
* 201 386
s 1904
= 147 1905
imp 1906 76
all 1907
imp 1908 76
* 1 1905
+ 1910 17
= 587 1911
imp 1912 76
all 1913
imp 1914 76
imp 1915 76
imp 1909 1916
imp 1917 76
+ 709 1
= 1919 200
imp 1920 76
all 1921
imp 1922 76
imp 1923 161
= 918 367
imp 1925 76
all 1926
imp 1927 76
= 923 608
= 147 372
imp 1930 76
all 1931
imp 1932 76
imp 1933 428
all 1934
all 1935
* 1473 5
s 1937
= 432 1938
imp 1939 76
all 1940
imp 1941 76
* 1 1938
+ 1943 200
= 17 1944
imp 1945 76
all 1946
imp 1947 76
imp 1948 76
imp 1942 1949
imp 1950 76
imp 1951 76
imp 1936 1952
imp 1953 76
imp 1954 76
imp 403 1955
imp 1956 76
imp 1957 76
all 1958
imp 1959 76
imp 1960 76
all 1961
imp 1962 76
imp 1963 997
imp 1964 76
imp 1965 76
imp 1929 1966
imp 1967 76
imp 1968 76
all 1969
imp 1970 76
imp 1971 76
all 1972
imp 1973 76
imp 1974 76
all 1975
imp 1976 76
imp 1977 76
all 1978
imp 1979 76
imp 1928 1980
imp 1981 76
imp 1924 1982
imp 1983 76
imp 1984 727
imp 1985 76
imp 1986 76
imp 1918 1987
imp 1988 76
imp 1989 76
all 1990
imp 1991 76
imp 1992 76
all 1993
imp 1994 76
imp 1995 757
imp 1996 76
imp 1997 76
imp 296 1998
imp 1999 76
imp 2000 76
all 2001
imp 2002 76
imp 2003 76
all 2004
imp 2005 76
imp 1079 2006
all 2007
imp 2008 76
imp 1075 2009
imp 2010 76
imp 2011 76
imp 332 2012
imp 2013 76
imp 2014 76
all 2015
imp 2016 76
imp 2017 76
all 2018
imp 2019 76
* 201 608
s 2021
= 147 2022
imp 2023 76
all 2024
imp 2025 76
* 1 2022
+ 2027 17
= 470 2028
imp 2029 76
all 2030
imp 2031 76
imp 2032 76
imp 2026 2033
imp 2034 76
+ 1276 1
= 2036 200
imp 2037 76
all 2038
imp 2039 76
imp 2040 161
= 918 587
imp 2042 76
all 2043
imp 2044 76
= 923 598
= 432 646
imp 2047 76
all 2048
imp 2049 76
+ 651 200
= 17 2051
imp 2052 76
all 2053
imp 2054 76
imp 2055 76
imp 2050 2056
imp 2057 76
imp 2058 76
imp 644 2059
imp 2060 76
imp 2061 76
imp 403 2062
imp 2063 76
imp 2064 76
all 2065
imp 2066 76
imp 2067 76
all 2068
imp 2069 76
imp 2070 997
imp 2071 76
imp 2072 76
imp 2046 2073
imp 2074 76
imp 2075 76
all 2076
imp 2077 76
imp 2078 76
all 2079
imp 2080 76
imp 2081 76
all 2082
imp 2083 76
imp 2084 76
all 2085
imp 2086 76
imp 2045 2087
imp 2088 76
imp 2041 2089
imp 2090 76
imp 2091 727
imp 2092 76
imp 2093 76
imp 2035 2094
imp 2095 76
imp 2096 76
all 2097
imp 2098 76
imp 2099 76
all 2100
imp 2101 76
imp 2102 757
imp 2103 76
imp 2104 76
imp 296 2105
imp 2106 76
imp 2107 76
all 2108
imp 2109 76
imp 2110 76
all 2111
imp 2112 76
imp 1275 2113
all 2114
imp 2115 76
imp 1271 2116
imp 2117 76
imp 2118 76
imp 332 2119
imp 2120 76
imp 2121 76
all 2122
imp 2123 76
imp 2124 76
all 2125
imp 2126 76
* 507 375
s 2128
= 147 2129
imp 2130 76
all 2131
imp 2132 76
* 1 2129
+ 2134 17
= 350 2135
imp 2136 76
all 2137
imp 2138 76
imp 2139 76
imp 2133 2140
imp 2141 76
= 586 506
imp 2143 76
all 2144
imp 2145 76
imp 2146 161
+ 506 1
= 2148 584
imp 2149 76
all 2150
imp 2151 76
+ 350 99
= 2153 367
= 147 470
imp 2155 76
all 2156
imp 2157 76
imp 2158 428
all 2159
all 2160
= 199 1278
imp 2162 76
all 2163
imp 2164 76
+ 1283 114
= 17 2166
imp 2167 76
all 2168
imp 2169 76
imp 2170 76
imp 2165 2171
imp 2172 76
imp 2173 76
imp 2161 2174
imp 2175 76
imp 2176 76
imp 403 2177
imp 2178 76
imp 2179 76
all 2180
imp 2181 76
imp 2182 76
all 2183
imp 2184 76
imp 2185 540
imp 2186 76
imp 2187 76
imp 636 2188
imp 2189 76
imp 2190 76
imp 2154 2191
imp 2192 76
imp 2193 76
all 2194
imp 2195 76
imp 2196 76
all 2197
imp 2198 76
imp 2199 76
all 2200
imp 2201 76
imp 2202 76
all 2203
imp 2204 76
imp 2152 2205
imp 2206 76
imp 2147 2207
imp 2208 76
imp 2209 727
imp 2210 76
imp 2211 76
imp 2142 2212
imp 2213 76
imp 2214 76
all 2215
imp 2216 76
imp 2217 76
all 2218
imp 2219 76
imp 2220 1679
imp 2221 76
imp 2222 76
imp 2127 2223
imp 2224 76
imp 2225 76
all 2226
imp 2227 76
imp 2228 76
all 2229
imp 2230 76
imp 2020 2231
all 2232
all 2233
all 2234
all 2235
all 2236
= 199 200
imp 2238 76
all 2239
imp 2240 76
s 375
* 2242 5
s 2243
= 432 2244
imp 2245 76
all 2246
imp 2247 76
* 1 2244
+ 2249 200
= 17 2250
imp 2251 76
all 2252
imp 2253 76
imp 2254 76
imp 2248 2255
imp 2256 76
= 7 350
imp 2258 76
all 2259
imp 2260 76
imp 2261 1663
all 2262
imp 2263 76
imp 2257 2264
imp 2265 76
imp 2266 76
imp 332 2267
imp 2268 76
imp 2269 76
all 2270
imp 2271 76
imp 2272 76
all 2273
imp 2274 76
= 199 2244
imp 2276 76
all 2277
imp 2278 76
+ 2249 114
= 17 2280
imp 2281 76
all 2282
imp 2283 76
imp 2284 76
imp 2279 2285
imp 2286 76
imp 2261 1871
all 2288
imp 2289 76
imp 2287 2290
imp 2291 76
imp 2292 76
imp 332 2293
imp 2294 76
imp 2295 76
all 2296
imp 2297 76
imp 2298 76
all 2299
imp 2300 76
* 507 350
s 2302
= 147 2303
imp 2304 76
all 2305
imp 2306 76
* 1 2303
+ 2308 17
= 367 2309
imp 2310 76
all 2311
imp 2312 76
imp 2313 76
imp 2307 2314
imp 2315 76
+ 2242 1
= 2317 506
imp 2318 76
all 2319
imp 2320 76
imp 2321 161
= 2148 375
imp 2323 76
all 2324
imp 2325 76
= 2153 386
= 432 473
imp 2328 76
all 2329
imp 2330 76
+ 478 200
= 17 2332
imp 2333 76
all 2334
imp 2335 76
imp 2336 76
imp 2331 2337
imp 2338 76
imp 2339 76
imp 469 2340
imp 2341 76
imp 2342 76
imp 403 2343
imp 2344 76
imp 2345 76
all 2346
imp 2347 76
imp 2348 76
all 2349
imp 2350 76
imp 2351 2188
imp 2352 76
imp 2353 76
imp 2327 2354
imp 2355 76
imp 2356 76
all 2357
imp 2358 76
imp 2359 76
all 2360
imp 2361 76
imp 2362 76
all 2363
imp 2364 76
imp 2365 76
all 2366
imp 2367 76
imp 2326 2368
imp 2369 76
imp 2322 2370
imp 2371 76
imp 2372 727
imp 2373 76
imp 2374 76
imp 2316 2375
imp 2376 76
imp 2377 76
all 2378
imp 2379 76
imp 2380 76
all 2381
imp 2382 76
imp 2383 92
imp 2301 2384
imp 2275 2385
imp 2241 2386
all 2387
all 2388
all 2389
all 2390
= 432 509
imp 2392 76
all 2393
imp 2394 76
+ 514 200
= 17 2396
imp 2397 76
all 2398
imp 2399 76
imp 2400 76
imp 2395 2401
imp 2402 76
s 637
+ 2404 1
= 2405 375
imp 2406 76
all 2407
imp 2408 76
imp 2409 161
= 381 637
imp 2411 76
all 2412
imp 2413 76
v n23
= 387 2415
v n28
= 147 2417
imp 2418 76
all 2419
imp 2420 76
imp 2421 428
all 2422
all 2423
s 404
* 2425 5
s 2426
= 432 2427
imp 2428 76
all 2429
imp 2430 76
* 1 2427
+ 2432 200
= 17 2433
imp 2434 76
all 2435
imp 2436 76
imp 2437 76
imp 2431 2438
imp 2439 76
imp 2440 76
imp 2424 2441
imp 2442 76
imp 2443 76
imp 403 2444
imp 2445 76
imp 2446 76
all 2447
imp 2448 76
imp 2449 76
all 2450
imp 2451 76
imp 2452 543
imp 2453 76
imp 2454 76
imp 2416 2455
imp 2456 76
imp 2457 76
all 2458
imp 2459 76
imp 2460 76
all 2461
imp 2462 76
imp 2463 76
all 2464
imp 2465 76
imp 2466 76
all 2467
imp 2468 76
imp 2414 2469
imp 2470 76
imp 2410 2471
imp 2472 76
imp 2473 578
imp 2474 76
imp 2475 76
all 2476
imp 2477 76
imp 2478 700
imp 2479 76
imp 2480 76
all 2481
imp 2482 76
imp 2483 76
all 2484
imp 2485 76
* 709 372
s 2487
= 7 2488
imp 2489 76
all 2490
imp 2491 76
* 1 2488
+ 2493 5
= 1099 2494
imp 2495 76
all 2496
imp 2497 76
imp 2498 76
imp 2492 2499
imp 2500 76
imp 2501 727
imp 2502 76
imp 2503 76
imp 2486 2504
imp 2505 76
imp 2506 76
all 2507
imp 2508 76
imp 2509 76
all 2510
imp 2511 76
imp 2512 757
imp 2513 76
imp 2514 76
imp 296 2515
imp 2516 76
imp 2517 76
all 2518
imp 2519 76
imp 2520 76
all 2521
imp 2522 76
imp 1295 2523
all 2524
imp 2525 76
imp 1291 2526
imp 2527 76
imp 2528 76
imp 332 2529
imp 2530 76
imp 2531 76
all 2532
imp 2533 76
imp 2534 76
all 2535
imp 2536 76
imp 2537 757
imp 2538 76
imp 2539 76
imp 296 2540
imp 2541 76
imp 2542 76
all 2543
imp 2544 76
imp 2545 76
all 2546
imp 2547 76
imp 1275 2548
all 2549
imp 2550 76
imp 2403 2551
imp 2552 76
imp 2553 76
imp 332 2554
imp 2555 76
imp 2556 76
all 2557
imp 2558 76
imp 2559 76
all 2560
imp 2561 76
imp 2473 819
imp 2563 76
imp 2564 76
all 2565
imp 2566 76
imp 2567 700
imp 2568 76
imp 2569 76
all 2570
imp 2571 76
imp 2572 76
all 2573
imp 2574 76
imp 2575 2504
imp 2576 76
imp 2577 76
all 2578
imp 2579 76
imp 2580 76
all 2581
imp 2582 76
imp 2583 757
imp 2584 76
imp 2585 76
imp 296 2586
imp 2587 76
imp 2588 76
all 2589
imp 2590 76
imp 2591 76
all 2592
imp 2593 76
imp 1295 2594
all 2595
imp 2596 76
imp 1291 2597
imp 2598 76
imp 2599 76
imp 332 2600
imp 2601 76
imp 2602 76
all 2603
imp 2604 76
imp 2605 76
all 2606
imp 2607 76
imp 2608 757
imp 2609 76
imp 2610 76
imp 296 2611
imp 2612 76
imp 2613 76
all 2614
imp 2615 76
imp 2616 76
all 2617
imp 2618 76
imp 1275 2619
all 2620
imp 2621 76
imp 1271 2622
imp 2623 76
imp 2624 76
imp 332 2625
imp 2626 76
imp 2627 76
all 2628
imp 2629 76
imp 2630 76
all 2631
imp 2632 76
imp 522 2116
imp 2634 76
imp 2635 76
imp 332 2636
imp 2637 76
imp 2638 76
all 2639
imp 2640 76
imp 2641 76
all 2642
imp 2643 76
imp 2644 92
imp 2633 2645
imp 2562 2646
all 2647
all 2648
all 2649
imp 2391 2650
imp 205 2386
all 2652
all 2653
all 2654
all 2655
s 507
* 2657 5
s 2658
= 432 2659
imp 2660 76
all 2661
imp 2662 76
* 1 2659
+ 2664 200
= 17 2665
imp 2666 76
all 2667
imp 2668 76
imp 2669 76
imp 2663 2670
imp 2671 76
= 7 585
imp 2673 76
all 2674
imp 2675 76
imp 2676 2548
all 2677
imp 2678 76
imp 2672 2679
imp 2680 76
imp 2681 76
imp 332 2682
imp 2683 76
imp 2684 76
all 2685
imp 2686 76
imp 2687 76
all 2688
imp 2689 76
= 199 2659
imp 2691 76
all 2692
imp 2693 76
+ 2664 114
= 17 2695
imp 2696 76
all 2697
imp 2698 76
imp 2699 76
imp 2694 2700
imp 2701 76
imp 2676 2619
all 2703
imp 2704 76
imp 2702 2705
imp 2706 76
imp 2707 76
imp 332 2708
imp 2709 76
imp 2710 76
all 2711
imp 2712 76
imp 2713 76
all 2714
imp 2715 76
= 333 2659
imp 2717 76
all 2718
imp 2719 76
+ 2664 99
= 17 2721
imp 2722 76
all 2723
imp 2724 76
imp 2725 76
imp 2720 2726
imp 2727 76
imp 2676 2113
all 2729
imp 2730 76
imp 2728 2731
imp 2732 76
imp 2733 76
imp 332 2734
imp 2735 76
imp 2736 76
all 2737
imp 2738 76
imp 2739 76
all 2740
imp 2741 76
imp 2742 92
imp 2716 2743
imp 2690 2744
all 2745
all 2746
all 2747
imp 2656 2748
imp 2651 2749
all 2750
= 199 0
imp 2752 76
all 2753
imp 2754 76
= 432 1455
imp 2756 76
all 2757
imp 2758 76
+ 1460 200
= 17 2760
imp 2761 76
all 2762
imp 2763 76
imp 2764 76
imp 2759 2765
imp 2766 76
+ 932 1
= 2768 375
imp 2769 76
all 2770
imp 2771 76
imp 2772 161
= 381 598
imp 2774 76
all 2775
imp 2776 76
= 387 372
= 147 2415
imp 2779 76
all 2780
imp 2781 76
imp 2782 428
all 2783
all 2784
* 1296 5
s 2786
= 432 2787
imp 2788 76
all 2789
imp 2790 76
* 1 2787
+ 2792 200
= 17 2793
imp 2794 76
all 2795
imp 2796 76
imp 2797 76
imp 2791 2798
imp 2799 76
imp 2800 76
imp 2785 2801
imp 2802 76
imp 2803 76
imp 403 2804
imp 2805 76
imp 2806 76
all 2807
imp 2808 76
imp 2809 76
all 2810
imp 2811 76
imp 2812 543
imp 2813 76
imp 2814 76
imp 2778 2815
imp 2816 76
imp 2817 76
all 2818
imp 2819 76
imp 2820 76
all 2821
imp 2822 76
imp 2823 76
all 2824
imp 2825 76
imp 2826 76
all 2827
imp 2828 76
imp 2777 2829
imp 2830 76
imp 2773 2831
imp 2832 76
imp 2833 578
imp 2834 76
imp 2835 76
all 2836
imp 2837 76
imp 2838 1618
imp 2839 76
imp 2840 76
all 2841
imp 2842 76
imp 2843 76
all 2844
imp 2845 76
* 967 608
s 2847
= 7 2848
imp 2849 76
all 2850
imp 2851 76
* 1 2848
+ 2853 5
= 470 2854
imp 2855 76
all 2856
imp 2857 76
imp 2858 76
imp 2852 2859
imp 2860 76
imp 2861 727
imp 2862 76
imp 2863 76
imp 2846 2864
imp 2865 76
imp 2866 76
all 2867
imp 2868 76
imp 2869 76
all 2870
imp 2871 76
imp 2872 757
imp 2873 76
imp 2874 76
imp 296 2875
imp 2876 76
imp 2877 76
all 2878
imp 2879 76
imp 2880 76
all 2881
imp 2882 76
imp 1472 2883
all 2884
imp 2885 76
imp 2767 2886
imp 2887 76
imp 2888 76
imp 332 2889
imp 2890 76
imp 2891 76
all 2892
imp 2893 76
imp 2894 76
all 2895
imp 2896 76
= 199 1455
imp 2898 76
all 2899
imp 2900 76
+ 1460 114
= 17 2902
imp 2903 76
all 2904
imp 2905 76
imp 2906 76
imp 2901 2907
imp 2908 76
imp 2833 819
imp 2910 76
imp 2911 76
all 2912
imp 2913 76
imp 2914 1618
imp 2915 76
imp 2916 76
all 2917
imp 2918 76
imp 2919 76
all 2920
imp 2921 76
imp 2922 2864
imp 2923 76
imp 2924 76
all 2925
imp 2926 76
imp 2927 76
all 2928
imp 2929 76
imp 2930 757
imp 2931 76
imp 2932 76
imp 296 2933
imp 2934 76
imp 2935 76
all 2936
imp 2937 76
imp 2938 76
all 2939
imp 2940 76
imp 1472 2941
all 2942
imp 2943 76
imp 2909 2944
imp 2945 76
imp 2946 76
imp 332 2947
imp 2948 76
imp 2949 76
all 2950
imp 2951 76
imp 2952 76
all 2953
imp 2954 76
imp 2220 92
imp 2955 2956
imp 2897 2957
imp 2755 2958
all 2959
all 2960
all 2961
all 2962
= 432 319
imp 2964 76
all 2965
imp 2966 76
+ 324 200
= 17 2968
imp 2969 76
all 2970
imp 2971 76
imp 2972 76
imp 2967 2973
imp 2974 76
= 333 969
imp 2976 76
all 2977
imp 2978 76
+ 974 99
= 17 2980
imp 2981 76
all 2982
imp 2983 76
imp 2984 76
imp 2979 2985
imp 2986 76
= 7 587
imp 2988 76
all 2989
imp 2990 76
imp 2991 1220
all 2992
imp 2993 76
imp 2987 2994
imp 2995 76
imp 2996 76
imp 332 2997
imp 2998 76
imp 2999 76
all 3000
imp 3001 76
imp 3002 76
all 3003
imp 3004 76
imp 3005 757
imp 3006 76
imp 3007 76
imp 296 3008
imp 3009 76
imp 3010 76
all 3011
imp 3012 76
imp 3013 76
all 3014
imp 3015 76
imp 349 3016
all 3017
imp 3018 76
imp 2975 3019
imp 3020 76
imp 3021 76
imp 332 3022
imp 3023 76
imp 3024 76
all 3025
imp 3026 76
imp 3027 76
all 3028
imp 3029 76
= 199 319
imp 3031 76
all 3032
imp 3033 76
+ 324 114
= 17 3035
imp 3036 76
all 3037
imp 3038 76
imp 3039 76
imp 3034 3040
imp 3041 76
imp 2991 1729
all 3043
imp 3044 76
imp 2987 3045
imp 3046 76
imp 3047 76
imp 332 3048
imp 3049 76
imp 3050 76
all 3051
imp 3052 76
imp 3053 76
all 3054
imp 3055 76
imp 3056 757
imp 3057 76
imp 3058 76
imp 296 3059
imp 3060 76
imp 3061 76
all 3062
imp 3063 76
imp 3064 76
all 3065
imp 3066 76
imp 349 3067
all 3068
imp 3069 76
imp 3042 3070
imp 3071 76
imp 3072 76
imp 332 3073
imp 3074 76
imp 3075 76
all 3076
imp 3077 76
imp 3078 76
all 3079
imp 3080 76
* 201 587
s 3082
= 147 3083
imp 3084 76
all 3085
imp 3086 76
* 1 3083
+ 3088 17
= 608 3089
imp 3090 76
all 3091
imp 3092 76
imp 3093 76
imp 3087 3094
imp 3095 76
+ 967 1
= 3097 200
imp 3098 76
all 3099
imp 3100 76
imp 3101 161
= 918 386
imp 3103 76
all 3104
imp 3105 76
= 923 470
= 147 1099
imp 3108 76
all 3109
imp 3110 76
imp 3111 428
all 3112
all 3113
s 716
* 3115 5
s 3116
= 432 3117
imp 3118 76
all 3119
imp 3120 76
* 1 3117
+ 3122 200
= 17 3123
imp 3124 76
all 3125
imp 3126 76
imp 3127 76
imp 3121 3128
imp 3129 76
imp 3130 76
imp 3114 3131
imp 3132 76
imp 3133 76
imp 403 3134
imp 3135 76
imp 3136 76
all 3137
imp 3138 76
imp 3139 76
all 3140
imp 3141 76
imp 3142 997
imp 3143 76
imp 3144 76
imp 3107 3145
imp 3146 76
imp 3147 76
all 3148
imp 3149 76
imp 3150 76
all 3151
imp 3152 76
imp 3153 76
all 3154
imp 3155 76
imp 3156 76
all 3157
imp 3158 76
imp 3106 3159
imp 3160 76
imp 3102 3161
imp 3162 76
imp 3163 727
imp 3164 76
imp 3165 76
imp 3096 3166
imp 3167 76
imp 3168 76
all 3169
imp 3170 76
imp 3171 76
all 3172
imp 3173 76
imp 3174 757
imp 3175 76
imp 3176 76
imp 296 3177
imp 3178 76
imp 3179 76
all 3180
imp 3181 76
imp 3182 76
all 3183
imp 3184 76
imp 349 3185
all 3186
imp 3187 76
imp 345 3188
imp 3189 76
imp 3190 76
imp 332 3191
imp 3192 76
imp 3193 76
all 3194
imp 3195 76
imp 3196 76
all 3197
imp 3198 76
imp 3199 92
imp 3081 3200
imp 3030 3201
all 3202
all 3203
all 3204
imp 2963 3205
ind 2651
= 13 17
= 1 99
imp 349 2548
all 3210
imp 3211 76
imp 345 3212
imp 3213 76
imp 3214 76
imp 332 3215
imp 3216 76
imp 3217 76
all 3218
imp 3219 76
imp 3220 76
all 3221
imp 3222 76
imp 3223 161
imp 371 1414
all 3225
imp 3226 76
imp 366 3227
imp 3228 76
imp 3229 76
imp 332 3230
imp 3231 76
imp 3232 76
all 3233
imp 3234 76
imp 3235 76
all 3236
imp 3237 76
imp 3238 757
imp 3239 76
imp 3240 76
imp 296 3241
imp 3242 76
imp 3243 76
all 3244
imp 3245 76
imp 3246 76
all 3247
imp 3248 76
imp 349 3249
all 3250
imp 3251 76
imp 345 3252
imp 3253 76
imp 3254 76
imp 332 3255
imp 3256 76
imp 3257 76
all 3258
imp 3259 76
imp 3260 76
all 3261
imp 3262 76
imp 3263 161
all 3264
* 709 637
s 3266
= 7 3267
imp 3268 76
all 3269
imp 3270 76
* 1 3267
+ 3272 5
= 388 3273
imp 3274 76
all 3275
imp 3276 76
imp 3277 76
imp 3271 3278
imp 3279 76
imp 3280 727
imp 3281 76
imp 3282 76
imp 708 3283
imp 3284 76
imp 3285 76
all 3286
imp 3287 76
imp 3288 76
all 3289
imp 3290 76
imp 3291 757
imp 3292 76
imp 3293 76
imp 296 3294
imp 3295 76
imp 3296 76
all 3297
imp 3298 76
imp 3299 76
all 3300
imp 3301 76
imp 371 3302
all 3303
imp 3304 76
imp 366 3305
imp 3306 76
imp 3307 76
imp 332 3308
imp 3309 76
imp 3310 76
all 3311
imp 3312 76
imp 3313 76
all 3314
imp 3315 76
imp 3316 757
imp 3317 76
imp 3318 76
imp 296 3319
imp 3320 76
imp 3321 76
all 3322
imp 3323 76
imp 3324 76
all 3325
imp 3326 76
imp 349 3327
all 3328
imp 3329 76
imp 345 3330
imp 3331 76
imp 3332 76
imp 332 3333
imp 3334 76
imp 3335 76
all 3336
imp 3337 76
imp 3338 76
all 3339
imp 3340 76
imp 3341 161
all 3342
all 3343
= 1111 718
imp 3345 76
all 3346
imp 3347 76
imp 3348 76
imp 715 3349
imp 3350 76
imp 3351 727
imp 3352 76
imp 3353 76
imp 708 3354
imp 3355 76
imp 3356 76
all 3357
imp 3358 76
imp 3359 76
all 3360
imp 3361 76
imp 3362 757
imp 3363 76
imp 3364 76
imp 296 3365
imp 3366 76
imp 3367 76
all 3368
imp 3369 76
imp 3370 76
all 3371
imp 3372 76
imp 371 3373
all 3374
imp 3375 76
imp 366 3376
imp 3377 76
imp 3378 76
imp 332 3379
imp 3380 76
imp 3381 76
all 3382
imp 3383 76
imp 3384 76
all 3385
imp 3386 76
imp 3387 757
imp 3388 76
imp 3389 76
imp 296 3390
imp 3391 76
imp 3392 76
all 3393
imp 3394 76
imp 3395 76
all 3396
imp 3397 76
imp 349 3398
all 3399
imp 3400 76
imp 345 3401
imp 3402 76
imp 3403 76
imp 332 3404
imp 3405 76
imp 3406 76
all 3407
imp 3408 76
imp 3409 76
all 3410
imp 3411 76
imp 3412 161
all 3413
all 3414
all 3415
hyp
spec 812 200 3417
spec 3416 114 3418
spec 3344 99 3419
spec 3265 99 3420
spec 3224 17 3421
mp 3030 3422 3417
refl 17
law 3424
subst 3209 17 0 3423 3425
+ 0 5
= 3427 1
= 1 17
imp 349 2619
all 3430
imp 3431 76
imp 345 3432
imp 3433 76
imp 3434 76
imp 332 3435
imp 3436 76
imp 3437 76
all 3438
imp 3439 76
imp 3440 76
all 3441
imp 3442 76
imp 3443 161
imp 371 1800
all 3445
imp 3446 76
imp 366 3447
imp 3448 76
imp 3449 76
imp 332 3450
imp 3451 76
imp 3452 76
all 3453
imp 3454 76
imp 3455 76
all 3456
imp 3457 76
imp 3458 757
imp 3459 76
imp 3460 76
imp 296 3461
imp 3462 76
imp 3463 76
all 3464
imp 3465 76
imp 3466 76
all 3467
imp 3468 76
imp 349 3469
all 3470
imp 3471 76
imp 345 3472
imp 3473 76
imp 3474 76
imp 332 3475
imp 3476 76
imp 3477 76
all 3478
imp 3479 76
imp 3480 76
all 3481
imp 3482 76
imp 3483 161
all 3484
imp 832 3283
imp 3486 76
imp 3487 76
all 3488
imp 3489 76
imp 3490 76
all 3491
imp 3492 76
imp 3493 757
imp 3494 76
imp 3495 76
imp 296 3496
imp 3497 76
imp 3498 76
all 3499
imp 3500 76
imp 3501 76
all 3502
imp 3503 76
imp 371 3504
all 3505
imp 3506 76
imp 366 3507
imp 3508 76
imp 3509 76
imp 332 3510
imp 3511 76
imp 3512 76
all 3513
imp 3514 76
imp 3515 76
all 3516
imp 3517 76
imp 3518 757
imp 3519 76
imp 3520 76
imp 296 3521
imp 3522 76
imp 3523 76
all 3524
imp 3525 76
imp 3526 76
all 3527
imp 3528 76
imp 349 3529
all 3530
imp 3531 76
imp 345 3532
imp 3533 76
imp 3534 76
imp 332 3535
imp 3536 76
imp 3537 76
all 3538
imp 3539 76
imp 3540 76
all 3541
imp 3542 76
imp 3543 161
all 3544
all 3545
imp 832 3354
imp 3547 76
imp 3548 76
all 3549
imp 3550 76
imp 3551 76
all 3552
imp 3553 76
imp 3554 757
imp 3555 76
imp 3556 76
imp 296 3557
imp 3558 76
imp 3559 76
all 3560
imp 3561 76
imp 3562 76
all 3563
imp 3564 76
imp 371 3565
all 3566
imp 3567 76
imp 366 3568
imp 3569 76
imp 3570 76
imp 332 3571
imp 3572 76
imp 3573 76
all 3574
imp 3575 76
imp 3576 76
all 3577
imp 3578 76
imp 3579 757
imp 3580 76
imp 3581 76
imp 296 3582
imp 3583 76
imp 3584 76
all 3585
imp 3586 76
imp 3587 76
all 3588
imp 3589 76
imp 349 3590
all 3591
imp 3592 76
imp 345 3593
imp 3594 76
imp 3595 76
imp 332 3596
imp 3597 76
imp 3598 76
all 3599
imp 3600 76
imp 3601 76
all 3602
imp 3603 76
imp 3604 161
all 3605
all 3606
all 3607
spec 895 200 3417
spec 3608 114 3609
spec 3546 99 3610
spec 3485 99 3611
spec 3444 5 3612
mp 3081 3613 3417
refl 5
law 3615
subst 3429 5 0 3614 3616
= 2 0
= 1 5
imp 349 2113
all 3620
imp 3621 76
imp 345 3622
imp 3623 76
imp 3624 76
imp 332 3625
imp 3626 76
imp 3627 76
all 3628
imp 3629 76
imp 3630 76
all 3631
imp 3632 76
imp 3633 161
* 201 470
s 3635
= 147 3636
imp 3637 76
all 3638
imp 3639 76
* 1 3636
+ 3641 17
= 598 3642
imp 3643 76
all 3644
imp 3645 76
imp 3646 76
imp 3640 3647
imp 3648 76
imp 3649 1021
imp 3650 76
imp 3651 76
all 3652
imp 3653 76
imp 3654 76
all 3655
imp 3656 76
imp 3657 757
imp 3658 76
imp 3659 76
imp 296 3660
imp 3661 76
imp 3662 76
all 3663
imp 3664 76
imp 3665 76
all 3666
imp 3667 76
imp 349 3668
all 3669
imp 3670 76
imp 345 3671
imp 3672 76
imp 3673 76
imp 332 3674
imp 3675 76
imp 3676 76
all 3677
imp 3678 76
imp 3679 76
all 3680
imp 3681 76
imp 3682 161
all 3683
= 462 904
imp 3685 76
all 3686
imp 3687 76
imp 3688 76
imp 902 3689
imp 3690 76
imp 3691 1021
imp 3692 76
imp 3693 76
all 3694
imp 3695 76
imp 3696 76
all 3697
imp 3698 76
imp 3699 757
imp 3700 76
imp 3701 76
imp 296 3702
imp 3703 76
imp 3704 76
all 3705
imp 3706 76
imp 3707 76
all 3708
imp 3709 76
imp 349 3710
all 3711
imp 3712 76
imp 345 3713
imp 3714 76
imp 3715 76
imp 332 3716
imp 3717 76
imp 3718 76
all 3719
imp 3720 76
imp 3721 76
all 3722
imp 3723 76
imp 3724 161
all 3725
all 3726
spec 1058 200 3417
spec 3727 114 3728
spec 3684 99 3729
spec 3634 1 3730
mp 3199 3731 3417
refl 1
law 3733
subst 3619 1 0 3732 3734
add0 0
law 3736
subst 3618 0 1 3735 3737
subst 3428 0 5 3617 3738
subst 3208 0 17 3426 3739
intro 3740
intro 3741
intro 3742
gen 3743
gen 3744
gen 3745
intro 3746
mp 3206 3207 3747
= 333 473
imp 3749 76
all 3750
imp 3751 76
+ 478 99
= 17 3753
imp 3754 76
all 3755
imp 3756 76
imp 3757 76
imp 3752 3758
imp 3759 76
= 7 598
imp 3761 76
all 3762
imp 3763 76
+ 1492 1
= 3765 375
imp 3766 76
all 3767
imp 3768 76
imp 3769 161
= 381 1111
imp 3771 76
all 3772
imp 3773 76
= 387 1121
v n30
= 147 3776
imp 3777 76
all 3778
imp 3779 76
imp 3780 428
all 3781
all 3782
s 2417
* 3784 5
s 3785
= 432 3786
imp 3787 76
all 3788
imp 3789 76
* 1 3786
+ 3791 200
= 17 3792
imp 3793 76
all 3794
imp 3795 76
imp 3796 76
imp 3790 3797
imp 3798 76
imp 3799 76
imp 3783 3800
imp 3801 76
imp 3802 76
imp 403 3803
imp 3804 76
imp 3805 76
all 3806
imp 3807 76
imp 3808 76
all 3809
imp 3810 76
imp 3811 543
imp 3812 76
imp 3813 76
imp 3775 3814
imp 3815 76
imp 3816 76
all 3817
imp 3818 76
imp 3819 76
all 3820
imp 3821 76
imp 3822 76
all 3823
imp 3824 76
imp 3825 76
all 3826
imp 3827 76
imp 3774 3828
imp 3829 76
imp 3770 3830
imp 3831 76
imp 3832 578
imp 3833 76
imp 3834 76
all 3835
imp 3836 76
imp 3837 700
imp 3838 76
imp 3839 76
all 3840
imp 3841 76
imp 3842 76
all 3843
imp 3844 76
imp 3845 3283
imp 3846 76
imp 3847 76
all 3848
imp 3849 76
imp 3850 76
all 3851
imp 3852 76
imp 3853 757
imp 3854 76
imp 3855 76
imp 296 3856
imp 3857 76
imp 3858 76
all 3859
imp 3860 76
imp 3861 76
all 3862
imp 3863 76
imp 3764 3864
all 3865
imp 3866 76
imp 3760 3867
imp 3868 76
imp 3869 76
imp 332 3870
imp 3871 76
imp 3872 76
all 3873
imp 3874 76
imp 3875 76
all 3876
imp 3877 76
imp 3878 757
imp 3879 76
imp 3880 76
imp 296 3881
imp 3882 76
imp 3883 76
all 3884
imp 3885 76
imp 3886 76
all 3887
imp 3888 76
imp 2261 3889
all 3890
imp 3891 76
imp 2287 3892
imp 3893 76
imp 3894 76
imp 332 3895
imp 3896 76
imp 3897 76
all 3898
imp 3899 76
imp 3900 76
all 3901
imp 3902 76
+ 3115 1
= 3904 375
imp 3905 76
all 3906
imp 3907 76
imp 3908 161
= 381 716
imp 3910 76
all 3911
imp 3912 76
= 387 637
= 147 1121
imp 3915 76
all 3916
imp 3917 76
imp 3918 428
all 3919
all 3920
s 2415
* 3922 5
s 3923
= 432 3924
imp 3925 76
all 3926
imp 3927 76
* 1 3924
+ 3929 200
= 17 3930
imp 3931 76
all 3932
imp 3933 76
imp 3934 76
imp 3928 3935
imp 3936 76
imp 3937 76
imp 3921 3938
imp 3939 76
imp 3940 76
imp 403 3941
imp 3942 76
imp 3943 76
all 3944
imp 3945 76
imp 3946 76
all 3947
imp 3948 76
imp 3949 543
imp 3950 76
imp 3951 76
imp 3914 3952
imp 3953 76
imp 3954 76
all 3955
imp 3956 76
imp 3957 76
all 3958
imp 3959 76
imp 3960 76
all 3961
imp 3962 76
imp 3963 76
all 3964
imp 3965 76
imp 3913 3966
imp 3967 76
imp 3909 3968
imp 3969 76
imp 3970 578
imp 3971 76
imp 3972 76
all 3973
imp 3974 76
= 586 598
imp 3976 76
all 3977
imp 3978 76
imp 3979 161
+ 598 1
= 3981 584
imp 3982 76
all 3983
imp 3984 76
+ 372 99
= 3986 367
= 199 2787
imp 3988 76
all 3989
imp 3990 76
+ 2792 114
= 17 3992
imp 3993 76
all 3994
imp 3995 76
imp 3996 76
imp 3991 3997
imp 3998 76
imp 3999 76
imp 2785 4000
imp 4001 76
imp 4002 76
imp 403 4003
imp 4004 76
imp 4005 76
all 4006
imp 4007 76
imp 4008 76
all 4009
imp 4010 76
imp 4011 540
imp 4012 76
imp 4013 76
imp 636 4014
imp 4015 76
imp 4016 76
imp 3987 4017
imp 4018 76
imp 4019 76
all 4020
imp 4021 76
imp 4022 76
all 4023
imp 4024 76
imp 4025 76
all 4026
imp 4027 76
imp 4028 76
all 4029
imp 4030 76
imp 3985 4031
imp 4032 76
imp 3980 4033
imp 4034 76
imp 4035 697
imp 4036 76
imp 4037 76
imp 3975 4038
imp 4039 76
imp 4040 76
all 4041
imp 4042 76
imp 4043 76
all 4044
imp 4045 76
* 609 598
s 4047
= 7 4048
imp 4049 76
all 4050
imp 4051 76
* 1 4048
+ 4053 5
= 462 4054
imp 4055 76
all 4056
imp 4057 76
imp 4058 76
imp 4052 4059
imp 4060 76
imp 4061 727
imp 4062 76
imp 4063 76
imp 4046 4064
imp 4065 76
imp 4066 76
all 4067
imp 4068 76
imp 4069 76
all 4070
imp 4071 76
imp 4072 757
imp 4073 76
imp 4074 76
imp 296 4075
imp 4076 76
imp 4077 76
all 4078
imp 4079 76
imp 4080 76
all 4081
imp 4082 76
imp 371 4083
all 4084
imp 4085 76
imp 366 4086
imp 4087 76
imp 4088 76
imp 332 4089
imp 4090 76
imp 4091 76
all 4092
imp 4093 76
imp 4094 76
all 4095
imp 4096 76
= 114 8
imp 4098 76
imp 4097 4099
imp 4100 76
imp 4101 76
imp 3903 4102
imp 4103 76
imp 4104 76
all 4105
imp 4106 76
imp 4107 76
all 4108
s 585
* 4110 5
s 4111
= 333 4112
imp 4113 76
all 4114
imp 4115 76
* 1 4112
+ 4117 99
= 17 4118
imp 4119 76
all 4120
imp 4121 76
imp 4122 76
imp 4116 4123
imp 4124 76
= 7 2242
imp 4126 76
all 4127
imp 4128 76
= 333 611
imp 4130 76
all 4131
imp 4132 76
+ 616 99
= 17 4134
imp 4135 76
all 4136
imp 4137 76
imp 4138 76
imp 4133 4139
imp 4140 76
= 7 470
imp 4142 76
all 4143
imp 4144 76
imp 4145 1414
all 4146
imp 4147 76
imp 4141 4148
imp 4149 76
imp 4150 76
imp 332 4151
imp 4152 76
imp 4153 76
all 4154
imp 4155 76
imp 4156 76
all 4157
imp 4158 76
imp 4159 757
imp 4160 76
imp 4161 76
imp 296 4162
imp 4163 76
imp 4164 76
all 4165
imp 4166 76
imp 4167 76
all 4168
imp 4169 76
imp 4129 4170
all 4171
imp 4172 76
imp 4125 4173
imp 4174 76
imp 4175 76
imp 332 4176
imp 4177 76
imp 4178 76
all 4179
imp 4180 76
imp 4181 76
all 4182
imp 4183 76
= 199 353
imp 4185 76
all 4186
imp 4187 76
+ 358 114
= 17 4189
imp 4190 76
all 4191
imp 4192 76
imp 4193 76
imp 4188 4194
imp 4195 76
= 333 934
imp 4197 76
all 4198
imp 4199 76
+ 939 99
= 17 4201
imp 4202 76
all 4203
imp 4204 76
imp 4205 76
imp 4200 4206
imp 4207 76
= 7 462
imp 4209 76
all 4210
imp 4211 76
+ 3922 1
= 4213 375
imp 4214 76
all 4215
imp 4216 76
imp 4217 161
= 381 2415
imp 4219 76
all 4220
imp 4221 76
= 387 404
v n31
= 147 4224
imp 4225 76
all 4226
imp 4227 76
imp 4228 428
all 4229
all 4230
s 1308
* 4232 5
s 4233
= 432 4234
imp 4235 76
all 4236
imp 4237 76
* 1 4234
+ 4239 200
= 17 4240
imp 4241 76
all 4242
imp 4243 76
imp 4244 76
imp 4238 4245
imp 4246 76
imp 4247 76
imp 4231 4248
imp 4249 76
imp 4250 76
imp 403 4251
imp 4252 76
imp 4253 76
all 4254
imp 4255 76
imp 4256 76
all 4257
imp 4258 76
imp 4259 543
imp 4260 76
imp 4261 76
imp 4223 4262
imp 4263 76
imp 4264 76
all 4265
imp 4266 76
imp 4267 76
all 4268
imp 4269 76
imp 4270 76
all 4271
imp 4272 76
imp 4273 76
all 4274
imp 4275 76
imp 4222 4276
imp 4277 76
imp 4218 4278
imp 4279 76
imp 4280 578
imp 4281 76
imp 4282 76
all 4283
imp 4284 76
imp 4285 700
imp 4286 76
imp 4287 76
all 4288
imp 4289 76
imp 4290 76
all 4291
imp 4292 76
* 709 388
s 4294
= 7 4295
imp 4296 76
all 4297
imp 4298 76
* 1 4295
+ 4300 5
= 1111 4301
imp 4302 76
all 4303
imp 4304 76
imp 4305 76
imp 4299 4306
imp 4307 76
imp 4308 727
imp 4309 76
imp 4310 76
imp 4293 4311
imp 4312 76
imp 4313 76
all 4314
imp 4315 76
imp 4316 76
all 4317
imp 4318 76
imp 4319 757
imp 4320 76
imp 4321 76
imp 296 4322
imp 4323 76
imp 4324 76
all 4325
imp 4326 76
imp 4327 76
all 4328
imp 4329 76
imp 4212 4330
all 4331
imp 4332 76
imp 4208 4333
imp 4334 76
imp 4335 76
imp 332 4336
imp 4337 76
imp 4338 76
all 4339
imp 4340 76
imp 4341 76
all 4342
imp 4343 76
imp 4344 757
imp 4345 76
imp 4346 76
imp 296 4347
imp 4348 76
imp 4349 76
all 4350
imp 4351 76
imp 4352 76
all 4353
imp 4354 76
imp 371 4355
all 4356
imp 4357 76
imp 4196 4358
imp 4359 76
imp 4360 76
imp 332 4361
imp 4362 76
imp 4363 76
all 4364
imp 4365 76
imp 4366 76
all 4367
imp 4368 76
= 586 462
imp 4370 76
all 4371
imp 4372 76
imp 4373 161
+ 462 1
= 4375 584
imp 4376 76
all 4377
imp 4378 76
+ 1099 99
= 4380 367
= 199 1494
imp 4382 76
all 4383
imp 4384 76
+ 1499 114
= 17 4386
imp 4387 76
all 4388
imp 4389 76
imp 4390 76
imp 4385 4391
imp 4392 76
imp 4393 76
imp 1491 4394
imp 4395 76
imp 4396 76
imp 403 4397
imp 4398 76
imp 4399 76
all 4400
imp 4401 76
imp 4402 76
all 4403
imp 4404 76
imp 4405 540
imp 4406 76
imp 4407 76
imp 636 4408
imp 4409 76
imp 4410 76
imp 4381 4411
imp 4412 76
imp 4413 76
all 4414
imp 4415 76
imp 4416 76
all 4417
imp 4418 76
imp 4419 76
all 4420
imp 4421 76
imp 4422 76
all 4423
imp 4424 76
imp 4379 4425
imp 4426 76
imp 4374 4427
imp 4428 76
imp 4429 697
imp 4430 76
imp 4431 76
imp 583 4432
imp 4433 76
imp 4434 76
all 4435
imp 4436 76
imp 4437 76
all 4438
imp 4439 76
* 471 462
s 4441
= 7 4442
imp 4443 76
all 4444
imp 4445 76
* 1 4442
+ 4447 5
= 716 4448
imp 4449 76
all 4450
imp 4451 76
imp 4452 76
imp 4446 4453
imp 4454 76
imp 4455 727
imp 4456 76
imp 4457 76
imp 4440 4458
imp 4459 76
imp 4460 76
all 4461
imp 4462 76
imp 4463 76
all 4464
imp 4465 76
imp 4466 757
imp 4467 76
imp 4468 76
imp 296 4469
imp 4470 76
imp 4471 76
all 4472
imp 4473 76
imp 4474 76
all 4475
imp 4476 76
imp 1098 4477
all 4478
imp 4479 76
imp 1094 4480
imp 4481 76
imp 4482 76
imp 332 4483
imp 4484 76
imp 4485 76
all 4486
imp 4487 76
imp 4488 76
all 4489
imp 4490 76
imp 4491 1679
imp 4492 76
imp 4493 76
imp 4369 4494
imp 4495 76
imp 4496 76
all 4497
imp 4498 76
imp 4499 76
all 4500
imp 4501 76
imp 4184 4502
imp 1079 3889
all 4504
imp 4505 76
imp 1075 4506
imp 4507 76
imp 4508 76
imp 332 4509
imp 4510 76
imp 4511 76
all 4512
imp 4513 76
imp 4514 76
all 4515
imp 4516 76
= 333 1938
imp 4518 76
all 4519
imp 4520 76
+ 1943 99
= 17 4522
imp 4523 76
all 4524
imp 4525 76
imp 4526 76
imp 4521 4527
imp 4528 76
= 7 716
imp 4530 76
all 4531
imp 4532 76
+ 434 1
= 4534 375
imp 4535 76
all 4536
imp 4537 76
imp 4538 161
= 381 433
imp 4540 76
all 4541
imp 4542 76
= 387 1113
v n32
= 147 4545
imp 4546 76
all 4547
imp 4548 76
imp 4549 428
all 4550
all 4551
s 3776
* 4553 5
s 4554
= 432 4555
imp 4556 76
all 4557
imp 4558 76
* 1 4555
+ 4560 200
= 17 4561
imp 4562 76
all 4563
imp 4564 76
imp 4565 76
imp 4559 4566
imp 4567 76
imp 4568 76
imp 4552 4569
imp 4570 76
imp 4571 76
imp 403 4572
imp 4573 76
imp 4574 76
all 4575
imp 4576 76
imp 4577 76
all 4578
imp 4579 76
imp 4580 543
imp 4581 76
imp 4582 76
imp 4544 4583
imp 4584 76
imp 4585 76
all 4586
imp 4587 76
imp 4588 76
all 4589
imp 4590 76
imp 4591 76
all 4592
imp 4593 76
imp 4594 76
all 4595
imp 4596 76
imp 4543 4597
imp 4598 76
imp 4539 4599
imp 4600 76
imp 4601 578
imp 4602 76
imp 4603 76
all 4604
imp 4605 76
imp 4606 700
imp 4607 76
imp 4608 76
all 4609
imp 4610 76
imp 4611 76
all 4612
imp 4613 76
* 709 1111
s 4615
= 7 4616
imp 4617 76
all 4618
imp 4619 76
* 1 4616
+ 4621 5
= 2415 4622
imp 4623 76
all 4624
imp 4625 76
imp 4626 76
imp 4620 4627
imp 4628 76
imp 4629 727
imp 4630 76
imp 4631 76
imp 4614 4632
imp 4633 76
imp 4634 76
all 4635
imp 4636 76
imp 4637 76
all 4638
imp 4639 76
imp 4640 757
imp 4641 76
imp 4642 76
imp 296 4643
imp 4644 76
imp 4645 76
all 4646
imp 4647 76
imp 4648 76
all 4649
imp 4650 76
imp 4533 4651
all 4652
imp 4653 76
imp 4529 4654
imp 4655 76
imp 4656 76
imp 332 4657
imp 4658 76
imp 4659 76
all 4660
imp 4661 76
imp 4662 76
all 4663
imp 4664 76
imp 4665 757
imp 4666 76
imp 4667 76
imp 296 4668
imp 4669 76
imp 4670 76
all 4671
imp 4672 76
imp 4673 76
all 4674
imp 4675 76
imp 1275 4676
all 4677
imp 4678 76
imp 1271 4679
imp 4680 76
imp 4681 76
imp 332 4682
imp 4683 76
imp 4684 76
all 4685
imp 4686 76
imp 4687 76
all 4688
imp 4689 76
imp 1175 1618
imp 4691 76
imp 4692 76
all 4693
imp 4694 76
imp 4695 76
all 4696
imp 4697 76
* 967 716
s 4699
= 7 4700
imp 4701 76
all 4702
imp 4703 76
* 1 4700
+ 4705 5
= 372 4706
imp 4707 76
all 4708
imp 4709 76
imp 4710 76
imp 4704 4711
imp 4712 76
imp 4713 727
imp 4714 76
imp 4715 76
imp 4698 4716
imp 4717 76
imp 4718 76
all 4719
imp 4720 76
imp 4721 76
all 4722
imp 4723 76
imp 4724 757
imp 4725 76
imp 4726 76
imp 296 4727
imp 4728 76
imp 4729 76
all 4730
imp 4731 76
imp 4732 76
all 4733
imp 4734 76
imp 2991 4735
all 4736
imp 4737 76
imp 2987 4738
imp 4739 76
imp 4740 76
imp 332 4741
imp 4742 76
imp 4743 76
all 4744
imp 4745 76
imp 4746 76
all 4747
imp 4748 76
imp 4749 1679
imp 4750 76
imp 4751 76
imp 4690 4752
imp 4753 76
imp 4754 76
all 4755
imp 4756 76
imp 4757 76
all 4758
imp 4759 76
imp 4517 4760
all 4761
imp 1098 4330
all 4763
imp 4764 76
imp 1094 4765
imp 4766 76
imp 4767 76
imp 332 4768
imp 4769 76
imp 4770 76
all 4771
imp 4772 76
imp 4773 76
all 4774
imp 4775 76
imp 4776 757
imp 4777 76
imp 4778 76
imp 296 4779
imp 4780 76
imp 4781 76
all 4782
imp 4783 76
imp 4784 76
all 4785
imp 4786 76
imp 1079 4787
all 4788
imp 4789 76
imp 1075 4790
imp 4791 76
imp 4792 76
imp 332 4793
imp 4794 76
imp 4795 76
all 4796
imp 4797 76
imp 4798 76
all 4799
imp 4800 76
+ 1122 1
= 4802 375
imp 4803 76
all 4804
imp 4805 76
imp 4806 161
= 381 1121
imp 4808 76
all 4809
imp 4810 76
= 387 2417
v n33
= 147 4813
imp 4814 76
all 4815
imp 4816 76
imp 4817 428
all 4818
all 4819
s 4224
* 4821 5
s 4822
= 432 4823
imp 4824 76
all 4825
imp 4826 76
* 1 4823
+ 4828 200
= 17 4829
imp 4830 76
all 4831
imp 4832 76
imp 4833 76
imp 4827 4834
imp 4835 76
imp 4836 76
imp 4820 4837
imp 4838 76
imp 4839 76
imp 403 4840
imp 4841 76
imp 4842 76
all 4843
imp 4844 76
imp 4845 76
all 4846
imp 4847 76
imp 4848 543
imp 4849 76
imp 4850 76
imp 4812 4851
imp 4852 76
imp 4853 76
all 4854
imp 4855 76
imp 4856 76
all 4857
imp 4858 76
imp 4859 76
all 4860
imp 4861 76
imp 4862 76
all 4863
imp 4864 76
imp 4811 4865
imp 4866 76
imp 4807 4867
imp 4868 76
imp 4869 578
imp 4870 76
imp 4871 76
all 4872
imp 4873 76
imp 4874 700
imp 4875 76
imp 4876 76
all 4877
imp 4878 76
imp 4879 76
all 4880
imp 4881 76
* 709 2415
s 4883
= 7 4884
imp 4885 76
all 4886
imp 4887 76
* 1 4884
+ 4889 5
= 433 4890
imp 4891 76
all 4892
imp 4893 76
imp 4894 76
imp 4888 4895
imp 4896 76
imp 4897 727
imp 4898 76
imp 4899 76
imp 4882 4900
imp 4901 76
imp 4902 76
all 4903
imp 4904 76
imp 4905 76
all 4906
imp 4907 76
imp 4908 757
imp 4909 76
imp 4910 76
imp 296 4911
imp 4912 76
imp 4913 76
all 4914
imp 4915 76
imp 4916 76
all 4917
imp 4918 76
imp 1295 4919
all 4920
imp 4921 76
imp 1291 4922
imp 4923 76
imp 4924 76
imp 332 4925
imp 4926 76
imp 4927 76
all 4928
imp 4929 76
imp 4930 76
all 4931
imp 4932 76
imp 4933 757
imp 4934 76
imp 4935 76
imp 296 4936
imp 4937 76
imp 4938 76
all 4939
imp 4940 76
imp 4941 76
all 4942
imp 4943 76
imp 1275 4944
all 4945
imp 4946 76
imp 1271 4947
imp 4948 76
imp 4949 76
imp 332 4950
imp 4951 76
imp 4952 76
all 4953
imp 4954 76
imp 4955 76
all 4956
imp 4957 76
imp 2478 1618
imp 4959 76
imp 4960 76
all 4961
imp 4962 76
imp 4963 76
all 4964
imp 4965 76
* 967 372
s 4967
= 7 4968
imp 4969 76
all 4970
imp 4971 76
* 1 4968
+ 4973 5
= 1099 4974
imp 4975 76
all 4976
imp 4977 76
imp 4978 76
imp 4972 4979
imp 4980 76
imp 4981 727
imp 4982 76
imp 4983 76
imp 4966 4984
imp 4985 76
imp 4986 76
all 4987
imp 4988 76
imp 4989 76
all 4990
imp 4991 76
imp 4992 757
imp 4993 76
imp 4994 76
imp 296 4995
imp 4996 76
imp 4997 76
all 4998
imp 4999 76
imp 5000 76
all 5001
imp 5002 76
imp 1472 5003
all 5004
imp 5005 76
imp 1468 5006
imp 5007 76
imp 5008 76
imp 332 5009
imp 5010 76
imp 5011 76
all 5012
imp 5013 76
imp 5014 76
all 5015
imp 5016 76
imp 5017 1679
imp 5018 76
imp 5019 76
imp 4958 5020
imp 5021 76
imp 5022 76
all 5023
imp 5024 76
imp 5025 76
all 5026
imp 5027 76
imp 4801 5028
all 5029
all 5030
imp 1183 4632
imp 5032 76
imp 5033 76
all 5034
imp 5035 76
imp 5036 76
all 5037
imp 5038 76
imp 5039 757
imp 5040 76
imp 5041 76
imp 296 5042
imp 5043 76
imp 5044 76
all 5045
imp 5046 76
imp 5047 76
all 5048
imp 5049 76
imp 1098 5050
all 5051
imp 5052 76
imp 1094 5053
imp 5054 76
imp 5055 76
imp 332 5056
imp 5057 76
imp 5058 76
all 5059
imp 5060 76
imp 5061 76
all 5062
imp 5063 76
imp 5064 757
imp 5065 76
imp 5066 76
imp 296 5067
imp 5068 76
imp 5069 76
all 5070
imp 5071 76
imp 5072 76
all 5073
imp 5074 76
imp 1079 5075
all 5076
imp 5077 76
imp 1075 5078
imp 5079 76
imp 5080 76
imp 332 5081
imp 5082 76
imp 5083 76
all 5084
imp 5085 76
imp 5086 76
all 5087
imp 5088 76
* 709 433
s 5090
= 7 5091
imp 5092 76
all 5093
imp 5094 76
* 1 5091
+ 5096 5
= 1121 5097
imp 5098 76
all 5099
imp 5100 76
imp 5101 76
imp 5095 5102
imp 5103 76
imp 5104 727
imp 5105 76
imp 5106 76
imp 1377 5107
imp 5108 76
imp 5109 76
all 5110
imp 5111 76
imp 5112 76
all 5113
imp 5114 76
imp 5115 757
imp 5116 76
imp 5117 76
imp 296 5118
imp 5119 76
imp 5120 76
all 5121
imp 5122 76
imp 5123 76
all 5124
imp 5125 76
imp 1295 5126
all 5127
imp 5128 76
imp 1291 5129
imp 5130 76
imp 5131 76
imp 332 5132
imp 5133 76
imp 5134 76
all 5135
imp 5136 76
imp 5137 76
all 5138
imp 5139 76
imp 5140 757
imp 5141 76
imp 5142 76
imp 296 5143
imp 5144 76
imp 5145 76
all 5146
imp 5147 76
imp 5148 76
all 5149
imp 5150 76
imp 1275 5151
all 5152
imp 5153 76
imp 1271 5154
imp 5155 76
imp 5156 76
imp 332 5157
imp 5158 76
imp 5159 76
all 5160
imp 5161 76
imp 5162 76
all 5163
imp 5164 76
* 967 1099
s 5166
= 7 5167
imp 5168 76
all 5169
imp 5170 76
* 1 5167
+ 5172 5
= 637 5173
imp 5174 76
all 5175
imp 5176 76
imp 5177 76
imp 5171 5178
imp 5179 76
imp 5180 727
imp 5181 76
imp 5182 76
imp 1626 5183
imp 5184 76
imp 5185 76
all 5186
imp 5187 76
imp 5188 76
all 5189
imp 5190 76
imp 5191 757
imp 5192 76
imp 5193 76
imp 296 5194
imp 5195 76
imp 5196 76
all 5197
imp 5198 76
imp 5199 76
all 5200
imp 5201 76
imp 1472 5202
all 5203
imp 5204 76
imp 1468 5205
imp 5206 76
imp 5207 76
imp 332 5208
imp 5209 76
imp 5210 76
all 5211
imp 5212 76
imp 5213 76
all 5214
imp 5215 76
imp 5216 1679
imp 5217 76
imp 5218 76
imp 5165 5219
imp 5220 76
imp 5221 76
all 5222
imp 5223 76
imp 5224 76
all 5225
imp 5226 76
imp 5089 5227
all 5228
all 5229
all 5230
= 433 1191
imp 5232 76
all 5233
imp 5234 76
imp 5235 76
imp 1189 5236
imp 5237 76
imp 5238 727
imp 5239 76
imp 5240 76
imp 1183 5241
imp 5242 76
imp 5243 76
all 5244
imp 5245 76
imp 5246 76
all 5247
imp 5248 76
imp 5249 757
imp 5250 76
imp 5251 76
imp 296 5252
imp 5253 76
imp 5254 76
all 5255
imp 5256 76
imp 5257 76
all 5258
imp 5259 76
imp 1098 5260
all 5261
imp 5262 76
imp 1094 5263
imp 5264 76
imp 5265 76
imp 332 5266
imp 5267 76
imp 5268 76
all 5269
imp 5270 76
imp 5271 76
all 5272
imp 5273 76
imp 5274 757
imp 5275 76
imp 5276 76
imp 296 5277
imp 5278 76
imp 5279 76
all 5280
imp 5281 76
imp 5282 76
all 5283
imp 5284 76
imp 1079 5285
all 5286
imp 5287 76
imp 1075 5288
imp 5289 76
imp 5290 76
imp 332 5291
imp 5292 76
imp 5293 76
all 5294
imp 5295 76
imp 5296 76
all 5297
imp 5298 76
= 404 1385
imp 5300 76
all 5301
imp 5302 76
imp 5303 76
imp 1383 5304
imp 5305 76
imp 5306 727
imp 5307 76
imp 5308 76
imp 1377 5309
imp 5310 76
imp 5311 76
all 5312
imp 5313 76
imp 5314 76
all 5315
imp 5316 76
imp 5317 757
imp 5318 76
imp 5319 76
imp 296 5320
imp 5321 76
imp 5322 76
all 5323
imp 5324 76
imp 5325 76
all 5326
imp 5327 76
imp 1295 5328
all 5329
imp 5330 76
imp 1291 5331
imp 5332 76
imp 5333 76
imp 332 5334
imp 5335 76
imp 5336 76
all 5337
imp 5338 76
imp 5339 76
all 5340
imp 5341 76
imp 5342 757
imp 5343 76
imp 5344 76
imp 296 5345
imp 5346 76
imp 5347 76
all 5348
imp 5349 76
imp 5350 76
all 5351
imp 5352 76
imp 1275 5353
all 5354
imp 5355 76
imp 1271 5356
imp 5357 76
imp 5358 76
imp 332 5359
imp 5360 76
imp 5361 76
all 5362
imp 5363 76
imp 5364 76
all 5365
imp 5366 76
= 388 1634
imp 5368 76
all 5369
imp 5370 76
imp 5371 76
imp 1632 5372
imp 5373 76
imp 5374 727
imp 5375 76
imp 5376 76
imp 1626 5377
imp 5378 76
imp 5379 76
all 5380
imp 5381 76
imp 5382 76
all 5383
imp 5384 76
imp 5385 757
imp 5386 76
imp 5387 76
imp 296 5388
imp 5389 76
imp 5390 76
all 5391
imp 5392 76
imp 5393 76
all 5394
imp 5395 76
imp 1472 5396
all 5397
imp 5398 76
imp 1468 5399
imp 5400 76
imp 5401 76
imp 332 5402
imp 5403 76
imp 5404 76
all 5405
imp 5406 76
imp 5407 76
all 5408
imp 5409 76
imp 5410 1679
imp 5411 76
imp 5412 76
imp 5367 5413
imp 5414 76
imp 5415 76
all 5416
imp 5417 76
imp 5418 76
all 5419
imp 5420 76
imp 5299 5421
all 5422
all 5423
all 5424
all 5425
spec 1696 506 3417
spec 5426 200 5427
spec 5231 114 5428
spec 5031 114 5429
spec 4762 99 5430
spec 4503 17 5431
mp 2690 5432 3417
= 122 17
= 120 99
= 199 1081
imp 5436 76
all 5437
imp 5438 76
+ 1086 114
= 17 5440
imp 5441 76
all 5442
imp 5443 76
imp 5444 76
imp 5439 5445
imp 5446 76
imp 4601 819
imp 5448 76
imp 5449 76
all 5450
imp 5451 76
imp 5452 700
imp 5453 76
imp 5454 76
all 5455
imp 5456 76
imp 5457 76
all 5458
imp 5459 76
imp 5460 4632
imp 5461 76
imp 5462 76
all 5463
imp 5464 76
imp 5465 76
all 5466
imp 5467 76
imp 5468 757
imp 5469 76
imp 5470 76
imp 296 5471
imp 5472 76
imp 5473 76
all 5474
imp 5475 76
imp 5476 76
all 5477
imp 5478 76
imp 4533 5479
all 5480
imp 5481 76
imp 4529 5482
imp 5483 76
imp 5484 76
imp 332 5485
imp 5486 76
imp 5487 76
all 5488
imp 5489 76
imp 5490 76
all 5491
imp 5492 76
imp 5493 757
imp 5494 76
imp 5495 76
imp 296 5496
imp 5497 76
imp 5498 76
all 5499
imp 5500 76
imp 5501 76
all 5502
imp 5503 76
imp 1098 5504
all 5505
imp 5506 76
imp 5447 5507
imp 5508 76
imp 5509 76
imp 332 5510
imp 5511 76
imp 5512 76
all 5513
imp 5514 76
imp 5515 76
all 5516
imp 5517 76
= 586 716
imp 5519 76
all 5520
imp 5521 76
imp 5522 161
+ 716 1
= 5524 584
imp 5525 76
all 5526
imp 5527 76
+ 637 99
= 5529 367
= 199 3924
imp 5531 76
all 5532
imp 5533 76
+ 3929 114
= 17 5535
imp 5536 76
all 5537
imp 5538 76
imp 5539 76
imp 5534 5540
imp 5541 76
imp 5542 76
imp 3921 5543
imp 5544 76
imp 5545 76
imp 403 5546
imp 5547 76
imp 5548 76
all 5549
imp 5550 76
imp 5551 76
all 5552
imp 5553 76
imp 5554 540
imp 5555 76
imp 5556 76
imp 636 5557
imp 5558 76
imp 5559 76
imp 5530 5560
imp 5561 76
imp 5562 76
all 5563
imp 5564 76
imp 5565 76
all 5566
imp 5567 76
imp 5568 76
all 5569
imp 5570 76
imp 5571 76
all 5572
imp 5573 76
imp 5528 5574
imp 5575 76
imp 5523 5576
imp 5577 76
imp 5578 697
imp 5579 76
imp 5580 76
imp 1702 5581
imp 5582 76
imp 5583 76
all 5584
imp 5585 76
imp 5586 76
all 5587
imp 5588 76
* 932 716
s 5590
= 7 5591
imp 5592 76
all 5593
imp 5594 76
* 1 5591
+ 5596 5
= 372 5597
imp 5598 76
all 5599
imp 5600 76
imp 5601 76
imp 5595 5602
imp 5603 76
imp 5604 727
imp 5605 76
imp 5606 76
imp 5589 5607
imp 5608 76
imp 5609 76
all 5610
imp 5611 76
imp 5612 76
all 5613
imp 5614 76
imp 5615 757
imp 5616 76
imp 5617 76
imp 296 5618
imp 5619 76
imp 5620 76
all 5621
imp 5622 76
imp 5623 76
all 5624
imp 5625 76
imp 2991 5626
all 5627
imp 5628 76
imp 2987 5629
imp 5630 76
imp 5631 76
imp 332 5632
imp 5633 76
imp 5634 76
all 5635
imp 5636 76
imp 5637 76
all 5638
imp 5639 76
= 200 8
imp 5641 76
imp 5640 5642
imp 5643 76
imp 5644 76
imp 5518 5645
imp 5646 76
imp 5647 76
all 5648
imp 5649 76
imp 5650 76
all 5651
+ 507 1
s 2242
* 5654 5
s 5655
= 5653 5656
imp 5657 76
all 5658
imp 5659 76
* 1 5656
+ 5661 506
= 17 5662
imp 5663 76
all 5664
imp 5665 76
imp 5666 76
imp 5660 5667
imp 5668 76
= 7 351
imp 5670 76
all 5671
imp 5672 76
imp 3832 819
imp 5674 76
imp 5675 76
all 5676
imp 5677 76
imp 5678 700
imp 5679 76
imp 5680 76
all 5681
imp 5682 76
imp 5683 76
all 5684
imp 5685 76
imp 5686 3283
imp 5687 76
imp 5688 76
all 5689
imp 5690 76
imp 5691 76
all 5692
imp 5693 76
imp 5694 757
imp 5695 76
imp 5696 76
imp 296 5697
imp 5698 76
imp 5699 76
all 5700
imp 5701 76
imp 5702 76
all 5703
imp 5704 76
imp 3764 5705
all 5706
imp 5707 76
imp 3760 5708
imp 5709 76
imp 5710 76
imp 332 5711
imp 5712 76
imp 5713 76
all 5714
imp 5715 76
imp 5716 76
all 5717
imp 5718 76
imp 5719 757
imp 5720 76
imp 5721 76
imp 296 5722
imp 5723 76
imp 5724 76
all 5725
imp 5726 76
imp 5727 76
all 5728
imp 5729 76
imp 5673 5730
all 5731
imp 5732 76
imp 5669 5733
imp 5734 76
imp 5735 76
imp 332 5736
imp 5737 76
imp 5738 76
all 5739
imp 5740 76
imp 5741 76
all 5742
imp 5743 76
s 351
* 5745 5
s 5746
= 333 5747
imp 5748 76
all 5749
imp 5750 76
* 1 5747
+ 5752 99
= 17 5753
imp 5754 76
all 5755
imp 5756 76
imp 5757 76
imp 5751 5758
imp 5759 76
= 7 709
imp 5761 76
all 5762
imp 5763 76
imp 4280 819
imp 5765 76
imp 5766 76
all 5767
imp 5768 76
imp 5769 700
imp 5770 76
imp 5771 76
all 5772
imp 5773 76
imp 5774 76
all 5775
imp 5776 76
imp 5777 4311
imp 5778 76
imp 5779 76
all 5780
imp 5781 76
imp 5782 76
all 5783
imp 5784 76
imp 5785 757
imp 5786 76
imp 5787 76
imp 296 5788
imp 5789 76
imp 5790 76
all 5791
imp 5792 76
imp 5793 76
all 5794
imp 5795 76
imp 4212 5796
all 5797
imp 5798 76
imp 4208 5799
imp 5800 76
imp 5801 76
imp 332 5802
imp 5803 76
imp 5804 76
all 5805
imp 5806 76
imp 5807 76
all 5808
imp 5809 76
imp 5810 757
imp 5811 76
imp 5812 76
imp 296 5813
imp 5814 76
imp 5815 76
all 5816
imp 5817 76
imp 5818 76
all 5819
imp 5820 76
imp 5764 5821
all 5822
imp 5823 76
imp 5760 5824
imp 5825 76
imp 5826 76
imp 332 5827
imp 5828 76
imp 5829 76
all 5830
imp 5831 76
imp 5832 76
all 5833
imp 5834 76
= 333 3117
imp 5836 76
all 5837
imp 5838 76
+ 3122 99
= 17 5840
imp 5841 76
all 5842
imp 5843 76
imp 5844 76
imp 5839 5845
imp 5846 76
= 7 372
imp 5848 76
all 5849
imp 5850 76
imp 4869 819
imp 5852 76
imp 5853 76
all 5854
imp 5855 76
imp 5856 700
imp 5857 76
imp 5858 76
all 5859
imp 5860 76
imp 5861 76
all 5862
imp 5863 76
imp 5864 4900
imp 5865 76
imp 5866 76
all 5867
imp 5868 76
imp 5869 76
all 5870
imp 5871 76
imp 5872 757
imp 5873 76
imp 5874 76
imp 296 5875
imp 5876 76
imp 5877 76
all 5878
imp 5879 76
imp 5880 76
all 5881
imp 5882 76
imp 5851 5883
all 5884
imp 5885 76
imp 5847 5886
imp 5887 76
imp 5888 76
imp 332 5889
imp 5890 76
imp 5891 76
all 5892
imp 5893 76
imp 5894 76
all 5895
imp 5896 76
imp 5897 757
imp 5898 76
imp 5899 76
imp 296 5900
imp 5901 76
imp 5902 76
all 5903
imp 5904 76
imp 5905 76
all 5906
imp 5907 76
imp 2991 5908
all 5909
imp 5910 76
imp 982 5911
imp 5912 76
imp 5913 76
imp 332 5914
imp 5915 76
imp 5916 76
all 5917
imp 5918 76
imp 5919 76
all 5920
imp 5921 76
= 586 372
imp 5923 76
all 5924
imp 5925 76
imp 5926 161
+ 372 1
= 5928 584
imp 5929 76
all 5930
imp 5931 76
+ 388 99
= 5933 367
= 199 436
imp 5935 76
all 5936
imp 5937 76
+ 441 114
= 17 5939
imp 5940 76
all 5941
imp 5942 76
imp 5943 76
imp 5938 5944
imp 5945 76
imp 5946 76
imp 431 5947
imp 5948 76
imp 5949 76
imp 403 5950
imp 5951 76
imp 5952 76
all 5953
imp 5954 76
imp 5955 76
all 5956
imp 5957 76
imp 5958 540
imp 5959 76
imp 5960 76
imp 636 5961
imp 5962 76
imp 5963 76
imp 5934 5964
imp 5965 76
imp 5966 76
all 5967
imp 5968 76
imp 5969 76
all 5970
imp 5971 76
imp 5972 76
all 5973
imp 5974 76
imp 5975 76
all 5976
imp 5977 76
imp 5932 5978
imp 5979 76
imp 5927 5980
imp 5981 76
imp 5982 697
imp 5983 76
imp 5984 76
imp 2567 5985
imp 5986 76
imp 5987 76
all 5988
imp 5989 76
imp 5990 76
all 5991
imp 5992 76
* 1473 372
s 5994
= 7 5995
imp 5996 76
all 5997
imp 5998 76
* 1 5995
+ 6000 5
= 1099 6001
imp 6002 76
all 6003
imp 6004 76
imp 6005 76
imp 5999 6006
imp 6007 76
imp 6008 727
imp 6009 76
imp 6010 76
imp 5993 6011
imp 6012 76
imp 6013 76
all 6014
imp 6015 76
imp 6016 76
all 6017
imp 6018 76
imp 6019 757
imp 6020 76
imp 6021 76
imp 296 6022
imp 6023 76
imp 6024 76
all 6025
imp 6026 76
imp 6027 76
all 6028
imp 6029 76
imp 1295 6030
all 6031
imp 6032 76
imp 1291 6033
imp 6034 76
imp 6035 76
imp 332 6036
imp 6037 76
imp 6038 76
all 6039
imp 6040 76
imp 6041 76
all 6042
imp 6043 76
imp 6044 1679
imp 6045 76
imp 6046 76
imp 5922 6047
imp 6048 76
imp 6049 76
all 6050
imp 6051 76
imp 6052 76
all 6053
imp 6054 76
imp 5835 6055
imp 1079 5504
all 6057
imp 6058 76
imp 1075 6059
imp 6060 76
imp 6061 76
imp 332 6062
imp 6063 76
imp 6064 76
all 6065
imp 6066 76
imp 6067 76
all 6068
imp 6069 76
= 333 646
imp 6071 76
all 6072
imp 6073 76
+ 651 99
= 17 6075
imp 6076 76
all 6077
imp 6078 76
imp 6079 76
imp 6074 6080
imp 6081 76
= 7 1099
imp 6083 76
all 6084
imp 6085 76
+ 2425 1
= 6087 375
imp 6088 76
all 6089
imp 6090 76
imp 6091 161
= 381 404
imp 6093 76
all 6094
imp 6095 76
= 387 1308
v n34
= 147 6098
imp 6099 76
all 6100
imp 6101 76
imp 6102 428
all 6103
all 6104
s 4545
* 6106 5
s 6107
= 432 6108
imp 6109 76
all 6110
imp 6111 76
* 1 6108
+ 6113 200
= 17 6114
imp 6115 76
all 6116
imp 6117 76
imp 6118 76
imp 6112 6119
imp 6120 76
imp 6121 76
imp 6105 6122
imp 6123 76
imp 6124 76
imp 403 6125
imp 6126 76
imp 6127 76
all 6128
imp 6129 76
imp 6130 76
all 6131
imp 6132 76
imp 6133 543
imp 6134 76
imp 6135 76
imp 6097 6136
imp 6137 76
imp 6138 76
all 6139
imp 6140 76
imp 6141 76
all 6142
imp 6143 76
imp 6144 76
all 6145
imp 6146 76
imp 6147 76
all 6148
imp 6149 76
imp 6096 6150
imp 6151 76
imp 6092 6152
imp 6153 76
imp 6154 819
imp 6155 76
imp 6156 76
all 6157
imp 6158 76
imp 6159 700
imp 6160 76
imp 6161 76
all 6162
imp 6163 76
imp 6164 76
all 6165
imp 6166 76
imp 6167 5107
imp 6168 76
imp 6169 76
all 6170
imp 6171 76
imp 6172 76
all 6173
imp 6174 76
imp 6175 757
imp 6176 76
imp 6177 76
imp 296 6178
imp 6179 76
imp 6180 76
all 6181
imp 6182 76
imp 6183 76
all 6184
imp 6185 76
imp 6086 6186
all 6187
imp 6188 76
imp 6082 6189
imp 6190 76
imp 6191 76
imp 332 6192
imp 6193 76
imp 6194 76
all 6195
imp 6196 76
imp 6197 76
all 6198
imp 6199 76
imp 6200 757
imp 6201 76
imp 6202 76
imp 296 6203
imp 6204 76
imp 6205 76
all 6206
imp 6207 76
imp 6208 76
all 6209
imp 6210 76
imp 1275 6211
all 6212
imp 6213 76
imp 1271 6214
imp 6215 76
imp 6216 76
imp 332 6217
imp 6218 76
imp 6219 76
all 6220
imp 6221 76
imp 6222 76
all 6223
imp 6224 76
imp 1773 1618
imp 6226 76
imp 6227 76
all 6228
imp 6229 76
imp 6230 76
all 6231
imp 6232 76
imp 6233 5183
imp 6234 76
imp 6235 76
all 6236
imp 6237 76
imp 6238 76
all 6239
imp 6240 76
imp 6241 757
imp 6242 76
imp 6243 76
imp 296 6244
imp 6245 76
imp 6246 76
all 6247
imp 6248 76
imp 6249 76
all 6250
imp 6251 76
imp 4145 6252
all 6253
imp 6254 76
imp 4141 6255
imp 6256 76
imp 6257 76
imp 332 6258
imp 6259 76
imp 6260 76
all 6261
imp 6262 76
imp 6263 76
all 6264
imp 6265 76
imp 6266 1679
imp 6267 76
imp 6268 76
imp 6225 6269
imp 6270 76
imp 6271 76
all 6272
imp 6273 76
imp 6274 76
all 6275
imp 6276 76
imp 6070 6277
all 6278
imp 1098 5883
all 6280
imp 6281 76
imp 1094 6282
imp 6283 76
imp 6284 76
imp 332 6285
imp 6286 76
imp 6287 76
all 6288
imp 6289 76
imp 6290 76
all 6291
imp 6292 76
imp 6293 757
imp 6294 76
imp 6295 76
imp 296 6296
imp 6297 76
imp 6298 76
all 6299
imp 6300 76
imp 6301 76
all 6302
imp 6303 76
imp 1079 6304
all 6305
imp 6306 76
imp 1075 6307
imp 6308 76
imp 6309 76
imp 332 6310
imp 6311 76
imp 6312 76
all 6313
imp 6314 76
imp 6315 76
all 6316
imp 6317 76
+ 1316 1
= 6319 375
imp 6320 76
all 6321
imp 6322 76
imp 6323 161
= 381 1113
imp 6325 76
all 6326
imp 6327 76
= 387 3776
v n35
= 147 6330
imp 6331 76
all 6332
imp 6333 76
imp 6334 428
all 6335
all 6336
s 4813
* 6338 5
s 6339
= 432 6340
imp 6341 76
all 6342
imp 6343 76
* 1 6340
+ 6345 200
= 17 6346
imp 6347 76
all 6348
imp 6349 76
imp 6350 76
imp 6344 6351
imp 6352 76
imp 6353 76
imp 6337 6354
imp 6355 76
imp 6356 76
imp 403 6357
imp 6358 76
imp 6359 76
all 6360
imp 6361 76
imp 6362 76
all 6363
imp 6364 76
imp 6365 543
imp 6366 76
imp 6367 76
imp 6329 6368
imp 6369 76
imp 6370 76
all 6371
imp 6372 76
imp 6373 76
all 6374
imp 6375 76
imp 6376 76
all 6377
imp 6378 76
imp 6379 76
all 6380
imp 6381 76
imp 6328 6382
imp 6383 76
imp 6324 6384
imp 6385 76
imp 6386 819
imp 6387 76
imp 6388 76
all 6389
imp 6390 76
imp 6391 700
imp 6392 76
imp 6393 76
all 6394
imp 6395 76
imp 6396 76
all 6397
imp 6398 76
* 709 1121
s 6400
= 7 6401
imp 6402 76
all 6403
imp 6404 76
* 1 6401
+ 6406 5
= 404 6407
imp 6408 76
all 6409
imp 6410 76
imp 6411 76
imp 6405 6412
imp 6413 76
imp 6414 727
imp 6415 76
imp 6416 76
imp 6399 6417
imp 6418 76
imp 6419 76
all 6420
imp 6421 76
imp 6422 76
all 6423
imp 6424 76
imp 6425 757
imp 6426 76
imp 6427 76
imp 296 6428
imp 6429 76
imp 6430 76
all 6431
imp 6432 76
imp 6433 76
all 6434
imp 6435 76
imp 1295 6436
all 6437
imp 6438 76
imp 1291 6439
imp 6440 76
imp 6441 76
imp 332 6442
imp 6443 76
imp 6444 76
all 6445
imp 6446 76
imp 6447 76
all 6448
imp 6449 76
imp 6450 757
imp 6451 76
imp 6452 76
imp 296 6453
imp 6454 76
imp 6455 76
all 6456
imp 6457 76
imp 6458 76
all 6459
imp 6460 76
imp 1275 6461
all 6462
imp 6463 76
imp 1271 6464
imp 6465 76
imp 6466 76
imp 332 6467
imp 6468 76
imp 6469 76
all 6470
imp 6471 76
imp 6472 76
all 6473
imp 6474 76
imp 5678 1618
imp 6476 76
imp 6477 76
all 6478
imp 6479 76
imp 6480 76
all 6481
imp 6482 76
* 967 637
s 6484
= 7 6485
imp 6486 76
all 6487
imp 6488 76
* 1 6485
+ 6490 5
= 388 6491
imp 6492 76
all 6493
imp 6494 76
imp 6495 76
imp 6489 6496
imp 6497 76
imp 6498 727
imp 6499 76
imp 6500 76
imp 6483 6501
imp 6502 76
imp 6503 76
all 6504
imp 6505 76
imp 6506 76
all 6507
imp 6508 76
imp 6509 757
imp 6510 76
imp 6511 76
imp 296 6512
imp 6513 76
imp 6514 76
all 6515
imp 6516 76
imp 6517 76
all 6518
imp 6519 76
imp 1472 6520
all 6521
imp 6522 76
imp 1468 6523
imp 6524 76
imp 6525 76
imp 332 6526
imp 6527 76
imp 6528 76
all 6529
imp 6530 76
imp 6531 76
all 6532
imp 6533 76
imp 6534 1679
imp 6535 76
imp 6536 76
imp 6475 6537
imp 6538 76
imp 6539 76
all 6540
imp 6541 76
imp 6542 76
all 6543
imp 6544 76
imp 6318 6545
all 6546
all 6547
imp 1710 5107
imp 6549 76
imp 6550 76
all 6551
imp 6552 76
imp 6553 76
all 6554
imp 6555 76
imp 6556 757
imp 6557 76
imp 6558 76
imp 296 6559
imp 6560 76
imp 6561 76
all 6562
imp 6563 76
imp 6564 76
all 6565
imp 6566 76
imp 1098 6567
all 6568
imp 6569 76
imp 1094 6570
imp 6571 76
imp 6572 76
imp 332 6573
imp 6574 76
imp 6575 76
all 6576
imp 6577 76
imp 6578 76
all 6579
imp 6580 76
imp 6581 757
imp 6582 76
imp 6583 76
imp 296 6584
imp 6585 76
imp 6586 76
all 6587
imp 6588 76
imp 6589 76
all 6590
imp 6591 76
imp 1079 6592
all 6593
imp 6594 76
imp 1075 6595
imp 6596 76
imp 6597 76
imp 332 6598
imp 6599 76
imp 6600 76
all 6601
imp 6602 76
imp 6603 76
all 6604
imp 6605 76
* 709 404
s 6607
= 7 6608
imp 6609 76
all 6610
imp 6611 76
* 1 6608
+ 6613 5
= 1113 6614
imp 6615 76
all 6616
imp 6617 76
imp 6618 76
imp 6612 6619
imp 6620 76
imp 6621 727
imp 6622 76
imp 6623 76
imp 1781 6624
imp 6625 76
imp 6626 76
all 6627
imp 6628 76
imp 6629 76
all 6630
imp 6631 76
imp 6632 757
imp 6633 76
imp 6634 76
imp 296 6635
imp 6636 76
imp 6637 76
all 6638
imp 6639 76
imp 6640 76
all 6641
imp 6642 76
imp 1295 6643
all 6644
imp 6645 76
imp 1291 6646
imp 6647 76
imp 6648 76
imp 332 6649
imp 6650 76
imp 6651 76
all 6652
imp 6653 76
imp 6654 76
all 6655
imp 6656 76
imp 6657 757
imp 6658 76
imp 6659 76
imp 296 6660
imp 6661 76
imp 6662 76
all 6663
imp 6664 76
imp 6665 76
all 6666
imp 6667 76
imp 1275 6668
all 6669
imp 6670 76
imp 1271 6671
imp 6672 76
imp 6673 76
imp 332 6674
imp 6675 76
imp 6676 76
all 6677
imp 6678 76
imp 6679 76
all 6680
imp 6681 76
* 967 388
s 6683
= 7 6684
imp 6685 76
all 6686
imp 6687 76
* 1 6684
+ 6689 5
= 1111 6690
imp 6691 76
all 6692
imp 6693 76
imp 6694 76
imp 6688 6695
imp 6696 76
imp 6697 727
imp 6698 76
imp 6699 76
imp 1852 6700
imp 6701 76
imp 6702 76
all 6703
imp 6704 76
imp 6705 76
all 6706
imp 6707 76
imp 6708 757
imp 6709 76
imp 6710 76
imp 296 6711
imp 6712 76
imp 6713 76
all 6714
imp 6715 76
imp 6716 76
all 6717
imp 6718 76
imp 1472 6719
all 6720
imp 6721 76
imp 1468 6722
imp 6723 76
imp 6724 76
imp 332 6725
imp 6726 76
imp 6727 76
all 6728
imp 6729 76
imp 6730 76
all 6731
imp 6732 76
imp 6733 1679
imp 6734 76
imp 6735 76
imp 6682 6736
imp 6737 76
imp 6738 76
all 6739
imp 6740 76
imp 6741 76
all 6742
imp 6743 76
imp 6606 6744
all 6745
all 6746
all 6747
= 404 1191
imp 6749 76
all 6750
imp 6751 76
imp 6752 76
imp 1189 6753
imp 6754 76
imp 6755 727
imp 6756 76
imp 6757 76
imp 1710 6758
imp 6759 76
imp 6760 76
all 6761
imp 6762 76
imp 6763 76
all 6764
imp 6765 76
imp 6766 757
imp 6767 76
imp 6768 76
imp 296 6769
imp 6770 76
imp 6771 76
all 6772
imp 6773 76
imp 6774 76
all 6775
imp 6776 76
imp 1098 6777
all 6778
imp 6779 76
imp 1094 6780
imp 6781 76
imp 6782 76
imp 332 6783
imp 6784 76
imp 6785 76
all 6786
imp 6787 76
imp 6788 76
all 6789
imp 6790 76
imp 6791 757
imp 6792 76
imp 6793 76
imp 296 6794
imp 6795 76
imp 6796 76
all 6797
imp 6798 76
imp 6799 76
all 6800
imp 6801 76
imp 1079 6802
all 6803
imp 6804 76
imp 1075 6805
imp 6806 76
imp 6807 76
imp 332 6808
imp 6809 76
imp 6810 76
all 6811
imp 6812 76
imp 6813 76
all 6814
imp 6815 76
= 2417 1385
imp 6817 76
all 6818
imp 6819 76
imp 6820 76
imp 1383 6821
imp 6822 76
imp 6823 727
imp 6824 76
imp 6825 76
imp 1781 6826
imp 6827 76
imp 6828 76
all 6829
imp 6830 76
imp 6831 76
all 6832
imp 6833 76
imp 6834 757
imp 6835 76
imp 6836 76
imp 296 6837
imp 6838 76
imp 6839 76
all 6840
imp 6841 76
imp 6842 76
all 6843
imp 6844 76
imp 1295 6845
all 6846
imp 6847 76
imp 1291 6848
imp 6849 76
imp 6850 76
imp 332 6851
imp 6852 76
imp 6853 76
all 6854
imp 6855 76
imp 6856 76
all 6857
imp 6858 76
imp 6859 757
imp 6860 76
imp 6861 76
imp 296 6862
imp 6863 76
imp 6864 76
all 6865
imp 6866 76
imp 6867 76
all 6868
imp 6869 76
imp 1275 6870
all 6871
imp 6872 76
imp 1271 6873
imp 6874 76
imp 6875 76
imp 332 6876
imp 6877 76
imp 6878 76
all 6879
imp 6880 76
imp 6881 76
all 6882
imp 6883 76
= 2415 1634
imp 6885 76
all 6886
imp 6887 76
imp 6888 76
imp 1632 6889
imp 6890 76
imp 6891 727
imp 6892 76
imp 6893 76
imp 1852 6894
imp 6895 76
imp 6896 76
all 6897
imp 6898 76
imp 6899 76
all 6900
imp 6901 76
imp 6902 757
imp 6903 76
imp 6904 76
imp 296 6905
imp 6906 76
imp 6907 76
all 6908
imp 6909 76
imp 6910 76
all 6911
imp 6912 76
imp 1472 6913
all 6914
imp 6915 76
imp 1468 6916
imp 6917 76
imp 6918 76
imp 332 6919
imp 6920 76
imp 6921 76
all 6922
imp 6923 76
imp 6924 76
all 6925
imp 6926 76
imp 6927 1679
imp 6928 76
imp 6929 76
imp 6884 6930
imp 6931 76
imp 6932 76
all 6933
imp 6934 76
imp 6935 76
all 6936
imp 6937 76
imp 6816 6938
all 6939
all 6940
all 6941
all 6942
spec 1902 375 3417
spec 6943 584 6944
spec 6748 506 6945
spec 6548 506 6946
spec 6279 200 6947
spec 6056 99 6948
mp 5744 6949 3417
+ 200 99
= 6951 114
+ 506 114
= 6953 200
* 201 1099
s 6955
= 147 6956
imp 6957 76
all 6958
imp 6959 76
* 1 6956
+ 6961 17
= 637 6962
imp 6963 76
all 6964
imp 6965 76
imp 6966 76
imp 6960 6967
imp 6968 76
= 374 200
imp 6970 76
all 6971
imp 6972 76
imp 6973 161
= 918 372
imp 6975 76
all 6976
imp 6977 76
= 923 388
imp 461 997
imp 6980 76
imp 6981 76
imp 6979 6982
imp 6983 76
imp 6984 76
all 6985
imp 6986 76
imp 6987 76
all 6988
imp 6989 76
imp 6990 76
all 6991
imp 6992 76
imp 6993 76
all 6994
imp 6995 76
imp 6978 6996
imp 6997 76
imp 6974 6998
imp 6999 76
imp 7000 727
imp 7001 76
imp 7002 76
imp 6969 7003
imp 7004 76
imp 7005 76
all 7006
imp 7007 76
imp 7008 76
all 7009
imp 7010 76
imp 7011 757
imp 7012 76
imp 7013 76
imp 296 7014
imp 7015 76
imp 7016 76
all 7017
imp 7018 76
imp 7019 76
all 7020
imp 7021 76
imp 1295 7022
all 7023
imp 7024 76
imp 2173 7025
imp 7026 76
imp 7027 76
imp 332 7028
imp 7029 76
imp 7030 76
all 7031
imp 7032 76
imp 7033 76
all 7034
imp 7035 76
* 1276 470
s 7037
= 147 7038
imp 7039 76
all 7040
imp 7041 76
* 1 7038
+ 7043 17
= 598 7044
imp 7045 76
all 7046
imp 7047 76
imp 7048 76
imp 7042 7049
imp 7050 76
+ 609 1
= 7052 587
imp 7053 76
all 7054
imp 7055 76
imp 7056 161
= 593 608
imp 7058 76
all 7059
imp 7060 76
= 599 462
= 432 1566
imp 7063 76
all 7064
imp 7065 76
+ 1571 200
= 17 7067
imp 7068 76
all 7069
imp 7070 76
imp 7071 76
imp 7066 7072
imp 7073 76
imp 7074 76
imp 1564 7075
imp 7076 76
imp 7077 76
imp 403 7078
imp 7079 76
imp 7080 76
all 7081
imp 7082 76
imp 7083 76
all 7084
imp 7085 76
imp 7086 674
imp 7087 76
imp 7088 76
imp 7062 7089
imp 7090 76
imp 7091 76
all 7092
imp 7093 76
imp 7094 76
all 7095
imp 7096 76
imp 7097 76
all 7098
imp 7099 76
imp 7100 76
all 7101
imp 7102 76
imp 7061 7103
imp 7104 76
imp 7057 7105
imp 7106 76
imp 7107 727
imp 7108 76
imp 7109 76
imp 7051 7110
imp 7111 76
imp 7112 76
all 7113
imp 7114 76
imp 7115 76
all 7116
imp 7117 76
= 506 8
imp 7119 76
imp 7118 7120
imp 7121 76
imp 7122 76
imp 7036 7123
imp 7124 76
imp 7125 76
all 7126
imp 7127 76
imp 7128 76
all 7129
s 709
* 7131 5
s 7132
= 586 7133
imp 7134 76
all 7135
imp 7136 76
* 1 7133
+ 7138 584
= 17 7139
imp 7140 76
all 7141
imp 7142 76
imp 7143 76
imp 7137 7144
imp 7145 76
= 7 967
imp 7147 76
all 7148
imp 7149 76
* 201 716
s 7151
= 147 7152
imp 7153 76
all 7154
imp 7155 76
* 1 7152
+ 7157 17
= 372 7158
imp 7159 76
all 7160
imp 7161 76
imp 7162 76
imp 7156 7163
imp 7164 76
= 1474 200
imp 7166 76
all 7167
imp 7168 76
imp 7169 161
= 918 462
imp 7171 76
all 7172
imp 7173 76
= 923 1099
imp 1519 997
imp 7176 76
imp 7177 76
imp 7175 7178
imp 7179 76
imp 7180 76
all 7181
imp 7182 76
imp 7183 76
all 7184
imp 7185 76
imp 7186 76
all 7187
imp 7188 76
imp 7189 76
all 7190
imp 7191 76
imp 7174 7192
imp 7193 76
imp 7170 7194
imp 7195 76
imp 7196 727
imp 7197 76
imp 7198 76
imp 7165 7199
imp 7200 76
imp 7201 76
all 7202
imp 7203 76
imp 7204 76
all 7205
imp 7206 76
imp 7207 757
imp 7208 76
imp 7209 76
imp 296 7210
imp 7211 76
imp 7212 76
all 7213
imp 7214 76
imp 7215 76
all 7216
imp 7217 76
imp 7150 7218
all 7219
imp 7220 76
imp 7146 7221
imp 7222 76
imp 7223 76
imp 332 7224
imp 7225 76
imp 7226 76
all 7227
imp 7228 76
imp 7229 76
all 7230
imp 7231 76
s 967
* 7233 5
s 7234
= 333 7235
imp 7236 76
all 7237
imp 7238 76
* 1 7235
+ 7240 99
= 17 7241
imp 7242 76
all 7243
imp 7244 76
imp 7245 76
imp 7239 7246
imp 7247 76
= 7 1276
imp 7249 76
all 7250
imp 7251 76
* 201 372
s 7253
= 147 7254
imp 7255 76
all 7256
imp 7257 76
* 1 7254
+ 7259 17
= 1099 7260
imp 7261 76
all 7262
imp 7263 76
imp 7264 76
imp 7258 7265
imp 7266 76
= 3904 200
imp 7268 76
all 7269
imp 7270 76
imp 7271 161
= 918 716
imp 7273 76
all 7274
imp 7275 76
= 923 637
imp 3949 997
imp 7278 76
imp 7279 76
imp 7277 7280
imp 7281 76
imp 7282 76
all 7283
imp 7284 76
imp 7285 76
all 7286
imp 7287 76
imp 7288 76
all 7289
imp 7290 76
imp 7291 76
all 7292
imp 7293 76
imp 7276 7294
imp 7295 76
imp 7272 7296
imp 7297 76
imp 7298 727
imp 7299 76
imp 7300 76
imp 7267 7301
imp 7302 76
imp 7303 76
all 7304
imp 7305 76
imp 7306 76
all 7307
imp 7308 76
imp 7309 757
imp 7310 76
imp 7311 76
imp 296 7312
imp 7313 76
imp 7314 76
all 7315
imp 7316 76
imp 7317 76
all 7318
imp 7319 76
imp 7252 7320
all 7321
imp 7322 76
imp 7248 7323
imp 7324 76
imp 7325 76
imp 332 7326
imp 7327 76
imp 7328 76
all 7329
imp 7330 76
imp 7331 76
all 7332
imp 7333 76
= 199 611
imp 7335 76
all 7336
imp 7337 76
+ 616 114
= 17 7339
imp 7340 76
all 7341
imp 7342 76
imp 7343 76
imp 7338 7344
imp 7345 76
* 201 637
s 7347
= 147 7348
imp 7349 76
all 7350
imp 7351 76
* 1 7348
+ 7353 17
= 388 7354
imp 7355 76
all 7356
imp 7357 76
imp 7358 76
imp 7352 7359
imp 7360 76
= 1101 200
imp 7362 76
all 7363
imp 7364 76
imp 7365 161
= 918 1099
imp 7367 76
all 7368
imp 7369 76
= 923 1111
imp 1149 997
imp 7372 76
imp 7373 76
imp 7371 7374
imp 7375 76
imp 7376 76
all 7377
imp 7378 76
imp 7379 76
all 7380
imp 7381 76
imp 7382 76
all 7383
imp 7384 76
imp 7385 76
all 7386
imp 7387 76
imp 7370 7388
imp 7389 76
imp 7366 7390
imp 7391 76
imp 7392 727
imp 7393 76
imp 7394 76
imp 7361 7395
imp 7396 76
imp 7397 76
all 7398
imp 7399 76
imp 7400 76
all 7401
imp 7402 76
imp 7403 757
imp 7404 76
imp 7405 76
imp 296 7406
imp 7407 76
imp 7408 76
all 7409
imp 7410 76
imp 7411 76
all 7412
imp 7413 76
imp 4145 7414
all 7415
imp 7416 76
imp 7346 7417
imp 7418 76
imp 7419 76
imp 332 7420
imp 7421 76
imp 7422 76
all 7423
imp 7424 76
imp 7425 76
all 7426
imp 7427 76
= 147 4048
imp 7429 76
all 7430
imp 7431 76
+ 4053 17
= 462 7433
imp 7434 76
all 7435
imp 7436 76
imp 7437 76
imp 7432 7438
imp 7439 76
+ 471 1
= 7441 608
imp 7442 76
all 7443
imp 7444 76
imp 7445 161
= 1551 470
imp 7447 76
all 7448
imp 7449 76
= 1556 716
= 147 1111
imp 7452 76
all 7453
imp 7454 76
imp 7455 428
all 7456
all 7457
* 2404 5
s 7459
= 432 7460
imp 7461 76
all 7462
imp 7463 76
* 1 7460
+ 7465 200
= 17 7466
imp 7467 76
all 7468
imp 7469 76
imp 7470 76
imp 7464 7471
imp 7472 76
imp 7473 76
imp 7458 7474
imp 7475 76
imp 7476 76
imp 403 7477
imp 7478 76
imp 7479 76
all 7480
imp 7481 76
imp 7482 76
all 7483
imp 7484 76
imp 7485 1594
imp 7486 76
imp 7487 76
imp 7451 7488
imp 7489 76
imp 7490 76
all 7491
imp 7492 76
imp 7493 76
all 7494
imp 7495 76
imp 7496 76
all 7497
imp 7498 76
imp 7499 76
all 7500
imp 7501 76
imp 7450 7502
imp 7503 76
imp 7446 7504
imp 7505 76
imp 7506 727
imp 7507 76
imp 7508 76
imp 7440 7509
imp 7510 76
imp 7511 76
all 7512
imp 7513 76
imp 7514 76
all 7515
imp 7516 76
imp 7517 1679
imp 7518 76
imp 7519 76
imp 7428 7520
imp 7521 76
imp 7522 76
all 7523
imp 7524 76
imp 7525 76
all 7526
imp 7527 76
imp 7334 7528
imp 1079 7022
all 7530
imp 7531 76
imp 1075 7532
imp 7533 76
imp 7534 76
imp 332 7535
imp 7536 76
imp 7537 76
all 7538
imp 7539 76
imp 7540 76
all 7541
imp 7542 76
* 201 388
s 7544
= 147 7545
imp 7546 76
all 7547
imp 7548 76
* 1 7545
+ 7550 17
= 1111 7551
imp 7552 76
all 7553
imp 7554 76
imp 7555 76
imp 7549 7556
imp 7557 76
= 2405 200
imp 7559 76
all 7560
imp 7561 76
imp 7562 161
= 918 637
imp 7564 76
all 7565
imp 7566 76
= 923 2415
imp 2452 997
imp 7569 76
imp 7570 76
imp 7568 7571
imp 7572 76
imp 7573 76
all 7574
imp 7575 76
imp 7576 76
all 7577
imp 7578 76
imp 7579 76
all 7580
imp 7581 76
imp 7582 76
all 7583
imp 7584 76
imp 7567 7585
imp 7586 76
imp 7563 7587
imp 7588 76
imp 7589 727
imp 7590 76
imp 7591 76
imp 7558 7592
imp 7593 76
imp 7594 76
all 7595
imp 7596 76
imp 7597 76
all 7598
imp 7599 76
imp 7600 757
imp 7601 76
imp 7602 76
imp 296 7603
imp 7604 76
imp 7605 76
all 7606
imp 7607 76
imp 7608 76
all 7609
imp 7610 76
imp 1275 7611
all 7612
imp 7613 76
imp 1271 7614
imp 7615 76
imp 7616 76
imp 332 7617
imp 7618 76
imp 7619 76
all 7620
imp 7621 76
imp 7622 76
all 7623
imp 7624 76
* 507 462
s 7626
= 147 7627
imp 7628 76
all 7629
imp 7630 76
* 1 7627
+ 7632 17
= 716 7633
imp 7634 76
all 7635
imp 7636 76
imp 7637 76
imp 7631 7638
imp 7639 76
= 2768 506
imp 7641 76
all 7642
imp 7643 76
imp 7644 161
= 2148 598
imp 7646 76
all 7647
imp 7648 76
= 2153 372
imp 2812 2188
imp 7651 76
imp 7652 76
imp 7650 7653
imp 7654 76
imp 7655 76
all 7656
imp 7657 76
imp 7658 76
all 7659
imp 7660 76
imp 7661 76
all 7662
imp 7663 76
imp 7664 76
all 7665
imp 7666 76
imp 7649 7667
imp 7668 76
imp 7645 7669
imp 7670 76
imp 7671 727
imp 7672 76
imp 7673 76
imp 7640 7674
imp 7675 76
imp 7676 76
all 7677
imp 7678 76
imp 7679 76
all 7680
imp 7681 76
imp 7682 1679
imp 7683 76
imp 7684 76
imp 7625 7685
imp 7686 76
imp 7687 76
all 7688
imp 7689 76
imp 7690 76
all 7691
imp 7692 76
imp 7543 7693
all 7694
imp 7361 1987
imp 7696 76
imp 7697 76
all 7698
imp 7699 76
imp 7700 76
all 7701
imp 7702 76
imp 7703 757
imp 7704 76
imp 7705 76
imp 296 7706
imp 7707 76
imp 7708 76
all 7709
imp 7710 76
imp 7711 76
all 7712
imp 7713 76
imp 1079 7714
all 7715
imp 7716 76
imp 1075 7717
imp 7718 76
imp 7719 76
imp 332 7720
imp 7721 76
imp 7722 76
all 7723
imp 7724 76
imp 7725 76
all 7726
imp 7727 76
* 201 1111
s 7729
= 147 7730
imp 7731 76
all 7732
imp 7733 76
* 1 7730
+ 7735 17
= 2415 7736
imp 7737 76
all 7738
imp 7739 76
imp 7740 76
imp 7734 7741
imp 7742 76
imp 7743 2094
imp 7744 76
imp 7745 76
all 7746
imp 7747 76
imp 7748 76
all 7749
imp 7750 76
imp 7751 757
imp 7752 76
imp 7753 76
imp 296 7754
imp 7755 76
imp 7756 76
all 7757
imp 7758 76
imp 7759 76
all 7760
imp 7761 76
imp 1275 7762
all 7763
imp 7764 76
imp 1271 7765
imp 7766 76
imp 7767 76
imp 332 7768
imp 7769 76
imp 7770 76
all 7771
imp 7772 76
imp 7773 76
all 7774
imp 7775 76
* 507 716
s 7777
= 147 7778
imp 7779 76
all 7780
imp 7781 76
* 1 7778
+ 7783 17
= 372 7784
imp 7785 76
all 7786
imp 7787 76
imp 7788 76
imp 7782 7789
imp 7790 76
imp 7791 2212
imp 7792 76
imp 7793 76
all 7794
imp 7795 76
imp 7796 76
all 7797
imp 7798 76
imp 7799 1679
imp 7800 76
imp 7801 76
imp 7776 7802
imp 7803 76
imp 7804 76
all 7805
imp 7806 76
imp 7807 76
all 7808
imp 7809 76
imp 7728 7810
all 7811
all 7812
= 1111 1911
imp 7814 76
all 7815
imp 7816 76
imp 7817 76
imp 1909 7818
imp 7819 76
imp 7820 1987
imp 7821 76
imp 7822 76
all 7823
imp 7824 76
imp 7825 76
all 7826
imp 7827 76
imp 7828 757
imp 7829 76
imp 7830 76
imp 296 7831
imp 7832 76
imp 7833 76
all 7834
imp 7835 76
imp 7836 76
all 7837
imp 7838 76
imp 1079 7839
all 7840
imp 7841 76
imp 1075 7842
imp 7843 76
imp 7844 76
imp 332 7845
imp 7846 76
imp 7847 76
all 7848
imp 7849 76
imp 7850 76
all 7851
imp 7852 76
= 433 2028
imp 7854 76
all 7855
imp 7856 76
imp 7857 76
imp 2026 7858
imp 7859 76
imp 7860 2094
imp 7861 76
imp 7862 76
all 7863
imp 7864 76
imp 7865 76
all 7866
imp 7867 76
imp 7868 757
imp 7869 76
imp 7870 76
imp 296 7871
imp 7872 76
imp 7873 76
all 7874
imp 7875 76
imp 7876 76
all 7877
imp 7878 76
imp 1275 7879
all 7880
imp 7881 76
imp 1271 7882
imp 7883 76
imp 7884 76
imp 332 7885
imp 7886 76
imp 7887 76
all 7888
imp 7889 76
imp 7890 76
all 7891
imp 7892 76
= 1099 2135
imp 7894 76
all 7895
imp 7896 76
imp 7897 76
imp 2133 7898
imp 7899 76
imp 7900 2212
imp 7901 76
imp 7902 76
all 7903
imp 7904 76
imp 7905 76
all 7906
imp 7907 76
imp 7908 1679
imp 7909 76
imp 7910 76
imp 7893 7911
imp 7912 76
imp 7913 76
all 7914
imp 7915 76
imp 7916 76
all 7917
imp 7918 76
imp 7853 7919
all 7920
all 7921
all 7922
spec 2236 367 3417
spec 7923 350 7924
spec 7813 375 7925
spec 7695 584 7926
spec 7529 114 7927
mp 7232 7928 3417
+ 584 200
= 7930 506
+ 375 506
= 7932 584
+ 200 5
= 7934 99
= 115 17
+ 1 584
= 7937 375
+ 200 114
= 1 350
refl 375
law 7941
subst 7940 375 7939 3417 7942
+ 506 200
+ 7944 584
= 7945 1
+ 99 17
= 1 375
refl 584
law 7949
subst 7948 584 7947 3417 7950
+ 7944 1
+ 114 99
= 7952 7953
= 1 584
refl 506
law 7956
subst 7955 506 8 3417 7957
+ 7944 18
= 7959 1
+ 7934 115
+ 506 17
+ 7962 7934
= 7963 1
refl 7947
law 7965
+ 1 7934
= 7967 7953
= 1 7962
refl 7934
law 7970
subst 7969 7934 99 3417 7971
= 115 7953
= 1 7934
refl 115
law 7975
subst 7974 115 17 3417 7976
subst 7973 17 115 7977 7966
subst 7968 99 7934 7972 7978
subst 7964 7947 7947 7966 7979
+ 114 200
+ 5 7981
+ 1 7982
= 1 7963
+ 5 200
+ 1 114
+ 7985 7986
+ 17 506
+ 7988 7985
= 7989 1
+ 1 7981
+ 5 7991
+ 99 8
+ 5 100
= 7993 7994
all 7995
spec 34 5 3417
spec 7996 1 7997
spec 32 7981 7998
+ 200 7986
+ 5 8000
+ 506 7985
+ 17 8002
= 8003 25
= 8002 1
+ 1 7939
+ 5 7944
= 8007 8
+ 1 506
= 2148 8009
spec 15 200 3417
spec 8010 114 8011
refl 8006
law 8013
subst 8008 7939 7981 8012 8014
+ 506 8
+ 5 2148
= 8016 8017
+ 584 8
+ 584 1
+ 5 8020
= 8019 8021
all 8022
spec 34 200 3417
spec 8023 1 8024
spec 8018 114 8025
subst 8005 8006 7991 8015 8026
refl 8001
law 8028
subst 8004 8000 7991 8027 8029
+ 7988 1
+ 17 2148
= 8031 8032
+ 122 1
= 8034 7993
all 8035
spec 23 5 3417
spec 8036 200 8037
spec 8033 7986 8038
subst 7990 8001 7992 8030 8039
subst 7990 7992 7983 7999 8040
+ 7985 115
+ 7988 7934
= 8043 8031
+ 1 200
= 918 8045
spec 15 114 3417
spec 8046 1 8047
refl 8042
law 8049
subst 8044 115 7986 8048 8050
= 7963 7967
spec 8010 5 8011
refl 7961
law 8054
subst 8052 7934 7985 8053 8055
subst 7964 8042 7987 8051 8056
subst 7964 7987 7983 8041 8057
subst 7984 7961 7983 8058 8055
+ 7981 13
+ 200 506
+ 5 17
+ 8061 8062
= 8063 1
+ 1 7985
+ 114 8065
+ 5 7988
+ 200 8067
= 8068 1
+ 114 7985
+ 1 8070
+ 200 7988
+ 5 8072
= 8073 8
+ 200 25
+ 17 918
= 8075 8076
all 8018
spec 34 114 3417
spec 8078 5 8079
spec 8077 200 8080
refl 8071
law 8082
subst 8074 8070 7982 8081 8083
+ 200 8
+ 5 918
= 8085 8086
spec 8078 1 8079
spec 8087 7985 8088
subst 8069 8071 7983 8084 8089
+ 200 13
+ 114 8091
+ 506 8062
+ 200 8093
= 8094 918
= 8093 1
+ 5 7962
= 8097 8
refl 7967
law 8099
subst 8098 7934 7985 8053 8100
spec 8018 5 8025
subst 8096 7967 8065 8101 8102
refl 8092
law 8104
subst 8095 8091 8065 8103 8105
+ 8061 1
+ 200 2148
= 8107 8108
+ 506 5
+ 8110 1
= 8111 8016
all 8112
spec 23 114 3417
spec 8113 200 8114
spec 8109 13 8115
subst 8064 8092 8066 8106 8116
subst 8064 8066 7983 8090 8117
+ 7981 8
+ 8061 18
= 8120 8107
= 25 42
spec 15 5 3417
spec 8122 1 8123
refl 8119
law 8125
subst 8121 8 13 8124 8126
+ 1 18
= 7959 8128
+ 7939 8
refl 8130
law 8131
subst 8129 7939 7981 8012 8132
subst 7960 8119 8060 8127 8133
subst 7960 8060 7983 8118 8134
subst 7960 7983 7961 8059 8135
subst 7960 7961 7947 7980 8136
subst 7954 8 506 7958 8137
subst 7946 7947 584 7951 8138
subst 7938 7939 375 7943 8139
intro 8140
= 586 1099
imp 8142 76
all 8143
imp 8144 76
imp 8145 161
+ 1099 1
= 8147 584
imp 8148 76
all 8149
imp 8150 76
+ 1111 99
= 8152 367
= 199 1124
imp 8154 76
all 8155
imp 8156 76
+ 1129 114
= 17 8158
imp 8159 76
all 8160
imp 8161 76
imp 8162 76
imp 8157 8163
imp 8164 76
imp 8165 76
imp 1120 8166
imp 8167 76
imp 8168 76
imp 403 8169
imp 8170 76
imp 8171 76
all 8172
imp 8173 76
imp 8174 76
all 8175
imp 8176 76
imp 8177 540
imp 8178 76
imp 8179 76
imp 636 8180
imp 8181 76
imp 8182 76
imp 8153 8183
imp 8184 76
imp 8185 76
all 8186
imp 8187 76
imp 8188 76
all 8189
imp 8190 76
imp 8191 76
all 8192
imp 8193 76
imp 8194 76
all 8195
imp 8196 76
imp 8151 8197
imp 8198 76
imp 8146 8199
imp 8200 76
imp 8201 697
imp 8202 76
imp 8203 76
imp 1773 8204
imp 8205 76
imp 8206 76
all 8207
imp 8208 76
imp 8209 76
all 8210
imp 8211 76
* 3115 1099
s 8213
= 7 8214
imp 8215 76
all 8216
imp 8217 76
* 1 8214
+ 8219 5
= 637 8220
imp 8221 76
all 8222
imp 8223 76
imp 8224 76
imp 8218 8225
imp 8226 76
imp 8227 727
imp 8228 76
imp 8229 76
imp 8212 8230
imp 8231 76
imp 8232 76
all 8233
imp 8234 76
imp 8235 76
all 8236
imp 8237 76
imp 8238 757
imp 8239 76
imp 8240 76
imp 296 8241
imp 8242 76
imp 8243 76
all 8244
imp 8245 76
imp 8246 76
all 8247
imp 8248 76
imp 4145 8249
all 8250
imp 8251 76
imp 624 8252
imp 8253 76
imp 8254 76
imp 332 8255
imp 8256 76
imp 8257 76
all 8258
imp 8259 76
imp 8260 76
all 8261
imp 8262 76
= 586 611
imp 8264 76
all 8265
imp 8266 76
+ 616 584
= 17 8268
imp 8269 76
all 8270
imp 8271 76
imp 8272 76
imp 8267 8273
imp 8274 76
imp 1369 8204
imp 8276 76
imp 8277 76
all 8278
imp 8279 76
imp 8280 76
all 8281
imp 8282 76
imp 8283 8230
imp 8284 76
imp 8285 76
all 8286
imp 8287 76
imp 8288 76
all 8289
imp 8290 76
imp 8291 757
imp 8292 76
imp 8293 76
imp 296 8294
imp 8295 76
imp 8296 76
all 8297
imp 8298 76
imp 8299 76
all 8300
imp 8301 76
imp 4145 8302
all 8303
imp 8304 76
imp 8275 8305
imp 8306 76
imp 8307 76
imp 332 8308
imp 8309 76
imp 8310 76
all 8311
imp 8312 76
imp 8313 76
all 8314
imp 8315 76
= 1919 709
imp 8317 76
all 8318
imp 8319 76
= 3097 967
imp 8321 76
all 8322
imp 8323 76
= 2317 473
imp 8325 76
all 8326
imp 8327 76
+ 478 375
= 17 8329
imp 8330 76
all 8331
imp 8332 76
imp 8333 76
imp 8328 8334
imp 8335 76
= 586 637
imp 8337 76
all 8338
imp 8339 76
imp 8340 161
+ 637 1
= 8342 584
imp 8343 76
all 8344
imp 8345 76
+ 2415 99
= 8347 367
= 199 2427
imp 8349 76
all 8350
imp 8351 76
+ 2432 114
= 17 8353
imp 8354 76
all 8355
imp 8356 76
imp 8357 76
imp 8352 8358
imp 8359 76
imp 8360 76
imp 2424 8361
imp 8362 76
imp 8363 76
imp 403 8364
imp 8365 76
imp 8366 76
all 8367
imp 8368 76
imp 8369 76
all 8370
imp 8371 76
imp 8372 540
imp 8373 76
imp 8374 76
imp 636 8375
imp 8376 76
imp 8377 76
imp 8348 8378
imp 8379 76
imp 8380 76
all 8381
imp 8382 76
imp 8383 76
all 8384
imp 8385 76
imp 8386 76
all 8387
imp 8388 76
imp 8389 76
all 8390
imp 8391 76
imp 8346 8392
imp 8393 76
imp 8341 8394
imp 8395 76
imp 8396 697
imp 8397 76
imp 8398 76
imp 3837 8399
imp 8400 76
imp 8401 76
all 8402
imp 8403 76
imp 8404 76
all 8405
imp 8406 76
* 373 637
s 8408
= 7 8409
imp 8410 76
all 8411
imp 8412 76
* 1 8409
+ 8414 5
= 388 8415
imp 8416 76
all 8417
imp 8418 76
imp 8419 76
imp 8413 8420
imp 8421 76
imp 8422 727
imp 8423 76
imp 8424 76
imp 8407 8425
imp 8426 76
imp 8427 76
all 8428
imp 8429 76
imp 8430 76
all 8431
imp 8432 76
imp 8433 757
imp 8434 76
imp 8435 76
imp 296 8436
imp 8437 76
imp 8438 76
all 8439
imp 8440 76
imp 8441 76
all 8442
imp 8443 76
imp 3764 8444
all 8445
imp 8446 76
imp 8336 8447
imp 8448 76
imp 8449 76
imp 332 8450
imp 8451 76
imp 8452 76
all 8453
imp 8454 76
imp 8455 76
all 8456
imp 8457 76
= 5653 473
imp 8459 76
all 8460
imp 8461 76
+ 478 506
= 17 8463
imp 8464 76
all 8465
imp 8466 76
imp 8467 76
imp 8462 8468
imp 8469 76
imp 5678 8399
imp 8471 76
imp 8472 76
all 8473
imp 8474 76
imp 8475 76
all 8476
imp 8477 76
imp 8478 8425
imp 8479 76
imp 8480 76
all 8481
imp 8482 76
imp 8483 76
all 8484
imp 8485 76
imp 8486 757
imp 8487 76
imp 8488 76
imp 296 8489
imp 8490 76
imp 8491 76
all 8492
imp 8493 76
imp 8494 76
all 8495
imp 8496 76
imp 3764 8497
all 8498
imp 8499 76
imp 8470 8500
imp 8501 76
imp 8502 76
imp 332 8503
imp 8504 76
imp 8505 76
all 8506
imp 8507 76
imp 8508 76
all 8509
imp 8510 76
= 918 99
imp 7517 8512
imp 8511 8513
imp 8458 8514
imp 8324 8515
= 2036 1276
imp 8517 76
all 8518
imp 8519 76
= 912 934
imp 8521 76
all 8522
imp 8523 76
+ 939 350
= 17 8525
imp 8526 76
all 8527
imp 8528 76
imp 8529 76
imp 8524 8530
imp 8531 76
= 586 388
imp 8533 76
all 8534
imp 8535 76
imp 8536 161
+ 388 1
= 8538 584
imp 8539 76
all 8540
imp 8541 76
+ 433 99
= 8543 367
= 199 1318
imp 8545 76
all 8546
imp 8547 76
+ 1323 114
= 17 8549
imp 8550 76
all 8551
imp 8552 76
imp 8553 76
imp 8548 8554
imp 8555 76
imp 8556 76
imp 1315 8557
imp 8558 76
imp 8559 76
imp 403 8560
imp 8561 76
imp 8562 76
all 8563
imp 8564 76
imp 8565 76
all 8566
imp 8567 76
imp 8568 540
imp 8569 76
imp 8570 76
imp 636 8571
imp 8572 76
imp 8573 76
imp 8544 8574
imp 8575 76
imp 8576 76
all 8577
imp 8578 76
imp 8579 76
all 8580
imp 8581 76
imp 8582 76
all 8583
imp 8584 76
imp 8585 76
all 8586
imp 8587 76
imp 8542 8588
imp 8589 76
imp 8537 8590
imp 8591 76
imp 8592 697
imp 8593 76
imp 8594 76
imp 4285 8595
imp 8596 76
imp 8597 76
all 8598
imp 8599 76
imp 8600 76
all 8601
imp 8602 76
* 1100 388
s 8604
= 7 8605
imp 8606 76
all 8607
imp 8608 76
* 1 8605
+ 8610 5
= 1111 8611
imp 8612 76
all 8613
imp 8614 76
imp 8615 76
imp 8609 8616
imp 8617 76
imp 8618 727
imp 8619 76
imp 8620 76
imp 8603 8621
imp 8622 76
imp 8623 76
all 8624
imp 8625 76
imp 8626 76
all 8627
imp 8628 76
imp 8629 757
imp 8630 76
imp 8631 76
imp 296 8632
imp 8633 76
imp 8634 76
all 8635
imp 8636 76
imp 8637 76
all 8638
imp 8639 76
imp 4212 8640
all 8641
imp 8642 76
imp 8532 8643
imp 8644 76
imp 8645 76
imp 332 8646
imp 8647 76
imp 8648 76
all 8649
imp 8650 76
imp 8651 76
all 8652
imp 8653 76
= 199 934
imp 8655 76
all 8656
imp 8657 76
+ 939 114
= 17 8659
imp 8660 76
all 8661
imp 8662 76
imp 8663 76
imp 8658 8664
imp 8665 76
imp 5769 8595
imp 8667 76
imp 8668 76
all 8669
imp 8670 76
imp 8671 76
all 8672
imp 8673 76
imp 8674 8621
imp 8675 76
imp 8676 76
all 8677
imp 8678 76
imp 8679 76
all 8680
imp 8681 76
imp 8682 757
imp 8683 76
imp 8684 76
imp 296 8685
imp 8686 76
imp 8687 76
all 8688
imp 8689 76
imp 8690 76
all 8691
imp 8692 76
imp 4212 8693
all 8694
imp 8695 76
imp 8666 8696
imp 8697 76
imp 8698 76
imp 332 8699
imp 8700 76
imp 8701 76
all 8702
imp 8703 76
imp 8704 76
all 8705
imp 8706 76
= 147 4442
imp 8708 76
all 8709
imp 8710 76
+ 4447 17
= 716 8712
imp 8713 76
all 8714
imp 8715 76
imp 8716 76
imp 8711 8717
imp 8718 76
= 2768 470
imp 8720 76
all 8721
imp 8722 76
imp 8723 161
+ 470 1
= 8725 598
imp 8726 76
all 8727
imp 8728 76
+ 716 99
= 8730 372
= 199 7460
imp 8732 76
all 8733
imp 8734 76
+ 7465 114
= 17 8736
imp 8737 76
all 8738
imp 8739 76
imp 8740 76
imp 8735 8741
imp 8742 76
imp 8743 76
imp 7458 8744
imp 8745 76
imp 8746 76
imp 403 8747
imp 8748 76
imp 8749 76
all 8750
imp 8751 76
imp 8752 76
all 8753
imp 8754 76
imp 8755 540
imp 8756 76
imp 8757 76
imp 2812 8758
imp 8759 76
imp 8760 76
imp 8731 8761
imp 8762 76
imp 8763 76
all 8764
imp 8765 76
imp 8766 76
all 8767
imp 8768 76
imp 8769 76
all 8770
imp 8771 76
imp 8772 76
all 8773
imp 8774 76
imp 8729 8775
imp 8776 76
imp 8724 8777
imp 8778 76
imp 8779 727
imp 8780 76
imp 8781 76
imp 8719 8782
imp 8783 76
imp 8784 76
all 8785
imp 8786 76
imp 8787 76
all 8788
imp 8789 76
= 2148 5
imp 8790 8791
imp 8707 8792
imp 8654 8793
imp 8520 8794
all 8795
= 7052 609
imp 8797 76
all 8798
imp 8799 76
= 586 1111
imp 8801 76
all 8802
imp 8803 76
imp 8804 161
+ 1111 1
= 8806 584
imp 8807 76
all 8808
imp 8809 76
+ 1121 99
= 8811 367
= 199 3786
imp 8813 76
all 8814
imp 8815 76
+ 3791 114
= 17 8817
imp 8818 76
all 8819
imp 8820 76
imp 8821 76
imp 8816 8822
imp 8823 76
imp 8824 76
imp 3783 8825
imp 8826 76
imp 8827 76
imp 403 8828
imp 8829 76
imp 8830 76
all 8831
imp 8832 76
imp 8833 76
all 8834
imp 8835 76
imp 8836 540
imp 8837 76
imp 8838 76
imp 636 8839
imp 8840 76
imp 8841 76
imp 8812 8842
imp 8843 76
imp 8844 76
all 8845
imp 8846 76
imp 8847 76
all 8848
imp 8849 76
imp 8850 76
all 8851
imp 8852 76
imp 8853 76
all 8854
imp 8855 76
imp 8810 8856
imp 8857 76
imp 8805 8858
imp 8859 76
imp 8860 697
imp 8861 76
imp 8862 76
imp 4606 8863
imp 8864 76
imp 8865 76
all 8866
imp 8867 76
imp 8868 76
all 8869
imp 8870 76
* 2404 1111
s 8872
= 7 8873
imp 8874 76
all 8875
imp 8876 76
* 1 8873
+ 8878 5
= 2415 8879
imp 8880 76
all 8881
imp 8882 76
imp 8883 76
imp 8877 8884
imp 8885 76
imp 8886 727
imp 8887 76
imp 8888 76
imp 8871 8889
imp 8890 76
imp 8891 76
all 8892
imp 8893 76
imp 8894 76
all 8895
imp 8896 76
imp 8897 757
imp 8898 76
imp 8899 76
imp 296 8900
imp 8901 76
imp 8902 76
all 8903
imp 8904 76
imp 8905 76
all 8906
imp 8907 76
imp 4533 8908
all 8909
imp 8910 76
imp 1951 8911
imp 8912 76
imp 8913 76
imp 332 8914
imp 8915 76
imp 8916 76
all 8917
imp 8918 76
imp 8919 76
all 8920
imp 8921 76
= 199 1938
imp 8923 76
all 8924
imp 8925 76
+ 1943 114
= 17 8927
imp 8928 76
all 8929
imp 8930 76
imp 8931 76
imp 8926 8932
imp 8933 76
imp 5452 8863
imp 8935 76
imp 8936 76
all 8937
imp 8938 76
imp 8939 76
all 8940
imp 8941 76
imp 8942 8889
imp 8943 76
imp 8944 76
all 8945
imp 8946 76
imp 8947 76
all 8948
imp 8949 76
imp 8950 757
imp 8951 76
imp 8952 76
imp 296 8953
imp 8954 76
imp 8955 76
all 8956
imp 8957 76
imp 8958 76
all 8959
imp 8960 76
imp 4533 8961
all 8962
imp 8963 76
imp 8934 8964
imp 8965 76
imp 8966 76
imp 332 8967
imp 8968 76
imp 8969 76
all 8970
imp 8971 76
imp 8972 76
all 8973
imp 8974 76
= 147 5591
imp 8976 76
all 8977
imp 8978 76
+ 5596 17
= 372 8980
imp 8981 76
all 8982
imp 8983 76
imp 8984 76
imp 8979 8985
imp 8986 76
= 1474 598
imp 8988 76
all 8989
imp 8990 76
imp 8991 161
= 3981 462
imp 8993 76
all 8994
imp 8995 76
= 3986 1099
imp 1519 4014
imp 8998 76
imp 8999 76
imp 8997 9000
imp 9001 76
imp 9002 76
all 9003
imp 9004 76
imp 9005 76
all 9006
imp 9007 76
imp 9008 76
all 9009
imp 9010 76
imp 9011 76
all 9012
imp 9013 76
imp 8996 9014
imp 9015 76
imp 8992 9016
imp 9017 76
imp 9018 727
imp 9019 76
imp 9020 76
imp 8987 9021
imp 9022 76
imp 9023 76
all 9024
imp 9025 76
imp 9026 76
all 9027
imp 9028 76
imp 9029 92
imp 8975 9030
imp 8922 9031
imp 8800 9032
all 9033
all 9034
= 199 471
imp 9036 76
all 9037
imp 9038 76
imp 4874 1618
imp 9040 76
imp 9041 76
all 9042
imp 9043 76
imp 9044 76
all 9045
imp 9046 76
* 967 2415
s 9048
= 7 9049
imp 9050 76
all 9051
imp 9052 76
* 1 9049
+ 9054 5
= 433 9055
imp 9056 76
all 9057
imp 9058 76
imp 9059 76
imp 9053 9060
imp 9061 76
imp 9062 727
imp 9063 76
imp 9064 76
imp 9047 9065
imp 9066 76
imp 9067 76
all 9068
imp 9069 76
imp 9070 76
all 9071
imp 9072 76
imp 9073 757
imp 9074 76
imp 9075 76
imp 296 9076
imp 9077 76
imp 9078 76
all 9079
imp 9080 76
imp 9081 76
all 9082
imp 9083 76
imp 5851 9084
all 9085
imp 9086 76
imp 3130 9087
imp 9088 76
imp 9089 76
imp 332 9090
imp 9091 76
imp 9092 76
all 9093
imp 9094 76
imp 9095 76
all 9096
imp 9097 76
= 199 3117
imp 9099 76
all 9100
imp 9101 76
+ 3122 114
= 17 9103
imp 9104 76
all 9105
imp 9106 76
imp 9107 76
imp 9102 9108
imp 9109 76
imp 5856 1618
imp 9111 76
imp 9112 76
all 9113
imp 9114 76
imp 9115 76
all 9116
imp 9117 76
imp 9118 9065
imp 9119 76
imp 9120 76
all 9121
imp 9122 76
imp 9123 76
all 9124
imp 9125 76
imp 9126 757
imp 9127 76
imp 9128 76
imp 296 9129
imp 9130 76
imp 9131 76
all 9132
imp 9133 76
imp 9134 76
all 9135
imp 9136 76
imp 5851 9137
all 9138
imp 9139 76
imp 9110 9140
imp 9141 76
imp 9142 76
imp 332 9143
imp 9144 76
imp 9145 76
all 9146
imp 9147 76
imp 9148 76
all 9149
imp 9150 76
* 507 372
s 9152
= 147 9153
imp 9154 76
all 9155
imp 9156 76
* 1 9153
+ 9158 17
= 1099 9159
imp 9160 76
all 9161
imp 9162 76
imp 9163 76
imp 9157 9164
imp 9165 76
= 3904 506
imp 9167 76
all 9168
imp 9169 76
imp 9170 161
= 2148 716
imp 9172 76
all 9173
imp 9174 76
= 2153 637
imp 3949 2188
imp 9177 76
imp 9178 76
imp 9176 9179
imp 9180 76
imp 9181 76
all 9182
imp 9183 76
imp 9184 76
all 9185
imp 9186 76
imp 9187 76
all 9188
imp 9189 76
imp 9190 76
all 9191
imp 9192 76
imp 9175 9193
imp 9194 76
imp 9171 9195
imp 9196 76
imp 9197 727
imp 9198 76
imp 9199 76
imp 9166 9200
imp 9201 76
imp 9202 76
all 9203
imp 9204 76
imp 9205 76
all 9206
imp 9207 76
imp 9208 92
imp 9151 9209
imp 9098 9210
imp 9039 9211
all 9212
all 9213
all 9214
spec 9215 350 3417
spec 9035 114 9216
spec 8796 17 9217
spec 8516 1 9218
spec 79 351 3417
mp 8320 9219 9220
mp 8316 9221 3417
mp 8263 9222 3417
mp 7118 9223 3417
mp 7936 8141 9224
intro 9225
= 5653 1278
imp 9227 76
all 9228
imp 9229 76
+ 1283 506
= 17 9231
imp 9232 76
all 9233
imp 9234 76
imp 9235 76
imp 9230 9236
imp 9237 76
imp 1295 6211
all 9239
imp 9240 76
imp 9238 9241
imp 9242 76
imp 9243 76
imp 332 9244
imp 9245 76
imp 9246 76
all 9247
imp 9248 76
imp 9249 76
all 9250
imp 9251 76
= 2317 1278
imp 9253 76
all 9254
imp 9255 76
+ 1283 375
= 17 9257
imp 9258 76
all 9259
imp 9260 76
imp 9261 76
imp 9256 9262
imp 9263 76
imp 6154 578
imp 9265 76
imp 9266 76
all 9267
imp 9268 76
imp 9269 700
imp 9270 76
imp 9271 76
all 9272
imp 9273 76
imp 9274 76
all 9275
imp 9276 76
imp 9277 5107
imp 9278 76
imp 9279 76
all 9280
imp 9281 76
imp 9282 76
all 9283
imp 9284 76
imp 9285 757
imp 9286 76
imp 9287 76
imp 296 9288
imp 9289 76
imp 9290 76
all 9291
imp 9292 76
imp 9293 76
all 9294
imp 9295 76
imp 6086 9296
all 9297
imp 9298 76
imp 6082 9299
imp 9300 76
imp 9301 76
imp 332 9302
imp 9303 76
imp 9304 76
all 9305
imp 9306 76
imp 9307 76
all 9308
imp 9309 76
imp 9310 757
imp 9311 76
imp 9312 76
imp 296 9313
imp 9314 76
imp 9315 76
all 9316
imp 9317 76
imp 9318 76
all 9319
imp 9320 76
imp 1295 9321
all 9322
imp 9323 76
imp 9264 9324
imp 9325 76
imp 9326 76
imp 332 9327
imp 9328 76
imp 9329 76
all 9330
imp 9331 76
imp 9332 76
all 9333
imp 9334 76
= 912 611
imp 9336 76
all 9337
imp 9338 76
+ 616 350
= 17 9340
imp 9341 76
all 9342
imp 9343 76
imp 9344 76
imp 9339 9345
imp 9346 76
= 333 1566
imp 9348 76
all 9349
imp 9350 76
+ 1571 99
= 17 9352
imp 9353 76
all 9354
imp 9355 76
imp 9356 76
imp 9351 9357
imp 9358 76
= 7 637
imp 9360 76
all 9361
imp 9362 76
imp 6386 578
imp 9364 76
imp 9365 76
all 9366
imp 9367 76
imp 9368 700
imp 9369 76
imp 9370 76
all 9371
imp 9372 76
imp 9373 76
all 9374
imp 9375 76
imp 9376 6417
imp 9377 76
imp 9378 76
all 9379
imp 9380 76
imp 9381 76
all 9382
imp 9383 76
imp 9384 757
imp 9385 76
imp 9386 76
imp 296 9387
imp 9388 76
imp 9389 76
all 9390
imp 9391 76
imp 9392 76
all 9393
imp 9394 76
imp 9363 9395
all 9396
imp 9397 76
imp 9359 9398
imp 9399 76
imp 9400 76
imp 332 9401
imp 9402 76
imp 9403 76
all 9404
imp 9405 76
imp 9406 76
all 9407
imp 9408 76
imp 9409 757
imp 9410 76
imp 9411 76
imp 296 9412
imp 9413 76
imp 9414 76
all 9415
imp 9416 76
imp 9417 76
all 9418
imp 9419 76
imp 4145 9420
all 9421
imp 9422 76
imp 9347 9423
imp 9424 76
imp 9425 76
imp 332 9426
imp 9427 76
imp 9428 76
all 9429
imp 9430 76
imp 9431 76
all 9432
imp 9433 76
imp 9363 6436
all 9435
imp 9436 76
imp 9359 9437
imp 9438 76
imp 9439 76
imp 332 9440
imp 9441 76
imp 9442 76
all 9443
imp 9444 76
imp 9445 76
all 9446
imp 9447 76
imp 9448 757
imp 9449 76
imp 9450 76
imp 296 9451
imp 9452 76
imp 9453 76
all 9454
imp 9455 76
imp 9456 76
all 9457
imp 9458 76
imp 4145 9459
all 9460
imp 9461 76
imp 8275 9462
imp 9463 76
imp 9464 76
imp 332 9465
imp 9466 76
imp 9467 76
all 9468
imp 9469 76
imp 9470 76
all 9471
imp 9472 76
imp 4141 7417
imp 9474 76
imp 9475 76
imp 332 9476
imp 9477 76
imp 9478 76
all 9479
imp 9480 76
imp 9481 76
all 9482
imp 9483 76
= 2148 114
imp 9484 9485
imp 9473 9486
imp 9434 9487
= 1919 473
imp 9489 76
all 9490
imp 9491 76
+ 478 367
= 17 9493
imp 9494 76
all 9495
imp 9496 76
imp 9497 76
imp 9492 9498
imp 9499 76
= 333 7460
imp 9501 76
all 9502
imp 9503 76
+ 7465 99
= 17 9505
imp 9506 76
all 9507
imp 9508 76
imp 9509 76
imp 9504 9510
imp 9511 76
= 7 388
imp 9513 76
all 9514
imp 9515 76
+ 3784 1
= 9517 375
imp 9518 76
all 9519
imp 9520 76
imp 9521 161
= 381 2417
imp 9523 76
all 9524
imp 9525 76
= 387 4224
v n36
= 147 9528
imp 9529 76
all 9530
imp 9531 76
imp 9532 428
all 9533
all 9534
s 6098
* 9536 5
s 9537
= 432 9538
imp 9539 76
all 9540
imp 9541 76
* 1 9538
+ 9543 200
= 17 9544
imp 9545 76
all 9546
imp 9547 76
imp 9548 76
imp 9542 9549
imp 9550 76
imp 9551 76
imp 9535 9552
imp 9553 76
imp 9554 76
imp 403 9555
imp 9556 76
imp 9557 76
all 9558
imp 9559 76
imp 9560 76
all 9561
imp 9562 76
imp 9563 543
imp 9564 76
imp 9565 76
imp 9527 9566
imp 9567 76
imp 9568 76
all 9569
imp 9570 76
imp 9571 76
all 9572
imp 9573 76
imp 9574 76
all 9575
imp 9576 76
imp 9577 76
all 9578
imp 9579 76
imp 9526 9580
imp 9581 76
imp 9522 9582
imp 9583 76
imp 9584 578
imp 9585 76
imp 9586 76
all 9587
imp 9588 76
imp 9589 700
imp 9590 76
imp 9591 76
all 9592
imp 9593 76
imp 9594 76
all 9595
imp 9596 76
imp 9597 6624
imp 9598 76
imp 9599 76
all 9600
imp 9601 76
imp 9602 76
all 9603
imp 9604 76
imp 9605 757
imp 9606 76
imp 9607 76
imp 296 9608
imp 9609 76
imp 9610 76
all 9611
imp 9612 76
imp 9613 76
all 9614
imp 9615 76
imp 9516 9616
all 9617
imp 9618 76
imp 9512 9619
imp 9620 76
imp 9621 76
imp 332 9622
imp 9623 76
imp 9624 76
all 9625
imp 9626 76
imp 9627 76
all 9628
imp 9629 76
imp 9630 757
imp 9631 76
imp 9632 76
imp 296 9633
imp 9634 76
imp 9635 76
all 9636
imp 9637 76
imp 9638 76
all 9639
imp 9640 76
imp 3764 9641
all 9642
imp 9643 76
imp 9500 9644
imp 9645 76
imp 9646 76
imp 332 9647
imp 9648 76
imp 9649 76
all 9650
imp 9651 76
imp 9652 76
all 9653
imp 9654 76
imp 9584 819
imp 9656 76
imp 9657 76
all 9658
imp 9659 76
imp 9660 700
imp 9661 76
imp 9662 76
all 9663
imp 9664 76
imp 9665 76
all 9666
imp 9667 76
imp 9668 6624
imp 9669 76
imp 9670 76
all 9671
imp 9672 76
imp 9673 76
all 9674
imp 9675 76
imp 9676 757
imp 9677 76
imp 9678 76
imp 296 9679
imp 9680 76
imp 9681 76
all 9682
imp 9683 76
imp 9684 76
all 9685
imp 9686 76
imp 9516 9687
all 9688
imp 9689 76
imp 9512 9690
imp 9691 76
imp 9692 76
imp 332 9693
imp 9694 76
imp 9695 76
all 9696
imp 9697 76
imp 9698 76
all 9699
imp 9700 76
imp 9701 757
imp 9702 76
imp 9703 76
imp 296 9704
imp 9705 76
imp 9706 76
all 9707
imp 9708 76
imp 9709 76
all 9710
imp 9711 76
imp 3764 9712
all 9713
imp 9714 76
imp 486 9715
imp 9716 76
imp 9717 76
imp 332 9718
imp 9719 76
imp 9720 76
all 9721
imp 9722 76
imp 9723 76
all 9724
imp 9725 76
imp 3764 7611
all 9727
imp 9728 76
imp 3760 9729
imp 9730 76
imp 9731 76
imp 332 9732
imp 9733 76
imp 9734 76
all 9735
imp 9736 76
imp 9737 76
all 9738
imp 9739 76
= 8020 5
imp 9740 9741
imp 9726 9742
imp 9655 9743
all 9744
= 333 2787
imp 9746 76
all 9747
imp 9748 76
+ 2792 99
= 17 9750
imp 9751 76
all 9752
imp 9753 76
imp 9754 76
imp 9749 9755
imp 9756 76
= 7 1111
imp 9758 76
all 9759
imp 9760 76
+ 4232 1
= 9762 375
imp 9763 76
all 9764
imp 9765 76
imp 9766 161
= 381 1308
imp 9768 76
all 9769
imp 9770 76
= 387 4545
v n37
= 147 9773
imp 9774 76
all 9775
imp 9776 76
imp 9777 428
all 9778
all 9779
s 6330
* 9781 5
s 9782
= 432 9783
imp 9784 76
all 9785
imp 9786 76
* 1 9783
+ 9788 200
= 17 9789
imp 9790 76
all 9791
imp 9792 76
imp 9793 76
imp 9787 9794
imp 9795 76
imp 9796 76
imp 9780 9797
imp 9798 76
imp 9799 76
imp 403 9800
imp 9801 76
imp 9802 76
all 9803
imp 9804 76
imp 9805 76
all 9806
imp 9807 76
imp 9808 543
imp 9809 76
imp 9810 76
imp 9772 9811
imp 9812 76
imp 9813 76
all 9814
imp 9815 76
imp 9816 76
all 9817
imp 9818 76
imp 9819 76
all 9820
imp 9821 76
imp 9822 76
all 9823
imp 9824 76
imp 9771 9825
imp 9826 76
imp 9767 9827
imp 9828 76
imp 9829 578
imp 9830 76
imp 9831 76
all 9832
imp 9833 76
imp 9834 700
imp 9835 76
imp 9836 76
all 9837
imp 9838 76
imp 9839 76
all 9840
imp 9841 76
* 709 1113
s 9843
= 7 9844
imp 9845 76
all 9846
imp 9847 76
* 1 9844
+ 9849 5
= 2417 9850
imp 9851 76
all 9852
imp 9853 76
imp 9854 76
imp 9848 9855
imp 9856 76
imp 9857 727
imp 9858 76
imp 9859 76
imp 9842 9860
imp 9861 76
imp 9862 76
all 9863
imp 9864 76
imp 9865 76
all 9866
imp 9867 76
imp 9868 757
imp 9869 76
imp 9870 76
imp 296 9871
imp 9872 76
imp 9873 76
all 9874
imp 9875 76
imp 9876 76
all 9877
imp 9878 76
imp 9761 9879
all 9880
imp 9881 76
imp 9757 9882
imp 9883 76
imp 9884 76
imp 332 9885
imp 9886 76
imp 9887 76
all 9888
imp 9889 76
imp 9890 76
all 9891
imp 9892 76
imp 9893 757
imp 9894 76
imp 9895 76
imp 296 9896
imp 9897 76
imp 9898 76
all 9899
imp 9900 76
imp 9901 76
all 9902
imp 9903 76
imp 4212 9904
all 9905
imp 9906 76
imp 947 9907
imp 9908 76
imp 9909 76
imp 332 9910
imp 9911 76
imp 9912 76
all 9913
imp 9914 76
imp 9915 76
all 9916
imp 9917 76
imp 9829 819
imp 9919 76
imp 9920 76
all 9921
imp 9922 76
imp 9923 700
imp 9924 76
imp 9925 76
all 9926
imp 9927 76
imp 9928 76
all 9929
imp 9930 76
imp 9931 9860
imp 9932 76
imp 9933 76
all 9934
imp 9935 76
imp 9936 76
all 9937
imp 9938 76
imp 9939 757
imp 9940 76
imp 9941 76
imp 296 9942
imp 9943 76
imp 9944 76
all 9945
imp 9946 76
imp 9947 76
all 9948
imp 9949 76
imp 9761 9950
all 9951
imp 9952 76
imp 9757 9953
imp 9954 76
imp 9955 76
imp 332 9956
imp 9957 76
imp 9958 76
all 9959
imp 9960 76
imp 9961 76
all 9962
imp 9963 76
imp 9964 757
imp 9965 76
imp 9966 76
imp 296 9967
imp 9968 76
imp 9969 76
all 9970
imp 9971 76
imp 9972 76
all 9973
imp 9974 76
imp 4212 9975
all 9976
imp 9977 76
imp 8666 9978
imp 9979 76
imp 9980 76
imp 332 9981
imp 9982 76
imp 9983 76
all 9984
imp 9985 76
imp 9986 76
all 9987
imp 9988 76
= 1297 200
imp 9990 76
all 9991
imp 9992 76
imp 9993 161
= 918 388
imp 9995 76
all 9996
imp 9997 76
= 923 433
imp 1343 997
imp 10000 76
imp 10001 76
imp 9999 10002
imp 10003 76
imp 10004 76
all 10005
imp 10006 76
imp 10007 76
all 10008
imp 10009 76
imp 10010 76
all 10011
imp 10012 76
imp 10013 76
all 10014
imp 10015 76
imp 9998 10016
imp 10017 76
imp 9994 10018
imp 10019 76
imp 10020 727
imp 10021 76
imp 10022 76
imp 7743 10023
imp 10024 76
imp 10025 76
all 10026
imp 10027 76
imp 10028 76
all 10029
imp 10030 76
imp 10031 757
imp 10032 76
imp 10033 76
imp 296 10034
imp 10035 76
imp 10036 76
all 10037
imp 10038 76
imp 10039 76
all 10040
imp 10041 76
imp 4212 10042
all 10043
imp 10044 76
imp 4208 10045
imp 10046 76
imp 10047 76
imp 332 10048
imp 10049 76
imp 10050 76
all 10051
imp 10052 76
imp 10053 76
all 10054
imp 10055 76
imp 10056 92
imp 9989 10057
imp 9918 10058
all 10059
all 10060
= 199 470
imp 10062 76
all 10063
imp 10064 76
imp 10065 9211
all 10066
all 10067
all 10068
all 10069
= 432 932
imp 10071 76
all 10072
imp 10073 76
= 5653 646
imp 10075 76
all 10076
imp 10077 76
+ 651 506
= 17 10079
imp 10080 76
all 10081
imp 10082 76
imp 10083 76
imp 10078 10084
imp 10085 76
= 586 470
imp 10087 76
all 10088
imp 10089 76
imp 10090 161
= 8725 584
imp 10092 76
all 10093
imp 10094 76
= 8730 367
imp 636 8758
imp 10097 76
imp 10098 76
imp 10096 10099
imp 10100 76
imp 10101 76
all 10102
imp 10103 76
imp 10104 76
all 10105
imp 10106 76
imp 10107 76
all 10108
imp 10109 76
imp 10110 76
all 10111
imp 10112 76
imp 10095 10113
imp 10114 76
imp 10091 10115
imp 10116 76
imp 10117 697
imp 10118 76
imp 10119 76
imp 9269 10120
imp 10121 76
imp 10122 76
all 10123
imp 10124 76
imp 10125 76
all 10126
imp 10127 76
* 1276 433
s 10129
= 7 10130
imp 10131 76
all 10132
imp 10133 76
* 1 10130
+ 10135 5
= 1121 10136
imp 10137 76
all 10138
imp 10139 76
imp 10140 76
imp 10134 10141
imp 10142 76
imp 10143 727
imp 10144 76
imp 10145 76
imp 10128 10146
imp 10147 76
imp 10148 76
all 10149
imp 10150 76
imp 10151 76
all 10152
imp 10153 76
imp 10154 757
imp 10155 76
imp 10156 76
imp 296 10157
imp 10158 76
imp 10159 76
all 10160
imp 10161 76
imp 10162 76
all 10163
imp 10164 76
imp 6086 10165
all 10166
imp 10167 76
imp 10086 10168
imp 10169 76
imp 10170 76
imp 332 10171
imp 10172 76
imp 10173 76
all 10174
imp 10175 76
imp 10176 76
all 10177
imp 10178 76
imp 6159 10120
imp 10180 76
imp 10181 76
all 10182
imp 10183 76
imp 10184 76
all 10185
imp 10186 76
imp 10187 10146
imp 10188 76
imp 10189 76
all 10190
imp 10191 76
imp 10192 76
all 10193
imp 10194 76
imp 10195 757
imp 10196 76
imp 10197 76
imp 296 10198
imp 10199 76
imp 10200 76
all 10201
imp 10202 76
imp 10203 76
all 10204
imp 10205 76
imp 6086 10206
all 10207
imp 10208 76
imp 2058 10209
imp 10210 76
imp 10211 76
imp 332 10212
imp 10213 76
imp 10214 76
all 10215
imp 10216 76
imp 10217 76
all 10218
imp 10219 76
* 585 1099
s 10221
= 147 10222
imp 10223 76
all 10224
imp 10225 76
* 1 10222
+ 10227 17
= 637 10228
imp 10229 76
all 10230
imp 10231 76
imp 10232 76
imp 10226 10233
imp 10234 76
= 374 584
imp 10236 76
all 10237
imp 10238 76
imp 10239 161
= 8020 372
imp 10241 76
all 10242
imp 10243 76
+ 367 99
= 10245 388
imp 7346 76
imp 607 10247
imp 10248 76
imp 10249 76
imp 403 10250
imp 10251 76
imp 10252 76
all 10253
imp 10254 76
imp 10255 76
all 10256
imp 10257 76
imp 10258 540
imp 10259 76
imp 10260 76
imp 461 10261
imp 10262 76
imp 10263 76
imp 10246 10264
imp 10265 76
imp 10266 76
all 10267
imp 10268 76
imp 10269 76
all 10270
imp 10271 76
imp 10272 76
all 10273
imp 10274 76
imp 10275 76
all 10276
imp 10277 76
imp 10244 10278
imp 10279 76
imp 10240 10280
imp 10281 76
imp 10282 727
imp 10283 76
imp 10284 76
imp 10235 10285
imp 10286 76
imp 10287 76
all 10288
imp 10289 76
imp 10290 76
all 10291
imp 10292 76
imp 10293 101
imp 10220 10294
imp 10179 10295
imp 10074 10296
= 5653 1473
imp 10298 76
all 10299
imp 10300 76
= 586 1566
imp 10302 76
all 10303
imp 10304 76
+ 1571 584
= 17 10306
imp 10307 76
all 10308
imp 10309 76
imp 10310 76
imp 10305 10311
imp 10312 76
imp 9368 4038
imp 10314 76
imp 10315 76
all 10316
imp 10317 76
imp 10318 76
all 10319
imp 10320 76
* 609 1121
s 10322
= 7 10323
imp 10324 76
all 10325
imp 10326 76
* 1 10323
+ 10328 5
= 404 10329
imp 10330 76
all 10331
imp 10332 76
imp 10333 76
imp 10327 10334
imp 10335 76
imp 10336 727
imp 10337 76
imp 10338 76
imp 10321 10339
imp 10340 76
imp 10341 76
all 10342
imp 10343 76
imp 10344 76
all 10345
imp 10346 76
imp 10347 757
imp 10348 76
imp 10349 76
imp 296 10350
imp 10351 76
imp 10352 76
all 10353
imp 10354 76
imp 10355 76
all 10356
imp 10357 76
imp 9363 10358
all 10359
imp 10360 76
imp 10313 10361
imp 10362 76
imp 10363 76
imp 332 10364
imp 10365 76
imp 10366 76
all 10367
imp 10368 76
imp 10369 76
all 10370
imp 10371 76
imp 6391 4038
imp 10373 76
imp 10374 76
all 10375
imp 10376 76
imp 10377 76
all 10378
imp 10379 76
imp 10380 10339
imp 10381 76
imp 10382 76
all 10383
imp 10384 76
imp 10385 76
all 10386
imp 10387 76
imp 10388 757
imp 10389 76
imp 10390 76
imp 296 10391
imp 10392 76
imp 10393 76
all 10394
imp 10395 76
imp 10396 76
all 10397
imp 10398 76
imp 9363 10399
all 10400
imp 10401 76
imp 1579 10402
imp 10403 76
imp 10404 76
imp 332 10405
imp 10406 76
imp 10407 76
all 10408
imp 10409 76
imp 10410 76
all 10411
imp 10412 76
* 2242 637
s 10414
= 147 10415
imp 10416 76
all 10417
imp 10418 76
* 1 10415
+ 10420 17
= 388 10421
imp 10422 76
all 10423
imp 10424 76
imp 10425 76
imp 10419 10426
imp 10427 76
imp 1170 727
imp 10429 76
imp 10430 76
imp 10428 10431
imp 10432 76
imp 10433 76
all 10434
imp 10435 76
imp 10436 76
all 10437
imp 10438 76
= 115 5
imp 10439 10440
imp 10413 10441
imp 10372 10442
imp 10301 10443
all 10444
= 586 3115
imp 10446 76
all 10447
imp 10448 76
imp 9589 4432
imp 10450 76
imp 10451 76
all 10452
imp 10453 76
imp 10454 76
all 10455
imp 10456 76
* 471 404
s 10458
= 7 10459
imp 10460 76
all 10461
imp 10462 76
* 1 10459
+ 10464 5
= 1113 10465
imp 10466 76
all 10467
imp 10468 76
imp 10469 76
imp 10463 10470
imp 10471 76
imp 10472 727
imp 10473 76
imp 10474 76
imp 10457 10475
imp 10476 76
imp 10477 76
all 10478
imp 10479 76
imp 10480 76
all 10481
imp 10482 76
imp 10483 757
imp 10484 76
imp 10485 76
imp 296 10486
imp 10487 76
imp 10488 76
all 10489
imp 10490 76
imp 10491 76
all 10492
imp 10493 76
imp 9516 10494
all 10495
imp 10496 76
imp 7473 10497
imp 10498 76
imp 10499 76
imp 332 10500
imp 10501 76
imp 10502 76
all 10503
imp 10504 76
imp 10505 76
all 10506
imp 10507 76
imp 9660 4432
imp 10509 76
imp 10510 76
all 10511
imp 10512 76
imp 10513 76
all 10514
imp 10515 76
imp 10516 10475
imp 10517 76
imp 10518 76
all 10519
imp 10520 76
imp 10521 76
all 10522
imp 10523 76
imp 10524 757
imp 10525 76
imp 10526 76
imp 296 10527
imp 10528 76
imp 10529 76
all 10530
imp 10531 76
imp 10532 76
all 10533
imp 10534 76
imp 9516 10535
all 10536
imp 10537 76
imp 8743 10538
imp 10539 76
imp 10540 76
imp 332 10541
imp 10542 76
imp 10543 76
all 10544
imp 10545 76
imp 10546 76
all 10547
imp 10548 76
* 351 388
s 10550
= 147 10551
imp 10552 76
all 10553
imp 10554 76
* 1 10551
+ 10556 17
= 1111 10557
imp 10558 76
all 10559
imp 10560 76
imp 10561 76
imp 10555 10562
imp 10563 76
= 2405 350
imp 10565 76
all 10566
imp 10567 76
imp 10568 161
+ 350 1
= 10570 637
imp 10571 76
all 10572
imp 10573 76
+ 587 99
= 10575 2415
imp 8666 76
imp 931 10577
imp 10578 76
imp 10579 76
imp 403 10580
imp 10581 76
imp 10582 76
all 10583
imp 10584 76
imp 10585 76
all 10586
imp 10587 76
imp 10588 540
imp 10589 76
imp 10590 76
imp 2452 10591
imp 10592 76
imp 10593 76
imp 10576 10594
imp 10595 76
imp 10596 76
all 10597
imp 10598 76
imp 10599 76
all 10600
imp 10601 76
imp 10602 76
all 10603
imp 10604 76
imp 10605 76
all 10606
imp 10607 76
imp 10574 10608
imp 10609 76
imp 10569 10610
imp 10611 76
imp 10612 727
imp 10613 76
imp 10614 76
imp 10564 10615
imp 10616 76
imp 10617 76
all 10618
imp 10619 76
imp 10620 76
all 10621
imp 10622 76
imp 10623 92
imp 10549 10624
imp 10508 10625
imp 10449 10626
all 10627
all 10628
= 199 373
imp 10630 76
all 10631
imp 10632 76
imp 9834 1618
imp 10634 76
imp 10635 76
all 10636
imp 10637 76
imp 10638 76
all 10639
imp 10640 76
* 967 1113
s 10642
= 7 10643
imp 10644 76
all 10645
imp 10646 76
* 1 10643
+ 10648 5
= 2417 10649
imp 10650 76
all 10651
imp 10652 76
imp 10653 76
imp 10647 10654
imp 10655 76
imp 10656 727
imp 10657 76
imp 10658 76
imp 10641 10659
imp 10660 76
imp 10661 76
all 10662
imp 10663 76
imp 10664 76
all 10665
imp 10666 76
imp 10667 757
imp 10668 76
imp 10669 76
imp 296 10670
imp 10671 76
imp 10672 76
all 10673
imp 10674 76
imp 10675 76
all 10676
imp 10677 76
imp 9761 10678
all 10679
imp 10680 76
imp 2800 10681
imp 10682 76
imp 10683 76
imp 332 10684
imp 10685 76
imp 10686 76
all 10687
imp 10688 76
imp 10689 76
all 10690
imp 10691 76
imp 9923 1618
imp 10693 76
imp 10694 76
all 10695
imp 10696 76
imp 10697 76
all 10698
imp 10699 76
imp 10700 10659
imp 10701 76
imp 10702 76
all 10703
imp 10704 76
imp 10705 76
all 10706
imp 10707 76
imp 10708 757
imp 10709 76
imp 10710 76
imp 296 10711
imp 10712 76
imp 10713 76
all 10714
imp 10715 76
imp 10716 76
all 10717
imp 10718 76
imp 9761 10719
all 10720
imp 10721 76
imp 3999 10722
imp 10723 76
imp 10724 76
imp 332 10725
imp 10726 76
imp 10727 76
all 10728
imp 10729 76
imp 10730 76
all 10731
imp 10732 76
* 507 1111
s 10734
= 147 10735
imp 10736 76
all 10737
imp 10738 76
* 1 10735
+ 10740 17
= 2415 10741
imp 10742 76
all 10743
imp 10744 76
imp 10745 76
imp 10739 10746
imp 10747 76
= 1297 506
imp 10749 76
all 10750
imp 10751 76
imp 10752 161
= 2148 388
imp 10754 76
all 10755
imp 10756 76
= 2153 433
imp 1343 2188
imp 10759 76
imp 10760 76
imp 10758 10761
imp 10762 76
imp 10763 76
all 10764
imp 10765 76
imp 10766 76
all 10767
imp 10768 76
imp 10769 76
all 10770
imp 10771 76
imp 10772 76
all 10773
imp 10774 76
imp 10757 10775
imp 10776 76
imp 10753 10777
imp 10778 76
imp 10779 727
imp 10780 76
imp 10781 76
imp 10748 10782
imp 10783 76
imp 10784 76
all 10785
imp 10786 76
imp 10787 76
all 10788
imp 10789 76
imp 10790 92
imp 10733 10791
imp 10692 10792
imp 10633 10793
all 10794
all 10795
all 10796
spec 10797 99 3417
spec 10629 17 10798
spec 10445 5 10799
spec 10297 1 10800
= 8725 471
imp 10802 76
all 10803
imp 10804 76
= 432 598
imp 10806 76
all 10807
imp 10808 76
= 3981 5
imp 10810 76
all 10811
imp 10812 76
= 432 5
imp 10814 76
all 10815
imp 10816 76
imp 10813 10817
imp 10809 10818
= 5653 17
imp 10820 76
all 10821
imp 10822 76
= 5653 5
imp 10824 76
all 10825
imp 10826 76
imp 95 10827
imp 10823 10828
all 10829
spec 112 221 3417
spec 10830 608 10831
spec 10819 609 10832
mp 10065 10833 3417
spec 89 608 3417
mp 10805 10834 10835
mp 9039 10801 10836
mp 9098 10837 3417
mp 9151 10838 3417
mp 9208 10839 3417
intro 10840
intro 10841
intro 10842
intro 10843
gen 10844
gen 10845
gen 10846
gen 10847
mp 10070 3417 10848
spec 10061 200 10849
spec 9745 99 10850
spec 9488 5 10851
mp 9335 10852 3417
mp 9252 10853 3417
mp 7036 10854 3417
mp 7935 9226 10855
intro 10856
mp 7119 3417 3417
intro 10858
intro 10859
mp 7121 3417 10860
intro 10861
dne 10862
mp 7119 10857 10863
intro 10864
mp 7118 3417 3417
intro 10866
intro 10867
mp 7121 3417 10868
intro 10869
dne 10870
mp 7118 10865 10871
intro 10872
mp 7122 3417 3417
intro 10874
intro 10875
mp 7124 3417 10876
intro 10877
dne 10878
mp 7122 10873 10879
intro 10880
mp 7036 3417 3417
intro 10882
intro 10883
mp 7124 3417 10884
intro 10885
dne 10886
mp 7036 10881 10887
intro 10888
mp 7125 10889 3417
mp 7933 3417 10890
intro 10891
gen 10892
mp 7127 3417 10893
intro 10894
dne 10895
mp 7931 3417 10896
intro 10897
gen 10898
mp 7130 7929 10899
intro 10900
dne 10901
intro 10902
mp 5641 3417 3417
intro 10904
intro 10905
mp 5643 3417 10906
intro 10907
dne 10908
mp 5641 10903 10909
intro 10910
mp 5640 3417 3417
intro 10912
intro 10913
mp 5643 3417 10914
intro 10915
dne 10916
mp 5640 10911 10917
intro 10918
mp 5644 3417 3417
intro 10920
intro 10921
mp 5646 3417 10922
intro 10923
dne 10924
mp 5644 10919 10925
intro 10926
mp 5518 3417 3417
intro 10928
intro 10929
mp 5646 3417 10930
intro 10931
dne 10932
mp 5518 10927 10933
intro 10934
mp 5647 10935 3417
mp 6954 3417 10936
intro 10937
gen 10938
mp 5649 3417 10939
intro 10940
dne 10941
mp 6952 3417 10942
intro 10943
gen 10944
mp 5652 6950 10945
intro 10946
dne 10947
intro 10948
mp 4098 3417 3417
intro 10950
intro 10951
mp 4100 3417 10952
intro 10953
dne 10954
mp 4098 10949 10955
intro 10956
mp 4097 3417 3417
intro 10958
intro 10959
mp 4100 3417 10960
intro 10961
dne 10962
mp 4097 10957 10963
intro 10964
mp 4101 3417 3417
intro 10966
intro 10967
mp 4103 3417 10968
intro 10969
dne 10970
mp 4101 10965 10971
intro 10972
mp 3903 3417 3417
intro 10974
intro 10975
mp 4103 3417 10976
intro 10977
dne 10978
mp 3903 10973 10979
intro 10980
mp 4104 10981 3417
mp 5435 3417 10982
intro 10983
gen 10984
mp 4106 3417 10985
intro 10986
dne 10987
mp 5434 3417 10988
intro 10989
gen 10990
mp 4109 5433 10991
intro 10992
dne 10993
intro 10994
intro 10995
intro 10996
gen 10997
gen 10998
gen 10999
intro 11000
intro 11001
gen 11002
mp 2751 3748 11003
gen 11004
gen 11005
gen 11006
intro 11007
= 7052 200
imp 11009 76
all 11010
imp 11011 76
imp 11012 161
= 918 608
imp 11014 76
all 11015
imp 11016 76
= 923 462
imp 7086 997
imp 11019 76
imp 11020 76
imp 11018 11021
imp 11022 76
imp 11023 76
all 11024
imp 11025 76
imp 11026 76
all 11027
imp 11028 76
imp 11029 76
all 11030
imp 11031 76
imp 11032 76
all 11033
imp 11034 76
imp 11017 11035
imp 11036 76
imp 11013 11037
imp 11038 76
imp 11039 727
imp 11040 76
imp 11041 76
imp 3649 11042
imp 11043 76
imp 11044 76
all 11045
imp 11046 76
imp 11047 76
all 11048
imp 11049 76
imp 11050 757
imp 11051 76
imp 11052 76
imp 296 11053
imp 11054 76
imp 11055 76
all 11056
imp 11057 76
imp 11058 76
all 11059
imp 11060 76
imp 1472 11061
all 11062
imp 11063 76
imp 2909 11064
imp 11065 76
imp 11066 76
imp 332 11067
imp 11068 76
imp 11069 76
all 11070
imp 11071 76
imp 11072 76
all 11073
imp 11074 76
* 585 350
s 11076
= 147 11077
imp 11078 76
all 11079
imp 11080 76
* 1 11077
+ 11082 17
= 367 11083
imp 11084 76
all 11085
imp 11086 76
imp 11087 76
imp 11081 11088
imp 11089 76
= 2317 584
imp 11091 76
all 11092
imp 11093 76
imp 11094 161
= 8020 375
imp 11096 76
all 11097
imp 11098 76
= 10245 386
imp 2351 10261
imp 11101 76
imp 11102 76
imp 11100 11103
imp 11104 76
imp 11105 76
all 11106
imp 11107 76
imp 11108 76
all 11109
imp 11110 76
imp 11111 76
all 11112
imp 11113 76
imp 11114 76
all 11115
imp 11116 76
imp 11099 11117
imp 11118 76
imp 11095 11119
imp 11120 76
imp 11121 727
imp 11122 76
imp 11123 76
imp 11090 11124
imp 11125 76
imp 11126 76
all 11127
imp 11128 76
imp 11129 76
all 11130
imp 11131 76
= 99 8
imp 11133 76
imp 11132 11134
imp 11135 76
imp 11136 76
imp 11075 11137
imp 11138 76
imp 11139 76
all 11140
imp 11141 76
imp 11142 76
all 11143
imp 11144 76
* 201 598
s 11146
= 147 11147
imp 11148 76
all 11149
imp 11150 76
* 1 11147
+ 11152 17
= 462 11153
imp 11154 76
all 11155
imp 11156 76
imp 11157 76
imp 11151 11158
imp 11159 76
= 7441 200
imp 11161 76
all 11162
imp 11163 76
imp 11164 161
= 918 470
imp 11166 76
all 11167
imp 11168 76
= 923 716
imp 7485 997
imp 11171 76
imp 11172 76
imp 11170 11173
imp 11174 76
imp 11175 76
all 11176
imp 11177 76
imp 11178 76
all 11179
imp 11180 76
imp 11181 76
all 11182
imp 11183 76
imp 11184 76
all 11185
imp 11186 76
imp 11169 11187
imp 11188 76
imp 11165 11189
imp 11190 76
imp 11191 727
imp 11192 76
imp 11193 76
imp 11160 11194
imp 11195 76
imp 11196 76
all 11197
imp 11198 76
imp 11199 76
all 11200
imp 11201 76
imp 11202 757
imp 11203 76
imp 11204 76
imp 296 11205
imp 11206 76
imp 11207 76
all 11208
imp 11209 76
imp 11210 76
all 11211
imp 11212 76
imp 2261 11213
all 11214
imp 11215 76
imp 2287 11216
imp 11217 76
imp 11218 76
imp 332 11219
imp 11220 76
imp 11221 76
all 11222
imp 11223 76
imp 11224 76
all 11225
imp 11226 76
* 2242 367
s 11228
= 147 11229
imp 11230 76
all 11231
imp 11232 76
* 1 11229
+ 11234 17
= 386 11235
imp 11236 76
all 11237
imp 11238 76
imp 11239 76
imp 11233 11240
imp 11241 76
= 912 375
imp 11243 76
all 11244
imp 11245 76
imp 11246 161
= 381 350
imp 11248 76
all 11249
imp 11250 76
= 387 587
imp 959 543
imp 11253 76
imp 11254 76
imp 11252 11255
imp 11256 76
imp 11257 76
all 11258
imp 11259 76
imp 11260 76
all 11261
imp 11262 76
imp 11263 76
all 11264
imp 11265 76
imp 11266 76
all 11267
imp 11268 76
imp 11251 11269
imp 11270 76
imp 11247 11271
imp 11272 76
imp 11273 727
imp 11274 76
imp 11275 76
imp 11242 11276
imp 11277 76
imp 11278 76
all 11279
imp 11280 76
imp 11281 76
all 11282
imp 11283 76
imp 11284 4099
imp 11285 76
imp 11286 76
imp 11227 11287
imp 11288 76
imp 11289 76
all 11290
imp 11291 76
imp 11292 76
all 11293
imp 11294 76
* 507 99
s 11296
= 147 11297
imp 11298 76
all 11299
imp 11300 76
* 1 11297
+ 11302 17
= 114 11303
imp 11304 76
all 11305
imp 11306 76
imp 11307 76
imp 11301 11308
imp 11309 76
* 2657 99
s 11311
= 740 11312
imp 11313 76
all 11314
imp 11315 76
* 1 11312
+ 11317 18
= 114 11318
imp 11319 76
all 11320
imp 11321 76
imp 11322 76
imp 11316 11323
imp 11324 76
imp 11325 76
imp 11284 11326
imp 11327 76
imp 11328 76
imp 11310 11329
imp 11330 76
imp 11331 76
all 11332
imp 11333 76
imp 11334 76
all 11335
= 199 198
imp 11337 76
all 11338
imp 11339 76
spec 2007 99 3417
spec 79 221 3417
mp 11340 11341 11342
* 201 462
s 11344
= 147 11345
imp 11346 76
all 11347
imp 11348 76
* 1 11345
+ 11350 17
= 716 11351
imp 11352 76
all 11353
imp 11354 76
imp 11355 76
imp 11349 11356
imp 11357 76
= 2768 200
imp 11359 76
all 11360
imp 11361 76
imp 11362 161
= 918 598
imp 11364 76
all 11365
imp 11366 76
= 923 372
imp 2812 997
imp 11369 76
imp 11370 76
imp 11368 11371
imp 11372 76
imp 11373 76
all 11374
imp 11375 76
imp 11376 76
all 11377
imp 11378 76
imp 11379 76
all 11380
imp 11381 76
imp 11382 76
all 11383
imp 11384 76
imp 11367 11385
imp 11386 76
imp 11363 11387
imp 11388 76
imp 11389 727
imp 11390 76
imp 11391 76
imp 11358 11392
imp 11393 76
imp 11394 76
all 11395
imp 11396 76
imp 11397 76
all 11398
imp 11399 76
imp 11400 757
imp 11401 76
imp 11402 76
imp 296 11403
imp 11404 76
imp 11405 76
all 11406
imp 11407 76
imp 11408 76
all 11409
imp 11410 76
imp 371 11411
all 11412
imp 11413 76
imp 4196 11414
imp 11415 76
imp 11416 76
imp 332 11417
imp 11418 76
imp 11419 76
all 11420
imp 11421 76
imp 11422 76
all 11423
imp 11424 76
* 351 386
s 11426
= 147 11427
imp 11428 76
all 11429
imp 11430 76
* 1 11427
+ 11432 17
= 587 11433
imp 11434 76
all 11435
imp 11436 76
imp 11437 76
imp 11431 11438
imp 11439 76
= 1919 350
imp 11441 76
all 11442
imp 11443 76
imp 11444 161
= 10570 367
imp 11446 76
all 11447
imp 11448 76
= 10575 608
imp 1963 10591
imp 11451 76
imp 11452 76
imp 11450 11453
imp 11454 76
imp 11455 76
all 11456
imp 11457 76
imp 11458 76
all 11459
imp 11460 76
imp 11461 76
all 11462
imp 11463 76
imp 11464 76
all 11465
imp 11466 76
imp 11449 11467
imp 11468 76
imp 11445 11469
imp 11470 76
imp 11471 727
imp 11472 76
imp 11473 76
imp 11440 11474
imp 11475 76
imp 11476 76
all 11477
imp 11478 76
imp 11479 76
all 11480
imp 11481 76
imp 11482 5642
imp 11483 76
imp 11484 76
imp 11425 11485
imp 11486 76
imp 11487 76
all 11488
imp 11489 76
imp 11490 76
all 11491
imp 11492 76
imp 1098 7218
all 11494
imp 11495 76
imp 5447 11496
imp 11497 76
imp 11498 76
imp 332 11499
imp 11500 76
imp 11501 76
all 11502
imp 11503 76
imp 11504 76
all 11505
imp 11506 76
* 709 587
s 11508
= 147 11509
imp 11510 76
all 11511
imp 11512 76
* 1 11509
+ 11514 17
= 608 11515
imp 11516 76
all 11517
imp 11518 76
imp 11519 76
imp 11513 11520
imp 11521 76
= 3097 367
imp 11523 76
all 11524
imp 11525 76
imp 11526 161
+ 367 1
= 11528 386
imp 11529 76
all 11530
imp 11531 76
+ 608 99
= 11533 470
imp 8934 76
imp 1936 11535
imp 11536 76
imp 11537 76
imp 403 11538
imp 11539 76
imp 11540 76
all 11541
imp 11542 76
imp 11543 76
all 11544
imp 11545 76
imp 11546 540
imp 11547 76
imp 11548 76
imp 3142 11549
imp 11550 76
imp 11551 76
imp 11534 11552
imp 11553 76
imp 11554 76
all 11555
imp 11556 76
imp 11557 76
all 11558
imp 11559 76
imp 11560 76
all 11561
imp 11562 76
imp 11563 76
all 11564
imp 11565 76
imp 11532 11566
imp 11567 76
imp 11527 11568
imp 11569 76
imp 11570 727
imp 11571 76
imp 11572 76
imp 11522 11573
imp 11574 76
imp 11575 76
all 11576
imp 11577 76
imp 11578 76
all 11579
imp 11580 76
imp 11581 7120
imp 11582 76
imp 11583 76
imp 11507 11584
imp 11585 76
imp 11586 76
all 11587
imp 11588 76
imp 11589 76
all 11590
imp 11591 76
= 432 353
imp 11593 76
all 11594
imp 11595 76
+ 358 200
= 17 11597
imp 11598 76
all 11599
imp 11600 76
imp 11601 76
imp 11596 11602
imp 11603 76
imp 11604 11414
imp 11605 76
imp 11606 76
imp 332 11607
imp 11608 76
imp 11609 76
all 11610
imp 11611 76
imp 11612 76
all 11613
imp 11614 76
= 200 25
imp 11616 76
imp 11482 11617
imp 11618 76
imp 11619 76
imp 11615 11620
imp 11621 76
imp 11622 76
all 11623
imp 11624 76
spec 11590 5 3417
spec 11623 1 3417
= 200 325
imp 11628 76
all 11629
imp 11630 76
imp 11631 76
imp 323 11632
imp 11633 76
= 200 1461
imp 11635 76
all 11636
imp 11637 76
imp 11638 76
imp 1459 11639
imp 11640 76
= 375 289
imp 11642 76
all 11643
imp 11644 76
imp 11645 76
imp 287 11646
imp 11647 76
= 375 749
imp 11649 76
all 11650
imp 11651 76
imp 11652 76
imp 747 11653
imp 11654 76
imp 11655 76
imp 11050 11656
imp 11657 76
imp 11658 76
imp 11648 11659
imp 11660 76
imp 11661 76
all 11662
imp 11663 76
imp 11664 76
all 11665
imp 11666 76
imp 1472 11667
all 11668
imp 11669 76
imp 11641 11670
imp 11671 76
imp 11672 76
imp 11634 11673
imp 11674 76
imp 11675 76
all 11676
imp 11677 76
spec 11225 99 3417
* 316 99
s 11680
= 317 11681
imp 11682 76
all 11683
imp 11684 76
* 1 11681
+ 11686 0
= 114 11687
imp 11688 76
all 11689
imp 11690 76
imp 11691 76
imp 11685 11692
imp 11693 76
* 221 506
s 11695
= 147 11696
imp 11697 76
all 11698
imp 11699 76
* 1 11696
+ 11701 17
= 584 11702
imp 11703 76
all 11704
imp 11705 76
imp 11706 76
imp 11700 11707
imp 11708 76
* 741 506
s 11710
= 740 11711
imp 11712 76
all 11713
imp 11714 76
* 1 11711
+ 11716 18
= 584 11717
imp 11718 76
all 11719
imp 11720 76
imp 11721 76
imp 11715 11722
imp 11723 76
imp 11724 76
imp 2102 11725
imp 11726 76
imp 11727 76
imp 11709 11728
imp 11729 76
imp 11730 76
all 11731
imp 11732 76
imp 11733 76
all 11734
imp 11735 76
imp 1275 11736
all 11737
imp 11738 76
imp 11310 11739
imp 11740 76
imp 11741 76
imp 11694 11742
imp 11743 76
spec 11676 17 3417
mp 11694 3417 3417
mp 11310 3417 3417
* 221 584
s 11748
= 147 11749
imp 11750 76
all 11751
imp 11752 76
* 1 11749
+ 11754 17
= 375 11755
imp 11756 76
all 11757
imp 11758 76
imp 11759 76
imp 11753 11760
imp 11761 76
* 741 584
s 11763
= 740 11764
imp 11765 76
all 11766
imp 11767 76
* 1 11764
+ 11769 18
= 375 11770
imp 11771 76
all 11772
imp 11773 76
imp 11774 76
imp 11768 11775
imp 11776 76
imp 11777 76
imp 11050 11778
imp 11779 76
imp 11780 76
imp 11762 11781
imp 11782 76
imp 11783 76
all 11784
imp 11785 76
imp 11786 76
all 11787
imp 11788 76
imp 4129 11789
spec 11790 1 3417
= 8020 585
imp 11792 76
all 11793
imp 11794 76
= 381 5
imp 11796 76
all 11797
imp 11798 76
imp 11799 182
imp 502 11800
= 333 17
imp 11802 76
all 11803
imp 11804 76
= 333 5
imp 11806 76
all 11807
imp 11808 76
imp 95 11809
imp 11805 11810
all 11811
spec 112 163 3417
spec 11812 506 11813
spec 11801 507 11814
mp 1275 11815 3417
spec 89 506 3417
mp 11795 11816 11817
mp 2676 11791 11818
intro 11819
gen 11820
mp 11738 11747 11821
intro 11822
mp 11741 11746 11823
intro 11824
mp 11744 11745 11825
intro 11826
mp 11678 11679 11827
intro 11828
mp 11227 3417 11829
mp 11284 3417 3417
= 432 11312
imp 11832 76
all 11833
imp 11834 76
+ 11317 200
= 114 11836
imp 11837 76
all 11838
imp 11839 76
imp 11840 76
imp 11835 11841
imp 11842 76
* 4110 114
s 11844
= 5653 11845
imp 11846 76
all 11847
imp 11848 76
* 1 11845
+ 11850 506
= 200 11851
imp 11852 76
all 11853
imp 11854 76
imp 11855 76
imp 11849 11856
imp 11857 76
= 7 11845
imp 11859 76
all 11860
imp 11861 76
+ 11850 5
= 200 11863
imp 11864 76
all 11865
imp 11866 76
imp 11867 76
imp 11862 11868
imp 11869 76
= 200 1
imp 11870 11871
imp 11858 11872
* 5654 200
s 11874
= 147 11875
imp 11876 76
all 11877
imp 11878 76
* 1 11875
+ 11880 17
= 506 11881
imp 11882 76
all 11883
imp 11884 76
imp 11885 76
imp 11879 11886
imp 11887 76
= 7 11875
imp 11889 76
all 11890
imp 11891 76
+ 11880 5
= 506 11893
imp 11894 76
all 11895
imp 11896 76
imp 11897 76
imp 11892 11898
imp 11899 76
imp 11900 91
imp 11888 11901
all 11902
= 7 11696
imp 11904 76
all 11905
imp 11906 76
+ 11701 5
= 584 11908
imp 11909 76
all 11910
imp 11911 76
imp 11912 76
imp 11907 11913
imp 11914 76
imp 11915 91
imp 11709 11916
all 11917
all 11918
= 375 301
imp 11920 76
all 11921
imp 11922 76
imp 11923 76
imp 300 11924
imp 11925 76
imp 11926 91
imp 11648 11927
all 11928
all 11929
all 11930
spec 314 99 3417
spec 11931 17 11932
spec 11919 201 11933
spec 11903 114 11934
spec 11873 8 11935
mp 11843 11936 3417
mp 11325 11937 3417
mp 4098 11831 11938
intro 11939
mp 11286 11830 11940
intro 11941
mp 11289 11627 11942
intro 11943
mp 11625 11626 11944
intro 11945
intro 11946
mp 11325 3417 3417
intro 11948
intro 11949
mp 11327 3417 11950
intro 11951
dne 11952
mp 11325 11947 11953
intro 11954
intro 11831
intro 11956
mp 11327 3417 11957
intro 11958
dne 11959
mp 11284 11955 11960
intro 11961
mp 11328 3417 3417
intro 11963
intro 11964
mp 11330 3417 11965
intro 11966
dne 11967
mp 11328 11962 11968
intro 11969
intro 11747
intro 11971
mp 11330 3417 11972
intro 11973
dne 11974
mp 11310 11970 11975
intro 11976
mp 11331 11977 3417
mp 11592 3417 11978
intro 11979
gen 11980
mp 11333 3417 11981
intro 11982
dne 11983
mp 11493 3417 11984
intro 11985
gen 11986
mp 11336 11343 11987
intro 11988
dne 11989
intro 11990
mp 2008 3417 3417
intro 11992
intro 11993
mp 2010 3417 11994
intro 11995
dne 11996
mp 2008 11991 11997
intro 11998
mp 1075 3417 3417
intro 12000
intro 12001
mp 2010 3417 12002
intro 12003
dne 12004
mp 1075 11999 12005
intro 12006
mp 2011 3417 3417
intro 12008
intro 12009
mp 2013 3417 12010
intro 12011
dne 12012
mp 2011 12007 12013
intro 12014
mp 332 3417 3417
intro 12016
intro 12017
mp 2013 3417 12018
intro 12019
dne 12020
mp 332 12015 12021
intro 12022
mp 2014 12023 3417
mp 11295 3417 12024
intro 12025
gen 12026
mp 2016 3417 12027
intro 12028
dne 12029
mp 11145 3417 12030
intro 12031
gen 12032
mp 2019 3417 12033
intro 12034
dne 12035
intro 12036
gen 12037
gen 12038
gen 12039
gen 12040
gen 12041
mp 2237 11008 12042
intro 12043
imp 4145 5705
all 12045
imp 12046 76
imp 4141 12047
imp 12048 76
imp 12049 76
imp 332 12050
imp 12051 76
imp 12052 76
all 12053
imp 12054 76
imp 12055 76
all 12056
imp 12057 76
imp 12058 757
imp 12059 76
imp 12060 76
imp 296 12061
imp 12062 76
imp 12063 76
all 12064
imp 12065 76
imp 12066 76
all 12067
imp 12068 76
imp 1472 12069
all 12070
imp 12071 76
imp 2909 12072
imp 12073 76
imp 12074 76
imp 332 12075
imp 12076 76
imp 12077 76
all 12078
imp 12079 76
imp 12080 76
all 12081
imp 12082 76
= 333 2244
imp 12084 76
all 12085
imp 12086 76
+ 2249 99
= 17 12088
imp 12089 76
all 12090
imp 12091 76
imp 12092 76
imp 12087 12093
imp 12094 76
imp 3970 819
imp 12096 76
imp 12097 76
all 12098
imp 12099 76
imp 12100 10120
imp 12101 76
imp 12102 76
all 12103
imp 12104 76
imp 12105 76
all 12106
imp 12107 76
* 1276 598
s 12109
= 7 12110
imp 12111 76
all 12112
imp 12113 76
* 1 12110
+ 12115 5
= 462 12116
imp 12117 76
all 12118
imp 12119 76
imp 12120 76
imp 12114 12121
imp 12122 76
imp 12123 727
imp 12124 76
imp 12125 76
imp 12108 12126
imp 12127 76
imp 12128 76
all 12129
imp 12130 76
imp 12131 76
all 12132
imp 12133 76
imp 12134 757
imp 12135 76
imp 12136 76
imp 296 12137
imp 12138 76
imp 12139 76
all 12140
imp 12141 76
imp 12142 76
all 12143
imp 12144 76
imp 2261 12145
all 12146
imp 12147 76
imp 12095 12148
imp 12149 76
imp 12150 76
imp 332 12151
imp 12152 76
imp 12153 76
all 12154
imp 12155 76
imp 12156 76
all 12157
imp 12158 76
imp 12159 11134
imp 12160 76
imp 12161 76
imp 12083 12162
imp 12163 76
imp 12164 76
all 12165
imp 12166 76
imp 12167 76
all 12168
imp 12169 76
imp 3764 5796
all 12171
imp 12172 76
imp 3760 12173
imp 12174 76
imp 12175 76
imp 332 12176
imp 12177 76
imp 12178 76
all 12179
imp 12180 76
imp 12181 76
all 12182
imp 12183 76
imp 12184 757
imp 12185 76
imp 12186 76
imp 296 12187
imp 12188 76
imp 12189 76
all 12190
imp 12191 76
imp 12192 76
all 12193
imp 12194 76
imp 2261 12195
all 12196
imp 12197 76
imp 2287 12198
imp 12199 76
imp 12200 76
imp 332 12201
imp 12202 76
imp 12203 76
all 12204
imp 12205 76
imp 12206 76
all 12207
imp 12208 76
imp 824 4038
imp 12210 76
imp 12211 76
all 12212
imp 12213 76
imp 12214 76
all 12215
imp 12216 76
* 609 462
s 12218
= 7 12219
imp 12220 76
all 12221
imp 12222 76
* 1 12219
+ 12224 5
= 716 12225
imp 12226 76
all 12227
imp 12228 76
imp 12229 76
imp 12223 12230
imp 12231 76
imp 12232 727
imp 12233 76
imp 12234 76
imp 12217 12235
imp 12236 76
imp 12237 76
all 12238
imp 12239 76
imp 12240 76
all 12241
imp 12242 76
imp 12243 757
imp 12244 76
imp 12245 76
imp 296 12246
imp 12247 76
imp 12248 76
all 12249
imp 12250 76
imp 12251 76
all 12252
imp 12253 76
imp 371 12254
all 12255
imp 12256 76
imp 366 12257
imp 12258 76
imp 12259 76
imp 332 12260
imp 12261 76
imp 12262 76
all 12263
imp 12264 76
imp 12265 76
all 12266
imp 12267 76
imp 12268 4099
imp 12269 76
imp 12270 76
imp 12209 12271
imp 12272 76
imp 12273 76
all 12274
imp 12275 76
imp 12276 76
all 12277
imp 12278 76
imp 12268 11326
imp 12280 76
imp 12281 76
imp 11310 12282
imp 12283 76
imp 12284 76
all 12285
imp 12286 76
imp 12287 76
all 12288
spec 1755 99 3417
mp 11340 12290 11342
imp 4212 5479
all 12292
imp 12293 76
imp 4208 12294
imp 12295 76
imp 12296 76
imp 332 12297
imp 12298 76
imp 12299 76
all 12300
imp 12301 76
imp 12302 76
all 12303
imp 12304 76
imp 12305 757
imp 12306 76
imp 12307 76
imp 296 12308
imp 12309 76
imp 12310 76
all 12311
imp 12312 76
imp 12313 76
all 12314
imp 12315 76
imp 371 12316
all 12317
imp 12318 76
imp 4196 12319
imp 12320 76
imp 12321 76
imp 332 12322
imp 12323 76
imp 12324 76
all 12325
imp 12326 76
imp 12327 76
all 12328
imp 12329 76
imp 1702 4432
imp 12331 76
imp 12332 76
all 12333
imp 12334 76
imp 12335 76
all 12336
imp 12337 76
* 471 716
s 12339
= 7 12340
imp 12341 76
all 12342
imp 12343 76
* 1 12340
+ 12345 5
= 372 12346
imp 12347 76
all 12348
imp 12349 76
imp 12350 76
imp 12344 12351
imp 12352 76
imp 12353 727
imp 12354 76
imp 12355 76
imp 12338 12356
imp 12357 76
imp 12358 76
all 12359
imp 12360 76
imp 12361 76
all 12362
imp 12363 76
imp 12364 757
imp 12365 76
imp 12366 76
imp 296 12367
imp 12368 76
imp 12369 76
all 12370
imp 12371 76
imp 12372 76
all 12373
imp 12374 76
imp 1098 12375
all 12376
imp 12377 76
imp 1094 12378
imp 12379 76
imp 12380 76
imp 332 12381
imp 12382 76
imp 12383 76
all 12384
imp 12385 76
imp 12386 76
all 12387
imp 12388 76
imp 12389 5642
imp 12390 76
imp 12391 76
imp 12330 12392
imp 12393 76
imp 12394 76
all 12395
imp 12396 76
imp 12397 76
all 12398
imp 12399 76
imp 4533 5883
all 12401
imp 12402 76
imp 4529 12403
imp 12404 76
imp 12405 76
imp 332 12406
imp 12407 76
imp 12408 76
all 12409
imp 12410 76
imp 12411 76
all 12412
imp 12413 76
imp 12414 757
imp 12415 76
imp 12416 76
imp 296 12417
imp 12418 76
imp 12419 76
all 12420
imp 12421 76
imp 12422 76
all 12423
imp 12424 76
imp 1098 12425
all 12426
imp 12427 76
imp 5447 12428
imp 12429 76
imp 12430 76
imp 332 12431
imp 12432 76
imp 12433 76
all 12434
imp 12435 76
imp 12436 76
all 12437
imp 12438 76
imp 2567 5581
imp 12440 76
imp 12441 76
all 12442
imp 12443 76
imp 12444 76
all 12445
imp 12446 76
* 932 372
s 12448
= 7 12449
imp 12450 76
all 12451
imp 12452 76
* 1 12449
+ 12454 5
= 1099 12455
imp 12456 76
all 12457
imp 12458 76
imp 12459 76
imp 12453 12460
imp 12461 76
imp 12462 727
imp 12463 76
imp 12464 76
imp 12447 12465
imp 12466 76
imp 12467 76
all 12468
imp 12469 76
imp 12470 76
all 12471
imp 12472 76
imp 12473 757
imp 12474 76
imp 12475 76
imp 296 12476
imp 12477 76
imp 12478 76
all 12479
imp 12480 76
imp 12481 76
all 12482
imp 12483 76
imp 2991 12484
all 12485
imp 12486 76
imp 2987 12487
imp 12488 76
imp 12489 76
imp 332 12490
imp 12491 76
imp 12492 76
all 12493
imp 12494 76
imp 12495 76
all 12496
imp 12497 76
imp 12498 7120
imp 12499 76
imp 12500 76
imp 12439 12501
imp 12502 76
imp 12503 76
all 12504
imp 12505 76
imp 12506 76
all 12507
imp 12508 76
imp 11604 12319
imp 12510 76
imp 12511 76
imp 332 12512
imp 12513 76
imp 12514 76
all 12515
imp 12516 76
imp 12517 76
all 12518
imp 12519 76
imp 12389 11617
imp 12521 76
imp 12522 76
imp 12520 12523
imp 12524 76
imp 12525 76
all 12526
imp 12527 76
spec 12507 5 3417
spec 12526 1 3417
imp 12058 11656
imp 12531 76
imp 12532 76
imp 11648 12533
imp 12534 76
imp 12535 76
all 12536
imp 12537 76
imp 12538 76
all 12539
imp 12540 76
imp 1472 12541
all 12542
imp 12543 76
imp 11641 12544
imp 12545 76
imp 12546 76
imp 11634 12547
imp 12548 76
imp 12549 76
all 12550
imp 12551 76
spec 12207 99 3417
imp 1814 11725
imp 12554 76
imp 12555 76
imp 11709 12556
imp 12557 76
imp 12558 76
all 12559
imp 12560 76
imp 12561 76
all 12562
imp 12563 76
imp 1275 12564
all 12565
imp 12566 76
imp 11310 12567
imp 12568 76
imp 12569 76
imp 11694 12570
imp 12571 76
spec 12550 17 3417
imp 12058 11778
imp 12574 76
imp 12575 76
imp 11762 12576
imp 12577 76
imp 12578 76
all 12579
imp 12580 76
imp 12581 76
all 12582
imp 12583 76
imp 4129 12584
spec 12585 1 3417
mp 2676 12586 11818
intro 12587
gen 12588
mp 12566 11747 12589
intro 12590
mp 12569 11746 12591
intro 12592
mp 12572 12573 12593
intro 12594
mp 12552 12553 12595
intro 12596
mp 12209 3417 12597
mp 12268 3417 3417
mp 4098 12599 11938
intro 12600
mp 12270 12598 12601
intro 12602
mp 12273 12530 12603
intro 12604
mp 12528 12529 12605
intro 12606
intro 12607
mp 12280 3417 11950
intro 12609
dne 12610
mp 11325 12608 12611
intro 12612
intro 12599
intro 12614
mp 12280 3417 12615
intro 12616
dne 12617
mp 12268 12613 12618
intro 12619
mp 12281 3417 3417
intro 12621
intro 12622
mp 12283 3417 12623
intro 12624
dne 12625
mp 12281 12620 12626
intro 12627
mp 12283 3417 11972
intro 12629
dne 12630
mp 11310 12628 12631
intro 12632
mp 12284 12633 3417
mp 12509 3417 12634
intro 12635
gen 12636
mp 12286 3417 12637
intro 12638
dne 12639
mp 12400 3417 12640
intro 12641
gen 12642
mp 12289 12291 12643
intro 12644
dne 12645
intro 12646
mp 1756 3417 3417
intro 12648
intro 12649
mp 1758 3417 12650
intro 12651
dne 12652
mp 1756 12647 12653
intro 12654
mp 1758 3417 12002
intro 12656
dne 12657
mp 1075 12655 12658
intro 12659
mp 1759 3417 3417
intro 12661
intro 12662
mp 1761 3417 12663
intro 12664
dne 12665
mp 1759 12660 12666
intro 12667
mp 1761 3417 12018
intro 12669
dne 12670
mp 332 12668 12671
intro 12672
mp 1762 12673 3417
mp 12279 3417 12674
intro 12675
gen 12676
mp 1764 3417 12677
intro 12678
dne 12679
mp 12170 3417 12680
intro 12681
gen 12682
mp 1767 3417 12683
intro 12684
dne 12685
intro 12686
gen 12687
gen 12688
gen 12689
gen 12690
gen 12691
gen 12692
mp 1903 12044 12693
intro 12694
imp 4145 3864
all 12696
imp 12697 76
imp 4141 12698
imp 12699 76
imp 12700 76
imp 332 12701
imp 12702 76
imp 12703 76
all 12704
imp 12705 76
imp 12706 76
all 12707
imp 12708 76
imp 12709 757
imp 12710 76
imp 12711 76
imp 296 12712
imp 12713 76
imp 12714 76
all 12715
imp 12716 76
imp 12717 76
all 12718
imp 12719 76
imp 1472 12720
all 12721
imp 12722 76
imp 2909 12723
imp 12724 76
imp 12725 76
imp 332 12726
imp 12727 76
imp 12728 76
all 12729
imp 12730 76
imp 12731 76
all 12732
imp 12733 76
imp 3975 10120
imp 12735 76
imp 12736 76
all 12737
imp 12738 76
imp 12739 76
all 12740
imp 12741 76
imp 12742 12126
imp 12743 76
imp 12744 76
all 12745
imp 12746 76
imp 12747 76
all 12748
imp 12749 76
imp 12750 757
imp 12751 76
imp 12752 76
imp 296 12753
imp 12754 76
imp 12755 76
all 12756
imp 12757 76
imp 12758 76
all 12759
imp 12760 76
imp 2261 12761
all 12762
imp 12763 76
imp 12095 12764
imp 12765 76
imp 12766 76
imp 332 12767
imp 12768 76
imp 12769 76
all 12770
imp 12771 76
imp 12772 76
all 12773
imp 12774 76
imp 12775 11134
imp 12776 76
imp 12777 76
imp 12734 12778
imp 12779 76
imp 12780 76
all 12781
imp 12782 76
imp 12783 76
all 12784
imp 12785 76
imp 3764 4330
all 12787
imp 12788 76
imp 3760 12789
imp 12790 76
imp 12791 76
imp 332 12792
imp 12793 76
imp 12794 76
all 12795
imp 12796 76
imp 12797 76
all 12798
imp 12799 76
imp 12800 757
imp 12801 76
imp 12802 76
imp 296 12803
imp 12804 76
imp 12805 76
all 12806
imp 12807 76
imp 12808 76
all 12809
imp 12810 76
imp 2261 12811
all 12812
imp 12813 76
imp 2287 12814
imp 12815 76
imp 12816 76
imp 332 12817
imp 12818 76
imp 12819 76
all 12820
imp 12821 76
imp 12822 76
all 12823
imp 12824 76
imp 583 4038
imp 12826 76
imp 12827 76
all 12828
imp 12829 76
imp 12830 76
all 12831
imp 12832 76
imp 12833 12235
imp 12834 76
imp 12835 76
all 12836
imp 12837 76
imp 12838 76
all 12839
imp 12840 76
imp 12841 757
imp 12842 76
imp 12843 76
imp 296 12844
imp 12845 76
imp 12846 76
all 12847
imp 12848 76
imp 12849 76
all 12850
imp 12851 76
imp 371 12852
all 12853
imp 12854 76
imp 366 12855
imp 12856 76
imp 12857 76
imp 332 12858
imp 12859 76
imp 12860 76
all 12861
imp 12862 76
imp 12863 76
all 12864
imp 12865 76
imp 12866 4099
imp 12867 76
imp 12868 76
imp 12825 12869
imp 12870 76
imp 12871 76
all 12872
imp 12873 76
imp 12874 76
all 12875
imp 12876 76
imp 12866 11326
imp 12878 76
imp 12879 76
imp 11310 12880
imp 12881 76
imp 12882 76
all 12883
imp 12884 76
imp 12885 76
all 12886
spec 1246 99 3417
mp 11340 12888 11342
imp 4212 4651
all 12890
imp 12891 76
imp 4208 12892
imp 12893 76
imp 12894 76
imp 332 12895
imp 12896 76
imp 12897 76
all 12898
imp 12899 76
imp 12900 76
all 12901
imp 12902 76
imp 12903 757
imp 12904 76
imp 12905 76
imp 296 12906
imp 12907 76
imp 12908 76
all 12909
imp 12910 76
imp 12911 76
all 12912
imp 12913 76
imp 371 12914
all 12915
imp 12916 76
imp 4196 12917
imp 12918 76
imp 12919 76
imp 332 12920
imp 12921 76
imp 12922 76
all 12923
imp 12924 76
imp 12925 76
all 12926
imp 12927 76
imp 1175 4432
imp 12929 76
imp 12930 76
all 12931
imp 12932 76
imp 12933 76
all 12934
imp 12935 76
imp 12936 12356
imp 12937 76
imp 12938 76
all 12939
imp 12940 76
imp 12941 76
all 12942
imp 12943 76
imp 12944 757
imp 12945 76
imp 12946 76
imp 296 12947
imp 12948 76
imp 12949 76
all 12950
imp 12951 76
imp 12952 76
all 12953
imp 12954 76
imp 1098 12955
all 12956
imp 12957 76
imp 1094 12958
imp 12959 76
imp 12960 76
imp 332 12961
imp 12962 76
imp 12963 76
all 12964
imp 12965 76
imp 12966 76
all 12967
imp 12968 76
imp 12969 5642
imp 12970 76
imp 12971 76
imp 12928 12972
imp 12973 76
imp 12974 76
all 12975
imp 12976 76
imp 12977 76
all 12978
imp 12979 76
imp 4533 4919
all 12981
imp 12982 76
imp 4529 12983
imp 12984 76
imp 12985 76
imp 332 12986
imp 12987 76
imp 12988 76
all 12989
imp 12990 76
imp 12991 76
all 12992
imp 12993 76
imp 12994 757
imp 12995 76
imp 12996 76
imp 296 12997
imp 12998 76
imp 12999 76
all 13000
imp 13001 76
imp 13002 76
all 13003
imp 13004 76
imp 1098 13005
all 13006
imp 13007 76
imp 5447 13008
imp 13009 76
imp 13010 76
imp 332 13011
imp 13012 76
imp 13013 76
all 13014
imp 13015 76
imp 13016 76
all 13017
imp 13018 76
imp 2478 5581
imp 13020 76
imp 13021 76
all 13022
imp 13023 76
imp 13024 76
all 13025
imp 13026 76
imp 13027 12465
imp 13028 76
imp 13029 76
all 13030
imp 13031 76
imp 13032 76
all 13033
imp 13034 76
imp 13035 757
imp 13036 76
imp 13037 76
imp 296 13038
imp 13039 76
imp 13040 76
all 13041
imp 13042 76
imp 13043 76
all 13044
imp 13045 76
imp 2991 13046
all 13047
imp 13048 76
imp 2987 13049
imp 13050 76
imp 13051 76
imp 332 13052
imp 13053 76
imp 13054 76
all 13055
imp 13056 76
imp 13057 76
all 13058
imp 13059 76
imp 13060 7120
imp 13061 76
imp 13062 76
imp 13019 13063
imp 13064 76
imp 13065 76
all 13066
imp 13067 76
imp 13068 76
all 13069
imp 13070 76
imp 11604 12917
imp 13072 76
imp 13073 76
imp 332 13074
imp 13075 76
imp 13076 76
all 13077
imp 13078 76
imp 13079 76
all 13080
imp 13081 76
imp 12969 11617
imp 13083 76
imp 13084 76
imp 13082 13085
imp 13086 76
imp 13087 76
all 13088
imp 13089 76
spec 13069 5 3417
spec 13088 1 3417
imp 12709 11656
imp 13093 76
imp 13094 76
imp 11648 13095
imp 13096 76
imp 13097 76
all 13098
imp 13099 76
imp 13100 76
all 13101
imp 13102 76
imp 1472 13103
all 13104
imp 13105 76
imp 11641 13106
imp 13107 76
imp 13108 76
imp 11634 13109
imp 13110 76
imp 13111 76
all 13112
imp 13113 76
spec 12823 99 3417
imp 1428 11725
imp 13116 76
imp 13117 76
imp 11709 13118
imp 13119 76
imp 13120 76
all 13121
imp 13122 76
imp 13123 76
all 13124
imp 13125 76
imp 1275 13126
all 13127
imp 13128 76
imp 11310 13129
imp 13130 76
imp 13131 76
imp 11694 13132
imp 13133 76
spec 13112 17 3417
imp 12709 11778
imp 13136 76
imp 13137 76
imp 11762 13138
imp 13139 76
imp 13140 76
all 13141
imp 13142 76
imp 13143 76
all 13144
imp 13145 76
imp 4129 13146
spec 13147 1 3417
mp 2676 13148 11818
intro 13149
gen 13150
mp 13128 11747 13151
intro 13152
mp 13131 11746 13153
intro 13154
mp 13134 13135 13155
intro 13156
mp 13114 13115 13157
intro 13158
mp 12825 3417 13159
mp 12866 3417 3417
mp 4098 13161 11938
intro 13162
mp 12868 13160 13163
intro 13164
mp 12871 13092 13165
intro 13166
mp 13090 13091 13167
intro 13168
intro 13169
mp 12878 3417 11950
intro 13171
dne 13172
mp 11325 13170 13173
intro 13174
intro 13161
intro 13176
mp 12878 3417 13177
intro 13178
dne 13179
mp 12866 13175 13180
intro 13181
mp 12879 3417 3417
intro 13183
intro 13184
mp 12881 3417 13185
intro 13186
dne 13187
mp 12879 13182 13188
intro 13189
mp 12881 3417 11972
intro 13191
dne 13192
mp 11310 13190 13193
intro 13194
mp 12882 13195 3417
mp 13071 3417 13196
intro 13197
gen 13198
mp 12884 3417 13199
intro 13200
dne 13201
mp 12980 3417 13202
intro 13203
gen 13204
mp 12887 12889 13205
intro 13206
dne 13207
intro 13208
mp 1247 3417 3417
intro 13210
intro 13211
mp 1249 3417 13212
intro 13213
dne 13214
mp 1247 13209 13215
intro 13216
mp 1249 3417 12002
intro 13218
dne 13219
mp 1075 13217 13220
intro 13221
mp 1250 3417 3417
intro 13223
intro 13224
mp 1252 3417 13225
intro 13226
dne 13227
mp 1250 13222 13228
intro 13229
mp 1252 3417 12018
intro 13231
dne 13232
mp 332 13230 13233
intro 13234
mp 1253 13235 3417
mp 12877 3417 13236
intro 13237
gen 13238
mp 1255 3417 13239
intro 13240
dne 13241
mp 12786 3417 13242
intro 13243
gen 13244
mp 1258 3417 13245
intro 13246
dne 13247
intro 13248
gen 13249
gen 13250
gen 13251
gen 13252
gen 13253
gen 13254
mp 1697 12695 13255
intro 13256
= 5 0
* 316 17
s 13259
= 199 13260
imp 13261 76
all 13262
imp 13263 76
* 1 13260
+ 13265 114
= 99 13266
imp 13267 76
all 13268
imp 13269 76
imp 13270 76
imp 13264 13271
imp 13272 76
= 7 13260
imp 13274 76
all 13275
imp 13276 76
+ 13265 5
= 99 13278
imp 13279 76
all 13280
imp 13281 76
imp 13282 76
imp 13277 13283
imp 13284 76
= 99 1
imp 13285 13286
imp 13273 13287
= 147 11681
imp 13289 76
all 13290
imp 13291 76
+ 11686 17
= 114 13293
imp 13294 76
all 13295
imp 13296 76
imp 13297 76
imp 13292 13298
imp 13299 76
= 7 11681
imp 13301 76
all 13302
imp 13303 76
+ 11686 5
= 114 13305
imp 13306 76
all 13307
imp 13308 76
imp 13309 76
imp 13304 13310
imp 13311 76
imp 13312 91
imp 13300 13313
all 13314
= 506 289
imp 13316 76
all 13317
imp 13318 76
imp 13319 76
imp 287 13320
imp 13321 76
= 506 301
imp 13323 76
all 13324
imp 13325 76
imp 13326 76
imp 300 13327
imp 13328 76
imp 13329 91
imp 13322 13330
all 13331
all 13332
all 13333
spec 314 5 3417
spec 13334 1 13335
spec 312 0 13336
spec 13315 17 13337
spec 13288 0 13338
mp 345 13339 3417
mp 332 13340 3417
intro 13341
mp 1042 3417 3417
intro 13343
intro 13344
mp 1044 3417 13345
intro 13346
dne 13347
mp 1042 13342 13348
intro 13349
mp 345 3417 3417
intro 13351
intro 13352
mp 1044 3417 13353
intro 13354
dne 13355
mp 345 13350 13356
intro 13357
mp 1045 3417 3417
intro 13359
intro 13360
mp 1047 3417 13361
intro 13362
dne 13363
mp 1045 13358 13364
intro 13365
mp 1047 3417 12018
intro 13367
dne 13368
mp 332 13366 13369
intro 13370
mp 1048 13371 3417
mp 573 3417 13372
intro 13373
gen 13374
mp 1050 3417 13375
intro 13376
dne 13377
mp 13258 3417 13378
intro 13379
gen 13380
mp 1053 3417 13381
intro 13382
dne 13383
intro 13384
gen 13385
gen 13386
gen 13387
gen 13388
mp 1059 13257 13389
intro 13390
mp 878 3417 3417
intro 13392
intro 13393
mp 880 3417 13394
intro 13395
dne 13396
mp 878 13342 13397
intro 13398
mp 880 3417 13353
intro 13400
dne 13401
mp 345 13399 13402
intro 13403
mp 881 3417 3417
intro 13405
intro 13406
mp 883 3417 13407
intro 13408
dne 13409
mp 881 13404 13410
intro 13411
mp 883 3417 12018
intro 13413
dne 13414
mp 332 13412 13415
intro 13416
mp 884 13417 3417
mp 573 3417 13418
intro 13419
gen 13420
mp 886 3417 13421
intro 13422
dne 13423
mp 13258 3417 13424
intro 13425
gen 13426
mp 889 3417 13427
intro 13428
dne 13429
intro 13430
gen 13431
gen 13432
gen 13433
gen 13434
gen 13435
mp 896 13391 13436
intro 13437
mp 795 3417 3417
intro 13439
intro 13440
mp 797 3417 13441
intro 13442
dne 13443
mp 795 13342 13444
intro 13445
mp 797 3417 13353
intro 13447
dne 13448
mp 345 13446 13449
intro 13450
mp 798 3417 3417
intro 13452
intro 13453
mp 800 3417 13454
intro 13455
dne 13456
mp 798 13451 13457
intro 13458
mp 800 3417 12018
intro 13460
dne 13461
mp 332 13459 13462
intro 13463
mp 801 13464 3417
mp 573 3417 13465
intro 13466
gen 13467
mp 803 3417 13468
intro 13469
dne 13470
mp 13258 3417 13471
intro 13472
gen 13473
mp 806 3417 13474
intro 13475
dne 13476
intro 13477
gen 13478
gen 13479
gen 13480
gen 13481
gen 13482
mp 813 13438 13483
intro 13484
* 283 1
+ 13486 5
= 13487 200
imp 13488 76
all 13489
imp 13490 76
imp 13491 76
imp 300 13492
imp 13493 76
+ 13486 17
= 13495 200
imp 13496 76
all 13497
imp 13498 76
imp 13499 76
imp 287 13500
imp 13501 76
* 198 200
s 13503
= 333 13504
imp 13505 76
all 13506
imp 13507 76
* 13504 1
+ 13509 99
= 13510 506
imp 13511 76
all 13512
imp 13513 76
imp 13514 76
imp 13508 13515
imp 13516 76
= 7 13504
imp 13518 76
all 13519
imp 13520 76
+ 13509 5
= 13522 506
imp 13523 76
all 13524
imp 13525 76
imp 13526 76
imp 13521 13527
imp 13528 76
imp 13529 570
imp 13517 13530
* 201 506
s 13532
= 147 13533
imp 13534 76
all 13535
imp 13536 76
* 13533 1
+ 13538 17
= 13539 584
imp 13540 76
all 13541
imp 13542 76
imp 13543 76
imp 13537 13544
imp 13545 76
= 7 13533
imp 13547 76
all 13548
imp 13549 76
+ 13538 5
= 13551 584
imp 13552 76
all 13553
imp 13554 76
imp 13555 76
imp 13550 13556
imp 13557 76
imp 13558 91
imp 13546 13559
all 13560
= 227 375
imp 13562 76
all 13563
imp 13564 76
imp 13565 76
imp 225 13566
imp 13567 76
= 239 375
imp 13569 76
all 13570
imp 13571 76
imp 13572 76
imp 238 13573
imp 13574 76
imp 13575 91
imp 13568 13576
all 13577
all 13578
spec 251 114 3417
spec 13579 253 13580
spec 13561 5 13581
spec 13531 1 13582
* 1 13504
+ 13584 5
= 506 13585
imp 13586 76
all 13587
imp 13588 76
imp 13589 76
imp 13521 13590
imp 13591 76
imp 13592 13529
* 146 506
s 13594
= 7 13595
imp 13596 76
all 13597
imp 13598 76
* 1 13595
+ 13600 5
= 584 13601
imp 13602 76
all 13603
imp 13604 76
imp 13605 76
imp 13599 13606
imp 13607 76
* 13595 1
+ 13609 5
= 13610 584
imp 13611 76
all 13612
imp 13613 76
imp 13614 76
imp 13599 13615
imp 13616 76
imp 13608 13617
all 13618
= 375 260
imp 13620 76
all 13621
imp 13622 76
imp 13623 76
imp 258 13624
imp 13625 76
= 269 375
imp 13627 76
all 13628
imp 13629 76
imp 13630 76
imp 258 13631
imp 13632 76
imp 13626 13633
all 13634
all 13635
spec 280 114 3417
spec 13636 99 13637
spec 13619 17 13638
spec 13593 5 13639
mp 296 13640 3417
mp 13502 13583 13641
spec 13593 1 13639
mp 308 13643 3417
mp 13494 13642 13644
intro 13645
intro 13646
gen 13647
gen 13648
gen 13649
gen 13650
gen 13651
mp 315 13485 13652
intro 13653
mp 258 3417 3417
intro 13655
intro 13656
mp 266 3417 13657
intro 13658
dne 13659
mp 258 3417 13660
mp 264 3417 3417
intro 13662
intro 13663
mp 266 3417 13664
intro 13665
dne 13666
spec 13497 1 3417
* 283 5
+ 13669 17
= 13670 1
= 1 200
refl 114
law 13673
subst 13672 114 260 3417 13674
= 13670 42
= 13486 288
spec 59 254 3417
spec 13677 1 13678
refl 269
law 13680
subst 13676 268 259 13679 13681
subst 13671 260 114 13675 13682
mp 270 13668 13683
intro 13684
mp 13499 3417 13685
intro 13686
gen 13687
mp 263 13667 13688
intro 13689
dne 13690
mp 273 13661 13691
intro 13692
intro 13693
gen 13694
gen 13695
gen 13696
gen 13697
mp 281 13654 13698
intro 13699
imp 211 76
all 13701
= 99 17
+ 206 17
= 207 13704
+ 1 99
= 7986 13706
= 114 99
imp 13707 13708
= 8045 13
= 200 5
imp 13710 13711
all 13712
spec 46 99 3417
spec 13713 17 13714
spec 13709 206 13715
* 201 17
+ 13717 114
= 13718 1
= 506 1
* 201 1
+ 13721 99
+ 13717 99
= 13722 13723
= 8 99
imp 13725 76
all 13726
imp 13727 76
imp 13728 570
imp 108 13729
spec 189 5 3417
spec 13730 1 13731
= 333 201
imp 13733 76
all 13734
imp 13735 76
= 199 507
imp 13737 76
all 13738
imp 13739 76
* 201 5
+ 13741 99
= 13742 506
+ 13721 114
= 13744 506
imp 13745 174
imp 13743 13746
imp 13740 13747
= 432 585
imp 13749 76
all 13750
imp 13751 76
+ 508 114
= 13753 584
* 507 1
+ 13755 200
= 13756 584
imp 13757 174
imp 13754 13758
imp 13752 13759
all 13760
= 5653 2242
imp 13762 76
all 13763
imp 13764 76
+ 1454 200
= 13766 375
* 585 1
+ 13768 17
= 13769 375
imp 13770 174
imp 13767 13771
imp 13765 13772
all 13773
all 13774
= 199 351
imp 13776 76
all 13777
imp 13778 76
+ 2243 99
= 13780 350
* 2242 1
+ 13782 17
= 13783 350
imp 13784 174
imp 13781 13785
imp 13779 13786
all 13787
all 13788
all 13789
= 207 367
= 210 367
imp 13792 174
imp 13791 13793
imp 205 13794
all 13795
all 13796
all 13797
all 13798
spec 219 200 3417
spec 13799 114 13800
spec 13790 17 13801
spec 13775 99 13802
spec 13761 1 13803
spec 13748 5 13804
mp 13736 13805 3417
mp 211 13806 3417
mp 208 13807 3417
mp 95 13732 13808
= 432 507
imp 13810 76
all 13811
imp 13812 76
= 13718 506
= 13722 506
imp 13815 13728
imp 13814 13816
imp 13813 13817
= 5653 585
imp 13819 76
all 13820
imp 13821 76
+ 508 200
= 13823 584
+ 13755 114
= 13825 584
imp 13826 174
imp 13824 13827
imp 13822 13828
all 13829
= 586 2242
imp 13831 76
all 13832
imp 13833 76
+ 1454 506
= 13835 375
imp 13836 13771
imp 13834 13837
all 13838
all 13839
spec 13790 99 13801
spec 13840 17 13841
spec 13830 5 13842
spec 13818 1 13843
mp 205 13844 3417
mp 208 13845 3417
mp 211 13846 3417
mp 174 13809 13847
subst 3429 5 1 13848 3616
subst 3619 1 5 13849 3734
refl 13704
law 13851
subst 13724 5 1 13850 13852
= 1 13742
refl 210
law 13855
subst 13854 210 200 3417 13856
subst 13720 210 13704 13853 13857
subst 13719 200 13704 13858 3417
mp 13705 13716 13859
mp 13703 3417 13860
intro 13861
gen 13862
mp 13702 3417 13863
intro 13864
dne 13865
mp 37 3417 13866
intro 13867
gen 13868
mp 230 3417 13869
intro 13870
dne 13871
intro 13872
mp 243 3417 3417
intro 13874
intro 13875
mp 245 3417 13876
intro 13877
dne 13878
mp 243 13873 13879
intro 13880
mp 238 3417 3417
intro 13882
intro 13883
mp 245 3417 13884
intro 13885
dne 13886
mp 238 13881 13887
intro 13888
mp 246 13889 3417
intro 13890
mp 231 3417 3417
intro 13892
intro 13893
mp 233 3417 13894
intro 13895
dne 13896
mp 231 13891 13897
intro 13898
mp 225 3417 3417
intro 13900
intro 13901
mp 233 3417 13902
intro 13903
dne 13904
mp 225 13899 13905
intro 13906
mp 234 13907 3417
intro 13908
intro 13909
gen 13910
gen 13911
gen 13912
gen 13913
mp 252 13700 13914
intro 13915
s 13718
+ 13917 1
= 13918 13718
imp 13919 76
all 13920
imp 13921 76
spec 159 207 3417
+ 13742 1
= 13924 13718
imp 13925 76
all 13926
imp 13927 76
= 13918 13742
imp 13929 76
all 13930
imp 13931 76
+ 11296 200
s 13933
+ 13934 1
* 507 17
+ 13936 114
= 13935 13937
imp 13938 76
all 13939
imp 13940 76
+ 13937 1
= 13942 5
imp 13943 76
all 13944
imp 13945 76
= 13935 5
imp 13947 76
all 13948
imp 13949 76
imp 13946 13950
imp 13941 13951
* 585 114
+ 13953 506
s 13954
+ 13955 1
= 13956 17
imp 13957 76
all 13958
imp 13959 76
= 13956 5
imp 13961 76
all 13962
imp 13963 76
imp 95 13964
imp 13960 13965
all 13966
s 207
spec 112 13968 3417
spec 13967 210 13969
spec 13952 207 13970
+ 13717 201
+ 13972 1
= 13973 13742
imp 13974 76
all 13975
imp 13976 76
= 13918 13972
imp 13978 76
all 13979
imp 13980 76
+ 11296 507
= 13935 13982
imp 13983 76
all 13984
imp 13985 76
+ 13982 1
= 13987 5
imp 13988 76
all 13989
imp 13990 76
imp 13991 13950
imp 13986 13992
+ 206 198
spec 13967 13994 13969
spec 13993 210 13995
+ 13717 198
+ 13997 1
= 13998 13972
imp 13999 76
all 14000
imp 14001 76
= 13918 13997
imp 14003 76
all 14004
imp 14005 76
+ 11296 201
= 13935 14007
imp 14008 76
all 14009
imp 14010 76
+ 14007 1
= 14012 5
imp 14013 76
all 14014
imp 14015 76
imp 14016 13950
imp 14011 14017
+ 206 221
spec 13967 14019 13969
spec 14018 13994 14020
= 13968 14019
= 13917 1
imp 14023 13950
spec 97 13968 3417
spec 14024 14019 14025
= 1 13997
addS 206 99
law 14028
refl 14019
law 14030
subst 14027 14019 13968 14029 14031
mp 14022 14026 14032
mp 14006 14021 14033
+ 13717 1
= 14035 13717
imp 14036 76
all 14037
imp 14038 76
+ 11296 1
= 14040 11296
imp 14041 76
all 14042
imp 14043 76
+ 11296 5
= 14012 14045
imp 14046 76
all 14047
imp 14048 76
imp 10817 14049
imp 14044 14050
+ 13953 1
= 14052 13953
imp 14053 76
all 14054
imp 14055 76
+ 13953 17
+ 14057 1
+ 13953 5
= 14058 14059
imp 14060 76
all 14061
imp 14062 76
imp 95 14063
imp 14056 14064
all 14065
* 2242 200
+ 14067 1
= 14068 99
imp 14069 76
all 14070
imp 14071 76
+ 14067 17
+ 14073 1
= 14074 122
imp 14075 76
all 14076
imp 14077 76
imp 95 14078
imp 14072 14079
all 14080
all 14081
spec 131 206 3417
spec 14082 206 14083
spec 14066 221 14084
spec 14051 198 14085
spec 79 206 3417
mp 14039 14086 14087
mp 205 14088 3417
mp 14002 14034 14089
mp 13981 13996 14090
+ 13741 1
= 14092 13742
imp 14093 76
all 14094
imp 14095 76
= 13973 13741
imp 14097 76
all 14098
imp 14099 76
= 13987 13936
imp 14101 76
all 14102
imp 14103 76
+ 13936 1
= 14105 5
imp 14106 76
all 14107
imp 14108 76
imp 14109 13991
imp 14104 14110
+ 13953 585
+ 14112 1
= 14113 17
imp 14114 76
all 14115
imp 14116 76
= 14113 5
imp 14118 76
all 14119
imp 14120 76
imp 95 14121
imp 14117 14122
all 14123
spec 112 13994 3417
spec 14124 209 14125
spec 14111 210 14126
* 201 146
+ 14128 1
= 14129 13741
imp 14130 76
all 14131
imp 14132 76
= 13973 14128
imp 14134 76
all 14135
imp 14136 76
* 507 221
= 13987 14138
imp 14139 76
all 14140
imp 14141 76
+ 14138 1
= 14143 5
imp 14144 76
all 14145
imp 14146 76
imp 14147 13991
imp 14142 14148
* 198 6
spec 14124 14150 14125
spec 14149 209 14151
= 13994 14150
= 13972 1
imp 14154 13991
spec 97 13994 3417
spec 14155 14150 14156
= 1 14128
mulS 198 5
law 14159
refl 14150
law 14161
subst 14158 14150 13994 14160 14162
mp 14153 14157 14163
mp 14137 14152 14164
= 432 201
imp 14166 76
all 14167
imp 14168 76
= 5653 507
imp 14170 76
all 14171
imp 14172 76
= 14143 508
imp 14174 76
all 14175
imp 14176 76
imp 11809 14177
imp 14173 14178
= 586 585
imp 14180 76
all 14181
imp 14182 76
* 585 17
+ 14184 1
= 14185 1454
imp 14186 76
all 14187
imp 14188 76
imp 95 14189
imp 14183 14190
all 14191
= 2317 99
imp 14193 76
all 14194
imp 14195 76
* 2242 17
+ 14197 1
= 14198 135
imp 14199 76
all 14200
imp 14201 76
imp 95 14202
imp 14196 14203
all 14204
all 14205
spec 144 198 3417
spec 14206 198 14207
spec 14192 6 14208
spec 14179 1 14209
spec 79 198 3417
mp 14169 14210 14211
mp 182 14212 3417
mp 14133 14165 14213
mp 14100 14127 14214
= 210 210
spec 14094 17 3417
mp 14216 14217 13856
intro 14218
mp 14096 14215 14219
mp 13977 14091 14220
mp 13932 13971 14221
= 210 207
= 13742 1
imp 14224 13946
spec 97 210 3417
spec 14225 207 14226
= 1 13718
refl 207
law 14229
subst 14228 207 200 3417 14230
subst 14224 200 207 14231 3417
mp 14223 14227 14232
mp 13928 14222 14233
mp 13922 13923 14234
intro 14235
imp 174 76
spec 196 1 3417
spec 195 5 14238
mp 14237 14239 3417
mp 182 14236 14240
intro 14241
dne 14242
intro 14243
intro 14244
intro 14245
gen 14246
gen 14247
gen 14248
gen 14249
gen 14250
gen 14251
mp 220 13916 14252
intro 14253
imp 3619 76
spec 185 1 3417
spec 184 5 14256
imp 108 76
imp 14258 13728
spec 176 5 3417
spec 14259 1 14260
mp 170 14261 3417
mp 174 14257 14262
imp 570 108
spec 97 5 3417
spec 14264 1 14265
subst 3619 1 5 3417 3734
mp 91 14266 14267
mp 95 3417 14268
intro 14269
mp 14255 14263 14270
intro 14271
gen 14272
gen 14273
mp 197 14254 14274
intro 14275
= 147 17
imp 14277 76
all 14278
imp 14279 76
spec 159 5 3417
= 199 17
imp 14282 76
all 14283
imp 14284 76
= 199 5
imp 14286 76
all 14287
imp 14288 76
imp 95 14289
imp 14285 14290
all 14291
spec 112 6 3417
spec 14292 1 14293
spec 11811 5 14294
imp 570 76
imp 14296 11809
imp 108 14297
spec 185 5 3417
spec 14298 1 14299
mp 95 14300 3417
mp 178 14301 3417
mp 182 14295 14302
mp 174 14303 3417
mp 14280 14281 14304
intro 14305
dne 14306
intro 14307
intro 14308
gen 14309
gen 14310
mp 190 14276 14311
intro 14312
spec 168 1 3417
mp 162 14314 3417
= 199 99
imp 14316 76
all 14317
imp 14318 76
spec 14317 1 3417
+ 198 5
= 14321 1
= 1 120
refl 122
law 14324
subst 14323 122 17 3417 14325
subst 3209 17 122 14326 3425
= 14321 115
subst 3429 5 163 3417 3616
+ 316 13706
+ 99 163
+ 114 6
= 1 14332
= 14332 1
+ 99 317
+ 316 5
+ 114 14336
= 14337 1
+ 316 100
+ 114 5
+ 316 14340
= 14341 317
= 115 7986
spec 15 99 3417
spec 14343 1 14344
refl 14339
law 14346
subst 14342 100 13706 14345 14347
+ 114 317
+ 316 115
= 14349 14350
all 8087
spec 34 99 3417
spec 14352 316 14353
spec 14351 1 14354
subst 14338 14339 14330 14348 14355
= 14332 115
= 6 1
+ 1 316
spec 15 1 3417
spec 14 316 14360
+ 5 316
= 1 14362
= 14362 1
+ 1 0
s 14365
+ 5 0
s 14367
= 14368 163
add0 1
law 14370
refl 14366
law 14372
subst 14369 14365 1 14371 14373
addS 1 0
law 14375
subst 14364 14366 163 14374 14376
refl 14359
law 14378
subst 14363 14359 163 14377 14379
subst 14358 14359 317 14361 14380
refl 14331
law 14382
subst 14357 163 317 14381 14383
subst 14334 14335 14330 14356 14384
subst 14333 14331 14330 14385 14383
+ 316 99
+ 14387 1
+ 316 114
+ 14389 5
= 14390 1
+ 14389 1
= 14392 14350
+ 14336 1
+ 316 8
= 14394 14395
all 14396
spec 23 316 3417
spec 14397 99 14398
spec 14393 1 14399
subst 14391 14339 14330 14348 14400
= 14321 13
= 198 1
+ 99 316
spec 14343 316 14344
+ 114 316
= 1 14406
= 14406 1
+ 99 0
s 14409
+ 114 0
s 14411
= 14412 163
add0 99
law 14414
refl 14410
law 14416
subst 14413 14409 99 14415 14417
addS 99 0
law 14419
subst 14408 14410 221 14418 14420
refl 14404
law 14422
subst 14407 14404 221 14421 14423
subst 14403 14404 14387 14405 14424
refl 333
law 14426
subst 14402 221 14387 14425 14427
subst 14322 14388 14330 14401 14428
subst 14322 14330 14331 14386 14429
subst 14328 163 5 14329 14430
subst 14322 122 17 14327 14431
mp 11802 14320 14432
intro 14433
mp 14319 3417 14434
intro 14435
gen 14436
mp 166 14315 14437
intro 14438
dne 14439
mp 11805 3417 14440
intro 14441
= 99 100
subst 3619 1 0 3417 3734
= 1 14409
+ 17 0
add0 17
law 14447
refl 14446
law 14449
subst 14445 14446 17 14448 14450
subst 14443 0 1 14444 14451
subst 13286 25 5 3417 14452
mp 37 3417 14453
intro 14454
dne 14455
mp 11805 3417 14456
intro 14457
mp 162 14442 14458
intro 14459
dne 14460
mp 11805 3417 14461
intro 14462
gen 14463
mp 94 3417 14464
intro 14465
dne 14466
intro 14467
intro 14468
gen 14469
gen 14470
mp 186 14313 14471
intro 14472
imp 182 76
= 8 146
imp 14475 76
all 14476
imp 14477 76
imp 14474 14478
all 14479
imp 176 14480
all 14481
imp 84 76
= 8 0
imp 14484 76
all 14485
imp 14486 76
imp 14483 14487
all 14488
ind 176
spec 84 1 3417
mp 84 3417 14491
intro 14492
dne 14493
intro 14494
gen 14495
mp 14489 14490 14496
= 25 221
imp 14498 76
all 14499
imp 14500 76
= 8 198
imp 14502 76
all 14503
imp 14504 76
spec 153 1 3417
spec 152 17 14506
imp 10440 76
all 14508
imp 14509 76
imp 14510 76
= 8 114
imp 14512 76
all 14513
imp 14514 76
imp 14511 14515
spec 14516 1 3417
= 199 6
imp 14518 76
all 14519
imp 14520 76
imp 14510 14521
spec 153 17 3417
spec 14522 1 14523
mp 108 14524 3417
subst 14289 163 5 14329 14525
mp 11805 3417 14526
intro 14527
mp 14258 14517 14528
mp 13728 14507 14529
subst 14505 163 5 14329 14530
mp 14501 3417 14531
intro 14532
gen 14533
mp 166 14315 14534
intro 14535
dne 14536
mp 14478 3417 14537
intro 14538
= 8 221
imp 14540 76
all 14541
imp 14542 76
spec 84 6 3417
subst 14543 0 1 14444 14544
mp 14478 3417 14545
intro 14546
mp 162 14539 14547
intro 14548
dne 14549
intro 14550
gen 14551
intro 14552
gen 14553
mp 14482 14497 14554
mp 177 14473 14555
intro 14556
= 163 0
imp 14558 76
= 6 163
imp 14560 76
all 14561
imp 14562 76
imp 14559 14563
imp 168 14564
all 14565
= 0 0
imp 14567 76
= 0 163
imp 14569 76
all 14570
imp 14571 76
imp 14568 14572
ind 168
refl 0
law 14575
mp 14567 3417 14576
intro 14577
dne 14578
intro 14579
mp 14573 14574 14580
= 163 163
spec 14561 1 3417
refl 163
law 14584
mp 14582 14583 14585
intro 14586
intro 14587
intro 14588
gen 14589
mp 14566 14581 14590
mp 169 14557 14591
intro 14592
nz 1
law 14594
+ 5 163
= 14596 14367
+ 1 6
= 14598 14365
= 6 0
imp 14599 14600
+ 1 146
= 14602 13
= 146 5
imp 14603 14604
all 14605
spec 46 163 3417
spec 14606 0 14607
spec 14601 5 14608
+ 17 6
= 14610 1
+ 146 5
= 14612 1
= 1 14446
add0 5
law 14615
refl 14367
law 14617
subst 14614 14367 5 14616 14618
subst 14613 5 14367 14619 3417
+ 316 13
= 1 14612
+ 316 17
+ 14623 5
= 14624 1
+ 316 18
= 14626 317
refl 14395
law 14628
subst 14627 8 13 8124 14629
+ 14623 1
+ 316 25
= 14631 14632
spec 14397 5 14398
spec 14633 1 14634
subst 14625 14395 14621 14630 14635
= 14612 13
= 146 1
spec 8122 316 8123
+ 17 316
= 1 14640
= 14640 1
s 14446
= 14643 163
refl 14368
law 14645
subst 14644 14367 5 14616 14646
addS 5 0
law 14648
subst 14642 14368 6 14647 14649
refl 14362
law 14651
subst 14641 14362 6 14650 14652
subst 14638 14362 14336 14639 14653
refl 7
law 14655
subst 14637 6 14336 14654 14656
subst 14613 14394 14621 14636 14657
subst 14622 7 14621 14658 14656
+ 5 317
+ 17 14336
= 14661 1
+ 17 317
= 14663 14632
spec 7996 316 7997
spec 14664 1 14665
subst 14662 14395 14621 14630 14666
= 14610 25
refl 14596
law 14669
subst 14668 163 317 14381 14670
subst 14611 14660 14621 14667 14671
subst 14611 14621 7 14659 14672
subst 14611 7 14367 14620 14673
mp 14597 14609 14674
mp 14558 14595 14675
mp 76 3417 14676
intro 14677
gen 14678
mp 157 3417 14679
intro 14680
dne 14681
intro 14682
gen 14683
mp 160 14593 14684
intro 14685
= 333 146
imp 14687 76
all 14688
imp 14689 76
spec 14688 1 3417
+ 221 5
= 14692 163
= 1 122
refl 25
law 14695
subst 14694 25 5 3417 14696
subst 3429 5 25 14697 3616
= 14692 1
+ 316 42
s 25
s 122
= 1 14702
= 14702 1
+ 42 316
+ 5 99
+ 14706 316
= 14707 1
+ 1 14623
= 14660 14395
spec 34 1 3417
spec 33 316 14711
spec 14710 17 14712
+ 1 14640
+ 5 14404
= 14715 8
= 100 13706
spec 15 17 3417
spec 14717 316 14718
refl 14714
law 14720
subst 14716 14640 14623 14719 14721
+ 14706 1
= 14723 7994
spec 23 1 3417
spec 22 17 14725
spec 14724 316 14726
subst 14708 14714 14709 14722 14727
subst 14708 14709 14700 14713 14728
s 42
= 1 14707
+ 42 0
s 14732
+ 14706 0
s 14734
= 14735 163
add0 42
law 14737
refl 14733
law 14739
subst 14736 14732 42 14738 14740
addS 42 0
law 14742
subst 14708 14733 14730 14741 14743
refl 14705
law 14745
subst 14731 14705 14730 14744 14746
= 14702 163
spec 14717 1 14718
refl 14701
law 14750
subst 14748 25 42 14749 14751
subst 14704 14730 14705 14747 14752
subst 14704 14705 14700 14729 14753
subst 14703 14701 14700 14754 14751
+ 14387 5
= 14756 1
+ 316 122
= 14758 317
refl 14632
law 14760
subst 14759 25 42 14749 14761
= 14388 14339
spec 14397 17 14398
spec 14763 1 14764
subst 14757 14632 14700 14762 14765
= 14692 13
= 221 1
= 1 14404
= 14404 1
= 14410 163
refl 14643
law 14772
subst 14771 14446 17 14448 14773
addS 17 0
law 14775
subst 14770 14643 146 14774 14776
refl 14640
law 14778
subst 14769 14640 146 14777 14779
subst 14768 14640 14623 14719 14780
refl 147
law 14782
subst 14767 146 14623 14781 14783
subst 14699 14631 14700 14766 14784
subst 14699 14700 14701 14755 14785
subst 14693 25 5 14698 14786
mp 148 14691 14787
intro 14788
mp 14690 3417 14789
intro 14790
gen 14791
mp 94 3417 14792
intro 14793
dne 14794
intro 14795
gen 14796
gen 14797
mp 154 14686 14798
intro 14799
* 200 99
+ 14801 1
= 14802 133
imp 14803 76
all 14804
imp 14805 76
* 506 114
+ 14807 1
= 14808 14801
imp 14809 76
all 14810
imp 14811 76
* 5 99
* 114 1
+ 14813 14814
+ 14801 14815
= 14816 133
spec 14810 14815 3417
* 17 114
+ 14819 57
+ 14807 14820
* 1 99
= 14821 14822
subst 7969 7934 114 3417 7971
subst 13672 114 7934 14824 13674
* 7962 5
+ 14819 14826
+ 14807 14827
* 7962 1
= 14828 14829
= 1 14340
refl 100
law 14832
subst 14831 100 17 3417 14833
subst 3209 17 100 14834 3425
= 14828 1
* 1 200
* 99 200
+ 14813 14838
+ 14837 14839
+ 57 14840
* 7934 100
* 7962 14340
= 1 14843
= 14843 1
* 7985 13706
+ 5 114
* 7988 14847
= 14848 1
+ 57 14813
+ 14837 14838
+ 14850 14851
* 5 17
+ 14853 14819
* 5 506
* 114 506
+ 14855 14856
+ 14854 14857
= 14858 1
+ 14813 14851
+ 57 14860
+ 14819 14857
+ 14853 14862
+ 14853 1
= 14863 14864
+ 14855 1
+ 14819 14866
+ 14819 1
+ 14855 14868
= 14867 14869
+ 14838 8
+ 14838 1
+ 5 14872
= 14871 14873
all 14874
spec 34 14813 3417
spec 14875 14837 14876
spec 14870 14838 14877
refl 14861
law 14879
subst 14865 14860 14840 14878 14880
+ 14854 1
+ 14853 14868
= 14882 14883
* 17 99
+ 14885 5
+ 14886 1
+ 14885 8
= 14887 14888
all 14889
spec 23 57 3417
spec 14890 14813 14891
spec 14884 14851 14892
subst 14859 14861 14841 14881 14893
* 5 13706
* 200 13706
+ 14895 14896
* 17 14847
* 506 14847
+ 14898 14899
= 14900 1
+ 14850 14896
+ 14854 14899
= 14903 14882
= 14899 1
* 200 1
+ 14906 14801
* 506 5
+ 14908 14807
= 14909 1
+ 14837 14801
+ 14855 14807
= 14912 14866
* 506 1
* 1 506
= 14914 14915
spec 59 200 3417
spec 14916 99 14917
refl 14911
law 14919
subst 14913 14801 14838 14918 14920
+ 1 14807
= 14909 14922
spec 14916 1 14917
refl 14907
law 14925
subst 14923 14906 14837 14924 14926
subst 14910 14911 14851 14921 14927
* 506 8
+ 14908 14914
= 14929 14930
* 584 8
* 584 5
* 584 1
+ 14933 14934
= 14932 14935
all 14936
spec 67 200 3417
spec 14937 1 14938
spec 14931 99 14939
subst 14905 14907 14851 14928 14940
refl 14902
law 14942
subst 14904 14896 14851 14941 14943
+ 1 14899
= 14900 14945
= 14898 1
+ 52 14813
+ 62 14819
+ 1 14819
= 14949 14950
* 1 17
= 63 14952
spec 59 5 3417
spec 14953 1 14954
refl 14948
law 14956
subst 14951 52 57 14955 14957
* 99 8
* 99 1
+ 135 14960
= 14959 14961
all 14962
spec 67 5 3417
spec 14963 1 14964
spec 65 99 14965
subst 14947 14948 14850 14958 14966
refl 14897
law 14968
subst 14946 14895 14850 14967 14969
subst 14901 14902 14852 14944 14970
* 7988 1
+ 63 14914
= 14972 14973
* 122 1
+ 14960 52
= 14975 14976
all 14977
spec 73 5 3417
spec 14978 200 14979
spec 14974 13706 14980
subst 14849 14897 14852 14971 14981
subst 14849 14852 14841 14894 14982
* 7985 100
* 7988 14340
= 14985 14972
refl 14984
law 14987
subst 14986 100 13706 14345 14988
* 1 14340
= 14843 14990
refl 14842
law 14992
subst 14991 7934 7985 8053 14993
subst 14845 14984 14846 14989 14994
subst 14845 14846 14841 14983 14995
subst 14844 14842 14841 14996 14993
+ 14837 14813
+ 57 14998
+ 14838 14999
+ 14855 14819
+ 14853 15001
+ 14856 15002
= 15003 1
+ 14838 14998
+ 57 15005
+ 14856 15001
+ 14853 15007
= 15008 14864
= 15007 1
+ 14838 14813
+ 14837 15011
+ 14856 14819
+ 14855 15013
= 15014 14866
+ 14856 1
+ 1 14856
= 15016 15017
spec 15 14838 3417
spec 15018 14813 15019
refl 15012
law 15021
subst 15015 15011 14839 15020 15022
+ 14856 14866
+ 14855 15016
= 15024 15025
* 200 584
+ 15027 8
+ 15027 1
+ 5 15029
= 15028 15030
all 15031
spec 34 14838 3417
spec 15032 14837 15033
spec 15026 14813 15034
subst 15010 15012 14840 15023 15035
refl 15006
law 15037
subst 15009 15005 14840 15036 15038
+ 14856 14864
+ 14853 15016
= 15040 15041
spec 15032 57 15033
spec 15042 14998 15043
subst 15004 15006 14841 15039 15044
* 7934 1
+ 14813 15046
+ 14838 15047
+ 14856 14827
= 15049 15016
= 14827 1
+ 57 14837
+ 14813 15052
+ 14853 14855
+ 14819 15054
= 15055 1
+ 14813 14837
+ 57 15057
+ 14819 14855
+ 14853 15059
= 15060 14864
= 14868 14950
spec 15 14813 3417
spec 15062 14837 15063
refl 15058
law 15065
subst 15061 15057 14998 15064 15066
+ 14819 14864
= 15068 14883
spec 14875 57 14876
spec 15069 14837 15070
subst 15056 15058 14999 15067 15071
= 14827 14868
= 14826 1
* 7985 1
* 7988 5
= 15076 1
+ 52 14906
+ 62 14908
= 15079 1
+ 57 14906
+ 14853 14908
= 15082 14864
refl 15081
law 15084
subst 15083 14906 14837 14924 15085
+ 1 14908
= 15079 15087
refl 15078
law 15089
subst 15088 52 57 14955 15090
subst 15080 15081 15052 15086 15091
spec 14974 1 14980
subst 15077 15078 15052 15092 15093
= 14826 57
refl 15046
law 15096
subst 15095 7934 7985 8053 15097
subst 15074 15075 15052 15094 15098
refl 15047
law 15100
subst 15073 15046 15052 15099 15101
subst 15051 15053 14999 15072 15102
refl 15048
law 15104
subst 15050 15047 14999 15103 15105
+ 1 14827
= 14828 15107
+ 14801 15047
refl 15109
law 15110
subst 15108 14801 14838 14918 15111
subst 14836 15048 15000 15106 15112
subst 14836 15000 14841 15045 15113
subst 14836 14841 14842 14997 15114
subst 14830 100 17 14835 15115
subst 14823 7934 114 14825 15116
mp 14817 14818 15117
intro 15118
mp 14812 3417 15119
intro 15120
gen 15121
mp 103 3417 15122
intro 15123
dne 15124
mp 14806 3417 15125
intro 15126
gen 15127
mp 118 3417 15128
intro 15129
dne 15130
intro 15131
intro 15132
gen 15133
gen 15134
gen 15135
gen 15136
mp 145 14800 15137
intro 15138
+ 6951 1
= 15140 120
imp 15141 76
all 15142
imp 15143 76
+ 6953 1
= 15145 6951
imp 15146 76
all 15147
imp 15148 76
+ 6951 8
= 15150 120
spec 15147 8 3417
+ 6953 18
= 15153 13706
+ 7962 1
= 15153 15155
= 15153 1
+ 99 200
+ 5 15158
+ 1 15159
+ 7934 100
+ 7962 14340
= 1 15162
= 15162 1
+ 7985 13706
+ 7988 14847
= 15166 1
+ 1 15158
+ 5 15168
spec 32 15158 7998
+ 200 13706
+ 5 15171
+ 506 14847
+ 17 15173
= 15174 25
= 15173 1
+ 1 6951
+ 5 6953
= 15178 8
spec 8010 99 8011
refl 15177
law 15181
subst 15179 6951 15158 15180 15182
spec 8018 99 8025
subst 15176 15177 15168 15183 15184
refl 15172
law 15186
subst 15175 15171 15168 15185 15187
spec 8033 13706 8038
subst 15167 15172 15169 15188 15189
subst 15167 15169 15160 15170 15190
+ 7985 100
+ 7988 14340
= 15193 8031
refl 15192
law 15195
subst 15194 100 13706 14345 15196
+ 1 14340
= 15162 15198
refl 15161
law 15200
subst 15199 7934 7985 8053 15201
subst 15164 15192 15165 15197 15202
subst 15164 15165 15160 15191 15203
subst 15163 15161 15160 15204 15201
+ 15158 13
+ 114 506
+ 15207 8062
= 15208 1
+ 99 8065
+ 114 8067
= 15211 1
+ 99 7985
+ 1 15213
+ 114 7988
+ 5 15215
= 15216 8
+ 114 25
+ 17 115
= 15218 15219
spec 14352 5 14353
spec 15220 200 15221
refl 15214
law 15223
subst 15217 15213 15159 15222 15224
+ 114 8
+ 5 115
= 15226 15227
spec 14352 1 14353
spec 15228 7985 15229
subst 15212 15214 15160 15225 15230
+ 99 8091
+ 114 8093
= 15233 115
refl 15232
law 15235
subst 15234 8091 8065 8103 15236
+ 15207 1
+ 114 2148
= 15238 15239
+ 7934 1
= 15241 8085
all 15242
spec 23 99 3417
spec 15243 200 15244
spec 15240 13 15245
subst 15209 15232 15210 15237 15246
subst 15209 15210 15160 15231 15247
+ 15158 8
+ 15207 18
= 15250 15238
refl 15249
law 15252
subst 15251 8 13 8124 15253
= 15153 8128
refl 15150
law 15256
subst 15255 6951 15158 15180 15257
subst 15157 15249 15206 15254 15258
subst 15157 15206 15160 15248 15259
subst 15157 15160 15161 15205 15260
subst 15156 100 17 14835 15261
subst 15154 7934 114 14825 15262
mp 15151 15152 15263
intro 15264
mp 15149 3417 15265
intro 15266
gen 15267
mp 103 3417 15268
intro 15269
dne 15270
mp 15144 3417 15271
intro 15272
gen 15273
mp 118 3417 15274
intro 15275
dne 15276
intro 15277
intro 15278
gen 15279
gen 15280
gen 15281
gen 15282
mp 132 15139 15283
intro 15284
imp 7936 76
all 15286
imp 15287 76
imp 8512 76
all 15289
imp 15290 76
= 15226 17
spec 15289 8 3417
+ 200 18
= 15294 1
= 15294 13
= 1 114
+ 200 17
= 1 15298
refl 14340
law 15300
subst 15299 14340 99 3417 15301
refl 99
law 15303
subst 15297 99 14340 15302 15304
+ 1 14847
+ 14340 1
+ 15298 5
= 1 15308
= 15308 1
+ 14847 1
+ 17 200
+ 15312 5
= 15313 1
+ 5 7986
spec 32 114 7998
+ 17 7934
= 15317 25
refl 15227
law 15319
subst 15318 115 7986 8048 15320
+ 15312 1
= 15322 8076
spec 8036 114 8037
spec 15323 1 15324
subst 15314 15227 15315 15321 15325
subst 15314 15315 15306 15316 15326
= 15308 13
spec 8046 5 8047
refl 15307
law 15330
subst 15328 14340 14847 15329 15331
subst 15310 15311 15306 15327 15332
subst 15309 15307 15306 15333 15331
+ 114 13
+ 200 8062
= 15336 1
+ 5 15298
= 15338 8
refl 15198
law 15340
subst 15339 14340 14847 15329 15341
spec 8087 5 8088
subst 15337 15198 15306 15342 15343
= 15294 918
refl 15226
law 15346
subst 15345 8 13 8124 15347
subst 15295 15335 15306 15344 15348
subst 15295 15306 15307 15334 15349
subst 15296 14340 99 15305 15350
subst 15295 100 17 14835 15351
mp 15292 15293 15352
intro 15353
mp 15291 3417 15354
intro 15355
gen 15356
mp 103 3417 15357
intro 15358
dne 15359
mp 15288 3417 15360
intro 15361
gen 15362
mp 103 3417 15363
intro 15364
dne 15365
intro 15366
intro 15367
gen 15368
gen 15369
gen 15370
mp 113 15285 15371
intro 15372
= 14367 1
spec 93 0 3417
= 14446 1
subst 15376 5 1 3417 14616
mp 15374 15375 15377
intro 15378
intro 15379
gen 15380
gen 15381
mp 98 15373 15382
intro 15383
= 14359 163
spec 87 316 3417
= 1 6
subst 15387 163 317 14381 14585
subst 14364 317 163 15388 14361
mp 15385 15386 15389
intro 15390
gen 15391
mp 90 15384 15392
intro 15393
spec 82 1 3417
spec 3 1 3417
mp 3 15395 15396
intro 15397
gen 15398
mp 85 15394 15399
intro 15400
= 14365 1
spec 77 0 3417
mp 15402 15403 14371
intro 15404
gen 15405
mp 80 15401 15406
intro 15407
* 7947 5
= 15409 1
* 1 18
* 5 7947
= 15412 1
+ 14952 57
+ 14813 14853
= 15415 1
+ 63 57
+ 135 14853
+ 135 1
= 15418 15419
spec 59 1 3417
spec 58 5 15421
refl 15417
law 15423
subst 15420 57 52 15422 15424
+ 1 14853
= 15415 15426
spec 58 17 15421
refl 15414
law 15429
subst 15427 14952 63 15428 15430
subst 15416 15417 70 15425 15431
* 5 100
+ 14813 52
= 15433 15434
spec 67 1 3417
spec 66 17 15436
spec 15435 5 15437
subst 15413 15414 70 15432 15438
* 7947 1
* 1 7947
= 15440 15441
spec 59 18 3417
spec 15442 1 15443
subst 15410 15411 70 15439 15444
gen 15445
gen 15446
gen 15447
mp 74 15408 15448
intro 15449
* 17 14596
* 17 163
+ 62 15452
= 15451 15453
imp 65 15454
all 15455
* 5 14365
* 5 0
+ 52 15458
= 15457 15459
ind 65
* 17 14367
= 15462 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 15466 15467
* 17 0
= 1 15469
mul0 5
law 15471
refl 15458
law 15473
subst 15470 15458 0 15472 15474
refl 15465
law 15476
subst 15468 0 15458 15475 15477
= 1 15466
add0 52
law 15480
subst 15479 15465 52 15481 15477
subst 15464 15465 15459 15478 15482
= 15462 63
refl 15457
law 15485
subst 15484 14365 1 14371 15486
subst 15463 52 15459 15483 15487
mp 15460 15461 15488
* 99 14610
= 15490 1
* 17 9
* 99 739
= 15493 1
+ 61 17
* 99 18
+ 15496 99
= 15497 1
+ 64 17
* 99 17
+ 15500 135
+ 15501 99
= 15502 1
+ 63 17
+ 62 15504
+ 135 99
+ 15500 15506
+ 15500 1
= 15507 15508
* 99 6
= 1 15510
mulS 17 1
law 15512
refl 15452
law 15514
subst 15511 15452 15504 15513 15515
refl 15505
law 15517
subst 15509 15504 15452 15516 15518
+ 15501 1
+ 15500 15419
= 15520 15521
* 114 99
+ 15523 5
+ 15524 1
+ 15523 8
= 15525 15526
all 15527
spec 23 62 3417
spec 15528 63 15529
spec 15522 17 15530
subst 15503 15505 15453 15519 15531
= 15497 13706
refl 15495
law 15534
subst 15533 61 64 3417 15535
subst 15498 15499 15453 15532 15536
mulS 17 8
law 15538
subst 15494 15495 15453 15537 15539
= 15490 14960
addS 5 1
law 15542
refl 15451
law 15544
subst 15541 14596 9 15543 15545
subst 15491 15492 15453 15540 15546
intro 15547
gen 15548
mp 15456 15489 15549
gen 15550
gen 15551
mp 68 15450 15552
intro 15553
* 5 163
* 163 5
= 15555 15556
imp 58 15557
all 15558
* 1 0
= 15560 48
ind 58
= 15458 1
* 0 5
= 1 15564
spec 49 1 3417
refl 48
law 15567
subst 15565 48 0 15566 15568
mul0 1
law 15570
subst 15563 0 48 15569 15571
mp 15561 15562 15572
* 17 6
= 15574 1
+ 52 5
+ 62 17
= 15577 1
+ 57 5
* 6 17
= 1 15580
spec 55 1 3417
spec 54 5 15582
refl 15556
law 15584
subst 15581 15556 15579 15583 15585
= 15577 42
refl 15576
law 15588
subst 15587 52 57 3417 15589
subst 15578 15579 15556 15586 15590
mulS 5 1
law 15592
subst 15575 15576 15556 15591 15593
intro 15594
gen 15595
mp 15559 15573 15596
gen 15597
mp 60 15554 15598
intro 15599
* 6 163
+ 15555 163
= 15601 15602
imp 54 15603
all 15604
* 163 0
+ 15560 0
= 15606 15607
ind 54
* 6 0
= 15610 1
= 0 1
+ 15458 0
= 1 15613
add0 15560
law 15615
refl 15607
law 15617
subst 15614 15607 15560 15616 15618
= 1 15458
refl 15560
law 15621
subst 15620 15560 0 15571 15622
subst 15612 15560 15607 15619 15623
mul0 163
law 15625
subst 15611 0 15607 15624 15626
mp 15608 15609 15627
* 146 6
= 15629 1
+ 51 6
+ 409 146
= 15632 1
+ 53 6
+ 62 5
+ 15635 146
= 15636 1
+ 53 5
s 15638
+ 15635 17
s 15640
= 15641 1
+ 15576 1
s 15643
+ 15577 5
s 15645
= 15646 1
+ 15576 163
+ 15577 6
= 15649 14598
= 1 15574
refl 15555
law 15652
subst 15651 15555 15576 15593 15653
refl 15648
law 15655
subst 15650 15576 15555 15654 15656
= 1 15649
addS 15576 1
law 15659
subst 15658 15648 15644 15660 15656
subst 15647 15648 15602 15657 15661
= 15641 163
+ 15635 1
+ 15467 5
= 15664 15665
+ 15500 5
+ 15667 1
+ 15508 5
= 15668 15669
all 15670
spec 29 52 3417
spec 15671 1 15672
spec 15666 5 15673
refl 15639
law 15675
subst 15663 15638 15643 15674 15676
subst 15642 15644 15602 15662 15677
addS 53 5
law 15679
subst 15637 15639 15602 15678 15680
= 15632 14602
refl 15631
law 15683
subst 15682 51 53 3417 15684
subst 15633 15634 15602 15681 15685
mulS 6 1
law 15687
subst 15630 15631 15602 15686 15688
intro 15689
gen 15690
mp 15605 15628 15691
gen 15692
mp 56 15600 15693
intro 15694
* 0 163
= 15696 0
imp 49 15697
all 15698
* 0 0
= 15700 0
ind 49
mul0 0
law 15703
mp 15701 15702 15704
* 0 6
= 15706 1
+ 48 0
+ 15564 0
= 15709 1
add0 48
law 15711
subst 15710 48 0 3417 15712
mulS 0 1
law 15714
subst 15707 15708 0 15713 15715
intro 15716
gen 15717
mp 15699 15705 15718
mp 50 15695 15719
intro 15720
= 100 25
imp 15722 13703
= 115 8
= 114 5
imp 15724 15725
all 15726
spec 40 17 3417
spec 15727 5 15728
spec 15723 1 15729
= 122 1
= 14706 1
spec 14 5 14360
subst 15732 13 8 15733 3417
subst 15731 42 8 15734 14749
mp 36 15730 15735
intro 15736
gen 15737
gen 15738
gen 15739
mp 47 15721 15740
intro 15741
+ 17 163
= 15743 14596
imp 15744 37
imp 38 15745
all 15746
= 14367 14365
imp 15748 91
ind 38
subst 15376 14365 1 14371 3417
subst 570 14367 1 15751 14619
intro 15752
mp 15749 15750 15753
= 14701 9
inj 25 8
law 15756
+ 99 6
= 15758 1
subst 15759 14596 9 15543 3417
= 1 15758
addS 17 1
law 15762
refl 15743
law 15764
subst 15761 15743 14701 15763 15765
subst 14704 15743 9 15760 15766
mp 15755 15757 15767
mp 36 3417 15768
intro 15769
intro 15770
gen 15771
mp 15747 15754 15772
gen 15773
gen 15774
mp 41 15742 15775
intro 15776
+ 99 18
= 15778 1
+ 7947 5
= 15780 1
+ 8062 1
+ 17 99
+ 15783 1
+ 17 100
= 15784 15785
spec 8036 17 8037
spec 15786 1 15787
= 15780 13
spec 14717 5 14718
refl 19
law 15791
subst 15789 18 8062 15790 15792
subst 15781 15782 31 15788 15793
= 1 15780
+ 7947 1
+ 99 25
= 15796 15797
= 15307 15226
all 15799
spec 23 17 3417
spec 15800 5 15801
spec 15798 1 15802
subst 15795 19 20 15803 15792
subst 15779 19 31 15794 15804
gen 15805
gen 15806
gen 15807
mp 35 15777 15808
intro 15809
+ 17 13
+ 122 17
= 1 15812
spec 15800 1 15801
spec 8035 5 15814
refl 26
law 15816
subst 15813 26 15811 15815 15817
= 15778 100
refl 20
law 15820
subst 15819 8 13 8124 15821
subst 15779 15811 26 15818 15822
subst 15781 20 26 15823 15803
gen 15824
gen 15825
gen 15826
mp 30 15810 15827
intro 15828
+ 18 163
+ 17 14596
= 15830 15831
imp 21 15832
all 15833
+ 8 0
+ 5 14365
= 15835 15836
ind 21
+ 18 0
= 15839 1
= 18 25
= 1 14367
refl 14365
law 15843
subst 15842 14365 1 14371 15844
refl 8
law 15846
subst 15841 1 14365 15845 15847
add0 8
law 15849
subst 15840 8 15836 15848 15850
mp 15837 15838 15851
+ 7947 6
= 15853 1
s 19
s 15780
= 15856 1
s 20
s 15778
= 15859 1
+ 17 9
+ 99 739
= 15862 100
= 1 14610
subst 15864 14596 9 15543 14670
refl 15861
law 15866
subst 15863 9 14596 15865 15867
= 1 15862
addS 17 8
law 15870
subst 15869 15861 15858 15871 15867
subst 15860 15861 15831 15868 15872
= 15856 163
refl 15855
law 15875
subst 15874 19 20 3417 15876
subst 15857 15858 15831 15873 15877
addS 18 1
law 15879
subst 15854 15855 15831 15878 15880
intro 15881
gen 15882
mp 15834 15852 15883
gen 15884
gen 15885
mp 24 15829 15886
intro 15887
+ 163 5
= 14596 15889
imp 14 15890
all 15891
= 14365 2
ind 14
= 1 3427
refl 2
law 15896
subst 15895 2 1 15396 15897
subst 15374 1 2 15898 14371
mp 15893 15894 15899
= 739 1
s 13
+ 6 17
= 1 15903
spec 11 1 3417
spec 10 5 15905
refl 15889
law 15907
subst 15904 15889 15902 15906 15908
= 739 163
refl 9
law 15911
subst 15910 8 13 3417 15912
subst 15901 15902 15889 15909 15913
subst 14611 9 15889 15914 15543
intro 15915
gen 15916
mp 15892 15900 15917
gen 15918
mp 16 15888 15919
intro 15920
+ 6 163
s 14596
= 15922 15923
imp 10 15924
all 15925
+ 163 0
= 15927 14366
ind 10
+ 6 0
= 15930 1
subst 14560 1 14365 15845 14585
add0 163
law 15933
subst 15931 163 14366 15932 15934
mp 15928 15929 15935
+ 146 6
= 15937 1
s 7
s 14612
= 15940 1
s 9
s 739
= 15943 163
refl 15942
law 15945
subst 15944 9 14596 15865 15946
= 15940 163
refl 15939
law 15949
subst 15948 7 9 3417 15950
subst 15941 15942 15923 15947 15951
addS 6 1
law 15953
subst 15938 15939 15923 15952 15954
intro 15955
gen 15956
mp 15926 15936 15957
gen 15958
mp 12 15921 15959
intro 15960
+ 0 163
= 15962 163
imp 3 15963
all 15964
+ 0 0
= 15966 0
ind 3
mp 15967 15968 3737
+ 0 6
= 15970 1
s 2
s 3427
= 15973 163
refl 15972
law 15975
subst 15974 2 1 3417 15976
addS 0 1
law 15978
subst 15971 15972 163 15977 15979
intro 15980
gen 15981
mp 15965 15969 15982
mp 4 15961 15983"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n3) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n10) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n10 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n10 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n18 : Nat, ((n10 = (n18 + n18)) → False)) → False) → (n15 = n17)) → (((((∀ n18 : Nat, ((n10 = (n18 + n18)) → False)) → False) → False) → (n15 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n4) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n4 + n17) = n10) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n4 + n17) = n10) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n4) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)) → False)) → False) → False)) → False) → ((n12 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n10) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n10 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n10 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n18 : Nat, ((n10 = (n18 + n18)) → False)) → False) → False) → (n15 = n17)) → ((((∀ n18 : Nat, ((n10 = (n18 + n18)) → False)) → False) → (n15 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n4) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n4 + n17) = n10) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n4 + n17) = n10) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n4) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)) → False)) → False) → False)) → False) → ((n12 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n4) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n2) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n7 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 + n7) = n6))))))))) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n2) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((∀ n21 : Nat, ((((((((∀ n22 : Nat, ((((Nat.succ n2) + n22) = n14) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n14 + n22) = n2) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n14 + n22) = n2) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n2) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n14) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n22 : Nat, ((n14 = (n22 + n22)) → False)) → False) → (n19 = n21)) → (((((∀ n22 : Nat, ((n14 = (n22 + n22)) → False)) → False) → False) → (n19 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n14) + n21) = n9) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n9 + n21) = n14) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n9 + n21) = n14) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n9) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n9) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n9) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n9) * n1))) + n18)) → False)) → False) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n2) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((∀ n21 : Nat, ((((((((∀ n22 : Nat, ((((Nat.succ n2) + n22) = n14) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n14 + n22) = n2) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n14 + n22) = n2) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n2) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n14) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n22 : Nat, ((n14 = (n22 + n22)) → False)) → False) → False) → (n19 = n21)) → ((((∀ n22 : Nat, ((n14 = (n22 + n22)) → False)) → False) → (n19 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n14) + n21) = n9) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n9 + n21) = n14) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n9 + n21) = n14) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n9) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n9) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n9) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n9) * n1))) + n18)) → False)) → False) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 + n6) = n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n3)) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n2)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n10)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n10 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n10 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ (((∃ n18 : Nat, (n10 = (n18 + n18))) → (n15 = n17)) ∧ (((∃ n18 : Nat, (n10 = (n18 + n18))) → False) → (n15 = 0))))) ∧ ((((∃ n17 : Nat, (((Nat.succ n10) + n17) = n4)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n4 + n17) = n10)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n4 + n17) = n10) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n4)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n13 = (n15 * n16)))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)))) ∧ (n12 = (n13 * n14)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n2)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n10)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n10 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n10 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ ((((∃ n18 : Nat, (n10 = (n18 + n18))) → False) → (n15 = n17)) ∧ ((∃ n18 : Nat, (n10 = (n18 + n18))) → (n15 = 0))))) ∧ ((((∃ n17 : Nat, (((Nat.succ n10) + n17) = n4)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n4 + n17) = n10)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n4 + n17) = n10) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n4)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n13 = (n15 * n16)))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)))) ∧ (n12 = (n13 * n14)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) ∧ ((((∃ n10 : Nat, (((Nat.succ n2) + n10) = n4)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n2) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (n7 = (n8 * n9)))))) → ((n5 + n7) = n6))))))))) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n2)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, ((∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ n2) + n22) = n14)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n14 + n22) = n2)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n14 + n22) = n2) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n2)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n14)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (((∃ n22 : Nat, (n14 = (n22 + n22))) → (n19 = n21)) ∧ (((∃ n22 : Nat, (n14 = (n22 + n22))) → False) → (n19 = 0))))) ∧ ((((∃ n21 : Nat, (((Nat.succ n14) + n21) = n9)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n9 + n21) = n14)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n9 + n21) = n14) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n9)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n9) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n9) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n17 = (n19 * n20)))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n9) * n1))) + n18)))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n2)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, ((∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ n2) + n22) = n14)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n14 + n22) = n2)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n14 + n22) = n2) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n2)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n14)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ ((((∃ n22 : Nat, (n14 = (n22 + n22))) → False) → (n19 = n21)) ∧ ((∃ n22 : Nat, (n14 = (n22 + n22))) → (n19 = 0))))) ∧ ((((∃ n21 : Nat, (((Nat.succ n14) + n21) = n9)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n9 + n21) = n14)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n9 + n21) = n14) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n9)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n9) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n9) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n17 = (n19 * n20)))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n9) * n1))) + n18)))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → ((n4 + n6) = n5)))))))))))) :=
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
