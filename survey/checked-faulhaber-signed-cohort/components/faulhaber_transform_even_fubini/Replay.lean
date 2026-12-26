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
= 24 6
imp 25 8
all 26
imp 27 8
+ 13 22
= 12 29
imp 30 8
all 31
imp 32 8
imp 33 8
imp 28 34
imp 35 8
s 4
+ 37 2
= 38 0
imp 39 8
all 40
imp 41 8
s 12
+ 43 2
v n4
* 23 45
s 46
= 44 47
imp 48 8
all 49
imp 50 8
v n5
* 2 47
+ 53 12
= 52 54
imp 55 8
all 56
imp 57 8
imp 58 8
imp 51 59
imp 60 8
v n9
s 62
* 63 4
s 64
= 24 65
imp 66 8
all 67
imp 68 8
* 2 65
+ 70 22
= 12 71
imp 72 8
all 73
imp 74 8
imp 75 8
imp 69 76
imp 77 8
v n10
= 38 79
imp 80 8
all 81
imp 82 8
v n18
s 84
+ 85 2
v n13
= 86 87
imp 88 8
all 89
imp 90 8
= 2 0
imp 91 92
+ 87 2
= 94 84
imp 95 8
all 96
imp 97 8
v n16
+ 99 22
v n21
= 100 101
s 1
+ 103 2
= 104 6
imp 105 8
all 106
imp 107 8
+ 13 1
= 12 109
imp 110 8
all 111
imp 112 8
imp 113 8
imp 108 114
imp 115 8
v n26
= 44 117
imp 118 8
all 119
imp 120 8
* 43 22
s 122
= 38 123
imp 124 8
all 125
imp 126 8
* 2 123
+ 128 4
= 45 129
imp 130 8
all 131
imp 132 8
imp 133 8
imp 127 134
imp 135 8
* 43 4
s 137
+ 138 2
s 43
* 140 22
s 141
= 139 142
imp 143 8
all 144
imp 145 8
* 2 142
+ 147 137
= 45 148
imp 149 8
all 150
imp 151 8
imp 152 8
imp 146 153
imp 154 8
imp 136 155
imp 121 156
all 157
all 158
s 52
+ 160 2
v n24
s 162
* 163 4
s 164
= 161 165
imp 166 8
all 167
imp 168 8
* 2 165
+ 170 52
= 12 171
imp 172 8
all 173
imp 174 8
imp 175 8
imp 169 176
imp 177 8
imp 178 8
imp 159 179
imp 180 8
imp 181 8
imp 116 182
imp 183 8
imp 184 8
all 185
imp 186 8
imp 187 8
all 188
imp 189 8
= 44 101
imp 191 8
all 192
imp 193 8
imp 194 156
all 195
all 196
s 45
+ 198 2
v n19
s 200
* 201 4
s 202
= 199 203
imp 204 8
all 205
imp 206 8
* 2 203
+ 208 45
= 12 209
imp 210 8
all 211
imp 212 8
imp 213 8
imp 207 214
imp 215 8
imp 216 8
imp 197 217
imp 218 8
imp 219 8
imp 116 220
imp 221 8
imp 222 8
all 223
imp 224 8
imp 225 8
all 226
imp 227 8
v n8
= 44 229
imp 230 8
all 231
imp 232 8
imp 233 156
all 234
all 235
v n6
s 237
* 238 4
s 239
= 24 240
imp 241 8
all 242
imp 243 8
* 2 240
+ 245 22
= 12 246
imp 247 8
all 248
imp 249 8
imp 250 8
imp 244 251
imp 252 8
imp 253 8
imp 236 254
imp 255 8
imp 256 8
imp 116 257
imp 258 8
imp 259 8
all 260
imp 261 8
imp 262 8
all 263
imp 264 8
* 4 2
* 266 45
= 267 12
imp 268 8
imp 265 269
imp 270 8
imp 271 8
imp 228 272
imp 273 8
imp 274 8
imp 190 275
imp 276 8
imp 277 8
imp 102 278
imp 279 8
imp 280 8
all 281
imp 282 8
imp 283 8
all 284
imp 285 8
imp 286 8
all 287
imp 288 8
imp 289 8
all 290
imp 291 8
imp 98 292
imp 293 8
imp 93 294
imp 295 8
+ 2 2
= 87 297
imp 298 8
all 299
imp 300 8
= 12 2
imp 301 302
imp 301 8
= 12 0
imp 304 305
imp 306 8
imp 303 307
imp 308 8
imp 309 8
imp 296 310
imp 311 8
imp 312 8
all 313
imp 314 8
v n12
s 316
+ 317 2
v n7
= 318 319
imp 320 8
all 321
imp 322 8
imp 323 92
+ 319 2
= 325 316
imp 326 8
all 327
imp 328 8
+ 79 22
v n15
= 330 331
v n20
= 44 333
imp 334 8
all 335
imp 336 8
imp 337 156
all 338
all 339
* 85 4
s 341
= 161 342
imp 343 8
all 344
imp 345 8
* 2 342
+ 347 52
= 12 348
imp 349 8
all 350
imp 351 8
imp 352 8
imp 346 353
imp 354 8
imp 355 8
imp 340 356
imp 357 8
imp 358 8
imp 116 359
imp 360 8
imp 361 8
all 362
imp 363 8
imp 364 8
all 365
imp 366 8
= 44 331
imp 368 8
all 369
imp 370 8
imp 371 156
all 372
all 373
s 87
* 375 4
s 376
= 199 377
imp 378 8
all 379
imp 380 8
* 2 377
+ 382 45
= 12 383
imp 384 8
all 385
imp 386 8
imp 387 8
imp 381 388
imp 389 8
imp 390 8
imp 374 391
imp 392 8
imp 393 8
imp 116 394
imp 395 8
imp 396 8
all 397
imp 398 8
imp 399 8
all 400
imp 401 8
imp 402 272
imp 403 8
imp 404 8
imp 367 405
imp 406 8
imp 407 8
imp 332 408
imp 409 8
imp 410 8
all 411
imp 412 8
imp 413 8
all 414
imp 415 8
imp 416 8
all 417
imp 418 8
imp 419 8
all 420
imp 421 8
imp 329 422
imp 423 8
imp 324 424
imp 425 8
= 22 266
imp 427 8
imp 426 428
imp 429 8
imp 430 8
imp 315 431
imp 432 8
imp 433 8
all 434
imp 435 8
imp 436 8
all 437
imp 438 8
* 160 99
s 440
= 38 441
imp 442 8
all 443
imp 444 8
v n17
* 2 441
+ 447 4
= 446 448
imp 449 8
all 450
imp 451 8
imp 452 8
imp 445 453
imp 454 8
= 12 266
imp 456 8
imp 455 457
imp 458 8
imp 459 8
imp 439 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 465 8
all 466
imp 467 8
+ 12 4
s 469
+ 470 2
s 23
* 472 45
s 473
= 471 474
imp 475 8
all 476
imp 477 8
* 2 474
+ 479 469
= 52 480
imp 481 8
all 482
imp 483 8
imp 484 8
imp 478 485
imp 486 8
imp 487 8
imp 468 488
imp 489 8
imp 490 8
imp 61 491
imp 492 8
imp 493 8
all 494
imp 495 8
imp 496 8
all 497
imp 498 8
imp 83 499
all 500
imp 501 8
imp 78 502
imp 503 8
imp 504 8
imp 21 505
imp 506 8
imp 507 8
all 508
imp 509 8
imp 510 8
all 511
imp 512 8
imp 513 488
imp 514 8
imp 515 8
imp 61 516
imp 517 8
imp 518 8
all 519
imp 520 8
imp 521 8
all 522
imp 523 8
imp 42 524
all 525
imp 526 8
imp 36 527
imp 528 8
imp 529 8
imp 21 530
imp 531 8
imp 532 8
all 533
imp 534 8
imp 535 8
all 536
imp 537 8
imp 538 92
all 539
all 540
all 541
all 542
all 543
* 198 4
s 545
= 24 546
imp 547 8
all 548
imp 549 8
* 2 546
+ 551 22
= 12 552
imp 553 8
all 554
imp 555 8
imp 556 8
imp 550 557
imp 558 8
= 38 52
imp 560 8
all 561
imp 562 8
= 86 229
imp 564 8
all 565
imp 566 8
imp 567 92
+ 229 2
= 569 84
imp 570 8
all 571
imp 572 8
v n11
+ 574 22
= 575 101
= 44 99
imp 577 8
all 578
imp 579 8
imp 580 156
all 581
all 582
v n14
s 584
* 585 4
s 586
= 199 587
imp 588 8
all 589
imp 590 8
* 2 587
+ 592 45
= 12 593
imp 594 8
all 595
imp 596 8
imp 597 8
imp 591 598
imp 599 8
imp 600 8
imp 583 601
imp 602 8
imp 603 8
imp 116 604
imp 605 8
imp 606 8
all 607
imp 608 8
imp 609 8
all 610
imp 611 8
imp 612 272
imp 613 8
imp 614 8
imp 190 615
imp 616 8
imp 617 8
imp 576 618
imp 619 8
imp 620 8
all 621
imp 622 8
imp 623 8
all 624
imp 625 8
imp 626 8
all 627
imp 628 8
imp 629 8
all 630
imp 631 8
imp 573 632
imp 633 8
imp 568 634
imp 635 8
= 229 297
imp 637 8
all 638
imp 639 8
imp 640 302
imp 640 8
imp 642 305
imp 643 8
imp 641 644
imp 645 8
imp 646 8
imp 636 647
imp 648 8
imp 649 8
all 650
imp 651 8
s 319
+ 653 2
= 654 316
imp 655 8
all 656
imp 657 8
imp 658 92
+ 316 2
= 660 319
imp 661 8
all 662
imp 663 8
+ 331 22
= 665 79
= 161 377
imp 667 8
all 668
imp 669 8
+ 382 52
= 12 671
imp 672 8
all 673
imp 674 8
imp 675 8
imp 670 676
imp 677 8
imp 678 8
imp 374 679
imp 680 8
imp 681 8
imp 116 682
imp 683 8
imp 684 8
all 685
imp 686 8
imp 687 8
all 688
imp 689 8
= 199 342
imp 691 8
all 692
imp 693 8
+ 347 45
= 12 695
imp 696 8
all 697
imp 698 8
imp 699 8
imp 694 700
imp 701 8
imp 702 8
imp 340 703
imp 704 8
imp 705 8
imp 116 706
imp 707 8
imp 708 8
all 709
imp 710 8
imp 711 8
all 712
imp 713 8
imp 714 272
imp 715 8
imp 716 8
imp 690 717
imp 718 8
imp 719 8
imp 666 720
imp 721 8
imp 722 8
all 723
imp 724 8
imp 725 8
all 726
imp 727 8
imp 728 8
all 729
imp 730 8
imp 731 8
all 732
imp 733 8
imp 664 734
imp 735 8
imp 659 736
imp 737 8
imp 738 428
imp 739 8
imp 740 8
imp 652 741
imp 742 8
imp 743 8
all 744
imp 745 8
imp 746 8
all 747
imp 748 8
s 79
* 750 99
s 751
= 38 752
imp 753 8
all 754
imp 755 8
* 2 752
+ 757 4
= 446 758
imp 759 8
all 760
imp 761 8
imp 762 8
imp 756 763
imp 764 8
imp 765 457
imp 766 8
imp 767 8
imp 749 768
imp 769 8
imp 770 8
all 771
imp 772 8
imp 773 8
all 774
imp 775 8
imp 776 488
imp 777 8
imp 778 8
imp 61 779
imp 780 8
imp 781 8
all 782
imp 783 8
imp 784 8
all 785
imp 786 8
imp 42 787
all 788
imp 789 8
imp 36 790
imp 791 8
imp 792 8
imp 21 793
imp 794 8
imp 795 8
all 796
imp 797 8
imp 798 8
all 799
imp 800 8
imp 801 488
imp 802 8
imp 803 8
imp 61 804
imp 805 8
imp 806 8
all 807
imp 808 8
imp 809 8
all 810
imp 811 8
imp 563 812
all 813
imp 814 8
imp 559 815
imp 816 8
imp 817 8
imp 21 818
imp 819 8
imp 820 8
all 821
imp 822 8
imp 823 8
all 824
imp 825 8
imp 826 92
all 827
all 828
all 829
all 830
all 831
s 198
* 833 4
s 834
= 24 835
imp 836 8
all 837
imp 838 8
* 2 835
+ 840 22
= 12 841
imp 842 8
all 843
imp 844 8
imp 845 8
imp 839 846
imp 847 8
= 38 160
imp 849 8
all 850
imp 851 8
* 750 4
s 853
= 24 854
imp 855 8
all 856
imp 857 8
* 2 854
+ 859 22
= 12 860
imp 861 8
all 862
imp 863 8
imp 864 8
imp 858 865
imp 866 8
= 38 574
imp 868 8
all 869
imp 870 8
+ 201 2
= 872 87
imp 873 8
all 874
imp 875 8
imp 876 92
= 94 200
imp 878 8
all 879
imp 880 8
v n22
= 100 882
v n27
= 44 884
imp 885 8
all 886
imp 887 8
imp 888 156
all 889
all 890
v n25
s 892
* 893 4
s 894
= 161 895
imp 896 8
all 897
imp 898 8
* 2 895
+ 900 52
= 12 901
imp 902 8
all 903
imp 904 8
imp 905 8
imp 899 906
imp 907 8
imp 908 8
imp 891 909
imp 910 8
imp 911 8
imp 116 912
imp 913 8
imp 914 8
all 915
imp 916 8
imp 917 8
all 918
imp 919 8
imp 920 275
imp 921 8
imp 922 8
imp 883 923
imp 924 8
imp 925 8
all 926
imp 927 8
imp 928 8
all 929
imp 930 8
imp 931 8
all 932
imp 933 8
imp 934 8
all 935
imp 936 8
imp 881 937
imp 938 8
imp 877 939
imp 940 8
imp 941 310
imp 942 8
imp 943 8
all 944
imp 945 8
imp 946 431
imp 947 8
imp 948 8
all 949
imp 950 8
imp 951 8
all 952
imp 953 8
* 160 446
s 955
= 38 956
imp 957 8
all 958
imp 959 8
* 2 956
+ 961 4
= 84 962
imp 963 8
all 964
imp 965 8
imp 966 8
imp 960 967
imp 968 8
imp 969 457
imp 970 8
imp 971 8
imp 954 972
imp 973 8
imp 974 8
all 975
imp 976 8
imp 977 8
all 978
imp 979 8
imp 980 488
imp 981 8
imp 982 8
imp 61 983
imp 984 8
imp 985 8
all 986
imp 987 8
imp 988 8
all 989
imp 990 8
imp 871 991
all 992
imp 993 8
imp 867 994
imp 995 8
imp 996 8
imp 21 997
imp 998 8
imp 999 8
all 1000
imp 1001 8
imp 1002 8
all 1003
imp 1004 8
imp 1005 488
imp 1006 8
imp 1007 8
imp 61 1008
imp 1009 8
imp 1010 8
all 1011
imp 1012 8
imp 1013 8
all 1014
imp 1015 8
imp 852 1016
all 1017
imp 1018 8
imp 848 1019
imp 1020 8
imp 1021 8
imp 21 1022
imp 1023 8
imp 1024 8
all 1025
imp 1026 8
imp 1027 8
all 1028
imp 1029 8
= 199 240
imp 1031 8
all 1032
imp 1033 8
+ 245 45
= 12 1035
imp 1036 8
all 1037
imp 1038 8
imp 1039 8
imp 1034 1040
imp 1041 8
= 38 319
imp 1043 8
all 1044
imp 1045 8
* 317 4
s 1047
= 24 1048
imp 1049 8
all 1050
imp 1051 8
* 2 1048
+ 1053 22
= 12 1054
imp 1055 8
all 1056
imp 1057 8
imp 1058 8
imp 1052 1059
imp 1060 8
= 38 87
imp 1062 8
all 1063
imp 1064 8
s 101
+ 1066 2
= 1067 87
imp 1068 8
all 1069
imp 1070 8
imp 1071 92
= 94 101
imp 1073 8
all 1074
imp 1075 8
= 100 162
v n29
= 44 1078
imp 1079 8
all 1080
imp 1081 8
imp 1082 156
all 1083
all 1084
s 884
* 1086 4
s 1087
= 161 1088
imp 1089 8
all 1090
imp 1091 8
* 2 1088
+ 1093 52
= 12 1094
imp 1095 8
all 1096
imp 1097 8
imp 1098 8
imp 1092 1099
imp 1100 8
imp 1101 8
imp 1085 1102
imp 1103 8
imp 1104 8
imp 116 1105
imp 1106 8
imp 1107 8
all 1108
imp 1109 8
imp 1110 8
all 1111
imp 1112 8
imp 1113 275
imp 1114 8
imp 1115 8
imp 1077 1116
imp 1117 8
imp 1118 8
all 1119
imp 1120 8
imp 1121 8
all 1122
imp 1123 8
imp 1124 8
all 1125
imp 1126 8
imp 1127 8
all 1128
imp 1129 8
imp 1076 1130
imp 1131 8
imp 1072 1132
imp 1133 8
imp 1134 310
imp 1135 8
imp 1136 8
all 1137
imp 1138 8
imp 1139 431
imp 1140 8
imp 1141 8
all 1142
imp 1143 8
imp 1144 8
all 1145
imp 1146 8
* 160 200
s 1148
= 38 1149
imp 1150 8
all 1151
imp 1152 8
* 2 1149
+ 1154 4
= 333 1155
imp 1156 8
all 1157
imp 1158 8
imp 1159 8
imp 1153 1160
imp 1161 8
imp 1162 457
imp 1163 8
imp 1164 8
imp 1147 1165
imp 1166 8
imp 1167 8
all 1168
imp 1169 8
imp 1170 8
all 1171
imp 1172 8
imp 1173 488
imp 1174 8
imp 1175 8
imp 61 1176
imp 1177 8
imp 1178 8
all 1179
imp 1180 8
imp 1181 8
all 1182
imp 1183 8
imp 1065 1184
all 1185
imp 1186 8
imp 1061 1187
imp 1188 8
imp 1189 8
imp 21 1190
imp 1191 8
imp 1192 8
all 1193
imp 1194 8
imp 1195 8
all 1196
imp 1197 8
imp 1198 488
imp 1199 8
imp 1200 8
imp 61 1201
imp 1202 8
imp 1203 8
all 1204
imp 1205 8
imp 1206 8
all 1207
imp 1208 8
imp 1046 1209
all 1210
imp 1211 8
imp 1042 1212
imp 1213 8
imp 1214 8
imp 21 1215
imp 1216 8
imp 1217 8
all 1218
imp 1219 8
imp 1220 8
all 1221
imp 1222 8
* 653 4
s 1224
= 24 1225
imp 1226 8
all 1227
imp 1228 8
* 2 1225
+ 1230 22
= 12 1231
imp 1232 8
all 1233
imp 1234 8
imp 1235 8
imp 1229 1236
imp 1237 8
= 38 229
imp 1239 8
all 1240
imp 1241 8
s 99
+ 1243 2
= 1244 584
imp 1245 8
all 1246
imp 1247 8
imp 1248 92
+ 584 2
= 1250 99
imp 1251 8
all 1252
imp 1253 8
+ 446 22
= 1255 200
= 44 162
imp 1257 8
all 1258
imp 1259 8
imp 1260 156
all 1261
all 1262
s 882
* 1264 4
s 1265
= 161 1266
imp 1267 8
all 1268
imp 1269 8
* 2 1266
+ 1271 52
= 12 1272
imp 1273 8
all 1274
imp 1275 8
imp 1276 8
imp 1270 1277
imp 1278 8
imp 1279 8
imp 1263 1280
imp 1281 8
imp 1282 8
imp 116 1283
imp 1284 8
imp 1285 8
all 1286
imp 1287 8
imp 1288 8
all 1289
imp 1290 8
= 44 882
imp 1292 8
all 1293
imp 1294 8
imp 1295 156
all 1296
all 1297
s 333
* 1299 4
s 1300
= 199 1301
imp 1302 8
all 1303
imp 1304 8
* 2 1301
+ 1306 45
= 12 1307
imp 1308 8
all 1309
imp 1310 8
imp 1311 8
imp 1305 1312
imp 1313 8
imp 1314 8
imp 1298 1315
imp 1316 8
imp 1317 8
imp 116 1318
imp 1319 8
imp 1320 8
all 1321
imp 1322 8
imp 1323 8
all 1324
imp 1325 8
imp 1326 272
imp 1327 8
imp 1328 8
imp 1291 1329
imp 1330 8
imp 1331 8
imp 1256 1332
imp 1333 8
imp 1334 8
all 1335
imp 1336 8
imp 1337 8
all 1338
imp 1339 8
imp 1340 8
all 1341
imp 1342 8
imp 1343 8
all 1344
imp 1345 8
imp 1254 1346
imp 1347 8
imp 1249 1348
imp 1349 8
= 584 297
imp 1351 8
all 1352
imp 1353 8
imp 1354 302
imp 1354 8
imp 1356 305
imp 1357 8
imp 1355 1358
imp 1359 8
imp 1360 8
imp 1350 1361
imp 1362 8
imp 1363 8
all 1364
imp 1365 8
+ 375 2
= 1367 319
imp 1368 8
all 1369
imp 1370 8
imp 1371 92
= 325 87
imp 1373 8
all 1374
imp 1375 8
= 330 99
= 161 203
imp 1378 8
all 1379
imp 1380 8
+ 208 52
= 12 1382
imp 1383 8
all 1384
imp 1385 8
imp 1386 8
imp 1381 1387
imp 1388 8
imp 1389 8
imp 197 1390
imp 1391 8
imp 1392 8
imp 116 1393
imp 1394 8
imp 1395 8
all 1396
imp 1397 8
imp 1398 8
all 1399
imp 1400 8
imp 1401 405
imp 1402 8
imp 1403 8
imp 1377 1404
imp 1405 8
imp 1406 8
all 1407
imp 1408 8
imp 1409 8
all 1410
imp 1411 8
imp 1412 8
all 1413
imp 1414 8
imp 1415 8
all 1416
imp 1417 8
imp 1376 1418
imp 1419 8
imp 1372 1420
imp 1421 8
imp 1422 428
imp 1423 8
imp 1424 8
imp 1366 1425
imp 1426 8
imp 1427 8
all 1428
imp 1429 8
imp 1430 8
all 1431
imp 1432 8
* 160 584
s 1434
= 38 1435
imp 1436 8
all 1437
imp 1438 8
* 2 1435
+ 1440 4
= 331 1441
imp 1442 8
all 1443
imp 1444 8
imp 1445 8
imp 1439 1446
imp 1447 8
imp 1448 457
imp 1449 8
imp 1450 8
imp 1433 1451
imp 1452 8
imp 1453 8
all 1454
imp 1455 8
imp 1456 8
all 1457
imp 1458 8
imp 1459 488
imp 1460 8
imp 1461 8
imp 61 1462
imp 1463 8
imp 1464 8
all 1465
imp 1466 8
imp 1467 8
all 1468
imp 1469 8
imp 1242 1470
all 1471
imp 1472 8
imp 1238 1473
imp 1474 8
imp 1475 8
imp 21 1476
imp 1477 8
imp 1478 8
all 1479
imp 1480 8
imp 1481 8
all 1482
imp 1483 8
+ 4 2
= 12 1485
imp 1486 8
imp 1484 1487
imp 1488 8
imp 1489 8
imp 1223 1490
imp 1491 8
imp 1492 8
all 1493
imp 1494 8
imp 1495 8
all 1496
imp 1497 8
imp 1030 1498
all 1499
all 1500
all 1501
all 1502
all 1503
all 1504
= 872 229
imp 1506 8
all 1507
imp 1508 8
imp 1509 92
= 569 200
imp 1511 8
all 1512
imp 1513 8
= 575 882
imp 920 615
imp 1516 8
imp 1517 8
imp 1515 1518
imp 1519 8
imp 1520 8
all 1521
imp 1522 8
imp 1523 8
all 1524
imp 1525 8
imp 1526 8
all 1527
imp 1528 8
imp 1529 8
all 1530
imp 1531 8
imp 1514 1532
imp 1533 8
imp 1510 1534
imp 1535 8
imp 1536 647
imp 1537 8
imp 1538 8
all 1539
imp 1540 8
imp 1541 741
imp 1542 8
imp 1543 8
all 1544
imp 1545 8
imp 1546 8
all 1547
imp 1548 8
* 750 446
s 1550
= 38 1551
imp 1552 8
all 1553
imp 1554 8
* 2 1551
+ 1556 4
= 84 1557
imp 1558 8
all 1559
imp 1560 8
imp 1561 8
imp 1555 1562
imp 1563 8
imp 1564 457
imp 1565 8
imp 1566 8
imp 1549 1567
imp 1568 8
imp 1569 8
all 1570
imp 1571 8
imp 1572 8
all 1573
imp 1574 8
imp 1575 488
imp 1576 8
imp 1577 8
imp 61 1578
imp 1579 8
imp 1580 8
all 1581
imp 1582 8
imp 1583 8
all 1584
imp 1585 8
imp 871 1586
all 1587
imp 1588 8
imp 867 1589
imp 1590 8
imp 1591 8
imp 21 1592
imp 1593 8
imp 1594 8
all 1595
imp 1596 8
imp 1597 8
all 1598
imp 1599 8
imp 1600 488
imp 1601 8
imp 1602 8
imp 61 1603
imp 1604 8
imp 1605 8
all 1606
imp 1607 8
imp 1608 8
all 1609
imp 1610 8
imp 563 1611
all 1612
imp 1613 8
imp 559 1614
imp 1615 8
imp 1616 8
imp 21 1617
imp 1618 8
imp 1619 8
all 1620
imp 1621 8
imp 1622 8
all 1623
imp 1624 8
imp 1625 8
all 1626
imp 1627 8
all 1628
all 1629
all 1630
all 1631
all 1632
= 161 240
imp 1634 8
all 1635
imp 1636 8
+ 245 52
= 12 1638
imp 1639 8
all 1640
imp 1641 8
imp 1642 8
imp 1637 1643
imp 1644 8
s 317
* 1646 4
s 1647
= 24 1648
imp 1649 8
all 1650
imp 1651 8
* 2 1648
+ 1653 22
= 12 1654
imp 1655 8
all 1656
imp 1657 8
imp 1658 8
imp 1652 1659
imp 1660 8
= 38 375
imp 1662 8
all 1663
imp 1664 8
= 1067 229
imp 1666 8
all 1667
imp 1668 8
imp 1669 92
= 569 101
imp 1671 8
all 1672
imp 1673 8
= 575 162
imp 1113 615
imp 1676 8
imp 1677 8
imp 1675 1678
imp 1679 8
imp 1680 8
all 1681
imp 1682 8
imp 1683 8
all 1684
imp 1685 8
imp 1686 8
all 1687
imp 1688 8
imp 1689 8
all 1690
imp 1691 8
imp 1674 1692
imp 1693 8
imp 1670 1694
imp 1695 8
imp 1696 647
imp 1697 8
imp 1698 8
all 1699
imp 1700 8
imp 1701 741
imp 1702 8
imp 1703 8
all 1704
imp 1705 8
imp 1706 8
all 1707
imp 1708 8
* 750 200
s 1710
= 38 1711
imp 1712 8
all 1713
imp 1714 8
* 2 1711
+ 1716 4
= 333 1717
imp 1718 8
all 1719
imp 1720 8
imp 1721 8
imp 1715 1722
imp 1723 8
imp 1724 457
imp 1725 8
imp 1726 8
imp 1709 1727
imp 1728 8
imp 1729 8
all 1730
imp 1731 8
imp 1732 8
all 1733
imp 1734 8
imp 1735 488
imp 1736 8
imp 1737 8
imp 61 1738
imp 1739 8
imp 1740 8
all 1741
imp 1742 8
imp 1743 8
all 1744
imp 1745 8
imp 1665 1746
all 1747
imp 1748 8
imp 1661 1749
imp 1750 8
imp 1751 8
imp 21 1752
imp 1753 8
imp 1754 8
all 1755
imp 1756 8
imp 1757 8
all 1758
imp 1759 8
imp 1760 488
imp 1761 8
imp 1762 8
imp 61 1763
imp 1764 8
imp 1765 8
all 1766
imp 1767 8
imp 1768 8
all 1769
imp 1770 8
imp 1046 1771
all 1772
imp 1773 8
imp 1645 1774
imp 1775 8
imp 1776 8
imp 21 1777
imp 1778 8
imp 1779 8
all 1780
imp 1781 8
imp 1782 8
all 1783
imp 1784 8
imp 1065 1746
all 1786
imp 1787 8
imp 1061 1788
imp 1789 8
imp 1790 8
imp 21 1791
imp 1792 8
imp 1793 8
all 1794
imp 1795 8
imp 1796 8
all 1797
imp 1798 8
imp 1799 488
imp 1800 8
imp 1801 8
imp 61 1802
imp 1803 8
imp 1804 8
all 1805
imp 1806 8
imp 1807 8
all 1808
imp 1809 8
imp 1046 1810
all 1811
imp 1812 8
imp 1042 1813
imp 1814 8
imp 1815 8
imp 21 1816
imp 1817 8
imp 1818 8
all 1819
imp 1820 8
imp 1821 8
all 1822
imp 1823 8
= 1244 331
imp 1825 8
all 1826
imp 1827 8
imp 1828 92
+ 331 2
= 1830 99
imp 1831 8
all 1832
imp 1833 8
+ 84 22
= 1835 200
v n23
= 44 1837
imp 1838 8
all 1839
imp 1840 8
imp 1841 156
all 1842
all 1843
* 1066 4
s 1845
= 199 1846
imp 1847 8
all 1848
imp 1849 8
* 2 1846
+ 1851 45
= 12 1852
imp 1853 8
all 1854
imp 1855 8
imp 1856 8
imp 1850 1857
imp 1858 8
imp 1859 8
imp 1844 1860
imp 1861 8
imp 1862 8
imp 116 1863
imp 1864 8
imp 1865 8
all 1866
imp 1867 8
imp 1868 8
all 1869
imp 1870 8
imp 1871 272
imp 1872 8
imp 1873 8
imp 1291 1874
imp 1875 8
imp 1876 8
imp 1836 1877
imp 1878 8
imp 1879 8
all 1880
imp 1881 8
imp 1882 8
all 1883
imp 1884 8
imp 1885 8
all 1886
imp 1887 8
imp 1888 8
all 1889
imp 1890 8
imp 1834 1891
imp 1892 8
imp 1829 1893
imp 1894 8
= 331 297
imp 1896 8
all 1897
imp 1898 8
imp 1899 302
imp 1899 8
imp 1901 305
imp 1902 8
imp 1900 1903
imp 1904 8
imp 1905 8
imp 1895 1906
imp 1907 8
imp 1908 8
all 1909
imp 1910 8
+ 585 2
= 1912 319
imp 1913 8
all 1914
imp 1915 8
imp 1916 92
= 325 584
imp 1918 8
all 1919
imp 1920 8
= 330 446
= 161 1301
imp 1923 8
all 1924
imp 1925 8
+ 1306 52
= 12 1927
imp 1928 8
all 1929
imp 1930 8
imp 1931 8
imp 1926 1932
imp 1933 8
imp 1934 8
imp 1298 1935
imp 1936 8
imp 1937 8
imp 116 1938
imp 1939 8
imp 1940 8
all 1941
imp 1942 8
imp 1943 8
all 1944
imp 1945 8
imp 1946 405
imp 1947 8
imp 1948 8
imp 1922 1949
imp 1950 8
imp 1951 8
all 1952
imp 1953 8
imp 1954 8
all 1955
imp 1956 8
imp 1957 8
all 1958
imp 1959 8
imp 1960 8
all 1961
imp 1962 8
imp 1921 1963
imp 1964 8
imp 1917 1965
imp 1966 8
imp 1967 428
imp 1968 8
imp 1969 8
imp 1911 1970
imp 1971 8
imp 1972 8
all 1973
imp 1974 8
imp 1975 8
all 1976
imp 1977 8
imp 1978 1451
imp 1979 8
imp 1980 8
all 1981
imp 1982 8
imp 1983 8
all 1984
imp 1985 8
imp 1986 488
imp 1987 8
imp 1988 8
imp 61 1989
imp 1990 8
imp 1991 8
all 1992
imp 1993 8
imp 1994 8
all 1995
imp 1996 8
imp 1046 1997
all 1998
imp 1999 8
imp 253 2000
imp 2001 8
imp 2002 8
imp 21 2003
imp 2004 8
imp 2005 8
all 2006
imp 2007 8
imp 2008 8
all 2009
imp 2010 8
imp 2011 1486
imp 1824 2012
imp 1785 2013
all 2014
all 2015
all 2016
all 2017
all 2018
all 2019
all 2020
all 2021
* 160 4
s 2023
= 199 2024
imp 2025 8
all 2026
imp 2027 8
* 2 2024
+ 2029 45
= 12 2030
imp 2031 8
all 2032
imp 2033 8
imp 2034 8
imp 2028 2035
imp 2036 8
= 38 237
imp 2038 8
all 2039
imp 2040 8
s 574
* 2042 4
s 2043
= 24 2044
imp 2045 8
all 2046
imp 2047 8
* 2 2044
+ 2049 22
= 12 2050
imp 2051 8
all 2052
imp 2053 8
imp 2054 8
imp 2048 2055
imp 2056 8
= 38 316
imp 2058 8
all 2059
imp 2060 8
+ 1299 2
= 2062 87
imp 2063 8
all 2064
imp 2065 8
imp 2066 92
= 94 333
imp 2068 8
all 2069
imp 2070 8
= 100 1837
v n28
= 44 2073
imp 2074 8
all 2075
imp 2076 8
imp 2077 156
all 2078
all 2079
s 117
* 2081 4
s 2082
= 161 2083
imp 2084 8
all 2085
imp 2086 8
* 2 2083
+ 2088 52
= 12 2089
imp 2090 8
all 2091
imp 2092 8
imp 2093 8
imp 2087 2094
imp 2095 8
imp 2096 8
imp 2080 2097
imp 2098 8
imp 2099 8
imp 116 2100
imp 2101 8
imp 2102 8
all 2103
imp 2104 8
imp 2105 8
all 2106
imp 2107 8
imp 2108 275
imp 2109 8
imp 2110 8
imp 2072 2111
imp 2112 8
imp 2113 8
all 2114
imp 2115 8
imp 2116 8
all 2117
imp 2118 8
imp 2119 8
all 2120
imp 2121 8
imp 2122 8
all 2123
imp 2124 8
imp 2071 2125
imp 2126 8
imp 2067 2127
imp 2128 8
imp 2129 310
imp 2130 8
imp 2131 8
all 2132
imp 2133 8
imp 2134 431
imp 2135 8
imp 2136 8
all 2137
imp 2138 8
imp 2139 8
all 2140
imp 2141 8
* 160 84
s 2143
= 38 2144
imp 2145 8
all 2146
imp 2147 8
* 2 2144
+ 2149 4
= 200 2150
imp 2151 8
all 2152
imp 2153 8
imp 2154 8
imp 2148 2155
imp 2156 8
imp 2157 457
imp 2158 8
imp 2159 8
imp 2142 2160
imp 2161 8
imp 2162 8
all 2163
imp 2164 8
imp 2165 8
all 2166
imp 2167 8
imp 2168 488
imp 2169 8
imp 2170 8
imp 61 2171
imp 2172 8
imp 2173 8
all 2174
imp 2175 8
imp 2176 8
all 2177
imp 2178 8
imp 2061 2179
all 2180
imp 2181 8
imp 2057 2182
imp 2183 8
imp 2184 8
imp 21 2185
imp 2186 8
imp 2187 8
all 2188
imp 2189 8
imp 2190 8
all 2191
imp 2192 8
imp 2193 488
imp 2194 8
imp 2195 8
imp 61 2196
imp 2197 8
imp 2198 8
all 2199
imp 2200 8
imp 2201 8
all 2202
imp 2203 8
imp 2041 2204
all 2205
imp 2206 8
imp 2037 2207
imp 2208 8
imp 2209 8
imp 21 2210
imp 2211 8
imp 2212 8
all 2213
imp 2214 8
imp 2215 8
all 2216
imp 2217 8
= 2062 229
imp 2219 8
all 2220
imp 2221 8
imp 2222 92
= 569 333
imp 2224 8
all 2225
imp 2226 8
= 575 1837
imp 2108 615
imp 2229 8
imp 2230 8
imp 2228 2231
imp 2232 8
imp 2233 8
all 2234
imp 2235 8
imp 2236 8
all 2237
imp 2238 8
imp 2239 8
all 2240
imp 2241 8
imp 2242 8
all 2243
imp 2244 8
imp 2227 2245
imp 2246 8
imp 2223 2247
imp 2248 8
imp 2249 647
imp 2250 8
imp 2251 8
all 2252
imp 2253 8
imp 2254 741
imp 2255 8
imp 2256 8
all 2257
imp 2258 8
imp 2259 8
all 2260
imp 2261 8
* 750 84
s 2263
= 38 2264
imp 2265 8
all 2266
imp 2267 8
* 2 2264
+ 2269 4
= 200 2270
imp 2271 8
all 2272
imp 2273 8
imp 2274 8
imp 2268 2275
imp 2276 8
imp 2277 457
imp 2278 8
imp 2279 8
imp 2262 2280
imp 2281 8
imp 2282 8
all 2283
imp 2284 8
imp 2285 8
all 2286
imp 2287 8
imp 2288 488
imp 2289 8
imp 2290 8
imp 61 2291
imp 2292 8
imp 2293 8
all 2294
imp 2295 8
imp 2296 8
all 2297
imp 2298 8
imp 871 2299
all 2300
imp 2301 8
imp 867 2302
imp 2303 8
imp 2304 8
imp 21 2305
imp 2306 8
imp 2307 8
all 2308
imp 2309 8
imp 2310 8
all 2311
imp 2312 8
imp 2313 488
imp 2314 8
imp 2315 8
imp 61 2316
imp 2317 8
imp 2318 8
all 2319
imp 2320 8
imp 2321 8
all 2322
imp 2323 8
imp 1046 2324
all 2325
imp 2326 8
imp 253 2327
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
= 4 2
imp 2338 2339
imp 2218 2340
all 2341
all 2342
all 2343
all 2344
all 2345
all 2346
all 2347
imp 2022 2348
imp 1633 2349
imp 1505 2350
imp 832 2351
imp 544 2352"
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
= 24 6
imp 25 8
all 26
imp 27 8
+ 13 22
= 12 29
imp 30 8
all 31
imp 32 8
imp 33 8
imp 28 34
imp 35 8
s 4
+ 37 2
= 38 0
imp 39 8
all 40
imp 41 8
s 12
+ 43 2
v n4
* 23 45
s 46
= 44 47
imp 48 8
all 49
imp 50 8
v n5
* 2 47
+ 53 12
= 52 54
imp 55 8
all 56
imp 57 8
imp 58 8
imp 51 59
imp 60 8
v n9
s 62
* 63 4
s 64
= 24 65
imp 66 8
all 67
imp 68 8
* 2 65
+ 70 22
= 12 71
imp 72 8
all 73
imp 74 8
imp 75 8
imp 69 76
imp 77 8
v n10
= 38 79
imp 80 8
all 81
imp 82 8
v n18
s 84
+ 85 2
v n13
= 86 87
imp 88 8
all 89
imp 90 8
= 2 0
imp 91 92
+ 87 2
= 94 84
imp 95 8
all 96
imp 97 8
v n16
+ 99 22
v n21
= 100 101
s 1
+ 103 2
= 104 6
imp 105 8
all 106
imp 107 8
+ 13 1
= 12 109
imp 110 8
all 111
imp 112 8
imp 113 8
imp 108 114
imp 115 8
v n26
= 44 117
imp 118 8
all 119
imp 120 8
* 43 22
s 122
= 38 123
imp 124 8
all 125
imp 126 8
* 2 123
+ 128 4
= 45 129
imp 130 8
all 131
imp 132 8
imp 133 8
imp 127 134
imp 135 8
* 43 4
s 137
+ 138 2
s 43
* 140 22
s 141
= 139 142
imp 143 8
all 144
imp 145 8
* 2 142
+ 147 137
= 45 148
imp 149 8
all 150
imp 151 8
imp 152 8
imp 146 153
imp 154 8
imp 136 155
imp 121 156
all 157
all 158
s 52
+ 160 2
v n24
s 162
* 163 4
s 164
= 161 165
imp 166 8
all 167
imp 168 8
* 2 165
+ 170 52
= 12 171
imp 172 8
all 173
imp 174 8
imp 175 8
imp 169 176
imp 177 8
imp 178 8
imp 159 179
imp 180 8
imp 181 8
imp 116 182
imp 183 8
imp 184 8
all 185
imp 186 8
imp 187 8
all 188
imp 189 8
= 44 101
imp 191 8
all 192
imp 193 8
imp 194 156
all 195
all 196
s 45
+ 198 2
v n19
s 200
* 201 4
s 202
= 199 203
imp 204 8
all 205
imp 206 8
* 2 203
+ 208 45
= 12 209
imp 210 8
all 211
imp 212 8
imp 213 8
imp 207 214
imp 215 8
imp 216 8
imp 197 217
imp 218 8
imp 219 8
imp 116 220
imp 221 8
imp 222 8
all 223
imp 224 8
imp 225 8
all 226
imp 227 8
v n8
= 44 229
imp 230 8
all 231
imp 232 8
imp 233 156
all 234
all 235
v n6
s 237
* 238 4
s 239
= 24 240
imp 241 8
all 242
imp 243 8
* 2 240
+ 245 22
= 12 246
imp 247 8
all 248
imp 249 8
imp 250 8
imp 244 251
imp 252 8
imp 253 8
imp 236 254
imp 255 8
imp 256 8
imp 116 257
imp 258 8
imp 259 8
all 260
imp 261 8
imp 262 8
all 263
imp 264 8
* 4 2
* 266 45
= 267 12
imp 268 8
imp 265 269
imp 270 8
imp 271 8
imp 228 272
imp 273 8
imp 274 8
imp 190 275
imp 276 8
imp 277 8
imp 102 278
imp 279 8
imp 280 8
all 281
imp 282 8
imp 283 8
all 284
imp 285 8
imp 286 8
all 287
imp 288 8
imp 289 8
all 290
imp 291 8
imp 98 292
imp 293 8
imp 93 294
imp 295 8
+ 2 2
= 87 297
imp 298 8
all 299
imp 300 8
= 12 2
imp 301 302
imp 301 8
= 12 0
imp 304 305
imp 306 8
imp 303 307
imp 308 8
imp 309 8
imp 296 310
imp 311 8
imp 312 8
all 313
imp 314 8
v n12
s 316
+ 317 2
v n7
= 318 319
imp 320 8
all 321
imp 322 8
imp 323 92
+ 319 2
= 325 316
imp 326 8
all 327
imp 328 8
+ 79 22
v n15
= 330 331
v n20
= 44 333
imp 334 8
all 335
imp 336 8
imp 337 156
all 338
all 339
* 85 4
s 341
= 161 342
imp 343 8
all 344
imp 345 8
* 2 342
+ 347 52
= 12 348
imp 349 8
all 350
imp 351 8
imp 352 8
imp 346 353
imp 354 8
imp 355 8
imp 340 356
imp 357 8
imp 358 8
imp 116 359
imp 360 8
imp 361 8
all 362
imp 363 8
imp 364 8
all 365
imp 366 8
= 44 331
imp 368 8
all 369
imp 370 8
imp 371 156
all 372
all 373
s 87
* 375 4
s 376
= 199 377
imp 378 8
all 379
imp 380 8
* 2 377
+ 382 45
= 12 383
imp 384 8
all 385
imp 386 8
imp 387 8
imp 381 388
imp 389 8
imp 390 8
imp 374 391
imp 392 8
imp 393 8
imp 116 394
imp 395 8
imp 396 8
all 397
imp 398 8
imp 399 8
all 400
imp 401 8
imp 402 272
imp 403 8
imp 404 8
imp 367 405
imp 406 8
imp 407 8
imp 332 408
imp 409 8
imp 410 8
all 411
imp 412 8
imp 413 8
all 414
imp 415 8
imp 416 8
all 417
imp 418 8
imp 419 8
all 420
imp 421 8
imp 329 422
imp 423 8
imp 324 424
imp 425 8
= 22 266
imp 427 8
imp 426 428
imp 429 8
imp 430 8
imp 315 431
imp 432 8
imp 433 8
all 434
imp 435 8
imp 436 8
all 437
imp 438 8
* 160 99
s 440
= 38 441
imp 442 8
all 443
imp 444 8
v n17
* 2 441
+ 447 4
= 446 448
imp 449 8
all 450
imp 451 8
imp 452 8
imp 445 453
imp 454 8
= 12 266
imp 456 8
imp 455 457
imp 458 8
imp 459 8
imp 439 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 465 8
all 466
imp 467 8
+ 12 4
s 469
+ 470 2
s 23
* 472 45
s 473
= 471 474
imp 475 8
all 476
imp 477 8
* 2 474
+ 479 469
= 52 480
imp 481 8
all 482
imp 483 8
imp 484 8
imp 478 485
imp 486 8
imp 487 8
imp 468 488
imp 489 8
imp 490 8
imp 61 491
imp 492 8
imp 493 8
all 494
imp 495 8
imp 496 8
all 497
imp 498 8
imp 83 499
all 500
imp 501 8
imp 78 502
imp 503 8
imp 504 8
imp 21 505
imp 506 8
imp 507 8
all 508
imp 509 8
imp 510 8
all 511
imp 512 8
imp 513 488
imp 514 8
imp 515 8
imp 61 516
imp 517 8
imp 518 8
all 519
imp 520 8
imp 521 8
all 522
imp 523 8
imp 42 524
all 525
imp 526 8
imp 36 527
imp 528 8
imp 529 8
imp 21 530
imp 531 8
imp 532 8
all 533
imp 534 8
imp 535 8
all 536
imp 537 8
imp 538 92
all 539
all 540
all 541
all 542
all 543
imp 544 544
* 198 4
s 546
= 24 547
imp 548 8
all 549
imp 550 8
* 2 547
+ 552 22
= 12 553
imp 554 8
all 555
imp 556 8
imp 557 8
imp 551 558
imp 559 8
= 38 52
imp 561 8
all 562
imp 563 8
= 86 229
imp 565 8
all 566
imp 567 8
imp 568 92
+ 229 2
= 570 84
imp 571 8
all 572
imp 573 8
v n11
+ 575 22
= 576 101
= 44 99
imp 578 8
all 579
imp 580 8
imp 581 156
all 582
all 583
v n14
s 585
* 586 4
s 587
= 199 588
imp 589 8
all 590
imp 591 8
* 2 588
+ 593 45
= 12 594
imp 595 8
all 596
imp 597 8
imp 598 8
imp 592 599
imp 600 8
imp 601 8
imp 584 602
imp 603 8
imp 604 8
imp 116 605
imp 606 8
imp 607 8
all 608
imp 609 8
imp 610 8
all 611
imp 612 8
imp 613 272
imp 614 8
imp 615 8
imp 190 616
imp 617 8
imp 618 8
imp 577 619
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
imp 630 8
all 631
imp 632 8
imp 574 633
imp 634 8
imp 569 635
imp 636 8
= 229 297
imp 638 8
all 639
imp 640 8
imp 641 302
imp 641 8
imp 643 305
imp 644 8
imp 642 645
imp 646 8
imp 647 8
imp 637 648
imp 649 8
imp 650 8
all 651
imp 652 8
s 319
+ 654 2
= 655 316
imp 656 8
all 657
imp 658 8
imp 659 92
+ 316 2
= 661 319
imp 662 8
all 663
imp 664 8
+ 331 22
= 666 79
= 161 377
imp 668 8
all 669
imp 670 8
+ 382 52
= 12 672
imp 673 8
all 674
imp 675 8
imp 676 8
imp 671 677
imp 678 8
imp 679 8
imp 374 680
imp 681 8
imp 682 8
imp 116 683
imp 684 8
imp 685 8
all 686
imp 687 8
imp 688 8
all 689
imp 690 8
= 199 342
imp 692 8
all 693
imp 694 8
+ 347 45
= 12 696
imp 697 8
all 698
imp 699 8
imp 700 8
imp 695 701
imp 702 8
imp 703 8
imp 340 704
imp 705 8
imp 706 8
imp 116 707
imp 708 8
imp 709 8
all 710
imp 711 8
imp 712 8
all 713
imp 714 8
imp 715 272
imp 716 8
imp 717 8
imp 691 718
imp 719 8
imp 720 8
imp 667 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 726 8
all 727
imp 728 8
imp 729 8
all 730
imp 731 8
imp 732 8
all 733
imp 734 8
imp 665 735
imp 736 8
imp 660 737
imp 738 8
imp 739 428
imp 740 8
imp 741 8
imp 653 742
imp 743 8
imp 744 8
all 745
imp 746 8
imp 747 8
all 748
imp 749 8
s 79
* 751 99
s 752
= 38 753
imp 754 8
all 755
imp 756 8
* 2 753
+ 758 4
= 446 759
imp 760 8
all 761
imp 762 8
imp 763 8
imp 757 764
imp 765 8
imp 766 457
imp 767 8
imp 768 8
imp 750 769
imp 770 8
imp 771 8
all 772
imp 773 8
imp 774 8
all 775
imp 776 8
imp 777 488
imp 778 8
imp 779 8
imp 61 780
imp 781 8
imp 782 8
all 783
imp 784 8
imp 785 8
all 786
imp 787 8
imp 42 788
all 789
imp 790 8
imp 36 791
imp 792 8
imp 793 8
imp 21 794
imp 795 8
imp 796 8
all 797
imp 798 8
imp 799 8
all 800
imp 801 8
imp 802 488
imp 803 8
imp 804 8
imp 61 805
imp 806 8
imp 807 8
all 808
imp 809 8
imp 810 8
all 811
imp 812 8
imp 564 813
all 814
imp 815 8
imp 560 816
imp 817 8
imp 818 8
imp 21 819
imp 820 8
imp 821 8
all 822
imp 823 8
imp 824 8
all 825
imp 826 8
imp 827 92
all 828
all 829
all 830
all 831
all 832
imp 833 833
s 198
* 835 4
s 836
= 24 837
imp 838 8
all 839
imp 840 8
* 2 837
+ 842 22
= 12 843
imp 844 8
all 845
imp 846 8
imp 847 8
imp 841 848
imp 849 8
= 38 160
imp 851 8
all 852
imp 853 8
* 751 4
s 855
= 24 856
imp 857 8
all 858
imp 859 8
* 2 856
+ 861 22
= 12 862
imp 863 8
all 864
imp 865 8
imp 866 8
imp 860 867
imp 868 8
= 38 575
imp 870 8
all 871
imp 872 8
+ 201 2
= 874 87
imp 875 8
all 876
imp 877 8
imp 878 92
= 94 200
imp 880 8
all 881
imp 882 8
v n22
= 100 884
v n27
= 44 886
imp 887 8
all 888
imp 889 8
imp 890 156
all 891
all 892
v n25
s 894
* 895 4
s 896
= 161 897
imp 898 8
all 899
imp 900 8
* 2 897
+ 902 52
= 12 903
imp 904 8
all 905
imp 906 8
imp 907 8
imp 901 908
imp 909 8
imp 910 8
imp 893 911
imp 912 8
imp 913 8
imp 116 914
imp 915 8
imp 916 8
all 917
imp 918 8
imp 919 8
all 920
imp 921 8
imp 922 275
imp 923 8
imp 924 8
imp 885 925
imp 926 8
imp 927 8
all 928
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
imp 883 939
imp 940 8
imp 879 941
imp 942 8
imp 943 310
imp 944 8
imp 945 8
all 946
imp 947 8
imp 948 431
imp 949 8
imp 950 8
all 951
imp 952 8
imp 953 8
all 954
imp 955 8
* 160 446
s 957
= 38 958
imp 959 8
all 960
imp 961 8
* 2 958
+ 963 4
= 84 964
imp 965 8
all 966
imp 967 8
imp 968 8
imp 962 969
imp 970 8
imp 971 457
imp 972 8
imp 973 8
imp 956 974
imp 975 8
imp 976 8
all 977
imp 978 8
imp 979 8
all 980
imp 981 8
imp 982 488
imp 983 8
imp 984 8
imp 61 985
imp 986 8
imp 987 8
all 988
imp 989 8
imp 990 8
all 991
imp 992 8
imp 873 993
all 994
imp 995 8
imp 869 996
imp 997 8
imp 998 8
imp 21 999
imp 1000 8
imp 1001 8
all 1002
imp 1003 8
imp 1004 8
all 1005
imp 1006 8
imp 1007 488
imp 1008 8
imp 1009 8
imp 61 1010
imp 1011 8
imp 1012 8
all 1013
imp 1014 8
imp 1015 8
all 1016
imp 1017 8
imp 854 1018
all 1019
imp 1020 8
imp 850 1021
imp 1022 8
imp 1023 8
imp 21 1024
imp 1025 8
imp 1026 8
all 1027
imp 1028 8
imp 1029 8
all 1030
imp 1031 8
= 199 240
imp 1033 8
all 1034
imp 1035 8
+ 245 45
= 12 1037
imp 1038 8
all 1039
imp 1040 8
imp 1041 8
imp 1036 1042
imp 1043 8
= 38 319
imp 1045 8
all 1046
imp 1047 8
* 317 4
s 1049
= 24 1050
imp 1051 8
all 1052
imp 1053 8
* 2 1050
+ 1055 22
= 12 1056
imp 1057 8
all 1058
imp 1059 8
imp 1060 8
imp 1054 1061
imp 1062 8
= 38 87
imp 1064 8
all 1065
imp 1066 8
s 101
+ 1068 2
= 1069 87
imp 1070 8
all 1071
imp 1072 8
imp 1073 92
= 94 101
imp 1075 8
all 1076
imp 1077 8
= 100 162
v n29
= 44 1080
imp 1081 8
all 1082
imp 1083 8
imp 1084 156
all 1085
all 1086
s 886
* 1088 4
s 1089
= 161 1090
imp 1091 8
all 1092
imp 1093 8
* 2 1090
+ 1095 52
= 12 1096
imp 1097 8
all 1098
imp 1099 8
imp 1100 8
imp 1094 1101
imp 1102 8
imp 1103 8
imp 1087 1104
imp 1105 8
imp 1106 8
imp 116 1107
imp 1108 8
imp 1109 8
all 1110
imp 1111 8
imp 1112 8
all 1113
imp 1114 8
imp 1115 275
imp 1116 8
imp 1117 8
imp 1079 1118
imp 1119 8
imp 1120 8
all 1121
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
imp 1078 1132
imp 1133 8
imp 1074 1134
imp 1135 8
imp 1136 310
imp 1137 8
imp 1138 8
all 1139
imp 1140 8
imp 1141 431
imp 1142 8
imp 1143 8
all 1144
imp 1145 8
imp 1146 8
all 1147
imp 1148 8
* 160 200
s 1150
= 38 1151
imp 1152 8
all 1153
imp 1154 8
* 2 1151
+ 1156 4
= 333 1157
imp 1158 8
all 1159
imp 1160 8
imp 1161 8
imp 1155 1162
imp 1163 8
imp 1164 457
imp 1165 8
imp 1166 8
imp 1149 1167
imp 1168 8
imp 1169 8
all 1170
imp 1171 8
imp 1172 8
all 1173
imp 1174 8
imp 1175 488
imp 1176 8
imp 1177 8
imp 61 1178
imp 1179 8
imp 1180 8
all 1181
imp 1182 8
imp 1183 8
all 1184
imp 1185 8
imp 1067 1186
all 1187
imp 1188 8
imp 1063 1189
imp 1190 8
imp 1191 8
imp 21 1192
imp 1193 8
imp 1194 8
all 1195
imp 1196 8
imp 1197 8
all 1198
imp 1199 8
imp 1200 488
imp 1201 8
imp 1202 8
imp 61 1203
imp 1204 8
imp 1205 8
all 1206
imp 1207 8
imp 1208 8
all 1209
imp 1210 8
imp 1048 1211
all 1212
imp 1213 8
imp 1044 1214
imp 1215 8
imp 1216 8
imp 21 1217
imp 1218 8
imp 1219 8
all 1220
imp 1221 8
imp 1222 8
all 1223
imp 1224 8
* 654 4
s 1226
= 24 1227
imp 1228 8
all 1229
imp 1230 8
* 2 1227
+ 1232 22
= 12 1233
imp 1234 8
all 1235
imp 1236 8
imp 1237 8
imp 1231 1238
imp 1239 8
= 38 229
imp 1241 8
all 1242
imp 1243 8
s 99
+ 1245 2
= 1246 585
imp 1247 8
all 1248
imp 1249 8
imp 1250 92
+ 585 2
= 1252 99
imp 1253 8
all 1254
imp 1255 8
+ 446 22
= 1257 200
= 44 162
imp 1259 8
all 1260
imp 1261 8
imp 1262 156
all 1263
all 1264
s 884
* 1266 4
s 1267
= 161 1268
imp 1269 8
all 1270
imp 1271 8
* 2 1268
+ 1273 52
= 12 1274
imp 1275 8
all 1276
imp 1277 8
imp 1278 8
imp 1272 1279
imp 1280 8
imp 1281 8
imp 1265 1282
imp 1283 8
imp 1284 8
imp 116 1285
imp 1286 8
imp 1287 8
all 1288
imp 1289 8
imp 1290 8
all 1291
imp 1292 8
= 44 884
imp 1294 8
all 1295
imp 1296 8
imp 1297 156
all 1298
all 1299
s 333
* 1301 4
s 1302
= 199 1303
imp 1304 8
all 1305
imp 1306 8
* 2 1303
+ 1308 45
= 12 1309
imp 1310 8
all 1311
imp 1312 8
imp 1313 8
imp 1307 1314
imp 1315 8
imp 1316 8
imp 1300 1317
imp 1318 8
imp 1319 8
imp 116 1320
imp 1321 8
imp 1322 8
all 1323
imp 1324 8
imp 1325 8
all 1326
imp 1327 8
imp 1328 272
imp 1329 8
imp 1330 8
imp 1293 1331
imp 1332 8
imp 1333 8
imp 1258 1334
imp 1335 8
imp 1336 8
all 1337
imp 1338 8
imp 1339 8
all 1340
imp 1341 8
imp 1342 8
all 1343
imp 1344 8
imp 1345 8
all 1346
imp 1347 8
imp 1256 1348
imp 1349 8
imp 1251 1350
imp 1351 8
= 585 297
imp 1353 8
all 1354
imp 1355 8
imp 1356 302
imp 1356 8
imp 1358 305
imp 1359 8
imp 1357 1360
imp 1361 8
imp 1362 8
imp 1352 1363
imp 1364 8
imp 1365 8
all 1366
imp 1367 8
+ 375 2
= 1369 319
imp 1370 8
all 1371
imp 1372 8
imp 1373 92
= 325 87
imp 1375 8
all 1376
imp 1377 8
= 330 99
= 161 203
imp 1380 8
all 1381
imp 1382 8
+ 208 52
= 12 1384
imp 1385 8
all 1386
imp 1387 8
imp 1388 8
imp 1383 1389
imp 1390 8
imp 1391 8
imp 197 1392
imp 1393 8
imp 1394 8
imp 116 1395
imp 1396 8
imp 1397 8
all 1398
imp 1399 8
imp 1400 8
all 1401
imp 1402 8
imp 1403 405
imp 1404 8
imp 1405 8
imp 1379 1406
imp 1407 8
imp 1408 8
all 1409
imp 1410 8
imp 1411 8
all 1412
imp 1413 8
imp 1414 8
all 1415
imp 1416 8
imp 1417 8
all 1418
imp 1419 8
imp 1378 1420
imp 1421 8
imp 1374 1422
imp 1423 8
imp 1424 428
imp 1425 8
imp 1426 8
imp 1368 1427
imp 1428 8
imp 1429 8
all 1430
imp 1431 8
imp 1432 8
all 1433
imp 1434 8
* 160 585
s 1436
= 38 1437
imp 1438 8
all 1439
imp 1440 8
* 2 1437
+ 1442 4
= 331 1443
imp 1444 8
all 1445
imp 1446 8
imp 1447 8
imp 1441 1448
imp 1449 8
imp 1450 457
imp 1451 8
imp 1452 8
imp 1435 1453
imp 1454 8
imp 1455 8
all 1456
imp 1457 8
imp 1458 8
all 1459
imp 1460 8
imp 1461 488
imp 1462 8
imp 1463 8
imp 61 1464
imp 1465 8
imp 1466 8
all 1467
imp 1468 8
imp 1469 8
all 1470
imp 1471 8
imp 1244 1472
all 1473
imp 1474 8
imp 1240 1475
imp 1476 8
imp 1477 8
imp 21 1478
imp 1479 8
imp 1480 8
all 1481
imp 1482 8
imp 1483 8
all 1484
imp 1485 8
+ 4 2
= 12 1487
imp 1488 8
imp 1486 1489
imp 1490 8
imp 1491 8
imp 1225 1492
imp 1493 8
imp 1494 8
all 1495
imp 1496 8
imp 1497 8
all 1498
imp 1499 8
imp 1032 1500
all 1501
all 1502
all 1503
all 1504
all 1505
all 1506
imp 1507 1507
= 874 229
imp 1509 8
all 1510
imp 1511 8
imp 1512 92
= 570 200
imp 1514 8
all 1515
imp 1516 8
= 576 884
imp 922 616
imp 1519 8
imp 1520 8
imp 1518 1521
imp 1522 8
imp 1523 8
all 1524
imp 1525 8
imp 1526 8
all 1527
imp 1528 8
imp 1529 8
all 1530
imp 1531 8
imp 1532 8
all 1533
imp 1534 8
imp 1517 1535
imp 1536 8
imp 1513 1537
imp 1538 8
imp 1539 648
imp 1540 8
imp 1541 8
all 1542
imp 1543 8
imp 1544 742
imp 1545 8
imp 1546 8
all 1547
imp 1548 8
imp 1549 8
all 1550
imp 1551 8
* 751 446
s 1553
= 38 1554
imp 1555 8
all 1556
imp 1557 8
* 2 1554
+ 1559 4
= 84 1560
imp 1561 8
all 1562
imp 1563 8
imp 1564 8
imp 1558 1565
imp 1566 8
imp 1567 457
imp 1568 8
imp 1569 8
imp 1552 1570
imp 1571 8
imp 1572 8
all 1573
imp 1574 8
imp 1575 8
all 1576
imp 1577 8
imp 1578 488
imp 1579 8
imp 1580 8
imp 61 1581
imp 1582 8
imp 1583 8
all 1584
imp 1585 8
imp 1586 8
all 1587
imp 1588 8
imp 873 1589
all 1590
imp 1591 8
imp 869 1592
imp 1593 8
imp 1594 8
imp 21 1595
imp 1596 8
imp 1597 8
all 1598
imp 1599 8
imp 1600 8
all 1601
imp 1602 8
imp 1603 488
imp 1604 8
imp 1605 8
imp 61 1606
imp 1607 8
imp 1608 8
all 1609
imp 1610 8
imp 1611 8
all 1612
imp 1613 8
imp 564 1614
all 1615
imp 1616 8
imp 560 1617
imp 1618 8
imp 1619 8
imp 21 1620
imp 1621 8
imp 1622 8
all 1623
imp 1624 8
imp 1625 8
all 1626
imp 1627 8
imp 1628 8
all 1629
imp 1630 8
all 1631
all 1632
all 1633
all 1634
all 1635
imp 1636 1636
= 161 240
imp 1638 8
all 1639
imp 1640 8
+ 245 52
= 12 1642
imp 1643 8
all 1644
imp 1645 8
imp 1646 8
imp 1641 1647
imp 1648 8
s 317
* 1650 4
s 1651
= 24 1652
imp 1653 8
all 1654
imp 1655 8
* 2 1652
+ 1657 22
= 12 1658
imp 1659 8
all 1660
imp 1661 8
imp 1662 8
imp 1656 1663
imp 1664 8
= 38 375
imp 1666 8
all 1667
imp 1668 8
= 1069 229
imp 1670 8
all 1671
imp 1672 8
imp 1673 92
= 570 101
imp 1675 8
all 1676
imp 1677 8
= 576 162
imp 1115 616
imp 1680 8
imp 1681 8
imp 1679 1682
imp 1683 8
imp 1684 8
all 1685
imp 1686 8
imp 1687 8
all 1688
imp 1689 8
imp 1690 8
all 1691
imp 1692 8
imp 1693 8
all 1694
imp 1695 8
imp 1678 1696
imp 1697 8
imp 1674 1698
imp 1699 8
imp 1700 648
imp 1701 8
imp 1702 8
all 1703
imp 1704 8
imp 1705 742
imp 1706 8
imp 1707 8
all 1708
imp 1709 8
imp 1710 8
all 1711
imp 1712 8
* 751 200
s 1714
= 38 1715
imp 1716 8
all 1717
imp 1718 8
* 2 1715
+ 1720 4
= 333 1721
imp 1722 8
all 1723
imp 1724 8
imp 1725 8
imp 1719 1726
imp 1727 8
imp 1728 457
imp 1729 8
imp 1730 8
imp 1713 1731
imp 1732 8
imp 1733 8
all 1734
imp 1735 8
imp 1736 8
all 1737
imp 1738 8
imp 1739 488
imp 1740 8
imp 1741 8
imp 61 1742
imp 1743 8
imp 1744 8
all 1745
imp 1746 8
imp 1747 8
all 1748
imp 1749 8
imp 1669 1750
all 1751
imp 1752 8
imp 1665 1753
imp 1754 8
imp 1755 8
imp 21 1756
imp 1757 8
imp 1758 8
all 1759
imp 1760 8
imp 1761 8
all 1762
imp 1763 8
imp 1764 488
imp 1765 8
imp 1766 8
imp 61 1767
imp 1768 8
imp 1769 8
all 1770
imp 1771 8
imp 1772 8
all 1773
imp 1774 8
imp 1048 1775
all 1776
imp 1777 8
imp 1649 1778
imp 1779 8
imp 1780 8
imp 21 1781
imp 1782 8
imp 1783 8
all 1784
imp 1785 8
imp 1786 8
all 1787
imp 1788 8
imp 1067 1750
all 1790
imp 1791 8
imp 1063 1792
imp 1793 8
imp 1794 8
imp 21 1795
imp 1796 8
imp 1797 8
all 1798
imp 1799 8
imp 1800 8
all 1801
imp 1802 8
imp 1803 488
imp 1804 8
imp 1805 8
imp 61 1806
imp 1807 8
imp 1808 8
all 1809
imp 1810 8
imp 1811 8
all 1812
imp 1813 8
imp 1048 1814
all 1815
imp 1816 8
imp 1044 1817
imp 1818 8
imp 1819 8
imp 21 1820
imp 1821 8
imp 1822 8
all 1823
imp 1824 8
imp 1825 8
all 1826
imp 1827 8
= 1246 331
imp 1829 8
all 1830
imp 1831 8
imp 1832 92
+ 331 2
= 1834 99
imp 1835 8
all 1836
imp 1837 8
+ 84 22
= 1839 200
v n23
= 44 1841
imp 1842 8
all 1843
imp 1844 8
imp 1845 156
all 1846
all 1847
* 1068 4
s 1849
= 199 1850
imp 1851 8
all 1852
imp 1853 8
* 2 1850
+ 1855 45
= 12 1856
imp 1857 8
all 1858
imp 1859 8
imp 1860 8
imp 1854 1861
imp 1862 8
imp 1863 8
imp 1848 1864
imp 1865 8
imp 1866 8
imp 116 1867
imp 1868 8
imp 1869 8
all 1870
imp 1871 8
imp 1872 8
all 1873
imp 1874 8
imp 1875 272
imp 1876 8
imp 1877 8
imp 1293 1878
imp 1879 8
imp 1880 8
imp 1840 1881
imp 1882 8
imp 1883 8
all 1884
imp 1885 8
imp 1886 8
all 1887
imp 1888 8
imp 1889 8
all 1890
imp 1891 8
imp 1892 8
all 1893
imp 1894 8
imp 1838 1895
imp 1896 8
imp 1833 1897
imp 1898 8
= 331 297
imp 1900 8
all 1901
imp 1902 8
imp 1903 302
imp 1903 8
imp 1905 305
imp 1906 8
imp 1904 1907
imp 1908 8
imp 1909 8
imp 1899 1910
imp 1911 8
imp 1912 8
all 1913
imp 1914 8
+ 586 2
= 1916 319
imp 1917 8
all 1918
imp 1919 8
imp 1920 92
= 325 585
imp 1922 8
all 1923
imp 1924 8
= 330 446
= 161 1303
imp 1927 8
all 1928
imp 1929 8
+ 1308 52
= 12 1931
imp 1932 8
all 1933
imp 1934 8
imp 1935 8
imp 1930 1936
imp 1937 8
imp 1938 8
imp 1300 1939
imp 1940 8
imp 1941 8
imp 116 1942
imp 1943 8
imp 1944 8
all 1945
imp 1946 8
imp 1947 8
all 1948
imp 1949 8
imp 1950 405
imp 1951 8
imp 1952 8
imp 1926 1953
imp 1954 8
imp 1955 8
all 1956
imp 1957 8
imp 1958 8
all 1959
imp 1960 8
imp 1961 8
all 1962
imp 1963 8
imp 1964 8
all 1965
imp 1966 8
imp 1925 1967
imp 1968 8
imp 1921 1969
imp 1970 8
imp 1971 428
imp 1972 8
imp 1973 8
imp 1915 1974
imp 1975 8
imp 1976 8
all 1977
imp 1978 8
imp 1979 8
all 1980
imp 1981 8
imp 1982 1453
imp 1983 8
imp 1984 8
all 1985
imp 1986 8
imp 1987 8
all 1988
imp 1989 8
imp 1990 488
imp 1991 8
imp 1992 8
imp 61 1993
imp 1994 8
imp 1995 8
all 1996
imp 1997 8
imp 1998 8
all 1999
imp 2000 8
imp 1048 2001
all 2002
imp 2003 8
imp 253 2004
imp 2005 8
imp 2006 8
imp 21 2007
imp 2008 8
imp 2009 8
all 2010
imp 2011 8
imp 2012 8
all 2013
imp 2014 8
imp 2015 1488
imp 1828 2016
imp 1789 2017
all 2018
all 2019
all 2020
all 2021
all 2022
all 2023
all 2024
all 2025
imp 2026 2026
* 160 4
s 2028
= 199 2029
imp 2030 8
all 2031
imp 2032 8
* 2 2029
+ 2034 45
= 12 2035
imp 2036 8
all 2037
imp 2038 8
imp 2039 8
imp 2033 2040
imp 2041 8
= 38 237
imp 2043 8
all 2044
imp 2045 8
s 575
* 2047 4
s 2048
= 24 2049
imp 2050 8
all 2051
imp 2052 8
* 2 2049
+ 2054 22
= 12 2055
imp 2056 8
all 2057
imp 2058 8
imp 2059 8
imp 2053 2060
imp 2061 8
= 38 316
imp 2063 8
all 2064
imp 2065 8
+ 1301 2
= 2067 87
imp 2068 8
all 2069
imp 2070 8
imp 2071 92
= 94 333
imp 2073 8
all 2074
imp 2075 8
= 100 1841
v n28
= 44 2078
imp 2079 8
all 2080
imp 2081 8
imp 2082 156
all 2083
all 2084
s 117
* 2086 4
s 2087
= 161 2088
imp 2089 8
all 2090
imp 2091 8
* 2 2088
+ 2093 52
= 12 2094
imp 2095 8
all 2096
imp 2097 8
imp 2098 8
imp 2092 2099
imp 2100 8
imp 2101 8
imp 2085 2102
imp 2103 8
imp 2104 8
imp 116 2105
imp 2106 8
imp 2107 8
all 2108
imp 2109 8
imp 2110 8
all 2111
imp 2112 8
imp 2113 275
imp 2114 8
imp 2115 8
imp 2077 2116
imp 2117 8
imp 2118 8
all 2119
imp 2120 8
imp 2121 8
all 2122
imp 2123 8
imp 2124 8
all 2125
imp 2126 8
imp 2127 8
all 2128
imp 2129 8
imp 2076 2130
imp 2131 8
imp 2072 2132
imp 2133 8
imp 2134 310
imp 2135 8
imp 2136 8
all 2137
imp 2138 8
imp 2139 431
imp 2140 8
imp 2141 8
all 2142
imp 2143 8
imp 2144 8
all 2145
imp 2146 8
* 160 84
s 2148
= 38 2149
imp 2150 8
all 2151
imp 2152 8
* 2 2149
+ 2154 4
= 200 2155
imp 2156 8
all 2157
imp 2158 8
imp 2159 8
imp 2153 2160
imp 2161 8
imp 2162 457
imp 2163 8
imp 2164 8
imp 2147 2165
imp 2166 8
imp 2167 8
all 2168
imp 2169 8
imp 2170 8
all 2171
imp 2172 8
imp 2173 488
imp 2174 8
imp 2175 8
imp 61 2176
imp 2177 8
imp 2178 8
all 2179
imp 2180 8
imp 2181 8
all 2182
imp 2183 8
imp 2066 2184
all 2185
imp 2186 8
imp 2062 2187
imp 2188 8
imp 2189 8
imp 21 2190
imp 2191 8
imp 2192 8
all 2193
imp 2194 8
imp 2195 8
all 2196
imp 2197 8
imp 2198 488
imp 2199 8
imp 2200 8
imp 61 2201
imp 2202 8
imp 2203 8
all 2204
imp 2205 8
imp 2206 8
all 2207
imp 2208 8
imp 2046 2209
all 2210
imp 2211 8
imp 2042 2212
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
= 2067 229
imp 2224 8
all 2225
imp 2226 8
imp 2227 92
= 570 333
imp 2229 8
all 2230
imp 2231 8
= 576 1841
imp 2113 616
imp 2234 8
imp 2235 8
imp 2233 2236
imp 2237 8
imp 2238 8
all 2239
imp 2240 8
imp 2241 8
all 2242
imp 2243 8
imp 2244 8
all 2245
imp 2246 8
imp 2247 8
all 2248
imp 2249 8
imp 2232 2250
imp 2251 8
imp 2228 2252
imp 2253 8
imp 2254 648
imp 2255 8
imp 2256 8
all 2257
imp 2258 8
imp 2259 742
imp 2260 8
imp 2261 8
all 2262
imp 2263 8
imp 2264 8
all 2265
imp 2266 8
* 751 84
s 2268
= 38 2269
imp 2270 8
all 2271
imp 2272 8
* 2 2269
+ 2274 4
= 200 2275
imp 2276 8
all 2277
imp 2278 8
imp 2279 8
imp 2273 2280
imp 2281 8
imp 2282 457
imp 2283 8
imp 2284 8
imp 2267 2285
imp 2286 8
imp 2287 8
all 2288
imp 2289 8
imp 2290 8
all 2291
imp 2292 8
imp 2293 488
imp 2294 8
imp 2295 8
imp 61 2296
imp 2297 8
imp 2298 8
all 2299
imp 2300 8
imp 2301 8
all 2302
imp 2303 8
imp 873 2304
all 2305
imp 2306 8
imp 869 2307
imp 2308 8
imp 2309 8
imp 21 2310
imp 2311 8
imp 2312 8
all 2313
imp 2314 8
imp 2315 8
all 2316
imp 2317 8
imp 2318 488
imp 2319 8
imp 2320 8
imp 61 2321
imp 2322 8
imp 2323 8
all 2324
imp 2325 8
imp 2326 8
all 2327
imp 2328 8
imp 1048 2329
all 2330
imp 2331 8
imp 253 2332
imp 2333 8
imp 2334 8
imp 21 2335
imp 2336 8
imp 2337 8
all 2338
imp 2339 8
imp 2340 8
all 2341
imp 2342 8
= 4 2
imp 2343 2344
imp 2223 2345
all 2346
all 2347
s 160
* 2349 4
s 2350
= 199 2351
imp 2352 8
all 2353
imp 2354 8
* 2 2351
+ 2356 45
= 12 2357
imp 2358 8
all 2359
imp 2360 8
imp 2361 8
imp 2355 2362
imp 2363 8
= 38 238
imp 2365 8
all 2366
imp 2367 8
imp 2368 2209
all 2369
imp 2370 8
imp 2364 2371
imp 2372 8
imp 2373 8
imp 21 2374
imp 2375 8
imp 2376 8
all 2377
imp 2378 8
imp 2379 8
all 2380
imp 2381 8
s 751
* 2383 4
s 2384
= 24 2385
imp 2386 8
all 2387
imp 2388 8
* 2 2385
+ 2390 22
= 12 2391
imp 2392 8
all 2393
imp 2394 8
imp 2395 8
imp 2389 2396
imp 2397 8
= 38 2047
imp 2399 8
all 2400
imp 2401 8
imp 2402 2304
all 2403
imp 2404 8
imp 2398 2405
imp 2406 8
imp 2407 8
imp 21 2408
imp 2409 8
imp 2410 8
all 2411
imp 2412 8
imp 2413 8
all 2414
imp 2415 8
imp 2416 488
imp 2417 8
imp 2418 8
imp 61 2419
imp 2420 8
imp 2421 8
all 2422
imp 2423 8
imp 2424 8
all 2425
imp 2426 8
imp 1048 2427
all 2428
imp 2429 8
imp 253 2430
imp 2431 8
imp 2432 8
imp 21 2433
imp 2434 8
imp 2435 8
all 2436
imp 2437 8
imp 2438 8
all 2439
imp 2440 8
imp 2441 2344
imp 2382 2442
all 2443
all 2444
imp 2348 2445
all 2446
= 199 6
imp 2448 8
all 2449
imp 2450 8
+ 13 45
= 12 2452
imp 2453 8
all 2454
imp 2455 8
imp 2456 8
imp 2451 2457
imp 2458 8
imp 42 1018
all 2460
imp 2461 8
imp 2459 2462
imp 2463 8
imp 2464 8
imp 21 2465
imp 2466 8
imp 2467 8
all 2468
imp 2469 8
imp 2470 8
all 2471
imp 2472 8
= 24 2029
imp 2474 8
all 2475
imp 2476 8
+ 2034 22
= 12 2478
imp 2479 8
all 2480
imp 2481 8
imp 2482 8
imp 2477 2483
imp 2484 8
imp 42 1589
all 2486
imp 2487 8
imp 36 2488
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
imp 2499 488
imp 2500 8
imp 2501 8
imp 61 2502
imp 2503 8
imp 2504 8
all 2505
imp 2506 8
imp 2507 8
all 2508
imp 2509 8
imp 2046 2510
all 2511
imp 2512 8
imp 2485 2513
imp 2514 8
imp 2515 8
imp 21 2516
imp 2517 8
imp 2518 8
all 2519
imp 2520 8
imp 2521 8
all 2522
imp 2523 8
imp 2524 2344
imp 2473 2525
all 2526
all 2527
ind 2348
= 2 4
imp 42 2304
all 2531
imp 2532 8
imp 36 2533
imp 2534 8
imp 2535 8
imp 21 2536
imp 2537 8
imp 2538 8
all 2539
imp 2540 8
imp 2541 8
all 2542
imp 2543 8
imp 2544 488
imp 2545 8
imp 2546 8
imp 61 2547
imp 2548 8
imp 2549 8
all 2550
imp 2551 8
imp 2552 8
all 2553
imp 2554 8
imp 1048 2555
all 2556
imp 2557 8
imp 253 2558
imp 2559 8
imp 2560 8
imp 21 2561
imp 2562 8
imp 2563 8
all 2564
imp 2565 8
imp 2566 8
all 2567
imp 2568 8
imp 2569 92
imp 42 1750
all 2571
imp 2572 8
imp 36 2573
imp 2574 8
imp 2575 8
imp 21 2576
imp 2577 8
imp 2578 8
all 2579
imp 2580 8
imp 2581 8
all 2582
imp 2583 8
imp 2584 488
imp 2585 8
imp 2586 8
imp 61 2587
imp 2588 8
imp 2589 8
all 2590
imp 2591 8
imp 2592 8
all 2593
imp 2594 8
imp 564 2595
all 2596
imp 2597 8
imp 560 2598
imp 2599 8
imp 2600 8
imp 21 2601
imp 2602 8
imp 2603 8
all 2604
imp 2605 8
imp 2606 8
all 2607
imp 2608 8
imp 2609 92
all 2610
* 751 333
s 2612
= 38 2613
imp 2614 8
all 2615
imp 2616 8
* 2 2613
+ 2618 4
= 101 2619
imp 2620 8
all 2621
imp 2622 8
imp 2623 8
imp 2617 2624
imp 2625 8
imp 2626 457
imp 2627 8
imp 2628 8
imp 750 2629
imp 2630 8
imp 2631 8
all 2632
imp 2633 8
imp 2634 8
all 2635
imp 2636 8
imp 2637 488
imp 2638 8
imp 2639 8
imp 61 2640
imp 2641 8
imp 2642 8
all 2643
imp 2644 8
imp 2645 8
all 2646
imp 2647 8
imp 42 2648
all 2649
imp 2650 8
imp 36 2651
imp 2652 8
imp 2653 8
imp 21 2654
imp 2655 8
imp 2656 8
all 2657
imp 2658 8
imp 2659 8
all 2660
imp 2661 8
imp 2662 488
imp 2663 8
imp 2664 8
imp 61 2665
imp 2666 8
imp 2667 8
all 2668
imp 2669 8
imp 2670 8
all 2671
imp 2672 8
imp 564 2673
all 2674
imp 2675 8
imp 560 2676
imp 2677 8
imp 2678 8
imp 21 2679
imp 2680 8
imp 2681 8
all 2682
imp 2683 8
imp 2684 8
all 2685
imp 2686 8
imp 2687 92
all 2688
all 2689
= 884 759
imp 2691 8
all 2692
imp 2693 8
imp 2694 8
imp 757 2695
imp 2696 8
imp 2697 457
imp 2698 8
imp 2699 8
imp 750 2700
imp 2701 8
imp 2702 8
all 2703
imp 2704 8
imp 2705 8
all 2706
imp 2707 8
imp 2708 488
imp 2709 8
imp 2710 8
imp 61 2711
imp 2712 8
imp 2713 8
all 2714
imp 2715 8
imp 2716 8
all 2717
imp 2718 8
imp 42 2719
all 2720
imp 2721 8
imp 36 2722
imp 2723 8
imp 2724 8
imp 21 2725
imp 2726 8
imp 2727 8
all 2728
imp 2729 8
imp 2730 8
all 2731
imp 2732 8
imp 2733 488
imp 2734 8
imp 2735 8
imp 61 2736
imp 2737 8
imp 2738 8
all 2739
imp 2740 8
imp 2741 8
all 2742
imp 2743 8
imp 564 2744
all 2745
imp 2746 8
imp 560 2747
imp 2748 8
imp 2749 8
imp 21 2750
imp 2751 8
imp 2752 8
all 2753
imp 2754 8
imp 2755 8
all 2756
imp 2757 8
imp 2758 92
all 2759
all 2760
all 2761
hyp
mp 833 2763 2763
spec 832 52 2764
spec 2762 45 2765
spec 2690 22 2766
spec 2611 12 2767
spec 2570 2 2768
mp 2524 2769 2763
refl 2
law 2771
subst 2530 2 0 2770 2772
imp 42 2209
all 2774
imp 2775 8
imp 36 2776
imp 2777 8
imp 2778 8
imp 21 2779
imp 2780 8
imp 2781 8
all 2782
imp 2783 8
imp 2784 8
all 2785
imp 2786 8
imp 2787 92
imp 83 1186
all 2789
imp 2790 8
imp 78 2791
imp 2792 8
imp 2793 8
imp 21 2794
imp 2795 8
imp 2796 8
all 2797
imp 2798 8
imp 2799 8
all 2800
imp 2801 8
imp 2802 488
imp 2803 8
imp 2804 8
imp 61 2805
imp 2806 8
imp 2807 8
all 2808
imp 2809 8
imp 2810 8
all 2811
imp 2812 8
imp 42 2813
all 2814
imp 2815 8
imp 36 2816
imp 2817 8
imp 2818 8
imp 21 2819
imp 2820 8
imp 2821 8
all 2822
imp 2823 8
imp 2824 8
all 2825
imp 2826 8
imp 2827 92
all 2828
* 160 333
s 2830
= 38 2831
imp 2832 8
all 2833
imp 2834 8
* 2 2831
+ 2836 4
= 101 2837
imp 2838 8
all 2839
imp 2840 8
imp 2841 8
imp 2835 2842
imp 2843 8
imp 2844 457
imp 2845 8
imp 2846 8
imp 439 2847
imp 2848 8
imp 2849 8
all 2850
imp 2851 8
imp 2852 8
all 2853
imp 2854 8
imp 2855 488
imp 2856 8
imp 2857 8
imp 61 2858
imp 2859 8
imp 2860 8
all 2861
imp 2862 8
imp 2863 8
all 2864
imp 2865 8
imp 83 2866
all 2867
imp 2868 8
imp 78 2869
imp 2870 8
imp 2871 8
imp 21 2872
imp 2873 8
imp 2874 8
all 2875
imp 2876 8
imp 2877 8
all 2878
imp 2879 8
imp 2880 488
imp 2881 8
imp 2882 8
imp 61 2883
imp 2884 8
imp 2885 8
all 2886
imp 2887 8
imp 2888 8
all 2889
imp 2890 8
imp 42 2891
all 2892
imp 2893 8
imp 36 2894
imp 2895 8
imp 2896 8
imp 21 2897
imp 2898 8
imp 2899 8
all 2900
imp 2901 8
imp 2902 8
all 2903
imp 2904 8
imp 2905 92
all 2906
all 2907
= 884 448
imp 2909 8
all 2910
imp 2911 8
imp 2912 8
imp 445 2913
imp 2914 8
imp 2915 457
imp 2916 8
imp 2917 8
imp 439 2918
imp 2919 8
imp 2920 8
all 2921
imp 2922 8
imp 2923 8
all 2924
imp 2925 8
imp 2926 488
imp 2927 8
imp 2928 8
imp 61 2929
imp 2930 8
imp 2931 8
all 2932
imp 2933 8
imp 2934 8
all 2935
imp 2936 8
imp 83 2937
all 2938
imp 2939 8
imp 78 2940
imp 2941 8
imp 2942 8
imp 21 2943
imp 2944 8
imp 2945 8
all 2946
imp 2947 8
imp 2948 8
all 2949
imp 2950 8
imp 2951 488
imp 2952 8
imp 2953 8
imp 61 2954
imp 2955 8
imp 2956 8
all 2957
imp 2958 8
imp 2959 8
all 2960
imp 2961 8
imp 42 2962
all 2963
imp 2964 8
imp 36 2965
imp 2966 8
imp 2967 8
imp 21 2968
imp 2969 8
imp 2970 8
all 2971
imp 2972 8
imp 2973 8
all 2974
imp 2975 8
imp 2976 92
all 2977
all 2978
all 2979
mp 544 2763 2763
spec 543 52 2981
spec 2980 45 2982
spec 2908 22 2983
spec 2829 12 2984
spec 2788 4 2985
mp 2473 2986 2763
subst 302 0 2 2773 2987
intro 2988
intro 2989
gen 2990
gen 2991
mp 2528 2529 2992
= 199 1227
imp 2994 8
all 2995
imp 2996 8
+ 1232 45
= 12 2998
imp 2999 8
all 3000
imp 3001 8
imp 3002 8
imp 2997 3003
imp 3004 8
= 24 377
imp 3006 8
all 3007
imp 3008 8
+ 382 22
= 12 3010
imp 3011 8
all 3012
imp 3013 8
imp 3014 8
imp 3009 3015
imp 3016 8
= 38 585
imp 3018 8
all 3019
imp 3020 8
+ 1266 2
= 3022 87
imp 3023 8
all 3024
imp 3025 8
imp 3026 92
= 94 884
imp 3028 8
all 3029
imp 3030 8
= 100 894
v n30
= 44 3033
imp 3034 8
all 3035
imp 3036 8
imp 3037 156
all 3038
all 3039
s 2078
* 3041 4
s 3042
= 161 3043
imp 3044 8
all 3045
imp 3046 8
* 2 3043
+ 3048 52
= 12 3049
imp 3050 8
all 3051
imp 3052 8
imp 3053 8
imp 3047 3054
imp 3055 8
imp 3056 8
imp 3040 3057
imp 3058 8
imp 3059 8
imp 116 3060
imp 3061 8
imp 3062 8
all 3063
imp 3064 8
imp 3065 8
all 3066
imp 3067 8
imp 3068 275
imp 3069 8
imp 3070 8
imp 3032 3071
imp 3072 8
imp 3073 8
all 3074
imp 3075 8
imp 3076 8
all 3077
imp 3078 8
imp 3079 8
all 3080
imp 3081 8
imp 3082 8
all 3083
imp 3084 8
imp 3031 3085
imp 3086 8
imp 3027 3087
imp 3088 8
imp 3089 310
imp 3090 8
imp 3091 8
all 3092
imp 3093 8
imp 3094 431
imp 3095 8
imp 3096 8
all 3097
imp 3098 8
imp 3099 8
all 3100
imp 3101 8
imp 3102 2847
imp 3103 8
imp 3104 8
all 3105
imp 3106 8
imp 3107 8
all 3108
imp 3109 8
imp 3110 488
imp 3111 8
imp 3112 8
imp 61 3113
imp 3114 8
imp 3115 8
all 3116
imp 3117 8
imp 3118 8
all 3119
imp 3120 8
imp 3021 3121
all 3122
imp 3123 8
imp 3017 3124
imp 3125 8
imp 3126 8
imp 21 3127
imp 3128 8
imp 3129 8
all 3130
imp 3131 8
imp 3132 8
all 3133
imp 3134 8
imp 3135 488
imp 3136 8
imp 3137 8
imp 61 3138
imp 3139 8
imp 3140 8
all 3141
imp 3142 8
imp 3143 8
all 3144
imp 3145 8
imp 1244 3146
all 3147
imp 3148 8
imp 3005 3149
imp 3150 8
imp 3151 8
imp 21 3152
imp 3153 8
imp 3154 8
all 3155
imp 3156 8
imp 3157 8
all 3158
imp 3159 8
s 229
* 3161 4
s 3162
= 24 3163
imp 3164 8
all 3165
imp 3166 8
* 2 3163
+ 3168 22
= 12 3169
imp 3170 8
all 3171
imp 3172 8
imp 3173 8
imp 3167 3174
imp 3175 8
= 38 62
imp 3177 8
all 3178
imp 3179 8
s 446
+ 3181 2
= 3182 331
imp 3183 8
all 3184
imp 3185 8
imp 3186 92
= 1834 446
imp 3188 8
all 3189
imp 3190 8
= 1839 333
= 44 894
imp 3193 8
all 3194
imp 3195 8
imp 3196 156
all 3197
all 3198
s 1841
* 3200 4
s 3201
= 161 3202
imp 3203 8
all 3204
imp 3205 8
* 2 3202
+ 3207 52
= 12 3208
imp 3209 8
all 3210
imp 3211 8
imp 3212 8
imp 3206 3213
imp 3214 8
imp 3215 8
imp 3199 3216
imp 3217 8
imp 3218 8
imp 116 3219
imp 3220 8
imp 3221 8
all 3222
imp 3223 8
imp 3224 8
all 3225
imp 3226 8
imp 3227 1878
imp 3228 8
imp 3229 8
imp 3192 3230
imp 3231 8
imp 3232 8
all 3233
imp 3234 8
imp 3235 8
all 3236
imp 3237 8
imp 3238 8
all 3239
imp 3240 8
imp 3241 8
all 3242
imp 3243 8
imp 3191 3244
imp 3245 8
imp 3187 3246
imp 3247 8
imp 3248 1910
imp 3249 8
imp 3250 8
all 3251
imp 3252 8
imp 3253 1974
imp 3254 8
imp 3255 8
all 3256
imp 3257 8
imp 3258 8
all 3259
imp 3260 8
* 160 331
s 3262
= 38 3263
imp 3264 8
all 3265
imp 3266 8
* 2 3263
+ 3268 4
= 99 3269
imp 3270 8
all 3271
imp 3272 8
imp 3273 8
imp 3267 3274
imp 3275 8
imp 3276 457
imp 3277 8
imp 3278 8
imp 3261 3279
imp 3280 8
imp 3281 8
all 3282
imp 3283 8
imp 3284 8
all 3285
imp 3286 8
imp 3287 488
imp 3288 8
imp 3289 8
imp 61 3290
imp 3291 8
imp 3292 8
all 3293
imp 3294 8
imp 3295 8
all 3296
imp 3297 8
imp 3180 3298
all 3299
imp 3300 8
imp 3176 3301
imp 3302 8
imp 3303 8
imp 21 3304
imp 3305 8
imp 3306 8
all 3307
imp 3308 8
imp 3309 8
all 3310
imp 3311 8
= 22 1487
imp 3313 8
imp 3312 3314
imp 3315 8
imp 3316 8
imp 3160 3317
imp 3318 8
imp 3319 8
all 3320
imp 3321 8
imp 3322 8
all 3323
s 238
* 3325 4
s 3326
= 24 3327
imp 3328 8
all 3329
imp 3330 8
* 2 3327
+ 3332 22
= 12 3333
imp 3334 8
all 3335
imp 3336 8
imp 3337 8
imp 3331 3338
imp 3339 8
= 38 654
imp 3341 8
all 3342
imp 3343 8
imp 3344 1211
all 3345
imp 3346 8
imp 3340 3347
imp 3348 8
imp 3349 8
imp 21 3350
imp 3351 8
imp 3352 8
all 3353
imp 3354 8
imp 3355 8
all 3356
imp 3357 8
= 199 3163
imp 3359 8
all 3360
imp 3361 8
+ 3168 45
= 12 3363
imp 3364 8
all 3365
imp 3366 8
imp 3367 8
imp 3362 3368
imp 3369 8
= 24 588
imp 3371 8
all 3372
imp 3373 8
+ 593 22
= 12 3375
imp 3376 8
all 3377
imp 3378 8
imp 3379 8
imp 3374 3380
imp 3381 8
= 38 331
imp 3383 8
all 3384
imp 3385 8
+ 3200 2
= 3387 87
imp 3388 8
all 3389
imp 3390 8
imp 3391 92
= 94 1841
imp 3393 8
all 3394
imp 3395 8
= 100 117
v n31
= 44 3398
imp 3399 8
all 3400
imp 3401 8
imp 3402 156
all 3403
all 3404
s 1080
* 3406 4
s 3407
= 161 3408
imp 3409 8
all 3410
imp 3411 8
* 2 3408
+ 3413 52
= 12 3414
imp 3415 8
all 3416
imp 3417 8
imp 3418 8
imp 3412 3419
imp 3420 8
imp 3421 8
imp 3405 3422
imp 3423 8
imp 3424 8
imp 116 3425
imp 3426 8
imp 3427 8
all 3428
imp 3429 8
imp 3430 8
all 3431
imp 3432 8
imp 3433 275
imp 3434 8
imp 3435 8
imp 3397 3436
imp 3437 8
imp 3438 8
all 3439
imp 3440 8
imp 3441 8
all 3442
imp 3443 8
imp 3444 8
all 3445
imp 3446 8
imp 3447 8
all 3448
imp 3449 8
imp 3396 3450
imp 3451 8
imp 3392 3452
imp 3453 8
imp 3454 310
imp 3455 8
imp 3456 8
all 3457
imp 3458 8
imp 3459 431
imp 3460 8
imp 3461 8
all 3462
imp 3463 8
imp 3464 8
all 3465
imp 3466 8
* 160 101
s 3468
= 38 3469
imp 3470 8
all 3471
imp 3472 8
* 2 3469
+ 3474 4
= 884 3475
imp 3476 8
all 3477
imp 3478 8
imp 3479 8
imp 3473 3480
imp 3481 8
imp 3482 457
imp 3483 8
imp 3484 8
imp 3467 3485
imp 3486 8
imp 3487 8
all 3488
imp 3489 8
imp 3490 8
all 3491
imp 3492 8
imp 3493 488
imp 3494 8
imp 3495 8
imp 61 3496
imp 3497 8
imp 3498 8
all 3499
imp 3500 8
imp 3501 8
all 3502
imp 3503 8
imp 3386 3504
all 3505
imp 3506 8
imp 3382 3507
imp 3508 8
imp 3509 8
imp 21 3510
imp 3511 8
imp 3512 8
all 3513
imp 3514 8
imp 3515 8
all 3516
imp 3517 8
imp 3518 488
imp 3519 8
imp 3520 8
imp 61 3521
imp 3522 8
imp 3523 8
all 3524
imp 3525 8
imp 3526 8
all 3527
imp 3528 8
imp 3180 3529
all 3530
imp 3531 8
imp 3370 3532
imp 3533 8
imp 3534 8
imp 21 3535
imp 3536 8
imp 3537 8
all 3538
imp 3539 8
imp 3540 8
all 3541
imp 3542 8
= 86 99
imp 3544 8
all 3545
imp 3546 8
imp 3547 92
+ 99 2
= 3549 84
imp 3550 8
all 3551
imp 3552 8
+ 200 22
= 3554 101
= 199 1268
imp 3556 8
all 3557
imp 3558 8
+ 1273 45
= 12 3560
imp 3561 8
all 3562
imp 3563 8
imp 3564 8
imp 3559 3565
imp 3566 8
imp 3567 8
imp 1265 3568
imp 3569 8
imp 3570 8
imp 116 3571
imp 3572 8
imp 3573 8
all 3574
imp 3575 8
imp 3576 8
all 3577
imp 3578 8
imp 3579 272
imp 3580 8
imp 3581 8
imp 190 3582
imp 3583 8
imp 3584 8
imp 3555 3585
imp 3586 8
imp 3587 8
all 3588
imp 3589 8
imp 3590 8
all 3591
imp 3592 8
imp 3593 8
all 3594
imp 3595 8
imp 3596 8
all 3597
imp 3598 8
imp 3553 3599
imp 3600 8
imp 3548 3601
imp 3602 8
= 99 297
imp 3604 8
all 3605
imp 3606 8
imp 3607 302
imp 3607 8
imp 3609 305
imp 3610 8
imp 3608 3611
imp 3612 8
imp 3613 8
imp 3603 3614
imp 3615 8
imp 3616 8
all 3617
imp 3618 8
s 331
+ 3620 2
= 3621 319
imp 3622 8
all 3623
imp 3624 8
imp 3625 92
= 325 331
imp 3627 8
all 3628
imp 3629 8
= 330 84
= 161 1850
imp 3632 8
all 3633
imp 3634 8
+ 1855 52
= 12 3636
imp 3637 8
all 3638
imp 3639 8
imp 3640 8
imp 3635 3641
imp 3642 8
imp 3643 8
imp 1848 3644
imp 3645 8
imp 3646 8
imp 116 3647
imp 3648 8
imp 3649 8
all 3650
imp 3651 8
imp 3652 8
all 3653
imp 3654 8
imp 3655 405
imp 3656 8
imp 3657 8
imp 3631 3658
imp 3659 8
imp 3660 8
all 3661
imp 3662 8
imp 3663 8
all 3664
imp 3665 8
imp 3666 8
all 3667
imp 3668 8
imp 3669 8
all 3670
imp 3671 8
imp 3630 3672
imp 3673 8
imp 3626 3674
imp 3675 8
imp 3676 428
imp 3677 8
imp 3678 8
imp 3619 3679
imp 3680 8
imp 3681 8
all 3682
imp 3683 8
imp 3684 8
all 3685
imp 3686 8
imp 3687 460
imp 3688 8
imp 3689 8
all 3690
imp 3691 8
imp 3692 8
all 3693
imp 3694 8
imp 3695 488
imp 3696 8
imp 3697 8
imp 61 3698
imp 3699 8
imp 3700 8
all 3701
imp 3702 8
imp 3703 8
all 3704
imp 3705 8
imp 83 3706
all 3707
imp 3708 8
imp 78 3709
imp 3710 8
imp 3711 8
imp 21 3712
imp 3713 8
imp 3714 8
all 3715
imp 3716 8
imp 3717 8
all 3718
imp 3719 8
imp 3720 1489
imp 3721 8
imp 3722 8
imp 3543 3723
imp 3724 8
imp 3725 8
all 3726
imp 3727 8
imp 3728 8
all 3729
imp 3730 8
imp 3358 3731
imp 854 3146
all 3733
imp 3734 8
imp 850 3735
imp 3736 8
imp 3737 8
imp 21 3738
imp 3739 8
imp 3740 8
all 3741
imp 3742 8
imp 3743 8
all 3744
imp 3745 8
* 3620 4
s 3747
= 24 3748
imp 3749 8
all 3750
imp 3751 8
* 2 3748
+ 3753 22
= 12 3754
imp 3755 8
all 3756
imp 3757 8
imp 3758 8
imp 3752 3759
imp 3760 8
= 38 99
imp 3762 8
all 3763
imp 3764 8
+ 163 2
= 3766 87
imp 3767 8
all 3768
imp 3769 8
imp 3770 92
= 94 162
imp 3772 8
all 3773
imp 3774 8
= 100 886
v n32
= 44 3777
imp 3778 8
all 3779
imp 3780 8
imp 3781 156
all 3782
all 3783
s 3033
* 3785 4
s 3786
= 161 3787
imp 3788 8
all 3789
imp 3790 8
* 2 3787
+ 3792 52
= 12 3793
imp 3794 8
all 3795
imp 3796 8
imp 3797 8
imp 3791 3798
imp 3799 8
imp 3800 8
imp 3784 3801
imp 3802 8
imp 3803 8
imp 116 3804
imp 3805 8
imp 3806 8
all 3807
imp 3808 8
imp 3809 8
all 3810
imp 3811 8
imp 3812 275
imp 3813 8
imp 3814 8
imp 3776 3815
imp 3816 8
imp 3817 8
all 3818
imp 3819 8
imp 3820 8
all 3821
imp 3822 8
imp 3823 8
all 3824
imp 3825 8
imp 3826 8
all 3827
imp 3828 8
imp 3775 3829
imp 3830 8
imp 3771 3831
imp 3832 8
imp 3833 310
imp 3834 8
imp 3835 8
all 3836
imp 3837 8
imp 3838 431
imp 3839 8
imp 3840 8
all 3841
imp 3842 8
imp 3843 8
all 3844
imp 3845 8
* 160 884
s 3847
= 38 3848
imp 3849 8
all 3850
imp 3851 8
* 2 3848
+ 3853 4
= 1841 3854
imp 3855 8
all 3856
imp 3857 8
imp 3858 8
imp 3852 3859
imp 3860 8
imp 3861 457
imp 3862 8
imp 3863 8
imp 3846 3864
imp 3865 8
imp 3866 8
all 3867
imp 3868 8
imp 3869 8
all 3870
imp 3871 8
imp 3872 488
imp 3873 8
imp 3874 8
imp 61 3875
imp 3876 8
imp 3877 8
all 3878
imp 3879 8
imp 3880 8
all 3881
imp 3882 8
imp 3765 3883
all 3884
imp 3885 8
imp 3761 3886
imp 3887 8
imp 3888 8
imp 21 3889
imp 3890 8
imp 3891 8
all 3892
imp 3893 8
imp 3894 8
all 3895
imp 3896 8
imp 3897 488
imp 3898 8
imp 3899 8
imp 61 3900
imp 3901 8
imp 3902 8
all 3903
imp 3904 8
imp 3905 8
all 3906
imp 3907 8
imp 1048 3908
all 3909
imp 3910 8
imp 1044 3911
imp 3912 8
imp 3913 8
imp 21 3914
imp 3915 8
imp 3916 8
all 3917
imp 3918 8
imp 3919 8
all 3920
imp 3921 8
= 874 585
imp 3923 8
all 3924
imp 3925 8
imp 3926 92
= 1252 200
imp 3928 8
all 3929
imp 3930 8
= 1257 884
imp 922 1331
imp 3933 8
imp 3934 8
imp 3932 3935
imp 3936 8
imp 3937 8
all 3938
imp 3939 8
imp 3940 8
all 3941
imp 3942 8
imp 3943 8
all 3944
imp 3945 8
imp 3946 8
all 3947
imp 3948 8
imp 3931 3949
imp 3950 8
imp 3927 3951
imp 3952 8
imp 3953 1363
imp 3954 8
imp 3955 8
all 3956
imp 3957 8
imp 3958 1427
imp 3959 8
imp 3960 8
all 3961
imp 3962 8
imp 3963 8
all 3964
imp 3965 8
imp 3966 974
imp 3967 8
imp 3968 8
all 3969
imp 3970 8
imp 3971 8
all 3972
imp 3973 8
imp 3974 488
imp 3975 8
imp 3976 8
imp 61 3977
imp 3978 8
imp 3979 8
all 3980
imp 3981 8
imp 3982 8
all 3983
imp 3984 8
imp 873 3985
all 3986
imp 3987 8
imp 869 3988
imp 3989 8
imp 3990 8
imp 21 3991
imp 3992 8
imp 3993 8
all 3994
imp 3995 8
imp 3996 8
all 3997
imp 3998 8
imp 3999 1489
imp 4000 8
imp 4001 8
imp 3922 4002
imp 4003 8
imp 4004 8
all 4005
imp 4006 8
imp 4007 8
all 4008
imp 4009 8
imp 3746 4010
all 4011
imp 873 3504
all 4013
imp 4014 8
imp 869 4015
imp 4016 8
imp 4017 8
imp 21 4018
imp 4019 8
imp 4020 8
all 4021
imp 4022 8
imp 4023 8
all 4024
imp 4025 8
imp 4026 488
imp 4027 8
imp 4028 8
imp 61 4029
imp 4030 8
imp 4031 8
all 4032
imp 4033 8
imp 4034 8
all 4035
imp 4036 8
imp 854 4037
all 4038
imp 4039 8
imp 850 4040
imp 4041 8
imp 4042 8
imp 21 4043
imp 4044 8
imp 4045 8
all 4046
imp 4047 8
imp 4048 8
all 4049
imp 4050 8
+ 895 2
= 4052 87
imp 4053 8
all 4054
imp 4055 8
imp 4056 92
= 94 894
imp 4058 8
all 4059
imp 4060 8
= 100 2078
v n33
= 44 4063
imp 4064 8
all 4065
imp 4066 8
imp 4067 156
all 4068
all 4069
s 3398
* 4071 4
s 4072
= 161 4073
imp 4074 8
all 4075
imp 4076 8
* 2 4073
+ 4078 52
= 12 4079
imp 4080 8
all 4081
imp 4082 8
imp 4083 8
imp 4077 4084
imp 4085 8
imp 4086 8
imp 4070 4087
imp 4088 8
imp 4089 8
imp 116 4090
imp 4091 8
imp 4092 8
all 4093
imp 4094 8
imp 4095 8
all 4096
imp 4097 8
imp 4098 275
imp 4099 8
imp 4100 8
imp 4062 4101
imp 4102 8
imp 4103 8
all 4104
imp 4105 8
imp 4106 8
all 4107
imp 4108 8
imp 4109 8
all 4110
imp 4111 8
imp 4112 8
all 4113
imp 4114 8
imp 4061 4115
imp 4116 8
imp 4057 4117
imp 4118 8
imp 4119 310
imp 4120 8
imp 4121 8
all 4122
imp 4123 8
imp 4124 431
imp 4125 8
imp 4126 8
all 4127
imp 4128 8
imp 4129 8
all 4130
imp 4131 8
* 160 1841
s 4133
= 38 4134
imp 4135 8
all 4136
imp 4137 8
* 2 4134
+ 4139 4
= 162 4140
imp 4141 8
all 4142
imp 4143 8
imp 4144 8
imp 4138 4145
imp 4146 8
imp 4147 457
imp 4148 8
imp 4149 8
imp 4132 4150
imp 4151 8
imp 4152 8
all 4153
imp 4154 8
imp 4155 8
all 4156
imp 4157 8
imp 4158 488
imp 4159 8
imp 4160 8
imp 61 4161
imp 4162 8
imp 4163 8
all 4164
imp 4165 8
imp 4166 8
all 4167
imp 4168 8
imp 1067 4169
all 4170
imp 4171 8
imp 1063 4172
imp 4173 8
imp 4174 8
imp 21 4175
imp 4176 8
imp 4177 8
all 4178
imp 4179 8
imp 4180 8
all 4181
imp 4182 8
imp 4183 488
imp 4184 8
imp 4185 8
imp 61 4186
imp 4187 8
imp 4188 8
all 4189
imp 4190 8
imp 4191 8
all 4192
imp 4193 8
imp 1048 4194
all 4195
imp 4196 8
imp 1044 4197
imp 4198 8
imp 4199 8
imp 21 4200
imp 4201 8
imp 4202 8
all 4203
imp 4204 8
imp 4205 8
all 4206
imp 4207 8
= 2067 585
imp 4209 8
all 4210
imp 4211 8
imp 4212 92
= 1252 333
imp 4214 8
all 4215
imp 4216 8
= 1257 1841
imp 2113 1331
imp 4219 8
imp 4220 8
imp 4218 4221
imp 4222 8
imp 4223 8
all 4224
imp 4225 8
imp 4226 8
all 4227
imp 4228 8
imp 4229 8
all 4230
imp 4231 8
imp 4232 8
all 4233
imp 4234 8
imp 4217 4235
imp 4236 8
imp 4213 4237
imp 4238 8
imp 4239 1363
imp 4240 8
imp 4241 8
all 4242
imp 4243 8
imp 4244 1427
imp 4245 8
imp 4246 8
all 4247
imp 4248 8
imp 4249 8
all 4250
imp 4251 8
imp 4252 2165
imp 4253 8
imp 4254 8
all 4255
imp 4256 8
imp 4257 8
all 4258
imp 4259 8
imp 4260 488
imp 4261 8
imp 4262 8
imp 61 4263
imp 4264 8
imp 4265 8
all 4266
imp 4267 8
imp 4268 8
all 4269
imp 4270 8
imp 1244 4271
all 4272
imp 4273 8
imp 1240 4274
imp 4275 8
imp 4276 8
imp 21 4277
imp 4278 8
imp 4279 8
all 4280
imp 4281 8
imp 4282 8
all 4283
imp 4284 8
imp 4285 1489
imp 4286 8
imp 4287 8
imp 4208 4288
imp 4289 8
imp 4290 8
all 4291
imp 4292 8
imp 4293 8
all 4294
imp 4295 8
imp 4051 4296
all 4297
all 4298
imp 956 3864
imp 4300 8
imp 4301 8
all 4302
imp 4303 8
imp 4304 8
all 4305
imp 4306 8
imp 4307 488
imp 4308 8
imp 4309 8
imp 61 4310
imp 4311 8
imp 4312 8
all 4313
imp 4314 8
imp 4315 8
all 4316
imp 4317 8
imp 873 4318
all 4319
imp 4320 8
imp 869 4321
imp 4322 8
imp 4323 8
imp 21 4324
imp 4325 8
imp 4326 8
all 4327
imp 4328 8
imp 4329 8
all 4330
imp 4331 8
imp 4332 488
imp 4333 8
imp 4334 8
imp 61 4335
imp 4336 8
imp 4337 8
all 4338
imp 4339 8
imp 4340 8
all 4341
imp 4342 8
imp 854 4343
all 4344
imp 4345 8
imp 850 4346
imp 4347 8
imp 4348 8
imp 21 4349
imp 4350 8
imp 4351 8
all 4352
imp 4353 8
imp 4354 8
all 4355
imp 4356 8
* 160 162
s 4358
= 38 4359
imp 4360 8
all 4361
imp 4362 8
* 2 4359
+ 4364 4
= 894 4365
imp 4366 8
all 4367
imp 4368 8
imp 4369 8
imp 4363 4370
imp 4371 8
imp 4372 457
imp 4373 8
imp 4374 8
imp 1149 4375
imp 4376 8
imp 4377 8
all 4378
imp 4379 8
imp 4380 8
all 4381
imp 4382 8
imp 4383 488
imp 4384 8
imp 4385 8
imp 61 4386
imp 4387 8
imp 4388 8
all 4389
imp 4390 8
imp 4391 8
all 4392
imp 4393 8
imp 1067 4394
all 4395
imp 4396 8
imp 1063 4397
imp 4398 8
imp 4399 8
imp 21 4400
imp 4401 8
imp 4402 8
all 4403
imp 4404 8
imp 4405 8
all 4406
imp 4407 8
imp 4408 488
imp 4409 8
imp 4410 8
imp 61 4411
imp 4412 8
imp 4413 8
all 4414
imp 4415 8
imp 4416 8
all 4417
imp 4418 8
imp 1048 4419
all 4420
imp 4421 8
imp 1044 4422
imp 4423 8
imp 4424 8
imp 21 4425
imp 4426 8
imp 4427 8
all 4428
imp 4429 8
imp 4430 8
all 4431
imp 4432 8
imp 1435 1167
imp 4434 8
imp 4435 8
all 4436
imp 4437 8
imp 4438 8
all 4439
imp 4440 8
imp 4441 488
imp 4442 8
imp 4443 8
imp 61 4444
imp 4445 8
imp 4446 8
all 4447
imp 4448 8
imp 4449 8
all 4450
imp 4451 8
imp 1244 4452
all 4453
imp 4454 8
imp 1240 4455
imp 4456 8
imp 4457 8
imp 21 4458
imp 4459 8
imp 4460 8
all 4461
imp 4462 8
imp 4463 8
all 4464
imp 4465 8
imp 4466 1489
imp 4467 8
imp 4468 8
imp 4433 4469
imp 4470 8
imp 4471 8
all 4472
imp 4473 8
imp 4474 8
all 4475
imp 4476 8
imp 4357 4477
all 4478
all 4479
all 4480
= 162 964
imp 4482 8
all 4483
imp 4484 8
imp 4485 8
imp 962 4486
imp 4487 8
imp 4488 457
imp 4489 8
imp 4490 8
imp 956 4491
imp 4492 8
imp 4493 8
all 4494
imp 4495 8
imp 4496 8
all 4497
imp 4498 8
imp 4499 488
imp 4500 8
imp 4501 8
imp 61 4502
imp 4503 8
imp 4504 8
all 4505
imp 4506 8
imp 4507 8
all 4508
imp 4509 8
imp 873 4510
all 4511
imp 4512 8
imp 869 4513
imp 4514 8
imp 4515 8
imp 21 4516
imp 4517 8
imp 4518 8
all 4519
imp 4520 8
imp 4521 8
all 4522
imp 4523 8
imp 4524 488
imp 4525 8
imp 4526 8
imp 61 4527
imp 4528 8
imp 4529 8
all 4530
imp 4531 8
imp 4532 8
all 4533
imp 4534 8
imp 854 4535
all 4536
imp 4537 8
imp 850 4538
imp 4539 8
imp 4540 8
imp 21 4541
imp 4542 8
imp 4543 8
all 4544
imp 4545 8
imp 4546 8
all 4547
imp 4548 8
= 117 1157
imp 4550 8
all 4551
imp 4552 8
imp 4553 8
imp 1155 4554
imp 4555 8
imp 4556 457
imp 4557 8
imp 4558 8
imp 1149 4559
imp 4560 8
imp 4561 8
all 4562
imp 4563 8
imp 4564 8
all 4565
imp 4566 8
imp 4567 488
imp 4568 8
imp 4569 8
imp 61 4570
imp 4571 8
imp 4572 8
all 4573
imp 4574 8
imp 4575 8
all 4576
imp 4577 8
imp 1067 4578
all 4579
imp 4580 8
imp 1063 4581
imp 4582 8
imp 4583 8
imp 21 4584
imp 4585 8
imp 4586 8
all 4587
imp 4588 8
imp 4589 8
all 4590
imp 4591 8
imp 4592 488
imp 4593 8
imp 4594 8
imp 61 4595
imp 4596 8
imp 4597 8
all 4598
imp 4599 8
imp 4600 8
all 4601
imp 4602 8
imp 1048 4603
all 4604
imp 4605 8
imp 1044 4606
imp 4607 8
imp 4608 8
imp 21 4609
imp 4610 8
imp 4611 8
all 4612
imp 4613 8
imp 4614 8
all 4615
imp 4616 8
= 101 1443
imp 4618 8
all 4619
imp 4620 8
imp 4621 8
imp 1441 4622
imp 4623 8
imp 4624 457
imp 4625 8
imp 4626 8
imp 1435 4627
imp 4628 8
imp 4629 8
all 4630
imp 4631 8
imp 4632 8
all 4633
imp 4634 8
imp 4635 488
imp 4636 8
imp 4637 8
imp 61 4638
imp 4639 8
imp 4640 8
all 4641
imp 4642 8
imp 4643 8
all 4644
imp 4645 8
imp 1244 4646
all 4647
imp 4648 8
imp 1240 4649
imp 4650 8
imp 4651 8
imp 21 4652
imp 4653 8
imp 4654 8
all 4655
imp 4656 8
imp 4657 8
all 4658
imp 4659 8
imp 4660 1489
imp 4661 8
imp 4662 8
imp 4617 4663
imp 4664 8
imp 4665 8
all 4666
imp 4667 8
imp 4668 8
all 4669
imp 4670 8
imp 4549 4671
all 4672
all 4673
all 4674
all 4675
mp 1507 2763 2763
spec 1506 237 4677
spec 4676 52 4678
spec 4481 45 4679
spec 4299 22 4680
spec 4012 12 4681
spec 3732 4 4682
mp 2382 4683 2763
= 12 4
= 22 12
= 3387 229
imp 4687 8
all 4688
imp 4689 8
imp 4690 92
= 570 1841
imp 4692 8
all 4693
imp 4694 8
= 576 117
imp 3433 616
imp 4697 8
imp 4698 8
imp 4696 4699
imp 4700 8
imp 4701 8
all 4702
imp 4703 8
imp 4704 8
all 4705
imp 4706 8
imp 4707 8
all 4708
imp 4709 8
imp 4710 8
all 4711
imp 4712 8
imp 4695 4713
imp 4714 8
imp 4691 4715
imp 4716 8
imp 4717 648
imp 4718 8
imp 4719 8
all 4720
imp 4721 8
imp 4722 742
imp 4723 8
imp 4724 8
all 4725
imp 4726 8
imp 4727 8
all 4728
imp 4729 8
* 751 101
s 4731
= 38 4732
imp 4733 8
all 4734
imp 4735 8
* 2 4732
+ 4737 4
= 884 4738
imp 4739 8
all 4740
imp 4741 8
imp 4742 8
imp 4736 4743
imp 4744 8
imp 4745 457
imp 4746 8
imp 4747 8
imp 4730 4748
imp 4749 8
imp 4750 8
all 4751
imp 4752 8
imp 4753 8
all 4754
imp 4755 8
imp 4756 488
imp 4757 8
imp 4758 8
imp 61 4759
imp 4760 8
imp 4761 8
all 4762
imp 4763 8
imp 4764 8
all 4765
imp 4766 8
imp 3021 4767
all 4768
imp 4769 8
imp 3017 4770
imp 4771 8
imp 4772 8
imp 21 4773
imp 4774 8
imp 4775 8
all 4776
imp 4777 8
imp 4778 8
all 4779
imp 4780 8
imp 4781 488
imp 4782 8
imp 4783 8
imp 61 4784
imp 4785 8
imp 4786 8
all 4787
imp 4788 8
imp 4789 8
all 4790
imp 4791 8
imp 83 4792
all 4793
imp 4794 8
imp 78 4795
imp 4796 8
imp 4797 8
imp 21 4798
imp 4799 8
imp 4800 8
all 4801
imp 4802 8
imp 4803 8
all 4804
imp 4805 8
imp 4806 8
all 4807
= 3766 229
imp 4809 8
all 4810
imp 4811 8
imp 4812 92
= 570 162
imp 4814 8
all 4815
imp 4816 8
= 576 886
imp 3812 616
imp 4819 8
imp 4820 8
imp 4818 4821
imp 4822 8
imp 4823 8
all 4824
imp 4825 8
imp 4826 8
all 4827
imp 4828 8
imp 4829 8
all 4830
imp 4831 8
imp 4832 8
all 4833
imp 4834 8
imp 4817 4835
imp 4836 8
imp 4813 4837
imp 4838 8
imp 4839 648
imp 4840 8
imp 4841 8
all 4842
imp 4843 8
imp 4844 742
imp 4845 8
imp 4846 8
all 4847
imp 4848 8
imp 4849 8
all 4850
imp 4851 8
* 751 884
s 4853
= 38 4854
imp 4855 8
all 4856
imp 4857 8
* 2 4854
+ 4859 4
= 1841 4860
imp 4861 8
all 4862
imp 4863 8
imp 4864 8
imp 4858 4865
imp 4866 8
imp 4867 457
imp 4868 8
imp 4869 8
imp 4852 4870
imp 4871 8
imp 4872 8
all 4873
imp 4874 8
imp 4875 8
all 4876
imp 4877 8
imp 4878 488
imp 4879 8
imp 4880 8
imp 61 4881
imp 4882 8
imp 4883 8
all 4884
imp 4885 8
imp 4886 8
all 4887
imp 4888 8
imp 3386 4889
all 4890
imp 4891 8
imp 3382 4892
imp 4893 8
imp 4894 8
imp 21 4895
imp 4896 8
imp 4897 8
all 4898
imp 4899 8
imp 4900 8
all 4901
imp 4902 8
imp 4903 488
imp 4904 8
imp 4905 8
imp 61 4906
imp 4907 8
imp 4908 8
all 4909
imp 4910 8
imp 4911 8
all 4912
imp 4913 8
imp 564 4914
all 4915
imp 4916 8
imp 560 4917
imp 4918 8
imp 4919 8
imp 21 4920
imp 4921 8
imp 4922 8
all 4923
imp 4924 8
imp 4925 8
all 4926
imp 4927 8
imp 4928 8
all 4929
imp 4930 8
= 4052 229
imp 4932 8
all 4933
imp 4934 8
imp 4935 92
= 570 894
imp 4937 8
all 4938
imp 4939 8
= 576 2078
imp 4098 616
imp 4942 8
imp 4943 8
imp 4941 4944
imp 4945 8
imp 4946 8
all 4947
imp 4948 8
imp 4949 8
all 4950
imp 4951 8
imp 4952 8
all 4953
imp 4954 8
imp 4955 8
all 4956
imp 4957 8
imp 4940 4958
imp 4959 8
imp 4936 4960
imp 4961 8
imp 4962 648
imp 4963 8
imp 4964 8
all 4965
imp 4966 8
imp 4967 742
imp 4968 8
imp 4969 8
all 4970
imp 4971 8
imp 4972 8
all 4973
imp 4974 8
* 751 1841
s 4976
= 38 4977
imp 4978 8
all 4979
imp 4980 8
* 2 4977
+ 4982 4
= 162 4983
imp 4984 8
all 4985
imp 4986 8
imp 4987 8
imp 4981 4988
imp 4989 8
imp 4990 457
imp 4991 8
imp 4992 8
imp 4975 4993
imp 4994 8
imp 4995 8
all 4996
imp 4997 8
imp 4998 8
all 4999
imp 5000 8
imp 5001 488
imp 5002 8
imp 5003 8
imp 61 5004
imp 5005 8
imp 5006 8
all 5007
imp 5008 8
imp 5009 8
all 5010
imp 5011 8
imp 873 5012
all 5013
imp 5014 8
imp 869 5015
imp 5016 8
imp 5017 8
imp 21 5018
imp 5019 8
imp 5020 8
all 5021
imp 5022 8
imp 5023 8
all 5024
imp 5025 8
imp 5026 488
imp 5027 8
imp 5028 8
imp 61 5029
imp 5030 8
imp 5031 8
all 5032
imp 5033 8
imp 5034 8
all 5035
imp 5036 8
imp 564 5037
all 5038
imp 5039 8
imp 560 5040
imp 5041 8
imp 5042 8
imp 21 5043
imp 5044 8
imp 5045 8
all 5046
imp 5047 8
imp 5048 8
all 5049
imp 5050 8
imp 5051 8
all 5052
imp 5053 8
all 5054
* 751 162
s 5056
= 38 5057
imp 5058 8
all 5059
imp 5060 8
* 2 5057
+ 5062 4
= 894 5063
imp 5064 8
all 5065
imp 5066 8
imp 5067 8
imp 5061 5068
imp 5069 8
imp 5070 457
imp 5071 8
imp 5072 8
imp 1552 5073
imp 5074 8
imp 5075 8
all 5076
imp 5077 8
imp 5078 8
all 5079
imp 5080 8
imp 5081 488
imp 5082 8
imp 5083 8
imp 61 5084
imp 5085 8
imp 5086 8
all 5087
imp 5088 8
imp 5089 8
all 5090
imp 5091 8
imp 873 5092
all 5093
imp 5094 8
imp 869 5095
imp 5096 8
imp 5097 8
imp 21 5098
imp 5099 8
imp 5100 8
all 5101
imp 5102 8
imp 5103 8
all 5104
imp 5105 8
imp 5106 488
imp 5107 8
imp 5108 8
imp 61 5109
imp 5110 8
imp 5111 8
all 5112
imp 5113 8
imp 5114 8
all 5115
imp 5116 8
imp 564 5117
all 5118
imp 5119 8
imp 560 5120
imp 5121 8
imp 5122 8
imp 21 5123
imp 5124 8
imp 5125 8
all 5126
imp 5127 8
imp 5128 8
all 5129
imp 5130 8
imp 5131 8
all 5132
imp 5133 8
all 5134
all 5135
= 117 1560
imp 5137 8
all 5138
imp 5139 8
imp 5140 8
imp 1558 5141
imp 5142 8
imp 5143 457
imp 5144 8
imp 5145 8
imp 1552 5146
imp 5147 8
imp 5148 8
all 5149
imp 5150 8
imp 5151 8
all 5152
imp 5153 8
imp 5154 488
imp 5155 8
imp 5156 8
imp 61 5157
imp 5158 8
imp 5159 8
all 5160
imp 5161 8
imp 5162 8
all 5163
imp 5164 8
imp 873 5165
all 5166
imp 5167 8
imp 869 5168
imp 5169 8
imp 5170 8
imp 21 5171
imp 5172 8
imp 5173 8
all 5174
imp 5175 8
imp 5176 8
all 5177
imp 5178 8
imp 5179 488
imp 5180 8
imp 5181 8
imp 61 5182
imp 5183 8
imp 5184 8
all 5185
imp 5186 8
imp 5187 8
all 5188
imp 5189 8
imp 564 5190
all 5191
imp 5192 8
imp 560 5193
imp 5194 8
imp 5195 8
imp 21 5196
imp 5197 8
imp 5198 8
all 5199
imp 5200 8
imp 5201 8
all 5202
imp 5203 8
imp 5204 8
all 5205
imp 5206 8
all 5207
all 5208
all 5209
mp 1636 2763 2763
spec 1635 229 5211
spec 5210 319 5212
spec 5136 237 5213
spec 5055 45 5214
spec 4931 52 5215
= 45 22
= 52 2
+ 22 12
= 5219 2
+ 2 4
= 2 45
= 199 65
imp 5223 8
all 5224
imp 5225 8
+ 70 45
= 12 5227
imp 5228 8
all 5229
imp 5230 8
imp 5231 8
imp 5226 5232
imp 5233 8
imp 5234 3709
imp 5235 8
imp 5236 8
imp 21 5237
imp 5238 8
imp 5239 8
all 5240
imp 5241 8
imp 5242 8
all 5243
imp 5244 8
+ 238 2
= 5246 65
imp 5247 8
all 5248
imp 5249 8
+ 70 237
= 12 5251
imp 5252 8
all 5253
imp 5254 8
imp 5255 8
imp 5250 5256
imp 5257 8
s 375
* 5259 4
s 5260
= 24 5261
imp 5262 8
all 5263
imp 5264 8
* 2 5261
+ 5266 22
= 12 5267
imp 5268 8
all 5269
imp 5270 8
imp 5271 8
imp 5265 5272
imp 5273 8
= 38 586
imp 5275 8
all 5276
imp 5277 8
imp 5278 4767
all 5279
imp 5280 8
imp 5274 5281
imp 5282 8
imp 5283 8
imp 21 5284
imp 5285 8
imp 5286 8
all 5287
imp 5288 8
imp 5289 8
all 5290
imp 5291 8
imp 5292 488
imp 5293 8
imp 5294 8
imp 61 5295
imp 5296 8
imp 5297 8
all 5298
imp 5299 8
imp 5300 8
all 5301
imp 5302 8
imp 83 5303
all 5304
imp 5305 8
imp 5258 5306
imp 5307 8
imp 5308 8
imp 21 5309
imp 5310 8
imp 5311 8
all 5312
imp 5313 8
imp 5314 8
all 5315
imp 5316 8
= 655 856
imp 5318 8
all 5319
imp 5320 8
+ 861 319
= 12 5322
imp 5323 8
all 5324
imp 5325 8
imp 5326 8
imp 5321 5327
imp 5328 8
s 586
* 5330 4
s 5331
= 24 5332
imp 5333 8
all 5334
imp 5335 8
* 2 5332
+ 5337 22
= 12 5338
imp 5339 8
all 5340
imp 5341 8
imp 5342 8
imp 5336 5343
imp 5344 8
= 38 3620
imp 5346 8
all 5347
imp 5348 8
imp 5349 4889
all 5350
imp 5351 8
imp 5345 5352
imp 5353 8
imp 5354 8
imp 21 5355
imp 5356 8
imp 5357 8
all 5358
imp 5359 8
imp 5360 8
all 5361
imp 5362 8
imp 5363 488
imp 5364 8
imp 5365 8
imp 61 5366
imp 5367 8
imp 5368 8
all 5369
imp 5370 8
imp 5371 8
all 5372
imp 5373 8
imp 873 5374
all 5375
imp 5376 8
imp 5329 5377
imp 5378 8
imp 5379 8
imp 21 5380
imp 5381 8
imp 5382 8
all 5383
imp 5384 8
imp 5385 8
all 5386
imp 5387 8
= 199 856
imp 5389 8
all 5390
imp 5391 8
+ 861 45
= 12 5393
imp 5394 8
all 5395
imp 5396 8
imp 5397 8
imp 5392 5398
imp 5399 8
imp 873 4914
all 5401
imp 5402 8
imp 5400 5403
imp 5404 8
imp 5405 8
imp 21 5406
imp 5407 8
imp 5408 8
all 5409
imp 5410 8
imp 5411 8
all 5412
imp 5413 8
= 874 446
imp 5415 8
all 5416
imp 5417 8
imp 5418 92
+ 446 2
= 5420 200
imp 5421 8
all 5422
imp 5423 8
+ 333 22
= 5425 884
= 199 3202
imp 5427 8
all 5428
imp 5429 8
+ 3207 45
= 12 5431
imp 5432 8
all 5433
imp 5434 8
imp 5435 8
imp 5430 5436
imp 5437 8
imp 5438 8
imp 3199 5439
imp 5440 8
imp 5441 8
imp 116 5442
imp 5443 8
imp 5444 8
all 5445
imp 5446 8
imp 5447 8
all 5448
imp 5449 8
imp 5450 272
imp 5451 8
imp 5452 8
imp 922 5453
imp 5454 8
imp 5455 8
imp 5426 5456
imp 5457 8
imp 5458 8
all 5459
imp 5460 8
imp 5461 8
all 5462
imp 5463 8
imp 5464 8
all 5465
imp 5466 8
imp 5467 8
all 5468
imp 5469 8
imp 5424 5470
imp 5471 8
imp 5419 5472
imp 5473 8
= 446 297
imp 5475 8
all 5476
imp 5477 8
imp 5478 302
imp 5478 8
imp 5480 305
imp 5481 8
imp 5479 5482
imp 5483 8
imp 5484 8
imp 5474 5485
imp 5486 8
imp 5487 8
all 5488
imp 5489 8
= 1246 319
imp 5491 8
all 5492
imp 5493 8
imp 5494 92
= 325 99
imp 5496 8
all 5497
imp 5498 8
= 330 200
imp 1293 405
imp 5501 8
imp 5502 8
imp 5500 5503
imp 5504 8
imp 5505 8
all 5506
imp 5507 8
imp 5508 8
all 5509
imp 5510 8
imp 5511 8
all 5512
imp 5513 8
imp 5514 8
all 5515
imp 5516 8
imp 5499 5517
imp 5518 8
imp 5495 5519
imp 5520 8
imp 5521 428
imp 5522 8
imp 5523 8
imp 5490 5524
imp 5525 8
imp 5526 8
all 5527
imp 5528 8
imp 5529 8
all 5530
imp 5531 8
imp 5532 974
imp 5533 8
imp 5534 8
all 5535
imp 5536 8
imp 5537 8
all 5538
imp 5539 8
imp 5540 488
imp 5541 8
imp 5542 8
imp 61 5543
imp 5544 8
imp 5545 8
all 5546
imp 5547 8
imp 5548 8
all 5549
imp 5550 8
imp 873 5551
all 5552
imp 5553 8
imp 869 5554
imp 5555 8
imp 5556 8
imp 21 5557
imp 5558 8
imp 5559 8
all 5560
imp 5561 8
imp 5562 8
all 5563
imp 5564 8
= 45 1487
imp 5565 5566
imp 5414 5567
imp 5388 5568
+ 3161 2
= 5570 2049
imp 5571 8
all 5572
imp 5573 8
+ 2054 229
= 12 5575
imp 5576 8
all 5577
imp 5578 8
imp 5579 8
imp 5574 5580
imp 5581 8
s 3620
* 5583 4
s 5584
= 24 5585
imp 5586 8
all 5587
imp 5588 8
* 2 5585
+ 5590 22
= 12 5591
imp 5592 8
all 5593
imp 5594 8
imp 5595 8
imp 5589 5596
imp 5597 8
= 38 1245
imp 5599 8
all 5600
imp 5601 8
imp 5602 5012
all 5603
imp 5604 8
imp 5598 5605
imp 5606 8
imp 5607 8
imp 21 5608
imp 5609 8
imp 5610 8
all 5611
imp 5612 8
imp 5613 8
all 5614
imp 5615 8
imp 5616 488
imp 5617 8
imp 5618 8
imp 61 5619
imp 5620 8
imp 5621 8
all 5622
imp 5623 8
imp 5624 8
all 5625
imp 5626 8
imp 2066 5627
all 5628
imp 5629 8
imp 5582 5630
imp 5631 8
imp 5632 8
imp 21 5633
imp 5634 8
imp 5635 8
all 5636
imp 5637 8
imp 5638 8
all 5639
imp 5640 8
= 199 2049
imp 5642 8
all 5643
imp 5644 8
+ 2054 45
= 12 5646
imp 5647 8
all 5648
imp 5649 8
imp 5650 8
imp 5645 5651
imp 5652 8
imp 3765 5012
all 5654
imp 5655 8
imp 3761 5656
imp 5657 8
imp 5658 8
imp 21 5659
imp 5660 8
imp 5661 8
all 5662
imp 5663 8
imp 5664 8
all 5665
imp 5666 8
imp 5667 488
imp 5668 8
imp 5669 8
imp 61 5670
imp 5671 8
imp 5672 8
all 5673
imp 5674 8
imp 5675 8
all 5676
imp 5677 8
imp 2066 5678
all 5679
imp 5680 8
imp 5653 5681
imp 5682 8
imp 5683 8
imp 21 5684
imp 5685 8
imp 5686 8
all 5687
imp 5688 8
imp 5689 8
all 5690
imp 5691 8
= 2067 84
imp 5693 8
all 5694
imp 5695 8
imp 5696 92
+ 84 2
= 5698 333
imp 5699 8
all 5700
imp 5701 8
+ 101 22
= 5703 1841
= 199 165
imp 5705 8
all 5706
imp 5707 8
+ 170 45
= 12 5709
imp 5710 8
all 5711
imp 5712 8
imp 5713 8
imp 5708 5714
imp 5715 8
imp 5716 8
imp 159 5717
imp 5718 8
imp 5719 8
imp 116 5720
imp 5721 8
imp 5722 8
all 5723
imp 5724 8
imp 5725 8
all 5726
imp 5727 8
imp 5728 272
imp 5729 8
imp 5730 8
imp 2113 5731
imp 5732 8
imp 5733 8
imp 5704 5734
imp 5735 8
imp 5736 8
all 5737
imp 5738 8
imp 5739 8
all 5740
imp 5741 8
imp 5742 8
all 5743
imp 5744 8
imp 5745 8
all 5746
imp 5747 8
imp 5702 5748
imp 5749 8
imp 5697 5750
imp 5751 8
= 84 297
imp 5753 8
all 5754
imp 5755 8
imp 5756 302
imp 5756 8
imp 5758 305
imp 5759 8
imp 5757 5760
imp 5761 8
imp 5762 8
imp 5752 5763
imp 5764 8
imp 5765 8
all 5766
imp 5767 8
= 3182 319
imp 5769 8
all 5770
imp 5771 8
imp 5772 92
= 325 446
imp 5774 8
all 5775
imp 5776 8
= 330 333
imp 3227 405
imp 5779 8
imp 5780 8
imp 5778 5781
imp 5782 8
imp 5783 8
all 5784
imp 5785 8
imp 5786 8
all 5787
imp 5788 8
imp 5789 8
all 5790
imp 5791 8
imp 5792 8
all 5793
imp 5794 8
imp 5777 5795
imp 5796 8
imp 5773 5797
imp 5798 8
imp 5799 428
imp 5800 8
imp 5801 8
imp 5768 5802
imp 5803 8
imp 5804 8
all 5805
imp 5806 8
imp 5807 8
all 5808
imp 5809 8
imp 5810 2165
imp 5811 8
imp 5812 8
all 5813
imp 5814 8
imp 5815 8
all 5816
imp 5817 8
imp 5818 488
imp 5819 8
imp 5820 8
imp 61 5821
imp 5822 8
imp 5823 8
all 5824
imp 5825 8
imp 5826 8
all 5827
imp 5828 8
imp 2066 5829
all 5830
imp 5831 8
imp 2062 5832
imp 5833 8
imp 5834 8
imp 21 5835
imp 5836 8
imp 5837 8
all 5838
imp 5839 8
imp 5840 8
all 5841
imp 5842 8
= 52 1487
imp 5843 5844
imp 5692 5845
imp 5641 5846
all 5847
= 161 1050
imp 5849 8
all 5850
imp 5851 8
+ 1055 52
= 12 5853
imp 5854 8
all 5855
imp 5856 8
imp 5857 8
imp 5852 5858
imp 5859 8
s 1245
* 5861 4
s 5862
= 24 5863
imp 5864 8
all 5865
imp 5866 8
* 2 5863
+ 5868 22
= 12 5869
imp 5870 8
all 5871
imp 5872 8
imp 5873 8
imp 5867 5874
imp 5875 8
= 38 3181
imp 5877 8
all 5878
imp 5879 8
+ 2086 2
= 5881 229
imp 5882 8
all 5883
imp 5884 8
imp 5885 92
= 570 117
imp 5887 8
all 5888
imp 5889 8
= 576 1080
v n34
= 44 5892
imp 5893 8
all 5894
imp 5895 8
imp 5896 156
all 5897
all 5898
s 3777
* 5900 4
s 5901
= 161 5902
imp 5903 8
all 5904
imp 5905 8
* 2 5902
+ 5907 52
= 12 5908
imp 5909 8
all 5910
imp 5911 8
imp 5912 8
imp 5906 5913
imp 5914 8
imp 5915 8
imp 5899 5916
imp 5917 8
imp 5918 8
imp 116 5919
imp 5920 8
imp 5921 8
all 5922
imp 5923 8
imp 5924 8
all 5925
imp 5926 8
imp 5927 616
imp 5928 8
imp 5929 8
imp 5891 5930
imp 5931 8
imp 5932 8
all 5933
imp 5934 8
imp 5935 8
all 5936
imp 5937 8
imp 5938 8
all 5939
imp 5940 8
imp 5941 8
all 5942
imp 5943 8
imp 5890 5944
imp 5945 8
imp 5886 5946
imp 5947 8
imp 5948 648
imp 5949 8
imp 5950 8
all 5951
imp 5952 8
imp 5953 742
imp 5954 8
imp 5955 8
all 5956
imp 5957 8
imp 5958 8
all 5959
imp 5960 8
imp 5961 5073
imp 5962 8
imp 5963 8
all 5964
imp 5965 8
imp 5966 8
all 5967
imp 5968 8
imp 5969 488
imp 5970 8
imp 5971 8
imp 61 5972
imp 5973 8
imp 5974 8
all 5975
imp 5976 8
imp 5977 8
all 5978
imp 5979 8
imp 5880 5980
all 5981
imp 5982 8
imp 5876 5983
imp 5984 8
imp 5985 8
imp 21 5986
imp 5987 8
imp 5988 8
all 5989
imp 5990 8
imp 5991 8
all 5992
imp 5993 8
imp 5994 488
imp 5995 8
imp 5996 8
imp 61 5997
imp 5998 8
imp 5999 8
all 6000
imp 6001 8
imp 6002 8
all 6003
imp 6004 8
imp 1067 6005
all 6006
imp 6007 8
imp 5860 6008
imp 6009 8
imp 6010 8
imp 21 6011
imp 6012 8
imp 6013 8
all 6014
imp 6015 8
imp 6016 8
all 6017
imp 6018 8
= 199 1050
imp 6020 8
all 6021
imp 6022 8
+ 1055 45
= 12 6024
imp 6025 8
all 6026
imp 6027 8
imp 6028 8
imp 6023 6029
imp 6030 8
* 1245 4
s 6032
= 24 6033
imp 6034 8
all 6035
imp 6036 8
* 2 6033
+ 6038 22
= 12 6039
imp 6040 8
all 6041
imp 6042 8
imp 6043 8
imp 6037 6044
imp 6045 8
= 38 446
imp 6047 8
all 6048
imp 6049 8
imp 6050 5980
all 6051
imp 6052 8
imp 6046 6053
imp 6054 8
imp 6055 8
imp 21 6056
imp 6057 8
imp 6058 8
all 6059
imp 6060 8
imp 6061 8
all 6062
imp 6063 8
imp 6064 488
imp 6065 8
imp 6066 8
imp 61 6067
imp 6068 8
imp 6069 8
all 6070
imp 6071 8
imp 6072 8
all 6073
imp 6074 8
imp 1067 6075
all 6076
imp 6077 8
imp 6031 6078
imp 6079 8
imp 6080 8
imp 21 6081
imp 6082 8
imp 6083 8
all 6084
imp 6085 8
imp 6086 8
all 6087
imp 6088 8
= 1069 200
imp 6090 8
all 6091
imp 6092 8
imp 6093 92
+ 200 2
= 6095 101
imp 6096 8
all 6097
imp 6098 8
+ 884 22
= 6100 162
= 199 897
imp 6102 8
all 6103
imp 6104 8
+ 902 45
= 12 6106
imp 6107 8
all 6108
imp 6109 8
imp 6110 8
imp 6105 6111
imp 6112 8
imp 6113 8
imp 893 6114
imp 6115 8
imp 6116 8
imp 116 6117
imp 6118 8
imp 6119 8
all 6120
imp 6121 8
imp 6122 8
all 6123
imp 6124 8
imp 6125 272
imp 6126 8
imp 6127 8
imp 1115 6128
imp 6129 8
imp 6130 8
imp 6101 6131
imp 6132 8
imp 6133 8
all 6134
imp 6135 8
imp 6136 8
all 6137
imp 6138 8
imp 6139 8
all 6140
imp 6141 8
imp 6142 8
all 6143
imp 6144 8
imp 6099 6145
imp 6146 8
imp 6094 6147
imp 6148 8
= 200 297
imp 6150 8
all 6151
imp 6152 8
imp 6153 302
imp 6153 8
imp 6155 305
imp 6156 8
imp 6154 6157
imp 6158 8
imp 6159 8
imp 6149 6160
imp 6161 8
imp 6162 8
all 6163
imp 6164 8
= 86 319
imp 6166 8
all 6167
imp 6168 8
imp 6169 92
= 325 84
imp 6171 8
all 6172
imp 6173 8
= 330 101
imp 190 405
imp 6176 8
imp 6177 8
imp 6175 6178
imp 6179 8
imp 6180 8
all 6181
imp 6182 8
imp 6183 8
all 6184
imp 6185 8
imp 6186 8
all 6187
imp 6188 8
imp 6189 8
all 6190
imp 6191 8
imp 6174 6192
imp 6193 8
imp 6170 6194
imp 6195 8
imp 6196 428
imp 6197 8
imp 6198 8
imp 6165 6199
imp 6200 8
imp 6201 8
all 6202
imp 6203 8
imp 6204 8
all 6205
imp 6206 8
imp 6207 1167
imp 6208 8
imp 6209 8
all 6210
imp 6211 8
imp 6212 8
all 6213
imp 6214 8
imp 6215 488
imp 6216 8
imp 6217 8
imp 61 6218
imp 6219 8
imp 6220 8
all 6221
imp 6222 8
imp 6223 8
all 6224
imp 6225 8
imp 1067 6226
all 6227
imp 6228 8
imp 1063 6229
imp 6230 8
imp 6231 8
imp 21 6232
imp 6233 8
imp 6234 8
all 6235
imp 6236 8
imp 6237 8
all 6238
imp 6239 8
imp 6240 1488
imp 6089 6241
imp 6019 6242
all 6243
all 6244
s 3181
* 6246 4
s 6247
= 24 6248
imp 6249 8
all 6250
imp 6251 8
* 2 6248
+ 6253 22
= 12 6254
imp 6255 8
all 6256
imp 6257 8
imp 6258 8
imp 6252 6259
imp 6260 8
= 38 85
imp 6262 8
all 6263
imp 6264 8
+ 1088 2
= 6266 229
imp 6267 8
all 6268
imp 6269 8
imp 6270 92
= 570 886
imp 6272 8
all 6273
imp 6274 8
= 576 3033
v n35
= 44 6277
imp 6278 8
all 6279
imp 6280 8
imp 6281 156
all 6282
all 6283
s 4063
* 6285 4
s 6286
= 161 6287
imp 6288 8
all 6289
imp 6290 8
* 2 6287
+ 6292 52
= 12 6293
imp 6294 8
all 6295
imp 6296 8
imp 6297 8
imp 6291 6298
imp 6299 8
imp 6300 8
imp 6284 6301
imp 6302 8
imp 6303 8
imp 116 6304
imp 6305 8
imp 6306 8
all 6307
imp 6308 8
imp 6309 8
all 6310
imp 6311 8
imp 6312 616
imp 6313 8
imp 6314 8
imp 6276 6315
imp 6316 8
imp 6317 8
all 6318
imp 6319 8
imp 6320 8
all 6321
imp 6322 8
imp 6323 8
all 6324
imp 6325 8
imp 6326 8
all 6327
imp 6328 8
imp 6275 6329
imp 6330 8
imp 6271 6331
imp 6332 8
imp 6333 648
imp 6334 8
imp 6335 8
all 6336
imp 6337 8
imp 6338 742
imp 6339 8
imp 6340 8
all 6341
imp 6342 8
imp 6343 8
all 6344
imp 6345 8
* 751 894
s 6347
= 38 6348
imp 6349 8
all 6350
imp 6351 8
* 2 6348
+ 6353 4
= 117 6354
imp 6355 8
all 6356
imp 6357 8
imp 6358 8
imp 6352 6359
imp 6360 8
imp 6361 457
imp 6362 8
imp 6363 8
imp 6346 6364
imp 6365 8
imp 6366 8
all 6367
imp 6368 8
imp 6369 8
all 6370
imp 6371 8
imp 6372 488
imp 6373 8
imp 6374 8
imp 61 6375
imp 6376 8
imp 6377 8
all 6378
imp 6379 8
imp 6380 8
all 6381
imp 6382 8
imp 6265 6383
all 6384
imp 6385 8
imp 6261 6386
imp 6387 8
imp 6388 8
imp 21 6389
imp 6390 8
imp 6391 8
all 6392
imp 6393 8
imp 6394 8
all 6395
imp 6396 8
imp 6397 488
imp 6398 8
imp 6399 8
imp 61 6400
imp 6401 8
imp 6402 8
all 6403
imp 6404 8
imp 6405 8
all 6406
imp 6407 8
imp 1048 6408
all 6409
imp 6410 8
imp 1649 6411
imp 6412 8
imp 6413 8
imp 21 6414
imp 6415 8
imp 6416 8
all 6417
imp 6418 8
imp 6419 8
all 6420
imp 6421 8
* 3181 4
s 6423
= 24 6424
imp 6425 8
all 6426
imp 6427 8
* 2 6424
+ 6429 22
= 12 6430
imp 6431 8
all 6432
imp 6433 8
imp 6434 8
imp 6428 6435
imp 6436 8
= 38 84
imp 6438 8
all 6439
imp 6440 8
imp 6441 6383
all 6442
imp 6443 8
imp 6437 6444
imp 6445 8
imp 6446 8
imp 21 6447
imp 6448 8
imp 6449 8
all 6450
imp 6451 8
imp 6452 8
all 6453
imp 6454 8
imp 6455 488
imp 6456 8
imp 6457 8
imp 61 6458
imp 6459 8
imp 6460 8
all 6461
imp 6462 8
imp 6463 8
all 6464
imp 6465 8
imp 1048 6466
all 6467
imp 6468 8
imp 1044 6469
imp 6470 8
imp 6471 8
imp 21 6472
imp 6473 8
imp 6474 8
all 6475
imp 6476 8
imp 6477 8
all 6478
imp 6479 8
= 3022 333
imp 6481 8
all 6482
imp 6483 8
imp 6484 92
+ 333 2
= 6486 884
imp 6487 8
all 6488
imp 6489 8
+ 1841 22
= 6491 894
= 199 2088
imp 6493 8
all 6494
imp 6495 8
+ 2093 45
= 12 6497
imp 6498 8
all 6499
imp 6500 8
imp 6501 8
imp 6496 6502
imp 6503 8
imp 6504 8
imp 2085 6505
imp 6506 8
imp 6507 8
imp 116 6508
imp 6509 8
imp 6510 8
all 6511
imp 6512 8
imp 6513 8
all 6514
imp 6515 8
imp 6516 272
imp 6517 8
imp 6518 8
imp 3068 6519
imp 6520 8
imp 6521 8
imp 6492 6522
imp 6523 8
imp 6524 8
all 6525
imp 6526 8
imp 6527 8
all 6528
imp 6529 8
imp 6530 8
all 6531
imp 6532 8
imp 6533 8
all 6534
imp 6535 8
imp 6490 6536
imp 6537 8
imp 6485 6538
imp 6539 8
= 333 297
imp 6541 8
all 6542
imp 6543 8
imp 6544 302
imp 6544 8
imp 6546 305
imp 6547 8
imp 6545 6548
imp 6549 8
imp 6550 8
imp 6540 6551
imp 6552 8
imp 6553 8
all 6554
imp 6555 8
= 874 319
imp 6557 8
all 6558
imp 6559 8
imp 6560 92
= 325 200
imp 6562 8
all 6563
imp 6564 8
= 330 884
imp 922 405
imp 6567 8
imp 6568 8
imp 6566 6569
imp 6570 8
imp 6571 8
all 6572
imp 6573 8
imp 6574 8
all 6575
imp 6576 8
imp 6577 8
all 6578
imp 6579 8
imp 6580 8
all 6581
imp 6582 8
imp 6565 6583
imp 6584 8
imp 6561 6585
imp 6586 8
imp 6587 428
imp 6588 8
imp 6589 8
imp 6556 6590
imp 6591 8
imp 6592 8
all 6593
imp 6594 8
imp 6595 8
all 6596
imp 6597 8
imp 6598 2847
imp 6599 8
imp 6600 8
all 6601
imp 6602 8
imp 6603 8
all 6604
imp 6605 8
imp 6606 488
imp 6607 8
imp 6608 8
imp 61 6609
imp 6610 8
imp 6611 8
all 6612
imp 6613 8
imp 6614 8
all 6615
imp 6616 8
imp 1048 6617
all 6618
imp 6619 8
imp 253 6620
imp 6621 8
imp 6622 8
imp 21 6623
imp 6624 8
imp 6625 8
all 6626
imp 6627 8
imp 6628 8
all 6629
imp 6630 8
imp 6631 1488
imp 6480 6632
imp 6422 6633
all 6634
all 6635
all 6636
+ 3041 2
= 6638 229
imp 6639 8
all 6640
imp 6641 8
imp 6642 92
= 570 2078
imp 6644 8
all 6645
imp 6646 8
= 576 3398
v n36
= 44 6649
imp 6650 8
all 6651
imp 6652 8
imp 6653 156
all 6654
all 6655
s 5892
* 6657 4
s 6658
= 161 6659
imp 6660 8
all 6661
imp 6662 8
* 2 6659
+ 6664 52
= 12 6665
imp 6666 8
all 6667
imp 6668 8
imp 6669 8
imp 6663 6670
imp 6671 8
imp 6672 8
imp 6656 6673
imp 6674 8
imp 6675 8
imp 116 6676
imp 6677 8
imp 6678 8
all 6679
imp 6680 8
imp 6681 8
all 6682
imp 6683 8
imp 6684 616
imp 6685 8
imp 6686 8
imp 6648 6687
imp 6688 8
imp 6689 8
all 6690
imp 6691 8
imp 6692 8
all 6693
imp 6694 8
imp 6695 8
all 6696
imp 6697 8
imp 6698 8
all 6699
imp 6700 8
imp 6647 6701
imp 6702 8
imp 6643 6703
imp 6704 8
imp 6705 648
imp 6706 8
imp 6707 8
all 6708
imp 6709 8
imp 6710 742
imp 6711 8
imp 6712 8
all 6713
imp 6714 8
imp 6715 8
all 6716
imp 6717 8
* 751 117
s 6719
= 38 6720
imp 6721 8
all 6722
imp 6723 8
* 2 6720
+ 6725 4
= 886 6726
imp 6727 8
all 6728
imp 6729 8
imp 6730 8
imp 6724 6731
imp 6732 8
imp 6733 457
imp 6734 8
imp 6735 8
imp 6718 6736
imp 6737 8
imp 6738 8
all 6739
imp 6740 8
imp 6741 8
all 6742
imp 6743 8
imp 6744 488
imp 6745 8
imp 6746 8
imp 61 6747
imp 6748 8
imp 6749 8
all 6750
imp 6751 8
imp 6752 8
all 6753
imp 6754 8
imp 1669 6755
all 6756
imp 6757 8
imp 1665 6758
imp 6759 8
imp 6760 8
imp 21 6761
imp 6762 8
imp 6763 8
all 6764
imp 6765 8
imp 6766 8
all 6767
imp 6768 8
imp 6769 488
imp 6770 8
imp 6771 8
imp 61 6772
imp 6773 8
imp 6774 8
all 6775
imp 6776 8
imp 6777 8
all 6778
imp 6779 8
imp 1048 6780
all 6781
imp 6782 8
imp 1649 6783
imp 6784 8
imp 6785 8
imp 21 6786
imp 6787 8
imp 6788 8
all 6789
imp 6790 8
imp 6791 8
all 6792
imp 6793 8
imp 1067 6755
all 6795
imp 6796 8
imp 1063 6797
imp 6798 8
imp 6799 8
imp 21 6800
imp 6801 8
imp 6802 8
all 6803
imp 6804 8
imp 6805 8
all 6806
imp 6807 8
imp 6808 488
imp 6809 8
imp 6810 8
imp 61 6811
imp 6812 8
imp 6813 8
all 6814
imp 6815 8
imp 6816 8
all 6817
imp 6818 8
imp 1048 6819
all 6820
imp 6821 8
imp 1044 6822
imp 6823 8
imp 6824 8
imp 21 6825
imp 6826 8
imp 6827 8
all 6828
imp 6829 8
imp 6830 8
all 6831
imp 6832 8
= 3387 331
imp 6834 8
all 6835
imp 6836 8
imp 6837 92
= 1834 1841
imp 6839 8
all 6840
imp 6841 8
= 1839 117
imp 3433 1878
imp 6844 8
imp 6845 8
imp 6843 6846
imp 6847 8
imp 6848 8
all 6849
imp 6850 8
imp 6851 8
all 6852
imp 6853 8
imp 6854 8
all 6855
imp 6856 8
imp 6857 8
all 6858
imp 6859 8
imp 6842 6860
imp 6861 8
imp 6838 6862
imp 6863 8
imp 6864 1910
imp 6865 8
imp 6866 8
all 6867
imp 6868 8
imp 6869 1974
imp 6870 8
imp 6871 8
all 6872
imp 6873 8
imp 6874 8
all 6875
imp 6876 8
imp 6877 3485
imp 6878 8
imp 6879 8
all 6880
imp 6881 8
imp 6882 8
all 6883
imp 6884 8
imp 6885 488
imp 6886 8
imp 6887 8
imp 61 6888
imp 6889 8
imp 6890 8
all 6891
imp 6892 8
imp 6893 8
all 6894
imp 6895 8
imp 1048 6896
all 6897
imp 6898 8
imp 253 6899
imp 6900 8
imp 6901 8
imp 21 6902
imp 6903 8
imp 6904 8
all 6905
imp 6906 8
imp 6907 8
all 6908
imp 6909 8
imp 6910 1488
imp 6833 6911
imp 6794 6912
all 6913
all 6914
all 6915
all 6916
* 751 886
s 6918
= 38 6919
imp 6920 8
all 6921
imp 6922 8
* 2 6919
+ 6924 4
= 2078 6925
imp 6926 8
all 6927
imp 6928 8
imp 6929 8
imp 6923 6930
imp 6931 8
imp 6932 457
imp 6933 8
imp 6934 8
imp 1713 6935
imp 6936 8
imp 6937 8
all 6938
imp 6939 8
imp 6940 8
all 6941
imp 6942 8
imp 6943 488
imp 6944 8
imp 6945 8
imp 61 6946
imp 6947 8
imp 6948 8
all 6949
imp 6950 8
imp 6951 8
all 6952
imp 6953 8
imp 1669 6954
all 6955
imp 6956 8
imp 1665 6957
imp 6958 8
imp 6959 8
imp 21 6960
imp 6961 8
imp 6962 8
all 6963
imp 6964 8
imp 6965 8
all 6966
imp 6967 8
imp 6968 488
imp 6969 8
imp 6970 8
imp 61 6971
imp 6972 8
imp 6973 8
all 6974
imp 6975 8
imp 6976 8
all 6977
imp 6978 8
imp 1048 6979
all 6980
imp 6981 8
imp 1649 6982
imp 6983 8
imp 6984 8
imp 21 6985
imp 6986 8
imp 6987 8
all 6988
imp 6989 8
imp 6990 8
all 6991
imp 6992 8
imp 1067 6954
all 6994
imp 6995 8
imp 1063 6996
imp 6997 8
imp 6998 8
imp 21 6999
imp 7000 8
imp 7001 8
all 7002
imp 7003 8
imp 7004 8
all 7005
imp 7006 8
imp 7007 488
imp 7008 8
imp 7009 8
imp 61 7010
imp 7011 8
imp 7012 8
all 7013
imp 7014 8
imp 7015 8
all 7016
imp 7017 8
imp 1048 7018
all 7019
imp 7020 8
imp 1044 7021
imp 7022 8
imp 7023 8
imp 21 7024
imp 7025 8
imp 7026 8
all 7027
imp 7028 8
imp 7029 8
all 7030
imp 7031 8
imp 1982 3864
imp 7033 8
imp 7034 8
all 7035
imp 7036 8
imp 7037 8
all 7038
imp 7039 8
imp 7040 488
imp 7041 8
imp 7042 8
imp 61 7043
imp 7044 8
imp 7045 8
all 7046
imp 7047 8
imp 7048 8
all 7049
imp 7050 8
imp 1048 7051
all 7052
imp 7053 8
imp 253 7054
imp 7055 8
imp 7056 8
imp 21 7057
imp 7058 8
imp 7059 8
all 7060
imp 7061 8
imp 7062 8
all 7063
imp 7064 8
imp 7065 1488
imp 7032 7066
imp 6993 7067
all 7068
all 7069
all 7070
all 7071
all 7072
= 1080 1721
imp 7074 8
all 7075
imp 7076 8
imp 7077 8
imp 1719 7078
imp 7079 8
imp 7080 457
imp 7081 8
imp 7082 8
imp 1713 7083
imp 7084 8
imp 7085 8
all 7086
imp 7087 8
imp 7088 8
all 7089
imp 7090 8
imp 7091 488
imp 7092 8
imp 7093 8
imp 61 7094
imp 7095 8
imp 7096 8
all 7097
imp 7098 8
imp 7099 8
all 7100
imp 7101 8
imp 1669 7102
all 7103
imp 7104 8
imp 1665 7105
imp 7106 8
imp 7107 8
imp 21 7108
imp 7109 8
imp 7110 8
all 7111
imp 7112 8
imp 7113 8
all 7114
imp 7115 8
imp 7116 488
imp 7117 8
imp 7118 8
imp 61 7119
imp 7120 8
imp 7121 8
all 7122
imp 7123 8
imp 7124 8
all 7125
imp 7126 8
imp 1048 7127
all 7128
imp 7129 8
imp 1649 7130
imp 7131 8
imp 7132 8
imp 21 7133
imp 7134 8
imp 7135 8
all 7136
imp 7137 8
imp 7138 8
all 7139
imp 7140 8
imp 1067 7102
all 7142
imp 7143 8
imp 1063 7144
imp 7145 8
imp 7146 8
imp 21 7147
imp 7148 8
imp 7149 8
all 7150
imp 7151 8
imp 7152 8
all 7153
imp 7154 8
imp 7155 488
imp 7156 8
imp 7157 8
imp 61 7158
imp 7159 8
imp 7160 8
all 7161
imp 7162 8
imp 7163 8
all 7164
imp 7165 8
imp 1048 7166
all 7167
imp 7168 8
imp 1044 7169
imp 7170 8
imp 7171 8
imp 21 7172
imp 7173 8
imp 7174 8
all 7175
imp 7176 8
imp 7177 8
all 7178
imp 7179 8
= 162 1443
imp 7181 8
all 7182
imp 7183 8
imp 7184 8
imp 1441 7185
imp 7186 8
imp 7187 457
imp 7188 8
imp 7189 8
imp 1982 7190
imp 7191 8
imp 7192 8
all 7193
imp 7194 8
imp 7195 8
all 7196
imp 7197 8
imp 7198 488
imp 7199 8
imp 7200 8
imp 61 7201
imp 7202 8
imp 7203 8
all 7204
imp 7205 8
imp 7206 8
all 7207
imp 7208 8
imp 1048 7209
all 7210
imp 7211 8
imp 253 7212
imp 7213 8
imp 7214 8
imp 21 7215
imp 7216 8
imp 7217 8
all 7218
imp 7219 8
imp 7220 8
all 7221
imp 7222 8
imp 7223 1488
imp 7180 7224
imp 7141 7225
all 7226
all 7227
all 7228
all 7229
all 7230
all 7231
mp 2026 2763 2763
spec 2025 62 7233
spec 7232 229 7234
spec 7073 319 7235
spec 6917 52 7236
spec 6637 237 7237
spec 6245 22 7238
spec 5848 2 7239
spec 5569 4 7240
mp 5317 7241 2763
mp 4806 7242 2763
mp 5245 7243 2763
refl 22
law 7245
subst 5222 22 5221 7244 7246
+ 2 12
+ 4 12
= 7248 7249
= 2 22
= 161 3163
imp 7252 8
all 7253
imp 7254 8
+ 3168 52
= 12 7256
imp 7257 8
all 7258
imp 7259 8
imp 7260 8
imp 7255 7261
imp 7262 8
imp 7263 3532
imp 7264 8
imp 7265 8
imp 21 7266
imp 7267 8
imp 7268 8
all 7269
imp 7270 8
imp 7271 8
all 7272
imp 7273 8
imp 83 3908
all 7275
imp 7276 8
imp 5258 7277
imp 7278 8
imp 7279 8
imp 21 7280
imp 7281 8
imp 7282 8
all 7283
imp 7284 8
imp 7285 8
all 7286
imp 7287 8
imp 869 5403
imp 7289 8
imp 7290 8
imp 21 7291
imp 7292 8
imp 7293 8
all 7294
imp 7295 8
imp 7296 8
all 7297
imp 7298 8
= 22 2
imp 7299 7300
imp 7288 7301
imp 6050 4169
all 7303
imp 7304 8
imp 6046 7305
imp 7306 8
imp 7307 8
imp 21 7308
imp 7309 8
imp 7310 8
all 7311
imp 7312 8
imp 7313 8
all 7314
imp 7315 8
imp 7316 488
imp 7317 8
imp 7318 8
imp 61 7319
imp 7320 8
imp 7321 8
all 7322
imp 7323 8
imp 7324 8
all 7325
imp 7326 8
imp 873 7327
all 7328
imp 7329 8
imp 5400 7330
imp 7331 8
imp 7332 8
imp 21 7333
imp 7334 8
imp 7335 8
all 7336
imp 7337 8
imp 7338 8
all 7339
imp 7340 8
imp 2062 5681
imp 7342 8
imp 7343 8
imp 21 7344
imp 7345 8
imp 7346 8
all 7347
imp 7348 8
imp 7349 8
all 7350
imp 7351 8
imp 7352 2344
imp 7341 7353
all 7354
spec 7355 12 2763
spec 7302 2 7356
mp 7274 7357 2763
mp 4806 7358 2763
refl 12
law 7360
subst 7251 12 2 7359 7361
refl 5221
law 7363
subst 7250 2 12 7362 7364
subst 5220 5221 22 7247 7365
subst 5218 469 22 7366 2763
mp 5217 2763 7367
intro 7368
gen 7369
mp 4808 5216 7370
intro 7371
dne 7372
intro 7373
mp 3313 2763 2763
intro 7375
intro 7376
mp 3315 2763 7377
intro 7378
dne 7379
mp 3313 7374 7380
intro 7381
mp 3312 2763 2763
intro 7383
intro 7384
mp 3315 2763 7385
intro 7386
dne 7387
mp 3312 7382 7388
intro 7389
mp 3316 2763 2763
intro 7391
intro 7392
mp 3318 2763 7393
intro 7394
dne 7395
mp 3316 7390 7396
intro 7397
mp 3160 2763 2763
intro 7399
intro 7400
mp 3318 2763 7401
intro 7402
dne 7403
mp 3160 7398 7404
intro 7405
mp 3319 7406 2763
mp 4686 2763 7407
intro 7408
gen 7409
mp 3321 2763 7410
intro 7411
dne 7412
mp 4685 2763 7413
intro 7414
gen 7415
mp 3324 4684 7416
intro 7417
dne 7418
intro 7419
intro 7420
gen 7421
gen 7422
intro 7423
gen 7424
mp 2447 2993 7425
gen 7426
gen 7427
gen 7428
gen 7429
intro 7430
intro 7431
intro 7432
intro 7433
intro 7434
intro 7435
intro 2763
mp 2027 7436 7437
intro 7438
mp 1637 7439 7437
intro 7440
mp 1508 7441 7437
intro 7442
mp 834 7443 7437
intro 7444
mp 545 7445 7437"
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
