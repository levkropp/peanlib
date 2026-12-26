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
  peanis_table% "v n6
s 0
v n0
+ 1 2
v n7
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
v n11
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
v n12
= 50 51
imp 52 6
all 53
imp 54 6
s 20
+ 56 2
v n3
s 58
v n4
* 59 60
s 61
= 57 62
imp 63 6
all 64
imp 65 6
v n5
* 2 62
+ 68 20
= 67 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 66 74
imp 75 6
v n19
s 77
+ 78 2
v n16
= 79 80
imp 81 6
all 82
imp 83 6
= 2 10
imp 84 85
+ 80 2
= 87 77
imp 88 6
all 89
imp 90 6
+ 77 58
v n22
= 92 93
s 11
+ 95 2
= 96 15
imp 97 6
all 98
imp 99 6
+ 21 11
= 20 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 100 106
imp 107 6
v n27
= 57 109
imp 110 6
all 111
imp 112 6
* 56 58
s 114
= 50 115
imp 116 6
all 117
imp 118 6
* 2 115
+ 120 13
= 60 121
imp 122 6
all 123
imp 124 6
imp 125 6
imp 119 126
imp 127 6
* 56 13
s 129
+ 130 2
s 56
* 132 58
s 133
= 131 134
imp 135 6
all 136
imp 137 6
* 2 134
+ 139 129
= 60 140
imp 141 6
all 142
imp 143 6
imp 144 6
imp 138 145
imp 146 6
imp 128 147
imp 113 148
all 149
all 150
s 67
+ 152 2
v n25
s 154
* 155 13
s 156
= 153 157
imp 158 6
all 159
imp 160 6
* 2 157
+ 162 67
= 20 163
imp 164 6
all 165
imp 166 6
imp 167 6
imp 161 168
imp 169 6
imp 170 6
imp 151 171
imp 172 6
imp 173 6
imp 108 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
all 180
imp 181 6
v n24
= 57 183
imp 184 6
all 185
imp 186 6
imp 187 148
all 188
all 189
s 60
+ 191 2
s 93
* 193 13
s 194
= 192 195
imp 196 6
all 197
imp 198 6
* 2 195
+ 200 60
= 20 201
imp 202 6
all 203
imp 204 6
imp 205 6
imp 199 206
imp 207 6
imp 208 6
imp 190 209
imp 210 6
imp 211 6
imp 108 212
imp 213 6
imp 214 6
all 215
imp 216 6
imp 217 6
all 218
imp 219 6
v n8
= 57 221
imp 222 6
all 223
imp 224 6
imp 225 148
all 226
all 227
+ 59 2
* 1 13
s 230
= 229 231
imp 232 6
all 233
imp 234 6
* 2 231
+ 236 58
= 20 237
imp 238 6
all 239
imp 240 6
imp 241 6
imp 235 242
imp 243 6
imp 244 6
imp 228 245
imp 246 6
imp 247 6
imp 108 248
imp 249 6
imp 250 6
all 251
imp 252 6
imp 253 6
all 254
imp 255 6
* 13 2
* 257 60
= 258 20
imp 259 6
imp 256 260
imp 261 6
imp 262 6
imp 220 263
imp 264 6
imp 265 6
imp 182 266
imp 267 6
imp 268 6
imp 94 269
imp 270 6
imp 271 6
all 272
imp 273 6
imp 274 6
all 275
imp 276 6
imp 277 6
all 278
imp 279 6
imp 280 6
all 281
imp 282 6
imp 91 283
imp 284 6
imp 86 285
imp 286 6
+ 2 2
= 80 288
imp 289 6
all 290
imp 291 6
= 20 2
imp 292 293
imp 292 6
= 20 10
imp 295 296
imp 297 6
imp 294 298
imp 299 6
imp 300 6
imp 287 301
imp 302 6
imp 303 6
all 304
imp 305 6
v n15
s 307
+ 308 2
= 309 4
imp 310 6
all 311
imp 312 6
imp 313 85
+ 4 2
= 315 307
imp 316 6
all 317
imp 318 6
v n10
+ 320 58
v n18
= 321 322
v n23
= 57 324
imp 325 6
all 326
imp 327 6
imp 328 148
all 329
all 330
v n21
s 332
* 333 13
s 334
= 153 335
imp 336 6
all 337
imp 338 6
* 2 335
+ 340 67
= 20 341
imp 342 6
all 343
imp 344 6
imp 345 6
imp 339 346
imp 347 6
imp 348 6
imp 331 349
imp 350 6
imp 351 6
imp 108 352
imp 353 6
imp 354 6
all 355
imp 356 6
imp 357 6
all 358
imp 359 6
= 57 307
imp 361 6
all 362
imp 363 6
imp 364 148
all 365
all 366
v n13
s 368
* 369 13
s 370
= 192 371
imp 372 6
all 373
imp 374 6
* 2 371
+ 376 60
= 20 377
imp 378 6
all 379
imp 380 6
imp 381 6
imp 375 382
imp 383 6
imp 384 6
imp 367 385
imp 386 6
imp 387 6
imp 108 388
imp 389 6
imp 390 6
all 391
imp 392 6
imp 393 6
all 394
imp 395 6
imp 396 263
imp 397 6
imp 398 6
imp 360 399
imp 400 6
imp 401 6
imp 323 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 413 6
all 414
imp 415 6
imp 319 416
imp 417 6
imp 314 418
imp 419 6
= 58 257
imp 421 6
imp 420 422
imp 423 6
imp 424 6
imp 306 425
imp 426 6
imp 427 6
all 428
imp 429 6
imp 430 6
all 431
imp 432 6
* 152 77
s 434
= 50 435
imp 436 6
all 437
imp 438 6
v n20
* 2 435
+ 441 13
= 440 442
imp 443 6
all 444
imp 445 6
imp 446 6
imp 439 447
imp 448 6
= 20 257
imp 450 6
imp 449 451
imp 452 6
imp 453 6
imp 433 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
+ 20 13
s 463
+ 464 2
s 59
* 466 60
s 467
= 465 468
imp 469 6
all 470
imp 471 6
* 2 468
+ 473 463
= 67 474
imp 475 6
all 476
imp 477 6
imp 478 6
imp 472 479
imp 480 6
imp 481 6
imp 462 482
imp 483 6
imp 484 6
imp 76 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 55 493
all 494
imp 495 6
imp 48 496
imp 497 6
imp 498 6
imp 29 499
imp 500 6
imp 501 6
all 502
imp 503 6
imp 504 6
all 505
imp 506 6
= 3 35
imp 508 6
all 509
imp 510 6
+ 40 0
= 20 512
imp 513 6
all 514
imp 515 6
imp 516 6
imp 511 517
imp 518 6
v n17
* 152 520
s 521
= 50 522
imp 523 6
all 524
imp 525 6
* 2 522
+ 527 13
= 322 528
imp 529 6
all 530
imp 531 6
imp 532 6
imp 526 533
imp 534 6
imp 535 451
imp 536 6
imp 537 6
imp 433 538
imp 539 6
imp 540 6
all 541
imp 542 6
imp 543 6
all 544
imp 545 6
imp 546 482
imp 547 6
imp 548 6
imp 76 549
imp 550 6
imp 551 6
all 552
imp 553 6
imp 554 6
all 555
imp 556 6
imp 55 557
all 558
imp 559 6
imp 519 560
imp 561 6
imp 562 6
imp 29 563
imp 564 6
imp 565 6
all 566
imp 567 6
imp 568 6
all 569
imp 570 6
s 51
+ 572 2
v n9
= 573 574
imp 575 6
all 576
imp 577 6
imp 578 85
+ 574 2
= 580 51
imp 581 6
all 582
imp 583 6
+ 51 58
= 585 307
= 57 440
imp 587 6
all 588
imp 589 6
imp 590 148
all 591
all 592
s 322
* 594 13
s 595
= 153 596
imp 597 6
all 598
imp 599 6
* 2 596
+ 601 67
= 20 602
imp 603 6
all 604
imp 605 6
imp 606 6
imp 600 607
imp 608 6
imp 609 6
imp 593 610
imp 611 6
imp 612 6
imp 108 613
imp 614 6
imp 615 6
all 616
imp 617 6
imp 618 6
all 619
imp 620 6
= 57 520
imp 622 6
all 623
imp 624 6
imp 625 148
all 626
all 627
* 308 13
s 629
= 192 630
imp 631 6
all 632
imp 633 6
* 2 630
+ 635 60
= 20 636
imp 637 6
all 638
imp 639 6
imp 640 6
imp 634 641
imp 642 6
imp 643 6
imp 628 644
imp 645 6
imp 646 6
imp 108 647
imp 648 6
imp 649 6
all 650
imp 651 6
imp 652 6
all 653
imp 654 6
imp 655 263
imp 656 6
imp 657 6
imp 621 658
imp 659 6
imp 660 6
imp 586 661
imp 662 6
imp 663 6
all 664
imp 665 6
imp 666 6
all 667
imp 668 6
imp 669 6
all 670
imp 671 6
imp 672 6
all 673
imp 674 6
imp 584 675
imp 676 6
imp 579 677
imp 678 6
= 574 288
imp 680 6
all 681
imp 682 6
imp 683 293
imp 683 6
imp 685 296
imp 686 6
imp 684 687
imp 688 6
imp 689 6
imp 679 690
imp 691 6
imp 692 6
all 693
imp 694 6
s 221
v n14
* 696 697
s 698
= 50 699
imp 700 6
all 701
imp 702 6
* 2 699
+ 704 13
= 307 705
imp 706 6
all 707
imp 708 6
imp 709 6
imp 703 710
imp 711 6
= 60 257
imp 713 6
imp 712 714
imp 715 6
imp 716 6
imp 695 717
imp 718 6
imp 719 6
all 720
imp 721 6
imp 722 6
all 723
imp 724 6
* 696 51
s 726
= 50 727
imp 728 6
all 729
imp 730 6
* 2 727
+ 732 13
= 368 733
imp 734 6
all 735
imp 736 6
imp 737 6
imp 731 738
imp 739 6
imp 740 422
imp 741 6
imp 742 6
imp 695 743
imp 744 6
imp 745 6
all 746
imp 747 6
imp 748 6
all 749
imp 750 6
+ 696 2
= 752 11
imp 753 6
all 754
imp 755 6
imp 756 85
= 12 221
imp 758 6
all 759
imp 760 6
+ 11 58
= 762 32
= 57 80
imp 764 6
all 765
imp 766 6
imp 767 148
all 768
all 769
s 697
* 771 13
s 772
= 153 773
imp 774 6
all 775
imp 776 6
* 2 773
+ 778 67
= 20 779
imp 780 6
all 781
imp 782 6
imp 783 6
imp 777 784
imp 785 6
imp 786 6
imp 770 787
imp 788 6
imp 789 6
imp 108 790
imp 791 6
imp 792 6
all 793
imp 794 6
imp 795 6
all 796
imp 797 6
= 57 11
imp 799 6
all 800
imp 801 6
imp 802 148
all 803
all 804
* 95 13
s 806
= 192 807
imp 808 6
all 809
imp 810 6
* 2 807
+ 812 60
= 20 813
imp 814 6
all 815
imp 816 6
imp 817 6
imp 811 818
imp 819 6
imp 820 6
imp 805 821
imp 822 6
imp 823 6
imp 108 824
imp 825 6
imp 826 6
all 827
imp 828 6
imp 829 6
all 830
imp 831 6
imp 832 263
imp 833 6
imp 834 6
imp 798 835
imp 836 6
imp 837 6
imp 763 838
imp 839 6
imp 840 6
all 841
imp 842 6
imp 843 6
all 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 761 852
imp 853 6
imp 757 854
imp 855 6
imp 856 451
imp 857 6
imp 858 6
imp 695 859
imp 860 6
imp 861 6
all 862
imp 863 6
imp 864 6
all 865
imp 866 6
+ 60 13
+ 58 20
* 4 2
+ 869 870
= 868 871
imp 867 872
imp 751 873
imp 725 874
imp 571 875
imp 507 876
imp 9 877
all 878
all 879
all 880
all 881
all 882
all 883
* 696 13
s 885
= 31 886
imp 887 6
all 888
imp 889 6
* 2 886
+ 891 4
= 20 892
imp 893 6
all 894
imp 895 6
imp 896 6
imp 890 897
imp 898 6
= 50 574
imp 900 6
all 901
imp 902 6
= 229 630
imp 904 6
all 905
imp 906 6
+ 635 58
= 20 908
imp 909 6
all 910
imp 911 6
imp 912 6
imp 907 913
imp 914 6
= 50 80
imp 916 6
all 917
imp 918 6
s 324
+ 920 2
= 921 368
imp 922 6
all 923
imp 924 6
imp 925 85
+ 368 2
= 927 324
imp 928 6
all 929
imp 930 6
+ 80 58
v n26
= 932 933
v n31
= 57 935
imp 936 6
all 937
imp 938 6
imp 939 148
all 940
all 941
v n29
s 943
* 944 13
s 945
= 153 946
imp 947 6
all 948
imp 949 6
* 2 946
+ 951 67
= 20 952
imp 953 6
all 954
imp 955 6
imp 956 6
imp 950 957
imp 958 6
imp 959 6
imp 942 960
imp 961 6
imp 962 6
imp 108 963
imp 964 6
imp 965 6
all 966
imp 967 6
imp 968 6
all 969
imp 970 6
= 57 332
imp 972 6
all 973
imp 974 6
imp 975 148
all 976
all 977
* 78 13
s 979
= 192 980
imp 981 6
all 982
imp 983 6
* 2 980
+ 985 60
= 20 986
imp 987 6
all 988
imp 989 6
imp 990 6
imp 984 991
imp 992 6
imp 993 6
imp 978 994
imp 995 6
imp 996 6
imp 108 997
imp 998 6
imp 999 6
all 1000
imp 1001 6
imp 1002 6
all 1003
imp 1004 6
imp 1005 263
imp 1006 6
imp 1007 6
imp 971 1008
imp 1009 6
imp 1010 6
imp 934 1011
imp 1012 6
imp 1013 6
all 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
imp 1019 6
all 1020
imp 1021 6
imp 1022 6
all 1023
imp 1024 6
imp 931 1025
imp 1026 6
imp 926 1027
imp 1028 6
= 368 288
imp 1030 6
all 1031
imp 1032 6
imp 1033 293
imp 1033 6
imp 1035 296
imp 1036 6
imp 1034 1037
imp 1038 6
imp 1039 6
imp 1029 1040
imp 1041 6
imp 1042 6
all 1043
imp 1044 6
= 573 4
imp 1046 6
all 1047
imp 1048 6
imp 1049 85
= 315 51
imp 1051 6
all 1052
imp 1053 6
= 321 307
imp 621 399
imp 1056 6
imp 1057 6
imp 1055 1058
imp 1059 6
imp 1060 6
all 1061
imp 1062 6
imp 1063 6
all 1064
imp 1065 6
imp 1066 6
all 1067
imp 1068 6
imp 1069 6
all 1070
imp 1071 6
imp 1054 1072
imp 1073 6
imp 1050 1074
imp 1075 6
imp 1076 422
imp 1077 6
imp 1078 6
imp 1045 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
all 1085
imp 1086 6
* 152 324
s 1088
= 50 1089
imp 1090 6
all 1091
imp 1092 6
* 2 1089
+ 1094 13
= 183 1095
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
imp 1093 1100
imp 1101 6
imp 1102 451
imp 1103 6
imp 1104 6
imp 1087 1105
imp 1106 6
imp 1107 6
all 1108
imp 1109 6
imp 1110 6
all 1111
imp 1112 6
imp 1113 482
imp 1114 6
imp 1115 6
imp 76 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 6
all 1122
imp 1123 6
imp 919 1124
all 1125
imp 1126 6
imp 915 1127
imp 1128 6
imp 1129 6
imp 29 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 482
imp 1139 6
imp 1140 6
imp 76 1141
imp 1142 6
imp 1143 6
all 1144
imp 1145 6
imp 1146 6
all 1147
imp 1148 6
imp 903 1149
all 1150
imp 1151 6
imp 899 1152
imp 1153 6
imp 1154 6
imp 29 1155
imp 1156 6
imp 1157 6
all 1158
imp 1159 6
imp 1160 6
all 1161
imp 1162 6
= 3 886
imp 1164 6
all 1165
imp 1166 6
+ 891 0
= 20 1168
imp 1169 6
all 1170
imp 1171 6
imp 1172 6
imp 1167 1173
imp 1174 6
* 152 332
s 1176
= 50 1177
imp 1178 6
all 1179
imp 1180 6
* 2 1177
+ 1182 13
= 93 1183
imp 1184 6
all 1185
imp 1186 6
imp 1187 6
imp 1181 1188
imp 1189 6
imp 1190 451
imp 1191 6
imp 1192 6
imp 1087 1193
imp 1194 6
imp 1195 6
all 1196
imp 1197 6
imp 1198 6
all 1199
imp 1200 6
imp 1201 482
imp 1202 6
imp 1203 6
imp 76 1204
imp 1205 6
imp 1206 6
all 1207
imp 1208 6
imp 1209 6
all 1210
imp 1211 6
imp 919 1212
all 1213
imp 1214 6
imp 915 1215
imp 1216 6
imp 1217 6
imp 29 1218
imp 1219 6
imp 1220 6
all 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 482
imp 1227 6
imp 1228 6
imp 76 1229
imp 1230 6
imp 1231 6
all 1232
imp 1233 6
imp 1234 6
all 1235
imp 1236 6
imp 903 1237
all 1238
imp 1239 6
imp 1175 1240
imp 1241 6
imp 1242 6
imp 29 1243
imp 1244 6
imp 1245 6
all 1246
imp 1247 6
imp 1248 6
all 1249
imp 1250 6
= 153 886
imp 1252 6
all 1253
imp 1254 6
+ 891 67
= 20 1256
imp 1257 6
all 1258
imp 1259 6
imp 1260 6
imp 1255 1261
imp 1262 6
s 80
+ 1264 2
= 1265 0
imp 1266 6
all 1267
imp 1268 6
imp 1269 85
+ 0 2
= 1271 80
imp 1272 6
all 1273
imp 1274 6
+ 574 58
= 1276 77
= 153 195
imp 1278 6
all 1279
imp 1280 6
+ 200 67
= 20 1282
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
imp 1281 1287
imp 1288 6
imp 1289 6
imp 190 1290
imp 1291 6
imp 1292 6
imp 108 1293
imp 1294 6
imp 1295 6
all 1296
imp 1297 6
imp 1298 6
all 1299
imp 1300 6
= 57 697
imp 1302 6
all 1303
imp 1304 6
imp 1305 148
all 1306
all 1307
* 572 13
s 1309
= 192 1310
imp 1311 6
all 1312
imp 1313 6
* 2 1310
+ 1315 60
= 20 1316
imp 1317 6
all 1318
imp 1319 6
imp 1320 6
imp 1314 1321
imp 1322 6
imp 1323 6
imp 1308 1324
imp 1325 6
imp 1326 6
imp 108 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 1335 263
imp 1336 6
imp 1337 6
imp 1301 1338
imp 1339 6
imp 1340 6
imp 1277 1341
imp 1342 6
imp 1343 6
all 1344
imp 1345 6
imp 1346 6
all 1347
imp 1348 6
imp 1349 6
all 1350
imp 1351 6
imp 1352 6
all 1353
imp 1354 6
imp 1275 1355
imp 1356 6
imp 1270 1357
imp 1358 6
= 0 288
imp 1360 6
all 1361
imp 1362 6
imp 1363 293
imp 1363 6
imp 1365 296
imp 1366 6
imp 1364 1367
imp 1368 6
imp 1369 6
imp 1359 1370
imp 1371 6
imp 1372 6
all 1373
imp 1374 6
* 152 322
s 1376
= 50 1377
imp 1378 6
all 1379
imp 1380 6
* 2 1377
+ 1382 13
= 77 1383
imp 1384 6
all 1385
imp 1386 6
imp 1387 6
imp 1381 1388
imp 1389 6
imp 1390 451
imp 1391 6
imp 1392 6
imp 1375 1393
imp 1394 6
imp 1395 6
all 1396
imp 1397 6
imp 1398 6
all 1399
imp 1400 6
imp 1401 482
imp 1402 6
imp 1403 6
imp 76 1404
imp 1405 6
imp 1406 6
all 1407
imp 1408 6
imp 1409 6
all 1410
imp 1411 6
imp 903 1412
all 1413
imp 1414 6
imp 1263 1415
imp 1416 6
imp 1417 6
imp 29 1418
imp 1419 6
imp 1420 6
all 1421
imp 1422 6
imp 1423 6
all 1424
imp 1425 6
= 192 886
imp 1427 6
all 1428
imp 1429 6
+ 891 60
= 20 1431
imp 1432 6
all 1433
imp 1434 6
imp 1435 6
imp 1430 1436
imp 1437 6
* 152 80
s 1439
= 50 1440
imp 1441 6
all 1442
imp 1443 6
* 2 1440
+ 1445 13
= 520 1446
imp 1447 6
all 1448
imp 1449 6
imp 1450 6
imp 1444 1451
imp 1452 6
imp 1453 451
imp 1454 6
imp 1455 6
imp 1375 1456
imp 1457 6
imp 1458 6
all 1459
imp 1460 6
imp 1461 6
all 1462
imp 1463 6
imp 1464 482
imp 1465 6
imp 1466 6
imp 76 1467
imp 1468 6
imp 1469 6
all 1470
imp 1471 6
imp 1472 6
all 1473
imp 1474 6
imp 903 1475
all 1476
imp 1477 6
imp 1438 1478
imp 1479 6
imp 1480 6
imp 29 1481
imp 1482 6
imp 1483 6
all 1484
imp 1485 6
imp 1486 6
all 1487
imp 1488 6
= 229 886
imp 1490 6
all 1491
imp 1492 6
+ 891 58
= 20 1494
imp 1495 6
all 1496
imp 1497 6
imp 1498 6
imp 1493 1499
imp 1500 6
= 153 11
imp 1502 6
all 1503
imp 1504 6
imp 1505 85
= 12 67
imp 1507 6
all 1508
imp 1509 6
= 762 221
= 57 368
imp 1512 6
all 1513
imp 1514 6
imp 1515 148
all 1516
all 1517
= 153 35
imp 1519 6
all 1520
imp 1521 6
+ 40 67
= 20 1523
imp 1524 6
all 1525
imp 1526 6
imp 1527 6
imp 1522 1528
imp 1529 6
imp 1530 6
imp 1518 1531
imp 1532 6
imp 1533 6
imp 108 1534
imp 1535 6
imp 1536 6
all 1537
imp 1538 6
imp 1539 6
all 1540
imp 1541 6
imp 1542 835
imp 1543 6
imp 1544 6
imp 1511 1545
imp 1546 6
imp 1547 6
all 1548
imp 1549 6
imp 1550 6
all 1551
imp 1552 6
imp 1553 6
all 1554
imp 1555 6
imp 1556 6
all 1557
imp 1558 6
imp 1510 1559
imp 1560 6
imp 1506 1561
imp 1562 6
imp 1563 451
imp 1564 6
imp 1565 6
imp 1375 1566
imp 1567 6
imp 1568 6
all 1569
imp 1570 6
imp 1571 6
all 1572
imp 1573 6
imp 1574 482
imp 1575 6
imp 1576 6
imp 76 1577
imp 1578 6
imp 1579 6
all 1580
imp 1581 6
imp 1582 6
all 1583
imp 1584 6
imp 903 1585
all 1586
imp 1587 6
imp 1501 1588
imp 1589 6
imp 1590 6
imp 29 1591
imp 1592 6
imp 1593 6
all 1594
imp 1595 6
imp 1596 6
all 1597
imp 1598 6
* 0 2
+ 869 1600
= 868 1601
imp 1599 1602
imp 1489 1603
imp 1426 1604
imp 1251 1605
imp 1163 1606
all 1607
all 1608
all 1609
all 1610
all 1611
imp 884 1612
all 1613
all 1614
all 1615
all 1616
all 1617
all 1618
all 1619"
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
v n13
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
v n16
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
= 147 388
imp 462 76
all 463
imp 464 76
imp 465 428
all 466
all 467
v n19
s 469
* 470 5
s 471
= 199 472
imp 473 76
all 474
imp 475 76
* 1 472
+ 477 114
= 17 478
imp 479 76
all 480
imp 481 76
imp 482 76
imp 476 483
imp 484 76
imp 485 76
imp 468 486
imp 487 76
imp 488 76
imp 403 489
imp 490 76
imp 491 76
all 492
imp 493 76
imp 494 76
all 495
imp 496 76
v n8
= 147 498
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
imp 497 540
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
v n12
s 584
+ 585 1
v n7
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
+ 367 99
v n15
= 598 599
v n20
= 147 601
imp 602 76
all 603
imp 604 76
imp 605 428
all 606
all 607
* 373 5
s 609
= 432 610
imp 611 76
all 612
imp 613 76
* 1 610
+ 615 200
= 17 616
imp 617 76
all 618
imp 619 76
imp 620 76
imp 614 621
imp 622 76
imp 623 76
imp 608 624
imp 625 76
imp 626 76
imp 403 627
imp 628 76
imp 629 76
all 630
imp 631 76
imp 632 76
all 633
imp 634 76
= 147 599
imp 636 76
all 637
imp 638 76
imp 639 428
all 640
all 641
s 375
* 643 5
s 644
= 199 645
imp 646 76
all 647
imp 648 76
* 1 645
+ 650 114
= 17 651
imp 652 76
all 653
imp 654 76
imp 655 76
imp 649 656
imp 657 76
imp 658 76
imp 642 659
imp 660 76
imp 661 76
imp 403 662
imp 663 76
imp 664 76
all 665
imp 666 76
imp 667 76
all 668
imp 669 76
imp 670 540
imp 671 76
imp 672 76
imp 635 673
imp 674 76
imp 675 76
imp 600 676
imp 677 76
imp 678 76
all 679
imp 680 76
imp 681 76
all 682
imp 683 76
imp 684 76
all 685
imp 686 76
imp 687 76
all 688
imp 689 76
imp 597 690
imp 691 76
imp 592 692
imp 693 76
= 99 52
imp 695 76
imp 694 696
imp 697 76
imp 698 76
imp 583 699
imp 700 76
imp 701 76
all 702
imp 703 76
imp 704 76
all 705
imp 706 76
* 201 386
s 708
= 7 709
imp 710 76
all 711
imp 712 76
v n17
* 1 709
+ 715 5
= 714 716
imp 717 76
all 718
imp 719 76
imp 720 76
imp 713 721
imp 722 76
= 17 52
imp 724 76
imp 723 725
imp 726 76
imp 727 76
imp 707 728
imp 729 76
imp 730 76
all 731
imp 732 76
imp 733 76
all 734
imp 735 76
s 18
+ 737 1
s 221
* 739 114
s 740
= 738 741
imp 742 76
all 743
imp 744 76
* 1 741
+ 746 18
= 200 747
imp 748 76
all 749
imp 750 76
imp 751 76
imp 745 752
imp 753 76
imp 754 76
imp 736 755
imp 756 76
imp 757 76
imp 296 758
imp 759 76
imp 760 76
all 761
imp 762 76
imp 763 76
all 764
imp 765 76
imp 371 766
all 767
imp 768 76
imp 366 769
imp 770 76
imp 771 76
imp 332 772
imp 773 76
imp 774 76
all 775
imp 776 76
imp 777 76
all 778
imp 779 76
imp 780 755
imp 781 76
imp 782 76
imp 296 783
imp 784 76
imp 785 76
all 786
imp 787 76
imp 788 76
all 789
imp 790 76
imp 349 791
all 792
imp 793 76
imp 345 794
imp 795 76
imp 796 76
imp 332 797
imp 798 76
imp 799 76
all 800
imp 801 76
imp 802 76
all 803
imp 804 76
imp 805 161
all 806
all 807
all 808
all 809
all 810
s 367
+ 812 1
= 813 506
imp 814 76
all 815
imp 816 76
imp 817 161
+ 506 1
= 819 367
imp 820 76
all 821
imp 822 76
+ 350 99
= 824 375
= 147 372
imp 826 76
all 827
imp 828 76
imp 829 428
all 830
all 831
s 386
* 833 5
s 834
= 432 835
imp 836 76
all 837
imp 838 76
* 1 835
+ 840 200
= 17 841
imp 842 76
all 843
imp 844 76
imp 845 76
imp 839 846
imp 847 76
imp 848 76
imp 832 849
imp 850 76
imp 851 76
imp 403 852
imp 853 76
imp 854 76
all 855
imp 856 76
imp 857 76
all 858
imp 859 76
v n14
= 147 861
imp 862 76
all 863
imp 864 76
imp 865 428
all 866
all 867
* 585 5
s 869
= 199 870
imp 871 76
all 872
imp 873 76
* 1 870
+ 875 114
= 17 876
imp 877 76
all 878
imp 879 76
imp 880 76
imp 874 881
imp 882 76
imp 883 76
imp 868 884
imp 885 76
imp 886 76
imp 403 887
imp 888 76
imp 889 76
all 890
imp 891 76
imp 892 76
all 893
imp 894 76
imp 895 540
imp 896 76
imp 897 76
imp 860 898
imp 899 76
imp 900 76
imp 825 901
imp 902 76
imp 903 76
all 904
imp 905 76
imp 906 76
all 907
imp 908 76
imp 909 76
all 910
imp 911 76
imp 912 76
all 913
imp 914 76
imp 823 915
imp 916 76
imp 818 917
imp 918 76
= 506 565
imp 920 76
all 921
imp 922 76
imp 923 570
imp 923 76
imp 925 573
imp 926 76
imp 924 927
imp 928 76
imp 929 76
imp 919 930
imp 931 76
imp 932 76
all 933
imp 934 76
* 201 367
s 936
= 7 937
imp 938 76
all 939
imp 940 76
v n11
* 1 937
+ 943 5
= 942 944
imp 945 76
all 946
imp 947 76
imp 948 76
imp 941 949
imp 950 76
imp 951 725
imp 952 76
imp 953 76
imp 935 954
imp 955 76
imp 956 76
all 957
imp 958 76
imp 959 76
all 960
imp 961 76
imp 962 755
imp 963 76
imp 964 76
imp 296 965
imp 966 76
imp 967 76
all 968
imp 969 76
imp 970 76
all 971
imp 972 76
imp 349 973
all 974
imp 975 76
imp 345 976
imp 977 76
imp 978 76
imp 332 979
imp 980 76
imp 981 76
all 982
imp 983 76
imp 984 76
all 985
imp 986 76
imp 987 161
all 988
all 989
all 990
all 991
s 942
+ 993 1
= 994 506
imp 995 76
all 996
imp 997 76
imp 998 161
= 819 942
imp 1000 76
all 1001
imp 1002 76
= 824 861
= 147 469
imp 1005 76
all 1006
imp 1007 76
imp 1008 428
all 1009
all 1010
s 714
* 1012 5
s 1013
= 432 1014
imp 1015 76
all 1016
imp 1017 76
* 1 1014
+ 1019 200
= 17 1020
imp 1021 76
all 1022
imp 1023 76
imp 1024 76
imp 1018 1025
imp 1026 76
imp 1027 76
imp 1011 1028
imp 1029 76
imp 1030 76
imp 403 1031
imp 1032 76
imp 1033 76
all 1034
imp 1035 76
imp 1036 76
all 1037
imp 1038 76
imp 1039 898
imp 1040 76
imp 1041 76
imp 1004 1042
imp 1043 76
imp 1044 76
all 1045
imp 1046 76
imp 1047 76
all 1048
imp 1049 76
imp 1050 76
all 1051
imp 1052 76
imp 1053 76
all 1054
imp 1055 76
imp 1003 1056
imp 1057 76
imp 999 1058
imp 1059 76
imp 1060 930
imp 1061 76
imp 1062 76
all 1063
imp 1064 76
= 432 350
imp 1066 76
all 1067
imp 1068 76
imp 1069 161
+ 350 1
= 1071 200
imp 1072 76
all 1073
imp 1074 76
+ 584 99
= 1076 498
= 147 375
imp 1078 76
all 1079
imp 1080 76
imp 1081 428
all 1082
all 1083
* 993 5
s 1085
= 432 1086
imp 1087 76
all 1088
imp 1089 76
* 1 1086
+ 1091 200
= 17 1092
imp 1093 76
all 1094
imp 1095 76
imp 1096 76
imp 1090 1097
imp 1098 76
imp 1099 76
imp 1084 1100
imp 1101 76
imp 1102 76
imp 403 1103
imp 1104 76
imp 1105 76
all 1106
imp 1107 76
imp 1108 76
all 1109
imp 1110 76
= 147 714
imp 1112 76
all 1113
imp 1114 76
imp 1115 428
all 1116
all 1117
s 599
* 1119 5
s 1120
= 199 1121
imp 1122 76
all 1123
imp 1124 76
* 1 1121
+ 1126 114
= 17 1127
imp 1128 76
all 1129
imp 1130 76
imp 1131 76
imp 1125 1132
imp 1133 76
imp 1134 76
imp 1118 1135
imp 1136 76
imp 1137 76
imp 403 1138
imp 1139 76
imp 1140 76
all 1141
imp 1142 76
imp 1143 76
all 1144
imp 1145 76
imp 1146 540
imp 1147 76
imp 1148 76
imp 1111 1149
imp 1150 76
imp 1151 76
imp 1077 1152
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
imp 1075 1166
imp 1167 76
imp 1070 1168
imp 1169 76
imp 1170 725
imp 1171 76
imp 1172 76
imp 1065 1173
imp 1174 76
imp 1175 76
all 1176
imp 1177 76
imp 1178 76
all 1179
imp 1180 76
imp 1181 755
imp 1182 76
imp 1183 76
imp 296 1184
imp 1185 76
imp 1186 76
all 1187
imp 1188 76
imp 1189 76
all 1190
imp 1191 76
imp 349 1192
all 1193
imp 1194 76
imp 345 1195
imp 1196 76
imp 1197 76
imp 332 1198
imp 1199 76
imp 1200 76
all 1201
imp 1202 76
imp 1203 76
all 1204
imp 1205 76
imp 1206 161
all 1207
all 1208
all 1209
s 198
* 1211 5
s 1212
= 333 1213
imp 1214 76
all 1215
imp 1216 76
* 1 1213
+ 1218 99
= 17 1219
imp 1220 76
all 1221
imp 1222 76
imp 1223 76
imp 1217 1224
imp 1225 76
= 7 201
imp 1227 76
all 1228
imp 1229 76
* 812 5
s 1231
= 333 1232
imp 1233 76
all 1234
imp 1235 76
* 1 1232
+ 1237 99
= 17 1238
imp 1239 76
all 1240
imp 1241 76
imp 1242 76
imp 1236 1243
imp 1244 76
= 7 942
imp 1246 76
all 1247
imp 1248 76
+ 470 1
= 1250 375
imp 1251 76
all 1252
imp 1253 76
imp 1254 161
= 381 469
imp 1256 76
all 1257
imp 1258 76
v n22
= 387 1260
v n27
= 147 1262
imp 1263 76
all 1264
imp 1265 76
imp 1266 428
all 1267
all 1268
v n25
s 1270
* 1271 5
s 1272
= 432 1273
imp 1274 76
all 1275
imp 1276 76
* 1 1273
+ 1278 200
= 17 1279
imp 1280 76
all 1281
imp 1282 76
imp 1283 76
imp 1277 1284
imp 1285 76
imp 1286 76
imp 1269 1287
imp 1288 76
imp 1289 76
imp 403 1290
imp 1291 76
imp 1292 76
all 1293
imp 1294 76
imp 1295 76
all 1296
imp 1297 76
imp 1298 543
imp 1299 76
imp 1300 76
imp 1261 1301
imp 1302 76
imp 1303 76
all 1304
imp 1305 76
imp 1306 76
all 1307
imp 1308 76
imp 1309 76
all 1310
imp 1311 76
imp 1312 76
all 1313
imp 1314 76
imp 1259 1315
imp 1316 76
imp 1255 1317
imp 1318 76
imp 1319 578
imp 1320 76
imp 1321 76
all 1322
imp 1323 76
imp 1324 699
imp 1325 76
imp 1326 76
all 1327
imp 1328 76
imp 1329 76
all 1330
imp 1331 76
* 201 714
s 1333
= 7 1334
imp 1335 76
all 1336
imp 1337 76
* 1 1334
+ 1339 5
= 372 1340
imp 1341 76
all 1342
imp 1343 76
imp 1344 76
imp 1338 1345
imp 1346 76
imp 1347 725
imp 1348 76
imp 1349 76
imp 1332 1350
imp 1351 76
imp 1352 76
all 1353
imp 1354 76
imp 1355 76
all 1356
imp 1357 76
imp 1358 755
imp 1359 76
imp 1360 76
imp 296 1361
imp 1362 76
imp 1363 76
all 1364
imp 1365 76
imp 1366 76
all 1367
imp 1368 76
imp 1249 1369
all 1370
imp 1371 76
imp 1245 1372
imp 1373 76
imp 1374 76
imp 332 1375
imp 1376 76
imp 1377 76
all 1378
imp 1379 76
imp 1380 76
all 1381
imp 1382 76
imp 1383 755
imp 1384 76
imp 1385 76
imp 296 1386
imp 1387 76
imp 1388 76
all 1389
imp 1390 76
imp 1391 76
all 1392
imp 1393 76
imp 1230 1394
all 1395
imp 1396 76
imp 1226 1397
imp 1398 76
imp 1399 76
imp 332 1400
imp 1401 76
imp 1402 76
all 1403
imp 1404 76
imp 1405 76
all 1406
imp 1407 76
= 199 509
imp 1409 76
all 1410
imp 1411 76
+ 514 114
= 17 1413
imp 1414 76
all 1415
imp 1416 76
imp 1417 76
imp 1412 1418
imp 1419 76
= 7 587
imp 1421 76
all 1422
imp 1423 76
= 333 870
imp 1425 76
all 1426
imp 1427 76
+ 875 99
= 17 1429
imp 1430 76
all 1431
imp 1432 76
imp 1433 76
imp 1428 1434
imp 1435 76
= 7 375
imp 1437 76
all 1438
imp 1439 76
s 388
+ 1441 1
= 1442 375
imp 1443 76
all 1444
imp 1445 76
imp 1446 161
= 381 388
imp 1448 76
all 1449
imp 1450 76
= 387 433
v n29
= 147 1453
imp 1454 76
all 1455
imp 1456 76
imp 1457 428
all 1458
all 1459
s 1262
* 1461 5
s 1462
= 432 1463
imp 1464 76
all 1465
imp 1466 76
* 1 1463
+ 1468 200
= 17 1469
imp 1470 76
all 1471
imp 1472 76
imp 1473 76
imp 1467 1474
imp 1475 76
imp 1476 76
imp 1460 1477
imp 1478 76
imp 1479 76
imp 403 1480
imp 1481 76
imp 1482 76
all 1483
imp 1484 76
imp 1485 76
all 1486
imp 1487 76
imp 1488 543
imp 1489 76
imp 1490 76
imp 1452 1491
imp 1492 76
imp 1493 76
all 1494
imp 1495 76
imp 1496 76
all 1497
imp 1498 76
imp 1499 76
all 1500
imp 1501 76
imp 1502 76
all 1503
imp 1504 76
imp 1451 1505
imp 1506 76
imp 1447 1507
imp 1508 76
imp 1509 578
imp 1510 76
imp 1511 76
all 1512
imp 1513 76
imp 1514 699
imp 1515 76
imp 1516 76
all 1517
imp 1518 76
imp 1519 76
all 1520
imp 1521 76
* 201 469
s 1523
= 7 1524
imp 1525 76
all 1526
imp 1527 76
* 1 1524
+ 1529 5
= 601 1530
imp 1531 76
all 1532
imp 1533 76
imp 1534 76
imp 1528 1535
imp 1536 76
imp 1537 725
imp 1538 76
imp 1539 76
imp 1522 1540
imp 1541 76
imp 1542 76
all 1543
imp 1544 76
imp 1545 76
all 1546
imp 1547 76
imp 1548 755
imp 1549 76
imp 1550 76
imp 296 1551
imp 1552 76
imp 1553 76
all 1554
imp 1555 76
imp 1556 76
all 1557
imp 1558 76
imp 1440 1559
all 1560
imp 1561 76
imp 1436 1562
imp 1563 76
imp 1564 76
imp 332 1565
imp 1566 76
imp 1567 76
all 1568
imp 1569 76
imp 1570 76
all 1571
imp 1572 76
imp 1573 755
imp 1574 76
imp 1575 76
imp 296 1576
imp 1577 76
imp 1578 76
all 1579
imp 1580 76
imp 1581 76
all 1582
imp 1583 76
imp 1424 1584
all 1585
imp 1586 76
imp 1420 1587
imp 1588 76
imp 1589 76
imp 332 1590
imp 1591 76
imp 1592 76
all 1593
imp 1594 76
imp 1595 76
all 1596
imp 1597 76
s 587
* 1599 5
s 1600
= 333 1601
imp 1602 76
all 1603
imp 1604 76
* 1 1601
+ 1606 99
= 17 1607
imp 1608 76
all 1609
imp 1610 76
imp 1611 76
imp 1605 1612
imp 1613 76
= 7 498
imp 1615 76
all 1616
imp 1617 76
+ 833 1
= 1619 861
imp 1620 76
all 1621
imp 1622 76
imp 1623 161
+ 861 1
= 1625 386
imp 1626 76
all 1627
imp 1628 76
+ 714 99
= 1630 469
= 147 433
imp 1632 76
all 1633
imp 1634 76
imp 1635 428
all 1636
all 1637
s 1260
* 1639 5
s 1640
= 432 1641
imp 1642 76
all 1643
imp 1644 76
* 1 1641
+ 1646 200
= 17 1647
imp 1648 76
all 1649
imp 1650 76
imp 1651 76
imp 1645 1652
imp 1653 76
imp 1654 76
imp 1638 1655
imp 1656 76
imp 1657 76
imp 403 1658
imp 1659 76
imp 1660 76
all 1661
imp 1662 76
imp 1663 76
all 1664
imp 1665 76
= 147 1260
imp 1667 76
all 1668
imp 1669 76
imp 1670 428
all 1671
all 1672
s 601
* 1674 5
s 1675
= 199 1676
imp 1677 76
all 1678
imp 1679 76
* 1 1676
+ 1681 114
= 17 1682
imp 1683 76
all 1684
imp 1685 76
imp 1686 76
imp 1680 1687
imp 1688 76
imp 1689 76
imp 1673 1690
imp 1691 76
imp 1692 76
imp 403 1693
imp 1694 76
imp 1695 76
all 1696
imp 1697 76
imp 1698 76
all 1699
imp 1700 76
imp 1701 540
imp 1702 76
imp 1703 76
imp 1666 1704
imp 1705 76
imp 1706 76
imp 1631 1707
imp 1708 76
imp 1709 76
all 1710
imp 1711 76
imp 1712 76
all 1713
imp 1714 76
imp 1715 76
all 1716
imp 1717 76
imp 1718 76
all 1719
imp 1720 76
imp 1629 1721
imp 1722 76
imp 1624 1723
imp 1724 76
= 861 565
imp 1726 76
all 1727
imp 1728 76
imp 1729 570
imp 1729 76
imp 1731 573
imp 1732 76
imp 1730 1733
imp 1734 76
imp 1735 76
imp 1725 1736
imp 1737 76
imp 1738 76
all 1739
imp 1740 76
+ 643 1
= 1742 587
imp 1743 76
all 1744
imp 1745 76
imp 1746 161
= 593 375
imp 1748 76
all 1749
imp 1750 76
= 598 386
= 432 472
imp 1753 76
all 1754
imp 1755 76
+ 477 200
= 17 1757
imp 1758 76
all 1759
imp 1760 76
imp 1761 76
imp 1756 1762
imp 1763 76
imp 1764 76
imp 468 1765
imp 1766 76
imp 1767 76
imp 403 1768
imp 1769 76
imp 1770 76
all 1771
imp 1772 76
imp 1773 76
all 1774
imp 1775 76
imp 1776 673
imp 1777 76
imp 1778 76
imp 1752 1779
imp 1780 76
imp 1781 76
all 1782
imp 1783 76
imp 1784 76
all 1785
imp 1786 76
imp 1787 76
all 1788
imp 1789 76
imp 1790 76
all 1791
imp 1792 76
imp 1751 1793
imp 1794 76
imp 1747 1795
imp 1796 76
imp 1797 696
imp 1798 76
imp 1799 76
imp 1741 1800
imp 1801 76
imp 1802 76
all 1803
imp 1804 76
imp 1805 76
all 1806
imp 1807 76
* 201 861
s 1809
= 7 1810
imp 1811 76
all 1812
imp 1813 76
* 1 1810
+ 1815 5
= 599 1816
imp 1817 76
all 1818
imp 1819 76
imp 1820 76
imp 1814 1821
imp 1822 76
imp 1823 725
imp 1824 76
imp 1825 76
imp 1808 1826
imp 1827 76
imp 1828 76
all 1829
imp 1830 76
imp 1831 76
all 1832
imp 1833 76
imp 1834 755
imp 1835 76
imp 1836 76
imp 296 1837
imp 1838 76
imp 1839 76
all 1840
imp 1841 76
imp 1842 76
all 1843
imp 1844 76
imp 1618 1845
all 1846
imp 1847 76
imp 1614 1848
imp 1849 76
imp 1850 76
imp 332 1851
imp 1852 76
imp 1853 76
all 1854
imp 1855 76
imp 1856 76
all 1857
imp 1858 76
= 17 8
imp 1860 76
imp 1859 1861
imp 1862 76
imp 1863 76
imp 1598 1864
imp 1865 76
imp 1866 76
all 1867
imp 1868 76
imp 1869 76
all 1870
imp 1871 76
imp 1408 1872
all 1873
all 1874
all 1875
all 1876
all 1877
all 1878
* 201 942
s 1880
= 7 1881
imp 1882 76
all 1883
imp 1884 76
* 1 1881
+ 1886 5
= 584 1887
imp 1888 76
all 1889
imp 1890 76
imp 1891 76
imp 1885 1892
imp 1893 76
imp 1894 725
imp 1895 76
imp 1896 76
imp 1065 1897
imp 1898 76
imp 1899 76
all 1900
imp 1901 76
imp 1902 76
all 1903
imp 1904 76
imp 1905 755
imp 1906 76
imp 1907 76
imp 296 1908
imp 1909 76
imp 1910 76
all 1911
imp 1912 76
imp 1913 76
all 1914
imp 1915 76
imp 1230 1916
all 1917
imp 1918 76
imp 1226 1919
imp 1920 76
imp 1921 76
imp 332 1922
imp 1923 76
imp 1924 76
all 1925
imp 1926 76
imp 1927 76
all 1928
imp 1929 76
= 1742 506
imp 1931 76
all 1932
imp 1933 76
imp 1934 161
= 819 375
imp 1936 76
all 1937
imp 1938 76
= 824 386
imp 1776 898
imp 1941 76
imp 1942 76
imp 1940 1943
imp 1944 76
imp 1945 76
all 1946
imp 1947 76
imp 1948 76
all 1949
imp 1950 76
imp 1951 76
all 1952
imp 1953 76
imp 1954 76
all 1955
imp 1956 76
imp 1939 1957
imp 1958 76
imp 1935 1959
imp 1960 76
imp 1961 930
imp 1962 76
imp 1963 76
all 1964
imp 1965 76
* 201 375
s 1967
= 7 1968
imp 1969 76
all 1970
imp 1971 76
* 1 1968
+ 1973 5
= 861 1974
imp 1975 76
all 1976
imp 1977 76
imp 1978 76
imp 1972 1979
imp 1980 76
imp 1981 725
imp 1982 76
imp 1983 76
imp 1966 1984
imp 1985 76
imp 1986 76
all 1987
imp 1988 76
imp 1989 76
all 1990
imp 1991 76
imp 1992 755
imp 1993 76
imp 1994 76
imp 296 1995
imp 1996 76
imp 1997 76
all 1998
imp 1999 76
imp 2000 76
all 2001
imp 2002 76
imp 1424 2003
all 2004
imp 2005 76
imp 1420 2006
imp 2007 76
imp 2008 76
imp 332 2009
imp 2010 76
imp 2011 76
all 2012
imp 2013 76
imp 2014 76
all 2015
imp 2016 76
s 498
+ 2018 1
= 2019 587
imp 2020 76
all 2021
imp 2022 76
imp 2023 161
= 593 498
imp 2025 76
all 2026
imp 2027 76
= 598 942
= 147 386
imp 2030 76
all 2031
imp 2032 76
imp 2033 428
all 2034
all 2035
s 861
* 2037 5
s 2038
= 432 2039
imp 2040 76
all 2041
imp 2042 76
* 1 2039
+ 2044 200
= 17 2045
imp 2046 76
all 2047
imp 2048 76
imp 2049 76
imp 2043 2050
imp 2051 76
imp 2052 76
imp 2036 2053
imp 2054 76
imp 2055 76
imp 403 2056
imp 2057 76
imp 2058 76
all 2059
imp 2060 76
imp 2061 76
all 2062
imp 2063 76
imp 2064 673
imp 2065 76
imp 2066 76
imp 2029 2067
imp 2068 76
imp 2069 76
all 2070
imp 2071 76
imp 2072 76
all 2073
imp 2074 76
imp 2075 76
all 2076
imp 2077 76
imp 2078 76
all 2079
imp 2080 76
imp 2028 2081
imp 2082 76
imp 2024 2083
imp 2084 76
= 587 565
imp 2086 76
all 2087
imp 2088 76
imp 2089 570
imp 2089 76
imp 2091 573
imp 2092 76
imp 2090 2093
imp 2094 76
imp 2095 76
imp 2085 2096
imp 2097 76
imp 2098 76
all 2099
imp 2100 76
* 507 498
s 2102
= 7 2103
imp 2104 76
all 2105
imp 2106 76
* 1 2103
+ 2108 5
= 350 2109
imp 2110 76
all 2111
imp 2112 76
imp 2113 76
imp 2107 2114
imp 2115 76
imp 2116 725
imp 2117 76
imp 2118 76
imp 2101 2119
imp 2120 76
imp 2121 76
all 2122
imp 2123 76
imp 2124 76
all 2125
imp 2126 76
imp 2127 1861
imp 2128 76
imp 2129 76
imp 2017 2130
imp 2131 76
imp 2132 76
all 2133
imp 2134 76
imp 2135 76
all 2136
imp 2137 76
imp 1930 2138
all 2139
all 2140
all 2141
all 2142
all 2143
= 586 506
imp 2145 76
all 2146
imp 2147 76
imp 2148 161
= 819 584
imp 2150 76
all 2151
imp 2152 76
= 824 599
imp 635 898
imp 2155 76
imp 2156 76
imp 2154 2157
imp 2158 76
imp 2159 76
all 2160
imp 2161 76
imp 2162 76
all 2163
imp 2164 76
imp 2165 76
all 2166
imp 2167 76
imp 2168 76
all 2169
imp 2170 76
imp 2153 2171
imp 2172 76
imp 2149 2173
imp 2174 76
imp 2175 930
imp 2176 76
imp 2177 76
all 2178
imp 2179 76
= 432 367
imp 2181 76
all 2182
imp 2183 76
imp 2184 161
+ 367 1
= 2186 200
imp 2187 76
all 2188
imp 2189 76
+ 375 99
= 2191 498
= 199 835
imp 2193 76
all 2194
imp 2195 76
+ 840 114
= 17 2197
imp 2198 76
all 2199
imp 2200 76
imp 2201 76
imp 2196 2202
imp 2203 76
imp 2204 76
imp 832 2205
imp 2206 76
imp 2207 76
imp 403 2208
imp 2209 76
imp 2210 76
all 2211
imp 2212 76
imp 2213 76
all 2214
imp 2215 76
imp 2216 540
imp 2217 76
imp 2218 76
imp 1111 2219
imp 2220 76
imp 2221 76
imp 2192 2222
imp 2223 76
imp 2224 76
all 2225
imp 2226 76
imp 2227 76
all 2228
imp 2229 76
imp 2230 76
all 2231
imp 2232 76
imp 2233 76
all 2234
imp 2235 76
imp 2190 2236
imp 2237 76
imp 2185 2238
imp 2239 76
imp 2240 725
imp 2241 76
imp 2242 76
imp 2180 2243
imp 2244 76
imp 2245 76
all 2246
imp 2247 76
imp 2248 76
all 2249
imp 2250 76
imp 2251 755
imp 2252 76
imp 2253 76
imp 296 2254
imp 2255 76
imp 2256 76
all 2257
imp 2258 76
imp 2259 76
all 2260
imp 2261 76
imp 1230 2262
all 2263
imp 2264 76
imp 1226 2265
imp 2266 76
imp 2267 76
imp 332 2268
imp 2269 76
imp 2270 76
all 2271
imp 2272 76
imp 2273 76
all 2274
imp 2275 76
+ 2037 1
= 2277 506
imp 2278 76
all 2279
imp 2280 76
imp 2281 161
= 819 861
imp 2283 76
all 2284
imp 2285 76
= 824 714
= 432 1676
imp 2288 76
all 2289
imp 2290 76
+ 1681 200
= 17 2292
imp 2293 76
all 2294
imp 2295 76
imp 2296 76
imp 2291 2297
imp 2298 76
imp 2299 76
imp 1673 2300
imp 2301 76
imp 2302 76
imp 403 2303
imp 2304 76
imp 2305 76
all 2306
imp 2307 76
imp 2308 76
all 2309
imp 2310 76
imp 2311 898
imp 2312 76
imp 2313 76
imp 2287 2314
imp 2315 76
imp 2316 76
all 2317
imp 2318 76
imp 2319 76
all 2320
imp 2321 76
imp 2322 76
all 2323
imp 2324 76
imp 2325 76
all 2326
imp 2327 76
imp 2286 2328
imp 2329 76
imp 2282 2330
imp 2331 76
imp 2332 930
imp 2333 76
imp 2334 76
all 2335
imp 2336 76
= 432 584
imp 2338 76
all 2339
imp 2340 76
imp 2341 161
+ 584 1
= 2343 200
imp 2344 76
all 2345
imp 2346 76
+ 599 99
= 2348 498
= 199 610
imp 2350 76
all 2351
imp 2352 76
+ 615 114
= 17 2354
imp 2355 76
all 2356
imp 2357 76
imp 2358 76
imp 2353 2359
imp 2360 76
imp 2361 76
imp 608 2362
imp 2363 76
imp 2364 76
imp 403 2365
imp 2366 76
imp 2367 76
all 2368
imp 2369 76
imp 2370 76
all 2371
imp 2372 76
imp 2373 540
imp 2374 76
imp 2375 76
imp 1111 2376
imp 2377 76
imp 2378 76
imp 2349 2379
imp 2380 76
imp 2381 76
all 2382
imp 2383 76
imp 2384 76
all 2385
imp 2386 76
imp 2387 76
all 2388
imp 2389 76
imp 2390 76
all 2391
imp 2392 76
imp 2347 2393
imp 2394 76
imp 2342 2395
imp 2396 76
imp 2397 725
imp 2398 76
imp 2399 76
imp 2337 2400
imp 2401 76
imp 2402 76
all 2403
imp 2404 76
imp 2405 76
all 2406
imp 2407 76
imp 2408 755
imp 2409 76
imp 2410 76
imp 296 2411
imp 2412 76
imp 2413 76
all 2414
imp 2415 76
imp 2416 76
all 2417
imp 2418 76
imp 1424 2419
all 2420
imp 2421 76
imp 1420 2422
imp 2423 76
imp 2424 76
imp 332 2425
imp 2426 76
imp 2427 76
all 2428
imp 2429 76
imp 2430 76
all 2431
imp 2432 76
+ 351 1
= 2434 587
imp 2435 76
all 2436
imp 2437 76
imp 2438 161
= 593 350
imp 2440 76
all 2441
imp 2442 76
= 598 584
= 432 1121
imp 2445 76
all 2446
imp 2447 76
+ 1126 200
= 17 2449
imp 2450 76
all 2451
imp 2452 76
imp 2453 76
imp 2448 2454
imp 2455 76
imp 2456 76
imp 1118 2457
imp 2458 76
imp 2459 76
imp 403 2460
imp 2461 76
imp 2462 76
all 2463
imp 2464 76
imp 2465 76
all 2466
imp 2467 76
imp 2468 673
imp 2469 76
imp 2470 76
imp 2444 2471
imp 2472 76
imp 2473 76
all 2474
imp 2475 76
imp 2476 76
all 2477
imp 2478 76
imp 2479 76
all 2480
imp 2481 76
imp 2482 76
all 2483
imp 2484 76
imp 2443 2485
imp 2486 76
imp 2439 2487
imp 2488 76
imp 2489 2096
imp 2490 76
imp 2491 76
all 2492
imp 2493 76
+ 507 1
= 2495 587
imp 2496 76
all 2497
imp 2498 76
imp 2499 161
= 593 506
imp 2501 76
all 2502
imp 2503 76
= 598 350
= 432 870
imp 2506 76
all 2507
imp 2508 76
+ 875 200
= 17 2510
imp 2511 76
all 2512
imp 2513 76
imp 2514 76
imp 2509 2515
imp 2516 76
imp 2517 76
imp 868 2518
imp 2519 76
imp 2520 76
imp 403 2521
imp 2522 76
imp 2523 76
all 2524
imp 2525 76
imp 2526 76
all 2527
imp 2528 76
imp 2529 673
imp 2530 76
imp 2531 76
imp 2505 2532
imp 2533 76
imp 2534 76
all 2535
imp 2536 76
imp 2537 76
all 2538
imp 2539 76
imp 2540 76
all 2541
imp 2542 76
imp 2543 76
all 2544
imp 2545 76
imp 2504 2546
imp 2547 76
imp 2500 2548
imp 2549 76
imp 2550 725
imp 2551 76
imp 2552 76
imp 2494 2553
imp 2554 76
imp 2555 76
all 2556
imp 2557 76
imp 2558 76
all 2559
imp 2560 76
imp 2561 1861
imp 2562 76
imp 2563 76
imp 2433 2564
imp 2565 76
imp 2566 76
all 2567
imp 2568 76
imp 2569 76
all 2570
imp 2571 76
imp 2276 2572
all 2573
all 2574
all 2575
all 2576
+ 1599 1
= 2578 1086
imp 2579 76
all 2580
imp 2581 76
+ 1091 587
= 17 2583
imp 2584 76
all 2585
imp 2586 76
imp 2587 76
imp 2582 2588
imp 2589 76
= 7 584
imp 2591 76
all 2592
imp 2593 76
= 1250 386
imp 2595 76
all 2596
imp 2597 76
imp 2598 161
+ 386 1
= 2600 469
imp 2601 76
all 2602
imp 2603 76
+ 469 99
= 2605 1260
= 199 1641
imp 2607 76
all 2608
imp 2609 76
+ 1646 114
= 17 2611
imp 2612 76
all 2613
imp 2614 76
imp 2615 76
imp 2610 2616
imp 2617 76
imp 2618 76
imp 1638 2619
imp 2620 76
imp 2621 76
imp 403 2622
imp 2623 76
imp 2624 76
all 2625
imp 2626 76
imp 2627 76
all 2628
imp 2629 76
imp 2630 540
imp 2631 76
imp 2632 76
imp 1298 2633
imp 2634 76
imp 2635 76
imp 2606 2636
imp 2637 76
imp 2638 76
all 2639
imp 2640 76
imp 2641 76
all 2642
imp 2643 76
imp 2644 76
all 2645
imp 2646 76
imp 2647 76
all 2648
imp 2649 76
imp 2604 2650
imp 2651 76
imp 2599 2652
imp 2653 76
= 386 565
imp 2655 76
all 2656
imp 2657 76
imp 2658 570
imp 2658 76
imp 2660 573
imp 2661 76
imp 2659 2662
imp 2663 76
imp 2664 76
imp 2654 2665
imp 2666 76
imp 2667 76
all 2668
imp 2669 76
+ 1119 1
= 2671 587
imp 2672 76
all 2673
imp 2674 76
imp 2675 161
= 593 599
imp 2677 76
all 2678
imp 2679 76
= 598 372
v n23
= 147 2682
imp 2683 76
all 2684
imp 2685 76
imp 2686 428
all 2687
all 2688
* 1441 5
s 2690
= 432 2691
imp 2692 76
all 2693
imp 2694 76
* 1 2691
+ 2696 200
= 17 2697
imp 2698 76
all 2699
imp 2700 76
imp 2701 76
imp 2695 2702
imp 2703 76
imp 2704 76
imp 2689 2705
imp 2706 76
imp 2707 76
imp 403 2708
imp 2709 76
imp 2710 76
all 2711
imp 2712 76
imp 2713 76
all 2714
imp 2715 76
imp 2716 673
imp 2717 76
imp 2718 76
imp 2681 2719
imp 2720 76
imp 2721 76
all 2722
imp 2723 76
imp 2724 76
all 2725
imp 2726 76
imp 2727 76
all 2728
imp 2729 76
imp 2730 76
all 2731
imp 2732 76
imp 2680 2733
imp 2734 76
imp 2676 2735
imp 2736 76
imp 2737 696
imp 2738 76
imp 2739 76
imp 2670 2740
imp 2741 76
imp 2742 76
all 2743
imp 2744 76
imp 2745 76
all 2746
imp 2747 76
imp 2748 1540
imp 2749 76
imp 2750 76
all 2751
imp 2752 76
imp 2753 76
all 2754
imp 2755 76
imp 2756 755
imp 2757 76
imp 2758 76
imp 296 2759
imp 2760 76
imp 2761 76
all 2762
imp 2763 76
imp 2764 76
all 2765
imp 2766 76
imp 2594 2767
all 2768
imp 2769 76
imp 2590 2770
imp 2771 76
imp 2772 76
imp 332 2773
imp 2774 76
imp 2775 76
all 2776
imp 2777 76
imp 2778 76
all 2779
imp 2780 76
= 2495 1086
imp 2782 76
all 2783
imp 2784 76
+ 1091 506
= 17 2786
imp 2787 76
all 2788
imp 2789 76
imp 2790 76
imp 2785 2791
imp 2792 76
imp 2748 1350
imp 2794 76
imp 2795 76
all 2796
imp 2797 76
imp 2798 76
all 2799
imp 2800 76
imp 2801 755
imp 2802 76
imp 2803 76
imp 296 2804
imp 2805 76
imp 2806 76
all 2807
imp 2808 76
imp 2809 76
all 2810
imp 2811 76
imp 2594 2812
all 2813
imp 2814 76
imp 2793 2815
imp 2816 76
imp 2817 76
imp 332 2818
imp 2819 76
imp 2820 76
all 2821
imp 2822 76
imp 2823 76
all 2824
imp 2825 76
= 586 350
imp 2827 76
all 2828
imp 2829 76
imp 2830 161
= 1071 584
imp 2832 76
all 2833
imp 2834 76
= 1076 599
imp 635 1149
imp 2837 76
imp 2838 76
imp 2836 2839
imp 2840 76
imp 2841 76
all 2842
imp 2843 76
imp 2844 76
all 2845
imp 2846 76
imp 2847 76
all 2848
imp 2849 76
imp 2850 76
all 2851
imp 2852 76
imp 2835 2853
imp 2854 76
imp 2831 2855
imp 2856 76
= 350 565
imp 2858 76
all 2859
imp 2860 76
imp 2861 570
imp 2861 76
imp 2863 573
imp 2864 76
imp 2862 2865
imp 2866 76
imp 2867 76
imp 2857 2868
imp 2869 76
imp 2870 76
all 2871
imp 2872 76
* 2018 861
s 2874
= 7 2875
imp 2876 76
all 2877
imp 2878 76
* 1 2875
+ 2880 5
= 599 2881
imp 2882 76
all 2883
imp 2884 76
imp 2885 76
imp 2879 2886
imp 2887 76
= 114 52
imp 2889 76
imp 2888 2890
imp 2891 76
imp 2892 76
imp 2873 2893
imp 2894 76
imp 2895 76
all 2896
imp 2897 76
imp 2898 76
all 2899
imp 2900 76
* 2018 584
s 2902
= 7 2903
imp 2904 76
all 2905
imp 2906 76
* 1 2903
+ 2908 5
= 375 2909
imp 2910 76
all 2911
imp 2912 76
imp 2913 76
imp 2907 2914
imp 2915 76
imp 2916 696
imp 2917 76
imp 2918 76
imp 2873 2919
imp 2920 76
imp 2921 76
all 2922
imp 2923 76
imp 2924 76
all 2925
imp 2926 76
= 2019 316
imp 2928 76
all 2929
imp 2930 76
imp 2931 161
= 317 498
imp 2933 76
all 2934
imp 2935 76
+ 316 99
= 2937 942
= 147 316
imp 2939 76
all 2940
imp 2941 76
imp 2942 428
all 2943
all 2944
* 390 5
s 2946
= 199 2947
imp 2948 76
all 2949
imp 2950 76
* 1 2947
+ 2952 114
= 17 2953
imp 2954 76
all 2955
imp 2956 76
imp 2957 76
imp 2951 2958
imp 2959 76
imp 2960 76
imp 2945 2961
imp 2962 76
imp 2963 76
imp 403 2964
imp 2965 76
imp 2966 76
all 2967
imp 2968 76
imp 2969 76
all 2970
imp 2971 76
imp 2972 540
imp 2973 76
imp 2974 76
imp 2064 2975
imp 2976 76
imp 2977 76
imp 2938 2978
imp 2979 76
imp 2980 76
all 2981
imp 2982 76
imp 2983 76
all 2984
imp 2985 76
imp 2986 76
all 2987
imp 2988 76
imp 2989 76
all 2990
imp 2991 76
imp 2936 2992
imp 2993 76
imp 2932 2994
imp 2995 76
imp 2996 725
imp 2997 76
imp 2998 76
imp 2873 2999
imp 3000 76
imp 3001 76
all 3002
imp 3003 76
imp 3004 76
all 3005
imp 3006 76
+ 114 5
+ 99 17
* 587 1
+ 3009 3010
= 3008 3011
imp 3007 3012
imp 2927 3013
imp 2901 3014
imp 2826 3015
imp 2781 3016
imp 2499 3017
all 3018
all 3019
all 3020
all 3021
all 3022
all 3023
* 2018 5
s 3025
= 2578 3026
imp 3027 76
all 3028
imp 3029 76
* 1 3026
+ 3031 587
= 17 3032
imp 3033 76
all 3034
imp 3035 76
imp 3036 76
imp 3030 3037
imp 3038 76
= 7 350
imp 3040 76
all 3041
imp 3042 76
= 333 1121
imp 3044 76
all 3045
imp 3046 76
+ 1126 99
= 17 3048
imp 3049 76
all 3050
imp 3051 76
imp 3052 76
imp 3047 3053
imp 3054 76
= 7 386
imp 3056 76
all 3057
imp 3058 76
s 2682
+ 3060 1
= 3061 375
imp 3062 76
all 3063
imp 3064 76
imp 3065 161
= 381 2682
imp 3067 76
all 3068
imp 3069 76
= 387 404
v n31
= 147 3072
imp 3073 76
all 3074
imp 3075 76
imp 3076 428
all 3077
all 3078
s 1453
* 3080 5
s 3081
= 432 3082
imp 3083 76
all 3084
imp 3085 76
* 1 3082
+ 3087 200
= 17 3088
imp 3089 76
all 3090
imp 3091 76
imp 3092 76
imp 3086 3093
imp 3094 76
imp 3095 76
imp 3079 3096
imp 3097 76
imp 3098 76
imp 403 3099
imp 3100 76
imp 3101 76
all 3102
imp 3103 76
imp 3104 76
all 3105
imp 3106 76
imp 3107 543
imp 3108 76
imp 3109 76
imp 3071 3110
imp 3111 76
imp 3112 76
all 3113
imp 3114 76
imp 3115 76
all 3116
imp 3117 76
imp 3118 76
all 3119
imp 3120 76
imp 3121 76
all 3122
imp 3123 76
imp 3070 3124
imp 3125 76
imp 3066 3126
imp 3127 76
imp 3128 578
imp 3129 76
imp 3130 76
all 3131
imp 3132 76
imp 3133 699
imp 3134 76
imp 3135 76
all 3136
imp 3137 76
imp 3138 76
all 3139
imp 3140 76
* 201 2682
s 3142
= 7 3143
imp 3144 76
all 3145
imp 3146 76
* 1 3143
+ 3148 5
= 433 3149
imp 3150 76
all 3151
imp 3152 76
imp 3153 76
imp 3147 3154
imp 3155 76
imp 3156 725
imp 3157 76
imp 3158 76
imp 3141 3159
imp 3160 76
imp 3161 76
all 3162
imp 3163 76
imp 3164 76
all 3165
imp 3166 76
imp 3167 755
imp 3168 76
imp 3169 76
imp 296 3170
imp 3171 76
imp 3172 76
all 3173
imp 3174 76
imp 3175 76
all 3176
imp 3177 76
imp 3059 3178
all 3179
imp 3180 76
imp 3055 3181
imp 3182 76
imp 3183 76
imp 332 3184
imp 3185 76
imp 3186 76
all 3187
imp 3188 76
imp 3189 76
all 3190
imp 3191 76
imp 3192 755
imp 3193 76
imp 3194 76
imp 296 3195
imp 3196 76
imp 3197 76
all 3198
imp 3199 76
imp 3200 76
all 3201
imp 3202 76
imp 3043 3203
all 3204
imp 3205 76
imp 3039 3206
imp 3207 76
imp 3208 76
imp 332 3209
imp 3210 76
imp 3211 76
all 3212
imp 3213 76
imp 3214 76
all 3215
imp 3216 76
= 2495 3026
imp 3218 76
all 3219
imp 3220 76
+ 3031 506
= 17 3222
imp 3223 76
all 3224
imp 3225 76
imp 3226 76
imp 3221 3227
imp 3228 76
* 201 388
s 3230
= 7 3231
imp 3232 76
all 3233
imp 3234 76
* 1 3231
+ 3236 5
= 1260 3237
imp 3238 76
all 3239
imp 3240 76
imp 3241 76
imp 3235 3242
imp 3243 76
imp 3244 725
imp 3245 76
imp 3246 76
imp 3141 3247
imp 3248 76
imp 3249 76
all 3250
imp 3251 76
imp 3252 76
all 3253
imp 3254 76
imp 3255 755
imp 3256 76
imp 3257 76
imp 296 3258
imp 3259 76
imp 3260 76
all 3261
imp 3262 76
imp 3263 76
all 3264
imp 3265 76
imp 3059 3266
all 3267
imp 3268 76
imp 3055 3269
imp 3270 76
imp 3271 76
imp 332 3272
imp 3273 76
imp 3274 76
all 3275
imp 3276 76
imp 3277 76
all 3278
imp 3279 76
imp 3280 755
imp 3281 76
imp 3282 76
imp 296 3283
imp 3284 76
imp 3285 76
all 3286
imp 3287 76
imp 3288 76
all 3289
imp 3290 76
imp 3043 3291
all 3292
imp 3293 76
imp 3229 3294
imp 3295 76
imp 3296 76
imp 332 3297
imp 3298 76
imp 3299 76
all 3300
imp 3301 76
imp 3302 76
all 3303
imp 3304 76
= 432 3026
imp 3306 76
all 3307
imp 3308 76
+ 3031 200
= 17 3310
imp 3311 76
all 3312
imp 3313 76
imp 3314 76
imp 3309 3315
imp 3316 76
= 1619 506
imp 3318 76
all 3319
imp 3320 76
imp 3321 161
= 819 386
imp 3323 76
all 3324
imp 3325 76
= 824 469
imp 1666 898
imp 3328 76
imp 3329 76
imp 3327 3330
imp 3331 76
imp 3332 76
all 3333
imp 3334 76
imp 3335 76
all 3336
imp 3337 76
imp 3338 76
all 3339
imp 3340 76
imp 3341 76
all 3342
imp 3343 76
imp 3326 3344
imp 3345 76
imp 3322 3346
imp 3347 76
imp 3348 930
imp 3349 76
imp 3350 76
all 3351
imp 3352 76
* 201 372
s 3354
= 7 3355
imp 3356 76
all 3357
imp 3358 76
* 1 3355
+ 3360 5
= 469 3361
imp 3362 76
all 3363
imp 3364 76
imp 3365 76
imp 3359 3366
imp 3367 76
imp 3368 725
imp 3369 76
imp 3370 76
imp 3353 3371
imp 3372 76
imp 3373 76
all 3374
imp 3375 76
imp 3376 76
all 3377
imp 3378 76
imp 3379 755
imp 3380 76
imp 3381 76
imp 296 3382
imp 3383 76
imp 3384 76
all 3385
imp 3386 76
imp 3387 76
all 3388
imp 3389 76
imp 3043 3390
all 3391
imp 3392 76
imp 3317 3393
imp 3394 76
imp 3395 76
imp 332 3396
imp 3397 76
imp 3398 76
all 3399
imp 3400 76
imp 3401 76
all 3402
imp 3403 76
= 199 3026
imp 3405 76
all 3406
imp 3407 76
+ 3031 114
= 17 3409
imp 3410 76
all 3411
imp 3412 76
imp 3413 76
imp 3408 3414
imp 3415 76
imp 3353 728
imp 3417 76
imp 3418 76
all 3419
imp 3420 76
imp 3421 76
all 3422
imp 3423 76
imp 3424 755
imp 3425 76
imp 3426 76
imp 296 3427
imp 3428 76
imp 3429 76
all 3430
imp 3431 76
imp 3432 76
all 3433
imp 3434 76
imp 3043 3435
all 3436
imp 3437 76
imp 3416 3438
imp 3439 76
imp 3440 76
imp 332 3441
imp 3442 76
imp 3443 76
all 3444
imp 3445 76
imp 3446 76
all 3447
imp 3448 76
= 333 3026
imp 3450 76
all 3451
imp 3452 76
+ 3031 99
= 17 3454
imp 3455 76
all 3456
imp 3457 76
imp 3458 76
imp 3453 3459
imp 3460 76
= 432 316
imp 3462 76
all 3463
imp 3464 76
imp 3465 161
= 317 200
imp 3467 76
all 3468
imp 3469 76
= 2937 498
imp 1111 2975
imp 3472 76
imp 3473 76
imp 3471 3474
imp 3475 76
imp 3476 76
all 3477
imp 3478 76
imp 3479 76
all 3480
imp 3481 76
imp 3482 76
all 3483
imp 3484 76
imp 3485 76
all 3486
imp 3487 76
imp 3470 3488
imp 3489 76
imp 3466 3490
imp 3491 76
imp 3492 725
imp 3493 76
imp 3494 76
imp 3353 3495
imp 3496 76
imp 3497 76
all 3498
imp 3499 76
imp 3500 76
all 3501
imp 3502 76
imp 3503 755
imp 3504 76
imp 3505 76
imp 296 3506
imp 3507 76
imp 3508 76
all 3509
imp 3510 76
imp 3511 76
all 3512
imp 3513 76
imp 3043 3514
all 3515
imp 3516 76
imp 3461 3517
imp 3518 76
imp 3519 76
imp 332 3520
imp 3521 76
imp 3522 76
all 3523
imp 3524 76
imp 3525 76
all 3526
imp 3527 76
* 506 1
+ 3009 3529
= 3008 3530
imp 3528 3531
imp 3449 3532
imp 3404 3533
imp 3305 3534
imp 3217 3535
all 3536
all 3537
all 3538
all 3539
all 3540
imp 3024 3541
= 2495 1599
imp 3543 76
all 3544
imp 3545 76
imp 3546 3017
all 3547
all 3548
all 3549
all 3550
all 3551
all 3552
s 2018
* 3554 5
s 3555
= 2578 3556
imp 3557 76
all 3558
imp 3559 76
* 1 3556
+ 3561 587
= 17 3562
imp 3563 76
all 3564
imp 3565 76
imp 3566 76
imp 3560 3567
imp 3568 76
= 7 351
imp 3570 76
all 3571
imp 3572 76
imp 3573 3203
all 3574
imp 3575 76
imp 3569 3576
imp 3577 76
imp 3578 76
imp 332 3579
imp 3580 76
imp 3581 76
all 3582
imp 3583 76
imp 3584 76
all 3585
imp 3586 76
= 2495 3556
imp 3588 76
all 3589
imp 3590 76
+ 3561 506
= 17 3592
imp 3593 76
all 3594
imp 3595 76
imp 3596 76
imp 3591 3597
imp 3598 76
imp 3573 3291
all 3600
imp 3601 76
imp 3599 3602
imp 3603 76
imp 3604 76
imp 332 3605
imp 3606 76
imp 3607 76
all 3608
imp 3609 76
imp 3610 76
all 3611
imp 3612 76
= 432 3556
imp 3614 76
all 3615
imp 3616 76
+ 3561 200
= 17 3618
imp 3619 76
all 3620
imp 3621 76
imp 3622 76
imp 3617 3623
imp 3624 76
imp 3573 3390
all 3626
imp 3627 76
imp 3625 3628
imp 3629 76
imp 3630 76
imp 332 3631
imp 3632 76
imp 3633 76
all 3634
imp 3635 76
imp 3636 76
all 3637
imp 3638 76
= 199 3556
imp 3640 76
all 3641
imp 3642 76
+ 3561 114
= 17 3644
imp 3645 76
all 3646
imp 3647 76
imp 3648 76
imp 3643 3649
imp 3650 76
imp 3573 3435
all 3652
imp 3653 76
imp 3651 3654
imp 3655 76
imp 3656 76
imp 332 3657
imp 3658 76
imp 3659 76
all 3660
imp 3661 76
imp 3662 76
all 3663
imp 3664 76
= 333 3556
imp 3666 76
all 3667
imp 3668 76
+ 3561 99
= 17 3670
imp 3671 76
all 3672
imp 3673 76
imp 3674 76
imp 3669 3675
imp 3676 76
imp 3573 3514
all 3678
imp 3679 76
imp 3677 3680
imp 3681 76
imp 3682 76
imp 332 3683
imp 3684 76
imp 3685 76
all 3686
imp 3687 76
imp 3688 76
all 3689
imp 3690 76
imp 3691 3531
imp 3665 3692
imp 3639 3693
imp 3613 3694
imp 3587 3695
all 3696
all 3697
all 3698
all 3699
all 3700
imp 3553 3701
imp 3542 3702
all 3703
= 2495 0
imp 3705 76
all 3706
imp 3707 76
= 2578 1232
imp 3709 76
all 3710
imp 3711 76
+ 1237 587
= 17 3713
imp 3714 76
all 3715
imp 3716 76
imp 3717 76
imp 3712 3718
imp 3719 76
= 374 386
imp 3721 76
all 3722
imp 3723 76
imp 3724 161
= 2600 372
imp 3726 76
all 3727
imp 3728 76
= 2605 388
imp 461 2633
imp 3731 76
imp 3732 76
imp 3730 3733
imp 3734 76
imp 3735 76
all 3736
imp 3737 76
imp 3738 76
all 3739
imp 3740 76
imp 3741 76
all 3742
imp 3743 76
imp 3744 76
all 3745
imp 3746 76
imp 3729 3747
imp 3748 76
imp 3725 3749
imp 3750 76
imp 3751 2665
imp 3752 76
imp 3753 76
all 3754
imp 3755 76
imp 3756 2740
imp 3757 76
imp 3758 76
all 3759
imp 3760 76
imp 3761 76
all 3762
imp 3763 76
imp 3764 3371
imp 3765 76
imp 3766 76
all 3767
imp 3768 76
imp 3769 76
all 3770
imp 3771 76
imp 3772 755
imp 3773 76
imp 3774 76
imp 296 3775
imp 3776 76
imp 3777 76
all 3778
imp 3779 76
imp 3780 76
all 3781
imp 3782 76
imp 1249 3783
all 3784
imp 3785 76
imp 3720 3786
imp 3787 76
imp 3788 76
imp 332 3789
imp 3790 76
imp 3791 76
all 3792
imp 3793 76
imp 3794 76
all 3795
imp 3796 76
= 2495 1232
imp 3798 76
all 3799
imp 3800 76
+ 1237 506
= 17 3802
imp 3803 76
all 3804
imp 3805 76
imp 3806 76
imp 3801 3807
imp 3808 76
imp 3764 728
imp 3810 76
imp 3811 76
all 3812
imp 3813 76
imp 3814 76
all 3815
imp 3816 76
imp 3817 755
imp 3818 76
imp 3819 76
imp 296 3820
imp 3821 76
imp 3822 76
all 3823
imp 3824 76
imp 3825 76
all 3826
imp 3827 76
imp 1249 3828
all 3829
imp 3830 76
imp 3809 3831
imp 3832 76
imp 3833 76
imp 332 3834
imp 3835 76
imp 3836 76
all 3837
imp 3838 76
imp 3839 76
all 3840
imp 3841 76
= 994 350
imp 3843 76
all 3844
imp 3845 76
imp 3846 161
= 1071 942
imp 3848 76
all 3849
imp 3850 76
= 1076 861
imp 1039 1149
imp 3853 76
imp 3854 76
imp 3852 3855
imp 3856 76
imp 3857 76
all 3858
imp 3859 76
imp 3860 76
all 3861
imp 3862 76
imp 3863 76
all 3864
imp 3865 76
imp 3866 76
all 3867
imp 3868 76
imp 3851 3869
imp 3870 76
imp 3847 3871
imp 3872 76
imp 3873 2868
imp 3874 76
imp 3875 76
all 3876
imp 3877 76
* 2018 375
s 3879
= 7 3880
imp 3881 76
all 3882
imp 3883 76
* 1 3880
+ 3885 5
= 861 3886
imp 3887 76
all 3888
imp 3889 76
imp 3890 76
imp 3884 3891
imp 3892 76
imp 3893 2890
imp 3894 76
imp 3895 76
imp 3878 3896
imp 3897 76
imp 3898 76
all 3899
imp 3900 76
imp 3901 76
all 3902
imp 3903 76
* 2018 942
s 3905
= 7 3906
imp 3907 76
all 3908
imp 3909 76
* 1 3906
+ 3911 5
= 584 3912
imp 3913 76
all 3914
imp 3915 76
imp 3916 76
imp 3910 3917
imp 3918 76
imp 3919 696
imp 3920 76
imp 3921 76
imp 3878 3922
imp 3923 76
imp 3924 76
all 3925
imp 3926 76
imp 3927 76
all 3928
imp 3929 76
imp 3878 2999
imp 3931 76
imp 3932 76
all 3933
imp 3934 76
imp 3935 76
all 3936
imp 3937 76
imp 3938 3531
imp 3930 3939
imp 3904 3940
imp 3842 3941
imp 3797 3942
imp 3708 3943
all 3944
all 3945
all 3946
all 3947
all 3948
all 3949
= 2578 319
imp 3951 76
all 3952
imp 3953 76
+ 324 587
= 17 3955
imp 3956 76
all 3957
imp 3958 76
imp 3959 76
imp 3954 3960
imp 3961 76
= 333 2039
imp 3963 76
all 3964
imp 3965 76
+ 2044 99
= 17 3967
imp 3968 76
all 3969
imp 3970 76
imp 3971 76
imp 3966 3972
imp 3973 76
= 7 599
imp 3975 76
all 3976
imp 3977 76
+ 1639 1
= 3979 375
imp 3980 76
all 3981
imp 3982 76
imp 3983 161
= 381 1260
imp 3985 76
all 3986
imp 3987 76
= 387 1270
v n30
= 147 3990
imp 3991 76
all 3992
imp 3993 76
imp 3994 428
all 3995
all 3996
v n28
s 3998
* 3999 5
s 4000
= 432 4001
imp 4002 76
all 4003
imp 4004 76
* 1 4001
+ 4006 200
= 17 4007
imp 4008 76
all 4009
imp 4010 76
imp 4011 76
imp 4005 4012
imp 4013 76
imp 4014 76
imp 3997 4015
imp 4016 76
imp 4017 76
imp 403 4018
imp 4019 76
imp 4020 76
all 4021
imp 4022 76
imp 4023 76
all 4024
imp 4025 76
imp 4026 543
imp 4027 76
imp 4028 76
imp 3989 4029
imp 4030 76
imp 4031 76
all 4032
imp 4033 76
imp 4034 76
all 4035
imp 4036 76
imp 4037 76
all 4038
imp 4039 76
imp 4040 76
all 4041
imp 4042 76
imp 3988 4043
imp 4044 76
imp 3984 4045
imp 4046 76
imp 4047 578
imp 4048 76
imp 4049 76
all 4050
imp 4051 76
imp 4052 699
imp 4053 76
imp 4054 76
all 4055
imp 4056 76
imp 4057 76
all 4058
imp 4059 76
* 201 1260
s 4061
= 7 4062
imp 4063 76
all 4064
imp 4065 76
* 1 4062
+ 4067 5
= 2682 4068
imp 4069 76
all 4070
imp 4071 76
imp 4072 76
imp 4066 4073
imp 4074 76
imp 4075 725
imp 4076 76
imp 4077 76
imp 4060 4078
imp 4079 76
imp 4080 76
all 4081
imp 4082 76
imp 4083 76
all 4084
imp 4085 76
imp 4086 755
imp 4087 76
imp 4088 76
imp 296 4089
imp 4090 76
imp 4091 76
all 4092
imp 4093 76
imp 4094 76
all 4095
imp 4096 76
imp 3978 4097
all 4098
imp 4099 76
imp 3974 4100
imp 4101 76
imp 4102 76
imp 332 4103
imp 4104 76
imp 4105 76
all 4106
imp 4107 76
imp 4108 76
all 4109
imp 4110 76
imp 4111 755
imp 4112 76
imp 4113 76
imp 296 4114
imp 4115 76
imp 4116 76
all 4117
imp 4118 76
imp 4119 76
all 4120
imp 4121 76
imp 349 4122
all 4123
imp 4124 76
imp 3962 4125
imp 4126 76
imp 4127 76
imp 332 4128
imp 4129 76
imp 4130 76
all 4131
imp 4132 76
imp 4133 76
all 4134
imp 4135 76
= 2495 319
imp 4137 76
all 4138
imp 4139 76
+ 324 506
= 17 4141
imp 4142 76
all 4143
imp 4144 76
imp 4145 76
imp 4140 4146
imp 4147 76
* 201 601
s 4149
= 7 4150
imp 4151 76
all 4152
imp 4153 76
* 1 4150
+ 4155 5
= 388 4156
imp 4157 76
all 4158
imp 4159 76
imp 4160 76
imp 4154 4161
imp 4162 76
imp 4163 725
imp 4164 76
imp 4165 76
imp 4060 4166
imp 4167 76
imp 4168 76
all 4169
imp 4170 76
imp 4171 76
all 4172
imp 4173 76
imp 4174 755
imp 4175 76
imp 4176 76
imp 296 4177
imp 4178 76
imp 4179 76
all 4180
imp 4181 76
imp 4182 76
all 4183
imp 4184 76
imp 3978 4185
all 4186
imp 4187 76
imp 3974 4188
imp 4189 76
imp 4190 76
imp 332 4191
imp 4192 76
imp 4193 76
all 4194
imp 4195 76
imp 4196 76
all 4197
imp 4198 76
imp 4199 755
imp 4200 76
imp 4201 76
imp 296 4202
imp 4203 76
imp 4204 76
all 4205
imp 4206 76
imp 4207 76
all 4208
imp 4209 76
imp 349 4210
all 4211
imp 4212 76
imp 4148 4213
imp 4214 76
imp 4215 76
imp 332 4216
imp 4217 76
imp 4218 76
all 4219
imp 4220 76
imp 4221 76
all 4222
imp 4223 76
= 432 319
imp 4225 76
all 4226
imp 4227 76
+ 324 200
= 17 4229
imp 4230 76
all 4231
imp 4232 76
imp 4233 76
imp 4228 4234
imp 4235 76
= 2671 506
imp 4237 76
all 4238
imp 4239 76
imp 4240 161
= 819 599
imp 4242 76
all 4243
imp 4244 76
= 824 372
imp 2716 898
imp 4247 76
imp 4248 76
imp 4246 4249
imp 4250 76
imp 4251 76
all 4252
imp 4253 76
imp 4254 76
all 4255
imp 4256 76
imp 4257 76
all 4258
imp 4259 76
imp 4260 76
all 4261
imp 4262 76
imp 4245 4263
imp 4264 76
imp 4241 4265
imp 4266 76
imp 4267 930
imp 4268 76
imp 4269 76
all 4270
imp 4271 76
imp 4272 1350
imp 4273 76
imp 4274 76
all 4275
imp 4276 76
imp 4277 76
all 4278
imp 4279 76
imp 4280 755
imp 4281 76
imp 4282 76
imp 296 4283
imp 4284 76
imp 4285 76
all 4286
imp 4287 76
imp 4288 76
all 4289
imp 4290 76
imp 349 4291
all 4292
imp 4293 76
imp 4236 4294
imp 4295 76
imp 4296 76
imp 332 4297
imp 4298 76
imp 4299 76
all 4300
imp 4301 76
imp 4302 76
all 4303
imp 4304 76
= 199 319
imp 4306 76
all 4307
imp 4308 76
+ 324 114
= 17 4310
imp 4311 76
all 4312
imp 4313 76
imp 4314 76
imp 4309 4315
imp 4316 76
* 201 599
s 4318
= 7 4319
imp 4320 76
all 4321
imp 4322 76
* 1 4319
+ 4324 5
= 386 4325
imp 4326 76
all 4327
imp 4328 76
imp 4329 76
imp 4323 4330
imp 4331 76
imp 4332 725
imp 4333 76
imp 4334 76
imp 4272 4335
imp 4336 76
imp 4337 76
all 4338
imp 4339 76
imp 4340 76
all 4341
imp 4342 76
imp 4343 755
imp 4344 76
imp 4345 76
imp 296 4346
imp 4347 76
imp 4348 76
all 4349
imp 4350 76
imp 4351 76
all 4352
imp 4353 76
imp 349 4354
all 4355
imp 4356 76
imp 4317 4357
imp 4358 76
imp 4359 76
imp 332 4360
imp 4361 76
imp 4362 76
all 4363
imp 4364 76
imp 4365 76
all 4366
imp 4367 76
imp 4272 3495
imp 4369 76
imp 4370 76
all 4371
imp 4372 76
imp 4373 76
all 4374
imp 4375 76
imp 4376 755
imp 4377 76
imp 4378 76
imp 296 4379
imp 4380 76
imp 4381 76
all 4382
imp 4383 76
imp 4384 76
all 4385
imp 4386 76
imp 349 4387
all 4388
imp 4389 76
imp 345 4390
imp 4391 76
imp 4392 76
imp 332 4393
imp 4394 76
imp 4395 76
all 4396
imp 4397 76
imp 4398 76
all 4399
imp 4400 76
* 200 1
+ 3009 4402
= 3008 4403
imp 4401 4404
imp 4368 4405
imp 4305 4406
imp 4224 4407
imp 4136 4408
all 4409
all 4410
all 4411
all 4412
all 4413
imp 3950 4414
ind 3542
+ 114 99
* 506 5
+ 4417 4418
= 42 4419
= 1 200
imp 349 3203
all 4422
imp 4423 76
imp 345 4424
imp 4425 76
imp 4426 76
imp 332 4427
imp 4428 76
imp 4429 76
all 4430
imp 4431 76
imp 4432 76
all 4433
imp 4434 76
imp 4435 161
+ 434 1
= 4437 375
imp 4438 76
all 4439
imp 4440 76
imp 4441 161
= 381 433
imp 4443 76
all 4444
imp 4445 76
= 387 1262
v n32
= 147 4448
imp 4449 76
all 4450
imp 4451 76
imp 4452 428
all 4453
all 4454
s 3990
* 4456 5
s 4457
= 432 4458
imp 4459 76
all 4460
imp 4461 76
* 1 4458
+ 4463 200
= 17 4464
imp 4465 76
all 4466
imp 4467 76
imp 4468 76
imp 4462 4469
imp 4470 76
imp 4471 76
imp 4455 4472
imp 4473 76
imp 4474 76
imp 403 4475
imp 4476 76
imp 4477 76
all 4478
imp 4479 76
imp 4480 76
all 4481
imp 4482 76
imp 4483 543
imp 4484 76
imp 4485 76
imp 4447 4486
imp 4487 76
imp 4488 76
all 4489
imp 4490 76
imp 4491 76
all 4492
imp 4493 76
imp 4494 76
all 4495
imp 4496 76
imp 4497 76
all 4498
imp 4499 76
imp 4446 4500
imp 4501 76
imp 4442 4502
imp 4503 76
imp 4504 578
imp 4505 76
imp 4506 76
all 4507
imp 4508 76
imp 4509 699
imp 4510 76
imp 4511 76
all 4512
imp 4513 76
imp 4514 76
all 4515
imp 4516 76
* 201 433
s 4518
= 7 4519
imp 4520 76
all 4521
imp 4522 76
* 1 4519
+ 4524 5
= 1270 4525
imp 4526 76
all 4527
imp 4528 76
imp 4529 76
imp 4523 4530
imp 4531 76
imp 4532 725
imp 4533 76
imp 4534 76
imp 4517 4535
imp 4536 76
imp 4537 76
all 4538
imp 4539 76
imp 4540 76
all 4541
imp 4542 76
imp 4543 755
imp 4544 76
imp 4545 76
imp 296 4546
imp 4547 76
imp 4548 76
all 4549
imp 4550 76
imp 4551 76
all 4552
imp 4553 76
imp 371 4554
all 4555
imp 4556 76
imp 366 4557
imp 4558 76
imp 4559 76
imp 332 4560
imp 4561 76
imp 4562 76
all 4563
imp 4564 76
imp 4565 76
all 4566
imp 4567 76
imp 4568 755
imp 4569 76
imp 4570 76
imp 296 4571
imp 4572 76
imp 4573 76
all 4574
imp 4575 76
imp 4576 76
all 4577
imp 4578 76
imp 349 4579
all 4580
imp 4581 76
imp 345 4582
imp 4583 76
imp 4584 76
imp 332 4585
imp 4586 76
imp 4587 76
all 4588
imp 4589 76
imp 4590 76
all 4591
imp 4592 76
imp 4593 161
all 4594
* 201 1270
s 4596
= 7 4597
imp 4598 76
all 4599
imp 4600 76
* 1 4597
+ 4602 5
= 404 4603
imp 4604 76
all 4605
imp 4606 76
imp 4607 76
imp 4601 4608
imp 4609 76
imp 4610 725
imp 4611 76
imp 4612 76
imp 707 4613
imp 4614 76
imp 4615 76
all 4616
imp 4617 76
imp 4618 76
all 4619
imp 4620 76
imp 4621 755
imp 4622 76
imp 4623 76
imp 296 4624
imp 4625 76
imp 4626 76
all 4627
imp 4628 76
imp 4629 76
all 4630
imp 4631 76
imp 371 4632
all 4633
imp 4634 76
imp 366 4635
imp 4636 76
imp 4637 76
imp 332 4638
imp 4639 76
imp 4640 76
all 4641
imp 4642 76
imp 4643 76
all 4644
imp 4645 76
imp 4646 755
imp 4647 76
imp 4648 76
imp 296 4649
imp 4650 76
imp 4651 76
all 4652
imp 4653 76
imp 4654 76
all 4655
imp 4656 76
imp 349 4657
all 4658
imp 4659 76
imp 345 4660
imp 4661 76
imp 4662 76
imp 332 4663
imp 4664 76
imp 4665 76
all 4666
imp 4667 76
imp 4668 76
all 4669
imp 4670 76
imp 4671 161
all 4672
all 4673
= 1262 716
imp 4675 76
all 4676
imp 4677 76
imp 4678 76
imp 713 4679
imp 4680 76
imp 4681 725
imp 4682 76
imp 4683 76
imp 707 4684
imp 4685 76
imp 4686 76
all 4687
imp 4688 76
imp 4689 76
all 4690
imp 4691 76
imp 4692 755
imp 4693 76
imp 4694 76
imp 296 4695
imp 4696 76
imp 4697 76
all 4698
imp 4699 76
imp 4700 76
all 4701
imp 4702 76
imp 371 4703
all 4704
imp 4705 76
imp 366 4706
imp 4707 76
imp 4708 76
imp 332 4709
imp 4710 76
imp 4711 76
all 4712
imp 4713 76
imp 4714 76
all 4715
imp 4716 76
imp 4717 755
imp 4718 76
imp 4719 76
imp 296 4720
imp 4721 76
imp 4722 76
all 4723
imp 4724 76
imp 4725 76
all 4726
imp 4727 76
imp 349 4728
all 4729
imp 4730 76
imp 345 4731
imp 4732 76
imp 4733 76
imp 332 4734
imp 4735 76
imp 4736 76
all 4737
imp 4738 76
imp 4739 76
all 4740
imp 4741 76
imp 4742 161
all 4743
all 4744
all 4745
hyp
spec 810 367 4747
spec 4746 350 4748
spec 4674 506 4749
spec 4595 506 4750
spec 4436 114 4751
mp 4136 4752 4747
refl 114
law 4754
subst 4421 114 0 4753 4755
+ 0 17
+ 1 99
+ 4758 4418
= 4757 4759
= 1 114
imp 349 3291
all 4762
imp 4763 76
imp 345 4764
imp 4765 76
imp 4766 76
imp 332 4767
imp 4768 76
imp 4769 76
all 4770
imp 4771 76
imp 4772 76
all 4773
imp 4774 76
imp 4775 161
imp 4517 4078
imp 4777 76
imp 4778 76
all 4779
imp 4780 76
imp 4781 76
all 4782
imp 4783 76
imp 4784 755
imp 4785 76
imp 4786 76
imp 296 4787
imp 4788 76
imp 4789 76
all 4790
imp 4791 76
imp 4792 76
all 4793
imp 4794 76
imp 371 4795
all 4796
imp 4797 76
imp 366 4798
imp 4799 76
imp 4800 76
imp 332 4801
imp 4802 76
imp 4803 76
all 4804
imp 4805 76
imp 4806 76
all 4807
imp 4808 76
imp 4809 755
imp 4810 76
imp 4811 76
imp 296 4812
imp 4813 76
imp 4814 76
all 4815
imp 4816 76
imp 4817 76
all 4818
imp 4819 76
imp 349 4820
all 4821
imp 4822 76
imp 345 4823
imp 4824 76
imp 4825 76
imp 332 4826
imp 4827 76
imp 4828 76
all 4829
imp 4830 76
imp 4831 76
all 4832
imp 4833 76
imp 4834 161
all 4835
imp 707 3159
imp 4837 76
imp 4838 76
all 4839
imp 4840 76
imp 4841 76
all 4842
imp 4843 76
imp 4844 755
imp 4845 76
imp 4846 76
imp 296 4847
imp 4848 76
imp 4849 76
all 4850
imp 4851 76
imp 4852 76
all 4853
imp 4854 76
imp 371 4855
all 4856
imp 4857 76
imp 366 4858
imp 4859 76
imp 4860 76
imp 332 4861
imp 4862 76
imp 4863 76
all 4864
imp 4865 76
imp 4866 76
all 4867
imp 4868 76
imp 4869 755
imp 4870 76
imp 4871 76
imp 296 4872
imp 4873 76
imp 4874 76
all 4875
imp 4876 76
imp 4877 76
all 4878
imp 4879 76
imp 349 4880
all 4881
imp 4882 76
imp 345 4883
imp 4884 76
imp 4885 76
imp 332 4886
imp 4887 76
imp 4888 76
all 4889
imp 4890 76
imp 4891 76
all 4892
imp 4893 76
imp 4894 161
all 4895
all 4896
= 1270 716
imp 4898 76
all 4899
imp 4900 76
imp 4901 76
imp 713 4902
imp 4903 76
imp 4904 725
imp 4905 76
imp 4906 76
imp 707 4907
imp 4908 76
imp 4909 76
all 4910
imp 4911 76
imp 4912 76
all 4913
imp 4914 76
imp 4915 755
imp 4916 76
imp 4917 76
imp 296 4918
imp 4919 76
imp 4920 76
all 4921
imp 4922 76
imp 4923 76
all 4924
imp 4925 76
imp 371 4926
all 4927
imp 4928 76
imp 366 4929
imp 4930 76
imp 4931 76
imp 332 4932
imp 4933 76
imp 4934 76
all 4935
imp 4936 76
imp 4937 76
all 4938
imp 4939 76
imp 4940 755
imp 4941 76
imp 4942 76
imp 296 4943
imp 4944 76
imp 4945 76
all 4946
imp 4947 76
imp 4948 76
all 4949
imp 4950 76
imp 349 4951
all 4952
imp 4953 76
imp 345 4954
imp 4955 76
imp 4956 76
imp 332 4957
imp 4958 76
imp 4959 76
all 4960
imp 4961 76
imp 4962 76
all 4963
imp 4964 76
imp 4965 161
all 4966
all 4967
all 4968
spec 810 498 4747
spec 4969 587 4970
spec 4897 506 4971
spec 4836 506 4972
spec 4776 99 4973
mp 4224 4974 4747
refl 99
law 4976
subst 4761 99 0 4975 4977
+ 2 4418
= 4757 4979
= 1 99
imp 349 3390
all 4982
imp 4983 76
imp 345 4984
imp 4985 76
imp 4986 76
imp 332 4987
imp 4988 76
imp 4989 76
all 4990
imp 4991 76
imp 4992 76
all 4993
imp 4994 76
imp 4995 161
imp 935 1540
imp 4997 76
imp 4998 76
all 4999
imp 5000 76
imp 5001 76
all 5002
imp 5003 76
imp 5004 755
imp 5005 76
imp 5006 76
imp 296 5007
imp 5008 76
imp 5009 76
all 5010
imp 5011 76
imp 5012 76
all 5013
imp 5014 76
imp 349 5015
all 5016
imp 5017 76
imp 345 5018
imp 5019 76
imp 5020 76
imp 332 5021
imp 5022 76
imp 5023 76
all 5024
imp 5025 76
imp 5026 76
all 5027
imp 5028 76
imp 5029 161
all 5030
= 388 944
imp 5032 76
all 5033
imp 5034 76
imp 5035 76
imp 941 5036
imp 5037 76
imp 5038 725
imp 5039 76
imp 5040 76
imp 935 5041
imp 5042 76
imp 5043 76
all 5044
imp 5045 76
imp 5046 76
all 5047
imp 5048 76
imp 5049 755
imp 5050 76
imp 5051 76
imp 296 5052
imp 5053 76
imp 5054 76
all 5055
imp 5056 76
imp 5057 76
all 5058
imp 5059 76
imp 349 5060
all 5061
imp 5062 76
imp 345 5063
imp 5064 76
imp 5065 76
imp 332 5066
imp 5067 76
imp 5068 76
all 5069
imp 5070 76
imp 5071 76
all 5072
imp 5073 76
imp 5074 161
all 5075
all 5076
spec 991 367 4747
spec 5077 350 5078
spec 5031 506 5079
spec 4996 17 5080
mp 4305 5081 4747
refl 17
law 5083
subst 4981 17 0 5082 5084
+ 0 0
+ 5086 4418
= 2 5087
= 1 17
imp 349 3435
all 5090
imp 5091 76
imp 345 5092
imp 5093 76
imp 5094 76
imp 332 5095
imp 5096 76
imp 5097 76
all 5098
imp 5099 76
imp 5100 76
all 5101
imp 5102 76
imp 5103 161
imp 935 1350
imp 5105 76
imp 5106 76
all 5107
imp 5108 76
imp 5109 76
all 5110
imp 5111 76
imp 5112 755
imp 5113 76
imp 5114 76
imp 296 5115
imp 5116 76
imp 5117 76
all 5118
imp 5119 76
imp 5120 76
all 5121
imp 5122 76
imp 349 5123
all 5124
imp 5125 76
imp 345 5126
imp 5127 76
imp 5128 76
imp 332 5129
imp 5130 76
imp 5131 76
all 5132
imp 5133 76
imp 5134 76
all 5135
imp 5136 76
imp 5137 161
all 5138
= 469 944
imp 5140 76
all 5141
imp 5142 76
imp 5143 76
imp 941 5144
imp 5145 76
imp 5146 725
imp 5147 76
imp 5148 76
imp 935 5149
imp 5150 76
imp 5151 76
all 5152
imp 5153 76
imp 5154 76
all 5155
imp 5156 76
imp 5157 755
imp 5158 76
imp 5159 76
imp 296 5160
imp 5161 76
imp 5162 76
all 5163
imp 5164 76
imp 5165 76
all 5166
imp 5167 76
imp 349 5168
all 5169
imp 5170 76
imp 345 5171
imp 5172 76
imp 5173 76
imp 332 5174
imp 5175 76
imp 5176 76
all 5177
imp 5178 76
imp 5179 76
all 5180
imp 5181 76
imp 5182 161
all 5183
all 5184
spec 991 498 4747
spec 5185 587 5186
spec 5139 506 5187
spec 5104 5 5188
mp 4368 5189 4747
refl 5
law 5191
subst 5089 5 0 5190 5192
+ 5086 3529
= 5086 5194
= 1 5
imp 349 3514
all 5197
imp 5198 76
imp 345 5199
imp 5200 76
imp 5201 76
imp 332 5202
imp 5203 76
imp 5204 76
all 5205
imp 5206 76
imp 5207 76
all 5208
imp 5209 76
imp 5210 161
+ 1012 1
= 5212 506
imp 5213 76
all 5214
imp 5215 76
imp 5216 161
= 819 714
imp 5218 76
all 5219
imp 5220 76
= 824 601
= 147 1270
imp 5223 76
all 5224
imp 5225 76
imp 5226 428
all 5227
all 5228
* 3060 5
s 5230
= 432 5231
imp 5232 76
all 5233
imp 5234 76
* 1 5231
+ 5236 200
= 17 5237
imp 5238 76
all 5239
imp 5240 76
imp 5241 76
imp 5235 5242
imp 5243 76
imp 5244 76
imp 5229 5245
imp 5246 76
imp 5247 76
imp 403 5248
imp 5249 76
imp 5250 76
all 5251
imp 5252 76
imp 5253 76
all 5254
imp 5255 76
imp 5256 898
imp 5257 76
imp 5258 76
imp 5222 5259
imp 5260 76
imp 5261 76
all 5262
imp 5263 76
imp 5264 76
all 5265
imp 5266 76
imp 5267 76
all 5268
imp 5269 76
imp 5270 76
all 5271
imp 5272 76
imp 5221 5273
imp 5274 76
imp 5217 5275
imp 5276 76
imp 5277 930
imp 5278 76
imp 5279 76
all 5280
imp 5281 76
imp 5282 1173
imp 5283 76
imp 5284 76
all 5285
imp 5286 76
imp 5287 76
all 5288
imp 5289 76
imp 5290 755
imp 5291 76
imp 5292 76
imp 296 5293
imp 5294 76
imp 5295 76
all 5296
imp 5297 76
imp 5298 76
all 5299
imp 5300 76
imp 349 5301
all 5302
imp 5303 76
imp 345 5304
imp 5305 76
imp 5306 76
imp 332 5307
imp 5308 76
imp 5309 76
all 5310
imp 5311 76
imp 5312 76
all 5313
imp 5314 76
imp 5315 161
all 5316
spec 1209 506 4747
spec 5317 316 5318
spec 5211 1 5319
mp 4401 5320 4747
refl 1
law 5322
subst 5196 1 0 5321 5323
= 5086 1
* 200 0
+ 5086 5326
* 506 0
+ 5086 5328
= 1 5329
= 5329 1
add0 0
law 5332
+ 0 5326
+ 0 5328
= 5335 2
mul0 200
law 5337
refl 5334
law 5339
subst 5336 5326 0 5338 5340
+ 1 5328
= 5329 5342
refl 5327
law 5344
subst 5343 5086 0 5333 5345
subst 5331 5334 5086 5341 5346
subst 5331 5086 0 5333 5347
subst 5330 5327 0 5348 5345
subst 5325 0 5327 5349 5333
subst 5195 0 1 5324 5350
subst 5088 0 5 5193 5351
subst 4980 0 17 5085 5352
subst 4760 0 99 4978 5353
subst 4420 0 114 4756 5354
intro 5355
intro 5356
intro 5357
intro 5358
intro 5359
gen 5360
gen 5361
gen 5362
gen 5363
gen 5364
intro 5365
mp 4415 4416 5366
= 199 1232
imp 5368 76
all 5369
imp 5370 76
+ 1237 114
= 17 5372
imp 5373 76
all 5374
imp 5375 76
imp 5376 76
imp 5371 5377
imp 5378 76
= 333 1014
imp 5380 76
all 5381
imp 5382 76
+ 1019 99
= 17 5384
imp 5385 76
all 5386
imp 5387 76
imp 5388 76
imp 5383 5389
imp 5390 76
= 7 372
imp 5392 76
all 5393
imp 5394 76
+ 1271 1
= 5396 375
imp 5397 76
all 5398
imp 5399 76
imp 5400 161
= 381 1270
imp 5402 76
all 5403
imp 5404 76
= 387 3998
v n33
= 147 5407
imp 5408 76
all 5409
imp 5410 76
imp 5411 428
all 5412
all 5413
s 3072
* 5415 5
s 5416
= 432 5417
imp 5418 76
all 5419
imp 5420 76
* 1 5417
+ 5422 200
= 17 5423
imp 5424 76
all 5425
imp 5426 76
imp 5427 76
imp 5421 5428
imp 5429 76
imp 5430 76
imp 5414 5431
imp 5432 76
imp 5433 76
imp 403 5434
imp 5435 76
imp 5436 76
all 5437
imp 5438 76
imp 5439 76
all 5440
imp 5441 76
imp 5442 543
imp 5443 76
imp 5444 76
imp 5406 5445
imp 5446 76
imp 5447 76
all 5448
imp 5449 76
imp 5450 76
all 5451
imp 5452 76
imp 5453 76
all 5454
imp 5455 76
imp 5456 76
all 5457
imp 5458 76
imp 5405 5459
imp 5460 76
imp 5401 5461
imp 5462 76
imp 5463 578
imp 5464 76
imp 5465 76
all 5466
imp 5467 76
imp 5468 699
imp 5469 76
imp 5470 76
all 5471
imp 5472 76
imp 5473 76
all 5474
imp 5475 76
imp 5476 4613
imp 5477 76
imp 5478 76
all 5479
imp 5480 76
imp 5481 76
all 5482
imp 5483 76
imp 5484 755
imp 5485 76
imp 5486 76
imp 296 5487
imp 5488 76
imp 5489 76
all 5490
imp 5491 76
imp 5492 76
all 5493
imp 5494 76
imp 5395 5495
all 5496
imp 5497 76
imp 5391 5498
imp 5499 76
imp 5500 76
imp 332 5501
imp 5502 76
imp 5503 76
all 5504
imp 5505 76
imp 5506 76
all 5507
imp 5508 76
imp 5509 755
imp 5510 76
imp 5511 76
imp 296 5512
imp 5513 76
imp 5514 76
all 5515
imp 5516 76
imp 5517 76
all 5518
imp 5519 76
imp 1249 5520
all 5521
imp 5522 76
imp 5379 5523
imp 5524 76
imp 5525 76
imp 332 5526
imp 5527 76
imp 5528 76
all 5529
imp 5530 76
imp 5531 76
all 5532
imp 5533 76
+ 1674 1
= 5535 372
imp 5536 76
all 5537
imp 5538 76
imp 5539 161
+ 372 1
= 5541 601
imp 5542 76
all 5543
imp 5544 76
+ 388 99
= 5546 2682
= 147 3998
imp 5548 76
all 5549
imp 5550 76
imp 5551 428
all 5552
all 5553
s 404
* 5555 5
s 5556
= 432 5557
imp 5558 76
all 5559
imp 5560 76
* 1 5557
+ 5562 200
= 17 5563
imp 5564 76
all 5565
imp 5566 76
imp 5567 76
imp 5561 5568
imp 5569 76
imp 5570 76
imp 5554 5571
imp 5572 76
imp 5573 76
imp 403 5574
imp 5575 76
imp 5576 76
all 5577
imp 5578 76
imp 5579 76
all 5580
imp 5581 76
= 199 436
imp 5583 76
all 5584
imp 5585 76
+ 441 114
= 17 5587
imp 5588 76
all 5589
imp 5590 76
imp 5591 76
imp 5586 5592
imp 5593 76
imp 5594 76
imp 431 5595
imp 5596 76
imp 5597 76
imp 403 5598
imp 5599 76
imp 5600 76
all 5601
imp 5602 76
imp 5603 76
all 5604
imp 5605 76
imp 5606 540
imp 5607 76
imp 5608 76
imp 5582 5609
imp 5610 76
imp 5611 76
imp 5547 5612
imp 5613 76
imp 5614 76
all 5615
imp 5616 76
imp 5617 76
all 5618
imp 5619 76
imp 5620 76
all 5621
imp 5622 76
imp 5623 76
all 5624
imp 5625 76
imp 5545 5626
imp 5627 76
imp 5540 5628
imp 5629 76
= 372 565
imp 5631 76
all 5632
imp 5633 76
imp 5634 570
imp 5634 76
imp 5636 573
imp 5637 76
imp 5635 5638
imp 5639 76
imp 5640 76
imp 5630 5641
imp 5642 76
imp 5643 76
all 5644
imp 5645 76
= 5212 587
imp 5647 76
all 5648
imp 5649 76
imp 5650 161
= 593 714
imp 5652 76
all 5653
imp 5654 76
= 598 601
imp 5256 673
imp 5657 76
imp 5658 76
imp 5656 5659
imp 5660 76
imp 5661 76
all 5662
imp 5663 76
imp 5664 76
all 5665
imp 5666 76
imp 5667 76
all 5668
imp 5669 76
imp 5670 76
all 5671
imp 5672 76
imp 5655 5673
imp 5674 76
imp 5651 5675
imp 5676 76
imp 5677 696
imp 5678 76
imp 5679 76
imp 5646 5680
imp 5681 76
imp 5682 76
all 5683
imp 5684 76
imp 5685 76
all 5686
imp 5687 76
imp 5688 4166
imp 5689 76
imp 5690 76
all 5691
imp 5692 76
imp 5693 76
all 5694
imp 5695 76
imp 5696 755
imp 5697 76
imp 5698 76
imp 296 5699
imp 5700 76
imp 5701 76
all 5702
imp 5703 76
imp 5704 76
all 5705
imp 5706 76
imp 1440 5707
all 5708
imp 5709 76
imp 1436 5710
imp 5711 76
imp 5712 76
imp 332 5713
imp 5714 76
imp 5715 76
all 5716
imp 5717 76
imp 5718 76
all 5719
imp 5720 76
= 506 8
imp 5722 76
imp 5721 5723
imp 5724 76
imp 5725 76
imp 5534 5726
imp 5727 76
imp 5728 76
all 5729
imp 5730 76
imp 5731 76
all 5732
s 351
* 5734 5
s 5735
= 333 5736
imp 5737 76
all 5738
imp 5739 76
* 1 5736
+ 5741 99
= 17 5742
imp 5743 76
all 5744
imp 5745 76
imp 5746 76
imp 5740 5747
imp 5748 76
= 7 812
imp 5750 76
all 5751
imp 5752 76
= 333 835
imp 5754 76
all 5755
imp 5756 76
+ 840 99
= 17 5758
imp 5759 76
all 5760
imp 5761 76
imp 5762 76
imp 5757 5763
imp 5764 76
= 7 714
imp 5766 76
all 5767
imp 5768 76
imp 5769 4554
all 5770
imp 5771 76
imp 5765 5772
imp 5773 76
imp 5774 76
imp 332 5775
imp 5776 76
imp 5777 76
all 5778
imp 5779 76
imp 5780 76
all 5781
imp 5782 76
imp 5783 755
imp 5784 76
imp 5785 76
imp 296 5786
imp 5787 76
imp 5788 76
all 5789
imp 5790 76
imp 5791 76
all 5792
imp 5793 76
imp 5753 5794
all 5795
imp 5796 76
imp 5749 5797
imp 5798 76
imp 5799 76
imp 332 5800
imp 5801 76
imp 5802 76
all 5803
imp 5804 76
imp 5805 76
all 5806
imp 5807 76
= 199 1086
imp 5809 76
all 5810
imp 5811 76
+ 1091 114
= 17 5813
imp 5814 76
all 5815
imp 5816 76
imp 5817 76
imp 5812 5818
imp 5819 76
= 333 610
imp 5821 76
all 5822
imp 5823 76
+ 615 99
= 17 5825
imp 5826 76
all 5827
imp 5828 76
imp 5829 76
imp 5824 5830
imp 5831 76
= 7 469
imp 5833 76
all 5834
imp 5835 76
+ 5555 1
= 5837 375
imp 5838 76
all 5839
imp 5840 76
imp 5841 161
= 381 404
imp 5843 76
all 5844
imp 5845 76
= 387 1453
v n34
= 147 5848
imp 5849 76
all 5850
imp 5851 76
imp 5852 428
all 5853
all 5854
s 4448
* 5856 5
s 5857
= 432 5858
imp 5859 76
all 5860
imp 5861 76
* 1 5858
+ 5863 200
= 17 5864
imp 5865 76
all 5866
imp 5867 76
imp 5868 76
imp 5862 5869
imp 5870 76
imp 5871 76
imp 5855 5872
imp 5873 76
imp 5874 76
imp 403 5875
imp 5876 76
imp 5877 76
all 5878
imp 5879 76
imp 5880 76
all 5881
imp 5882 76
imp 5883 543
imp 5884 76
imp 5885 76
imp 5847 5886
imp 5887 76
imp 5888 76
all 5889
imp 5890 76
imp 5891 76
all 5892
imp 5893 76
imp 5894 76
all 5895
imp 5896 76
imp 5897 76
all 5898
imp 5899 76
imp 5846 5900
imp 5901 76
imp 5842 5902
imp 5903 76
imp 5904 578
imp 5905 76
imp 5906 76
all 5907
imp 5908 76
imp 5909 699
imp 5910 76
imp 5911 76
all 5912
imp 5913 76
imp 5914 76
all 5915
imp 5916 76
* 201 404
s 5918
= 7 5919
imp 5920 76
all 5921
imp 5922 76
* 1 5919
+ 5924 5
= 1262 5925
imp 5926 76
all 5927
imp 5928 76
imp 5929 76
imp 5923 5930
imp 5931 76
imp 5932 725
imp 5933 76
imp 5934 76
imp 5917 5935
imp 5936 76
imp 5937 76
all 5938
imp 5939 76
imp 5940 76
all 5941
imp 5942 76
imp 5943 755
imp 5944 76
imp 5945 76
imp 296 5946
imp 5947 76
imp 5948 76
all 5949
imp 5950 76
imp 5951 76
all 5952
imp 5953 76
imp 5836 5954
all 5955
imp 5956 76
imp 5832 5957
imp 5958 76
imp 5959 76
imp 332 5960
imp 5961 76
imp 5962 76
all 5963
imp 5964 76
imp 5965 76
all 5966
imp 5967 76
imp 5968 755
imp 5969 76
imp 5970 76
imp 296 5971
imp 5972 76
imp 5973 76
all 5974
imp 5975 76
imp 5976 76
all 5977
imp 5978 76
imp 2594 5979
all 5980
imp 5981 76
imp 5820 5982
imp 5983 76
imp 5984 76
imp 332 5985
imp 5986 76
imp 5987 76
all 5988
imp 5989 76
imp 5990 76
all 5991
imp 5992 76
= 333 645
imp 5994 76
all 5995
imp 5996 76
+ 650 99
= 17 5998
imp 5999 76
all 6000
imp 6001 76
imp 6002 76
imp 5997 6003
imp 6004 76
= 7 861
imp 6006 76
all 6007
imp 6008 76
= 1442 469
imp 6010 76
all 6011
imp 6012 76
imp 6013 161
+ 469 1
= 6015 388
imp 6016 76
all 6017
imp 6018 76
+ 1260 99
= 6020 433
= 199 1273
imp 6022 76
all 6023
imp 6024 76
+ 1278 114
= 17 6026
imp 6027 76
all 6028
imp 6029 76
imp 6030 76
imp 6025 6031
imp 6032 76
imp 6033 76
imp 1269 6034
imp 6035 76
imp 6036 76
imp 403 6037
imp 6038 76
imp 6039 76
all 6040
imp 6041 76
imp 6042 76
all 6043
imp 6044 76
imp 6045 540
imp 6046 76
imp 6047 76
imp 1488 6048
imp 6049 76
imp 6050 76
imp 6021 6051
imp 6052 76
imp 6053 76
all 6054
imp 6055 76
imp 6056 76
all 6057
imp 6058 76
imp 6059 76
all 6060
imp 6061 76
imp 6062 76
all 6063
imp 6064 76
imp 6019 6065
imp 6066 76
imp 6014 6067
imp 6068 76
= 469 565
imp 6070 76
all 6071
imp 6072 76
imp 6073 570
imp 6073 76
imp 6075 573
imp 6076 76
imp 6074 6077
imp 6078 76
imp 6079 76
imp 6069 6080
imp 6081 76
imp 6082 76
all 6083
imp 6084 76
= 374 587
imp 6086 76
all 6087
imp 6088 76
imp 6089 161
= 593 372
imp 6091 76
all 6092
imp 6093 76
= 598 388
imp 461 673
imp 6096 76
imp 6097 76
imp 6095 6098
imp 6099 76
imp 6100 76
all 6101
imp 6102 76
imp 6103 76
all 6104
imp 6105 76
imp 6106 76
all 6107
imp 6108 76
imp 6109 76
all 6110
imp 6111 76
imp 6094 6112
imp 6113 76
imp 6090 6114
imp 6115 76
imp 6116 696
imp 6117 76
imp 6118 76
imp 6085 6119
imp 6120 76
imp 6121 76
all 6122
imp 6123 76
imp 6124 76
all 6125
imp 6126 76
imp 6127 3247
imp 6128 76
imp 6129 76
all 6130
imp 6131 76
imp 6132 76
all 6133
imp 6134 76
imp 6135 755
imp 6136 76
imp 6137 76
imp 296 6138
imp 6139 76
imp 6140 76
all 6141
imp 6142 76
imp 6143 76
all 6144
imp 6145 76
imp 6009 6146
all 6147
imp 6148 76
imp 6005 6149
imp 6150 76
imp 6151 76
imp 332 6152
imp 6153 76
imp 6154 76
all 6155
imp 6156 76
imp 6157 76
all 6158
imp 6159 76
imp 6160 1861
imp 6161 76
imp 6162 76
imp 5993 6163
imp 6164 76
imp 6165 76
all 6166
imp 6167 76
imp 6168 76
all 6169
imp 6170 76
imp 5808 6171
imp 1230 5520
all 6173
imp 6174 76
imp 1226 6175
imp 6176 76
imp 6177 76
imp 332 6178
imp 6179 76
imp 6180 76
all 6181
imp 6182 76
imp 6183 76
all 6184
imp 6185 76
= 333 472
imp 6187 76
all 6188
imp 6189 76
+ 477 99
= 17 6191
imp 6192 76
all 6193
imp 6194 76
imp 6195 76
imp 6190 6196
imp 6197 76
= 7 601
imp 6199 76
all 6200
imp 6201 76
+ 1461 1
= 6203 375
imp 6204 76
all 6205
imp 6206 76
imp 6207 161
= 381 1262
imp 6209 76
all 6210
imp 6211 76
= 387 3990
v n35
= 147 6214
imp 6215 76
all 6216
imp 6217 76
imp 6218 428
all 6219
all 6220
s 5407
* 6222 5
s 6223
= 432 6224
imp 6225 76
all 6226
imp 6227 76
* 1 6224
+ 6229 200
= 17 6230
imp 6231 76
all 6232
imp 6233 76
imp 6234 76
imp 6228 6235
imp 6236 76
imp 6237 76
imp 6221 6238
imp 6239 76
imp 6240 76
imp 403 6241
imp 6242 76
imp 6243 76
all 6244
imp 6245 76
imp 6246 76
all 6247
imp 6248 76
imp 6249 543
imp 6250 76
imp 6251 76
imp 6213 6252
imp 6253 76
imp 6254 76
all 6255
imp 6256 76
imp 6257 76
all 6258
imp 6259 76
imp 6260 76
all 6261
imp 6262 76
imp 6263 76
all 6264
imp 6265 76
imp 6212 6266
imp 6267 76
imp 6208 6268
imp 6269 76
imp 6270 578
imp 6271 76
imp 6272 76
all 6273
imp 6274 76
imp 6275 699
imp 6276 76
imp 6277 76
all 6278
imp 6279 76
imp 6280 76
all 6281
imp 6282 76
* 201 1262
s 6284
= 7 6285
imp 6286 76
all 6287
imp 6288 76
* 1 6285
+ 6290 5
= 3998 6291
imp 6292 76
all 6293
imp 6294 76
imp 6295 76
imp 6289 6296
imp 6297 76
imp 6298 725
imp 6299 76
imp 6300 76
imp 6283 6301
imp 6302 76
imp 6303 76
all 6304
imp 6305 76
imp 6306 76
all 6307
imp 6308 76
imp 6309 755
imp 6310 76
imp 6311 76
imp 296 6312
imp 6313 76
imp 6314 76
all 6315
imp 6316 76
imp 6317 76
all 6318
imp 6319 76
imp 6202 6320
all 6321
imp 6322 76
imp 6198 6323
imp 6324 76
imp 6325 76
imp 332 6326
imp 6327 76
imp 6328 76
all 6329
imp 6330 76
imp 6331 76
all 6332
imp 6333 76
imp 6334 755
imp 6335 76
imp 6336 76
imp 296 6337
imp 6338 76
imp 6339 76
all 6340
imp 6341 76
imp 6342 76
all 6343
imp 6344 76
imp 1424 6345
all 6346
imp 6347 76
imp 1420 6348
imp 6349 76
imp 6350 76
imp 332 6351
imp 6352 76
imp 6353 76
all 6354
imp 6355 76
imp 6356 76
all 6357
imp 6358 76
= 3979 861
imp 6360 76
all 6361
imp 6362 76
imp 6363 161
= 1625 1260
imp 6365 76
all 6366
imp 6367 76
= 1630 1270
imp 4026 1704
imp 6370 76
imp 6371 76
imp 6369 6372
imp 6373 76
imp 6374 76
all 6375
imp 6376 76
imp 6377 76
all 6378
imp 6379 76
imp 6380 76
all 6381
imp 6382 76
imp 6383 76
all 6384
imp 6385 76
imp 6368 6386
imp 6387 76
imp 6364 6388
imp 6389 76
imp 6390 1736
imp 6391 76
imp 6392 76
all 6393
imp 6394 76
imp 6395 1800
imp 6396 76
imp 6397 76
all 6398
imp 6399 76
imp 6400 76
all 6401
imp 6402 76
imp 6403 4078
imp 6404 76
imp 6405 76
all 6406
imp 6407 76
imp 6408 76
all 6409
imp 6410 76
imp 6411 755
imp 6412 76
imp 6413 76
imp 296 6414
imp 6415 76
imp 6416 76
all 6417
imp 6418 76
imp 6419 76
all 6420
imp 6421 76
imp 3978 6422
all 6423
imp 6424 76
imp 3974 6425
imp 6426 76
imp 6427 76
imp 332 6428
imp 6429 76
imp 6430 76
all 6431
imp 6432 76
imp 6433 76
all 6434
imp 6435 76
imp 6436 1861
imp 6437 76
imp 6438 76
imp 6359 6439
imp 6440 76
imp 6441 76
all 6442
imp 6443 76
imp 6444 76
all 6445
imp 6446 76
imp 6186 6447
all 6448
imp 1249 5954
all 6450
imp 6451 76
imp 1245 6452
imp 6453 76
imp 6454 76
imp 332 6455
imp 6456 76
imp 6457 76
all 6458
imp 6459 76
imp 6460 76
all 6461
imp 6462 76
imp 6463 755
imp 6464 76
imp 6465 76
imp 296 6466
imp 6467 76
imp 6468 76
all 6469
imp 6470 76
imp 6471 76
all 6472
imp 6473 76
imp 1230 6474
all 6475
imp 6476 76
imp 1226 6477
imp 6478 76
imp 6479 76
imp 332 6480
imp 6481 76
imp 6482 76
all 6483
imp 6484 76
imp 6485 76
all 6486
imp 6487 76
+ 3999 1
= 6489 375
imp 6490 76
all 6491
imp 6492 76
imp 6493 161
= 381 3998
imp 6495 76
all 6496
imp 6497 76
= 387 3072
v n36
= 147 6500
imp 6501 76
all 6502
imp 6503 76
imp 6504 428
all 6505
all 6506
s 5848
* 6508 5
s 6509
= 432 6510
imp 6511 76
all 6512
imp 6513 76
* 1 6510
+ 6515 200
= 17 6516
imp 6517 76
all 6518
imp 6519 76
imp 6520 76
imp 6514 6521
imp 6522 76
imp 6523 76
imp 6507 6524
imp 6525 76
imp 6526 76
imp 403 6527
imp 6528 76
imp 6529 76
all 6530
imp 6531 76
imp 6532 76
all 6533
imp 6534 76
imp 6535 543
imp 6536 76
imp 6537 76
imp 6499 6538
imp 6539 76
imp 6540 76
all 6541
imp 6542 76
imp 6543 76
all 6544
imp 6545 76
imp 6546 76
all 6547
imp 6548 76
imp 6549 76
all 6550
imp 6551 76
imp 6498 6552
imp 6553 76
imp 6494 6554
imp 6555 76
imp 6556 578
imp 6557 76
imp 6558 76
all 6559
imp 6560 76
imp 6561 699
imp 6562 76
imp 6563 76
all 6564
imp 6565 76
imp 6566 76
all 6567
imp 6568 76
* 201 3998
s 6570
= 7 6571
imp 6572 76
all 6573
imp 6574 76
* 1 6571
+ 6576 5
= 1453 6577
imp 6578 76
all 6579
imp 6580 76
imp 6581 76
imp 6575 6582
imp 6583 76
imp 6584 725
imp 6585 76
imp 6586 76
imp 6569 6587
imp 6588 76
imp 6589 76
all 6590
imp 6591 76
imp 6592 76
all 6593
imp 6594 76
imp 6595 755
imp 6596 76
imp 6597 76
imp 296 6598
imp 6599 76
imp 6600 76
all 6601
imp 6602 76
imp 6603 76
all 6604
imp 6605 76
imp 1440 6606
all 6607
imp 6608 76
imp 1436 6609
imp 6610 76
imp 6611 76
imp 332 6612
imp 6613 76
imp 6614 76
all 6615
imp 6616 76
imp 6617 76
all 6618
imp 6619 76
imp 6620 755
imp 6621 76
imp 6622 76
imp 296 6623
imp 6624 76
imp 6625 76
all 6626
imp 6627 76
imp 6628 76
all 6629
imp 6630 76
imp 1424 6631
all 6632
imp 6633 76
imp 1420 6634
imp 6635 76
imp 6636 76
imp 332 6637
imp 6638 76
imp 6639 76
all 6640
imp 6641 76
imp 6642 76
all 6643
imp 6644 76
= 3061 861
imp 6646 76
all 6647
imp 6648 76
imp 6649 161
= 1625 2682
imp 6651 76
all 6652
imp 6653 76
= 1630 404
imp 3107 1704
imp 6656 76
imp 6657 76
imp 6655 6658
imp 6659 76
imp 6660 76
all 6661
imp 6662 76
imp 6663 76
all 6664
imp 6665 76
imp 6666 76
all 6667
imp 6668 76
imp 6669 76
all 6670
imp 6671 76
imp 6654 6672
imp 6673 76
imp 6650 6674
imp 6675 76
imp 6676 1736
imp 6677 76
imp 6678 76
all 6679
imp 6680 76
imp 6681 1800
imp 6682 76
imp 6683 76
all 6684
imp 6685 76
imp 6686 76
all 6687
imp 6688 76
imp 6689 3159
imp 6690 76
imp 6691 76
all 6692
imp 6693 76
imp 6694 76
all 6695
imp 6696 76
imp 6697 755
imp 6698 76
imp 6699 76
imp 296 6700
imp 6701 76
imp 6702 76
all 6703
imp 6704 76
imp 6705 76
all 6706
imp 6707 76
imp 1618 6708
all 6709
imp 6710 76
imp 1614 6711
imp 6712 76
imp 6713 76
imp 332 6714
imp 6715 76
imp 6716 76
all 6717
imp 6718 76
imp 6719 76
all 6720
imp 6721 76
imp 6722 1861
imp 6723 76
imp 6724 76
imp 6645 6725
imp 6726 76
imp 6727 76
all 6728
imp 6729 76
imp 6730 76
all 6731
imp 6732 76
imp 6488 6733
all 6734
all 6735
imp 1332 6301
imp 6737 76
imp 6738 76
all 6739
imp 6740 76
imp 6741 76
all 6742
imp 6743 76
imp 6744 755
imp 6745 76
imp 6746 76
imp 296 6747
imp 6748 76
imp 6749 76
all 6750
imp 6751 76
imp 6752 76
all 6753
imp 6754 76
imp 1249 6755
all 6756
imp 6757 76
imp 1245 6758
imp 6759 76
imp 6760 76
imp 332 6761
imp 6762 76
imp 6763 76
all 6764
imp 6765 76
imp 6766 76
all 6767
imp 6768 76
imp 6769 755
imp 6770 76
imp 6771 76
imp 296 6772
imp 6773 76
imp 6774 76
all 6775
imp 6776 76
imp 6777 76
all 6778
imp 6779 76
imp 1230 6780
all 6781
imp 6782 76
imp 1226 6783
imp 6784 76
imp 6785 76
imp 332 6786
imp 6787 76
imp 6788 76
all 6789
imp 6790 76
imp 6791 76
all 6792
imp 6793 76
* 201 1453
s 6795
= 7 6796
imp 6797 76
all 6798
imp 6799 76
* 1 6796
+ 6801 5
= 3990 6802
imp 6803 76
all 6804
imp 6805 76
imp 6806 76
imp 6800 6807
imp 6808 76
imp 6809 725
imp 6810 76
imp 6811 76
imp 1522 6812
imp 6813 76
imp 6814 76
all 6815
imp 6816 76
imp 6817 76
all 6818
imp 6819 76
imp 6820 755
imp 6821 76
imp 6822 76
imp 296 6823
imp 6824 76
imp 6825 76
all 6826
imp 6827 76
imp 6828 76
all 6829
imp 6830 76
imp 1440 6831
all 6832
imp 6833 76
imp 1436 6834
imp 6835 76
imp 6836 76
imp 332 6837
imp 6838 76
imp 6839 76
all 6840
imp 6841 76
imp 6842 76
all 6843
imp 6844 76
imp 6845 755
imp 6846 76
imp 6847 76
imp 296 6848
imp 6849 76
imp 6850 76
all 6851
imp 6852 76
imp 6853 76
all 6854
imp 6855 76
imp 1424 6856
all 6857
imp 6858 76
imp 1420 6859
imp 6860 76
imp 6861 76
imp 332 6862
imp 6863 76
imp 6864 76
all 6865
imp 6866 76
imp 6867 76
all 6868
imp 6869 76
imp 1808 4535
imp 6871 76
imp 6872 76
all 6873
imp 6874 76
imp 6875 76
all 6876
imp 6877 76
imp 6878 755
imp 6879 76
imp 6880 76
imp 296 6881
imp 6882 76
imp 6883 76
all 6884
imp 6885 76
imp 6886 76
all 6887
imp 6888 76
imp 1618 6889
all 6890
imp 6891 76
imp 1614 6892
imp 6893 76
imp 6894 76
imp 332 6895
imp 6896 76
imp 6897 76
all 6898
imp 6899 76
imp 6900 76
all 6901
imp 6902 76
imp 6903 1861
imp 6904 76
imp 6905 76
imp 6870 6906
imp 6907 76
imp 6908 76
all 6909
imp 6910 76
imp 6911 76
all 6912
imp 6913 76
imp 6794 6914
all 6915
all 6916
all 6917
= 1453 1340
imp 6919 76
all 6920
imp 6921 76
imp 6922 76
imp 1338 6923
imp 6924 76
imp 6925 725
imp 6926 76
imp 6927 76
imp 1332 6928
imp 6929 76
imp 6930 76
all 6931
imp 6932 76
imp 6933 76
all 6934
imp 6935 76
imp 6936 755
imp 6937 76
imp 6938 76
imp 296 6939
imp 6940 76
imp 6941 76
all 6942
imp 6943 76
imp 6944 76
all 6945
imp 6946 76
imp 1249 6947
all 6948
imp 6949 76
imp 1245 6950
imp 6951 76
imp 6952 76
imp 332 6953
imp 6954 76
imp 6955 76
all 6956
imp 6957 76
imp 6958 76
all 6959
imp 6960 76
imp 6961 755
imp 6962 76
imp 6963 76
imp 296 6964
imp 6965 76
imp 6966 76
all 6967
imp 6968 76
imp 6969 76
all 6970
imp 6971 76
imp 1230 6972
all 6973
imp 6974 76
imp 1226 6975
imp 6976 76
imp 6977 76
imp 332 6978
imp 6979 76
imp 6980 76
all 6981
imp 6982 76
imp 6983 76
all 6984
imp 6985 76
= 3072 1530
imp 6987 76
all 6988
imp 6989 76
imp 6990 76
imp 1528 6991
imp 6992 76
imp 6993 725
imp 6994 76
imp 6995 76
imp 1522 6996
imp 6997 76
imp 6998 76
all 6999
imp 7000 76
imp 7001 76
all 7002
imp 7003 76
imp 7004 755
imp 7005 76
imp 7006 76
imp 296 7007
imp 7008 76
imp 7009 76
all 7010
imp 7011 76
imp 7012 76
all 7013
imp 7014 76
imp 1440 7015
all 7016
imp 7017 76
imp 1436 7018
imp 7019 76
imp 7020 76
imp 332 7021
imp 7022 76
imp 7023 76
all 7024
imp 7025 76
imp 7026 76
all 7027
imp 7028 76
imp 7029 755
imp 7030 76
imp 7031 76
imp 296 7032
imp 7033 76
imp 7034 76
all 7035
imp 7036 76
imp 7037 76
all 7038
imp 7039 76
imp 1424 7040
all 7041
imp 7042 76
imp 1420 7043
imp 7044 76
imp 7045 76
imp 332 7046
imp 7047 76
imp 7048 76
all 7049
imp 7050 76
imp 7051 76
all 7052
imp 7053 76
= 404 1816
imp 7055 76
all 7056
imp 7057 76
imp 7058 76
imp 1814 7059
imp 7060 76
imp 7061 725
imp 7062 76
imp 7063 76
imp 1808 7064
imp 7065 76
imp 7066 76
all 7067
imp 7068 76
imp 7069 76
all 7070
imp 7071 76
imp 7072 755
imp 7073 76
imp 7074 76
imp 296 7075
imp 7076 76
imp 7077 76
all 7078
imp 7079 76
imp 7080 76
all 7081
imp 7082 76
imp 1618 7083
all 7084
imp 7085 76
imp 1614 7086
imp 7087 76
imp 7088 76
imp 332 7089
imp 7090 76
imp 7091 76
all 7092
imp 7093 76
imp 7094 76
all 7095
imp 7096 76
imp 7097 1861
imp 7098 76
imp 7099 76
imp 7054 7100
imp 7101 76
imp 7102 76
all 7103
imp 7104 76
imp 7105 76
all 7106
imp 7107 76
imp 6986 7108
all 7109
all 7110
all 7111
all 7112
spec 1878 942 4747
spec 7113 367 7114
spec 6918 587 7115
spec 6736 587 7116
spec 6449 200 7117
spec 6172 114 7118
mp 3587 7119 4747
+ 200 17
* 587 5
+ 4417 7122
= 7121 7123
+ 506 99
+ 200 114
* 498 17
+ 7126 7127
= 7125 7128
imp 6283 4613
imp 7130 76
imp 7131 76
all 7132
imp 7133 76
imp 7134 76
all 7135
imp 7136 76
imp 7137 755
imp 7138 76
imp 7139 76
imp 296 7140
imp 7141 76
imp 7142 76
all 7143
imp 7144 76
imp 7145 76
all 7146
imp 7147 76
imp 6202 7148
all 7149
imp 7150 76
imp 6198 7151
imp 7152 76
imp 7153 76
imp 332 7154
imp 7155 76
imp 7156 76
all 7157
imp 7158 76
imp 7159 76
all 7160
imp 7161 76
imp 7162 755
imp 7163 76
imp 7164 76
imp 296 7165
imp 7166 76
imp 7167 76
all 7168
imp 7169 76
imp 7170 76
all 7171
imp 7172 76
imp 1440 7173
all 7174
imp 7175 76
imp 883 7176
imp 7177 76
imp 7178 76
imp 332 7179
imp 7180 76
imp 7181 76
all 7182
imp 7183 76
imp 7184 76
all 7185
imp 7186 76
= 3979 601
imp 7188 76
all 7189
imp 7190 76
imp 7191 161
+ 601 1
= 7193 1260
imp 7194 76
all 7195
imp 7196 76
+ 2682 99
= 7198 1270
= 199 5557
imp 7200 76
all 7201
imp 7202 76
+ 5562 114
= 17 7204
imp 7205 76
all 7206
imp 7207 76
imp 7208 76
imp 7203 7209
imp 7210 76
imp 7211 76
imp 5554 7212
imp 7213 76
imp 7214 76
imp 403 7215
imp 7216 76
imp 7217 76
all 7218
imp 7219 76
imp 7220 76
all 7221
imp 7222 76
imp 7223 540
imp 7224 76
imp 7225 76
imp 4026 7226
imp 7227 76
imp 7228 76
imp 7199 7229
imp 7230 76
imp 7231 76
all 7232
imp 7233 76
imp 7234 76
all 7235
imp 7236 76
imp 7237 76
all 7238
imp 7239 76
imp 7240 76
all 7241
imp 7242 76
imp 7197 7243
imp 7244 76
imp 7192 7245
imp 7246 76
= 601 565
imp 7248 76
all 7249
imp 7250 76
imp 7251 570
imp 7251 76
imp 7253 573
imp 7254 76
imp 7252 7255
imp 7256 76
imp 7257 76
imp 7247 7258
imp 7259 76
imp 7260 76
all 7261
imp 7262 76
= 1250 587
imp 7264 76
all 7265
imp 7266 76
imp 7267 161
= 593 469
imp 7269 76
all 7270
imp 7271 76
= 598 1260
imp 1298 673
imp 7274 76
imp 7275 76
imp 7273 7276
imp 7277 76
imp 7278 76
all 7279
imp 7280 76
imp 7281 76
all 7282
imp 7283 76
imp 7284 76
all 7285
imp 7286 76
imp 7287 76
all 7288
imp 7289 76
imp 7272 7290
imp 7291 76
imp 7268 7292
imp 7293 76
imp 7294 696
imp 7295 76
imp 7296 76
imp 7263 7297
imp 7298 76
imp 7299 76
all 7300
imp 7301 76
imp 7302 76
all 7303
imp 7304 76
imp 7305 4166
imp 7306 76
imp 7307 76
all 7308
imp 7309 76
imp 7310 76
all 7311
imp 7312 76
imp 7313 755
imp 7314 76
imp 7315 76
imp 296 7316
imp 7317 76
imp 7318 76
all 7319
imp 7320 76
imp 7321 76
all 7322
imp 7323 76
imp 3978 7324
all 7325
imp 7326 76
imp 3974 7327
imp 7328 76
imp 7329 76
imp 332 7330
imp 7331 76
imp 7332 76
all 7333
imp 7334 76
imp 7335 76
all 7336
imp 7337 76
= 587 8
imp 7339 76
imp 7338 7340
imp 7341 76
imp 7342 76
imp 7187 7343
imp 7344 76
imp 7345 76
all 7346
imp 7347 76
imp 7348 76
all 7349
s 812
* 7351 5
s 7352
= 2019 7353
imp 7354 76
all 7355
imp 7356 76
* 1 7353
+ 7358 498
= 17 7359
imp 7360 76
all 7361
imp 7362 76
imp 7363 76
imp 7357 7364
imp 7365 76
= 7 993
imp 7367 76
all 7368
imp 7369 76
imp 5476 3159
imp 7371 76
imp 7372 76
all 7373
imp 7374 76
imp 7375 76
all 7376
imp 7377 76
imp 7378 755
imp 7379 76
imp 7380 76
imp 296 7381
imp 7382 76
imp 7383 76
all 7384
imp 7385 76
imp 7386 76
all 7387
imp 7388 76
imp 5395 7389
all 7390
imp 7391 76
imp 5391 7392
imp 7393 76
imp 7394 76
imp 332 7395
imp 7396 76
imp 7397 76
all 7398
imp 7399 76
imp 7400 76
all 7401
imp 7402 76
imp 7403 755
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
imp 7370 7414
all 7415
imp 7416 76
imp 7366 7417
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
s 993
* 7429 5
s 7430
= 333 7431
imp 7432 76
all 7433
imp 7434 76
* 1 7431
+ 7436 99
= 17 7437
imp 7438 76
all 7439
imp 7440 76
imp 7441 76
imp 7435 7442
imp 7443 76
= 7 585
imp 7445 76
all 7446
imp 7447 76
imp 5917 4535
imp 7449 76
imp 7450 76
all 7451
imp 7452 76
imp 7453 76
all 7454
imp 7455 76
imp 7456 755
imp 7457 76
imp 7458 76
imp 296 7459
imp 7460 76
imp 7461 76
all 7462
imp 7463 76
imp 7464 76
all 7465
imp 7466 76
imp 5836 7467
all 7468
imp 7469 76
imp 5832 7470
imp 7471 76
imp 7472 76
imp 332 7473
imp 7474 76
imp 7475 76
all 7476
imp 7477 76
imp 7478 76
all 7479
imp 7480 76
imp 7481 755
imp 7482 76
imp 7483 76
imp 296 7484
imp 7485 76
imp 7486 76
all 7487
imp 7488 76
imp 7489 76
all 7490
imp 7491 76
imp 7448 7492
all 7493
imp 7494 76
imp 7444 7495
imp 7496 76
imp 7497 76
imp 332 7498
imp 7499 76
imp 7500 76
all 7501
imp 7502 76
imp 7503 76
all 7504
imp 7505 76
= 333 1676
imp 7507 76
all 7508
imp 7509 76
+ 1681 99
= 17 7511
imp 7512 76
all 7513
imp 7514 76
imp 7515 76
imp 7510 7516
imp 7517 76
= 7 388
imp 7519 76
all 7520
imp 7521 76
imp 6569 5935
imp 7523 76
imp 7524 76
all 7525
imp 7526 76
imp 7527 76
all 7528
imp 7529 76
imp 7530 755
imp 7531 76
imp 7532 76
imp 296 7533
imp 7534 76
imp 7535 76
all 7536
imp 7537 76
imp 7538 76
all 7539
imp 7540 76
imp 7522 7541
all 7542
imp 7543 76
imp 7518 7544
imp 7545 76
imp 7546 76
imp 332 7547
imp 7548 76
imp 7549 76
all 7550
imp 7551 76
imp 7552 76
all 7553
imp 7554 76
imp 7555 755
imp 7556 76
imp 7557 76
imp 296 7558
imp 7559 76
imp 7560 76
all 7561
imp 7562 76
imp 7563 76
all 7564
imp 7565 76
imp 6009 7566
all 7567
imp 7568 76
imp 658 7569
imp 7570 76
imp 7571 76
imp 332 7572
imp 7573 76
imp 7574 76
all 7575
imp 7576 76
imp 7577 76
all 7578
imp 7579 76
= 3061 388
imp 7581 76
all 7582
imp 7583 76
imp 7584 161
+ 388 1
= 7586 2682
imp 7587 76
all 7588
imp 7589 76
+ 433 99
= 7591 404
= 199 1463
imp 7593 76
all 7594
imp 7595 76
+ 1468 114
= 17 7597
imp 7598 76
all 7599
imp 7600 76
imp 7601 76
imp 7596 7602
imp 7603 76
imp 7604 76
imp 1460 7605
imp 7606 76
imp 7607 76
imp 403 7608
imp 7609 76
imp 7610 76
all 7611
imp 7612 76
imp 7613 76
all 7614
imp 7615 76
imp 7616 540
imp 7617 76
imp 7618 76
imp 3107 7619
imp 7620 76
imp 7621 76
imp 7592 7622
imp 7623 76
imp 7624 76
all 7625
imp 7626 76
imp 7627 76
all 7628
imp 7629 76
imp 7630 76
all 7631
imp 7632 76
imp 7633 76
all 7634
imp 7635 76
imp 7590 7636
imp 7637 76
imp 7585 7638
imp 7639 76
= 388 565
imp 7641 76
all 7642
imp 7643 76
imp 7644 570
imp 7644 76
imp 7646 573
imp 7647 76
imp 7645 7648
imp 7649 76
imp 7650 76
imp 7640 7651
imp 7652 76
imp 7653 76
all 7654
imp 7655 76
= 5535 587
imp 7657 76
all 7658
imp 7659 76
imp 7660 161
= 593 601
imp 7662 76
all 7663
imp 7664 76
= 598 2682
imp 5582 673
imp 7667 76
imp 7668 76
imp 7666 7669
imp 7670 76
imp 7671 76
all 7672
imp 7673 76
imp 7674 76
all 7675
imp 7676 76
imp 7677 76
all 7678
imp 7679 76
imp 7680 76
all 7681
imp 7682 76
imp 7665 7683
imp 7684 76
imp 7661 7685
imp 7686 76
imp 7687 696
imp 7688 76
imp 7689 76
imp 7656 7690
imp 7691 76
imp 7692 76
all 7693
imp 7694 76
imp 7695 76
all 7696
imp 7697 76
imp 7698 3247
imp 7699 76
imp 7700 76
all 7701
imp 7702 76
imp 7703 76
all 7704
imp 7705 76
imp 7706 755
imp 7707 76
imp 7708 76
imp 296 7709
imp 7710 76
imp 7711 76
all 7712
imp 7713 76
imp 7714 76
all 7715
imp 7716 76
imp 3059 7717
all 7718
imp 7719 76
imp 3055 7720
imp 7721 76
imp 7722 76
imp 332 7723
imp 7724 76
imp 7725 76
all 7726
imp 7727 76
imp 7728 76
all 7729
imp 7730 76
imp 7731 1861
imp 7732 76
imp 7733 76
imp 7580 7734
imp 7735 76
imp 7736 76
all 7737
imp 7738 76
imp 7739 76
all 7740
imp 7741 76
imp 7506 7742
imp 1230 7173
all 7744
imp 7745 76
imp 1226 7746
imp 7747 76
imp 7748 76
imp 332 7749
imp 7750 76
imp 7751 76
all 7752
imp 7753 76
imp 7754 76
all 7755
imp 7756 76
= 333 2691
imp 7758 76
all 7759
imp 7760 76
+ 2696 99
= 17 7762
imp 7763 76
all 7764
imp 7765 76
imp 7766 76
imp 7761 7767
imp 7768 76
= 7 1260
imp 7770 76
all 7771
imp 7772 76
+ 3080 1
= 7774 375
imp 7775 76
all 7776
imp 7777 76
imp 7778 161
= 381 1453
imp 7780 76
all 7781
imp 7782 76
= 387 4448
v n37
= 147 7785
imp 7786 76
all 7787
imp 7788 76
imp 7789 428
all 7790
all 7791
s 6214
* 7793 5
s 7794
= 432 7795
imp 7796 76
all 7797
imp 7798 76
* 1 7795
+ 7800 200
= 17 7801
imp 7802 76
all 7803
imp 7804 76
imp 7805 76
imp 7799 7806
imp 7807 76
imp 7808 76
imp 7792 7809
imp 7810 76
imp 7811 76
imp 403 7812
imp 7813 76
imp 7814 76
all 7815
imp 7816 76
imp 7817 76
all 7818
imp 7819 76
imp 7820 543
imp 7821 76
imp 7822 76
imp 7784 7823
imp 7824 76
imp 7825 76
all 7826
imp 7827 76
imp 7828 76
all 7829
imp 7830 76
imp 7831 76
all 7832
imp 7833 76
imp 7834 76
all 7835
imp 7836 76
imp 7783 7837
imp 7838 76
imp 7779 7839
imp 7840 76
imp 7841 578
imp 7842 76
imp 7843 76
all 7844
imp 7845 76
imp 7846 699
imp 7847 76
imp 7848 76
all 7849
imp 7850 76
imp 7851 76
all 7852
imp 7853 76
imp 7854 6301
imp 7855 76
imp 7856 76
all 7857
imp 7858 76
imp 7859 76
all 7860
imp 7861 76
imp 7862 755
imp 7863 76
imp 7864 76
imp 296 7865
imp 7866 76
imp 7867 76
all 7868
imp 7869 76
imp 7870 76
all 7871
imp 7872 76
imp 7773 7873
all 7874
imp 7875 76
imp 7769 7876
imp 7877 76
imp 7878 76
imp 332 7879
imp 7880 76
imp 7881 76
all 7882
imp 7883 76
imp 7884 76
all 7885
imp 7886 76
imp 7887 755
imp 7888 76
imp 7889 76
imp 296 7890
imp 7891 76
imp 7892 76
all 7893
imp 7894 76
imp 7895 76
all 7896
imp 7897 76
imp 1424 7898
all 7899
imp 7900 76
imp 1420 7901
imp 7902 76
imp 7903 76
imp 332 7904
imp 7905 76
imp 7906 76
all 7907
imp 7908 76
imp 7909 76
all 7910
imp 7911 76
= 4437 861
imp 7913 76
all 7914
imp 7915 76
imp 7916 161
= 1625 433
imp 7918 76
all 7919
imp 7920 76
= 1630 1262
imp 4483 1704
imp 7923 76
imp 7924 76
imp 7922 7925
imp 7926 76
imp 7927 76
all 7928
imp 7929 76
imp 7930 76
all 7931
imp 7932 76
imp 7933 76
all 7934
imp 7935 76
imp 7936 76
all 7937
imp 7938 76
imp 7921 7939
imp 7940 76
imp 7917 7941
imp 7942 76
imp 7943 1736
imp 7944 76
imp 7945 76
all 7946
imp 7947 76
imp 7948 1800
imp 7949 76
imp 7950 76
all 7951
imp 7952 76
imp 7953 76
all 7954
imp 7955 76
imp 7956 4078
imp 7957 76
imp 7958 76
all 7959
imp 7960 76
imp 7961 76
all 7962
imp 7963 76
imp 7964 755
imp 7965 76
imp 7966 76
imp 296 7967
imp 7968 76
imp 7969 76
all 7970
imp 7971 76
imp 7972 76
all 7973
imp 7974 76
imp 5769 7975
all 7976
imp 7977 76
imp 5765 7978
imp 7979 76
imp 7980 76
imp 332 7981
imp 7982 76
imp 7983 76
all 7984
imp 7985 76
imp 7986 76
all 7987
imp 7988 76
imp 7989 1861
imp 7990 76
imp 7991 76
imp 7912 7992
imp 7993 76
imp 7994 76
all 7995
imp 7996 76
imp 7997 76
all 7998
imp 7999 76
imp 7757 8000
all 8001
imp 1249 7541
all 8003
imp 8004 76
imp 1245 8005
imp 8006 76
imp 8007 76
imp 332 8008
imp 8009 76
imp 8010 76
all 8011
imp 8012 76
imp 8013 76
all 8014
imp 8015 76
imp 8016 755
imp 8017 76
imp 8018 76
imp 296 8019
imp 8020 76
imp 8021 76
all 8022
imp 8023 76
imp 8024 76
all 8025
imp 8026 76
imp 1230 8027
all 8028
imp 8029 76
imp 1226 8030
imp 8031 76
imp 8032 76
imp 332 8033
imp 8034 76
imp 8035 76
all 8036
imp 8037 76
imp 8038 76
all 8039
imp 8040 76
+ 4456 1
= 8042 375
imp 8043 76
all 8044
imp 8045 76
imp 8046 161
= 381 3990
imp 8048 76
all 8049
imp 8050 76
= 387 5407
v n38
= 147 8053
imp 8054 76
all 8055
imp 8056 76
imp 8057 428
all 8058
all 8059
s 6500
* 8061 5
s 8062
= 432 8063
imp 8064 76
all 8065
imp 8066 76
* 1 8063
+ 8068 200
= 17 8069
imp 8070 76
all 8071
imp 8072 76
imp 8073 76
imp 8067 8074
imp 8075 76
imp 8076 76
imp 8060 8077
imp 8078 76
imp 8079 76
imp 403 8080
imp 8081 76
imp 8082 76
all 8083
imp 8084 76
imp 8085 76
all 8086
imp 8087 76
imp 8088 543
imp 8089 76
imp 8090 76
imp 8052 8091
imp 8092 76
imp 8093 76
all 8094
imp 8095 76
imp 8096 76
all 8097
imp 8098 76
imp 8099 76
all 8100
imp 8101 76
imp 8102 76
all 8103
imp 8104 76
imp 8051 8105
imp 8106 76
imp 8047 8107
imp 8108 76
imp 8109 578
imp 8110 76
imp 8111 76
all 8112
imp 8113 76
imp 8114 699
imp 8115 76
imp 8116 76
all 8117
imp 8118 76
imp 8119 76
all 8120
imp 8121 76
imp 8122 6587
imp 8123 76
imp 8124 76
all 8125
imp 8126 76
imp 8127 76
all 8128
imp 8129 76
imp 8130 755
imp 8131 76
imp 8132 76
imp 296 8133
imp 8134 76
imp 8135 76
all 8136
imp 8137 76
imp 8138 76
all 8139
imp 8140 76
imp 1440 8141
all 8142
imp 8143 76
imp 1436 8144
imp 8145 76
imp 8146 76
imp 332 8147
imp 8148 76
imp 8149 76
all 8150
imp 8151 76
imp 8152 76
all 8153
imp 8154 76
imp 8155 755
imp 8156 76
imp 8157 76
imp 296 8158
imp 8159 76
imp 8160 76
all 8161
imp 8162 76
imp 8163 76
all 8164
imp 8165 76
imp 1424 8166
all 8167
imp 8168 76
imp 1420 8169
imp 8170 76
imp 8171 76
imp 332 8172
imp 8173 76
imp 8174 76
all 8175
imp 8176 76
imp 8177 76
all 8178
imp 8179 76
= 5396 861
imp 8181 76
all 8182
imp 8183 76
imp 8184 161
= 1625 1270
imp 8186 76
all 8187
imp 8188 76
= 1630 3998
imp 5442 1704
imp 8191 76
imp 8192 76
imp 8190 8193
imp 8194 76
imp 8195 76
all 8196
imp 8197 76
imp 8198 76
all 8199
imp 8200 76
imp 8201 76
all 8202
imp 8203 76
imp 8204 76
all 8205
imp 8206 76
imp 8189 8207
imp 8208 76
imp 8185 8209
imp 8210 76
imp 8211 1736
imp 8212 76
imp 8213 76
all 8214
imp 8215 76
imp 8216 1800
imp 8217 76
imp 8218 76
all 8219
imp 8220 76
imp 8221 76
all 8222
imp 8223 76
imp 8224 3159
imp 8225 76
imp 8226 76
all 8227
imp 8228 76
imp 8229 76
all 8230
imp 8231 76
imp 8232 755
imp 8233 76
imp 8234 76
imp 296 8235
imp 8236 76
imp 8237 76
all 8238
imp 8239 76
imp 8240 76
all 8241
imp 8242 76
imp 1618 8243
all 8244
imp 8245 76
imp 1614 8246
imp 8247 76
imp 8248 76
imp 332 8249
imp 8250 76
imp 8251 76
all 8252
imp 8253 76
imp 8254 76
all 8255
imp 8256 76
imp 8257 1861
imp 8258 76
imp 8259 76
imp 8180 8260
imp 8261 76
imp 8262 76
all 8263
imp 8264 76
imp 8265 76
all 8266
imp 8267 76
imp 8041 8268
all 8269
all 8270
spec 6918 350 7115
spec 8271 350 8272
spec 8002 587 8273
spec 7743 200 8274
mp 7428 8275 4747
+ 587 114
+ 506 200
* 350 99
+ 8278 8279
= 8277 8280
+ 498 200
+ 587 506
* 367 114
+ 8283 8284
= 8282 8285
= 199 2039
imp 8287 76
all 8288
imp 8289 76
+ 2044 114
= 17 8291
imp 8292 76
all 8293
imp 8294 76
imp 8295 76
imp 8290 8296
imp 8297 76
= 3979 506
imp 8299 76
all 8300
imp 8301 76
imp 8302 161
= 819 1260
imp 8304 76
all 8305
imp 8306 76
= 824 1270
imp 4026 898
imp 8309 76
imp 8310 76
imp 8308 8311
imp 8312 76
imp 8313 76
all 8314
imp 8315 76
imp 8316 76
all 8317
imp 8318 76
imp 8319 76
all 8320
imp 8321 76
imp 8322 76
all 8323
imp 8324 76
imp 8307 8325
imp 8326 76
imp 8303 8327
imp 8328 76
imp 8329 930
imp 8330 76
imp 8331 76
all 8332
imp 8333 76
imp 8334 4535
imp 8335 76
imp 8336 76
all 8337
imp 8338 76
imp 8339 76
all 8340
imp 8341 76
imp 8342 755
imp 8343 76
imp 8344 76
imp 296 8345
imp 8346 76
imp 8347 76
all 8348
imp 8349 76
imp 8350 76
all 8351
imp 8352 76
imp 3978 8353
all 8354
imp 8355 76
imp 8298 8356
imp 8357 76
imp 8358 76
imp 332 8359
imp 8360 76
imp 8361 76
all 8362
imp 8363 76
imp 8364 76
all 8365
imp 8366 76
= 5212 599
imp 8368 76
all 8369
imp 8370 76
imp 8371 161
+ 599 1
= 8373 714
imp 8374 76
all 8375
imp 8376 76
+ 372 99
= 8378 601
= 199 2691
imp 8380 76
all 8381
imp 8382 76
+ 2696 114
= 17 8384
imp 8385 76
all 8386
imp 8387 76
imp 8388 76
imp 8383 8389
imp 8390 76
imp 8391 76
imp 2689 8392
imp 8393 76
imp 8394 76
imp 403 8395
imp 8396 76
imp 8397 76
all 8398
imp 8399 76
imp 8400 76
all 8401
imp 8402 76
imp 8403 540
imp 8404 76
imp 8405 76
imp 5256 8406
imp 8407 76
imp 8408 76
imp 8379 8409
imp 8410 76
imp 8411 76
all 8412
imp 8413 76
imp 8414 76
all 8415
imp 8416 76
imp 8417 76
all 8418
imp 8419 76
imp 8420 76
all 8421
imp 8422 76
imp 8377 8423
imp 8424 76
imp 8372 8425
imp 8426 76
= 599 565
imp 8428 76
all 8429
imp 8430 76
imp 8431 570
imp 8431 76
imp 8433 573
imp 8434 76
imp 8432 8435
imp 8436 76
imp 8437 76
imp 8427 8438
imp 8439 76
imp 8440 76
all 8441
imp 8442 76
* 2037 469
s 8444
= 7 8445
imp 8446 76
all 8447
imp 8448 76
* 1 8445
+ 8450 5
= 601 8451
imp 8452 76
all 8453
imp 8454 76
imp 8455 76
imp 8449 8456
imp 8457 76
imp 8458 725
imp 8459 76
imp 8460 76
imp 8443 8461
imp 8462 76
imp 8463 76
all 8464
imp 8465 76
imp 8466 76
all 8467
imp 8468 76
= 498 8
imp 8470 76
imp 8469 8471
imp 8472 76
imp 8473 76
imp 8367 8474
imp 8475 76
imp 8476 76
all 8477
imp 8478 76
imp 8479 76
all 8480
s 585
* 8482 5
s 8483
= 2434 8484
imp 8485 76
all 8486
imp 8487 76
* 1 8484
+ 8489 350
= 17 8490
imp 8491 76
all 8492
imp 8493 76
imp 8494 76
imp 8488 8495
imp 8496 76
= 7 643
imp 8498 76
all 8499
imp 8500 76
= 5535 506
imp 8502 76
all 8503
imp 8504 76
imp 8505 161
= 819 601
imp 8507 76
all 8508
imp 8509 76
= 824 2682
imp 5582 898
imp 8512 76
imp 8513 76
imp 8511 8514
imp 8515 76
imp 8516 76
all 8517
imp 8518 76
imp 8519 76
all 8520
imp 8521 76
imp 8522 76
all 8523
imp 8524 76
imp 8525 76
all 8526
imp 8527 76
imp 8510 8528
imp 8529 76
imp 8506 8530
imp 8531 76
imp 8532 930
imp 8533 76
imp 8534 76
all 8535
imp 8536 76
imp 8537 4078
imp 8538 76
imp 8539 76
all 8540
imp 8541 76
imp 8542 76
all 8543
imp 8544 76
imp 8545 755
imp 8546 76
imp 8547 76
imp 296 8548
imp 8549 76
imp 8550 76
all 8551
imp 8552 76
imp 8553 76
all 8554
imp 8555 76
imp 8501 8556
all 8557
imp 8558 76
imp 8497 8559
imp 8560 76
imp 8561 76
imp 332 8562
imp 8563 76
imp 8564 76
all 8565
imp 8566 76
imp 8567 76
all 8568
imp 8569 76
s 643
* 8571 5
s 8572
= 333 8573
imp 8574 76
all 8575
imp 8576 76
* 1 8573
+ 8578 99
= 17 8579
imp 8580 76
all 8581
imp 8582 76
imp 8583 76
imp 8577 8584
imp 8585 76
= 7 2037
imp 8587 76
all 8588
imp 8589 76
= 1442 506
imp 8591 76
all 8592
imp 8593 76
imp 8594 161
= 819 388
imp 8596 76
all 8597
imp 8598 76
= 824 433
imp 1488 898
imp 8601 76
imp 8602 76
imp 8600 8603
imp 8604 76
imp 8605 76
all 8606
imp 8607 76
imp 8608 76
all 8609
imp 8610 76
imp 8611 76
all 8612
imp 8613 76
imp 8614 76
all 8615
imp 8616 76
imp 8599 8617
imp 8618 76
imp 8595 8619
imp 8620 76
imp 8621 930
imp 8622 76
imp 8623 76
all 8624
imp 8625 76
imp 8626 3159
imp 8627 76
imp 8628 76
all 8629
imp 8630 76
imp 8631 76
all 8632
imp 8633 76
imp 8634 755
imp 8635 76
imp 8636 76
imp 296 8637
imp 8638 76
imp 8639 76
all 8640
imp 8641 76
imp 8642 76
all 8643
imp 8644 76
imp 8590 8645
all 8646
imp 8647 76
imp 8586 8648
imp 8649 76
imp 8650 76
imp 332 8651
imp 8652 76
imp 8653 76
all 8654
imp 8655 76
imp 8656 76
all 8657
imp 8658 76
= 3061 506
imp 8660 76
all 8661
imp 8662 76
imp 8663 161
= 819 2682
imp 8665 76
all 8666
imp 8667 76
= 824 404
imp 3107 898
imp 8670 76
imp 8671 76
imp 8669 8672
imp 8673 76
imp 8674 76
all 8675
imp 8676 76
imp 8677 76
all 8678
imp 8679 76
imp 8680 76
all 8681
imp 8682 76
imp 8683 76
all 8684
imp 8685 76
imp 8668 8686
imp 8687 76
imp 8664 8688
imp 8689 76
imp 8690 930
imp 8691 76
imp 8692 76
all 8693
imp 8694 76
imp 8695 4613
imp 8696 76
imp 8697 76
all 8698
imp 8699 76
imp 8700 76
all 8701
imp 8702 76
imp 8703 755
imp 8704 76
imp 8705 76
imp 296 8706
imp 8707 76
imp 8708 76
all 8709
imp 8710 76
imp 8711 76
all 8712
imp 8713 76
imp 3059 8714
all 8715
imp 8716 76
imp 1134 8717
imp 8718 76
imp 8719 76
imp 332 8720
imp 8721 76
imp 8722 76
all 8723
imp 8724 76
imp 8725 76
all 8726
imp 8727 76
* 1119 601
s 8729
= 7 8730
imp 8731 76
all 8732
imp 8733 76
* 1 8730
+ 8735 5
= 388 8736
imp 8737 76
all 8738
imp 8739 76
imp 8740 76
imp 8734 8741
imp 8742 76
imp 8743 725
imp 8744 76
imp 8745 76
imp 3756 8746
imp 8747 76
imp 8748 76
all 8749
imp 8750 76
imp 8751 76
all 8752
imp 8753 76
imp 8754 1861
imp 8755 76
imp 8756 76
imp 8728 8757
imp 8758 76
imp 8759 76
all 8760
imp 8761 76
imp 8762 76
all 8763
imp 8764 76
imp 8659 8765
imp 1230 8353
all 8767
imp 8768 76
imp 1226 8769
imp 8770 76
imp 8771 76
imp 332 8772
imp 8773 76
imp 8774 76
all 8775
imp 8776 76
imp 8777 76
all 8778
imp 8779 76
= 4437 506
imp 8781 76
all 8782
imp 8783 76
imp 8784 161
= 819 433
imp 8786 76
all 8787
imp 8788 76
= 824 1262
imp 4483 898
imp 8791 76
imp 8792 76
imp 8790 8793
imp 8794 76
imp 8795 76
all 8796
imp 8797 76
imp 8798 76
all 8799
imp 8800 76
imp 8801 76
all 8802
imp 8803 76
imp 8804 76
all 8805
imp 8806 76
imp 8789 8807
imp 8808 76
imp 8785 8809
imp 8810 76
imp 8811 930
imp 8812 76
imp 8813 76
all 8814
imp 8815 76
imp 8816 5935
imp 8817 76
imp 8818 76
all 8819
imp 8820 76
imp 8821 76
all 8822
imp 8823 76
imp 8824 755
imp 8825 76
imp 8826 76
imp 296 8827
imp 8828 76
imp 8829 76
all 8830
imp 8831 76
imp 8832 76
all 8833
imp 8834 76
imp 1424 8835
all 8836
imp 8837 76
imp 1420 8838
imp 8839 76
imp 8840 76
imp 332 8841
imp 8842 76
imp 8843 76
all 8844
imp 8845 76
imp 8846 76
all 8847
imp 8848 76
imp 7294 2096
imp 8850 76
imp 8851 76
all 8852
imp 8853 76
* 507 388
s 8855
= 7 8856
imp 8857 76
all 8858
imp 8859 76
* 1 8856
+ 8861 5
= 1260 8862
imp 8863 76
all 8864
imp 8865 76
imp 8866 76
imp 8860 8867
imp 8868 76
imp 8869 725
imp 8870 76
imp 8871 76
imp 8854 8872
imp 8873 76
imp 8874 76
all 8875
imp 8876 76
imp 8877 76
all 8878
imp 8879 76
imp 8880 1861
imp 8881 76
imp 8882 76
imp 8849 8883
imp 8884 76
imp 8885 76
all 8886
imp 8887 76
imp 8888 76
all 8889
imp 8890 76
imp 8780 8891
all 8892
imp 1065 4613
imp 8894 76
imp 8895 76
all 8896
imp 8897 76
imp 8898 76
all 8899
imp 8900 76
imp 8901 755
imp 8902 76
imp 8903 76
imp 296 8904
imp 8905 76
imp 8906 76
all 8907
imp 8908 76
imp 8909 76
all 8910
imp 8911 76
imp 1230 8912
all 8913
imp 8914 76
imp 1226 8915
imp 8916 76
imp 8917 76
imp 332 8918
imp 8919 76
imp 8920 76
all 8921
imp 8922 76
imp 8923 76
all 8924
imp 8925 76
imp 1966 6301
imp 8927 76
imp 8928 76
all 8929
imp 8930 76
imp 8931 76
all 8932
imp 8933 76
imp 8934 755
imp 8935 76
imp 8936 76
imp 296 8937
imp 8938 76
imp 8939 76
all 8940
imp 8941 76
imp 8942 76
all 8943
imp 8944 76
imp 1424 8945
all 8946
imp 8947 76
imp 1420 8948
imp 8949 76
imp 8950 76
imp 332 8951
imp 8952 76
imp 8953 76
all 8954
imp 8955 76
imp 8956 76
all 8957
imp 8958 76
* 507 1260
s 8960
= 7 8961
imp 8962 76
all 8963
imp 8964 76
* 1 8961
+ 8966 5
= 2682 8967
imp 8968 76
all 8969
imp 8970 76
imp 8971 76
imp 8965 8972
imp 8973 76
imp 8974 725
imp 8975 76
imp 8976 76
imp 2101 8977
imp 8978 76
imp 8979 76
all 8980
imp 8981 76
imp 8982 76
all 8983
imp 8984 76
imp 8985 1861
imp 8986 76
imp 8987 76
imp 8959 8988
imp 8989 76
imp 8990 76
all 8991
imp 8992 76
imp 8993 76
all 8994
imp 8995 76
imp 8926 8996
all 8997
all 8998
= 1262 1887
imp 9000 76
all 9001
imp 9002 76
imp 9003 76
imp 1885 9004
imp 9005 76
imp 9006 725
imp 9007 76
imp 9008 76
imp 1065 9009
imp 9010 76
imp 9011 76
all 9012
imp 9013 76
imp 9014 76
all 9015
imp 9016 76
imp 9017 755
imp 9018 76
imp 9019 76
imp 296 9020
imp 9021 76
imp 9022 76
all 9023
imp 9024 76
imp 9025 76
all 9026
imp 9027 76
imp 1230 9028
all 9029
imp 9030 76
imp 1226 9031
imp 9032 76
imp 9033 76
imp 332 9034
imp 9035 76
imp 9036 76
all 9037
imp 9038 76
imp 9039 76
all 9040
imp 9041 76
= 1453 1974
imp 9043 76
all 9044
imp 9045 76
imp 9046 76
imp 1972 9047
imp 9048 76
imp 9049 725
imp 9050 76
imp 9051 76
imp 1966 9052
imp 9053 76
imp 9054 76
all 9055
imp 9056 76
imp 9057 76
all 9058
imp 9059 76
imp 9060 755
imp 9061 76
imp 9062 76
imp 296 9063
imp 9064 76
imp 9065 76
all 9066
imp 9067 76
imp 9068 76
all 9069
imp 9070 76
imp 1424 9071
all 9072
imp 9073 76
imp 1420 9074
imp 9075 76
imp 9076 76
imp 332 9077
imp 9078 76
imp 9079 76
all 9080
imp 9081 76
imp 9082 76
all 9083
imp 9084 76
= 433 2109
imp 9086 76
all 9087
imp 9088 76
imp 9089 76
imp 2107 9090
imp 9091 76
imp 9092 725
imp 9093 76
imp 9094 76
imp 2101 9095
imp 9096 76
imp 9097 76
all 9098
imp 9099 76
imp 9100 76
all 9101
imp 9102 76
imp 9103 1861
imp 9104 76
imp 9105 76
imp 9085 9106
imp 9107 76
imp 9108 76
all 9109
imp 9110 76
imp 9111 76
all 9112
imp 9113 76
imp 9042 9114
all 9115
all 9116
all 9117
spec 2143 599 4747
spec 9118 861 9119
spec 8999 942 9120
spec 8893 350 9121
spec 8766 506 9122
mp 8570 9123 4747
+ 350 506
+ 498 587
* 942 200
+ 9126 9127
= 9125 9128
+ 367 587
+ 350 498
* 584 506
+ 9131 9132
= 9130 9133
imp 8816 4535
imp 9135 76
imp 9136 76
all 9137
imp 9138 76
imp 9139 76
all 9140
imp 9141 76
imp 9142 755
imp 9143 76
imp 9144 76
imp 296 9145
imp 9146 76
imp 9147 76
all 9148
imp 9149 76
imp 9150 76
all 9151
imp 9152 76
imp 5769 9153
all 9154
imp 9155 76
imp 2204 9156
imp 9157 76
imp 9158 76
imp 332 9159
imp 9160 76
imp 9161 76
all 9162
imp 9163 76
imp 9164 76
all 9165
imp 9166 76
= 1250 714
imp 9168 76
all 9169
imp 9170 76
imp 9171 161
+ 714 1
= 9173 469
imp 9174 76
all 9175
imp 9176 76
+ 601 99
= 9178 1260
= 199 5231
imp 9180 76
all 9181
imp 9182 76
+ 5236 114
= 17 9184
imp 9185 76
all 9186
imp 9187 76
imp 9188 76
imp 9183 9189
imp 9190 76
imp 9191 76
imp 5229 9192
imp 9193 76
imp 9194 76
imp 403 9195
imp 9196 76
imp 9197 76
all 9198
imp 9199 76
imp 9200 76
all 9201
imp 9202 76
imp 9203 540
imp 9204 76
imp 9205 76
imp 1298 9206
imp 9207 76
imp 9208 76
imp 9179 9209
imp 9210 76
imp 9211 76
all 9212
imp 9213 76
imp 9214 76
all 9215
imp 9216 76
imp 9217 76
all 9218
imp 9219 76
imp 9220 76
all 9221
imp 9222 76
imp 9177 9223
imp 9224 76
imp 9172 9225
imp 9226 76
= 714 565
imp 9228 76
all 9229
imp 9230 76
imp 9231 570
imp 9231 76
imp 9233 573
imp 9234 76
imp 9232 9235
imp 9236 76
imp 9237 76
imp 9227 9238
imp 9239 76
imp 9240 76
all 9241
imp 9242 76
* 833 469
s 9244
= 7 9245
imp 9246 76
all 9247
imp 9248 76
* 1 9245
+ 9250 5
= 601 9251
imp 9252 76
all 9253
imp 9254 76
imp 9255 76
imp 9249 9256
imp 9257 76
imp 9258 725
imp 9259 76
imp 9260 76
imp 9243 9261
imp 9262 76
imp 9263 76
all 9264
imp 9265 76
imp 9266 76
all 9267
imp 9268 76
= 350 8
imp 9270 76
imp 9269 9271
imp 9272 76
imp 9273 76
imp 9167 9274
imp 9275 76
imp 9276 76
all 9277
imp 9278 76
imp 9279 76
all 9280
s 2037
* 9282 5
s 9283
= 813 9284
imp 9285 76
all 9286
imp 9287 76
* 1 9284
+ 9289 367
= 17 9290
imp 9291 76
all 9292
imp 9293 76
imp 9294 76
imp 9288 9295
imp 9296 76
= 7 1119
imp 9298 76
all 9299
imp 9300 76
imp 8334 4078
imp 9302 76
imp 9303 76
all 9304
imp 9305 76
imp 9306 76
all 9307
imp 9308 76
imp 9309 755
imp 9310 76
imp 9311 76
imp 296 9312
imp 9313 76
imp 9314 76
all 9315
imp 9316 76
imp 9317 76
all 9318
imp 9319 76
imp 9301 9320
all 9321
imp 9322 76
imp 9297 9323
imp 9324 76
imp 9325 76
imp 332 9326
imp 9327 76
imp 9328 76
all 9329
imp 9330 76
imp 9331 76
all 9332
imp 9333 76
s 1119
* 9335 5
s 9336
= 333 9337
imp 9338 76
all 9339
imp 9340 76
* 1 9337
+ 9342 99
= 17 9343
imp 9344 76
all 9345
imp 9346 76
imp 9347 76
imp 9341 9348
imp 9349 76
= 7 833
imp 9351 76
all 9352
imp 9353 76
imp 8695 3159
imp 9355 76
imp 9356 76
all 9357
imp 9358 76
imp 9359 76
all 9360
imp 9361 76
imp 9362 755
imp 9363 76
imp 9364 76
imp 296 9365
imp 9366 76
imp 9367 76
all 9368
imp 9369 76
imp 9370 76
all 9371
imp 9372 76
imp 9354 9373
all 9374
imp 9375 76
imp 9350 9376
imp 9377 76
imp 9378 76
imp 332 9379
imp 9380 76
imp 9381 76
all 9382
imp 9383 76
imp 9384 76
all 9385
imp 9386 76
= 199 1014
imp 9388 76
all 9389
imp 9390 76
+ 1019 114
= 17 9392
imp 9393 76
all 9394
imp 9395 76
imp 9396 76
imp 9391 9397
imp 9398 76
= 5396 506
imp 9400 76
all 9401
imp 9402 76
imp 9403 161
= 819 1270
imp 9405 76
all 9406
imp 9407 76
= 824 3998
imp 5442 898
imp 9410 76
imp 9411 76
imp 9409 9412
imp 9413 76
imp 9414 76
all 9415
imp 9416 76
imp 9417 76
all 9418
imp 9419 76
imp 9420 76
all 9421
imp 9422 76
imp 9423 76
all 9424
imp 9425 76
imp 9408 9426
imp 9427 76
imp 9404 9428
imp 9429 76
imp 9430 930
imp 9431 76
imp 9432 76
all 9433
imp 9434 76
imp 9435 4613
imp 9436 76
imp 9437 76
all 9438
imp 9439 76
imp 9440 76
all 9441
imp 9442 76
imp 9443 755
imp 9444 76
imp 9445 76
imp 296 9446
imp 9447 76
imp 9448 76
all 9449
imp 9450 76
imp 9451 76
all 9452
imp 9453 76
imp 5395 9454
all 9455
imp 9456 76
imp 9399 9457
imp 9458 76
imp 9459 76
imp 332 9460
imp 9461 76
imp 9462 76
all 9463
imp 9464 76
imp 9465 76
all 9466
imp 9467 76
* 1012 601
s 9469
= 7 9470
imp 9471 76
all 9472
imp 9473 76
* 1 9470
+ 9475 5
= 388 9476
imp 9477 76
all 9478
imp 9479 76
imp 9480 76
imp 9474 9481
imp 9482 76
imp 9483 725
imp 9484 76
imp 9485 76
imp 5646 9486
imp 9487 76
imp 9488 76
all 9489
imp 9490 76
imp 9491 76
all 9492
imp 9493 76
imp 9494 1861
imp 9495 76
imp 9496 76
imp 9468 9497
imp 9498 76
imp 9499 76
all 9500
imp 9501 76
imp 9502 76
all 9503
imp 9504 76
imp 9387 9505
imp 1230 9153
all 9507
imp 9508 76
imp 1226 9509
imp 9510 76
imp 9511 76
imp 332 9512
imp 9513 76
imp 9514 76
all 9515
imp 9516 76
imp 9517 76
all 9518
imp 9519 76
= 5837 506
imp 9521 76
all 9522
imp 9523 76
imp 9524 161
= 819 404
imp 9526 76
all 9527
imp 9528 76
= 824 1453
imp 5883 898
imp 9531 76
imp 9532 76
imp 9530 9533
imp 9534 76
imp 9535 76
all 9536
imp 9537 76
imp 9538 76
all 9539
imp 9540 76
imp 9541 76
all 9542
imp 9543 76
imp 9544 76
all 9545
imp 9546 76
imp 9529 9547
imp 9548 76
imp 9525 9549
imp 9550 76
imp 9551 930
imp 9552 76
imp 9553 76
all 9554
imp 9555 76
imp 9556 5935
imp 9557 76
imp 9558 76
all 9559
imp 9560 76
imp 9561 76
all 9562
imp 9563 76
imp 9564 755
imp 9565 76
imp 9566 76
imp 296 9567
imp 9568 76
imp 9569 76
all 9570
imp 9571 76
imp 9572 76
all 9573
imp 9574 76
imp 1424 9575
all 9576
imp 9577 76
imp 1420 9578
imp 9579 76
imp 9580 76
imp 332 9581
imp 9582 76
imp 9583 76
all 9584
imp 9585 76
imp 9586 76
all 9587
imp 9588 76
= 1442 587
imp 9590 76
all 9591
imp 9592 76
imp 9593 161
= 593 388
imp 9595 76
all 9596
imp 9597 76
= 598 433
imp 1488 673
imp 9600 76
imp 9601 76
imp 9599 9602
imp 9603 76
imp 9604 76
all 9605
imp 9606 76
imp 9607 76
all 9608
imp 9609 76
imp 9610 76
all 9611
imp 9612 76
imp 9613 76
all 9614
imp 9615 76
imp 9598 9616
imp 9617 76
imp 9594 9618
imp 9619 76
imp 9620 2096
imp 9621 76
imp 9622 76
all 9623
imp 9624 76
imp 9625 8872
imp 9626 76
imp 9627 76
all 9628
imp 9629 76
imp 9630 76
all 9631
imp 9632 76
imp 9633 1861
imp 9634 76
imp 9635 76
imp 9589 9636
imp 9637 76
imp 9638 76
all 9639
imp 9640 76
imp 9641 76
all 9642
imp 9643 76
imp 9520 9644
all 9645
spec 8999 375 9120
spec 9646 942 9647
spec 9506 587 9648
mp 9334 9649 4747
+ 942 498
+ 367 350
* 375 587
+ 9652 9653
= 9651 9654
+ 584 350
+ 942 367
* 861 498
+ 9657 9658
= 9656 9659
imp 9556 3495
imp 9661 76
imp 9662 76
all 9663
imp 9664 76
imp 9665 76
all 9666
imp 9667 76
imp 9668 755
imp 9669 76
imp 9670 76
imp 296 9671
imp 9672 76
imp 9673 76
all 9674
imp 9675 76
imp 9676 76
all 9677
imp 9678 76
imp 5836 9679
all 9680
imp 9681 76
imp 2361 9682
imp 9683 76
imp 9684 76
imp 332 9685
imp 9686 76
imp 9687 76
all 9688
imp 9689 76
imp 9690 76
all 9691
imp 9692 76
= 374 316
imp 9694 76
all 9695
imp 9696 76
imp 9697 161
= 317 372
imp 9699 76
all 9700
imp 9701 76
= 2937 388
imp 461 2975
imp 9704 76
imp 9705 76
imp 9703 9706
imp 9707 76
imp 9708 76
all 9709
imp 9710 76
imp 9711 76
all 9712
imp 9713 76
imp 9714 76
all 9715
imp 9716 76
imp 9717 76
all 9718
imp 9719 76
imp 9702 9720
imp 9721 76
imp 9698 9722
imp 9723 76
imp 9724 725
imp 9725 76
imp 9726 76
imp 6085 9727
imp 9728 76
imp 9729 76
all 9730
imp 9731 76
imp 9732 76
all 9733
imp 9734 76
= 367 8
imp 9736 76
imp 9735 9737
imp 9738 76
imp 9739 76
imp 9693 9740
imp 9741 76
imp 9742 76
all 9743
imp 9744 76
imp 9745 76
all 9746
s 833
* 9748 5
s 9749
= 994 9750
imp 9751 76
all 9752
imp 9753 76
* 1 9750
+ 9755 942
= 17 9756
imp 9757 76
all 9758
imp 9759 76
imp 9760 76
imp 9754 9761
imp 9762 76
= 7 1012
imp 9764 76
all 9765
imp 9766 76
imp 8816 3495
imp 9768 76
imp 9769 76
all 9770
imp 9771 76
imp 9772 76
all 9773
imp 9774 76
imp 9775 755
imp 9776 76
imp 9777 76
imp 296 9778
imp 9779 76
imp 9780 76
all 9781
imp 9782 76
imp 9783 76
all 9784
imp 9785 76
imp 9767 9786
all 9787
imp 9788 76
imp 9763 9789
imp 9790 76
imp 9791 76
imp 332 9792
imp 9793 76
imp 9794 76
all 9795
imp 9796 76
imp 9797 76
all 9798
imp 9799 76
s 1012
* 9801 5
s 9802
= 333 9803
imp 9804 76
all 9805
imp 9806 76
* 1 9803
+ 9808 99
= 17 9809
imp 9810 76
all 9811
imp 9812 76
imp 9813 76
imp 9807 9814
imp 9815 76
= 7 373
imp 9817 76
all 9818
imp 9819 76
imp 9435 3495
imp 9821 76
imp 9822 76
all 9823
imp 9824 76
imp 9825 76
all 9826
imp 9827 76
imp 9828 755
imp 9829 76
imp 9830 76
imp 296 9831
imp 9832 76
imp 9833 76
all 9834
imp 9835 76
imp 9836 76
all 9837
imp 9838 76
imp 9820 9839
all 9840
imp 9841 76
imp 9816 9842
imp 9843 76
imp 9844 76
imp 332 9845
imp 9846 76
imp 9847 76
all 9848
imp 9849 76
imp 9850 76
all 9851
imp 9852 76
= 6203 506
imp 9854 76
all 9855
imp 9856 76
imp 9857 161
= 819 1262
imp 9859 76
all 9860
imp 9861 76
= 824 3990
imp 6249 898
imp 9864 76
imp 9865 76
imp 9863 9866
imp 9867 76
imp 9868 76
all 9869
imp 9870 76
imp 9871 76
all 9872
imp 9873 76
imp 9874 76
all 9875
imp 9876 76
imp 9877 76
all 9878
imp 9879 76
imp 9862 9880
imp 9881 76
imp 9858 9882
imp 9883 76
imp 9884 930
imp 9885 76
imp 9886 76
all 9887
imp 9888 76
imp 9889 3495
imp 9890 76
imp 9891 76
all 9892
imp 9893 76
imp 9894 76
all 9895
imp 9896 76
imp 9897 755
imp 9898 76
imp 9899 76
imp 296 9900
imp 9901 76
imp 9902 76
all 9903
imp 9904 76
imp 9905 76
all 9906
imp 9907 76
imp 6202 9908
all 9909
imp 9910 76
imp 485 9911
imp 9912 76
imp 9913 76
imp 332 9914
imp 9915 76
imp 9916 76
all 9917
imp 9918 76
imp 9919 76
all 9920
imp 9921 76
= 1250 316
imp 9923 76
all 9924
imp 9925 76
imp 9926 161
= 317 469
imp 9928 76
all 9929
imp 9930 76
= 2937 1260
imp 1298 2975
imp 9933 76
imp 9934 76
imp 9932 9935
imp 9936 76
imp 9937 76
all 9938
imp 9939 76
imp 9940 76
all 9941
imp 9942 76
imp 9943 76
all 9944
imp 9945 76
imp 9946 76
all 9947
imp 9948 76
imp 9931 9949
imp 9950 76
imp 9927 9951
imp 9952 76
imp 9953 725
imp 9954 76
imp 9955 76
imp 7263 9956
imp 9957 76
imp 9958 76
all 9959
imp 9960 76
imp 9961 76
all 9962
imp 9963 76
imp 9964 1861
imp 9965 76
imp 9966 76
imp 9922 9967
imp 9968 76
imp 9969 76
all 9970
imp 9971 76
imp 9972 76
all 9973
imp 9974 76
imp 9853 9975
imp 1230 9679
all 9977
imp 9978 76
imp 1226 9979
imp 9980 76
imp 9981 76
imp 332 9982
imp 9983 76
imp 9984 76
all 9985
imp 9986 76
imp 9987 76
all 9988
imp 9989 76
= 6489 506
imp 9991 76
all 9992
imp 9993 76
imp 9994 161
= 819 3998
imp 9996 76
all 9997
imp 9998 76
= 824 3072
imp 6535 898
imp 10001 76
imp 10002 76
imp 10000 10003
imp 10004 76
imp 10005 76
all 10006
imp 10007 76
imp 10008 76
all 10009
imp 10010 76
imp 10011 76
all 10012
imp 10013 76
imp 10014 76
all 10015
imp 10016 76
imp 9999 10017
imp 10018 76
imp 9995 10019
imp 10020 76
imp 10021 930
imp 10022 76
imp 10023 76
all 10024
imp 10025 76
imp 10026 3495
imp 10027 76
imp 10028 76
all 10029
imp 10030 76
imp 10031 76
all 10032
imp 10033 76
imp 10034 755
imp 10035 76
imp 10036 76
imp 296 10037
imp 10038 76
imp 10039 76
all 10040
imp 10041 76
imp 10042 76
all 10043
imp 10044 76
imp 1424 10045
all 10046
imp 10047 76
imp 1420 10048
imp 10049 76
imp 10050 76
imp 332 10051
imp 10052 76
imp 10053 76
all 10054
imp 10055 76
imp 10056 76
all 10057
imp 10058 76
= 3061 587
imp 10060 76
all 10061
imp 10062 76
imp 10063 161
= 593 2682
imp 10065 76
all 10066
imp 10067 76
= 598 404
imp 3107 673
imp 10070 76
imp 10071 76
imp 10069 10072
imp 10073 76
imp 10074 76
all 10075
imp 10076 76
imp 10077 76
all 10078
imp 10079 76
imp 10080 76
all 10081
imp 10082 76
imp 10083 76
all 10084
imp 10085 76
imp 10068 10086
imp 10087 76
imp 10064 10088
imp 10089 76
imp 10090 2096
imp 10091 76
imp 10092 76
all 10093
imp 10094 76
= 2495 316
imp 10096 76
all 10097
imp 10098 76
imp 10099 161
= 317 506
imp 10101 76
all 10102
imp 10103 76
= 2937 350
imp 2529 2975
imp 10106 76
imp 10107 76
imp 10105 10108
imp 10109 76
imp 10110 76
all 10111
imp 10112 76
imp 10113 76
all 10114
imp 10115 76
imp 10116 76
all 10117
imp 10118 76
imp 10119 76
all 10120
imp 10121 76
imp 10104 10122
imp 10123 76
imp 10100 10124
imp 10125 76
imp 10126 725
imp 10127 76
imp 10128 76
imp 10095 10129
imp 10130 76
imp 10131 76
all 10132
imp 10133 76
imp 10134 76
all 10135
imp 10136 76
imp 10137 1861
imp 10138 76
imp 10139 76
imp 10059 10140
imp 10141 76
imp 10142 76
all 10143
imp 10144 76
imp 10145 76
all 10146
imp 10147 76
imp 9990 10148
all 10149
imp 9889 2243
imp 10151 76
imp 10152 76
all 10153
imp 10154 76
imp 10155 76
all 10156
imp 10157 76
imp 10158 755
imp 10159 76
imp 10160 76
imp 296 10161
imp 10162 76
imp 10163 76
all 10164
imp 10165 76
imp 10166 76
all 10167
imp 10168 76
imp 1230 10169
all 10170
imp 10171 76
imp 1226 10172
imp 10173 76
imp 10174 76
imp 332 10175
imp 10176 76
imp 10177 76
all 10178
imp 10179 76
imp 10180 76
all 10181
imp 10182 76
= 7774 506
imp 10184 76
all 10185
imp 10186 76
imp 10187 161
= 819 1453
imp 10189 76
all 10190
imp 10191 76
= 824 4448
imp 7820 898
imp 10194 76
imp 10195 76
imp 10193 10196
imp 10197 76
imp 10198 76
all 10199
imp 10200 76
imp 10201 76
all 10202
imp 10203 76
imp 10204 76
all 10205
imp 10206 76
imp 10207 76
all 10208
imp 10209 76
imp 10192 10210
imp 10211 76
imp 10188 10212
imp 10213 76
imp 10214 930
imp 10215 76
imp 10216 76
all 10217
imp 10218 76
imp 10219 2400
imp 10220 76
imp 10221 76
all 10222
imp 10223 76
imp 10224 76
all 10225
imp 10226 76
imp 10227 755
imp 10228 76
imp 10229 76
imp 296 10230
imp 10231 76
imp 10232 76
all 10233
imp 10234 76
imp 10235 76
all 10236
imp 10237 76
imp 1424 10238
all 10239
imp 10240 76
imp 1420 10241
imp 10242 76
imp 10243 76
imp 332 10244
imp 10245 76
imp 10246 76
all 10247
imp 10248 76
imp 10249 76
all 10250
imp 10251 76
= 4437 587
imp 10253 76
all 10254
imp 10255 76
imp 10256 161
= 593 433
imp 10258 76
all 10259
imp 10260 76
= 598 1262
imp 4483 673
imp 10263 76
imp 10264 76
imp 10262 10265
imp 10266 76
imp 10267 76
all 10268
imp 10269 76
imp 10270 76
all 10271
imp 10272 76
imp 10273 76
all 10274
imp 10275 76
imp 10276 76
all 10277
imp 10278 76
imp 10261 10279
imp 10280 76
imp 10257 10281
imp 10282 76
imp 10283 2096
imp 10284 76
imp 10285 76
all 10286
imp 10287 76
imp 10288 2553
imp 10289 76
imp 10290 76
all 10291
imp 10292 76
imp 10293 76
all 10294
imp 10295 76
imp 10296 1861
imp 10297 76
imp 10298 76
imp 10252 10299
imp 10300 76
imp 10301 76
all 10302
imp 10303 76
imp 10304 76
all 10305
imp 10306 76
imp 10183 10307
all 10308
all 10309
spec 2576 599 4747
spec 10310 316 10311
spec 10150 375 10312
spec 9976 498 10313
mp 9800 10314 4747
+ 375 367
+ 584 942
* 599 350
+ 10317 10318
= 10316 10319
+ 861 942
+ 375 584
* 386 367
+ 10322 10323
= 10321 10324
+ 587 200
* 386 5
+ 10326 10327
= 824 10328
+ 498 17
+ 506 114
* 386 1
+ 10331 10332
= 10330 10333
+ 1 584
+ 861 375
* 714 942
+ 10336 10337
= 10335 10338
= 1 599
refl 861
law 10341
subst 10340 861 9131 4747 10342
+ 9652 584
+ 1 375
+ 10345 10337
= 10344 10346
= 1 861
refl 375
law 10349
subst 10348 375 8283 4747 10350
+ 9126 1
+ 10352 10337
= 10344 10353
= 1 375
refl 584
law 10356
subst 10355 584 7126 4747 10357
+ 9652 1
+ 9126 8278
+ 10360 10337
= 10359 10361
= 1 584
refl 942
law 10364
subst 10363 942 3009 4747 10365
+ 9652 4417
* 714 1
+ 10360 10368
= 10367 10369
= 1 942
refl 367
law 10372
subst 10371 367 8 4747 10373
= 10367 1
+ 824 10330
+ 8283 7126
* 386 8
+ 10377 10378
+ 367 114
+ 10380 824
= 10381 1
+ 10328 10333
+ 498 506
* 714 17
+ 10384 10385
* 714 5
+ 10326 10387
+ 10386 10388
= 10389 1
* 1 386
* 5 386
+ 506 587
+ 200 10393
+ 114 10394
+ 10392 10395
+ 10391 10396
* 714 18
+ 10360 10398
= 1 10399
= 10399 1
+ 10391 10392
+ 10395 10402
+ 587 498
+ 506 10404
+ 200 10405
* 5 714
* 17 714
+ 10407 10408
+ 10406 10409
= 10410 1
+ 10392 10394
+ 10391 10412
+ 114 10413
+ 10408 10405
+ 10407 10415
+ 200 10416
= 10417 1
+ 114 10412
+ 10391 10419
+ 200 10415
+ 10407 10421
+ 10407 1
= 10422 10423
+ 10408 1
+ 200 10425
+ 200 1
+ 10408 10427
= 10426 10428
+ 506 8
+ 5 819
= 10430 10431
all 10432
spec 34 114 4747
spec 10433 10392 10434
spec 10429 10394 10435
refl 10420
law 10437
subst 10424 10419 10396 10436 10438
+ 200 10423
+ 10407 10427
= 10440 10441
spec 10433 10391 10434
spec 10442 10412 10443
subst 10418 10420 10397 10439 10444
+ 10394 10402
+ 114 10446
+ 10405 10409
+ 200 10448
= 10449 10427
= 10448 1
+ 10392 10393
+ 10391 10452
+ 200 10453
+ 10408 10404
+ 10407 10455
+ 506 10456
= 10457 1
+ 200 10452
+ 10391 10459
+ 506 10455
+ 10407 10461
= 10462 10423
+ 506 10425
+ 10408 819
= 10464 10465
+ 587 8
+ 5 593
= 10467 10468
all 10469
spec 34 200 4747
spec 10470 10392 10471
spec 10466 10393 10472
refl 10460
law 10474
subst 10463 10459 10412 10473 10475
+ 506 10423
+ 10407 819
= 10477 10478
spec 10470 10391 10471
spec 10479 10452 10480
subst 10458 10460 10413 10476 10481
+ 10393 10402
+ 200 10483
+ 10404 10409
+ 506 10485
= 10486 819
= 10485 1
+ 10392 587
+ 10391 10489
+ 506 10490
+ 10408 498
+ 10407 10492
+ 587 10493
= 10494 1
+ 506 10489
+ 10391 10496
+ 587 10492
+ 10407 10498
= 10499 10423
+ 587 10425
+ 10408 593
= 10501 10502
+ 498 8
+ 498 1
+ 5 10505
= 10504 10506
all 10507
spec 34 506 4747
spec 10508 10392 10509
spec 10503 587 10510
refl 10497
law 10512
subst 10500 10496 10452 10511 10513
+ 587 10423
+ 10407 593
= 10515 10516
spec 10508 10391 10509
spec 10517 10489 10518
subst 10495 10497 10453 10514 10519
+ 587 10402
+ 506 10521
+ 498 10409
+ 587 10523
= 10524 593
= 10523 1
+ 587 10392
+ 10391 10527
+ 498 10408
+ 10407 10529
= 10530 10423
+ 1 498
= 10505 10532
spec 15 587 4747
spec 10533 10392 10534
refl 10528
law 10536
subst 10531 10527 10489 10535 10537
+ 498 10423
+ 10407 10505
= 10539 10540
+ 350 8
+ 5 1071
= 10542 10543
all 10544
spec 34 587 4747
spec 10545 10391 10546
spec 10541 10392 10547
subst 10526 10528 10490 10538 10548
refl 10522
law 10550
subst 10525 10521 10490 10549 10551
+ 10404 1
+ 587 10505
= 10553 10554
+ 498 5
+ 10556 1
= 10557 10504
all 10558
spec 23 506 4747
spec 10559 587 10560
spec 10555 10402 10561
subst 10488 10522 10491 10552 10562
subst 10488 10491 10453 10520 10563
refl 10484
law 10565
subst 10487 10483 10453 10564 10566
+ 10405 1
+ 506 10553
= 10568 10569
+ 587 5
+ 10571 1
= 10572 10467
all 10573
spec 23 200 4747
spec 10574 10393 10575
spec 10570 10402 10576
subst 10451 10484 10454 10567 10577
subst 10451 10454 10413 10482 10578
refl 10447
law 10580
subst 10450 10446 10413 10579 10581
+ 10406 1
+ 200 10568
= 10583 10584
+ 506 5
+ 10586 1
= 10587 10430
all 10588
spec 23 114 4747
spec 10589 10394 10590
spec 10585 10402 10591
subst 10411 10447 10414 10582 10592
subst 10411 10414 10397 10445 10593
+ 10395 10378
+ 10406 10398
= 10596 10583
= 10398 1
* 386 13
+ 5 17
* 714 10600
= 10601 1
+ 10332 10327
+ 10387 10385
= 10604 1
+ 10391 10327
+ 10407 10385
= 10607 10423
* 1 714
= 10368 10609
spec 59 386 4747
spec 10610 5 10611
refl 10606
law 10613
subst 10608 10327 10392 10612 10614
+ 1 10385
= 10604 10616
spec 10610 1 10611
refl 10603
law 10619
subst 10617 10332 10391 10618 10620
subst 10605 10606 10402 10615 10621
* 714 8
+ 10387 10368
= 10623 10624
* 372 8
* 372 5
* 372 1
+ 10627 10628
= 10626 10629
all 10630
spec 67 386 4747
spec 10631 1 10632
spec 10625 5 10633
subst 10602 10603 10402 10622 10634
= 10398 10368
= 25 42
spec 15 5 4747
spec 10637 1 10638
refl 10378
law 10640
subst 10636 8 13 10639 10641
subst 10598 10599 10402 10635 10642
refl 10595
law 10644
subst 10597 10378 10402 10643 10645
+ 1 10398
= 10399 10647
= 10360 1
+ 114 200
+ 10393 10650
+ 200 506
+ 10404 10652
= 10653 1
+ 200 587
+ 114 10655
+ 506 10656
+ 506 498
+ 200 10658
+ 587 10659
= 10660 1
+ 506 10655
+ 114 10662
+ 587 10658
+ 200 10664
= 10665 10427
+ 587 819
+ 506 593
= 10667 10668
spec 10508 200 10509
spec 10669 587 10670
refl 10663
law 10672
subst 10666 10662 10394 10671 10673
+ 587 10427
+ 200 593
= 10675 10676
spec 10508 114 10509
spec 10677 10655 10678
subst 10661 10663 10395 10674 10679
+ 587 10650
+ 506 10681
+ 498 10652
+ 587 10683
= 10684 593
= 10683 1
+ 114 10326
+ 200 10384
= 10688 10427
spec 10533 200 10534
refl 10687
law 10691
subst 10689 10326 10655 10690 10692
+ 498 10427
+ 200 10505
= 10694 10695
spec 10545 114 10546
spec 10696 200 10697
subst 10686 10687 10656 10693 10698
refl 10682
law 10700
subst 10685 10681 10656 10699 10701
spec 10555 10650 10561
subst 10654 10682 10657 10702 10703
subst 10654 10657 10395 10680 10704
+ 10393 7126
+ 10404 8278
= 10707 10553
+ 1 506
= 819 10709
spec 15 200 4747
spec 10710 114 10711
refl 10706
law 10713
subst 10708 7126 10650 10712 10714
+ 1 8278
= 10360 10716
spec 10533 506 10534
refl 10377
law 10719
subst 10717 8283 10393 10718 10720
subst 10649 10706 10651 10715 10721
subst 10649 10651 10395 10705 10722
refl 10379
law 10724
subst 10648 10377 10395 10723 10725
subst 10401 10595 10403 10646 10726
subst 10401 10403 10397 10594 10727
subst 10400 10379 10397 10728 10725
+ 10392 10655
+ 114 506
+ 10391 10731
+ 10730 10732
+ 10408 10658
+ 10407 10655
+ 10734 10735
= 10736 1
+ 10391 10395
+ 10392 10738
+ 10408 10423
+ 10407 10425
= 10740 10741
* 99 372
+ 10743 8
+ 10743 1
+ 5 10745
= 10744 10746
all 10747
spec 34 10392 4747
spec 10748 10391 10749
spec 10742 10395 10750
+ 10655 10732
+ 10392 10752
+ 10658 10735
+ 10408 10754
= 10755 10425
= 10754 1
+ 114 10393
+ 10391 10758
+ 200 10759
+ 200 10404
+ 10407 10761
+ 506 10762
= 10763 1
+ 200 10758
+ 10391 10765
+ 506 10761
+ 10407 10767
= 10768 10423
+ 506 10427
+ 200 819
= 10770 10771
spec 10470 114 10471
spec 10772 10393 10773
refl 10766
law 10775
subst 10769 10765 10395 10774 10776
spec 10479 10758 10480
subst 10764 10766 10738 10777 10778
+ 587 10732
+ 200 10780
+ 498 10735
+ 506 10782
= 10783 819
= 10782 1
+ 587 10731
+ 10391 10786
+ 498 10655
+ 10407 10788
= 10789 10423
= 10788 1
+ 114 8283
+ 200 9126
= 10793 10427
refl 10792
law 10795
subst 10794 8283 10393 10718 10796
spec 10696 506 10697
subst 10791 10792 10758 10797 10798
refl 10787
law 10800
subst 10790 10786 10758 10799 10801
spec 10541 10731 10547
subst 10785 10787 10759 10802 10803
refl 10781
law 10805
subst 10784 10780 10759 10804 10806
+ 10658 1
+ 506 10505
= 10808 10809
spec 10574 587 10575
spec 10810 10732 10811
subst 10757 10781 10760 10807 10812
subst 10757 10760 10738 10779 10813
refl 10753
law 10815
subst 10756 10752 10738 10814 10816
+ 10734 1
+ 10408 10808
= 10818 10819
+ 10743 5
+ 10821 1
= 10822 10744
all 10823
spec 23 10392 4747
spec 10824 10655 10825
spec 10820 10732 10826
subst 10737 10753 10739 10817 10827
subst 10737 10739 10397 10751 10828
+ 10730 10333
+ 10734 10388
= 10831 10818
= 10388 1
+ 10731 10391
+ 10655 10407
= 10835 1
+ 10391 506
+ 114 10837
spec 10442 506 10443
+ 506 10391
+ 114 10840
+ 587 10407
+ 200 10842
= 10843 10427
+ 1 587
= 593 10845
spec 15 506 4747
spec 10846 10391 10847
refl 10841
law 10849
subst 10844 10840 10837 10848 10850
+ 10655 1
= 10852 10676
spec 10589 506 10590
spec 10853 10391 10854
subst 10836 10841 10838 10851 10855
subst 10836 10838 10732 10839 10856
+ 10731 10332
+ 10655 10387
= 10859 10852
refl 10858
law 10861
subst 10860 10332 10391 10618 10862
+ 1 10387
= 10388 10864
spec 10846 114 10847
refl 10333
law 10867
subst 10865 10331 10731 10866 10868
subst 10833 10858 10834 10863 10869
subst 10833 10834 10732 10857 10870
refl 10830
law 10872
subst 10832 10333 10732 10871 10873
+ 1 10388
= 10389 10875
= 10386 1
+ 10655 10392
+ 10658 10408
= 10879 1
+ 200 10489
spec 10466 587 10472
+ 200 10527
+ 506 10529
= 10884 819
refl 10883
law 10886
subst 10885 10527 10489 10535 10887
spec 10810 10392 10811
subst 10880 10883 10881 10888 10889
subst 10880 10881 10730 10882 10890
+ 10655 10327
+ 10658 10385
= 10893 10808
refl 10892
law 10895
subst 10894 10327 10392 10612 10896
= 10386 10616
refl 10328
law 10899
subst 10898 10326 10655 10690 10900
subst 10877 10892 10878 10897 10901
subst 10877 10878 10730 10891 10902
refl 10383
law 10904
subst 10876 10328 10730 10903 10905
subst 10390 10830 10733 10874 10906
subst 10390 10733 10397 10829 10907
subst 10390 10397 10379 10729 10908
+ 1 824
= 10910 10389
= 1 10380
refl 824
law 10913
subst 10912 824 10328 4747 10914
+ 10386 1
= 10916 10389
= 1 824
refl 10330
law 10919
subst 10918 10330 10333 4747 10920
subst 10917 10333 10330 10921 10905
subst 10911 10328 824 10915 10922
subst 10382 10383 10379 10909 10923
+ 498 350
+ 99 10925
+ 17 10926
= 1 10381
+ 99 350
+ 17 498
+ 10929 10930
+ 114 367
+ 10932 10929
= 10933 1
+ 17 10925
+ 99 10935
+ 114 100
+ 99 115
= 10937 10938
+ 200 8
+ 5 10427
= 10940 10941
all 10942
spec 34 99 4747
spec 10943 17 10944
spec 10939 10925 10945
+ 350 10930
+ 99 10947
+ 367 10929
+ 114 10949
= 10950 115
= 10949 1
+ 17 9131
+ 99 9652
= 10954 100
+ 1 367
= 2186 10956
spec 15 350 4747
spec 10957 498 10958
refl 10953
law 10960
subst 10955 9131 10925 10959 10961
+ 367 100
+ 99 2186
= 10963 10964
+ 942 8
+ 942 1
+ 5 10967
= 10966 10968
all 10969
spec 34 350 4747
spec 10970 17 10971
spec 10965 498 10972
subst 10952 10953 10935 10962 10973
refl 10948
law 10975
subst 10951 10947 10935 10974 10976
+ 10932 1
+ 114 2186
= 10978 10979
+ 200 5
+ 10981 1
= 10982 10940
all 10983
spec 23 99 4747
spec 10984 350 10985
spec 10980 10930 10986
subst 10934 10948 10936 10977 10987
subst 10934 10936 10927 10946 10988
+ 10929 10330
+ 10932 824
= 10991 10978
+ 1 350
= 1071 10993
spec 15 498 4747
spec 10994 17 10995
refl 10990
law 10997
subst 10992 10330 10930 10996 10998
= 10381 10910
spec 10957 99 10958
refl 10376
law 11002
subst 11000 824 10929 11001 11003
subst 10382 10990 10931 10999 11004
subst 10382 10931 10927 10989 11005
subst 10928 10376 10927 11006 11003
+ 17 99
+ 10925 11008
+ 350 367
+ 99 114
+ 11010 11011
= 11012 1
+ 17 10929
+ 498 11014
+ 99 10932
+ 350 11016
= 11017 1
+ 498 10929
+ 17 11019
+ 350 10932
+ 99 11021
= 11022 100
+ 350 115
+ 114 1071
= 11024 11025
+ 367 8
+ 5 2186
= 11027 11028
all 11029
spec 34 498 4747
spec 11030 99 11031
spec 11026 350 11032
refl 11020
law 11034
subst 11023 11019 10926 11033 11035
+ 350 100
+ 99 1071
= 11037 11038
spec 11030 17 11031
spec 11039 10929 11040
subst 11018 11020 10927 11036 11041
+ 350 11008
+ 498 11043
+ 367 11011
+ 350 11045
= 11046 1071
= 11045 1
+ 17 824
+ 99 10380
= 11050 100
refl 11049
law 11052
subst 11051 824 10929 11001 11053
spec 10965 99 10972
subst 11048 11049 11014 11054 11055
refl 11044
law 11057
subst 11047 11043 11014 11056 11058
+ 11010 1
+ 350 2186
= 11060 11061
+ 367 5
+ 11063 1
= 11064 11027
all 11065
spec 23 498 4747
spec 11066 350 11067
spec 11062 11008 11068
subst 11013 11044 11015 11059 11069
subst 11013 11015 10927 11042 11070
+ 10925 3009
+ 11010 4417
= 11073 11060
+ 1 114
= 115 11075
spec 15 99 4747
spec 11076 17 11077
refl 11072
law 11079
subst 11074 3009 11008 11078 11080
+ 1 4417
= 10367 11082
+ 9131 3009
refl 11084
law 11085
subst 11083 9131 10925 10959 11086
subst 10375 11072 11009 11081 11087
subst 10375 11009 10927 11071 11088
subst 10375 10927 10376 11007 11089
subst 10375 10376 10379 10924 11090
subst 10370 8 367 10374 11091
subst 10362 3009 942 10366 11092
subst 10354 7126 584 10358 11093
subst 10347 8283 375 10351 11094
subst 10339 9131 861 10343 11095
intro 11096
* 373 388
s 11098
= 7 11099
imp 11100 76
all 11101
imp 11102 76
* 1 11099
+ 11104 5
= 1260 11105
imp 11106 76
all 11107
imp 11108 76
imp 11109 76
imp 11103 11110
imp 11111 76
imp 11112 2890
imp 11113 76
imp 11114 76
imp 6085 11115
imp 11116 76
imp 11117 76
all 11118
imp 11119 76
imp 11120 76
all 11121
imp 11122 76
* 373 2682
s 11124
= 7 11125
imp 11126 76
all 11127
imp 11128 76
* 1 11125
+ 11130 5
= 433 11131
imp 11132 76
all 11133
imp 11134 76
imp 11135 76
imp 11129 11136
imp 11137 76
= 506 52
imp 11139 76
imp 11138 11140
imp 11141 76
imp 11142 76
imp 6085 11143
imp 11144 76
imp 11145 76
all 11146
imp 11147 76
imp 11148 76
all 11149
imp 11150 76
= 2434 1676
imp 11152 76
all 11153
imp 11154 76
+ 1681 350
= 17 11156
imp 11157 76
all 11158
imp 11159 76
imp 11160 76
imp 11155 11161
imp 11162 76
= 6489 404
imp 11164 76
all 11165
imp 11166 76
imp 11167 161
+ 404 1
= 11169 3998
imp 11170 76
all 11171
imp 11172 76
+ 1453 99
= 11174 3072
= 199 5858
imp 11176 76
all 11177
imp 11178 76
+ 5863 114
= 17 11180
imp 11181 76
all 11182
imp 11183 76
imp 11184 76
imp 11179 11185
imp 11186 76
imp 11187 76
imp 5855 11188
imp 11189 76
imp 11190 76
imp 403 11191
imp 11192 76
imp 11193 76
all 11194
imp 11195 76
imp 11196 76
all 11197
imp 11198 76
imp 11199 540
imp 11200 76
imp 11201 76
imp 6535 11202
imp 11203 76
imp 11204 76
imp 11175 11205
imp 11206 76
imp 11207 76
all 11208
imp 11209 76
imp 11210 76
all 11211
imp 11212 76
imp 11213 76
all 11214
imp 11215 76
imp 11216 76
all 11217
imp 11218 76
imp 11173 11219
imp 11220 76
imp 11168 11221
imp 11222 76
= 404 565
imp 11224 76
all 11225
imp 11226 76
imp 11227 570
imp 11227 76
imp 11229 573
imp 11230 76
imp 11228 11231
imp 11232 76
imp 11233 76
imp 11223 11234
imp 11235 76
imp 11236 76
all 11237
imp 11238 76
= 5396 587
imp 11240 76
all 11241
imp 11242 76
imp 11243 161
= 593 1270
imp 11245 76
all 11246
imp 11247 76
= 598 3998
imp 5442 673
imp 11250 76
imp 11251 76
imp 11249 11252
imp 11253 76
imp 11254 76
all 11255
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
imp 11248 11266
imp 11267 76
imp 11244 11268
imp 11269 76
imp 11270 696
imp 11271 76
imp 11272 76
imp 11239 11273
imp 11274 76
imp 11275 76
all 11276
imp 11277 76
imp 11278 76
all 11279
imp 11280 76
imp 11281 5935
imp 11282 76
imp 11283 76
all 11284
imp 11285 76
imp 11286 76
all 11287
imp 11288 76
imp 11289 755
imp 11290 76
imp 11291 76
imp 296 11292
imp 11293 76
imp 11294 76
all 11295
imp 11296 76
imp 11297 76
all 11298
imp 11299 76
imp 7522 11300
all 11301
imp 11302 76
imp 11163 11303
imp 11304 76
imp 11305 76
imp 332 11306
imp 11307 76
imp 11308 76
all 11309
imp 11310 76
imp 11311 76
all 11312
imp 11313 76
= 994 1676
imp 11315 76
all 11316
imp 11317 76
+ 1681 942
= 17 11319
imp 11320 76
all 11321
imp 11322 76
imp 11323 76
imp 11318 11324
imp 11325 76
imp 11281 6587
imp 11327 76
imp 11328 76
all 11329
imp 11330 76
imp 11331 76
all 11332
imp 11333 76
imp 11334 755
imp 11335 76
imp 11336 76
imp 296 11337
imp 11338 76
imp 11339 76
all 11340
imp 11341 76
imp 11342 76
all 11343
imp 11344 76
imp 7522 11345
all 11346
imp 11347 76
imp 11326 11348
imp 11349 76
imp 11350 76
imp 332 11351
imp 11352 76
imp 11353 76
all 11354
imp 11355 76
imp 11356 76
all 11357
imp 11358 76
= 1619 833
imp 11360 76
all 11361
imp 11362 76
= 5212 1012
imp 11364 76
all 11365
imp 11366 76
= 586 2691
imp 11368 76
all 11369
imp 11370 76
+ 2696 584
= 17 11372
imp 11373 76
all 11374
imp 11375 76
imp 11376 76
imp 11371 11377
imp 11378 76
= 7774 1262
imp 11380 76
all 11381
imp 11382 76
imp 11383 161
+ 1262 1
= 11385 1453
imp 11386 76
all 11387
imp 11388 76
+ 3990 99
= 11390 4448
= 199 6224
imp 11392 76
all 11393
imp 11394 76
+ 6229 114
= 17 11396
imp 11397 76
all 11398
imp 11399 76
imp 11400 76
imp 11395 11401
imp 11402 76
imp 11403 76
imp 6221 11404
imp 11405 76
imp 11406 76
imp 403 11407
imp 11408 76
imp 11409 76
all 11410
imp 11411 76
imp 11412 76
all 11413
imp 11414 76
imp 11415 540
imp 11416 76
imp 11417 76
imp 7820 11418
imp 11419 76
imp 11420 76
imp 11391 11421
imp 11422 76
imp 11423 76
all 11424
imp 11425 76
imp 11426 76
all 11427
imp 11428 76
imp 11429 76
all 11430
imp 11431 76
imp 11432 76
all 11433
imp 11434 76
imp 11389 11435
imp 11436 76
imp 11384 11437
imp 11438 76
= 1262 565
imp 11440 76
all 11441
imp 11442 76
imp 11443 570
imp 11443 76
imp 11445 573
imp 11446 76
imp 11444 11447
imp 11448 76
imp 11449 76
imp 11439 11450
imp 11451 76
imp 11452 76
all 11453
imp 11454 76
= 5837 587
imp 11456 76
all 11457
imp 11458 76
imp 11459 161
= 593 404
imp 11461 76
all 11462
imp 11463 76
= 598 1453
imp 5883 673
imp 11466 76
imp 11467 76
imp 11465 11468
imp 11469 76
imp 11470 76
all 11471
imp 11472 76
imp 11473 76
all 11474
imp 11475 76
imp 11476 76
all 11477
imp 11478 76
imp 11479 76
all 11480
imp 11481 76
imp 11464 11482
imp 11483 76
imp 11460 11484
imp 11485 76
imp 11486 696
imp 11487 76
imp 11488 76
imp 11455 11489
imp 11490 76
imp 11491 76
all 11492
imp 11493 76
imp 11494 76
all 11495
imp 11496 76
imp 11497 6812
imp 11498 76
imp 11499 76
all 11500
imp 11501 76
imp 11502 76
all 11503
imp 11504 76
imp 11505 755
imp 11506 76
imp 11507 76
imp 296 11508
imp 11509 76
imp 11510 76
all 11511
imp 11512 76
imp 11513 76
all 11514
imp 11515 76
imp 7773 11516
all 11517
imp 11518 76
imp 11379 11519
imp 11520 76
imp 11521 76
imp 332 11522
imp 11523 76
imp 11524 76
all 11525
imp 11526 76
imp 11527 76
all 11528
imp 11529 76
= 813 2691
imp 11531 76
all 11532
imp 11533 76
+ 2696 367
= 17 11535
imp 11536 76
all 11537
imp 11538 76
imp 11539 76
imp 11534 11540
imp 11541 76
imp 11497 6301
imp 11543 76
imp 11544 76
all 11545
imp 11546 76
imp 11547 76
all 11548
imp 11549 76
imp 11550 755
imp 11551 76
imp 11552 76
imp 296 11553
imp 11554 76
imp 11555 76
all 11556
imp 11557 76
imp 11558 76
all 11559
imp 11560 76
imp 7773 11561
all 11562
imp 11563 76
imp 11542 11564
imp 11565 76
imp 11566 76
imp 332 11567
imp 11568 76
imp 11569 76
all 11570
imp 11571 76
imp 11572 76
all 11573
imp 11574 76
* 470 433
s 11576
= 7 11577
imp 11578 76
all 11579
imp 11580 76
* 1 11577
+ 11582 5
= 1270 11583
imp 11584 76
all 11585
imp 11586 76
imp 11587 76
imp 11581 11588
imp 11589 76
= 587 52
imp 11591 76
imp 11590 11592
imp 11593 76
imp 11594 76
imp 7263 11595
imp 11596 76
imp 11597 76
all 11598
imp 11599 76
imp 11600 76
all 11601
imp 11602 76
* 470 1260
s 11604
= 7 11605
imp 11606 76
all 11607
imp 11608 76
* 1 11605
+ 11610 5
= 2682 11611
imp 11612 76
all 11613
imp 11614 76
imp 11615 76
imp 11609 11616
imp 11617 76
= 200 52
imp 11619 76
imp 11618 11620
imp 11621 76
imp 11622 76
imp 7263 11623
imp 11624 76
imp 11625 76
all 11626
imp 11627 76
imp 11628 76
all 11629
imp 11630 76
+ 10326 10368
= 824 11632
imp 9964 11633
imp 11631 11634
imp 11603 11635
imp 11575 11636
imp 11530 11637
imp 11367 11638
= 374 373
imp 11640 76
all 11641
imp 11642 76
= 1742 1641
imp 11644 76
all 11645
imp 11646 76
+ 1646 375
= 17 11648
imp 11649 76
all 11650
imp 11651 76
imp 11652 76
imp 11647 11653
imp 11654 76
= 7 2682
imp 11656 76
all 11657
imp 11658 76
= 8042 3998
imp 11660 76
all 11661
imp 11662 76
imp 11663 161
+ 3998 1
= 11665 3990
imp 11666 76
all 11667
imp 11668 76
+ 3072 99
= 11670 5407
= 199 6510
imp 11672 76
all 11673
imp 11674 76
+ 6515 114
= 17 11676
imp 11677 76
all 11678
imp 11679 76
imp 11680 76
imp 11675 11681
imp 11682 76
imp 11683 76
imp 6507 11684
imp 11685 76
imp 11686 76
imp 403 11687
imp 11688 76
imp 11689 76
all 11690
imp 11691 76
imp 11692 76
all 11693
imp 11694 76
imp 11695 540
imp 11696 76
imp 11697 76
imp 8088 11698
imp 11699 76
imp 11700 76
imp 11671 11701
imp 11702 76
imp 11703 76
all 11704
imp 11705 76
imp 11706 76
all 11707
imp 11708 76
imp 11709 76
all 11710
imp 11711 76
imp 11712 76
all 11713
imp 11714 76
imp 11669 11715
imp 11716 76
imp 11664 11717
imp 11718 76
= 3998 565
imp 11720 76
all 11721
imp 11722 76
imp 11723 570
imp 11723 76
imp 11725 573
imp 11726 76
imp 11724 11727
imp 11728 76
imp 11729 76
imp 11719 11730
imp 11731 76
imp 11732 76
all 11733
imp 11734 76
= 6203 587
imp 11736 76
all 11737
imp 11738 76
imp 11739 161
= 593 1262
imp 11741 76
all 11742
imp 11743 76
= 598 3990
imp 6249 673
imp 11746 76
imp 11747 76
imp 11745 11748
imp 11749 76
imp 11750 76
all 11751
imp 11752 76
imp 11753 76
all 11754
imp 11755 76
imp 11756 76
all 11757
imp 11758 76
imp 11759 76
all 11760
imp 11761 76
imp 11744 11762
imp 11763 76
imp 11740 11764
imp 11765 76
imp 11766 696
imp 11767 76
imp 11768 76
imp 11735 11769
imp 11770 76
imp 11771 76
all 11772
imp 11773 76
imp 11774 76
all 11775
imp 11776 76
* 201 3990
s 11778
= 7 11779
imp 11780 76
all 11781
imp 11782 76
* 1 11779
+ 11784 5
= 3072 11785
imp 11786 76
all 11787
imp 11788 76
imp 11789 76
imp 11783 11790
imp 11791 76
imp 11792 725
imp 11793 76
imp 11794 76
imp 11777 11795
imp 11796 76
imp 11797 76
all 11798
imp 11799 76
imp 11800 76
all 11801
imp 11802 76
imp 11803 755
imp 11804 76
imp 11805 76
imp 296 11806
imp 11807 76
imp 11808 76
all 11809
imp 11810 76
imp 11811 76
all 11812
imp 11813 76
imp 11659 11814
all 11815
imp 11816 76
imp 11655 11817
imp 11818 76
imp 11819 76
imp 332 11820
imp 11821 76
imp 11822 76
all 11823
imp 11824 76
imp 11825 76
all 11826
imp 11827 76
= 994 1641
imp 11829 76
all 11830
imp 11831 76
+ 1646 942
= 17 11833
imp 11834 76
all 11835
imp 11836 76
imp 11837 76
imp 11832 11838
imp 11839 76
imp 11777 6587
imp 11841 76
imp 11842 76
all 11843
imp 11844 76
imp 11845 76
all 11846
imp 11847 76
imp 11848 755
imp 11849 76
imp 11850 76
imp 296 11851
imp 11852 76
imp 11853 76
all 11854
imp 11855 76
imp 11856 76
all 11857
imp 11858 76
imp 11659 11859
all 11860
imp 11861 76
imp 11840 11862
imp 11863 76
imp 11864 76
imp 332 11865
imp 11866 76
imp 11867 76
all 11868
imp 11869 76
imp 11870 76
all 11871
imp 11872 76
* 1674 1270
s 11874
= 7 11875
imp 11876 76
all 11877
imp 11878 76
* 1 11875
+ 11880 5
= 404 11881
imp 11882 76
all 11883
imp 11884 76
imp 11885 76
imp 11879 11886
imp 11887 76
= 498 52
imp 11889 76
imp 11888 11890
imp 11891 76
imp 11892 76
imp 7656 11893
imp 11894 76
imp 11895 76
all 11896
imp 11897 76
imp 11898 76
all 11899
imp 11900 76
* 1674 2682
s 11902
= 7 11903
imp 11904 76
all 11905
imp 11906 76
* 1 11903
+ 11908 5
= 433 11909
imp 11910 76
all 11911
imp 11912 76
imp 11913 76
imp 11907 11914
imp 11915 76
imp 11916 696
imp 11917 76
imp 11918 76
imp 7656 11919
imp 11920 76
imp 11921 76
all 11922
imp 11923 76
imp 11924 76
all 11925
imp 11926 76
= 5535 316
imp 11928 76
all 11929
imp 11930 76
imp 11931 161
= 317 601
imp 11933 76
all 11934
imp 11935 76
= 2937 2682
imp 5582 2975
imp 11938 76
imp 11939 76
imp 11937 11940
imp 11941 76
imp 11942 76
all 11943
imp 11944 76
imp 11945 76
all 11946
imp 11947 76
imp 11948 76
all 11949
imp 11950 76
imp 11951 76
all 11952
imp 11953 76
imp 11936 11954
imp 11955 76
imp 11932 11956
imp 11957 76
imp 11958 725
imp 11959 76
imp 11960 76
imp 7656 11961
imp 11962 76
imp 11963 76
all 11964
imp 11965 76
imp 11966 76
all 11967
imp 11968 76
+ 10384 10628
= 11063 11970
imp 11969 11971
imp 11927 11972
imp 11901 11973
imp 11873 11974
imp 11828 11975
imp 11643 11976
all 11977
= 1250 470
imp 11979 76
all 11980
imp 11981 76
= 2277 5231
imp 11983 76
all 11984
imp 11985 76
+ 5236 861
= 17 11987
imp 11988 76
all 11989
imp 11990 76
imp 11991 76
imp 11986 11992
imp 11993 76
= 7 433
imp 11995 76
all 11996
imp 11997 76
+ 5415 1
= 11999 1453
imp 12000 76
all 12001
imp 12002 76
imp 12003 161
+ 1453 1
= 12005 3072
imp 12006 76
all 12007
imp 12008 76
+ 4448 99
= 12010 5848
v n39
= 147 12012
imp 12013 76
all 12014
imp 12015 76
imp 12016 428
all 12017
all 12018
s 7785
* 12020 5
s 12021
= 432 12022
imp 12023 76
all 12024
imp 12025 76
* 1 12022
+ 12027 200
= 17 12028
imp 12029 76
all 12030
imp 12031 76
imp 12032 76
imp 12026 12033
imp 12034 76
imp 12035 76
imp 12019 12036
imp 12037 76
imp 12038 76
imp 403 12039
imp 12040 76
imp 12041 76
all 12042
imp 12043 76
imp 12044 76
all 12045
imp 12046 76
= 199 7795
imp 12048 76
all 12049
imp 12050 76
+ 7800 114
= 17 12052
imp 12053 76
all 12054
imp 12055 76
imp 12056 76
imp 12051 12057
imp 12058 76
imp 12059 76
imp 7792 12060
imp 12061 76
imp 12062 76
imp 403 12063
imp 12064 76
imp 12065 76
all 12066
imp 12067 76
imp 12068 76
all 12069
imp 12070 76
imp 12071 540
imp 12072 76
imp 12073 76
imp 12047 12074
imp 12075 76
imp 12076 76
imp 12011 12077
imp 12078 76
imp 12079 76
all 12080
imp 12081 76
imp 12082 76
all 12083
imp 12084 76
imp 12085 76
all 12086
imp 12087 76
imp 12088 76
all 12089
imp 12090 76
imp 12009 12091
imp 12092 76
imp 12004 12093
imp 12094 76
= 1453 565
imp 12096 76
all 12097
imp 12098 76
imp 12099 570
imp 12099 76
imp 12101 573
imp 12102 76
imp 12100 12103
imp 12104 76
imp 12105 76
imp 12095 12106
imp 12107 76
imp 12108 76
all 12109
imp 12110 76
= 6489 587
imp 12112 76
all 12113
imp 12114 76
imp 12115 161
= 593 3998
imp 12117 76
all 12118
imp 12119 76
= 598 3072
imp 6535 673
imp 12122 76
imp 12123 76
imp 12121 12124
imp 12125 76
imp 12126 76
all 12127
imp 12128 76
imp 12129 76
all 12130
imp 12131 76
imp 12132 76
all 12133
imp 12134 76
imp 12135 76
all 12136
imp 12137 76
imp 12120 12138
imp 12139 76
imp 12116 12140
imp 12141 76
imp 12142 696
imp 12143 76
imp 12144 76
imp 12111 12145
imp 12146 76
imp 12147 76
all 12148
imp 12149 76
imp 12150 76
all 12151
imp 12152 76
* 201 3072
s 12154
= 7 12155
imp 12156 76
all 12157
imp 12158 76
* 1 12155
+ 12160 5
= 4448 12161
imp 12162 76
all 12163
imp 12164 76
imp 12165 76
imp 12159 12166
imp 12167 76
imp 12168 725
imp 12169 76
imp 12170 76
imp 12153 12171
imp 12172 76
imp 12173 76
all 12174
imp 12175 76
imp 12176 76
all 12177
imp 12178 76
imp 12179 755
imp 12180 76
imp 12181 76
imp 296 12182
imp 12183 76
imp 12184 76
all 12185
imp 12186 76
imp 12187 76
all 12188
imp 12189 76
imp 11998 12190
all 12191
imp 12192 76
imp 11994 12193
imp 12194 76
imp 12195 76
imp 332 12196
imp 12197 76
imp 12198 76
all 12199
imp 12200 76
imp 12201 76
all 12202
imp 12203 76
= 586 5231
imp 12205 76
all 12206
imp 12207 76
+ 5236 584
= 17 12209
imp 12210 76
all 12211
imp 12212 76
imp 12213 76
imp 12208 12214
imp 12215 76
imp 12153 6812
imp 12217 76
imp 12218 76
all 12219
imp 12220 76
imp 12221 76
all 12222
imp 12223 76
imp 12224 755
imp 12225 76
imp 12226 76
imp 296 12227
imp 12228 76
imp 12229 76
all 12230
imp 12231 76
imp 12232 76
all 12233
imp 12234 76
imp 11998 12235
all 12236
imp 12237 76
imp 12216 12238
imp 12239 76
imp 12240 76
imp 332 12241
imp 12242 76
imp 12243 76
all 12244
imp 12245 76
imp 12246 76
all 12247
imp 12248 76
= 4437 1260
imp 12250 76
all 12251
imp 12252 76
imp 12253 161
+ 1260 1
= 12255 433
imp 12256 76
all 12257
imp 12258 76
+ 1270 99
= 12260 1262
= 199 4001
imp 12262 76
all 12263
imp 12264 76
+ 4006 114
= 17 12266
imp 12267 76
all 12268
imp 12269 76
imp 12270 76
imp 12265 12271
imp 12272 76
imp 12273 76
imp 3997 12274
imp 12275 76
imp 12276 76
imp 403 12277
imp 12278 76
imp 12279 76
all 12280
imp 12281 76
imp 12282 76
all 12283
imp 12284 76
imp 12285 540
imp 12286 76
imp 12287 76
imp 4483 12288
imp 12289 76
imp 12290 76
imp 12261 12291
imp 12292 76
imp 12293 76
all 12294
imp 12295 76
imp 12296 76
all 12297
imp 12298 76
imp 12299 76
all 12300
imp 12301 76
imp 12302 76
all 12303
imp 12304 76
imp 12259 12305
imp 12306 76
imp 12254 12307
imp 12308 76
= 1260 565
imp 12310 76
all 12311
imp 12312 76
imp 12313 570
imp 12313 76
imp 12315 573
imp 12316 76
imp 12314 12317
imp 12318 76
imp 12319 76
imp 12309 12320
imp 12321 76
imp 12322 76
all 12323
imp 12324 76
* 1441 404
s 12326
= 7 12327
imp 12328 76
all 12329
imp 12330 76
* 1 12327
+ 12332 5
= 1262 12333
imp 12334 76
all 12335
imp 12336 76
imp 12337 76
imp 12331 12338
imp 12339 76
imp 12340 2890
imp 12341 76
imp 12342 76
imp 12325 12343
imp 12344 76
imp 12345 76
all 12346
imp 12347 76
imp 12348 76
all 12349
imp 12350 76
* 1441 433
s 12352
= 7 12353
imp 12354 76
all 12355
imp 12356 76
* 1 12353
+ 12358 5
= 1270 12359
imp 12360 76
all 12361
imp 12362 76
imp 12363 76
imp 12357 12364
imp 12365 76
imp 12366 696
imp 12367 76
imp 12368 76
imp 12325 12369
imp 12370 76
imp 12371 76
all 12372
imp 12373 76
imp 12374 76
all 12375
imp 12376 76
= 1442 316
imp 12378 76
all 12379
imp 12380 76
imp 12381 161
= 317 388
imp 12383 76
all 12384
imp 12385 76
= 2937 433
imp 1488 2975
imp 12388 76
imp 12389 76
imp 12387 12390
imp 12391 76
imp 12392 76
all 12393
imp 12394 76
imp 12395 76
all 12396
imp 12397 76
imp 12398 76
all 12399
imp 12400 76
imp 12401 76
all 12402
imp 12403 76
imp 12386 12404
imp 12405 76
imp 12382 12406
imp 12407 76
imp 12408 725
imp 12409 76
imp 12410 76
imp 12325 12411
imp 12412 76
imp 12413 76
all 12414
imp 12415 76
imp 12416 76
all 12417
imp 12418 76
+ 942 5
+ 350 17
* 469 1
+ 12421 12422
= 12420 12423
imp 12419 12424
imp 12377 12425
imp 12351 12426
imp 12249 12427
imp 12204 12428
imp 11982 12429
all 12430
all 12431
= 5535 1674
imp 12433 76
all 12434
imp 12435 76
= 2671 436
imp 12437 76
all 12438
imp 12439 76
+ 441 599
= 17 12441
imp 12442 76
all 12443
imp 12444 76
imp 12445 76
imp 12440 12446
imp 12447 76
= 7 1270
imp 12449 76
all 12450
imp 12451 76
+ 5856 1
= 12453 3990
imp 12454 76
all 12455
imp 12456 76
imp 12457 161
+ 3990 1
= 12459 4448
imp 12460 76
all 12461
imp 12462 76
+ 5407 99
= 12464 6214
v n40
= 147 12466
imp 12467 76
all 12468
imp 12469 76
imp 12470 428
all 12471
all 12472
s 8053
* 12474 5
s 12475
= 432 12476
imp 12477 76
all 12478
imp 12479 76
* 1 12476
+ 12481 200
= 17 12482
imp 12483 76
all 12484
imp 12485 76
imp 12486 76
imp 12480 12487
imp 12488 76
imp 12489 76
imp 12473 12490
imp 12491 76
imp 12492 76
imp 403 12493
imp 12494 76
imp 12495 76
all 12496
imp 12497 76
imp 12498 76
all 12499
imp 12500 76
= 199 8063
imp 12502 76
all 12503
imp 12504 76
+ 8068 114
= 17 12506
imp 12507 76
all 12508
imp 12509 76
imp 12510 76
imp 12505 12511
imp 12512 76
imp 12513 76
imp 8060 12514
imp 12515 76
imp 12516 76
imp 403 12517
imp 12518 76
imp 12519 76
all 12520
imp 12521 76
imp 12522 76
all 12523
imp 12524 76
imp 12525 540
imp 12526 76
imp 12527 76
imp 12501 12528
imp 12529 76
imp 12530 76
imp 12465 12531
imp 12532 76
imp 12533 76
all 12534
imp 12535 76
imp 12536 76
all 12537
imp 12538 76
imp 12539 76
all 12540
imp 12541 76
imp 12542 76
all 12543
imp 12544 76
imp 12463 12545
imp 12546 76
imp 12458 12547
imp 12548 76
= 3990 565
imp 12550 76
all 12551
imp 12552 76
imp 12553 570
imp 12553 76
imp 12555 573
imp 12556 76
imp 12554 12557
imp 12558 76
imp 12559 76
imp 12549 12560
imp 12561 76
imp 12562 76
all 12563
imp 12564 76
= 7774 587
imp 12566 76
all 12567
imp 12568 76
imp 12569 161
= 593 1453
imp 12571 76
all 12572
imp 12573 76
= 598 4448
imp 7820 673
imp 12576 76
imp 12577 76
imp 12575 12578
imp 12579 76
imp 12580 76
all 12581
imp 12582 76
imp 12583 76
all 12584
imp 12585 76
imp 12586 76
all 12587
imp 12588 76
imp 12589 76
all 12590
imp 12591 76
imp 12574 12592
imp 12593 76
imp 12570 12594
imp 12595 76
imp 12596 696
imp 12597 76
imp 12598 76
imp 12565 12599
imp 12600 76
imp 12601 76
all 12602
imp 12603 76
imp 12604 76
all 12605
imp 12606 76
* 201 4448
s 12608
= 7 12609
imp 12610 76
all 12611
imp 12612 76
* 1 12609
+ 12614 5
= 5407 12615
imp 12616 76
all 12617
imp 12618 76
imp 12619 76
imp 12613 12620
imp 12621 76
imp 12622 725
imp 12623 76
imp 12624 76
imp 12607 12625
imp 12626 76
imp 12627 76
all 12628
imp 12629 76
imp 12630 76
all 12631
imp 12632 76
imp 12633 755
imp 12634 76
imp 12635 76
imp 296 12636
imp 12637 76
imp 12638 76
all 12639
imp 12640 76
imp 12641 76
all 12642
imp 12643 76
imp 12452 12644
all 12645
imp 12646 76
imp 12448 12647
imp 12648 76
imp 12649 76
imp 332 12650
imp 12651 76
imp 12652 76
all 12653
imp 12654 76
imp 12655 76
all 12656
imp 12657 76
= 2495 436
imp 12659 76
all 12660
imp 12661 76
+ 441 506
= 17 12663
imp 12664 76
all 12665
imp 12666 76
imp 12667 76
imp 12662 12668
imp 12669 76
imp 12607 11795
imp 12671 76
imp 12672 76
all 12673
imp 12674 76
imp 12675 76
all 12676
imp 12677 76
imp 12678 755
imp 12679 76
imp 12680 76
imp 296 12681
imp 12682 76
imp 12683 76
all 12684
imp 12685 76
imp 12686 76
all 12687
imp 12688 76
imp 12452 12689
all 12690
imp 12691 76
imp 12670 12692
imp 12693 76
imp 12694 76
imp 332 12695
imp 12696 76
imp 12697 76
all 12698
imp 12699 76
imp 12700 76
all 12701
imp 12702 76
= 5396 2682
imp 12704 76
all 12705
imp 12706 76
imp 12707 161
+ 2682 1
= 12709 1270
imp 12710 76
all 12711
imp 12712 76
+ 404 99
= 12714 3998
= 199 3082
imp 12716 76
all 12717
imp 12718 76
+ 3087 114
= 17 12720
imp 12721 76
all 12722
imp 12723 76
imp 12724 76
imp 12719 12725
imp 12726 76
imp 12727 76
imp 3079 12728
imp 12729 76
imp 12730 76
imp 403 12731
imp 12732 76
imp 12733 76
all 12734
imp 12735 76
imp 12736 76
all 12737
imp 12738 76
imp 12739 540
imp 12740 76
imp 12741 76
imp 5442 12742
imp 12743 76
imp 12744 76
imp 12715 12745
imp 12746 76
imp 12747 76
all 12748
imp 12749 76
imp 12750 76
all 12751
imp 12752 76
imp 12753 76
all 12754
imp 12755 76
imp 12756 76
all 12757
imp 12758 76
imp 12713 12759
imp 12760 76
imp 12708 12761
imp 12762 76
= 2682 565
imp 12764 76
all 12765
imp 12766 76
imp 12767 570
imp 12767 76
imp 12769 573
imp 12770 76
imp 12768 12771
imp 12772 76
imp 12773 76
imp 12763 12774
imp 12775 76
imp 12776 76
all 12777
imp 12778 76
* 1639 1262
s 12780
= 7 12781
imp 12782 76
all 12783
imp 12784 76
* 1 12781
+ 12786 5
= 3998 12787
imp 12788 76
all 12789
imp 12790 76
imp 12791 76
imp 12785 12792
imp 12793 76
imp 12794 2890
imp 12795 76
imp 12796 76
imp 12779 12797
imp 12798 76
imp 12799 76
all 12800
imp 12801 76
imp 12802 76
all 12803
imp 12804 76
* 1639 1270
s 12806
= 7 12807
imp 12808 76
all 12809
imp 12810 76
* 1 12807
+ 12812 5
= 404 12813
imp 12814 76
all 12815
imp 12816 76
imp 12817 76
imp 12811 12818
imp 12819 76
imp 12820 696
imp 12821 76
imp 12822 76
imp 12779 12823
imp 12824 76
imp 12825 76
all 12826
imp 12827 76
imp 12828 76
all 12829
imp 12830 76
= 3979 316
imp 12832 76
all 12833
imp 12834 76
imp 12835 161
= 317 1260
imp 12837 76
all 12838
imp 12839 76
= 2937 1270
imp 4026 2975
imp 12842 76
imp 12843 76
imp 12841 12844
imp 12845 76
imp 12846 76
all 12847
imp 12848 76
imp 12849 76
all 12850
imp 12851 76
imp 12852 76
all 12853
imp 12854 76
imp 12855 76
all 12856
imp 12857 76
imp 12840 12858
imp 12859 76
imp 12836 12860
imp 12861 76
imp 12862 725
imp 12863 76
imp 12864 76
imp 12779 12865
imp 12866 76
imp 12867 76
all 12868
imp 12869 76
imp 12870 76
all 12871
imp 12872 76
+ 584 5
* 601 1
+ 3009 12875
= 12874 12876
imp 12873 12877
imp 12831 12878
imp 12805 12879
imp 12703 12880
imp 12658 12881
imp 12436 12882
all 12883
all 12884
all 12885
= 1442 1441
imp 12887 76
all 12888
imp 12889 76
= 2578 1273
imp 12891 76
all 12892
imp 12893 76
+ 1278 587
= 17 12895
imp 12896 76
all 12897
imp 12898 76
imp 12899 76
imp 12894 12900
imp 12901 76
= 7 404
imp 12903 76
all 12904
imp 12905 76
+ 6222 1
= 12907 3072
imp 12908 76
all 12909
imp 12910 76
imp 12911 161
+ 3072 1
= 12913 5407
imp 12914 76
all 12915
imp 12916 76
+ 5848 99
= 12918 6500
v n41
= 147 12920
imp 12921 76
all 12922
imp 12923 76
imp 12924 428
all 12925
all 12926
s 12012
* 12928 5
s 12929
= 432 12930
imp 12931 76
all 12932
imp 12933 76
* 1 12930
+ 12935 200
= 17 12936
imp 12937 76
all 12938
imp 12939 76
imp 12940 76
imp 12934 12941
imp 12942 76
imp 12943 76
imp 12927 12944
imp 12945 76
imp 12946 76
imp 403 12947
imp 12948 76
imp 12949 76
all 12950
imp 12951 76
imp 12952 76
all 12953
imp 12954 76
= 199 12022
imp 12956 76
all 12957
imp 12958 76
+ 12027 114
= 17 12960
imp 12961 76
all 12962
imp 12963 76
imp 12964 76
imp 12959 12965
imp 12966 76
imp 12967 76
imp 12019 12968
imp 12969 76
imp 12970 76
imp 403 12971
imp 12972 76
imp 12973 76
all 12974
imp 12975 76
imp 12976 76
all 12977
imp 12978 76
imp 12979 540
imp 12980 76
imp 12981 76
imp 12955 12982
imp 12983 76
imp 12984 76
imp 12919 12985
imp 12986 76
imp 12987 76
all 12988
imp 12989 76
imp 12990 76
all 12991
imp 12992 76
imp 12993 76
all 12994
imp 12995 76
imp 12996 76
all 12997
imp 12998 76
imp 12917 12999
imp 13000 76
imp 12912 13001
imp 13002 76
= 3072 565
imp 13004 76
all 13005
imp 13006 76
imp 13007 570
imp 13007 76
imp 13009 573
imp 13010 76
imp 13008 13011
imp 13012 76
imp 13013 76
imp 13003 13014
imp 13015 76
imp 13016 76
all 13017
imp 13018 76
= 8042 587
imp 13020 76
all 13021
imp 13022 76
imp 13023 161
= 593 3990
imp 13025 76
all 13026
imp 13027 76
= 598 5407
imp 8088 673
imp 13030 76
imp 13031 76
imp 13029 13032
imp 13033 76
imp 13034 76
all 13035
imp 13036 76
imp 13037 76
all 13038
imp 13039 76
imp 13040 76
all 13041
imp 13042 76
imp 13043 76
all 13044
imp 13045 76
imp 13028 13046
imp 13047 76
imp 13024 13048
imp 13049 76
imp 13050 696
imp 13051 76
imp 13052 76
imp 13019 13053
imp 13054 76
imp 13055 76
all 13056
imp 13057 76
imp 13058 76
all 13059
imp 13060 76
* 201 5407
s 13062
= 7 13063
imp 13064 76
all 13065
imp 13066 76
* 1 13063
+ 13068 5
= 5848 13069
imp 13070 76
all 13071
imp 13072 76
imp 13073 76
imp 13067 13074
imp 13075 76
imp 13076 725
imp 13077 76
imp 13078 76
imp 13061 13079
imp 13080 76
imp 13081 76
all 13082
imp 13083 76
imp 13084 76
all 13085
imp 13086 76
imp 13087 755
imp 13088 76
imp 13089 76
imp 296 13090
imp 13091 76
imp 13092 76
all 13093
imp 13094 76
imp 13095 76
all 13096
imp 13097 76
imp 12906 13098
all 13099
imp 13100 76
imp 12902 13101
imp 13102 76
imp 13103 76
imp 332 13104
imp 13105 76
imp 13106 76
all 13107
imp 13108 76
imp 13109 76
all 13110
imp 13111 76
= 2495 1273
imp 13113 76
all 13114
imp 13115 76
+ 1278 506
= 17 13117
imp 13118 76
all 13119
imp 13120 76
imp 13121 76
imp 13116 13122
imp 13123 76
imp 13061 12171
imp 13125 76
imp 13126 76
all 13127
imp 13128 76
imp 13129 76
all 13130
imp 13131 76
imp 13132 755
imp 13133 76
imp 13134 76
imp 296 13135
imp 13136 76
imp 13137 76
all 13138
imp 13139 76
imp 13140 76
all 13141
imp 13142 76
imp 12906 13143
all 13144
imp 13145 76
imp 13124 13146
imp 13147 76
imp 13148 76
imp 332 13149
imp 13150 76
imp 13151 76
all 13152
imp 13153 76
imp 13154 76
all 13155
imp 13156 76
= 5837 433
imp 13158 76
all 13159
imp 13160 76
imp 13161 161
+ 433 1
= 13163 404
imp 13164 76
all 13165
imp 13166 76
+ 1262 99
= 13168 1453
= 199 4458
imp 13170 76
all 13171
imp 13172 76
+ 4463 114
= 17 13174
imp 13175 76
all 13176
imp 13177 76
imp 13178 76
imp 13173 13179
imp 13180 76
imp 13181 76
imp 4455 13182
imp 13183 76
imp 13184 76
imp 403 13185
imp 13186 76
imp 13187 76
all 13188
imp 13189 76
imp 13190 76
all 13191
imp 13192 76
imp 13193 540
imp 13194 76
imp 13195 76
imp 5883 13196
imp 13197 76
imp 13198 76
imp 13169 13199
imp 13200 76
imp 13201 76
all 13202
imp 13203 76
imp 13204 76
all 13205
imp 13206 76
imp 13207 76
all 13208
imp 13209 76
imp 13210 76
all 13211
imp 13212 76
imp 13167 13213
imp 13214 76
imp 13162 13215
imp 13216 76
= 433 565
imp 13218 76
all 13219
imp 13220 76
imp 13221 570
imp 13221 76
imp 13223 573
imp 13224 76
imp 13222 13225
imp 13226 76
imp 13227 76
imp 13217 13228
imp 13229 76
imp 13230 76
all 13231
imp 13232 76
* 3060 3998
s 13234
= 7 13235
imp 13236 76
all 13237
imp 13238 76
* 1 13235
+ 13240 5
= 1453 13241
imp 13242 76
all 13243
imp 13244 76
imp 13245 76
imp 13239 13246
imp 13247 76
imp 13248 2890
imp 13249 76
imp 13250 76
imp 13233 13251
imp 13252 76
imp 13253 76
all 13254
imp 13255 76
imp 13256 76
all 13257
imp 13258 76
* 3060 404
s 13260
= 7 13261
imp 13262 76
all 13263
imp 13264 76
* 1 13261
+ 13266 5
= 1262 13267
imp 13268 76
all 13269
imp 13270 76
imp 13271 76
imp 13265 13272
imp 13273 76
imp 13274 696
imp 13275 76
imp 13276 76
imp 13233 13277
imp 13278 76
imp 13279 76
all 13280
imp 13281 76
imp 13282 76
all 13283
imp 13284 76
= 3061 316
imp 13286 76
all 13287
imp 13288 76
imp 13289 161
= 317 2682
imp 13291 76
all 13292
imp 13293 76
= 2937 404
imp 3107 2975
imp 13296 76
imp 13297 76
imp 13295 13298
imp 13299 76
imp 13300 76
all 13301
imp 13302 76
imp 13303 76
all 13304
imp 13305 76
imp 13306 76
all 13307
imp 13308 76
imp 13309 76
all 13310
imp 13311 76
imp 13294 13312
imp 13313 76
imp 13290 13314
imp 13315 76
imp 13316 725
imp 13317 76
imp 13318 76
imp 13233 13319
imp 13320 76
imp 13321 76
all 13322
imp 13323 76
imp 13324 76
all 13325
imp 13326 76
* 388 1
+ 3009 13328
= 3008 13329
imp 13327 13330
imp 13285 13331
imp 13259 13332
imp 13157 13333
imp 13112 13334
imp 12890 13335
all 13336
all 13337
all 13338
all 13339
= 2495 1639
imp 13341 76
all 13342
imp 13343 76
= 2578 5557
imp 13345 76
all 13346
imp 13347 76
+ 5562 587
= 17 13349
imp 13350 76
all 13351
imp 13352 76
imp 13353 76
imp 13348 13354
imp 13355 76
= 7 1262
imp 13357 76
all 13358
imp 13359 76
+ 6508 1
= 13361 386
imp 13362 76
all 13363
imp 13364 76
imp 13365 161
= 2600 5848
imp 13367 76
all 13368
imp 13369 76
= 2605 7785
v n42
= 147 13372
imp 13373 76
all 13374
imp 13375 76
imp 13376 428
all 13377
all 13378
s 12466
* 13380 5
s 13381
= 432 13382
imp 13383 76
all 13384
imp 13385 76
* 1 13382
+ 13387 200
= 17 13388
imp 13389 76
all 13390
imp 13391 76
imp 13392 76
imp 13386 13393
imp 13394 76
imp 13395 76
imp 13379 13396
imp 13397 76
imp 13398 76
imp 403 13399
imp 13400 76
imp 13401 76
all 13402
imp 13403 76
imp 13404 76
all 13405
imp 13406 76
imp 13407 2633
imp 13408 76
imp 13409 76
imp 13371 13410
imp 13411 76
imp 13412 76
all 13413
imp 13414 76
imp 13415 76
all 13416
imp 13417 76
imp 13418 76
all 13419
imp 13420 76
imp 13421 76
all 13422
imp 13423 76
imp 13370 13424
imp 13425 76
imp 13366 13426
imp 13427 76
imp 13428 2665
imp 13429 76
imp 13430 76
all 13431
imp 13432 76
imp 13433 2740
imp 13434 76
imp 13435 76
all 13436
imp 13437 76
imp 13438 76
all 13439
imp 13440 76
* 201 5848
s 13442
= 7 13443
imp 13444 76
all 13445
imp 13446 76
* 1 13443
+ 13448 5
= 6214 13449
imp 13450 76
all 13451
imp 13452 76
imp 13453 76
imp 13447 13454
imp 13455 76
imp 13456 725
imp 13457 76
imp 13458 76
imp 13441 13459
imp 13460 76
imp 13461 76
all 13462
imp 13463 76
imp 13464 76
all 13465
imp 13466 76
imp 13467 755
imp 13468 76
imp 13469 76
imp 296 13470
imp 13471 76
imp 13472 76
all 13473
imp 13474 76
imp 13475 76
all 13476
imp 13477 76
imp 13360 13478
all 13479
imp 13480 76
imp 13356 13481
imp 13482 76
imp 13483 76
imp 332 13484
imp 13485 76
imp 13486 76
all 13487
imp 13488 76
imp 13489 76
all 13490
imp 13491 76
= 2495 5557
imp 13493 76
all 13494
imp 13495 76
+ 5562 506
= 17 13497
imp 13498 76
all 13499
imp 13500 76
imp 13501 76
imp 13496 13502
imp 13503 76
imp 13441 12625
imp 13505 76
imp 13506 76
all 13507
imp 13508 76
imp 13509 76
all 13510
imp 13511 76
imp 13512 755
imp 13513 76
imp 13514 76
imp 296 13515
imp 13516 76
imp 13517 76
all 13518
imp 13519 76
imp 13520 76
all 13521
imp 13522 76
imp 13360 13523
all 13524
imp 13525 76
imp 13504 13526
imp 13527 76
imp 13528 76
imp 332 13529
imp 13530 76
imp 13531 76
all 13532
imp 13533 76
imp 13534 76
all 13535
imp 13536 76
= 6203 350
imp 13538 76
all 13539
imp 13540 76
imp 13541 161
= 1071 1262
imp 13543 76
all 13544
imp 13545 76
= 1076 3990
imp 6249 1149
imp 13548 76
imp 13549 76
imp 13547 13550
imp 13551 76
imp 13552 76
all 13553
imp 13554 76
imp 13555 76
all 13556
imp 13557 76
imp 13558 76
all 13559
imp 13560 76
imp 13561 76
all 13562
imp 13563 76
imp 13546 13564
imp 13565 76
imp 13542 13566
imp 13567 76
imp 13568 2868
imp 13569 76
imp 13570 76
all 13571
imp 13572 76
* 2018 1453
s 13574
= 7 13575
imp 13576 76
all 13577
imp 13578 76
* 1 13575
+ 13580 5
= 3990 13581
imp 13582 76
all 13583
imp 13584 76
imp 13585 76
imp 13579 13586
imp 13587 76
imp 13588 2890
imp 13589 76
imp 13590 76
imp 13573 13591
imp 13592 76
imp 13593 76
all 13594
imp 13595 76
imp 13596 76
all 13597
imp 13598 76
* 2018 1262
s 13600
= 7 13601
imp 13602 76
all 13603
imp 13604 76
* 1 13601
+ 13606 5
= 3998 13607
imp 13608 76
all 13609
imp 13610 76
imp 13611 76
imp 13605 13612
imp 13613 76
imp 13614 696
imp 13615 76
imp 13616 76
imp 13573 13617
imp 13618 76
imp 13619 76
all 13620
imp 13621 76
imp 13622 76
all 13623
imp 13624 76
imp 13573 2999
imp 13626 76
imp 13627 76
all 13628
imp 13629 76
imp 13630 76
all 13631
imp 13632 76
* 1260 1
+ 3009 13634
= 3008 13635
imp 13633 13636
imp 13625 13637
imp 13599 13638
imp 13537 13639
imp 13492 13640
imp 13344 13641
all 13642
all 13643
all 13644
all 13645
all 13646
spec 13647 599 4747
spec 13340 498 13648
spec 12886 506 13649
spec 12432 114 13650
spec 11978 17 13651
spec 11639 1 13652
spec 79 1119 4747
mp 11363 13653 13654
mp 11359 13655 4747
mp 11314 13656 4747
mp 11151 13657 4747
mp 11123 13658 4747
mp 9735 13659 4747
mp 10334 11097 13660
intro 13661
= 2495 610
imp 13663 76
all 13664
imp 13665 76
+ 615 506
= 17 13667
imp 13668 76
all 13669
imp 13670 76
imp 13671 76
imp 13666 13672
imp 13673 76
imp 5836 9575
all 13675
imp 13676 76
imp 13674 13677
imp 13678 76
imp 13679 76
imp 332 13680
imp 13681 76
imp 13682 76
all 13683
imp 13684 76
imp 13685 76
all 13686
imp 13687 76
= 2019 610
imp 13689 76
all 13690
imp 13691 76
+ 615 498
= 17 13693
imp 13694 76
all 13695
imp 13696 76
imp 13697 76
imp 13692 13698
imp 13699 76
imp 9556 6587
imp 13701 76
imp 13702 76
all 13703
imp 13704 76
imp 13705 76
all 13706
imp 13707 76
imp 13708 755
imp 13709 76
imp 13710 76
imp 296 13711
imp 13712 76
imp 13713 76
all 13714
imp 13715 76
imp 13716 76
all 13717
imp 13718 76
imp 5836 13719
all 13720
imp 13721 76
imp 13700 13722
imp 13723 76
imp 13724 76
imp 332 13725
imp 13726 76
imp 13727 76
all 13728
imp 13729 76
imp 13730 76
all 13731
imp 13732 76
= 813 610
imp 13734 76
all 13735
imp 13736 76
+ 615 367
= 17 13738
imp 13739 76
all 13740
imp 13741 76
imp 13742 76
imp 13737 13743
imp 13744 76
= 333 1273
imp 13746 76
all 13747
imp 13748 76
+ 1278 99
= 17 13750
imp 13751 76
all 13752
imp 13753 76
imp 13754 76
imp 13749 13755
imp 13756 76
= 12907 375
imp 13758 76
all 13759
imp 13760 76
imp 13761 161
= 381 5407
imp 13763 76
all 13764
imp 13765 76
= 387 6500
imp 12955 543
imp 13768 76
imp 13769 76
imp 13767 13770
imp 13771 76
imp 13772 76
all 13773
imp 13774 76
imp 13775 76
all 13776
imp 13777 76
imp 13778 76
all 13779
imp 13780 76
imp 13781 76
all 13782
imp 13783 76
imp 13766 13784
imp 13785 76
imp 13762 13786
imp 13787 76
imp 13788 578
imp 13789 76
imp 13790 76
all 13791
imp 13792 76
imp 13793 699
imp 13794 76
imp 13795 76
all 13796
imp 13797 76
imp 13798 76
all 13799
imp 13800 76
imp 13801 12171
imp 13802 76
imp 13803 76
all 13804
imp 13805 76
imp 13806 76
all 13807
imp 13808 76
imp 13809 755
imp 13810 76
imp 13811 76
imp 296 13812
imp 13813 76
imp 13814 76
all 13815
imp 13816 76
imp 13817 76
all 13818
imp 13819 76
imp 12906 13820
all 13821
imp 13822 76
imp 13757 13823
imp 13824 76
imp 13825 76
imp 332 13826
imp 13827 76
imp 13828 76
all 13829
imp 13830 76
imp 13831 76
all 13832
imp 13833 76
imp 13834 755
imp 13835 76
imp 13836 76
imp 296 13837
imp 13838 76
imp 13839 76
all 13840
imp 13841 76
imp 13842 76
all 13843
imp 13844 76
imp 5836 13845
all 13846
imp 13847 76
imp 13745 13848
imp 13849 76
imp 13850 76
imp 332 13851
imp 13852 76
imp 13853 76
all 13854
imp 13855 76
imp 13856 76
all 13857
imp 13858 76
= 586 610
imp 13860 76
all 13861
imp 13862 76
+ 615 584
= 17 13864
imp 13865 76
all 13866
imp 13867 76
imp 13868 76
imp 13863 13869
imp 13870 76
imp 13801 13079
imp 13872 76
imp 13873 76
all 13874
imp 13875 76
imp 13876 76
all 13877
imp 13878 76
imp 13879 755
imp 13880 76
imp 13881 76
imp 296 13882
imp 13883 76
imp 13884 76
all 13885
imp 13886 76
imp 13887 76
all 13888
imp 13889 76
imp 12906 13890
all 13891
imp 13892 76
imp 13757 13893
imp 13894 76
imp 13895 76
imp 332 13896
imp 13897 76
imp 13898 76
all 13899
imp 13900 76
imp 13901 76
all 13902
imp 13903 76
imp 13904 755
imp 13905 76
imp 13906 76
imp 296 13907
imp 13908 76
imp 13909 76
all 13910
imp 13911 76
imp 13912 76
all 13913
imp 13914 76
imp 5836 13915
all 13916
imp 13917 76
imp 13871 13918
imp 13919 76
imp 13920 76
imp 332 13921
imp 13922 76
imp 13923 76
all 13924
imp 13925 76
imp 13926 76
all 13927
imp 13928 76
= 1742 472
imp 13930 76
all 13931
imp 13932 76
+ 477 375
= 17 13934
imp 13935 76
all 13936
imp 13937 76
imp 13938 76
imp 13933 13939
imp 13940 76
= 333 5557
imp 13942 76
all 13943
imp 13944 76
+ 5562 99
= 17 13946
imp 13947 76
all 13948
imp 13949 76
imp 13950 76
imp 13945 13951
imp 13952 76
= 13361 375
imp 13954 76
all 13955
imp 13956 76
imp 13957 161
= 381 5848
imp 13959 76
all 13960
imp 13961 76
= 387 7785
imp 13407 543
imp 13964 76
imp 13965 76
imp 13963 13966
imp 13967 76
imp 13968 76
all 13969
imp 13970 76
imp 13971 76
all 13972
imp 13973 76
imp 13974 76
all 13975
imp 13976 76
imp 13977 76
all 13978
imp 13979 76
imp 13962 13980
imp 13981 76
imp 13958 13982
imp 13983 76
imp 13984 578
imp 13985 76
imp 13986 76
all 13987
imp 13988 76
imp 13989 699
imp 13990 76
imp 13991 76
all 13992
imp 13993 76
imp 13994 76
all 13995
imp 13996 76
imp 13997 13459
imp 13998 76
imp 13999 76
all 14000
imp 14001 76
imp 14002 76
all 14003
imp 14004 76
imp 14005 755
imp 14006 76
imp 14007 76
imp 296 14008
imp 14009 76
imp 14010 76
all 14011
imp 14012 76
imp 14013 76
all 14014
imp 14015 76
imp 13360 14016
all 14017
imp 14018 76
imp 13953 14019
imp 14020 76
imp 14021 76
imp 332 14022
imp 14023 76
imp 14024 76
all 14025
imp 14026 76
imp 14027 76
all 14028
imp 14029 76
imp 14030 755
imp 14031 76
imp 14032 76
imp 296 14033
imp 14034 76
imp 14035 76
all 14036
imp 14037 76
imp 14038 76
all 14039
imp 14040 76
imp 6202 14041
all 14042
imp 14043 76
imp 13941 14044
imp 14045 76
imp 14046 76
imp 332 14047
imp 14048 76
imp 14049 76
all 14050
imp 14051 76
imp 14052 76
all 14053
imp 14054 76
= 994 472
imp 14056 76
all 14057
imp 14058 76
+ 477 942
= 17 14060
imp 14061 76
all 14062
imp 14063 76
imp 14064 76
imp 14059 14065
imp 14066 76
imp 13997 12625
imp 14068 76
imp 14069 76
all 14070
imp 14071 76
imp 14072 76
all 14073
imp 14074 76
imp 14075 755
imp 14076 76
imp 14077 76
imp 296 14078
imp 14079 76
imp 14080 76
all 14081
imp 14082 76
imp 14083 76
all 14084
imp 14085 76
imp 13360 14086
all 14087
imp 14088 76
imp 13953 14089
imp 14090 76
imp 14091 76
imp 332 14092
imp 14093 76
imp 14094 76
all 14095
imp 14096 76
imp 14097 76
all 14098
imp 14099 76
imp 14100 755
imp 14101 76
imp 14102 76
imp 296 14103
imp 14104 76
imp 14105 76
all 14106
imp 14107 76
imp 14108 76
all 14109
imp 14110 76
imp 6202 14111
all 14112
imp 14113 76
imp 14067 14114
imp 14115 76
imp 14116 76
imp 332 14117
imp 14118 76
imp 14119 76
all 14120
imp 14121 76
imp 14122 76
all 14123
imp 14124 76
= 2434 472
imp 14126 76
all 14127
imp 14128 76
+ 477 350
= 17 14130
imp 14131 76
all 14132
imp 14133 76
imp 14134 76
imp 14129 14135
imp 14136 76
imp 9889 6812
imp 14138 76
imp 14139 76
all 14140
imp 14141 76
imp 14142 76
all 14143
imp 14144 76
imp 14145 755
imp 14146 76
imp 14147 76
imp 296 14148
imp 14149 76
imp 14150 76
all 14151
imp 14152 76
imp 14153 76
all 14154
imp 14155 76
imp 6202 14156
all 14157
imp 14158 76
imp 14137 14159
imp 14160 76
imp 14161 76
imp 332 14162
imp 14163 76
imp 14164 76
all 14165
imp 14166 76
imp 14167 76
all 14168
imp 14169 76
= 2578 472
imp 14171 76
all 14172
imp 14173 76
+ 477 587
= 17 14175
imp 14176 76
all 14177
imp 14178 76
imp 14179 76
imp 14174 14180
imp 14181 76
imp 9889 6301
imp 14183 76
imp 14184 76
all 14185
imp 14186 76
imp 14187 76
all 14188
imp 14189 76
imp 14190 755
imp 14191 76
imp 14192 76
imp 296 14193
imp 14194 76
imp 14195 76
all 14196
imp 14197 76
imp 14198 76
all 14199
imp 14200 76
imp 6202 14201
all 14202
imp 14203 76
imp 14182 14204
imp 14205 76
imp 14206 76
imp 332 14207
imp 14208 76
imp 14209 76
all 14210
imp 14211 76
imp 14212 76
all 14213
imp 14214 76
imp 6198 9911
imp 14216 76
imp 14217 76
imp 332 14218
imp 14219 76
imp 14220 76
all 14221
imp 14222 76
imp 14223 76
all 14224
imp 14225 76
+ 10384 10368
= 10380 14227
imp 14226 14228
imp 14215 14229
imp 14170 14230
imp 14125 14231
imp 14055 14232
= 2277 1676
imp 14234 76
all 14235
imp 14236 76
+ 1681 861
= 17 14238
imp 14239 76
all 14240
imp 14241 76
imp 14242 76
imp 14237 14243
imp 14244 76
= 333 1463
imp 14246 76
all 14247
imp 14248 76
+ 1468 99
= 17 14250
imp 14251 76
all 14252
imp 14253 76
imp 14254 76
imp 14249 14255
imp 14256 76
= 7 3998
imp 14258 76
all 14259
imp 14260 76
+ 7793 1
= 14262 375
imp 14263 76
all 14264
imp 14265 76
imp 14266 161
= 381 6214
imp 14268 76
all 14269
imp 14270 76
= 387 8053
v n43
= 147 14273
imp 14274 76
all 14275
imp 14276 76
imp 14277 428
all 14278
all 14279
s 12920
* 14281 5
s 14282
= 432 14283
imp 14284 76
all 14285
imp 14286 76
* 1 14283
+ 14288 200
= 17 14289
imp 14290 76
all 14291
imp 14292 76
imp 14293 76
imp 14287 14294
imp 14295 76
imp 14296 76
imp 14280 14297
imp 14298 76
imp 14299 76
imp 403 14300
imp 14301 76
imp 14302 76
all 14303
imp 14304 76
imp 14305 76
all 14306
imp 14307 76
imp 14308 543
imp 14309 76
imp 14310 76
imp 14272 14311
imp 14312 76
imp 14313 76
all 14314
imp 14315 76
imp 14316 76
all 14317
imp 14318 76
imp 14319 76
all 14320
imp 14321 76
imp 14322 76
all 14323
imp 14324 76
imp 14271 14325
imp 14326 76
imp 14267 14327
imp 14328 76
imp 14329 578
imp 14330 76
imp 14331 76
all 14332
imp 14333 76
imp 14334 699
imp 14335 76
imp 14336 76
all 14337
imp 14338 76
imp 14339 76
all 14340
imp 14341 76
* 201 6214
s 14343
= 7 14344
imp 14345 76
all 14346
imp 14347 76
* 1 14344
+ 14349 5
= 6500 14350
imp 14351 76
all 14352
imp 14353 76
imp 14354 76
imp 14348 14355
imp 14356 76
imp 14357 725
imp 14358 76
imp 14359 76
imp 14342 14360
imp 14361 76
imp 14362 76
all 14363
imp 14364 76
imp 14365 76
all 14366
imp 14367 76
imp 14368 755
imp 14369 76
imp 14370 76
imp 296 14371
imp 14372 76
imp 14373 76
all 14374
imp 14375 76
imp 14376 76
all 14377
imp 14378 76
imp 14261 14379
all 14380
imp 14381 76
imp 14257 14382
imp 14383 76
imp 14384 76
imp 332 14385
imp 14386 76
imp 14387 76
all 14388
imp 14389 76
imp 14390 76
all 14391
imp 14392 76
imp 14393 755
imp 14394 76
imp 14395 76
imp 296 14396
imp 14397 76
imp 14398 76
all 14399
imp 14400 76
imp 14401 76
all 14402
imp 14403 76
imp 7522 14404
all 14405
imp 14406 76
imp 14245 14407
imp 14408 76
imp 14409 76
imp 332 14410
imp 14411 76
imp 14412 76
all 14413
imp 14414 76
imp 14415 76
all 14416
imp 14417 76
= 586 1676
imp 14419 76
all 14420
imp 14421 76
+ 1681 584
= 17 14423
imp 14424 76
all 14425
imp 14426 76
imp 14427 76
imp 14422 14428
imp 14429 76
imp 14342 13079
imp 14431 76
imp 14432 76
all 14433
imp 14434 76
imp 14435 76
all 14436
imp 14437 76
imp 14438 755
imp 14439 76
imp 14440 76
imp 296 14441
imp 14442 76
imp 14443 76
all 14444
imp 14445 76
imp 14446 76
all 14447
imp 14448 76
imp 14261 14449
all 14450
imp 14451 76
imp 14257 14452
imp 14453 76
imp 14454 76
imp 332 14455
imp 14456 76
imp 14457 76
all 14458
imp 14459 76
imp 14460 76
all 14461
imp 14462 76
imp 14463 755
imp 14464 76
imp 14465 76
imp 296 14466
imp 14467 76
imp 14468 76
all 14469
imp 14470 76
imp 14471 76
all 14472
imp 14473 76
imp 7522 14474
all 14475
imp 14476 76
imp 14430 14477
imp 14478 76
imp 14479 76
imp 332 14480
imp 14481 76
imp 14482 76
all 14483
imp 14484 76
imp 14485 76
all 14486
imp 14487 76
= 813 1676
imp 14489 76
all 14490
imp 14491 76
+ 1681 367
= 17 14493
imp 14494 76
all 14495
imp 14496 76
imp 14497 76
imp 14492 14498
imp 14499 76
imp 10026 11795
imp 14501 76
imp 14502 76
all 14503
imp 14504 76
imp 14505 76
all 14506
imp 14507 76
imp 14508 755
imp 14509 76
imp 14510 76
imp 296 14511
imp 14512 76
imp 14513 76
all 14514
imp 14515 76
imp 14516 76
all 14517
imp 14518 76
imp 7522 14519
all 14520
imp 14521 76
imp 14500 14522
imp 14523 76
imp 14524 76
imp 332 14525
imp 14526 76
imp 14527 76
all 14528
imp 14529 76
imp 14530 76
all 14531
imp 14532 76
imp 10026 6587
imp 14534 76
imp 14535 76
all 14536
imp 14537 76
imp 14538 76
all 14539
imp 14540 76
imp 14541 755
imp 14542 76
imp 14543 76
imp 296 14544
imp 14545 76
imp 14546 76
all 14547
imp 14548 76
imp 14549 76
all 14550
imp 14551 76
imp 7522 14552
all 14553
imp 14554 76
imp 1689 14555
imp 14556 76
imp 14557 76
imp 332 14558
imp 14559 76
imp 14560 76
all 14561
imp 14562 76
imp 14563 76
all 14564
imp 14565 76
imp 7522 10045
all 14567
imp 14568 76
imp 7518 14569
imp 14570 76
imp 14571 76
imp 332 14572
imp 14573 76
imp 14574 76
all 14575
imp 14576 76
imp 14577 76
all 14578
imp 14579 76
+ 350 587
+ 14581 10628
= 12420 14582
imp 14580 14583
imp 14566 14584
imp 14533 14585
imp 14488 14586
imp 14418 14587
all 14588
= 2671 2691
imp 14590 76
all 14591
imp 14592 76
+ 2696 599
= 17 14594
imp 14595 76
all 14596
imp 14597 76
imp 14598 76
imp 14593 14599
imp 14600 76
= 333 4001
imp 14602 76
all 14603
imp 14604 76
+ 4006 99
= 17 14606
imp 14607 76
all 14608
imp 14609 76
imp 14610 76
imp 14605 14611
imp 14612 76
= 7 1453
imp 14614 76
all 14615
imp 14616 76
+ 8061 1
= 14618 375
imp 14619 76
all 14620
imp 14621 76
imp 14622 161
= 381 6500
imp 14624 76
all 14625
imp 14626 76
= 387 12012
v n44
= 147 14629
imp 14630 76
all 14631
imp 14632 76
imp 14633 428
all 14634
all 14635
s 13372
* 14637 5
s 14638
= 432 14639
imp 14640 76
all 14641
imp 14642 76
* 1 14639
+ 14644 200
= 17 14645
imp 14646 76
all 14647
imp 14648 76
imp 14649 76
imp 14643 14650
imp 14651 76
imp 14652 76
imp 14636 14653
imp 14654 76
imp 14655 76
imp 403 14656
imp 14657 76
imp 14658 76
all 14659
imp 14660 76
imp 14661 76
all 14662
imp 14663 76
imp 14664 543
imp 14665 76
imp 14666 76
imp 14628 14667
imp 14668 76
imp 14669 76
all 14670
imp 14671 76
imp 14672 76
all 14673
imp 14674 76
imp 14675 76
all 14676
imp 14677 76
imp 14678 76
all 14679
imp 14680 76
imp 14627 14681
imp 14682 76
imp 14623 14683
imp 14684 76
imp 14685 578
imp 14686 76
imp 14687 76
all 14688
imp 14689 76
imp 14690 699
imp 14691 76
imp 14692 76
all 14693
imp 14694 76
imp 14695 76
all 14696
imp 14697 76
* 201 6500
s 14699
= 7 14700
imp 14701 76
all 14702
imp 14703 76
* 1 14700
+ 14705 5
= 7785 14706
imp 14707 76
all 14708
imp 14709 76
imp 14710 76
imp 14704 14711
imp 14712 76
imp 14713 725
imp 14714 76
imp 14715 76
imp 14698 14716
imp 14717 76
imp 14718 76
all 14719
imp 14720 76
imp 14721 76
all 14722
imp 14723 76
imp 14724 755
imp 14725 76
imp 14726 76
imp 296 14727
imp 14728 76
imp 14729 76
all 14730
imp 14731 76
imp 14732 76
all 14733
imp 14734 76
imp 14617 14735
all 14736
imp 14737 76
imp 14613 14738
imp 14739 76
imp 14740 76
imp 332 14741
imp 14742 76
imp 14743 76
all 14744
imp 14745 76
imp 14746 76
all 14747
imp 14748 76
imp 14749 755
imp 14750 76
imp 14751 76
imp 296 14752
imp 14753 76
imp 14754 76
all 14755
imp 14756 76
imp 14757 76
all 14758
imp 14759 76
imp 7773 14760
all 14761
imp 14762 76
imp 14601 14763
imp 14764 76
imp 14765 76
imp 332 14766
imp 14767 76
imp 14768 76
all 14769
imp 14770 76
imp 14771 76
all 14772
imp 14773 76
= 1742 2691
imp 14775 76
all 14776
imp 14777 76
+ 2696 375
= 17 14779
imp 14780 76
all 14781
imp 14782 76
imp 14783 76
imp 14778 14784
imp 14785 76
imp 14698 13459
imp 14787 76
imp 14788 76
all 14789
imp 14790 76
imp 14791 76
all 14792
imp 14793 76
imp 14794 755
imp 14795 76
imp 14796 76
imp 296 14797
imp 14798 76
imp 14799 76
all 14800
imp 14801 76
imp 14802 76
all 14803
imp 14804 76
imp 14617 14805
all 14806
imp 14807 76
imp 14613 14808
imp 14809 76
imp 14810 76
imp 332 14811
imp 14812 76
imp 14813 76
all 14814
imp 14815 76
imp 14816 76
all 14817
imp 14818 76
imp 14819 755
imp 14820 76
imp 14821 76
imp 296 14822
imp 14823 76
imp 14824 76
all 14825
imp 14826 76
imp 14827 76
all 14828
imp 14829 76
imp 7773 14830
all 14831
imp 14832 76
imp 14786 14833
imp 14834 76
imp 14835 76
imp 332 14836
imp 14837 76
imp 14838 76
all 14839
imp 14840 76
imp 14841 76
all 14842
imp 14843 76
imp 10219 12171
imp 14845 76
imp 14846 76
all 14847
imp 14848 76
imp 14849 76
all 14850
imp 14851 76
imp 14852 755
imp 14853 76
imp 14854 76
imp 296 14855
imp 14856 76
imp 14857 76
all 14858
imp 14859 76
imp 14860 76
all 14861
imp 14862 76
imp 7773 14863
all 14864
imp 14865 76
imp 2704 14866
imp 14867 76
imp 14868 76
imp 332 14869
imp 14870 76
imp 14871 76
all 14872
imp 14873 76
imp 14874 76
all 14875
imp 14876 76
imp 10219 6812
imp 14878 76
imp 14879 76
all 14880
imp 14881 76
imp 14882 76
all 14883
imp 14884 76
imp 14885 755
imp 14886 76
imp 14887 76
imp 296 14888
imp 14889 76
imp 14890 76
all 14891
imp 14892 76
imp 14893 76
all 14894
imp 14895 76
imp 7773 14896
all 14897
imp 14898 76
imp 8391 14899
imp 14900 76
imp 14901 76
imp 332 14902
imp 14903 76
imp 14904 76
all 14905
imp 14906 76
imp 14907 76
all 14908
imp 14909 76
imp 10219 3495
imp 14911 76
imp 14912 76
all 14913
imp 14914 76
imp 14915 76
all 14916
imp 14917 76
imp 14918 755
imp 14919 76
imp 14920 76
imp 296 14921
imp 14922 76
imp 14923 76
all 14924
imp 14925 76
imp 14926 76
all 14927
imp 14928 76
imp 7773 14929
all 14930
imp 14931 76
imp 7769 14932
imp 14933 76
imp 14934 76
imp 332 14935
imp 14936 76
imp 14937 76
all 14938
imp 14939 76
imp 14940 76
all 14941
imp 14942 76
+ 367 17
+ 14944 12422
= 12874 14945
imp 14943 14946
imp 14910 14947
imp 14877 14948
imp 14844 14949
imp 14774 14950
all 14951
all 14952
= 1619 1641
imp 14954 76
all 14955
imp 14956 76
+ 1646 386
= 17 14958
imp 14959 76
all 14960
imp 14961 76
imp 14962 76
imp 14957 14963
imp 14964 76
= 333 3082
imp 14966 76
all 14967
imp 14968 76
+ 3087 99
= 17 14970
imp 14971 76
all 14972
imp 14973 76
imp 14974 76
imp 14969 14975
imp 14976 76
= 7 3990
imp 14978 76
all 14979
imp 14980 76
+ 12020 1
= 14982 375
imp 14983 76
all 14984
imp 14985 76
imp 14986 161
= 381 7785
imp 14988 76
all 14989
imp 14990 76
= 387 12466
v n45
= 147 14993
imp 14994 76
all 14995
imp 14996 76
imp 14997 428
all 14998
all 14999
s 14273
* 15001 5
s 15002
= 432 15003
imp 15004 76
all 15005
imp 15006 76
* 1 15003
+ 15008 200
= 17 15009
imp 15010 76
all 15011
imp 15012 76
imp 15013 76
imp 15007 15014
imp 15015 76
imp 15016 76
imp 15000 15017
imp 15018 76
imp 15019 76
imp 403 15020
imp 15021 76
imp 15022 76
all 15023
imp 15024 76
imp 15025 76
all 15026
imp 15027 76
imp 15028 543
imp 15029 76
imp 15030 76
imp 14992 15031
imp 15032 76
imp 15033 76
all 15034
imp 15035 76
imp 15036 76
all 15037
imp 15038 76
imp 15039 76
all 15040
imp 15041 76
imp 15042 76
all 15043
imp 15044 76
imp 14991 15045
imp 15046 76
imp 14987 15047
imp 15048 76
imp 15049 578
imp 15050 76
imp 15051 76
all 15052
imp 15053 76
imp 15054 699
imp 15055 76
imp 15056 76
all 15057
imp 15058 76
imp 15059 76
all 15060
imp 15061 76
* 201 7785
s 15063
= 7 15064
imp 15065 76
all 15066
imp 15067 76
* 1 15064
+ 15069 5
= 8053 15070
imp 15071 76
all 15072
imp 15073 76
imp 15074 76
imp 15068 15075
imp 15076 76
imp 15077 725
imp 15078 76
imp 15079 76
imp 15062 15080
imp 15081 76
imp 15082 76
all 15083
imp 15084 76
imp 15085 76
all 15086
imp 15087 76
imp 15088 755
imp 15089 76
imp 15090 76
imp 296 15091
imp 15092 76
imp 15093 76
all 15094
imp 15095 76
imp 15096 76
all 15097
imp 15098 76
imp 14981 15099
all 15100
imp 15101 76
imp 14977 15102
imp 15103 76
imp 15104 76
imp 332 15105
imp 15106 76
imp 15107 76
all 15108
imp 15109 76
imp 15110 76
all 15111
imp 15112 76
imp 15113 755
imp 15114 76
imp 15115 76
imp 296 15116
imp 15117 76
imp 15118 76
all 15119
imp 15120 76
imp 15121 76
all 15122
imp 15123 76
imp 11659 15124
all 15125
imp 15126 76
imp 14965 15127
imp 15128 76
imp 15129 76
imp 332 15130
imp 15131 76
imp 15132 76
all 15133
imp 15134 76
imp 15135 76
all 15136
imp 15137 76
= 2495 1641
imp 15139 76
all 15140
imp 15141 76
+ 1646 506
= 17 15143
imp 15144 76
all 15145
imp 15146 76
imp 15147 76
imp 15142 15148
imp 15149 76
imp 15062 14360
imp 15151 76
imp 15152 76
all 15153
imp 15154 76
imp 15155 76
all 15156
imp 15157 76
imp 15158 755
imp 15159 76
imp 15160 76
imp 296 15161
imp 15162 76
imp 15163 76
all 15164
imp 15165 76
imp 15166 76
all 15167
imp 15168 76
imp 14981 15169
all 15170
imp 15171 76
imp 14977 15172
imp 15173 76
imp 15174 76
imp 332 15175
imp 15176 76
imp 15177 76
all 15178
imp 15179 76
imp 15180 76
all 15181
imp 15182 76
imp 15183 755
imp 15184 76
imp 15185 76
imp 296 15186
imp 15187 76
imp 15188 76
all 15189
imp 15190 76
imp 15191 76
all 15192
imp 15193 76
imp 11659 15194
all 15195
imp 15196 76
imp 15150 15197
imp 15198 76
imp 15199 76
imp 332 15200
imp 15201 76
imp 15202 76
all 15203
imp 15204 76
imp 15205 76
all 15206
imp 15207 76
= 8042 506
imp 15209 76
all 15210
imp 15211 76
imp 15212 161
= 819 3990
imp 15214 76
all 15215
imp 15216 76
= 824 5407
imp 8088 898
imp 15219 76
imp 15220 76
imp 15218 15221
imp 15222 76
imp 15223 76
all 15224
imp 15225 76
imp 15226 76
all 15227
imp 15228 76
imp 15229 76
all 15230
imp 15231 76
imp 15232 76
all 15233
imp 15234 76
imp 15217 15235
imp 15236 76
imp 15213 15237
imp 15238 76
imp 15239 930
imp 15240 76
imp 15241 76
all 15242
imp 15243 76
imp 15244 12625
imp 15245 76
imp 15246 76
all 15247
imp 15248 76
imp 15249 76
all 15250
imp 15251 76
imp 15252 755
imp 15253 76
imp 15254 76
imp 296 15255
imp 15256 76
imp 15257 76
all 15258
imp 15259 76
imp 15260 76
all 15261
imp 15262 76
imp 11659 15263
all 15264
imp 15265 76
imp 1654 15266
imp 15267 76
imp 15268 76
imp 332 15269
imp 15270 76
imp 15271 76
all 15272
imp 15273 76
imp 15274 76
all 15275
imp 15276 76
imp 15244 11795
imp 15278 76
imp 15279 76
all 15280
imp 15281 76
imp 15282 76
all 15283
imp 15284 76
imp 15285 755
imp 15286 76
imp 15287 76
imp 296 15288
imp 15289 76
imp 15290 76
all 15291
imp 15292 76
imp 15293 76
all 15294
imp 15295 76
imp 11659 15296
all 15297
imp 15298 76
imp 2618 15299
imp 15300 76
imp 15301 76
imp 332 15302
imp 15303 76
imp 15304 76
all 15305
imp 15306 76
imp 15307 76
all 15308
imp 15309 76
= 333 1641
imp 15311 76
all 15312
imp 15313 76
+ 1646 99
= 17 15315
imp 15316 76
all 15317
imp 15318 76
imp 15319 76
imp 15314 15320
imp 15321 76
imp 15244 3495
imp 15323 76
imp 15324 76
all 15325
imp 15326 76
imp 15327 76
all 15328
imp 15329 76
imp 15330 755
imp 15331 76
imp 15332 76
imp 296 15333
imp 15334 76
imp 15335 76
all 15336
imp 15337 76
imp 15338 76
all 15339
imp 15340 76
imp 11659 15341
all 15342
imp 15343 76
imp 15322 15344
imp 15345 76
imp 15346 76
imp 332 15347
imp 15348 76
imp 15349 76
all 15350
imp 15351 76
imp 15352 76
all 15353
imp 15354 76
+ 375 5
= 15356 12876
imp 15355 15357
imp 15310 15358
imp 15277 15359
imp 15208 15360
imp 15138 15361
all 15362
all 15363
all 15364
= 2578 5231
imp 15366 76
all 15367
imp 15368 76
+ 5236 587
= 17 15370
imp 15371 76
all 15372
imp 15373 76
imp 15374 76
imp 15369 15375
imp 15376 76
= 333 4458
imp 15378 76
all 15379
imp 15380 76
+ 4463 99
= 17 15382
imp 15383 76
all 15384
imp 15385 76
imp 15386 76
imp 15381 15387
imp 15388 76
= 7 3072
imp 15390 76
all 15391
imp 15392 76
+ 12474 1
= 15394 375
imp 15395 76
all 15396
imp 15397 76
imp 15398 161
= 381 8053
imp 15400 76
all 15401
imp 15402 76
= 387 12920
v n46
= 147 15405
imp 15406 76
all 15407
imp 15408 76
imp 15409 428
all 15410
all 15411
s 14629
* 15413 5
s 15414
= 432 15415
imp 15416 76
all 15417
imp 15418 76
* 1 15415
+ 15420 200
= 17 15421
imp 15422 76
all 15423
imp 15424 76
imp 15425 76
imp 15419 15426
imp 15427 76
imp 15428 76
imp 15412 15429
imp 15430 76
imp 15431 76
imp 403 15432
imp 15433 76
imp 15434 76
all 15435
imp 15436 76
imp 15437 76
all 15438
imp 15439 76
imp 15440 543
imp 15441 76
imp 15442 76
imp 15404 15443
imp 15444 76
imp 15445 76
all 15446
imp 15447 76
imp 15448 76
all 15449
imp 15450 76
imp 15451 76
all 15452
imp 15453 76
imp 15454 76
all 15455
imp 15456 76
imp 15403 15457
imp 15458 76
imp 15399 15459
imp 15460 76
imp 15461 578
imp 15462 76
imp 15463 76
all 15464
imp 15465 76
imp 15466 699
imp 15467 76
imp 15468 76
all 15469
imp 15470 76
imp 15471 76
all 15472
imp 15473 76
* 201 8053
s 15475
= 7 15476
imp 15477 76
all 15478
imp 15479 76
* 1 15476
+ 15481 5
= 12012 15482
imp 15483 76
all 15484
imp 15485 76
imp 15486 76
imp 15480 15487
imp 15488 76
imp 15489 725
imp 15490 76
imp 15491 76
imp 15474 15492
imp 15493 76
imp 15494 76
all 15495
imp 15496 76
imp 15497 76
all 15498
imp 15499 76
imp 15500 755
imp 15501 76
imp 15502 76
imp 296 15503
imp 15504 76
imp 15505 76
all 15506
imp 15507 76
imp 15508 76
all 15509
imp 15510 76
imp 15393 15511
all 15512
imp 15513 76
imp 15389 15514
imp 15515 76
imp 15516 76
imp 332 15517
imp 15518 76
imp 15519 76
all 15520
imp 15521 76
imp 15522 76
all 15523
imp 15524 76
imp 15525 755
imp 15526 76
imp 15527 76
imp 296 15528
imp 15529 76
imp 15530 76
all 15531
imp 15532 76
imp 15533 76
all 15534
imp 15535 76
imp 11998 15536
all 15537
imp 15538 76
imp 15377 15539
imp 15540 76
imp 15541 76
imp 332 15542
imp 15543 76
imp 15544 76
all 15545
imp 15546 76
imp 15547 76
all 15548
imp 15549 76
= 2495 5231
imp 15551 76
all 15552
imp 15553 76
+ 5236 506
= 17 15555
imp 15556 76
all 15557
imp 15558 76
imp 15559 76
imp 15554 15560
imp 15561 76
imp 15474 14716
imp 15563 76
imp 15564 76
all 15565
imp 15566 76
imp 15567 76
all 15568
imp 15569 76
imp 15570 755
imp 15571 76
imp 15572 76
imp 296 15573
imp 15574 76
imp 15575 76
all 15576
imp 15577 76
imp 15578 76
all 15579
imp 15580 76
imp 15393 15581
all 15582
imp 15583 76
imp 15389 15584
imp 15585 76
imp 15586 76
imp 332 15587
imp 15588 76
imp 15589 76
all 15590
imp 15591 76
imp 15592 76
all 15593
imp 15594 76
imp 15595 755
imp 15596 76
imp 15597 76
imp 296 15598
imp 15599 76
imp 15600 76
all 15601
imp 15602 76
imp 15603 76
all 15604
imp 15605 76
imp 11998 15606
all 15607
imp 15608 76
imp 15562 15609
imp 15610 76
imp 15611 76
imp 332 15612
imp 15613 76
imp 15614 76
all 15615
imp 15616 76
imp 15617 76
all 15618
imp 15619 76
= 11999 506
imp 15621 76
all 15622
imp 15623 76
imp 15624 161
= 819 3072
imp 15626 76
all 15627
imp 15628 76
= 824 5848
imp 12047 898
imp 15631 76
imp 15632 76
imp 15630 15633
imp 15634 76
imp 15635 76
all 15636
imp 15637 76
imp 15638 76
all 15639
imp 15640 76
imp 15641 76
all 15642
imp 15643 76
imp 15644 76
all 15645
imp 15646 76
imp 15629 15647
imp 15648 76
imp 15625 15649
imp 15650 76
imp 15651 930
imp 15652 76
imp 15653 76
all 15654
imp 15655 76
imp 15656 13079
imp 15657 76
imp 15658 76
all 15659
imp 15660 76
imp 15661 76
all 15662
imp 15663 76
imp 15664 755
imp 15665 76
imp 15666 76
imp 296 15667
imp 15668 76
imp 15669 76
all 15670
imp 15671 76
imp 15672 76
all 15673
imp 15674 76
imp 11998 15675
all 15676
imp 15677 76
imp 5244 15678
imp 15679 76
imp 15680 76
imp 332 15681
imp 15682 76
imp 15683 76
all 15684
imp 15685 76
imp 15686 76
all 15687
imp 15688 76
imp 15656 12171
imp 15690 76
imp 15691 76
all 15692
imp 15693 76
imp 15694 76
all 15695
imp 15696 76
imp 15697 755
imp 15698 76
imp 15699 76
imp 296 15700
imp 15701 76
imp 15702 76
all 15703
imp 15704 76
imp 15705 76
all 15706
imp 15707 76
imp 11998 15708
all 15709
imp 15710 76
imp 9191 15711
imp 15712 76
imp 15713 76
imp 332 15714
imp 15715 76
imp 15716 76
all 15717
imp 15718 76
imp 15719 76
all 15720
imp 15721 76
= 333 5231
imp 15723 76
all 15724
imp 15725 76
+ 5236 99
= 17 15727
imp 15728 76
all 15729
imp 15730 76
imp 15731 76
imp 15726 15732
imp 15733 76
imp 15656 3495
imp 15735 76
imp 15736 76
all 15737
imp 15738 76
imp 15739 76
all 15740
imp 15741 76
imp 15742 755
imp 15743 76
imp 15744 76
imp 296 15745
imp 15746 76
imp 15747 76
all 15748
imp 15749 76
imp 15750 76
all 15751
imp 15752 76
imp 11998 15753
all 15754
imp 15755 76
imp 15734 15756
imp 15757 76
imp 15758 76
imp 332 15759
imp 15760 76
imp 15761 76
all 15762
imp 15763 76
imp 15764 76
all 15765
imp 15766 76
imp 15767 13330
imp 15722 15768
imp 15689 15769
imp 15620 15770
imp 15550 15771
all 15772
all 15773
all 15774
all 15775
= 2495 1260
imp 15777 76
all 15778
imp 15779 76
imp 15780 13641
all 15781
all 15782
all 15783
all 15784
all 15785
all 15786
= 2578 3060
imp 15788 76
all 15789
imp 15790 76
= 2019 1463
imp 15792 76
all 15793
imp 15794 76
+ 1468 498
= 17 15796
imp 15797 76
all 15798
imp 15799 76
imp 15800 76
imp 15795 15801
imp 15802 76
= 14262 714
imp 15804 76
all 15805
imp 15806 76
imp 15807 161
= 9173 6214
imp 15809 76
all 15810
imp 15811 76
= 9178 8053
imp 14308 9206
imp 15814 76
imp 15815 76
imp 15813 15816
imp 15817 76
imp 15818 76
all 15819
imp 15820 76
imp 15821 76
all 15822
imp 15823 76
imp 15824 76
all 15825
imp 15826 76
imp 15827 76
all 15828
imp 15829 76
imp 15812 15830
imp 15831 76
imp 15808 15832
imp 15833 76
imp 15834 9238
imp 15835 76
imp 15836 76
all 15837
imp 15838 76
= 1619 587
imp 15840 76
all 15841
imp 15842 76
imp 15843 161
= 593 386
imp 15845 76
all 15846
imp 15847 76
= 598 469
imp 1666 673
imp 15850 76
imp 15851 76
imp 15849 15852
imp 15853 76
imp 15854 76
all 15855
imp 15856 76
imp 15857 76
all 15858
imp 15859 76
imp 15860 76
all 15861
imp 15862 76
imp 15863 76
all 15864
imp 15865 76
imp 15848 15866
imp 15867 76
imp 15844 15868
imp 15869 76
imp 15870 696
imp 15871 76
imp 15872 76
imp 15839 15873
imp 15874 76
imp 15875 76
all 15876
imp 15877 76
imp 15878 76
all 15879
imp 15880 76
imp 15881 14360
imp 15882 76
imp 15883 76
all 15884
imp 15885 76
imp 15886 76
all 15887
imp 15888 76
imp 15889 755
imp 15890 76
imp 15891 76
imp 296 15892
imp 15893 76
imp 15894 76
all 15895
imp 15896 76
imp 15897 76
all 15898
imp 15899 76
imp 14261 15900
all 15901
imp 15902 76
imp 15803 15903
imp 15904 76
imp 15905 76
imp 332 15906
imp 15907 76
imp 15908 76
all 15909
imp 15910 76
imp 15911 76
all 15912
imp 15913 76
= 2578 1463
imp 15915 76
all 15916
imp 15917 76
+ 1468 587
= 17 15919
imp 15920 76
all 15921
imp 15922 76
imp 15923 76
imp 15918 15924
imp 15925 76
imp 15881 13079
imp 15927 76
imp 15928 76
all 15929
imp 15930 76
imp 15931 76
all 15932
imp 15933 76
imp 15934 755
imp 15935 76
imp 15936 76
imp 296 15937
imp 15938 76
imp 15939 76
all 15940
imp 15941 76
imp 15942 76
all 15943
imp 15944 76
imp 14261 15945
all 15946
imp 15947 76
imp 15926 15948
imp 15949 76
imp 15950 76
imp 332 15951
imp 15952 76
imp 15953 76
all 15954
imp 15955 76
imp 15956 76
all 15957
imp 15958 76
= 6489 367
imp 15960 76
all 15961
imp 15962 76
imp 15963 161
= 2186 3998
imp 15965 76
all 15966
imp 15967 76
= 2191 3072
imp 6535 2219
imp 15970 76
imp 15971 76
imp 15969 15972
imp 15973 76
imp 15974 76
all 15975
imp 15976 76
imp 15977 76
all 15978
imp 15979 76
imp 15980 76
all 15981
imp 15982 76
imp 15983 76
all 15984
imp 15985 76
imp 15968 15986
imp 15987 76
imp 15964 15988
imp 15989 76
= 367 565
imp 15991 76
all 15992
imp 15993 76
imp 15994 570
imp 15994 76
imp 15996 573
imp 15997 76
imp 15995 15998
imp 15999 76
imp 16000 76
imp 15990 16001
imp 16002 76
imp 16003 76
all 16004
imp 16005 76
* 351 3990
s 16007
= 7 16008
imp 16009 76
all 16010
imp 16011 76
* 1 16008
+ 16013 5
= 3072 16014
imp 16015 76
all 16016
imp 16017 76
imp 16018 76
imp 16012 16019
imp 16020 76
imp 16021 11620
imp 16022 76
imp 16023 76
imp 16006 16024
imp 16025 76
imp 16026 76
all 16027
imp 16028 76
imp 16029 76
all 16030
imp 16031 76
* 351 3998
s 16033
= 7 16034
imp 16035 76
all 16036
imp 16037 76
* 1 16034
+ 16039 5
= 1453 16040
imp 16041 76
all 16042
imp 16043 76
imp 16044 76
imp 16038 16045
imp 16046 76
imp 16047 2890
imp 16048 76
imp 16049 76
imp 16006 16050
imp 16051 76
imp 16052 76
all 16053
imp 16054 76
imp 16055 76
all 16056
imp 16057 76
= 2434 316
imp 16059 76
all 16060
imp 16061 76
imp 16062 161
= 317 350
imp 16064 76
all 16065
imp 16066 76
= 2937 584
imp 2468 2975
imp 16069 76
imp 16070 76
imp 16068 16071
imp 16072 76
imp 16073 76
all 16074
imp 16075 76
imp 16076 76
all 16077
imp 16078 76
imp 16079 76
all 16080
imp 16081 76
imp 16082 76
all 16083
imp 16084 76
imp 16067 16085
imp 16086 76
imp 16063 16087
imp 16088 76
imp 16089 725
imp 16090 76
imp 16091 76
imp 16006 16092
imp 16093 76
imp 16094 76
all 16095
imp 16096 76
imp 16097 76
all 16098
imp 16099 76
* 2682 1
+ 4417 16101
= 7121 16102
imp 16100 16103
imp 16058 16104
imp 16032 16105
imp 15959 16106
imp 15914 16107
imp 15791 16108
= 2019 434
imp 16110 76
all 16111
imp 16112 76
= 2434 4001
imp 16114 76
all 16115
imp 16116 76
+ 4006 350
= 17 16118
imp 16119 76
all 16120
imp 16121 76
imp 16122 76
imp 16117 16123
imp 16124 76
= 14618 372
imp 16126 76
all 16127
imp 16128 76
imp 16129 161
= 5541 6500
imp 16131 76
all 16132
imp 16133 76
= 5546 12012
imp 14664 5609
imp 16136 76
imp 16137 76
imp 16135 16138
imp 16139 76
imp 16140 76
all 16141
imp 16142 76
imp 16143 76
all 16144
imp 16145 76
imp 16146 76
all 16147
imp 16148 76
imp 16149 76
all 16150
imp 16151 76
imp 16134 16152
imp 16153 76
imp 16130 16154
imp 16155 76
imp 16156 5641
imp 16157 76
imp 16158 76
all 16159
imp 16160 76
imp 16161 5680
imp 16162 76
imp 16163 76
all 16164
imp 16165 76
imp 16166 76
all 16167
imp 16168 76
imp 16169 14716
imp 16170 76
imp 16171 76
all 16172
imp 16173 76
imp 16174 76
all 16175
imp 16176 76
imp 16177 755
imp 16178 76
imp 16179 76
imp 296 16180
imp 16181 76
imp 16182 76
all 16183
imp 16184 76
imp 16185 76
all 16186
imp 16187 76
imp 14617 16188
all 16189
imp 16190 76
imp 16125 16191
imp 16192 76
imp 16193 76
imp 332 16194
imp 16195 76
imp 16196 76
all 16197
imp 16198 76
imp 16199 76
all 16200
imp 16201 76
= 2019 4001
imp 16203 76
all 16204
imp 16205 76
+ 4006 498
= 17 16207
imp 16208 76
all 16209
imp 16210 76
imp 16211 76
imp 16206 16212
imp 16213 76
imp 16169 13459
imp 16215 76
imp 16216 76
all 16217
imp 16218 76
imp 16219 76
all 16220
imp 16221 76
imp 16222 755
imp 16223 76
imp 16224 76
imp 296 16225
imp 16226 76
imp 16227 76
all 16228
imp 16229 76
imp 16230 76
all 16231
imp 16232 76
imp 14617 16233
all 16234
imp 16235 76
imp 16214 16236
imp 16237 76
imp 16238 76
imp 332 16239
imp 16240 76
imp 16241 76
all 16242
imp 16243 76
imp 16244 76
all 16245
imp 16246 76
= 7774 942
imp 16248 76
all 16249
imp 16250 76
imp 16251 161
= 10967 1453
imp 16253 76
all 16254
imp 16255 76
+ 861 99
= 16257 4448
imp 9399 76
imp 1011 16259
imp 16260 76
imp 16261 76
imp 403 16262
imp 16263 76
imp 16264 76
all 16265
imp 16266 76
imp 16267 76
all 16268
imp 16269 76
imp 16270 540
imp 16271 76
imp 16272 76
imp 7820 16273
imp 16274 76
imp 16275 76
imp 16258 16276
imp 16277 76
imp 16278 76
all 16279
imp 16280 76
imp 16281 76
all 16282
imp 16283 76
imp 16284 76
all 16285
imp 16286 76
imp 16287 76
all 16288
imp 16289 76
imp 16256 16290
imp 16291 76
imp 16252 16292
imp 16293 76
= 942 565
imp 16295 76
all 16296
imp 16297 76
imp 16298 570
imp 16298 76
imp 16300 573
imp 16301 76
imp 16299 16302
imp 16303 76
imp 16304 76
imp 16294 16305
imp 16306 76
imp 16307 76
all 16308
imp 16309 76
* 812 3072
s 16311
= 7 16312
imp 16313 76
all 16314
imp 16315 76
* 1 16312
+ 16317 5
= 4448 16318
imp 16319 76
all 16320
imp 16321 76
imp 16322 76
imp 16316 16323
imp 16324 76
imp 16325 11140
imp 16326 76
imp 16327 76
imp 16310 16328
imp 16329 76
imp 16330 76
all 16331
imp 16332 76
imp 16333 76
all 16334
imp 16335 76
* 812 1453
s 16337
= 7 16338
imp 16339 76
all 16340
imp 16341 76
* 1 16338
+ 16343 5
= 3990 16344
imp 16345 76
all 16346
imp 16347 76
imp 16348 76
imp 16342 16349
imp 16350 76
imp 16351 696
imp 16352 76
imp 16353 76
imp 16310 16354
imp 16355 76
imp 16356 76
all 16357
imp 16358 76
imp 16359 76
all 16360
imp 16361 76
= 813 316
imp 16363 76
all 16364
imp 16365 76
imp 16366 161
= 317 367
imp 16368 76
all 16369
imp 16370 76
= 2937 375
imp 860 2975
imp 16373 76
imp 16374 76
imp 16372 16375
imp 16376 76
imp 16377 76
all 16378
imp 16379 76
imp 16380 76
all 16381
imp 16382 76
imp 16383 76
all 16384
imp 16385 76
imp 16386 76
all 16387
imp 16388 76
imp 16371 16389
imp 16390 76
imp 16367 16391
imp 16392 76
imp 16393 725
imp 16394 76
imp 16395 76
imp 16310 16396
imp 16397 76
imp 16398 76
all 16399
imp 16400 76
imp 16401 76
all 16402
imp 16403 76
* 433 1
+ 7126 16405
= 10586 16406
imp 16404 16407
imp 16362 16408
imp 16336 16409
imp 16247 16410
imp 16202 16411
imp 16113 16412
all 16413
= 2434 1271
imp 16415 76
all 16416
imp 16417 76
= 813 3082
imp 16419 76
all 16420
imp 16421 76
+ 3087 367
= 17 16423
imp 16424 76
all 16425
imp 16426 76
imp 16427 76
imp 16422 16428
imp 16429 76
= 14982 469
imp 16431 76
all 16432
imp 16433 76
imp 16434 161
= 6015 7785
imp 16436 76
all 16437
imp 16438 76
= 6020 12466
imp 15028 6048
imp 16441 76
imp 16442 76
imp 16440 16443
imp 16444 76
imp 16445 76
all 16446
imp 16447 76
imp 16448 76
all 16449
imp 16450 76
imp 16451 76
all 16452
imp 16453 76
imp 16454 76
all 16455
imp 16456 76
imp 16439 16457
imp 16458 76
imp 16435 16459
imp 16460 76
imp 16461 6080
imp 16462 76
imp 16463 76
all 16464
imp 16465 76
imp 16466 6119
imp 16467 76
imp 16468 76
all 16469
imp 16470 76
imp 16471 76
all 16472
imp 16473 76
imp 16474 15080
imp 16475 76
imp 16476 76
all 16477
imp 16478 76
imp 16479 76
all 16480
imp 16481 76
imp 16482 755
imp 16483 76
imp 16484 76
imp 296 16485
imp 16486 76
imp 16487 76
all 16488
imp 16489 76
imp 16490 76
all 16491
imp 16492 76
imp 14981 16493
all 16494
imp 16495 76
imp 16430 16496
imp 16497 76
imp 16498 76
imp 332 16499
imp 16500 76
imp 16501 76
all 16502
imp 16503 76
imp 16504 76
all 16505
imp 16506 76
= 2434 3082
imp 16508 76
all 16509
imp 16510 76
+ 3087 350
= 17 16512
imp 16513 76
all 16514
imp 16515 76
imp 16516 76
imp 16511 16517
imp 16518 76
imp 16474 14360
imp 16520 76
imp 16521 76
all 16522
imp 16523 76
imp 16524 76
all 16525
imp 16526 76
imp 16527 755
imp 16528 76
imp 16529 76
imp 296 16530
imp 16531 76
imp 16532 76
all 16533
imp 16534 76
imp 16535 76
all 16536
imp 16537 76
imp 14981 16538
all 16539
imp 16540 76
imp 16519 16541
imp 16542 76
imp 16543 76
imp 332 16544
imp 16545 76
imp 16546 76
all 16547
imp 16548 76
imp 16549 76
all 16550
imp 16551 76
= 8042 584
imp 16553 76
all 16554
imp 16555 76
imp 16556 161
= 2343 3990
imp 16558 76
all 16559
imp 16560 76
= 2348 5407
imp 8088 2376
imp 16563 76
imp 16564 76
imp 16562 16565
imp 16566 76
imp 16567 76
all 16568
imp 16569 76
imp 16570 76
all 16571
imp 16572 76
imp 16573 76
all 16574
imp 16575 76
imp 16576 76
all 16577
imp 16578 76
imp 16561 16579
imp 16580 76
imp 16557 16581
imp 16582 76
= 584 565
imp 16584 76
all 16585
imp 16586 76
imp 16587 570
imp 16587 76
imp 16589 573
imp 16590 76
imp 16588 16591
imp 16592 76
imp 16593 76
imp 16583 16594
imp 16595 76
imp 16596 76
all 16597
imp 16598 76
* 993 4448
s 16600
= 7 16601
imp 16602 76
all 16603
imp 16604 76
* 1 16601
+ 16606 5
= 5407 16607
imp 16608 76
all 16609
imp 16610 76
imp 16611 76
imp 16605 16612
imp 16613 76
imp 16614 2890
imp 16615 76
imp 16616 76
imp 16599 16617
imp 16618 76
imp 16619 76
all 16620
imp 16621 76
imp 16622 76
all 16623
imp 16624 76
* 993 3990
s 16626
= 7 16627
imp 16628 76
all 16629
imp 16630 76
* 1 16627
+ 16632 5
= 3072 16633
imp 16634 76
all 16635
imp 16636 76
imp 16637 76
imp 16631 16638
imp 16639 76
imp 16640 696
imp 16641 76
imp 16642 76
imp 16599 16643
imp 16644 76
imp 16645 76
all 16646
imp 16647 76
imp 16648 76
all 16649
imp 16650 76
= 994 316
imp 16652 76
all 16653
imp 16654 76
imp 16655 161
= 317 942
imp 16657 76
all 16658
imp 16659 76
= 2937 861
imp 1039 2975
imp 16662 76
imp 16663 76
imp 16661 16664
imp 16665 76
imp 16666 76
all 16667
imp 16668 76
imp 16669 76
all 16670
imp 16671 76
imp 16672 76
all 16673
imp 16674 76
imp 16675 76
all 16676
imp 16677 76
imp 16660 16678
imp 16679 76
imp 16656 16680
imp 16681 76
imp 16682 725
imp 16683 76
imp 16684 76
imp 16599 16685
imp 16686 76
imp 16687 76
all 16688
imp 16689 76
imp 16690 76
all 16691
imp 16692 76
+ 506 17
* 1270 1
+ 16694 16695
= 10571 16696
imp 16693 16697
imp 16651 16698
imp 16625 16699
imp 16552 16700
imp 16507 16701
imp 16418 16702
all 16703
all 16704
= 813 5555
imp 16706 76
all 16707
imp 16708 76
= 994 4458
imp 16710 76
all 16711
imp 16712 76
+ 4463 942
= 17 16714
imp 16715 76
all 16716
imp 16717 76
imp 16718 76
imp 16713 16719
imp 16720 76
= 15394 601
imp 16722 76
all 16723
imp 16724 76
imp 16725 161
= 7193 8053
imp 16727 76
all 16728
imp 16729 76
= 7198 12920
imp 15440 7226
imp 16732 76
imp 16733 76
imp 16731 16734
imp 16735 76
imp 16736 76
all 16737
imp 16738 76
imp 16739 76
all 16740
imp 16741 76
imp 16742 76
all 16743
imp 16744 76
imp 16745 76
all 16746
imp 16747 76
imp 16730 16748
imp 16749 76
imp 16726 16750
imp 16751 76
imp 16752 7258
imp 16753 76
imp 16754 76
all 16755
imp 16756 76
imp 16757 7297
imp 16758 76
imp 16759 76
all 16760
imp 16761 76
imp 16762 76
all 16763
imp 16764 76
imp 16765 15492
imp 16766 76
imp 16767 76
all 16768
imp 16769 76
imp 16770 76
all 16771
imp 16772 76
imp 16773 755
imp 16774 76
imp 16775 76
imp 296 16776
imp 16777 76
imp 16778 76
all 16779
imp 16780 76
imp 16781 76
all 16782
imp 16783 76
imp 15393 16784
all 16785
imp 16786 76
imp 16721 16787
imp 16788 76
imp 16789 76
imp 332 16790
imp 16791 76
imp 16792 76
all 16793
imp 16794 76
imp 16795 76
all 16796
imp 16797 76
= 2495 4458
imp 16799 76
all 16800
imp 16801 76
+ 4463 506
= 17 16803
imp 16804 76
all 16805
imp 16806 76
imp 16807 76
imp 16802 16808
imp 16809 76
imp 16765 14716
imp 16811 76
imp 16812 76
all 16813
imp 16814 76
imp 16815 76
all 16816
imp 16817 76
imp 16818 755
imp 16819 76
imp 16820 76
imp 296 16821
imp 16822 76
imp 16823 76
all 16824
imp 16825 76
imp 16826 76
all 16827
imp 16828 76
imp 15393 16829
all 16830
imp 16831 76
imp 16810 16832
imp 16833 76
imp 16834 76
imp 332 16835
imp 16836 76
imp 16837 76
all 16838
imp 16839 76
imp 16840 76
all 16841
imp 16842 76
= 11999 375
imp 16844 76
all 16845
imp 16846 76
imp 16847 161
= 381 3072
imp 16849 76
all 16850
imp 16851 76
= 387 5848
imp 12047 543
imp 16854 76
imp 16855 76
imp 16853 16856
imp 16857 76
imp 16858 76
all 16859
imp 16860 76
imp 16861 76
all 16862
imp 16863 76
imp 16864 76
all 16865
imp 16866 76
imp 16867 76
all 16868
imp 16869 76
imp 16852 16870
imp 16871 76
imp 16848 16872
imp 16873 76
imp 16874 578
imp 16875 76
imp 16876 76
all 16877
imp 16878 76
* 585 5407
s 16880
= 7 16881
imp 16882 76
all 16883
imp 16884 76
* 1 16881
+ 16886 5
= 5848 16887
imp 16888 76
all 16889
imp 16890 76
imp 16891 76
imp 16885 16892
imp 16893 76
imp 16894 2890
imp 16895 76
imp 16896 76
imp 16879 16897
imp 16898 76
imp 16899 76
all 16900
imp 16901 76
imp 16902 76
all 16903
imp 16904 76
* 585 3072
s 16906
= 7 16907
imp 16908 76
all 16909
imp 16910 76
* 1 16907
+ 16912 5
= 4448 16913
imp 16914 76
all 16915
imp 16916 76
imp 16917 76
imp 16911 16918
imp 16919 76
imp 16920 696
imp 16921 76
imp 16922 76
imp 16879 16923
imp 16924 76
imp 16925 76
all 16926
imp 16927 76
imp 16928 76
all 16929
imp 16930 76
= 586 316
imp 16932 76
all 16933
imp 16934 76
imp 16935 161
= 317 584
imp 16937 76
all 16938
imp 16939 76
= 2937 599
imp 635 2975
imp 16942 76
imp 16943 76
imp 16941 16944
imp 16945 76
imp 16946 76
all 16947
imp 16948 76
imp 16949 76
all 16950
imp 16951 76
imp 16952 76
all 16953
imp 16954 76
imp 16955 76
all 16956
imp 16957 76
imp 16940 16958
imp 16959 76
imp 16936 16960
imp 16961 76
imp 16962 725
imp 16963 76
imp 16964 76
imp 16879 16965
imp 16966 76
imp 16967 76
all 16968
imp 16969 76
imp 16970 76
all 16971
imp 16972 76
* 404 1
+ 3009 16974
= 10556 16975
imp 16973 16976
imp 16931 16977
imp 16905 16978
imp 16843 16979
imp 16798 16980
imp 16709 16981
all 16982
all 16983
all 16984
= 994 1461
imp 16986 76
all 16987
imp 16988 76
= 2578 5417
imp 16990 76
all 16991
imp 16992 76
+ 5422 587
= 17 16994
imp 16995 76
all 16996
imp 16997 76
imp 16998 76
imp 16993 16999
imp 17000 76
= 7 4448
imp 17002 76
all 17003
imp 17004 76
+ 12928 1
= 17006 388
imp 17007 76
all 17008
imp 17009 76
imp 17010 161
= 7586 12012
imp 17012 76
all 17013
imp 17014 76
= 7591 13372
v n47
= 147 17017
imp 17018 76
all 17019
imp 17020 76
imp 17021 428
all 17022
all 17023
s 14993
* 17025 5
s 17026
= 432 17027
imp 17028 76
all 17029
imp 17030 76
* 1 17027
+ 17032 200
= 17 17033
imp 17034 76
all 17035
imp 17036 76
imp 17037 76
imp 17031 17038
imp 17039 76
imp 17040 76
imp 17024 17041
imp 17042 76
imp 17043 76
imp 403 17044
imp 17045 76
imp 17046 76
all 17047
imp 17048 76
imp 17049 76
all 17050
imp 17051 76
imp 17052 7619
imp 17053 76
imp 17054 76
imp 17016 17055
imp 17056 76
imp 17057 76
all 17058
imp 17059 76
imp 17060 76
all 17061
imp 17062 76
imp 17063 76
all 17064
imp 17065 76
imp 17066 76
all 17067
imp 17068 76
imp 17015 17069
imp 17070 76
imp 17011 17071
imp 17072 76
imp 17073 7651
imp 17074 76
imp 17075 76
all 17076
imp 17077 76
imp 17078 7690
imp 17079 76
imp 17080 76
all 17081
imp 17082 76
imp 17083 76
all 17084
imp 17085 76
* 201 12012
s 17087
= 7 17088
imp 17089 76
all 17090
imp 17091 76
* 1 17088
+ 17093 5
= 12466 17094
imp 17095 76
all 17096
imp 17097 76
imp 17098 76
imp 17092 17099
imp 17100 76
imp 17101 725
imp 17102 76
imp 17103 76
imp 17086 17104
imp 17105 76
imp 17106 76
all 17107
imp 17108 76
imp 17109 76
all 17110
imp 17111 76
imp 17112 755
imp 17113 76
imp 17114 76
imp 296 17115
imp 17116 76
imp 17117 76
all 17118
imp 17119 76
imp 17120 76
all 17121
imp 17122 76
imp 17005 17123
all 17124
imp 17125 76
imp 17001 17126
imp 17127 76
imp 17128 76
imp 332 17129
imp 17130 76
imp 17131 76
all 17132
imp 17133 76
imp 17134 76
all 17135
imp 17136 76
= 2495 5417
imp 17138 76
all 17139
imp 17140 76
+ 5422 506
= 17 17142
imp 17143 76
all 17144
imp 17145 76
imp 17146 76
imp 17141 17147
imp 17148 76
imp 17086 15080
imp 17150 76
imp 17151 76
all 17152
imp 17153 76
imp 17154 76
all 17155
imp 17156 76
imp 17157 755
imp 17158 76
imp 17159 76
imp 296 17160
imp 17161 76
imp 17162 76
all 17163
imp 17164 76
imp 17165 76
all 17166
imp 17167 76
imp 17005 17168
all 17169
imp 17170 76
imp 17149 17171
imp 17172 76
imp 17173 76
imp 332 17174
imp 17175 76
imp 17176 76
all 17177
imp 17178 76
imp 17179 76
all 17180
imp 17181 76
= 12453 861
imp 17183 76
all 17184
imp 17185 76
imp 17186 161
= 1625 4448
imp 17188 76
all 17189
imp 17190 76
= 1630 6214
imp 12501 1704
imp 17193 76
imp 17194 76
imp 17192 17195
imp 17196 76
imp 17197 76
all 17198
imp 17199 76
imp 17200 76
all 17201
imp 17202 76
imp 17203 76
all 17204
imp 17205 76
imp 17206 76
all 17207
imp 17208 76
imp 17191 17209
imp 17210 76
imp 17187 17211
imp 17212 76
imp 17213 1736
imp 17214 76
imp 17215 76
all 17216
imp 17217 76
* 643 5848
s 17219
= 7 17220
imp 17221 76
all 17222
imp 17223 76
* 1 17220
+ 17225 5
= 6214 17226
imp 17227 76
all 17228
imp 17229 76
imp 17230 76
imp 17224 17231
imp 17232 76
imp 17233 2890
imp 17234 76
imp 17235 76
imp 17218 17236
imp 17237 76
imp 17238 76
all 17239
imp 17240 76
imp 17241 76
all 17242
imp 17243 76
* 643 4448
s 17245
= 7 17246
imp 17247 76
all 17248
imp 17249 76
* 1 17246
+ 17251 5
= 5407 17252
imp 17253 76
all 17254
imp 17255 76
imp 17256 76
imp 17250 17257
imp 17258 76
imp 17259 696
imp 17260 76
imp 17261 76
imp 17218 17262
imp 17263 76
imp 17264 76
all 17265
imp 17266 76
imp 17267 76
all 17268
imp 17269 76
= 1742 316
imp 17271 76
all 17272
imp 17273 76
imp 17274 161
= 317 375
imp 17276 76
all 17277
imp 17278 76
= 2937 386
imp 1776 2975
imp 17281 76
imp 17282 76
imp 17280 17283
imp 17284 76
imp 17285 76
all 17286
imp 17287 76
imp 17288 76
all 17289
imp 17290 76
imp 17291 76
all 17292
imp 17293 76
imp 17294 76
all 17295
imp 17296 76
imp 17279 17297
imp 17298 76
imp 17275 17299
imp 17300 76
imp 17301 725
imp 17302 76
imp 17303 76
imp 17218 17304
imp 17305 76
imp 17306 76
all 17307
imp 17308 76
imp 17309 76
all 17310
imp 17311 76
* 1262 1
+ 3009 17313
= 3008 17314
imp 17312 17315
imp 17270 17316
imp 17244 17317
imp 17182 17318
imp 17137 17319
imp 16989 17320
all 17321
all 17322
all 17323
all 17324
= 2495 3999
imp 17326 76
all 17327
imp 17328 76
= 2578 5858
imp 17330 76
all 17331
imp 17332 76
+ 5863 587
= 17 17334
imp 17335 76
all 17336
imp 17337 76
imp 17338 76
imp 17333 17339
imp 17340 76
= 7 5407
imp 17342 76
all 17343
imp 17344 76
+ 13380 1
= 17346 386
imp 17347 76
all 17348
imp 17349 76
imp 17350 161
= 2600 12466
imp 17352 76
all 17353
imp 17354 76
= 2605 14273
v n48
= 147 17357
imp 17358 76
all 17359
imp 17360 76
imp 17361 428
all 17362
all 17363
s 15405
* 17365 5
s 17366
= 432 17367
imp 17368 76
all 17369
imp 17370 76
* 1 17367
+ 17372 200
= 17 17373
imp 17374 76
all 17375
imp 17376 76
imp 17377 76
imp 17371 17378
imp 17379 76
imp 17380 76
imp 17364 17381
imp 17382 76
imp 17383 76
imp 403 17384
imp 17385 76
imp 17386 76
all 17387
imp 17388 76
imp 17389 76
all 17390
imp 17391 76
imp 17392 2633
imp 17393 76
imp 17394 76
imp 17356 17395
imp 17396 76
imp 17397 76
all 17398
imp 17399 76
imp 17400 76
all 17401
imp 17402 76
imp 17403 76
all 17404
imp 17405 76
imp 17406 76
all 17407
imp 17408 76
imp 17355 17409
imp 17410 76
imp 17351 17411
imp 17412 76
imp 17413 2665
imp 17414 76
imp 17415 76
all 17416
imp 17417 76
imp 17418 2740
imp 17419 76
imp 17420 76
all 17421
imp 17422 76
imp 17423 76
all 17424
imp 17425 76
* 201 12466
s 17427
= 7 17428
imp 17429 76
all 17430
imp 17431 76
* 1 17428
+ 17433 5
= 12920 17434
imp 17435 76
all 17436
imp 17437 76
imp 17438 76
imp 17432 17439
imp 17440 76
imp 17441 725
imp 17442 76
imp 17443 76
imp 17426 17444
imp 17445 76
imp 17446 76
all 17447
imp 17448 76
imp 17449 76
all 17450
imp 17451 76
imp 17452 755
imp 17453 76
imp 17454 76
imp 296 17455
imp 17456 76
imp 17457 76
all 17458
imp 17459 76
imp 17460 76
all 17461
imp 17462 76
imp 17345 17463
all 17464
imp 17465 76
imp 17341 17466
imp 17467 76
imp 17468 76
imp 332 17469
imp 17470 76
imp 17471 76
all 17472
imp 17473 76
imp 17474 76
all 17475
imp 17476 76
= 2495 5858
imp 17478 76
all 17479
imp 17480 76
+ 5863 506
= 17 17482
imp 17483 76
all 17484
imp 17485 76
imp 17486 76
imp 17481 17487
imp 17488 76
imp 17426 15492
imp 17490 76
imp 17491 76
all 17492
imp 17493 76
imp 17494 76
all 17495
imp 17496 76
imp 17497 755
imp 17498 76
imp 17499 76
imp 296 17500
imp 17501 76
imp 17502 76
all 17503
imp 17504 76
imp 17505 76
all 17506
imp 17507 76
imp 17345 17508
all 17509
imp 17510 76
imp 17489 17511
imp 17512 76
imp 17513 76
imp 332 17514
imp 17515 76
imp 17516 76
all 17517
imp 17518 76
imp 17519 76
all 17520
imp 17521 76
= 12907 350
imp 17523 76
all 17524
imp 17525 76
imp 17526 161
= 1071 5407
imp 17528 76
all 17529
imp 17530 76
= 1076 6500
imp 12955 1149
imp 17533 76
imp 17534 76
imp 17532 17535
imp 17536 76
imp 17537 76
all 17538
imp 17539 76
imp 17540 76
all 17541
imp 17542 76
imp 17543 76
all 17544
imp 17545 76
imp 17546 76
all 17547
imp 17548 76
imp 17531 17549
imp 17550 76
imp 17527 17551
imp 17552 76
imp 17553 2868
imp 17554 76
imp 17555 76
all 17556
imp 17557 76
* 2018 6214
s 17559
= 7 17560
imp 17561 76
all 17562
imp 17563 76
* 1 17560
+ 17565 5
= 6500 17566
imp 17567 76
all 17568
imp 17569 76
imp 17570 76
imp 17564 17571
imp 17572 76
imp 17573 2890
imp 17574 76
imp 17575 76
imp 17558 17576
imp 17577 76
imp 17578 76
all 17579
imp 17580 76
imp 17581 76
all 17582
imp 17583 76
* 2018 5407
s 17585
= 7 17586
imp 17587 76
all 17588
imp 17589 76
* 1 17586
+ 17591 5
= 5848 17592
imp 17593 76
all 17594
imp 17595 76
imp 17596 76
imp 17590 17597
imp 17598 76
imp 17599 696
imp 17600 76
imp 17601 76
imp 17558 17602
imp 17603 76
imp 17604 76
all 17605
imp 17606 76
imp 17607 76
all 17608
imp 17609 76
imp 17558 2999
imp 17611 76
imp 17612 76
all 17613
imp 17614 76
imp 17615 76
all 17616
imp 17617 76
* 3998 1
+ 3009 17619
= 3008 17620
imp 17618 17621
imp 17610 17622
imp 17584 17623
imp 17522 17624
imp 17477 17625
imp 17329 17626
all 17627
all 17628
all 17629
all 17630
all 17631
spec 17632 200 4747
spec 17325 114 17633
spec 16985 99 17634
spec 16705 17 17635
spec 16414 5 17636
spec 16109 1 17637
= 12255 1639
imp 17639 76
all 17640
imp 17641 76
= 2578 2682
imp 17643 76
all 17644
imp 17645 76
= 12709 5
imp 17647 76
all 17648
imp 17649 76
= 2578 5
imp 17651 76
all 17652
imp 17653 76
imp 17650 17654
imp 17646 17655
= 2019 17
imp 17657 76
all 17658
imp 17659 76
= 2019 5
imp 17661 76
all 17662
imp 17663 76
imp 95 17664
imp 17660 17665
all 17666
spec 112 201 4747
spec 17667 388 17668
spec 17656 1441 17669
mp 15780 17670 4747
spec 89 388 4747
mp 17642 17671 17672
mp 13344 17638 17673
mp 13492 17674 4747
mp 13537 17675 4747
mp 13599 17676 4747
mp 13625 17677 4747
mp 13633 17678 4747
intro 17679
intro 17680
intro 17681
intro 17682
intro 17683
intro 17684
gen 17685
gen 17686
gen 17687
gen 17688
gen 17689
gen 17690
mp 15787 4747 17691
spec 15776 350 17692
spec 15365 587 17693
spec 14953 200 17694
spec 14589 99 17695
spec 14233 5 17696
mp 13929 17697 4747
mp 13859 17698 4747
mp 13733 17699 4747
mp 13688 17700 4747
mp 9693 17701 4747
mp 10329 13662 17702
intro 17703
mp 9736 4747 4747
intro 17705
intro 17706
mp 9738 4747 17707
intro 17708
dne 17709
mp 9736 17704 17710
intro 17711
mp 9735 4747 4747
intro 17713
intro 17714
mp 9738 4747 17715
intro 17716
dne 17717
mp 9735 17712 17718
intro 17719
mp 9739 4747 4747
intro 17721
intro 17722
mp 9741 4747 17723
intro 17724
dne 17725
mp 9739 17720 17726
intro 17727
mp 9693 4747 4747
intro 17729
intro 17730
mp 9741 4747 17731
intro 17732
dne 17733
mp 9693 17728 17734
intro 17735
mp 9742 17736 4747
mp 10325 4747 17737
intro 17738
gen 17739
mp 9744 4747 17740
intro 17741
dne 17742
mp 10320 4747 17743
intro 17744
gen 17745
mp 9747 10315 17746
intro 17747
dne 17748
intro 17749
mp 9270 4747 4747
intro 17751
intro 17752
mp 9272 4747 17753
intro 17754
dne 17755
mp 9270 17750 17756
intro 17757
mp 9269 4747 4747
intro 17759
intro 17760
mp 9272 4747 17761
intro 17762
dne 17763
mp 9269 17758 17764
intro 17765
mp 9273 4747 4747
intro 17767
intro 17768
mp 9275 4747 17769
intro 17770
dne 17771
mp 9273 17766 17772
intro 17773
mp 9167 4747 4747
intro 17775
intro 17776
mp 9275 4747 17777
intro 17778
dne 17779
mp 9167 17774 17780
intro 17781
mp 9276 17782 4747
mp 9660 4747 17783
intro 17784
gen 17785
mp 9278 4747 17786
intro 17787
dne 17788
mp 9655 4747 17789
intro 17790
gen 17791
mp 9281 9650 17792
intro 17793
dne 17794
intro 17795
mp 8470 4747 4747
intro 17797
intro 17798
mp 8472 4747 17799
intro 17800
dne 17801
mp 8470 17796 17802
intro 17803
mp 8469 4747 4747
intro 17805
intro 17806
mp 8472 4747 17807
intro 17808
dne 17809
mp 8469 17804 17810
intro 17811
mp 8473 4747 4747
intro 17813
intro 17814
mp 8475 4747 17815
intro 17816
dne 17817
mp 8473 17812 17818
intro 17819
mp 8367 4747 4747
intro 17821
intro 17822
mp 8475 4747 17823
intro 17824
dne 17825
mp 8367 17820 17826
intro 17827
mp 8476 17828 4747
mp 9134 4747 17829
intro 17830
gen 17831
mp 8478 4747 17832
intro 17833
dne 17834
mp 9129 4747 17835
intro 17836
gen 17837
mp 8481 9124 17838
intro 17839
dne 17840
intro 17841
mp 7339 4747 4747
intro 17843
intro 17844
mp 7341 4747 17845
intro 17846
dne 17847
mp 7339 17842 17848
intro 17849
mp 7338 4747 4747
intro 17851
intro 17852
mp 7341 4747 17853
intro 17854
dne 17855
mp 7338 17850 17856
intro 17857
mp 7342 4747 4747
intro 17859
intro 17860
mp 7344 4747 17861
intro 17862
dne 17863
mp 7342 17858 17864
intro 17865
mp 7187 4747 4747
intro 17867
intro 17868
mp 7344 4747 17869
intro 17870
dne 17871
mp 7187 17866 17872
intro 17873
mp 7345 17874 4747
mp 8286 4747 17875
intro 17876
gen 17877
mp 7347 4747 17878
intro 17879
dne 17880
mp 8281 4747 17881
intro 17882
gen 17883
mp 7350 8276 17884
intro 17885
dne 17886
intro 17887
mp 5722 4747 4747
intro 17889
intro 17890
mp 5724 4747 17891
intro 17892
dne 17893
mp 5722 17888 17894
intro 17895
mp 5721 4747 4747
intro 17897
intro 17898
mp 5724 4747 17899
intro 17900
dne 17901
mp 5721 17896 17902
intro 17903
mp 5725 4747 4747
intro 17905
intro 17906
mp 5727 4747 17907
intro 17908
dne 17909
mp 5725 17904 17910
intro 17911
mp 5534 4747 4747
intro 17913
intro 17914
mp 5727 4747 17915
intro 17916
dne 17917
mp 5534 17912 17918
intro 17919
mp 5728 17920 4747
mp 7129 4747 17921
intro 17922
gen 17923
mp 5730 4747 17924
intro 17925
dne 17926
mp 7124 4747 17927
intro 17928
gen 17929
mp 5733 7120 17930
intro 17931
dne 17932
intro 17933
intro 17934
intro 17935
intro 17936
intro 17937
gen 17938
gen 17939
gen 17940
gen 17941
gen 17942
intro 17943
intro 17944
gen 17945
mp 3704 5367 17946
gen 17947
gen 17948
gen 17949
gen 17950
gen 17951
gen 17952
intro 17953
= 199 1601
imp 17955 76
all 17956
imp 17957 76
+ 1606 114
= 17 17959
imp 17960 76
all 17961
imp 17962 76
imp 17963 76
imp 17958 17964
imp 17965 76
= 432 375
imp 17967 76
all 17968
imp 17969 76
imp 17970 161
= 381 200
imp 17972 76
all 17973
imp 17974 76
= 387 498
imp 1111 543
imp 17977 76
imp 17978 76
imp 17976 17979
imp 17980 76
imp 17981 76
all 17982
imp 17983 76
imp 17984 76
all 17985
imp 17986 76
imp 17987 76
all 17988
imp 17989 76
imp 17990 76
all 17991
imp 17992 76
imp 17975 17993
imp 17994 76
imp 17971 17995
imp 17996 76
imp 17997 725
imp 17998 76
imp 17999 76
imp 4272 18000
imp 18001 76
imp 18002 76
all 18003
imp 18004 76
imp 18005 76
all 18006
imp 18007 76
imp 18008 755
imp 18009 76
imp 18010 76
imp 296 18011
imp 18012 76
imp 18013 76
all 18014
imp 18015 76
imp 18016 76
all 18017
imp 18018 76
imp 1618 18019
all 18020
imp 18021 76
imp 17966 18022
imp 18023 76
imp 18024 76
imp 332 18025
imp 18026 76
imp 18027 76
all 18028
imp 18029 76
imp 18030 76
all 18031
imp 18032 76
= 813 498
imp 18034 76
all 18035
imp 18036 76
imp 18037 161
= 10505 367
imp 18039 76
all 18040
imp 18041 76
+ 942 99
= 18043 375
imp 8298 76
imp 2036 18045
imp 18046 76
imp 18047 76
imp 403 18048
imp 18049 76
imp 18050 76
all 18051
imp 18052 76
imp 18053 76
all 18054
imp 18055 76
imp 18056 540
imp 18057 76
imp 18058 76
imp 860 18059
imp 18060 76
imp 18061 76
imp 18044 18062
imp 18063 76
imp 18064 76
all 18065
imp 18066 76
imp 18067 76
all 18068
imp 18069 76
imp 18070 76
all 18071
imp 18072 76
imp 18073 76
all 18074
imp 18075 76
imp 18042 18076
imp 18077 76
imp 18038 18078
imp 18079 76
= 498 565
imp 18081 76
all 18082
imp 18083 76
imp 18084 570
imp 18084 76
imp 18086 573
imp 18087 76
imp 18085 18088
imp 18089 76
imp 18090 76
imp 18080 18091
imp 18092 76
imp 18093 76
all 18094
imp 18095 76
= 2578 498
imp 18097 76
all 18098
imp 18099 76
imp 18100 161
= 10505 587
imp 18102 76
all 18103
imp 18104 76
= 18043 367
= 432 645
imp 18107 76
all 18108
imp 18109 76
+ 650 200
= 17 18111
imp 18112 76
all 18113
imp 18114 76
imp 18115 76
imp 18110 18116
imp 18117 76
imp 18118 76
imp 642 18119
imp 18120 76
imp 18121 76
imp 403 18122
imp 18123 76
imp 18124 76
all 18125
imp 18126 76
imp 18127 76
all 18128
imp 18129 76
imp 18130 18059
imp 18131 76
imp 18132 76
imp 18106 18133
imp 18134 76
imp 18135 76
all 18136
imp 18137 76
imp 18138 76
all 18139
imp 18140 76
imp 18141 76
all 18142
imp 18143 76
imp 18144 76
all 18145
imp 18146 76
imp 18105 18147
imp 18148 76
imp 18101 18149
imp 18150 76
imp 18151 725
imp 18152 76
imp 18153 76
imp 18096 18154
imp 18155 76
imp 18156 76
all 18157
imp 18158 76
imp 18159 76
all 18160
imp 18161 76
= 99 8
imp 18163 76
imp 18162 18164
imp 18165 76
imp 18166 76
imp 18033 18167
imp 18168 76
imp 18169 76
all 18170
imp 18171 76
imp 18172 76
all 18173
imp 18174 76
= 432 861
imp 18176 76
all 18177
imp 18178 76
imp 18179 161
= 1625 200
imp 18181 76
all 18182
imp 18183 76
= 1630 498
imp 1111 1704
imp 18186 76
imp 18187 76
imp 18185 18188
imp 18189 76
imp 18190 76
all 18191
imp 18192 76
imp 18193 76
all 18194
imp 18195 76
imp 18196 76
all 18197
imp 18198 76
imp 18199 76
all 18200
imp 18201 76
imp 18184 18202
imp 18203 76
imp 18180 18204
imp 18205 76
imp 18206 725
imp 18207 76
imp 18208 76
imp 3353 18209
imp 18210 76
imp 18211 76
all 18212
imp 18213 76
imp 18214 76
all 18215
imp 18216 76
imp 18217 755
imp 18218 76
imp 18219 76
imp 296 18220
imp 18221 76
imp 18222 76
all 18223
imp 18224 76
imp 18225 76
all 18226
imp 18227 76
imp 3043 18228
all 18229
imp 18230 76
imp 3416 18231
imp 18232 76
imp 18233 76
imp 332 18234
imp 18235 76
imp 18236 76
all 18237
imp 18238 76
imp 18239 76
all 18240
imp 18241 76
= 2019 350
imp 18243 76
all 18244
imp 18245 76
imp 18246 161
= 1071 498
imp 18248 76
all 18249
imp 18250 76
= 1076 942
imp 2064 1149
imp 18253 76
imp 18254 76
imp 18252 18255
imp 18256 76
imp 18257 76
all 18258
imp 18259 76
imp 18260 76
all 18261
imp 18262 76
imp 18263 76
all 18264
imp 18265 76
imp 18266 76
all 18267
imp 18268 76
imp 18251 18269
imp 18270 76
imp 18247 18271
imp 18272 76
imp 18273 725
imp 18274 76
imp 18275 76
imp 3878 18276
imp 18277 76
imp 18278 76
all 18279
imp 18280 76
imp 18281 76
all 18282
imp 18283 76
= 114 8
imp 18285 76
imp 18284 18286
imp 18287 76
imp 18288 76
imp 18242 18289
imp 18290 76
imp 18291 76
all 18292
imp 18293 76
imp 18294 76
all 18295
imp 18296 76
* 507 99
s 18298
= 147 18299
imp 18300 76
all 18301
imp 18302 76
* 1 18299
+ 18304 17
= 114 18305
imp 18306 76
all 18307
imp 18308 76
imp 18309 76
imp 18303 18310
imp 18311 76
s 507
* 18313 99
s 18314
= 738 18315
imp 18316 76
all 18317
imp 18318 76
* 1 18315
+ 18320 18
= 114 18321
imp 18322 76
all 18323
imp 18324 76
imp 18325 76
imp 18319 18326
imp 18327 76
imp 18328 76
imp 18284 18329
imp 18330 76
imp 18331 76
imp 18312 18332
imp 18333 76
imp 18334 76
all 18335
imp 18336 76
imp 18337 76
all 18338
= 199 198
imp 18340 76
all 18341
imp 18342 76
spec 2263 99 4747
spec 79 221 4747
mp 18343 18344 18345
= 199 353
imp 18347 76
all 18348
imp 18349 76
+ 358 114
= 17 18351
imp 18352 76
all 18353
imp 18354 76
imp 18355 76
imp 18350 18356
imp 18357 76
= 432 599
imp 18359 76
all 18360
imp 18361 76
imp 18362 161
= 8373 200
imp 18364 76
all 18365
imp 18366 76
= 8378 498
imp 1111 8406
imp 18369 76
imp 18370 76
imp 18368 18371
imp 18372 76
imp 18373 76
all 18374
imp 18375 76
imp 18376 76
all 18377
imp 18378 76
imp 18379 76
all 18380
imp 18381 76
imp 18382 76
all 18383
imp 18384 76
imp 18367 18385
imp 18386 76
imp 18363 18387
imp 18388 76
imp 18389 725
imp 18390 76
imp 18391 76
imp 5282 18392
imp 18393 76
imp 18394 76
all 18395
imp 18396 76
imp 18397 76
all 18398
imp 18399 76
imp 18400 755
imp 18401 76
imp 18402 76
imp 296 18403
imp 18404 76
imp 18405 76
all 18406
imp 18407 76
imp 18408 76
all 18409
imp 18410 76
imp 371 18411
all 18412
imp 18413 76
imp 18358 18414
imp 18415 76
imp 18416 76
imp 332 18417
imp 18418 76
imp 18419 76
all 18420
imp 18421 76
imp 18422 76
all 18423
imp 18424 76
= 586 367
imp 18426 76
all 18427
imp 18428 76
imp 18429 161
= 2186 584
imp 18431 76
all 18432
imp 18433 76
= 2191 599
imp 635 2219
imp 18436 76
imp 18437 76
imp 18435 18438
imp 18439 76
imp 18440 76
all 18441
imp 18442 76
imp 18443 76
all 18444
imp 18445 76
imp 18446 76
all 18447
imp 18448 76
imp 18449 76
all 18450
imp 18451 76
imp 18434 18452
imp 18453 76
imp 18430 18454
imp 18455 76
imp 18456 16001
imp 18457 76
imp 18458 76
all 18459
imp 18460 76
= 2434 367
imp 18462 76
all 18463
imp 18464 76
imp 18465 161
= 2186 350
imp 18467 76
all 18468
imp 18469 76
= 2191 584
imp 2468 2219
imp 18472 76
imp 18473 76
imp 18471 18474
imp 18475 76
imp 18476 76
all 18477
imp 18478 76
imp 18479 76
all 18480
imp 18481 76
imp 18482 76
all 18483
imp 18484 76
imp 18485 76
all 18486
imp 18487 76
imp 18470 18488
imp 18489 76
imp 18466 18490
imp 18491 76
imp 18492 725
imp 18493 76
imp 18494 76
imp 18461 18495
imp 18496 76
imp 18497 76
all 18498
imp 18499 76
imp 18500 76
all 18501
imp 18502 76
= 200 8
imp 18504 76
imp 18503 18505
imp 18506 76
imp 18507 76
imp 18425 18508
imp 18509 76
imp 18510 76
all 18511
imp 18512 76
imp 18513 76
all 18514
imp 18515 76
= 374 506
imp 18517 76
all 18518
imp 18519 76
imp 18520 161
= 819 372
imp 18522 76
all 18523
imp 18524 76
= 824 388
imp 461 898
imp 18527 76
imp 18528 76
imp 18526 18529
imp 18530 76
imp 18531 76
all 18532
imp 18533 76
imp 18534 76
all 18535
imp 18536 76
imp 18537 76
all 18538
imp 18539 76
imp 18540 76
all 18541
imp 18542 76
imp 18525 18543
imp 18544 76
imp 18521 18545
imp 18546 76
imp 18547 930
imp 18548 76
imp 18549 76
all 18550
imp 18551 76
= 432 386
imp 18553 76
all 18554
imp 18555 76
imp 18556 161
= 2600 200
imp 18558 76
all 18559
imp 18560 76
= 2605 498
imp 1111 2633
imp 18563 76
imp 18564 76
imp 18562 18565
imp 18566 76
imp 18567 76
all 18568
imp 18569 76
imp 18570 76
all 18571
imp 18572 76
imp 18573 76
all 18574
imp 18575 76
imp 18576 76
all 18577
imp 18578 76
imp 18561 18579
imp 18580 76
imp 18557 18581
imp 18582 76
imp 18583 725
imp 18584 76
imp 18585 76
imp 18552 18586
imp 18587 76
imp 18588 76
all 18589
imp 18590 76
imp 18591 76
all 18592
imp 18593 76
imp 18594 755
imp 18595 76
imp 18596 76
imp 296 18597
imp 18598 76
imp 18599 76
all 18600
imp 18601 76
imp 18602 76
all 18603
imp 18604 76
imp 1249 18605
all 18606
imp 18607 76
imp 5379 18608
imp 18609 76
imp 18610 76
imp 332 18611
imp 18612 76
imp 18613 76
all 18614
imp 18615 76
imp 18616 76
all 18617
imp 18618 76
= 1742 942
imp 18620 76
all 18621
imp 18622 76
imp 18623 161
= 10967 375
imp 18625 76
all 18626
imp 18627 76
= 16257 386
imp 1776 16273
imp 18630 76
imp 18631 76
imp 18629 18632
imp 18633 76
imp 18634 76
all 18635
imp 18636 76
imp 18637 76
all 18638
imp 18639 76
imp 18640 76
all 18641
imp 18642 76
imp 18643 76
all 18644
imp 18645 76
imp 18628 18646
imp 18647 76
imp 18624 18648
imp 18649 76
imp 18650 16305
imp 18651 76
imp 18652 76
all 18653
imp 18654 76
= 813 942
imp 18656 76
all 18657
imp 18658 76
imp 18659 161
= 10967 367
imp 18661 76
all 18662
imp 18663 76
= 16257 375
imp 860 16273
imp 18666 76
imp 18667 76
imp 18665 18668
imp 18669 76
imp 18670 76
all 18671
imp 18672 76
imp 18673 76
all 18674
imp 18675 76
imp 18676 76
all 18677
imp 18678 76
imp 18679 76
all 18680
imp 18681 76
imp 18664 18682
imp 18683 76
imp 18660 18684
imp 18685 76
imp 18686 725
imp 18687 76
imp 18688 76
imp 18655 18689
imp 18690 76
imp 18691 76
all 18692
imp 18693 76
imp 18694 76
all 18695
imp 18696 76
imp 18697 5723
imp 18698 76
imp 18699 76
imp 18619 18700
imp 18701 76
imp 18702 76
all 18703
imp 18704 76
imp 18705 76
all 18706
imp 18707 76
= 432 353
imp 18709 76
all 18710
imp 18711 76
+ 358 200
= 17 18713
imp 18714 76
all 18715
imp 18716 76
imp 18717 76
imp 18712 18718
imp 18719 76
imp 18720 18414
imp 18721 76
imp 18722 76
imp 332 18723
imp 18724 76
imp 18725 76
all 18726
imp 18727 76
imp 18728 76
all 18729
imp 18730 76
= 200 25
imp 18732 76
imp 18503 18733
imp 18734 76
imp 18735 76
imp 18731 18736
imp 18737 76
imp 18738 76
all 18739
imp 18740 76
spec 18706 5 4747
spec 18739 1 4747
= 200 325
imp 18744 76
all 18745
imp 18746 76
imp 18747 76
imp 323 18748
imp 18749 76
= 200 1607
imp 18751 76
all 18752
imp 18753 76
imp 18754 76
imp 1605 18755
imp 18756 76
= 498 289
imp 18758 76
all 18759
imp 18760 76
imp 18761 76
imp 287 18762
imp 18763 76
= 498 747
imp 18765 76
all 18766
imp 18767 76
imp 18768 76
imp 745 18769
imp 18770 76
imp 18771 76
imp 18008 18772
imp 18773 76
imp 18774 76
imp 18764 18775
imp 18776 76
imp 18777 76
all 18778
imp 18779 76
imp 18780 76
all 18781
imp 18782 76
imp 1618 18783
all 18784
imp 18785 76
imp 18757 18786
imp 18787 76
imp 18788 76
imp 18750 18789
imp 18790 76
imp 18791 76
all 18792
imp 18793 76
spec 18240 99 4747
* 316 99
s 18796
= 317 18797
imp 18798 76
all 18799
imp 18800 76
* 1 18797
+ 18802 0
= 114 18803
imp 18804 76
all 18805
imp 18806 76
imp 18807 76
imp 18801 18808
imp 18809 76
* 221 506
s 18811
= 147 18812
imp 18813 76
all 18814
imp 18815 76
* 1 18812
+ 18817 17
= 587 18818
imp 18819 76
all 18820
imp 18821 76
imp 18822 76
imp 18816 18823
imp 18824 76
* 739 506
s 18826
= 738 18827
imp 18828 76
all 18829
imp 18830 76
* 1 18827
+ 18832 18
= 587 18833
imp 18834 76
all 18835
imp 18836 76
imp 18837 76
imp 18831 18838
imp 18839 76
imp 18840 76
imp 2408 18841
imp 18842 76
imp 18843 76
imp 18825 18844
imp 18845 76
imp 18846 76
all 18847
imp 18848 76
imp 18849 76
all 18850
imp 18851 76
imp 1424 18852
all 18853
imp 18854 76
imp 18312 18855
imp 18856 76
imp 18857 76
imp 18810 18858
imp 18859 76
spec 18792 17 4747
mp 18810 4747 4747
mp 18312 4747 4747
= 7 1599
imp 18864 76
all 18865
imp 18866 76
= 7 2018
imp 18868 76
all 18869
imp 18870 76
* 221 587
s 18872
= 147 18873
imp 18874 76
all 18875
imp 18876 76
* 1 18873
+ 18878 17
= 498 18879
imp 18880 76
all 18881
imp 18882 76
imp 18883 76
imp 18877 18884
imp 18885 76
* 739 587
s 18887
= 738 18888
imp 18889 76
all 18890
imp 18891 76
* 1 18888
+ 18893 18
= 498 18894
imp 18895 76
all 18896
imp 18897 76
imp 18898 76
imp 18892 18899
imp 18900 76
imp 18901 76
imp 18008 18902
imp 18903 76
imp 18904 76
imp 18886 18905
imp 18906 76
imp 18907 76
all 18908
imp 18909 76
imp 18910 76
all 18911
imp 18912 76
imp 18871 18913
spec 18914 1 4747
= 593 1599
imp 18916 76
all 18917
imp 18918 76
= 10505 5
imp 18920 76
all 18921
imp 18922 76
imp 18923 182
imp 502 18924
= 333 17
imp 18926 76
all 18927
imp 18928 76
= 333 5
imp 18930 76
all 18931
imp 18932 76
imp 95 18933
imp 18929 18934
all 18935
spec 112 163 4747
spec 18936 506 18937
spec 18925 507 18938
mp 1424 18939 4747
spec 89 506 4747
mp 18919 18940 18941
mp 18867 18915 18942
intro 18943
gen 18944
mp 18854 18863 18945
intro 18946
mp 18857 18862 18947
intro 18948
mp 18860 18861 18949
intro 18950
mp 18794 18795 18951
intro 18952
mp 18242 4747 18953
mp 18284 4747 4747
= 432 18315
imp 18956 76
all 18957
imp 18958 76
+ 18320 200
= 114 18960
imp 18961 76
all 18962
imp 18963 76
imp 18964 76
imp 18959 18965
imp 18966 76
s 1599
* 18968 114
s 18969
= 2495 18970
imp 18971 76
all 18972
imp 18973 76
* 1 18970
+ 18975 506
= 200 18976
imp 18977 76
all 18978
imp 18979 76
imp 18980 76
imp 18974 18981
imp 18982 76
= 7 18970
imp 18984 76
all 18985
imp 18986 76
+ 18975 5
= 200 18988
imp 18989 76
all 18990
imp 18991 76
imp 18992 76
imp 18987 18993
imp 18994 76
= 200 1
imp 18995 18996
imp 18983 18997
* 3554 200
s 18999
= 147 19000
imp 19001 76
all 19002
imp 19003 76
* 1 19000
+ 19005 17
= 506 19006
imp 19007 76
all 19008
imp 19009 76
imp 19010 76
imp 19004 19011
imp 19012 76
= 7 19000
imp 19014 76
all 19015
imp 19016 76
+ 19005 5
= 506 19018
imp 19019 76
all 19020
imp 19021 76
imp 19022 76
imp 19017 19023
imp 19024 76
imp 19025 91
imp 19013 19026
all 19027
= 7 18812
imp 19029 76
all 19030
imp 19031 76
+ 18817 5
= 587 19033
imp 19034 76
all 19035
imp 19036 76
imp 19037 76
imp 19032 19038
imp 19039 76
imp 19040 91
imp 18825 19041
all 19042
all 19043
= 498 301
imp 19045 76
all 19046
imp 19047 76
imp 19048 76
imp 300 19049
imp 19050 76
imp 19051 91
imp 18764 19052
all 19053
all 19054
all 19055
spec 314 99 4747
spec 19056 17 19057
spec 19044 201 19058
spec 19028 114 19059
spec 18998 8 19060
mp 18967 19061 4747
mp 18328 19062 4747
mp 18285 18955 19063
intro 19064
mp 18288 18954 19065
intro 19066
mp 18291 18743 19067
intro 19068
mp 18741 18742 19069
intro 19070
intro 19071
mp 18328 4747 4747
intro 19073
intro 19074
mp 18330 4747 19075
intro 19076
dne 19077
mp 18328 19072 19078
intro 19079
intro 18955
intro 19081
mp 18330 4747 19082
intro 19083
dne 19084
mp 18284 19080 19085
intro 19086
mp 18331 4747 4747
intro 19088
intro 19089
mp 18333 4747 19090
intro 19091
dne 19092
mp 18331 19087 19093
intro 19094
intro 18863
intro 19096
mp 18333 4747 19097
intro 19098
dne 19099
mp 18312 19095 19100
intro 19101
mp 18334 19102 4747
mp 18708 4747 19103
intro 19104
gen 19105
mp 18336 4747 19106
intro 19107
dne 19108
mp 18516 4747 19109
intro 19110
gen 19111
mp 18339 18346 19112
intro 19113
dne 19114
intro 19115
mp 2264 4747 4747
intro 19117
intro 19118
mp 2266 4747 19119
intro 19120
dne 19121
mp 2264 19116 19122
intro 19123
mp 1226 4747 4747
intro 19125
intro 19126
mp 2266 4747 19127
intro 19128
dne 19129
mp 1226 19124 19130
intro 19131
mp 2267 4747 4747
intro 19133
intro 19134
mp 2269 4747 19135
intro 19136
dne 19137
mp 2267 19132 19138
intro 19139
mp 332 4747 4747
intro 19141
intro 19142
mp 2269 4747 19143
intro 19144
dne 19145
mp 332 19140 19146
intro 19147
mp 2270 19148 4747
mp 18297 4747 19149
intro 19150
gen 19151
mp 2272 4747 19152
intro 19153
dne 19154
mp 18175 4747 19155
intro 19156
gen 19157
mp 2275 4747 19158
intro 19159
dne 19160
intro 19161
gen 19162
gen 19163
gen 19164
gen 19165
mp 2577 17954 19166
intro 19167
imp 2337 1826
imp 19169 76
imp 19170 76
all 19171
imp 19172 76
imp 19173 76
all 19174
imp 19175 76
imp 19176 755
imp 19177 76
imp 19178 76
imp 296 19179
imp 19180 76
imp 19181 76
all 19182
imp 19183 76
imp 19184 76
all 19185
imp 19186 76
imp 1618 19187
all 19188
imp 19189 76
imp 17966 19190
imp 19191 76
imp 19192 76
imp 332 19193
imp 19194 76
imp 19195 76
all 19196
imp 19197 76
imp 19198 76
all 19199
imp 19200 76
= 2434 498
imp 19202 76
all 19203
imp 19204 76
imp 19205 161
= 10505 350
imp 19207 76
all 19208
imp 19209 76
= 18043 584
imp 2468 18059
imp 19212 76
imp 19213 76
imp 19211 19214
imp 19215 76
imp 19216 76
all 19217
imp 19218 76
imp 19219 76
all 19220
imp 19221 76
imp 19222 76
all 19223
imp 19224 76
imp 19225 76
all 19226
imp 19227 76
imp 19210 19228
imp 19229 76
imp 19206 19230
imp 19231 76
imp 19232 18091
imp 19233 76
imp 19234 76
all 19235
imp 19236 76
* 1599 350
s 19238
= 7 19239
imp 19240 76
all 19241
imp 19242 76
* 1 19239
+ 19244 5
= 367 19245
imp 19246 76
all 19247
imp 19248 76
imp 19249 76
imp 19243 19250
imp 19251 76
imp 19252 725
imp 19253 76
imp 19254 76
imp 19237 19255
imp 19256 76
imp 19257 76
all 19258
imp 19259 76
imp 19260 76
all 19261
imp 19262 76
imp 19263 18164
imp 19264 76
imp 19265 76
imp 19201 19266
imp 19267 76
imp 19268 76
all 19269
imp 19270 76
imp 19271 76
all 19272
imp 19273 76
imp 3043 4354
all 19275
imp 19276 76
imp 3416 19277
imp 19278 76
imp 19279 76
imp 332 19280
imp 19281 76
imp 19282 76
all 19283
imp 19284 76
imp 19285 76
all 19286
imp 19287 76
= 813 350
imp 19289 76
all 19290
imp 19291 76
imp 19292 161
= 1071 367
imp 19294 76
all 19295
imp 19296 76
= 1076 375
imp 860 1149
imp 19299 76
imp 19300 76
imp 19298 19301
imp 19302 76
imp 19303 76
all 19304
imp 19305 76
imp 19306 76
all 19307
imp 19308 76
imp 19309 76
all 19310
imp 19311 76
imp 19312 76
all 19313
imp 19314 76
imp 19297 19315
imp 19316 76
imp 19293 19317
imp 19318 76
imp 19319 2868
imp 19320 76
imp 19321 76
all 19322
imp 19323 76
* 2018 367
s 19325
= 7 19326
imp 19327 76
all 19328
imp 19329 76
* 1 19326
+ 19331 5
= 942 19332
imp 19333 76
all 19334
imp 19335 76
imp 19336 76
imp 19330 19337
imp 19338 76
imp 19339 725
imp 19340 76
imp 19341 76
imp 19324 19342
imp 19343 76
imp 19344 76
all 19345
imp 19346 76
imp 19347 76
all 19348
imp 19349 76
imp 19350 18286
imp 19351 76
imp 19352 76
imp 19288 19353
imp 19354 76
imp 19355 76
all 19356
imp 19357 76
imp 19358 76
all 19359
imp 19360 76
imp 19350 18329
imp 19362 76
imp 19363 76
imp 18312 19364
imp 19365 76
imp 19366 76
all 19367
imp 19368 76
imp 19369 76
all 19370
spec 1917 99 4747
mp 18343 19372 18345
imp 371 3435
all 19374
imp 19375 76
imp 18358 19376
imp 19377 76
imp 19378 76
imp 332 19379
imp 19380 76
imp 19381 76
all 19382
imp 19383 76
imp 19384 76
all 19385
imp 19386 76
= 994 367
imp 19388 76
all 19389
imp 19390 76
imp 19391 161
= 2186 942
imp 19393 76
all 19394
imp 19395 76
= 2191 861
imp 1039 2219
imp 19398 76
imp 19399 76
imp 19397 19400
imp 19401 76
imp 19402 76
all 19403
imp 19404 76
imp 19405 76
all 19406
imp 19407 76
imp 19408 76
all 19409
imp 19410 76
imp 19411 76
all 19412
imp 19413 76
imp 19396 19414
imp 19415 76
imp 19392 19416
imp 19417 76
imp 19418 16001
imp 19419 76
imp 19420 76
all 19421
imp 19422 76
* 351 942
s 19424
= 7 19425
imp 19426 76
all 19427
imp 19428 76
* 1 19425
+ 19430 5
= 584 19431
imp 19432 76
all 19433
imp 19434 76
imp 19435 76
imp 19429 19436
imp 19437 76
imp 19438 725
imp 19439 76
imp 19440 76
imp 19423 19441
imp 19442 76
imp 19443 76
all 19444
imp 19445 76
imp 19446 76
all 19447
imp 19448 76
imp 19449 18505
imp 19450 76
imp 19451 76
imp 19387 19452
imp 19453 76
imp 19454 76
all 19455
imp 19456 76
imp 19457 76
all 19458
imp 19459 76
imp 5282 1350
imp 19461 76
imp 19462 76
all 19463
imp 19464 76
imp 19465 76
all 19466
imp 19467 76
imp 19468 755
imp 19469 76
imp 19470 76
imp 296 19471
imp 19472 76
imp 19473 76
all 19474
imp 19475 76
imp 19476 76
all 19477
imp 19478 76
imp 1249 19479
all 19480
imp 19481 76
imp 5379 19482
imp 19483 76
imp 19484 76
imp 332 19485
imp 19486 76
imp 19487 76
all 19488
imp 19489 76
imp 19490 76
all 19491
imp 19492 76
= 586 942
imp 19494 76
all 19495
imp 19496 76
imp 19497 161
= 10967 584
imp 19499 76
all 19500
imp 19501 76
= 16257 599
imp 635 16273
imp 19504 76
imp 19505 76
imp 19503 19506
imp 19507 76
imp 19508 76
all 19509
imp 19510 76
imp 19511 76
all 19512
imp 19513 76
imp 19514 76
all 19515
imp 19516 76
imp 19517 76
all 19518
imp 19519 76
imp 19502 19520
imp 19521 76
imp 19498 19522
imp 19523 76
imp 19524 16305
imp 19525 76
imp 19526 76
all 19527
imp 19528 76
* 812 584
s 19530
= 7 19531
imp 19532 76
all 19533
imp 19534 76
* 1 19531
+ 19536 5
= 375 19537
imp 19538 76
all 19539
imp 19540 76
imp 19541 76
imp 19535 19542
imp 19543 76
imp 19544 725
imp 19545 76
imp 19546 76
imp 19529 19547
imp 19548 76
imp 19549 76
all 19550
imp 19551 76
imp 19552 76
all 19553
imp 19554 76
imp 19555 5723
imp 19556 76
imp 19557 76
imp 19493 19558
imp 19559 76
imp 19560 76
all 19561
imp 19562 76
imp 19563 76
all 19564
imp 19565 76
imp 18720 19376
imp 19567 76
imp 19568 76
imp 332 19569
imp 19570 76
imp 19571 76
all 19572
imp 19573 76
imp 19574 76
all 19575
imp 19576 76
imp 19449 18733
imp 19578 76
imp 19579 76
imp 19577 19580
imp 19581 76
imp 19582 76
all 19583
imp 19584 76
spec 19564 5 4747
spec 19583 1 4747
imp 19176 18772
imp 19588 76
imp 19589 76
imp 18764 19590
imp 19591 76
imp 19592 76
all 19593
imp 19594 76
imp 19595 76
all 19596
imp 19597 76
imp 1618 19598
all 19599
imp 19600 76
imp 18757 19601
imp 19602 76
imp 19603 76
imp 18750 19604
imp 19605 76
imp 19606 76
all 19607
imp 19608 76
spec 19286 99 4747
imp 1992 18841
imp 19611 76
imp 19612 76
imp 18825 19613
imp 19614 76
imp 19615 76
all 19616
imp 19617 76
imp 19618 76
all 19619
imp 19620 76
imp 1424 19621
all 19622
imp 19623 76
imp 18312 19624
imp 19625 76
imp 19626 76
imp 18810 19627
imp 19628 76
spec 19607 17 4747
imp 19176 18902
imp 19631 76
imp 19632 76
imp 18886 19633
imp 19634 76
imp 19635 76
all 19636
imp 19637 76
imp 19638 76
all 19639
imp 19640 76
imp 18871 19641
spec 19642 1 4747
mp 18867 19643 18942
intro 19644
gen 19645
mp 19623 18863 19646
intro 19647
mp 19626 18862 19648
intro 19649
mp 19629 19630 19650
intro 19651
mp 19609 19610 19652
intro 19653
mp 19288 4747 19654
mp 19350 4747 4747
mp 18285 19656 19063
intro 19657
mp 19352 19655 19658
intro 19659
mp 19355 19587 19660
intro 19661
mp 19585 19586 19662
intro 19663
intro 19664
mp 19362 4747 19075
intro 19666
dne 19667
mp 18328 19665 19668
intro 19669
intro 19656
intro 19671
mp 19362 4747 19672
intro 19673
dne 19674
mp 19350 19670 19675
intro 19676
mp 19363 4747 4747
intro 19678
intro 19679
mp 19365 4747 19680
intro 19681
dne 19682
mp 19363 19677 19683
intro 19684
mp 19365 4747 19097
intro 19686
dne 19687
mp 18312 19685 19688
intro 19689
mp 19366 19690 4747
mp 19566 4747 19691
intro 19692
gen 19693
mp 19368 4747 19694
intro 19695
dne 19696
mp 19460 4747 19697
intro 19698
gen 19699
mp 19371 19373 19700
intro 19701
dne 19702
intro 19703
mp 1918 4747 4747
intro 19705
intro 19706
mp 1920 4747 19707
intro 19708
dne 19709
mp 1918 19704 19710
intro 19711
mp 1920 4747 19127
intro 19713
dne 19714
mp 1226 19712 19715
intro 19716
mp 1921 4747 4747
intro 19718
intro 19719
mp 1923 4747 19720
intro 19721
dne 19722
mp 1921 19717 19723
intro 19724
mp 1923 4747 19143
intro 19726
dne 19727
mp 332 19725 19728
intro 19729
mp 1924 19730 4747
mp 19361 4747 19731
intro 19732
gen 19733
mp 1926 4747 19734
intro 19735
dne 19736
mp 19274 4747 19737
intro 19738
gen 19739
mp 1929 4747 19740
intro 19741
dne 19742
intro 19743
gen 19744
gen 19745
gen 19746
gen 19747
gen 19748
mp 2144 19168 19749
intro 19750
imp 6009 4185
all 19752
imp 19753 76
imp 6005 19754
imp 19755 76
imp 19756 76
imp 332 19757
imp 19758 76
imp 19759 76
all 19760
imp 19761 76
imp 19762 76
all 19763
imp 19764 76
imp 19765 755
imp 19766 76
imp 19767 76
imp 296 19768
imp 19769 76
imp 19770 76
all 19771
imp 19772 76
imp 19773 76
all 19774
imp 19775 76
imp 1618 19776
all 19777
imp 19778 76
imp 17966 19779
imp 19780 76
imp 19781 76
imp 332 19782
imp 19783 76
imp 19784 76
all 19785
imp 19786 76
imp 19787 76
all 19788
imp 19789 76
= 2277 587
imp 19791 76
all 19792
imp 19793 76
imp 19794 161
= 593 861
imp 19796 76
all 19797
imp 19798 76
= 598 714
imp 2311 673
imp 19801 76
imp 19802 76
imp 19800 19803
imp 19804 76
imp 19805 76
all 19806
imp 19807 76
imp 19808 76
all 19809
imp 19810 76
imp 19811 76
all 19812
imp 19813 76
imp 19814 76
all 19815
imp 19816 76
imp 19799 19817
imp 19818 76
imp 19795 19819
imp 19820 76
imp 19821 696
imp 19822 76
imp 19823 76
imp 8443 19824
imp 19825 76
imp 19826 76
all 19827
imp 19828 76
imp 19829 76
all 19830
imp 19831 76
imp 19832 4335
imp 19833 76
imp 19834 76
all 19835
imp 19836 76
imp 19837 76
all 19838
imp 19839 76
imp 19840 755
imp 19841 76
imp 19842 76
imp 296 19843
imp 19844 76
imp 19845 76
all 19846
imp 19847 76
imp 19848 76
all 19849
imp 19850 76
imp 3043 19851
all 19852
imp 19853 76
imp 3461 19854
imp 19855 76
imp 19856 76
imp 332 19857
imp 19858 76
imp 19859 76
all 19860
imp 19861 76
imp 19862 76
all 19863
imp 19864 76
imp 19865 18164
imp 19866 76
imp 19867 76
imp 19790 19868
imp 19869 76
imp 19870 76
all 19871
imp 19872 76
imp 19873 76
all 19874
imp 19875 76
imp 3978 3266
all 19877
imp 19878 76
imp 3974 19879
imp 19880 76
imp 19881 76
imp 332 19882
imp 19883 76
imp 19884 76
all 19885
imp 19886 76
imp 19887 76
all 19888
imp 19889 76
imp 19890 755
imp 19891 76
imp 19892 76
imp 296 19893
imp 19894 76
imp 19895 76
all 19896
imp 19897 76
imp 19898 76
all 19899
imp 19900 76
imp 3043 19901
all 19902
imp 19903 76
imp 3416 19904
imp 19905 76
imp 19906 76
imp 332 19907
imp 19908 76
imp 19909 76
all 19910
imp 19911 76
imp 19912 76
all 19913
imp 19914 76
imp 371 3828
all 19916
imp 19917 76
imp 366 19918
imp 19919 76
imp 19920 76
imp 332 19921
imp 19922 76
imp 19923 76
all 19924
imp 19925 76
imp 19926 76
all 19927
imp 19928 76
imp 19929 18286
imp 19930 76
imp 19931 76
imp 19915 19932
imp 19933 76
imp 19934 76
all 19935
imp 19936 76
imp 19937 76
all 19938
imp 19939 76
imp 19929 18329
imp 19941 76
imp 19942 76
imp 18312 19943
imp 19944 76
imp 19945 76
all 19946
imp 19947 76
imp 19948 76
all 19949
spec 1395 99 4747
mp 18343 19951 18345
imp 3059 4795
all 19953
imp 19954 76
imp 3055 19955
imp 19956 76
imp 19957 76
imp 332 19958
imp 19959 76
imp 19960 76
all 19961
imp 19962 76
imp 19963 76
all 19964
imp 19965 76
imp 19966 755
imp 19967 76
imp 19968 76
imp 296 19969
imp 19970 76
imp 19971 76
all 19972
imp 19973 76
imp 19974 76
all 19975
imp 19976 76
imp 371 19977
all 19978
imp 19979 76
imp 18358 19980
imp 19981 76
imp 19982 76
imp 332 19983
imp 19984 76
imp 19985 76
all 19986
imp 19987 76
imp 19988 76
all 19989
imp 19990 76
imp 9243 15873
imp 19992 76
imp 19993 76
all 19994
imp 19995 76
imp 19996 76
all 19997
imp 19998 76
imp 19999 1350
imp 20000 76
imp 20001 76
all 20002
imp 20003 76
imp 20004 76
all 20005
imp 20006 76
imp 20007 755
imp 20008 76
imp 20009 76
imp 296 20010
imp 20011 76
imp 20012 76
all 20013
imp 20014 76
imp 20015 76
all 20016
imp 20017 76
imp 1249 20018
all 20019
imp 20020 76
imp 1245 20021
imp 20022 76
imp 20023 76
imp 332 20024
imp 20025 76
imp 20026 76
all 20027
imp 20028 76
imp 20029 76
all 20030
imp 20031 76
imp 20032 18505
imp 20033 76
imp 20034 76
imp 19991 20035
imp 20036 76
imp 20037 76
all 20038
imp 20039 76
imp 20040 76
all 20041
imp 20042 76
imp 5769 7389
all 20044
imp 20045 76
imp 5765 20046
imp 20047 76
imp 20048 76
imp 332 20049
imp 20050 76
imp 20051 76
all 20052
imp 20053 76
imp 20054 76
all 20055
imp 20056 76
imp 20057 755
imp 20058 76
imp 20059 76
imp 296 20060
imp 20061 76
imp 20062 76
all 20063
imp 20064 76
imp 20065 76
all 20066
imp 20067 76
imp 1249 20068
all 20069
imp 20070 76
imp 5379 20071
imp 20072 76
imp 20073 76
imp 332 20074
imp 20075 76
imp 20076 76
all 20077
imp 20078 76
imp 20079 76
all 20080
imp 20081 76
= 333 1086
imp 20083 76
all 20084
imp 20085 76
+ 1091 99
= 17 20087
imp 20088 76
all 20089
imp 20090 76
imp 20091 76
imp 20086 20092
imp 20093 76
imp 5688 3371
imp 20095 76
imp 20096 76
all 20097
imp 20098 76
imp 20099 76
all 20100
imp 20101 76
imp 20102 755
imp 20103 76
imp 20104 76
imp 296 20105
imp 20106 76
imp 20107 76
all 20108
imp 20109 76
imp 20110 76
all 20111
imp 20112 76
imp 2594 20113
all 20114
imp 20115 76
imp 20094 20116
imp 20117 76
imp 20118 76
imp 332 20119
imp 20120 76
imp 20121 76
all 20122
imp 20123 76
imp 20124 76
all 20125
imp 20126 76
imp 20127 5723
imp 20128 76
imp 20129 76
imp 20082 20130
imp 20131 76
imp 20132 76
all 20133
imp 20134 76
imp 20135 76
all 20136
imp 20137 76
imp 18720 19980
imp 20139 76
imp 20140 76
imp 332 20141
imp 20142 76
imp 20143 76
all 20144
imp 20145 76
imp 20146 76
all 20147
imp 20148 76
imp 20032 18733
imp 20150 76
imp 20151 76
imp 20149 20152
imp 20153 76
imp 20154 76
all 20155
imp 20156 76
spec 20136 5 4747
spec 20155 1 4747
imp 19765 18772
imp 20160 76
imp 20161 76
imp 18764 20162
imp 20163 76
imp 20164 76
all 20165
imp 20166 76
imp 20167 76
all 20168
imp 20169 76
imp 1618 20170
all 20171
imp 20172 76
imp 18757 20173
imp 20174 76
imp 20175 76
imp 18750 20176
imp 20177 76
imp 20178 76
all 20179
imp 20180 76
spec 19913 99 4747
imp 1573 18841
imp 20183 76
imp 20184 76
imp 18825 20185
imp 20186 76
imp 20187 76
all 20188
imp 20189 76
imp 20190 76
all 20191
imp 20192 76
imp 1424 20193
all 20194
imp 20195 76
imp 18312 20196
imp 20197 76
imp 20198 76
imp 18810 20199
imp 20200 76
spec 20179 17 4747
imp 19765 18902
imp 20203 76
imp 20204 76
imp 18886 20205
imp 20206 76
imp 20207 76
all 20208
imp 20209 76
imp 20210 76
all 20211
imp 20212 76
imp 18871 20213
spec 20214 1 4747
mp 18867 20215 18942
intro 20216
gen 20217
mp 20195 18863 20218
intro 20219
mp 20198 18862 20220
intro 20221
mp 20201 20202 20222
intro 20223
mp 20181 20182 20224
intro 20225
mp 19915 4747 20226
mp 19929 4747 4747
mp 18285 20228 19063
intro 20229
mp 19931 20227 20230
intro 20231
mp 19934 20159 20232
intro 20233
mp 20157 20158 20234
intro 20235
intro 20236
mp 19941 4747 19075
intro 20238
dne 20239
mp 18328 20237 20240
intro 20241
intro 20228
intro 20243
mp 19941 4747 20244
intro 20245
dne 20246
mp 19929 20242 20247
intro 20248
mp 19942 4747 4747
intro 20250
intro 20251
mp 19944 4747 20252
intro 20253
dne 20254
mp 19942 20249 20255
intro 20256
mp 19944 4747 19097
intro 20258
dne 20259
mp 18312 20257 20260
intro 20261
mp 19945 20262 4747
mp 20138 4747 20263
intro 20264
gen 20265
mp 19947 4747 20266
intro 20267
dne 20268
mp 20043 4747 20269
intro 20270
gen 20271
mp 19950 19952 20272
intro 20273
dne 20274
intro 20275
mp 1396 4747 4747
intro 20277
intro 20278
mp 1398 4747 20279
intro 20280
dne 20281
mp 1396 20276 20282
intro 20283
mp 1398 4747 19127
intro 20285
dne 20286
mp 1226 20284 20287
intro 20288
mp 1399 4747 4747
intro 20290
intro 20291
mp 1401 4747 20292
intro 20293
dne 20294
mp 1399 20289 20295
intro 20296
mp 1401 4747 19143
intro 20298
dne 20299
mp 332 20297 20300
intro 20301
mp 1402 20302 4747
mp 19940 4747 20303
intro 20304
gen 20305
mp 1404 4747 20306
intro 20307
dne 20308
mp 19876 4747 20309
intro 20310
gen 20311
mp 1407 4747 20312
intro 20313
dne 20314
intro 20315
gen 20316
gen 20317
gen 20318
gen 20319
gen 20320
gen 20321
mp 1879 19751 20322
intro 20323
= 5 0
* 316 17
s 20326
= 199 20327
imp 20328 76
all 20329
imp 20330 76
* 1 20327
+ 20332 114
= 99 20333
imp 20334 76
all 20335
imp 20336 76
imp 20337 76
imp 20331 20338
imp 20339 76
= 7 20327
imp 20341 76
all 20342
imp 20343 76
+ 20332 5
= 99 20345
imp 20346 76
all 20347
imp 20348 76
imp 20349 76
imp 20344 20350
imp 20351 76
= 99 1
imp 20352 20353
imp 20340 20354
= 147 18797
imp 20356 76
all 20357
imp 20358 76
+ 18802 17
= 114 20360
imp 20361 76
all 20362
imp 20363 76
imp 20364 76
imp 20359 20365
imp 20366 76
= 7 18797
imp 20368 76
all 20369
imp 20370 76
+ 18802 5
= 114 20372
imp 20373 76
all 20374
imp 20375 76
imp 20376 76
imp 20371 20377
imp 20378 76
imp 20379 91
imp 20367 20380
all 20381
= 506 289
imp 20383 76
all 20384
imp 20385 76
imp 20386 76
imp 287 20387
imp 20388 76
= 506 301
imp 20390 76
all 20391
imp 20392 76
imp 20393 76
imp 300 20394
imp 20395 76
imp 20396 91
imp 20389 20397
all 20398
all 20399
all 20400
spec 314 5 4747
spec 20401 1 20402
spec 312 0 20403
spec 20382 17 20404
spec 20355 0 20405
mp 345 20406 4747
mp 332 20407 4747
intro 20408
mp 1194 4747 4747
intro 20410
intro 20411
mp 1196 4747 20412
intro 20413
dne 20414
mp 1194 20409 20415
intro 20416
mp 345 4747 4747
intro 20418
intro 20419
mp 1196 4747 20420
intro 20421
dne 20422
mp 345 20417 20423
intro 20424
mp 1197 4747 4747
intro 20426
intro 20427
mp 1199 4747 20428
intro 20429
dne 20430
mp 1197 20425 20431
intro 20432
mp 1199 4747 19143
intro 20434
dne 20435
mp 332 20433 20436
intro 20437
mp 1200 20438 4747
mp 573 4747 20439
intro 20440
gen 20441
mp 1202 4747 20442
intro 20443
dne 20444
mp 20325 4747 20445
intro 20446
gen 20447
mp 1205 4747 20448
intro 20449
dne 20450
intro 20451
gen 20452
gen 20453
gen 20454
mp 1210 20324 20455
intro 20456
mp 975 4747 4747
intro 20458
intro 20459
mp 977 4747 20460
intro 20461
dne 20462
mp 975 20409 20463
intro 20464
mp 977 4747 20420
intro 20466
dne 20467
mp 345 20465 20468
intro 20469
mp 978 4747 4747
intro 20471
intro 20472
mp 980 4747 20473
intro 20474
dne 20475
mp 978 20470 20476
intro 20477
mp 980 4747 19143
intro 20479
dne 20480
mp 332 20478 20481
intro 20482
mp 981 20483 4747
mp 573 4747 20484
intro 20485
gen 20486
mp 983 4747 20487
intro 20488
dne 20489
mp 20325 4747 20490
intro 20491
gen 20492
mp 986 4747 20493
intro 20494
dne 20495
intro 20496
gen 20497
gen 20498
gen 20499
gen 20500
mp 992 20457 20501
intro 20502
mp 793 4747 4747
intro 20504
intro 20505
mp 795 4747 20506
intro 20507
dne 20508
mp 793 20409 20509
intro 20510
mp 795 4747 20420
intro 20512
dne 20513
mp 345 20511 20514
intro 20515
mp 796 4747 4747
intro 20517
intro 20518
mp 798 4747 20519
intro 20520
dne 20521
mp 796 20516 20522
intro 20523
mp 798 4747 19143
intro 20525
dne 20526
mp 332 20524 20527
intro 20528
mp 799 20529 4747
mp 573 4747 20530
intro 20531
gen 20532
mp 801 4747 20533
intro 20534
dne 20535
mp 20325 4747 20536
intro 20537
gen 20538
mp 804 4747 20539
intro 20540
dne 20541
intro 20542
gen 20543
gen 20544
gen 20545
gen 20546
gen 20547
mp 811 20503 20548
intro 20549
* 283 1
+ 20551 5
= 20552 200
imp 20553 76
all 20554
imp 20555 76
imp 20556 76
imp 300 20557
imp 20558 76
+ 20551 17
= 20560 200
imp 20561 76
all 20562
imp 20563 76
imp 20564 76
imp 287 20565
imp 20566 76
* 198 200
s 20568
= 333 20569
imp 20570 76
all 20571
imp 20572 76
* 20569 1
+ 20574 99
= 20575 506
imp 20576 76
all 20577
imp 20578 76
imp 20579 76
imp 20573 20580
imp 20581 76
= 7 20569
imp 20583 76
all 20584
imp 20585 76
+ 20574 5
= 20587 506
imp 20588 76
all 20589
imp 20590 76
imp 20591 76
imp 20586 20592
imp 20593 76
imp 20594 570
imp 20582 20595
* 201 506
s 20597
= 147 20598
imp 20599 76
all 20600
imp 20601 76
* 20598 1
+ 20603 17
= 20604 587
imp 20605 76
all 20606
imp 20607 76
imp 20608 76
imp 20602 20609
imp 20610 76
= 7 20598
imp 20612 76
all 20613
imp 20614 76
+ 20603 5
= 20616 587
imp 20617 76
all 20618
imp 20619 76
imp 20620 76
imp 20615 20621
imp 20622 76
imp 20623 91
imp 20611 20624
all 20625
= 227 498
imp 20627 76
all 20628
imp 20629 76
imp 20630 76
imp 225 20631
imp 20632 76
= 239 498
imp 20634 76
all 20635
imp 20636 76
imp 20637 76
imp 238 20638
imp 20639 76
imp 20640 91
imp 20633 20641
all 20642
all 20643
spec 251 114 4747
spec 20644 253 20645
spec 20626 5 20646
spec 20596 1 20647
* 1 20569
+ 20649 5
= 506 20650
imp 20651 76
all 20652
imp 20653 76
imp 20654 76
imp 20586 20655
imp 20656 76
imp 20657 20594
* 146 506
s 20659
= 7 20660
imp 20661 76
all 20662
imp 20663 76
* 1 20660
+ 20665 5
= 587 20666
imp 20667 76
all 20668
imp 20669 76
imp 20670 76
imp 20664 20671
imp 20672 76
* 20660 1
+ 20674 5
= 20675 587
imp 20676 76
all 20677
imp 20678 76
imp 20679 76
imp 20664 20680
imp 20681 76
imp 20673 20682
all 20683
= 498 260
imp 20685 76
all 20686
imp 20687 76
imp 20688 76
imp 258 20689
imp 20690 76
= 269 498
imp 20692 76
all 20693
imp 20694 76
imp 20695 76
imp 258 20696
imp 20697 76
imp 20691 20698
all 20699
all 20700
spec 280 114 4747
spec 20701 99 20702
spec 20684 17 20703
spec 20658 5 20704
mp 296 20705 4747
mp 20567 20648 20706
spec 20658 1 20704
mp 308 20708 4747
mp 20559 20707 20709
intro 20710
intro 20711
gen 20712
gen 20713
gen 20714
gen 20715
gen 20716
mp 315 20550 20717
intro 20718
mp 258 4747 4747
intro 20720
intro 20721
mp 266 4747 20722
intro 20723
dne 20724
mp 258 4747 20725
mp 264 4747 4747
intro 20727
intro 20728
mp 266 4747 20729
intro 20730
dne 20731
spec 20562 1 4747
* 283 5
+ 20734 17
= 20735 1
subst 4421 114 260 4747 4755
= 20735 42
= 20551 288
spec 59 254 4747
spec 20739 1 20740
refl 269
law 20742
subst 20738 268 259 20741 20743
subst 20736 260 114 20737 20744
mp 270 20733 20745
intro 20746
mp 20564 4747 20747
intro 20748
gen 20749
mp 263 20732 20750
intro 20751
dne 20752
mp 273 20726 20753
intro 20754
intro 20755
gen 20756
gen 20757
gen 20758
gen 20759
mp 281 20719 20760
intro 20761
imp 211 76
all 20763
= 99 17
+ 206 17
= 207 20766
= 11075 4758
= 114 99
imp 20768 20769
+ 1 200
= 20771 13
= 200 5
imp 20772 20773
all 20774
spec 46 99 4747
spec 20775 17 20776
spec 20770 206 20777
* 201 17
+ 20779 114
= 20780 1
= 506 1
* 201 1
+ 20783 99
+ 20779 99
= 20784 20785
= 8 99
imp 20787 76
all 20788
imp 20789 76
imp 20790 570
imp 108 20791
spec 189 5 4747
spec 20792 1 20793
= 333 201
imp 20795 76
all 20796
imp 20797 76
= 199 507
imp 20799 76
all 20800
imp 20801 76
* 201 5
+ 20803 99
= 20804 506
+ 20783 114
= 20806 506
imp 20807 174
imp 20805 20808
imp 20802 20809
= 432 1599
imp 20811 76
all 20812
imp 20813 76
+ 508 114
= 20815 587
* 507 1
+ 20817 200
= 20818 587
imp 20819 174
imp 20816 20820
imp 20814 20821
all 20822
= 2495 2018
imp 20824 76
all 20825
imp 20826 76
+ 1600 200
= 20828 498
* 1599 1
+ 20830 17
= 20831 498
imp 20832 174
imp 20829 20833
imp 20827 20834
all 20835
all 20836
= 199 351
imp 20838 76
all 20839
imp 20840 76
+ 3025 99
= 20842 350
* 2018 1
+ 20844 17
= 20845 350
imp 20846 174
imp 20843 20847
imp 20841 20848
all 20849
all 20850
all 20851
= 207 367
= 210 367
imp 20854 174
imp 20853 20855
imp 205 20856
all 20857
all 20858
all 20859
all 20860
spec 219 200 4747
spec 20861 114 20862
spec 20852 17 20863
spec 20837 99 20864
spec 20823 1 20865
spec 20810 5 20866
mp 20798 20867 4747
mp 211 20868 4747
mp 208 20869 4747
mp 95 20794 20870
= 432 507
imp 20872 76
all 20873
imp 20874 76
= 20780 506
= 20784 506
imp 20877 20790
imp 20876 20878
imp 20875 20879
+ 508 200
= 20881 587
+ 20817 114
= 20883 587
imp 20884 174
imp 20882 20885
imp 3546 20886
all 20887
= 2578 2018
imp 20889 76
all 20890
imp 20891 76
+ 1600 506
= 20893 498
imp 20894 20833
imp 20892 20895
all 20896
all 20897
spec 20852 99 20863
spec 20898 17 20899
spec 20888 5 20900
spec 20880 1 20901
mp 205 20902 4747
mp 208 20903 4747
mp 211 20904 4747
mp 174 20871 20905
subst 5089 5 1 20906 5192
subst 5196 1 5 20907 5323
refl 20766
law 20909
subst 20786 5 1 20908 20910
= 1 20804
refl 210
law 20913
subst 20912 210 200 4747 20914
subst 20782 210 20766 20911 20915
subst 20781 200 20766 20916 4747
mp 20767 20778 20917
mp 20765 4747 20918
intro 20919
gen 20920
mp 20764 4747 20921
intro 20922
dne 20923
mp 37 4747 20924
intro 20925
gen 20926
mp 230 4747 20927
intro 20928
dne 20929
intro 20930
mp 243 4747 4747
intro 20932
intro 20933
mp 245 4747 20934
intro 20935
dne 20936
mp 243 20931 20937
intro 20938
mp 238 4747 4747
intro 20940
intro 20941
mp 245 4747 20942
intro 20943
dne 20944
mp 238 20939 20945
intro 20946
mp 246 20947 4747
intro 20948
mp 231 4747 4747
intro 20950
intro 20951
mp 233 4747 20952
intro 20953
dne 20954
mp 231 20949 20955
intro 20956
mp 225 4747 4747
intro 20958
intro 20959
mp 233 4747 20960
intro 20961
dne 20962
mp 225 20957 20963
intro 20964
mp 234 20965 4747
intro 20966
intro 20967
gen 20968
gen 20969
gen 20970
gen 20971
mp 252 20762 20972
intro 20973
s 20780
+ 20975 1
= 20976 20780
imp 20977 76
all 20978
imp 20979 76
spec 159 207 4747
+ 20804 1
= 20982 20780
imp 20983 76
all 20984
imp 20985 76
= 20976 20804
imp 20987 76
all 20988
imp 20989 76
+ 18298 200
s 20991
+ 20992 1
* 507 17
+ 20994 114
= 20993 20995
imp 20996 76
all 20997
imp 20998 76
+ 20995 1
= 21000 5
imp 21001 76
all 21002
imp 21003 76
= 20993 5
imp 21005 76
all 21006
imp 21007 76
imp 21004 21008
imp 20999 21009
* 1599 114
+ 21011 506
s 21012
+ 21013 1
= 21014 17
imp 21015 76
all 21016
imp 21017 76
= 21014 5
imp 21019 76
all 21020
imp 21021 76
imp 95 21022
imp 21018 21023
all 21024
s 207
spec 112 21026 4747
spec 21025 210 21027
spec 21010 207 21028
+ 20779 201
+ 21030 1
= 21031 20804
imp 21032 76
all 21033
imp 21034 76
= 20976 21030
imp 21036 76
all 21037
imp 21038 76
+ 18298 507
= 20993 21040
imp 21041 76
all 21042
imp 21043 76
+ 21040 1
= 21045 5
imp 21046 76
all 21047
imp 21048 76
imp 21049 21008
imp 21044 21050
+ 206 198
spec 21025 21052 21027
spec 21051 210 21053
+ 20779 198
+ 21055 1
= 21056 21030
imp 21057 76
all 21058
imp 21059 76
= 20976 21055
imp 21061 76
all 21062
imp 21063 76
+ 18298 201
= 20993 21065
imp 21066 76
all 21067
imp 21068 76
+ 21065 1
= 21070 5
imp 21071 76
all 21072
imp 21073 76
imp 21074 21008
imp 21069 21075
+ 206 221
spec 21025 21077 21027
spec 21076 21052 21078
= 21026 21077
= 20975 1
imp 21081 21008
spec 97 21026 4747
spec 21082 21077 21083
= 1 21055
addS 206 99
law 21086
refl 21077
law 21088
subst 21085 21077 21026 21087 21089
mp 21080 21084 21090
mp 21064 21079 21091
+ 20779 1
= 21093 20779
imp 21094 76
all 21095
imp 21096 76
+ 18298 1
= 21098 18298
imp 21099 76
all 21100
imp 21101 76
= 432 5
imp 21103 76
all 21104
imp 21105 76
+ 18298 5
= 21070 21107
imp 21108 76
all 21109
imp 21110 76
imp 21106 21111
imp 21102 21112
+ 21011 1
= 21114 21011
imp 21115 76
all 21116
imp 21117 76
+ 21011 17
+ 21119 1
+ 21011 5
= 21120 21121
imp 21122 76
all 21123
imp 21124 76
imp 95 21125
imp 21118 21126
all 21127
* 2018 200
+ 21129 1
= 21130 99
imp 21131 76
all 21132
imp 21133 76
+ 21129 17
+ 21135 1
= 21136 122
imp 21137 76
all 21138
imp 21139 76
imp 95 21140
imp 21134 21141
all 21142
all 21143
spec 131 206 4747
spec 21144 206 21145
spec 21128 221 21146
spec 21113 198 21147
spec 79 206 4747
mp 21097 21148 21149
mp 205 21150 4747
mp 21060 21092 21151
mp 21039 21054 21152
+ 20803 1
= 21154 20804
imp 21155 76
all 21156
imp 21157 76
= 21031 20803
imp 21159 76
all 21160
imp 21161 76
= 21045 20994
imp 21163 76
all 21164
imp 21165 76
+ 20994 1
= 21167 5
imp 21168 76
all 21169
imp 21170 76
imp 21171 21049
imp 21166 21172
+ 21011 1599
+ 21174 1
= 21175 17
imp 21176 76
all 21177
imp 21178 76
= 21175 5
imp 21180 76
all 21181
imp 21182 76
imp 95 21183
imp 21179 21184
all 21185
spec 112 21052 4747
spec 21186 209 21187
spec 21173 210 21188
* 201 146
+ 21190 1
= 21191 20803
imp 21192 76
all 21193
imp 21194 76
= 21031 21190
imp 21196 76
all 21197
imp 21198 76
* 507 221
= 21045 21200
imp 21201 76
all 21202
imp 21203 76
+ 21200 1
= 21205 5
imp 21206 76
all 21207
imp 21208 76
imp 21209 21049
imp 21204 21210
* 198 6
spec 21186 21212 21187
spec 21211 209 21213
= 21052 21212
= 21030 1
imp 21216 21049
spec 97 21052 4747
spec 21217 21212 21218
= 1 21190
mulS 198 5
law 21221
refl 21212
law 21223
subst 21220 21212 21052 21222 21224
mp 21215 21219 21225
mp 21199 21214 21226
= 432 201
imp 21228 76
all 21229
imp 21230 76
= 2495 507
imp 21232 76
all 21233
imp 21234 76
= 21205 508
imp 21236 76
all 21237
imp 21238 76
imp 18933 21239
imp 21235 21240
= 2578 1599
imp 21242 76
all 21243
imp 21244 76
* 1599 17
+ 21246 1
= 21247 1600
imp 21248 76
all 21249
imp 21250 76
imp 95 21251
imp 21245 21252
all 21253
= 2019 99
imp 21255 76
all 21256
imp 21257 76
* 2018 17
+ 21259 1
= 21260 135
imp 21261 76
all 21262
imp 21263 76
imp 95 21264
imp 21258 21265
all 21266
all 21267
spec 144 198 4747
spec 21268 198 21269
spec 21254 6 21270
spec 21241 1 21271
spec 79 198 4747
mp 21231 21272 21273
mp 182 21274 4747
mp 21195 21227 21275
mp 21162 21189 21276
= 210 210
spec 21156 17 4747
mp 21278 21279 20914
intro 21280
mp 21158 21277 21281
mp 21035 21153 21282
mp 20990 21029 21283
= 210 207
= 20804 1
imp 21286 21004
spec 97 210 4747
spec 21287 207 21288
= 1 20780
refl 207
law 21291
subst 21290 207 200 4747 21292
subst 21286 200 207 21293 4747
mp 21285 21289 21294
mp 20986 21284 21295
mp 20980 20981 21296
intro 21297
imp 174 76
spec 196 1 4747
spec 195 5 21300
mp 21299 21301 4747
mp 182 21298 21302
intro 21303
dne 21304
intro 21305
intro 21306
intro 21307
gen 21308
gen 21309
gen 21310
gen 21311
gen 21312
gen 21313
mp 220 20974 21314
intro 21315
imp 5196 76
spec 185 1 4747
spec 184 5 21318
imp 108 76
imp 21320 20790
spec 176 5 4747
spec 21321 1 21322
mp 170 21323 4747
mp 174 21319 21324
imp 570 108
spec 97 5 4747
spec 21326 1 21327
subst 5196 1 5 4747 5323
mp 91 21328 21329
mp 95 4747 21330
intro 21331
mp 21317 21325 21332
intro 21333
gen 21334
gen 21335
mp 197 21316 21336
intro 21337
= 147 17
imp 21339 76
all 21340
imp 21341 76
spec 159 5 4747
= 199 17
imp 21344 76
all 21345
imp 21346 76
= 199 5
imp 21348 76
all 21349
imp 21350 76
imp 95 21351
imp 21347 21352
all 21353
spec 112 6 4747
spec 21354 1 21355
spec 18935 5 21356
imp 570 76
imp 21358 18933
imp 108 21359
spec 185 5 4747
spec 21360 1 21361
mp 95 21362 4747
mp 178 21363 4747
mp 182 21357 21364
mp 174 21365 4747
mp 21342 21343 21366
intro 21367
dne 21368
intro 21369
intro 21370
gen 21371
gen 21372
mp 190 21338 21373
intro 21374
spec 168 1 4747
mp 162 21376 4747
= 199 99
imp 21378 76
all 21379
imp 21380 76
spec 21379 1 4747
+ 198 5
= 21383 1
= 1 120
refl 122
law 21386
subst 21385 122 17 4747 21387
subst 4981 17 122 21388 5084
= 21383 115
subst 5089 5 163 4747 5192
+ 316 4758
+ 99 163
+ 114 6
= 1 21394
= 21394 1
+ 99 317
+ 316 5
+ 114 21398
= 21399 1
+ 316 100
+ 316 3008
= 21402 317
spec 11076 1 11077
refl 21401
law 21405
subst 21403 100 4758 21404 21406
+ 114 317
+ 316 115
= 21408 21409
spec 10943 316 10944
spec 21410 1 21411
subst 21400 21401 21392 21407 21412
= 21394 115
= 6 1
+ 1 316
spec 15 1 4747
spec 14 316 21417
+ 5 316
= 1 21419
= 21419 1
+ 1 0
s 21422
+ 5 0
s 21424
= 21425 163
add0 1
law 21427
refl 21423
law 21429
subst 21426 21422 1 21428 21430
addS 1 0
law 21432
subst 21421 21423 163 21431 21433
refl 21416
law 21435
subst 21420 21416 163 21434 21436
subst 21415 21416 317 21418 21437
refl 21393
law 21439
subst 21414 163 317 21438 21440
subst 21396 21397 21392 21413 21441
subst 21395 21393 21392 21442 21440
+ 2937 1
+ 316 114
+ 21445 5
= 21446 1
+ 21445 1
= 21448 21409
+ 21398 1
+ 316 8
= 21450 21451
all 21452
spec 23 316 4747
spec 21453 99 21454
spec 21449 1 21455
subst 21447 21401 21392 21407 21456
= 21383 13
= 198 1
+ 99 316
spec 11076 316 11077
+ 114 316
= 1 21462
= 21462 1
+ 99 0
s 21465
+ 114 0
s 21467
= 21468 163
add0 99
law 21470
refl 21466
law 21472
subst 21469 21465 99 21471 21473
addS 99 0
law 21475
subst 21464 21466 221 21474 21476
refl 21460
law 21478
subst 21463 21460 221 21477 21479
subst 21459 21460 2937 21461 21480
refl 333
law 21482
subst 21458 221 2937 21481 21483
subst 21384 21444 21392 21457 21484
subst 21384 21392 21393 21443 21485
subst 21390 163 5 21391 21486
subst 21384 122 17 21389 21487
mp 18926 21382 21488
intro 21489
mp 21381 4747 21490
intro 21491
gen 21492
mp 166 21377 21493
intro 21494
dne 21495
mp 18929 4747 21496
intro 21497
= 99 100
subst 5196 1 0 4747 5323
= 1 21465
+ 17 0
add0 17
law 21503
refl 21502
law 21505
subst 21501 21502 17 21504 21506
subst 21499 0 1 21500 21507
subst 20353 25 5 4747 21508
mp 37 4747 21509
intro 21510
dne 21511
mp 18929 4747 21512
intro 21513
mp 162 21498 21514
intro 21515
dne 21516
mp 18929 4747 21517
intro 21518
gen 21519
mp 94 4747 21520
intro 21521
dne 21522
intro 21523
intro 21524
gen 21525
gen 21526
mp 186 21375 21527
intro 21528
imp 182 76
= 8 146
imp 21531 76
all 21532
imp 21533 76
imp 21530 21534
all 21535
imp 176 21536
all 21537
imp 84 76
= 8 0
imp 21540 76
all 21541
imp 21542 76
imp 21539 21543
all 21544
ind 176
spec 84 1 4747
mp 84 4747 21547
intro 21548
dne 21549
intro 21550
gen 21551
mp 21545 21546 21552
= 25 221
imp 21554 76
all 21555
imp 21556 76
= 8 198
imp 21558 76
all 21559
imp 21560 76
spec 153 1 4747
spec 152 17 21562
= 115 5
imp 21564 76
all 21565
imp 21566 76
imp 21567 76
= 8 114
imp 21569 76
all 21570
imp 21571 76
imp 21568 21572
spec 21573 1 4747
= 199 6
imp 21575 76
all 21576
imp 21577 76
imp 21567 21578
spec 153 17 4747
spec 21579 1 21580
mp 108 21581 4747
subst 21351 163 5 21391 21582
mp 18929 4747 21583
intro 21584
mp 21320 21574 21585
mp 20790 21563 21586
subst 21561 163 5 21391 21587
mp 21557 4747 21588
intro 21589
gen 21590
mp 166 21377 21591
intro 21592
dne 21593
mp 21534 4747 21594
intro 21595
= 8 221
imp 21597 76
all 21598
imp 21599 76
spec 84 6 4747
subst 21600 0 1 21500 21601
mp 21534 4747 21602
intro 21603
mp 162 21596 21604
intro 21605
dne 21606
intro 21607
gen 21608
intro 21609
gen 21610
mp 21538 21553 21611
mp 177 21529 21612
intro 21613
= 163 0
imp 21615 76
= 6 163
imp 21617 76
all 21618
imp 21619 76
imp 21616 21620
imp 168 21621
all 21622
= 0 0
imp 21624 76
= 0 163
imp 21626 76
all 21627
imp 21628 76
imp 21625 21629
ind 168
refl 0
law 21632
mp 21624 4747 21633
intro 21634
dne 21635
intro 21636
mp 21630 21631 21637
= 163 163
spec 21618 1 4747
refl 163
law 21641
mp 21639 21640 21642
intro 21643
intro 21644
intro 21645
gen 21646
mp 21623 21638 21647
mp 169 21614 21648
intro 21649
nz 1
law 21651
+ 5 163
= 21653 21424
+ 1 6
= 21655 21422
= 6 0
imp 21656 21657
+ 1 146
= 21659 13
= 146 5
imp 21660 21661
all 21662
spec 46 163 4747
spec 21663 0 21664
spec 21658 5 21665
+ 17 6
= 21667 1
+ 146 5
= 21669 1
= 1 21502
add0 5
law 21672
refl 21424
law 21674
subst 21671 21424 5 21673 21675
subst 21670 5 21424 21676 4747
+ 316 13
= 1 21669
+ 316 17
+ 21680 5
= 21681 1
+ 316 18
= 21683 317
refl 21451
law 21685
subst 21684 8 13 10639 21686
+ 21680 1
+ 316 25
= 21688 21689
spec 21453 5 21454
spec 21690 1 21691
subst 21682 21451 21678 21687 21692
= 21669 13
= 146 1
spec 10637 316 10638
+ 17 316
= 1 21697
= 21697 1
s 21502
= 21700 163
refl 21425
law 21702
subst 21701 21424 5 21673 21703
addS 5 0
law 21705
subst 21699 21425 6 21704 21706
refl 21419
law 21708
subst 21698 21419 6 21707 21709
subst 21695 21419 21398 21696 21710
refl 7
law 21712
subst 21694 6 21398 21711 21713
subst 21670 21450 21678 21693 21714
subst 21679 7 21678 21715 21713
+ 5 317
+ 17 21398
= 21718 1
+ 17 317
= 21720 21689
+ 99 8
+ 5 100
= 21722 21723
all 21724
spec 34 5 4747
spec 21725 316 21726
spec 21721 1 21727
subst 21719 21451 21678 21687 21728
= 21667 25
refl 21653
law 21731
subst 21730 163 317 21438 21732
subst 21668 21717 21678 21729 21733
subst 21668 21678 7 21716 21734
subst 21668 7 21424 21677 21735
mp 21654 21666 21736
mp 21615 21652 21737
mp 76 4747 21738
intro 21739
gen 21740
mp 157 4747 21741
intro 21742
dne 21743
intro 21744
gen 21745
mp 160 21650 21746
intro 21747
= 333 146
imp 21749 76
all 21750
imp 21751 76
spec 21750 1 4747
+ 221 5
= 21754 163
= 1 122
refl 25
law 21757
subst 21756 25 5 4747 21758
subst 5089 5 25 21759 5192
= 21754 1
+ 316 42
s 25
s 122
= 1 21764
= 21764 1
+ 42 316
+ 5 99
+ 21768 316
= 21769 1
+ 1 21680
= 21717 21451
spec 34 1 4747
spec 33 316 21773
spec 21772 17 21774
+ 1 21697
+ 5 21460
= 21777 8
= 100 4758
spec 15 17 4747
spec 21779 316 21780
refl 21776
law 21782
subst 21778 21697 21680 21781 21783
+ 21768 1
= 21785 21723
spec 23 1 4747
spec 22 17 21787
spec 21786 316 21788
subst 21770 21776 21771 21784 21789
subst 21770 21771 21762 21775 21790
s 42
= 1 21769
+ 42 0
s 21794
+ 21768 0
s 21796
= 21797 163
add0 42
law 21799
refl 21795
law 21801
subst 21798 21794 42 21800 21802
addS 42 0
law 21804
subst 21770 21795 21792 21803 21805
refl 21767
law 21807
subst 21793 21767 21792 21806 21808
= 21764 163
spec 21779 1 21780
refl 21763
law 21812
subst 21810 25 42 21811 21813
subst 21766 21792 21767 21809 21814
subst 21766 21767 21762 21791 21815
subst 21765 21763 21762 21816 21813
+ 2937 5
= 21818 1
+ 316 122
= 21820 317
refl 21689
law 21822
subst 21821 25 42 21811 21823
= 21444 21401
spec 21453 17 21454
spec 21825 1 21826
subst 21819 21689 21762 21824 21827
= 21754 13
= 221 1
= 1 21460
= 21460 1
= 21466 163
refl 21700
law 21834
subst 21833 21502 17 21504 21835
addS 17 0
law 21837
subst 21832 21700 146 21836 21838
refl 21697
law 21840
subst 21831 21697 146 21839 21841
subst 21830 21697 21680 21781 21842
refl 147
law 21844
subst 21829 146 21680 21843 21845
subst 21761 21688 21762 21828 21846
subst 21761 21762 21763 21817 21847
subst 21755 25 5 21760 21848
mp 148 21753 21849
intro 21850
mp 21752 4747 21851
intro 21852
gen 21853
mp 94 4747 21854
intro 21855
dne 21856
intro 21857
gen 21858
gen 21859
mp 154 21748 21860
intro 21861
* 200 99
+ 21863 1
= 21864 133
imp 21865 76
all 21866
imp 21867 76
* 506 114
+ 21869 1
= 21870 21863
imp 21871 76
all 21872
imp 21873 76
* 5 99
* 114 1
+ 21875 21876
+ 21863 21877
= 21878 133
spec 21872 21877 4747
* 17 114
+ 21881 57
+ 21869 21882
* 1 99
= 21883 21884
= 1 16694
refl 10981
law 21887
subst 21886 10981 114 4747 21888
subst 4421 114 10981 21889 4755
* 16694 5
+ 21881 21891
+ 21869 21892
* 16694 1
= 21893 21894
= 1 3008
refl 100
law 21897
subst 21896 100 17 4747 21898
subst 4981 17 100 21899 5084
= 21893 1
* 1 200
* 99 200
+ 21875 21903
+ 21902 21904
+ 57 21905
* 10981 100
* 16694 3008
= 1 21908
= 21908 1
+ 5 200
* 21911 4758
+ 17 506
+ 5 114
* 21913 21914
= 21915 1
+ 57 21875
+ 21902 21903
+ 21917 21918
* 5 17
+ 21920 21881
* 5 506
* 114 506
+ 21922 21923
+ 21921 21924
= 21925 1
+ 21875 21918
+ 57 21927
+ 21881 21924
+ 21920 21929
+ 21920 1
= 21930 21931
+ 21922 1
+ 21881 21933
+ 21881 1
+ 21922 21935
= 21934 21936
+ 21903 8
+ 21903 1
+ 5 21939
= 21938 21940
all 21941
spec 34 21875 4747
spec 21942 21902 21943
spec 21937 21903 21944
refl 21928
law 21946
subst 21932 21927 21905 21945 21947
+ 21921 1
+ 21920 21935
= 21949 21950
* 17 99
+ 21952 5
+ 21953 1
+ 21952 8
= 21954 21955
all 21956
spec 23 57 4747
spec 21957 21875 21958
spec 21951 21918 21959
subst 21926 21928 21906 21948 21960
* 5 4758
* 200 4758
+ 21962 21963
* 17 21914
* 506 21914
+ 21965 21966
= 21967 1
+ 21917 21963
+ 21921 21966
= 21970 21949
= 21966 1
+ 4402 21863
+ 4418 21869
= 21974 1
+ 21902 21863
+ 21922 21869
= 21977 21933
* 1 506
= 3529 21979
spec 59 200 4747
spec 21980 99 21981
refl 21976
law 21983
subst 21978 21863 21903 21982 21984
+ 1 21869
= 21974 21986
spec 21980 1 21981
refl 21973
law 21989
subst 21987 4402 21902 21988 21990
subst 21975 21976 21918 21985 21991
* 506 8
+ 4418 3529
= 21993 21994
* 587 8
+ 7122 3010
= 21996 21997
all 21998
spec 67 200 4747
spec 21999 1 22000
spec 21995 99 22001
subst 21972 21973 21918 21992 22002
refl 21969
law 22004
subst 21971 21963 21918 22003 22005
+ 1 21966
= 21967 22007
= 21965 1
+ 52 21875
+ 62 21881
+ 1 21881
= 22011 22012
* 1 17
= 63 22014
spec 59 5 4747
spec 22015 1 22016
refl 22010
law 22018
subst 22013 52 57 22017 22019
* 99 8
* 99 1
+ 135 22022
= 22021 22023
all 22024
spec 67 5 4747
spec 22025 1 22026
spec 65 99 22027
subst 22009 22010 21917 22020 22028
refl 21964
law 22030
subst 22008 21962 21917 22029 22031
subst 21968 21969 21919 22006 22032
* 21913 1
+ 63 3529
= 22034 22035
* 122 1
+ 22022 52
= 22037 22038
all 22039
spec 73 5 4747
spec 22040 200 22041
spec 22036 4758 22042
subst 21916 21964 21919 22033 22043
subst 21916 21919 21906 21961 22044
* 21911 100
* 21913 3008
= 22047 22034
refl 22046
law 22049
subst 22048 100 4758 21404 22050
* 1 3008
= 21908 22052
spec 10710 5 10711
refl 21907
law 22055
subst 22053 10981 21911 22054 22056
subst 21910 22046 21912 22051 22057
subst 21910 21912 21906 22045 22058
subst 21909 21907 21906 22059 22056
+ 21902 21875
+ 57 22061
+ 21903 22062
+ 21922 21881
+ 21920 22064
+ 21923 22065
= 22066 1
+ 21903 22061
+ 57 22068
+ 21923 22064
+ 21920 22070
= 22071 21931
= 22070 1
+ 21903 21875
+ 21902 22074
+ 21923 21881
+ 21922 22076
= 22077 21933
+ 21923 1
+ 1 21923
= 22079 22080
spec 15 21903 4747
spec 22081 21875 22082
refl 22075
law 22084
subst 22078 22074 21904 22083 22085
+ 21923 21933
+ 21922 22079
= 22087 22088
* 200 587
+ 22090 8
+ 22090 1
+ 5 22092
= 22091 22093
all 22094
spec 34 21903 4747
spec 22095 21902 22096
spec 22089 21875 22097
subst 22073 22075 21905 22086 22098
refl 22069
law 22100
subst 22072 22068 21905 22099 22101
+ 21923 21931
+ 21920 22079
= 22103 22104
spec 22095 57 22096
spec 22105 22061 22106
subst 22067 22069 21906 22102 22107
* 10981 1
+ 21875 22109
+ 21903 22110
+ 21923 21892
= 22112 22079
= 21892 1
+ 57 21902
+ 21875 22115
+ 21920 21922
+ 21881 22117
= 22118 1
+ 21875 21902
+ 57 22120
+ 21881 21922
+ 21920 22122
= 22123 21931
= 21935 22012
spec 15 21875 4747
spec 22125 21902 22126
refl 22121
law 22128
subst 22124 22120 22061 22127 22129
+ 21881 21931
= 22131 21950
spec 21942 57 21943
spec 22132 21902 22133
subst 22119 22121 22062 22130 22134
= 21892 21935
= 21891 1
* 21911 1
* 21913 5
= 22139 1
+ 52 4402
+ 62 4418
= 22142 1
+ 57 4402
+ 21920 4418
= 22145 21931
refl 22144
law 22147
subst 22146 4402 21902 21988 22148
+ 1 4418
= 22142 22150
refl 22141
law 22152
subst 22151 52 57 22017 22153
subst 22143 22144 22115 22149 22154
spec 22036 1 22042
subst 22140 22141 22115 22155 22156
= 21891 57
refl 22109
law 22159
subst 22158 10981 21911 22054 22160
subst 22137 22138 22115 22157 22161
refl 22110
law 22163
subst 22136 22109 22115 22162 22164
subst 22114 22116 22062 22135 22165
refl 22111
law 22167
subst 22113 22110 22062 22166 22168
+ 1 21892
= 21893 22170
+ 21863 22110
refl 22172
law 22173
subst 22171 21863 21903 21982 22174
subst 21901 22111 22063 22169 22175
subst 21901 22063 21906 22108 22176
subst 21901 21906 21907 22060 22177
subst 21895 100 17 21900 22178
subst 21885 10981 114 21890 22179
mp 21879 21880 22180
intro 22181
mp 21874 4747 22182
intro 22183
gen 22184
mp 103 4747 22185
intro 22186
dne 22187
mp 21868 4747 22188
intro 22189
gen 22190
mp 118 4747 22191
intro 22192
dne 22193
intro 22194
intro 22195
gen 22196
gen 22197
gen 22198
gen 22199
mp 145 21862 22200
intro 22201
+ 200 99
+ 22203 1
= 22204 120
imp 22205 76
all 22206
imp 22207 76
+ 10331 1
= 22209 22203
imp 22210 76
all 22211
imp 22212 76
+ 22203 8
= 22214 120
spec 22211 8 4747
+ 10331 18
= 22217 4758
+ 16694 1
= 22217 22219
= 22217 1
+ 99 200
+ 5 22222
+ 1 22223
+ 10981 100
+ 16694 3008
= 1 22226
= 22226 1
+ 21911 4758
+ 21913 21914
= 22230 1
+ 1 22222
+ 5 22232
spec 21725 1 21726
spec 32 22222 22234
+ 200 4758
+ 5 22236
+ 506 21914
+ 17 22238
= 22239 25
= 22238 1
+ 1 22203
+ 5 10331
= 22243 8
spec 10710 99 10711
refl 22242
law 22246
subst 22244 22203 22222 22245 22247
spec 10470 1 10471
spec 10432 99 22249
subst 22241 22242 22232 22248 22250
refl 22237
law 22252
subst 22240 22236 22232 22251 22253
+ 21913 1
+ 17 819
= 22255 22256
+ 122 1
= 22258 21722
all 22259
spec 23 5 4747
spec 22260 200 22261
spec 22257 4758 22262
subst 22231 22237 22233 22254 22263
subst 22231 22233 22224 22235 22264
+ 21911 100
+ 21913 3008
= 22267 22255
refl 22266
law 22269
subst 22268 100 4758 21404 22270
+ 1 3008
= 22226 22272
refl 22225
law 22274
subst 22273 10981 21911 22054 22275
subst 22228 22266 22229 22271 22276
subst 22228 22229 22224 22265 22277
subst 22227 22225 22224 22278 22275
+ 22222 13
+ 10731 10600
= 22281 1
+ 1 21911
+ 99 22283
+ 5 21913
+ 114 22285
= 22286 1
+ 99 21911
+ 1 22288
+ 114 21913
+ 5 22290
= 22291 8
+ 114 25
+ 17 115
= 22293 22294
spec 10943 5 10944
spec 22295 200 22296
refl 22289
law 22298
subst 22292 22288 22223 22297 22299
+ 114 8
+ 5 115
= 22301 22302
spec 10943 1 10944
spec 22303 21911 22304
subst 22287 22289 22224 22300 22305
+ 200 13
+ 99 22307
+ 506 10600
+ 114 22309
= 22310 115
= 22309 1
+ 1 10981
+ 5 16694
= 22314 8
refl 22313
law 22316
subst 22315 10981 21911 22054 22317
spec 10432 5 22249
subst 22312 22313 22283 22318 22319
refl 22308
law 22321
subst 22311 22307 22283 22320 22322
+ 10731 1
+ 114 819
= 22324 22325
spec 10984 200 10985
spec 22326 13 22327
subst 22282 22308 22284 22323 22328
subst 22282 22284 22224 22306 22329
+ 22222 8
+ 10731 18
= 22332 22324
refl 22331
law 22334
subst 22333 8 13 10639 22335
+ 1 18
= 22217 22337
refl 22214
law 22339
subst 22338 22203 22222 22245 22340
subst 22221 22331 22280 22336 22341
subst 22221 22280 22224 22330 22342
subst 22221 22224 22225 22279 22343
subst 22220 100 17 21900 22344
subst 22218 10981 114 21890 22345
mp 22215 22216 22346
intro 22347
mp 22213 4747 22348
intro 22349
gen 22350
mp 103 4747 22351
intro 22352
dne 22353
mp 22208 4747 22354
intro 22355
gen 22356
mp 118 4747 22357
intro 22358
dne 22359
intro 22360
intro 22361
gen 22362
gen 22363
gen 22364
gen 22365
mp 132 22202 22366
intro 22367
= 115 17
imp 22369 76
all 22370
imp 22371 76
= 10427 99
imp 22373 76
all 22374
imp 22375 76
= 22301 17
spec 22374 8 4747
+ 200 18
= 22379 1
= 22379 13
= 1 7121
refl 3008
law 22383
subst 22382 3008 99 4747 22384
subst 4761 99 3008 22385 4977
+ 1 21914
+ 3008 1
+ 7121 5
= 1 22389
= 22389 1
+ 21914 1
+ 17 200
+ 22393 5
= 22394 1
+ 5 11075
spec 32 114 22234
+ 17 10981
= 22398 25
= 10427 20771
spec 15 114 4747
spec 22400 1 22401
refl 22302
law 22403
subst 22399 115 11075 22402 22404
+ 22393 1
+ 17 10427
= 22406 22407
spec 22260 114 22261
spec 22408 1 22409
subst 22395 22302 22396 22405 22410
subst 22395 22396 22387 22397 22411
= 22389 13
spec 22400 5 22401
refl 22388
law 22415
subst 22413 3008 21914 22414 22416
subst 22391 22392 22387 22412 22417
subst 22390 22388 22387 22418 22416
+ 114 13
+ 200 10600
= 22421 1
+ 5 7121
= 22423 8
refl 22272
law 22425
subst 22424 3008 21914 22414 22426
spec 10433 1 10434
spec 10942 5 22428
subst 22422 22272 22387 22427 22429
= 22379 10427
refl 22301
law 22432
subst 22431 8 13 10639 22433
subst 22380 22420 22387 22430 22434
subst 22380 22387 22388 22419 22435
subst 22381 3008 99 22386 22436
subst 22380 100 17 21900 22437
mp 22377 22378 22438
intro 22439
mp 22376 4747 22440
intro 22441
gen 22442
mp 103 4747 22443
intro 22444
dne 22445
mp 22372 4747 22446
intro 22447
gen 22448
mp 103 4747 22449
intro 22450
dne 22451
intro 22452
intro 22453
gen 22454
gen 22455
gen 22456
mp 113 22368 22457
intro 22458
= 21424 1
spec 93 0 4747
= 21502 1
subst 22462 5 1 4747 21673
mp 22460 22461 22463
intro 22464
intro 22465
gen 22466
gen 22467
mp 98 22459 22468
intro 22469
= 21416 163
spec 87 316 4747
= 1 6
subst 22473 163 317 21438 21642
subst 21421 317 163 22474 21418
mp 22471 22472 22475
intro 22476
gen 22477
mp 90 22470 22478
intro 22479
spec 82 1 4747
spec 3 1 4747
mp 3 22481 22482
intro 22483
gen 22484
mp 85 22480 22485
intro 22486
= 21422 1
spec 77 0 4747
mp 22488 22489 21428
intro 22490
gen 22491
mp 80 22487 22492
intro 22493
* 3009 5
= 22495 1
* 1 18
* 5 3009
= 22498 1
+ 22014 57
+ 21875 21920
= 22501 1
+ 63 57
+ 135 21920
+ 135 1
= 22504 22505
spec 59 1 4747
spec 58 5 22507
refl 22503
law 22509
subst 22506 57 52 22508 22510
+ 1 21920
= 22501 22512
spec 58 17 22507
refl 22500
law 22515
subst 22513 22014 63 22514 22516
subst 22502 22503 70 22511 22517
* 5 100
+ 21875 52
= 22519 22520
spec 67 1 4747
spec 66 17 22522
spec 22521 5 22523
subst 22499 22500 70 22518 22524
* 3009 1
* 1 3009
= 22526 22527
spec 59 18 4747
spec 22528 1 22529
subst 22496 22497 70 22525 22530
gen 22531
gen 22532
gen 22533
mp 74 22494 22534
intro 22535
* 17 21653
* 17 163
+ 62 22538
= 22537 22539
imp 65 22540
all 22541
* 5 21422
* 5 0
+ 52 22544
= 22543 22545
ind 65
* 17 21424
= 22548 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 22552 22553
* 17 0
= 1 22555
mul0 5
law 22557
refl 22544
law 22559
subst 22556 22544 0 22558 22560
refl 22551
law 22562
subst 22554 0 22544 22561 22563
= 1 22552
add0 52
law 22566
subst 22565 22551 52 22567 22563
subst 22550 22551 22545 22564 22568
= 22548 63
refl 22543
law 22571
subst 22570 21422 1 21428 22572
subst 22549 52 22545 22569 22573
mp 22546 22547 22574
* 99 21667
= 22576 1
* 17 9
* 99 737
= 22579 1
+ 61 17
* 99 18
+ 22582 99
= 22583 1
+ 64 17
* 99 17
+ 22586 135
+ 22587 99
= 22588 1
+ 63 17
+ 62 22590
+ 135 99
+ 22586 22592
+ 22586 1
= 22593 22594
* 99 6
= 1 22596
mulS 17 1
law 22598
refl 22538
law 22600
subst 22597 22538 22590 22599 22601
refl 22591
law 22603
subst 22595 22590 22538 22602 22604
+ 22587 1
+ 22586 22505
= 22606 22607
* 114 99
+ 22609 5
+ 22610 1
+ 22609 8
= 22611 22612
all 22613
spec 23 62 4747
spec 22614 63 22615
spec 22608 17 22616
subst 22589 22591 22539 22605 22617
= 22583 4758
refl 22581
law 22620
subst 22619 61 64 4747 22621
subst 22584 22585 22539 22618 22622
mulS 17 8
law 22624
subst 22580 22581 22539 22623 22625
= 22576 22022
addS 5 1
law 22628
refl 22537
law 22630
subst 22627 21653 9 22629 22631
subst 22577 22578 22539 22626 22632
intro 22633
gen 22634
mp 22542 22575 22635
gen 22636
gen 22637
mp 68 22536 22638
intro 22639
* 5 163
* 163 5
= 22641 22642
imp 58 22643
all 22644
* 1 0
= 22646 48
ind 58
= 22544 1
* 0 5
= 1 22650
spec 49 1 4747
refl 48
law 22653
subst 22651 48 0 22652 22654
mul0 1
law 22656
subst 22649 0 48 22655 22657
mp 22647 22648 22658
* 17 6
= 22660 1
+ 52 5
+ 62 17
= 22663 1
+ 57 5
* 6 17
= 1 22666
spec 55 1 4747
spec 54 5 22668
refl 22642
law 22670
subst 22667 22642 22665 22669 22671
= 22663 42
refl 22662
law 22674
subst 22673 52 57 4747 22675
subst 22664 22665 22642 22672 22676
mulS 5 1
law 22678
subst 22661 22662 22642 22677 22679
intro 22680
gen 22681
mp 22645 22659 22682
gen 22683
mp 60 22640 22684
intro 22685
* 6 163
+ 22641 163
= 22687 22688
imp 54 22689
all 22690
* 163 0
+ 22646 0
= 22692 22693
ind 54
* 6 0
= 22696 1
= 0 1
+ 22544 0
= 1 22699
add0 22646
law 22701
refl 22693
law 22703
subst 22700 22693 22646 22702 22704
= 1 22544
refl 22646
law 22707
subst 22706 22646 0 22657 22708
subst 22698 22646 22693 22705 22709
mul0 163
law 22711
subst 22697 0 22693 22710 22712
mp 22694 22695 22713
* 146 6
= 22715 1
+ 51 6
+ 409 146
= 22718 1
+ 53 6
+ 62 5
+ 22721 146
= 22722 1
+ 53 5
s 22724
+ 22721 17
s 22726
= 22727 1
+ 22662 1
s 22729
+ 22663 5
s 22731
= 22732 1
+ 22662 163
+ 22663 6
= 22735 21655
= 1 22660
refl 22641
law 22738
subst 22737 22641 22662 22679 22739
refl 22734
law 22741
subst 22736 22662 22641 22740 22742
= 1 22735
addS 22662 1
law 22745
subst 22744 22734 22730 22746 22742
subst 22733 22734 22688 22743 22747
= 22727 163
+ 22721 1
+ 22553 5
= 22750 22751
+ 22586 5
+ 22753 1
+ 22594 5
= 22754 22755
all 22756
spec 29 52 4747
spec 22757 1 22758
spec 22752 5 22759
refl 22725
law 22761
subst 22749 22724 22729 22760 22762
subst 22728 22730 22688 22748 22763
addS 53 5
law 22765
subst 22723 22725 22688 22764 22766
= 22718 21659
refl 22717
law 22769
subst 22768 51 53 4747 22770
subst 22719 22720 22688 22767 22771
mulS 6 1
law 22773
subst 22716 22717 22688 22772 22774
intro 22775
gen 22776
mp 22691 22714 22777
gen 22778
mp 56 22686 22779
intro 22780
* 0 163
= 22782 0
imp 49 22783
all 22784
* 0 0
= 22786 0
ind 49
mul0 0
law 22789
mp 22787 22788 22790
* 0 6
= 22792 1
+ 48 0
+ 22650 0
= 22795 1
add0 48
law 22797
subst 22796 48 0 4747 22798
mulS 0 1
law 22800
subst 22793 22794 0 22799 22801
intro 22802
gen 22803
mp 22785 22791 22804
mp 50 22781 22805
intro 22806
= 100 25
imp 22808 20765
= 115 8
= 114 5
imp 22810 22811
all 22812
spec 40 17 4747
spec 22813 5 22814
spec 22809 1 22815
= 122 1
= 21768 1
spec 14 5 21417
subst 22818 13 8 22819 4747
subst 22817 42 8 22820 21811
mp 36 22816 22821
intro 22822
gen 22823
gen 22824
gen 22825
mp 47 22807 22826
intro 22827
+ 17 163
= 22829 21653
imp 22830 37
imp 38 22831
all 22832
= 21424 21422
imp 22834 91
ind 38
subst 22462 21422 1 21428 4747
subst 570 21424 1 22837 21676
intro 22838
mp 22835 22836 22839
= 21763 9
inj 25 8
law 22842
+ 99 6
= 22844 1
subst 22845 21653 9 22629 4747
= 1 22844
addS 17 1
law 22848
refl 22829
law 22850
subst 22847 22829 21763 22849 22851
subst 21766 22829 9 22846 22852
mp 22841 22843 22853
mp 36 4747 22854
intro 22855
intro 22856
gen 22857
mp 22833 22840 22858
gen 22859
gen 22860
mp 41 22828 22861
intro 22862
+ 99 18
= 22864 1
+ 3009 5
= 22866 1
+ 10600 1
+ 11008 1
+ 17 100
= 22869 22870
spec 22260 17 22261
spec 22871 1 22872
= 22866 13
spec 21779 5 21780
refl 19
law 22876
subst 22874 18 10600 22875 22877
subst 22867 22868 31 22873 22878
= 1 22866
+ 3009 1
+ 99 25
= 22881 22882
= 22388 22301
all 22884
spec 23 17 4747
spec 22885 5 22886
spec 22883 1 22887
subst 22880 19 20 22888 22877
subst 22865 19 31 22879 22889
gen 22890
gen 22891
gen 22892
mp 35 22863 22893
intro 22894
+ 17 13
+ 122 17
= 1 22897
spec 22885 1 22886
spec 22259 5 22899
refl 26
law 22901
subst 22898 26 22896 22900 22902
= 22864 100
refl 20
law 22905
subst 22904 8 13 10639 22906
subst 22865 22896 26 22903 22907
subst 22867 20 26 22908 22888
gen 22909
gen 22910
gen 22911
mp 30 22895 22912
intro 22913
+ 18 163
+ 17 21653
= 22915 22916
imp 21 22917
all 22918
+ 8 0
+ 5 21422
= 22920 22921
ind 21
+ 18 0
= 22924 1
= 18 25
= 1 21424
refl 21422
law 22928
subst 22927 21422 1 21428 22929
refl 8
law 22931
subst 22926 1 21422 22930 22932
add0 8
law 22934
subst 22925 8 22921 22933 22935
mp 22922 22923 22936
+ 3009 6
= 22938 1
s 19
s 22866
= 22941 1
s 20
s 22864
= 22944 1
+ 17 9
+ 99 737
= 22947 100
= 1 21667
subst 22949 21653 9 22629 21732
refl 22946
law 22951
subst 22948 9 21653 22950 22952
= 1 22947
addS 17 8
law 22955
subst 22954 22946 22943 22956 22952
subst 22945 22946 22916 22953 22957
= 22941 163
refl 22940
law 22960
subst 22959 19 20 4747 22961
subst 22942 22943 22916 22958 22962
addS 18 1
law 22964
subst 22939 22940 22916 22963 22965
intro 22966
gen 22967
mp 22919 22937 22968
gen 22969
gen 22970
mp 24 22914 22971
intro 22972
+ 163 5
= 21653 22974
imp 14 22975
all 22976
= 21422 2
ind 14
+ 0 5
= 1 22980
refl 2
law 22982
subst 22981 2 1 22482 22983
subst 22460 1 2 22984 21428
mp 22978 22979 22985
= 737 1
s 13
+ 6 17
= 1 22989
spec 11 1 4747
spec 10 5 22991
refl 22974
law 22993
subst 22990 22974 22988 22992 22994
= 737 163
refl 9
law 22997
subst 22996 8 13 4747 22998
subst 22987 22988 22974 22995 22999
subst 21668 9 22974 23000 22629
intro 23001
gen 23002
mp 22977 22986 23003
gen 23004
mp 16 22973 23005
intro 23006
+ 6 163
s 21653
= 23008 23009
imp 10 23010
all 23011
+ 163 0
= 23013 21423
ind 10
+ 6 0
= 23016 1
subst 21617 1 21422 22930 21642
add0 163
law 23019
subst 23017 163 21423 23018 23020
mp 23014 23015 23021
+ 146 6
= 23023 1
s 7
s 21669
= 23026 1
s 9
s 737
= 23029 163
refl 23028
law 23031
subst 23030 9 21653 22950 23032
= 23026 163
refl 23025
law 23035
subst 23034 7 9 4747 23036
subst 23027 23028 23009 23033 23037
addS 6 1
law 23039
subst 23024 23025 23009 23038 23040
intro 23041
gen 23042
mp 23012 23022 23043
gen 23044
mp 12 23007 23045
intro 23046
+ 0 163
= 23048 163
imp 3 23049
all 23050
= 5086 0
ind 3
mp 23052 23053 5333
+ 0 6
= 23055 1
s 2
s 22980
= 23058 163
refl 23057
law 23060
subst 23059 2 1 4747 23061
addS 0 1
law 23063
subst 23056 23057 163 23062 23064
intro 23065
gen 23066
mp 23051 23054 23067
mp 4 23047 23068"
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
