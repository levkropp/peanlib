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
v n5
s 22
+ 23 2
v n6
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
v n7
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n3
s 51
v n4
* 52 53
s 54
= 50 55
imp 56 8
all 57
imp 58 8
* 2 55
+ 60 12
= 22 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 59 66
imp 67 8
+ 52 2
v n12
s 70
s 71
* 72 4
s 73
= 69 74
imp 75 8
all 76
imp 77 8
* 2 74
+ 79 51
= 12 80
imp 81 8
all 82
imp 83 8
imp 84 8
imp 78 85
imp 86 8
v n13
s 88
= 43 89
imp 90 8
all 91
imp 92 8
v n21
s 94
+ 95 2
v n8
= 96 97
imp 98 8
all 99
imp 100 8
= 2 0
imp 101 102
+ 97 2
= 104 94
imp 105 8
all 106
imp 107 8
v n11
+ 109 51
v n24
= 110 111
s 1
+ 113 2
= 114 6
imp 115 8
all 116
imp 117 8
+ 13 1
= 12 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 118 124
imp 125 8
v n29
= 50 127
imp 128 8
all 129
imp 130 8
* 49 51
s 132
= 43 133
imp 134 8
all 135
imp 136 8
* 2 133
+ 138 4
= 53 139
imp 140 8
all 141
imp 142 8
imp 143 8
imp 137 144
imp 145 8
* 49 4
s 147
+ 148 2
s 49
* 150 51
s 151
= 149 152
imp 153 8
all 154
imp 155 8
* 2 152
+ 157 147
= 53 158
imp 159 8
all 160
imp 161 8
imp 162 8
imp 156 163
imp 164 8
imp 146 165
imp 131 166
all 167
all 168
v n27
s 170
* 171 4
s 172
= 24 173
imp 174 8
all 175
imp 176 8
* 2 173
+ 178 22
= 12 179
imp 180 8
all 181
imp 182 8
imp 183 8
imp 177 184
imp 185 8
imp 186 8
imp 169 187
imp 188 8
imp 189 8
imp 126 190
imp 191 8
imp 192 8
all 193
imp 194 8
imp 195 8
all 196
imp 197 8
v n16
= 50 199
imp 200 8
all 201
imp 202 8
imp 203 166
all 204
all 205
s 53
+ 207 2
v n14
s 209
* 210 4
s 211
= 208 212
imp 213 8
all 214
imp 215 8
* 2 212
+ 217 53
= 12 218
imp 219 8
all 220
imp 221 8
imp 222 8
imp 216 223
imp 224 8
imp 225 8
imp 206 226
imp 227 8
imp 228 8
imp 126 229
imp 230 8
imp 231 8
all 232
imp 233 8
imp 234 8
all 235
imp 236 8
= 50 97
imp 238 8
all 239
imp 240 8
imp 241 166
all 242
all 243
= 69 28
imp 245 8
all 246
imp 247 8
+ 33 51
= 12 249
imp 250 8
all 251
imp 252 8
imp 253 8
imp 248 254
imp 255 8
imp 256 8
imp 244 257
imp 258 8
imp 259 8
imp 126 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
* 4 2
* 269 53
= 270 12
imp 271 8
imp 268 272
imp 273 8
imp 274 8
imp 237 275
imp 276 8
imp 277 8
imp 198 278
imp 279 8
imp 280 8
imp 112 281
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
imp 292 8
all 293
imp 294 8
imp 108 295
imp 296 8
imp 103 297
imp 298 8
+ 2 2
= 97 300
imp 301 8
all 302
imp 303 8
imp 304 8
= 12 2
imp 305 306
= 12 0
imp 304 308
imp 309 8
imp 307 310
imp 311 8
imp 312 8
imp 299 313
imp 314 8
imp 315 8
all 316
imp 317 8
s 44
+ 319 2
= 320 70
imp 321 8
all 322
imp 323 8
imp 324 102
+ 70 2
= 326 44
imp 327 8
all 328
imp 329 8
v n15
+ 331 51
v n10
= 332 333
= 50 331
imp 335 8
all 336
imp 337 8
imp 338 166
all 339
all 340
* 89 4
s 342
= 24 343
imp 344 8
all 345
imp 346 8
* 2 343
+ 348 22
= 12 349
imp 350 8
all 351
imp 352 8
imp 353 8
imp 347 354
imp 355 8
imp 356 8
imp 341 357
imp 358 8
imp 359 8
imp 126 360
imp 361 8
imp 362 8
all 363
imp 364 8
imp 365 8
all 366
imp 367 8
v n20
= 50 369
imp 370 8
all 371
imp 372 8
imp 373 166
all 374
all 375
v n18
s 377
* 378 4
s 379
= 208 380
imp 381 8
all 382
imp 383 8
* 2 380
+ 385 53
= 12 386
imp 387 8
all 388
imp 389 8
imp 390 8
imp 384 391
imp 392 8
imp 393 8
imp 376 394
imp 395 8
imp 396 8
imp 126 397
imp 398 8
imp 399 8
all 400
imp 401 8
imp 402 8
all 403
imp 404 8
imp 405 275
imp 406 8
imp 407 8
imp 368 408
imp 409 8
imp 410 8
imp 334 411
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
imp 422 8
all 423
imp 424 8
imp 330 425
imp 426 8
imp 325 427
imp 428 8
= 51 269
imp 430 8
imp 429 431
imp 432 8
imp 433 8
imp 318 434
imp 435 8
imp 436 8
all 437
imp 438 8
imp 439 8
all 440
imp 441 8
s 333
v n19
* 443 444
s 445
= 43 446
imp 447 8
all 448
imp 449 8
* 2 446
+ 451 4
= 369 452
imp 453 8
all 454
imp 455 8
imp 456 8
imp 450 457
imp 458 8
= 12 269
imp 460 8
imp 459 461
imp 462 8
imp 463 8
imp 442 464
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
s 52
* 476 53
s 477
= 475 478
imp 479 8
all 480
imp 481 8
* 2 478
+ 483 473
= 22 484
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
imp 68 495
imp 496 8
imp 497 8
all 498
imp 499 8
imp 500 8
all 501
imp 502 8
imp 93 503
all 504
imp 505 8
imp 87 506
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
imp 68 520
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
= 208 28
imp 543 8
all 544
imp 545 8
+ 33 53
= 12 547
imp 548 8
all 549
imp 550 8
imp 551 8
imp 546 552
imp 553 8
* 71 4
s 555
= 69 556
imp 557 8
all 558
imp 559 8
* 2 556
+ 561 51
= 12 562
imp 563 8
all 564
imp 565 8
imp 566 8
imp 560 567
imp 568 8
= 43 88
imp 570 8
all 571
imp 572 8
imp 573 503
all 574
imp 575 8
imp 569 576
imp 577 8
imp 578 8
imp 21 579
imp 580 8
imp 581 8
all 582
imp 583 8
imp 584 8
all 585
imp 586 8
imp 587 492
imp 588 8
imp 589 8
imp 68 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 595 8
all 596
imp 597 8
imp 48 598
all 599
imp 600 8
imp 554 601
imp 602 8
imp 603 8
imp 21 604
imp 605 8
imp 606 8
all 607
imp 608 8
imp 609 8
all 610
imp 611 8
s 199
+ 613 2
= 614 331
imp 615 8
all 616
imp 617 8
imp 618 102
+ 331 2
= 620 199
imp 621 8
all 622
imp 623 8
+ 377 51
= 625 444
= 50 111
imp 627 8
all 628
imp 629 8
imp 630 166
all 631
all 632
v n22
s 634
* 635 4
s 636
= 24 637
imp 638 8
all 639
imp 640 8
* 2 637
+ 642 22
= 12 643
imp 644 8
all 645
imp 646 8
imp 647 8
imp 641 648
imp 649 8
imp 650 8
imp 633 651
imp 652 8
imp 653 8
imp 126 654
imp 655 8
imp 656 8
all 657
imp 658 8
imp 659 8
all 660
imp 661 8
v n23
= 50 663
imp 664 8
all 665
imp 666 8
imp 667 166
all 668
all 669
* 95 4
s 671
= 208 672
imp 673 8
all 674
imp 675 8
* 2 672
+ 677 53
= 12 678
imp 679 8
all 680
imp 681 8
imp 682 8
imp 676 683
imp 684 8
imp 685 8
imp 670 686
imp 687 8
imp 688 8
imp 126 689
imp 690 8
imp 691 8
all 692
imp 693 8
imp 694 8
all 695
imp 696 8
imp 697 275
imp 698 8
imp 699 8
imp 662 700
imp 701 8
imp 702 8
imp 626 703
imp 704 8
imp 705 8
all 706
imp 707 8
imp 708 8
all 709
imp 710 8
imp 711 8
all 712
imp 713 8
imp 714 8
all 715
imp 716 8
imp 624 717
imp 718 8
imp 619 719
imp 720 8
= 331 300
imp 722 8
all 723
imp 724 8
imp 725 8
imp 726 306
imp 725 308
imp 728 8
imp 727 729
imp 730 8
imp 731 8
imp 721 732
imp 733 8
imp 734 8
all 735
imp 736 8
+ 210 2
= 738 44
imp 739 8
all 740
imp 741 8
imp 742 102
+ 44 2
= 744 209
imp 745 8
all 746
imp 747 8
+ 333 51
v n17
= 749 750
= 50 634
imp 752 8
all 753
imp 754 8
imp 755 166
all 756
all 757
s 369
* 759 4
s 760
= 24 761
imp 762 8
all 763
imp 764 8
* 2 761
+ 766 22
= 12 767
imp 768 8
all 769
imp 770 8
imp 771 8
imp 765 772
imp 773 8
imp 774 8
imp 758 775
imp 776 8
imp 777 8
imp 126 778
imp 779 8
imp 780 8
all 781
imp 782 8
imp 783 8
all 784
imp 785 8
= 208 343
imp 787 8
all 788
imp 789 8
+ 348 53
= 12 791
imp 792 8
all 793
imp 794 8
imp 795 8
imp 790 796
imp 797 8
imp 798 8
imp 341 799
imp 800 8
imp 801 8
imp 126 802
imp 803 8
imp 804 8
all 805
imp 806 8
imp 807 8
all 808
imp 809 8
imp 810 275
imp 811 8
imp 812 8
imp 786 813
imp 814 8
imp 815 8
imp 751 816
imp 817 8
imp 818 8
all 819
imp 820 8
imp 821 8
all 822
imp 823 8
imp 824 8
all 825
imp 826 8
imp 827 8
all 828
imp 829 8
imp 748 830
imp 831 8
imp 743 832
imp 833 8
imp 834 431
imp 835 8
imp 836 8
imp 737 837
imp 838 8
imp 839 8
all 840
imp 841 8
imp 842 8
all 843
imp 844 8
* 23 209
s 846
= 43 847
imp 848 8
all 849
imp 850 8
* 2 847
+ 852 4
= 331 853
imp 854 8
all 855
imp 856 8
imp 857 8
imp 851 858
imp 859 8
imp 860 461
imp 861 8
imp 862 8
imp 845 863
imp 864 8
imp 865 8
all 866
imp 867 8
imp 868 8
all 869
imp 870 8
imp 871 492
imp 872 8
imp 873 8
imp 68 874
imp 875 8
imp 876 8
all 877
imp 878 8
imp 879 8
all 880
imp 881 8
imp 48 882
all 883
imp 884 8
imp 256 885
imp 886 8
imp 887 8
imp 21 888
imp 889 8
imp 890 8
all 891
imp 892 8
imp 893 8
all 894
imp 895 8
+ 4 2
= 12 897
imp 896 898
imp 612 899
imp 542 900
all 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908"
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
v n9
s 389
* 390 5
s 391
= 372 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 112
= 17 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
v n10
= 7 406
imp 407 89
all 408
imp 409 89
v n18
s 411
+ 412 1
v n8
= 413 414
imp 415 89
all 416
imp 417 89
imp 418 191
+ 414 1
= 420 411
imp 421 89
all 422
imp 423 89
v n11
+ 425 112
v n21
= 426 427
s 51
+ 429 1
= 430 358
imp 431 89
all 432
imp 433 89
+ 363 51
= 17 435
imp 436 89
all 437
imp 438 89
imp 439 89
imp 434 440
imp 441 89
v n26
= 169 443
imp 444 89
all 445
imp 446 89
* 168 5
s 448
+ 449 1
s 168
* 451 112
s 452
= 450 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 448
= 127 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
imp 307 466
imp 447 467
all 468
all 469
+ 241 1
v n24
s 472
* 473 5
s 474
= 471 475
imp 476 89
all 477
imp 478 89
* 1 475
+ 480 240
= 17 481
imp 482 89
all 483
imp 484 89
imp 485 89
imp 479 486
imp 487 89
imp 488 89
imp 470 489
imp 490 89
imp 491 89
imp 442 492
imp 493 89
imp 494 89
all 495
imp 496 89
imp 497 89
all 498
imp 499 89
v n16
= 169 501
imp 502 89
all 503
imp 504 89
imp 505 467
all 506
all 507
v n14
s 509
* 510 5
s 511
= 239 512
imp 513 89
all 514
imp 515 89
* 1 512
+ 517 127
= 17 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
imp 525 89
imp 508 526
imp 527 89
imp 528 89
imp 442 529
imp 530 89
imp 531 89
all 532
imp 533 89
imp 534 89
all 535
imp 536 89
= 169 414
imp 538 89
all 539
imp 540 89
imp 541 467
all 542
all 543
v n6
s 545
* 546 5
s 547
= 372 548
imp 549 89
all 550
imp 551 89
* 1 548
+ 553 112
= 17 554
imp 555 89
all 556
imp 557 89
imp 558 89
imp 552 559
imp 560 89
imp 561 89
imp 544 562
imp 563 89
imp 564 89
imp 442 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
* 59 127
= 574 17
imp 575 89
imp 573 576
imp 577 89
imp 578 89
imp 537 579
imp 580 89
imp 581 89
imp 500 582
imp 583 89
imp 584 89
imp 428 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 424 599
imp 600 89
imp 419 601
imp 602 89
+ 1 1
= 414 604
imp 605 89
all 606
imp 607 89
imp 608 89
= 17 1
imp 609 610
= 17 0
imp 608 612
imp 613 89
imp 611 614
imp 615 89
imp 616 89
imp 603 617
imp 618 89
imp 619 89
all 620
imp 621 89
v n7
s 623
+ 624 1
v n12
= 625 626
imp 627 89
all 628
imp 629 89
imp 630 191
+ 626 1
= 632 623
imp 633 89
all 634
imp 635 89
v n15
+ 637 112
= 638 406
= 169 637
imp 640 89
all 641
imp 642 89
imp 643 467
all 644
all 645
v n13
s 647
* 648 5
s 649
= 471 650
imp 651 89
all 652
imp 653 89
* 1 650
+ 655 240
= 17 656
imp 657 89
all 658
imp 659 89
imp 660 89
imp 654 661
imp 662 89
imp 663 89
imp 646 664
imp 665 89
imp 666 89
imp 442 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 672 89
all 673
imp 674 89
v n20
= 169 676
imp 677 89
all 678
imp 679 89
imp 680 467
all 681
all 682
* 412 5
s 684
= 239 685
imp 686 89
all 687
imp 688 89
* 1 685
+ 690 127
= 17 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 689 696
imp 697 89
imp 698 89
imp 683 699
imp 700 89
imp 701 89
imp 442 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 707 89
all 708
imp 709 89
imp 710 579
imp 711 89
imp 712 89
imp 675 713
imp 714 89
imp 715 89
imp 639 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 636 730
imp 731 89
imp 631 732
imp 733 89
= 112 59
imp 735 89
imp 734 736
imp 737 89
imp 738 89
imp 622 739
imp 740 89
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
s 406
* 748 501
s 749
= 7 750
imp 751 89
all 752
imp 753 89
v n17
* 1 750
+ 756 5
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 754 762
imp 763 89
= 17 59
imp 765 89
imp 764 766
imp 767 89
imp 768 89
imp 747 769
imp 770 89
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
s 18
+ 778 1
s 261
* 780 127
s 781
= 779 782
imp 783 89
all 784
imp 785 89
* 1 782
+ 787 18
= 240 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 786 793
imp 794 89
imp 795 89
imp 777 796
imp 797 89
imp 798 89
imp 336 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 410 807
all 808
imp 809 89
imp 405 810
imp 811 89
imp 812 89
imp 371 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 821 796
imp 822 89
imp 823 89
imp 336 824
imp 825 89
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 388 832
all 833
imp 834 89
imp 384 835
imp 836 89
imp 837 89
imp 371 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 846 191
all 847
all 848
all 849
all 850
all 851
+ 648 1
= 853 626
imp 854 89
all 855
imp 856 89
imp 857 191
= 632 647
imp 859 89
all 860
imp 861 89
= 638 501
= 169 427
imp 864 89
all 865
imp 866 89
imp 867 467
all 868
all 869
v n19
s 871
* 872 5
s 873
= 471 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 240
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 870 888
imp 889 89
imp 890 89
imp 442 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 899 713
imp 900 89
imp 901 89
imp 863 902
imp 903 89
imp 904 89
all 905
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
imp 862 916
imp 917 89
imp 858 918
imp 919 89
= 626 604
imp 921 89
all 922
imp 923 89
imp 924 89
imp 925 610
imp 924 612
imp 927 89
imp 926 928
imp 929 89
imp 930 89
imp 920 931
imp 932 89
imp 933 89
all 934
imp 935 89
s 425
+ 937 1
= 938 623
imp 939 89
all 940
imp 941 89
imp 942 191
+ 623 1
= 944 425
imp 945 89
all 946
imp 947 89
+ 406 112
= 949 509
= 169 871
imp 951 89
all 952
imp 953 89
imp 954 467
all 955
all 956
s 755
* 958 5
s 959
= 471 960
imp 961 89
all 962
imp 963 89
* 1 960
+ 965 240
= 17 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
imp 973 89
imp 957 974
imp 975 89
imp 976 89
imp 442 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
= 239 650
imp 986 89
all 987
imp 988 89
+ 655 127
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 989 995
imp 996 89
imp 997 89
imp 646 998
imp 999 89
imp 1000 89
imp 442 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 579
imp 1010 89
imp 1011 89
imp 985 1012
imp 1013 89
imp 1014 89
imp 950 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 948 1029
imp 1030 89
imp 943 1031
imp 1032 89
imp 1033 736
imp 1034 89
imp 1035 89
imp 936 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
* 241 425
s 1045
= 7 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 5
= 626 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
imp 1059 766
imp 1060 89
imp 1061 89
imp 1044 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 796
imp 1071 89
imp 1072 89
imp 336 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 388 1081
all 1082
imp 1083 89
imp 384 1084
imp 1085 89
imp 1086 89
imp 371 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 191
all 1096
all 1097
all 1098
all 1099
all 1100
s 238
* 1102 5
s 1103
= 372 1104
imp 1105 89
all 1106
imp 1107 89
* 1 1104
+ 1109 112
= 17 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
imp 1108 1115
imp 1116 89
= 7 241
imp 1118 89
all 1119
imp 1120 89
* 748 5
s 1122
= 372 1123
imp 1124 89
all 1125
imp 1126 89
* 1 1123
+ 1128 112
= 17 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1127 1134
imp 1135 89
= 7 425
imp 1137 89
all 1138
imp 1139 89
+ 872 1
= 1141 414
imp 1142 89
all 1143
imp 1144 89
imp 1145 191
= 420 871
imp 1147 89
all 1148
imp 1149 89
v n22
= 426 1151
v n27
= 169 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 467
all 1158
all 1159
v n25
s 1161
* 1162 5
s 1163
= 471 1164
imp 1165 89
all 1166
imp 1167 89
* 1 1164
+ 1169 240
= 17 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1168 1175
imp 1176 89
imp 1177 89
imp 1160 1178
imp 1179 89
imp 1180 89
imp 442 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 582
imp 1190 89
imp 1191 89
imp 1152 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1150 1206
imp 1207 89
imp 1146 1208
imp 1209 89
imp 1210 617
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 739
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
* 748 755
s 1224
= 7 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 5
= 411 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
imp 1238 766
imp 1239 89
imp 1240 89
imp 1223 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 796
imp 1250 89
imp 1251 89
imp 336 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1140 1260
all 1261
imp 1262 89
imp 1136 1263
imp 1264 89
imp 1265 89
imp 371 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 796
imp 1275 89
imp 1276 89
imp 336 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1121 1285
all 1286
imp 1287 89
imp 1117 1288
imp 1289 89
imp 1290 89
imp 371 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
= 239 548
imp 1300 89
all 1301
imp 1302 89
+ 553 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1303 1309
imp 1310 89
= 7 623
imp 1312 89
all 1313
imp 1314 89
s 626
* 1316 5
s 1317
= 372 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 112
= 17 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
= 7 647
imp 1332 89
all 1333
imp 1334 89
s 427
+ 1336 1
= 1337 414
imp 1338 89
all 1339
imp 1340 89
imp 1341 191
= 420 427
imp 1343 89
all 1344
imp 1345 89
= 426 472
v n29
= 169 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 467
all 1353
all 1354
s 1153
* 1356 5
s 1357
= 471 1358
imp 1359 89
all 1360
imp 1361 89
* 1 1358
+ 1363 240
= 17 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1362 1369
imp 1370 89
imp 1371 89
imp 1355 1372
imp 1373 89
imp 1374 89
imp 442 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 582
imp 1384 89
imp 1385 89
imp 1347 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1346 1400
imp 1401 89
imp 1342 1402
imp 1403 89
imp 1404 617
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 739
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
* 748 871
s 1418
= 7 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 5
= 676 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 766
imp 1433 89
imp 1434 89
imp 1417 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 796
imp 1444 89
imp 1445 89
imp 336 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1335 1454
all 1455
imp 1456 89
imp 1331 1457
imp 1458 89
imp 1459 89
imp 371 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 796
imp 1469 89
imp 1470 89
imp 336 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1315 1479
all 1480
imp 1481 89
imp 1311 1482
imp 1483 89
imp 1484 89
imp 371 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
* 624 5
s 1494
= 372 1495
imp 1496 89
all 1497
imp 1498 89
* 1 1495
+ 1500 112
= 17 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1499 1506
imp 1507 89
= 7 414
imp 1509 89
all 1510
imp 1511 89
s 501
+ 1513 1
= 1514 414
imp 1515 89
all 1516
imp 1517 89
imp 1518 191
= 420 501
imp 1520 89
all 1521
imp 1522 89
= 426 871
= 169 472
imp 1525 89
all 1526
imp 1527 89
imp 1528 467
all 1529
all 1530
s 1151
* 1532 5
s 1533
= 471 1534
imp 1535 89
all 1536
imp 1537 89
* 1 1534
+ 1539 240
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1538 1545
imp 1546 89
imp 1547 89
imp 1531 1548
imp 1549 89
imp 1550 89
imp 442 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 582
imp 1560 89
imp 1561 89
imp 1524 1562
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
imp 1523 1576
imp 1577 89
imp 1519 1578
imp 1579 89
imp 1580 617
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 625 647
imp 1586 89
all 1587
imp 1588 89
imp 1589 191
+ 647 1
= 1591 623
imp 1592 89
all 1593
imp 1594 89
+ 501 112
= 1596 406
= 239 874
imp 1598 89
all 1599
imp 1600 89
+ 879 127
= 17 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1601 1607
imp 1608 89
imp 1609 89
imp 870 1610
imp 1611 89
imp 1612 89
imp 442 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 579
imp 1622 89
imp 1623 89
imp 675 1624
imp 1625 89
imp 1626 89
imp 1597 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1595 1641
imp 1642 89
imp 1590 1643
imp 1644 89
imp 1645 736
imp 1646 89
imp 1647 89
imp 1585 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
* 937 509
s 1657
= 7 1658
imp 1659 89
all 1660
imp 1661 89
* 1 1658
+ 1663 5
= 637 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1662 1669
imp 1670 89
imp 1671 766
imp 1672 89
imp 1673 89
imp 1656 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 796
imp 1683 89
imp 1684 89
imp 336 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1512 1693
all 1694
imp 1695 89
imp 1508 1696
imp 1697 89
imp 1698 89
imp 371 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
= 17 8
imp 1708 89
imp 1707 1709
imp 1710 89
imp 1711 89
imp 1493 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1299 1720
all 1721
all 1722
all 1723
all 1724
all 1725
all 1726
+ 510 1
= 1728 647
imp 1729 89
all 1730
imp 1731 89
imp 1732 191
= 1591 509
imp 1734 89
all 1735
imp 1736 89
= 1596 755
= 169 1151
imp 1739 89
all 1740
imp 1741 89
imp 1742 467
all 1743
all 1744
s 676
* 1746 5
s 1747
= 471 1748
imp 1749 89
all 1750
imp 1751 89
* 1 1748
+ 1753 240
= 17 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1752 1759
imp 1760 89
imp 1761 89
imp 1745 1762
imp 1763 89
imp 1764 89
imp 442 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 1624
imp 1774 89
imp 1775 89
imp 1738 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1737 1790
imp 1791 89
imp 1733 1792
imp 1793 89
= 647 604
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1799 610
imp 1798 612
imp 1801 89
imp 1800 1802
imp 1803 89
imp 1804 89
imp 1794 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
+ 1316 1
= 1811 623
imp 1812 89
all 1813
imp 1814 89
imp 1815 191
= 944 626
imp 1817 89
all 1818
imp 1819 89
= 949 637
= 471 685
imp 1822 89
all 1823
imp 1824 89
+ 690 240
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1825 1831
imp 1832 89
imp 1833 89
imp 683 1834
imp 1835 89
imp 1836 89
imp 442 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 1012
imp 1846 89
imp 1847 89
imp 1821 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1820 1862
imp 1863 89
imp 1816 1864
imp 1865 89
imp 1866 736
imp 1867 89
imp 1868 89
imp 1810 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
* 241 626
s 1878
= 7 1879
imp 1880 89
all 1881
imp 1882 89
* 1 1879
+ 1884 5
= 647 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
imp 1892 766
imp 1893 89
imp 1894 89
imp 1877 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 796
imp 1904 89
imp 1905 89
imp 336 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1121 1914
all 1915
imp 1916 89
imp 1117 1917
imp 1918 89
imp 1919 89
imp 371 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
= 1514 637
imp 1929 89
all 1930
imp 1931 89
imp 1932 191
+ 637 1
= 1934 501
imp 1935 89
all 1936
imp 1937 89
+ 411 112
= 1939 871
v n23
= 169 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 467
all 1946
all 1947
* 1336 5
s 1949
= 239 1950
imp 1951 89
all 1952
imp 1953 89
* 1 1950
+ 1955 127
= 17 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1954 1961
imp 1962 89
imp 1963 89
imp 1948 1964
imp 1965 89
imp 1966 89
imp 442 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 579
imp 1976 89
imp 1977 89
imp 1559 1978
imp 1979 89
imp 1980 89
imp 1940 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1938 1995
imp 1996 89
imp 1933 1997
imp 1998 89
= 637 604
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 2004 610
imp 2003 612
imp 2006 89
imp 2005 2007
imp 2008 89
imp 2009 89
imp 1999 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
= 1728 623
imp 2016 89
all 2017
imp 2018 89
imp 2019 191
= 944 509
imp 2021 89
all 2022
imp 2023 89
= 949 755
imp 1773 1012
imp 2026 89
imp 2027 89
imp 2025 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2024 2042
imp 2043 89
imp 2020 2044
imp 2045 89
imp 2046 736
imp 2047 89
imp 2048 89
imp 2015 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
* 241 509
s 2058
= 7 2059
imp 2060 89
all 2061
imp 2062 89
* 1 2059
+ 2064 5
= 637 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2063 2070
imp 2071 89
imp 2072 766
imp 2073 89
imp 2074 89
imp 2057 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 796
imp 2084 89
imp 2085 89
imp 336 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 1315 2094
all 2095
imp 2096 89
imp 1311 2097
imp 2098 89
imp 2099 89
imp 371 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
= 938 406
imp 2109 89
all 2110
imp 2111 89
imp 2112 191
+ 406 1
= 2114 425
imp 2115 89
all 2116
imp 2117 89
+ 647 112
= 2119 509
= 169 411
imp 2121 89
all 2122
imp 2123 89
imp 2124 467
all 2125
all 2126
* 1513 5
s 2128
= 239 2129
imp 2130 89
all 2131
imp 2132 89
* 1 2129
+ 2134 127
= 17 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
imp 2142 89
imp 2127 2143
imp 2144 89
imp 2145 89
imp 442 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 579
imp 2155 89
imp 2156 89
imp 985 2157
imp 2158 89
imp 2159 89
imp 2120 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2118 2174
imp 2175 89
imp 2113 2176
imp 2177 89
= 406 604
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2183 610
imp 2182 612
imp 2185 89
imp 2184 2186
imp 2187 89
imp 2188 89
imp 2178 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
+ 390 1
= 2195 414
imp 2196 89
all 2197
imp 2198 89
imp 2199 191
= 420 389
imp 2201 89
all 2202
imp 2203 89
= 426 626
= 169 755
imp 2206 89
all 2207
imp 2208 89
imp 2209 467
all 2210
all 2211
s 637
* 2213 5
s 2214
= 471 2215
imp 2216 89
all 2217
imp 2218 89
* 1 2215
+ 2220 240
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2219 2226
imp 2227 89
imp 2228 89
imp 2212 2229
imp 2230 89
imp 2231 89
imp 442 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 582
imp 2241 89
imp 2242 89
imp 2205 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2204 2257
imp 2258 89
imp 2200 2259
imp 2260 89
imp 2261 736
imp 2262 89
imp 2263 89
imp 2194 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
* 546 389
s 2273
= 7 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 5
= 406 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
imp 2287 766
imp 2288 89
imp 2289 89
imp 2272 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 1709
imp 2299 89
imp 2300 89
imp 2108 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 1928 2309
all 2310
all 2311
all 2312
all 2313
all 2314
all 2315
= 1728 414
imp 2317 89
all 2318
imp 2319 89
imp 2320 191
= 420 509
imp 2322 89
all 2323
imp 2324 89
= 426 755
imp 1773 582
imp 2327 89
imp 2328 89
imp 2326 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2325 2343
imp 2344 89
imp 2321 2345
imp 2346 89
imp 2347 617
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 739
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
* 748 626
s 2361
= 7 2362
imp 2363 89
all 2364
imp 2365 89
* 1 2362
+ 2367 5
= 647 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
imp 2375 766
imp 2376 89
imp 2377 89
imp 2360 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 796
imp 2387 89
imp 2388 89
imp 336 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 1121 2397
all 2398
imp 2399 89
imp 1117 2400
imp 2401 89
imp 2402 89
imp 371 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
= 625 509
imp 2412 89
all 2413
imp 2414 89
imp 2415 191
+ 509 1
= 2417 623
imp 2418 89
all 2419
imp 2420 89
+ 755 112
= 2422 406
= 239 1748
imp 2424 89
all 2425
imp 2426 89
+ 1753 127
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2435 89
imp 1745 2436
imp 2437 89
imp 2438 89
imp 442 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 579
imp 2448 89
imp 2449 89
imp 675 2450
imp 2451 89
imp 2452 89
imp 2423 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2421 2467
imp 2468 89
imp 2416 2469
imp 2470 89
imp 2471 736
imp 2472 89
imp 2473 89
imp 1585 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
* 1316 509
s 2483
= 7 2484
imp 2485 89
all 2486
imp 2487 89
* 1 2484
+ 2489 5
= 637 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
imp 2497 766
imp 2498 89
imp 2499 89
imp 2482 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 796
imp 2509 89
imp 2510 89
imp 336 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 1315 2519
all 2520
imp 2521 89
imp 1311 2522
imp 2523 89
imp 2524 89
imp 371 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
= 938 389
imp 2534 89
all 2535
imp 2536 89
imp 2537 191
+ 389 1
= 2539 425
imp 2540 89
all 2541
imp 2542 89
+ 626 112
= 2544 509
= 239 2215
imp 2546 89
all 2547
imp 2548 89
+ 2220 127
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
imp 2557 89
imp 2212 2558
imp 2559 89
imp 2560 89
imp 442 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 579
imp 2570 89
imp 2571 89
imp 985 2572
imp 2573 89
imp 2574 89
imp 2545 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2543 2589
imp 2590 89
imp 2538 2591
imp 2592 89
= 389 604
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2598 610
imp 2597 612
imp 2600 89
imp 2599 2601
imp 2602 89
imp 2603 89
imp 2593 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
s 414
+ 2610 1
= 2611 389
imp 2612 89
all 2613
imp 2614 89
imp 2615 191
= 2539 414
imp 2617 89
all 2618
imp 2619 89
= 2544 425
= 471 512
imp 2622 89
all 2623
imp 2624 89
+ 517 240
= 17 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2625 2631
imp 2632 89
imp 2633 89
imp 508 2634
imp 2635 89
imp 2636 89
imp 442 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 2572
imp 2646 89
imp 2647 89
imp 2621 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2620 2662
imp 2663 89
imp 2616 2664
imp 2665 89
imp 2666 736
imp 2667 89
imp 2668 89
imp 2609 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
* 624 389
s 2678
= 7 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 5
= 406 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
imp 2692 766
imp 2693 89
imp 2694 89
imp 2677 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 1709
imp 2704 89
imp 2705 89
imp 2533 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2411 2714
all 2715
all 2716
all 2717
all 2718
all 2719
all 2720
= 853 414
imp 2722 89
all 2723
imp 2724 89
imp 2725 191
= 420 647
imp 2727 89
all 2728
imp 2729 89
= 426 501
imp 899 582
imp 2732 89
imp 2733 89
imp 2731 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2730 2748
imp 2749 89
imp 2726 2750
imp 2751 89
imp 2752 617
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
= 625 425
imp 2758 89
all 2759
imp 2760 89
imp 2761 191
+ 425 1
= 2763 623
imp 2764 89
all 2765
imp 2766 89
+ 509 112
= 2768 406
= 239 960
imp 2770 89
all 2771
imp 2772 89
+ 965 127
= 17 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
imp 2781 89
imp 957 2782
imp 2783 89
imp 2784 89
imp 442 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 579
imp 2794 89
imp 2795 89
imp 675 2796
imp 2797 89
imp 2798 89
imp 2769 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2767 2813
imp 2814 89
imp 2762 2815
imp 2816 89
imp 2817 736
imp 2818 89
imp 2819 89
imp 2757 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
* 390 425
s 2829
= 7 2830
imp 2831 89
all 2832
imp 2833 89
* 1 2830
+ 2835 5
= 626 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2834 2841
imp 2842 89
imp 2843 766
imp 2844 89
imp 2845 89
imp 2828 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 796
imp 2855 89
imp 2856 89
imp 336 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 388 2865
all 2866
imp 2867 89
imp 384 2868
imp 2869 89
imp 2870 89
imp 371 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 191
all 2880
all 2881
all 2882
all 2883
all 2884
imp 186 89
imp 2886 204
all 2887
all 2888
= 169 0
imp 2890 89
all 2891
imp 2892 89
imp 2893 467
all 2894
all 2895
imp 442 89
imp 2896 2897
imp 2898 89
imp 2899 89
imp 442 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
= 356 6
imp 2909 89
all 2910
imp 2911 89
all 2912
= 356 17
imp 2914 89
all 2915
imp 2916 89
= 356 5
imp 2918 89
all 2919
imp 2920 89
= 356 69
imp 2922 89
all 2923
imp 2924 89
imp 2921 2925
imp 2917 2926
all 2927
all 2928
* 112 1
= 2930 17
imp 2931 89
all 2932
imp 2933 89
= 2930 69
imp 2935 89
all 2936
imp 2937 89
imp 2934 2938
all 2939
all 2940
all 2941
imp 173 108
all 2943
all 2944
= 25 69
imp 2946 89
all 2947
imp 2948 89
imp 2921 2949
all 2950
all 2951
= 8 112
imp 2953 89
all 2954
imp 2955 89
= 59 17
imp 2957 89
all 2958
imp 2959 89
imp 2956 2960
imp 2921 2961
all 2962
imp 121 89
imp 2963 2964
imp 2965 89
imp 2966 89
imp 2921 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
all 2972
all 2973
= 279 17
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 278 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
all 2984
all 2985
imp 316 307
all 2987
all 2988
all 2989
all 2990
imp 307 89
all 2992
imp 2993 89
all 2994
all 2995
all 2996
imp 2921 197
all 2998
* 5 5
* 5 3000
s 3001
= 58 3002
imp 3003 89
all 3004
imp 3005 89
imp 2921 3006
all 3007
* 112 17
* 3009 59
* 148 70
= 3010 3011
all 3012
all 3013
all 3014
all 3015
= 356 127
imp 3017 89
all 3018
imp 3019 89
= 8 127
imp 3021 89
all 3022
imp 3023 89
= 59 240
imp 3025 89
all 3026
imp 3027 89
imp 3024 3028
imp 2921 3029
all 3030
= 25 112
imp 3032 89
all 3033
imp 3034 89
* 168 240
s 3036
* 3037 5
* 261 240
s 3039
* 3040 1
s 3041
= 3038 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 234 3049
imp 3035 3050
imp 3031 3051
imp 3020 3052
all 3053
all 3054
all 3055
all 3056
s 70
* 5 3058
+ 3059 1
* 17 3060
s 3061
s 69
* 3063 3058
= 3062 3064
all 3065
all 3066
all 3067
= 59 112
imp 3069 89
all 3070
imp 3071 89
imp 204 3072
imp 2921 3073
all 3074
= 7 112
imp 3076 89
all 3077
imp 3078 89
* 6 127
s 3080
* 3081 1
* 323 17
s 3083
= 3082 3084
imp 3085 89
all 3086
imp 3087 89
imp 3079 3088
all 3089
imp 3090 89
all 3091
imp 3092 89
imp 3075 3093
imp 2917 3094
all 3095
all 3096
s 266
+ 3009 5
* 3098 3099
+ 17 3100
* 1 3099
+ 3102 17
* 3103 261
+ 3104 5
= 3101 3105
all 3106
all 3107
all 3108
all 3109
* 323 1
= 3111 5
imp 3112 89
all 3113
imp 3114 89
+ 240 5
= 3116 329
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 327 3121
imp 3122 89
imp 3115 3123
imp 336 3124
all 3125
all 3126
all 3127
all 3128
all 3129
= 356 112
imp 3131 89
all 3132
imp 3133 89
= 59 127
imp 3135 89
all 3136
imp 3137 89
imp 2956 3138
imp 2921 3139
all 3140
= 5 329
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 327 3146
imp 3147 89
= 169 240
imp 3149 89
all 3150
imp 3151 89
* 168 545
s 3153
= 7 3154
imp 3155 89
all 3156
imp 3157 89
* 1 3154
+ 3159 5
= 623 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3158 3165
imp 3166 89
= 112 3160
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3158 3172
imp 3173 89
imp 3167 3174
imp 3152 3175
all 3176
all 3177
imp 3178 89
imp 3148 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 2956 3184
imp 3141 3185
imp 3134 3186
all 3187
all 3188
all 3189
all 3190
imp 307 3024
all 3192
all 3193
all 3194
all 3195
= 128 5
imp 3197 89
all 3198
imp 3199 89
* 168 127
s 3201
= 7 3202
imp 3203 89
all 3204
imp 3205 89
* 1 3202
+ 3207 5
= 112 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3206 3213
imp 3214 89
imp 3167 3215
imp 3152 3216
all 3217
all 3218
imp 3219 89
all 3220
imp 3221 89
imp 3200 3222
imp 2963 3223
imp 2921 3224
all 3225
all 3226
all 3227
all 3228
s 246
= 372 3230
imp 3231 89
all 3232
imp 3233 89
* 1 3230
+ 3235 112
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
= 169 545
imp 3244 89
all 3245
imp 3246 89
* 168 623
s 3248
= 7 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 5
= 414 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
imp 3262 307
imp 3247 3263
all 3264
all 3265
imp 3266 89
imp 3243 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
all 3275
all 3276
all 3277
all 3278
* 168 414
s 3280
= 7 3281
imp 3282 89
all 3283
imp 3284 89
* 1 3281
+ 3286 5
= 389 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3285 3292
imp 3293 89
imp 3294 3167
imp 3152 3295
all 3296
all 3297
= 169 112
imp 3299 89
all 3300
imp 3301 89
= 240 3208
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3206 3307
imp 3308 89
imp 3309 3167
imp 3302 3310
imp 3298 3311
all 3312
all 3313
all 3314
all 3315
all 3316
all 3317
all 3318
imp 3247 467
all 3320
all 3321
imp 3243 89
imp 3322 3323
imp 3324 89
imp 3325 89
imp 442 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
= 169 546
imp 3335 89
all 3336
imp 3337 89
imp 3338 467
all 3339
all 3340
* 238 112
s 3342
+ 3343 1
= 3344 1104
imp 3345 89
all 3346
imp 3347 89
+ 1109 3342
= 17 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3348 3354
imp 3355 89
imp 3356 89
imp 3341 3357
imp 3358 89
imp 3359 89
imp 442 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3334 3368
all 3369
all 3370
imp 3334 89
all 3372
imp 3373 89
all 3374
imp 384 89
imp 2896 3376
imp 3377 89
imp 3378 89
imp 442 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
= 1 51
imp 3387 3388
all 3389
imp 1117 89
imp 3341 3391
imp 3392 89
imp 3393 89
imp 442 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
= 169 623
imp 3403 89
all 3404
imp 3405 89
imp 3406 467
all 3407
all 3408
* 241 5
s 3410
= 372 3411
imp 3412 89
all 3413
imp 3414 89
* 1 3411
+ 3416 112
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3415 3422
imp 3423 89
imp 3424 89
imp 3409 3425
imp 3426 89
imp 3427 89
imp 442 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
* 168 1
= 5 3437
imp 3438 89
imp 3436 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3402 3444
all 3445
all 3446
imp 3334 2921
all 3448
all 3449
= 239 3411
imp 3451 89
all 3452
imp 3453 89
+ 3416 127
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
imp 3462 89
imp 3409 3463
imp 3464 89
imp 3465 89
imp 442 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3436 104
imp 3474 3475
all 3476
all 3477
all 3478
= 625 545
imp 3480 89
all 3481
imp 3482 89
= 127 0
imp 3483 3484
+ 545 1
= 3486 623
imp 3487 89
all 3488
imp 3489 89
+ 389 112
= 3491 406
= 169 509
imp 3493 89
all 3494
imp 3495 89
imp 3496 467
all 3497
all 3498
= 239 1318
imp 3500 89
all 3501
imp 3502 89
+ 1323 127
= 17 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3503 3509
imp 3510 89
imp 3511 89
imp 3499 3512
imp 3513 89
imp 3514 89
imp 442 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
* 59 414
= 3524 17
imp 3525 89
imp 573 3526
imp 3527 89
imp 3528 89
imp 3523 3529
imp 3530 89
imp 3531 89
imp 675 3532
imp 3533 89
imp 3534 89
imp 3492 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3490 3549
imp 3550 89
imp 3485 3551
imp 3552 89
+ 240 112
= 3554 545
= 169 425
imp 3556 89
all 3557
imp 3558 89
imp 3559 467
all 3560
all 3561
= 471 392
imp 3563 89
all 3564
imp 3565 89
+ 397 240
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
imp 3574 89
imp 3562 3575
imp 3576 89
imp 3577 89
imp 442 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
= 169 406
imp 3587 89
all 3588
imp 3589 89
imp 3590 467
all 3591
all 3592
* 2610 5
s 3594
= 239 3595
imp 3596 89
all 3597
imp 3598 89
* 1 3595
+ 3600 127
= 17 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3599 3606
imp 3607 89
imp 3608 89
imp 3593 3609
imp 3610 89
imp 3611 89
imp 442 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 573 575
imp 3620 3621
imp 3586 3622
imp 3555 3623
imp 3553 3624
all 3625
all 3626
all 3627
all 3628
all 3629
all 3630
all 3631
= 372 17
imp 3633 89
all 3634
imp 3635 89
imp 3636 191
imp 3620 579
imp 3638 89
imp 3639 89
imp 3586 3640
imp 3641 89
imp 3642 89
imp 3555 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3035 3657
imp 3658 89
imp 3637 3659
imp 3660 89
imp 3661 191
imp 3636 3662
all 3663
all 3664
all 3665
= 239 112
imp 3667 89
all 3668
imp 3669 89
= 5 0
imp 3670 3671
= 113 127
imp 3673 89
all 3674
imp 3675 89
+ 545 112
= 3677 623
= 169 626
imp 3679 89
all 3680
imp 3681 89
imp 3682 467
all 3683
all 3684
= 471 1123
imp 3686 89
all 3687
imp 3688 89
+ 1128 240
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3689 3695
imp 3696 89
imp 3697 89
imp 3685 3698
imp 3699 89
imp 3700 89
imp 442 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
= 239 392
imp 3710 89
all 3711
imp 3712 89
+ 397 127
= 17 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 3721 89
imp 3562 3722
imp 3723 89
imp 3724 89
imp 442 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
* 59 240
= 3734 17
imp 3735 89
imp 573 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3741 89
imp 3709 3742
imp 3743 89
imp 3744 89
imp 3678 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3676 3759
imp 3760 89
imp 3672 3761
imp 3762 89
imp 3670 191
imp 3733 579
imp 3765 89
imp 3766 89
imp 3709 3767
imp 3768 89
imp 3769 89
imp 3678 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3676 3784
imp 3785 89
imp 3764 3786
imp 3787 89
imp 3788 104
imp 3763 3789
all 3790
all 3791
all 3792
all 3793
= 471 127
imp 3795 89
all 3796
imp 3797 89
imp 3798 191
= 128 240
imp 3800 89
all 3801
imp 3802 89
+ 623 112
= 3804 414
= 169 647
imp 3806 89
all 3807
imp 3808 89
imp 3809 467
all 3810
all 3811
* 937 5
s 3813
= 471 3814
imp 3815 89
all 3816
imp 3817 89
* 1 3814
+ 3819 240
= 17 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3818 3825
imp 3826 89
imp 3827 89
imp 3812 3828
imp 3829 89
imp 3830 89
imp 442 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
= 239 1123
imp 3840 89
all 3841
imp 3842 89
+ 1128 127
= 17 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3843 3849
imp 3850 89
imp 3851 89
imp 3685 3852
imp 3853 89
imp 3854 89
imp 442 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 579
imp 3864 89
imp 3865 89
imp 3839 3866
imp 3867 89
imp 3868 89
imp 3805 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3803 3883
imp 3884 89
imp 3799 3885
imp 3886 89
= 127 604
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3892 610
imp 3891 612
imp 3894 89
imp 3893 3895
imp 3896 89
imp 3897 89
imp 3887 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3892 104
imp 3891 3671
imp 3905 89
imp 3904 3906
imp 3907 89
imp 3908 89
imp 3887 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 104
imp 3903 3915
all 3916
all 3917
all 3918
all 3919
= 2611 545
imp 3921 89
all 3922
imp 3923 89
imp 3924 191
= 3486 414
imp 3926 89
all 3927
imp 3928 89
= 3491 425
imp 3523 579
imp 3931 89
imp 3932 89
imp 2645 3933
imp 3934 89
imp 3935 89
imp 3930 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3929 3950
imp 3951 89
imp 3925 3952
imp 3953 89
= 545 604
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3959 610
imp 3958 612
imp 3961 89
imp 3960 3962
imp 3963 89
imp 3964 89
imp 3954 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
= 471 545
imp 3971 89
all 3972
imp 3973 89
imp 3974 191
= 3486 240
imp 3976 89
all 3977
imp 3978 89
= 3491 414
imp 3839 3933
imp 3981 89
imp 3982 89
imp 3980 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3979 3997
imp 3998 89
imp 3975 3999
imp 4000 89
imp 4001 736
imp 4002 89
imp 4003 89
imp 3970 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4001 766
imp 4013 89
imp 4014 89
imp 3970 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 104
imp 4012 4024
all 4025
all 4026
all 4027
all 4028
all 4029
+ 748 1
= 4031 389
imp 4032 89
all 4033
imp 4034 89
imp 4035 191
= 2539 406
imp 4037 89
all 4038
imp 4039 89
= 2544 647
= 471 2129
imp 4042 89
all 4043
imp 4044 89
+ 2134 240
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
imp 4053 89
imp 2127 4054
imp 4055 89
imp 4056 89
imp 442 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 2572
imp 4066 89
imp 4067 89
imp 4041 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4040 4082
imp 4083 89
imp 4036 4084
imp 4085 89
imp 4086 2604
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
= 2611 623
imp 4092 89
all 4093
imp 4094 89
imp 4095 191
= 944 414
imp 4097 89
all 4098
imp 4099 89
= 949 425
imp 2645 1012
imp 4102 89
imp 4103 89
imp 4101 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4100 4118
imp 4119 89
imp 4096 4120
imp 4121 89
imp 4122 736
imp 4123 89
imp 4124 89
imp 4091 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
* 241 414
s 4134
= 7 4135
imp 4136 89
all 4137
imp 4138 89
* 1 4135
+ 4140 5
= 389 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
imp 4148 736
imp 4149 89
imp 4150 89
imp 4133 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4148 766
imp 4160 89
imp 4161 89
imp 4133 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 104
imp 4159 4171
all 4172
all 4173
all 4174
all 4175
all 4176
all 4177
all 4178
= 7 545
imp 4180 89
all 4181
imp 4182 89
+ 2213 1
= 4184 414
imp 4185 89
all 4186
imp 4187 89
imp 4188 191
= 420 637
imp 4190 89
all 4191
imp 4192 89
= 426 411
= 471 1950
imp 4195 89
all 4196
imp 4197 89
+ 1955 240
= 17 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4198 4204
imp 4205 89
imp 4206 89
imp 1948 4207
imp 4208 89
imp 4209 89
imp 442 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 582
imp 4219 89
imp 4220 89
imp 4194 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4193 4235
imp 4236 89
imp 4189 4237
imp 4238 89
imp 4239 617
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 1648
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
* 937 647
s 4253
= 7 4254
imp 4255 89
all 4256
imp 4257 89
* 1 4254
+ 4259 5
= 509 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4258 4265
imp 4266 89
imp 4267 766
imp 4268 89
imp 4269 89
imp 4252 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 796
imp 4279 89
imp 4280 89
imp 336 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4183 4289
all 4290
imp 4291 89
imp 3462 4292
imp 4293 89
imp 4294 89
imp 371 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 3424 4292
imp 4304 89
imp 4305 89
imp 371 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 104
imp 4303 4315
all 4316
all 4317
all 4318
all 4319
all 4320
all 4321
all 4322
s 624
* 4324 5
s 4325
= 471 4326
imp 4327 89
all 4328
imp 4329 89
* 1 4326
+ 4331 240
= 17 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4330 4337
imp 4338 89
= 7 2610
imp 4340 89
all 4341
imp 4342 89
imp 4343 1693
all 4344
imp 4345 89
imp 4339 4346
imp 4347 89
imp 4348 89
imp 371 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
= 239 1495
imp 4358 89
all 4359
imp 4360 89
+ 1500 127
= 17 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4361 4367
imp 4368 89
imp 4369 1696
imp 4370 89
imp 4371 89
imp 371 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 2298 1708
imp 4380 4381
imp 4357 4382
all 4383
all 4384
all 4385
all 4386
all 4387
all 4388
all 4389
all 4390
= 471 548
imp 4392 89
all 4393
imp 4394 89
+ 553 240
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4395 4401
imp 4402 89
s 1316
* 4404 5
s 4405
= 372 4406
imp 4407 89
all 4408
imp 4409 89
* 1 4406
+ 4411 112
= 17 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
= 7 648
imp 4420 89
all 4421
imp 4422 89
imp 4423 1454
all 4424
imp 4425 89
imp 4419 4426
imp 4427 89
imp 4428 89
imp 371 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 796
imp 4438 89
imp 4439 89
imp 336 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 1315 4448
all 4449
imp 4450 89
imp 4403 4451
imp 4452 89
imp 4453 89
imp 371 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 561 2097
imp 4463 89
imp 4464 89
imp 371 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 1708
imp 1493 4474
imp 4462 4475
all 4476
all 4477
all 4478
s 546
* 4480 5
s 4481
= 471 4482
imp 4483 89
all 4484
imp 4485 89
* 1 4482
+ 4487 240
= 17 4488
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 4486 4493
imp 4494 89
= 7 624
imp 4496 89
all 4497
imp 4498 89
imp 4499 4448
all 4500
imp 4501 89
imp 4495 4502
imp 4503 89
imp 4504 89
imp 371 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
= 239 4482
imp 4514 89
all 4515
imp 4516 89
+ 4487 127
= 17 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4499 1479
all 4526
imp 4527 89
imp 4525 4528
imp 4529 89
imp 4530 89
imp 371 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
= 372 4482
imp 4540 89
all 4541
imp 4542 89
+ 4487 112
= 17 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
imp 4499 2094
all 4552
imp 4553 89
imp 4551 4554
imp 4555 89
imp 4556 89
imp 371 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 1708
imp 4539 4566
imp 4513 4567
all 4568
all 4569
all 4570
imp 4479 4571
all 4572
= 471 358
imp 4574 89
all 4575
imp 4576 89
+ 363 240
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4577 4583
imp 4584 89
s 937
* 4586 5
s 4587
= 372 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 112
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
= 7 1316
imp 4602 89
all 4603
imp 4604 89
+ 1746 1
= 4606 414
imp 4607 89
all 4608
imp 4609 89
imp 4610 191
= 420 676
imp 4612 89
all 4613
imp 4614 89
= 426 1941
v n28
= 169 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 467
all 4622
all 4623
s 443
* 4625 5
s 4626
= 471 4627
imp 4628 89
all 4629
imp 4630 89
* 1 4627
+ 4632 240
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
imp 4640 89
imp 4624 4641
imp 4642 89
imp 4643 89
imp 442 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 582
imp 4653 89
imp 4654 89
imp 4616 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4615 4669
imp 4670 89
imp 4611 4671
imp 4672 89
imp 4673 617
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 739
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
* 748 411
s 4687
= 7 4688
imp 4689 89
all 4690
imp 4691 89
* 1 4688
+ 4693 5
= 871 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4692 4699
imp 4700 89
imp 4701 766
imp 4702 89
imp 4703 89
imp 4686 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 796
imp 4713 89
imp 4714 89
imp 336 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4605 4723
all 4724
imp 4725 89
imp 4601 4726
imp 4727 89
imp 4728 89
imp 371 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 796
imp 4738 89
imp 4739 89
imp 336 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 388 4748
all 4749
imp 4750 89
imp 4585 4751
imp 4752 89
imp 4753 89
imp 371 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
= 239 358
imp 4763 89
all 4764
imp 4765 89
+ 363 127
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
= 372 3814
imp 4775 89
all 4776
imp 4777 89
+ 3819 112
= 17 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
= 7 626
imp 4787 89
all 4788
imp 4789 89
imp 4790 4723
all 4791
imp 4792 89
imp 4786 4793
imp 4794 89
imp 4795 89
imp 371 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 796
imp 4805 89
imp 4806 89
imp 336 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 388 4815
all 4816
imp 4817 89
imp 4774 4818
imp 4819 89
imp 4820 89
imp 371 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
= 4184 509
imp 4830 89
all 4831
imp 4832 89
imp 4833 191
= 2417 637
imp 4835 89
all 4836
imp 4837 89
= 2422 411
imp 4218 2450
imp 4840 89
imp 4841 89
imp 4839 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4838 4856
imp 4857 89
imp 4834 4858
imp 4859 89
= 509 604
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4865 610
imp 4864 612
imp 4867 89
imp 4866 4868
imp 4869 89
imp 4870 89
imp 4860 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
= 853 623
imp 4877 89
all 4878
imp 4879 89
imp 4880 191
= 944 647
imp 4882 89
all 4883
imp 4884 89
= 949 501
imp 899 1012
imp 4887 89
imp 4888 89
imp 4886 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4885 4903
imp 4904 89
imp 4881 4905
imp 4906 89
imp 4907 736
imp 4908 89
imp 4909 89
imp 4876 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
* 241 647
s 4919
= 7 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 5
= 509 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
imp 4933 766
imp 4934 89
imp 4935 89
imp 4918 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 796
imp 4945 89
imp 4946 89
imp 336 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 388 4955
all 4956
imp 4957 89
imp 384 4958
imp 4959 89
imp 4960 89
imp 371 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 1708
imp 4829 4970
imp 4762 4971
all 4972
all 4973
all 4974
ind 4479
= 112 1
= 0 13
= 1 17
imp 388 1479
all 4980
imp 4981 89
imp 384 4982
imp 4983 89
imp 4984 89
imp 371 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 191
+ 1532 1
= 4995 414
imp 4996 89
all 4997
imp 4998 89
imp 4999 191
= 420 1151
imp 5001 89
all 5002
imp 5003 89
= 426 1161
v n30
= 169 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 467
all 5011
all 5012
s 4617
* 5014 5
s 5015
= 471 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 240
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
imp 5029 89
imp 5013 5030
imp 5031 89
imp 5032 89
imp 442 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 582
imp 5042 89
imp 5043 89
imp 5005 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5004 5058
imp 5059 89
imp 5000 5060
imp 5061 89
imp 5062 617
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 739
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
* 748 676
s 5076
= 7 5077
imp 5078 89
all 5079
imp 5080 89
* 1 5077
+ 5082 5
= 427 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5081 5088
imp 5089 89
imp 5090 766
imp 5091 89
imp 5092 89
imp 5075 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 796
imp 5102 89
imp 5103 89
imp 336 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 410 5112
all 5113
imp 5114 89
imp 405 5115
imp 5116 89
imp 5117 89
imp 371 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 796
imp 5127 89
imp 5128 89
imp 336 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 388 5137
all 5138
imp 5139 89
imp 384 5140
imp 5141 89
imp 5142 89
imp 371 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 191
all 5152
* 748 427
s 5154
= 7 5155
imp 5156 89
all 5157
imp 5158 89
* 1 5155
+ 5160 5
= 1151 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 5159 5166
imp 5167 89
imp 5168 766
imp 5169 89
imp 5170 89
imp 747 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 796
imp 5180 89
imp 5181 89
imp 336 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 410 5190
all 5191
imp 5192 89
imp 405 5193
imp 5194 89
imp 5195 89
imp 371 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 796
imp 5205 89
imp 5206 89
imp 336 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 388 5215
all 5216
imp 5217 89
imp 384 5218
imp 5219 89
imp 5220 89
imp 371 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 191
all 5230
all 5231
= 1941 757
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 754 5237
imp 5238 89
imp 5239 766
imp 5240 89
imp 5241 89
imp 747 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 796
imp 5251 89
imp 5252 89
imp 336 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 410 5261
all 5262
imp 5263 89
imp 405 5264
imp 5265 89
imp 5266 89
imp 371 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 796
imp 5276 89
imp 5277 89
imp 336 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 388 5286
all 5287
imp 5288 89
imp 384 5289
imp 5290 89
imp 5291 89
imp 371 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 191
all 5301
all 5302
all 5303
hyp
spec 851 545 5305
spec 5304 240 5306
spec 5232 127 5307
spec 5153 112 5308
spec 4994 5 5309
mp 4829 5310 5305
refl 5
law 5312
subst 4979 5 0 5311 5313
= 0 2
= 1 5
imp 388 2094
all 5317
imp 5318 89
imp 384 5319
imp 5320 89
imp 5321 89
imp 371 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 191
+ 958 1
= 5332 626
imp 5333 89
all 5334
imp 5335 89
imp 5336 191
= 632 755
imp 5338 89
all 5339
imp 5340 89
= 638 676
= 169 1161
imp 5343 89
all 5344
imp 5345 89
imp 5346 467
all 5347
all 5348
s 1941
* 5350 5
s 5351
= 471 5352
imp 5353 89
all 5354
imp 5355 89
* 1 5352
+ 5357 240
= 17 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 5356 5363
imp 5364 89
imp 5365 89
imp 5349 5366
imp 5367 89
imp 5368 89
imp 442 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 713
imp 5378 89
imp 5379 89
imp 5342 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5341 5394
imp 5395 89
imp 5337 5396
imp 5397 89
imp 5398 931
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 1036
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
* 241 637
s 5412
= 7 5413
imp 5414 89
all 5415
imp 5416 89
* 1 5413
+ 5418 5
= 501 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
imp 5426 766
imp 5427 89
imp 5428 89
imp 5411 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 796
imp 5438 89
imp 5439 89
imp 336 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 388 5448
all 5449
imp 5450 89
imp 384 5451
imp 5452 89
imp 5453 89
imp 371 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 191
all 5463
* 241 501
s 5465
= 7 5466
imp 5467 89
all 5468
imp 5469 89
* 1 5466
+ 5471 5
= 755 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5470 5477
imp 5478 89
imp 5479 766
imp 5480 89
imp 5481 89
imp 1044 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 796
imp 5491 89
imp 5492 89
imp 336 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 388 5501
all 5502
imp 5503 89
imp 384 5504
imp 5505 89
imp 5506 89
imp 371 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 191
all 5516
all 5517
= 411 1052
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 1050 5523
imp 5524 89
imp 5525 766
imp 5526 89
imp 5527 89
imp 1044 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 796
imp 5537 89
imp 5538 89
imp 336 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 388 5547
all 5548
imp 5549 89
imp 384 5550
imp 5551 89
imp 5552 89
imp 371 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 191
all 5562
all 5563
all 5564
spec 1100 545 5305
spec 5565 240 5566
spec 5518 127 5567
spec 5464 112 5568
spec 5331 1 5569
mp 4969 5570 5305
refl 1
law 5572
subst 5316 1 0 5571 5573
+ 0 0
= 1 5575
add0 0
law 5577
refl 5575
law 5579
subst 5576 5575 0 5578 5580
subst 5315 0 1 5574 5581
subst 4978 0 5 5314 5582
imp 388 4448
all 5584
imp 5585 89
imp 384 5586
imp 5587 89
imp 5588 89
imp 371 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 191
spec 5153 261 5308
spec 5598 17 5599
mp 4762 5600 5305
subst 4977 0 8 5583 5601
intro 5602
intro 5603
intro 5604
gen 5605
gen 5606
gen 5607
mp 4975 4976 5608
= 7 389
imp 5610 89
all 5611
imp 5612 89
s 510
* 5614 5
s 5615
= 372 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 112
= 17 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
= 7 2213
imp 5630 89
all 5631
imp 5632 89
+ 5350 1
= 5634 414
imp 5635 89
all 5636
imp 5637 89
imp 5638 191
= 420 1941
imp 5640 89
all 5641
imp 5642 89
= 426 443
v n31
= 169 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 467
all 5650
all 5651
s 1348
* 5653 5
s 5654
= 471 5655
imp 5656 89
all 5657
imp 5658 89
* 1 5655
+ 5660 240
= 17 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5659 5666
imp 5667 89
imp 5668 89
imp 5652 5669
imp 5670 89
imp 5671 89
imp 442 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 582
imp 5681 89
imp 5682 89
imp 5644 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5643 5697
imp 5698 89
imp 5639 5699
imp 5700 89
imp 5701 617
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 739
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 5171
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 796
imp 5723 89
imp 5724 89
imp 336 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5633 5733
all 5734
imp 5735 89
imp 5629 5736
imp 5737 89
imp 5738 89
imp 371 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 796
imp 5748 89
imp 5749 89
imp 336 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5613 5758
all 5759
imp 5760 89
imp 3608 5761
imp 5762 89
imp 5763 89
imp 371 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
s 390
* 5773 5
s 5774
= 372 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 112
= 17 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
= 7 748
imp 5789 89
all 5790
imp 5791 89
= 625 637
imp 5793 89
all 5794
imp 5795 89
imp 5796 191
= 1934 623
imp 5798 89
all 5799
imp 5800 89
= 1939 406
imp 675 1978
imp 5803 89
imp 5804 89
imp 5802 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5801 5819
imp 5820 89
imp 5797 5821
imp 5822 89
imp 5823 736
imp 5824 89
imp 5825 89
imp 622 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
* 648 501
s 5835
= 7 5836
imp 5837 89
all 5838
imp 5839 89
* 1 5836
+ 5841 5
= 755 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5840 5847
imp 5848 89
imp 5849 766
imp 5850 89
imp 5851 89
imp 5834 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 796
imp 5861 89
imp 5862 89
imp 336 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5792 5871
all 5872
imp 5873 89
imp 5788 5874
imp 5875 89
imp 5876 89
imp 371 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
= 127 8
imp 5886 89
imp 5885 5887
imp 5888 89
imp 5889 89
imp 5772 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
= 372 4326
imp 5898 89
all 5899
imp 5900 89
+ 4331 112
= 17 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 5901 5907
imp 5908 89
s 648
* 5910 5
s 5911
= 372 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 112
= 17 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
= 7 510
imp 5926 89
all 5927
imp 5928 89
imp 5929 5112
all 5930
imp 5931 89
imp 5925 5932
imp 5933 89
imp 5934 89
imp 371 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 796
imp 5944 89
imp 5945 89
imp 336 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 4343 5954
all 5955
imp 5956 89
imp 5909 5957
imp 5958 89
imp 5959 89
imp 371 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
s 2213
* 5969 5
s 5970
= 372 5971
imp 5972 89
all 5973
imp 5974 89
* 1 5971
+ 5976 112
= 17 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5975 5982
imp 5983 89
= 7 1513
imp 5985 89
all 5986
imp 5987 89
+ 473 1
= 5989 414
imp 5990 89
all 5991
imp 5992 89
imp 5993 191
= 420 472
imp 5995 89
all 5996
imp 5997 89
= 426 1153
v n32
= 169 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 467
all 6005
all 6006
s 5006
* 6008 5
s 6009
= 471 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 240
= 17 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
imp 6023 89
imp 6007 6024
imp 6025 89
imp 6026 89
imp 442 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 582
imp 6036 89
imp 6037 89
imp 5999 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 5998 6052
imp 6053 89
imp 5994 6054
imp 6055 89
imp 6056 617
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 739
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
* 748 1151
s 6070
= 7 6071
imp 6072 89
all 6073
imp 6074 89
* 1 6071
+ 6076 5
= 1941 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6075 6082
imp 6083 89
imp 6084 766
imp 6085 89
imp 6086 89
imp 6069 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 796
imp 6096 89
imp 6097 89
imp 336 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 5988 6106
all 6107
imp 6108 89
imp 5984 6109
imp 6110 89
imp 6111 89
imp 371 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 796
imp 6121 89
imp 6122 89
imp 336 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 410 6131
all 6132
imp 6133 89
imp 3721 6134
imp 6135 89
imp 6136 89
imp 371 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
s 748
* 6146 5
s 6147
= 372 6148
imp 6149 89
all 6150
imp 6151 89
* 1 6148
+ 6153 112
= 17 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6152 6159
imp 6160 89
= 7 937
imp 6162 89
all 6163
imp 6164 89
= 625 501
imp 6166 89
all 6167
imp 6168 89
imp 6169 191
+ 501 1
= 6171 623
imp 6172 89
all 6173
imp 6174 89
+ 871 112
= 6176 406
= 239 1534
imp 6178 89
all 6179
imp 6180 89
+ 1539 127
= 17 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6181 6187
imp 6188 89
imp 6189 89
imp 1531 6190
imp 6191 89
imp 6192 89
imp 442 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 579
imp 6202 89
imp 6203 89
imp 675 6204
imp 6205 89
imp 6206 89
imp 6177 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6175 6221
imp 6222 89
imp 6170 6223
imp 6224 89
imp 6225 736
imp 6226 89
imp 6227 89
imp 1215 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
* 510 755
s 6237
= 7 6238
imp 6239 89
all 6240
imp 6241 89
* 1 6238
+ 6243 5
= 411 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6242 6249
imp 6250 89
imp 6251 766
imp 6252 89
imp 6253 89
imp 6236 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 796
imp 6263 89
imp 6264 89
imp 336 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6165 6273
all 6274
imp 6275 89
imp 6161 6276
imp 6277 89
imp 6278 89
imp 371 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 1709
imp 6288 89
imp 6289 89
imp 6145 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 5968 6298
imp 1121 5758
all 6300
imp 6301 89
imp 1117 6302
imp 6303 89
imp 6304 89
imp 371 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
s 1513
* 6314 5
s 6315
= 372 6316
imp 6317 89
all 6318
imp 6319 89
* 1 6316
+ 6321 112
= 17 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6320 6327
imp 6328 89
= 7 958
imp 6330 89
all 6331
imp 6332 89
+ 1162 1
= 6334 414
imp 6335 89
all 6336
imp 6337 89
imp 6338 191
= 420 1161
imp 6340 89
all 6341
imp 6342 89
= 426 4617
v n33
= 169 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 467
all 6350
all 6351
s 5645
* 6353 5
s 6354
= 471 6355
imp 6356 89
all 6357
imp 6358 89
* 1 6355
+ 6360 240
= 17 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6359 6366
imp 6367 89
imp 6368 89
imp 6352 6369
imp 6370 89
imp 6371 89
imp 442 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 582
imp 6381 89
imp 6382 89
imp 6344 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6343 6397
imp 6398 89
imp 6339 6399
imp 6400 89
imp 6401 617
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 739
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
* 748 1941
s 6415
= 7 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 5
= 472 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
imp 6429 766
imp 6430 89
imp 6431 89
imp 6414 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 796
imp 6441 89
imp 6442 89
imp 336 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6333 6451
all 6452
imp 6453 89
imp 6329 6454
imp 6455 89
imp 6456 89
imp 371 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 796
imp 6466 89
imp 6467 89
imp 336 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 1315 6476
all 6477
imp 6478 89
imp 1311 6479
imp 6480 89
imp 6481 89
imp 371 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 4678 1648
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
* 937 411
s 6499
= 7 6500
imp 6501 89
all 6502
imp 6503 89
* 1 6500
+ 6505 5
= 871 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6504 6511
imp 6512 89
imp 6513 766
imp 6514 89
imp 6515 89
imp 6498 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 796
imp 6525 89
imp 6526 89
imp 336 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 4605 6535
all 6536
imp 6537 89
imp 4601 6538
imp 6539 89
imp 6540 89
imp 371 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 1709
imp 6550 89
imp 6551 89
imp 6490 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6313 6560
all 6561
imp 1140 6106
all 6563
imp 6564 89
imp 1136 6565
imp 6566 89
imp 6567 89
imp 371 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 796
imp 6577 89
imp 6578 89
imp 336 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 1121 6587
all 6588
imp 6589 89
imp 1117 6590
imp 6591 89
imp 6592 89
imp 371 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
+ 4625 1
= 6602 414
imp 6603 89
all 6604
imp 6605 89
imp 6606 191
= 420 443
imp 6608 89
all 6609
imp 6610 89
= 426 1348
v n34
= 169 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 467
all 6618
all 6619
s 6000
* 6621 5
s 6622
= 471 6623
imp 6624 89
all 6625
imp 6626 89
* 1 6623
+ 6628 240
= 17 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6627 6634
imp 6635 89
imp 6636 89
imp 6620 6637
imp 6638 89
imp 6639 89
imp 442 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 582
imp 6649 89
imp 6650 89
imp 6612 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6611 6665
imp 6666 89
imp 6607 6667
imp 6668 89
imp 6669 617
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 739
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
* 748 472
s 6683
= 7 6684
imp 6685 89
all 6686
imp 6687 89
* 1 6684
+ 6689 5
= 1161 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
imp 6697 766
imp 6698 89
imp 6699 89
imp 6682 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 796
imp 6709 89
imp 6710 89
imp 336 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 1335 6719
all 6720
imp 6721 89
imp 1331 6722
imp 6723 89
imp 6724 89
imp 371 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 796
imp 6734 89
imp 6735 89
imp 336 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 1315 6744
all 6745
imp 6746 89
imp 1311 6747
imp 6748 89
imp 6749 89
imp 371 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 1409 1648
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
* 937 871
s 6767
= 7 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 5
= 676 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
imp 6781 766
imp 6782 89
imp 6783 89
imp 6766 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 796
imp 6793 89
imp 6794 89
imp 336 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 1512 6803
all 6804
imp 6805 89
imp 1508 6806
imp 6807 89
imp 6808 89
imp 371 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 1709
imp 6818 89
imp 6819 89
imp 6758 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6601 6828
all 6829
all 6830
imp 1223 6432
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 796
imp 6840 89
imp 6841 89
imp 336 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 1140 6850
all 6851
imp 6852 89
imp 1136 6853
imp 6854 89
imp 6855 89
imp 371 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 796
imp 6865 89
imp 6866 89
imp 336 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 1121 6875
all 6876
imp 6877 89
imp 1117 6878
imp 6879 89
imp 6880 89
imp 371 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
* 748 1161
s 6890
= 7 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 5
= 443 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
imp 6904 766
imp 6905 89
imp 6906 89
imp 1417 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 796
imp 6916 89
imp 6917 89
imp 336 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 1335 6926
all 6927
imp 6928 89
imp 1331 6929
imp 6930 89
imp 6931 89
imp 371 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 796
imp 6941 89
imp 6942 89
imp 336 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 1315 6951
all 6952
imp 6953 89
imp 1311 6954
imp 6955 89
imp 6956 89
imp 371 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
* 937 676
s 6966
= 7 6967
imp 6968 89
all 6969
imp 6970 89
* 1 6967
+ 6972 5
= 427 6973
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 6971 6978
imp 6979 89
imp 6980 766
imp 6981 89
imp 6982 89
imp 1656 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 796
imp 6992 89
imp 6993 89
imp 336 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 1512 7002
all 7003
imp 7004 89
imp 1508 7005
imp 7006 89
imp 7007 89
imp 371 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 1709
imp 7017 89
imp 7018 89
imp 6965 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 6889 7027
all 7028
all 7029
all 7030
= 1161 1231
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 1229 7036
imp 7037 89
imp 7038 766
imp 7039 89
imp 7040 89
imp 1223 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 796
imp 7050 89
imp 7051 89
imp 336 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 1140 7060
all 7061
imp 7062 89
imp 1136 7063
imp 7064 89
imp 7065 89
imp 371 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 796
imp 7075 89
imp 7076 89
imp 336 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 1121 7085
all 7086
imp 7087 89
imp 1117 7088
imp 7089 89
imp 7090 89
imp 371 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
= 1153 1425
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 1423 7104
imp 7105 89
imp 7106 766
imp 7107 89
imp 7108 89
imp 1417 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 796
imp 7118 89
imp 7119 89
imp 336 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 1335 7128
all 7129
imp 7130 89
imp 1331 7131
imp 7132 89
imp 7133 89
imp 371 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 796
imp 7143 89
imp 7144 89
imp 336 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 1315 7153
all 7154
imp 7155 89
imp 1311 7156
imp 7157 89
imp 7158 89
imp 371 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
= 1151 1664
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 1662 7172
imp 7173 89
imp 7174 766
imp 7175 89
imp 7176 89
imp 1656 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 796
imp 7186 89
imp 7187 89
imp 336 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 1512 7196
all 7197
imp 7198 89
imp 1508 7199
imp 7200 89
imp 7201 89
imp 371 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 1709
imp 7211 89
imp 7212 89
imp 7167 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7099 7221
all 7222
all 7223
all 7224
all 7225
spec 1726 623 5305
spec 7226 545 7227
spec 7031 240 7228
spec 6831 238 7229
spec 6562 112 7230
spec 6299 17 7231
mp 4513 7232 5305
= 112 18
+ 112 17
= 127 7235
= 372 2129
imp 7237 89
all 7238
imp 7239 89
+ 2134 112
= 17 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
= 7 755
imp 7249 89
all 7250
imp 7251 89
imp 7252 6451
all 7253
imp 7254 89
imp 7248 7255
imp 7256 89
imp 7257 89
imp 371 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 796
imp 7267 89
imp 7268 89
imp 336 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 1140 7277
all 7278
imp 7279 89
imp 3851 7280
imp 7281 89
imp 7282 89
imp 371 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
= 625 755
imp 7292 89
all 7293
imp 7294 89
imp 7295 191
+ 755 1
= 7297 623
imp 7298 89
all 7299
imp 7300 89
+ 676 112
= 7302 406
= 239 5352
imp 7304 89
all 7305
imp 7306 89
+ 5357 127
= 17 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7307 7313
imp 7314 89
imp 7315 89
imp 5349 7316
imp 7317 89
imp 7318 89
imp 442 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 579
imp 7328 89
imp 7329 89
imp 675 7330
imp 7331 89
imp 7332 89
imp 7303 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7301 7347
imp 7348 89
imp 7296 7349
imp 7350 89
imp 7351 736
imp 7352 89
imp 7353 89
imp 4678 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
* 2213 411
s 7363
= 7 7364
imp 7365 89
all 7366
imp 7367 89
* 1 7364
+ 7369 5
= 871 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7368 7375
imp 7376 89
imp 7377 766
imp 7378 89
imp 7379 89
imp 7362 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 796
imp 7389 89
imp 7390 89
imp 336 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 4790 7399
all 7400
imp 7401 89
imp 4786 7402
imp 7403 89
imp 7404 89
imp 371 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
= 240 8
imp 7414 89
imp 7413 7415
imp 7416 89
imp 7417 89
imp 7291 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
+ 546 1
s 2610
* 7427 5
s 7428
= 7426 7429
imp 7430 89
all 7431
imp 7432 89
* 1 7429
+ 7434 545
= 17 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7433 7440
imp 7441 89
= 7 390
imp 7443 89
all 7444
imp 7445 89
= 372 512
imp 7447 89
all 7448
imp 7449 89
+ 517 112
= 17 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7450 7456
imp 7457 89
= 7 637
imp 7459 89
all 7460
imp 7461 89
imp 7462 5733
all 7463
imp 7464 89
imp 7458 7465
imp 7466 89
imp 7467 89
imp 371 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 796
imp 7477 89
imp 7478 89
imp 336 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7446 7487
all 7488
imp 7489 89
imp 7442 7490
imp 7491 89
imp 7492 89
imp 371 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
= 372 2215
imp 7502 89
all 7503
imp 7504 89
+ 2220 112
= 17 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7505 7511
imp 7512 89
= 7 501
imp 7514 89
all 7515
imp 7516 89
imp 7517 6106
all 7518
imp 7519 89
imp 7513 7520
imp 7521 89
imp 7522 89
imp 371 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 796
imp 7532 89
imp 7533 89
imp 336 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 5792 7542
all 7543
imp 7544 89
imp 5788 7545
imp 7546 89
imp 7547 89
imp 371 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
= 239 3814
imp 7557 89
all 7558
imp 7559 89
+ 3819 127
= 17 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7560 7566
imp 7567 89
= 372 960
imp 7569 89
all 7570
imp 7571 89
+ 965 112
= 17 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7572 7578
imp 7579 89
= 7 411
imp 7581 89
all 7582
imp 7583 89
imp 7584 6719
all 7585
imp 7586 89
imp 7580 7587
imp 7588 89
imp 7589 89
imp 371 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 796
imp 7599 89
imp 7600 89
imp 336 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 4790 7609
all 7610
imp 7611 89
imp 7568 7612
imp 7613 89
imp 7614 89
imp 371 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
= 625 411
imp 7624 89
all 7625
imp 7626 89
imp 7627 191
+ 411 1
= 7629 623
imp 7630 89
all 7631
imp 7632 89
+ 427 112
= 7634 406
= 239 475
imp 7636 89
all 7637
imp 7638 89
+ 480 127
= 17 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7639 7645
imp 7646 89
imp 7647 89
imp 470 7648
imp 7649 89
imp 7650 89
imp 442 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 579
imp 7660 89
imp 7661 89
imp 675 7662
imp 7663 89
imp 7664 89
imp 7635 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7633 7679
imp 7680 89
imp 7628 7681
imp 7682 89
imp 7683 736
imp 7684 89
imp 7685 89
imp 1409 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
* 1513 871
s 7695
= 7 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 5
= 676 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
imp 7709 766
imp 7710 89
imp 7711 89
imp 7694 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 796
imp 7721 89
imp 7722 89
imp 336 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 1335 7731
all 7732
imp 7733 89
imp 1331 7734
imp 7735 89
imp 7736 89
imp 371 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 1709
imp 7746 89
imp 7747 89
imp 7623 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7556 7756
imp 1121 7277
all 7758
imp 7759 89
imp 1117 7760
imp 7761 89
imp 7762 89
imp 371 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
= 372 685
imp 7772 89
all 7773
imp 7774 89
+ 690 112
= 17 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7775 7781
imp 7782 89
= 7 871
imp 7784 89
all 7785
imp 7786 89
+ 1356 1
= 7788 414
imp 7789 89
all 7790
imp 7791 89
imp 7792 191
= 420 1153
imp 7794 89
all 7795
imp 7796 89
= 426 5006
v n35
= 169 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 467
all 7804
all 7805
s 6345
* 7807 5
s 7808
= 471 7809
imp 7810 89
all 7811
imp 7812 89
* 1 7809
+ 7814 240
= 17 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7813 7820
imp 7821 89
imp 7822 89
imp 7806 7823
imp 7824 89
imp 7825 89
imp 442 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 582
imp 7835 89
imp 7836 89
imp 7798 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7797 7851
imp 7852 89
imp 7793 7853
imp 7854 89
imp 7855 617
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 739
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 6907
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 796
imp 7877 89
imp 7878 89
imp 336 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7787 7887
all 7888
imp 7889 89
imp 7783 7890
imp 7891 89
imp 7892 89
imp 371 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 796
imp 7902 89
imp 7903 89
imp 336 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 1315 7912
all 7913
imp 7914 89
imp 1311 7915
imp 7916 89
imp 7917 89
imp 371 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
= 372 650
imp 7927 89
all 7928
imp 7929 89
+ 655 112
= 17 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7930 7936
imp 7937 89
= 7 509
imp 7939 89
all 7940
imp 7941 89
imp 5067 1648
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 6983
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 796
imp 7959 89
imp 7960 89
imp 336 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7942 7969
all 7970
imp 7971 89
imp 7938 7972
imp 7973 89
imp 7974 89
imp 371 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 1709
imp 7984 89
imp 7985 89
imp 7926 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7771 7994
all 7995
imp 1140 6719
all 7997
imp 7998 89
imp 1136 7999
imp 8000 89
imp 8001 89
imp 371 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 796
imp 8011 89
imp 8012 89
imp 336 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 1121 8021
all 8022
imp 8023 89
imp 1117 8024
imp 8025 89
imp 8026 89
imp 371 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
+ 5014 1
= 8036 414
imp 8037 89
all 8038
imp 8039 89
imp 8040 191
= 420 4617
imp 8042 89
all 8043
imp 8044 89
= 426 5645
v n36
= 169 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 467
all 8052
all 8053
s 6613
* 8055 5
s 8056
= 471 8057
imp 8058 89
all 8059
imp 8060 89
* 1 8057
+ 8062 240
= 17 8063
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 8061 8068
imp 8069 89
imp 8070 89
imp 8054 8071
imp 8072 89
imp 8073 89
imp 442 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 582
imp 8083 89
imp 8084 89
imp 8046 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8045 8099
imp 8100 89
imp 8041 8101
imp 8102 89
imp 8103 617
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 739
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
* 748 443
s 8117
= 7 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 5
= 1153 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
imp 8131 766
imp 8132 89
imp 8133 89
imp 8116 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 796
imp 8143 89
imp 8144 89
imp 336 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 1335 8153
all 8154
imp 8155 89
imp 1331 8156
imp 8157 89
imp 8158 89
imp 371 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 796
imp 8168 89
imp 8169 89
imp 336 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 1315 8178
all 8179
imp 8180 89
imp 1311 8181
imp 8182 89
imp 8183 89
imp 371 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 5706 1648
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
* 937 427
s 8201
= 7 8202
imp 8203 89
all 8204
imp 8205 89
* 1 8202
+ 8207 5
= 1151 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
imp 8215 766
imp 8216 89
imp 8217 89
imp 8200 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 796
imp 8227 89
imp 8228 89
imp 336 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 1512 8237
all 8238
imp 8239 89
imp 1508 8240
imp 8241 89
imp 8242 89
imp 371 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 1709
imp 8252 89
imp 8253 89
imp 8192 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8035 8262
all 8263
all 8264
imp 1223 6907
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 796
imp 8274 89
imp 8275 89
imp 336 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 1140 8284
all 8285
imp 8286 89
imp 1136 8287
imp 8288 89
imp 8289 89
imp 371 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 796
imp 8299 89
imp 8300 89
imp 336 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 1121 8309
all 8310
imp 8311 89
imp 1117 8312
imp 8313 89
imp 8314 89
imp 371 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
* 748 1153
s 8324
= 7 8325
imp 8326 89
all 8327
imp 8328 89
* 1 8325
+ 8330 5
= 4617 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
imp 8338 766
imp 8339 89
imp 8340 89
imp 1417 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 796
imp 8350 89
imp 8351 89
imp 336 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 1335 8360
all 8361
imp 8362 89
imp 1331 8363
imp 8364 89
imp 8365 89
imp 371 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 796
imp 8375 89
imp 8376 89
imp 336 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 1315 8385
all 8386
imp 8387 89
imp 1311 8388
imp 8389 89
imp 8390 89
imp 371 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
* 937 1151
s 8400
= 7 8401
imp 8402 89
all 8403
imp 8404 89
* 1 8401
+ 8406 5
= 1941 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
imp 8414 766
imp 8415 89
imp 8416 89
imp 1656 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 796
imp 8426 89
imp 8427 89
imp 336 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 1512 8436
all 8437
imp 8438 89
imp 1508 8439
imp 8440 89
imp 8441 89
imp 371 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 1709
imp 8451 89
imp 8452 89
imp 8399 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8323 8461
all 8462
all 8463
all 8464
= 1153 1231
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 1229 8470
imp 8471 89
imp 8472 766
imp 8473 89
imp 8474 89
imp 1223 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 796
imp 8484 89
imp 8485 89
imp 336 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 1140 8494
all 8495
imp 8496 89
imp 1136 8497
imp 8498 89
imp 8499 89
imp 371 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 796
imp 8509 89
imp 8510 89
imp 336 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 1121 8519
all 8520
imp 8521 89
imp 1117 8522
imp 8523 89
imp 8524 89
imp 371 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
= 1348 1425
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 1423 8538
imp 8539 89
imp 8540 766
imp 8541 89
imp 8542 89
imp 1417 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 796
imp 8552 89
imp 8553 89
imp 336 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 1335 8562
all 8563
imp 8564 89
imp 1331 8565
imp 8566 89
imp 8567 89
imp 371 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 796
imp 8577 89
imp 8578 89
imp 336 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 1315 8587
all 8588
imp 8589 89
imp 1311 8590
imp 8591 89
imp 8592 89
imp 371 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
= 472 1664
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
imp 1662 8606
imp 8607 89
imp 8608 766
imp 8609 89
imp 8610 89
imp 1656 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 796
imp 8620 89
imp 8621 89
imp 336 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 1512 8630
all 8631
imp 8632 89
imp 1508 8633
imp 8634 89
imp 8635 89
imp 371 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 1709
imp 8645 89
imp 8646 89
imp 8601 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8533 8655
all 8656
all 8657
all 8658
all 8659
spec 1726 389 5305
spec 8660 414 8661
spec 8465 623 8662
spec 8265 545 8663
spec 7996 240 8664
spec 7757 112 8665
mp 7501 8666 5305
+ 127 112
= 240 8668
+ 240 127
= 545 8670
= 4995 427
imp 8672 89
all 8673
imp 8674 89
imp 8675 191
+ 427 1
= 8677 1151
imp 8678 89
all 8679
imp 8680 89
+ 472 112
= 8682 1161
= 239 1358
imp 8684 89
all 8685
imp 8686 89
+ 1363 127
= 17 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8687 8693
imp 8694 89
imp 8695 89
imp 1355 8696
imp 8697 89
imp 8698 89
imp 442 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 579
imp 8708 89
imp 8709 89
imp 5041 8710
imp 8711 89
imp 8712 89
imp 8683 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8681 8727
imp 8728 89
imp 8676 8729
imp 8730 89
= 427 604
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 8736 610
imp 8735 612
imp 8738 89
imp 8737 8739
imp 8740 89
imp 8741 89
imp 8731 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
= 4606 623
imp 8748 89
all 8749
imp 8750 89
imp 8751 191
= 944 676
imp 8753 89
all 8754
imp 8755 89
= 949 1941
imp 4652 1012
imp 8758 89
imp 8759 89
imp 8757 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8756 8774
imp 8775 89
imp 8752 8776
imp 8777 89
imp 8778 736
imp 8779 89
imp 8780 89
imp 8747 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
* 241 676
s 8790
= 7 8791
imp 8792 89
all 8793
imp 8794 89
* 1 8791
+ 8796 5
= 427 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8795 8802
imp 8803 89
imp 8804 766
imp 8805 89
imp 8806 89
imp 8789 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 796
imp 8816 89
imp 8817 89
imp 336 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 1335 8826
all 8827
imp 8828 89
imp 3511 8829
imp 8830 89
imp 8831 89
imp 371 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
= 5332 501
imp 8841 89
all 8842
imp 8843 89
imp 8844 191
= 6171 755
imp 8846 89
all 8847
imp 8848 89
= 6176 676
imp 5377 6204
imp 8851 89
imp 8852 89
imp 8850 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8849 8867
imp 8868 89
imp 8845 8869
imp 8870 89
= 501 604
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8876 610
imp 8875 612
imp 8878 89
imp 8877 8879
imp 8880 89
imp 8881 89
imp 8871 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 4860 736
imp 8888 89
imp 8889 89
imp 8887 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
* 1316 637
s 8899
= 7 8900
imp 8901 89
all 8902
imp 8903 89
* 1 8900
+ 8905 5
= 501 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 8904 8911
imp 8912 89
imp 8913 766
imp 8914 89
imp 8915 89
imp 8898 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
= 545 8
imp 8925 89
imp 8924 8926
imp 8927 89
imp 8928 89
imp 8840 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
= 625 6148
imp 8937 89
all 8938
imp 8939 89
+ 6153 623
= 17 8941
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 8940 8946
imp 8947 89
= 4606 871
imp 8949 89
all 8950
imp 8951 89
imp 8952 191
+ 871 1
= 8954 676
imp 8955 89
all 8956
imp 8957 89
+ 1151 112
= 8959 1941
= 239 1164
imp 8961 89
all 8962
imp 8963 89
+ 1169 127
= 17 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8964 8970
imp 8971 89
imp 8972 89
imp 1160 8973
imp 8974 89
imp 8975 89
imp 442 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 579
imp 8985 89
imp 8986 89
imp 4652 8987
imp 8988 89
imp 8989 89
imp 8960 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 8958 9004
imp 9005 89
imp 8953 9006
imp 9007 89
= 871 604
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 9013 610
imp 9012 612
imp 9015 89
imp 9014 9016
imp 9017 89
imp 9018 89
imp 9008 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
= 413 623
imp 9025 89
all 9026
imp 9027 89
imp 9028 191
= 944 411
imp 9030 89
all 9031
imp 9032 89
= 949 427
imp 500 1012
imp 9035 89
imp 9036 89
imp 9034 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9033 9051
imp 9052 89
imp 9029 9053
imp 9054 89
imp 9055 736
imp 9056 89
imp 9057 89
imp 9024 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
* 241 411
s 9067
= 7 9068
imp 9069 89
all 9070
imp 9071 89
* 1 9068
+ 9073 5
= 871 9074
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 9072 9079
imp 9080 89
imp 9081 766
imp 9082 89
imp 9083 89
imp 9066 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 9092 796
imp 9093 89
imp 9094 89
imp 336 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 6165 9103
all 9104
imp 9105 89
imp 8948 9106
imp 9107 89
imp 9108 89
imp 371 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
= 1337 676
imp 9118 89
all 9119
imp 9120 89
imp 9121 191
+ 676 1
= 9123 427
imp 9124 89
all 9125
imp 9126 89
+ 1941 112
= 9128 472
= 239 4627
imp 9130 89
all 9131
imp 9132 89
+ 4632 127
= 17 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 9133 9139
imp 9140 89
imp 9141 89
imp 4624 9142
imp 9143 89
imp 9144 89
imp 442 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 579
imp 9154 89
imp 9155 89
imp 1383 9156
imp 9157 89
imp 9158 89
imp 9129 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9127 9173
imp 9174 89
imp 9122 9175
imp 9176 89
= 676 604
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 9182 610
imp 9181 612
imp 9184 89
imp 9183 9185
imp 9186 89
imp 9187 89
imp 9177 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
= 1141 623
imp 9194 89
all 9195
imp 9196 89
imp 9197 191
= 944 871
imp 9199 89
all 9200
imp 9201 89
= 949 1151
imp 1189 1012
imp 9204 89
imp 9205 89
imp 9203 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9202 9220
imp 9221 89
imp 9198 9222
imp 9223 89
imp 9224 736
imp 9225 89
imp 9226 89
imp 9193 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
* 241 871
s 9236
= 7 9237
imp 9238 89
all 9239
imp 9240 89
* 1 9237
+ 9242 5
= 676 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9241 9248
imp 9249 89
imp 9250 766
imp 9251 89
imp 9252 89
imp 9235 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 796
imp 9262 89
imp 9263 89
imp 336 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 4605 9272
all 9273
imp 9274 89
imp 4601 9275
imp 9276 89
imp 9277 89
imp 371 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
= 5634 1151
imp 9287 89
all 9288
imp 9289 89
imp 9290 191
+ 1151 1
= 9292 1941
imp 9293 89
all 9294
imp 9295 89
+ 1161 112
= 9297 443
= 239 5016
imp 9299 89
all 9300
imp 9301 89
+ 5021 127
= 17 9303
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
imp 9302 9308
imp 9309 89
imp 9310 89
imp 5013 9311
imp 9312 89
imp 9313 89
imp 442 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 579
imp 9323 89
imp 9324 89
imp 5680 9325
imp 9326 89
imp 9327 89
imp 9298 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9296 9342
imp 9343 89
imp 9291 9344
imp 9345 89
= 1151 604
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9351 610
imp 9350 612
imp 9353 89
imp 9352 9354
imp 9355 89
imp 9356 89
imp 9346 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
= 1337 623
imp 9363 89
all 9364
imp 9365 89
imp 9366 191
= 944 427
imp 9368 89
all 9369
imp 9370 89
= 949 472
imp 1383 1012
imp 9373 89
imp 9374 89
imp 9372 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9371 9389
imp 9390 89
imp 9367 9391
imp 9392 89
imp 9393 736
imp 9394 89
imp 9395 89
imp 9362 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
* 241 427
s 9405
= 7 9406
imp 9407 89
all 9408
imp 9409 89
* 1 9406
+ 9411 5
= 1151 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9410 9417
imp 9418 89
imp 9419 766
imp 9420 89
imp 9421 89
imp 9404 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 796
imp 9431 89
imp 9432 89
imp 336 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 7942 9441
all 9442
imp 9443 89
imp 997 9444
imp 9445 89
imp 9446 89
imp 371 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
= 413 755
imp 9456 89
all 9457
imp 9458 89
imp 9459 191
= 7297 411
imp 9461 89
all 9462
imp 9463 89
= 7302 427
imp 500 7330
imp 9466 89
imp 9467 89
imp 9465 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9464 9482
imp 9483 89
imp 9460 9484
imp 9485 89
= 755 604
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 9491 610
imp 9490 612
imp 9493 89
imp 9492 9494
imp 9495 89
imp 9496 89
imp 9486 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 1999 736
imp 9503 89
imp 9504 89
imp 9502 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 5852
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 1709
imp 9522 89
imp 9523 89
imp 9455 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9286 9532
imp 1121 8826
all 9534
imp 9535 89
imp 1117 9536
imp 9537 89
imp 9538 89
imp 371 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
= 5989 1941
imp 9548 89
all 9549
imp 9550 89
imp 9551 191
+ 1941 1
= 9553 472
imp 9554 89
all 9555
imp 9556 89
+ 443 112
= 9558 1153
= 239 5655
imp 9560 89
all 9561
imp 9562 89
+ 5660 127
= 17 9564
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9563 9569
imp 9570 89
imp 9571 89
imp 5652 9572
imp 9573 89
imp 9574 89
imp 442 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 579
imp 9584 89
imp 9585 89
imp 6035 9586
imp 9587 89
imp 9588 89
imp 9559 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9557 9603
imp 9604 89
imp 9552 9605
imp 9606 89
= 1941 604
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
imp 9612 610
imp 9611 612
imp 9614 89
imp 9613 9615
imp 9616 89
imp 9617 89
imp 9607 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
= 4995 623
imp 9624 89
all 9625
imp 9626 89
imp 9627 191
= 944 1151
imp 9629 89
all 9630
imp 9631 89
= 949 1161
imp 5041 1012
imp 9634 89
imp 9635 89
imp 9633 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9632 9650
imp 9651 89
imp 9628 9652
imp 9653 89
imp 9654 736
imp 9655 89
imp 9656 89
imp 9623 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
* 241 1151
s 9666
= 7 9667
imp 9668 89
all 9669
imp 9670 89
* 1 9667
+ 9672 5
= 1941 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9671 9678
imp 9679 89
imp 9680 766
imp 9681 89
imp 9682 89
imp 9665 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 796
imp 9692 89
imp 9693 89
imp 336 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 1315 9702
all 9703
imp 9704 89
imp 1311 9705
imp 9706 89
imp 9707 89
imp 371 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
= 1141 411
imp 9717 89
all 9718
imp 9719 89
imp 9720 191
= 7629 871
imp 9722 89
all 9723
imp 9724 89
= 7634 1151
imp 1189 7662
imp 9727 89
imp 9728 89
imp 9726 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9725 9743
imp 9744 89
imp 9721 9745
imp 9746 89
= 411 604
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
imp 9752 610
imp 9751 612
imp 9754 89
imp 9753 9755
imp 9756 89
imp 9757 89
imp 9747 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
= 5332 414
imp 9764 89
all 9765
imp 9766 89
imp 9767 191
= 420 755
imp 9769 89
all 9770
imp 9771 89
= 426 676
imp 5377 582
imp 9774 89
imp 9775 89
imp 9773 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9772 9790
imp 9791 89
imp 9768 9792
imp 9793 89
imp 9794 736
imp 9795 89
imp 9796 89
imp 9763 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
* 546 755
s 9806
= 7 9807
imp 9808 89
all 9809
imp 9810 89
* 1 9807
+ 9812 5
= 411 9813
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
imp 9811 9818
imp 9819 89
imp 9820 766
imp 9821 89
imp 9822 89
imp 9805 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 1709
imp 9832 89
imp 9833 89
imp 9716 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9547 9842
all 9843
= 5634 647
imp 9845 89
all 9846
imp 9847 89
imp 9848 191
= 1591 1941
imp 9850 89
all 9851
imp 9852 89
= 1596 443
imp 5680 1624
imp 9855 89
imp 9856 89
imp 9854 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9853 9871
imp 9872 89
imp 9849 9873
imp 9874 89
imp 9875 1805
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 1869
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 9422
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 796
imp 9897 89
imp 9898 89
imp 336 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 1121 9907
all 9908
imp 9909 89
imp 1117 9910
imp 9911 89
imp 9912 89
imp 371 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
= 6334 637
imp 9922 89
all 9923
imp 9924 89
imp 9925 191
= 1934 1161
imp 9927 89
all 9928
imp 9929 89
= 1939 4617
imp 6380 1978
imp 9932 89
imp 9933 89
imp 9931 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9930 9948
imp 9949 89
imp 9926 9950
imp 9951 89
imp 9952 2010
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 2049
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
* 241 1941
s 9966
= 7 9967
imp 9968 89
all 9969
imp 9970 89
* 1 9967
+ 9972 5
= 472 9973
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 9971 9978
imp 9979 89
imp 9980 766
imp 9981 89
imp 9982 89
imp 9965 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 796
imp 9992 89
imp 9993 89
imp 336 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 1315 10002
all 10003
imp 10004 89
imp 1311 10005
imp 10006 89
imp 10007 89
imp 371 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
= 4606 406
imp 10017 89
all 10018
imp 10019 89
imp 10020 191
= 2114 676
imp 10022 89
all 10023
imp 10024 89
= 2119 1941
imp 4652 2157
imp 10027 89
imp 10028 89
imp 10026 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10025 10043
imp 10044 89
imp 10021 10045
imp 10046 89
imp 10047 2189
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 2264
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
* 546 411
s 10061
= 7 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 5
= 871 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
imp 10075 766
imp 10076 89
imp 10077 89
imp 10060 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 1709
imp 10087 89
imp 10088 89
imp 10016 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 9921 10097
all 10098
all 10099
imp 1877 9683
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 796
imp 10109 89
imp 10110 89
imp 336 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 1121 10119
all 10120
imp 10121 89
imp 1117 10122
imp 10123 89
imp 10124 89
imp 371 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
* 241 472
s 10134
= 7 10135
imp 10136 89
all 10137
imp 10138 89
* 1 10135
+ 10140 5
= 1161 10141
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
imp 10139 10146
imp 10147 89
imp 10148 766
imp 10149 89
imp 10150 89
imp 2057 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 796
imp 10160 89
imp 10161 89
imp 336 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 1315 10170
all 10171
imp 10172 89
imp 1311 10173
imp 10174 89
imp 10175 89
imp 371 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
* 546 871
s 10185
= 7 10186
imp 10187 89
all 10188
imp 10189 89
* 1 10186
+ 10191 5
= 676 10192
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
imp 10190 10197
imp 10198 89
imp 10199 766
imp 10200 89
imp 10201 89
imp 2272 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 1709
imp 10211 89
imp 10212 89
imp 10184 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10133 10221
all 10222
all 10223
all 10224
= 472 1885
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
imp 1883 10230
imp 10231 89
imp 10232 766
imp 10233 89
imp 10234 89
imp 1877 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 796
imp 10244 89
imp 10245 89
imp 336 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 1121 10254
all 10255
imp 10256 89
imp 1117 10257
imp 10258 89
imp 10259 89
imp 371 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
= 443 2065
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
imp 2063 10273
imp 10274 89
imp 10275 766
imp 10276 89
imp 10277 89
imp 2057 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 796
imp 10287 89
imp 10288 89
imp 336 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 1315 10297
all 10298
imp 10299 89
imp 1311 10300
imp 10301 89
imp 10302 89
imp 371 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
= 427 2280
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 2278 10316
imp 10317 89
imp 10318 766
imp 10319 89
imp 10320 89
imp 2272 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 1709
imp 10330 89
imp 10331 89
imp 10311 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10268 10340
all 10341
all 10342
all 10343
all 10344
spec 2315 425 5305
spec 10345 406 10346
spec 10225 389 10347
spec 10100 414 10348
spec 9844 623 10349
spec 9533 127 10350
mp 9117 10351 5305
+ 545 240
= 623 10353
+ 623 545
= 414 10355
= 389 1
= 10353 1
+ 135 25
+ 133 135
= 10360 1
+ 7235 8
+ 1 18
+ 414 623
= 10363 10364
= 1 8668
= 1 414
refl 623
law 10368
subst 10367 623 7235 5305 10369
refl 7235
law 10371
subst 10366 7235 623 10370 10372
= 420 10364
= 1 18
= 1 623
refl 545
law 10377
subst 10376 545 8 5305 10378
refl 8
law 10380
subst 10375 8 545 10379 10381
refl 10355
law 10383
subst 10374 545 8 10382 10384
subst 10365 623 7235 10373 10385
+ 17 112
+ 5 10387
+ 1 10388
+ 8668 18
= 1 10390
= 10390 1
+ 10387 13
+ 112 127
+ 5 17
+ 10394 10395
= 10396 1
+ 5 112
+ 1 10398
+ 17 10399
+ 17 127
+ 5 10401
+ 112 10402
= 10403 1
+ 17 10398
+ 1 10405
+ 112 10401
+ 5 10407
= 10408 8
+ 112 25
+ 17 113
= 10410 10411
+ 127 8
+ 5 128
= 10413 10414
all 10415
spec 34 17 5305
spec 10416 5 10417
spec 10412 112 10418
refl 10406
law 10420
subst 10409 10405 10388 10419 10421
+ 112 8
+ 5 113
= 10423 10424
spec 10416 1 10417
spec 10425 10398 10426
subst 10404 10406 10389 10422 10427
+ 112 13
+ 17 10429
+ 127 10395
+ 112 10431
= 10432 113
= 10431 1
+ 1 135
+ 5 133
= 10436 8
+ 1 127
= 128 10438
spec 15 112 5305
spec 10439 5 10440
refl 10435
law 10442
subst 10437 135 10398 10441 10443
+ 240 8
+ 240 1
+ 5 10446
= 10445 10447
all 10448
spec 34 112 5305
spec 10449 1 10450
spec 10415 5 10451
subst 10434 10435 10399 10444 10452
refl 10430
law 10454
subst 10433 10429 10399 10453 10455
+ 10394 1
+ 112 128
= 10457 10458
+ 127 5
+ 10460 1
= 10461 10413
all 10462
spec 23 17 5305
spec 10463 112 10464
spec 10459 13 10465
subst 10397 10430 10400 10456 10466
subst 10397 10400 10389 10428 10467
+ 10387 8
+ 10394 18
= 10470 10457
= 25 42
spec 15 5 5305
spec 10472 1 10473
refl 10469
law 10475
subst 10471 8 13 10474 10476
= 10390 10363
spec 10439 17 10440
refl 10362
law 10480
subst 10478 7235 10387 10479 10481
subst 10392 10469 10393 10477 10482
subst 10392 10393 10389 10468 10483
subst 10391 10362 10389 10484 10481
+ 10398 42
+ 10401 10398
= 10487 1
+ 1 10387
+ 5 10489
all 10425
spec 34 5 5305
spec 10491 1 10492
spec 32 10387 10493
+ 112 42
+ 5 10495
+ 127 10398
+ 17 10497
= 10498 25
= 10497 1
+ 1 7235
+ 5 8668
= 10502 8
refl 10501
law 10504
subst 10503 7235 10387 10479 10505
spec 10415 17 10451
subst 10500 10501 10489 10506 10507
refl 10496
law 10509
subst 10499 10495 10489 10508 10510
+ 10401 1
+ 17 128
= 10512 10513
= 159 10423
all 10515
spec 23 5 5305
spec 10516 112 10517
spec 10514 42 10518
subst 10488 10496 10490 10511 10519
subst 10488 10490 10389 10494 10520
+ 10398 25
+ 10401 135
= 10523 10512
+ 1 112
= 113 10525
spec 15 17 5305
spec 10526 1 10527
refl 10522
law 10529
subst 10524 25 42 10528 10530
= 10360 10435
refl 10359
law 10533
subst 10532 135 10398 10441 10534
subst 10361 10522 10486 10531 10535
subst 10361 10486 10389 10521 10536
subst 10361 10389 10362 10485 10537
subst 10361 10362 10355 10386 10538
+ 1 240
= 10540 10360
= 1 545
= 7426 1318
imp 10543 89
all 10544
imp 10545 89
+ 1323 545
= 17 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10546 10552
imp 10553 89
imp 1335 7912
all 10555
imp 10556 89
imp 10554 10557
imp 10558 89
imp 10559 89
imp 371 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
= 2611 1318
imp 10569 89
all 10570
imp 10571 89
+ 1323 414
= 17 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10572 10578
imp 10579 89
s 412
* 10581 5
s 10582
= 372 10583
imp 10584 89
all 10585
imp 10586 89
* 1 10583
+ 10588 112
= 17 10589
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 10587 10594
imp 10595 89
= 7 872
imp 10597 89
all 10598
imp 10599 89
imp 10600 7887
all 10601
imp 10602 89
imp 10596 10603
imp 10604 89
imp 10605 89
imp 371 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 796
imp 10615 89
imp 10616 89
imp 336 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 1335 10625
all 10626
imp 10627 89
imp 10580 10628
imp 10629 89
imp 10630 89
imp 371 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
= 2195 650
imp 10640 89
all 10641
imp 10642 89
+ 655 389
= 17 10644
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 10643 10649
imp 10650 89
s 872
* 10652 5
s 10653
= 372 10654
imp 10655 89
all 10656
imp 10657 89
* 1 10654
+ 10659 112
= 17 10660
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 10658 10665
imp 10666 89
= 7 1746
imp 10668 89
all 10669
imp 10670 89
imp 10671 8153
all 10672
imp 10673 89
imp 10667 10674
imp 10675 89
imp 10676 89
imp 371 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 796
imp 10686 89
imp 10687 89
imp 336 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 7942 10696
all 10697
imp 10698 89
imp 10651 10699
imp 10700 89
imp 10701 89
imp 371 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
= 625 650
imp 10711 89
all 10712
imp 10713 89
+ 655 623
= 17 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10714 10720
imp 10721 89
= 372 874
imp 10723 89
all 10724
imp 10725 89
+ 879 112
= 17 10727
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 10726 10732
imp 10733 89
= 7 676
imp 10735 89
all 10736
imp 10737 89
imp 10738 8153
all 10739
imp 10740 89
imp 10734 10741
imp 10742 89
imp 10743 89
imp 371 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
imp 10752 796
imp 10753 89
imp 10754 89
imp 336 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 7942 10763
all 10764
imp 10765 89
imp 10722 10766
imp 10767 89
imp 10768 89
imp 371 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 7938 9444
imp 10778 89
imp 10779 89
imp 371 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
= 545 128
imp 10788 10789
imp 10777 10790
imp 10710 10791
= 4031 512
imp 10793 89
all 10794
imp 10795 89
+ 517 406
= 17 10797
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10796 10802
imp 10803 89
s 1746
* 10805 5
s 10806
= 372 10807
imp 10808 89
all 10809
imp 10810 89
* 1 10807
+ 10812 112
= 17 10813
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 10811 10818
imp 10819 89
= 7 1336
imp 10821 89
all 10822
imp 10823 89
+ 5653 1
= 10825 414
imp 10826 89
all 10827
imp 10828 89
imp 10829 191
= 420 1348
imp 10831 89
all 10832
imp 10833 89
= 426 6000
v n37
= 169 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 467
all 10841
all 10842
s 7799
* 10844 5
s 10845
= 471 10846
imp 10847 89
all 10848
imp 10849 89
* 1 10846
+ 10851 240
= 17 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10850 10857
imp 10858 89
imp 10859 89
imp 10843 10860
imp 10861 89
imp 10862 89
imp 442 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 582
imp 10872 89
imp 10873 89
imp 10835 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10834 10888
imp 10889 89
imp 10830 10890
imp 10891 89
imp 10892 617
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 739
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 8341
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 796
imp 10914 89
imp 10915 89
imp 336 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10824 10924
all 10925
imp 10926 89
imp 10820 10927
imp 10928 89
imp 10929 89
imp 371 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 796
imp 10939 89
imp 10940 89
imp 336 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 7462 10949
all 10950
imp 10951 89
imp 10804 10952
imp 10953 89
imp 10954 89
imp 371 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
= 372 1748
imp 10964 89
all 10965
imp 10966 89
+ 1753 112
= 17 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10967 10973
imp 10974 89
= 7 427
imp 10976 89
all 10977
imp 10978 89
imp 10979 10924
all 10980
imp 10981 89
imp 10975 10982
imp 10983 89
imp 10984 89
imp 371 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 796
imp 10994 89
imp 10995 89
imp 336 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 7462 11004
all 11005
imp 11006 89
imp 525 11007
imp 11008 89
imp 11009 89
imp 371 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 7462 9702
all 11019
imp 11020 89
imp 7458 11021
imp 11022 89
imp 11023 89
imp 371 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
= 623 8
imp 11032 11033
imp 11018 11034
imp 10963 11035
all 11036
s 1336
* 11038 5
s 11039
= 372 11040
imp 11041 89
all 11042
imp 11043 89
* 1 11040
+ 11045 112
= 17 11046
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
imp 11044 11051
imp 11052 89
= 7 1532
imp 11054 89
all 11055
imp 11056 89
+ 6008 1
= 11058 414
imp 11059 89
all 11060
imp 11061 89
imp 11062 191
= 420 5006
imp 11064 89
all 11065
imp 11066 89
= 426 6345
v n38
= 169 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 467
all 11074
all 11075
s 8047
* 11077 5
s 11078
= 471 11079
imp 11080 89
all 11081
imp 11082 89
* 1 11079
+ 11084 240
= 17 11085
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 11083 11090
imp 11091 89
imp 11092 89
imp 11076 11093
imp 11094 89
imp 11095 89
imp 442 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 582
imp 11105 89
imp 11106 89
imp 11068 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11067 11121
imp 11122 89
imp 11063 11123
imp 11124 89
imp 11125 617
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 739
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
* 748 4617
s 11139
= 7 11140
imp 11141 89
all 11142
imp 11143 89
* 1 11140
+ 11145 5
= 1348 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 11144 11151
imp 11152 89
imp 11153 766
imp 11154 89
imp 11155 89
imp 11138 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 796
imp 11165 89
imp 11166 89
imp 336 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
imp 11057 11175
all 11176
imp 11177 89
imp 11053 11178
imp 11179 89
imp 11180 89
imp 371 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 796
imp 11190 89
imp 11191 89
imp 336 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 7517 11200
all 11201
imp 11202 89
imp 2228 11203
imp 11204 89
imp 11205 89
imp 371 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
= 372 1950
imp 11215 89
all 11216
imp 11217 89
+ 1955 112
= 17 11219
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
imp 11218 11224
imp 11225 89
= 7 1151
imp 11227 89
all 11228
imp 11229 89
imp 11230 11175
all 11231
imp 11232 89
imp 11226 11233
imp 11234 89
imp 11235 89
imp 371 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 796
imp 11245 89
imp 11246 89
imp 336 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 7517 11255
all 11256
imp 11257 89
imp 2557 11258
imp 11259 89
imp 11260 89
imp 371 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
= 6334 472
imp 11270 89
all 11271
imp 11272 89
imp 11273 191
+ 472 1
= 11275 1161
imp 11276 89
all 11277
imp 11278 89
+ 1153 112
= 11280 4617
= 239 6010
imp 11282 89
all 11283
imp 11284 89
+ 6015 127
= 17 11286
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
imp 11285 11291
imp 11292 89
imp 11293 89
imp 6007 11294
imp 11295 89
imp 11296 89
imp 442 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 11305 579
imp 11306 89
imp 11307 89
imp 6380 11308
imp 11309 89
imp 11310 89
imp 11281 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11279 11325
imp 11326 89
imp 11274 11327
imp 11328 89
= 472 604
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 11334 610
imp 11333 612
imp 11336 89
imp 11335 11337
imp 11338 89
imp 11339 89
imp 11329 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
= 5634 623
imp 11346 89
all 11347
imp 11348 89
imp 11349 191
= 944 1941
imp 11351 89
all 11352
imp 11353 89
= 949 443
imp 5680 1012
imp 11356 89
imp 11357 89
imp 11355 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11354 11372
imp 11373 89
imp 11350 11374
imp 11375 89
imp 11376 736
imp 11377 89
imp 11378 89
imp 11345 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 9983
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 796
imp 11396 89
imp 11397 89
imp 336 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 7517 11406
all 11407
imp 11408 89
imp 7513 11409
imp 11410 89
imp 11411 89
imp 371 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 1708
imp 11269 11421
imp 11214 11422
all 11423
all 11424
spec 11425 240 5305
spec 11037 112 11426
spec 10792 5 11427
mp 10639 11428 5305
mp 10568 11429 5305
mp 8840 11430 5305
refl 240
law 11432
subst 10542 240 135 11431 11433
= 134 10360
= 1 240
= 625 871
imp 11437 89
all 11438
imp 11439 89
imp 11440 191
= 8954 623
imp 11442 89
all 11443
imp 11444 89
= 8959 406
imp 675 8987
imp 11447 89
imp 11448 89
imp 11446 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11445 11463
imp 11464 89
imp 11441 11465
imp 11466 89
imp 11467 736
imp 11468 89
imp 11469 89
imp 5067 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
* 958 676
s 11479
= 7 11480
imp 11481 89
all 11482
imp 11483 89
* 1 11480
+ 11485 5
= 427 11486
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
imp 11484 11491
imp 11492 89
imp 11493 766
imp 11494 89
imp 11495 89
imp 11478 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 796
imp 11505 89
imp 11506 89
imp 336 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 7942 11515
all 11516
imp 11517 89
imp 663 11518
imp 11519 89
imp 11520 89
imp 371 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
= 625 5912
imp 11530 89
all 11531
imp 11532 89
+ 5917 623
= 17 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 11533 11539
imp 11540 89
imp 5929 11515
all 11542
imp 11543 89
imp 11541 11544
imp 11545 89
imp 11546 89
imp 371 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
= 2611 5616
imp 11556 89
all 11557
imp 11558 89
+ 5621 414
= 17 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
= 625 676
imp 11568 89
all 11569
imp 11570 89
imp 11571 191
= 9123 623
imp 11573 89
all 11574
imp 11575 89
= 9128 406
imp 675 9156
imp 11578 89
imp 11579 89
imp 11577 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11576 11594
imp 11595 89
imp 11572 11596
imp 11597 89
imp 11598 736
imp 11599 89
imp 11600 89
imp 5706 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
* 412 427
s 11610
= 7 11611
imp 11612 89
all 11613
imp 11614 89
* 1 11611
+ 11616 5
= 1151 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 11615 11622
imp 11623 89
imp 11624 766
imp 11625 89
imp 11626 89
imp 11609 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 796
imp 11636 89
imp 11637 89
imp 336 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 5633 11646
all 11647
imp 11648 89
imp 11567 11649
imp 11650 89
imp 11651 89
imp 371 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
= 7426 512
imp 11661 89
all 11662
imp 11663 89
+ 517 545
= 17 11665
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 11664 11670
imp 11671 89
imp 7462 11646
all 11673
imp 11674 89
imp 11672 11675
imp 11676 89
imp 11677 89
imp 371 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
= 240 113
imp 9521 11687
imp 11686 11688
imp 11660 11689
= 2195 5971
imp 11691 89
all 11692
imp 11693 89
+ 5976 389
= 17 11695
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
imp 11694 11700
imp 11701 89
= 625 427
imp 11703 89
all 11704
imp 11705 89
imp 11706 191
= 8677 623
imp 11708 89
all 11709
imp 11710 89
= 8682 406
imp 675 8710
imp 11713 89
imp 11714 89
imp 11712 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11711 11729
imp 11730 89
imp 11707 11731
imp 11732 89
imp 11733 736
imp 11734 89
imp 11735 89
imp 6061 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
* 872 1151
s 11745
= 7 11746
imp 11747 89
all 11748
imp 11749 89
* 1 11746
+ 11751 5
= 1941 11752
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
imp 11750 11757
imp 11758 89
imp 11759 766
imp 11760 89
imp 11761 89
imp 11744 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 796
imp 11771 89
imp 11772 89
imp 336 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 5988 11781
all 11782
imp 11783 89
imp 11702 11784
imp 11785 89
imp 11786 89
imp 371 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 7517 11781
all 11796
imp 11797 89
imp 2557 11798
imp 11799 89
imp 11800 89
imp 371 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 8871 736
imp 11810 89
imp 11811 89
imp 9763 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 6254
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 8925
imp 11809 11829
imp 11795 11830
all 11831
= 471 6316
imp 11833 89
all 11834
imp 11835 89
+ 6321 240
= 17 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 11836 11842
imp 11843 89
= 625 1151
imp 11845 89
all 11846
imp 11847 89
imp 11848 191
= 9292 623
imp 11850 89
all 11851
imp 11852 89
= 9297 406
imp 675 9325
imp 11855 89
imp 11856 89
imp 11854 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11853 11871
imp 11872 89
imp 11849 11873
imp 11874 89
imp 11875 736
imp 11876 89
imp 11877 89
imp 6406 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
* 1746 1941
s 11887
= 7 11888
imp 11889 89
all 11890
imp 11891 89
* 1 11888
+ 11893 5
= 472 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11892 11899
imp 11900 89
imp 11901 766
imp 11902 89
imp 11903 89
imp 11886 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11912 796
imp 11913 89
imp 11914 89
imp 336 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 6333 11923
all 11924
imp 11925 89
imp 11844 11926
imp 11927 89
imp 11928 89
imp 371 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 7252 11923
all 11938
imp 11939 89
imp 2142 11940
imp 11941 89
imp 11942 89
imp 371 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 9486 736
imp 11952 89
imp 11953 89
imp 9024 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 11962 7380
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 1708
imp 11951 11971
imp 11937 11972
all 11973
all 11974
s 958
* 11976 5
s 11977
= 471 11978
imp 11979 89
all 11980
imp 11981 89
* 1 11978
+ 11983 240
= 17 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11982 11989
imp 11990 89
= 7 412
imp 11992 89
all 11993
imp 11994 89
imp 6674 1648
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
* 937 472
s 12004
= 7 12005
imp 12006 89
all 12007
imp 12008 89
* 1 12005
+ 12010 5
= 1161 12011
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 12009 12016
imp 12017 89
imp 12018 766
imp 12019 89
imp 12020 89
imp 12003 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 796
imp 12030 89
imp 12031 89
imp 336 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 11995 12040
all 12041
imp 12042 89
imp 11991 12043
imp 12044 89
imp 12045 89
imp 371 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 7584 12040
all 12055
imp 12056 89
imp 2781 12057
imp 12058 89
imp 12059 89
imp 371 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 1210 736
imp 12069 89
imp 12070 89
imp 9193 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12079 10202
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 1708
imp 12068 12088
imp 12054 12089
all 12090
all 12091
all 12092
imp 7860 1648
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
* 937 1161
s 12102
= 7 12103
imp 12104 89
all 12105
imp 12106 89
* 1 12103
+ 12108 5
= 443 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 12107 12114
imp 12115 89
imp 12116 766
imp 12117 89
imp 12118 89
imp 12101 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 796
imp 12128 89
imp 12129 89
imp 336 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 4343 12138
all 12139
imp 12140 89
imp 4339 12141
imp 12142 89
imp 12143 89
imp 371 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 1512 12138
all 12153
imp 12154 89
imp 4369 12155
imp 12156 89
imp 12157 89
imp 371 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
= 4995 406
imp 12167 89
all 12168
imp 12169 89
imp 12170 191
= 2114 1151
imp 12172 89
all 12173
imp 12174 89
= 2119 1161
imp 5041 2157
imp 12177 89
imp 12178 89
imp 12176 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12175 12193
imp 12194 89
imp 12171 12195
imp 12196 89
imp 12197 2189
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 2264
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
* 546 676
s 12211
= 7 12212
imp 12213 89
all 12214
imp 12215 89
* 1 12212
+ 12217 5
= 427 12218
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 12216 12223
imp 12224 89
imp 12225 766
imp 12226 89
imp 12227 89
imp 12210 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12236 1708
imp 12166 12237
imp 12152 12238
all 12239
all 12240
all 12241
all 12242
* 937 443
s 12244
= 7 12245
imp 12246 89
all 12247
imp 12248 89
* 1 12245
+ 12250 5
= 1153 12251
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 12249 12256
imp 12257 89
imp 12258 766
imp 12259 89
imp 12260 89
imp 1656 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 12269 796
imp 12270 89
imp 12271 89
imp 336 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 4343 12280
all 12281
imp 12282 89
imp 4339 12283
imp 12284 89
imp 12285 89
imp 371 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 1512 12280
all 12295
imp 12296 89
imp 4369 12297
imp 12298 89
imp 12299 89
imp 371 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
* 546 427
s 12309
= 7 12310
imp 12311 89
all 12312
imp 12313 89
* 1 12310
+ 12315 5
= 1151 12316
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 12314 12321
imp 12322 89
imp 12323 766
imp 12324 89
imp 12325 89
imp 2272 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 12334 1708
imp 12308 12335
imp 12294 12336
all 12337
all 12338
all 12339
all 12340
all 12341
= 4617 1664
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 1662 12347
imp 12348 89
imp 12349 766
imp 12350 89
imp 12351 89
imp 1656 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 796
imp 12361 89
imp 12362 89
imp 336 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 4343 12371
all 12372
imp 12373 89
imp 4339 12374
imp 12375 89
imp 12376 89
imp 371 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 1512 12371
all 12386
imp 12387 89
imp 4369 12388
imp 12389 89
imp 12390 89
imp 371 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
= 1941 2280
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
imp 2278 12404
imp 12405 89
imp 12406 766
imp 12407 89
imp 12408 89
imp 2272 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
imp 12417 1708
imp 12399 12418
imp 12385 12419
all 12420
all 12421
all 12422
all 12423
all 12424
all 12425
spec 4390 647 5305
spec 12426 626 12427
spec 12342 425 12428
spec 12243 406 12429
spec 12093 389 12430
spec 11975 127 12431
spec 11832 17 12432
spec 11690 1 12433
mp 11555 12434 5305
mp 11529 12435 5305
mp 8924 12436 5305
refl 127
law 12438
subst 11436 127 25 12437 12439
subst 11435 25 127 12440 10534
subst 10541 135 240 11434 12441
subst 10358 10359 10355 10539 12442
subst 10357 8670 10355 12443 5305
intro 12444
mp 8925 5305 5305
intro 12446
intro 12447
mp 8927 5305 12448
intro 12449
dne 12450
mp 8925 12445 12451
intro 12452
mp 8924 5305 5305
intro 12454
intro 12455
mp 8927 5305 12456
intro 12457
dne 12458
mp 8924 12453 12459
intro 12460
mp 8928 5305 5305
intro 12462
intro 12463
mp 8930 5305 12464
intro 12465
dne 12466
mp 8928 12461 12467
intro 12468
mp 8840 5305 5305
intro 12470
intro 12471
mp 8930 5305 12472
intro 12473
dne 12474
mp 8840 12469 12475
intro 12476
mp 8931 12477 5305
mp 10356 5305 12478
intro 12479
gen 12480
mp 8933 5305 12481
intro 12482
dne 12483
mp 10354 5305 12484
intro 12485
gen 12486
mp 8936 10352 12487
intro 12488
dne 12489
intro 12490
mp 7414 5305 5305
intro 12492
intro 12493
mp 7416 5305 12494
intro 12495
dne 12496
mp 7414 12491 12497
intro 12498
mp 7413 5305 5305
intro 12500
intro 12501
mp 7416 5305 12502
intro 12503
dne 12504
mp 7413 12499 12505
intro 12506
mp 7417 5305 5305
intro 12508
intro 12509
mp 7419 5305 12510
intro 12511
dne 12512
mp 7417 12507 12513
intro 12514
mp 7291 5305 5305
intro 12516
intro 12517
mp 7419 5305 12518
intro 12519
dne 12520
mp 7291 12515 12521
intro 12522
mp 7420 12523 5305
mp 8671 5305 12524
intro 12525
gen 12526
mp 7422 5305 12527
intro 12528
dne 12529
mp 8669 5305 12530
intro 12531
gen 12532
mp 7425 8667 12533
intro 12534
dne 12535
intro 12536
mp 5886 5305 5305
intro 12538
intro 12539
mp 5888 5305 12540
intro 12541
dne 12542
mp 5886 12537 12543
intro 12544
mp 5885 5305 5305
intro 12546
intro 12547
mp 5888 5305 12548
intro 12549
dne 12550
mp 5885 12545 12551
intro 12552
mp 5889 5305 5305
intro 12554
intro 12555
mp 5891 5305 12556
intro 12557
dne 12558
mp 5889 12553 12559
intro 12560
mp 5772 5305 5305
intro 12562
intro 12563
mp 5891 5305 12564
intro 12565
dne 12566
mp 5772 12561 12567
intro 12568
mp 5892 12569 5305
mp 7236 5305 12570
intro 12571
gen 12572
mp 5894 5305 12573
intro 12574
dne 12575
mp 7234 5305 12576
intro 12577
gen 12578
mp 5897 7233 12579
intro 12580
dne 12581
intro 12582
intro 12583
intro 12584
gen 12585
gen 12586
gen 12587
intro 12588
gen 12589
mp 4573 5609 12590
gen 12591
gen 12592
gen 12593
gen 12594
intro 12595
imp 410 5871
all 12597
imp 12598 89
imp 3721 12599
imp 12600 89
imp 12601 89
imp 371 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 2178 736
imp 12611 89
imp 12612 89
imp 936 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
* 2610 425
s 12622
= 7 12623
imp 12624 89
all 12625
imp 12626 89
* 1 12623
+ 12628 5
= 626 12629
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
imp 12627 12634
imp 12635 89
imp 12636 766
imp 12637 89
imp 12638 89
imp 12621 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 12647 5887
imp 12648 89
imp 12649 89
imp 12610 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
= 372 7429
imp 12658 89
all 12659
imp 12660 89
+ 7434 112
= 17 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 12661 12667
imp 12668 89
imp 9794 617
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 2474
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 8916
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 796
imp 12691 89
imp 12692 89
imp 336 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 7446 12701
all 12702
imp 12703 89
imp 12669 12704
imp 12705 89
imp 12706 89
imp 371 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
imp 1140 6273
all 12716
imp 12717 89
imp 3851 12718
imp 12719 89
imp 12720 89
imp 371 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
= 1811 425
imp 12730 89
all 12731
imp 12732 89
imp 12733 191
= 2763 626
imp 12735 89
all 12736
imp 12737 89
= 2768 637
imp 1845 2796
imp 12740 89
imp 12741 89
imp 12739 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12738 12756
imp 12757 89
imp 12734 12758
imp 12759 89
imp 12760 736
imp 12761 89
imp 12762 89
imp 1810 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
* 390 626
s 12772
= 7 12773
imp 12774 89
all 12775
imp 12776 89
* 1 12773
+ 12778 5
= 647 12779
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
imp 12777 12784
imp 12785 89
imp 12786 766
imp 12787 89
imp 12788 89
imp 12771 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 1709
imp 12798 89
imp 12799 89
imp 12729 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12715 12808
imp 1121 5871
all 12810
imp 12811 89
imp 1117 12812
imp 12813 89
imp 12814 89
imp 371 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 1315 7399
all 12824
imp 12825 89
imp 1311 12826
imp 12827 89
imp 12828 89
imp 371 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
= 4184 389
imp 12838 89
all 12839
imp 12840 89
imp 12841 191
= 2539 637
imp 12843 89
all 12844
imp 12845 89
= 2544 411
imp 4218 2572
imp 12848 89
imp 12849 89
imp 12847 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12846 12864
imp 12865 89
imp 12842 12866
imp 12867 89
imp 12868 2604
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
= 2611 626
imp 12874 89
all 12875
imp 12876 89
imp 12877 191
= 632 414
imp 12879 89
all 12880
imp 12881 89
= 638 425
imp 2645 713
imp 12884 89
imp 12885 89
imp 12883 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 12882 12900
imp 12901 89
imp 12878 12902
imp 12903 89
imp 12904 736
imp 12905 89
imp 12906 89
imp 12873 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
* 748 647
s 12916
= 7 12917
imp 12918 89
all 12919
imp 12920 89
* 1 12917
+ 12922 5
= 509 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
imp 12921 12928
imp 12929 89
imp 12930 766
imp 12931 89
imp 12932 89
imp 12915 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 1709
imp 12942 89
imp 12943 89
imp 12837 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12823 12952
all 12953
imp 1121 1260
all 12955
imp 12956 89
imp 1117 12957
imp 12958 89
imp 12959 89
imp 371 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 1409 2474
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
* 1316 871
s 12977
= 7 12978
imp 12979 89
all 12980
imp 12981 89
* 1 12978
+ 12983 5
= 676 12984
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 12982 12989
imp 12990 89
imp 12991 766
imp 12992 89
imp 12993 89
imp 12976 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 796
imp 13003 89
imp 13004 89
imp 336 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 1315 13013
all 13014
imp 13015 89
imp 1311 13016
imp 13017 89
imp 13018 89
imp 371 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
= 1514 389
imp 13028 89
all 13029
imp 13030 89
imp 13031 191
= 2539 501
imp 13033 89
all 13034
imp 13035 89
= 2544 871
imp 1559 2572
imp 13038 89
imp 13039 89
imp 13037 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 13036 13054
imp 13055 89
imp 13032 13056
imp 13057 89
imp 13058 2604
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 2669
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
* 624 509
s 13072
= 7 13073
imp 13074 89
all 13075
imp 13076 89
* 1 13073
+ 13078 5
= 637 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
imp 13077 13084
imp 13085 89
imp 13086 766
imp 13087 89
imp 13088 89
imp 13071 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 1709
imp 13098 89
imp 13099 89
imp 13027 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 12968 13108
all 13109
all 13110
imp 2360 4704
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 796
imp 13120 89
imp 13121 89
imp 336 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 1121 13130
all 13131
imp 13132 89
imp 1117 13133
imp 13134 89
imp 13135 89
imp 371 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
* 1316 676
s 13145
= 7 13146
imp 13147 89
all 13148
imp 13149 89
* 1 13146
+ 13151 5
= 427 13152
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 13150 13157
imp 13158 89
imp 13159 766
imp 13160 89
imp 13161 89
imp 2482 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13170 796
imp 13171 89
imp 13172 89
imp 336 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 1315 13181
all 13182
imp 13183 89
imp 1311 13184
imp 13185 89
imp 13186 89
imp 371 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
* 624 637
s 13196
= 7 13197
imp 13198 89
all 13199
imp 13200 89
* 1 13197
+ 13202 5
= 501 13203
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
imp 13201 13208
imp 13209 89
imp 13210 766
imp 13211 89
imp 13212 89
imp 2677 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13221 1709
imp 13222 89
imp 13223 89
imp 13195 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 13144 13232
all 13233
all 13234
all 13235
= 676 2368
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 2366 13241
imp 13242 89
imp 13243 766
imp 13244 89
imp 13245 89
imp 2360 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 796
imp 13255 89
imp 13256 89
imp 336 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 1121 13265
all 13266
imp 13267 89
imp 1117 13268
imp 13269 89
imp 13270 89
imp 371 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
= 1151 2490
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 2488 13284
imp 13285 89
imp 13286 766
imp 13287 89
imp 13288 89
imp 2482 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 13297 796
imp 13298 89
imp 13299 89
imp 336 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 1315 13308
all 13309
imp 13310 89
imp 1311 13311
imp 13312 89
imp 13313 89
imp 371 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
= 755 2685
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 2683 13327
imp 13328 89
imp 13329 766
imp 13330 89
imp 13331 89
imp 2677 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13340 1709
imp 13341 89
imp 13342 89
imp 13322 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 13279 13351
all 13352
all 13353
all 13354
all 13355
spec 2720 623 5305
spec 13356 545 13357
spec 13236 240 13358
spec 13111 112 13359
spec 12954 127 13360
spec 12809 17 13361
mp 4357 13362 5305
= 240 1
= 13 8668
= 7426 392
imp 13366 89
all 13367
imp 13368 89
+ 397 545
= 17 13370
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
imp 13369 13375
imp 13376 89
imp 13377 12599
imp 13378 89
imp 13379 89
imp 371 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 3697 12718
imp 13389 89
imp 13390 89
imp 371 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 1136 12718
imp 13400 89
imp 13401 89
imp 371 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 610
imp 13399 13411
imp 7568 7402
imp 13413 89
imp 13414 89
imp 371 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 7413 104
imp 13423 13424
all 13425
imp 4183 7731
all 13427
imp 13428 89
imp 3462 13429
imp 13430 89
imp 13431 89
imp 371 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 3424 13429
imp 13441 89
imp 13442 89
imp 371 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 104
imp 13440 13452
all 13453
all 13454
imp 4183 7969
all 13456
imp 13457 89
imp 3462 13458
imp 13459 89
imp 13460 89
imp 371 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
imp 3424 13458
imp 13470 89
imp 13471 89
imp 371 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13480 104
imp 13469 13481
all 13482
all 13483
all 13484
imp 4252 8218
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 796
imp 13494 89
imp 13495 89
imp 336 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 4183 13504
all 13505
imp 13506 89
imp 3462 13507
imp 13508 89
imp 13509 89
imp 371 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 3424 13507
imp 13519 89
imp 13520 89
imp 371 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13529 104
imp 13518 13530
all 13531
all 13532
all 13533
all 13534
= 1941 4260
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 4258 13540
imp 13541 89
imp 13542 766
imp 13543 89
imp 13544 89
imp 4252 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 13553 796
imp 13554 89
imp 13555 89
imp 336 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 4183 13564
all 13565
imp 13566 89
imp 3462 13567
imp 13568 89
imp 13569 89
imp 371 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 3424 13567
imp 13579 89
imp 13580 89
imp 371 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13589 104
imp 13578 13590
all 13591
all 13592
all 13593
all 13594
all 13595
spec 4322 389 5305
spec 13596 414 13597
spec 13535 623 13598
spec 13485 240 13599
spec 13455 545 13600
spec 13426 5 13601
spec 13412 112 13602
mp 12610 13603 5305
mp 13388 13604 5305
subst 4979 5 112 13605 5313
= 128 8668
= 127 59
imp 13608 89
imp 12636 13609
imp 13610 89
imp 13611 89
imp 12621 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 12786 736
imp 13621 89
imp 13622 89
imp 12771 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 12797 104
imp 13631 13632
imp 920 736
imp 13634 89
imp 13635 89
imp 4876 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 12930 736
imp 13645 89
imp 13646 89
imp 13644 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13644 12933
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13663 104
imp 13655 13664
all 13665
imp 2072 736
imp 13667 89
imp 13668 89
imp 2057 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 2083 104
imp 13677 13678
all 13679
all 13680
= 5332 389
imp 13682 89
all 13683
imp 13684 89
imp 13685 191
= 2539 755
imp 13687 89
all 13688
imp 13689 89
= 2544 676
imp 5377 2572
imp 13692 89
imp 13693 89
imp 13691 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 13690 13708
imp 13709 89
imp 13686 13710
imp 13711 89
imp 13712 2604
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 13717 4125
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 5426 736
imp 13726 89
imp 13727 89
imp 13725 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 13725 5429
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
imp 13744 104
imp 13736 13745
all 13746
all 13747
all 13748
imp 5479 736
imp 13750 89
imp 13751 89
imp 4133 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 4133 5482
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 13768 104
imp 13760 13769
all 13770
all 13771
all 13772
all 13773
= 411 4141
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
imp 4139 13779
imp 13780 89
imp 13781 736
imp 13782 89
imp 13783 89
imp 4133 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 13781 766
imp 13793 89
imp 13794 89
imp 4133 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 104
imp 13792 13804
all 13805
all 13806
all 13807
all 13808
all 13809
spec 4178 389 5305
spec 13810 414 13811
spec 13774 623 13812
spec 13749 545 13813
spec 13681 240 13814
spec 13666 1 13815
spec 13633 17 13816
mp 12647 13817 5305
mp 13620 13818 5305
subst 5316 1 17 13819 5573
subst 13607 17 1 13820 10372
subst 13365 112 5 13606 13821
subst 13364 8 7235 13822 5305
intro 13823
mp 12648 5305 12540
intro 13825
dne 13826
mp 5886 13824 13827
intro 13828
mp 12647 5305 5305
intro 13830
intro 13831
mp 12648 5305 13832
intro 13833
dne 13834
mp 12647 13829 13835
intro 13836
mp 12649 5305 5305
intro 13838
intro 13839
mp 12651 5305 13840
intro 13841
dne 13842
mp 12649 13837 13843
intro 13844
mp 12610 5305 5305
intro 13846
intro 13847
mp 12651 5305 13848
intro 13849
dne 13850
mp 12610 13845 13851
intro 13852
mp 12652 13853 5305
mp 7236 5305 13854
intro 13855
gen 13856
mp 12654 5305 13857
intro 13858
dne 13859
mp 7234 5305 13860
intro 13861
gen 13862
mp 12657 13363 13863
intro 13864
dne 13865
intro 13866
intro 13867
intro 13868
gen 13869
gen 13870
gen 13871
gen 13872
gen 13873
gen 13874
gen 13875
gen 13876
mp 4391 12596 13877
intro 13878
s 241
* 13880 5
s 13881
= 239 13882
imp 13883 89
all 13884
imp 13885 89
* 1 13882
+ 13887 127
= 17 13888
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 13886 13893
imp 13894 89
= 7 546
imp 13896 89
all 13897
imp 13898 89
imp 13899 4289
all 13900
imp 13901 89
imp 13895 13902
imp 13903 89
imp 13904 89
imp 371 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
= 372 13882
imp 13914 89
all 13915
imp 13916 89
+ 13887 112
= 17 13918
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
imp 13917 13923
imp 13924 89
imp 13925 13902
imp 13926 89
imp 13927 89
imp 371 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13936 104
imp 13913 13937
all 13938
all 13939
imp 4318 13940
all 13941
imp 388 2397
all 13943
imp 13944 89
imp 4774 13945
imp 13946 89
imp 13947 89
imp 371 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
imp 384 13945
imp 13957 89
imp 13958 89
imp 371 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13967 104
imp 13956 13968
all 13969
all 13970
ind 4318
imp 388 4289
all 13973
imp 13974 89
imp 384 13975
imp 13976 89
imp 13977 89
imp 371 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 13986 191
imp 1585 2820
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
* 390 509
s 13996
= 7 13997
imp 13998 89
all 13999
imp 14000 89
* 1 13997
+ 14002 5
= 637 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 14001 14008
imp 14009 89
imp 14010 766
imp 14011 89
imp 14012 89
imp 13995 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 796
imp 14022 89
imp 14023 89
imp 336 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 388 14032
all 14033
imp 14034 89
imp 384 14035
imp 14036 89
imp 14037 89
imp 371 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14046 191
all 14047
* 390 637
s 14049
= 7 14050
imp 14051 89
all 14052
imp 14053 89
* 1 14050
+ 14055 5
= 501 14056
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
imp 14054 14061
imp 14062 89
imp 14063 766
imp 14064 89
imp 14065 89
imp 2828 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 14074 796
imp 14075 89
imp 14076 89
imp 336 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 388 14085
all 14086
imp 14087 89
imp 384 14088
imp 14089 89
imp 14090 89
imp 371 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 191
all 14100
all 14101
= 755 2836
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
imp 2834 14107
imp 14108 89
imp 14109 766
imp 14110 89
imp 14111 89
imp 2828 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 796
imp 14121 89
imp 14122 89
imp 336 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 388 14131
all 14132
imp 14133 89
imp 384 14134
imp 14135 89
imp 14136 89
imp 371 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 191
all 14146
all 14147
all 14148
spec 2884 240 5305
spec 14149 127 14150
spec 14102 112 14151
spec 14048 17 14152
spec 13987 1 14153
mp 13967 14154 5305
subst 5316 1 0 14155 5573
spec 13987 5 14153
mp 13956 14157 5305
subst 610 0 1 14156 14158
intro 14159
intro 14160
gen 14161
gen 14162
mp 13971 13972 14163
imp 12674 5826
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
* 648 637
s 14173
= 7 14174
imp 14175 89
all 14176
imp 14177 89
* 1 14174
+ 14179 5
= 501 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14178 14185
imp 14186 89
imp 14187 766
imp 14188 89
imp 14189 89
imp 14172 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 796
imp 14199 89
imp 14200 89
imp 336 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 1512 14209
all 14210
imp 14211 89
imp 4369 14212
imp 14213 89
imp 14214 89
imp 371 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
= 1811 406
imp 14224 89
all 14225
imp 14226 89
imp 14227 191
= 2114 626
imp 14229 89
all 14230
imp 14231 89
= 2119 637
imp 1845 2157
imp 14234 89
imp 14235 89
imp 14233 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
all 14248
imp 14249 89
imp 14232 14250
imp 14251 89
imp 14228 14252
imp 14253 89
imp 14254 2189
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
= 2195 406
imp 14260 89
all 14261
imp 14262 89
imp 14263 191
= 2114 389
imp 14265 89
all 14266
imp 14267 89
= 2119 626
imp 2240 2157
imp 14270 89
imp 14271 89
imp 14269 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14268 14286
imp 14287 89
imp 14264 14288
imp 14289 89
imp 14290 736
imp 14291 89
imp 14292 89
imp 14259 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
* 2610 406
s 14302
= 7 14303
imp 14304 89
all 14305
imp 14306 89
* 1 14303
+ 14308 5
= 425 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14307 14314
imp 14315 89
imp 14316 766
imp 14317 89
imp 14318 89
imp 14301 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
= 112 8
imp 14328 89
imp 14327 14329
imp 14330 89
imp 14331 89
imp 14223 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 4499 2519
all 14340
imp 14341 89
imp 4551 14342
imp 14343 89
imp 14344 89
imp 371 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 622 6228
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
* 510 501
s 14362
= 7 14363
imp 14364 89
all 14365
imp 14366 89
* 1 14363
+ 14368 5
= 755 14369
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
imp 14367 14374
imp 14375 89
imp 14376 766
imp 14377 89
imp 14378 89
imp 14361 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
imp 14387 796
imp 14388 89
imp 14389 89
imp 336 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 5613 14398
all 14399
imp 14400 89
imp 3608 14401
imp 14402 89
imp 14403 89
imp 371 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
= 853 425
imp 14413 89
all 14414
imp 14415 89
imp 14416 191
= 2763 647
imp 14418 89
all 14419
imp 14420 89
= 2768 501
imp 899 2796
imp 14423 89
imp 14424 89
imp 14422 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14421 14439
imp 14440 89
imp 14417 14441
imp 14442 89
= 425 604
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 14448 610
imp 14447 612
imp 14450 89
imp 14449 14451
imp 14452 89
imp 14453 89
imp 14443 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
= 4031 425
imp 14460 89
all 14461
imp 14462 89
imp 14463 191
= 2763 406
imp 14465 89
all 14466
imp 14467 89
= 2768 647
imp 4065 2796
imp 14470 89
imp 14471 89
imp 14469 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 14468 14486
imp 14487 89
imp 14464 14488
imp 14489 89
imp 14490 736
imp 14491 89
imp 14492 89
imp 14459 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 14501 2846
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 14509 1709
imp 14510 89
imp 14511 89
imp 14412 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
imp 14353 14520
imp 1121 14209
all 14522
imp 14523 89
imp 1117 14524
imp 14525 89
imp 14526 89
imp 371 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 1215 7354
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
* 2213 755
s 14544
= 7 14545
imp 14546 89
all 14547
imp 14548 89
* 1 14545
+ 14550 5
= 411 14551
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 14549 14556
imp 14557 89
imp 14558 766
imp 14559 89
imp 14560 89
imp 14543 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 796
imp 14570 89
imp 14571 89
imp 336 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
imp 1315 14580
all 14581
imp 14582 89
imp 1311 14583
imp 14584 89
imp 14585 89
imp 371 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
= 1728 389
imp 14595 89
all 14596
imp 14597 89
imp 14598 191
= 2539 509
imp 14600 89
all 14601
imp 14602 89
= 2544 755
imp 1773 2572
imp 14605 89
imp 14606 89
imp 14604 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14603 14621
imp 14622 89
imp 14599 14623
imp 14624 89
imp 14625 2604
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 12907
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 2378
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 1709
imp 14647 89
imp 14648 89
imp 14594 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
imp 14535 14657
all 14658
imp 1121 807
all 14660
imp 14661 89
imp 1117 14662
imp 14663 89
imp 14664 89
imp 371 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 4678 2474
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
* 1316 411
s 14682
= 7 14683
imp 14684 89
all 14685
imp 14686 89
* 1 14683
+ 14688 5
= 871 14689
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 14687 14694
imp 14695 89
imp 14696 766
imp 14697 89
imp 14698 89
imp 14681 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14707 796
imp 14708 89
imp 14709 89
imp 336 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 1315 14718
all 14719
imp 14720 89
imp 1311 14721
imp 14722 89
imp 14723 89
imp 371 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 12873 2669
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
* 624 647
s 14741
= 7 14742
imp 14743 89
all 14744
imp 14745 89
* 1 14742
+ 14747 5
= 509 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14746 14753
imp 14754 89
imp 14755 766
imp 14756 89
imp 14757 89
imp 14740 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
imp 14766 1709
imp 14767 89
imp 14768 89
imp 14732 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 14673 14777
all 14778
all 14779
imp 2360 1241
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 14788 796
imp 14789 89
imp 14790 89
imp 336 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 1121 14799
all 14800
imp 14801 89
imp 1117 14802
imp 14803 89
imp 14804 89
imp 371 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 2482 12994
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
imp 14821 796
imp 14822 89
imp 14823 89
imp 336 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 1315 14832
all 14833
imp 14834 89
imp 1311 14835
imp 14836 89
imp 14837 89
imp 371 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 2677 13089
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 1709
imp 14855 89
imp 14856 89
imp 14846 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
imp 14862 89
all 14863
imp 14864 89
imp 14813 14865
all 14866
all 14867
all 14868
= 871 2368
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
imp 2366 14874
imp 14875 89
imp 14876 766
imp 14877 89
imp 14878 89
imp 2360 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 796
imp 14888 89
imp 14889 89
imp 336 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 1121 14898
all 14899
imp 14900 89
imp 1117 14901
imp 14902 89
imp 14903 89
imp 371 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
= 427 2490
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 2488 14917
imp 14918 89
imp 14919 766
imp 14920 89
imp 14921 89
imp 2482 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
imp 14930 796
imp 14931 89
imp 14932 89
imp 336 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 1315 14941
all 14942
imp 14943 89
imp 1311 14944
imp 14945 89
imp 14946 89
imp 371 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
= 501 2685
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
imp 2683 14960
imp 14961 89
imp 14962 766
imp 14963 89
imp 14964 89
imp 2677 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14973 1709
imp 14974 89
imp 14975 89
imp 14955 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 14912 14984
all 14985
all 14986
all 14987
all 14988
spec 2720 545 5305
spec 14989 240 14990
spec 14869 127 14991
spec 14780 112 14992
spec 14659 17 14993
spec 14521 5 14994
mp 13913 14995 5305
= 112 17
imp 410 14580
all 14998
imp 14999 89
imp 3721 15000
imp 15001 89
imp 15002 89
imp 371 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
= 1728 626
imp 15012 89
all 15013
imp 15014 89
imp 15015 191
= 632 509
imp 15017 89
all 15018
imp 15019 89
= 638 755
imp 1773 713
imp 15022 89
imp 15023 89
imp 15021 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
imp 15020 15038
imp 15039 89
imp 15016 15040
imp 15041 89
imp 15042 931
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
= 938 626
imp 15048 89
all 15049
imp 15050 89
imp 15051 191
= 632 425
imp 15053 89
all 15054
imp 15055 89
= 638 509
imp 985 713
imp 15058 89
imp 15059 89
imp 15057 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15056 15074
imp 15075 89
imp 15052 15076
imp 15077 89
imp 15078 736
imp 15079 89
imp 15080 89
imp 15047 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 2378
imp 15090 89
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 5887
imp 15098 89
imp 15099 89
imp 15011 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
all 15106
imp 4343 14209
all 15108
imp 15109 89
imp 4339 15110
imp 15111 89
imp 15112 89
imp 371 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 7446 14398
all 15122
imp 15123 89
imp 12669 15124
imp 15125 89
imp 15126 89
imp 371 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 4678 7686
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
* 1513 411
s 15144
= 7 15145
imp 15146 89
all 15147
imp 15148 89
* 1 15145
+ 15150 5
= 871 15151
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 15149 15156
imp 15157 89
imp 15158 766
imp 15159 89
imp 15160 89
imp 15143 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
all 15167
imp 15168 89
imp 15169 796
imp 15170 89
imp 15171 89
imp 336 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 1140 15180
all 15181
imp 15182 89
imp 3851 15183
imp 15184 89
imp 15185 89
imp 371 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
= 4184 647
imp 15195 89
all 15196
imp 15197 89
imp 15198 191
= 1591 637
imp 15200 89
all 15201
imp 15202 89
= 1596 411
imp 4218 1624
imp 15205 89
imp 15206 89
imp 15204 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15203 15221
imp 15222 89
imp 15199 15223
imp 15224 89
imp 15225 1805
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
= 1811 647
imp 15231 89
all 15232
imp 15233 89
imp 15234 191
= 1591 626
imp 15236 89
all 15237
imp 15238 89
= 1596 637
imp 1845 1624
imp 15241 89
imp 15242 89
imp 15240 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 15239 15257
imp 15258 89
imp 15235 15259
imp 15260 89
imp 15261 736
imp 15262 89
imp 15263 89
imp 15230 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
imp 15272 4270
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
imp 15280 1709
imp 15281 89
imp 15282 89
imp 15194 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 15135 15291
imp 1121 14580
all 15293
imp 15294 89
imp 1117 15295
imp 15296 89
imp 15297 89
imp 371 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
all 15304
imp 15305 89
imp 1409 11470
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
* 958 871
s 15315
= 7 15316
imp 15317 89
all 15318
imp 15319 89
* 1 15316
+ 15321 5
= 676 15322
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
imp 15320 15327
imp 15328 89
imp 15329 766
imp 15330 89
imp 15331 89
imp 15314 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
imp 15340 796
imp 15341 89
imp 15342 89
imp 336 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 1315 15351
all 15352
imp 15353 89
imp 1311 15354
imp 15355 89
imp 15356 89
imp 371 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
= 2611 509
imp 15366 89
all 15367
imp 15368 89
imp 15369 191
= 2417 414
imp 15371 89
all 15372
imp 15373 89
= 2422 425
imp 2645 2450
imp 15376 89
imp 15377 89
imp 15375 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15374 15392
imp 15393 89
imp 15370 15394
imp 15395 89
imp 15396 736
imp 15397 89
imp 15398 89
imp 13063 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 15407 2500
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15415 1709
imp 15416 89
imp 15417 89
imp 15365 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 15306 15426
all 15427
imp 1121 4723
all 15429
imp 15430 89
imp 1117 15431
imp 15432 89
imp 15433 89
imp 371 15434
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
imp 5067 2474
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
imp 15450 13162
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 796
imp 15459 89
imp 15460 89
imp 336 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
all 15467
imp 15468 89
imp 1315 15469
all 15470
imp 15471 89
imp 1311 15472
imp 15473 89
imp 15474 89
imp 371 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 13717 2669
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 13213
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
imp 15499 1709
imp 15500 89
imp 15501 89
imp 15483 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15442 15510
all 15511
all 15512
imp 2360 1435
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 796
imp 15522 89
imp 15523 89
imp 336 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 1121 15532
all 15533
imp 15534 89
imp 1117 15535
imp 15536 89
imp 15537 89
imp 371 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
* 1316 427
s 15547
= 7 15548
imp 15549 89
all 15550
imp 15551 89
* 1 15548
+ 15553 5
= 1151 15554
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
imp 15552 15559
imp 15560 89
imp 15561 766
imp 15562 89
imp 15563 89
imp 2482 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 15572 796
imp 15573 89
imp 15574 89
imp 336 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
all 15581
imp 15582 89
imp 1315 15583
all 15584
imp 15585 89
imp 1311 15586
imp 15587 89
imp 15588 89
imp 371 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
* 624 501
s 15598
= 7 15599
imp 15600 89
all 15601
imp 15602 89
* 1 15599
+ 15604 5
= 755 15605
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 15603 15610
imp 15611 89
imp 15612 766
imp 15613 89
imp 15614 89
imp 2677 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
imp 15623 1709
imp 15624 89
imp 15625 89
imp 15597 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 15546 15634
all 15635
all 15636
all 15637
= 427 2368
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
imp 2366 15643
imp 15644 89
imp 15645 766
imp 15646 89
imp 15647 89
imp 2360 15648
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 15656 796
imp 15657 89
imp 15658 89
imp 336 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 1121 15667
all 15668
imp 15669 89
imp 1117 15670
imp 15671 89
imp 15672 89
imp 371 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
= 1941 2490
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 2488 15686
imp 15687 89
imp 15688 766
imp 15689 89
imp 15690 89
imp 2482 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
imp 15699 796
imp 15700 89
imp 15701 89
imp 336 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 1315 15710
all 15711
imp 15712 89
imp 1311 15713
imp 15714 89
imp 15715 89
imp 371 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
= 411 2685
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 2683 15729
imp 15730 89
imp 15731 766
imp 15732 89
imp 15733 89
imp 2677 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 1709
imp 15743 89
imp 15744 89
imp 15724 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15681 15753
all 15754
all 15755
all 15756
all 15757
spec 2720 414 5305
spec 15758 623 15759
spec 15638 545 15760
spec 15513 240 15761
spec 15428 127 15762
spec 15292 17 15763
mp 15121 15764 5305
= 127 112
= 240 127
= 545 1
= 8668 1
subst 11436 127 8 5305 12439
= 10525 18
= 1 127
imp 13377 15000
imp 15773 89
imp 15774 89
imp 371 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
= 625 1123
imp 15784 89
all 15785
imp 15786 89
+ 1128 623
= 17 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 15787 15793
imp 15794 89
imp 15795 15183
imp 15796 89
imp 15797 89
imp 371 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 1136 15183
imp 15807 89
imp 15808 89
imp 371 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
= 127 1
imp 15817 15818
imp 15806 15819
imp 4790 15351
all 15821
imp 15822 89
imp 7568 15823
imp 15824 89
imp 15825 89
imp 371 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 4786 15823
imp 15835 89
imp 15836 89
imp 371 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
imp 15845 104
imp 15834 15846
all 15847
spec 15848 112 5305
spec 15820 5 15849
mp 15783 15850 5305
mp 15011 15851 5305
refl 112
law 15853
subst 15772 112 5 15852 15854
= 25 18
= 1 112
imp 2375 13609
imp 15858 89
imp 15859 89
imp 15089 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
= 240 59
imp 15869 89
imp 4267 15870
imp 15871 89
imp 15872 89
imp 15272 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15280 4977
imp 15881 15882
= 1514 509
imp 15884 89
all 15885
imp 15886 89
imp 15887 191
= 2417 501
imp 15889 89
all 15890
imp 15891 89
= 2422 871
imp 1559 2450
imp 15894 89
imp 15895 89
imp 15893 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 15892 15910
imp 15911 89
imp 15888 15912
imp 15913 89
imp 15914 4871
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
= 853 509
imp 15920 89
all 15921
imp 15922 89
imp 15923 191
= 2417 647
imp 15925 89
all 15926
imp 15927 89
= 2422 501
imp 899 2450
imp 15930 89
imp 15931 89
imp 15929 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 15928 15946
imp 15947 89
imp 15924 15948
imp 15949 89
imp 15950 736
imp 15951 89
imp 15952 89
imp 15919 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 2497 736
imp 15962 89
imp 15963 89
imp 15961 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 15961 2500
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 15980 104
imp 15972 15981
all 15982
= 5332 637
imp 15984 89
all 15985
imp 15986 89
imp 15987 191
= 1934 755
imp 15989 89
all 15990
imp 15991 89
= 1939 676
imp 5377 1978
imp 15994 89
imp 15995 89
imp 15993 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 15992 16010
imp 16011 89
imp 15988 16012
imp 16013 89
imp 16014 2010
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 2049
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 16027 13728
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 16027 5429
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 16043 104
imp 16035 16044
all 16045
all 16046
= 413 389
imp 16048 89
all 16049
imp 16050 89
imp 16051 191
= 2539 411
imp 16053 89
all 16054
imp 16055 89
= 2544 427
imp 500 2572
imp 16058 89
imp 16059 89
imp 16057 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16056 16074
imp 16075 89
imp 16052 16076
imp 16077 89
imp 16078 2604
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16083 4125
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
imp 16091 13752
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 16091 5482
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 16107 104
imp 16099 16108
all 16109
all 16110
all 16111
* 241 755
s 16113
= 7 16114
imp 16115 89
all 16116
imp 16117 89
* 1 16114
+ 16119 5
= 411 16120
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
imp 16118 16125
imp 16126 89
imp 16127 736
imp 16128 89
imp 16129 89
imp 4133 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16127 766
imp 16139 89
imp 16140 89
imp 4133 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 16149 104
imp 16138 16150
all 16151
all 16152
all 16153
all 16154
= 871 4141
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
imp 4139 16160
imp 16161 89
imp 16162 736
imp 16163 89
imp 16164 89
imp 4133 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 16162 766
imp 16174 89
imp 16175 89
imp 4133 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 104
imp 16173 16185
all 16186
all 16187
all 16188
all 16189
all 16190
spec 4178 406 5305
spec 16191 389 16192
spec 16155 414 16193
spec 16112 545 16194
spec 16047 623 16195
spec 15983 17 16196
spec 15883 1 16197
mp 15868 16198 5305
mp 15097 16199 5305
refl 17
law 16201
subst 15857 17 1 16200 16202
subst 15856 1 17 16203 10381
subst 15771 5 112 15855 16204
subst 15769 8 127 15770 16205
subst 15768 7235 127 16206 5305
intro 16207
mp 15098 5305 12540
intro 16209
dne 16210
mp 5886 16208 16211
intro 16212
mp 15097 5305 5305
intro 16214
intro 16215
mp 15098 5305 16216
intro 16217
dne 16218
mp 15097 16213 16219
intro 16220
mp 15099 5305 5305
intro 16222
intro 16223
mp 15101 5305 16224
intro 16225
dne 16226
mp 15099 16221 16227
intro 16228
mp 15011 5305 5305
intro 16230
intro 16231
mp 15101 5305 16232
intro 16233
dne 16234
mp 15011 16229 16235
intro 16236
mp 15102 16237 5305
mp 15767 5305 16238
intro 16239
gen 16240
mp 15104 5305 16241
intro 16242
dne 16243
mp 15766 5305 16244
intro 16245
gen 16246
mp 15107 15765 16247
intro 16248
dne 16249
intro 16250
mp 14328 5305 5305
intro 16252
intro 16253
mp 14330 5305 16254
intro 16255
dne 16256
mp 14328 16251 16257
intro 16258
mp 14327 5305 5305
intro 16260
intro 16261
mp 14330 5305 16262
intro 16263
dne 16264
mp 14327 16259 16265
intro 16266
mp 14331 5305 5305
intro 16268
intro 16269
mp 14333 5305 16270
intro 16271
dne 16272
mp 14331 16267 16273
intro 16274
mp 14223 5305 5305
intro 16276
intro 16277
mp 14333 5305 16278
intro 16279
dne 16280
mp 14223 16275 16281
intro 16282
mp 14334 16283 5305
mp 14997 5305 16284
intro 16285
gen 16286
mp 14336 5305 16287
intro 16288
dne 16289
mp 37 5305 16290
intro 16291
gen 16292
mp 14339 14996 16293
intro 16294
dne 16295
intro 16296
intro 16297
gen 16298
gen 16299
intro 16300
gen 16301
mp 13942 14164 16302
gen 16303
gen 16304
gen 16305
gen 16306
mp 4323 13879 16307
intro 16308
imp 12760 14454
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 4086 736
imp 16315 89
imp 16316 89
imp 16314 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
all 16323
imp 16324 89
* 624 406
s 16326
= 7 16327
imp 16328 89
all 16329
imp 16330 89
* 1 16327
+ 16332 5
= 425 16333
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
imp 16331 16338
imp 16339 89
imp 16340 13609
imp 16341 89
imp 16342 89
imp 16325 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
all 16349
* 127 112
= 16351 1
subst 11436 127 59 5305 12439
* 1 112
= 16354 69
imp 4086 15870
imp 16356 89
imp 16357 89
imp 16314 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
= 545 59
imp 16367 89
imp 2178 16368
imp 16369 89
imp 16370 89
imp 936 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 2178 766
imp 16380 89
imp 16381 89
imp 936 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16390 15818
imp 16379 16391
imp 12760 766
imp 16393 89
imp 16394 89
imp 1810 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 16403 104
imp 12771 16404
all 16405
= 4184 545
imp 16407 89
all 16408
imp 16409 89
imp 16410 191
= 3486 637
imp 16412 89
all 16413
imp 16414 89
= 3491 411
imp 4218 3933
imp 16417 89
imp 16418 89
imp 16416 16419
imp 16420 89
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16415 16433
imp 16434 89
imp 16411 16435
imp 16436 89
imp 16437 3965
imp 16438 89
imp 16439 89
all 16440
imp 16441 89
= 471 626
imp 16443 89
all 16444
imp 16445 89
imp 16446 191
= 632 240
imp 16448 89
all 16449
imp 16450 89
= 638 414
imp 3839 713
imp 16453 89
imp 16454 89
imp 16452 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
imp 16451 16469
imp 16470 89
imp 16447 16471
imp 16472 89
imp 16473 736
imp 16474 89
imp 16475 89
imp 16442 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
imp 16473 766
imp 16485 89
imp 16486 89
imp 16442 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 16495 104
imp 16484 16496
all 16497
all 16498
= 1514 545
imp 16500 89
all 16501
imp 16502 89
imp 16503 191
= 3486 501
imp 16505 89
all 16506
imp 16507 89
= 3491 871
imp 1559 3933
imp 16510 89
imp 16511 89
imp 16509 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 16508 16526
imp 16527 89
imp 16504 16528
imp 16529 89
imp 16530 3965
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
imp 16535 4004
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
imp 16535 4015
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16551 104
imp 16543 16552
all 16553
all 16554
all 16555
spec 4029 414 5305
spec 16556 545 16557
spec 16499 623 16558
spec 16406 112 16559
spec 16392 5 16560
mp 16366 16561 5305
mp 16325 16562 5305
subst 15772 112 5 16563 15854
= 70 69
= 372 16327
imp 16566 89
all 16567
imp 16568 89
+ 16332 112
= 425 16570
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
imp 16569 16575
imp 16576 89
= 239 12623
imp 16578 89
all 16579
imp 16580 89
+ 12628 127
= 626 16582
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
imp 16581 16587
imp 16588 89
imp 12636 4977
imp 16589 16590
= 169 12773
imp 16592 89
all 16593
imp 16594 89
+ 12778 17
= 647 16596
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
imp 16595 16601
imp 16602 89
imp 12786 104
imp 16603 16604
all 16605
* 261 647
s 16607
= 169 16608
imp 16609 89
all 16610
imp 16611 89
* 1 16608
+ 16613 17
= 509 16614
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
imp 16612 16619
imp 16620 89
= 7 16608
imp 16622 89
all 16623
imp 16624 89
+ 16613 5
= 509 16626
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
imp 16625 16631
imp 16632 89
imp 16633 104
imp 16621 16634
all 16635
all 16636
= 637 329
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
imp 327 16642
imp 16643 89
= 637 341
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
imp 340 16649
imp 16650 89
imp 16651 104
imp 16644 16652
all 16653
all 16654
all 16655
spec 354 406 5305
spec 16656 389 16657
spec 16637 545 16658
spec 16606 17 16659
spec 16591 1 16660
mp 16577 16661 5305
mp 16340 16662 5305
subst 15857 17 1 16663 16202
refl 59
law 16665
subst 16565 1 17 16664 16666
subst 16355 5 112 16564 16667
subst 16352 59 127 16353 16668
subst 15768 3009 127 16669 5305
intro 16670
mp 13608 5305 5305
intro 16672
intro 16673
mp 16341 5305 16674
intro 16675
dne 16676
mp 13608 16671 16677
intro 16678
mp 16340 5305 5305
intro 16680
intro 16681
mp 16341 5305 16682
intro 16683
dne 16684
mp 16340 16679 16685
intro 16686
mp 16342 5305 5305
intro 16688
intro 16689
mp 16344 5305 16690
intro 16691
dne 16692
mp 16342 16687 16693
intro 16694
mp 16325 5305 5305
intro 16696
intro 16697
mp 16344 5305 16698
intro 16699
dne 16700
mp 16325 16695 16701
intro 16702
mp 16345 16703 5305
mp 15767 5305 16704
intro 16705
gen 16706
mp 16347 5305 16707
intro 16708
dne 16709
mp 15766 5305 16710
intro 16711
gen 16712
mp 16350 5305 16713
intro 16714
dne 16715
intro 16716
mp 735 5305 5305
intro 16718
intro 16719
mp 4149 5305 16720
intro 16721
dne 16722
mp 735 16717 16723
intro 16724
mp 4148 5305 5305
intro 16726
intro 16727
mp 4149 5305 16728
intro 16729
dne 16730
mp 4148 16725 16731
intro 16732
mp 4150 5305 5305
intro 16734
intro 16735
mp 4152 5305 16736
intro 16737
dne 16738
mp 4150 16733 16739
intro 16740
mp 4133 5305 5305
intro 16742
intro 16743
mp 4152 5305 16744
intro 16745
dne 16746
mp 4133 16741 16747
intro 16748
mp 4153 16749 5305
mp 14997 5305 16750
intro 16751
gen 16752
mp 4155 5305 16753
intro 16754
dne 16755
mp 37 5305 16756
intro 16757
gen 16758
mp 4158 5305 16759
intro 16760
dne 16761
intro 16762
intro 16763
gen 16764
gen 16765
gen 16766
gen 16767
gen 16768
gen 16769
gen 16770
mp 4179 16309 16771
intro 16772
= 4031 414
imp 16774 89
all 16775
imp 16776 89
imp 16777 191
= 420 406
imp 16779 89
all 16780
imp 16781 89
= 426 647
imp 4065 582
imp 16784 89
imp 16785 89
imp 16783 16786
imp 16787 89
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 16782 16800
imp 16801 89
imp 16778 16802
imp 16803 89
imp 16804 617
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
= 625 414
imp 16810 89
all 16811
imp 16812 89
imp 16813 191
= 420 623
imp 16815 89
all 16816
imp 16817 89
= 426 406
imp 675 582
imp 16820 89
imp 16821 89
imp 16819 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16818 16836
imp 16837 89
imp 16814 16838
imp 16839 89
imp 16840 13609
imp 16841 89
imp 16842 89
imp 16809 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
all 16849
imp 609 15818
imp 608 3484
imp 16852 89
imp 16851 16853
imp 16854 89
imp 16855 89
imp 16804 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 2598 13364
= 240 0
imp 2597 16863
imp 16864 89
imp 16862 16865
imp 16866 89
imp 16867 89
imp 2593 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 2598 104
imp 2597 3671
imp 16875 89
imp 16874 16876
imp 16877 89
imp 16878 89
imp 2593 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16884 15818
imp 16873 16885
imp 2183 104
imp 2182 3671
imp 16888 89
imp 16887 16889
imp 16890 89
imp 16891 89
imp 14254 16892
imp 16893 89
imp 16894 89
all 16895
imp 16896 89
imp 16897 104
imp 14259 16898
all 16899
= 853 127
imp 16901 89
all 16902
imp 16903 89
imp 16904 191
= 128 647
imp 16906 89
all 16907
imp 16908 89
= 3804 501
imp 899 3866
imp 16911 89
imp 16912 89
imp 16910 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
imp 16909 16927
imp 16928 89
imp 16905 16929
imp 16930 89
imp 16931 3898
imp 16932 89
imp 16933 89
all 16934
imp 16935 89
imp 16931 3909
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 16941 104
imp 16936 16942
all 16943
all 16944
spec 3919 414 5305
spec 16945 545 16946
spec 16900 112 16947
spec 16886 5 16948
mp 16861 16949 5305
mp 16809 16950 5305
subst 15772 112 5 16951 15854
imp 16813 612
* 59 545
= 16954 17
imp 16955 89
imp 573 16956
imp 16957 89
imp 16958 89
imp 537 16959
imp 16960 89
imp 16961 89
imp 675 16962
imp 16963 89
imp 16964 89
imp 16819 16965
imp 16966 89
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16818 16979
imp 16980 89
imp 16953 16981
imp 16982 89
= 112 0
imp 2615 16984
* 59 623
= 16986 17
imp 16987 89
imp 573 16988
imp 16989 89
imp 16990 89
imp 2569 16991
imp 16992 89
imp 16993 89
imp 2645 16994
imp 16995 89
imp 16996 89
imp 2621 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 2620 17011
imp 17012 89
imp 16985 17013
imp 17014 89
imp 2666 4977
imp 17015 17016
imp 14263 3671
imp 2154 3739
imp 17019 89
imp 17020 89
imp 2240 17021
imp 17022 89
imp 17023 89
imp 14269 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
imp 14268 17038
imp 17039 89
imp 17018 17040
imp 17041 89
imp 14290 104
imp 17042 17043
all 17044
= 4031 112
imp 17046 89
all 17047
imp 17048 89
imp 17049 3671
= 113 406
imp 17051 89
all 17052
imp 17053 89
= 3677 647
imp 4065 3742
imp 17056 89
imp 17057 89
imp 17055 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
all 17070
imp 17071 89
imp 17054 17072
imp 17073 89
imp 17050 17074
imp 17075 89
imp 17049 191
imp 4065 3767
imp 17078 89
imp 17079 89
imp 17055 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
imp 17054 17094
imp 17095 89
imp 17077 17096
imp 17097 89
imp 17098 104
imp 17076 17099
all 17100
all 17101
spec 3793 545 5305
spec 17102 623 17103
spec 17045 17 17104
spec 17017 1 17105
mp 16983 17106 5305
mp 16840 17107 5305
subst 15857 17 1 17108 16202
subst 16565 1 17 17109 16666
subst 16355 5 112 16952 17110
subst 16352 59 127 16353 17111
subst 15768 3009 127 17112 5305
intro 17113
mp 16841 5305 16674
intro 17115
dne 17116
mp 13608 17114 17117
intro 17118
mp 16840 5305 5305
intro 17120
intro 17121
mp 16841 5305 17122
intro 17123
dne 17124
mp 16840 17119 17125
intro 17126
mp 16842 5305 5305
intro 17128
intro 17129
mp 16844 5305 17130
intro 17131
dne 17132
mp 16842 17127 17133
intro 17134
mp 16809 5305 5305
intro 17136
intro 17137
mp 16844 5305 17138
intro 17139
dne 17140
mp 16809 17135 17141
intro 17142
mp 16845 17143 5305
mp 15767 5305 17144
intro 17145
gen 17146
mp 16847 5305 17147
intro 17148
dne 17149
mp 15766 5305 17150
intro 17151
gen 17152
mp 16850 5305 17153
intro 17154
dne 17155
intro 17156
mp 4002 5305 16720
intro 17158
dne 17159
mp 735 17157 17160
intro 17161
mp 4001 5305 5305
intro 17163
intro 17164
mp 4002 5305 17165
intro 17166
dne 17167
mp 4001 17162 17168
intro 17169
mp 4003 5305 5305
intro 17171
intro 17172
mp 4005 5305 17173
intro 17174
dne 17175
mp 4003 17170 17176
intro 17177
mp 3970 5305 5305
intro 17179
intro 17180
mp 4005 5305 17181
intro 17182
dne 17183
mp 3970 17178 17184
intro 17185
mp 4006 17186 5305
mp 14997 5305 17187
intro 17188
gen 17189
mp 4008 5305 17190
intro 17191
dne 17192
mp 37 5305 17193
intro 17194
gen 17195
mp 4011 5305 17196
intro 17197
dne 17198
intro 17199
intro 17200
gen 17201
gen 17202
gen 17203
gen 17204
gen 17205
mp 4030 16773 17206
intro 17207
= 7426 240
imp 17209 89
all 17210
imp 17211 89
imp 17212 191
= 10446 545
imp 17214 89
all 17215
imp 17216 89
+ 414 112
= 17218 389
= 471 1318
imp 17220 89
all 17221
imp 17222 89
+ 1323 240
= 17 17224
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
imp 17223 17229
imp 17230 89
imp 17231 89
imp 3499 17232
imp 17233 89
imp 17234 89
imp 442 17235
imp 17236 89
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 7568 89
imp 3812 17244
imp 17245 89
imp 17246 89
imp 442 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 579
imp 17256 89
imp 17257 89
imp 17243 17258
imp 17259 89
imp 17260 89
imp 17219 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17217 17275
imp 17276 89
imp 17213 17277
imp 17278 89
= 240 604
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
imp 17284 610
imp 17283 612
imp 17286 89
imp 17285 17287
imp 17288 89
imp 17289 89
imp 17279 17290
imp 17291 89
imp 17292 89
all 17293
mp 17284 5305 5305
subst 15857 17 1 17295 16202
imp 17212 3671
imp 17255 3739
imp 17298 89
imp 17299 89
imp 17243 17300
imp 17301 89
imp 17302 89
imp 17219 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
all 17315
imp 17316 89
imp 17217 17317
imp 17318 89
imp 17297 17319
imp 17320 89
imp 3483 612
imp 3523 16959
imp 17323 89
imp 17324 89
imp 675 17325
imp 17326 89
imp 17327 89
imp 3492 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 3490 17342
imp 17343 89
imp 17322 17344
imp 17345 89
imp 3483 191
imp 675 3933
imp 17348 89
imp 17349 89
imp 3492 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 3490 17364
imp 17365 89
imp 17347 17366
imp 17367 89
imp 17368 610
imp 17346 17369
imp 4095 3671
imp 1009 3739
imp 17372 89
imp 17373 89
imp 2645 17374
imp 17375 89
imp 17376 89
imp 4101 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 4100 17391
imp 17392 89
imp 17371 17393
imp 17394 89
imp 4122 104
imp 17395 17396
all 17397
= 2195 112
imp 17399 89
all 17400
imp 17401 89
imp 17402 3671
= 113 389
imp 17404 89
all 17405
imp 17406 89
= 3677 626
imp 2240 3742
imp 17409 89
imp 17410 89
imp 17408 17411
imp 17412 89
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17407 17425
imp 17426 89
imp 17403 17427
imp 17428 89
imp 17402 191
imp 2240 3767
imp 17431 89
imp 17432 89
imp 17408 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 17407 17447
imp 17448 89
imp 17430 17449
imp 17450 89
imp 17451 104
imp 17429 17452
all 17453
all 17454
spec 3793 240 5305
spec 17455 127 17456
spec 17398 5 17457
spec 17370 1 17458
mp 17321 17459 5305
mp 17279 17460 5305
subst 610 1 17 17296 17461
subst 15818 5 17 17462 17295
mp 14997 5305 17463
intro 17464
mp 17283 5305 5305
subst 15857 17 0 17466 16202
subst 15818 0 17 17467 17466
mp 14997 5305 17468
intro 17469
mp 17284 17465 17470
intro 17471
dne 17472
intro 17473
mp 17286 5305 5305
intro 17475
intro 17476
mp 17288 5305 17477
intro 17478
dne 17479
mp 17286 17474 17480
intro 17481
mp 17285 5305 5305
intro 17483
intro 17484
mp 17288 5305 17485
intro 17486
dne 17487
mp 17285 17482 17488
intro 17489
mp 17289 5305 5305
intro 17491
intro 17492
mp 17291 5305 17493
intro 17494
dne 17495
mp 17289 17490 17496
intro 17497
mp 17279 5305 5305
intro 17499
intro 17500
mp 17291 5305 17501
intro 17502
dne 17503
mp 17279 17498 17504
intro 17505
mp 17292 17506 5305
mp 14997 5305 17507
intro 17508
gen 17509
mp 17294 5305 17510
intro 17511
dne 17512
intro 17513
mp 3894 5305 5305
intro 17515
intro 17516
mp 3896 5305 17517
intro 17518
dne 17519
mp 3894 17514 17520
intro 17521
mp 3893 5305 5305
intro 17523
intro 17524
mp 3896 5305 17525
intro 17526
dne 17527
mp 3893 17522 17528
intro 17529
mp 3897 5305 5305
intro 17531
intro 17532
mp 3899 5305 17533
intro 17534
dne 17535
mp 3897 17530 17536
intro 17537
mp 3887 5305 5305
intro 17539
intro 17540
mp 3899 5305 17541
intro 17542
dne 17543
mp 3887 17538 17544
intro 17545
mp 3900 17546 5305
mp 37 5305 17547
intro 17548
gen 17549
mp 3902 5305 17550
intro 17551
dne 17552
intro 17553
intro 17554
gen 17555
gen 17556
gen 17557
gen 17558
mp 3920 17208 17559
intro 17560
imp 3670 89
= 471 5
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
= 8 240
imp 17568 89
all 17569
imp 17570 89
imp 17567 17571
spec 2888 112 5305
spec 17572 17 17573
mp 17562 17574 5305
= 372 3595
imp 17576 89
all 17577
imp 17578 89
+ 3600 112
= 17 17580
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
imp 17579 17585
imp 17586 89
imp 17587 89
imp 3593 17588
imp 17589 89
imp 17590 89
imp 442 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
spec 3374 127 5305
imp 573 89
all 17603
spec 3374 17 5305
= 69 193
imp 17606 89
all 17607
= 59 0
imp 17609 89
spec 198 59 5305
= 0 59
= 0 1
imp 17613 89
imp 2921 17614
spec 189 0 5305
spec 17615 59 17616
= 356 148
imp 17618 89
all 17619
imp 17620 89
imp 2921 17621
imp 3134 17622
spec 2928 5 5305
spec 17623 1 17624
imp 1136 89
imp 3685 17626
imp 17627 89
imp 17628 89
imp 442 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 17637 2921
spec 3449 545 5305
spec 17638 5 17639
mp 3733 17640 5305
mp 2917 17625 17641
= 169 389
imp 17643 89
all 17644
imp 17645 89
imp 17646 467
all 17647
all 17648
imp 1508 89
imp 17649 17650
imp 17651 89
imp 17652 89
imp 442 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 17661 2921
spec 3449 112 5305
spec 17662 1 17663
mp 573 17664 5305
mp 2921 17642 17665
mp 2925 17617 17666
= 1 69
subst 17668 59 0 5305 16666
mp 17612 17667 17669
intro 17670
mp 17610 17611 17671
= 545 240
* 545 193
* 240 193
= 17674 17675
* 623 193
= 17677 17674
= 623 545
imp 17678 17679
* 414 193
= 17681 221
= 414 5
imp 17682 17683
all 17684
spec 229 545 5305
spec 17685 240 17686
spec 17680 1 17687
* 623 1
* 545 1
= 17689 17690
* 623 3009
= 17692 1
* 69 545
* 240 69
* 3009 623
= 17696 1
* 69 240
* 3009 545
= 17699 1
* 17 240
* 5 17701
* 545 3009
= 1 17703
= 17703 1
* 5 17
* 240 17706
* 17 112
* 545 17708
= 17709 1
* 240 17
* 5 17711
* 545 112
* 17 17713
= 17714 70
* 1 545
= 17690 17716
spec 66 240 5305
spec 17717 17 17718
refl 17712
law 17720
subst 17715 17711 17701 17719 17721
* 5 240
* 17723 17
* 17 545
* 17725 1
* 17 17690
= 17726 17727
* 148 1
* 112 59
= 17729 17730
all 17731
spec 86 5 5305
spec 17732 240 17733
spec 17728 17 17734
* 240 5
* 17736 17
* 545 17
* 17738 112
= 17739 16354
spec 17717 5 17718
refl 17737
law 17742
subst 17740 17736 17723 17741 17743
= 1 17739
* 17738 1
* 545 70
= 17746 17747
* 623 5
* 17749 1
* 623 59
= 17750 17751
all 17752
spec 86 240 5305
spec 17753 5 17754
spec 17748 17 17755
subst 17745 17737 17707 17756 17743
subst 17710 17737 17724 17744 17757
subst 17710 17724 17712 17735 17758
subst 17710 17712 17702 17722 17759
= 17703 17690
= 2930 16354
spec 66 17 5305
spec 17762 5 17763
refl 17695
law 17765
subst 17761 69 17706 17764 17766
subst 17705 17707 17702 17760 17767
subst 17704 17695 17702 17768 17766
* 17706 240
* 17708 1
* 17 2930
= 17771 17772
spec 17732 17 17733
spec 17773 240 17774
= 17699 17716
refl 17698
law 17777
subst 17776 69 17706 17764 17778
subst 17700 17770 17702 17775 17779
subst 17700 17702 17695 17769 17780
= 1 17699
imp 4369 89
imp 17649 17783
imp 17784 89
imp 17785 89
imp 442 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
all 17792
imp 17793 89
= 7426 3814
imp 17795 89
all 17796
imp 17797 89
+ 3819 545
= 17 17799
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
imp 17798 17804
imp 17805 89
imp 17806 89
imp 3812 17807
imp 17808 89
imp 17809 89
imp 442 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
+ 623 127
= 17819 414
imp 2199 16863
* 59 389
= 17822 17
imp 17823 89
imp 573 17824
imp 17825 89
imp 17826 89
imp 537 17827
imp 17828 89
imp 17829 89
imp 2240 17830
imp 17831 89
imp 17832 89
imp 2205 17833
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 2204 17847
imp 17848 89
imp 17821 17849
imp 17850 89
= 545 0
imp 4035 17852
* 59 406
= 17854 17
imp 17855 89
imp 573 17856
imp 17857 89
imp 17858 89
imp 2569 17859
imp 17860 89
imp 17861 89
imp 4065 17862
imp 17863 89
imp 17864 89
imp 4041 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 4040 17879
imp 17880 89
imp 17853 17881
imp 17882 89
+ 414 240
= 17884 389
= 625 1318
imp 17886 89
all 17887
imp 17888 89
+ 1323 623
= 17 17890
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
imp 17889 17895
imp 17896 89
imp 17897 89
imp 3499 17898
imp 17899 89
imp 17900 89
imp 442 17901
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
all 17907
imp 17908 89
* 2930 545
= 17910 127
imp 17599 17911
imp 17818 17912
imp 17909 17913
imp 17885 17914
imp 17883 17915
= 623 0
imp 2112 17917
* 59 425
= 17919 17
imp 17920 89
imp 573 17921
imp 17922 89
imp 17923 89
imp 2154 17924
imp 17925 89
imp 17926 89
imp 985 17927
imp 17928 89
imp 17929 89
imp 2120 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 2118 17944
imp 17945 89
imp 17918 17946
imp 17947 89
+ 389 545
= 17949 406
= 2611 650
imp 17951 89
all 17952
imp 17953 89
+ 655 414
= 17 17955
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
imp 17954 17960
imp 17961 89
imp 17962 89
imp 646 17963
imp 17964 89
imp 17965 89
imp 442 17966
imp 17967 89
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 405 89
imp 3562 17975
imp 17976 89
imp 17977 89
imp 442 17978
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
= 16986 240
imp 17986 17987
imp 3523 17988
imp 17974 17989
imp 17950 17990
imp 17948 17991
all 17992
= 414 0
imp 12733 17994
* 59 626
= 17996 17
imp 17997 89
imp 573 17998
imp 17999 89
imp 18000 89
imp 2793 18001
imp 18002 89
imp 18003 89
imp 1845 18004
imp 18005 89
imp 18006 89
imp 12739 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 12738 18021
imp 18022 89
imp 17995 18023
imp 18024 89
+ 406 623
= 18026 425
imp 17637 3525
imp 1009 18028
imp 2645 18029
imp 18027 18030
imp 18025 18031
all 18032
all 18033
= 389 0
imp 857 18035
* 59 647
= 18037 17
imp 18038 89
imp 573 18039
imp 18040 89
imp 18041 89
imp 710 18042
imp 18043 89
imp 18044 89
imp 899 18045
imp 18046 89
imp 18047 89
imp 863 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 862 18062
imp 18063 89
imp 18036 18064
imp 18065 89
imp 573 17823
imp 537 18067
imp 2240 18068
imp 2205 18069
imp 18066 18070
all 18071
all 18072
all 18073
imp 1732 3484
imp 1621 3529
imp 18076 89
imp 18077 89
imp 1773 18078
imp 18079 89
imp 18080 89
imp 1738 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 1737 18095
imp 18096 89
imp 18075 18097
imp 18098 89
imp 2569 3621
imp 4065 18100
imp 4041 18101
imp 18099 18102
all 18103
all 18104
all 18105
all 18106
imp 16410 3484
imp 4218 3532
imp 18109 89
imp 18110 89
imp 16416 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
all 18123
imp 18124 89
imp 16415 18125
imp 18126 89
imp 18108 18127
imp 18128 89
= 3554 509
imp 985 3622
imp 18130 18131
imp 18129 18132
all 18133
all 18134
all 18135
all 18136
all 18137
spec 3631 414 5305
spec 18138 623 18139
spec 18107 240 18140
spec 18074 127 18141
spec 18034 112 18142
spec 17993 17 18143
spec 17916 5 18144
mp 17851 18145 5305
mp 17820 18146 5305
mp 17818 18147 5305
mp 3709 18148 5305
mp 17794 18149 5305
subst 17782 17698 112 18150 17778
subst 15818 17698 17695 17781 18151
imp 2199 17852
imp 537 17859
imp 18154 89
imp 18155 89
imp 2240 18156
imp 18157 89
imp 18158 89
imp 2205 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
all 18171
imp 18172 89
imp 2204 18173
imp 18174 89
imp 18153 18175
imp 18176 89
imp 4035 17917
imp 2569 17924
imp 18179 89
imp 18180 89
imp 4065 18181
imp 18182 89
imp 18183 89
imp 4041 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
imp 4040 18198
imp 18199 89
imp 18178 18200
imp 18201 89
* 2930 623
= 18203 127
imp 17599 18204
imp 17818 18205
imp 17909 18206
imp 17885 18207
imp 18202 18208
imp 2112 17994
imp 2154 18001
imp 18211 89
imp 18212 89
imp 985 18213
imp 18214 89
imp 18215 89
imp 2120 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 2118 18230
imp 18231 89
imp 18210 18232
imp 18233 89
= 3524 240
imp 17986 18235
imp 3523 18236
imp 17974 18237
imp 17950 18238
imp 18234 18239
all 18240
imp 12733 18035
imp 2793 18042
imp 18243 89
imp 18244 89
imp 1845 18245
imp 18246 89
imp 18247 89
imp 12739 18248
imp 18249 89
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
all 18260
imp 18261 89
imp 12738 18262
imp 18263 89
imp 18242 18264
imp 18265 89
imp 17637 17823
imp 1009 18267
imp 2645 18268
imp 18027 18269
imp 18266 18270
all 18271
all 18272
= 406 0
imp 857 18274
* 59 509
= 18276 17
imp 18277 89
imp 573 18278
imp 18279 89
imp 18280 89
imp 710 18281
imp 18282 89
imp 18283 89
imp 899 18284
imp 18285 89
imp 18286 89
imp 863 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
imp 862 18301
imp 18302 89
imp 18275 18303
imp 18304 89
imp 573 17855
imp 537 18306
imp 2240 18307
imp 2205 18308
imp 18305 18309
all 18310
all 18311
all 18312
spec 18107 545 18140
spec 18313 127 18314
spec 18273 112 18315
spec 18241 17 18316
spec 18209 5 18317
mp 18177 18318 5305
mp 17820 18319 5305
mp 17818 18320 5305
mp 3709 18321 5305
mp 17794 18322 5305
subst 17697 112 17695 18152 18323
* 5 17725
= 1 17696
* 17706 545
spec 17773 545 17774
* 1 623
= 17696 18329
refl 17694
law 18331
subst 18330 69 17706 17764 18332
subst 17697 18327 18325 18328 18333
subst 18326 17694 18325 18334 18332
* 545 17706
* 623 17708
= 18337 1
* 5 17738
* 623 112
* 17 18340
= 18341 70
= 17689 18329
spec 66 545 5305
spec 18343 17 18344
refl 18339
law 18346
subst 18342 17738 17725 18345 18347
* 5 545
* 18349 17
* 17 623
* 18351 1
* 17 17689
= 18352 18353
spec 17732 545 17733
spec 18354 17 18355
* 545 5
* 18357 17
* 623 17
* 18359 112
= 18360 16354
spec 18343 5 18344
refl 18358
law 18363
subst 18361 18357 18349 18362 18364
= 1 18360
* 18359 1
* 623 70
= 18367 18368
* 414 5
* 18370 1
* 414 59
= 18371 18372
all 18373
spec 86 545 5305
spec 18374 5 18375
spec 18369 17 18376
subst 18366 18358 18336 18377 18364
subst 18338 18358 18350 18365 18378
subst 18338 18350 18339 18356 18379
subst 18338 18339 18325 18348 18380
= 17692 17689
* 545 69
refl 18383
law 18384
subst 18382 69 17706 17764 18385
subst 17693 18336 18325 18381 18386
subst 17693 18325 17694 18335 18387
subst 17693 17694 17695 18324 18388
subst 17691 69 193 5305 18389
mp 17676 17688 18390
mp 17673 5305 18391
intro 18392
gen 18393
mp 17608 17672 18394
intro 18395
dne 18396
mp 15767 5305 18397
intro 18398
gen 18399
mp 17604 17605 18400
intro 18401
dne 18402
mp 15766 5305 18403
intro 18404
gen 18405
mp 17601 17602 18406
intro 18407
dne 18408
mp 14997 5305 18409
intro 18410
gen 18411
mp 17601 17602 18412
intro 18413
dne 18414
mp 37 5305 18415
intro 18416
gen 18417
mp 3675 17575 18418
intro 18419
dne 18420
mp 104 5305 18421
intro 18422
imp 3887 191
imp 3798 18424
= 7426 17
imp 18426 89
all 18427
imp 18428 89
imp 18429 191
= 25 545
imp 18431 89
all 18432
imp 18433 89
= 3554 389
imp 17243 3640
imp 18436 89
imp 18437 89
imp 18435 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
imp 18434 18452
imp 18453 89
imp 18430 18454
imp 18455 89
imp 18456 191
imp 18429 18457
all 18458
spec 3665 112 5305
spec 18459 17 18460
spec 18425 1 18461
mp 3670 18462 5305
mp 3788 18463 5305
subst 5316 1 0 18464 5573
spec 18425 5 18461
mp 3670 18466 5305
mp 3763 18467 5305
subst 610 0 1 18465 18468
mp 104 5305 18469
intro 18470
mp 17562 18423 18471
intro 18472
dne 18473
intro 18474
intro 18475
gen 18476
gen 18477
gen 18478
gen 18479
mp 3794 17561 18480
intro 18481
mp 3637 5305 5305
intro 18483
intro 18484
mp 3660 5305 18485
intro 18486
dne 18487
mp 3636 18488 5305
intro 18489
intro 18490
gen 18491
gen 18492
gen 18493
mp 3666 18482 18494
intro 18495
mp 3550 5305 5305
intro 18497
intro 18498
mp 3552 5305 18499
intro 18500
dne 18501
spec 3488 112 5305
mp 3555 18503 5305
intro 18504
mp 3490 18502 18505
= 17698 112
= 17699 127
* 16351 623
= 18509 240
* 240 127
* 18511 414
= 18512 545
* 545 240
* 18514 389
= 18515 1
imp 10651 89
imp 646 18517
imp 18518 89
imp 18519 89
imp 442 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 10804 89
imp 508 18529
imp 18530 89
imp 18531 89
imp 442 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 7458 89
imp 508 18541
imp 18542 89
imp 18543 89
imp 442 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
= 623 1
imp 18552 18553
imp 18540 18554
imp 7513 89
imp 2212 18556
imp 18557 89
imp 18558 89
imp 442 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 18564 89
all 18565
imp 18566 89
imp 18567 104
imp 2569 18568
all 18569
spec 3478 406 5305
spec 18570 545 18571
spec 18555 17 18572
mp 18528 18573 5305
mp 675 18574 5305
subst 10376 545 17 18575 10378
* 1 240
* 18577 389
= 18578 112
imp 10580 89
imp 3499 18580
imp 18581 89
imp 18582 89
imp 442 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
imp 7938 89
imp 646 18592
imp 18593 89
imp 18594 89
imp 442 18595
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 18603 15768
imp 18528 18604
imp 18552 104
imp 537 18606
all 18607
spec 3478 389 5305
spec 18608 240 18609
spec 18605 5 18610
mp 18591 18611 5305
mp 3523 18612 5305
subst 10542 240 5 18613 11433
* 70 389
= 18615 112
imp 15795 89
imp 3685 18617
imp 18618 89
imp 18619 89
imp 442 18620
imp 18621 89
imp 18622 89
all 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
= 2611 3814
imp 18629 89
all 18630
imp 18631 89
+ 3819 414
= 17 18633
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
imp 18632 18638
imp 18639 89
imp 18640 89
imp 3812 18641
imp 18642 89
imp 18643 89
imp 442 18644
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 4786 89
imp 3812 18653
imp 18654 89
imp 18655 89
imp 442 18656
imp 18657 89
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 18664 13364
imp 18652 18665
imp 1331 89
imp 3499 18667
imp 18668 89
imp 18669 89
imp 442 18670
imp 18671 89
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 18678 104
imp 3523 18679
all 18680
spec 3478 623 5305
spec 18681 127 18682
spec 18666 1 18683
mp 18628 18684 5305
imp 3152 467
all 18686
all 18687
* 261 5
s 18689
= 239 18690
imp 18691 89
all 18692
imp 18693 89
* 1 18690
+ 18695 127
= 17 18696
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 18694 18701
imp 18702 89
imp 18703 89
imp 18688 18704
imp 18705 89
imp 18706 89
imp 442 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
+ 389 623
= 3491 18716
+ 1 414
= 10438 18718
= 127 414
imp 18719 18720
= 10540 13
= 240 5
imp 18722 18723
all 18724
spec 46 112 5305
spec 18725 623 18726
spec 18721 389 18727
+ 406 127
= 18729 1
+ 406 414
= 1 18731
refl 18716
law 18733
subst 18732 18716 406 5305 18734
subst 18730 406 18716 18735 5305
mp 18717 18728 18736
subst 18715 112 623 18737 5305
mp 17637 18685 18738
subst 11436 127 1 18739 12439
subst 18616 1 127 18740 5305
subst 18579 5 240 18614 18741
subst 18516 17 545 18576 18742
intro 18743
mp 3525 5305 5305
intro 18745
intro 18746
mp 3527 5305 18747
intro 18748
dne 18749
mp 3525 18744 18750
intro 18751
mp 573 5305 5305
intro 18753
intro 18754
mp 3527 5305 18755
intro 18756
dne 18757
mp 573 18752 18758
intro 18759
mp 3528 5305 5305
intro 18761
intro 18762
mp 3530 5305 18763
intro 18764
dne 18765
mp 3528 18760 18766
intro 18767
mp 3523 5305 5305
intro 18769
intro 18770
mp 3530 5305 18771
intro 18772
dne 18773
mp 3523 18768 18774
intro 18775
mp 3531 5305 5305
intro 18777
intro 18778
mp 3533 5305 18779
intro 18780
dne 18781
mp 3531 18776 18782
intro 18783
mp 675 5305 5305
intro 18785
intro 18786
mp 3533 5305 18787
intro 18788
dne 18789
mp 675 18784 18790
intro 18791
mp 3534 5305 5305
intro 18793
intro 18794
mp 3536 5305 18795
intro 18796
dne 18797
mp 3534 18792 18798
intro 18799
mp 3492 5305 5305
intro 18801
intro 18802
mp 3536 5305 18803
intro 18804
dne 18805
mp 3492 18800 18806
intro 18807
mp 3537 18808 5305
mp 18513 5305 18809
intro 18810
gen 18811
mp 3539 5305 18812
intro 18813
dne 18814
mp 18510 5305 18815
intro 18816
gen 18817
mp 3542 5305 18818
intro 18819
dne 18820
mp 18508 5305 18821
intro 18822
gen 18823
mp 3545 5305 18824
intro 18825
dne 18826
mp 18507 5305 18827
intro 18828
gen 18829
mp 3548 18506 18830
intro 18831
dne 18832
intro 18833
intro 18834
intro 18835
intro 18836
intro 18837
gen 18838
gen 18839
gen 18840
gen 18841
gen 18842
gen 18843
gen 18844
mp 3632 18496 18845
intro 18846
= 169 624
imp 18848 89
all 18849
imp 18850 89
imp 18851 467
all 18852
all 18853
imp 13895 89
imp 18854 18855
imp 18856 89
imp 18857 89
imp 442 18858
imp 18859 89
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
imp 13925 89
imp 18854 18867
imp 18868 89
imp 18869 89
imp 442 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 18878 104
imp 18866 18879
all 18880
all 18881
imp 3478 18882
all 18883
imp 4774 89
imp 2896 18885
imp 18886 89
imp 18887 89
imp 442 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
imp 3387 104
imp 18896 18897
all 18898
all 18899
ind 3478
spec 3389 1 5305
mp 3387 18902 5305
subst 5316 1 51 18903 5573
spec 3389 5 5305
mp 18896 18905 5305
subst 610 51 1 18904 18906
intro 18907
intro 18908
gen 18909
gen 18910
mp 18900 18901 18911
= 17 266
imp 18913 89
imp 573 18914
imp 18915 89
imp 18916 89
all 18917
= 169 2610
imp 18919 89
all 18920
imp 18921 89
imp 18922 467
all 18923
all 18924
imp 4551 89
imp 18925 18926
imp 18927 89
imp 18928 89
imp 442 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
= 5 249
imp 18938 89
imp 17661 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
imp 18937 18944
spec 3446 17 5305
spec 18945 5 18946
mp 18866 18947 5305
= 17 249
imp 18949 89
imp 17661 18950
imp 18951 89
imp 18952 89
all 18953
imp 4525 89
imp 18925 18955
imp 18956 89
imp 18957 89
imp 442 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
= 169 390
imp 18967 89
all 18968
imp 18969 89
imp 18970 467
all 18971
all 18972
imp 5909 89
imp 18973 18974
imp 18975 89
imp 18976 89
imp 442 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 18982 89
all 18983
imp 18984 89
* 241 1
= 5 18986
imp 18987 89
imp 17599 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18985 18993
spec 3446 112 5305
spec 18994 5 18995
mp 18966 18996 5305
* 241 17
= 18998 1
mp 18949 5305 5305
intro 19000
intro 19001
mp 18951 5305 19002
intro 19003
dne 19004
subst 15857 17 249 19005 16202
= 18998 18986
= 471 3595
imp 19008 89
all 19009
imp 19010 89
+ 3600 240
= 17 19012
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
imp 19011 19017
imp 19018 89
imp 19019 89
imp 3593 19020
imp 19021 89
imp 19022 89
imp 442 19023
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
all 19029
imp 19030 89
imp 17599 610
imp 19031 19032
imp 17986 104
imp 3733 19034
all 19035
spec 19036 5 5305
spec 19033 1 19037
= 112 246
imp 19039 89
imp 17794 19040
mp 17794 5305 5305
intro 19042
intro 19043
mp 19041 5305 19044
intro 19045
dne 19046
mp 17794 19038 19047
mp 17661 5305 5305
intro 19049
intro 19050
mp 18951 5305 19051
intro 19052
dne 19053
mp 17661 19048 19054
refl 246
law 19056
subst 19007 5 1 19055 19057
subst 18999 249 17 19006 19058
mp 19039 5305 5305
intro 19060
intro 19061
mp 19041 5305 19062
intro 19063
dne 19064
subst 15818 246 17 19059 19065
mp 14997 5305 19066
intro 19067
gen 19068
mp 18954 18997 19069
intro 19070
dne 19071
mp 37 5305 19072
intro 19073
gen 19074
mp 18918 18948 19075
intro 19076
dne 19077
intro 19078
intro 19079
gen 19080
gen 19081
intro 19082
gen 19083
mp 18884 18912 19084
mp 3479 18847 19085
intro 19086
imp 3402 2921
all 19088
imp 3449 19089
all 19090
imp 3387 2921
all 19092
ind 3449
spec 2912 0 5305
subst 2921 51 1 18904 19095
intro 19096
gen 19097
mp 19093 19094 19098
= 5 266
imp 19100 89
imp 573 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 18878 19106
spec 3446 5 5305
spec 19107 1 19108
mp 3402 19109 5305
subst 4979 5 3437 5305 5313
= 356 261
imp 19112 89
all 19113
imp 19114 89
= 356 238
imp 19116 89
all 19117
imp 19118 89
= 356 246
imp 19120 89
all 19121
imp 19122 89
imp 2921 19123
imp 19119 19124
spec 2928 168 5305
spec 19125 1 19126
spec 2912 17 5305
mp 19115 19127 19128
imp 573 2921
spec 19130 1 5305
mp 3436 19131 5305
mp 2921 19129 19132
subst 2921 3437 5 19111 19133
intro 19134
mp 3438 5305 5305
intro 19136
intro 19137
mp 3440 5305 19138
intro 19139
dne 19140
mp 3438 19135 19141
intro 19142
mp 3436 5305 5305
intro 19144
intro 19145
mp 3440 5305 19146
intro 19147
dne 19148
mp 3436 19143 19149
intro 19150
mp 3441 19151 5305
mp 2917 5305 19152
intro 19153
gen 19154
mp 3443 19110 19155
intro 19156
dne 19157
intro 19158
gen 19159
intro 19160
gen 19161
mp 19091 19099 19162
mp 3450 19087 19163
intro 19164
imp 18918 89
= 112 249
imp 19167 89
imp 17661 19168
imp 19169 89
imp 19170 89
all 19171
imp 19172 89
s 18998
= 7 19174
imp 19175 89
all 19176
imp 19177 89
* 1 19174
+ 19179 5
= 112 19180
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 19178 19185
imp 19186 89
imp 19187 89
all 19188
= 240 300
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
imp 298 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
all 19199
spec 2996 5 5305
spec 19200 1 19201
spec 2994 112 19202
= 127 18986
imp 19204 89
imp 17599 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
spec 19208 1 5305
= 127 435
imp 19212 89
all 19213
imp 19214 89
imp 19215 89
imp 434 19216
imp 19217 89
= 545 300
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
imp 298 19223
imp 19224 89
= 545 459
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
imp 457 19230
imp 19231 89
imp 19225 19232
imp 541 19233
all 19234
all 19235
= 169 548
imp 19237 89
all 19238
imp 19239 89
+ 553 17
= 127 19241
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
imp 19240 19246
imp 19247 89
imp 19248 89
imp 19236 19249
imp 19250 89
imp 19251 89
imp 19218 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
spec 17659 17 5305
* 51 17
s 19259
= 430 19260
imp 19261 89
all 19262
imp 19263 89
* 1 19260
+ 19265 51
= 112 19266
imp 19267 89
all 19268
imp 19269 89
imp 19270 89
imp 19264 19271
imp 19272 89
* 451 127
s 19274
= 450 19275
imp 19276 89
all 19277
imp 19278 89
* 1 19275
+ 19280 448
= 240 19281
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
imp 19279 19286
imp 19287 89
imp 3309 19288
imp 3406 19289
all 19290
all 19291
imp 19292 19188
imp 19293 89
imp 19294 89
imp 19273 19295
imp 19296 89
spec 19255 5 5305
mp 19273 5305 5305
= 372 2610
imp 19300 89
all 19301
imp 19302 89
= 7 3040
imp 19304 89
all 19305
imp 19306 89
* 1 3040
+ 19308 5
= 545 19309
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
imp 19307 19314
imp 19315 89
+ 18690 1
* 780 240
s 19318
= 19317 19319
imp 19320 89
all 19321
imp 19322 89
* 1 19319
+ 19324 18689
= 545 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19323 19330
imp 19331 89
imp 19316 19332
imp 19303 19333
* 451 545
s 19335
= 450 19336
imp 19337 89
all 19338
imp 19339 89
* 1 19336
+ 19341 448
= 623 19342
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
imp 19340 19347
imp 19348 89
imp 3167 19349
imp 18970 19350
all 19351
spec 19352 5 5305
spec 19334 1 19353
= 944 624
imp 19355 89
all 19356
imp 19357 89
= 372 414
imp 19359 89
all 19360
imp 19361 89
= 420 5
imp 19363 89
all 19364
imp 19365 89
= 372 5
imp 19367 89
all 19368
imp 19369 89
imp 19366 19370
imp 19362 19371
= 239 17
imp 19373 89
all 19374
imp 19375 89
= 239 5
imp 19377 89
all 19378
imp 19379 89
imp 108 19380
imp 19376 19381
all 19382
spec 125 6 5305
spec 19383 545 19384
spec 19372 546 19385
mp 3406 19386 5305
spec 102 545 5305
mp 19358 19387 19388
mp 18851 19354 19389
mp 3309 19390 5305
intro 19391
intro 19392
gen 19393
gen 19394
mp 19292 5305 19395
mp 19187 19396 5305
intro 19397
mp 19294 19299 19398
intro 19399
mp 19297 19298 19400
intro 19401
mp 19257 19258 19402
intro 19403
mp 17661 5305 19404
+ 3411 1
* 13880 17
s 19407
= 19406 19408
imp 19409 89
all 19410
imp 19411 89
* 1 19408
+ 19413 3410
= 112 19414
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
imp 19412 19419
imp 19420 89
= 239 19408
imp 19422 89
all 19423
imp 19424 89
+ 19413 127
= 112 19426
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
imp 19425 19431
imp 19432 89
* 4480 112
s 19434
= 471 19435
imp 19436 89
all 19437
imp 19438 89
* 1 19435
+ 19440 240
= 127 19441
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
imp 19439 19446
imp 19447 89
= 7 19435
imp 19449 89
all 19450
imp 19451 89
+ 19440 5
= 127 19453
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
imp 19452 19458
imp 19459 89
imp 19460 15818
imp 19448 19461
* 4324 127
s 19463
= 169 19464
imp 19465 89
all 19466
imp 19467 89
* 1 19464
+ 19469 17
= 240 19470
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
imp 19468 19475
imp 19476 89
= 7 19464
imp 19478 89
all 19479
imp 19480 89
+ 19469 5
= 240 19482
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
imp 19481 19487
imp 19488 89
imp 19489 104
imp 19477 19490
all 19491
= 169 3040
imp 19493 89
all 19494
imp 19495 89
+ 19308 17
= 545 19497
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
imp 19496 19502
imp 19503 89
imp 19316 104
imp 19504 19505
all 19506
all 19507
= 623 329
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
imp 327 19513
imp 19514 89
= 623 341
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
imp 340 19520
imp 19521 89
imp 19522 104
imp 19515 19523
all 19524
all 19525
all 19526
spec 354 17 5305
spec 19527 5 19528
spec 19508 238 19529
spec 19492 112 19530
spec 19462 249 19531
mp 19433 19532 5305
= 471 241
imp 19534 89
all 19535
imp 19536 89
= 7426 546
imp 19538 89
all 19539
imp 19540 89
* 546 112
s 19542
= 7 19543
imp 19544 89
all 19545
imp 19546 89
* 1 19543
+ 19548 5
= 127 19549
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
imp 19547 19554
imp 19555 89
+ 548 1
= 19557 19435
imp 19558 89
all 19559
imp 19560 89
+ 19440 547
= 127 19562
imp 19563 89
all 19564
imp 19565 89
imp 19566 89
imp 19561 19567
imp 19568 89
imp 19556 19569
imp 19541 19570
imp 18851 19289
all 19572
spec 19573 127 5305
spec 19571 1 19574
spec 92 238 5305
mp 19537 19575 19576
mp 19187 19577 5305
mp 19421 19533 19578
mp 19167 19405 19579
intro 19580
mp 19170 19211 19581
intro 19582
mp 19210 5305 19583
intro 19584
gen 19585
mp 19189 19203 19586
intro 19587
dne 19588
intro 19589
mp 1117 5305 5305
intro 19591
intro 19592
mp 3392 5305 19593
intro 19594
dne 19595
mp 1117 19590 19596
intro 19597
mp 3341 5305 5305
intro 19599
intro 19600
mp 3392 5305 19601
intro 19602
dne 19603
mp 3341 19598 19604
intro 19605
mp 3393 5305 5305
intro 19607
intro 19608
mp 3395 5305 19609
intro 19610
dne 19611
mp 3393 19606 19612
intro 19613
mp 442 5305 5305
intro 19615
intro 19616
mp 3395 5305 19617
intro 19618
dne 19619
mp 442 19614 19620
intro 19621
mp 3396 19622 5305
mp 19173 5305 19623
intro 19624
gen 19625
mp 3398 5305 19626
intro 19627
dne 19628
mp 19166 5305 19629
intro 19630
gen 19631
mp 3401 5305 19632
intro 19633
dne 19634
intro 19635
gen 19636
gen 19637
mp 3447 19165 19638
intro 19639
= 5 51
= 17 51
= 239 19260
imp 19643 89
all 19644
imp 19645 89
+ 19265 127
= 112 19647
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
imp 19646 19652
imp 19653 89
= 7 19260
imp 19655 89
all 19656
imp 19657 89
+ 19265 5
= 112 19659
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
imp 19658 19664
imp 19665 89
imp 19666 4977
imp 19654 19667
* 51 112
s 19669
= 169 19670
imp 19671 89
all 19672
imp 19673 89
* 1 19670
+ 19675 17
= 127 19676
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
imp 19674 19681
imp 19682 89
= 7 19670
imp 19684 89
all 19685
imp 19686 89
+ 19675 5
= 127 19688
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
imp 19687 19693
imp 19694 89
imp 19695 104
imp 19683 19696
all 19697
= 545 329
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
imp 327 19703
imp 19704 89
= 545 341
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
imp 340 19710
imp 19711 89
imp 19712 104
imp 19705 19713
all 19714
all 19715
all 19716
spec 354 5 5305
spec 19717 1 19718
spec 352 0 19719
spec 19698 17 19720
spec 19668 51 19721
mp 384 19722 5305
mp 442 19723 5305
intro 19724
mp 384 5305 5305
intro 19726
intro 19727
mp 3377 5305 19728
intro 19729
dne 19730
mp 384 19725 19731
intro 19732
mp 2896 5305 5305
intro 19734
intro 19735
mp 3377 5305 19736
intro 19737
dne 19738
mp 2896 19733 19739
intro 19740
mp 3378 5305 5305
intro 19742
intro 19743
mp 3380 5305 19744
intro 19745
dne 19746
mp 3378 19741 19747
intro 19748
mp 3380 5305 19617
intro 19750
dne 19751
mp 442 19749 19752
intro 19753
mp 3381 19754 5305
mp 19642 5305 19755
intro 19756
gen 19757
mp 3383 5305 19758
intro 19759
dne 19760
mp 19641 5305 19761
intro 19762
gen 19763
mp 3386 5305 19764
intro 19765
dne 19766
intro 19767
gen 19768
mp 3390 19640 19769
intro 19770
imp 3402 89
all 19772
imp 19773 89
imp 3374 19774
all 19775
imp 3387 89
all 19777
imp 19778 89
ind 3374
spec 19777 51 5305
mp 2908 19781 5305
intro 19782
mp 19779 19780 19783
imp 18878 89
all 19785
imp 19786 89
spec 19785 58 5305
* 241 112
s 19789
+ 19790 1
= 19791 13882
imp 19792 89
all 19793
imp 19794 89
+ 13887 19789
= 17 19796
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
imp 19795 19801
imp 19802 89
imp 19803 89
imp 18854 19804
imp 19805 89
imp 19806 89
imp 442 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
imp 3436 19815
spec 3370 5 5305
spec 19816 1 19817
mp 3334 19818 5305
mp 3368 19788 19819
intro 19820
mp 19787 5305 19821
intro 19822
gen 19823
mp 3373 5305 19824
intro 19825
dne 19826
intro 19827
gen 19828
mp 19776 19784 19829
mp 3375 19771 19830
intro 19831
* 241 127
s 19833
+ 19834 1
= 19835 13882
imp 19836 89
all 19837
imp 19838 89
+ 13887 19833
= 17 19840
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
imp 19839 19845
imp 19846 89
imp 19847 89
imp 18854 19848
imp 19849 89
imp 19850 89
imp 442 19851
imp 19852 89
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
* 546 240
s 19860
+ 19861 1
= 19862 4482
imp 19863 89
all 19864
imp 19865 89
+ 4487 19860
= 17 19867
imp 19868 89
all 19869
imp 19870 89
imp 19871 89
imp 19866 19872
imp 19873 89
imp 19874 89
imp 18925 19875
imp 19876 89
imp 19877 89
imp 442 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
= 7 3037
imp 19887 89
all 19888
imp 19889 89
* 1 3037
+ 19891 5
= 545 19892
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
imp 19890 19897
imp 19898 89
imp 19899 307
imp 18922 19900
all 19901
all 19902
imp 19903 89
imp 19874 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
all 19910
imp 3167 307
imp 18970 19912
all 19913
all 19914
imp 19915 89
imp 5909 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
all 19922
imp 19923 89
* 261 17
= 389 3255
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
imp 3253 19930
imp 19931 89
imp 19932 307
imp 3247 19933
all 19934
all 19935
imp 19936 89
imp 3243 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
all 19943
imp 19944 89
all 19945
all 19946
spec 3278 5 5305
spec 19947 1 19948
spec 3276 261 19949
spec 19924 19925 19950
* 624 545
s 19952
+ 19953 1
= 19954 4326
imp 19955 89
all 19956
imp 19957 89
+ 4331 19952
= 17 19959
imp 19960 89
all 19961
imp 19962 89
imp 19963 89
imp 19958 19964
imp 19965 89
imp 19966 89
imp 18973 19967
imp 19968 89
imp 19969 89
imp 442 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
= 169 748
imp 19979 89
all 19980
imp 19981 89
imp 19982 467
all 19983
all 19984
* 2610 623
s 19986
+ 19987 1
= 19988 7429
imp 19989 89
all 19990
imp 19991 89
+ 7434 19986
= 17 19993
imp 19994 89
all 19995
imp 19996 89
imp 19997 89
imp 19992 19998
imp 19999 89
imp 20000 89
imp 19985 20001
imp 20002 89
imp 20003 89
imp 442 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
= 112 435
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 434 20017
imp 20018 89
= 240 459
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 457 20024
imp 20025 89
imp 19196 20026
imp 18970 20027
all 20028
all 20029
= 112 19959
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
imp 19958 20035
imp 20036 89
imp 20037 89
imp 20030 20038
imp 20039 89
imp 20040 89
imp 20019 20041
imp 20042 89
imp 20043 89
all 20044
imp 20045 89
spec 20010 5 5305
spec 20044 1 5305
= 430 19670
imp 20049 89
all 20050
imp 20051 89
+ 19675 51
= 127 20053
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
imp 20052 20058
imp 20059 89
= 356 546
imp 20061 89
all 20062
imp 20063 89
= 356 624
imp 20065 89
all 20066
imp 20067 89
* 51 127
s 20069
= 7 20070
imp 20071 89
all 20072
imp 20073 89
* 1 20070
+ 20075 5
= 240 20076
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
imp 20074 20081
imp 20082 89
imp 20083 19666
imp 20068 20084
spec 19902 0 5305
spec 20085 51 20086
spec 2912 240 5305
mp 20064 20087 20088
mp 20060 20089 5305
mp 442 5305 20090
= 5 623
imp 20092 89
* 451 240
s 20094
= 450 20095
imp 20096 89
all 20097
imp 20098 89
* 1 20095
+ 20100 448
= 545 20101
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 20099 20106
imp 20107 89
+ 451 1
= 20109 2610
imp 20110 89
all 20111
imp 20112 89
+ 780 1
= 20114 390
imp 20115 89
all 20116
imp 20117 89
* 780 545
s 20119
= 7 20120
imp 20121 89
all 20122
imp 20123 89
* 1 20120
+ 20125 5
= 623 20126
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
imp 20124 20131
imp 20132 89
= 7 782
imp 20134 89
all 20135
imp 20136 89
+ 787 5
= 240 20138
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
imp 20137 20143
imp 20144 89
imp 20133 20145
imp 20118 20146
imp 3262 19899
imp 19982 20148
all 20149
spec 20150 6 5305
spec 20147 58 20151
= 20114 6
imp 20153 89
all 20154
imp 20155 89
imp 19370 20156
spec 175 6 5305
spec 20157 623 20158
mp 541 20159 5305
mp 20113 20152 20160
= 372 389
imp 20162 89
all 20163
imp 20164 89
* 261 545
s 20166
= 7 20167
imp 20168 89
all 20169
imp 20170 89
* 1 20167
+ 20172 5
= 623 20173
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
imp 20171 20178
imp 20179 89
= 19317 20120
imp 20181 89
all 20182
imp 20183 89
+ 20125 18689
= 623 20185
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
imp 20184 20190
imp 20191 89
imp 20180 20192
imp 20165 20193
* 451 623
s 20195
= 450 20196
imp 20197 89
all 20198
imp 20199 89
* 1 20196
+ 20201 448
= 414 20202
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
imp 20200 20207
imp 20208 89
imp 3262 20209
imp 3590 20210
all 20211
spec 20212 5 5305
spec 20194 1 20213
mp 541 20214 5305
all 20150
= 169 937
imp 20217 89
all 20218
imp 20219 89
imp 20220 3295
all 20221
all 20222
= 372 390
imp 20224 89
all 20225
imp 20226 89
imp 348 20180
imp 20227 20228
imp 20223 20229
= 169 1316
imp 20231 89
all 20232
imp 20233 89
* 168 389
s 20235
= 7 20236
imp 20237 89
all 20238
imp 20239 89
* 1 20236
+ 20241 5
= 406 20242
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
imp 20240 20247
imp 20248 89
imp 20249 3262
imp 20234 20250
all 20251
all 20252
imp 19899 3262
imp 19982 20254
imp 20253 20255
all 20256
* 168 406
s 20258
= 7 20259
imp 20260 89
all 20261
imp 20262 89
* 1 20259
+ 20264 5
= 425 20265
imp 20266 89
all 20267
imp 20268 89
imp 20269 89
imp 20263 20270
imp 20271 89
imp 20272 3294
imp 3152 20273
all 20274
all 20275
imp 3167 3294
imp 3302 20277
imp 20276 20278
all 20279
all 20280
* 168 425
s 20282
= 7 20283
imp 20284 89
all 20285
imp 20286 89
* 1 20283
+ 20288 5
= 626 20289
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
imp 20287 20294
imp 20295 89
= 406 3160
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
imp 3158 20301
imp 20302 89
imp 20296 20303
imp 3152 20304
all 20305
all 20306
= 414 3208
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
imp 3206 20312
imp 20313 89
imp 20314 20249
imp 3302 20315
imp 20307 20316
all 20317
all 20318
all 20319
* 168 626
s 20321
= 7 20322
imp 20323 89
all 20324
imp 20325 89
* 1 20322
+ 20327 5
= 647 20328
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
imp 20326 20333
imp 20334 89
imp 20335 3167
imp 3152 20336
all 20337
all 20338
imp 3309 20272
imp 3302 20340
imp 20339 20341
all 20342
all 20343
all 20344
all 20345
= 509 3287
imp 20347 89
all 20348
imp 20349 89
imp 20350 89
imp 3285 20351
imp 20352 89
imp 20353 3167
imp 3152 20354
all 20355
all 20356
= 626 3160
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
imp 3158 20362
imp 20363 89
imp 3309 20364
imp 3302 20365
imp 20357 20366
all 20367
all 20368
all 20369
all 20370
all 20371
spec 3318 240 5305
spec 20372 127 20373
spec 20346 112 20374
spec 20320 17 20375
spec 20281 624 20376
spec 20257 5 20377
spec 20230 1 20378
mp 20216 20379 5305
mp 18922 20380 5305
mp 307 20381 5305
mp 19899 20215 20382
mp 20108 20161 20383
intro 20384
= 25 414
imp 20386 89
all 20387
imp 20388 89
imp 610 89
imp 20390 19370
imp 121 20391
spec 210 5 5305
spec 20392 623 20393
= 372 6
imp 20395 89
all 20396
imp 20397 89
imp 20398 121
spec 2944 5 5305
spec 20399 623 20400
mp 18922 20401 5305
mp 20389 20394 20402
mp 20093 20403 5305
mp 541 20385 20404
mp 466 5305 20405
intro 20406
* 6 17
s 20408
+ 20409 1
s 6
* 20411 127
s 20412
= 20410 20413
imp 20414 89
all 20415
imp 20416 89
* 1 20413
+ 20418 20408
= 240 20419
imp 20420 89
all 20421
imp 20422 89
imp 20423 89
imp 20417 20424
imp 20425 89
subst 4979 5 623 5305 5313
+ 392 1
* 5773 127
s 20429
= 20428 20430
imp 20431 89
all 20432
imp 20433 89
* 1 20430
+ 20435 391
= 240 20436
imp 20437 89
all 20438
imp 20439 89
imp 20440 89
imp 20434 20441
imp 20442 89
* 2610 112
s 20444
= 7 20445
imp 20446 89
all 20447
imp 20448 89
* 1 20445
+ 20450 5
= 127 20451
imp 20452 89
all 20453
imp 20454 89
imp 20455 89
imp 20449 20456
imp 20457 89
= 625 20445
imp 20459 89
all 20460
imp 20461 89
+ 20450 623
= 127 20463
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
imp 20462 20468
imp 20469 89
* 390 127
s 20471
= 2611 20472
imp 20473 89
all 20474
imp 20475 89
* 1 20472
+ 20477 414
= 240 20478
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
imp 20476 20483
imp 20484 89
= 7 20472
imp 20486 89
all 20487
imp 20488 89
+ 20477 5
= 240 20490
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
imp 20489 20495
imp 20496 89
imp 20497 18553
imp 20485 20498
* 748 240
s 20500
= 169 20501
imp 20502 89
all 20503
imp 20504 89
* 1 20501
+ 20506 17
= 545 20507
imp 20508 89
all 20509
imp 20510 89
imp 20511 89
imp 20505 20512
imp 20513 89
= 7 20501
imp 20515 89
all 20516
imp 20517 89
+ 20506 5
= 545 20519
imp 20520 89
all 20521
imp 20522 89
imp 20523 89
imp 20518 20524
imp 20525 89
imp 20526 104
imp 20514 20527
all 20528
= 169 20167
imp 20530 89
all 20531
imp 20532 89
+ 20172 17
= 623 20534
imp 20535 89
all 20536
imp 20537 89
imp 20538 89
imp 20533 20539
imp 20540 89
imp 20180 104
imp 20541 20542
all 20543
all 20544
= 414 329
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
imp 327 20550
imp 20551 89
= 414 341
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
imp 340 20557
imp 20558 89
imp 20559 104
imp 20552 20560
all 20561
all 20562
all 20563
spec 354 112 5305
spec 20564 17 20565
spec 20545 623 20566
spec 20529 545 20567
spec 20499 1 20568
* 2610 240
s 20570
= 625 20571
imp 20572 89
all 20573
imp 20574 89
* 1 20571
+ 20576 623
= 545 20577
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
imp 20575 20582
imp 20583 89
= 2611 2610
imp 20585 89
all 20586
imp 20587 89
= 2195 390
imp 20589 89
all 20590
imp 20591 89
* 390 545
s 20593
= 7 20594
imp 20595 89
all 20596
imp 20597 89
* 1 20594
+ 20599 5
= 623 20600
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
imp 20598 20605
imp 20606 89
imp 20607 20497
imp 20592 20608
spec 20150 623 5305
spec 20609 545 20610
spec 92 624 5305
mp 20588 20611 20612
mp 20584 20613 5305
mp 20470 20569 20614
= 169 3081
imp 20616 89
all 20617
imp 20618 89
* 1 3081
+ 20620 17
= 240 20621
imp 20622 89
all 20623
imp 20624 89
imp 20625 89
imp 20619 20626
imp 20627 89
subst 20628 5 623 5305 5305
mp 20458 20615 20629
subst 20443 545 1 20630 5305
subst 20426 623 5 20427 20631
mp 466 5305 20632
intro 20633
mp 20093 20407 20634
intro 20635
dne 20636
intro 20637
intro 20638
gen 20639
gen 20640
mp 18925 5305 20641
mp 19874 20642 5305
intro 20643
mp 19877 20091 20644
intro 20645
mp 19880 20048 20646
intro 20647
mp 20046 20047 20648
intro 20649
intro 20650
mp 19903 5305 5305
intro 20652
intro 20653
mp 19905 5305 20654
intro 20655
dne 20656
mp 19903 20651 20657
intro 20658
mp 19874 5305 5305
intro 20660
intro 20661
mp 19905 5305 20662
intro 20663
dne 20664
mp 19874 20659 20665
intro 20666
mp 19906 20667 5305
mp 20012 5305 20668
intro 20669
gen 20670
mp 19908 5305 20671
intro 20672
dne 20673
mp 19978 5305 20674
intro 20675
gen 20676
mp 19911 19951 20677
intro 20678
dne 20679
intro 20680
mp 3243 5305 5305
intro 20682
intro 20683
mp 3324 5305 20684
intro 20685
dne 20686
mp 3243 20681 20687
intro 20688
mp 3322 5305 5305
intro 20690
intro 20691
mp 3324 5305 20692
intro 20693
dne 20694
mp 3322 20689 20695
intro 20696
mp 3325 5305 5305
intro 20698
intro 20699
mp 3327 5305 20700
intro 20701
dne 20702
mp 3325 20697 20703
intro 20704
mp 3327 5305 19617
intro 20706
dne 20707
mp 442 20705 20708
intro 20709
mp 3328 20710 5305
mp 19886 5305 20711
intro 20712
gen 20713
mp 3330 5305 20714
intro 20715
dne 20716
mp 19859 5305 20717
intro 20718
gen 20719
mp 3333 5305 20720
intro 20721
dne 20722
intro 20723
gen 20724
gen 20725
mp 3371 19832 20726
intro 20727
* 261 623
s 20729
= 7 20730
imp 20731 89
all 20732
imp 20733 89
* 1 20730
+ 20735 5
= 414 20736
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 20734 20741
imp 20742 89
imp 20743 89
all 20744
imp 3294 89
all 20746
imp 20747 89
= 406 300
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
imp 298 20753
imp 20754 89
imp 20755 89
all 20756
imp 20757 89
all 20758
spec 2996 545 5305
spec 20759 240 20760
spec 20748 5 20761
= 169 20730
imp 20763 89
all 20764
imp 20765 89
+ 20735 17
= 414 20767
imp 20768 89
all 20769
imp 20770 89
imp 20771 89
imp 20766 20772
imp 20773 89
* 238 414
s 20775
= 7 20776
imp 20777 89
all 20778
imp 20779 89
* 1 20776
+ 20781 5
= 389 20782
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
imp 20780 20787
imp 20788 89
* 238 545
s 20790
= 169 20791
imp 20792 89
all 20793
imp 20794 89
* 1 20791
+ 20796 17
= 623 20797
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
imp 20795 20802
imp 20803 89
= 7 20791
imp 20805 89
all 20806
imp 20807 89
+ 20796 5
= 623 20809
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
imp 20808 20814
imp 20815 89
imp 20816 104
imp 20804 20817
* 241 623
s 20819
= 169 20820
imp 20821 89
all 20822
imp 20823 89
* 1 20820
+ 20825 17
= 414 20826
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
imp 20824 20831
imp 20832 89
= 7 20820
imp 20834 89
all 20835
imp 20836 89
+ 20825 5
= 414 20838
imp 20839 89
all 20840
imp 20841 89
imp 20842 89
imp 20837 20843
imp 20844 89
imp 20845 104
imp 20833 20846
all 20847
* 261 414
s 20849
= 169 20850
imp 20851 89
all 20852
imp 20853 89
* 1 20850
+ 20855 17
= 389 20856
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
imp 20854 20861
imp 20862 89
= 7 20850
imp 20864 89
all 20865
imp 20866 89
+ 20855 5
= 389 20868
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
imp 20867 20873
imp 20874 89
imp 20875 104
imp 20863 20876
all 20877
all 20878
= 406 329
imp 20880 89
all 20881
imp 20882 89
imp 20883 89
imp 327 20884
imp 20885 89
= 406 341
imp 20887 89
all 20888
imp 20889 89
imp 20890 89
imp 340 20891
imp 20892 89
imp 20893 104
imp 20886 20894
all 20895
all 20896
all 20897
spec 354 240 5305
spec 20898 127 20899
spec 20879 17 20900
spec 20848 1 20901
spec 20818 5 20902
= 372 127
imp 20904 89
all 20905
imp 20906 89
= 239 240
imp 20908 89
all 20909
imp 20910 89
imp 20789 20816
imp 20911 20912
imp 3247 20250
all 20914
spec 20915 17 5305
spec 20913 1 20916
mp 20907 20917 5305
mp 20743 20918 5305
mp 19316 20903 20919
mp 19504 20920 5305
subst 20789 1 5 20921 5305
mp 20774 5305 20922
intro 20923
gen 20924
mp 20745 20762 20925
intro 20926
dne 20927
intro 20928
intro 20929
intro 20930
gen 20931
gen 20932
gen 20933
gen 20934
gen 20935
gen 20936
gen 20937
mp 3319 20728 20938
intro 20939
imp 3024 2960
imp 2921 20941
all 20942
+ 240 17
+ 20944 1
= 20945 5
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
imp 20943 20950
imp 20951 89
imp 20952 89
imp 2921 20953
imp 20954 89
imp 20955 89
all 20956
+ 3677 1
= 20958 5
imp 20959 89
all 20960
imp 20961 89
imp 20962 89
imp 2963 20963
imp 20964 89
imp 20965 89
imp 2921 20966
imp 20967 89
imp 20968 89
all 20969
imp 20970 89
spec 2973 113 5305
spec 20971 5 20972
imp 3294 307
imp 3406 20974
all 20975
all 20976
imp 20977 89
imp 3462 20978
imp 20979 89
imp 20980 89
all 20981
imp 20982 89
imp 20983 89
all 20984
imp 20985 89
imp 3262 3215
imp 3247 20987
all 20988
all 20989
imp 20990 89
all 20991
= 10446 5
imp 20993 89
all 20994
imp 20995 89
imp 17571 2960
imp 2921 20997
all 20998
= 3486 5
imp 21000 89
all 21001
imp 21002 89
imp 3294 3215
imp 3406 21004
all 21005
all 21006
imp 21007 89
all 21008
imp 21009 89
imp 21003 21010
imp 20999 21011
imp 2921 21012
= 944 5
imp 21014 89
all 21015
imp 21016 89
imp 20249 3215
imp 3152 21018
all 21019
all 21020
imp 21021 89
all 21022
imp 21023 89
imp 21017 21024
imp 2963 21025
imp 2921 21026
all 21027
= 425 3160
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
imp 3158 21033
imp 21034 89
imp 21035 3215
imp 3152 21036
all 21037
all 21038
imp 21039 89
all 21040
imp 21041 89
imp 19366 21042
imp 2963 21043
imp 2921 21044
all 21045
all 21046
spec 3228 127 5305
spec 21047 112 21048
spec 21028 17 21049
spec 21013 1 21050
mp 2921 21051 5305
mp 20943 21052 5305
= 10446 20944
imp 21054 89
all 21055
imp 21056 89
= 3486 3677
imp 21058 89
all 21059
imp 21060 89
imp 20962 21003
imp 21061 21062
= 944 17
imp 21064 89
all 21065
imp 21066 89
imp 108 21017
imp 21067 21068
all 21069
spec 125 127 5305
spec 21070 10460 21071
spec 21063 1 21072
= 10460 10460
spec 21055 5 5305
refl 10460
law 21076
mp 21074 21075 21077
intro 21078
mp 21057 21073 21079
mp 20949 21080 5305
mp 20996 21053 21081
imp 20249 307
imp 541 21083
all 21084
all 21085
imp 21086 89
imp 4403 21087
imp 21088 89
imp 21089 89
all 21090
imp 21091 89
imp 21092 89
all 21093
imp 21094 89
= 239 19790
imp 21096 89
all 21097
imp 21098 89
* 1 19790
+ 21100 127
= 5 21101
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
imp 21099 21106
imp 21107 89
= 127 19892
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
imp 19890 21113
imp 21114 89
= 112 19892
imp 21116 89
all 21117
imp 21118 89
imp 21119 89
imp 19890 21120
imp 21121 89
imp 21115 21122
imp 3406 21123
all 21124
all 21125
imp 21126 89
imp 21108 21127
imp 21128 89
imp 21129 89
all 21130
imp 17571 3072
imp 2921 21132
all 21133
= 8 545
imp 21135 89
all 21136
imp 21137 89
imp 21138 3138
imp 2921 21139
all 21140
* 546 127
s 21142
= 169 21143
imp 21144 89
all 21145
imp 21146 89
* 1 21143
+ 21148 17
= 5 21149
imp 21150 89
all 21151
imp 21152 89
imp 21153 89
imp 21147 21154
imp 21155 89
= 240 3160
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
imp 3158 21161
imp 21162 89
imp 21163 3174
imp 541 21164
all 21165
all 21166
imp 21167 89
imp 21156 21168
imp 21169 89
imp 21170 89
all 21171
imp 21172 89
imp 2956 21173
imp 21141 21174
imp 3134 21175
imp 2956 3028
imp 2921 21177
all 21178
= 5 19497
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
imp 19496 21184
imp 21185 89
= 545 3255
imp 21187 89
all 21188
imp 21189 89
imp 21190 89
imp 3253 21191
imp 21192 89
= 112 3255
imp 21194 89
all 21195
imp 21196 89
imp 21197 89
imp 3253 21198
imp 21199 89
imp 21193 21200
imp 3152 21201
all 21202
all 21203
imp 21204 89
imp 21186 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
imp 3024 21210
imp 21179 21211
imp 3020 21212
all 21213
spec 3190 1 5305
spec 3189 5 21215
spec 21214 112 21216
spec 21176 17 21217
mp 2917 21218 5305
mp 21134 21219 5305
= 20958 17
imp 21221 89
all 21222
imp 21223 89
= 113 3677
imp 21225 89
all 21226
imp 21227 89
= 128 17819
imp 21229 89
all 21230
imp 21231 89
+ 17819 1
= 21233 5
imp 21234 89
all 21235
imp 21236 89
imp 21237 3200
imp 21232 21238
= 10446 17
imp 21240 89
all 21241
imp 21242 89
imp 108 20996
imp 21243 21244
all 21245
spec 125 17 5305
spec 21246 20944 21247
spec 21239 5 21248
+ 17 240
= 21250 20944
spec 21226 240 5305
spec 10526 240 10527
mp 21251 21252 21253
intro 21254
mp 21228 21249 21255
mp 21224 21256 5305
mp 117 21220 21257
= 7426 1495
imp 21259 89
all 21260
imp 21261 89
+ 1500 545
= 17 21263
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
imp 21262 21268
imp 21269 89
imp 20272 307
imp 17646 21271
all 21272
all 21273
imp 21274 89
imp 21270 21275
imp 21276 89
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
spec 21281 1 5305
imp 3294 21122
imp 3406 21285
all 21286
all 21287
imp 21288 89
imp 21108 21289
imp 21290 89
spec 21090 17 5305
mp 21108 5305 5305
= 240 20173
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
imp 20171 21298
imp 21299 89
= 127 20173
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
imp 20171 21305
imp 21306 89
imp 21300 21307
imp 19362 21308
= 240 3255
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
imp 3253 21314
imp 21315 89
imp 21193 21316
imp 17646 21317
all 21318
spec 21319 5 5305
spec 21309 1 21320
mp 3406 21321 5305
* 261 389
s 21323
= 7 21324
imp 21325 89
all 21326
imp 21327 89
* 1 21324
+ 21329 5
= 406 21330
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
imp 21328 21335
imp 21336 89
imp 21337 21300
imp 19362 21338
imp 20272 21193
imp 17646 21340
all 21341
spec 21342 5 5305
spec 21339 1 21343
mp 3406 21344 5305
mp 3294 21345 5305
mp 21115 21322 21346
intro 21347
intro 21348
gen 21349
gen 21350
mp 21288 21293 21351
intro 21352
mp 21291 21292 21353
intro 21354
mp 21092 21284 21355
intro 21356
intro 21357
mp 21126 5305 5305
intro 21359
intro 21360
mp 21128 5305 21361
intro 21362
dne 21363
mp 21126 21358 21364
intro 21365
intro 21293
intro 21367
mp 21128 5305 21368
intro 21369
dne 21370
mp 21108 21366 21371
intro 21372
mp 21129 21373 5305
mp 21283 5305 21374
intro 21375
gen 21376
mp 21131 21258 21377
intro 21378
dne 21379
mp 21095 5305 21380
intro 21381
gen 21382
mp 20992 21082 21383
intro 21384
dne 21385
intro 21386
mp 20949 5305 5305
intro 21388
intro 21389
mp 20951 5305 21390
intro 21391
dne 21392
mp 20949 21387 21393
intro 21394
mp 20943 5305 5305
intro 21396
intro 21397
mp 20951 5305 21398
intro 21399
dne 21400
mp 20943 21395 21401
intro 21402
mp 20952 5305 5305
intro 21404
intro 21405
mp 20954 5305 21406
intro 21407
dne 21408
mp 20952 21403 21409
intro 21410
mp 2921 5305 5305
intro 21412
intro 21413
mp 20954 5305 21414
intro 21415
dne 21416
mp 2921 21411 21417
intro 21418
mp 20955 21419 5305
mp 20986 5305 21420
intro 21421
gen 21422
mp 20957 20973 21423
intro 21424
dne 21425
gen 21426
gen 21427
gen 21428
gen 21429
mp 3279 20940 21430
intro 21431
= 169 127
imp 21433 89
all 21434
imp 21435 89
imp 3262 21122
imp 21436 21437
all 21438
all 21439
imp 21440 89
all 21441
imp 21442 89
imp 2956 21443
all 21444
= 25 17
imp 21446 89
all 21447
imp 21448 89
spec 21444 5 5305
spec 92 5 5305
mp 21449 21450 21451
intro 21452
= 169 238
imp 21454 89
all 21455
imp 21456 89
imp 21457 21437
all 21458
all 21459
imp 21460 89
all 21461
imp 21462 89
imp 3079 21463
imp 21444 21464
all 21465
= 2 17
imp 21467 89
all 21468
imp 21469 89
imp 2893 3216
all 21471
all 21472
imp 21473 89
all 21474
imp 21475 89
imp 21470 21476
ind 21444
= 0 300
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
imp 298 21483
imp 21484 89
imp 19899 21485
imp 2893 21486
all 21487
all 21488
spec 21474 0 5305
= 169 17
imp 21491 89
all 21492
imp 21493 89
spec 181 5 5305
= 372 0
imp 21496 89
all 21497
imp 21498 89
imp 97 19370
imp 21499 21500
spec 19383 0 19384
spec 21501 5 21502
mp 2893 21503 5305
spec 97 5 5305
mp 21470 21504 21505
mp 21494 21495 21506
intro 21507
dne 21508
intro 21509
intro 21510
gen 21511
gen 21512
mp 21489 21490 21513
intro 21514
intro 21515
mp 21477 21478 21516
mp 2956 5305 5305
= 169 241
imp 21519 89
all 21520
imp 21521 89
imp 3294 3174
imp 21522 21523
all 21524
all 21525
imp 21526 89
all 21527
imp 21528 89
imp 20180 89
all 21530
imp 3262 89
all 21532
imp 21533 89
= 389 300
imp 21535 89
all 21536
imp 21537 89
imp 21538 89
imp 298 21539
imp 21540 89
imp 21541 89
all 21542
imp 21543 89
all 21544
spec 2996 240 5305
spec 21545 127 21546
spec 21534 5 21547
imp 20249 21200
imp 3338 21549
all 21550
all 21551
imp 21552 89
all 21553
imp 21554 89
* 238 240
s 21556
= 169 21557
imp 21558 89
all 21559
imp 21560 89
* 1 21557
+ 21562 17
= 5 21563
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
imp 21561 21568
imp 21569 89
imp 21316 21200
imp 3247 21571
all 21572
all 21573
imp 21574 89
imp 21570 21575
imp 21576 89
imp 21577 89
all 21578
= 356 240
imp 21580 89
all 21581
imp 21582 89
= 59 545
imp 21584 89
all 21585
imp 21586 89
imp 17571 21587
imp 2921 21588
all 21589
* 241 545
s 21591
= 169 21592
imp 21593 89
all 21594
imp 21595 89
* 1 21592
+ 21597 17
= 5 21598
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
imp 21596 21603
imp 21604 89
= 545 3287
imp 21606 89
all 21607
imp 21608 89
imp 21609 89
imp 3285 21610
imp 21611 89
= 112 3287
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
imp 3285 21617
imp 21618 89
imp 21612 21619
imp 3406 21620
all 21621
all 21622
imp 21623 89
imp 21605 21624
imp 21625 89
imp 21626 89
all 21627
imp 21628 89
imp 17571 21629
imp 21590 21630
imp 21583 21631
= 356 545
imp 21633 89
all 21634
imp 21635 89
= 59 623
imp 21637 89
all 21638
imp 21639 89
imp 2956 21640
imp 2921 21641
all 21642
= 5 20767
imp 21644 89
all 21645
imp 21646 89
imp 21647 89
imp 20766 21648
imp 21649 89
= 623 20242
imp 21651 89
all 21652
imp 21653 89
imp 21654 89
imp 20240 21655
imp 21656 89
= 112 20242
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
imp 20240 21662
imp 21663 89
imp 21657 21664
imp 3152 21665
all 21666
all 21667
imp 21668 89
imp 21650 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
imp 21138 21674
imp 21643 21675
imp 21636 21676
all 21677
= 414 3160
imp 21679 89
all 21680
imp 21681 89
imp 21682 89
imp 3158 21683
imp 21684 89
imp 21685 3174
imp 3152 21686
all 21687
all 21688
imp 21689 89
imp 3148 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
imp 2956 21695
imp 3141 21696
imp 3134 21697
all 21698
all 21699
spec 3190 5 5305
spec 21700 112 21701
spec 21678 17 21702
spec 21632 1 21703
mp 3020 21704 5305
= 8 623
imp 21706 89
all 21707
imp 21708 89
imp 21709 21587
imp 2921 21710
spec 21711 1 5305
mp 2921 21712 5305
= 128 545
imp 21714 89
all 21715
imp 21716 89
= 25 240
imp 21718 89
all 21719
imp 21720 89
imp 20996 108
imp 21721 21722
spec 125 1 5305
spec 124 112 21724
spec 21723 240 21725
mp 3024 21726 5305
mp 21717 21727 5305
mp 21138 21713 21728
intro 21729
intro 21730
gen 21731
mp 3031 21705 21732
= 944 127
imp 21734 89
all 21735
imp 21736 89
imp 19366 108
imp 20389 21738
spec 124 545 21724
spec 21739 112 21740
* 238 623
s 21742
= 7 21743
imp 21744 89
all 21745
imp 21746 89
* 1 21743
+ 21748 5
= 414 21749
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
imp 21747 21754
imp 21755 89
= 8 414
imp 21757 89
all 21758
imp 21759 89
imp 21756 21760
= 8 389
imp 21762 89
all 21763
imp 21764 89
imp 3294 21765
all 21766
= 8 406
imp 21768 89
all 21769
imp 21770 89
imp 20755 21771
all 21772
all 21773
spec 3195 545 5305
spec 21774 240 21775
spec 21767 17 21776
spec 21761 1 21777
mp 20180 21778 5305
mp 21709 21741 21779
mp 21737 21780 5305
mp 3024 21733 21781
imp 20272 21619
imp 18851 21783
all 21784
all 21785
imp 21786 89
all 21787
imp 21788 89
spec 21787 1 5305
= 5 240
imp 21791 89
= 372 623
imp 21793 89
all 21794
imp 21795 89
= 545 20868
imp 21797 89
all 21798
imp 21799 89
imp 21800 89
imp 20867 21801
imp 21802 89
= 127 20868
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
imp 20867 21808
imp 21809 89
imp 21803 21810
imp 21796 21811
= 240 20242
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
imp 20240 21817
imp 21818 89
imp 21657 21819
imp 541 21820
all 21821
spec 21822 5 5305
spec 21812 1 21823
mp 3247 21824 5305
* 261 406
s 21826
= 7 21827
imp 21828 89
all 21829
imp 21830 89
* 1 21827
+ 21832 5
= 425 21833
imp 21834 89
all 21835
imp 21836 89
imp 21837 89
imp 21831 21838
imp 21839 89
imp 21840 21803
imp 21796 21841
imp 20296 21657
imp 541 21843
all 21844
spec 21845 5 5305
spec 21842 1 21846
mp 3247 21847 5305
mp 20249 21848 5305
mp 21316 21825 21849
intro 21850
spec 20392 240 20393
spec 20399 240 20400
mp 3338 21853 5305
mp 18434 21852 21854
mp 21792 21855 5305
mp 3247 21851 21856
mp 21200 5305 21857
intro 21858
* 6 414
s 21860
= 169 21861
imp 21862 89
all 21863
imp 21864 89
* 1 21861
+ 21866 17
= 127 21867
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
imp 21865 21872
imp 21873 89
subst 4979 5 240 5305 5313
* 624 414
s 21876
= 7 21877
imp 21878 89
all 21879
imp 21880 89
* 1 21877
+ 21882 5
= 127 21883
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
imp 21881 21888
imp 21889 89
= 239 2274
imp 21891 89
all 21892
imp 21893 89
+ 2279 127
= 406 21895
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
imp 21894 21900
imp 21901 89
= 471 16327
imp 21903 89
all 21904
imp 21905 89
+ 16332 240
= 425 21907
imp 21908 89
all 21909
imp 21910 89
imp 21911 89
imp 21906 21912
imp 21913 89
imp 16340 15818
imp 21914 21915
= 169 12623
imp 21917 89
all 21918
imp 21919 89
+ 12628 17
= 626 21921
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
imp 21920 21926
imp 21927 89
imp 12636 104
imp 21928 21929
all 21930
* 261 626
s 21932
= 169 21933
imp 21934 89
all 21935
imp 21936 89
* 1 21933
+ 21938 17
= 647 21939
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
imp 21937 21944
imp 21945 89
= 7 21933
imp 21947 89
all 21948
imp 21949 89
+ 21938 5
= 647 21951
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
imp 21950 21956
imp 21957 89
imp 21958 104
imp 21946 21959
all 21960
all 21961
= 509 329
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
imp 327 21967
imp 21968 89
= 509 341
imp 21970 89
all 21971
imp 21972 89
imp 21973 89
imp 340 21974
imp 21975 89
imp 21976 104
imp 21969 21977
all 21978
all 21979
all 21980
spec 354 389 5305
spec 21981 414 21982
spec 21962 240 21983
spec 21931 112 21984
spec 21916 1 21985
mp 21902 21986 5305
mp 2287 21987 5305
subst 21890 112 1 21988 5305
intro 21989
* 6 406
s 21991
= 169 21992
imp 21993 89
all 21994
imp 21995 89
* 1 21992
+ 21997 17
= 425 21998
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
imp 21996 22003
imp 22004 89
subst 10542 240 5 21875 11433
subst 22005 5 240 22006 5305
mp 2287 21990 22007
subst 21874 240 5 21875 22008
mp 21200 5305 22009
intro 22010
mp 21792 21859 22011
intro 22012
dne 22013
intro 22014
intro 22015
gen 22016
gen 22017
mp 21552 21790 22018
intro 22019
intro 22020
mp 21574 5305 5305
intro 22022
intro 22023
mp 21576 5305 22024
intro 22025
dne 22026
mp 21574 22021 22027
intro 22028
mp 21570 5305 5305
intro 22030
intro 22031
mp 21576 5305 22032
intro 22033
dne 22034
mp 21570 22029 22035
intro 22036
mp 21577 22037 5305
mp 21789 5305 22038
intro 22039
gen 22040
mp 21579 21782 22041
intro 22042
dne 22043
mp 21555 5305 22044
intro 22045
gen 22046
mp 21531 21548 22047
intro 22048
dne 22049
mp 21529 5305 22050
intro 22051
gen 22052
mp 21442 21518 22053
intro 22054
dne 22055
intro 22056
= 25 168
imp 22058 89
all 22059
imp 22060 89
imp 186 108
imp 22061 22062
spec 124 193 21724
spec 22063 17 22064
spec 102 1 5305
mp 102 22065 22066
mp 3079 22067 5305
mp 2956 22057 22068
intro 22069
intro 22070
gen 22071
mp 21466 21517 22072
mp 21445 21453 22073
intro 22074
intro 22075
intro 22076
gen 22077
gen 22078
gen 22079
gen 22080
mp 3229 21432 22081
intro 22082
mp 304 5305 5305
intro 22084
intro 22085
mp 306 5305 22086
intro 22087
dne 22088
+ 5 299
= 22090 127
spec 21719 299 5305
* 5 323
+ 17 22093
= 22094 1
subst 11436 127 300 5305 12439
spec 10472 299 10473
subst 22095 300 127 22096 22097
mp 22091 22092 22098
intro 22099
mp 21721 5305 22100
intro 22101
gen 22102
mp 303 22089 22103
intro 22104
dne 22105
intro 22106
gen 22107
gen 22108
gen 22109
gen 22110
mp 3196 22083 22111
intro 22112
= 7 127
imp 22114 89
all 22115
imp 22116 89
* 6 240
s 22118
* 22119 1
* 21557 17
s 22121
= 22120 22122
imp 22123 89
all 22124
imp 22125 89
imp 22117 22126
all 22127
imp 22128 89
all 22129
imp 204 3028
imp 2921 22131
all 22132
* 6 545
s 22134
* 22135 1
* 20167 17
s 22137
= 22136 22138
imp 22139 89
all 22140
imp 22141 89
imp 3079 22142
all 22143
imp 22144 89
all 22145
imp 22146 89
imp 22133 22147
imp 3020 22148
spec 3096 17 5305
spec 22149 5 22150
mp 3134 22151 5305
mp 3141 22152 5305
= 372 21557
imp 22154 89
all 22155
imp 22156 89
+ 21562 112
= 5 22158
imp 22159 89
all 22160
imp 22161 89
imp 22162 89
imp 22157 22163
imp 22164 89
imp 3262 21200
imp 3247 22166
all 22167
all 22168
imp 22169 89
imp 22165 22170
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
* 323 5
s 22176
* 322 240
+ 22178 17
* 22177 22179
+ 240 22180
= 22181 329
imp 22182 89
all 22183
imp 22184 89
imp 22185 89
imp 327 22186
imp 22187 89
* 21592 112
s 22189
* 21591 623
+ 22191 127
* 22190 22192
+ 623 22193
= 22194 3160
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
imp 3158 22199
imp 22200 89
imp 3167 22201
imp 3152 22202
all 22203
all 22204
imp 22205 89
imp 22188 22206
imp 22207 89
s 308
* 293 127
+ 22210 5
* 22209 22211
+ 127 22212
spec 22173 22213 5305
= 25 322
imp 22215 89
all 22216
imp 22217 89
imp 121 20398
spec 175 5 5305
spec 22219 293 22220
= 128 322
imp 22222 89
all 22223
imp 22224 89
= 25 127
imp 22226 89
all 22227
imp 22228 89
= 113 240
imp 22230 89
all 22231
imp 22232 89
imp 20996 121
imp 22233 22234
= 128 17
imp 22236 89
all 22237
imp 22238 89
imp 108 3200
imp 22239 22240
all 22241
spec 125 5 5305
spec 22242 112 22243
spec 22235 293 22244
mp 22229 22245 5305
+ 20069 1
= 22247 322
imp 22248 89
all 22249
imp 22250 89
= 128 20069
imp 22252 89
all 22253
imp 22254 89
* 51 240
= 10446 22256
imp 22257 89
all 22258
imp 22259 89
+ 22256 1
= 22261 5
imp 22262 89
all 22263
imp 22264 89
imp 22265 20996
imp 22260 22266
= 3486 17
imp 22268 89
all 22269
imp 22270 89
imp 108 21003
imp 22271 22272
all 22273
spec 125 112 5305
spec 22274 19669 22275
spec 22267 293 22276
= 112 19669
imp 15818 20996
spec 110 112 5305
spec 22279 19669 22280
= 1 20069
spec 56 112 5305
refl 19669
law 22284
subst 22282 19669 112 22283 22285
mp 22278 22281 22286
mp 22255 22277 22287
= 128 127
imp 22289 89
all 22290
imp 22291 89
= 22261 246
imp 22293 89
all 22294
imp 22295 89
imp 20996 22296
imp 19119 22297
= 356 241
imp 22299 89
all 22300
imp 22301 89
+ 19259 1
= 22303 3410
imp 22304 89
all 22305
imp 22306 89
imp 108 22307
imp 22302 22308
all 22309
= 22303 148
imp 22311 89
all 22312
imp 22313 89
imp 108 22314
imp 3134 22315
all 22316
all 22317
spec 157 51 5305
spec 22318 168 22319
spec 22310 112 22320
spec 22298 112 22321
mp 19115 22322 19128
spec 92 112 5305
mp 22292 22323 22324
mp 22251 22288 22325
mp 22225 22246 22326
mp 22218 22221 22327
mp 327 5305 22328
* 1 22211
+ 22330 127
* 22331 294
+ 22332 5
= 22213 22333
spec 22183 22331 5305
s 3111
* 22336 22179
+ 240 22337
* 1 22179
+ 22339 240
* 22340 323
+ 22341 17
= 22338 22342
* 21557 1
s 22344
* 21556 545
+ 22346 5
* 22345 22347
+ 545 22348
* 1 22347
+ 22350 545
* 22351 21557
+ 22352 5
= 22349 22353
all 22354
* 21592 1
s 22356
* 21591 17
+ 22358 5
* 22357 22359
+ 17 22360
* 1 22359
+ 22362 17
* 22363 21592
+ 22364 5
= 22361 22365
all 22366
all 22367
spec 3109 293 5305
spec 22368 127 22369
spec 22355 5 22370
spec 22343 1 22371
mp 22334 22335 22372
intro 22373
mp 22185 22329 22374
intro 22375
mp 22188 5305 22376
* 3154 1
= 22378 22193
imp 22379 89
all 22380
imp 22381 89
* 20730 1
= 22383 5
imp 22384 89
all 22385
imp 22386 89
+ 414 5
= 22388 20767
imp 22389 89
all 22390
imp 22391 89
imp 22392 89
imp 20766 22393
imp 22394 89
imp 22387 22395
imp 20774 22396
+ 22346 112
* 22122 22398
= 169 20776
imp 22400 89
all 22401
imp 22402 89
+ 20781 17
= 389 22404
imp 22405 89
all 22406
imp 22407 89
imp 22408 89
imp 22403 22409
imp 22410 89
* 20776 1
= 22412 5
imp 22413 89
all 22414
imp 22415 89
+ 389 5
= 22417 22404
imp 22418 89
all 22419
imp 22420 89
imp 22421 89
imp 22403 22422
imp 22423 89
imp 22416 22424
imp 22411 22425
all 22426
= 169 21324
imp 22428 89
all 22429
imp 22430 89
+ 21329 17
= 406 22432
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
imp 22431 22437
imp 22438 89
* 21324 1
= 22440 5
imp 22441 89
all 22442
imp 22443 89
+ 406 5
= 22445 22432
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
imp 22431 22450
imp 22451 89
imp 22444 22452
imp 22439 22453
all 22454
all 22455
= 425 329
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
imp 327 22461
imp 22462 89
+ 425 5
= 22464 329
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
imp 327 22469
imp 22470 89
imp 3115 22471
imp 22463 22472
all 22473
all 22474
all 22475
spec 3129 545 5305
spec 22476 240 22477
spec 22456 5 22478
spec 22427 1 22479
spec 22397 22399 22480
mp 3167 22481 5305
= 22378 22190
imp 22483 89
all 22484
imp 22485 89
* 546 623
s 22487
* 22488 127
s 22489
= 22383 22490
imp 22491 89
all 22492
imp 22493 89
* 22490 5
= 22383 22495
imp 22496 89
all 22497
imp 22498 89
imp 22494 22499
= 22412 17
imp 22501 89
all 22502
imp 22503 89
= 22412 69
imp 22505 89
all 22506
imp 22507 89
imp 22504 22508
all 22509
spec 2941 22119 5305
spec 22510 22122 22511
spec 22500 22398 22512
* 6 623
s 22514
* 22515 1
= 22516 22490
imp 22517 89
all 22518
imp 22519 89
imp 4183 22520
spec 22521 5 5305
mp 3152 22522 5305
mp 22486 22513 22523
mp 22382 22482 22524
intro 22525
intro 22526
gen 22527
gen 22528
mp 22205 22377 22529
intro 22530
mp 22208 22214 22531
intro 22532
mp 22175 5305 22533
intro 22534
gen 22535
mp 22130 22153 22536
intro 22537
dne 22538
intro 22539
intro 22540
intro 22541
gen 22542
gen 22543
gen 22544
gen 22545
mp 3191 22113 22546
intro 22547
mp 327 5305 5305
intro 22549
intro 22550
mp 335 5305 22551
intro 22552
dne 22553
mp 327 5305 22554
mp 333 5305 5305
intro 22556
intro 22557
mp 335 5305 22558
intro 22559
dne 22560
+ 545 17
= 22562 22158
imp 22563 89
all 22564
imp 22565 89
= 22344 17
imp 22567 89
all 22568
+ 21597 127
= 3804 22570
imp 22571 89
all 22572
imp 22573 89
* 8 21557
+ 22575 112
= 22562 22576
spec 22572 8 5305
* 18 21592
+ 22579 127
= 10525 22580
* 5 21557
+ 22582 112
subst 10376 545 22583 5305 10378
* 17 21592
+ 22585 127
+ 22586 1
= 22587 22580
* 21592 5
= 1 22589
refl 22344
law 22591
subst 22590 22344 17 5305 22592
subst 15857 17 22344 22593 16202
+ 22586 22589
= 22595 1
* 127 240
* 1 22597
* 5 22597
+ 17723 112
+ 22599 22600
+ 5 22601
+ 18577 22602
+ 22598 22603
+ 1 22604
= 1 22580
= 22580 1
+ 22599 17723
+ 5 22608
+ 18577 22609
+ 22598 22610
+ 1 22611
+ 22612 112
* 240 545
* 5 22614
* 17 22614
+ 22616 17725
+ 17 22617
+ 18349 22618
+ 22615 22619
+ 5 22620
+ 22621 127
= 22622 1
+ 22611 112
+ 1 22624
+ 22620 127
+ 5 22626
= 22627 8
= 22626 1
+ 22610 112
+ 22598 22630
+ 22619 127
+ 22615 22632
+ 22615 1
= 22633 22634
= 22632 1
+ 22609 112
+ 18577 22637
+ 22618 127
+ 18349 22639
+ 18349 1
= 22640 22641
= 22639 1
+ 22608 112
+ 5 22644
+ 22617 127
+ 17 22646
= 22647 25
+ 22617 1
+ 17725 1
+ 22616 22650
= 22649 22651
* 545 623
* 112 22653
+ 22654 5
+ 22655 1
+ 22654 8
= 22656 22657
all 22658
spec 23 22599 5305
spec 22659 17723 22660
spec 22652 112 22661
refl 22645
law 22663
subst 22648 22644 22601 22662 22664
+ 22618 1
+ 17 22649
= 22666 22667
spec 10516 22608 10517
spec 22668 112 22669
subst 22643 22645 22602 22665 22670
refl 22638
law 22672
subst 22642 22637 22602 22671 22673
+ 22619 1
+ 18349 22666
= 22675 22676
+ 18351 5
+ 22678 1
+ 18351 8
= 22679 22680
all 22681
spec 23 18577 5305
spec 22682 22609 22683
spec 22677 112 22684
subst 22636 22638 22603 22674 22685
refl 22631
law 22687
subst 22635 22630 22603 22686 22688
+ 22620 1
+ 22615 22675
= 22690 22691
* 17 22653
+ 22693 5
+ 22694 1
+ 22693 8
= 22695 22696
all 22697
spec 23 22598 5305
spec 22698 22610 22699
spec 22692 112 22700
subst 22629 22631 22604 22689 22701
refl 22625
law 22703
subst 22628 22624 22604 22702 22704
+ 22621 1
+ 5 22690
= 22706 22707
spec 23 1 5305
spec 22 22611 22709
spec 22708 112 22710
subst 22623 22625 22605 22705 22711
= 22580 10438
= 22579 1
+ 22597 240
+ 51 22715
* 13 22716
+ 22614 545
+ 51 22718
* 10395 22719
= 22720 1
+ 22598 18577
+ 1 22722
+ 22723 22609
+ 22615 18349
+ 5 22725
+ 22726 22618
= 22727 1
+ 22722 22609
+ 1 22729
+ 22725 22618
+ 5 22731
= 22732 8
+ 22725 1
+ 22615 22641
= 22734 22735
spec 22698 18577 22699
spec 22736 22609 22737
refl 22730
law 22739
subst 22733 22729 22611 22738 22740
+ 22726 1
+ 5 22734
= 22742 22743
spec 22 22722 22709
spec 22744 22609 22745
subst 22728 22730 22612 22741 22746
* 1 22716
* 5 22716
+ 22748 22749
* 5 22719
* 17 22719
+ 22751 22752
= 22753 1
+ 22723 22749
+ 22726 22752
= 22756 22742
= 22752 1
* 5 51
* 5 22715
+ 22759 22760
* 17 51
* 17 22718
+ 22762 22763
= 22764 1
+ 5 22760
+ 17 22763
= 22767 25
+ 22614 1
* 17 22769
+ 22616 70
= 22770 22771
* 112 8
+ 148 2930
= 22773 22774
all 22775
spec 74 5 5305
spec 22776 22597 22777
spec 22772 240 22778
refl 22766
law 22780
subst 22768 22760 22608 22779 22781
+ 1 22763
= 22764 22783
spec 53 5 5305
refl 22761
law 22786
subst 22784 22759 5 22785 22787
subst 22765 22766 22609 22782 22788
* 17 356
+ 22762 70
= 22790 22791
spec 22776 51 22777
spec 22792 22715 22793
subst 22758 22761 22609 22789 22794
refl 22755
law 22796
subst 22757 22749 22609 22795 22797
+ 1 22752
= 22753 22799
= 22751 1
* 1 22715
+ 52 22802
* 5 22718
+ 22759 22804
= 22805 1
+ 1 22802
+ 5 22804
= 22808 8
* 5 22769
+ 22615 59
= 22810 22811
spec 74 1 5305
spec 73 22597 22813
spec 22812 240 22814
refl 22807
law 22816
subst 22809 22802 22722 22815 22817
+ 1 22804
= 22805 22819
spec 53 1 5305
refl 22803
law 22822
subst 22820 52 1 22821 22823
subst 22806 22807 22723 22818 22824
* 5 356
+ 22759 59
= 22826 22827
spec 73 51 22813
spec 22828 22715 22829
subst 22801 22803 22723 22825 22830
refl 22750
law 22832
subst 22800 22748 22723 22831 22833
subst 22754 22755 22724 22798 22834
* 10395 1
+ 59 70
= 22836 22837
spec 80 1 5305
spec 79 5 22839
spec 22838 22716 22840
subst 22721 22750 22724 22835 22841
subst 22721 22724 22612 22747 22842
* 13 21557
* 10395 21592
= 22845 22836
= 21592 1
+ 22715 51
+ 22718 51
= 22849 1
+ 51 240
+ 22597 22851
+ 22614 356
+ 51 22769
= 22853 22854
+ 22653 8
+ 22653 1
+ 5 22857
= 22856 22858
all 22859
spec 34 22597 5305
spec 22860 51 22861
spec 22855 240 22862
+ 240 51
+ 22597 22864
+ 545 51
+ 22614 22866
= 22867 22769
+ 1 545
= 3486 22869
spec 15 240 5305
spec 22870 51 22871
refl 22865
law 22873
subst 22868 22864 22851 22872 22874
+ 22718 1
+ 22614 3486
= 22876 22877
+ 22653 5
+ 22879 1
= 22880 22856
all 22881
spec 23 22597 5305
spec 22882 240 22883
spec 22878 51 22884
subst 22850 22865 22852 22875 22885
subst 22850 22852 22716 22863 22886
s 22715
= 1 22849
+ 22715 0
s 22890
+ 22718 0
s 22892
= 22893 193
add0 22715
law 22895
refl 22891
law 22897
subst 22894 22890 22715 22896 22898
addS 22715 0
law 22900
subst 22850 22891 22888 22899 22901
refl 22848
law 22903
subst 22889 22848 22888 22902 22904
= 21592 193
= 21591 1
+ 51 127
* 22908 240
* 22851 545
= 22910 1
+ 240 22597
spec 22870 22597 22871
+ 22256 22597
* 51 545
+ 22915 22614
+ 1 22614
= 22916 22917
spec 56 240 5305
refl 22914
law 22920
subst 22918 22256 240 22919 22921
* 22851 1
* 240 1
+ 55 22924
= 22923 22925
+ 51 5
* 22927 1
+ 55 59
= 22928 22929
all 22930
spec 80 51 5305
spec 22931 127 22932
spec 22926 240 22933
subst 22911 22914 22912 22922 22934
subst 22911 22912 22715 22913 22935
= 21591 17716
= 241 1
+ 127 51
= 10446 10540
spec 15 127 5305
spec 22940 51 22941
= 1 22864
= 22864 1
+ 127 0
s 22945
+ 240 0
s 22947
= 22948 193
add0 127
law 22950
refl 22946
law 22952
subst 22949 22945 127 22951 22953
addS 127 0
law 22955
subst 22944 22946 238 22954 22956
refl 22939
law 22958
subst 22943 22939 238 22957 22959
subst 22938 22939 22908 22942 22960
refl 21556
law 22962
subst 22937 238 22908 22961 22963
subst 22907 22909 22715 22936 22964
refl 21557
law 22966
subst 22906 21556 22715 22965 22967
subst 22847 22888 22848 22905 22968
subst 22847 22848 22716 22887 22969
refl 22844
law 22971
subst 22846 21557 22716 22970 22972
= 22579 21597
refl 22575
law 22975
subst 22974 8 13 10474 22976
subst 22714 22844 22717 22973 22977
subst 22714 22717 22612 22843 22978
refl 22576
law 22980
subst 22713 22575 22612 22979 22981
subst 22607 22613 22605 22712 22982
subst 22606 22576 22605 22983 22981
+ 22602 22723
+ 17725 127
+ 22616 22986
+ 17 22987
+ 22988 22726
= 22989 1
+ 18577 22601
+ 22598 22991
+ 1 22992
+ 5 22993
+ 18349 22987
+ 22615 22995
+ 5 22996
+ 17 22997
= 22998 1
+ 5 22992
+ 1 23000
+ 17 22996
+ 5 23002
= 23003 8
= 23002 1
+ 5 22991
+ 22598 23006
+ 17 22995
+ 22615 23008
= 23009 22634
+ 17 22641
+ 18349 25
= 23011 23012
spec 10491 18577 10492
spec 23013 22601 23014
refl 23007
law 23016
subst 23010 23006 22603 23015 23017
+ 17 22634
+ 22615 25
= 23019 23020
spec 10491 22598 10492
spec 23021 22991 23022
subst 23005 23007 22604 23018 23023
refl 23001
law 23025
subst 23004 23000 22604 23024 23026
spec 32 22992 10493
subst 22999 23001 22605 23027 23028
+ 22601 22723
+ 5 23030
+ 22987 22726
+ 17 23032
= 23033 25
= 23032 1
+ 18577 22600
+ 22598 23036
+ 1 23037
+ 22599 23038
+ 18349 22986
+ 22615 23040
+ 5 23041
+ 22616 23042
= 23043 1
+ 22599 23037
+ 1 23045
+ 22616 23041
+ 5 23047
= 23048 8
= 23047 1
+ 22599 23036
+ 22598 23051
+ 22616 23040
+ 22615 23053
= 23054 22634
+ 22616 22641
+ 22616 1
+ 18349 23057
= 23056 23058
+ 22654 1
+ 5 23060
= 22657 23061
all 23062
spec 34 22599 5305
spec 23063 18577 23064
spec 23059 22600 23065
refl 23052
law 23067
subst 23055 23051 22991 23066 23068
+ 22616 22634
+ 22615 23057
= 23070 23071
spec 23063 22598 23064
spec 23072 23036 23073
subst 23050 23052 22992 23069 23074
refl 23046
law 23076
subst 23049 23045 22992 23075 23077
+ 22616 8
+ 5 23057
= 23079 23080
spec 23063 1 23064
spec 23081 23037 23082
subst 23044 23046 22993 23078 23083
+ 22600 22723
+ 22599 23085
+ 22986 22726
+ 22616 23087
= 23088 23057
= 23087 1
+ 18577 112
+ 22598 23091
+ 1 23092
+ 17723 23093
+ 18349 127
+ 22615 23095
+ 5 23096
+ 17725 23097
= 23098 1
+ 17723 23092
+ 1 23100
+ 17725 23096
+ 5 23102
= 23103 8
= 23102 1
+ 17723 23091
+ 22598 23106
+ 17725 23095
+ 22615 23108
= 23109 22634
+ 17725 22641
+ 18349 22650
= 23111 23112
* 112 623
+ 23114 8
+ 23114 1
+ 5 23116
= 23115 23117
all 23118
spec 34 17723 5305
spec 23119 18577 23120
spec 23113 112 23121
refl 23107
law 23123
subst 23110 23106 23036 23122 23124
+ 17725 22634
+ 22615 22650
= 23126 23127
spec 23119 22598 23120
spec 23128 23091 23129
subst 23105 23107 23037 23125 23130
refl 23101
law 23132
subst 23104 23100 23037 23131 23133
+ 17725 8
+ 5 22650
= 23135 23136
spec 23119 1 23120
spec 23137 23092 23138
subst 23099 23101 23038 23134 23139
+ 112 22723
+ 17723 23141
+ 127 22726
+ 17725 23143
= 23144 22650
= 23143 1
+ 112 22722
+ 1 23147
+ 127 22725
+ 5 23149
= 23150 8
= 23149 1
+ 112 18577
+ 22598 23153
+ 127 18349
+ 22615 23155
= 23156 22634
spec 10439 18577 10440
refl 23154
law 23159
subst 23157 23153 23091 23158 23160
+ 127 22634
+ 22615 128
= 23162 23163
spec 10449 22598 10450
spec 23164 18577 23165
subst 23152 23154 23092 23161 23166
refl 23148
law 23168
subst 23151 23147 23092 23167 23169
spec 10415 22722 10451
subst 23146 23148 23093 23170 23171
refl 23142
law 23173
subst 23145 23141 23093 23172 23174
+ 22986 1
+ 17725 128
= 23176 23177
+ 23114 5
+ 23179 1
= 23180 23115
all 23181
spec 23 17723 5305
spec 23182 112 23183
spec 23178 22723 23184
subst 23090 23142 23094 23175 23185
subst 23090 23094 23038 23140 23186
refl 23086
law 23188
subst 23089 23085 23038 23187 23189
+ 22987 1
+ 22616 23176
= 23191 23192
spec 22659 22600 22660
spec 23193 22723 23194
subst 23035 23086 23039 23190 23195
subst 23035 23039 22993 23084 23196
refl 23031
law 23198
subst 23034 23030 22993 23197 23199
+ 22988 1
+ 17 23191
= 23201 23202
spec 10516 22601 10517
spec 23203 22723 23204
subst 22990 23031 22994 23200 23205
subst 22990 22994 22605 23029 23206
+ 22602 22344
+ 22988 22589
= 23209 23201
= 22589 1
* 22716 1
* 22719 5
= 23213 1
* 22715 1
+ 55 23215
* 22718 5
+ 357 23217
= 23218 1
+ 1 23215
+ 5 23217
= 23221 8
= 23217 1
* 22597 1
+ 23224 22924
* 22614 5
+ 23226 18357
= 23227 1
+ 22598 22924
+ 22615 18357
= 23230 22634
spec 17717 1 17718
refl 23229
law 23233
subst 23231 22924 18577 23232 23234
+ 1 18357
= 23227 23236
= 23226 1
* 127 18577
* 240 18349
= 23240 1
* 1 127
* 23242 240
* 17723 1
* 5 22924
= 23244 23245
spec 86 1 5305
spec 85 127 23247
spec 23246 240 23248
* 127 1
* 23250 240
* 17736 545
= 23252 17716
= 22924 18577
spec 66 127 5305
spec 23254 1 23255
refl 23251
law 23257
subst 23253 23250 23242 23256 23258
= 1 23252
* 17736 1
* 240 59
= 23261 23262
* 18357 1
* 545 59
= 23264 23265
all 23266
spec 86 127 5305
spec 23267 1 23268
spec 23263 240 23269
subst 23260 23251 23239 23270 23258
subst 23241 23251 23243 23259 23271
subst 23241 23243 22598 23249 23272
* 127 22924
* 240 18357
= 23275 22924
refl 23274
law 23277
subst 23276 22924 18577 23232 23278
* 22614 1
* 240 17690
= 23280 23281
spec 23267 240 23268
spec 23282 1 23283
subst 23238 23274 23239 23279 23284
subst 23238 23239 22598 23273 23285
refl 23225
law 23287
subst 23237 23224 22598 23286 23288
subst 23228 23229 22722 23235 23289
* 22718 1
+ 23280 17690
= 23291 23292
* 22879 1
* 22653 1
+ 23295 59
= 23294 23296
all 23297
spec 80 22597 5305
spec 23298 240 23299
spec 23293 1 23300
subst 23223 23225 22722 23290 23301
refl 23220
law 23303
subst 23222 23215 22722 23302 23304
+ 1 23217
= 23218 23306
spec 56 1 5305
refl 23216
law 23309
subst 23307 55 1 23308 23310
subst 23219 23220 22723 23305 23311
* 22719 1
+ 55 23291
= 23313 23314
spec 22931 22715 22932
spec 23315 1 23316
subst 23214 23216 22723 23312 23317
= 22589 64
subst 23319 21557 22716 22970 22592
subst 23211 23212 22723 23318 23320
refl 23208
law 23322
subst 23210 22344 22723 23321 23323
+ 1 22589
= 22595 23325
= 22586 1
= 22586 10438
= 22585 1
= 22585 70
refl 22582
law 23331
subst 23330 21557 22716 22970 23332
subst 23329 22749 22609 22795 23333
refl 22583
law 23335
subst 23328 22582 22609 23334 23336
subst 23327 22637 22602 22671 23337
+ 22583 22344
refl 23339
law 23340
subst 23326 22583 22602 23338 23341
subst 22596 23208 22985 23324 23342
subst 22596 22985 22605 23207 23343
subst 22596 22605 22576 22984 23344
subst 22588 22344 17 22594 23345
subst 22581 22583 545 22584 23346
mp 22577 22578 23347
intro 23348
mp 22574 5305 23349
intro 23350
gen 23351
mp 22569 5305 23352
intro 23353
dne 23354
mp 22566 5305 23355
intro 23356
gen 23357
mp 332 22561 23358
intro 23359
dne 23360
mp 3120 22555 23361
intro 23362
intro 23363
intro 23364
gen 23365
gen 23366
gen 23367
gen 23368
gen 23369
mp 3130 22548 23370
intro 23371
+ 16351 17
* 3230 23373
+ 112 23374
= 23375 1
* 5 112
* 1 23377
* 1 17708
* 112 112
* 17 23380
* 1 23381
+ 17 17708
+ 5 23383
+ 23382 23384
+ 23379 23385
+ 23378 23386
+ 64 23387
* 5 23373
+ 23389 112
* 23390 238
+ 23391 17
= 1 23392
= 23392 1
+ 23382 23383
+ 23379 23395
+ 23378 23396
+ 64 23397
+ 23398 5
* 17 127
* 5 23400
* 112 127
* 5 23402
* 127 127
* 112 23404
* 5 23405
+ 112 23402
+ 23406 23407
+ 23403 23408
+ 23401 23409
+ 17706 23410
+ 23411 17
= 23412 1
+ 23397 5
+ 64 23414
+ 23410 17
+ 17706 23416
+ 17706 1
= 23417 23418
= 23416 1
+ 23396 5
+ 23378 23421
+ 23409 17
+ 23401 23423
+ 23401 1
= 23424 23425
= 23423 1
+ 23395 5
+ 23379 23428
+ 23408 17
+ 23403 23430
+ 23403 1
= 23431 23432
= 23430 1
+ 23383 5
+ 23382 23435
+ 23407 17
+ 23406 23437
+ 23406 1
= 23438 23439
= 23437 1
+ 5 17708
+ 17 23442
spec 10412 17708 10418
+ 17708 5
+ 17 23445
+ 23402 17
+ 112 23447
= 23448 113
+ 23402 1
+ 1 23402
= 23450 23451
spec 15 17708 5305
spec 23452 5 23453
refl 23446
law 23455
subst 23449 23445 23442 23454 23456
+ 23407 1
+ 112 23450
= 23458 23459
spec 10463 17708 10464
spec 23460 5 23461
subst 23441 23446 23443 23457 23462
subst 23441 23443 23384 23444 23463
refl 23436
law 23465
subst 23440 23435 23384 23464 23466
+ 23408 1
+ 23406 23458
= 23468 23469
* 240 240
* 127 23471
* 17 23472
+ 23473 5
+ 23474 1
+ 23473 8
= 23475 23476
all 23477
spec 23 23382 5305
spec 23478 23383 23479
spec 23470 5 23480
subst 23434 23436 23385 23467 23481
refl 23429
law 23483
subst 23433 23428 23385 23482 23484
+ 23409 1
+ 23403 23468
= 23486 23487
* 17 22597
+ 23489 5
+ 23490 1
+ 23489 8
= 23491 23492
all 23493
spec 23 23379 5305
spec 23494 23395 23495
spec 23488 5 23496
subst 23427 23429 23386 23485 23497
refl 23422
law 23499
subst 23426 23421 23386 23498 23500
+ 23410 1
+ 23401 23486
= 23502 23503
* 112 240
* 17 23505
+ 23506 5
+ 23507 1
+ 23506 8
= 23508 23509
all 23510
spec 23 23378 5305
spec 23511 23396 23512
spec 23504 5 23513
subst 23420 23422 23387 23501 23514
refl 23415
law 23516
subst 23419 23414 23387 23515 23517
+ 23411 1
+ 17706 23502
= 23519 23520
+ 23445 1
+ 17708 8
= 23522 23523
all 23524
spec 23 64 5305
spec 23525 23397 23526
spec 23521 5 23527
subst 23413 23415 23388 23518 23528
= 23392 42
= 23391 1
+ 23379 17
+ 64 23532
+ 51 112
* 23533 23534
+ 23403 112
+ 17706 23536
* 23537 22908
= 23538 1
+ 64 23378
+ 23540 23396
+ 17706 23401
+ 23542 1
+ 17706 23425
= 23543 23544
spec 23525 23378 23526
spec 23545 23396 23546
* 64 23534
* 23532 23534
+ 23548 23549
* 17706 22908
* 23536 22908
+ 23551 23552
= 23553 1
+ 23540 23549
+ 23542 23552
= 23556 23543
= 23552 1
+ 23379 23382
+ 23559 23383
+ 23403 23406
+ 23561 1
+ 23403 23439
= 23562 23563
spec 23494 23382 23495
spec 23564 23383 23565
* 23379 23534
* 17 23534
+ 23567 23568
* 23403 22908
* 112 22908
+ 23570 23571
= 23572 1
+ 23559 23568
+ 23561 23571
= 23575 23562
= 23571 1
+ 22762 17708
* 112 51
+ 23579 23402
= 23580 23451
spec 53 17 5305
refl 23578
law 23583
subst 23581 22762 17 23582 23584
* 112 356
+ 23579 2930
= 23586 23587
* 127 8
* 127 5
+ 23590 23250
= 23589 23591
all 23592
spec 74 17 5305
spec 23593 51 23594
spec 23588 112 23595
subst 23577 23578 23383 23585 23596
refl 23574
law 23598
subst 23576 23568 23383 23597 23599
+ 1 23571
= 23572 23601
= 23570 1
* 23379 51
* 23379 112
+ 23604 23605
* 23403 51
* 23403 127
+ 23607 23608
= 23609 1
+ 23379 23605
+ 23403 23608
= 23612 23432
= 23608 1
* 17708 112
* 1 23615
* 23402 127
* 5 23617
= 23618 59
* 23402 1
* 112 23250
= 23620 23621
* 23590 1
* 127 59
= 23623 23624
all 23625
spec 86 17 5305
spec 23626 112 23627
spec 23622 112 23628
refl 23616
law 23630
subst 23619 23615 23381 23629 23631
* 23403 1
* 5 23620
= 23633 23634
spec 85 17708 23247
spec 23635 112 23636
subst 23614 23616 23382 23632 23637
refl 23611
law 23639
subst 23613 23605 23382 23638 23640
+ 1 23608
= 23609 23642
spec 53 23379 5305
refl 23606
law 23645
subst 23643 23604 23379 23644 23646
subst 23610 23611 23559 23641 23647
* 23403 356
+ 23607 23633
= 23649 23650
* 23489 8
* 23489 5
* 23489 1
+ 23653 23654
= 23652 23655
all 23656
spec 74 23379 5305
spec 23657 51 23658
spec 23651 112 23659
subst 23603 23606 23559 23648 23660
refl 23569
law 23662
subst 23602 23567 23559 23661 23663
subst 23573 23574 23560 23600 23664
* 23536 1
+ 23633 2930
= 23666 23667
* 23490 1
+ 23654 59
= 23669 23670
all 23671
spec 80 23379 5305
spec 23672 17 23673
spec 23668 23534 23674
subst 23558 23569 23560 23665 23675
subst 23558 23560 23396 23566 23676
refl 23555
law 23678
subst 23557 23549 23396 23677 23679
+ 1 23552
= 23553 23681
= 23551 1
* 64 51
* 64 112
+ 23684 23685
* 17706 51
* 17706 127
+ 23687 23688
= 23689 1
+ 64 23685
+ 17706 23688
= 23692 23418
* 17706 1
* 5 70
= 23694 23695
spec 85 5 23247
spec 23696 112 23697
refl 23691
law 23699
subst 23693 23685 23378 23698 23700
+ 1 23688
= 23689 23702
spec 53 64 5305
refl 23686
law 23705
subst 23703 23684 64 23704 23706
subst 23690 23691 23540 23701 23707
* 17706 356
+ 23687 23694
= 23709 23710
* 17708 8
* 17708 5
+ 23713 17771
= 23712 23714
all 23715
spec 74 64 5305
spec 23716 51 23717
spec 23711 112 23718
subst 23683 23686 23540 23708 23719
refl 23550
law 23721
subst 23682 23548 23540 23720 23722
subst 23554 23555 23541 23680 23723
* 23537 1
+ 23694 23666
= 23725 23726
* 23445 1
+ 17771 59
= 23728 23729
all 23730
spec 80 64 5305
spec 23731 23532 23732
spec 23727 23534 23733
subst 23539 23550 23541 23724 23734
subst 23539 23541 23398 23547 23735
* 23533 261
* 23537 238
= 23738 23725
= 238 1
+ 112 51
spec 10439 51 10440
= 1 22939
= 22939 1
+ 112 0
s 23745
= 22946 193
add0 112
law 23748
refl 23746
law 23750
subst 23747 23745 112 23749 23751
addS 112 0
law 23753
subst 23744 23746 261 23752 23754
refl 23741
law 23756
subst 23743 23741 261 23755 23757
subst 23740 23741 23534 23742 23758
refl 23737
law 23760
subst 23739 261 23534 23759 23761
* 1 238
= 23391 23763
= 23390 1
+ 64 23379
+ 23766 17
+ 17706 23403
+ 23768 1
+ 17706 23432
= 23769 23770
spec 23525 23379 23526
spec 23771 17 23772
= 23390 10525
= 23389 1
* 1 23442
* 5 25
+ 17706 59
= 23777 23778
spec 73 5 22813
spec 23779 17708 23780
= 23389 59
= 23373 1
= 23373 42
= 23250 23242
spec 66 112 5305
spec 23785 17 23786
refl 3099
law 23788
subst 23784 3009 17708 23787 23789
subst 23783 23445 23442 23454 23790
refl 3102
law 23792
subst 23782 3099 23442 23791 23793
subst 23775 23776 23766 23781 23794
refl 3103
law 23796
subst 23774 3102 23766 23795 23797
subst 23765 23767 23533 23773 23798
refl 3104
law 23800
subst 23764 3103 23533 23799 23801
subst 23531 23737 23535 23762 23802
subst 23531 23535 23398 23736 23803
refl 3105
law 23805
subst 23530 3104 23398 23804 23806
subst 23394 23399 23388 23529 23807
subst 23393 3105 23388 23808 23806
+ 23382 23442
+ 23379 23810
+ 23378 23811
+ 64 23812
+ 17 23813
+ 17 23402
+ 23406 23815
+ 23403 23816
+ 23401 23817
+ 17706 23818
+ 112 23819
= 23820 1
+ 17 23812
+ 64 23822
+ 112 23818
+ 17706 23824
= 23825 23418
= 23824 1
+ 17 23811
+ 23378 23828
+ 112 23817
+ 23401 23830
= 23831 23425
= 23830 1
+ 17 23810
+ 23379 23834
+ 112 23816
+ 23403 23836
= 23837 23432
= 23836 1
+ 23382 23443
+ 112 23815
+ 23406 23841
= 23842 23439
refl 23840
law 23844
subst 23843 23443 23384 23444 23845
+ 112 23439
+ 23406 113
= 23847 23848
spec 10416 23382 10417
spec 23849 23442 23850
subst 23839 23840 23385 23846 23851
refl 23835
law 23853
subst 23838 23834 23385 23852 23854
+ 112 23432
+ 23403 113
= 23856 23857
spec 10416 23379 10417
spec 23858 23810 23859
subst 23833 23835 23386 23855 23860
refl 23829
law 23862
subst 23832 23828 23386 23861 23863
+ 112 23425
+ 23401 113
= 23865 23866
spec 10416 23378 10417
spec 23867 23811 23868
subst 23827 23829 23387 23864 23869
refl 23823
law 23871
subst 23826 23822 23387 23870 23872
+ 112 23418
+ 17706 113
= 23874 23875
spec 10416 64 10417
spec 23876 23812 23877
subst 23821 23823 23388 23873 23878
= 23375 113
= 23374 1
+ 1 16354
+ 51 23882
* 23883 23442
* 5 127
+ 5 23885
+ 51 23886
* 23887 23815
= 23888 1
+ 23378 23559
+ 64 23890
+ 23442 23891
+ 23401 23561
+ 17706 23893
+ 23815 23894
= 23895 1
+ 23382 17708
+ 23379 23897
+ 23378 23898
+ 64 23899
+ 5 23900
+ 23406 23402
+ 23403 23902
+ 23401 23903
+ 17706 23904
+ 17 23905
= 23906 1
+ 5 23899
+ 64 23908
+ 17 23904
+ 17706 23910
= 23911 23418
= 23910 1
+ 5 23898
+ 23378 23914
+ 17 23903
+ 23401 23916
= 23917 23425
= 23916 1
+ 5 23897
+ 23379 23920
+ 17 23902
+ 23403 23922
= 23923 23432
+ 17 23439
+ 23406 25
= 23925 23926
spec 10491 23382 10492
spec 23927 17708 23928
refl 23921
law 23930
subst 23924 23920 23810 23929 23931
+ 17 23432
+ 23403 25
= 23933 23934
spec 10491 23379 10492
spec 23935 23897 23936
subst 23919 23921 23811 23932 23937
refl 23915
law 23939
subst 23918 23914 23811 23938 23940
+ 17 23425
+ 23401 25
= 23942 23943
spec 10491 23378 10492
spec 23944 23898 23945
subst 23913 23915 23812 23941 23946
refl 23909
law 23948
subst 23912 23908 23812 23947 23949
+ 17 23418
+ 17706 25
= 23951 23952
spec 10491 64 10492
spec 23953 23899 23954
subst 23907 23909 23813 23950 23955
+ 17708 23891
+ 5 23957
+ 23402 23894
+ 17 23959
= 23960 25
= 23959 1
+ 17708 23890
+ 64 23963
+ 23402 23893
+ 17706 23965
= 23966 23418
= 23965 1
+ 17708 23559
+ 23378 23969
+ 23402 23561
+ 23401 23971
= 23972 23425
= 23971 1
+ 17708 23382
+ 23379 23975
+ 23402 23406
+ 23403 23977
= 23978 23432
spec 23452 23382 23453
refl 23976
law 23981
subst 23979 23975 23897 23980 23982
+ 23402 23432
+ 23403 23450
= 23984 23985
+ 22597 8
+ 22597 1
+ 5 23988
= 23987 23989
all 23990
spec 34 17708 5305
spec 23991 23379 23992
spec 23986 23382 23993
subst 23974 23976 23898 23983 23994
refl 23970
law 23996
subst 23973 23969 23898 23995 23997
+ 23402 23425
+ 23401 23450
= 23999 24000
spec 23991 23378 23992
spec 24001 23559 24002
subst 23968 23970 23899 23998 24003
refl 23964
law 24005
subst 23967 23963 23899 24004 24006
+ 23402 23418
+ 17706 23450
= 24008 24009
spec 23991 64 23992
spec 24010 23890 24011
subst 23962 23964 23900 24007 24012
refl 23958
law 24014
subst 23961 23957 23900 24013 24015
+ 23815 1
+ 17 23450
= 24017 24018
spec 10516 17708 10517
spec 24019 23891 24020
subst 23896 23958 23901 24016 24021
subst 23896 23901 23813 23956 24022
* 51 23442
* 23882 23442
+ 24024 24025
* 51 23815
* 23886 23815
+ 24027 24028
= 24029 1
+ 23442 24025
+ 23815 24028
= 24032 24017
= 24028 1
+ 23378 23382
+ 23766 24035
+ 23401 23406
+ 23768 24037
= 24038 1
+ 23379 24035
+ 64 24040
+ 23403 24037
+ 17706 24042
= 24043 23418
+ 23403 23425
+ 23401 23432
= 24045 24046
+ 23489 1
+ 5 24048
= 23492 24049
all 24050
spec 34 23379 5305
spec 24051 23378 24052
spec 24047 23382 24053
refl 24041
law 24055
subst 24044 24040 23890 24054 24056
spec 23771 24035 23772
subst 24039 24041 23891 24057 24058
* 16354 23442
+ 23776 24060
* 5 23815
* 23885 23815
+ 24062 24063
= 24064 1
+ 23766 24060
+ 23768 24063
= 24067 23769
= 24063 1
* 16354 5
* 16354 17708
+ 24070 24071
* 23885 17
* 23885 23402
+ 24073 24074
= 24075 1
+ 23378 24071
+ 23401 24074
= 24078 23425
= 24074 1
* 112 17708
* 1 24081
* 127 23402
* 5 24083
= 24084 59
= 24083 1
* 3009 112
* 16351 127
= 24088 23242
refl 24087
law 24090
subst 24089 3009 17708 23787 24091
= 1 24088
* 16351 1
* 127 2930
= 24094 24095
all 23263
spec 86 112 5305
spec 24097 17 24098
spec 24096 112 24099
subst 24093 24087 24081 24100 24091
subst 24086 24087 23615 24092 24101
subst 24086 23615 23381 23629 24102
refl 24082
law 24104
subst 24085 24081 23381 24103 24105
* 23885 1
* 5 23250
= 24107 24108
spec 85 112 23247
spec 24109 17708 24110
subst 24080 24082 23382 24106 24111
refl 24077
law 24113
subst 24079 24071 23382 24112 24114
+ 1 24074
= 24075 24116
= 24073 1
* 1 148
* 5 146
= 24120 59
spec 23785 5 23786
refl 24119
law 24123
subst 24121 148 23377 24122 24124
spec 24109 5 24110
subst 24118 24119 23378 24125 24126
refl 24072
law 24128
subst 24117 24070 23378 24127 24129
subst 24076 24077 24035 24115 24130
* 23885 25
+ 24073 24107
= 24132 24133
* 17701 8
* 17701 5
* 17701 1
+ 24136 24137
= 24135 24138
all 24139
spec 74 16354 5305
spec 24140 5 24141
spec 24134 17708 24142
subst 24069 24072 24035 24131 24143
refl 24066
law 24145
subst 24068 24060 24035 24144 24146
+ 1 24063
= 24064 24148
refl 24061
law 24150
subst 24149 23776 23766 23781 24151
subst 24065 24066 24036 24147 24152
* 23886 1
+ 59 24107
= 24154 24155
spec 79 16354 22839
spec 24156 23442 24157
subst 24034 24061 24036 24153 24158
subst 24034 24036 23891 24059 24159
refl 24031
law 24161
subst 24033 24025 23891 24160 24162
+ 1 24028
= 24029 24164
= 24027 1
* 51 17708
+ 357 24167
* 51 23402
+ 19259 24169
= 24170 1
+ 5 24167
+ 17 24169
= 24173 25
spec 56 17708 5305
refl 24172
law 24176
subst 24174 24167 17708 24175 24177
+ 1 24169
= 24170 24179
spec 56 5 5305
refl 24168
law 24182
subst 24180 357 5 24181 24183
subst 24171 24172 23442 24178 24184
* 51 25
+ 19259 55
= 24186 24187
* 51 8
+ 357 55
= 24189 24190
all 24191
spec 74 51 5305
spec 24192 5 24193
spec 24188 17708 24194
subst 24166 24168 23442 24185 24195
refl 24026
law 24197
subst 24165 24024 23442 24196 24198
subst 24030 24031 23892 24163 24199
* 23887 1
+ 55 24154
= 24201 24202
spec 22931 23882 22932
spec 24203 23442 24204
subst 23889 24026 23892 24200 24205
subst 23889 23892 23813 24023 24206
* 23883 3099
* 23887 23373
= 24209 24201
refl 24208
law 24211
subst 24210 3099 23442 23791 24212
* 1 23373
= 23374 24214
= 3230 1
+ 23882 51
+ 23886 51
= 24218 1
+ 51 16354
+ 1 24220
+ 5 356
+ 51 8
= 24222 24223
spec 34 1 5305
spec 33 51 24225
spec 24224 16354 24226
+ 16354 51
+ 1 24228
+ 23885 51
+ 5 24230
= 24231 8
+ 23885 1
+ 1 23885
= 24233 24234
spec 15 16354 5305
spec 24235 51 24236
refl 24229
law 24238
subst 24232 24228 24220 24237 24239
+ 23886 1
+ 5 24233
= 24241 24242
spec 22 16354 22709
spec 24243 51 24244
subst 24219 24229 24221 24240 24245
subst 24219 24221 23883 24227 24246
s 23882
= 1 24218
+ 23882 0
s 24250
+ 23886 0
s 24252
= 24253 193
add0 23882
law 24255
refl 24251
law 24257
subst 24254 24250 23882 24256 24258
addS 23882 0
law 24260
subst 24219 24251 24248 24259 24261
refl 24217
law 24263
subst 24249 24217 24248 24262 24264
= 3230 193
= 246 1
* 23534 1
* 22908 5
= 24269 1
+ 55 2930
+ 357 23590
= 24272 1
+ 1 2930
+ 5 23590
= 24275 8
spec 23785 1 23786
refl 24274
law 24278
subst 24276 2930 16354 24277 24279
+ 1 23590
= 24272 24281
refl 24271
law 24283
subst 24282 55 1 23308 24284
subst 24273 24274 23882 24280 24285
* 22908 1
+ 55 23250
= 24287 24288
spec 22931 112 22932
spec 24289 1 24290
subst 24270 24271 23882 24286 24291
= 246 64
refl 266
law 24294
subst 24293 261 23534 23759 24295
subst 24267 24268 23882 24292 24296
refl 3098
law 24298
subst 24266 266 23882 24297 24299
subst 24216 24248 24217 24265 24300
subst 24216 24217 23883 24247 24301
refl 3100
law 24303
subst 24215 3098 23883 24302 24304
subst 23881 24208 23884 24213 24305
subst 23881 23884 23813 24207 24306
refl 3101
law 24308
subst 23880 3100 23813 24307 24309
subst 23376 23814 23388 23879 24310
subst 23376 23388 3105 23809 24311
gen 24312
gen 24313
gen 24314
gen 24315
mp 3110 23372 24316
intro 24317
imp 3079 22126
all 24319
imp 24320 89
all 24321
imp 24322 89
imp 204 24323
all 24324
spec 24324 1 5305
spec 92 1 5305
mp 92 24326 24327
intro 24328
imp 278 22126
all 24330
imp 24331 89
all 24332
imp 24333 89
imp 234 24334
imp 24324 24335
all 24336
imp 388 3088
all 24338
imp 24339 89
all 24340
imp 24341 89
imp 97 24342
ind 24324
* 6 112
s 24345
* 24346 1
* 294 0
s 24348
= 24347 24349
imp 24350 89
all 24351
imp 24352 89
imp 388 24353
all 24354
spec 24340 0 5305
spec 181 1 5305
imp 97 186
imp 2893 24358
imp 108 19370
imp 3636 24360
all 24361
spec 125 193 5305
spec 24362 0 24363
spec 24359 1 24364
mp 388 24365 5305
spec 97 1 5305
mp 97 24366 24367
mp 180 24357 24368
intro 24369
dne 24370
intro 24371
gen 24372
mp 24355 24356 24373
intro 24374
intro 24375
mp 24343 24344 24376
spec 22063 5 22064
mp 102 24378 22066
mp 234 24379 5305
mp 204 5305 24380
= 7 238
imp 24382 89
all 24383
imp 24384 89
* 21592 17
s 24386
= 22136 24387
imp 24388 89
all 24389
imp 24390 89
imp 24385 24391
all 24392
imp 24393 89
all 24394
imp 24395 89
* 3040 5
= 24397 22345
imp 24398 89
all 24399
imp 24400 89
imp 24401 89
all 24402
= 113 112
imp 24404 89
all 24405
imp 24406 89
* 3154 5
= 24408 22357
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 22117 24415
imp 22292 24416
imp 21590 24417
imp 21583 24418
imp 21138 21640
imp 2921 24420
all 24421
* 3249 5
s 22383
= 24423 24424
imp 24425 89
all 24426
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
imp 234 24431
imp 21721 24432
imp 24422 24433
imp 21636 24434
all 24435
= 356 623
imp 24437 89
all 24438
imp 24439 89
= 59 414
imp 24441 89
all 24442
imp 24443 89
imp 3024 24444
imp 2921 24445
all 24446
* 3281 5
* 20850 1
s 24449
= 24448 24450
imp 24451 89
all 24452
imp 24453 89
imp 24454 89
all 24455
imp 24456 89
imp 234 24457
imp 3035 24458
imp 24447 24459
imp 24440 24460
all 24461
all 24462
spec 3056 112 5305
spec 24463 17 24464
spec 24436 17 24465
spec 24419 5 24466
mp 3020 24467 5305
mp 3031 24468 5305
spec 92 17 5305
mp 24407 24469 24470
mp 3302 24471 5305
* 22488 17
s 24473
= 22516 24474
imp 24475 89
all 24476
imp 24477 89
imp 1121 24478
all 24479
imp 24480 89
all 24481
imp 24482 89
* 21861 1
* 21877 17
s 24485
= 24484 24486
imp 24487 89
all 24488
imp 24489 89
imp 13899 24490
all 24491
imp 24492 89
all 24493
imp 24494 89
* 127 24474
+ 24496 17
* 22488 24497
s 24498
= 22516 24499
imp 24500 89
all 24501
imp 24502 89
imp 1121 24503
all 24504
* 17 22345
+ 24506 1
spec 24493 24507 5305
* 3281 1
= 24509 5
imp 24510 89
all 24511
imp 24512 89
s 22589
* 22190 24514
* 112 24514
+ 24516 5
* 21592 24517
s 24518
= 1 24499
* 22488 1
s 24521
* 127 24522
+ 24523 1
* 22488 24524
s 24525
* 22490 24522
= 24526 24527
* 21877 1
s 24529
* 5 24530
+ 24531 1
* 21877 24532
s 24533
* 21877 5
s 24535
* 24536 24530
= 24534 24537
all 24538
spec 3067 21592 5305
spec 24539 112 24540
spec 24528 5 24541
refl 24519
law 24543
subst 24520 24519 24515 24542 24544
imp 15772 89
* 22490 24474
= 22516 24547
imp 24548 89
all 24549
imp 24550 89
* 21877 240
s 24552
= 24509 24553
imp 24554 89
all 24555
imp 24556 89
* 24553 5
= 24509 24558
imp 24559 89
all 24560
imp 24561 89
imp 24557 24562
= 22440 17
imp 24564 89
all 24565
imp 24566 89
= 22440 69
imp 24568 89
all 24569
imp 24570 89
imp 24567 24571
all 24572
* 193 545
s 24574
spec 2941 24575 5305
spec 24573 22190 24576
spec 24563 24514 24577
= 7 240
imp 24579 89
all 24580
imp 24581 89
= 24484 24553
imp 24583 89
all 24584
imp 24585 89
imp 4183 24586
spec 24587 1 5305
spec 210 1 5305
spec 209 127 24589
spec 2944 1 5305
spec 2943 127 24591
mp 1121 24592 5305
mp 17571 24590 24593
mp 24546 24594 5305
mp 24582 24588 24595
mp 22520 24578 24596
mp 24551 5305 24597
intro 24598
* 21877 112
s 24600
* 24553 24601
= 24484 24602
imp 24603 89
all 24604
imp 24605 89
subst 5316 1 127 5305 5573
* 546 414
s 24608
* 24609 1
= 24610 5
imp 24611 89
all 24612
imp 24613 89
* 24514 22190
= 1 24547
* 22490 1
* 1 22490
= 24617 24618
spec 66 22190 5305
spec 24619 24514 24620
refl 24515
law 24622
subst 24616 24515 24615 24621 24623
* 20820 1
= 24625 24474
imp 24626 89
all 24627
imp 24628 89
= 24610 24601
imp 24630 89
all 24631
imp 24632 89
* 24601 5
= 24610 24634
imp 24635 89
all 24636
imp 24637 89
imp 24633 24638
* 2679 1
= 24640 17
imp 24641 89
all 24642
imp 24643 89
= 24640 69
imp 24645 89
all 24646
imp 24647 89
imp 24644 24648
all 24649
spec 2941 20791 5305
spec 24650 24514 24651
spec 24639 22190 24652
* 20791 17
= 24654 24514
spec 24627 17 5305
mp 24655 24656 5305
intro 24657
mp 24629 24653 24658
subst 24614 24615 24515 24624 24659
subst 24606 127 1 24607 24660
mp 24551 5305 24661
intro 24662
mp 24546 24599 24663
intro 24664
dne 24665
subst 24513 24515 24519 24545 24666
intro 24667
gen 24668
mp 24505 24508 24669
intro 24670
mp 24495 5305 24671
intro 24672
gen 24673
mp 24400 5305 24674
intro 24675
dne 24676
mp 24483 5305 24677
intro 24678
gen 24679
mp 24403 24472 24680
intro 24681
dne 24682
mp 24396 5305 24683
intro 24684
gen 24685
mp 24322 24381 24686
intro 24687
dne 24688
intro 24689
intro 24690
gen 24691
mp 24337 24377 24692
mp 24325 24329 24693
intro 24694
intro 24695
gen 24696
gen 24697
mp 3097 24318 24698
intro 24699
s 148
* 17 24701
+ 24702 5
* 112 24703
s 24704
= 24705 1
* 17 17
* 5 24707
* 1 24708
* 1 17
+ 24710 17706
+ 24709 24711
+ 51 24712
s 3009
* 24714 24701
= 1 24715
= 24715 1
+ 51 17706
+ 51 24710
* 24718 24719
+ 51 17708
+ 51 23377
* 24721 24722
= 24723 1
+ 24709 17706
+ 24719 24725
* 5 23381
+ 24727 17708
+ 24722 24728
= 24729 1
+ 24710 24725
+ 51 24731
+ 23377 24728
+ 51 24733
= 24734 356
+ 24727 1
+ 23377 24736
+ 23377 1
+ 24727 24738
= 24737 24739
+ 23400 8
+ 23400 1
+ 5 24742
= 24741 24743
all 24744
spec 34 24710 5305
spec 24745 24709 24746
spec 24740 17706 24747
refl 24732
law 24749
subst 24735 24731 24712 24748 24750
+ 24722 1
+ 51 24738
= 24752 24753
+ 22927 1
= 24755 24223
all 24756
spec 23 51 5305
spec 24757 24710 24758
spec 24754 24725 24759
subst 24730 24732 24713 24751 24760
* 51 24719
* 17706 24719
+ 24762 24763
* 51 24722
* 17708 24722
+ 24765 24766
= 24767 1
+ 24719 24763
+ 24722 24766
= 24770 24752
= 24766 1
+ 17706 24709
+ 17708 1
+ 1 17708
= 24774 24775
spec 15 17706 5305
spec 24776 24709 24777
* 17706 24710
+ 23687 24779
* 17708 51
* 17708 23377
+ 24781 24782
= 24783 1
+ 17706 24779
+ 17708 24782
= 24786 24774
= 24782 1
* 1 24707
* 5 24789
* 5 23380
* 17 24791
= 24792 1
* 64 24707
spec 23696 24707 23697
* 59 24707
* 69 23380
* 1 23380
= 24797 24798
= 70 24710
spec 66 5 5305
spec 24800 1 24801
refl 24796
law 24803
subst 24799 59 64 24802 24804
= 1 24797
spec 17732 1 17733
spec 84 24707 24807
subst 24806 24796 24790 24808 24804
subst 24793 24796 24794 24805 24809
subst 24793 24794 24709 24795 24810
* 17 24710
* 5 24812
* 112 23377
* 17 24814
= 24815 70
= 24814 1
* 24710 17
* 23377 1
* 5 2930
= 24819 24820
spec 85 17 23247
spec 24821 17 24822
* 70 17
* 148 112
= 24825 16354
spec 17762 1 17763
refl 24824
law 24828
subst 24826 70 24710 24827 24829
= 1 24825
spec 23626 1 23627
spec 17731 17 24832
subst 24831 24824 24812 24833 24829
subst 24817 24824 24818 24830 24834
subst 24817 24818 24789 24823 24835
refl 24813
law 24837
subst 24816 24812 24789 24836 24838
spec 17773 24710 17774
subst 24788 24813 24790 24839 24840
subst 24788 24790 24709 24811 24841
refl 24785
law 24843
subst 24787 24779 24709 24842 24844
+ 1 24782
= 24783 24846
spec 53 17706 5305
refl 24780
law 24849
subst 24847 23687 17706 24848 24850
subst 24784 24785 24773 24845 24851
* 17708 356
+ 24781 17771
= 24853 24854
* 23402 8
* 23402 5
+ 24857 23620
= 24856 24858
all 24859
spec 74 17706 5305
spec 24860 51 24861
spec 24855 24710 24862
subst 24772 24780 24773 24852 24863
subst 24772 24773 24725 24778 24864
refl 24769
law 24866
subst 24771 24763 24725 24865 24867
+ 1 24766
= 24767 24869
= 24765 1
* 51 51
* 51 24710
+ 24872 24873
* 51 23377
+ 24872 24875
= 24876 1
+ 51 24873
+ 51 24875
= 24879 356
spec 56 24710 5305
refl 24878
law 24882
subst 24880 24873 24710 24881 24883
+ 1 24875
= 24876 24885
spec 56 51 5305
refl 24874
law 24888
subst 24886 24872 51 24887 24889
subst 24877 24878 24719 24884 24890
* 51 356
+ 24872 55
= 24892 24893
spec 24192 51 24193
spec 24894 24710 24895
subst 24871 24874 24719 24891 24896
refl 24764
law 24898
subst 24870 24762 24719 24897 24899
subst 24768 24769 24726 24868 24900
* 24721 1
+ 55 17771
= 24902 24903
spec 22931 17706 22932
spec 24904 24719 24905
subst 24724 24764 24726 24901 24906
subst 24724 24726 24713 24761 24907
* 24718 3058
* 24721 24701
= 24910 24902
= 24701 1
+ 24710 51
+ 1 23377
= 24738 24914
spec 15 24710 5305
spec 24915 51 24916
s 24710
+ 23377 51
= 1 24919
= 24919 1
+ 24710 0
s 24922
+ 23377 0
s 24924
= 24925 193
add0 24710
law 24927
refl 24923
law 24929
subst 24926 24922 24710 24928 24930
addS 24710 0
law 24932
subst 24921 24923 24918 24931 24933
refl 24913
law 24935
subst 24920 24913 24918 24934 24936
= 24701 193
refl 3058
law 24939
subst 24938 70 24710 24827 24940
subst 24912 24918 24913 24937 24941
subst 24912 24913 24719 24917 24942
refl 24909
law 24944
subst 24911 3058 24719 24943 24945
* 1 24701
= 24715 24947
= 24714 1
+ 17706 51
spec 24776 51 24777
s 17706
+ 17708 51
= 1 24953
= 24953 1
+ 17706 0
s 24956
+ 17708 0
s 24958
= 24959 193
add0 17706
law 24961
refl 24957
law 24963
subst 24960 24956 17706 24962 24964
addS 17706 0
law 24966
subst 24955 24957 24952 24965 24967
refl 24950
law 24969
subst 24954 24950 24952 24968 24970
= 24714 193
refl 3063
law 24973
subst 24972 69 17706 17764 24974
subst 24949 24952 24950 24971 24975
subst 24949 24950 24718 24951 24976
refl 3064
law 24978
subst 24948 3063 24718 24977 24979
subst 24717 24909 24720 24946 24980
subst 24717 24720 24713 24908 24981
subst 24716 3064 24713 24982 24979
+ 24712 51
+ 23377 17708
+ 24727 24985
+ 24986 51
= 24987 1
+ 51 24711
+ 24709 24989
+ 24727 356
+ 51 24736
= 24991 24992
* 17 23405
+ 24994 8
+ 24994 1
+ 5 24996
= 24995 24997
all 24998
spec 34 24709 5305
spec 24999 51 25000
spec 24993 24711 25001
+ 24711 51
+ 24709 25003
+ 24985 51
+ 24727 25005
= 25006 24736
= 25005 1
+ 24710 24718
+ 23377 356
= 25010 24753
spec 24745 51 24746
spec 25011 17706 25012
+ 24710 24950
+ 23377 24953
= 25015 24738
refl 25014
law 25017
subst 25016 24950 24718 24951 25018
+ 24985 1
+ 23377 24774
= 25020 25021
+ 23400 5
+ 25023 1
= 25024 24741
all 25025
spec 23 24710 5305
spec 25026 17706 25027
spec 25022 51 25028
subst 25008 25014 25009 25019 25029
subst 25008 25009 24989 25013 25030
refl 25004
law 25032
subst 25007 25003 24989 25031 25033
+ 24986 1
+ 24727 25020
= 25035 25036
+ 24994 5
+ 25038 1
= 25039 24995
all 25040
spec 23 24709 5305
spec 25041 24711 25042
spec 25037 51 25043
subst 24988 25004 24990 25034 25044
subst 24988 24990 24713 25002 25045
s 24712
= 1 24987
+ 24712 0
s 25049
+ 24986 0
s 25051
= 25052 193
add0 24712
law 25054
refl 25050
law 25056
subst 25053 25049 24712 25055 25057
addS 24712 0
law 25059
subst 24988 25050 25047 25058 25060
refl 24984
law 25062
subst 25048 24984 25047 25061 25063
= 24705 193
= 24704 1
* 1 17706
+ 25067 5
+ 1 25068
* 17 25069
* 5 17708
+ 25071 17
+ 5 25072
* 112 25073
= 25074 1
* 17 25068
+ 70 25076
* 112 25072
+ 148 25078
= 25079 1
+ 24710 25076
+ 23377 25078
= 25082 24738
= 25078 1
* 17 25067
+ 25085 69
* 112 25071
+ 25087 3009
= 25088 1
+ 24709 69
+ 24727 3009
= 25091 24736
refl 25090
law 25093
subst 25092 69 17706 17764 25094
+ 1 3009
= 25088 25096
= 25087 1
* 17 17706
* 1 25099
* 5 24081
= 25101 59
= 24081 1
* 17706 17
spec 17773 17 17774
* 69 17
= 24087 16354
refl 25106
law 25108
subst 25107 69 17706 17764 25109
= 1 24087
* 3009 1
* 112 70
= 25112 25113
spec 23626 5 23627
spec 25114 17 25115
subst 25111 25106 25099 25116 25109
subst 25103 25106 25104 25110 25117
subst 25103 25104 24708 25105 25118
refl 25100
law 25120
subst 25102 25099 24708 25119 25121
* 24710 17706
spec 24821 17706 24822
* 70 17706
* 148 17708
= 25126 23379
refl 25125
law 25128
subst 25127 70 24710 24827 25129
= 1 25126
spec 17731 17706 24832
subst 25131 25125 25085 25132 25129
subst 25098 25125 25123 25130 25133
subst 25098 25123 25100 25124 25134
subst 25098 25100 24709 25122 25135
refl 25086
law 25137
subst 25097 25085 24709 25136 25138
subst 25089 25090 24725 25095 25139
+ 25071 1
* 112 25141
+ 25087 2930
= 25142 25143
spec 23593 25067 23594
spec 25144 5 25145
subst 25084 25086 24725 25140 25146
refl 25081
law 25148
subst 25083 25076 24725 25147 25149
+ 1 25078
= 25079 25151
refl 25077
law 25153
subst 25152 70 24710 24827 25154
subst 25080 25081 24731 25150 25155
spec 23593 1 23594
spec 22775 25068 25157
subst 25075 25077 24731 25156 25158
subst 25075 24731 24712 24748 25159
= 24704 2930
= 24703 1
+ 25068 1
+ 25072 5
= 25164 1
+ 25067 13
+ 25071 8
+ 5 25141
= 25167 25168
* 17 23402
+ 25170 8
+ 25170 1
+ 5 25172
= 25171 25173
all 25174
spec 34 25067 5305
spec 25175 1 25176
spec 25169 5 25177
+ 25067 8
+ 25071 18
= 25180 25141
refl 25179
law 25182
subst 25181 8 13 10474 25183
+ 25072 1
+ 25071 25
= 25185 25186
+ 25170 5
+ 25188 1
= 25189 25171
all 25190
spec 23 25067 5305
spec 25191 5 25192
spec 25187 1 25193
subst 25165 25179 25166 25184 25194
subst 25165 25166 25069 25178 25195
= 24703 13
= 24702 1
* 5 24719
* 17 24722
= 25200 1
+ 5 25067
spec 10472 25067 10473
* 5 24710
+ 22759 25204
* 17 23377
+ 22762 25206
= 25207 1
+ 5 25204
+ 17 25206
= 25210 25
= 25206 1
* 64 17
spec 23696 17 23697
* 59 17
* 69 112
= 25216 16354
refl 25215
law 25218
subst 25217 59 64 24802 25219
= 1 25216
spec 84 17 24807
subst 25221 25215 25204 25222 25219
subst 25212 25215 25213 25220 25223
subst 25212 25213 25067 25214 25224
refl 25209
law 25226
subst 25211 25204 25067 25225 25227
+ 1 25206
= 25207 25229
refl 25205
law 25231
subst 25230 22759 5 22785 25232
subst 25208 25209 25202 25228 25233
spec 22792 24710 22793
subst 25201 25205 25202 25234 25235
subst 25201 25202 25068 25203 25236
= 24702 70
refl 3059
law 25239
subst 25238 3058 24719 24943 25240
subst 25198 25199 25068 25237 25241
refl 3060
law 25243
subst 25197 3059 25068 25242 25244
subst 25162 25163 25069 25196 25245
refl 3061
law 25247
subst 25161 3060 25069 25246 25248
subst 25066 25070 24712 25160 25249
refl 3062
law 25251
subst 25065 3061 24712 25250 25252
subst 24706 25047 24984 25064 25253
subst 24706 24984 24713 25046 25254
subst 24706 24713 3064 24983 25255
gen 25256
gen 25257
gen 25258
mp 3068 24700 25259
intro 25260
* 20167 5
* 20791 1
s 25263
= 25262 25264
imp 25265 89
all 25266
imp 25267 89
imp 25268 89
all 25269
imp 25270 89
= 58 240
imp 25272 89
all 25273
spec 21589 193 5305
spec 2912 1 5305
mp 2912 25275 25276
imp 3200 186
imp 21436 25278
spec 24362 17 24363
spec 25279 112 25280
+ 193 5
= 25282 17
spec 3077 5 5305
+ 6 17
= 25285 1
+ 51 13
+ 168 5
= 1 25288
= 25288 1
+ 51 17
+ 25291 5
= 25292 1
+ 51 18
= 25294 356
refl 24223
law 25296
subst 25295 8 13 10474 25297
+ 25291 1
+ 51 25
= 25299 25300
spec 24757 5 24758
spec 25301 1 25302
subst 25293 24223 25287 25298 25303
= 25288 13
= 168 1
+ 5 51
spec 10472 51 10473
+ 17 51
= 1 25309
= 25309 1
+ 5 0
s 25312
+ 17 0
s 25314
= 25315 193
add0 5
law 25317
refl 25313
law 25319
subst 25316 25312 5 25318 25320
addS 5 0
law 25322
subst 25311 25313 6 25321 25323
refl 25307
law 25325
subst 25310 25307 6 25324 25326
subst 25306 25307 22927 25308 25327
refl 7
law 25329
subst 25305 6 22927 25328 25330
subst 25290 24755 25287 25304 25331
subst 25289 7 25287 25332 25330
+ 356 5
spec 24757 1 24758
spec 24756 5 25335
= 25285 42
= 6 1
+ 1 51
spec 15 1 5305
spec 14 51 25340
= 1 25307
= 25307 1
+ 1 0
s 25344
= 25313 193
add0 1
law 25347
refl 25345
law 25349
subst 25346 25344 1 25348 25350
addS 1 0
law 25352
subst 25343 25345 193 25351 25353
refl 25339
law 25355
subst 25342 25339 193 25354 25356
subst 25338 25339 356 25341 25357
refl 25282
law 25359
subst 25337 193 356 25358 25360
subst 25286 25334 25287 25336 25361
subst 25286 25287 7 25333 25362
subst 25286 7 17 5305 25363
mp 25283 25284 25364
intro 25365
mp 3079 25281 25366
mp 3676 25367 5305
mp 22117 25277 25368
* 21743 5
s 24625
= 25370 25371
imp 25372 89
all 25373
imp 25374 89
imp 25375 89
all 25376
imp 25377 89
* 20167 1
* 20166 20166
* 20166 25380
s 25381
= 25379 25382
imp 25383 89
all 25384
= 356 20166
imp 25386 89
all 25387
imp 25388 89
spec 3007 3036 5305
spec 19125 240 19126
mp 19115 25391 19128
mp 21636 25392 5305
mp 25389 25390 25393
* 4135 5
s 24610
= 25395 25396
imp 25397 89
all 25398
imp 25399 89
imp 25400 89
all 25401
imp 25402 89
* 238 17
* 238 21742
* 25404 25405
+ 25406 5
* 21743 25407
= 25408 25371
imp 25409 89
all 25410
imp 25411 89
* 261 20166
* 18689 25413
+ 25414 1
spec 25401 25415 5305
* 20167 25415
* 20791 25414
s 25418
= 25417 25419
spec 25410 25414 5305
= 25408 1
* 20167 25414
+ 25423 25379
* 21743 25406
+ 25425 25370
= 25426 1
+ 25423 25382
* 21742 21742
* 21742 25429
s 25430
+ 25425 25431
= 25432 1
* 3153 25414
s 25434
+ 25423 25435
* 20729 25406
s 25437
+ 25425 25438
= 25439 1
+ 20167 3153
* 25441 25414
s 25442
+ 21743 20729
* 25444 25406
s 25445
* 1 25406
s 25447
= 25446 25448
= 1 20820
= 20820 1
+ 261 168
* 25452 545
s 25453
+ 238 261
* 25455 623
s 25456
= 25457 1
+ 20166 3153
s 25459
= 1 25444
+ 21743 1
+ 21742 1
s 25463
= 25462 25464
spec 11 20166 5305
spec 25465 3153 25466
refl 25441
law 25468
subst 25461 25441 25460 25467 25469
= 25457 193
* 25455 1
+ 249 266
= 25472 25473
+ 241 5
* 25475 1
+ 18986 59
= 25476 25477
all 25478
spec 80 261 5305
spec 25479 168 25480
spec 25474 545 25481
refl 25454
law 25483
subst 25471 25453 25459 25482 25484
subst 25458 25460 25441 25470 25485
s 18329
= 20820 25487
+ 261 17
s 25489
= 1 25455
addS 261 17
law 25492
refl 25452
law 25494
subst 25491 25452 25490 25493 25495
= 241 193
+ 238 112
= 1 25498
refl 25489
law 25500
subst 25499 25489 127 5305 25501
refl 238
law 25503
subst 25497 127 25489 25502 25504
subst 22938 25490 25452 25496 25505
refl 20791
law 25507
subst 25488 238 25452 25506 25508
subst 25451 25454 25441 25486 25509
subst 25450 20791 25441 25510 25508
refl 25443
law 25512
subst 25449 25441 20791 25511 25513
+ 25423 25434
s 25515
+ 25425 25437
s 25517
= 25518 193
= 1 25445
* 25444 1
* 21743 1
* 20729 1
+ 25522 25523
= 25521 25524
+ 4135 5
* 25526 1
* 4135 1
+ 25528 59
= 25527 25529
all 25530
spec 80 20167 5305
spec 25531 3153 25532
spec 25525 25414 25533
refl 25442
law 25535
subst 25520 25442 25515 25534 25536
refl 25516
law 25538
subst 25519 25515 25442 25537 25539
addS 25423 25434
law 25541
subst 25440 25516 25443 25540 25542
subst 25440 25443 25419 25514 25543
+ 25425 193
= 25432 25545
= 1 25437
= 25437 1
* 168 18689
* 545 25413
* 25549 25550
* 623 25405
* 1 25552
= 25553 25430
* 261 25404
= 1 25555
= 25555 1
* 261 448
* 238 19925
= 25559 249
refl 25558
law 25561
subst 25560 448 545 5305 25562
+ 25071 23377
+ 17706 25564
+ 5 25565
= 1 25559
= 25559 1
+ 5 17706
* 23534 25569
* 22908 23383
= 25571 1
+ 25569 25564
+ 23383 1
+ 17 24774
= 25574 25575
spec 10516 17706 10517
spec 25576 25564 25577
* 51 25569
* 112 25569
+ 25579 25580
* 51 23383
* 127 23383
+ 25582 25583
= 25584 1
+ 25569 25580
+ 23383 25583
= 25587 25574
= 25583 1
+ 23377 25071
+ 1 23400
= 24742 25591
spec 15 23377 5305
spec 25592 25071 25593
* 112 17706
+ 148 25595
* 127 17708
+ 146 25597
= 25598 1
+ 23377 25595
+ 23400 25597
= 25601 24742
= 25597 1
* 5 3009
* 17 16351
= 25605 70
refl 25604
law 25607
subst 25606 3009 17708 23787 25608
* 23377 17
* 23400 1
* 17 23250
= 25611 25612
spec 17732 112 17733
spec 25613 17 25614
* 148 17
* 146 112
= 25617 16354
refl 25616
law 25619
subst 25618 148 23377 24122 25620
= 1 25617
* 146 1
* 127 70
= 25623 25624
spec 24097 5 24098
spec 25625 17 25626
subst 25622 25616 25595 25627 25620
subst 25603 25616 25610 25621 25628
subst 25603 25610 25604 25615 25629
subst 25603 25604 25071 25609 25630
refl 25600
law 25632
subst 25602 25595 25071 25631 25633
+ 1 25597
= 25598 25635
refl 25596
law 25637
subst 25636 148 23377 24122 25638
subst 25599 25600 25590 25634 25639
* 127 25
+ 146 23250
= 25641 25642
* 240 8
+ 17736 22924
= 25644 25645
all 25646
spec 74 112 5305
spec 25647 5 25648
spec 25643 17706 25649
subst 25589 25596 25590 25640 25650
subst 25589 25590 25564 25594 25651
refl 25586
law 25653
subst 25588 25580 25564 25652 25654
+ 1 25583
= 25584 25656
= 25582 1
* 51 17706
+ 357 25659
+ 19259 24167
= 25661 1
+ 5 25659
+ 17 24167
= 25664 25
spec 56 17706 5305
refl 25663
law 25667
subst 25665 25659 17706 25666 25668
+ 1 24167
= 25661 25670
refl 25660
law 25672
subst 25671 357 5 24181 25673
subst 25662 25663 25569 25669 25674
spec 24188 17706 24194
subst 25658 25660 25569 25675 25676
refl 25581
law 25678
subst 25657 25579 25569 25677 25679
subst 25585 25586 25573 25655 25680
spec 24289 25569 24290
subst 25572 25581 25573 25681 25682
subst 25572 25573 25566 25578 25683
* 23534 448
* 22908 19925
= 25686 24287
= 19925 1
* 25291 5
* 23534 17
= 25690 1
+ 357 69
+ 19259 3009
= 25693 1
+ 5 69
+ 17 3009
= 25696 25
refl 25695
law 25698
subst 25697 69 17706 17764 25699
= 25693 25096
refl 25692
law 25702
subst 25701 357 5 24181 25703
subst 25694 25695 25569 25700 25704
= 24268 24271
spec 22931 17 22932
spec 25706 5 25707
subst 25691 25692 25569 25705 25708
= 19925 24710
= 261 1
spec 10526 51 10527
= 1 23741
= 23741 1
= 23746 193
add0 17
law 25716
refl 25315
law 25718
subst 25715 25314 17 25717 25719
addS 17 0
law 25721
subst 25714 25315 168 25720 25722
refl 25309
law 25724
subst 25713 25309 168 25723 25725
subst 25711 25309 25291 25712 25726
refl 448
law 25728
subst 25710 168 25291 25727 25729
subst 25688 25689 25569 25709 25730
refl 25685
law 25732
subst 25687 448 25569 25731 25733
* 1 19925
= 25559 25735
subst 25736 261 23534 23759 25562
subst 25568 25685 25570 25734 25737
subst 25568 25570 25566 25684 25738
subst 25567 25558 25566 25739 25562
+ 5 23377
* 25291 25741
+ 17 23400
* 23534 25743
= 25744 1
+ 17706 25071
+ 25741 25746
+ 17708 25170
+ 25743 25748
= 25749 1
+ 23377 25746
+ 5 25751
+ 23400 25748
+ 17 25753
= 25754 25
= 25753 1
+ 17706 25590
+ 23400 25170
+ 17708 25758
= 25759 24774
refl 25757
law 25761
subst 25760 25590 25564 25594 25762
+ 23400 24774
+ 17708 24742
= 25764 25765
+ 23505 8
+ 23505 1
+ 5 25768
= 25767 25769
all 25770
spec 34 23377 5305
spec 25771 17706 25772
spec 25766 25071 25773
subst 25756 25757 25565 25763 25774
refl 25752
law 25776
subst 25755 25751 25565 25775 25777
+ 25743 1
+ 17 24742
= 25779 25780
spec 10516 23377 10517
spec 25781 25746 25782
subst 25750 25752 25566 25778 25783
* 51 25741
* 17 25741
+ 25785 25786
* 51 25743
* 112 25743
+ 25788 25789
= 25790 1
+ 25741 25786
+ 25743 25789
= 25793 25779
= 25789 1
+ 69 25206
* 112 23400
+ 3009 25797
= 25798 1
+ 17706 25206
+ 17708 25797
= 25801 24774
= 25797 1
* 17706 112
spec 17773 112 17774
* 3009 127
= 25806 23242
refl 25216
law 25808
subst 25807 69 17706 17764 25809
= 1 25806
spec 25114 112 25115
subst 25811 25216 25206 25812 25809
subst 25803 25216 25804 25810 25813
subst 25803 25804 25071 25805 25814
refl 25800
law 25816
subst 25802 25206 25071 25815 25817
+ 1 25797
= 25798 25819
refl 25796
law 25821
subst 25820 69 17706 17764 25822
subst 25799 25800 25746 25818 25823
* 112 25
+ 3009 2930
= 25825 25826
spec 23593 5 23594
spec 25827 23377 25828
subst 25795 25796 25746 25824 25829
refl 25792
law 25831
subst 25794 25786 25746 25830 25832
+ 1 25789
= 25790 25834
= 25788 1
+ 357 24875
* 51 23400
+ 19259 25838
= 25839 1
+ 5 24875
+ 17 25838
= 25842 25
spec 56 23377 5305
refl 25841
law 25845
subst 25843 24875 23377 25844 25846
+ 1 25838
= 25839 25848
refl 25837
law 25850
subst 25849 357 5 24181 25851
subst 25840 25841 25741 25847 25852
spec 24188 23377 24194
subst 25836 25837 25741 25853 25854
refl 25787
law 25856
subst 25835 25785 25741 25855 25857
subst 25791 25792 25747 25833 25858
spec 25706 25741 25707
subst 25745 25787 25747 25859 25860
subst 25745 25747 25566 25784 25861
* 25291 18689
* 23534 25404
= 25864 24268
= 25404 1
* 23534 5
* 22908 17
= 25868 1
+ 357 148
+ 19259 146
= 25871 1
+ 5 148
+ 17 146
= 25874 25
refl 25873
law 25876
subst 25875 148 23377 24122 25877
+ 1 146
= 25871 25879
refl 25870
law 25881
subst 25880 357 5 24181 25882
subst 25872 25873 25741 25878 25883
spec 24289 5 24290
subst 25869 25870 25741 25884 25885
= 25404 24710
refl 18689
law 25888
subst 25887 261 23534 23759 25889
subst 25866 25867 25741 25886 25890
refl 25863
law 25892
subst 25865 18689 25741 25891 25893
* 1 25404
= 25555 25895
refl 25549
law 25897
subst 25896 168 25291 25727 25898
subst 25557 25863 25742 25894 25899
subst 25557 25742 25566 25862 25900
subst 25557 25566 25558 25740 25901
subst 25557 25558 20166 25563 25902
subst 25556 25549 20166 25903 25898
* 21742 1
= 25905 25430
= 1 25552
= 25552 1
* 545 261
* 25909 20166
* 623 238
* 25911 21742
* 1 21742
= 25912 25913
spec 18343 261 18344
refl 25910
law 25916
subst 25914 25909 20166 25915 25917
= 1 25912
* 25911 1
* 623 249
= 25920 25921
spec 18374 261 18375
spec 25922 20166 25923
subst 25919 25910 25550 25924 25917
subst 25908 25910 25380 25918 25925
refl 25550
law 25927
subst 25907 25550 25380 25926 25928
refl 25381
law 25930
subst 25906 25380 25550 25929 25931
subst 25554 20166 25549 25904 25932
* 25404 1
* 20729 25934
* 25555 17689
= 25935 25936
* 20775 59
* 414 1
* 246 25939
= 25938 25940
all 25941
* 18998 59
* 3410 70
= 25943 25944
all 25945
all 25946
spec 3015 168 5305
spec 25947 545 25948
spec 25942 18689 25949
spec 25937 25413 25950
subst 25548 25551 25381 25933 25951
refl 25434
law 25953
subst 25547 25434 25381 25952 25954
refl 25428
law 25956
subst 25546 25381 25434 25955 25957
subst 25433 25436 25419 25544 25958
+ 25425 1
= 25426 25960
refl 25424
law 25962
subst 25961 25379 25382 5305 25963
subst 25427 25428 25419 25959 25964
+ 25406 1
* 21743 25966
+ 25425 25522
= 25967 25968
* 4135 8
+ 25395 25528
= 25970 25971
all 25972
spec 74 20167 5305
spec 25973 25414 25974
spec 25969 1 25975
subst 25422 25424 25419 25965 25976
mp 25420 25421 25977
intro 25978
mp 25412 25416 25979
intro 25980
mp 25403 5305 25981
intro 25982
gen 25983
mp 25385 25394 25984
intro 25985
dne 25986
mp 25378 5305 25987
intro 25988
gen 25989
mp 25274 25369 25990
intro 25991
dne 25992
mp 25271 5305 25993
intro 25994
gen 25995
mp 233 5305 25996
intro 25997
dne 25998
intro 25999
intro 26000
intro 26001
intro 26002
gen 26003
gen 26004
gen 26005
gen 26006
mp 3057 25261 26007
intro 26008
* 16351 69
= 26010 1
* 112 83
* 112 69
* 127 26013
= 26014 1
* 112 23695
* 146 148
= 1 26017
spec 25625 70 25626
refl 3011
law 26020
subst 26018 3011 26016 26019 26021
= 26014 23250
= 26013 1
* 17 148
= 1 26025
= 26025 1
= 26025 70
refl 23695
law 26029
subst 26028 70 24710 24827 26030
subst 26027 25204 25067 25225 26031
subst 26026 23695 25067 26032 26030
* 17 64
= 25595 1
* 1 69
= 25604 59
refl 26036
law 26038
subst 26037 69 17706 17764 26039
* 24710 5
spec 24821 5 24822
* 70 5
= 25616 24710
refl 26043
law 26045
subst 26044 70 24710 24827 26046
= 1 25616
spec 17731 5 24832
subst 26048 26043 26034 26049 26046
subst 26035 26043 26041 26047 26050
subst 26035 26041 26036 26042 26051
subst 26035 26036 25067 26040 26052
= 26013 2930
refl 83
law 26055
subst 26054 59 64 24802 26056
subst 26024 26034 25067 26053 26057
subst 26024 25067 23695 26033 26058
refl 26012
law 26060
subst 26023 83 23695 26059 26061
subst 26015 26016 3011 26022 26062
spec 24096 59 24099
subst 26011 26012 3011 26063 26064
gen 26065
gen 26066
gen 26067
gen 26068
mp 3016 26009 26069
intro 26070
spec 2998 1 5305
mp 2921 26072 5305
* 17 24707
s 26074
= 3437 26075
imp 26076 89
all 26077
imp 26078 89
s 59
* 6 26080
= 26081 3002
spec 26077 26080 5305
s 64
* 193 26084
* 1 1
* 1 26086
s 26087
= 26085 26088
subst 4979 5 193 5305 5313
* 6 5
s 26091
* 20411 26092
= 26093 1
+ 26086 26087
+ 26086 26095
+ 26086 26096
+ 1 26097
+ 1 26098
+ 1 26099
+ 51 26100
+ 51 26101
* 193 193
* 193 26103
s 26104
* 6 6
* 6 26106
s 26107
= 1 26108
= 26108 1
+ 26101 51
+ 3000 3001
+ 3000 26112
+ 3000 26113
+ 5 26114
+ 5 26115
+ 5 26116
+ 51 26117
+ 26118 51
= 26119 1
+ 26100 51
+ 51 26121
+ 26117 51
+ 51 26123
= 26124 356
= 26123 1
+ 51 26099
+ 1 26127
spec 24224 26099 24226
+ 26099 51
+ 1 26130
+ 26116 51
+ 5 26132
= 26133 8
= 26132 1
+ 51 26098
+ 1 26136
spec 24224 26098 24226
+ 26098 51
+ 1 26139
+ 26115 51
+ 5 26141
= 26142 8
= 26141 1
+ 51 26097
+ 1 26145
spec 24224 26097 24226
+ 26097 51
+ 1 26148
+ 26114 51
+ 5 26150
= 26151 8
= 26150 1
+ 51 26096
+ 26086 26154
+ 3000 356
+ 3000 1
+ 51 26157
= 26156 26158
+ 24707 8
+ 24707 1
+ 5 26161
= 26160 26162
all 26163
spec 34 26086 5305
spec 26164 51 26165
spec 26159 26096 26166
+ 26096 51
+ 26086 26168
+ 26113 51
+ 3000 26170
= 26171 26157
= 26170 1
+ 51 26095
+ 26086 26174
spec 26159 26095 26166
+ 26095 51
+ 26086 26177
+ 26112 51
+ 3000 26179
= 26180 26157
= 26179 1
+ 51 26087
+ 26086 26183
spec 26159 26087 26166
+ 26087 51
+ 26086 26186
+ 3001 51
+ 3000 26188
= 26189 26157
+ 3001 1
+ 1 3001
= 26191 26192
spec 15 26087 5305
spec 26193 51 26194
refl 26187
law 26196
subst 26190 26186 26183 26195 26197
+ 26112 1
+ 3000 26191
= 26199 26200
+ 24707 5
+ 26202 1
= 26203 26160
all 26204
spec 23 26086 5305
spec 26205 26087 26206
spec 26201 51 26207
subst 26182 26187 26184 26198 26208
subst 26182 26184 26174 26185 26209
refl 26178
law 26211
subst 26181 26177 26174 26210 26212
+ 26113 1
+ 3000 26199
= 26214 26215
spec 26205 26095 26206
spec 26216 51 26217
subst 26173 26178 26175 26213 26218
subst 26173 26175 26154 26176 26219
refl 26169
law 26221
subst 26172 26168 26154 26220 26222
+ 26114 1
+ 3000 26214
= 26224 26225
spec 26205 26096 26206
spec 26226 51 26227
subst 26153 26169 26155 26223 26228
subst 26153 26155 26145 26167 26229
refl 26149
law 26231
subst 26152 26148 26145 26230 26232
+ 26115 1
+ 5 26224
= 26234 26235
spec 22 26097 22709
spec 26236 51 26237
subst 26144 26149 26146 26233 26238
subst 26144 26146 26136 26147 26239
refl 26140
law 26241
subst 26143 26139 26136 26240 26242
+ 26116 1
+ 5 26234
= 26244 26245
spec 22 26098 22709
spec 26246 51 26247
subst 26135 26140 26137 26243 26248
subst 26135 26137 26127 26138 26249
refl 26131
law 26251
subst 26134 26130 26127 26250 26252
+ 26117 1
+ 5 26244
= 26254 26255
spec 22 26099 22709
spec 26256 51 26257
subst 26126 26131 26128 26253 26258
subst 26126 26128 26101 26129 26259
refl 26122
law 26261
subst 26125 26121 26101 26260 26262
+ 26118 1
+ 51 26254
= 26264 26265
spec 24757 26100 24758
spec 26266 51 26267
subst 26120 26122 26102 26263 26268
s 26101
= 1 26119
+ 26101 0
s 26272
+ 26118 0
s 26274
= 26275 193
add0 26101
law 26277
refl 26273
law 26279
subst 26276 26272 26101 26278 26280
addS 26101 0
law 26282
subst 26120 26273 26270 26281 26283
refl 26111
law 26285
subst 26271 26111 26270 26284 26286
= 26108 193
= 26107 1
+ 1 26086
+ 1 26290
+ 51 26291
* 356 26292
+ 5 3000
+ 5 26294
+ 51 26295
* 22927 26296
= 26297 1
+ 1 26096
+ 26292 26299
+ 5 26113
+ 26296 26301
= 26302 1
+ 26291 26299
+ 51 26304
+ 26295 26301
+ 51 26306
= 26307 356
= 26306 1
+ 26290 26299
+ 1 26310
+ 26294 26301
+ 5 26312
= 26313 8
= 26312 1
+ 26086 26299
+ 1 26316
+ 3000 26301
+ 5 26318
= 26319 8
+ 3000 8
+ 5 26157
= 26321 26322
spec 26164 1 26165
spec 26323 26096 26324
refl 26317
law 26326
subst 26320 26316 26098 26325 26327
+ 26294 1
= 26329 26322
spec 22 26086 22709
spec 26330 26299 26331
subst 26315 26317 26099 26328 26332
refl 26311
law 26334
subst 26314 26310 26099 26333 26335
+ 26295 1
+ 5 26329
= 26337 26338
spec 22 26290 22709
spec 26339 26299 26340
subst 26309 26311 26100 26336 26341
refl 26305
law 26343
subst 26308 26304 26100 26342 26344
+ 26296 1
+ 51 26337
= 26346 26347
spec 24757 26291 24758
spec 26348 26299 26349
subst 26303 26305 26101 26345 26350
* 51 26292
* 1 26292
+ 26352 26353
* 51 26296
* 5 26296
+ 26355 26356
= 26357 1
+ 26292 26353
+ 26296 26356
= 26360 26346
= 26356 1
* 1 26291
+ 52 26363
* 5 26295
+ 22759 26365
= 26366 1
+ 1 26363
+ 5 26365
= 26369 8
= 26365 1
* 1 26290
+ 26086 26372
* 5 26294
+ 3000 26374
= 26375 26157
* 5 8
+ 3000 59
= 26377 26378
spec 73 1 22813
spec 26379 26086 26380
refl 26373
law 26382
subst 26376 26372 26095 26381 26383
spec 26379 26290 26380
subst 26371 26373 26096 26384 26385
refl 26368
law 26387
subst 26370 26363 26096 26386 26388
+ 1 26365
= 26366 26390
refl 26364
law 26392
subst 26391 52 1 22821 26393
subst 26367 26368 26299 26389 26394
spec 22828 26291 22829
subst 26362 26364 26299 26395 26396
refl 26359
law 26398
subst 26361 26353 26299 26397 26399
+ 1 26356
= 26357 26401
= 26355 1
* 51 26291
+ 24872 26404
* 51 26295
+ 24872 26406
= 26407 1
+ 51 26404
+ 51 26406
= 26410 356
= 26406 1
* 51 26290
+ 55 26413
* 51 26294
+ 357 26415
= 26416 1
+ 1 26413
+ 5 26415
= 26419 8
= 26415 1
* 51 26086
+ 55 26422
* 51 3000
+ 357 26424
= 26425 1
+ 1 26422
+ 5 26424
= 26428 8
spec 56 26086 5305
refl 26427
law 26431
subst 26429 26422 26086 26430 26432
+ 1 26424
= 26425 26434
refl 26423
law 26436
subst 26435 55 1 23308 26437
subst 26426 26427 26290 26433 26438
spec 24192 1 24193
spec 24191 26086 26440
subst 26421 26423 26290 26439 26441
refl 26418
law 26443
subst 26420 26413 26290 26442 26444
+ 1 26415
= 26416 26446
refl 26414
law 26448
subst 26447 55 1 23308 26449
subst 26417 26418 26291 26445 26450
spec 24191 26290 26440
subst 26412 26414 26291 26451 26452
refl 26409
law 26454
subst 26411 26404 26291 26453 26455
+ 1 26406
= 26407 26457
refl 26405
law 26459
subst 26458 24872 51 24887 26460
subst 26408 26409 26292 26456 26461
spec 24894 26291 24895
subst 26403 26405 26292 26462 26463
refl 26354
law 26465
subst 26402 26352 26292 26464 26466
subst 26358 26359 26300 26400 26467
spec 22931 1 22932
spec 22930 26292 26469
subst 26298 26354 26300 26468 26470
subst 26298 26300 26101 26351 26471
* 356 26103
* 22927 26106
= 26474 22928
= 26106 1
* 356 356
* 22927 22927
= 26478 1
+ 356 26290
spec 24756 26290 25335
* 1 356
+ 24892 26482
* 51 22927
* 5 22927
+ 26484 26485
= 26486 1
+ 356 26482
+ 22927 26485
= 26489 24755
= 26485 1
+ 52 26086
+ 22759 3000
+ 1 3000
= 26493 26494
refl 26492
law 26496
subst 26495 52 1 22821 26497
spec 22828 1 22829
subst 26491 26492 26290 26498 26499
refl 26488
law 26501
subst 26490 26482 26290 26500 26502
+ 1 26485
= 26486 26504
= 26484 1
+ 24872 357
= 26507 1
+ 51 55
+ 51 357
= 26510 356
refl 26509
law 26512
subst 26511 55 1 23308 26513
+ 1 357
= 26507 26515
refl 24893
law 26517
subst 26516 24872 51 24887 26518
subst 26508 26509 356 26514 26519
spec 24894 1 24895
subst 26506 24893 356 26520 26521
refl 26483
law 26523
subst 26505 24892 356 26522 26524
subst 26487 26488 26480 26503 26525
spec 22930 356 26469
subst 26479 26483 26480 26526 26527
subst 26479 26480 26292 26481 26528
* 356 193
* 22927 6
= 26531 22928
refl 26530
law 26533
subst 26532 193 356 25358 26534
* 1 6
= 26106 26536
refl 26103
law 26538
subst 26537 193 356 25358 26539
subst 26476 26530 26477 26535 26540
subst 26476 26477 26292 26529 26541
refl 26473
law 26543
subst 26475 26103 26292 26542 26544
* 1 26106
= 26107 26546
refl 26104
law 26548
subst 26547 193 356 25358 26549
subst 26289 26473 26293 26545 26550
subst 26289 26293 26101 26472 26551
refl 26105
law 26553
subst 26288 26104 26101 26552 26554
subst 26110 26270 26111 26287 26555
subst 26110 26111 26102 26269 26556
subst 26109 26105 26102 26557 26554
+ 51 356
+ 51 26290
* 26559 26560
+ 51 22927
+ 51 26294
* 26562 26563
= 26564 1
+ 1 26299
+ 51 26566
+ 26560 26567
+ 5 26301
+ 51 26569
+ 26563 26570
= 26571 1
+ 26290 26567
+ 51 26573
+ 26294 26570
+ 51 26575
= 26576 356
= 26575 1
+ 26086 26567
+ 1 26579
+ 3000 26570
+ 5 26581
= 26582 8
= 26581 1
+ 26086 26566
+ 51 26585
+ 3000 26569
+ 51 26587
= 26588 356
= 26587 1
spec 26323 26299 26324
subst 26590 26317 26099 26328 26591
refl 26586
law 26593
subst 26589 26585 26099 26592 26594
spec 26159 26566 26166
subst 26584 26586 26127 26595 26596
refl 26580
law 26598
subst 26583 26579 26127 26597 26599
spec 26330 26567 26331
subst 26578 26580 26128 26600 26601
subst 26578 26128 26101 26129 26602
refl 26574
law 26604
subst 26577 26573 26101 26603 26605
+ 26563 1
+ 51 26329
= 26607 26608
spec 24757 26290 24758
spec 26609 26567 26610
subst 26572 26574 26102 26606 26611
* 51 26560
* 356 26560
+ 26613 26614
* 51 26563
* 22927 26563
+ 26616 26617
= 26618 1
+ 26560 26614
+ 26563 26617
= 26621 26607
= 26617 1
+ 1 26095
+ 26560 26624
+ 5 26112
+ 26563 26626
= 26627 1
+ 26290 26624
+ 51 26629
+ 26294 26626
+ 51 26631
= 26632 356
= 26631 1
+ 26086 26624
+ 1 26635
+ 3000 26626
+ 5 26637
= 26638 8
spec 26323 26095 26324
refl 26636
law 26641
subst 26639 26635 26299 26640 26642
spec 26330 26624 26331
subst 26634 26636 26566 26643 26644
refl 26630
law 26646
subst 26633 26629 26566 26645 26647
spec 26609 26624 26610
subst 26628 26630 26567 26648 26649
* 1 26560
+ 26613 26651
* 5 26563
+ 26616 26653
= 26654 1
+ 26560 26651
+ 26563 26653
= 26657 26607
= 26653 1
+ 52 26372
+ 22759 26374
= 26661 1
+ 1 26372
+ 5 26374
= 26664 8
refl 26663
law 26666
subst 26665 26372 26095 26381 26667
+ 1 26374
= 26661 26669
refl 26660
law 26671
subst 26670 52 1 22821 26672
subst 26662 26663 26624 26668 26673
spec 22828 26290 22829
subst 26659 26660 26624 26674 26675
refl 26656
law 26677
subst 26658 26651 26624 26676 26678
+ 1 26653
= 26654 26680
= 26616 1
+ 24872 26413
+ 24872 26415
= 26684 1
+ 51 26413
+ 51 26415
= 26687 356
refl 26686
law 26689
subst 26688 26413 26290 26442 26690
= 26684 26446
refl 26683
law 26693
subst 26692 24872 51 24887 26694
subst 26685 26686 26560 26691 26695
spec 24894 26290 24895
subst 26682 26683 26560 26696 26697
refl 26652
law 26699
subst 26681 26613 26560 26698 26700
subst 26655 26656 26625 26679 26701
spec 22930 26560 26469
subst 26623 26652 26625 26702 26703
subst 26623 26625 26567 26650 26704
refl 26620
law 26706
subst 26622 26614 26567 26705 26707
+ 1 26617
= 26618 26709
refl 26615
law 26711
subst 26710 26613 26560 26698 26712
subst 26619 26620 26568 26708 26713
* 26562 1
+ 55 22928
= 26715 26716
spec 22931 356 22932
spec 26717 26560 26718
subst 26565 26615 26568 26714 26719
subst 26565 26568 26102 26612 26720
* 193 1
s 26722
* 26559 26723
* 26562 26092
= 26725 26715
= 26092 1
+ 26290 51
+ 26294 51
= 26729 1
+ 51 26086
+ 1 26731
spec 24224 26086 24226
+ 26086 51
+ 1 26734
+ 3000 51
+ 5 26736
= 26737 8
= 26157 26494
spec 15 26086 5305
spec 26739 51 26740
refl 26735
law 26742
subst 26738 26734 26731 26741 26743
spec 26330 51 26331
subst 26730 26735 26732 26744 26745
subst 26730 26732 26560 26733 26746
s 26290
= 1 26729
+ 26290 0
s 26750
+ 26294 0
s 26752
= 26753 193
add0 26290
law 26755
refl 26751
law 26757
subst 26754 26750 26290 26756 26758
addS 26290 0
law 26760
subst 26730 26751 26748 26759 26761
refl 26728
law 26763
subst 26749 26728 26748 26762 26764
= 26092 193
= 26091 1
* 356 1
* 22927 5
= 26769 1
+ 55 26086
+ 357 3000
= 26772 26494
refl 26771
law 26774
subst 26773 55 1 23308 26775
spec 22930 1 26469
subst 26770 26771 26290 26776 26777
= 26091 64
refl 26722
law 26780
subst 26779 193 356 25358 26781
subst 26767 26768 26290 26778 26782
refl 26723
law 26784
subst 26766 26722 26290 26783 26785
subst 26727 26748 26728 26765 26786
subst 26727 26728 26560 26747 26787
refl 26724
law 26789
subst 26726 26723 26560 26788 26790
* 1 26092
= 26093 26792
s 193
= 20411 1
+ 356 51
+ 22927 51
= 26797 1
+ 51 25339
+ 51 25307
= 26800 356
refl 26799
law 26802
subst 26801 25339 356 25341 26803
spec 24756 51 25335
subst 26798 26799 26559 26804 26805
s 356
= 1 26797
+ 356 0
s 26809
+ 22927 0
s 26811
= 26812 193
add0 356
law 26814
refl 26810
law 26816
subst 26813 26809 356 26815 26817
addS 356 0
law 26819
subst 26798 26810 26807 26818 26820
refl 26796
law 26822
subst 26808 26796 26807 26821 26823
= 20411 193
refl 26794
law 26826
subst 26825 193 356 25358 26827
subst 26795 26807 26796 26824 26828
subst 26795 26796 26559 26806 26829
* 26794 26723
refl 26831
law 26832
subst 26793 26794 26559 26830 26833
subst 26094 26724 26561 26791 26834
subst 26094 26561 26102 26721 26835
subst 26094 26102 26105 26558 26836
subst 26089 193 5 26090 26837
mp 26082 26083 26838
intro 26839
mp 26079 5305 26840
intro 26841
gen 26842
mp 196 26073 26843
intro 26844
dne 26845
intro 26846
gen 26847
mp 3008 26071 26848
intro 26849
spec 198 1 5305
spec 17615 1 17616
mp 2921 26852 5305
subst 5316 1 0 5305 5573
mp 17613 26853 26854
intro 26855
mp 192 26851 26856
intro 26857
gen 26858
mp 2999 26850 26859
intro 26860
imp 316 89
all 26862
+ 3111 5
= 26864 17
imp 26865 89
all 26866
imp 26867 89
imp 26868 89
imp 340 26869
imp 26870 89
imp 26871 89
all 26872
imp 26873 89
* 193 5
spec 2985 26875 5305
spec 26874 17 26876
imp 348 89
all 26878
imp 26879 89
spec 26878 1 5305
= 26864 240
imp 26882 89
all 26883
imp 26884 89
imp 26885 89
imp 340 26886
imp 26887 89
imp 26888 348
* 3037 1
+ 26890 5
= 26891 545
imp 26892 89
all 26893
imp 26894 89
imp 26895 89
imp 19890 26896
imp 26897 89
imp 26898 19899
all 26899
= 309 623
imp 26901 89
all 26902
imp 26903 89
imp 26904 89
imp 298 26905
imp 26906 89
= 623 300
imp 26908 89
all 26909
imp 26910 89
imp 26911 89
imp 298 26912
imp 26913 89
imp 26907 26914
all 26915
all 26916
spec 2990 112 5305
spec 26917 17 26918
spec 26900 5 26919
spec 26889 1 26920
mp 316 26921 5305
mp 307 26881 26922
intro 26923
mp 26880 5305 26924
intro 26925
gen 26926
mp 26863 26877 26927
intro 26928
dne 26929
gen 26930
gen 26931
gen 26932
mp 2997 26861 26933
intro 26934
mp 298 5305 5305
intro 26936
intro 26937
mp 315 5305 26938
intro 26939
dne 26940
mp 298 5305 26941
mp 313 5305 5305
intro 26943
intro 26944
mp 315 5305 26945
intro 26946
dne 26947
spec 331 1 5305
+ 22176 17
= 26950 42
= 3111 328
spec 66 294 5305
spec 26952 1 26953
refl 309
law 26955
subst 26951 308 299 26954 26956
= 1 26950
subst 26958 309 127 5305 26956
subst 13364 309 300 26957 26959
mp 301 26949 26960
intro 26961
mp 333 5305 26962
intro 26963
gen 26964
mp 312 26948 26965
intro 26966
dne 26967
mp 304 26942 26968
intro 26969
intro 26970
gen 26971
gen 26972
gen 26973
gen 26974
mp 2991 26935 26975
intro 26976
= 279 168
imp 26978 89
all 26979
imp 26980 89
imp 26981 89
imp 278 26982
imp 26983 89
imp 26984 89
all 26985
imp 26986 89
imp 2984 26987
all 26988
= 7 168
imp 26990 89
all 26991
imp 26992 89
+ 3437 5
= 26994 0
imp 26995 89
all 26996
imp 26997 89
imp 26998 89
imp 26993 26999
imp 27000 89
imp 27001 89
all 27002
imp 27003 89
ind 2984
+ 58 0
= 27006 0
imp 27007 89
all 27008
imp 27009 89
imp 27010 89
imp 2912 27011
imp 27012 89
spec 27002 0 5305
mp 2912 5305 25276
* 193 0
+ 27016 0
= 27017 0
spec 27008 0 5305
* 6 0
+ 27020 0
= 27021 1
mul0 193
law 27023
add0 27016
law 27025
subst 27022 27016 0 27024 27026
mp 27018 27019 27027
intro 27028
mp 27010 27015 27029
intro 27030
mp 27013 27014 27031
intro 27032
mp 27004 27005 27033
+ 249 5
= 27035 261
imp 27036 89
all 27037
imp 27038 89
imp 27039 89
imp 24385 27040
imp 27041 89
imp 27042 89
all 27043
imp 27044 89
mp 2978 5305 5305
intro 27046
intro 27047
mp 2980 5305 27048
intro 27049
dne 27050
+ 18986 5
= 27052 238
imp 27053 89
all 27054
imp 27055 89
imp 27056 89
imp 1121 27057
imp 27058 89
imp 27059 89
all 27060
imp 27061 89
= 6 261
imp 27063 89
= 20109 238
imp 27065 89
all 27066
imp 27067 89
+ 249 168
= 27069 261
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
imp 27068 27074
imp 27075 89
spec 27060 6 5305
imp 25306 89
= 20114 5
imp 27079 89
all 27080
imp 27081 89
imp 27078 27082
imp 19370 27083
spec 210 6 5305
spec 27084 261 27085
mp 21457 27086 5305
mp 27064 27087 5305
mp 27068 5305 27088
+ 266 6
= 27090 168
spec 27071 1 5305
+ 246 168
= 27093 1
s 279
+ 246 17
s 27096
= 27097 193
refl 27095
law 27099
subst 27098 279 17 5305 27100
addS 266 5
law 27102
subst 27094 27095 168 27101 27103
mp 27091 27092 27104
intro 27105
mp 27073 27089 27106
intro 27107
mp 27076 27077 27108
intro 27109
mp 27062 5305 27110
intro 27111
+ 249 0
= 27113 261
imp 27114 89
all 27115
imp 27116 89
imp 27117 89
imp 19119 27118
imp 27119 89
spec 27060 0 5305
spec 2912 112 5305
mp 19119 5305 27122
* 261 193
+ 27124 0
= 27125 168
spec 27115 193 5305
* 238 6
+ 27128 0
= 27129 1
+ 266 261
+ 246 238
= 27132 1
+ 64 1
+ 64 168
= 27134 27135
= 1 238
= 1 168
refl 6
law 27139
subst 27138 6 261 5305 27140
refl 261
law 27142
subst 27137 261 6 27141 27143
+ 58 6
refl 27145
law 27146
subst 27136 6 261 27144 27147
subst 27133 27090 168 27104 27148
mulS 261 1
law 27150
add0 27124
law 27152
subst 27130 27124 27131 27151 27153
subst 27130 27131 168 27149 27154
mp 27126 27127 27155
intro 27156
mp 27117 27123 27157
intro 27158
mp 27120 27121 27159
intro 27160
mp 27062 5305 27161
intro 27162
mp 27064 27112 27163
intro 27164
dne 27165
mp 27062 5305 27166
intro 27167
gen 27168
mp 2977 27051 27169
intro 27170
dne 27171
intro 27172
mp 278 5305 5305
intro 27174
intro 27175
mp 2980 5305 27176
intro 27177
dne 27178
mp 278 27173 27179
mp 27045 5305 27180
intro 27181
gen 27182
mp 2983 5305 27183
intro 27184
dne 27185
intro 27186
gen 27187
mp 26989 27034 27188
gen 27189
mp 2986 26977 27190
intro 27191
= 8 261
imp 27193 89
all 27194
imp 27195 89
imp 27196 2960
imp 2921 27197
all 27198
imp 27199 2964
imp 27200 89
imp 27201 89
imp 2921 27202
imp 27203 89
imp 27204 89
all 27205
imp 27206 89
imp 2972 27207
all 27208
imp 216 89
all 27210
imp 27211 89
imp 27212 2960
imp 2921 27213
all 27214
imp 27215 200
imp 27216 89
imp 27217 89
imp 2921 27218
imp 27219 89
imp 27220 89
all 27221
imp 27222 89
ind 2972
= 59 168
imp 27225 89
all 27226
imp 27227 89
imp 27212 27228
imp 2921 27229
all 27230
imp 102 89
imp 27231 27232
imp 27233 89
imp 27234 89
imp 2912 27235
imp 27236 89
spec 27221 193 5305
= 356 0
imp 27239 89
all 27240
imp 27241 89
spec 181 0 5305
imp 108 2921
imp 2917 27244
all 27245
spec 125 51 5305
spec 27246 1 27247
spec 27245 0 27248
mp 2921 27249 5305
mp 27212 27250 5305
mp 27242 27243 27251
intro 27252
dne 27253
intro 27254
intro 27255
gen 27256
mp 27231 5305 27257
mp 102 27258 22066
intro 27259
mp 27234 27015 27260
intro 27261
mp 27237 27238 27262
intro 27263
mp 27223 27224 27264
= 8 238
imp 27266 89
all 27267
imp 27268 89
imp 27269 2960
imp 2921 27270
all 27271
imp 3200 89
imp 27272 27273
imp 27274 89
imp 27275 89
imp 2921 27276
imp 27277 89
imp 27278 89
all 27279
imp 27280 89
* 5 168
= 356 27282
imp 27283 89
all 27284
imp 27285 89
* 17 261
= 59 27287
imp 27288 89
all 27289
imp 27290 89
imp 27196 27291
imp 2921 27292
all 27293
= 113 27282
imp 27295 89
all 27296
imp 27297 89
imp 27298 89
imp 27294 27299
imp 27300 89
imp 27301 89
imp 27286 27302
imp 27303 89
spec 27279 26536 5305
= 356 168
imp 27306 89
all 27307
imp 27308 89
spec 2928 1 5305
spec 2927 6 27310
mp 2921 27311 5305
spec 2912 5 5305
mp 27309 27312 27313
mp 27286 5305 27314
imp 27138 89
= 70 112
imp 27317 89
all 27318
imp 27319 89
= 70 148
imp 27321 89
all 27322
imp 27323 89
imp 27320 27324
spec 2941 1 5305
spec 2940 5 27326
spec 27325 168 27327
imp 3024 3072
imp 2921 27329
spec 27330 1 5305
mp 2921 27331 5305
spec 2943 17 24591
spec 209 168 24589
mp 27196 27334 5305
mp 27316 27335 5305
mp 278 27333 27336
mp 2956 27332 27337
mp 2960 27328 27338
mp 27291 5305 27339
intro 27340
= 64 27282
spec 27289 5 5305
= 24710 27287
subst 5316 1 168 5305 5573
* 1 261
= 266 27346
spec 66 168 5305
spec 27347 5 27348
subst 27344 168 1 27345 27349
mp 27342 27343 27350
intro 27351
mp 27291 5305 27352
intro 27353
mp 27316 27341 27354
intro 27355
dne 27356
intro 27357
intro 27358
gen 27359
mp 27294 5305 27360
= 8 27282
imp 27362 89
all 27363
imp 27364 89
spec 21246 1 21247
spec 22241 26536 27366
mp 121 27367 5305
spec 2951 1 5305
spec 2950 6 27369
mp 27309 27370 27313
mp 27365 27368 27371
mp 27298 27361 27372
intro 27373
mp 27301 27315 27374
intro 27375
mp 27304 27305 27376
intro 27377
intro 27378
mp 121 5305 5305
intro 27380
intro 27381
mp 2965 5305 27382
intro 27383
dne 27384
mp 121 27379 27385
intro 27386
mp 2963 5305 5305
intro 27388
intro 27389
mp 2965 5305 27390
intro 27391
dne 27392
mp 2963 27387 27393
intro 27394
mp 2966 5305 5305
intro 27396
intro 27397
mp 2968 5305 27398
intro 27399
dne 27400
mp 2966 27395 27401
intro 27402
mp 2968 5305 21414
intro 27404
dne 27405
mp 2921 27403 27406
intro 27407
mp 2969 27408 5305
mp 27281 5305 27409
intro 27410
gen 27411
mp 2971 5305 27412
intro 27413
dne 27414
intro 27415
gen 27416
mp 27209 27265 27417
gen 27418
mp 2974 27192 27419
intro 27420
+ 22762 1
= 27422 69
imp 27423 89
all 27424
imp 27425 89
= 25 22762
imp 27427 89
all 27428
imp 27429 89
= 113 23579
imp 27431 89
all 27432
imp 27433 89
+ 23579 1
= 27435 5
imp 27436 89
all 27437
imp 27438 89
imp 27439 121
imp 27434 27440
spec 22242 22759 22243
spec 27441 59 27442
= 5 22759
imp 610 121
spec 110 5 5305
spec 27445 22759 27446
= 1 22762
refl 22759
law 27449
subst 27448 22759 5 22785 27450
mp 27444 27447 27451
mp 27430 27443 27452
= 27435 148
imp 27454 89
all 27455
imp 27456 89
imp 2921 27457
imp 24407 27458
= 147 23590
imp 27460 89
all 27461
imp 27462 89
imp 108 27463
imp 22292 27464
all 27465
= 10446 112
imp 27467 89
all 27468
imp 27469 89
+ 17711 1
= 27471 148
imp 27472 89
all 27473
imp 27474 89
imp 108 27475
imp 27470 27476
all 27477
all 27478
spec 157 5 5305
spec 27479 5 27480
spec 27466 51 27481
spec 27459 1 27482
mp 21449 27483 21451
mp 2921 27484 5305
mp 27426 27453 27485
intro 27486
gen 27487
gen 27488
mp 2952 27421 27489
intro 27490
+ 25309 1
= 27492 25307
imp 27493 89
all 27494
imp 27495 89
= 10461 18
imp 27497 89
all 27498
imp 27499 89
imp 27500 22239
all 27501
spec 166 5 5305
spec 27502 1 27503
spec 164 51 27504
= 169 25307
imp 27506 89
all 27507
imp 27508 89
= 27492 168
imp 27510 89
all 27511
imp 27512 89
+ 23741 1
= 27514 261
imp 27515 89
all 27516
imp 27517 89
= 27514 5
imp 27519 89
all 27520
imp 27521 89
imp 19370 27522
imp 27518 27523
+ 22939 1
= 27525 17
imp 27526 89
all 27527
imp 27528 89
= 27525 5
imp 27530 89
all 27531
imp 27532 89
imp 108 27533
imp 27529 27534
all 27535
spec 125 25307 5305
spec 27536 6 27537
spec 27524 25339 27538
= 25307 6
imp 25311 27522
spec 110 25307 5305
spec 27541 6 27542
subst 27138 6 22927 25328 27140
subst 25311 22927 6 27544 25308
mp 27540 27543 27545
mp 27513 27539 27546
= 7 25307
imp 27548 89
all 27549
imp 27550 89
= 372 168
imp 27552 89
all 27553
imp 27554 89
imp 186 19370
imp 27555 27556
spec 19383 193 19384
spec 27557 25339 27558
mp 173 27559 5305
= 193 25339
imp 25338 186
spec 110 193 5305
spec 27562 25339 27563
subst 25342 25339 356 25341 25356
subst 25338 356 25339 27565 25358
mp 27561 27564 27566
mp 27551 27560 27567
mp 27509 27547 27568
mp 27496 27505 27569
intro 27570
gen 27571
gen 27572
mp 2945 27491 27573
intro 27574
= 23250 3009
imp 27576 89
all 27577
imp 27578 89
* 112 64
= 27580 69
spec 27577 64 5305
* 127 17706
= 27583 1
* 2930 5
* 23590 17
= 27586 24710
refl 27585
law 27588
subst 27587 2930 17 5305 27589
= 1 27586
spec 24097 1 24098
spec 23625 5 27592
subst 27591 27585 27580 27593 27589
subst 27584 27585 69 27590 27594
mp 27581 27582 27595
intro 27596
mp 27579 5305 27597
intro 27598
gen 27599
mp 2933 5305 27600
intro 27601
dne 27602
intro 27603
gen 27604
gen 27605
gen 27606
mp 2942 27575 27607
intro 27608
+ 24872 1
= 27610 69
imp 27611 89
all 27612
imp 27613 89
= 356 24872
imp 27615 89
all 27616
imp 27617 89
= 27610 5
imp 27619 89
all 27620
imp 27621 89
imp 27622 2921
imp 27618 27623
spec 27246 24872 27247
spec 27624 59 27625
= 51 24872
= 51 1
imp 27628 2921
spec 110 51 5305
spec 27629 24872 27630
= 1 24872
refl 24872
law 27633
subst 27632 24872 51 24887 27634
mp 27627 27631 27635
mp 27618 27626 27636
= 27610 148
imp 27638 89
all 27639
imp 27640 89
imp 2921 27641
imp 3134 27642
= 22303 23590
imp 27644 89
all 27645
imp 27646 89
imp 108 27647
imp 3020 27648
all 27649
spec 22318 5 22319
spec 27650 51 27651
spec 27643 1 27652
mp 2917 27653 5305
mp 2921 27654 5305
mp 27614 27637 27655
intro 27656
intro 27657
gen 27658
gen 27659
mp 2929 27609 27660
intro 27661
imp 97 2912
spec 175 0 5305
spec 27663 1 27664
mp 97 27665 24367
gen 27666
mp 2913 27662 27667
intro 27668
= 51 435
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
imp 434 27674
imp 27675 89
= 51 300
imp 27677 89
all 27678
imp 27679 89
imp 27680 89
imp 298 27681
imp 27682 89
= 51 459
imp 27684 89
all 27685
imp 27686 89
imp 27687 89
imp 457 27688
imp 27689 89
imp 27683 27690
imp 2893 27691
all 27692
all 27693
imp 27676 89
imp 27694 27695
imp 27696 89
imp 27697 89
imp 27676 27698
imp 27699 89
imp 27700 89
all 27701
imp 27702 89
spec 2906 51 5305
s 24872
= 430 27705
imp 27706 89
all 27707
imp 27708 89
* 1 27705
+ 27710 51
= 51 27711
imp 27712 89
all 27713
imp 27714 89
imp 27715 89
imp 27709 27716
imp 27717 89
* 168 51
s 27719
= 7 27720
imp 27721 89
all 27722
imp 27723 89
* 1 27720
+ 27725 5
= 51 27726
imp 27727 89
all 27728
imp 27729 89
imp 27730 89
imp 27724 27731
imp 27732 89
* 451 51
s 27734
= 450 27735
imp 27736 89
all 27737
imp 27738 89
* 1 27735
+ 27740 448
= 51 27741
imp 27742 89
all 27743
imp 27744 89
imp 27745 89
imp 27739 27746
imp 27747 89
imp 27733 27748
imp 2893 27749
all 27750
all 27751
imp 27718 89
imp 27752 27753
imp 27754 89
imp 27755 89
imp 27718 27756
imp 27757 89
spec 27701 51 5305
+ 429 0
= 27760 27705
spec 27707 0 5305
= 27760 1
+ 51 51
= 1 27705
= 27705 1
= 1 27764
= 27764 1
+ 51 0
s 27769
= 27770 193
add0 51
law 27772
refl 27770
law 27774
subst 27771 27769 51 27773 27775
addS 51 0
law 27777
subst 27768 27770 429 27776 27778
refl 27764
law 27780
subst 27767 27764 429 27779 27781
= 27705 193
refl 27705
law 27784
subst 27783 24872 51 24887 27785
subst 27766 429 27764 27782 27786
subst 27765 27705 27764 27787 27785
+ 27764 0
add0 27764
law 27790
= 27760 25344
refl 27760
law 27793
subst 27792 429 27764 27782 27794
subst 27763 27789 27764 27791 27795
subst 27763 27764 27705 27788 27796
mp 27761 27762 27797
intro 27798
mp 27709 5305 27799
* 0 27705
+ 27801 51
= 51 27802
spec 27713 0 5305
= 1 27802
= 27802 1
+ 0 51
spec 3 51 5305
= 27802 25339
= 27801 1
* 0 27764
spec 49 27764 5305
= 27801 48
refl 27801
law 27814
subst 27813 27705 27764 27787 27815
subst 27810 27811 0 27812 27816
refl 27802
law 27818
subst 27809 27801 0 27817 27819
subst 27806 27807 51 27808 27820
subst 27805 27802 51 27821 27819
mp 27803 27804 27822
intro 27823
mp 27715 27800 27824
intro 27825
mp 27718 5305 27826
mp 27752 5305 21513
mp 27718 27828 27826
intro 27829
mp 27755 27827 27830
intro 27831
mp 27758 27759 27832
intro 27833
mp 27703 27704 27834
intro 27835
mp 2908 27669 27836
intro 27837
imp 204 89
spec 236 1 5305
spec 235 5 27840
mp 27839 27841 5305
mp 186 5305 27842
intro 27843
dne 27844
intro 27845
gen 27846
gen 27847
mp 2889 27838 27848
intro 27849
spec 19668 0 19721
mp 384 27851 5305
mp 371 27852 5305
intro 27853
mp 2867 5305 5305
intro 27855
intro 27856
mp 2869 5305 27857
intro 27858
dne 27859
mp 2867 27854 27860
intro 27861
mp 2869 5305 19728
intro 27863
dne 27864
mp 384 27862 27865
intro 27866
mp 2870 5305 5305
intro 27868
intro 27869
mp 2872 5305 27870
intro 27871
dne 27872
mp 2870 27867 27873
intro 27874
mp 371 5305 5305
intro 27876
intro 27877
mp 2872 5305 27878
intro 27879
dne 27880
mp 371 27875 27881
intro 27882
mp 2873 27883 5305
mp 612 5305 27884
intro 27885
gen 27886
mp 2875 5305 27887
intro 27888
dne 27889
mp 3671 5305 27890
intro 27891
gen 27892
mp 2878 5305 27893
intro 27894
dne 27895
intro 27896
gen 27897
gen 27898
gen 27899
gen 27900
gen 27901
mp 2885 27850 27902
intro 27903
imp 14339 89
imp 14509 5887
imp 27906 89
imp 27907 89
imp 14412 27908
imp 27909 89
imp 27910 89
all 27911
imp 27912 89
imp 27913 89
all 27914
imp 27915 89
= 169 19543
imp 27917 89
all 27918
imp 27919 89
+ 19548 17
= 127 27921
imp 27922 89
all 27923
imp 27924 89
imp 27925 89
imp 27920 27926
imp 27927 89
= 779 19435
imp 27929 89
all 27930
imp 27931 89
+ 19440 18
= 127 27933
imp 27934 89
all 27935
imp 27936 89
imp 27937 89
imp 27932 27938
imp 27939 89
imp 27940 89
imp 14509 27941
imp 27942 89
imp 27943 89
imp 27928 27944
imp 27945 89
imp 27946 89
all 27947
imp 27948 89
imp 27949 89
all 27950
= 239 238
imp 27952 89
all 27953
imp 27954 89
spec 2398 112 5305
spec 92 261 5305
mp 27955 27956 27957
imp 15097 7415
imp 27959 89
imp 27960 89
imp 15011 27961
imp 27962 89
imp 27963 89
all 27964
imp 27965 89
imp 27966 89
all 27967
imp 27968 89
imp 15280 8926
imp 27970 89
imp 27971 89
imp 15194 27972
imp 27973 89
imp 27974 89
all 27975
imp 27976 89
imp 27977 89
all 27978
imp 27979 89
imp 3574 15000
imp 27981 89
imp 27982 89
imp 371 27983
imp 27984 89
imp 27985 89
all 27986
imp 27987 89
imp 27988 89
all 27989
imp 27990 89
= 240 25
imp 27992 89
imp 15097 27993
imp 27994 89
imp 27995 89
imp 27991 27996
imp 27997 89
imp 27998 89
all 27999
imp 28000 89
spec 27978 5 5305
spec 27999 1 5305
= 240 364
imp 28004 89
all 28005
imp 28006 89
imp 28007 89
imp 362 28008
imp 28009 89
= 240 1501
imp 28011 89
all 28012
imp 28013 89
imp 28014 89
imp 1499 28015
imp 28016 89
= 414 788
imp 28018 89
all 28019
imp 28020 89
imp 28021 89
imp 786 28022
imp 28023 89
imp 28024 89
imp 14198 28025
imp 28026 89
imp 28027 89
imp 20552 28028
imp 28029 89
imp 28030 89
all 28031
imp 28032 89
imp 28033 89
all 28034
imp 28035 89
imp 1512 28036
all 28037
imp 28038 89
imp 28017 28039
imp 28040 89
imp 28041 89
imp 28010 28042
imp 28043 89
imp 28044 89
all 28045
imp 28046 89
spec 14410 112 5305
= 356 19670
imp 28049 89
all 28050
imp 28051 89
+ 19675 0
= 127 28053
imp 28054 89
all 28055
imp 28056 89
imp 28057 89
imp 28052 28058
imp 28059 89
= 779 20120
imp 28061 89
all 28062
imp 28063 89
+ 20125 18
= 623 28065
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
imp 28064 28070
imp 28071 89
imp 28072 89
imp 2508 28073
imp 28074 89
imp 28075 89
imp 20541 28076
imp 28077 89
imp 28078 89
all 28079
imp 28080 89
imp 28081 89
all 28082
imp 28083 89
imp 1315 28084
all 28085
imp 28086 89
imp 27928 28087
imp 28088 89
imp 28089 89
imp 28060 28090
imp 28091 89
spec 28045 17 5305
mp 28060 5305 5305
mp 27928 5305 5305
* 780 623
s 28096
= 779 28097
imp 28098 89
all 28099
imp 28100 89
* 1 28097
+ 28102 18
= 414 28103
imp 28104 89
all 28105
imp 28106 89
imp 28107 89
imp 28101 28108
imp 28109 89
imp 28110 89
imp 14198 28111
imp 28112 89
imp 28113 89
imp 20774 28114
imp 28115 89
imp 28116 89
all 28117
imp 28118 89
imp 28119 89
all 28120
imp 28121 89
imp 4343 28122
spec 28123 1 5305
imp 19366 186
imp 541 28125
spec 24362 545 24363
spec 28126 546 28127
mp 1315 28128 5305
mp 19358 28129 19388
mp 4499 28124 28130
intro 28131
gen 28132
mp 28086 28095 28133
intro 28134
mp 28089 28094 28135
intro 28136
mp 28092 28093 28137
intro 28138
mp 28047 28048 28139
intro 28140
mp 14412 5305 28141
mp 14509 5305 5305
= 7426 19464
imp 28144 89
all 28145
imp 28146 89
+ 19469 545
= 240 28148
imp 28149 89
all 28150
imp 28151 89
imp 28152 89
imp 28147 28153
imp 28154 89
imp 19489 13364
imp 28155 28156
* 7427 240
s 28158
= 169 28159
imp 28160 89
all 28161
imp 28162 89
* 1 28159
+ 28164 17
= 545 28165
imp 28166 89
all 28167
imp 28168 89
imp 28169 89
imp 28163 28170
imp 28171 89
= 7 28159
imp 28173 89
all 28174
imp 28175 89
+ 28164 5
= 545 28177
imp 28178 89
all 28179
imp 28180 89
imp 28181 89
imp 28176 28182
imp 28183 89
imp 28184 104
imp 28172 28185
all 28186
spec 20545 241 20566
spec 28187 127 28188
spec 28157 8 28189
mp 19448 28190 5305
mp 27940 28191 5305
mp 5886 28143 28192
intro 28193
mp 27907 28142 28194
intro 28195
mp 27910 28003 28196
intro 28197
mp 28001 28002 28198
intro 28199
intro 28200
mp 27940 5305 5305
intro 28202
intro 28203
mp 27942 5305 28204
intro 28205
dne 28206
mp 27940 28201 28207
intro 28208
intro 28143
intro 28210
mp 27942 5305 28211
intro 28212
dne 28213
mp 14509 28209 28214
intro 28215
mp 27943 5305 5305
intro 28217
intro 28218
mp 27945 5305 28219
intro 28220
dne 28221
mp 27943 28216 28222
intro 28223
intro 28095
intro 28225
mp 27945 5305 28226
intro 28227
dne 28228
mp 27928 28224 28229
intro 28230
mp 27946 28231 5305
mp 27980 5305 28232
intro 28233
gen 28234
mp 27948 5305 28235
intro 28236
dne 28237
mp 27969 5305 28238
intro 28239
gen 28240
mp 27951 27958 28241
intro 28242
dne 28243
intro 28244
mp 2399 5305 5305
intro 28246
intro 28247
mp 2401 5305 28248
intro 28249
dne 28250
mp 2399 28245 28251
intro 28252
mp 2401 5305 19593
intro 28254
dne 28255
mp 1117 28253 28256
intro 28257
mp 2402 5305 5305
intro 28259
intro 28260
mp 2404 5305 28261
intro 28262
dne 28263
mp 2402 28258 28264
intro 28265
mp 2404 5305 27878
intro 28267
dne 28268
mp 371 28266 28269
intro 28270
mp 2405 28271 5305
mp 27916 5305 28272
intro 28273
gen 28274
mp 2407 5305 28275
intro 28276
dne 28277
mp 27905 5305 28278
intro 28279
gen 28280
mp 2410 5305 28281
intro 28282
dne 28283
intro 28284
gen 28285
gen 28286
gen 28287
gen 28288
gen 28289
gen 28290
mp 2721 27904 28291
intro 28292
= 4184 623
imp 28294 89
all 28295
imp 28296 89
imp 28297 191
= 944 637
imp 28299 89
all 28300
imp 28301 89
= 949 411
imp 4218 1012
imp 28304 89
imp 28305 89
imp 28303 28306
imp 28307 89
imp 28308 89
all 28309
imp 28310 89
imp 28311 89
all 28312
imp 28313 89
imp 28314 89
all 28315
imp 28316 89
imp 28317 89
all 28318
imp 28319 89
imp 28302 28320
imp 28321 89
imp 28298 28322
imp 28323 89
imp 28324 736
imp 28325 89
imp 28326 89
imp 8887 28327
imp 28328 89
imp 28329 89
all 28330
imp 28331 89
imp 28332 89
all 28333
imp 28334 89
imp 28335 5429
imp 28336 89
imp 28337 89
all 28338
imp 28339 89
imp 28340 89
all 28341
imp 28342 89
imp 28343 796
imp 28344 89
imp 28345 89
imp 336 28346
imp 28347 89
imp 28348 89
all 28349
imp 28350 89
imp 28351 89
all 28352
imp 28353 89
imp 1512 28354
all 28355
imp 28356 89
imp 4369 28357
imp 28358 89
imp 28359 89
imp 371 28360
imp 28361 89
imp 28362 89
all 28363
imp 28364 89
imp 28365 89
all 28366
imp 28367 89
imp 16340 766
imp 28369 89
imp 28370 89
imp 16325 28371
imp 28372 89
imp 28373 89
all 28374
imp 28375 89
imp 28376 89
all 28377
imp 28378 89
imp 28379 14329
imp 28380 89
imp 28381 89
imp 28368 28382
imp 28383 89
imp 28384 89
all 28385
imp 28386 89
imp 28387 89
all 28388
imp 28389 89
= 1514 623
imp 28391 89
all 28392
imp 28393 89
imp 28394 191
= 944 501
imp 28396 89
all 28397
imp 28398 89
= 949 871
imp 1559 1012
imp 28401 89
imp 28402 89
imp 28400 28403
imp 28404 89
imp 28405 89
all 28406
imp 28407 89
imp 28408 89
all 28409
imp 28410 89
imp 28411 89
all 28412
imp 28413 89
imp 28414 89
all 28415
imp 28416 89
imp 28399 28417
imp 28418 89
imp 28395 28419
imp 28420 89
imp 28421 736
imp 28422 89
imp 28423 89
imp 9502 28424
imp 28425 89
imp 28426 89
all 28427
imp 28428 89
imp 28429 89
all 28430
imp 28431 89
imp 28432 5482
imp 28433 89
imp 28434 89
all 28435
imp 28436 89
imp 28437 89
all 28438
imp 28439 89
imp 28440 796
imp 28441 89
imp 28442 89
imp 336 28443
imp 28444 89
imp 28445 89
all 28446
imp 28447 89
imp 28448 89
all 28449
imp 28450 89
imp 5613 28451
all 28452
imp 28453 89
imp 3608 28454
imp 28455 89
imp 28456 89
imp 371 28457
imp 28458 89
imp 28459 89
all 28460
imp 28461 89
imp 28462 89
all 28463
imp 28464 89
imp 28465 12650
imp 28466 89
imp 28467 89
all 28468
imp 28469 89
imp 28470 89
all 28471
imp 28472 89
imp 12647 27941
imp 28474 89
imp 28475 89
imp 27928 28476
imp 28477 89
imp 28478 89
all 28479
imp 28480 89
imp 28481 89
all 28482
spec 1915 112 5305
mp 27955 28484 27957
= 5332 623
imp 28486 89
all 28487
imp 28488 89
imp 28489 191
= 944 755
imp 28491 89
all 28492
imp 28493 89
= 949 676
imp 5377 1012
imp 28496 89
imp 28497 89
imp 28495 28498
imp 28499 89
imp 28500 89
all 28501
imp 28502 89
imp 28503 89
all 28504
imp 28505 89
imp 28506 89
all 28507
imp 28508 89
imp 28509 89
all 28510
imp 28511 89
imp 28494 28512
imp 28513 89
imp 28490 28514
imp 28515 89
imp 28516 736
imp 28517 89
imp 28518 89
imp 9763 28519
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
imp 28524 89
all 28525
imp 28526 89
imp 28527 16141
imp 28528 89
imp 28529 89
all 28530
imp 28531 89
imp 28532 89
all 28533
imp 28534 89
imp 28535 796
imp 28536 89
imp 28537 89
imp 336 28538
imp 28539 89
imp 28540 89
all 28541
imp 28542 89
imp 28543 89
all 28544
imp 28545 89
imp 410 28546
all 28547
imp 28548 89
imp 3721 28549
imp 28550 89
imp 28551 89
imp 371 28552
imp 28553 89
imp 28554 89
all 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
imp 12797 7415
imp 28561 89
imp 28562 89
imp 28560 28563
imp 28564 89
imp 28565 89
all 28566
imp 28567 89
imp 28568 89
all 28569
imp 28570 89
imp 1140 9103
all 28572
imp 28573 89
imp 3851 28574
imp 28575 89
imp 28576 89
imp 371 28577
imp 28578 89
imp 28579 89
all 28580
imp 28581 89
imp 28582 89
all 28583
imp 28584 89
imp 13663 8926
imp 28586 89
imp 28587 89
imp 28585 28588
imp 28589 89
imp 28590 89
all 28591
imp 28592 89
imp 28593 89
all 28594
imp 28595 89
imp 3574 28549
imp 28597 89
imp 28598 89
imp 371 28599
imp 28600 89
imp 28601 89
all 28602
imp 28603 89
imp 28604 89
all 28605
imp 28606 89
imp 12797 27993
imp 28608 89
imp 28609 89
imp 28607 28610
imp 28611 89
imp 28612 89
all 28613
imp 28614 89
spec 28594 5 5305
spec 28613 1 5305
imp 28343 28025
imp 28618 89
imp 28619 89
imp 20552 28620
imp 28621 89
imp 28622 89
all 28623
imp 28624 89
imp 28625 89
all 28626
imp 28627 89
imp 1512 28628
all 28629
imp 28630 89
imp 28017 28631
imp 28632 89
imp 28633 89
imp 28010 28634
imp 28635 89
imp 28636 89
all 28637
imp 28638 89
spec 28463 112 5305
imp 2083 28073
imp 28641 89
imp 28642 89
imp 20541 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
imp 28648 89
all 28649
imp 28650 89
imp 1315 28651
all 28652
imp 28653 89
imp 27928 28654
imp 28655 89
imp 28656 89
imp 28060 28657
imp 28658 89
spec 28637 17 5305
imp 28343 28111
imp 28661 89
imp 28662 89
imp 20774 28663
imp 28664 89
imp 28665 89
all 28666
imp 28667 89
imp 28668 89
all 28669
imp 28670 89
imp 4343 28671
spec 28672 1 5305
mp 4499 28673 28130
intro 28674
gen 28675
mp 28653 28095 28676
intro 28677
mp 28656 28094 28678
intro 28679
mp 28659 28660 28680
intro 28681
mp 28639 28640 28682
intro 28683
mp 28465 5305 28684
mp 5886 13830 28192
intro 28686
mp 12649 28685 28687
intro 28688
mp 28467 28617 28689
intro 28690
mp 28615 28616 28691
intro 28692
intro 28693
mp 28474 5305 28204
intro 28695
dne 28696
mp 27940 28694 28697
intro 28698
mp 28474 5305 13832
intro 28700
dne 28701
mp 12647 28699 28702
intro 28703
mp 28475 5305 5305
intro 28705
intro 28706
mp 28477 5305 28707
intro 28708
dne 28709
mp 28475 28704 28710
intro 28711
mp 28477 5305 28226
intro 28713
dne 28714
mp 27928 28712 28715
intro 28716
mp 28478 28717 5305
mp 28596 5305 28718
intro 28719
gen 28720
mp 28480 5305 28721
intro 28722
dne 28723
mp 28571 5305 28724
intro 28725
gen 28726
mp 28483 28485 28727
intro 28728
dne 28729
intro 28730
mp 1916 5305 5305
intro 28732
intro 28733
mp 1918 5305 28734
intro 28735
dne 28736
mp 1916 28731 28737
intro 28738
mp 1918 5305 19593
intro 28740
dne 28741
mp 1117 28739 28742
intro 28743
mp 1919 5305 5305
intro 28745
intro 28746
mp 1921 5305 28747
intro 28748
dne 28749
mp 1919 28744 28750
intro 28751
mp 1921 5305 27878
intro 28753
dne 28754
mp 371 28752 28755
intro 28756
mp 1922 28757 5305
mp 28473 5305 28758
intro 28759
gen 28760
mp 1924 5305 28761
intro 28762
dne 28763
mp 28390 5305 28764
intro 28765
gen 28766
mp 1927 5305 28767
intro 28768
dne 28769
intro 28770
gen 28771
gen 28772
gen 28773
gen 28774
gen 28775
gen 28776
mp 2316 28293 28777
intro 28778
imp 7942 5112
all 28780
imp 28781 89
imp 7938 28782
imp 28783 89
imp 28784 89
imp 371 28785
imp 28786 89
imp 28787 89
all 28788
imp 28789 89
imp 28790 89
all 28791
imp 28792 89
imp 28793 796
imp 28794 89
imp 28795 89
imp 336 28796
imp 28797 89
imp 28798 89
all 28799
imp 28800 89
imp 28801 89
all 28802
imp 28803 89
imp 1512 28804
all 28805
imp 28806 89
imp 4369 28807
imp 28808 89
imp 28809 89
imp 371 28810
imp 28811 89
imp 28812 89
all 28813
imp 28814 89
imp 28815 89
all 28816
imp 28817 89
imp 5613 12701
all 28819
imp 28820 89
imp 17587 28821
imp 28822 89
imp 28823 89
imp 371 28824
imp 28825 89
imp 28826 89
all 28827
imp 28828 89
imp 28829 89
all 28830
imp 28831 89
imp 28832 14329
imp 28833 89
imp 28834 89
imp 28818 28835
imp 28836 89
imp 28837 89
all 28838
imp 28839 89
imp 28840 89
all 28841
imp 28842 89
imp 5613 7487
all 28844
imp 28845 89
imp 3608 28846
imp 28847 89
imp 28848 89
imp 371 28849
imp 28850 89
imp 28851 89
all 28852
imp 28853 89
imp 28854 89
all 28855
imp 28856 89
imp 405 12599
imp 28858 89
imp 28859 89
imp 371 28860
imp 28861 89
imp 28862 89
all 28863
imp 28864 89
imp 28865 89
all 28866
imp 28867 89
imp 28868 5887
imp 28869 89
imp 28870 89
imp 28857 28871
imp 28872 89
imp 28873 89
all 28874
imp 28875 89
imp 28876 89
all 28877
imp 28878 89
imp 28868 27941
imp 28880 89
imp 28881 89
imp 27928 28882
imp 28883 89
imp 28884 89
all 28885
imp 28886 89
imp 28887 89
all 28888
spec 1286 112 5305
mp 27955 28890 27957
imp 410 7542
all 28892
imp 28893 89
imp 3721 28894
imp 28895 89
imp 28896 89
imp 371 28897
imp 28898 89
imp 28899 89
all 28900
imp 28901 89
imp 28902 89
all 28903
imp 28904 89
imp 13410 7415
imp 28906 89
imp 28907 89
imp 28905 28908
imp 28909 89
imp 28910 89
all 28911
imp 28912 89
imp 28913 89
all 28914
imp 28915 89
imp 7413 8926
imp 28917 89
imp 28918 89
imp 7291 28919
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
imp 28924 89
all 28925
imp 28926 89
imp 3574 28894
imp 28928 89
imp 28929 89
imp 371 28930
imp 28931 89
imp 28932 89
all 28933
imp 28934 89
imp 28935 89
all 28936
imp 28937 89
imp 13410 27993
imp 28939 89
imp 28940 89
imp 28938 28941
imp 28942 89
imp 28943 89
all 28944
imp 28945 89
spec 28925 5 5305
spec 28944 1 5305
imp 28793 28025
imp 28949 89
imp 28950 89
imp 20552 28951
imp 28952 89
imp 28953 89
all 28954
imp 28955 89
imp 28956 89
all 28957
imp 28958 89
imp 1512 28959
all 28960
imp 28961 89
imp 28017 28962
imp 28963 89
imp 28964 89
imp 28010 28965
imp 28966 89
imp 28967 89
all 28968
imp 28969 89
spec 28855 112 5305
imp 1468 28073
imp 28972 89
imp 28973 89
imp 20541 28974
imp 28975 89
imp 28976 89
all 28977
imp 28978 89
imp 28979 89
all 28980
imp 28981 89
imp 1315 28982
all 28983
imp 28984 89
imp 27928 28985
imp 28986 89
imp 28987 89
imp 28060 28988
imp 28989 89
spec 28968 17 5305
imp 28793 28111
imp 28992 89
imp 28993 89
imp 20774 28994
imp 28995 89
imp 28996 89
all 28997
imp 28998 89
imp 28999 89
all 29000
imp 29001 89
imp 4343 29002
spec 29003 1 5305
mp 4499 29004 28130
intro 29005
gen 29006
mp 28984 28095 29007
intro 29008
mp 28987 28094 29009
intro 29010
mp 28990 28991 29011
intro 29012
mp 28970 28971 29013
intro 29014
mp 28857 5305 29015
mp 28868 5305 5305
mp 5886 29017 28192
intro 29018
mp 28870 29016 29019
intro 29020
mp 28873 28948 29021
intro 29022
mp 28946 28947 29023
intro 29024
intro 29025
mp 28880 5305 28204
intro 29027
dne 29028
mp 27940 29026 29029
intro 29030
intro 29017
intro 29032
mp 28880 5305 29033
intro 29034
dne 29035
mp 28868 29031 29036
intro 29037
mp 28881 5305 5305
intro 29039
intro 29040
mp 28883 5305 29041
intro 29042
dne 29043
mp 28881 29038 29044
intro 29045
mp 28883 5305 28226
intro 29047
dne 29048
mp 27928 29046 29049
intro 29050
mp 28884 29051 5305
mp 28927 5305 29052
intro 29053
gen 29054
mp 28886 5305 29055
intro 29056
dne 29057
mp 28916 5305 29058
intro 29059
gen 29060
mp 28889 28891 29061
intro 29062
dne 29063
intro 29064
mp 1287 5305 5305
intro 29066
intro 29067
mp 1289 5305 29068
intro 29069
dne 29070
mp 1287 29065 29071
intro 29072
mp 1289 5305 19593
intro 29074
dne 29075
mp 1117 29073 29076
intro 29077
mp 1290 5305 5305
intro 29079
intro 29080
mp 1292 5305 29081
intro 29082
dne 29083
mp 1290 29078 29084
intro 29085
mp 1292 5305 27878
intro 29087
dne 29088
mp 371 29086 29089
intro 29090
mp 1293 29091 5305
mp 28879 5305 29092
intro 29093
gen 29094
mp 1295 5305 29095
intro 29096
dne 29097
mp 28843 5305 29098
intro 29099
gen 29100
mp 1298 5305 29101
intro 29102
dne 29103
intro 29104
gen 29105
gen 29106
gen 29107
gen 29108
gen 29109
gen 29110
mp 1727 28779 29111
intro 29112
mp 1083 5305 5305
intro 29114
intro 29115
mp 1085 5305 29116
intro 29117
dne 29118
mp 1083 27854 29119
intro 29120
mp 1085 5305 19728
intro 29122
dne 29123
mp 384 29121 29124
intro 29125
mp 1086 5305 5305
intro 29127
intro 29128
mp 1088 5305 29129
intro 29130
dne 29131
mp 1086 29126 29132
intro 29133
mp 1088 5305 27878
intro 29135
dne 29136
mp 371 29134 29137
intro 29138
mp 1089 29139 5305
mp 612 5305 29140
intro 29141
gen 29142
mp 1091 5305 29143
intro 29144
dne 29145
mp 3671 5305 29146
intro 29147
gen 29148
mp 1094 5305 29149
intro 29150
dne 29151
intro 29152
gen 29153
gen 29154
gen 29155
gen 29156
gen 29157
mp 1101 29113 29158
intro 29159
mp 834 5305 5305
intro 29161
intro 29162
mp 836 5305 29163
intro 29164
dne 29165
mp 834 27854 29166
intro 29167
mp 836 5305 19728
intro 29169
dne 29170
mp 384 29168 29171
intro 29172
mp 837 5305 5305
intro 29174
intro 29175
mp 839 5305 29176
intro 29177
dne 29178
mp 837 29173 29179
intro 29180
mp 839 5305 27878
intro 29182
dne 29183
mp 371 29181 29184
intro 29185
mp 840 29186 5305
mp 612 5305 29187
intro 29188
gen 29189
mp 842 5305 29190
intro 29191
dne 29192
mp 3671 5305 29193
intro 29194
gen 29195
mp 845 5305 29196
intro 29197
dne 29198
intro 29199
gen 29200
gen 29201
gen 29202
gen 29203
gen 29204
mp 852 29160 29205
intro 29206
+ 3111 17
= 29208 240
imp 29209 89
all 29210
imp 29211 89
imp 29212 89
imp 327 29213
imp 29214 89
+ 22344 112
= 29216 545
imp 29217 89
all 29218
imp 29219 89
imp 29220 89
imp 22157 29221
imp 29222 89
= 7 21557
imp 29224 89
all 29225
imp 29226 89
+ 22344 5
= 29228 545
imp 29229 89
all 29230
imp 29231 89
imp 29232 89
imp 29227 29233
imp 29234 89
imp 29235 610
imp 29223 29236
+ 22356 17
= 29238 623
imp 29239 89
all 29240
imp 29241 89
imp 29242 89
imp 21596 29243
imp 29244 89
= 7 21592
imp 29246 89
all 29247
imp 29248 89
+ 22356 5
= 29250 623
imp 29251 89
all 29252
imp 29253 89
imp 29254 89
imp 29249 29255
imp 29256 89
imp 29257 104
imp 29245 29258
all 29259
= 267 414
imp 29261 89
all 29262
imp 29263 89
imp 29264 89
imp 265 29265
imp 29266 89
= 279 414
imp 29268 89
all 29269
imp 29270 89
imp 29271 89
imp 278 29272
imp 29273 89
imp 29274 104
imp 29267 29275
all 29276
all 29277
spec 291 127 5305
spec 29278 293 29279
spec 29260 5 29280
spec 29237 1 29281
+ 21562 5
= 545 29283
imp 29284 89
all 29285
imp 29286 89
imp 29287 89
imp 29227 29288
imp 29289 89
imp 29290 29235
+ 22378 5
= 29292 623
imp 29293 89
all 29294
imp 29295 89
imp 29296 89
imp 3158 29297
imp 29298 89
imp 3167 29299
all 29300
= 414 300
imp 29302 89
all 29303
imp 29304 89
imp 29305 89
imp 298 29306
imp 29307 89
= 309 414
imp 29309 89
all 29310
imp 29311 89
imp 29312 89
imp 298 29313
imp 29314 89
imp 29308 29315
all 29316
all 29317
spec 320 127 5305
spec 29318 112 29319
spec 29301 17 29320
spec 29291 5 29321
mp 336 29322 5305
mp 29215 29282 29323
spec 29291 1 29321
mp 348 29325 5305
mp 26888 29324 29326
intro 29327
intro 29328
gen 29329
gen 29330
gen 29331
gen 29332
gen 29333
mp 355 29207 29334
intro 29335
mp 306 5305 26938
intro 29337
dne 29338
mp 298 5305 29339
spec 29210 1 5305
= 26950 1
subst 29342 300 127 22096 26957
mp 310 29341 29343
intro 29344
mp 29212 5305 29345
intro 29346
gen 29347
mp 303 22089 29348
intro 29349
dne 29350
mp 313 29340 29351
intro 29352
intro 29353
gen 29354
gen 29355
gen 29356
gen 29357
mp 321 29336 29358
intro 29359
imp 251 89
all 29361
= 247 27096
= 10438 10525
imp 29364 15766
spec 18725 17 18726
spec 29365 246 29366
+ 18998 127
= 29368 1
+ 18986 112
+ 18998 112
= 29370 29371
imp 2956 610
imp 121 29373
spec 214 5 5305
spec 29374 1 29375
= 372 241
imp 29377 89
all 29378
imp 29379 89
= 239 546
imp 29381 89
all 29382
imp 29383 89
+ 3410 112
= 29385 545
+ 18986 127
= 29387 545
imp 29388 204
imp 29386 29389
imp 29384 29390
= 471 624
imp 29392 89
all 29393
imp 29394 89
+ 547 127
= 29396 623
* 546 1
+ 29398 240
= 29399 623
imp 29400 204
imp 29397 29401
imp 29395 29402
all 29403
= 7426 2610
imp 29405 89
all 29406
imp 29407 89
+ 1494 240
= 29409 414
* 624 1
+ 29411 17
= 29412 414
imp 29413 204
imp 29410 29414
imp 29408 29415
all 29416
all 29417
= 239 390
imp 29419 89
all 29420
imp 29421 89
+ 3594 112
= 29423 389
* 2610 1
+ 29425 17
= 29426 389
imp 29427 204
imp 29424 29428
imp 29422 29429
all 29430
all 29431
all 29432
= 247 406
= 250 406
imp 29435 204
imp 29434 29436
imp 245 29437
all 29438
all 29439
all 29440
all 29441
spec 259 240 5305
spec 29442 127 29443
spec 29433 17 29444
spec 29418 112 29445
spec 29404 1 29446
spec 29391 5 29447
mp 29380 29448 5305
mp 251 29449 5305
mp 248 29450 5305
mp 108 29376 29451
= 471 546
imp 29453 89
all 29454
imp 29455 89
= 29368 545
= 29370 545
imp 29458 2956
imp 29457 29459
imp 29456 29460
= 7426 624
imp 29462 89
all 29463
imp 29464 89
+ 547 240
= 29466 623
+ 29398 127
= 29468 623
imp 29469 204
imp 29467 29470
imp 29465 29471
all 29472
= 625 2610
imp 29474 89
all 29475
imp 29476 89
+ 1494 545
= 29478 414
imp 29479 29414
imp 29477 29480
all 29481
all 29482
spec 29433 112 29444
spec 29483 17 29484
spec 29473 5 29485
spec 29461 1 29486
mp 245 29487 5305
mp 248 29488 5305
mp 251 29489 5305
mp 204 29452 29490
subst 4979 5 1 29491 5313
subst 5316 1 5 29492 5573
refl 27096
law 29494
subst 29372 5 1 29493 29495
= 1 29385
refl 250
law 29498
subst 29497 250 240 5305 29499
subst 15768 250 27096 29496 29500
subst 29369 240 27096 29501 5305
mp 29363 29367 29502
mp 14997 5305 29503
intro 29504
gen 29505
mp 29362 5305 29506
intro 29507
dne 29508
mp 37 5305 29509
intro 29510
gen 29511
mp 270 5305 29512
intro 29513
dne 29514
intro 29515
mp 283 5305 5305
intro 29517
intro 29518
mp 285 5305 29519
intro 29520
dne 29521
mp 283 29516 29522
intro 29523
mp 285 5305 27176
intro 29525
dne 29526
mp 278 29524 29527
intro 29528
mp 286 29529 5305
intro 29530
mp 271 5305 5305
intro 29532
intro 29533
mp 273 5305 29534
intro 29535
dne 29536
mp 271 29531 29537
intro 29538
mp 265 5305 5305
intro 29540
intro 29541
mp 273 5305 29542
intro 29543
dne 29544
mp 265 29539 29545
intro 29546
mp 274 29547 5305
intro 29548
intro 29549
gen 29550
gen 29551
gen 29552
gen 29553
mp 292 29360 29554
intro 29555
s 29368
+ 29557 1
= 29558 29368
imp 29559 89
all 29560
imp 29561 89
spec 181 247 5305
+ 29385 1
= 29564 29368
imp 29565 89
all 29566
imp 29567 89
= 29558 29385
imp 29569 89
all 29570
imp 29571 89
+ 19542 240
s 29573
+ 29574 1
* 546 17
+ 29576 127
= 29575 29577
imp 29578 89
all 29579
imp 29580 89
+ 29577 1
= 29582 5
imp 29583 89
all 29584
imp 29585 89
= 29575 5
imp 29587 89
all 29588
imp 29589 89
imp 29586 29590
imp 29581 29591
* 624 127
+ 29593 545
s 29594
+ 29595 1
= 29596 17
imp 29597 89
all 29598
imp 29599 89
= 29596 5
imp 29601 89
all 29602
imp 29603 89
imp 108 29604
imp 29600 29605
all 29606
s 247
spec 125 29608 5305
spec 29607 250 29609
spec 29592 247 29610
+ 18998 241
+ 29612 1
= 29613 29385
imp 29614 89
all 29615
imp 29616 89
= 29558 29612
imp 29618 89
all 29619
imp 29620 89
+ 19542 546
= 29575 29622
imp 29623 89
all 29624
imp 29625 89
+ 29622 1
= 29627 5
imp 29628 89
all 29629
imp 29630 89
imp 29631 29590
imp 29626 29632
spec 29607 27132 29609
spec 29633 250 29634
+ 18998 238
+ 29636 1
= 29637 29612
imp 29638 89
all 29639
imp 29640 89
= 29558 29636
imp 29642 89
all 29643
imp 29644 89
+ 19542 241
= 29575 29646
imp 29647 89
all 29648
imp 29649 89
+ 29646 1
= 29651 5
imp 29652 89
all 29653
imp 29654 89
imp 29655 29590
imp 29650 29656
+ 246 261
spec 29607 29658 29609
spec 29657 27132 29659
= 29608 29658
= 29557 1
imp 29662 29590
spec 110 29608 5305
spec 29663 29658 29664
= 1 29636
addS 246 112
law 29667
refl 29658
law 29669
subst 29666 29658 29608 29668 29670
mp 29661 29665 29671
mp 29645 29660 29672
+ 18998 1
= 29674 18998
imp 29675 89
all 29676
imp 29677 89
+ 19542 1
= 29679 19542
imp 29680 89
all 29681
imp 29682 89
+ 19542 5
= 29651 29684
imp 29685 89
all 29686
imp 29687 89
imp 17566 29688
imp 29683 29689
+ 29593 1
= 29691 29593
imp 29692 89
all 29693
imp 29694 89
+ 29593 17
+ 29696 1
+ 29593 5
= 29697 29698
imp 29699 89
all 29700
imp 29701 89
imp 108 29702
imp 29695 29703
all 29704
+ 20570 1
= 29706 112
imp 29707 89
all 29708
imp 29709 89
+ 20570 17
+ 29711 1
= 29712 135
imp 29713 89
all 29714
imp 29715 89
imp 108 29716
imp 29710 29717
all 29718
all 29719
spec 144 246 5305
spec 29720 246 29721
spec 29705 261 29722
spec 29690 238 29723
spec 92 246 5305
mp 29678 29724 29725
mp 245 29726 5305
mp 29641 29673 29727
mp 29621 29635 29728
+ 3410 1
= 29730 29385
imp 29731 89
all 29732
imp 29733 89
= 29613 3410
imp 29735 89
all 29736
imp 29737 89
= 29627 29576
imp 29739 89
all 29740
imp 29741 89
+ 29576 1
= 29743 5
imp 29744 89
all 29745
imp 29746 89
imp 29747 29631
imp 29742 29748
+ 29593 624
+ 29750 1
= 29751 17
imp 29752 89
all 29753
imp 29754 89
= 29751 5
imp 29756 89
all 29757
imp 29758 89
imp 108 29759
imp 29755 29760
all 29761
spec 125 27132 5305
spec 29762 249 29763
spec 29749 250 29764
* 241 168
+ 29766 1
= 29767 3410
imp 29768 89
all 29769
imp 29770 89
= 29613 29766
imp 29772 89
all 29773
imp 29774 89
* 546 261
= 29627 29776
imp 29777 89
all 29778
imp 29779 89
+ 29776 1
= 29781 5
imp 29782 89
all 29783
imp 29784 89
imp 29785 29631
imp 29780 29786
spec 29762 27128 29763
spec 29787 249 29788
= 27132 27128
= 29612 1
imp 29791 29631
spec 110 27132 5305
spec 29792 27128 29793
= 1 29766
mulS 238 5
law 29796
refl 27128
law 29798
subst 29795 27128 27132 29797 29799
mp 29790 29794 29800
mp 29775 29789 29801
= 29781 547
imp 29803 89
all 29804
imp 29805 89
imp 19370 29806
imp 19541 29807
= 625 624
imp 29809 89
all 29810
imp 29811 89
* 624 17
+ 29813 1
= 29814 1494
imp 29815 89
all 29816
imp 29817 89
imp 108 29818
imp 29812 29819
all 29820
= 2611 112
imp 29822 89
all 29823
imp 29824 89
* 2610 17
+ 29826 1
= 29827 148
imp 29828 89
all 29829
imp 29830 89
imp 108 29831
imp 29825 29832
all 29833
all 29834
spec 157 238 5305
spec 29835 238 29836
spec 29821 6 29837
spec 29808 1 29838
mp 19537 29839 19576
mp 186 29840 5305
mp 29771 29802 29841
mp 29738 29765 29842
= 250 250
spec 29732 17 5305
mp 29844 29845 29499
intro 29846
mp 29734 29843 29847
mp 29617 29729 29848
mp 29572 29611 29849
= 250 247
= 29385 1
imp 29852 29586
spec 110 250 5305
spec 29853 247 29854
= 1 29368
refl 247
law 29857
subst 29856 247 240 5305 29858
subst 29852 240 247 29859 5305
mp 29851 29855 29860
mp 29568 29850 29861
mp 29562 29563 29862
intro 29863
mp 186 29864 27842
intro 29865
dne 29866
intro 29867
intro 29868
intro 29869
gen 29870
gen 29871
gen 29872
gen 29873
gen 29874
gen 29875
mp 260 29556 29876
intro 29877
imp 5316 89
spec 209 5 24589
imp 2964 2956
spec 206 5 5305
spec 29881 1 29882
mp 200 29883 5305
mp 204 29880 29884
spec 27445 1 27446
subst 5316 1 5 5305 5573
mp 104 29886 29887
mp 108 5305 29888
intro 29889
mp 29879 29885 29890
intro 29891
gen 29892
gen 29893
mp 237 29878 29894
intro 29895
imp 117 89
= 221 220
* 112 193
= 220 29899
= 17 112
imp 29900 29901
imp 3676 29902
= 29899 221
= 112 5
imp 29904 29905
imp 22239 29906
all 29907
spec 226 5 5305
spec 29908 17 29909
spec 29903 1 29910
imp 27273 3024
spec 206 17 5305
spec 29912 5 29913
mp 29897 29914 5305
mp 3035 29911 29915
* 112 6
= 1 29917
refl 220
law 29919
subst 29918 220 221 5305 29920
mp 29898 29916 29921
subst 4979 5 17 29922 5313
mp 37 5305 29923
intro 29924
= 29899 220
imp 29926 14997
imp 132 29927
* 127 193
= 29929 221
= 127 5
imp 29930 29931
imp 21243 29932
all 29933
spec 226 17 5305
spec 29934 5 29935
spec 29928 1 29936
mp 117 29937 5305
mp 222 29938 5305
mp 37 5305 29939
intro 29940
mp 29897 29925 29941
intro 29942
dne 29943
intro 29944
gen 29945
gen 29946
gen 29947
mp 230 29896 29948
intro 29949
= 26536 0
= 127 128
= 1 22945
refl 23745
law 29954
subst 29953 23745 112 23749 29955
subst 29952 0 1 26854 29956
subst 15818 113 17 5305 29957
intro 29958
= 27134 0
= 23418 0
imp 29961 191
spec 218 64 5305
spec 29962 1 29963
+ 17706 5
= 29965 1
= 1 27282
mulS 1 5
law 29968
refl 26536
law 29970
subst 29967 26536 27134 29969 29971
subst 29966 26536 0 5305 29972
mp 29960 29964 29973
mp 191 29959 29974
intro 29975
+ 29917 26536
+ 29917 0
= 29977 29978
+ 1 27282
= 29980 25344
= 27282 0
imp 29981 29982
+ 1 27287
= 29984 13
= 27287 5
imp 29985 29986
all 29987
spec 46 26536 5305
spec 29988 0 29989
spec 29983 29917 29990
* 127 168
+ 29992 27282
= 29993 1
* 113 6
* 10460 168
= 29996 1
* 17 6
* 112 168
= 29999 1
+ 29992 0
= 1 30001
add0 29917
law 30003
refl 29978
law 30005
subst 30002 29978 29917 30004 30006
= 1 29992
refl 29917
law 30009
subst 30008 29917 29998 5305 30010
subst 30000 29917 29978 30007 30011
* 1 168
= 29996 30013
refl 29995
law 30015
subst 30014 113 17 5305 30016
subst 29997 29998 29978 30012 30017
+ 23377 112
+ 64 30019
+ 1 30020
= 1 29996
* 10525 22927
+ 5 127
* 30024 25291
= 30025 1
+ 1 64
+ 30027 30019
+ 25569 1
+ 5 23418
= 30029 30030
spec 22 64 22709
spec 30031 30019 30032
* 1 22927
* 112 22927
+ 30034 30035
* 5 25291
* 127 25291
+ 30037 30038
= 30039 1
+ 30027 30035
+ 25569 30038
= 30042 30029
= 30038 1
+ 112 23377
spec 10439 23377 10440
+ 23579 148
* 127 51
+ 30048 146
= 30049 1
+ 112 148
+ 127 146
= 30052 128
refl 30051
law 30054
subst 30053 148 23377 24122 30055
= 30049 25879
spec 53 112 5305
refl 30047
law 30059
subst 30057 23579 112 30058 30060
subst 30050 30051 30045 30056 30061
* 127 356
+ 30048 23250
= 30063 30064
spec 25647 51 25648
spec 30065 5 30066
subst 30044 30047 30045 30062 30067
subst 30044 30045 30019 30046 30068
refl 30041
law 30070
subst 30043 30035 30019 30069 30071
+ 1 30038
= 30039 30073
= 30037 1
+ 52 64
+ 22759 17706
+ 1 17706
= 30077 30078
refl 30076
law 30080
subst 30079 52 1 22821 30081
spec 22828 5 22829
subst 30075 30076 30027 30082 30083
refl 30036
law 30085
subst 30074 30034 30027 30084 30086
subst 30040 30041 30028 30072 30087
* 30024 1
+ 59 23250
= 30089 30090
spec 79 112 22839
spec 30091 22927 30092
subst 30026 30036 30028 30088 30093
subst 30026 30028 30021 30033 30094
* 10525 6
* 30024 168
= 30097 30089
refl 30096
law 30099
subst 30098 6 22927 25328 30100
spec 10439 1 10440
subst 30014 113 10525 30102 30016
subst 29997 30096 30023 30101 30103
subst 29997 30023 30021 30095 30104
subst 30022 29995 30021 30105 30016
+ 30019 30027
+ 23400 127
+ 30108 25569
= 30109 1
+ 64 112
+ 1 30111
+ 23377 30112
+ 17706 127
+ 5 30114
+ 23400 30115
= 30116 1
+ 23377 30111
+ 1 30118
+ 23400 30114
+ 5 30120
= 30121 8
+ 23400 23418
+ 17706 24742
= 30123 30124
spec 25771 64 25772
spec 30125 112 30126
refl 30119
law 30128
subst 30122 30118 30020 30127 30129
spec 25771 1 25772
spec 24744 30111 30131
subst 30117 30119 30021 30130 30132
+ 112 30027
+ 23377 30134
+ 127 25569
+ 23400 30136
= 30137 24742
= 30136 1
+ 112 64
+ 1 30140
+ 127 17706
+ 5 30142
= 30143 8
spec 10439 64 10440
refl 30141
law 30146
subst 30144 30140 30111 30145 30147
spec 10415 64 10451
subst 30139 30141 30112 30148 30149
refl 30135
law 30151
subst 30138 30134 30112 30150 30152
+ 30108 1
+ 23400 128
= 30154 30155
+ 23505 5
+ 30157 1
= 30158 25767
all 30159
spec 23 23377 5305
spec 30160 112 30161
spec 30156 30027 30162
subst 30110 30135 30113 30153 30163
subst 30110 30113 30021 30133 30164
+ 30019 26536
+ 30108 27282
= 30167 30154
= 27282 1
= 27282 59
subst 30170 6 22927 25328 29971
subst 30169 30034 30027 30084 30171
refl 30166
law 30173
subst 30168 26536 30027 30172 30174
= 29993 29980
= 29992 1
= 29992 23250
subst 30178 6 22927 25328 30010
subst 30177 30035 30019 30069 30179
refl 29977
law 30181
subst 30176 29917 30019 30180 30182
subst 29994 30166 30107 30175 30183
subst 29994 30107 30021 30165 30184
subst 29994 30021 29995 30106 30185
subst 29994 29995 29978 30018 30186
mp 29979 29991 30187
mp 29951 29976 30188
mp 14997 5305 30189
intro 30190
gen 30191
mp 116 5305 30192
intro 30193
dne 30194
intro 30195
intro 30196
gen 30197
gen 30198
gen 30199
mp 227 29950 30200
intro 30201
+ 5 193
= 30203 0
= 193 0
imp 30204 30205
imp 217 30206
all 30207
= 25344 0
= 0 0
imp 30209 30210
ind 217
refl 0
law 30213
intro 30214
mp 30211 30212 30215
= 9 0
nz 8
law 30218
= 778 1
+ 17 6
= 1 30221
addS 5 1
law 30223
refl 30203
law 30225
subst 30222 30203 9 30224 30226
subst 30220 30203 0 5305 30227
mp 30217 30219 30228
intro 30229
dne 30230
intro 30231
intro 30232
gen 30233
mp 30208 30216 30234
gen 30235
mp 219 30202 30236
intro 30237
spec 19383 1 19384
spec 24361 5 30239
spec 20392 1 20393
mp 108 30241 5305
mp 187 30242 5305
mp 186 30240 30243
mp 204 30244 5305
mp 21494 21495 30245
intro 30246
dne 30247
intro 30248
intro 30249
gen 30250
gen 30251
mp 215 30238 30252
intro 30253
mp 192 26851 5305
spec 3668 1 5305
+ 238 5
= 30257 1
= 1 133
refl 135
law 30260
subst 30259 135 17 5305 30261
subst 15857 17 135 30262 16202
= 30257 128
+ 51 10525
+ 112 193
+ 127 6
= 1 30267
= 30267 1
+ 112 356
+ 127 22927
= 30271 1
+ 51 113
+ 51 10460
= 30274 356
refl 30273
law 30276
subst 30275 113 10525 30102 30277
+ 127 356
+ 51 128
= 30279 30280
spec 10449 51 10450
spec 30281 1 30282
subst 30272 30273 30265 30278 30283
= 30267 128
refl 30266
law 30286
subst 30285 193 356 25358 30287
subst 30269 30270 30265 30284 30288
subst 30268 30266 30265 30289 30287
+ 23534 1
+ 22908 5
= 30292 1
+ 22908 1
= 30294 30280
spec 24757 112 24758
spec 30295 1 30296
subst 30293 30273 30265 30278 30297
= 30257 13
refl 372
law 30300
subst 30299 261 23534 23759 30301
subst 30258 30291 30265 30298 30302
subst 30258 30265 30266 30290 30303
subst 30264 193 5 26090 30304
subst 30258 135 17 30263 30305
mp 3633 30256 30306
intro 30307
mp 3670 5305 30308
intro 30309
gen 30310
mp 196 30255 30311
intro 30312
dne 30313
mp 3636 5305 30314
intro 30315
= 112 113
= 1 23745
refl 25314
law 30319
subst 30318 25314 17 25717 30320
subst 30317 0 1 26854 30321
subst 4977 25 5 5305 30322
mp 37 5305 30323
intro 30324
dne 30325
mp 3636 5305 30326
intro 30327
mp 192 30316 30328
intro 30329
dne 30330
mp 3636 5305 30331
intro 30332
gen 30333
mp 107 5305 30334
intro 30335
dne 30336
intro 30337
intro 30338
gen 30339
gen 30340
mp 211 30254 30341
intro 30342
= 8 168
imp 30344 89
all 30345
imp 30346 89
imp 2886 30347
all 30348
imp 206 30349
all 30350
imp 97 89
imp 30352 27212
all 30353
ind 206
mp 97 5305 24367
intro 30356
dne 30357
intro 30358
gen 30359
mp 30354 30355 30360
= 25 261
imp 30362 89
all 30363
imp 30364 89
spec 175 1 5305
spec 174 17 30366
spec 29912 1 5305
= 239 6
imp 30369 89
all 30370
imp 30371 89
imp 3200 30372
spec 175 17 5305
spec 30373 1 30374
mp 121 30375 5305
subst 19380 193 5 26090 30376
mp 3636 5305 30377
intro 30378
mp 2964 30368 30379
mp 2956 30367 30380
subst 27269 193 5 26090 30381
mp 30365 5305 30382
intro 30383
gen 30384
mp 196 30255 30385
intro 30386
dne 30387
mp 30347 5305 30388
intro 30389
spec 97 6 5305
subst 27196 0 1 26854 30391
mp 30347 5305 30392
intro 30393
mp 192 30390 30394
intro 30395
dne 30396
intro 30397
gen 30398
intro 30399
gen 30400
mp 30351 30361 30401
mp 207 30343 30402
intro 30403
imp 30205 89
= 6 193
imp 30406 89
all 30407
imp 30408 89
imp 30405 30409
imp 198 30410
all 30411
imp 30210 89
= 0 193
imp 30414 89
all 30415
imp 30416 89
imp 30413 30417
ind 198
mp 30210 5305 30214
intro 30420
dne 30421
intro 30422
mp 30418 30419 30423
= 193 193
spec 30407 1 5305
refl 193
law 30427
mp 30425 30426 30428
intro 30429
intro 30430
intro 30431
gen 30432
mp 30412 30424 30433
mp 199 30404 30434
intro 30435
mp 186 30240 5305
spec 110 1 5305
spec 109 5 30438
subst 4979 5 1 5305 5313
mp 5316 30439 30440
mp 204 30437 30441
mp 21494 21495 30442
intro 30443
intro 30444
gen 30445
gen 30446
mp 190 30436 30447
intro 30448
nz 1
law 30450
= 30203 25312
+ 1 6
= 30453 25344
= 6 0
imp 30454 30455
+ 1 168
= 30457 13
= 168 5
imp 30458 30459
all 30460
spec 46 193 5305
spec 30461 0 30462
spec 30456 5 30463
= 30221 1
= 1 25314
refl 25312
law 30467
subst 30466 25312 5 25318 30468
subst 25290 5 25312 30469 5305
+ 17 22927
= 30471 1
+ 17 356
= 30473 25300
spec 10491 51 10492
spec 30474 1 30475
subst 30472 24223 25287 25298 30476
= 30221 25
subst 30478 193 356 25358 30226
subst 30465 24222 25287 30477 30479
subst 30465 25287 7 25333 30480
subst 30465 7 25312 30470 30481
mp 30452 30464 30482
mp 30205 30451 30483
mp 89 5305 30484
intro 30485
gen 30486
mp 179 5305 30487
intro 30488
dne 30489
intro 30490
gen 30491
mp 182 30449 30492
intro 30493
spec 27553 1 5305
+ 261 5
= 30496 193
= 1 135
refl 25
law 30499
subst 30498 25 5 5305 30500
subst 4979 5 25 30501 5313
= 30496 1
+ 51 42
s 25
s 135
= 1 30506
= 30506 1
+ 42 51
+ 10398 51
= 30510 1
+ 1 25291
spec 24224 17 24226
+ 1 25309
+ 5 23741
= 30515 8
refl 30514
law 30517
subst 30516 25309 25291 25712 30518
+ 10398 1
= 30520 10424
spec 22 17 22709
spec 30521 51 30522
subst 30511 30514 30512 30519 30523
subst 30511 30512 30504 30513 30524
s 42
= 1 30510
+ 42 0
s 30528
+ 10398 0
s 30530
= 30531 193
add0 42
law 30533
refl 30529
law 30535
subst 30532 30528 42 30534 30536
addS 42 0
law 30538
subst 30511 30529 30526 30537 30539
refl 30509
law 30541
subst 30527 30509 30526 30540 30542
= 30506 193
refl 30505
law 30545
subst 30544 25 42 10528 30546
subst 30508 30526 30509 30543 30547
subst 30508 30509 30504 30525 30548
subst 30507 30505 30504 30549 30546
+ 23534 5
= 30551 1
+ 51 135
= 30553 356
refl 25300
law 30555
subst 30554 25 42 10528 30556
= 30291 30273
spec 24757 17 24758
spec 30558 1 30559
subst 30552 25300 30504 30557 30560
= 30496 13
refl 169
law 30563
subst 30562 168 25291 25727 30564
subst 30503 25299 30504 30561 30565
subst 30503 30504 30505 30550 30566
subst 30497 25 5 30502 30567
mp 170 30495 30568
intro 30569
mp 27555 5305 30570
intro 30571
gen 30572
mp 107 5305 30573
intro 30574
dne 30575
intro 30576
gen 30577
gen 30578
mp 176 30494 30579
intro 30580
spec 130 1 5305
+ 113 5
= 30583 18
= 10461 113
= 10460 112
imp 30585 30586
= 20945 8
= 20944 5
imp 30588 30589
all 30590
spec 40 113 5305
spec 30591 17 30592
spec 30587 5 30593
+ 10460 17
= 30595 1
+ 133 5
= 1 30597
= 30597 1
+ 10401 5
= 30600 1
+ 5 10525
spec 32 112 10493
+ 17 10460
= 30604 25
refl 10424
law 30606
subst 30605 113 10525 30102 30607
spec 10514 1 10518
subst 30601 10424 30602 30608 30609
subst 30601 30602 10399 30603 30610
= 30597 13
refl 159
law 30613
subst 30612 135 10398 10441 30614
subst 30599 30520 10399 30611 30615
subst 30598 159 10399 30616 30614
+ 10525 5
+ 30024 17
= 30619 1
+ 30024 1
= 30621 10414
spec 22 112 22709
spec 30622 5 30623
subst 30620 10435 10399 10444 30624
= 30595 42
refl 30583
law 30627
subst 30626 113 10525 30102 30628
subst 30596 30618 10399 30625 30629
subst 30596 10399 159 30617 30630
subst 30596 159 18 5305 30631
mp 30584 30594 30632
mp 114 30582 30633
intro 30634
mp 132 5305 30635
intro 30636
gen 30637
mp 162 5305 30638
intro 30639
dne 30640
intro 30641
gen 30642
gen 30643
gen 30644
mp 167 30581 30645
intro 30646
* 240 112
+ 30648 1
= 30649 146
imp 30650 89
all 30651
imp 30652 89
* 545 127
+ 30654 1
= 30655 30648
imp 30656 89
all 30657
imp 30658 89
+ 23377 23250
+ 30648 30660
= 30661 146
spec 30657 30660 5305
+ 23400 64
+ 30654 30664
= 30665 16354
= 1 22562
refl 3116
law 30668
subst 30667 3116 127 5305 30669
subst 11436 127 3116 30670 12439
* 22562 5
+ 23400 30672
+ 30654 30673
* 22562 1
= 30674 30675
= 1 10460
refl 113
law 30678
subst 30677 113 17 5305 30679
subst 15857 17 113 30680 16202
= 30674 1
+ 23377 23505
+ 18577 30683
+ 64 30684
* 3116 113
* 22562 10460
= 1 30687
= 30687 1
+ 5 240
* 30690 10525
+ 17 545
* 30692 30024
= 30693 1
+ 64 23377
+ 18577 23505
+ 30695 30696
+ 17706 23400
* 127 545
+ 18349 30699
+ 30698 30700
= 30701 1
+ 23377 30696
+ 64 30703
+ 23400 30700
+ 17706 30705
= 30706 23418
+ 23400 22641
+ 18349 24742
= 30708 30709
spec 25771 18577 25772
spec 30710 23505 30711
refl 30704
law 30713
subst 30707 30703 30684 30712 30714
+ 30698 1
= 30716 30124
spec 23525 23377 23526
spec 30717 30696 30718
subst 30702 30704 30685 30715 30719
* 5 10525
* 240 10525
+ 30721 30722
* 17 30024
* 545 30024
+ 30724 30725
= 30726 1
+ 30695 30722
+ 30698 30725
= 30729 30716
= 30725 1
+ 22924 30648
+ 18357 30654
= 30733 1
+ 18577 30648
+ 18349 30654
= 30736 22641
spec 17717 112 17718
refl 30735
law 30739
subst 30737 30648 23505 30738 30740
+ 1 30654
= 30733 30742
refl 30732
law 30744
subst 30743 22924 18577 23232 30745
subst 30734 30735 30696 30741 30746
* 545 8
+ 18357 17690
= 30748 30749
* 623 8
+ 17749 17689
= 30751 30752
all 30753
spec 74 240 5305
spec 30754 1 30755
spec 30750 112 30756
subst 30731 30732 30696 30747 30757
refl 30728
law 30759
subst 30730 30722 30696 30758 30760
+ 1 30725
= 30726 30762
= 30724 1
+ 59 23377
+ 69 23400
= 30766 25591
refl 30765
law 30768
subst 30767 59 64 24802 30769
spec 22776 1 22777
spec 72 112 30771
subst 30764 30765 30695 30770 30772
refl 30723
law 30774
subst 30763 30721 30695 30773 30775
subst 30727 30728 30697 30761 30776
* 30692 1
+ 70 17690
= 30778 30779
* 135 1
+ 2930 59
= 30781 30782
all 30783
spec 80 5 5305
spec 30784 240 30785
spec 30780 10525 30786
subst 30694 30723 30697 30777 30787
subst 30694 30697 30685 30720 30788
* 30690 113
* 30692 10460
= 30791 30778
refl 30790
law 30793
subst 30792 113 10525 30102 30794
* 1 10460
= 30687 30796
spec 22870 5 22871
refl 30686
law 30799
subst 30797 3116 30690 30798 30800
subst 30689 30790 30691 30795 30801
subst 30689 30691 30685 30789 30802
subst 30688 30686 30685 30803 30800
+ 18577 23377
+ 64 30805
+ 23505 30806
+ 18349 23400
+ 17706 30808
+ 30699 30809
= 30810 1
+ 23505 30805
+ 64 30812
+ 30699 30808
+ 17706 30814
= 30815 23418
= 30814 1
+ 23505 23377
+ 18577 30818
+ 30699 23400
+ 18349 30820
= 30821 22641
+ 30699 1
+ 1 30699
= 30823 30824
spec 15 23505 5305
spec 30825 23377 30826
refl 30819
law 30828
subst 30822 30818 30683 30827 30829
+ 30699 22641
+ 18349 30823
= 30831 30832
* 240 623
+ 30834 8
+ 30834 1
+ 5 30836
= 30835 30837
all 30838
spec 34 23505 5305
spec 30839 18577 30840
spec 30833 23377 30841
subst 30817 30819 30684 30830 30842
refl 30813
law 30844
subst 30816 30812 30684 30843 30845
+ 30699 23418
+ 17706 30823
= 30847 30848
spec 30839 64 30840
spec 30849 30805 30850
subst 30811 30813 30685 30846 30851
* 3116 1
+ 23377 30853
+ 23505 30854
+ 30699 30673
= 30856 30823
= 30673 1
+ 64 18577
+ 23377 30859
+ 17706 18349
+ 23400 30861
= 30862 1
+ 23377 18577
+ 64 30864
+ 23400 18349
+ 17706 30866
= 30867 23418
spec 25592 18577 25593
refl 30865
law 30870
subst 30868 30864 30805 30869 30871
spec 30125 18577 30126
subst 30863 30865 30806 30872 30873
= 30673 24742
= 30672 1
* 30690 1
* 30692 5
= 30878 1
+ 59 22924
+ 69 18357
= 30881 1
+ 64 22924
+ 17706 18357
= 30884 23418
refl 30883
law 30886
subst 30885 22924 18577 23232 30887
= 30881 23236
refl 30880
law 30890
subst 30889 59 64 24802 30891
subst 30882 30883 30859 30888 30892
spec 30780 1 30786
subst 30879 30880 30859 30893 30894
= 30672 64
refl 30853
law 30897
subst 30896 3116 30690 30798 30898
subst 30876 30877 30859 30895 30899
refl 30854
law 30901
subst 30875 30853 30859 30900 30902
subst 30858 30860 30806 30874 30903
refl 30855
law 30905
subst 30857 30854 30806 30904 30906
+ 1 30673
= 30674 30908
+ 30648 30854
refl 30910
law 30911
subst 30909 30648 23505 30738 30912
subst 30682 30855 30807 30907 30913
subst 30682 30807 30685 30852 30914
subst 30682 30685 30686 30804 30915
subst 30676 113 17 30681 30916
subst 30666 3116 127 30671 30917
mp 30662 30663 30918
intro 30919
mp 30659 5305 30920
intro 30921
gen 30922
mp 116 5305 30923
intro 30924
dne 30925
mp 30653 5305 30926
intro 30927
gen 30928
mp 131 5305 30929
intro 30930
dne 30931
intro 30932
intro 30933
gen 30934
gen 30935
gen 30936
gen 30937
mp 158 30647 30938
intro 30939
+ 3554 1
= 30941 133
imp 30942 89
all 30943
imp 30944 89
+ 545 127
+ 30946 1
= 30947 3554
imp 30948 89
all 30949
imp 30950 89
+ 3554 8
= 30952 133
spec 30949 8 5305
+ 30946 18
= 30955 10525
+ 22562 1
= 30955 30957
= 30955 1
+ 112 240
+ 5 30960
+ 1 30961
+ 3116 113
+ 22562 10460
= 1 30964
= 30964 1
+ 30690 10525
+ 30692 30024
= 30968 1
+ 1 30960
+ 5 30970
spec 32 30960 10493
+ 240 10525
+ 5 30973
+ 545 30024
+ 17 30975
= 30976 25
= 30975 1
+ 1 3554
+ 5 30946
= 30980 8
spec 22870 112 22871
refl 30979
law 30983
subst 30981 3554 30960 30982 30984
+ 545 8
+ 5 3486
= 30986 30987
+ 623 8
+ 5 944
= 30989 30990
all 30991
spec 34 240 5305
spec 30992 1 30993
spec 30988 112 30994
subst 30978 30979 30970 30985 30995
refl 30974
law 30997
subst 30977 30973 30970 30996 30998
+ 30692 1
+ 17 3486
= 31000 31001
spec 10516 240 10517
spec 31002 10525 31003
subst 30969 30974 30971 30999 31004
subst 30969 30971 30962 30972 31005
+ 30690 113
+ 30692 10460
= 31008 31000
refl 31007
law 31010
subst 31009 113 10525 30102 31011
+ 1 10460
= 30964 31013
refl 30963
law 31015
subst 31014 3116 30690 30798 31016
subst 30966 31007 30967 31012 31017
subst 30966 30967 30962 31006 31018
subst 30965 30963 30962 31019 31016
+ 30960 13
+ 127 545
+ 31022 10395
= 31023 1
+ 1 30690
+ 112 31025
+ 5 30692
+ 127 31027
= 31028 1
+ 112 30690
+ 1 31030
+ 127 30692
+ 5 31032
= 31033 8
+ 127 25
= 31035 10513
spec 10449 5 10450
spec 31036 240 31037
refl 31031
law 31039
subst 31034 31030 30961 31038 31040
spec 10415 30690 10451
subst 31029 31031 30962 31041 31042
+ 240 13
+ 112 31044
+ 545 10395
+ 127 31046
= 31047 128
= 31046 1
+ 1 3116
+ 5 22562
= 31051 8
refl 31050
law 31053
subst 31052 3116 30690 30798 31054
spec 30988 5 30994
subst 31049 31050 31025 31055 31056
refl 31045
law 31058
subst 31048 31044 31025 31057 31059
+ 31022 1
+ 127 3486
= 31061 31062
+ 3116 1
= 31064 10445
all 31065
spec 23 112 5305
spec 31066 240 31067
spec 31063 13 31068
subst 31024 31045 31026 31060 31069
subst 31024 31026 30962 31043 31070
+ 30960 8
+ 31022 18
= 31073 31061
refl 31072
law 31075
subst 31074 8 13 10474 31076
= 30955 10363
refl 30952
law 31079
subst 31078 3554 30960 30982 31080
subst 30959 31072 31021 31077 31081
subst 30959 31021 30962 31071 31082
subst 30959 30962 30963 31020 31083
subst 30958 113 17 30681 31084
subst 30956 3116 127 30671 31085
mp 30953 30954 31086
intro 31087
mp 30951 5305 31088
intro 31089
gen 31090
mp 116 5305 31091
intro 31092
dne 31093
mp 30945 5305 31094
intro 31095
gen 31096
mp 131 5305 31097
intro 31098
dne 31099
intro 31100
intro 31101
gen 31102
gen 31103
gen 31104
gen 31105
mp 145 30940 31106
intro 31107
= 10413 17
spec 27468 8 5305
+ 240 18
= 31111 1
= 31111 13
= 1 20944
subst 31114 10460 112 5305 21077
subst 15772 112 10460 31115 15854
+ 1 30024
+ 20944 5
= 1 31118
= 31118 1
+ 21250 5
= 31121 1
+ 5 10438
spec 32 127 10493
+ 17 3116
= 31125 25
spec 22940 1 22941
refl 10414
law 31128
subst 31126 128 10438 31127 31129
+ 21250 1
+ 17 10446
= 31131 31132
spec 10516 127 10517
spec 31133 1 31134
subst 31122 10414 31123 31130 31135
subst 31122 31123 31117 31124 31136
= 31118 13
spec 22940 5 22941
refl 10461
law 31140
subst 31138 10460 30024 31139 31141
subst 31120 30621 31117 31137 31142
subst 31119 10461 31117 31143 31141
+ 127 13
+ 240 10395
= 31146 1
+ 5 20944
= 31148 8
refl 31013
law 31150
subst 31149 10460 30024 31139 31151
all 30988
spec 34 127 5305
spec 31153 1 31154
spec 10448 5 31155
subst 31147 31013 31117 31152 31156
= 31111 10446
refl 10413
law 31159
subst 31158 8 13 10474 31160
subst 31112 31145 31117 31157 31161
subst 31112 31117 10461 31144 31162
subst 31113 10460 112 31116 31163
subst 31112 113 17 30681 31164
mp 31109 31110 31165
intro 31166
mp 27470 5305 31167
intro 31168
gen 31169
mp 116 5305 31170
intro 31171
dne 31172
mp 22239 5305 31173
intro 31174
gen 31175
mp 116 5305 31176
intro 31177
dne 31178
intro 31179
intro 31180
gen 31181
gen 31182
gen 31183
mp 126 31108 31184
intro 31185
= 25312 1
spec 106 0 5305
= 25314 1
subst 31189 5 1 5305 25318
mp 31187 31188 31190
intro 31191
intro 31192
gen 31193
gen 31194
mp 111 31186 31195
intro 31196
= 25339 193
spec 100 51 5305
= 1 6
subst 31200 193 356 25358 30428
subst 25343 356 193 31201 25341
mp 31198 31199 31202
intro 31203
gen 31204
mp 103 31197 31205
intro 31206
spec 95 1 5305
spec 3 1 5305
mp 3 31208 31209
intro 31210
gen 31211
mp 98 31207 31212
intro 31213
= 25344 1
spec 90 0 5305
mp 31215 31216 25348
intro 31217
gen 31218
mp 93 31214 31219
intro 31220
* 69 193
* 17 221
= 31222 31223
imp 84 31224
all 31225
* 59 0
* 1 0
* 5 31228
= 31227 31229
ind 84
* 69 0
= 31232 1
* 5 0
* 17 0
= 31235 70
= 1 31234
mul0 1
law 31238
refl 31228
law 31240
subst 31237 31228 0 31239 31241
refl 31234
law 31243
subst 31236 0 31228 31242 31244
= 1 31235
mul0 5
law 31247
subst 31246 31234 0 31248 31244
subst 17613 31234 31229 31245 31249
mul0 59
law 31251
subst 31233 0 31229 31250 31252
mp 31230 31231 31253
* 3009 6
= 31255 1
+ 82 69
* 3009 5
+ 31258 3009
= 31259 1
+ 83 69
+ 26013 3009
= 31262 1
+ 59 5
* 17 31264
+ 69 17
* 112 31266
= 31267 2930
= 1 29998
mulS 5 1
law 31270
refl 221
law 31272
subst 31269 221 31264 31271 31273
refl 31265
law 31275
subst 31268 31264 221 31274 31276
= 1 31267
+ 69 1
* 112 31279
+ 26013 2930
= 31280 31281
spec 23593 59 23594
spec 31282 5 31283
subst 31278 31265 31261 31284 31276
subst 31263 31265 31223 31277 31285
= 31259 25096
refl 31257
law 31288
subst 31287 82 83 5305 31289
subst 31260 31261 31223 31286 31290
mulS 69 1
law 31292
subst 31256 31257 31223 31291 31293
intro 31294
gen 31295
mp 31226 31254 31296
gen 31297
gen 31298
mp 87 31221 31299
intro 31300
* 7235 5
= 31302 1
* 1 18
* 5 7235
= 31305 1
+ 24710 64
+ 23377 17706
= 31308 1
+ 70 64
+ 148 17706
+ 148 1
= 31311 31312
spec 66 1 5305
spec 65 5 31314
refl 31310
law 31316
subst 31313 64 59 31315 31317
= 31308 30078
spec 65 17 31314
refl 31307
law 31321
subst 31319 24710 70 31320 31322
subst 31309 31310 77 31318 31323
* 5 113
+ 23377 59
= 31325 31326
spec 73 17 22813
spec 31327 5 31328
subst 31306 31307 77 31324 31329
* 7235 1
* 1 7235
= 31331 31332
spec 66 18 5305
spec 31333 1 31334
subst 31303 31304 77 31330 31335
gen 31336
gen 31337
gen 31338
mp 81 31301 31339
intro 31340
* 17 30203
+ 69 220
= 31342 31343
imp 72 31344
all 31345
* 5 25344
+ 59 31234
= 31347 31348
ind 72
* 17 25312
= 31351 1
= 69 1
+ 59 0
+ 69 0
= 31355 31279
refl 31354
law 31357
subst 31356 0 31234 31249 31358
= 1 31355
add0 59
law 31361
subst 31360 31354 59 31362 31358
subst 31353 31354 31348 31359 31363
= 31351 70
refl 31347
law 31366
subst 31365 25344 1 25348 31367
subst 31352 59 31348 31364 31368
mp 31349 31350 31369
* 112 30221
= 31371 1
* 17 9
* 112 778
= 31374 1
+ 68 17
* 112 18
+ 31377 112
= 31378 1
+ 71 17
+ 3009 148
+ 31381 112
= 31382 1
+ 70 17
+ 69 31384
+ 148 112
+ 3009 31386
+ 3009 1
= 31387 31388
mulS 17 1
law 31390
subst 29918 220 31384 31391 29920
refl 31385
law 31393
subst 31389 31384 220 31392 31394
+ 31381 1
+ 3009 31312
= 31396 31397
+ 16351 5
+ 31399 1
+ 16351 8
= 31400 31401
all 31402
spec 23 69 5305
spec 31403 70 31404
spec 31398 17 31405
subst 31383 31385 31343 31395 31406
= 31378 10525
refl 31376
law 31409
subst 31408 68 71 5305 31410
subst 31379 31380 31343 31407 31411
mulS 17 8
law 31413
subst 31375 31376 31343 31412 31414
= 31371 2930
refl 31342
law 31417
subst 31416 30203 9 30224 31418
subst 31372 31373 31343 31415 31419
intro 31420
gen 31421
mp 31346 31370 31422
gen 31423
gen 31424
mp 75 31341 31425
intro 31426
= 221 26875
imp 65 31428
all 31429
= 31228 48
ind 65
= 31234 1
* 0 5
= 1 31434
spec 49 1 5305
refl 48
law 31437
subst 31435 48 0 31436 31438
subst 31433 0 48 31439 31239
mp 31431 31432 31440
= 29998 1
= 31266 1
+ 64 5
= 1 20408
spec 62 1 5305
spec 61 5 31446
refl 26875
law 31448
subst 31445 26875 31444 31447 31449
= 31266 42
refl 31264
law 31452
subst 31451 59 64 5305 31453
subst 31443 31444 26875 31450 31454
subst 31442 31264 26875 31455 31271
intro 31456
gen 31457
mp 31430 31441 31458
gen 31459
mp 67 31427 31460
intro 31461
* 6 193
+ 221 193
= 31463 31464
imp 61 31465
all 31466
+ 31228 0
= 27016 31468
ind 61
= 27020 1
+ 31234 0
= 1 31472
add0 31228
law 31474
refl 31468
law 31476
subst 31473 31468 31228 31475 31477
subst 17613 31228 31468 31478 31242
subst 31471 0 31468 31479 27024
mp 31469 31470 31480
* 168 6
= 31482 1
+ 448 168
= 31484 1
+ 60 6
+ 69 5
+ 31487 168
= 31488 1
+ 60 5
s 31490
+ 31487 17
s 31492
= 31493 1
+ 31264 1
s 31495
+ 31266 5
s 31497
= 31498 1
+ 31264 193
+ 31266 6
= 31501 30453
refl 31500
law 31503
subst 31502 31264 221 31274 31504
= 1 31501
addS 31264 1
law 31507
subst 31506 31500 31496 31508 31504
subst 31499 31500 31464 31505 31509
= 31493 193
+ 31487 1
+ 31279 5
= 31512 31513
+ 3099 1
+ 31388 5
= 31515 31516
all 31517
spec 29 59 5305
spec 31518 1 31519
spec 31514 5 31520
refl 31491
law 31522
subst 31511 31490 31495 31521 31523
subst 31494 31496 31464 31510 31524
addS 60 5
law 31526
subst 31489 31491 31464 31525 31527
= 31484 30457
subst 31529 58 60 5305 27147
subst 31485 31486 31464 31528 31530
mulS 6 1
law 31532
subst 31483 27145 31464 31531 31533
intro 31534
gen 31535
mp 31467 31481 31536
gen 31537
mp 63 31462 31538
intro 31539
* 51 193
= 31541 193
imp 56 31542
all 31543
* 51 0
= 31545 0
ind 56
mul0 51
law 31548
mp 31546 31547 31549
* 51 6
= 31551 1
+ 55 51
+ 357 51
= 31554 1
+ 55 0
s 31556
+ 357 0
s 31558
= 31559 1
s 55
= 358 193
refl 31561
law 31563
subst 31562 55 1 5305 31564
= 31559 193
add0 55
law 31567
refl 31557
law 31569
subst 31566 31556 55 31568 31570
subst 31560 31561 193 31565 31571
addS 55 0
law 31573
subst 31555 31557 193 31572 31574
mulS 51 1
law 31576
subst 31552 31553 193 31575 31577
intro 31578
gen 31579
mp 31544 31550 31580
mp 57 31540 31581
intro 31582
= 22759 1
+ 31228 1
+ 31234 5
= 31586 1
= 31586 13
refl 31585
law 31589
subst 31588 31228 0 31239 31590
subst 31587 2 1 31209 31591
mulS 1 0
law 31593
subst 31584 31585 1 31592 31594
gen 31595
mp 54 31583 31596
intro 31597
* 0 193
= 31599 0
imp 49 31600
all 31601
* 0 0
= 31603 0
ind 49
mul0 0
law 31606
mp 31604 31605 31607
* 0 6
= 31609 1
+ 48 0
+ 31434 0
= 31612 1
add0 48
law 31614
subst 31613 48 0 5305 31615
mulS 0 1
law 31617
subst 31610 31611 0 31616 31618
intro 31619
gen 31620
mp 31602 31608 31621
mp 50 31598 31622
intro 31623
= 113 25
imp 31625 14997
= 128 8
imp 31627 29931
all 31628
spec 40 17 5305
spec 31629 5 31630
spec 31626 1 31631
= 135 1
= 10398 1
spec 14 5 25340
subst 31634 13 8 31635 5305
subst 31633 42 8 31636 10528
mp 36 31632 31637
intro 31638
gen 31639
gen 31640
gen 31641
mp 47 31624 31642
intro 31643
+ 17 193
= 31645 30203
imp 31646 37
imp 38 31647
all 31648
= 25312 25344
imp 31650 104
ind 38
subst 31189 25344 1 25348 5305
subst 610 25312 1 31653 30469
intro 31654
mp 31651 31652 31655
= 30505 9
inj 25 8
law 31658
+ 112 6
= 31660 1
subst 31661 30203 9 30224 5305
= 1 31660
addS 17 1
law 31664
refl 31645
law 31666
subst 31663 31645 30505 31665 31667
subst 30508 31645 9 31662 31668
mp 31657 31659 31669
mp 36 5305 31670
intro 31671
intro 31672
gen 31673
mp 31649 31656 31674
gen 31675
gen 31676
mp 41 31644 31677
intro 31678
+ 112 18
= 31680 1
+ 7235 5
= 31682 1
+ 10395 1
+ 10387 1
= 31685 10411
spec 10516 17 10517
spec 31686 1 31687
= 31682 13
spec 10526 5 10527
refl 19
law 31691
subst 31689 18 10395 31690 31692
subst 31683 31684 31 31688 31693
= 1 31682
+ 7235 1
= 31696 10410
spec 10463 5 10464
spec 31697 1 31698
subst 31695 19 20 31699 31692
subst 31681 19 31 31694 31700
gen 31701
gen 31702
gen 31703
mp 35 31679 31704
intro 31705
+ 17 13
+ 135 17
= 1 31708
spec 10463 1 10464
spec 10515 5 31710
refl 26
law 31712
subst 31709 26 31707 31711 31713
= 31680 113
refl 20
law 31716
subst 31715 8 13 10474 31717
subst 31681 31707 26 31714 31718
subst 31683 20 26 31719 31699
gen 31720
gen 31721
gen 31722
mp 30 31706 31723
intro 31724
+ 18 193
+ 17 30203
= 31726 31727
imp 21 31728
all 31729
+ 8 0
+ 5 25344
= 31731 31732
ind 21
+ 18 0
= 31735 1
= 18 25
= 1 25312
refl 25344
law 31739
subst 31738 25344 1 25348 31740
subst 31737 1 25344 31741 10381
add0 8
law 31743
subst 31736 8 31732 31742 31744
mp 31733 31734 31745
+ 7235 6
= 31747 1
s 19
s 31682
= 31750 1
s 20
s 31680
= 31753 1
+ 17 9
+ 112 778
= 31756 113
refl 31755
law 31758
subst 31757 9 30203 30227 31759
= 1 31756
addS 17 8
law 31762
subst 31761 31755 31752 31763 31759
subst 31754 31755 31727 31760 31764
= 31750 193
refl 31749
law 31767
subst 31766 19 20 5305 31768
subst 31751 31752 31727 31765 31769
addS 18 1
law 31771
subst 31748 31749 31727 31770 31772
intro 31773
gen 31774
mp 31730 31746 31775
gen 31776
gen 31777
mp 24 31725 31778
intro 31779
= 30203 25282
imp 14 31781
all 31782
= 25344 2
ind 14
+ 0 5
= 1 31786
refl 2
law 31788
subst 31787 2 1 31209 31789
subst 31187 1 2 31790 25348
mp 31784 31785 31791
s 13
= 1 25285
spec 11 1 5305
spec 10 5 31795
subst 31794 25282 31793 31796 25360
= 778 193
refl 9
law 31799
subst 31798 8 13 5305 31800
subst 30220 31793 25282 31797 31801
subst 30465 9 25282 31802 30224
intro 31803
gen 31804
mp 31783 31792 31805
gen 31806
mp 16 31780 31807
intro 31808
+ 6 193
s 30203
= 31810 31811
imp 10 31812
all 31813
+ 193 0
= 31815 25345
ind 10
+ 6 0
= 31818 1
subst 30406 1 25344 31741 30428
add0 193
law 31821
subst 31819 193 25345 31820 31822
mp 31816 31817 31823
+ 168 6
= 31825 1
s 7
s 25288
= 31828 1
s 9
s 778
= 31831 193
refl 31830
law 31833
subst 31832 9 30203 30227 31834
= 31828 193
refl 31827
law 31837
subst 31836 7 9 5305 31838
subst 31829 31830 31811 31835 31839
addS 6 1
law 31841
subst 31826 31827 31811 31840 31842
intro 31843
gen 31844
mp 31814 31824 31845
gen 31846
mp 12 31809 31847
intro 31848
+ 0 193
= 31850 193
imp 3 31851
all 31852
= 5575 0
ind 3
mp 31854 31855 5578
+ 0 6
= 31857 1
s 2
s 31786
= 31860 193
refl 31859
law 31862
subst 31861 2 1 5305 31863
addS 0 1
law 31865
subst 31858 31859 193 31864 31866
intro 31867
gen 31868
mp 31853 31856 31869
mp 4 31849 31870"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n5)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ n3)) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((∀ n22 : Nat, ((((((((∀ n23 : Nat, ((((Nat.succ n2) + n23) = n15) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n15 + n23) = n2) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n15 + n23) = n2) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n2) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n2) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n2) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n15) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n15) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n15) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n23 : Nat, ((n15 = (n23 + n23)) → False)) → False) → False) → (n20 = n22)) → ((((∀ n23 : Nat, ((n15 = (n23 + n23)) → False)) → False) → (n20 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n15) + n22) = n10) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n10 + n22) = n15) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n10 + n22) = n15) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n15) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n15) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n15) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n10) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n10) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n10) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n18 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n10) * n1))) + n19)) → False)) → False) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n6)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n3) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((∀ n22 : Nat, ((((((((∀ n23 : Nat, ((((Nat.succ n2) + n23) = n15) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n15 + n23) = n2) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n15 + n23) = n2) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n2) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n2) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n2) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n15) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n15) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n15) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n23 : Nat, ((n15 = (n23 + n23)) → False)) → False) → False) → (n20 = n22)) → ((((∀ n23 : Nat, ((n15 = (n23 + n23)) → False)) → False) → (n20 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n15) + n22) = n10) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n10 + n22) = n15) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n10 + n22) = n15) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n15) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n15) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n15) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n10) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n10) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n10) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n18 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n10) * n1))) + n19)) → False)) → False) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n3) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n3 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n3 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n3) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n3) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n3) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n18 : Nat, ((n3 = (n18 + n18)) → False)) → False) → False) → (n15 = n17)) → ((((∀ n18 : Nat, ((n3 = (n18 + n18)) → False)) → False) → (n15 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n3) + n17) = n10) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n10 + n17) = n3) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n10 + n17) = n3) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n3) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n3) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n3) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n14)) → False)) → False) → False)) → False) → ((n12 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n6 + n7))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n5)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ n3))) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, ((∃ n22 : Nat, ((((∃ n23 : Nat, (((Nat.succ n2) + n23) = n15)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n15 + n23) = n2)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n15 + n23) = n2) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n2)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n2) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n2) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n15)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n15) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n15) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ ((((∃ n23 : Nat, (n15 = (n23 + n23))) → False) → (n20 = n22)) ∧ ((∃ n23 : Nat, (n15 = (n23 + n23))) → (n20 = 0))))) ∧ ((((∃ n22 : Nat, (((Nat.succ n15) + n22) = n10)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n10 + n22) = n15)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n10 + n22) = n15) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n15)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n15) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n15) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n10)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n10) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n10) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n18 = (n20 * n21)))))) ∧ (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n10) * n1))) + n19)))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n6)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n3)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, ((∃ n22 : Nat, ((((∃ n23 : Nat, (((Nat.succ n2) + n23) = n15)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n15 + n23) = n2)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n15 + n23) = n2) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n2)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n2) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n2) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n15)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n15) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n15) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ ((((∃ n23 : Nat, (n15 = (n23 + n23))) → False) → (n20 = n22)) ∧ ((∃ n23 : Nat, (n15 = (n23 + n23))) → (n20 = 0))))) ∧ ((((∃ n22 : Nat, (((Nat.succ n15) + n22) = n10)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n10 + n22) = n15)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n10 + n22) = n15) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n15)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n15) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n15) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n10)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n10) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n10) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n18 = (n20 * n21)))))) ∧ (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n10) * n1))) + n19)))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n3)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n3 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n3 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n3)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n3) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n3) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ ((((∃ n18 : Nat, (n3 = (n18 + n18))) → False) → (n15 = n17)) ∧ ((∃ n18 : Nat, (n3 = (n18 + n18))) → (n15 = 0))))) ∧ ((((∃ n17 : Nat, (((Nat.succ n3) + n17) = n10)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n10 + n17) = n3)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n10 + n17) = n3) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n3)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n3) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n3) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n13 = (n15 * n16)))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n14)))) ∧ (n12 = (n13 * n14)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → (n5 = (n6 + n7))))))))))))) :=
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
