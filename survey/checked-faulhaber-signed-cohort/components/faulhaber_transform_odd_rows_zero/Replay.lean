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
imp 301 8
= 12 2
imp 302 303
= 12 0
imp 301 305
imp 306 8
imp 304 307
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
all 543"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
+ 51 1
* 51 5
s 325
= 324 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 0
= 17 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
+ 229 1
= 340 326
imp 341 89
all 342
imp 343 89
+ 331 107
= 17 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
= 7 0
imp 353 89
all 354
imp 355 89
v n9
s 357
* 358 5
s 359
= 340 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 107
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
v n10
= 7 374
imp 375 89
all 376
imp 377 89
v n18
s 379
+ 380 1
v n13
= 381 382
imp 383 89
all 384
imp 385 89
imp 386 169
+ 382 1
= 388 379
imp 389 89
all 390
imp 391 89
v n16
+ 393 107
v n21
= 394 395
s 51
+ 397 1
= 398 326
imp 399 89
all 400
imp 401 89
+ 331 51
= 17 403
imp 404 89
all 405
imp 406 89
imp 407 89
imp 402 408
imp 409 89
v n26
= 155 411
imp 412 89
all 413
imp 414 89
* 154 5
s 416
+ 417 1
s 154
* 419 107
s 420
= 418 421
imp 422 89
all 423
imp 424 89
* 1 421
+ 426 416
= 122 427
imp 428 89
all 429
imp 430 89
imp 431 89
imp 425 432
imp 433 89
imp 275 434
imp 415 435
all 436
all 437
+ 209 1
v n24
s 440
* 441 5
s 442
= 439 443
imp 444 89
all 445
imp 446 89
* 1 443
+ 448 208
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 447 454
imp 455 89
imp 456 89
imp 438 457
imp 458 89
imp 459 89
imp 410 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
= 155 395
imp 469 89
all 470
imp 471 89
imp 472 435
all 473
all 474
v n19
s 476
* 477 5
s 478
= 207 479
imp 480 89
all 481
imp 482 89
* 1 479
+ 484 122
= 17 485
imp 486 89
all 487
imp 488 89
imp 489 89
imp 483 490
imp 491 89
imp 492 89
imp 475 493
imp 494 89
imp 495 89
imp 410 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 501 89
all 502
imp 503 89
v n8
= 155 505
imp 506 89
all 507
imp 508 89
imp 509 435
all 510
all 511
v n6
s 513
* 514 5
s 515
= 340 516
imp 517 89
all 518
imp 519 89
* 1 516
+ 521 107
= 17 522
imp 523 89
all 524
imp 525 89
imp 526 89
imp 520 527
imp 528 89
imp 529 89
imp 512 530
imp 531 89
imp 532 89
imp 410 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
* 59 122
= 542 17
imp 543 89
imp 541 544
imp 545 89
imp 546 89
imp 504 547
imp 548 89
imp 549 89
imp 468 550
imp 551 89
imp 552 89
imp 396 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 392 567
imp 568 89
imp 387 569
imp 570 89
+ 1 1
= 382 572
imp 573 89
all 574
imp 575 89
imp 576 89
= 17 1
imp 577 578
= 17 0
imp 576 580
imp 581 89
imp 579 582
imp 583 89
imp 584 89
imp 571 585
imp 586 89
imp 587 89
all 588
imp 589 89
v n12
s 591
+ 592 1
v n7
= 593 594
imp 595 89
all 596
imp 597 89
imp 598 169
+ 594 1
= 600 591
imp 601 89
all 602
imp 603 89
+ 374 107
v n15
= 605 606
v n20
= 155 608
imp 609 89
all 610
imp 611 89
imp 612 435
all 613
all 614
* 380 5
s 616
= 439 617
imp 618 89
all 619
imp 620 89
* 1 617
+ 622 208
= 17 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 621 628
imp 629 89
imp 630 89
imp 615 631
imp 632 89
imp 633 89
imp 410 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
= 155 606
imp 643 89
all 644
imp 645 89
imp 646 435
all 647
all 648
s 382
* 650 5
s 651
= 207 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 122
= 17 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 665 89
imp 649 666
imp 667 89
imp 668 89
imp 410 669
imp 670 89
imp 671 89
all 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 677 547
imp 678 89
imp 679 89
imp 642 680
imp 681 89
imp 682 89
imp 607 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 604 697
imp 698 89
imp 599 699
imp 700 89
= 107 59
imp 702 89
imp 701 703
imp 704 89
imp 705 89
imp 590 706
imp 707 89
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
* 209 393
s 715
= 7 716
imp 717 89
all 718
imp 719 89
v n17
* 1 716
+ 722 5
= 721 723
imp 724 89
all 725
imp 726 89
imp 727 89
imp 720 728
imp 729 89
= 17 59
imp 731 89
imp 730 732
imp 733 89
imp 734 89
imp 714 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 740 89
all 741
imp 742 89
s 18
+ 744 1
s 229
* 746 122
s 747
= 745 748
imp 749 89
all 750
imp 751 89
* 1 748
+ 753 18
= 208 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 752 759
imp 760 89
imp 761 89
imp 743 762
imp 763 89
imp 764 89
imp 304 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 378 773
all 774
imp 775 89
imp 373 776
imp 777 89
imp 778 89
imp 339 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 787 762
imp 788 89
imp 789 89
imp 304 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 356 798
all 799
imp 800 89
imp 352 801
imp 802 89
imp 803 89
imp 339 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
hyp
= 5 0
* 51 17
s 814
= 207 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 122
= 107 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
= 7 815
imp 829 89
all 830
imp 831 89
+ 820 5
= 107 833
imp 834 89
all 835
imp 836 89
imp 837 89
imp 832 838
imp 839 89
= 107 1
imp 840 841
imp 828 842
* 51 107
s 844
= 155 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 17
= 122 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
= 7 845
imp 859 89
all 860
imp 861 89
+ 850 5
= 122 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 862 868
imp 869 89
imp 870 99
imp 858 871
all 872
= 513 297
imp 874 89
all 875
imp 876 89
imp 877 89
imp 295 878
imp 879 89
= 513 309
imp 881 89
all 882
imp 883 89
imp 884 89
imp 308 885
imp 886 89
imp 887 99
imp 880 888
all 889
all 890
all 891
spec 322 5 812
spec 892 1 893
spec 320 0 894
spec 873 17 895
spec 843 0 896
mp 352 897 812
mp 339 898 812
intro 899
mp 800 812 812
intro 901
intro 902
mp 802 812 903
intro 904
dne 905
mp 800 900 906
intro 907
mp 352 812 812
intro 909
intro 910
mp 802 812 911
intro 912
dne 913
mp 352 908 914
intro 915
mp 803 812 812
intro 917
intro 918
mp 805 812 919
intro 920
dne 921
mp 803 916 922
intro 923
mp 339 812 812
intro 925
intro 926
mp 805 812 927
intro 928
dne 929
mp 339 924 930
intro 931
mp 806 932 812
mp 580 812 933
intro 934
gen 935
mp 808 812 936
intro 937
dne 938
mp 813 812 939
intro 940
gen 941
mp 811 812 942
intro 943
dne 944
intro 945
gen 946
gen 947
gen 948
gen 949
gen 950
intro 951
* 291 1
+ 953 5
= 954 208
imp 955 89
all 956
imp 957 89
imp 958 89
imp 308 959
imp 960 89
+ 953 17
= 962 208
imp 963 89
all 964
imp 965 89
imp 966 89
imp 295 967
imp 968 89
* 206 208
s 970
= 340 971
imp 972 89
all 973
imp 974 89
* 971 1
+ 976 107
= 977 513
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
= 7 971
imp 985 89
all 986
imp 987 89
+ 976 5
= 989 513
imp 990 89
all 991
imp 992 89
imp 993 89
imp 988 994
imp 995 89
imp 996 578
imp 984 997
* 209 513
s 999
= 155 1000
imp 1001 89
all 1002
imp 1003 89
* 1000 1
+ 1005 17
= 1006 594
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
= 7 1000
imp 1014 89
all 1015
imp 1016 89
+ 1005 5
= 1018 594
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1017 1023
imp 1024 89
imp 1025 99
imp 1013 1026
all 1027
= 235 505
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 233 1033
imp 1034 89
= 247 505
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 246 1040
imp 1041 89
imp 1042 99
imp 1035 1043
all 1044
all 1045
spec 259 122 812
spec 1046 261 1047
spec 1028 5 1048
spec 998 1 1049
* 1 971
+ 1051 5
= 513 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 988 1057
imp 1058 89
imp 1059 996
* 154 513
s 1061
= 7 1062
imp 1063 89
all 1064
imp 1065 89
* 1 1062
+ 1067 5
= 594 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1066 1073
imp 1074 89
* 1062 1
+ 1076 5
= 1077 594
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1066 1082
imp 1083 89
imp 1075 1084
all 1085
= 505 268
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 266 1091
imp 1092 89
= 277 505
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 266 1098
imp 1099 89
imp 1093 1100
all 1101
all 1102
spec 288 122 812
spec 1103 107 1104
spec 1086 17 1105
spec 1060 5 1106
mp 304 1107 812
mp 969 1050 1108
spec 1060 1 1106
mp 316 1110 812
mp 961 1109 1111
intro 1112
intro 1113
gen 1114
gen 1115
gen 1116
gen 1117
gen 1118
mp 323 952 1119
intro 1120
mp 266 812 812
intro 1122
intro 1123
mp 274 812 1124
intro 1125
dne 1126
mp 266 812 1127
mp 272 812 812
intro 1129
intro 1130
mp 274 812 1131
intro 1132
dne 1133
spec 964 1 812
* 291 5
+ 1136 17
= 1137 1
= 1 208
refl 122
law 1140
subst 1139 122 268 812 1141
= 1137 42
= 953 296
spec 66 262 812
spec 1144 1 1145
refl 277
law 1147
subst 1143 276 267 1146 1148
subst 1138 268 122 1142 1149
mp 278 1135 1150
intro 1151
mp 966 812 1152
intro 1153
gen 1154
mp 271 1134 1155
intro 1156
dne 1157
mp 281 1128 1158
intro 1159
intro 1160
gen 1161
gen 1162
gen 1163
gen 1164
mp 289 1121 1165
intro 1166
imp 219 89
all 1168
= 107 17
+ 214 17
= 215 1171
+ 1 122
+ 1 107
= 1173 1174
= 122 107
imp 1175 1176
+ 1 208
= 1178 13
= 208 5
imp 1179 1180
all 1181
spec 46 107 812
spec 1182 17 1183
spec 1177 214 1184
* 209 17
+ 1186 122
= 1187 1
= 513 1
* 209 1
+ 1190 107
+ 1186 107
= 1191 1192
= 1 5
= 1 17
= 8 107
imp 1196 89
all 1197
imp 1198 89
imp 1199 578
imp 116 1200
spec 197 5 812
spec 1201 1 1202
= 340 209
imp 1204 89
all 1205
imp 1206 89
= 207 514
imp 1208 89
all 1209
imp 1210 89
* 209 5
+ 1212 107
= 1213 513
+ 1190 122
= 1215 513
imp 1216 182
imp 1214 1217
imp 1211 1218
s 594
= 439 1220
imp 1221 89
all 1222
imp 1223 89
+ 515 122
= 1225 594
* 514 1
+ 1227 208
= 1228 594
imp 1229 182
imp 1226 1230
imp 1224 1231
all 1232
+ 514 1
s 505
= 1234 1235
imp 1236 89
all 1237
imp 1238 89
* 1220 5
+ 1240 208
= 1241 505
* 1220 1
+ 1243 17
= 1244 505
imp 1245 182
imp 1242 1246
imp 1239 1247
all 1248
all 1249
= 207 358
imp 1251 89
all 1252
imp 1253 89
* 1235 5
+ 1255 107
= 1256 357
* 1235 1
+ 1258 17
= 1259 357
imp 1260 182
imp 1257 1261
imp 1254 1262
all 1263
all 1264
all 1265
= 215 374
= 218 374
imp 1268 182
imp 1267 1269
imp 213 1270
all 1271
all 1272
all 1273
all 1274
spec 227 208 812
spec 1275 122 1276
spec 1266 17 1277
spec 1250 107 1278
spec 1233 1 1279
spec 1219 5 1280
mp 1207 1281 812
mp 219 1282 812
mp 216 1283 812
mp 103 1203 1284
= 439 514
imp 1286 89
all 1287
imp 1288 89
= 1187 513
= 1191 513
imp 1291 1199
imp 1290 1292
imp 1289 1293
= 1234 1220
imp 1295 89
all 1296
imp 1297 89
+ 515 208
= 1299 594
+ 1227 122
= 1301 594
imp 1302 182
imp 1300 1303
imp 1298 1304
all 1305
+ 1220 1
= 1307 1235
imp 1308 89
all 1309
imp 1310 89
+ 1240 513
= 1312 505
imp 1313 1246
imp 1311 1314
all 1315
all 1316
spec 1266 107 1277
spec 1317 17 1318
spec 1306 5 1319
spec 1294 1 1320
mp 213 1321 812
mp 216 1322 812
mp 219 1323 812
mp 182 1285 1324
refl 5
law 1326
subst 1195 5 1 1325 1327
refl 1
law 1329
subst 1194 1 5 1328 1330
refl 1171
law 1332
subst 1193 5 1 1331 1333
= 1 1213
refl 218
law 1336
subst 1335 218 208 812 1337
subst 1189 218 1171 1334 1338
subst 1188 208 1171 1339 812
mp 1172 1185 1340
mp 1170 812 1341
intro 1342
gen 1343
mp 1169 812 1344
intro 1345
dne 1346
mp 37 812 1347
intro 1348
gen 1349
mp 238 812 1350
intro 1351
dne 1352
intro 1353
mp 251 812 812
intro 1355
intro 1356
mp 253 812 1357
intro 1358
dne 1359
mp 251 1354 1360
intro 1361
mp 246 812 812
intro 1363
intro 1364
mp 253 812 1365
intro 1366
dne 1367
mp 246 1362 1368
intro 1369
mp 254 1370 812
intro 1371
mp 239 812 812
intro 1373
intro 1374
mp 241 812 1375
intro 1376
dne 1377
mp 239 1372 1378
intro 1379
mp 233 812 812
intro 1381
intro 1382
mp 241 812 1383
intro 1384
dne 1385
mp 233 1380 1386
intro 1387
mp 242 1388 812
intro 1389
intro 1390
gen 1391
gen 1392
gen 1393
gen 1394
mp 260 1167 1395
intro 1396
s 1187
+ 1398 1
= 1399 1187
imp 1400 89
all 1401
imp 1402 89
spec 167 215 812
+ 1213 1
= 1405 1187
imp 1406 89
all 1407
imp 1408 89
= 1399 1213
imp 1410 89
all 1411
imp 1412 89
* 514 107
+ 1414 208
s 1415
+ 1416 1
* 514 17
+ 1418 122
= 1417 1419
imp 1420 89
all 1421
imp 1422 89
+ 1419 1
= 1424 5
imp 1425 89
all 1426
imp 1427 89
= 1417 5
imp 1429 89
all 1430
imp 1431 89
imp 1428 1432
imp 1423 1433
* 1220 122
+ 1435 513
s 1436
+ 1437 1
= 1438 17
imp 1439 89
all 1440
imp 1441 89
= 1438 5
imp 1443 89
all 1444
imp 1445 89
imp 103 1446
imp 1442 1447
all 1448
s 215
spec 120 1450 812
spec 1449 218 1451
spec 1434 215 1452
+ 1186 209
+ 1454 1
= 1455 1213
imp 1456 89
all 1457
imp 1458 89
= 1399 1454
imp 1460 89
all 1461
imp 1462 89
+ 1414 514
= 1417 1464
imp 1465 89
all 1466
imp 1467 89
+ 1464 1
= 1469 5
imp 1470 89
all 1471
imp 1472 89
imp 1473 1432
imp 1468 1474
+ 214 206
spec 1449 1476 1451
spec 1475 218 1477
+ 1186 206
+ 1479 1
= 1480 1454
imp 1481 89
all 1482
imp 1483 89
= 1399 1479
imp 1485 89
all 1486
imp 1487 89
+ 1414 209
= 1417 1489
imp 1490 89
all 1491
imp 1492 89
+ 1489 1
= 1494 5
imp 1495 89
all 1496
imp 1497 89
imp 1498 1432
imp 1493 1499
+ 214 229
spec 1449 1501 1451
spec 1500 1476 1502
= 1450 1501
= 1398 1
imp 1505 1432
spec 105 1450 812
spec 1506 1501 1507
= 1 1479
addS 214 107
law 1510
refl 1501
law 1512
subst 1509 1501 1450 1511 1513
mp 1504 1508 1514
mp 1488 1503 1515
+ 1186 1
= 1517 1186
imp 1518 89
all 1519
imp 1520 89
+ 1414 1
= 1522 1414
imp 1523 89
all 1524
imp 1525 89
= 439 5
imp 1527 89
all 1528
imp 1529 89
+ 1414 5
= 1494 1531
imp 1532 89
all 1533
imp 1534 89
imp 1530 1535
imp 1526 1536
+ 1435 1
= 1538 1435
imp 1539 89
all 1540
imp 1541 89
+ 1435 17
+ 1543 1
+ 1435 5
= 1544 1545
imp 1546 89
all 1547
imp 1548 89
imp 103 1549
imp 1542 1550
all 1551
* 1235 208
+ 1553 1
= 1554 107
imp 1555 89
all 1556
imp 1557 89
+ 1553 17
+ 1559 1
= 1560 130
imp 1561 89
all 1562
imp 1563 89
imp 103 1564
imp 1558 1565
all 1566
all 1567
spec 139 214 812
spec 1568 214 1569
spec 1552 229 1570
spec 1537 206 1571
spec 92 214 812
mp 1521 1572 1573
mp 213 1574 812
mp 1484 1516 1575
mp 1463 1478 1576
+ 1212 1
= 1578 1213
imp 1579 89
all 1580
imp 1581 89
= 1455 1212
imp 1583 89
all 1584
imp 1585 89
= 1469 1418
imp 1587 89
all 1588
imp 1589 89
+ 1418 1
= 1591 5
imp 1592 89
all 1593
imp 1594 89
imp 1595 1473
imp 1590 1596
+ 1435 1220
+ 1598 1
= 1599 17
imp 1600 89
all 1601
imp 1602 89
= 1599 5
imp 1604 89
all 1605
imp 1606 89
imp 103 1607
imp 1603 1608
all 1609
spec 120 1476 812
spec 1610 217 1611
spec 1597 218 1612
* 209 154
+ 1614 1
= 1615 1212
imp 1616 89
all 1617
imp 1618 89
= 1455 1614
imp 1620 89
all 1621
imp 1622 89
* 514 229
= 1469 1624
imp 1625 89
all 1626
imp 1627 89
+ 1624 1
= 1629 5
imp 1630 89
all 1631
imp 1632 89
imp 1633 1473
imp 1628 1634
* 206 6
spec 1610 1636 1611
spec 1635 217 1637
= 1476 1636
= 1454 1
imp 1640 1473
spec 105 1476 812
spec 1641 1636 1642
= 1 1614
mulS 206 5
law 1645
refl 1636
law 1647
subst 1644 1636 1476 1646 1648
mp 1639 1643 1649
mp 1623 1638 1650
= 439 209
imp 1652 89
all 1653
imp 1654 89
= 1234 514
imp 1656 89
all 1657
imp 1658 89
= 340 5
imp 1660 89
all 1661
imp 1662 89
= 1629 515
imp 1664 89
all 1665
imp 1666 89
imp 1663 1667
imp 1659 1668
= 1307 1220
imp 1670 89
all 1671
imp 1672 89
* 1220 17
+ 1674 1
= 1675 1240
imp 1676 89
all 1677
imp 1678 89
imp 103 1679
imp 1673 1680
all 1681
+ 1235 1
= 1683 107
imp 1684 89
all 1685
imp 1686 89
* 1235 17
+ 1688 1
= 1689 143
imp 1690 89
all 1691
imp 1692 89
imp 103 1693
imp 1687 1694
all 1695
all 1696
spec 152 206 812
spec 1697 206 1698
spec 1682 6 1699
spec 1669 1 1700
spec 92 206 812
mp 1655 1701 1702
mp 190 1703 812
mp 1619 1651 1704
mp 1586 1613 1705
= 218 218
spec 1580 17 812
mp 1707 1708 1337
intro 1709
mp 1582 1706 1710
mp 1459 1577 1711
mp 1413 1453 1712
= 218 215
= 1213 1
imp 1715 1428
spec 105 218 812
spec 1716 215 1717
= 1 1187
refl 215
law 1720
subst 1719 215 208 812 1721
subst 1715 208 215 1722 812
mp 1714 1718 1723
mp 1409 1713 1724
mp 1403 1404 1725
intro 1726
imp 182 89
spec 204 1 812
spec 203 5 1729
mp 1728 1730 812
mp 190 1727 1731
intro 1732
dne 1733
intro 1734
intro 1735
intro 1736
gen 1737
gen 1738
gen 1739
gen 1740
gen 1741
gen 1742
mp 228 1397 1743
intro 1744
imp 1194 89
spec 193 1 812
spec 192 5 1747
imp 116 89
imp 1749 1199
spec 184 5 812
spec 1750 1 1751
mp 178 1752 812
mp 182 1748 1753
imp 578 116
spec 105 5 812
spec 1755 1 1756
subst 1194 1 5 812 1330
mp 99 1757 1758
mp 103 812 1759
intro 1760
mp 1746 1754 1761
intro 1762
gen 1763
gen 1764
mp 205 1745 1765
intro 1766
= 155 17
imp 1768 89
all 1769
imp 1770 89
spec 167 5 812
= 340 17
imp 1773 89
all 1774
imp 1775 89
imp 103 1663
imp 1776 1777
= 207 17
imp 1779 89
all 1780
imp 1781 89
= 207 5
imp 1783 89
all 1784
imp 1785 89
imp 103 1786
imp 1782 1787
all 1788
spec 120 6 812
spec 1789 1 1790
spec 1778 5 1791
imp 578 89
imp 1793 1663
imp 116 1794
spec 193 5 812
spec 1795 1 1796
mp 103 1797 812
mp 186 1798 812
mp 190 1792 1799
mp 182 1800 812
mp 1771 1772 1801
intro 1802
dne 1803
intro 1804
intro 1805
gen 1806
gen 1807
mp 198 1767 1808
intro 1809
spec 176 1 812
mp 170 1811 812
= 207 107
imp 1813 89
all 1814
imp 1815 89
spec 1814 1 812
+ 206 5
= 1818 1
= 1 107
= 1 128
refl 130
law 1822
subst 1821 130 17 812 1823
refl 17
law 1825
subst 1820 17 130 1824 1826
= 1818 123
subst 1195 5 171 812 1327
+ 51 1174
+ 107 171
+ 122 6
= 1 1832
= 1832 1
+ 107 324
+ 51 5
+ 122 1836
= 1837 1
+ 51 108
+ 122 5
+ 51 1840
= 1841 324
= 123 1173
spec 15 107 812
spec 1843 1 1844
refl 1839
law 1846
subst 1842 108 1174 1845 1847
+ 122 324
+ 51 123
= 1849 1850
+ 208 8
+ 208 1
+ 5 1853
= 1852 1854
all 1855
spec 34 107 812
spec 1856 51 1857
spec 1851 1 1858
subst 1838 1839 1830 1848 1859
= 1832 123
= 6 1
+ 1 51
spec 15 1 812
spec 14 51 1864
+ 5 51
= 1 1866
= 1866 1
+ 1 0
s 1869
+ 5 0
s 1871
= 1872 171
add0 1
law 1874
refl 1870
law 1876
subst 1873 1869 1 1875 1877
addS 1 0
law 1879
subst 1868 1870 171 1878 1880
refl 1863
law 1882
subst 1867 1863 171 1881 1883
subst 1862 1863 324 1865 1884
refl 1831
law 1886
subst 1861 171 324 1885 1887
subst 1834 1835 1830 1860 1888
subst 1833 1831 1830 1889 1887
+ 51 107
+ 1891 1
+ 51 122
+ 1893 5
= 1894 1
+ 1893 1
= 1896 1850
+ 1836 1
+ 51 8
= 1898 1899
all 1900
spec 23 51 812
spec 1901 107 1902
spec 1897 1 1903
subst 1895 1839 1830 1848 1904
= 1818 13
= 206 1
+ 107 51
spec 1843 51 1844
+ 122 51
= 1 1910
= 1910 1
+ 107 0
s 1913
+ 122 0
s 1915
= 1916 171
add0 107
law 1918
refl 1914
law 1920
subst 1917 1913 107 1919 1921
addS 107 0
law 1923
subst 1912 1914 229 1922 1924
refl 1908
law 1926
subst 1911 1908 229 1925 1927
subst 1907 1908 1891 1909 1928
refl 340
law 1930
subst 1906 229 1891 1929 1931
subst 1819 1892 1830 1905 1932
subst 1819 1830 1831 1890 1933
subst 1828 171 5 1829 1934
subst 1819 130 17 1827 1935
mp 1773 1817 1936
intro 1937
mp 1816 812 1938
intro 1939
gen 1940
mp 174 1812 1941
intro 1942
dne 1943
mp 1776 812 1944
intro 1945
= 107 108
subst 1194 1 0 812 1330
= 1 1913
+ 17 0
add0 17
law 1951
refl 1950
law 1953
subst 1949 1950 17 1952 1954
subst 1947 0 1 1948 1955
subst 841 25 5 812 1956
mp 37 812 1957
intro 1958
dne 1959
mp 1776 812 1960
intro 1961
mp 170 1946 1962
intro 1963
dne 1964
mp 1776 812 1965
intro 1966
gen 1967
mp 102 812 1968
intro 1969
dne 1970
intro 1971
intro 1972
gen 1973
gen 1974
mp 194 1810 1975
intro 1976
imp 190 89
= 8 154
imp 1979 89
all 1980
imp 1981 89
imp 1978 1982
all 1983
imp 184 1984
all 1985
imp 97 89
= 8 0
imp 1988 89
all 1989
imp 1990 89
imp 1987 1991
all 1992
ind 184
spec 97 1 812
mp 97 812 1995
intro 1996
dne 1997
intro 1998
gen 1999
mp 1993 1994 2000
= 25 229
imp 2002 89
all 2003
imp 2004 89
= 8 206
imp 2006 89
all 2007
imp 2008 89
spec 161 1 812
spec 160 17 2010
= 123 5
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
= 8 122
imp 2017 89
all 2018
imp 2019 89
imp 2016 2020
spec 2021 1 812
= 207 6
imp 2023 89
all 2024
imp 2025 89
imp 2015 2026
spec 161 17 812
spec 2027 1 2028
mp 116 2029 812
subst 1786 171 5 1829 2030
mp 1776 812 2031
intro 2032
mp 1749 2022 2033
mp 1199 2011 2034
subst 2009 171 5 1829 2035
mp 2005 812 2036
intro 2037
gen 2038
mp 174 1812 2039
intro 2040
dne 2041
mp 1982 812 2042
intro 2043
= 8 229
imp 2045 89
all 2046
imp 2047 89
spec 97 6 812
subst 2048 0 1 1948 2049
mp 1982 812 2050
intro 2051
mp 170 2044 2052
intro 2053
dne 2054
intro 2055
gen 2056
intro 2057
gen 2058
mp 1986 2001 2059
mp 185 1977 2060
intro 2061
= 171 0
imp 2063 89
= 6 171
imp 2065 89
all 2066
imp 2067 89
imp 2064 2068
imp 176 2069
all 2070
= 0 0
imp 2072 89
= 0 171
imp 2074 89
all 2075
imp 2076 89
imp 2073 2077
ind 176
refl 0
law 2080
mp 2072 812 2081
intro 2082
dne 2083
intro 2084
mp 2078 2079 2085
= 171 171
spec 2066 1 812
refl 171
law 2089
mp 2087 2088 2090
intro 2091
intro 2092
intro 2093
gen 2094
mp 2071 2086 2095
mp 177 2062 2096
intro 2097
nz 1
law 2099
+ 5 171
= 2101 1871
+ 1 6
= 2103 1869
= 6 0
imp 2104 2105
+ 1 154
= 2107 13
= 154 5
imp 2108 2109
all 2110
spec 46 171 812
spec 2111 0 2112
spec 2106 5 2113
+ 17 6
= 2115 1
+ 154 5
= 2117 1
= 1 1950
add0 5
law 2120
refl 1871
law 2122
subst 2119 1871 5 2121 2123
subst 2118 5 1871 2124 812
+ 51 13
= 1 2117
+ 51 17
+ 2128 5
= 2129 1
+ 51 18
= 2131 324
= 25 42
spec 15 5 812
spec 2133 1 2134
refl 1899
law 2136
subst 2132 8 13 2135 2137
+ 2128 1
+ 51 25
= 2139 2140
spec 1901 5 1902
spec 2141 1 2142
subst 2130 1899 2126 2138 2143
= 2117 13
= 154 1
spec 2133 51 2134
+ 17 51
= 1 2148
= 2148 1
s 1950
= 2151 171
refl 1872
law 2153
subst 2152 1871 5 2121 2154
addS 5 0
law 2156
subst 2150 1872 6 2155 2157
refl 1866
law 2159
subst 2149 1866 6 2158 2160
subst 2146 1866 1836 2147 2161
refl 7
law 2163
subst 2145 6 1836 2162 2164
subst 2118 1898 2126 2144 2165
subst 2127 7 2126 2166 2164
+ 5 324
+ 17 1836
= 2169 1
+ 17 324
= 2171 2140
+ 107 8
+ 5 108
= 2173 2174
all 2175
spec 34 5 812
spec 2176 51 2177
spec 2172 1 2178
subst 2170 1899 2126 2138 2179
= 2115 25
refl 2101
law 2182
subst 2181 171 324 1885 2183
subst 2116 2168 2126 2180 2184
subst 2116 2126 7 2167 2185
subst 2116 7 1871 2125 2186
mp 2102 2114 2187
mp 2063 2100 2188
mp 89 812 2189
intro 2190
gen 2191
mp 165 812 2192
intro 2193
dne 2194
intro 2195
gen 2196
mp 168 2098 2197
intro 2198
= 340 154
imp 2200 89
all 2201
imp 2202 89
spec 2201 1 812
+ 229 5
= 2205 171
= 1 130
refl 25
law 2208
subst 2207 25 5 812 2209
subst 1195 5 25 2210 1327
= 2205 1
+ 51 42
s 25
s 130
= 1 2215
= 2215 1
+ 42 51
+ 5 107
+ 2219 51
= 2220 1
+ 1 2128
= 2168 1899
spec 34 1 812
spec 33 51 2224
spec 2223 17 2225
+ 1 2148
+ 5 1908
= 2228 8
= 108 1174
spec 15 17 812
spec 2230 51 2231
refl 2227
law 2233
subst 2229 2148 2128 2232 2234
+ 2219 1
= 2236 2174
spec 23 1 812
spec 22 17 2238
spec 2237 51 2239
subst 2221 2227 2222 2235 2240
subst 2221 2222 2213 2226 2241
s 42
= 1 2220
+ 42 0
s 2245
+ 2219 0
s 2247
= 2248 171
add0 42
law 2250
refl 2246
law 2252
subst 2249 2245 42 2251 2253
addS 42 0
law 2255
subst 2221 2246 2243 2254 2256
refl 2218
law 2258
subst 2244 2218 2243 2257 2259
= 2215 171
spec 2230 1 2231
refl 2214
law 2263
subst 2261 25 42 2262 2264
subst 2217 2243 2218 2260 2265
subst 2217 2218 2213 2242 2266
subst 2216 2214 2213 2267 2264
+ 1891 5
= 2269 1
+ 51 130
= 2271 324
refl 2140
law 2273
subst 2272 25 42 2262 2274
= 1892 1839
spec 1901 17 1902
spec 2276 1 2277
subst 2270 2140 2213 2275 2278
= 2205 13
= 229 1
= 1 1908
= 1908 1
= 1914 171
refl 2151
law 2285
subst 2284 1950 17 1952 2286
addS 17 0
law 2288
subst 2283 2151 154 2287 2289
refl 2148
law 2291
subst 2282 2148 154 2290 2292
subst 2281 2148 2128 2232 2293
refl 155
law 2295
subst 2280 154 2128 2294 2296
subst 2212 2139 2213 2279 2297
subst 2212 2213 2214 2268 2298
subst 2206 25 5 2211 2299
mp 156 2204 2300
intro 2301
mp 2203 812 2302
intro 2303
gen 2304
mp 102 812 2305
intro 2306
dne 2307
intro 2308
gen 2309
gen 2310
mp 162 2199 2311
intro 2312
* 208 107
+ 2314 1
= 2315 141
imp 2316 89
all 2317
imp 2318 89
* 513 122
+ 2320 1
= 2321 2314
imp 2322 89
all 2323
imp 2324 89
* 5 107
* 122 1
+ 2326 2327
+ 2314 2328
= 2329 141
spec 2323 2328 812
* 17 122
+ 2332 64
+ 2320 2333
* 1 107
= 2334 2335
+ 208 5
+ 513 17
= 1 2338
refl 2337
law 2340
subst 2339 2337 122 812 2341
subst 1139 122 2337 2342 1141
* 2338 5
+ 2332 2344
+ 2320 2345
* 2338 1
= 2346 2347
= 1 1840
refl 108
law 2350
subst 2349 108 17 812 2351
subst 1820 17 108 2352 1826
= 2346 1
* 1 208
* 107 208
+ 2326 2356
+ 2355 2357
+ 64 2358
* 2337 108
* 2338 1840
= 1 2361
= 2361 1
+ 5 208
* 2364 1174
+ 17 513
+ 5 122
* 2366 2367
= 2368 1
+ 64 2326
+ 2355 2356
+ 2370 2371
* 5 17
+ 2373 2332
* 5 513
* 122 513
+ 2375 2376
+ 2374 2377
= 2378 1
+ 2326 2371
+ 64 2380
+ 2332 2377
+ 2373 2382
+ 2373 1
= 2383 2384
+ 2375 1
+ 2332 2386
+ 2332 1
+ 2375 2388
= 2387 2389
+ 2356 8
+ 2356 1
+ 5 2392
= 2391 2393
all 2394
spec 34 2326 812
spec 2395 2355 2396
spec 2390 2356 2397
refl 2381
law 2399
subst 2385 2380 2358 2398 2400
+ 2374 1
+ 2373 2388
= 2402 2403
* 17 107
+ 2405 5
+ 2406 1
+ 2405 8
= 2407 2408
all 2409
spec 23 64 812
spec 2410 2326 2411
spec 2404 2371 2412
subst 2379 2381 2359 2401 2413
* 5 1174
* 208 1174
+ 2415 2416
* 17 2367
* 513 2367
+ 2418 2419
= 2420 1
+ 2370 2416
+ 2374 2419
= 2423 2402
= 2419 1
* 208 1
+ 2426 2314
* 513 5
+ 2428 2320
= 2429 1
+ 2355 2314
+ 2375 2320
= 2432 2386
* 513 1
* 1 513
= 2434 2435
spec 66 208 812
spec 2436 107 2437
refl 2431
law 2439
subst 2433 2314 2356 2438 2440
+ 1 2320
= 2429 2442
spec 2436 1 2437
refl 2427
law 2445
subst 2443 2426 2355 2444 2446
subst 2430 2431 2371 2441 2447
* 513 8
+ 2428 2434
= 2449 2450
* 594 8
* 594 5
* 594 1
+ 2453 2454
= 2452 2455
all 2456
spec 74 208 812
spec 2457 1 2458
spec 2451 107 2459
subst 2425 2427 2371 2448 2460
refl 2422
law 2462
subst 2424 2416 2371 2461 2463
+ 1 2419
= 2420 2465
= 2418 1
+ 59 2326
+ 69 2332
+ 1 2332
= 2469 2470
* 1 17
= 70 2472
spec 66 5 812
spec 2473 1 2474
refl 2468
law 2476
subst 2471 59 64 2475 2477
* 107 8
* 107 1
+ 143 2480
= 2479 2481
all 2482
spec 74 5 812
spec 2483 1 2484
spec 72 107 2485
subst 2467 2468 2370 2478 2486
refl 2417
law 2488
subst 2466 2415 2370 2487 2489
subst 2421 2422 2372 2464 2490
* 2366 1
+ 70 2434
= 2492 2493
* 130 1
+ 2480 59
= 2495 2496
all 2497
spec 80 5 812
spec 2498 208 2499
spec 2494 1174 2500
subst 2369 2417 2372 2491 2501
subst 2369 2372 2359 2414 2502
* 2364 108
* 2366 1840
= 2505 2492
refl 2504
law 2507
subst 2506 108 1174 1845 2508
* 1 1840
= 2361 2510
+ 513 1
+ 1 513
= 2512 2513
spec 15 208 812
spec 2514 5 2515
refl 2360
law 2517
subst 2511 2337 2364 2516 2518
subst 2363 2504 2365 2509 2519
subst 2363 2365 2359 2503 2520
subst 2362 2360 2359 2521 2518
+ 2355 2326
+ 64 2523
+ 2356 2524
+ 2375 2332
+ 2373 2526
+ 2376 2527
= 2528 1
+ 2356 2523
+ 64 2530
+ 2376 2526
+ 2373 2532
= 2533 2384
= 2532 1
+ 2356 2326
+ 2355 2536
+ 2376 2332
+ 2375 2538
= 2539 2386
+ 2376 1
+ 1 2376
= 2541 2542
spec 15 2356 812
spec 2543 2326 2544
refl 2537
law 2546
subst 2540 2536 2357 2545 2547
+ 2376 2386
+ 2375 2541
= 2549 2550
* 208 594
+ 2552 8
+ 2552 1
+ 5 2554
= 2553 2555
all 2556
spec 34 2356 812
spec 2557 2355 2558
spec 2551 2326 2559
subst 2535 2537 2358 2548 2560
refl 2531
law 2562
subst 2534 2530 2358 2561 2563
+ 2376 2384
+ 2373 2541
= 2565 2566
spec 2557 64 2558
spec 2567 2523 2568
subst 2529 2531 2359 2564 2569
* 2337 1
+ 2326 2571
+ 2356 2572
+ 2376 2345
= 2574 2541
= 2345 1
+ 64 2355
+ 2326 2577
+ 2373 2375
+ 2332 2579
= 2580 1
+ 2326 2355
+ 64 2582
+ 2332 2375
+ 2373 2584
= 2585 2384
= 2388 2470
spec 15 2326 812
spec 2587 2355 2588
refl 2583
law 2590
subst 2586 2582 2523 2589 2591
+ 2332 2384
= 2593 2403
spec 2395 64 2396
spec 2594 2355 2595
subst 2581 2583 2524 2592 2596
= 2345 2388
= 2344 1
* 2364 1
* 2366 5
= 2601 1
+ 59 2426
+ 69 2428
= 2604 1
+ 64 2426
+ 2373 2428
= 2607 2384
refl 2606
law 2609
subst 2608 2426 2355 2444 2610
+ 1 2428
= 2604 2612
refl 2603
law 2614
subst 2613 59 64 2475 2615
subst 2605 2606 2577 2611 2616
spec 2494 1 2500
subst 2602 2603 2577 2617 2618
= 2344 64
refl 2571
law 2621
subst 2620 2337 2364 2516 2622
subst 2599 2600 2577 2619 2623
refl 2572
law 2625
subst 2598 2571 2577 2624 2626
subst 2576 2578 2524 2597 2627
refl 2573
law 2629
subst 2575 2572 2524 2628 2630
+ 1 2345
= 2346 2632
+ 2314 2572
refl 2634
law 2635
subst 2633 2314 2356 2438 2636
subst 2354 2573 2525 2631 2637
subst 2354 2525 2359 2570 2638
subst 2354 2359 2360 2522 2639
subst 2348 108 17 2353 2640
subst 2336 2337 122 2343 2641
mp 2330 2331 2642
intro 2643
mp 2325 812 2644
intro 2645
gen 2646
mp 111 812 2647
intro 2648
dne 2649
mp 2319 812 2650
intro 2651
gen 2652
mp 126 812 2653
intro 2654
dne 2655
intro 2656
intro 2657
gen 2658
gen 2659
gen 2660
gen 2661
mp 153 2313 2662
intro 2663
+ 208 107
+ 2665 1
= 2666 128
imp 2667 89
all 2668
imp 2669 89
+ 513 122
+ 2671 1
= 2672 2665
imp 2673 89
all 2674
imp 2675 89
+ 2665 8
= 2677 128
spec 2674 8 812
+ 2671 18
= 2680 1174
+ 2338 1
= 2680 2682
= 2680 1
+ 107 208
+ 5 2685
+ 1 2686
+ 2337 108
+ 2338 1840
= 1 2689
= 2689 1
+ 2364 1174
+ 2366 2367
= 2693 1
+ 1 2685
+ 5 2695
spec 2176 1 2177
spec 32 2685 2697
+ 208 1174
+ 5 2699
+ 513 2367
+ 17 2701
= 2702 25
= 2701 1
+ 1 2665
+ 5 2671
= 2706 8
spec 2514 107 2515
refl 2705
law 2709
subst 2707 2665 2685 2708 2710
+ 513 8
+ 5 2512
= 2712 2713
+ 594 8
+ 5 600
= 2715 2716
all 2717
spec 34 208 812
spec 2718 1 2719
spec 2714 107 2720
subst 2704 2705 2695 2711 2721
refl 2700
law 2723
subst 2703 2699 2695 2722 2724
+ 2366 1
+ 17 2512
= 2726 2727
+ 130 1
= 2729 2173
all 2730
spec 23 5 812
spec 2731 208 2732
spec 2728 1174 2733
subst 2694 2700 2696 2725 2734
subst 2694 2696 2687 2698 2735
+ 2364 108
+ 2366 1840
= 2738 2726
refl 2737
law 2740
subst 2739 108 1174 1845 2741
+ 1 1840
= 2689 2743
refl 2688
law 2745
subst 2744 2337 2364 2516 2746
subst 2691 2737 2692 2742 2747
subst 2691 2692 2687 2736 2748
subst 2690 2688 2687 2749 2746
+ 2685 13
+ 122 513
+ 5 17
+ 2752 2753
= 2754 1
+ 1 2364
+ 107 2756
+ 5 2366
+ 122 2758
= 2759 1
+ 107 2364
+ 1 2761
+ 122 2366
+ 5 2763
= 2764 8
+ 122 25
+ 17 123
= 2766 2767
spec 1856 5 1857
spec 2768 208 2769
refl 2762
law 2771
subst 2765 2761 2686 2770 2772
+ 122 8
+ 5 123
= 2774 2775
spec 1856 1 1857
spec 2776 2364 2777
subst 2760 2762 2687 2773 2778
+ 208 13
+ 107 2780
+ 513 2753
+ 122 2782
= 2783 123
= 2782 1
+ 1 2337
+ 5 2338
= 2787 8
refl 2786
law 2789
subst 2788 2337 2364 2516 2790
spec 2714 5 2720
subst 2785 2786 2756 2791 2792
refl 2781
law 2794
subst 2784 2780 2756 2793 2795
+ 2752 1
+ 122 2512
= 2797 2798
+ 2337 1
= 2800 1852
all 2801
spec 23 107 812
spec 2802 208 2803
spec 2799 13 2804
subst 2755 2781 2757 2796 2805
subst 2755 2757 2687 2779 2806
+ 2685 8
+ 2752 18
= 2809 2797
refl 2808
law 2811
subst 2810 8 13 2135 2812
+ 1 18
= 2680 2814
refl 2677
law 2816
subst 2815 2665 2685 2708 2817
subst 2684 2808 2751 2813 2818
subst 2684 2751 2687 2807 2819
subst 2684 2687 2688 2750 2820
subst 2683 108 17 2353 2821
subst 2681 2337 122 2343 2822
mp 2678 2679 2823
intro 2824
mp 2676 812 2825
intro 2826
gen 2827
mp 111 812 2828
intro 2829
dne 2830
mp 2670 812 2831
intro 2832
gen 2833
mp 126 812 2834
intro 2835
dne 2836
intro 2837
intro 2838
gen 2839
gen 2840
gen 2841
gen 2842
mp 140 2664 2843
intro 2844
= 123 17
imp 2846 89
all 2847
imp 2848 89
= 1853 107
imp 2850 89
all 2851
imp 2852 89
= 2774 17
spec 2851 8 812
+ 208 18
= 2856 1
= 2856 13
= 1 122
+ 208 17
= 1 2860
refl 1840
law 2862
subst 2861 1840 107 812 2863
refl 107
law 2865
subst 2859 107 1840 2864 2866
+ 1 2367
+ 1840 1
+ 2860 5
= 1 2870
= 2870 1
+ 2367 1
+ 17 208
+ 2874 5
= 2875 1
+ 5 1173
spec 32 122 2697
+ 17 2337
= 2879 25
= 1853 1178
spec 15 122 812
spec 2881 1 2882
refl 2775
law 2884
subst 2880 123 1173 2883 2885
+ 2874 1
+ 17 1853
= 2887 2888
spec 2731 122 2732
spec 2889 1 2890
subst 2876 2775 2877 2886 2891
subst 2876 2877 2868 2878 2892
= 2870 13
spec 2881 5 2882
refl 2869
law 2896
subst 2894 1840 2367 2895 2897
subst 2872 2873 2868 2893 2898
subst 2871 2869 2868 2899 2897
+ 122 13
+ 208 2753
= 2902 1
+ 5 2860
= 2904 8
refl 2743
law 2906
subst 2905 1840 2367 2895 2907
all 2714
spec 34 122 812
spec 2909 1 2910
spec 1855 5 2911
subst 2903 2743 2868 2908 2912
= 2856 1853
refl 2774
law 2915
subst 2914 8 13 2135 2916
subst 2857 2901 2868 2913 2917
subst 2857 2868 2869 2900 2918
subst 2858 1840 107 2867 2919
subst 2857 108 17 2353 2920
mp 2854 2855 2921
intro 2922
mp 2853 812 2923
intro 2924
gen 2925
mp 111 812 2926
intro 2927
dne 2928
mp 2849 812 2929
intro 2930
gen 2931
mp 111 812 2932
intro 2933
dne 2934
intro 2935
intro 2936
gen 2937
gen 2938
gen 2939
mp 121 2845 2940
intro 2941
= 1871 1
spec 101 0 812
= 1950 1
subst 2945 5 1 812 2121
mp 2943 2944 2946
intro 2947
intro 2948
gen 2949
gen 2950
mp 106 2942 2951
intro 2952
spec 95 1 812
spec 3 1 812
mp 3 2954 2955
intro 2956
gen 2957
mp 98 2953 2958
intro 2959
= 1869 1
spec 90 0 812
mp 2961 2962 1875
intro 2963
gen 2964
mp 93 2960 2965
intro 2966
* 69 171
* 5 171
* 17 2969
= 2968 2970
imp 84 2971
all 2972
* 59 0
* 1 0
* 5 2975
= 2974 2976
ind 84
* 69 0
= 2979 1
= 0 1
* 5 0
* 17 0
= 2983 70
= 1 2982
mul0 1
law 2986
refl 2975
law 2988
subst 2985 2975 0 2987 2989
refl 2982
law 2991
subst 2984 0 2975 2990 2992
= 1 2983
mul0 5
law 2995
subst 2994 2982 0 2996 2992
subst 2981 2982 2976 2993 2997
mul0 59
law 2999
subst 2980 0 2976 2998 3000
mp 2977 2978 3001
* 107 17
* 3003 6
= 3004 1
+ 82 69
* 3003 5
+ 3007 3003
= 3008 1
+ 83 69
* 107 69
+ 3011 3003
= 3012 1
+ 59 5
* 17 3014
+ 69 17
* 107 3016
= 3017 2480
* 17 6
= 1 3019
mulS 5 1
law 3021
refl 2969
law 3023
subst 3020 2969 3014 3022 3024
refl 3015
law 3026
subst 3018 3014 2969 3025 3027
= 1 3017
+ 69 1
* 107 3030
+ 3011 2480
= 3031 3032
* 122 8
* 122 5
+ 3035 2327
= 3034 3036
all 3037
spec 74 17 812
spec 3038 59 3039
spec 3033 5 3040
subst 3029 3015 3010 3041 3027
subst 3013 3015 2970 3028 3042
+ 1 3003
= 3008 3044
refl 3006
law 3046
subst 3045 82 83 812 3047
subst 3009 3010 2970 3043 3048
mulS 69 1
law 3050
subst 3005 3006 2970 3049 3051
intro 3052
gen 3053
mp 2973 3002 3054
gen 3055
gen 3056
mp 87 2967 3057
intro 3058
+ 107 17
* 3060 5
= 3061 1
* 1 18
* 5 3060
= 3064 1
+ 2472 64
+ 2326 2373
= 3067 1
+ 70 64
+ 143 2373
+ 143 1
= 3070 3071
spec 66 1 812
spec 65 5 3073
refl 3069
law 3075
subst 3072 64 59 3074 3076
+ 1 2373
= 3067 3078
spec 65 17 3073
refl 3066
law 3081
subst 3079 2472 70 3080 3082
subst 3068 3069 77 3077 3083
* 5 108
+ 2326 59
= 3085 3086
spec 74 1 812
spec 73 17 3088
spec 3087 5 3089
subst 3065 3066 77 3084 3090
* 3060 1
* 1 3060
= 3092 3093
spec 66 18 812
spec 3094 1 3095
subst 3062 3063 77 3091 3096
gen 3097
gen 3098
gen 3099
mp 81 3059 3100
intro 3101
* 17 2101
* 17 171
+ 69 3104
= 3103 3105
imp 72 3106
all 3107
* 5 1869
+ 59 2982
= 3109 3110
ind 72
* 17 1871
= 3113 1
= 69 1
+ 59 0
+ 69 0
= 3117 3030
refl 3116
law 3119
subst 3118 0 2982 2997 3120
= 1 3117
add0 59
law 3123
subst 3122 3116 59 3124 3120
subst 3115 3116 3110 3121 3125
= 3113 70
refl 3109
law 3128
subst 3127 1869 1 1875 3129
subst 3114 59 3110 3126 3130
mp 3111 3112 3131
* 107 2115
= 3133 1
* 17 9
* 107 744
= 3136 1
+ 68 17
* 107 18
+ 3139 107
= 3140 1
+ 71 17
+ 3003 143
+ 3143 107
= 3144 1
+ 70 17
+ 69 3146
+ 143 107
+ 3003 3148
+ 3003 1
= 3149 3150
* 107 6
= 1 3152
mulS 17 1
law 3154
refl 3104
law 3156
subst 3153 3104 3146 3155 3157
refl 3147
law 3159
subst 3151 3146 3104 3158 3160
+ 3143 1
+ 3003 3071
= 3162 3163
* 122 107
+ 3165 5
+ 3166 1
+ 3165 8
= 3167 3168
all 3169
spec 23 69 812
spec 3170 70 3171
spec 3164 17 3172
subst 3145 3147 3105 3161 3173
= 3140 1174
refl 3138
law 3176
subst 3175 68 71 812 3177
subst 3141 3142 3105 3174 3178
mulS 17 8
law 3180
subst 3137 3138 3105 3179 3181
= 3133 2480
addS 5 1
law 3184
refl 3103
law 3186
subst 3183 2101 9 3185 3187
subst 3134 3135 3105 3182 3188
intro 3189
gen 3190
mp 3108 3132 3191
gen 3192
gen 3193
mp 75 3102 3194
intro 3195
* 171 5
= 2969 3197
imp 65 3198
all 3199
= 2975 48
ind 65
= 2982 1
* 0 5
= 1 3204
spec 49 1 812
refl 48
law 3207
subst 3205 48 0 3206 3208
subst 3203 0 48 3209 2987
mp 3201 3202 3210
= 3019 1
= 3016 1
+ 64 5
* 6 17
= 1 3215
spec 62 1 812
spec 61 5 3217
refl 3197
law 3219
subst 3216 3197 3214 3218 3220
= 3016 42
refl 3014
law 3223
subst 3222 59 64 812 3224
subst 3213 3214 3197 3221 3225
subst 3212 3014 3197 3226 3022
intro 3227
gen 3228
mp 3200 3211 3229
gen 3230
mp 67 3196 3231
intro 3232
* 6 171
+ 2969 171
= 3234 3235
imp 61 3236
all 3237
* 171 0
+ 2975 0
= 3239 3240
ind 61
* 6 0
= 3243 1
+ 2982 0
= 1 3245
add0 2975
law 3247
refl 3240
law 3249
subst 3246 3240 2975 3248 3250
subst 2981 2975 3240 3251 2990
mul0 171
law 3253
subst 3244 0 3240 3252 3254
mp 3241 3242 3255
* 154 6
= 3257 1
+ 58 6
+ 416 154
= 3260 1
+ 60 6
+ 69 5
+ 3263 154
= 3264 1
+ 60 5
s 3266
+ 3263 17
s 3268
= 3269 1
+ 3014 1
s 3271
+ 3016 5
s 3273
= 3274 1
+ 3014 171
+ 3016 6
= 3277 2103
refl 3276
law 3279
subst 3278 3014 2969 3025 3280
= 1 3277
addS 3014 1
law 3283
subst 3282 3276 3272 3284 3280
subst 3275 3276 3235 3281 3285
= 3269 171
+ 3263 1
+ 3030 5
= 3288 3289
+ 3003 5
+ 3291 1
+ 3150 5
= 3292 3293
all 3294
spec 29 59 812
spec 3295 1 3296
spec 3290 5 3297
refl 3267
law 3299
subst 3287 3266 3271 3298 3300
subst 3270 3272 3235 3286 3301
addS 60 5
law 3303
subst 3265 3267 3235 3302 3304
= 3260 2107
refl 3259
law 3307
subst 3306 58 60 812 3308
subst 3261 3262 3235 3305 3309
mulS 6 1
law 3311
subst 3258 3259 3235 3310 3312
intro 3313
gen 3314
mp 3238 3256 3315
gen 3316
mp 63 3233 3317
intro 3318
* 51 171
= 3320 171
imp 56 3321
all 3322
* 51 0
= 3324 0
ind 56
mul0 51
law 3327
mp 3325 3326 3328
* 51 6
= 3330 1
+ 55 51
+ 325 51
= 3333 1
+ 55 0
s 3335
+ 325 0
s 3337
= 3338 1
s 55
= 326 171
refl 3340
law 3342
subst 3341 55 1 812 3343
= 3338 171
add0 55
law 3346
refl 3336
law 3348
subst 3345 3335 55 3347 3349
subst 3339 3340 171 3344 3350
addS 55 0
law 3352
subst 3334 3336 171 3351 3353
mulS 51 1
law 3355
subst 3331 3332 171 3354 3356
intro 3357
gen 3358
mp 3323 3329 3359
mp 57 3319 3360
intro 3361
* 5 51
= 3363 1
+ 2975 1
+ 2982 5
= 3366 1
= 3366 13
refl 3365
law 3369
subst 3368 2975 0 2987 3370
subst 3367 2 1 2955 3371
mulS 1 0
law 3373
subst 3364 3365 1 3372 3374
gen 3375
mp 54 3362 3376
intro 3377
* 0 171
= 3379 0
imp 49 3380
all 3381
* 0 0
= 3383 0
ind 49
mul0 0
law 3386
mp 3384 3385 3387
* 0 6
= 3389 1
+ 48 0
+ 3204 0
= 3392 1
add0 48
law 3394
subst 3393 48 0 812 3395
mulS 0 1
law 3397
subst 3390 3391 0 3396 3398
intro 3399
gen 3400
mp 3382 3388 3401
mp 50 3378 3402
intro 3403
= 108 25
imp 3405 1170
= 123 8
= 122 5
imp 3407 3408
all 3409
spec 40 17 812
spec 3410 5 3411
spec 3406 1 3412
= 130 1
= 2219 1
spec 14 5 1864
subst 3415 13 8 3416 812
subst 3414 42 8 3417 2262
mp 36 3413 3418
intro 3419
gen 3420
gen 3421
gen 3422
mp 47 3404 3423
intro 3424
+ 17 171
= 3426 2101
imp 3427 37
imp 38 3428
all 3429
= 1871 1869
imp 3431 99
ind 38
subst 2945 1869 1 1875 812
subst 578 1871 1 3434 2124
intro 3435
mp 3432 3433 3436
= 2214 9
inj 25 8
law 3439
+ 107 6
= 3441 1
subst 3442 2101 9 3185 812
= 1 3441
addS 17 1
law 3445
refl 3426
law 3447
subst 3444 3426 2214 3446 3448
subst 2217 3426 9 3443 3449
mp 3438 3440 3450
mp 36 812 3451
intro 3452
intro 3453
gen 3454
mp 3430 3437 3455
gen 3456
gen 3457
mp 41 3425 3458
intro 3459
+ 107 18
= 3461 1
+ 3060 5
= 3463 1
+ 2753 1
+ 17 107
+ 3466 1
+ 17 108
= 3467 3468
spec 2731 17 2732
spec 3469 1 3470
= 3463 13
spec 2230 5 2231
refl 19
law 3474
subst 3472 18 2753 3473 3475
subst 3464 3465 31 3471 3476
= 1 3463
+ 3060 1
+ 107 25
= 3479 3480
= 2869 2774
all 3482
spec 23 17 812
spec 3483 5 3484
spec 3481 1 3485
subst 3478 19 20 3486 3475
subst 3462 19 31 3477 3487
gen 3488
gen 3489
gen 3490
mp 35 3460 3491
intro 3492
+ 17 13
+ 130 17
= 1 3495
spec 3483 1 3484
spec 2730 5 3497
refl 26
law 3499
subst 3496 26 3494 3498 3500
= 3461 108
refl 20
law 3503
subst 3502 8 13 2135 3504
subst 3462 3494 26 3501 3505
subst 3464 20 26 3506 3486
gen 3507
gen 3508
gen 3509
mp 30 3493 3510
intro 3511
+ 18 171
+ 17 2101
= 3513 3514
imp 21 3515
all 3516
+ 8 0
+ 5 1869
= 3518 3519
ind 21
+ 18 0
= 3522 1
= 18 25
= 1 1871
refl 1869
law 3526
subst 3525 1869 1 1875 3527
refl 8
law 3529
subst 3524 1 1869 3528 3530
add0 8
law 3532
subst 3523 8 3519 3531 3533
mp 3520 3521 3534
+ 3060 6
= 3536 1
s 19
s 3463
= 3539 1
s 20
s 3461
= 3542 1
+ 17 9
+ 107 744
= 3545 108
= 1 2115
subst 3547 2101 9 3185 2183
refl 3544
law 3549
subst 3546 9 2101 3548 3550
= 1 3545
addS 17 8
law 3553
subst 3552 3544 3541 3554 3550
subst 3543 3544 3514 3551 3555
= 3539 171
refl 3538
law 3558
subst 3557 19 20 812 3559
subst 3540 3541 3514 3556 3560
addS 18 1
law 3562
subst 3537 3538 3514 3561 3563
intro 3564
gen 3565
mp 3517 3535 3566
gen 3567
gen 3568
mp 24 3512 3569
intro 3570
+ 171 5
= 2101 3572
imp 14 3573
all 3574
= 1869 2
ind 14
+ 0 5
= 1 3578
refl 2
law 3580
subst 3579 2 1 2955 3581
subst 2943 1 2 3582 1875
mp 3576 3577 3583
= 744 1
s 13
+ 6 17
= 1 3587
spec 11 1 812
spec 10 5 3589
refl 3572
law 3591
subst 3588 3572 3586 3590 3592
= 744 171
refl 9
law 3595
subst 3594 8 13 812 3596
subst 3585 3586 3572 3593 3597
subst 2116 9 3572 3598 3185
intro 3599
gen 3600
mp 3575 3584 3601
gen 3602
mp 16 3571 3603
intro 3604
+ 6 171
s 2101
= 3606 3607
imp 10 3608
all 3609
+ 171 0
= 3611 1870
ind 10
+ 6 0
= 3614 1
subst 2065 1 1869 3528 2090
add0 171
law 3617
subst 3615 171 1870 3616 3618
mp 3612 3613 3619
+ 154 6
= 3621 1
s 7
s 2117
= 3624 1
s 9
s 744
= 3627 171
refl 3626
law 3629
subst 3628 9 2101 3548 3630
= 3624 171
refl 3623
law 3633
subst 3632 7 9 812 3634
subst 3625 3626 3607 3631 3635
addS 6 1
law 3637
subst 3622 3623 3607 3636 3638
intro 3639
gen 3640
mp 3610 3620 3641
gen 3642
mp 12 3605 3643
intro 3644
+ 0 171
= 3646 171
imp 3 3647
all 3648
+ 0 0
= 3650 0
ind 3
add0 0
law 3653
mp 3651 3652 3654
+ 0 6
= 3656 1
s 2
s 3578
= 3659 171
refl 3658
law 3661
subst 3660 2 1 812 3662
addS 0 1
law 3664
subst 3657 3658 171 3663 3665
intro 3666
gen 3667
mp 3649 3655 3668
mp 4 3645 3669"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = 0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n3) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, ((((((((∀ n20 : Nat, ((((Nat.succ n2) + n20) = n7) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n7 + n20) = n2) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n7 + n20) = n2) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n2) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n2) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n2) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n7) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n7) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n7) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n20 : Nat, ((n7 = (n20 + n20)) → False)) → False) → False) → (n17 = n19)) → ((((∀ n20 : Nat, ((n7 = (n20 + n20)) → False)) → False) → (n17 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n7) + n19) = n12) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n12 + n19) = n7) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n12 + n19) = n7) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n7) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n7) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n12) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n12) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n16)) → False)) → False) → False)) → False) → ((n14 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = 0)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n3)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, ((((∃ n20 : Nat, (((Nat.succ n2) + n20) = n7)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n7 + n20) = n2)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n7 + n20) = n2) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n2)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n2) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n2) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n7)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n7) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n7) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ ((((∃ n20 : Nat, (n7 = (n20 + n20))) → False) → (n17 = n19)) ∧ ((∃ n20 : Nat, (n7 = (n20 + n20))) → (n17 = 0))))) ∧ ((((∃ n19 : Nat, (((Nat.succ n7) + n19) = n12)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n12 + n19) = n7)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n12 + n19) = n7) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n7) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n7) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n12)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n12) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n15 = (n17 * n18)))))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n16)))) ∧ (n14 = (n15 * n16)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (n4 = 0))))))) :=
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
