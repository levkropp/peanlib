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
v n8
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
+ 83 22
v n22
= 103 104
s 1
+ 106 2
= 107 6
imp 108 8
all 109
imp 110 8
+ 13 1
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 111 117
imp 118 8
v n27
= 50 120
imp 121 8
all 122
imp 123 8
* 49 22
s 125
= 43 126
imp 127 8
all 128
imp 129 8
* 2 126
+ 131 4
= 25 132
imp 133 8
all 134
imp 135 8
imp 136 8
imp 130 137
imp 138 8
* 49 4
s 140
+ 141 2
s 49
* 143 22
s 144
= 142 145
imp 146 8
all 147
imp 148 8
* 2 145
+ 150 140
= 25 151
imp 152 8
all 153
imp 154 8
imp 155 8
imp 149 156
imp 157 8
imp 139 158
imp 124 159
all 160
all 161
s 44
+ 163 2
v n25
s 165
* 166 4
s 167
= 164 168
imp 169 8
all 170
imp 171 8
* 2 168
+ 173 44
= 12 174
imp 175 8
all 176
imp 177 8
imp 178 8
imp 172 179
imp 180 8
imp 181 8
imp 162 182
imp 183 8
imp 184 8
imp 119 185
imp 186 8
imp 187 8
all 188
imp 189 8
imp 190 8
all 191
imp 192 8
v n16
= 50 194
imp 195 8
all 196
imp 197 8
imp 198 159
all 199
all 200
+ 26 2
v n14
s 203
* 204 4
s 205
= 202 206
imp 207 8
all 208
imp 209 8
* 2 206
+ 211 25
= 12 212
imp 213 8
all 214
imp 215 8
imp 216 8
imp 210 217
imp 218 8
imp 219 8
imp 201 220
imp 221 8
imp 222 8
imp 119 223
imp 224 8
imp 225 8
all 226
imp 227 8
imp 228 8
all 229
imp 230 8
= 50 91
imp 232 8
all 233
imp 234 8
imp 235 159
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
imp 119 259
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
imp 231 274
imp 275 8
imp 276 8
imp 193 277
imp 278 8
imp 279 8
imp 105 280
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
v n7
s 318
+ 319 2
v n12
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
v n15
+ 332 22
= 333 66
= 50 332
imp 335 8
all 336
imp 337 8
imp 338 159
all 339
all 340
v n13
s 342
* 343 4
s 344
= 164 345
imp 346 8
all 347
imp 348 8
* 2 345
+ 350 44
= 12 351
imp 352 8
all 353
imp 354 8
imp 355 8
imp 349 356
imp 357 8
imp 358 8
imp 341 359
imp 360 8
imp 361 8
imp 119 362
imp 363 8
imp 364 8
all 365
imp 366 8
imp 367 8
all 368
imp 369 8
v n20
= 50 371
imp 372 8
all 373
imp 374 8
imp 375 159
all 376
all 377
v n18
s 379
* 380 4
s 381
= 202 382
imp 383 8
all 384
imp 385 8
* 2 382
+ 387 25
= 12 388
imp 389 8
all 390
imp 391 8
imp 392 8
imp 386 393
imp 394 8
imp 395 8
imp 378 396
imp 397 8
imp 398 8
imp 119 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
imp 407 274
imp 408 8
imp 409 8
imp 370 410
imp 411 8
imp 412 8
imp 334 413
imp 414 8
imp 415 8
all 416
imp 417 8
imp 418 8
all 419
imp 420 8
imp 421 8
all 422
imp 423 8
imp 424 8
all 425
imp 426 8
imp 331 427
imp 428 8
imp 326 429
imp 430 8
= 22 268
imp 432 8
imp 431 433
imp 434 8
imp 435 8
imp 317 436
imp 437 8
imp 438 8
all 439
imp 440 8
imp 441 8
all 442
imp 443 8
v n17
* 67 445
s 446
= 43 447
imp 448 8
all 449
imp 450 8
* 2 447
+ 452 4
= 379 453
imp 454 8
all 455
imp 456 8
imp 457 8
imp 451 458
imp 459 8
= 12 268
imp 461 8
imp 460 462
imp 463 8
imp 464 8
imp 444 465
imp 466 8
imp 467 8
all 468
imp 469 8
imp 470 8
all 471
imp 472 8
+ 12 4
s 474
+ 475 2
s 23
* 477 25
s 478
= 476 479
imp 480 8
all 481
imp 482 8
* 2 479
+ 484 474
= 44 485
imp 486 8
all 487
imp 488 8
imp 489 8
imp 483 490
imp 491 8
imp 492 8
imp 473 493
imp 494 8
imp 495 8
imp 65 496
imp 497 8
imp 498 8
all 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 87 504
all 505
imp 506 8
imp 82 507
imp 508 8
imp 509 8
imp 21 510
imp 511 8
imp 512 8
all 513
imp 514 8
imp 515 8
all 516
imp 517 8
imp 518 493
imp 519 8
imp 520 8
imp 65 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 48 529
all 530
imp 531 8
imp 41 532
imp 533 8
imp 534 8
imp 21 535
imp 536 8
imp 537 8
all 538
imp 539 8
imp 540 8
all 541
imp 542 8
imp 543 8
all 544
imp 545 8
all 546
all 547
all 548
all 549
all 550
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
imp 562 436
imp 563 8
imp 564 8
all 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 465
imp 571 8
imp 572 8
all 573
imp 574 8
imp 575 8
all 576
imp 577 8
imp 578 493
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
imp 603 493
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
* 163 4
s 637
= 202 638
imp 639 8
all 640
imp 641 8
* 2 638
+ 643 25
= 12 644
imp 645 8
all 646
imp 647 8
imp 648 8
imp 642 649
imp 650 8
= 43 239
imp 652 8
all 653
imp 654 8
s 83
* 656 4
s 657
= 24 658
imp 659 8
all 660
imp 661 8
* 2 658
+ 663 22
= 12 664
imp 665 8
all 666
imp 667 8
imp 668 8
imp 662 669
imp 670 8
= 43 321
imp 672 8
all 673
imp 674 8
s 371
+ 676 2
= 677 342
imp 678 8
all 679
imp 680 8
imp 681 96
+ 342 2
= 683 371
imp 684 8
all 685
imp 686 8
+ 194 22
v n23
= 688 689
v n28
= 50 691
imp 692 8
all 693
imp 694 8
imp 695 159
all 696
all 697
v n26
s 699
* 700 4
s 701
= 164 702
imp 703 8
all 704
imp 705 8
* 2 702
+ 707 44
= 12 708
imp 709 8
all 710
imp 711 8
imp 712 8
imp 706 713
imp 714 8
imp 715 8
imp 698 716
imp 717 8
imp 718 8
imp 119 719
imp 720 8
imp 721 8
all 722
imp 723 8
imp 724 8
all 725
imp 726 8
v n21
= 50 728
imp 729 8
all 730
imp 731 8
imp 732 159
all 733
all 734
* 89 4
s 736
= 202 737
imp 738 8
all 739
imp 740 8
* 2 737
+ 742 25
= 12 743
imp 744 8
all 745
imp 746 8
imp 747 8
imp 741 748
imp 749 8
imp 750 8
imp 735 751
imp 752 8
imp 753 8
imp 119 754
imp 755 8
imp 756 8
all 757
imp 758 8
imp 759 8
all 760
imp 761 8
imp 762 274
imp 763 8
imp 764 8
imp 727 765
imp 766 8
imp 767 8
imp 690 768
imp 769 8
imp 770 8
all 771
imp 772 8
imp 773 8
all 774
imp 775 8
imp 776 8
all 777
imp 778 8
imp 779 8
all 780
imp 781 8
imp 687 782
imp 783 8
imp 682 784
imp 785 8
= 342 299
imp 787 8
all 788
imp 789 8
imp 790 304
imp 790 8
imp 792 307
imp 793 8
imp 791 794
imp 795 8
imp 796 8
imp 786 797
imp 798 8
imp 799 8
all 800
imp 801 8
s 321
+ 803 2
= 804 318
imp 805 8
all 806
imp 807 8
imp 808 96
+ 318 2
= 810 321
imp 811 8
all 812
imp 813 8
+ 66 22
= 815 332
= 164 382
imp 817 8
all 818
imp 819 8
+ 387 44
= 12 821
imp 822 8
all 823
imp 824 8
imp 825 8
imp 820 826
imp 827 8
imp 828 8
imp 378 829
imp 830 8
imp 831 8
imp 119 832
imp 833 8
imp 834 8
all 835
imp 836 8
imp 837 8
all 838
imp 839 8
= 202 345
imp 841 8
all 842
imp 843 8
+ 350 25
= 12 845
imp 846 8
all 847
imp 848 8
imp 849 8
imp 844 850
imp 851 8
imp 852 8
imp 341 853
imp 854 8
imp 855 8
imp 119 856
imp 857 8
imp 858 8
all 859
imp 860 8
imp 861 8
all 862
imp 863 8
imp 864 274
imp 865 8
imp 866 8
imp 840 867
imp 868 8
imp 869 8
imp 816 870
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
imp 881 8
all 882
imp 883 8
imp 814 884
imp 885 8
imp 809 886
imp 887 8
imp 888 433
imp 889 8
imp 890 8
imp 802 891
imp 892 8
imp 893 8
all 894
imp 895 8
imp 896 8
all 897
imp 898 8
* 163 379
s 900
= 43 901
imp 902 8
all 903
imp 904 8
* 2 901
+ 906 4
= 88 907
imp 908 8
all 909
imp 910 8
imp 911 8
imp 905 912
imp 913 8
imp 914 462
imp 915 8
imp 916 8
imp 899 917
imp 918 8
imp 919 8
all 920
imp 921 8
imp 922 8
all 923
imp 924 8
imp 925 493
imp 926 8
imp 927 8
imp 65 928
imp 929 8
imp 930 8
all 931
imp 932 8
imp 933 8
all 934
imp 935 8
imp 675 936
all 937
imp 938 8
imp 671 939
imp 940 8
imp 941 8
imp 21 942
imp 943 8
imp 944 8
all 945
imp 946 8
imp 947 8
all 948
imp 949 8
imp 950 493
imp 951 8
imp 952 8
imp 65 953
imp 954 8
imp 955 8
all 956
imp 957 8
imp 958 8
all 959
imp 960 8
imp 655 961
all 962
imp 963 8
imp 651 964
imp 965 8
imp 966 8
imp 21 967
imp 968 8
imp 969 8
all 970
imp 971 8
imp 972 8
all 973
imp 974 8
= 43 318
imp 976 8
all 977
imp 978 8
= 677 91
imp 980 8
all 981
imp 982 8
imp 983 96
= 98 371
imp 985 8
all 986
imp 987 8
= 103 689
imp 727 277
imp 990 8
imp 991 8
imp 989 992
imp 993 8
imp 994 8
all 995
imp 996 8
imp 997 8
all 998
imp 999 8
imp 1000 8
all 1001
imp 1002 8
imp 1003 8
all 1004
imp 1005 8
imp 988 1006
imp 1007 8
imp 984 1008
imp 1009 8
imp 1010 312
imp 1011 8
imp 1012 8
all 1013
imp 1014 8
imp 1015 436
imp 1016 8
imp 1017 8
all 1018
imp 1019 8
imp 1020 8
all 1021
imp 1022 8
* 67 379
s 1024
= 43 1025
imp 1026 8
all 1027
imp 1028 8
* 2 1025
+ 1030 4
= 88 1031
imp 1032 8
all 1033
imp 1034 8
imp 1035 8
imp 1029 1036
imp 1037 8
imp 1038 462
imp 1039 8
imp 1040 8
imp 1023 1041
imp 1042 8
imp 1043 8
all 1044
imp 1045 8
imp 1046 8
all 1047
imp 1048 8
imp 1049 493
imp 1050 8
imp 1051 8
imp 65 1052
imp 1053 8
imp 1054 8
all 1055
imp 1056 8
imp 1057 8
all 1058
imp 1059 8
imp 87 1060
all 1061
imp 1062 8
imp 82 1063
imp 1064 8
imp 1065 8
imp 21 1066
imp 1067 8
imp 1068 8
all 1069
imp 1070 8
imp 1071 8
all 1072
imp 1073 8
imp 1074 493
imp 1075 8
imp 1076 8
imp 65 1077
imp 1078 8
imp 1079 8
all 1080
imp 1081 8
imp 1082 8
all 1083
imp 1084 8
imp 979 1085
all 1086
imp 1087 8
imp 255 1088
imp 1089 8
imp 1090 8
imp 21 1091
imp 1092 8
imp 1093 8
all 1094
imp 1095 8
imp 1096 8
all 1097
imp 1098 8
= 4 2
imp 1099 1100
imp 975 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
= 25 299
imp 1110 8
all 1111
imp 1112 8
= 164 242
imp 1114 8
all 1115
imp 1116 8
+ 247 44
= 12 1118
imp 1119 8
all 1120
imp 1121 8
imp 1122 8
imp 1117 1123
imp 1124 8
imp 675 504
all 1126
imp 1127 8
imp 671 1128
imp 1129 8
imp 1130 8
imp 21 1131
imp 1132 8
imp 1133 8
all 1134
imp 1135 8
imp 1136 8
all 1137
imp 1138 8
imp 1139 493
imp 1140 8
imp 1141 8
imp 65 1142
imp 1143 8
imp 1144 8
all 1145
imp 1146 8
imp 1147 8
all 1148
imp 1149 8
imp 979 1150
all 1151
imp 1152 8
imp 1125 1153
imp 1154 8
imp 1155 8
imp 21 1156
imp 1157 8
imp 1158 8
all 1159
imp 1160 8
imp 1161 8
all 1162
imp 1163 8
= 202 242
imp 1165 8
all 1166
imp 1167 8
+ 247 25
= 12 1169
imp 1170 8
all 1171
imp 1172 8
imp 1173 8
imp 1168 1174
imp 1175 8
imp 675 589
all 1177
imp 1178 8
imp 671 1179
imp 1180 8
imp 1181 8
imp 21 1182
imp 1183 8
imp 1184 8
all 1185
imp 1186 8
imp 1187 8
all 1188
imp 1189 8
imp 1190 493
imp 1191 8
imp 1192 8
imp 65 1193
imp 1194 8
imp 1195 8
all 1196
imp 1197 8
imp 1198 8
all 1199
imp 1200 8
imp 979 1201
all 1202
imp 1203 8
imp 1176 1204
imp 1205 8
imp 1206 8
imp 21 1207
imp 1208 8
imp 1209 8
all 1210
imp 1211 8
imp 1212 8
all 1213
imp 1214 8
* 163 321
s 1216
= 50 1217
imp 1218 8
all 1219
imp 1220 8
* 2 1217
+ 1222 12
= 342 1223
imp 1224 8
all 1225
imp 1226 8
imp 1227 8
imp 1221 1228
imp 1229 8
+ 656 2
= 1231 44
imp 1232 8
all 1233
imp 1234 8
imp 1235 96
+ 44 2
= 1237 83
imp 1238 8
all 1239
imp 1240 8
+ 91 22
= 1242 203
= 50 88
imp 1244 8
all 1245
imp 1246 8
imp 1247 159
all 1248
all 1249
s 445
* 1251 4
s 1252
= 164 1253
imp 1254 8
all 1255
imp 1256 8
* 2 1253
+ 1258 44
= 12 1259
imp 1260 8
all 1261
imp 1262 8
imp 1263 8
imp 1257 1264
imp 1265 8
imp 1266 8
imp 1250 1267
imp 1268 8
imp 1269 8
imp 119 1270
imp 1271 8
imp 1272 8
all 1273
imp 1274 8
imp 1275 8
all 1276
imp 1277 8
= 50 342
imp 1279 8
all 1280
imp 1281 8
imp 1282 159
all 1283
all 1284
= 202 658
imp 1286 8
all 1287
imp 1288 8
+ 663 25
= 12 1290
imp 1291 8
all 1292
imp 1293 8
imp 1294 8
imp 1289 1295
imp 1296 8
imp 1297 8
imp 1285 1298
imp 1299 8
imp 1300 8
imp 119 1301
imp 1302 8
imp 1303 8
all 1304
imp 1305 8
imp 1306 8
all 1307
imp 1308 8
imp 1309 274
imp 1310 8
imp 1311 8
imp 1278 1312
imp 1313 8
imp 1314 8
imp 1243 1315
imp 1316 8
imp 1317 8
all 1318
imp 1319 8
imp 1320 8
all 1321
imp 1322 8
imp 1323 8
all 1324
imp 1325 8
imp 1326 8
all 1327
imp 1328 8
imp 1241 1329
imp 1330 8
imp 1236 1331
imp 1332 8
imp 1333 462
imp 1334 8
imp 1335 8
imp 1230 1336
imp 1337 8
imp 1338 8
all 1339
imp 1340 8
imp 1341 8
all 1342
imp 1343 8
imp 1344 493
imp 1345 8
imp 1346 8
imp 65 1347
imp 1348 8
imp 1349 8
all 1350
imp 1351 8
imp 1352 8
all 1353
imp 1354 8
imp 979 1355
all 1356
imp 1357 8
imp 255 1358
imp 1359 8
imp 1360 8
imp 21 1361
imp 1362 8
imp 1363 8
all 1364
imp 1365 8
imp 1366 8
all 1367
imp 1368 8
+ 12 2
= 1370 4
imp 1369 1371
imp 1215 1372
imp 1164 1373
imp 1113 1374
all 1375
all 1376
all 1377
all 1378
all 1379
all 1380
imp 792 304
imp 790 307
imp 1383 8
imp 1382 1384
imp 1385 8
imp 1386 8
imp 786 1387
imp 1388 8
imp 1389 8
all 1390
imp 1391 8
imp 1392 891
imp 1393 8
imp 1394 8
all 1395
imp 1396 8
imp 1397 8
all 1398
imp 1399 8
imp 1400 917
imp 1401 8
imp 1402 8
all 1403
imp 1404 8
imp 1405 8
all 1406
imp 1407 8
imp 1408 493
imp 1409 8
imp 1410 8
imp 65 1411
imp 1412 8
imp 1413 8
all 1414
imp 1415 8
imp 1416 8
all 1417
imp 1418 8
imp 675 1419
all 1420
imp 1421 8
imp 671 1422
imp 1423 8
imp 1424 8
imp 21 1425
imp 1426 8
imp 1427 8
all 1428
imp 1429 8
imp 1430 8
all 1431
imp 1432 8
imp 1433 493
imp 1434 8
imp 1435 8
imp 65 1436
imp 1437 8
imp 1438 8
all 1439
imp 1440 8
imp 1441 8
all 1442
imp 1443 8
imp 655 1444
all 1445
imp 1446 8
imp 651 1447
imp 1448 8
imp 1449 8
imp 21 1450
imp 1451 8
imp 1452 8
all 1453
imp 1454 8
imp 1455 8
all 1456
imp 1457 8
imp 1010 557
imp 1459 8
imp 1460 8
all 1461
imp 1462 8
imp 1463 436
imp 1464 8
imp 1465 8
all 1466
imp 1467 8
imp 1468 8
all 1469
imp 1470 8
imp 1471 1041
imp 1472 8
imp 1473 8
all 1474
imp 1475 8
imp 1476 8
all 1477
imp 1478 8
imp 1479 493
imp 1480 8
imp 1481 8
imp 65 1482
imp 1483 8
imp 1484 8
all 1485
imp 1486 8
imp 1487 8
all 1488
imp 1489 8
imp 87 1490
all 1491
imp 1492 8
imp 82 1493
imp 1494 8
imp 1495 8
imp 21 1496
imp 1497 8
imp 1498 8
all 1499
imp 1500 8
imp 1501 8
all 1502
imp 1503 8
imp 1504 493
imp 1505 8
imp 1506 8
imp 65 1507
imp 1508 8
imp 1509 8
all 1510
imp 1511 8
imp 1512 8
all 1513
imp 1514 8
imp 979 1515
all 1516
imp 1517 8
imp 255 1518
imp 1519 8
imp 1520 8
imp 21 1521
imp 1522 8
imp 1523 8
all 1524
imp 1525 8
imp 1526 8
all 1527
imp 1528 8
imp 1529 1100
imp 1458 1530
all 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
= 90 342
imp 1539 8
all 1540
imp 1541 8
imp 1542 96
= 683 88
imp 1544 8
all 1545
imp 1546 8
= 688 104
imp 193 765
imp 1549 8
imp 1550 8
imp 1548 1551
imp 1552 8
imp 1553 8
all 1554
imp 1555 8
imp 1556 8
all 1557
imp 1558 8
imp 1559 8
all 1560
imp 1561 8
imp 1562 8
all 1563
imp 1564 8
imp 1547 1565
imp 1566 8
imp 1543 1567
imp 1568 8
imp 1569 797
imp 1570 8
imp 1571 8
all 1572
imp 1573 8
imp 1574 891
imp 1575 8
imp 1576 8
all 1577
imp 1578 8
imp 1579 8
all 1580
imp 1581 8
* 163 445
s 1583
= 43 1584
imp 1585 8
all 1586
imp 1587 8
* 2 1584
+ 1589 4
= 379 1590
imp 1591 8
all 1592
imp 1593 8
imp 1594 8
imp 1588 1595
imp 1596 8
imp 1597 462
imp 1598 8
imp 1599 8
imp 1582 1600
imp 1601 8
imp 1602 8
all 1603
imp 1604 8
imp 1605 8
all 1606
imp 1607 8
imp 1608 493
imp 1609 8
imp 1610 8
imp 65 1611
imp 1612 8
imp 1613 8
all 1614
imp 1615 8
imp 1616 8
all 1617
imp 1618 8
imp 675 1619
all 1620
imp 1621 8
imp 671 1622
imp 1623 8
imp 1624 8
imp 21 1625
imp 1626 8
imp 1627 8
all 1628
imp 1629 8
imp 1630 8
all 1631
imp 1632 8
imp 1633 493
imp 1634 8
imp 1635 8
imp 65 1636
imp 1637 8
imp 1638 8
all 1639
imp 1640 8
imp 1641 8
all 1642
imp 1643 8
imp 979 1644
all 1645
imp 1646 8
imp 1125 1647
imp 1648 8
imp 1649 8
imp 21 1650
imp 1651 8
imp 1652 8
all 1653
imp 1654 8
imp 1655 8
all 1656
imp 1657 8
imp 1569 1387
imp 1659 8
imp 1660 8
all 1661
imp 1662 8
imp 1663 891
imp 1664 8
imp 1665 8
all 1666
imp 1667 8
imp 1668 8
all 1669
imp 1670 8
imp 1671 1600
imp 1672 8
imp 1673 8
all 1674
imp 1675 8
imp 1676 8
all 1677
imp 1678 8
imp 1679 493
imp 1680 8
imp 1681 8
imp 65 1682
imp 1683 8
imp 1684 8
all 1685
imp 1686 8
imp 1687 8
all 1688
imp 1689 8
imp 675 1690
all 1691
imp 1692 8
imp 671 1693
imp 1694 8
imp 1695 8
imp 21 1696
imp 1697 8
imp 1698 8
all 1699
imp 1700 8
imp 1701 8
all 1702
imp 1703 8
imp 1704 493
imp 1705 8
imp 1706 8
imp 65 1707
imp 1708 8
imp 1709 8
all 1710
imp 1711 8
imp 1712 8
all 1713
imp 1714 8
imp 979 1715
all 1716
imp 1717 8
imp 1176 1718
imp 1719 8
imp 1720 8
imp 21 1721
imp 1722 8
imp 1723 8
all 1724
imp 1725 8
imp 1726 8
all 1727
imp 1728 8
imp 1729 1372
imp 1658 1730
imp 1113 1731
all 1732
all 1733
all 1734
all 1735
all 1736
all 1737
imp 1538 1738
imp 1381 1739
imp 1109 1740
imp 636 1741
imp 551 1742"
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
v n8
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
+ 83 22
v n22
= 103 104
s 1
+ 106 2
= 107 6
imp 108 8
all 109
imp 110 8
+ 13 1
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 111 117
imp 118 8
v n27
= 50 120
imp 121 8
all 122
imp 123 8
* 49 22
s 125
= 43 126
imp 127 8
all 128
imp 129 8
* 2 126
+ 131 4
= 25 132
imp 133 8
all 134
imp 135 8
imp 136 8
imp 130 137
imp 138 8
* 49 4
s 140
+ 141 2
s 49
* 143 22
s 144
= 142 145
imp 146 8
all 147
imp 148 8
* 2 145
+ 150 140
= 25 151
imp 152 8
all 153
imp 154 8
imp 155 8
imp 149 156
imp 157 8
imp 139 158
imp 124 159
all 160
all 161
s 44
+ 163 2
v n25
s 165
* 166 4
s 167
= 164 168
imp 169 8
all 170
imp 171 8
* 2 168
+ 173 44
= 12 174
imp 175 8
all 176
imp 177 8
imp 178 8
imp 172 179
imp 180 8
imp 181 8
imp 162 182
imp 183 8
imp 184 8
imp 119 185
imp 186 8
imp 187 8
all 188
imp 189 8
imp 190 8
all 191
imp 192 8
v n16
= 50 194
imp 195 8
all 196
imp 197 8
imp 198 159
all 199
all 200
+ 26 2
v n14
s 203
* 204 4
s 205
= 202 206
imp 207 8
all 208
imp 209 8
* 2 206
+ 211 25
= 12 212
imp 213 8
all 214
imp 215 8
imp 216 8
imp 210 217
imp 218 8
imp 219 8
imp 201 220
imp 221 8
imp 222 8
imp 119 223
imp 224 8
imp 225 8
all 226
imp 227 8
imp 228 8
all 229
imp 230 8
= 50 91
imp 232 8
all 233
imp 234 8
imp 235 159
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
imp 119 259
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
imp 231 274
imp 275 8
imp 276 8
imp 193 277
imp 278 8
imp 279 8
imp 105 280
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
v n7
s 318
+ 319 2
v n12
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
v n15
+ 332 22
= 333 66
= 50 332
imp 335 8
all 336
imp 337 8
imp 338 159
all 339
all 340
v n13
s 342
* 343 4
s 344
= 164 345
imp 346 8
all 347
imp 348 8
* 2 345
+ 350 44
= 12 351
imp 352 8
all 353
imp 354 8
imp 355 8
imp 349 356
imp 357 8
imp 358 8
imp 341 359
imp 360 8
imp 361 8
imp 119 362
imp 363 8
imp 364 8
all 365
imp 366 8
imp 367 8
all 368
imp 369 8
v n20
= 50 371
imp 372 8
all 373
imp 374 8
imp 375 159
all 376
all 377
v n18
s 379
* 380 4
s 381
= 202 382
imp 383 8
all 384
imp 385 8
* 2 382
+ 387 25
= 12 388
imp 389 8
all 390
imp 391 8
imp 392 8
imp 386 393
imp 394 8
imp 395 8
imp 378 396
imp 397 8
imp 398 8
imp 119 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
imp 407 274
imp 408 8
imp 409 8
imp 370 410
imp 411 8
imp 412 8
imp 334 413
imp 414 8
imp 415 8
all 416
imp 417 8
imp 418 8
all 419
imp 420 8
imp 421 8
all 422
imp 423 8
imp 424 8
all 425
imp 426 8
imp 331 427
imp 428 8
imp 326 429
imp 430 8
= 22 268
imp 432 8
imp 431 433
imp 434 8
imp 435 8
imp 317 436
imp 437 8
imp 438 8
all 439
imp 440 8
imp 441 8
all 442
imp 443 8
v n17
* 67 445
s 446
= 43 447
imp 448 8
all 449
imp 450 8
* 2 447
+ 452 4
= 379 453
imp 454 8
all 455
imp 456 8
imp 457 8
imp 451 458
imp 459 8
= 12 268
imp 461 8
imp 460 462
imp 463 8
imp 464 8
imp 444 465
imp 466 8
imp 467 8
all 468
imp 469 8
imp 470 8
all 471
imp 472 8
+ 12 4
s 474
+ 475 2
s 23
* 477 25
s 478
= 476 479
imp 480 8
all 481
imp 482 8
* 2 479
+ 484 474
= 44 485
imp 486 8
all 487
imp 488 8
imp 489 8
imp 483 490
imp 491 8
imp 492 8
imp 473 493
imp 494 8
imp 495 8
imp 65 496
imp 497 8
imp 498 8
all 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 87 504
all 505
imp 506 8
imp 82 507
imp 508 8
imp 509 8
imp 21 510
imp 511 8
imp 512 8
all 513
imp 514 8
imp 515 8
all 516
imp 517 8
imp 518 493
imp 519 8
imp 520 8
imp 65 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 48 529
all 530
imp 531 8
imp 41 532
imp 533 8
imp 534 8
imp 21 535
imp 536 8
imp 537 8
all 538
imp 539 8
imp 540 8
all 541
imp 542 8
imp 543 8
all 544
imp 545 8
all 546
all 547
all 548
all 549
all 550
imp 551 551
imp 306 304
imp 303 307
imp 554 8
imp 553 555
imp 556 8
imp 557 8
imp 298 558
imp 559 8
imp 560 8
all 561
imp 562 8
imp 563 436
imp 564 8
imp 565 8
all 566
imp 567 8
imp 568 8
all 569
imp 570 8
imp 571 465
imp 572 8
imp 573 8
all 574
imp 575 8
imp 576 8
all 577
imp 578 8
imp 579 493
imp 580 8
imp 581 8
imp 65 582
imp 583 8
imp 584 8
all 585
imp 586 8
imp 587 8
all 588
imp 589 8
imp 87 590
all 591
imp 592 8
imp 82 593
imp 594 8
imp 595 8
imp 21 596
imp 597 8
imp 598 8
all 599
imp 600 8
imp 601 8
all 602
imp 603 8
imp 604 493
imp 605 8
imp 606 8
imp 65 607
imp 608 8
imp 609 8
all 610
imp 611 8
imp 612 8
all 613
imp 614 8
imp 48 615
all 616
imp 617 8
imp 41 618
imp 619 8
imp 620 8
imp 21 621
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
all 632
all 633
all 634
all 635
all 636
imp 637 637
* 163 4
s 639
= 202 640
imp 641 8
all 642
imp 643 8
* 2 640
+ 645 25
= 12 646
imp 647 8
all 648
imp 649 8
imp 650 8
imp 644 651
imp 652 8
= 43 239
imp 654 8
all 655
imp 656 8
s 83
* 658 4
s 659
= 24 660
imp 661 8
all 662
imp 663 8
* 2 660
+ 665 22
= 12 666
imp 667 8
all 668
imp 669 8
imp 670 8
imp 664 671
imp 672 8
= 43 321
imp 674 8
all 675
imp 676 8
s 371
+ 678 2
= 679 342
imp 680 8
all 681
imp 682 8
imp 683 96
+ 342 2
= 685 371
imp 686 8
all 687
imp 688 8
+ 194 22
v n23
= 690 691
v n28
= 50 693
imp 694 8
all 695
imp 696 8
imp 697 159
all 698
all 699
v n26
s 701
* 702 4
s 703
= 164 704
imp 705 8
all 706
imp 707 8
* 2 704
+ 709 44
= 12 710
imp 711 8
all 712
imp 713 8
imp 714 8
imp 708 715
imp 716 8
imp 717 8
imp 700 718
imp 719 8
imp 720 8
imp 119 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 726 8
all 727
imp 728 8
v n21
= 50 730
imp 731 8
all 732
imp 733 8
imp 734 159
all 735
all 736
* 89 4
s 738
= 202 739
imp 740 8
all 741
imp 742 8
* 2 739
+ 744 25
= 12 745
imp 746 8
all 747
imp 748 8
imp 749 8
imp 743 750
imp 751 8
imp 752 8
imp 737 753
imp 754 8
imp 755 8
imp 119 756
imp 757 8
imp 758 8
all 759
imp 760 8
imp 761 8
all 762
imp 763 8
imp 764 274
imp 765 8
imp 766 8
imp 729 767
imp 768 8
imp 769 8
imp 692 770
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
imp 781 8
all 782
imp 783 8
imp 689 784
imp 785 8
imp 684 786
imp 787 8
= 342 299
imp 789 8
all 790
imp 791 8
imp 792 304
imp 792 8
imp 794 307
imp 795 8
imp 793 796
imp 797 8
imp 798 8
imp 788 799
imp 800 8
imp 801 8
all 802
imp 803 8
s 321
+ 805 2
= 806 318
imp 807 8
all 808
imp 809 8
imp 810 96
+ 318 2
= 812 321
imp 813 8
all 814
imp 815 8
+ 66 22
= 817 332
= 164 382
imp 819 8
all 820
imp 821 8
+ 387 44
= 12 823
imp 824 8
all 825
imp 826 8
imp 827 8
imp 822 828
imp 829 8
imp 830 8
imp 378 831
imp 832 8
imp 833 8
imp 119 834
imp 835 8
imp 836 8
all 837
imp 838 8
imp 839 8
all 840
imp 841 8
= 202 345
imp 843 8
all 844
imp 845 8
+ 350 25
= 12 847
imp 848 8
all 849
imp 850 8
imp 851 8
imp 846 852
imp 853 8
imp 854 8
imp 341 855
imp 856 8
imp 857 8
imp 119 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 8
all 864
imp 865 8
imp 866 274
imp 867 8
imp 868 8
imp 842 869
imp 870 8
imp 871 8
imp 818 872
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
imp 883 8
all 884
imp 885 8
imp 816 886
imp 887 8
imp 811 888
imp 889 8
imp 890 433
imp 891 8
imp 892 8
imp 804 893
imp 894 8
imp 895 8
all 896
imp 897 8
imp 898 8
all 899
imp 900 8
* 163 379
s 902
= 43 903
imp 904 8
all 905
imp 906 8
* 2 903
+ 908 4
= 88 909
imp 910 8
all 911
imp 912 8
imp 913 8
imp 907 914
imp 915 8
imp 916 462
imp 917 8
imp 918 8
imp 901 919
imp 920 8
imp 921 8
all 922
imp 923 8
imp 924 8
all 925
imp 926 8
imp 927 493
imp 928 8
imp 929 8
imp 65 930
imp 931 8
imp 932 8
all 933
imp 934 8
imp 935 8
all 936
imp 937 8
imp 677 938
all 939
imp 940 8
imp 673 941
imp 942 8
imp 943 8
imp 21 944
imp 945 8
imp 946 8
all 947
imp 948 8
imp 949 8
all 950
imp 951 8
imp 952 493
imp 953 8
imp 954 8
imp 65 955
imp 956 8
imp 957 8
all 958
imp 959 8
imp 960 8
all 961
imp 962 8
imp 657 963
all 964
imp 965 8
imp 653 966
imp 967 8
imp 968 8
imp 21 969
imp 970 8
imp 971 8
all 972
imp 973 8
imp 974 8
all 975
imp 976 8
= 43 318
imp 978 8
all 979
imp 980 8
= 679 91
imp 982 8
all 983
imp 984 8
imp 985 96
= 98 371
imp 987 8
all 988
imp 989 8
= 103 691
imp 729 277
imp 992 8
imp 993 8
imp 991 994
imp 995 8
imp 996 8
all 997
imp 998 8
imp 999 8
all 1000
imp 1001 8
imp 1002 8
all 1003
imp 1004 8
imp 1005 8
all 1006
imp 1007 8
imp 990 1008
imp 1009 8
imp 986 1010
imp 1011 8
imp 1012 312
imp 1013 8
imp 1014 8
all 1015
imp 1016 8
imp 1017 436
imp 1018 8
imp 1019 8
all 1020
imp 1021 8
imp 1022 8
all 1023
imp 1024 8
* 67 379
s 1026
= 43 1027
imp 1028 8
all 1029
imp 1030 8
* 2 1027
+ 1032 4
= 88 1033
imp 1034 8
all 1035
imp 1036 8
imp 1037 8
imp 1031 1038
imp 1039 8
imp 1040 462
imp 1041 8
imp 1042 8
imp 1025 1043
imp 1044 8
imp 1045 8
all 1046
imp 1047 8
imp 1048 8
all 1049
imp 1050 8
imp 1051 493
imp 1052 8
imp 1053 8
imp 65 1054
imp 1055 8
imp 1056 8
all 1057
imp 1058 8
imp 1059 8
all 1060
imp 1061 8
imp 87 1062
all 1063
imp 1064 8
imp 82 1065
imp 1066 8
imp 1067 8
imp 21 1068
imp 1069 8
imp 1070 8
all 1071
imp 1072 8
imp 1073 8
all 1074
imp 1075 8
imp 1076 493
imp 1077 8
imp 1078 8
imp 65 1079
imp 1080 8
imp 1081 8
all 1082
imp 1083 8
imp 1084 8
all 1085
imp 1086 8
imp 981 1087
all 1088
imp 1089 8
imp 255 1090
imp 1091 8
imp 1092 8
imp 21 1093
imp 1094 8
imp 1095 8
all 1096
imp 1097 8
imp 1098 8
all 1099
imp 1100 8
= 4 2
imp 1101 1102
imp 977 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110
imp 1111 1111
= 25 299
imp 1113 8
all 1114
imp 1115 8
= 164 242
imp 1117 8
all 1118
imp 1119 8
+ 247 44
= 12 1121
imp 1122 8
all 1123
imp 1124 8
imp 1125 8
imp 1120 1126
imp 1127 8
imp 677 504
all 1129
imp 1130 8
imp 673 1131
imp 1132 8
imp 1133 8
imp 21 1134
imp 1135 8
imp 1136 8
all 1137
imp 1138 8
imp 1139 8
all 1140
imp 1141 8
imp 1142 493
imp 1143 8
imp 1144 8
imp 65 1145
imp 1146 8
imp 1147 8
all 1148
imp 1149 8
imp 1150 8
all 1151
imp 1152 8
imp 981 1153
all 1154
imp 1155 8
imp 1128 1156
imp 1157 8
imp 1158 8
imp 21 1159
imp 1160 8
imp 1161 8
all 1162
imp 1163 8
imp 1164 8
all 1165
imp 1166 8
= 202 242
imp 1168 8
all 1169
imp 1170 8
+ 247 25
= 12 1172
imp 1173 8
all 1174
imp 1175 8
imp 1176 8
imp 1171 1177
imp 1178 8
imp 677 590
all 1180
imp 1181 8
imp 673 1182
imp 1183 8
imp 1184 8
imp 21 1185
imp 1186 8
imp 1187 8
all 1188
imp 1189 8
imp 1190 8
all 1191
imp 1192 8
imp 1193 493
imp 1194 8
imp 1195 8
imp 65 1196
imp 1197 8
imp 1198 8
all 1199
imp 1200 8
imp 1201 8
all 1202
imp 1203 8
imp 981 1204
all 1205
imp 1206 8
imp 1179 1207
imp 1208 8
imp 1209 8
imp 21 1210
imp 1211 8
imp 1212 8
all 1213
imp 1214 8
imp 1215 8
all 1216
imp 1217 8
* 163 321
s 1219
= 50 1220
imp 1221 8
all 1222
imp 1223 8
* 2 1220
+ 1225 12
= 342 1226
imp 1227 8
all 1228
imp 1229 8
imp 1230 8
imp 1224 1231
imp 1232 8
+ 658 2
= 1234 44
imp 1235 8
all 1236
imp 1237 8
imp 1238 96
+ 44 2
= 1240 83
imp 1241 8
all 1242
imp 1243 8
+ 91 22
= 1245 203
= 50 88
imp 1247 8
all 1248
imp 1249 8
imp 1250 159
all 1251
all 1252
s 445
* 1254 4
s 1255
= 164 1256
imp 1257 8
all 1258
imp 1259 8
* 2 1256
+ 1261 44
= 12 1262
imp 1263 8
all 1264
imp 1265 8
imp 1266 8
imp 1260 1267
imp 1268 8
imp 1269 8
imp 1253 1270
imp 1271 8
imp 1272 8
imp 119 1273
imp 1274 8
imp 1275 8
all 1276
imp 1277 8
imp 1278 8
all 1279
imp 1280 8
= 50 342
imp 1282 8
all 1283
imp 1284 8
imp 1285 159
all 1286
all 1287
= 202 660
imp 1289 8
all 1290
imp 1291 8
+ 665 25
= 12 1293
imp 1294 8
all 1295
imp 1296 8
imp 1297 8
imp 1292 1298
imp 1299 8
imp 1300 8
imp 1288 1301
imp 1302 8
imp 1303 8
imp 119 1304
imp 1305 8
imp 1306 8
all 1307
imp 1308 8
imp 1309 8
all 1310
imp 1311 8
imp 1312 274
imp 1313 8
imp 1314 8
imp 1281 1315
imp 1316 8
imp 1317 8
imp 1246 1318
imp 1319 8
imp 1320 8
all 1321
imp 1322 8
imp 1323 8
all 1324
imp 1325 8
imp 1326 8
all 1327
imp 1328 8
imp 1329 8
all 1330
imp 1331 8
imp 1244 1332
imp 1333 8
imp 1239 1334
imp 1335 8
imp 1336 462
imp 1337 8
imp 1338 8
imp 1233 1339
imp 1340 8
imp 1341 8
all 1342
imp 1343 8
imp 1344 8
all 1345
imp 1346 8
imp 1347 493
imp 1348 8
imp 1349 8
imp 65 1350
imp 1351 8
imp 1352 8
all 1353
imp 1354 8
imp 1355 8
all 1356
imp 1357 8
imp 981 1358
all 1359
imp 1360 8
imp 255 1361
imp 1362 8
imp 1363 8
imp 21 1364
imp 1365 8
imp 1366 8
all 1367
imp 1368 8
imp 1369 8
all 1370
imp 1371 8
+ 12 2
= 1373 4
imp 1372 1374
imp 1218 1375
imp 1167 1376
imp 1116 1377
all 1378
all 1379
all 1380
all 1381
all 1382
all 1383
imp 1384 1384
imp 794 304
imp 792 307
imp 1387 8
imp 1386 1388
imp 1389 8
imp 1390 8
imp 788 1391
imp 1392 8
imp 1393 8
all 1394
imp 1395 8
imp 1396 893
imp 1397 8
imp 1398 8
all 1399
imp 1400 8
imp 1401 8
all 1402
imp 1403 8
imp 1404 919
imp 1405 8
imp 1406 8
all 1407
imp 1408 8
imp 1409 8
all 1410
imp 1411 8
imp 1412 493
imp 1413 8
imp 1414 8
imp 65 1415
imp 1416 8
imp 1417 8
all 1418
imp 1419 8
imp 1420 8
all 1421
imp 1422 8
imp 677 1423
all 1424
imp 1425 8
imp 673 1426
imp 1427 8
imp 1428 8
imp 21 1429
imp 1430 8
imp 1431 8
all 1432
imp 1433 8
imp 1434 8
all 1435
imp 1436 8
imp 1437 493
imp 1438 8
imp 1439 8
imp 65 1440
imp 1441 8
imp 1442 8
all 1443
imp 1444 8
imp 1445 8
all 1446
imp 1447 8
imp 657 1448
all 1449
imp 1450 8
imp 653 1451
imp 1452 8
imp 1453 8
imp 21 1454
imp 1455 8
imp 1456 8
all 1457
imp 1458 8
imp 1459 8
all 1460
imp 1461 8
imp 1012 558
imp 1463 8
imp 1464 8
all 1465
imp 1466 8
imp 1467 436
imp 1468 8
imp 1469 8
all 1470
imp 1471 8
imp 1472 8
all 1473
imp 1474 8
imp 1475 1043
imp 1476 8
imp 1477 8
all 1478
imp 1479 8
imp 1480 8
all 1481
imp 1482 8
imp 1483 493
imp 1484 8
imp 1485 8
imp 65 1486
imp 1487 8
imp 1488 8
all 1489
imp 1490 8
imp 1491 8
all 1492
imp 1493 8
imp 87 1494
all 1495
imp 1496 8
imp 82 1497
imp 1498 8
imp 1499 8
imp 21 1500
imp 1501 8
imp 1502 8
all 1503
imp 1504 8
imp 1505 8
all 1506
imp 1507 8
imp 1508 493
imp 1509 8
imp 1510 8
imp 65 1511
imp 1512 8
imp 1513 8
all 1514
imp 1515 8
imp 1516 8
all 1517
imp 1518 8
imp 981 1519
all 1520
imp 1521 8
imp 255 1522
imp 1523 8
imp 1524 8
imp 21 1525
imp 1526 8
imp 1527 8
all 1528
imp 1529 8
imp 1530 8
all 1531
imp 1532 8
imp 1533 1102
imp 1462 1534
all 1535
all 1536
all 1537
all 1538
all 1539
all 1540
all 1541
imp 1542 1542
* 319 4
s 1544
= 24 1545
imp 1546 8
all 1547
imp 1548 8
* 2 1545
+ 1550 22
= 12 1551
imp 1552 8
all 1553
imp 1554 8
imp 1555 8
imp 1549 1556
imp 1557 8
= 43 91
imp 1559 8
all 1560
imp 1561 8
* 805 4
s 1563
= 24 1564
imp 1565 8
all 1566
imp 1567 8
* 2 1564
+ 1569 22
= 12 1570
imp 1571 8
all 1572
imp 1573 8
imp 1574 8
imp 1568 1575
imp 1576 8
= 43 342
imp 1578 8
all 1579
imp 1580 8
imp 1581 1062
all 1582
imp 1583 8
imp 1577 1584
imp 1585 8
imp 1586 8
imp 21 1587
imp 1588 8
imp 1589 8
all 1590
imp 1591 8
imp 1592 8
all 1593
imp 1594 8
imp 1595 493
imp 1596 8
imp 1597 8
imp 65 1598
imp 1599 8
imp 1600 8
all 1601
imp 1602 8
imp 1603 8
all 1604
imp 1605 8
imp 1562 1606
all 1607
imp 1608 8
imp 1558 1609
imp 1610 8
imp 1611 8
imp 21 1612
imp 1613 8
imp 1614 8
all 1615
imp 1616 8
imp 1617 8
all 1618
imp 1619 8
imp 1620 8
all 1621
= 24 345
imp 1623 8
all 1624
imp 1625 8
+ 350 22
= 12 1627
imp 1628 8
all 1629
imp 1630 8
imp 1631 8
imp 1626 1632
imp 1633 8
= 43 203
imp 1635 8
all 1636
imp 1637 8
s 730
+ 1639 2
= 1640 91
imp 1641 8
all 1642
imp 1643 8
imp 1644 96
= 98 730
imp 1646 8
all 1647
imp 1648 8
v n24
= 103 1650
v n29
= 50 1652
imp 1653 8
all 1654
imp 1655 8
imp 1656 159
all 1657
all 1658
s 120
* 1660 4
s 1661
= 164 1662
imp 1663 8
all 1664
imp 1665 8
* 2 1662
+ 1667 44
= 12 1668
imp 1669 8
all 1670
imp 1671 8
imp 1672 8
imp 1666 1673
imp 1674 8
imp 1675 8
imp 1659 1676
imp 1677 8
imp 1678 8
imp 119 1679
imp 1680 8
imp 1681 8
all 1682
imp 1683 8
imp 1684 8
all 1685
imp 1686 8
imp 1687 277
imp 1688 8
imp 1689 8
imp 1651 1690
imp 1691 8
imp 1692 8
all 1693
imp 1694 8
imp 1695 8
all 1696
imp 1697 8
imp 1698 8
all 1699
imp 1700 8
imp 1701 8
all 1702
imp 1703 8
imp 1649 1704
imp 1705 8
imp 1645 1706
imp 1707 8
imp 1708 312
imp 1709 8
imp 1710 8
all 1711
imp 1712 8
imp 1713 436
imp 1714 8
imp 1715 8
all 1716
imp 1717 8
imp 1718 8
all 1719
imp 1720 8
* 67 88
s 1722
= 43 1723
imp 1724 8
all 1725
imp 1726 8
* 2 1723
+ 1728 4
= 371 1729
imp 1730 8
all 1731
imp 1732 8
imp 1733 8
imp 1727 1734
imp 1735 8
imp 1736 462
imp 1737 8
imp 1738 8
imp 1721 1739
imp 1740 8
imp 1741 8
all 1742
imp 1743 8
imp 1744 8
all 1745
imp 1746 8
imp 1747 493
imp 1748 8
imp 1749 8
imp 65 1750
imp 1751 8
imp 1752 8
all 1753
imp 1754 8
imp 1755 8
all 1756
imp 1757 8
imp 1638 1758
all 1759
imp 1760 8
imp 1634 1761
imp 1762 8
imp 1763 8
imp 21 1764
imp 1765 8
imp 1766 8
all 1767
imp 1768 8
imp 1769 8
all 1770
imp 1771 8
imp 1772 493
imp 1773 8
imp 1774 8
imp 65 1775
imp 1776 8
imp 1777 8
all 1778
imp 1779 8
imp 1780 8
all 1781
imp 1782 8
imp 48 1783
all 1784
imp 1785 8
imp 41 1786
imp 1787 8
imp 1788 8
imp 21 1789
imp 1790 8
imp 1791 8
all 1792
imp 1793 8
imp 1794 8
all 1795
imp 1796 8
imp 1797 8
all 1798
imp 1799 8
s 104
+ 1801 2
= 1802 91
imp 1803 8
all 1804
imp 1805 8
imp 1806 96
= 98 104
imp 1808 8
all 1809
imp 1810 8
= 103 165
v n30
= 50 1813
imp 1814 8
all 1815
imp 1816 8
imp 1817 159
all 1818
all 1819
s 693
* 1821 4
s 1822
= 164 1823
imp 1824 8
all 1825
imp 1826 8
* 2 1823
+ 1828 44
= 12 1829
imp 1830 8
all 1831
imp 1832 8
imp 1833 8
imp 1827 1834
imp 1835 8
imp 1836 8
imp 1820 1837
imp 1838 8
imp 1839 8
imp 119 1840
imp 1841 8
imp 1842 8
all 1843
imp 1844 8
imp 1845 8
all 1846
imp 1847 8
imp 1848 277
imp 1849 8
imp 1850 8
imp 1812 1851
imp 1852 8
imp 1853 8
all 1854
imp 1855 8
imp 1856 8
all 1857
imp 1858 8
imp 1859 8
all 1860
imp 1861 8
imp 1862 8
all 1863
imp 1864 8
imp 1811 1865
imp 1866 8
imp 1807 1867
imp 1868 8
imp 1869 312
imp 1870 8
imp 1871 8
all 1872
imp 1873 8
imp 1874 436
imp 1875 8
imp 1876 8
all 1877
imp 1878 8
imp 1879 8
all 1880
imp 1881 8
* 67 371
s 1883
= 43 1884
imp 1885 8
all 1886
imp 1887 8
* 2 1884
+ 1889 4
= 730 1890
imp 1891 8
all 1892
imp 1893 8
imp 1894 8
imp 1888 1895
imp 1896 8
imp 1897 462
imp 1898 8
imp 1899 8
imp 1882 1900
imp 1901 8
imp 1902 8
all 1903
imp 1904 8
imp 1905 8
all 1906
imp 1907 8
imp 1908 493
imp 1909 8
imp 1910 8
imp 65 1911
imp 1912 8
imp 1913 8
all 1914
imp 1915 8
imp 1916 8
all 1917
imp 1918 8
imp 87 1919
all 1920
imp 1921 8
imp 82 1922
imp 1923 8
imp 1924 8
imp 21 1925
imp 1926 8
imp 1927 8
all 1928
imp 1929 8
imp 1930 8
all 1931
imp 1932 8
imp 1933 493
imp 1934 8
imp 1935 8
imp 65 1936
imp 1937 8
imp 1938 8
all 1939
imp 1940 8
imp 1941 8
all 1942
imp 1943 8
imp 48 1944
all 1945
imp 1946 8
imp 41 1947
imp 1948 8
imp 1949 8
imp 21 1950
imp 1951 8
imp 1952 8
all 1953
imp 1954 8
imp 1955 8
all 1956
imp 1957 8
imp 1958 8
all 1959
imp 1960 8
all 1961
* 67 730
s 1963
= 43 1964
imp 1965 8
all 1966
imp 1967 8
* 2 1964
+ 1969 4
= 104 1970
imp 1971 8
all 1972
imp 1973 8
imp 1974 8
imp 1968 1975
imp 1976 8
imp 1977 462
imp 1978 8
imp 1979 8
imp 444 1980
imp 1981 8
imp 1982 8
all 1983
imp 1984 8
imp 1985 8
all 1986
imp 1987 8
imp 1988 493
imp 1989 8
imp 1990 8
imp 65 1991
imp 1992 8
imp 1993 8
all 1994
imp 1995 8
imp 1996 8
all 1997
imp 1998 8
imp 87 1999
all 2000
imp 2001 8
imp 82 2002
imp 2003 8
imp 2004 8
imp 21 2005
imp 2006 8
imp 2007 8
all 2008
imp 2009 8
imp 2010 8
all 2011
imp 2012 8
imp 2013 493
imp 2014 8
imp 2015 8
imp 65 2016
imp 2017 8
imp 2018 8
all 2019
imp 2020 8
imp 2021 8
all 2022
imp 2023 8
imp 48 2024
all 2025
imp 2026 8
imp 41 2027
imp 2028 8
imp 2029 8
imp 21 2030
imp 2031 8
imp 2032 8
all 2033
imp 2034 8
imp 2035 8
all 2036
imp 2037 8
imp 2038 8
all 2039
imp 2040 8
all 2041
all 2042
= 691 453
imp 2044 8
all 2045
imp 2046 8
imp 2047 8
imp 451 2048
imp 2049 8
imp 2050 462
imp 2051 8
imp 2052 8
imp 444 2053
imp 2054 8
imp 2055 8
all 2056
imp 2057 8
imp 2058 8
all 2059
imp 2060 8
imp 2061 493
imp 2062 8
imp 2063 8
imp 65 2064
imp 2065 8
imp 2066 8
all 2067
imp 2068 8
imp 2069 8
all 2070
imp 2071 8
imp 87 2072
all 2073
imp 2074 8
imp 82 2075
imp 2076 8
imp 2077 8
imp 21 2078
imp 2079 8
imp 2080 8
all 2081
imp 2082 8
imp 2083 8
all 2084
imp 2085 8
imp 2086 493
imp 2087 8
imp 2088 8
imp 65 2089
imp 2090 8
imp 2091 8
all 2092
imp 2093 8
imp 2094 8
all 2095
imp 2096 8
imp 48 2097
all 2098
imp 2099 8
imp 41 2100
imp 2101 8
imp 2102 8
imp 21 2103
imp 2104 8
imp 2105 8
all 2106
imp 2107 8
imp 2108 8
all 2109
imp 2110 8
imp 2111 8
all 2112
imp 2113 8
all 2114
all 2115
all 2116
hyp
mp 551 2118 2118
spec 550 44 2119
spec 2117 25 2120
spec 2043 22 2121
spec 1962 22 2122
spec 1800 22 2123
+ 22 4
= 2125 12
s 91
* 2127 4
s 2128
= 24 2129
imp 2130 8
all 2131
imp 2132 8
* 2 2129
+ 2134 22
= 12 2135
imp 2136 8
all 2137
imp 2138 8
imp 2139 8
imp 2133 2140
imp 2141 8
v n9
= 43 2143
imp 2144 8
all 2145
imp 2146 8
imp 1708 558
imp 2148 8
imp 2149 8
all 2150
imp 2151 8
imp 2152 436
imp 2153 8
imp 2154 8
all 2155
imp 2156 8
imp 2157 8
all 2158
imp 2159 8
imp 2160 1739
imp 2161 8
imp 2162 8
all 2163
imp 2164 8
imp 2165 8
all 2166
imp 2167 8
imp 2168 493
imp 2169 8
imp 2170 8
imp 65 2171
imp 2172 8
imp 2173 8
all 2174
imp 2175 8
imp 2176 8
all 2177
imp 2178 8
imp 1638 2179
all 2180
imp 2181 8
imp 1634 2182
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
imp 2193 493
imp 2194 8
imp 2195 8
imp 65 2196
imp 2197 8
imp 2198 8
all 2199
imp 2200 8
imp 2201 8
all 2202
imp 2203 8
imp 2147 2204
all 2205
imp 2206 8
imp 2142 2207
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
imp 2218 8
all 2219
= 24 206
imp 2221 8
all 2222
imp 2223 8
+ 211 22
= 12 2225
imp 2226 8
all 2227
imp 2228 8
imp 2229 8
imp 2224 2230
imp 2231 8
= 43 332
imp 2233 8
all 2234
imp 2235 8
imp 1869 558
imp 2237 8
imp 2238 8
all 2239
imp 2240 8
imp 2241 436
imp 2242 8
imp 2243 8
all 2244
imp 2245 8
imp 2246 8
all 2247
imp 2248 8
imp 2249 1900
imp 2250 8
imp 2251 8
all 2252
imp 2253 8
imp 2254 8
all 2255
imp 2256 8
imp 2257 493
imp 2258 8
imp 2259 8
imp 65 2260
imp 2261 8
imp 2262 8
all 2263
imp 2264 8
imp 2265 8
all 2266
imp 2267 8
imp 2236 2268
all 2269
imp 2270 8
imp 2232 2271
imp 2272 8
imp 2273 8
imp 21 2274
imp 2275 8
imp 2276 8
all 2277
imp 2278 8
imp 2279 8
all 2280
imp 2281 8
imp 2282 493
imp 2283 8
imp 2284 8
imp 65 2285
imp 2286 8
imp 2287 8
all 2288
imp 2289 8
imp 2290 8
all 2291
imp 2292 8
imp 48 2293
all 2294
imp 2295 8
imp 41 2296
imp 2297 8
imp 2298 8
imp 21 2299
imp 2300 8
imp 2301 8
all 2302
imp 2303 8
imp 2304 8
all 2305
imp 2306 8
imp 2307 8
all 2308
imp 2309 8
s 691
+ 2311 2
= 2312 91
imp 2313 8
all 2314
imp 2315 8
imp 2316 96
= 98 691
imp 2318 8
all 2319
imp 2320 8
= 103 701
v n31
= 50 2323
imp 2324 8
all 2325
imp 2326 8
imp 2327 159
all 2328
all 2329
s 1652
* 2331 4
s 2332
= 164 2333
imp 2334 8
all 2335
imp 2336 8
* 2 2333
+ 2338 44
= 12 2339
imp 2340 8
all 2341
imp 2342 8
imp 2343 8
imp 2337 2344
imp 2345 8
imp 2346 8
imp 2330 2347
imp 2348 8
imp 2349 8
imp 119 2350
imp 2351 8
imp 2352 8
all 2353
imp 2354 8
imp 2355 8
all 2356
imp 2357 8
imp 2358 277
imp 2359 8
imp 2360 8
imp 2322 2361
imp 2362 8
imp 2363 8
all 2364
imp 2365 8
imp 2366 8
all 2367
imp 2368 8
imp 2369 8
all 2370
imp 2371 8
imp 2372 8
all 2373
imp 2374 8
imp 2321 2375
imp 2376 8
imp 2317 2377
imp 2378 8
imp 2379 558
imp 2380 8
imp 2381 8
all 2382
imp 2383 8
imp 2384 436
imp 2385 8
imp 2386 8
all 2387
imp 2388 8
imp 2389 8
all 2390
imp 2391 8
imp 2392 1980
imp 2393 8
imp 2394 8
all 2395
imp 2396 8
imp 2397 8
all 2398
imp 2399 8
imp 2400 493
imp 2401 8
imp 2402 8
imp 65 2403
imp 2404 8
imp 2405 8
all 2406
imp 2407 8
imp 2408 8
all 2409
imp 2410 8
imp 87 2411
all 2412
imp 2413 8
imp 82 2414
imp 2415 8
imp 2416 8
imp 21 2417
imp 2418 8
imp 2419 8
all 2420
imp 2421 8
imp 2422 8
all 2423
imp 2424 8
imp 2425 493
imp 2426 8
imp 2427 8
imp 65 2428
imp 2429 8
imp 2430 8
all 2431
imp 2432 8
imp 2433 8
all 2434
imp 2435 8
imp 48 2436
all 2437
imp 2438 8
imp 41 2439
imp 2440 8
imp 2441 8
imp 21 2442
imp 2443 8
imp 2444 8
all 2445
imp 2446 8
imp 2447 8
all 2448
imp 2449 8
imp 2450 8
all 2451
imp 2452 8
all 2453
* 67 104
s 2455
= 43 2456
imp 2457 8
all 2458
imp 2459 8
* 2 2456
+ 2461 4
= 691 2462
imp 2463 8
all 2464
imp 2465 8
imp 2466 8
imp 2460 2467
imp 2468 8
imp 2469 462
imp 2470 8
imp 2471 8
imp 571 2472
imp 2473 8
imp 2474 8
all 2475
imp 2476 8
imp 2477 8
all 2478
imp 2479 8
imp 2480 493
imp 2481 8
imp 2482 8
imp 65 2483
imp 2484 8
imp 2485 8
all 2486
imp 2487 8
imp 2488 8
all 2489
imp 2490 8
imp 87 2491
all 2492
imp 2493 8
imp 82 2494
imp 2495 8
imp 2496 8
imp 21 2497
imp 2498 8
imp 2499 8
all 2500
imp 2501 8
imp 2502 8
all 2503
imp 2504 8
imp 2505 493
imp 2506 8
imp 2507 8
imp 65 2508
imp 2509 8
imp 2510 8
all 2511
imp 2512 8
imp 2513 8
all 2514
imp 2515 8
imp 48 2516
all 2517
imp 2518 8
imp 41 2519
imp 2520 8
imp 2521 8
imp 21 2522
imp 2523 8
imp 2524 8
all 2525
imp 2526 8
imp 2527 8
all 2528
imp 2529 8
imp 2530 8
all 2531
imp 2532 8
all 2533
all 2534
= 1650 453
imp 2536 8
all 2537
imp 2538 8
imp 2539 8
imp 451 2540
imp 2541 8
imp 2542 462
imp 2543 8
imp 2544 8
imp 571 2545
imp 2546 8
imp 2547 8
all 2548
imp 2549 8
imp 2550 8
all 2551
imp 2552 8
imp 2553 493
imp 2554 8
imp 2555 8
imp 65 2556
imp 2557 8
imp 2558 8
all 2559
imp 2560 8
imp 2561 8
all 2562
imp 2563 8
imp 87 2564
all 2565
imp 2566 8
imp 82 2567
imp 2568 8
imp 2569 8
imp 21 2570
imp 2571 8
imp 2572 8
all 2573
imp 2574 8
imp 2575 8
all 2576
imp 2577 8
imp 2578 493
imp 2579 8
imp 2580 8
imp 65 2581
imp 2582 8
imp 2583 8
all 2584
imp 2585 8
imp 2586 8
all 2587
imp 2588 8
imp 48 2589
all 2590
imp 2591 8
imp 41 2592
imp 2593 8
imp 2594 8
imp 21 2595
imp 2596 8
imp 2597 8
all 2598
imp 2599 8
imp 2600 8
all 2601
imp 2602 8
imp 2603 8
all 2604
imp 2605 8
all 2606
all 2607
all 2608
mp 637 2118 2118
spec 636 239 2610
spec 2609 44 2611
spec 2535 25 2612
spec 2454 25 2613
spec 2310 25 2614
+ 25 12
= 2616 22
+ 44 22
= 2618 2
+ 4 12
+ 12 22
= 2621 2
= 2 25
+ 240 2
= 2624 2129
imp 2625 8
all 2626
imp 2627 8
+ 2134 239
= 12 2629
imp 2630 8
all 2631
imp 2632 8
imp 2633 8
imp 2628 2634
imp 2635 8
= 1640 342
imp 2637 8
all 2638
imp 2639 8
imp 2640 96
= 685 730
imp 2642 8
all 2643
imp 2644 8
= 690 1650
imp 1687 767
imp 2647 8
imp 2648 8
imp 2646 2649
imp 2650 8
imp 2651 8
all 2652
imp 2653 8
imp 2654 8
all 2655
imp 2656 8
imp 2657 8
all 2658
imp 2659 8
imp 2660 8
all 2661
imp 2662 8
imp 2645 2663
imp 2664 8
imp 2641 2665
imp 2666 8
imp 2667 1391
imp 2668 8
imp 2669 8
all 2670
imp 2671 8
imp 2672 893
imp 2673 8
imp 2674 8
all 2675
imp 2676 8
imp 2677 8
all 2678
imp 2679 8
* 163 88
s 2681
= 43 2682
imp 2683 8
all 2684
imp 2685 8
* 2 2682
+ 2687 4
= 371 2688
imp 2689 8
all 2690
imp 2691 8
imp 2692 8
imp 2686 2693
imp 2694 8
imp 2695 462
imp 2696 8
imp 2697 8
imp 2680 2698
imp 2699 8
imp 2700 8
all 2701
imp 2702 8
imp 2703 8
all 2704
imp 2705 8
imp 2706 493
imp 2707 8
imp 2708 8
imp 65 2709
imp 2710 8
imp 2711 8
all 2712
imp 2713 8
imp 2714 8
all 2715
imp 2716 8
imp 1638 2717
all 2718
imp 2719 8
imp 1634 2720
imp 2721 8
imp 2722 8
imp 21 2723
imp 2724 8
imp 2725 8
all 2726
imp 2727 8
imp 2728 8
all 2729
imp 2730 8
imp 2731 493
imp 2732 8
imp 2733 8
imp 65 2734
imp 2735 8
imp 2736 8
all 2737
imp 2738 8
imp 2739 8
all 2740
imp 2741 8
imp 2147 2742
all 2743
imp 2744 8
imp 2636 2745
imp 2746 8
imp 2747 8
imp 21 2748
imp 2749 8
imp 2750 8
all 2751
imp 2752 8
imp 2753 8
all 2754
imp 2755 8
s 2143
* 2757 4
s 2758
= 320 2759
imp 2760 8
all 2761
imp 2762 8
* 2 2759
+ 2764 318
= 12 2765
imp 2766 8
all 2767
imp 2768 8
imp 2769 8
imp 2763 2770
imp 2771 8
= 43 66
imp 2773 8
all 2774
imp 2775 8
= 1802 342
imp 2777 8
all 2778
imp 2779 8
imp 2780 96
= 685 104
imp 2782 8
all 2783
imp 2784 8
= 690 165
imp 1848 767
imp 2787 8
imp 2788 8
imp 2786 2789
imp 2790 8
imp 2791 8
all 2792
imp 2793 8
imp 2794 8
all 2795
imp 2796 8
imp 2797 8
all 2798
imp 2799 8
imp 2800 8
all 2801
imp 2802 8
imp 2785 2803
imp 2804 8
imp 2781 2805
imp 2806 8
imp 2807 1391
imp 2808 8
imp 2809 8
all 2810
imp 2811 8
imp 2812 893
imp 2813 8
imp 2814 8
all 2815
imp 2816 8
imp 2817 8
all 2818
imp 2819 8
* 163 371
s 2821
= 43 2822
imp 2823 8
all 2824
imp 2825 8
* 2 2822
+ 2827 4
= 730 2828
imp 2829 8
all 2830
imp 2831 8
imp 2832 8
imp 2826 2833
imp 2834 8
imp 2835 462
imp 2836 8
imp 2837 8
imp 2820 2838
imp 2839 8
imp 2840 8
all 2841
imp 2842 8
imp 2843 8
all 2844
imp 2845 8
imp 2846 493
imp 2847 8
imp 2848 8
imp 65 2849
imp 2850 8
imp 2851 8
all 2852
imp 2853 8
imp 2854 8
all 2855
imp 2856 8
imp 2236 2857
all 2858
imp 2859 8
imp 2232 2860
imp 2861 8
imp 2862 8
imp 21 2863
imp 2864 8
imp 2865 8
all 2866
imp 2867 8
imp 2868 8
all 2869
imp 2870 8
imp 2871 493
imp 2872 8
imp 2873 8
imp 65 2874
imp 2875 8
imp 2876 8
all 2877
imp 2878 8
imp 2879 8
all 2880
imp 2881 8
imp 2776 2882
all 2883
imp 2884 8
imp 2772 2885
imp 2886 8
imp 2887 8
imp 21 2888
imp 2889 8
imp 2890 8
all 2891
imp 2892 8
imp 2893 8
all 2894
imp 2895 8
= 24 2759
imp 2897 8
all 2898
imp 2899 8
+ 2764 22
= 12 2901
imp 2902 8
all 2903
imp 2904 8
imp 2905 8
imp 2900 2906
imp 2907 8
imp 2776 2293
all 2909
imp 2910 8
imp 2908 2911
imp 2912 8
imp 2913 8
imp 21 2914
imp 2915 8
imp 2916 8
all 2917
imp 2918 8
imp 2919 8
all 2920
imp 2921 8
= 25 2
imp 2922 2923
imp 2896 2924
= 202 69
imp 2926 8
all 2927
imp 2928 8
+ 74 25
= 12 2930
imp 2931 8
all 2932
imp 2933 8
imp 2934 8
imp 2929 2935
imp 2936 8
s 332
* 2938 4
s 2939
= 24 2940
imp 2941 8
all 2942
imp 2943 8
* 2 2940
+ 2945 22
= 12 2946
imp 2947 8
all 2948
imp 2949 8
imp 2950 8
imp 2944 2951
imp 2952 8
= 43 194
imp 2954 8
all 2955
imp 2956 8
= 2312 342
imp 2958 8
all 2959
imp 2960 8
imp 2961 96
= 685 691
imp 2963 8
all 2964
imp 2965 8
= 690 701
imp 2358 767
imp 2968 8
imp 2969 8
imp 2967 2970
imp 2971 8
imp 2972 8
all 2973
imp 2974 8
imp 2975 8
all 2976
imp 2977 8
imp 2978 8
all 2979
imp 2980 8
imp 2981 8
all 2982
imp 2983 8
imp 2966 2984
imp 2985 8
imp 2962 2986
imp 2987 8
imp 2988 1391
imp 2989 8
imp 2990 8
all 2991
imp 2992 8
imp 2993 893
imp 2994 8
imp 2995 8
all 2996
imp 2997 8
imp 2998 8
all 2999
imp 3000 8
* 163 730
s 3002
= 43 3003
imp 3004 8
all 3005
imp 3006 8
* 2 3003
+ 3008 4
= 104 3009
imp 3010 8
all 3011
imp 3012 8
imp 3013 8
imp 3007 3014
imp 3015 8
imp 3016 462
imp 3017 8
imp 3018 8
imp 3001 3019
imp 3020 8
imp 3021 8
all 3022
imp 3023 8
imp 3024 8
all 3025
imp 3026 8
imp 3027 493
imp 3028 8
imp 3029 8
imp 65 3030
imp 3031 8
imp 3032 8
all 3033
imp 3034 8
imp 3035 8
all 3036
imp 3037 8
imp 2957 3038
all 3039
imp 3040 8
imp 2953 3041
imp 3042 8
imp 3043 8
imp 21 3044
imp 3045 8
imp 3046 8
all 3047
imp 3048 8
imp 3049 8
all 3050
imp 3051 8
imp 3052 493
imp 3053 8
imp 3054 8
imp 65 3055
imp 3056 8
imp 3057 8
all 3058
imp 3059 8
imp 3060 8
all 3061
imp 3062 8
imp 87 3063
all 3064
imp 3065 8
imp 2937 3066
imp 3067 8
imp 3068 8
imp 21 3069
imp 3070 8
imp 3071 8
all 3072
imp 3073 8
imp 3074 8
all 3075
imp 3076 8
imp 2957 2411
all 3078
imp 3079 8
imp 2953 3080
imp 3081 8
imp 3082 8
imp 21 3083
imp 3084 8
imp 3085 8
all 3086
imp 3087 8
imp 3088 8
all 3089
imp 3090 8
imp 3091 493
imp 3092 8
imp 3093 8
imp 65 3094
imp 3095 8
imp 3096 8
all 3097
imp 3098 8
imp 3099 8
all 3100
imp 3101 8
imp 87 3102
all 3103
imp 3104 8
imp 82 3105
imp 3106 8
imp 3107 8
imp 21 3108
imp 3109 8
imp 3110 8
all 3111
imp 3112 8
imp 3113 8
all 3114
imp 3115 8
imp 3116 1102
imp 3077 3117
all 3118
s 194
* 3120 4
s 3121
= 24 3122
imp 3123 8
all 3124
imp 3125 8
* 2 3122
+ 3127 22
= 12 3128
imp 3129 8
all 3130
imp 3131 8
imp 3132 8
imp 3126 3133
imp 3134 8
= 43 445
imp 3136 8
all 3137
imp 3138 8
s 1650
+ 3140 2
= 3141 342
imp 3142 8
all 3143
imp 3144 8
imp 3145 96
= 685 1650
imp 3147 8
all 3148
imp 3149 8
= 690 120
v n32
= 50 3152
imp 3153 8
all 3154
imp 3155 8
imp 3156 159
all 3157
all 3158
s 1813
* 3160 4
s 3161
= 164 3162
imp 3163 8
all 3164
imp 3165 8
* 2 3162
+ 3167 44
= 12 3168
imp 3169 8
all 3170
imp 3171 8
imp 3172 8
imp 3166 3173
imp 3174 8
imp 3175 8
imp 3159 3176
imp 3177 8
imp 3178 8
imp 119 3179
imp 3180 8
imp 3181 8
all 3182
imp 3183 8
imp 3184 8
all 3185
imp 3186 8
imp 3187 767
imp 3188 8
imp 3189 8
imp 3151 3190
imp 3191 8
imp 3192 8
all 3193
imp 3194 8
imp 3195 8
all 3196
imp 3197 8
imp 3198 8
all 3199
imp 3200 8
imp 3201 8
all 3202
imp 3203 8
imp 3150 3204
imp 3205 8
imp 3146 3206
imp 3207 8
imp 3208 1391
imp 3209 8
imp 3210 8
all 3211
imp 3212 8
imp 3213 893
imp 3214 8
imp 3215 8
all 3216
imp 3217 8
imp 3218 8
all 3219
imp 3220 8
* 163 104
s 3222
= 43 3223
imp 3224 8
all 3225
imp 3226 8
* 2 3223
+ 3228 4
= 691 3229
imp 3230 8
all 3231
imp 3232 8
imp 3233 8
imp 3227 3234
imp 3235 8
imp 3236 462
imp 3237 8
imp 3238 8
imp 3221 3239
imp 3240 8
imp 3241 8
all 3242
imp 3243 8
imp 3244 8
all 3245
imp 3246 8
imp 3247 493
imp 3248 8
imp 3249 8
imp 65 3250
imp 3251 8
imp 3252 8
all 3253
imp 3254 8
imp 3255 8
all 3256
imp 3257 8
imp 3139 3258
all 3259
imp 3260 8
imp 3135 3261
imp 3262 8
imp 3263 8
imp 21 3264
imp 3265 8
imp 3266 8
all 3267
imp 3268 8
imp 3269 8
all 3270
imp 3271 8
imp 3272 493
imp 3273 8
imp 3274 8
imp 65 3275
imp 3276 8
imp 3277 8
all 3278
imp 3279 8
imp 3280 8
all 3281
imp 3282 8
imp 657 3283
all 3284
imp 3285 8
imp 653 3286
imp 3287 8
imp 3288 8
imp 21 3289
imp 3290 8
imp 3291 8
all 3292
imp 3293 8
imp 3294 8
all 3295
imp 3296 8
= 3141 91
imp 3298 8
all 3299
imp 3300 8
imp 3301 96
= 98 1650
imp 3303 8
all 3304
imp 3305 8
= 103 120
imp 3187 277
imp 3308 8
imp 3309 8
imp 3307 3310
imp 3311 8
imp 3312 8
all 3313
imp 3314 8
imp 3315 8
all 3316
imp 3317 8
imp 3318 8
all 3319
imp 3320 8
imp 3321 8
all 3322
imp 3323 8
imp 3306 3324
imp 3325 8
imp 3302 3326
imp 3327 8
imp 3328 558
imp 3329 8
imp 3330 8
all 3331
imp 3332 8
imp 3333 436
imp 3334 8
imp 3335 8
all 3336
imp 3337 8
imp 3338 8
all 3339
imp 3340 8
imp 3341 2472
imp 3342 8
imp 3343 8
all 3344
imp 3345 8
imp 3346 8
all 3347
imp 3348 8
imp 3349 493
imp 3350 8
imp 3351 8
imp 65 3352
imp 3353 8
imp 3354 8
all 3355
imp 3356 8
imp 3357 8
all 3358
imp 3359 8
imp 87 3360
all 3361
imp 3362 8
imp 82 3363
imp 3364 8
imp 3365 8
imp 21 3366
imp 3367 8
imp 3368 8
all 3369
imp 3370 8
imp 3371 8
all 3372
imp 3373 8
imp 3374 493
imp 3375 8
imp 3376 8
imp 65 3377
imp 3378 8
imp 3379 8
all 3380
imp 3381 8
imp 3382 8
all 3383
imp 3384 8
imp 677 3385
all 3386
imp 3387 8
imp 673 3388
imp 3389 8
imp 3390 8
imp 21 3391
imp 3392 8
imp 3393 8
all 3394
imp 3395 8
imp 3396 8
all 3397
imp 3398 8
imp 3399 1102
imp 3297 3400
all 3401
all 3402
+ 166 2
= 3404 342
imp 3405 8
all 3406
imp 3407 8
imp 3408 96
= 685 165
imp 3410 8
all 3411
imp 3412 8
= 690 693
v n33
= 50 3415
imp 3416 8
all 3417
imp 3418 8
imp 3419 159
all 3420
all 3421
s 2323
* 3423 4
s 3424
= 164 3425
imp 3426 8
all 3427
imp 3428 8
* 2 3425
+ 3430 44
= 12 3431
imp 3432 8
all 3433
imp 3434 8
imp 3435 8
imp 3429 3436
imp 3437 8
imp 3438 8
imp 3422 3439
imp 3440 8
imp 3441 8
imp 119 3442
imp 3443 8
imp 3444 8
all 3445
imp 3446 8
imp 3447 8
all 3448
imp 3449 8
imp 3450 767
imp 3451 8
imp 3452 8
imp 3414 3453
imp 3454 8
imp 3455 8
all 3456
imp 3457 8
imp 3458 8
all 3459
imp 3460 8
imp 3461 8
all 3462
imp 3463 8
imp 3464 8
all 3465
imp 3466 8
imp 3413 3467
imp 3468 8
imp 3409 3469
imp 3470 8
imp 3471 1391
imp 3472 8
imp 3473 8
all 3474
imp 3475 8
imp 3476 893
imp 3477 8
imp 3478 8
all 3479
imp 3480 8
imp 3481 8
all 3482
imp 3483 8
* 163 691
s 3485
= 43 3486
imp 3487 8
all 3488
imp 3489 8
* 2 3486
+ 3491 4
= 1650 3492
imp 3493 8
all 3494
imp 3495 8
imp 3496 8
imp 3490 3497
imp 3498 8
imp 3499 462
imp 3500 8
imp 3501 8
imp 3484 3502
imp 3503 8
imp 3504 8
all 3505
imp 3506 8
imp 3507 8
all 3508
imp 3509 8
imp 3510 493
imp 3511 8
imp 3512 8
imp 65 3513
imp 3514 8
imp 3515 8
all 3516
imp 3517 8
imp 3518 8
all 3519
imp 3520 8
imp 677 3521
all 3522
imp 3523 8
imp 673 3524
imp 3525 8
imp 3526 8
imp 21 3527
imp 3528 8
imp 3529 8
all 3530
imp 3531 8
imp 3532 8
all 3533
imp 3534 8
imp 3535 493
imp 3536 8
imp 3537 8
imp 65 3538
imp 3539 8
imp 3540 8
all 3541
imp 3542 8
imp 3543 8
all 3544
imp 3545 8
imp 657 3546
all 3547
imp 3548 8
imp 653 3549
imp 3550 8
imp 3551 8
imp 21 3552
imp 3553 8
imp 3554 8
all 3555
imp 3556 8
imp 3557 8
all 3558
imp 3559 8
= 3404 91
imp 3561 8
all 3562
imp 3563 8
imp 3564 96
= 98 165
imp 3566 8
all 3567
imp 3568 8
= 103 693
imp 3450 277
imp 3571 8
imp 3572 8
imp 3570 3573
imp 3574 8
imp 3575 8
all 3576
imp 3577 8
imp 3578 8
all 3579
imp 3580 8
imp 3581 8
all 3582
imp 3583 8
imp 3584 8
all 3585
imp 3586 8
imp 3569 3587
imp 3588 8
imp 3565 3589
imp 3590 8
imp 3591 558
imp 3592 8
imp 3593 8
all 3594
imp 3595 8
imp 3596 436
imp 3597 8
imp 3598 8
all 3599
imp 3600 8
imp 3601 8
all 3602
imp 3603 8
* 67 691
s 3605
= 43 3606
imp 3607 8
all 3608
imp 3609 8
* 2 3606
+ 3611 4
= 1650 3612
imp 3613 8
all 3614
imp 3615 8
imp 3616 8
imp 3610 3617
imp 3618 8
imp 3619 462
imp 3620 8
imp 3621 8
imp 3604 3622
imp 3623 8
imp 3624 8
all 3625
imp 3626 8
imp 3627 8
all 3628
imp 3629 8
imp 3630 493
imp 3631 8
imp 3632 8
imp 65 3633
imp 3634 8
imp 3635 8
all 3636
imp 3637 8
imp 3638 8
all 3639
imp 3640 8
imp 87 3641
all 3642
imp 3643 8
imp 82 3644
imp 3645 8
imp 3646 8
imp 21 3647
imp 3648 8
imp 3649 8
all 3650
imp 3651 8
imp 3652 8
all 3653
imp 3654 8
imp 3655 493
imp 3656 8
imp 3657 8
imp 65 3658
imp 3659 8
imp 3660 8
all 3661
imp 3662 8
imp 3663 8
all 3664
imp 3665 8
imp 981 3666
all 3667
imp 3668 8
imp 255 3669
imp 3670 8
imp 3671 8
imp 21 3672
imp 3673 8
imp 3674 8
all 3675
imp 3676 8
imp 3677 8
all 3678
imp 3679 8
imp 3680 1102
imp 3560 3681
all 3682
all 3683
all 3684
* 163 1650
s 3686
= 43 3687
imp 3688 8
all 3689
imp 3690 8
* 2 3687
+ 3692 4
= 165 3693
imp 3694 8
all 3695
imp 3696 8
imp 3697 8
imp 3691 3698
imp 3699 8
imp 3700 462
imp 3701 8
imp 3702 8
imp 1404 3703
imp 3704 8
imp 3705 8
all 3706
imp 3707 8
imp 3708 8
all 3709
imp 3710 8
imp 3711 493
imp 3712 8
imp 3713 8
imp 65 3714
imp 3715 8
imp 3716 8
all 3717
imp 3718 8
imp 3719 8
all 3720
imp 3721 8
imp 677 3722
all 3723
imp 3724 8
imp 673 3725
imp 3726 8
imp 3727 8
imp 21 3728
imp 3729 8
imp 3730 8
all 3731
imp 3732 8
imp 3733 8
all 3734
imp 3735 8
imp 3736 493
imp 3737 8
imp 3738 8
imp 65 3739
imp 3740 8
imp 3741 8
all 3742
imp 3743 8
imp 3744 8
all 3745
imp 3746 8
imp 657 3747
all 3748
imp 3749 8
imp 653 3750
imp 3751 8
imp 3752 8
imp 21 3753
imp 3754 8
imp 3755 8
all 3756
imp 3757 8
imp 3758 8
all 3759
imp 3760 8
* 67 1650
s 3762
= 43 3763
imp 3764 8
all 3765
imp 3766 8
* 2 3763
+ 3768 4
= 165 3769
imp 3770 8
all 3771
imp 3772 8
imp 3773 8
imp 3767 3774
imp 3775 8
imp 3776 462
imp 3777 8
imp 3778 8
imp 1475 3779
imp 3780 8
imp 3781 8
all 3782
imp 3783 8
imp 3784 8
all 3785
imp 3786 8
imp 3787 493
imp 3788 8
imp 3789 8
imp 65 3790
imp 3791 8
imp 3792 8
all 3793
imp 3794 8
imp 3795 8
all 3796
imp 3797 8
imp 87 3798
all 3799
imp 3800 8
imp 82 3801
imp 3802 8
imp 3803 8
imp 21 3804
imp 3805 8
imp 3806 8
all 3807
imp 3808 8
imp 3809 8
all 3810
imp 3811 8
imp 3812 493
imp 3813 8
imp 3814 8
imp 65 3815
imp 3816 8
imp 3817 8
all 3818
imp 3819 8
imp 3820 8
all 3821
imp 3822 8
imp 981 3823
all 3824
imp 3825 8
imp 255 3826
imp 3827 8
imp 3828 8
imp 21 3829
imp 3830 8
imp 3831 8
all 3832
imp 3833 8
imp 3834 8
all 3835
imp 3836 8
imp 3837 1102
imp 3761 3838
all 3839
all 3840
all 3841
all 3842
= 701 909
imp 3844 8
all 3845
imp 3846 8
imp 3847 8
imp 907 3848
imp 3849 8
imp 3850 462
imp 3851 8
imp 3852 8
imp 1404 3853
imp 3854 8
imp 3855 8
all 3856
imp 3857 8
imp 3858 8
all 3859
imp 3860 8
imp 3861 493
imp 3862 8
imp 3863 8
imp 65 3864
imp 3865 8
imp 3866 8
all 3867
imp 3868 8
imp 3869 8
all 3870
imp 3871 8
imp 677 3872
all 3873
imp 3874 8
imp 673 3875
imp 3876 8
imp 3877 8
imp 21 3878
imp 3879 8
imp 3880 8
all 3881
imp 3882 8
imp 3883 8
all 3884
imp 3885 8
imp 3886 493
imp 3887 8
imp 3888 8
imp 65 3889
imp 3890 8
imp 3891 8
all 3892
imp 3893 8
imp 3894 8
all 3895
imp 3896 8
imp 657 3897
all 3898
imp 3899 8
imp 653 3900
imp 3901 8
imp 3902 8
imp 21 3903
imp 3904 8
imp 3905 8
all 3906
imp 3907 8
imp 3908 8
all 3909
imp 3910 8
= 701 1033
imp 3912 8
all 3913
imp 3914 8
imp 3915 8
imp 1031 3916
imp 3917 8
imp 3918 462
imp 3919 8
imp 3920 8
imp 1475 3921
imp 3922 8
imp 3923 8
all 3924
imp 3925 8
imp 3926 8
all 3927
imp 3928 8
imp 3929 493
imp 3930 8
imp 3931 8
imp 65 3932
imp 3933 8
imp 3934 8
all 3935
imp 3936 8
imp 3937 8
all 3938
imp 3939 8
imp 87 3940
all 3941
imp 3942 8
imp 82 3943
imp 3944 8
imp 3945 8
imp 21 3946
imp 3947 8
imp 3948 8
all 3949
imp 3950 8
imp 3951 8
all 3952
imp 3953 8
imp 3954 493
imp 3955 8
imp 3956 8
imp 65 3957
imp 3958 8
imp 3959 8
all 3960
imp 3961 8
imp 3962 8
all 3963
imp 3964 8
imp 981 3965
all 3966
imp 3967 8
imp 255 3968
imp 3969 8
imp 3970 8
imp 21 3971
imp 3972 8
imp 3973 8
all 3974
imp 3975 8
imp 3976 8
all 3977
imp 3978 8
imp 3979 1102
imp 3911 3980
all 3981
all 3982
all 3983
all 3984
all 3985
mp 1542 2118 2118
spec 1541 318 3987
spec 3986 239 3988
spec 3843 44 3989
spec 3685 44 3990
spec 3403 44 3991
spec 3119 22 3992
spec 2925 2 3993
mp 2756 3994 2118
mp 2218 3995 2118
refl 22
law 3997
subst 2623 22 2 3996 3998
= 164 2129
imp 4000 8
all 4001
imp 4002 8
+ 2134 44
= 12 4004
imp 4005 8
all 4006
imp 4007 8
imp 4008 8
imp 4003 4009
imp 4010 8
* 163 203
s 4012
= 50 4013
imp 4014 8
all 4015
imp 4016 8
* 2 4013
+ 4018 12
= 332 4019
imp 4020 8
all 4021
imp 4022 8
imp 4023 8
imp 4017 4024
imp 4025 8
+ 343 2
= 4027 44
imp 4028 8
all 4029
imp 4030 8
imp 4031 96
= 1240 342
imp 4033 8
all 4034
imp 4035 8
= 1245 194
= 164 739
imp 4038 8
all 4039
imp 4040 8
+ 744 44
= 12 4042
imp 4043 8
all 4044
imp 4045 8
imp 4046 8
imp 4041 4047
imp 4048 8
imp 4049 8
imp 737 4050
imp 4051 8
imp 4052 8
imp 119 4053
imp 4054 8
imp 4055 8
all 4056
imp 4057 8
imp 4058 8
all 4059
imp 4060 8
imp 4061 1315
imp 4062 8
imp 4063 8
imp 4037 4064
imp 4065 8
imp 4066 8
all 4067
imp 4068 8
imp 4069 8
all 4070
imp 4071 8
imp 4072 8
all 4073
imp 4074 8
imp 4075 8
all 4076
imp 4077 8
imp 4036 4078
imp 4079 8
imp 4032 4080
imp 4081 8
imp 4082 462
imp 4083 8
imp 4084 8
imp 4026 4085
imp 4086 8
imp 4087 8
all 4088
imp 4089 8
imp 4090 8
all 4091
imp 4092 8
imp 4093 493
imp 4094 8
imp 4095 8
imp 65 4096
imp 4097 8
imp 4098 8
all 4099
imp 4100 8
imp 4101 8
all 4102
imp 4103 8
imp 2147 4104
all 4105
imp 4106 8
imp 4011 4107
imp 4108 8
imp 4109 8
imp 21 4110
imp 4111 8
imp 4112 8
all 4113
imp 4114 8
imp 4115 8
all 4116
imp 4117 8
= 202 2129
imp 4119 8
all 4120
imp 4121 8
+ 2134 25
= 12 4123
imp 4124 8
all 4125
imp 4126 8
imp 4127 8
imp 4122 4128
imp 4129 8
imp 2147 1783
all 4131
imp 4132 8
imp 4130 4133
imp 4134 8
imp 4135 8
imp 21 4136
imp 4137 8
imp 4138 8
all 4139
imp 4140 8
imp 4141 8
all 4142
imp 4143 8
= 239 299
imp 4145 8
all 4146
imp 4147 8
= 318 299
imp 4149 8
all 4150
imp 4151 8
= 164 2759
imp 4153 8
all 4154
imp 4155 8
+ 2764 44
= 12 4157
imp 4158 8
all 4159
imp 4160 8
imp 4161 8
imp 4156 4162
imp 4163 8
imp 2236 1919
all 4165
imp 4166 8
imp 2232 4167
imp 4168 8
imp 4169 8
imp 21 4170
imp 4171 8
imp 4172 8
all 4173
imp 4174 8
imp 4175 8
all 4176
imp 4177 8
imp 4178 493
imp 4179 8
imp 4180 8
imp 65 4181
imp 4182 8
imp 4183 8
all 4184
imp 4185 8
imp 4186 8
all 4187
imp 4188 8
imp 2776 4189
all 4190
imp 4191 8
imp 4164 4192
imp 4193 8
imp 4194 8
imp 21 4195
imp 4196 8
imp 4197 8
all 4198
imp 4199 8
imp 4200 8
all 4201
imp 4202 8
= 202 2759
imp 4204 8
all 4205
imp 4206 8
+ 2764 25
= 12 4208
imp 4209 8
all 4210
imp 4211 8
imp 4212 8
imp 4207 4213
imp 4214 8
imp 4215 2911
imp 4216 8
imp 4217 8
imp 21 4218
imp 4219 8
imp 4220 8
all 4221
imp 4222 8
imp 4223 8
all 4224
imp 4225 8
* 163 332
s 4227
= 50 4228
imp 4229 8
all 4230
imp 4231 8
* 2 4228
+ 4233 12
= 194 4234
imp 4235 8
all 4236
imp 4237 8
imp 4238 8
imp 4232 4239
imp 4240 8
+ 204 2
= 4242 44
imp 4243 8
all 4244
imp 4245 8
imp 4246 96
= 1240 203
imp 4248 8
all 4249
imp 4250 8
= 1245 445
= 50 104
imp 4253 8
all 4254
imp 4255 8
imp 4256 159
all 4257
all 4258
* 678 4
s 4260
= 164 4261
imp 4262 8
all 4263
imp 4264 8
* 2 4261
+ 4266 44
= 12 4267
imp 4268 8
all 4269
imp 4270 8
imp 4271 8
imp 4265 4272
imp 4273 8
imp 4274 8
imp 4259 4275
imp 4276 8
imp 4277 8
imp 119 4278
imp 4279 8
imp 4280 8
all 4281
imp 4282 8
imp 4283 8
all 4284
imp 4285 8
imp 4286 1315
imp 4287 8
imp 4288 8
imp 4252 4289
imp 4290 8
imp 4291 8
all 4292
imp 4293 8
imp 4294 8
all 4295
imp 4296 8
imp 4297 8
all 4298
imp 4299 8
imp 4300 8
all 4301
imp 4302 8
imp 4251 4303
imp 4304 8
imp 4247 4305
imp 4306 8
imp 4307 462
imp 4308 8
imp 4309 8
imp 4241 4310
imp 4311 8
imp 4312 8
all 4313
imp 4314 8
imp 4315 8
all 4316
imp 4317 8
imp 4318 493
imp 4319 8
imp 4320 8
imp 65 4321
imp 4322 8
imp 4323 8
all 4324
imp 4325 8
imp 4326 8
all 4327
imp 4328 8
imp 2776 4329
all 4330
imp 4331 8
imp 2908 4332
imp 4333 8
imp 4334 8
imp 21 4335
imp 4336 8
imp 4337 8
all 4338
imp 4339 8
imp 4340 8
all 4341
imp 4342 8
imp 4343 1374
imp 4226 4344
imp 4203 4345
imp 4152 4346
= 2624 69
imp 4348 8
all 4349
imp 4350 8
+ 74 239
= 12 4352
imp 4353 8
all 4354
imp 4355 8
imp 4356 8
imp 4351 4357
imp 4358 8
imp 2379 312
imp 4360 8
imp 4361 8
all 4362
imp 4363 8
imp 4364 436
imp 4365 8
imp 4366 8
all 4367
imp 4368 8
imp 4369 8
all 4370
imp 4371 8
imp 4372 1980
imp 4373 8
imp 4374 8
all 4375
imp 4376 8
imp 4377 8
all 4378
imp 4379 8
imp 4380 493
imp 4381 8
imp 4382 8
imp 65 4383
imp 4384 8
imp 4385 8
all 4386
imp 4387 8
imp 4388 8
all 4389
imp 4390 8
imp 2957 4391
all 4392
imp 4393 8
imp 2953 4394
imp 4395 8
imp 4396 8
imp 21 4397
imp 4398 8
imp 4399 8
all 4400
imp 4401 8
imp 4402 8
all 4403
imp 4404 8
imp 4405 493
imp 4406 8
imp 4407 8
imp 65 4408
imp 4409 8
imp 4410 8
all 4411
imp 4412 8
imp 4413 8
all 4414
imp 4415 8
imp 87 4416
all 4417
imp 4418 8
imp 4359 4419
imp 4420 8
imp 4421 8
imp 21 4422
imp 4423 8
imp 4424 8
all 4425
imp 4426 8
imp 4427 8
all 4428
imp 4429 8
imp 2937 3105
imp 4431 8
imp 4432 8
imp 21 4433
imp 4434 8
imp 4435 8
all 4436
imp 4437 8
imp 4438 8
all 4439
imp 4440 8
* 163 194
s 4442
= 50 4443
imp 4444 8
all 4445
imp 4446 8
* 2 4443
+ 4448 12
= 445 4449
imp 4450 8
all 4451
imp 4452 8
imp 4453 8
imp 4447 4454
imp 4455 8
+ 2938 2
= 4457 44
imp 4458 8
all 4459
imp 4460 8
imp 4461 96
= 1240 332
imp 4463 8
all 4464
imp 4465 8
= 1245 379
= 50 691
imp 4468 8
all 4469
imp 4470 8
imp 4471 159
all 4472
all 4473
* 1639 4
s 4475
= 164 4476
imp 4477 8
all 4478
imp 4479 8
* 2 4476
+ 4481 44
= 12 4482
imp 4483 8
all 4484
imp 4485 8
imp 4486 8
imp 4480 4487
imp 4488 8
imp 4489 8
imp 4474 4490
imp 4491 8
imp 4492 8
imp 119 4493
imp 4494 8
imp 4495 8
all 4496
imp 4497 8
imp 4498 8
all 4499
imp 4500 8
imp 4501 1315
imp 4502 8
imp 4503 8
imp 4467 4504
imp 4505 8
imp 4506 8
all 4507
imp 4508 8
imp 4509 8
all 4510
imp 4511 8
imp 4512 8
all 4513
imp 4514 8
imp 4515 8
all 4516
imp 4517 8
imp 4466 4518
imp 4519 8
imp 4462 4520
imp 4521 8
imp 4522 462
imp 4523 8
imp 4524 8
imp 4456 4525
imp 4526 8
imp 4527 8
all 4528
imp 4529 8
imp 4530 8
all 4531
imp 4532 8
imp 4533 493
imp 4534 8
imp 4535 8
imp 65 4536
imp 4537 8
imp 4538 8
all 4539
imp 4540 8
imp 4541 8
all 4542
imp 4543 8
imp 87 4544
all 4545
imp 4546 8
imp 82 4547
imp 4548 8
imp 4549 8
imp 21 4550
imp 4551 8
imp 4552 8
all 4553
imp 4554 8
imp 4555 8
all 4556
imp 4557 8
+ 22 2
= 4559 4
imp 4558 4560
imp 4441 4561
imp 4430 4562
imp 303 4563
all 4564
= 2143 299
imp 4566 8
all 4567
imp 4568 8
= 164 660
imp 4570 8
all 4571
imp 4572 8
+ 665 44
= 12 4574
imp 4575 8
all 4576
imp 4577 8
imp 4578 8
imp 4573 4579
imp 4580 8
imp 3328 312
imp 4582 8
imp 4583 8
all 4584
imp 4585 8
imp 4586 436
imp 4587 8
imp 4588 8
all 4589
imp 4590 8
imp 4591 8
all 4592
imp 4593 8
imp 4594 2472
imp 4595 8
imp 4596 8
all 4597
imp 4598 8
imp 4599 8
all 4600
imp 4601 8
imp 4602 493
imp 4603 8
imp 4604 8
imp 65 4605
imp 4606 8
imp 4607 8
all 4608
imp 4609 8
imp 4610 8
all 4611
imp 4612 8
imp 3139 4613
all 4614
imp 4615 8
imp 3135 4616
imp 4617 8
imp 4618 8
imp 21 4619
imp 4620 8
imp 4621 8
all 4622
imp 4623 8
imp 4624 8
all 4625
imp 4626 8
imp 4627 493
imp 4628 8
imp 4629 8
imp 65 4630
imp 4631 8
imp 4632 8
all 4633
imp 4634 8
imp 4635 8
all 4636
imp 4637 8
imp 677 4638
all 4639
imp 4640 8
imp 4581 4641
imp 4642 8
imp 4643 8
imp 21 4644
imp 4645 8
imp 4646 8
all 4647
imp 4648 8
imp 4649 8
all 4650
imp 4651 8
imp 3139 3360
all 4653
imp 4654 8
imp 3135 4655
imp 4656 8
imp 4657 8
imp 21 4658
imp 4659 8
imp 4660 8
all 4661
imp 4662 8
imp 4663 8
all 4664
imp 4665 8
imp 4666 493
imp 4667 8
imp 4668 8
imp 65 4669
imp 4670 8
imp 4671 8
all 4672
imp 4673 8
imp 4674 8
all 4675
imp 4676 8
imp 677 4677
all 4678
imp 4679 8
imp 1300 4680
imp 4681 8
imp 4682 8
imp 21 4683
imp 4684 8
imp 4685 8
all 4686
imp 4687 8
imp 4688 8
all 4689
imp 4690 8
* 163 445
s 4692
= 50 4693
imp 4694 8
all 4695
imp 4696 8
* 2 4693
+ 4698 12
= 379 4699
imp 4700 8
all 4701
imp 4702 8
imp 4703 8
imp 4697 4704
imp 4705 8
+ 3120 2
= 4707 44
imp 4708 8
all 4709
imp 4710 8
imp 4711 96
= 1240 194
imp 4713 8
all 4714
imp 4715 8
= 1245 88
= 50 1650
imp 4718 8
all 4719
imp 4720 8
imp 4721 159
all 4722
all 4723
* 1801 4
s 4725
= 164 4726
imp 4727 8
all 4728
imp 4729 8
* 2 4726
+ 4731 44
= 12 4732
imp 4733 8
all 4734
imp 4735 8
imp 4736 8
imp 4730 4737
imp 4738 8
imp 4739 8
imp 4724 4740
imp 4741 8
imp 4742 8
imp 119 4743
imp 4744 8
imp 4745 8
all 4746
imp 4747 8
imp 4748 8
all 4749
imp 4750 8
imp 4751 1315
imp 4752 8
imp 4753 8
imp 4717 4754
imp 4755 8
imp 4756 8
all 4757
imp 4758 8
imp 4759 8
all 4760
imp 4761 8
imp 4762 8
all 4763
imp 4764 8
imp 4765 8
all 4766
imp 4767 8
imp 4716 4768
imp 4769 8
imp 4712 4770
imp 4771 8
imp 4772 462
imp 4773 8
imp 4774 8
imp 4706 4775
imp 4776 8
imp 4777 8
all 4778
imp 4779 8
imp 4780 8
all 4781
imp 4782 8
imp 4783 493
imp 4784 8
imp 4785 8
imp 65 4786
imp 4787 8
imp 4788 8
all 4789
imp 4790 8
imp 4791 8
all 4792
imp 4793 8
imp 677 4794
all 4795
imp 4796 8
imp 673 4797
imp 4798 8
imp 4799 8
imp 21 4800
imp 4801 8
imp 4802 8
all 4803
imp 4804 8
imp 4805 8
all 4806
imp 4807 8
imp 4808 1374
imp 4691 4809
imp 4652 4810
imp 4569 4811
all 4812
all 4813
imp 444 3622
imp 4815 8
imp 4816 8
all 4817
imp 4818 8
imp 4819 8
all 4820
imp 4821 8
imp 4822 493
imp 4823 8
imp 4824 8
imp 65 4825
imp 4826 8
imp 4827 8
all 4828
imp 4829 8
imp 4830 8
all 4831
imp 4832 8
imp 677 4833
all 4834
imp 4835 8
imp 673 4836
imp 4837 8
imp 4838 8
imp 21 4839
imp 4840 8
imp 4841 8
all 4842
imp 4843 8
imp 4844 8
all 4845
imp 4846 8
imp 4847 493
imp 4848 8
imp 4849 8
imp 65 4850
imp 4851 8
imp 4852 8
all 4853
imp 4854 8
imp 4855 8
all 4856
imp 4857 8
imp 981 4858
all 4859
imp 4860 8
imp 1128 4861
imp 4862 8
imp 4863 8
imp 21 4864
imp 4865 8
imp 4866 8
all 4867
imp 4868 8
imp 4869 8
all 4870
imp 4871 8
imp 571 3622
imp 4873 8
imp 4874 8
all 4875
imp 4876 8
imp 4877 8
all 4878
imp 4879 8
imp 4880 493
imp 4881 8
imp 4882 8
imp 65 4883
imp 4884 8
imp 4885 8
all 4886
imp 4887 8
imp 4888 8
all 4889
imp 4890 8
imp 677 4891
all 4892
imp 4893 8
imp 673 4894
imp 4895 8
imp 4896 8
imp 21 4897
imp 4898 8
imp 4899 8
all 4900
imp 4901 8
imp 4902 8
all 4903
imp 4904 8
imp 4905 493
imp 4906 8
imp 4907 8
imp 65 4908
imp 4909 8
imp 4910 8
all 4911
imp 4912 8
imp 4913 8
all 4914
imp 4915 8
imp 981 4916
all 4917
imp 4918 8
imp 1179 4919
imp 4920 8
imp 4921 8
imp 21 4922
imp 4923 8
imp 4924 8
all 4925
imp 4926 8
imp 4927 8
all 4928
imp 4929 8
= 50 903
imp 4931 8
all 4932
imp 4933 8
+ 908 12
= 88 4935
imp 4936 8
all 4937
imp 4938 8
imp 4939 8
imp 4934 4940
imp 4941 8
imp 4942 1339
imp 4943 8
imp 4944 8
all 4945
imp 4946 8
imp 4947 8
all 4948
imp 4949 8
imp 4950 493
imp 4951 8
imp 4952 8
imp 65 4953
imp 4954 8
imp 4955 8
all 4956
imp 4957 8
imp 4958 8
all 4959
imp 4960 8
imp 981 4961
all 4962
imp 4963 8
imp 255 4964
imp 4965 8
imp 4966 8
imp 21 4967
imp 4968 8
imp 4969 8
all 4970
imp 4971 8
imp 4972 8
all 4973
imp 4974 8
imp 4975 1374
imp 4930 4976
imp 4872 4977
imp 1116 4978
all 4979
all 4980
all 4981
= 165 453
imp 4983 8
all 4984
imp 4985 8
imp 4986 8
imp 451 4987
imp 4988 8
imp 4989 462
imp 4990 8
imp 4991 8
imp 444 4992
imp 4993 8
imp 4994 8
all 4995
imp 4996 8
imp 4997 8
all 4998
imp 4999 8
imp 5000 493
imp 5001 8
imp 5002 8
imp 65 5003
imp 5004 8
imp 5005 8
all 5006
imp 5007 8
imp 5008 8
all 5009
imp 5010 8
imp 677 5011
all 5012
imp 5013 8
imp 673 5014
imp 5015 8
imp 5016 8
imp 21 5017
imp 5018 8
imp 5019 8
all 5020
imp 5021 8
imp 5022 8
all 5023
imp 5024 8
imp 5025 493
imp 5026 8
imp 5027 8
imp 65 5028
imp 5029 8
imp 5030 8
all 5031
imp 5032 8
imp 5033 8
all 5034
imp 5035 8
imp 981 5036
all 5037
imp 5038 8
imp 1128 5039
imp 5040 8
imp 5041 8
imp 21 5042
imp 5043 8
imp 5044 8
all 5045
imp 5046 8
imp 5047 8
all 5048
imp 5049 8
imp 571 4992
imp 5051 8
imp 5052 8
all 5053
imp 5054 8
imp 5055 8
all 5056
imp 5057 8
imp 5058 493
imp 5059 8
imp 5060 8
imp 65 5061
imp 5062 8
imp 5063 8
all 5064
imp 5065 8
imp 5066 8
all 5067
imp 5068 8
imp 677 5069
all 5070
imp 5071 8
imp 673 5072
imp 5073 8
imp 5074 8
imp 21 5075
imp 5076 8
imp 5077 8
all 5078
imp 5079 8
imp 5080 8
all 5081
imp 5082 8
imp 5083 493
imp 5084 8
imp 5085 8
imp 65 5086
imp 5087 8
imp 5088 8
all 5089
imp 5090 8
imp 5091 8
all 5092
imp 5093 8
imp 981 5094
all 5095
imp 5096 8
imp 1179 5097
imp 5098 8
imp 5099 8
imp 21 5100
imp 5101 8
imp 5102 8
all 5103
imp 5104 8
imp 5105 8
all 5106
imp 5107 8
= 371 1226
imp 5109 8
all 5110
imp 5111 8
imp 5112 8
imp 1224 5113
imp 5114 8
imp 5115 1339
imp 5116 8
imp 5117 8
all 5118
imp 5119 8
imp 5120 8
all 5121
imp 5122 8
imp 5123 493
imp 5124 8
imp 5125 8
imp 65 5126
imp 5127 8
imp 5128 8
all 5129
imp 5130 8
imp 5131 8
all 5132
imp 5133 8
imp 981 5134
all 5135
imp 5136 8
imp 255 5137
imp 5138 8
imp 5139 8
imp 21 5140
imp 5141 8
imp 5142 8
all 5143
imp 5144 8
imp 5145 8
all 5146
imp 5147 8
imp 5148 1374
imp 5108 5149
imp 5050 5150
imp 1116 5151
all 5152
all 5153
all 5154
all 5155
mp 1384 2118 2118
spec 1383 318 5157
spec 5156 239 5158
spec 4982 44 5159
spec 4814 4 5160
spec 4565 2 5161
spec 4347 12 5162
mp 4148 5163 2118
mp 4144 5164 2118
mp 2218 5165 2118
mp 4118 5166 2118
subst 2622 2 22 3999 5167
+ 2 22
= 5169 2621
= 2 44
= 320 2129
imp 5172 8
all 5173
imp 5174 8
+ 2134 318
= 12 5176
imp 5177 8
all 5178
imp 5179 8
imp 5180 8
imp 5175 5181
imp 5182 8
imp 2667 799
imp 5184 8
imp 5185 8
all 5186
imp 5187 8
imp 5188 893
imp 5189 8
imp 5190 8
all 5191
imp 5192 8
imp 5193 8
all 5194
imp 5195 8
imp 5196 2698
imp 5197 8
imp 5198 8
all 5199
imp 5200 8
imp 5201 8
all 5202
imp 5203 8
imp 5204 493
imp 5205 8
imp 5206 8
imp 65 5207
imp 5208 8
imp 5209 8
all 5210
imp 5211 8
imp 5212 8
all 5213
imp 5214 8
imp 1638 5215
all 5216
imp 5217 8
imp 1634 5218
imp 5219 8
imp 5220 8
imp 21 5221
imp 5222 8
imp 5223 8
all 5224
imp 5225 8
imp 5226 8
all 5227
imp 5228 8
imp 5229 493
imp 5230 8
imp 5231 8
imp 65 5232
imp 5233 8
imp 5234 8
all 5235
imp 5236 8
imp 5237 8
all 5238
imp 5239 8
imp 2147 5240
all 5241
imp 5242 8
imp 5183 5243
imp 5244 8
imp 5245 8
imp 21 5246
imp 5247 8
imp 5248 8
all 5249
imp 5250 8
imp 5251 8
all 5252
imp 5253 8
+ 2127 2
= 5255 2759
imp 5256 8
all 5257
imp 5258 8
+ 2764 91
= 12 5260
imp 5261 8
all 5262
imp 5263 8
imp 5264 8
imp 5259 5265
imp 5266 8
imp 2807 799
imp 5268 8
imp 5269 8
all 5270
imp 5271 8
imp 5272 893
imp 5273 8
imp 5274 8
all 5275
imp 5276 8
imp 5277 8
all 5278
imp 5279 8
imp 5280 2838
imp 5281 8
imp 5282 8
all 5283
imp 5284 8
imp 5285 8
all 5286
imp 5287 8
imp 5288 493
imp 5289 8
imp 5290 8
imp 65 5291
imp 5292 8
imp 5293 8
all 5294
imp 5295 8
imp 5296 8
all 5297
imp 5298 8
imp 2236 5299
all 5300
imp 5301 8
imp 2232 5302
imp 5303 8
imp 5304 8
imp 21 5305
imp 5306 8
imp 5307 8
all 5308
imp 5309 8
imp 5310 8
all 5311
imp 5312 8
imp 5313 493
imp 5314 8
imp 5315 8
imp 65 5316
imp 5317 8
imp 5318 8
all 5319
imp 5320 8
imp 5321 8
all 5322
imp 5323 8
imp 2776 5324
all 5325
imp 5326 8
imp 5267 5327
imp 5328 8
imp 5329 8
imp 21 5330
imp 5331 8
imp 5332 8
all 5333
imp 5334 8
imp 5335 8
all 5336
imp 5337 8
imp 2908 4192
imp 5339 8
imp 5340 8
imp 21 5341
imp 5342 8
imp 5343 8
all 5344
imp 5345 8
imp 5346 8
all 5347
imp 5348 8
= 44 2
imp 5349 5350
imp 5338 5351
imp 2988 799
imp 5353 8
imp 5354 8
all 5355
imp 5356 8
imp 5357 893
imp 5358 8
imp 5359 8
all 5360
imp 5361 8
imp 5362 8
all 5363
imp 5364 8
imp 5365 3019
imp 5366 8
imp 5367 8
all 5368
imp 5369 8
imp 5370 8
all 5371
imp 5372 8
imp 5373 493
imp 5374 8
imp 5375 8
imp 65 5376
imp 5377 8
imp 5378 8
all 5379
imp 5380 8
imp 5381 8
all 5382
imp 5383 8
imp 2957 5384
all 5385
imp 5386 8
imp 2953 5387
imp 5388 8
imp 5389 8
imp 21 5390
imp 5391 8
imp 5392 8
all 5393
imp 5394 8
imp 5395 8
all 5396
imp 5397 8
imp 5398 493
imp 5399 8
imp 5400 8
imp 65 5401
imp 5402 8
imp 5403 8
all 5404
imp 5405 8
imp 5406 8
all 5407
imp 5408 8
imp 87 5409
all 5410
imp 5411 8
imp 2937 5412
imp 5413 8
imp 5414 8
imp 21 5415
imp 5416 8
imp 5417 8
all 5418
imp 5419 8
imp 5420 8
all 5421
imp 5422 8
imp 82 4419
imp 5424 8
imp 5425 8
imp 21 5426
imp 5427 8
imp 5428 8
all 5429
imp 5430 8
imp 5431 8
all 5432
imp 5433 8
imp 5434 1102
imp 5423 5435
all 5436
imp 3208 799
imp 5438 8
imp 5439 8
all 5440
imp 5441 8
imp 5442 893
imp 5443 8
imp 5444 8
all 5445
imp 5446 8
imp 5447 8
all 5448
imp 5449 8
imp 5450 3239
imp 5451 8
imp 5452 8
all 5453
imp 5454 8
imp 5455 8
all 5456
imp 5457 8
imp 5458 493
imp 5459 8
imp 5460 8
imp 65 5461
imp 5462 8
imp 5463 8
all 5464
imp 5465 8
imp 5466 8
all 5467
imp 5468 8
imp 3139 5469
all 5470
imp 5471 8
imp 3135 5472
imp 5473 8
imp 5474 8
imp 21 5475
imp 5476 8
imp 5477 8
all 5478
imp 5479 8
imp 5480 8
all 5481
imp 5482 8
imp 5483 493
imp 5484 8
imp 5485 8
imp 65 5486
imp 5487 8
imp 5488 8
all 5489
imp 5490 8
imp 5491 8
all 5492
imp 5493 8
imp 657 5494
all 5495
imp 5496 8
imp 653 5497
imp 5498 8
imp 5499 8
imp 21 5500
imp 5501 8
imp 5502 8
all 5503
imp 5504 8
imp 5505 8
all 5506
imp 5507 8
imp 87 4613
all 5509
imp 5510 8
imp 82 5511
imp 5512 8
imp 5513 8
imp 21 5514
imp 5515 8
imp 5516 8
all 5517
imp 5518 8
imp 5519 8
all 5520
imp 5521 8
imp 5522 493
imp 5523 8
imp 5524 8
imp 65 5525
imp 5526 8
imp 5527 8
all 5528
imp 5529 8
imp 5530 8
all 5531
imp 5532 8
imp 677 5533
all 5534
imp 5535 8
imp 673 5536
imp 5537 8
imp 5538 8
imp 21 5539
imp 5540 8
imp 5541 8
all 5542
imp 5543 8
imp 5544 8
all 5545
imp 5546 8
imp 5547 1102
imp 5508 5548
all 5549
all 5550
imp 3471 799
imp 5552 8
imp 5553 8
all 5554
imp 5555 8
imp 5556 893
imp 5557 8
imp 5558 8
all 5559
imp 5560 8
imp 5561 8
all 5562
imp 5563 8
imp 5564 3502
imp 5565 8
imp 5566 8
all 5567
imp 5568 8
imp 5569 8
all 5570
imp 5571 8
imp 5572 493
imp 5573 8
imp 5574 8
imp 65 5575
imp 5576 8
imp 5577 8
all 5578
imp 5579 8
imp 5580 8
all 5581
imp 5582 8
imp 677 5583
all 5584
imp 5585 8
imp 673 5586
imp 5587 8
imp 5588 8
imp 21 5589
imp 5590 8
imp 5591 8
all 5592
imp 5593 8
imp 5594 8
all 5595
imp 5596 8
imp 5597 493
imp 5598 8
imp 5599 8
imp 65 5600
imp 5601 8
imp 5602 8
all 5603
imp 5604 8
imp 5605 8
all 5606
imp 5607 8
imp 657 5608
all 5609
imp 5610 8
imp 653 5611
imp 5612 8
imp 5613 8
imp 21 5614
imp 5615 8
imp 5616 8
all 5617
imp 5618 8
imp 5619 8
all 5620
imp 5621 8
imp 3591 312
imp 5623 8
imp 5624 8
all 5625
imp 5626 8
imp 5627 436
imp 5628 8
imp 5629 8
all 5630
imp 5631 8
imp 5632 8
all 5633
imp 5634 8
imp 5635 3622
imp 5636 8
imp 5637 8
all 5638
imp 5639 8
imp 5640 8
all 5641
imp 5642 8
imp 5643 493
imp 5644 8
imp 5645 8
imp 65 5646
imp 5647 8
imp 5648 8
all 5649
imp 5650 8
imp 5651 8
all 5652
imp 5653 8
imp 87 5654
all 5655
imp 5656 8
imp 82 5657
imp 5658 8
imp 5659 8
imp 21 5660
imp 5661 8
imp 5662 8
all 5663
imp 5664 8
imp 5665 8
all 5666
imp 5667 8
imp 5668 493
imp 5669 8
imp 5670 8
imp 65 5671
imp 5672 8
imp 5673 8
all 5674
imp 5675 8
imp 5676 8
all 5677
imp 5678 8
imp 981 5679
all 5680
imp 5681 8
imp 255 5682
imp 5683 8
imp 5684 8
imp 21 5685
imp 5686 8
imp 5687 8
all 5688
imp 5689 8
imp 5690 8
all 5691
imp 5692 8
imp 5693 1102
imp 5622 5694
all 5695
all 5696
all 5697
imp 901 3703
imp 5699 8
imp 5700 8
all 5701
imp 5702 8
imp 5703 8
all 5704
imp 5705 8
imp 5706 493
imp 5707 8
imp 5708 8
imp 65 5709
imp 5710 8
imp 5711 8
all 5712
imp 5713 8
imp 5714 8
all 5715
imp 5716 8
imp 677 5717
all 5718
imp 5719 8
imp 673 5720
imp 5721 8
imp 5722 8
imp 21 5723
imp 5724 8
imp 5725 8
all 5726
imp 5727 8
imp 5728 8
all 5729
imp 5730 8
imp 5731 493
imp 5732 8
imp 5733 8
imp 65 5734
imp 5735 8
imp 5736 8
all 5737
imp 5738 8
imp 5739 8
all 5740
imp 5741 8
imp 657 5742
all 5743
imp 5744 8
imp 653 5745
imp 5746 8
imp 5747 8
imp 21 5748
imp 5749 8
imp 5750 8
all 5751
imp 5752 8
imp 5753 8
all 5754
imp 5755 8
imp 1025 3779
imp 5757 8
imp 5758 8
all 5759
imp 5760 8
imp 5761 8
all 5762
imp 5763 8
imp 5764 493
imp 5765 8
imp 5766 8
imp 65 5767
imp 5768 8
imp 5769 8
all 5770
imp 5771 8
imp 5772 8
all 5773
imp 5774 8
imp 87 5775
all 5776
imp 5777 8
imp 82 5778
imp 5779 8
imp 5780 8
imp 21 5781
imp 5782 8
imp 5783 8
all 5784
imp 5785 8
imp 5786 8
all 5787
imp 5788 8
imp 5789 493
imp 5790 8
imp 5791 8
imp 65 5792
imp 5793 8
imp 5794 8
all 5795
imp 5796 8
imp 5797 8
all 5798
imp 5799 8
imp 981 5800
all 5801
imp 5802 8
imp 255 5803
imp 5804 8
imp 5805 8
imp 21 5806
imp 5807 8
imp 5808 8
all 5809
imp 5810 8
imp 5811 8
all 5812
imp 5813 8
imp 5814 1102
imp 5756 5815
all 5816
all 5817
all 5818
all 5819
imp 901 3853
imp 5821 8
imp 5822 8
all 5823
imp 5824 8
imp 5825 8
all 5826
imp 5827 8
imp 5828 493
imp 5829 8
imp 5830 8
imp 65 5831
imp 5832 8
imp 5833 8
all 5834
imp 5835 8
imp 5836 8
all 5837
imp 5838 8
imp 677 5839
all 5840
imp 5841 8
imp 673 5842
imp 5843 8
imp 5844 8
imp 21 5845
imp 5846 8
imp 5847 8
all 5848
imp 5849 8
imp 5850 8
all 5851
imp 5852 8
imp 5853 493
imp 5854 8
imp 5855 8
imp 65 5856
imp 5857 8
imp 5858 8
all 5859
imp 5860 8
imp 5861 8
all 5862
imp 5863 8
imp 657 5864
all 5865
imp 5866 8
imp 653 5867
imp 5868 8
imp 5869 8
imp 21 5870
imp 5871 8
imp 5872 8
all 5873
imp 5874 8
imp 5875 8
all 5876
imp 5877 8
imp 1025 3921
imp 5879 8
imp 5880 8
all 5881
imp 5882 8
imp 5883 8
all 5884
imp 5885 8
imp 5886 493
imp 5887 8
imp 5888 8
imp 65 5889
imp 5890 8
imp 5891 8
all 5892
imp 5893 8
imp 5894 8
all 5895
imp 5896 8
imp 87 5897
all 5898
imp 5899 8
imp 82 5900
imp 5901 8
imp 5902 8
imp 21 5903
imp 5904 8
imp 5905 8
all 5906
imp 5907 8
imp 5908 8
all 5909
imp 5910 8
imp 5911 493
imp 5912 8
imp 5913 8
imp 65 5914
imp 5915 8
imp 5916 8
all 5917
imp 5918 8
imp 5919 8
all 5920
imp 5921 8
imp 981 5922
all 5923
imp 5924 8
imp 255 5925
imp 5926 8
imp 5927 8
imp 21 5928
imp 5929 8
imp 5930 8
all 5931
imp 5932 8
imp 5933 8
all 5934
imp 5935 8
imp 5936 1102
imp 5878 5937
all 5938
all 5939
all 5940
all 5941
all 5942
mp 1111 2118 2118
spec 1110 318 5944
spec 5943 239 5945
spec 5820 44 5946
spec 5698 44 5947
spec 5551 44 5948
spec 5437 25 5949
spec 5352 4 5950
mp 5254 5951 2118
mp 4144 5952 2118
refl 25
law 5954
subst 5171 25 4 5953 5955
refl 2620
law 5957
subst 5170 4 25 5956 5958
subst 2619 2620 22 5168 5959
mp 2617 2118 5960
intro 5961
gen 5962
mp 2220 2615 5963
intro 5964
dne 5965
mp 2126 2118 5966
intro 5967
gen 5968
mp 1622 2124 5969
intro 5970
dne 5971
intro 5972
intro 5973
intro 5974
intro 5975
gen 5976
gen 5977
gen 5978
gen 5979
gen 5980
gen 5981
intro 5982
intro 5983
intro 5984
intro 5985
intro 5986
intro 5987
intro 2118
mp 1543 5988 5989
intro 5990
mp 1385 5991 5989
intro 5992
mp 1112 5993 5989
intro 5994
mp 638 5995 5989
intro 5996
mp 552 5997 5989"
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
