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
s 52
v n10
* 62 63
s 64
= 44 65
imp 66 8
all 67
imp 68 8
v n11
* 2 65
+ 71 12
= 70 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 69 77
imp 78 8
v n9
s 80
+ 81 2
= 82 52
imp 83 8
all 84
imp 85 8
= 2 0
imp 86 87
+ 52 2
= 89 80
imp 90 8
all 91
imp 92 8
v n8
+ 94 22
v n12
= 95 96
s 1
+ 98 2
= 99 6
imp 100 8
all 101
imp 102 8
+ 13 1
= 12 104
imp 105 8
all 106
imp 107 8
imp 108 8
imp 103 109
imp 110 8
v n17
= 44 112
imp 113 8
all 114
imp 115 8
* 43 22
s 117
= 38 118
imp 119 8
all 120
imp 121 8
* 2 118
+ 123 4
= 45 124
imp 125 8
all 126
imp 127 8
imp 128 8
imp 122 129
imp 130 8
* 43 4
s 132
+ 133 2
s 43
* 135 22
s 136
= 134 137
imp 138 8
all 139
imp 140 8
* 2 137
+ 142 132
= 45 143
imp 144 8
all 145
imp 146 8
imp 147 8
imp 141 148
imp 149 8
imp 131 150
imp 116 151
all 152
all 153
+ 62 2
v n15
s 156
* 157 4
s 158
= 155 159
imp 160 8
all 161
imp 162 8
* 2 159
+ 164 52
= 12 165
imp 166 8
all 167
imp 168 8
imp 169 8
imp 163 170
imp 171 8
imp 172 8
imp 154 173
imp 174 8
imp 175 8
imp 111 176
imp 177 8
imp 178 8
all 179
imp 180 8
imp 181 8
all 182
imp 183 8
v n13
= 44 185
imp 186 8
all 187
imp 188 8
imp 189 151
all 190
all 191
s 45
+ 193 2
s 70
* 195 4
s 196
= 194 197
imp 198 8
all 199
imp 200 8
* 2 197
+ 202 45
= 12 203
imp 204 8
all 205
imp 206 8
imp 207 8
imp 201 208
imp 209 8
imp 210 8
imp 192 211
imp 212 8
imp 213 8
imp 111 214
imp 215 8
imp 216 8
all 217
imp 218 8
imp 219 8
all 220
imp 221 8
= 44 94
imp 223 8
all 224
imp 225 8
imp 226 151
all 227
all 228
v n6
s 230
* 231 4
s 232
= 24 233
imp 234 8
all 235
imp 236 8
* 2 233
+ 238 22
= 12 239
imp 240 8
all 241
imp 242 8
imp 243 8
imp 237 244
imp 245 8
imp 246 8
imp 229 247
imp 248 8
imp 249 8
imp 111 250
imp 251 8
imp 252 8
all 253
imp 254 8
imp 255 8
all 256
imp 257 8
* 4 2
* 259 45
= 260 12
imp 261 8
imp 258 262
imp 263 8
imp 264 8
imp 222 265
imp 266 8
imp 267 8
imp 184 268
imp 269 8
imp 270 8
imp 97 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 279 8
all 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 93 285
imp 286 8
imp 88 287
imp 288 8
= 12 259
imp 290 8
imp 289 291
imp 292 8
imp 293 8
imp 79 294
imp 295 8
imp 296 8
all 297
imp 298 8
imp 299 8
all 300
imp 301 8
+ 12 4
s 303
+ 304 2
s 23
* 306 45
s 307
= 305 308
imp 309 8
all 310
imp 311 8
* 2 308
+ 313 303
= 52 314
imp 315 8
all 316
imp 317 8
imp 318 8
imp 312 319
imp 320 8
imp 321 8
imp 302 322
imp 323 8
imp 324 8
imp 61 325
imp 326 8
imp 327 8
all 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 42 333
all 334
imp 335 8
imp 36 336
imp 337 8
imp 338 8
imp 21 339
imp 340 8
imp 341 8
all 342
imp 343 8
imp 344 8
all 345
imp 346 8
imp 347 87
all 348
all 349
all 350
all 351"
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
v n10
* 209 357
s 358
= 155 359
imp 360 89
all 361
imp 362 89
v n11
* 1 359
+ 365 17
= 364 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 363 371
imp 372 89
v n9
s 374
+ 375 1
= 376 208
imp 377 89
all 378
imp 379 89
imp 380 169
+ 208 1
= 382 374
imp 383 89
all 384
imp 385 89
v n8
+ 387 107
v n12
= 388 389
s 51
+ 391 1
= 392 326
imp 393 89
all 394
imp 395 89
+ 331 51
= 17 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 396 402
imp 403 89
v n17
= 155 405
imp 406 89
all 407
imp 408 89
* 154 5
s 410
+ 411 1
s 154
* 413 107
s 414
= 412 415
imp 416 89
all 417
imp 418 89
* 1 415
+ 420 410
= 122 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 419 426
imp 427 89
imp 275 428
imp 409 429
all 430
all 431
+ 209 1
v n15
s 434
* 435 5
s 436
= 433 437
imp 438 89
all 439
imp 440 89
* 1 437
+ 442 208
= 17 443
imp 444 89
all 445
imp 446 89
imp 447 89
imp 441 448
imp 449 89
imp 450 89
imp 432 451
imp 452 89
imp 453 89
imp 404 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
v n13
= 155 463
imp 464 89
all 465
imp 466 89
imp 467 429
all 468
all 469
s 364
* 471 5
s 472
= 207 473
imp 474 89
all 475
imp 476 89
* 1 473
+ 478 122
= 17 479
imp 480 89
all 481
imp 482 89
imp 483 89
imp 477 484
imp 485 89
imp 486 89
imp 470 487
imp 488 89
imp 489 89
imp 404 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
= 155 387
imp 499 89
all 500
imp 501 89
imp 502 429
all 503
all 504
v n6
s 506
* 507 5
s 508
= 340 509
imp 510 89
all 511
imp 512 89
* 1 509
+ 514 107
= 17 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 513 520
imp 521 89
imp 522 89
imp 505 523
imp 524 89
imp 525 89
imp 404 526
imp 527 89
imp 528 89
all 529
imp 530 89
imp 531 89
all 532
imp 533 89
* 59 122
= 535 17
imp 536 89
imp 534 537
imp 538 89
imp 539 89
imp 498 540
imp 541 89
imp 542 89
imp 462 543
imp 544 89
imp 545 89
imp 390 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 386 560
imp 561 89
imp 381 562
imp 563 89
= 17 59
imp 565 89
imp 564 566
imp 567 89
imp 568 89
imp 373 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
s 18
+ 578 1
s 229
* 580 122
s 581
= 579 582
imp 583 89
all 584
imp 585 89
* 1 582
+ 587 18
= 208 588
imp 589 89
all 590
imp 591 89
imp 592 89
imp 586 593
imp 594 89
imp 595 89
imp 577 596
imp 597 89
imp 598 89
imp 304 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 356 607
all 608
imp 609 89
imp 352 610
imp 611 89
imp 612 89
imp 339 613
imp 614 89
imp 615 89
all 616
imp 617 89
imp 618 89
all 619
hyp
= 5 0
= 17 0
* 51 17
s 624
= 207 625
imp 626 89
all 627
imp 628 89
* 1 625
+ 630 122
= 107 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 629 636
imp 637 89
= 7 625
imp 639 89
all 640
imp 641 89
+ 630 5
= 107 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
= 107 1
imp 650 651
imp 638 652
* 51 107
s 654
= 155 655
imp 656 89
all 657
imp 658 89
* 1 655
+ 660 17
= 122 661
imp 662 89
all 663
imp 664 89
imp 665 89
imp 659 666
imp 667 89
= 7 655
imp 669 89
all 670
imp 671 89
+ 660 5
= 122 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
imp 680 99
imp 668 681
all 682
= 506 297
imp 684 89
all 685
imp 686 89
imp 687 89
imp 295 688
imp 689 89
= 506 309
imp 691 89
all 692
imp 693 89
imp 694 89
imp 308 695
imp 696 89
imp 697 99
imp 690 698
all 699
all 700
all 701
spec 322 5 621
spec 702 1 703
spec 320 0 704
spec 683 17 705
spec 653 0 706
mp 352 707 621
mp 339 708 621
intro 709
mp 609 621 621
intro 711
intro 712
mp 611 621 713
intro 714
dne 715
mp 609 710 716
intro 717
mp 352 621 621
intro 719
intro 720
mp 611 621 721
intro 722
dne 723
mp 352 718 724
intro 725
mp 612 621 621
intro 727
intro 728
mp 614 621 729
intro 730
dne 731
mp 612 726 732
intro 733
mp 339 621 621
intro 735
intro 736
mp 614 621 737
intro 738
dne 739
mp 339 734 740
intro 741
mp 615 742 621
mp 623 621 743
intro 744
gen 745
mp 617 621 746
intro 747
dne 748
mp 622 621 749
intro 750
gen 751
mp 620 621 752
intro 753
dne 754
intro 755
gen 756
gen 757
gen 758
gen 759
intro 760
* 291 1
+ 762 5
= 763 208
imp 764 89
all 765
imp 766 89
imp 767 89
imp 308 768
imp 769 89
+ 762 17
= 771 208
imp 772 89
all 773
imp 774 89
imp 775 89
imp 295 776
imp 777 89
* 206 208
s 779
= 340 780
imp 781 89
all 782
imp 783 89
* 780 1
+ 785 107
= 786 506
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
= 7 780
imp 794 89
all 795
imp 796 89
+ 785 5
= 798 506
imp 799 89
all 800
imp 801 89
imp 802 89
imp 797 803
imp 804 89
= 17 1
imp 805 806
imp 793 807
* 209 506
s 809
= 155 810
imp 811 89
all 812
imp 813 89
* 810 1
+ 815 17
v n7
= 816 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 814 822
imp 823 89
= 7 810
imp 825 89
all 826
imp 827 89
+ 815 5
= 829 817
imp 830 89
all 831
imp 832 89
imp 833 89
imp 828 834
imp 835 89
imp 836 99
imp 824 837
all 838
= 235 387
imp 840 89
all 841
imp 842 89
imp 843 89
imp 233 844
imp 845 89
= 247 387
imp 847 89
all 848
imp 849 89
imp 850 89
imp 246 851
imp 852 89
imp 853 99
imp 846 854
all 855
all 856
spec 259 122 621
spec 857 261 858
spec 839 5 859
spec 808 1 860
* 1 780
+ 862 5
= 506 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 797 868
imp 869 89
imp 870 805
* 154 506
s 872
= 7 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 5
= 817 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
* 873 1
+ 887 5
= 888 817
imp 889 89
all 890
imp 891 89
imp 892 89
imp 877 893
imp 894 89
imp 886 895
all 896
= 387 268
imp 898 89
all 899
imp 900 89
imp 901 89
imp 266 902
imp 903 89
= 277 387
imp 905 89
all 906
imp 907 89
imp 908 89
imp 266 909
imp 910 89
imp 904 911
all 912
all 913
spec 288 122 621
spec 914 107 915
spec 897 17 916
spec 871 5 917
mp 304 918 621
mp 778 861 919
spec 871 1 917
mp 316 921 621
mp 770 920 922
intro 923
intro 924
gen 925
gen 926
gen 927
gen 928
gen 929
mp 323 761 930
intro 931
mp 266 621 621
intro 933
intro 934
mp 274 621 935
intro 936
dne 937
mp 266 621 938
mp 272 621 621
intro 940
intro 941
mp 274 621 942
intro 943
dne 944
spec 773 1 621
* 291 5
+ 947 17
= 948 1
= 1 208
refl 122
law 951
subst 950 122 268 621 952
= 948 42
= 762 296
spec 66 262 621
spec 955 1 956
refl 277
law 958
subst 954 276 267 957 959
subst 949 268 122 953 960
mp 278 946 961
intro 962
mp 775 621 963
intro 964
gen 965
mp 271 945 966
intro 967
dne 968
mp 281 939 969
intro 970
intro 971
gen 972
gen 973
gen 974
gen 975
mp 289 932 976
intro 977
imp 219 89
all 979
= 107 17
+ 214 17
= 215 982
+ 1 122
+ 1 107
= 984 985
= 122 107
imp 986 987
+ 1 208
= 989 13
= 208 5
imp 990 991
all 992
spec 46 107 621
spec 993 17 994
spec 988 214 995
* 209 17
+ 997 122
= 998 1
= 506 1
* 209 1
+ 1001 107
+ 997 107
= 1002 1003
= 1 5
= 1 17
= 8 107
imp 1007 89
all 1008
imp 1009 89
imp 1010 806
imp 116 1011
spec 197 5 621
spec 1012 1 1013
= 340 209
imp 1015 89
all 1016
imp 1017 89
= 207 507
imp 1019 89
all 1020
imp 1021 89
* 209 5
+ 1023 107
= 1024 506
+ 1001 122
= 1026 506
imp 1027 182
imp 1025 1028
imp 1022 1029
s 817
= 433 1031
imp 1032 89
all 1033
imp 1034 89
+ 508 122
= 1036 817
* 507 1
+ 1038 208
= 1039 817
imp 1040 182
imp 1037 1041
imp 1035 1042
all 1043
+ 507 1
s 387
= 1045 1046
imp 1047 89
all 1048
imp 1049 89
* 1031 5
+ 1051 208
= 1052 387
* 1031 1
+ 1054 17
= 1055 387
imp 1056 182
imp 1053 1057
imp 1050 1058
all 1059
all 1060
= 207 375
imp 1062 89
all 1063
imp 1064 89
* 1046 5
+ 1066 107
= 1067 374
* 1046 1
+ 1069 17
= 1070 374
imp 1071 182
imp 1068 1072
imp 1065 1073
all 1074
all 1075
all 1076
= 215 357
= 218 357
imp 1079 182
imp 1078 1080
imp 213 1081
all 1082
all 1083
all 1084
all 1085
spec 227 208 621
spec 1086 122 1087
spec 1077 17 1088
spec 1061 107 1089
spec 1044 1 1090
spec 1030 5 1091
mp 1018 1092 621
mp 219 1093 621
mp 216 1094 621
mp 103 1014 1095
= 433 507
imp 1097 89
all 1098
imp 1099 89
= 998 506
= 1002 506
imp 1102 1010
imp 1101 1103
imp 1100 1104
= 1045 1031
imp 1106 89
all 1107
imp 1108 89
+ 508 208
= 1110 817
+ 1038 122
= 1112 817
imp 1113 182
imp 1111 1114
imp 1109 1115
all 1116
+ 1031 1
= 1118 1046
imp 1119 89
all 1120
imp 1121 89
+ 1051 506
= 1123 387
imp 1124 1057
imp 1122 1125
all 1126
all 1127
spec 1077 107 1088
spec 1128 17 1129
spec 1117 5 1130
spec 1105 1 1131
mp 213 1132 621
mp 216 1133 621
mp 219 1134 621
mp 182 1096 1135
refl 5
law 1137
subst 1006 5 1 1136 1138
refl 1
law 1140
subst 1005 1 5 1139 1141
refl 982
law 1143
subst 1004 5 1 1142 1144
= 1 1024
refl 218
law 1147
subst 1146 218 208 621 1148
subst 1000 218 982 1145 1149
subst 999 208 982 1150 621
mp 983 996 1151
mp 981 621 1152
intro 1153
gen 1154
mp 980 621 1155
intro 1156
dne 1157
mp 37 621 1158
intro 1159
gen 1160
mp 238 621 1161
intro 1162
dne 1163
intro 1164
mp 251 621 621
intro 1166
intro 1167
mp 253 621 1168
intro 1169
dne 1170
mp 251 1165 1171
intro 1172
mp 246 621 621
intro 1174
intro 1175
mp 253 621 1176
intro 1177
dne 1178
mp 246 1173 1179
intro 1180
mp 254 1181 621
intro 1182
mp 239 621 621
intro 1184
intro 1185
mp 241 621 1186
intro 1187
dne 1188
mp 239 1183 1189
intro 1190
mp 233 621 621
intro 1192
intro 1193
mp 241 621 1194
intro 1195
dne 1196
mp 233 1191 1197
intro 1198
mp 242 1199 621
intro 1200
intro 1201
gen 1202
gen 1203
gen 1204
gen 1205
mp 260 978 1206
intro 1207
s 998
+ 1209 1
= 1210 998
imp 1211 89
all 1212
imp 1213 89
spec 167 215 621
+ 1024 1
= 1216 998
imp 1217 89
all 1218
imp 1219 89
= 1210 1024
imp 1221 89
all 1222
imp 1223 89
* 507 107
+ 1225 208
s 1226
+ 1227 1
* 507 17
+ 1229 122
= 1228 1230
imp 1231 89
all 1232
imp 1233 89
+ 1230 1
= 1235 5
imp 1236 89
all 1237
imp 1238 89
= 1228 5
imp 1240 89
all 1241
imp 1242 89
imp 1239 1243
imp 1234 1244
* 1031 122
+ 1246 506
s 1247
+ 1248 1
= 1249 17
imp 1250 89
all 1251
imp 1252 89
= 1249 5
imp 1254 89
all 1255
imp 1256 89
imp 103 1257
imp 1253 1258
all 1259
s 215
spec 120 1261 621
spec 1260 218 1262
spec 1245 215 1263
+ 997 209
+ 1265 1
= 1266 1024
imp 1267 89
all 1268
imp 1269 89
= 1210 1265
imp 1271 89
all 1272
imp 1273 89
+ 1225 507
= 1228 1275
imp 1276 89
all 1277
imp 1278 89
+ 1275 1
= 1280 5
imp 1281 89
all 1282
imp 1283 89
imp 1284 1243
imp 1279 1285
+ 214 206
spec 1260 1287 1262
spec 1286 218 1288
+ 997 206
+ 1290 1
= 1291 1265
imp 1292 89
all 1293
imp 1294 89
= 1210 1290
imp 1296 89
all 1297
imp 1298 89
+ 1225 209
= 1228 1300
imp 1301 89
all 1302
imp 1303 89
+ 1300 1
= 1305 5
imp 1306 89
all 1307
imp 1308 89
imp 1309 1243
imp 1304 1310
+ 214 229
spec 1260 1312 1262
spec 1311 1287 1313
= 1261 1312
= 1209 1
imp 1316 1243
spec 105 1261 621
spec 1317 1312 1318
= 1 1290
addS 214 107
law 1321
refl 1312
law 1323
subst 1320 1312 1261 1322 1324
mp 1315 1319 1325
mp 1299 1314 1326
+ 997 1
= 1328 997
imp 1329 89
all 1330
imp 1331 89
+ 1225 1
= 1333 1225
imp 1334 89
all 1335
imp 1336 89
= 433 5
imp 1338 89
all 1339
imp 1340 89
+ 1225 5
= 1305 1342
imp 1343 89
all 1344
imp 1345 89
imp 1341 1346
imp 1337 1347
+ 1246 1
= 1349 1246
imp 1350 89
all 1351
imp 1352 89
+ 1246 17
+ 1354 1
+ 1246 5
= 1355 1356
imp 1357 89
all 1358
imp 1359 89
imp 103 1360
imp 1353 1361
all 1362
* 1046 208
+ 1364 1
= 1365 107
imp 1366 89
all 1367
imp 1368 89
+ 1364 17
+ 1370 1
= 1371 130
imp 1372 89
all 1373
imp 1374 89
imp 103 1375
imp 1369 1376
all 1377
all 1378
spec 139 214 621
spec 1379 214 1380
spec 1363 229 1381
spec 1348 206 1382
spec 92 214 621
mp 1332 1383 1384
mp 213 1385 621
mp 1295 1327 1386
mp 1274 1289 1387
+ 1023 1
= 1389 1024
imp 1390 89
all 1391
imp 1392 89
= 1266 1023
imp 1394 89
all 1395
imp 1396 89
= 1280 1229
imp 1398 89
all 1399
imp 1400 89
+ 1229 1
= 1402 5
imp 1403 89
all 1404
imp 1405 89
imp 1406 1284
imp 1401 1407
+ 1246 1031
+ 1409 1
= 1410 17
imp 1411 89
all 1412
imp 1413 89
= 1410 5
imp 1415 89
all 1416
imp 1417 89
imp 103 1418
imp 1414 1419
all 1420
spec 120 1287 621
spec 1421 217 1422
spec 1408 218 1423
* 209 154
+ 1425 1
= 1426 1023
imp 1427 89
all 1428
imp 1429 89
= 1266 1425
imp 1431 89
all 1432
imp 1433 89
* 507 229
= 1280 1435
imp 1436 89
all 1437
imp 1438 89
+ 1435 1
= 1440 5
imp 1441 89
all 1442
imp 1443 89
imp 1444 1284
imp 1439 1445
* 206 6
spec 1421 1447 1422
spec 1446 217 1448
= 1287 1447
= 1265 1
imp 1451 1284
spec 105 1287 621
spec 1452 1447 1453
= 1 1425
mulS 206 5
law 1456
refl 1447
law 1458
subst 1455 1447 1287 1457 1459
mp 1450 1454 1460
mp 1434 1449 1461
= 433 209
imp 1463 89
all 1464
imp 1465 89
= 1045 507
imp 1467 89
all 1468
imp 1469 89
= 340 5
imp 1471 89
all 1472
imp 1473 89
= 1440 508
imp 1475 89
all 1476
imp 1477 89
imp 1474 1478
imp 1470 1479
= 1118 1031
imp 1481 89
all 1482
imp 1483 89
* 1031 17
+ 1485 1
= 1486 1051
imp 1487 89
all 1488
imp 1489 89
imp 103 1490
imp 1484 1491
all 1492
+ 1046 1
= 1494 107
imp 1495 89
all 1496
imp 1497 89
* 1046 17
+ 1499 1
= 1500 143
imp 1501 89
all 1502
imp 1503 89
imp 103 1504
imp 1498 1505
all 1506
all 1507
spec 152 206 621
spec 1508 206 1509
spec 1493 6 1510
spec 1480 1 1511
spec 92 206 621
mp 1466 1512 1513
mp 190 1514 621
mp 1430 1462 1515
mp 1397 1424 1516
= 218 218
spec 1391 17 621
mp 1518 1519 1148
intro 1520
mp 1393 1517 1521
mp 1270 1388 1522
mp 1224 1264 1523
= 218 215
= 1024 1
imp 1526 1239
spec 105 218 621
spec 1527 215 1528
= 1 998
refl 215
law 1531
subst 1530 215 208 621 1532
subst 1526 208 215 1533 621
mp 1525 1529 1534
mp 1220 1524 1535
mp 1214 1215 1536
intro 1537
imp 182 89
spec 204 1 621
spec 203 5 1540
mp 1539 1541 621
mp 190 1538 1542
intro 1543
dne 1544
intro 1545
intro 1546
intro 1547
gen 1548
gen 1549
gen 1550
gen 1551
gen 1552
gen 1553
mp 228 1208 1554
intro 1555
imp 1005 89
spec 193 1 621
spec 192 5 1558
imp 116 89
imp 1560 1010
spec 184 5 621
spec 1561 1 1562
mp 178 1563 621
mp 182 1559 1564
imp 806 116
spec 105 5 621
spec 1566 1 1567
subst 1005 1 5 621 1141
mp 99 1568 1569
mp 103 621 1570
intro 1571
mp 1557 1565 1572
intro 1573
gen 1574
gen 1575
mp 205 1556 1576
intro 1577
= 155 17
imp 1579 89
all 1580
imp 1581 89
spec 167 5 621
= 340 17
imp 1584 89
all 1585
imp 1586 89
imp 103 1474
imp 1587 1588
= 207 17
imp 1590 89
all 1591
imp 1592 89
= 207 5
imp 1594 89
all 1595
imp 1596 89
imp 103 1597
imp 1593 1598
all 1599
spec 120 6 621
spec 1600 1 1601
spec 1589 5 1602
imp 806 89
imp 1604 1474
imp 116 1605
spec 193 5 621
spec 1606 1 1607
mp 103 1608 621
mp 186 1609 621
mp 190 1603 1610
mp 182 1611 621
mp 1582 1583 1612
intro 1613
dne 1614
intro 1615
intro 1616
gen 1617
gen 1618
mp 198 1578 1619
intro 1620
spec 176 1 621
mp 170 1622 621
= 207 107
imp 1624 89
all 1625
imp 1626 89
spec 1625 1 621
+ 206 5
= 1629 1
= 1 107
= 1 128
refl 130
law 1633
subst 1632 130 17 621 1634
refl 17
law 1636
subst 1631 17 130 1635 1637
= 1629 123
subst 1006 5 171 621 1138
+ 51 985
+ 107 171
+ 122 6
= 1 1643
= 1643 1
+ 107 324
+ 51 5
+ 122 1647
= 1648 1
+ 51 108
+ 122 5
+ 51 1651
= 1652 324
= 123 984
spec 15 107 621
spec 1654 1 1655
refl 1650
law 1657
subst 1653 108 985 1656 1658
+ 122 324
+ 51 123
= 1660 1661
+ 208 8
+ 5 382
= 1663 1664
all 1665
spec 34 107 621
spec 1666 51 1667
spec 1662 1 1668
subst 1649 1650 1641 1659 1669
= 1643 123
= 6 1
+ 1 51
spec 15 1 621
spec 14 51 1674
+ 5 51
= 1 1676
= 1676 1
+ 1 0
s 1679
+ 5 0
s 1681
= 1682 171
add0 1
law 1684
refl 1680
law 1686
subst 1683 1679 1 1685 1687
addS 1 0
law 1689
subst 1678 1680 171 1688 1690
refl 1673
law 1692
subst 1677 1673 171 1691 1693
subst 1672 1673 324 1675 1694
refl 1642
law 1696
subst 1671 171 324 1695 1697
subst 1645 1646 1641 1670 1698
subst 1644 1642 1641 1699 1697
+ 51 107
+ 1701 1
+ 51 122
+ 1703 5
= 1704 1
+ 1703 1
= 1706 1661
+ 1647 1
+ 51 8
= 1708 1709
all 1710
spec 23 51 621
spec 1711 107 1712
spec 1707 1 1713
subst 1705 1650 1641 1659 1714
= 1629 13
= 206 1
+ 107 51
spec 1654 51 1655
+ 122 51
= 1 1720
= 1720 1
+ 107 0
s 1723
+ 122 0
s 1725
= 1726 171
add0 107
law 1728
refl 1724
law 1730
subst 1727 1723 107 1729 1731
addS 107 0
law 1733
subst 1722 1724 229 1732 1734
refl 1718
law 1736
subst 1721 1718 229 1735 1737
subst 1717 1718 1701 1719 1738
refl 340
law 1740
subst 1716 229 1701 1739 1741
subst 1630 1702 1641 1715 1742
subst 1630 1641 1642 1700 1743
subst 1639 171 5 1640 1744
subst 1630 130 17 1638 1745
mp 1584 1628 1746
intro 1747
mp 1627 621 1748
intro 1749
gen 1750
mp 174 1623 1751
intro 1752
dne 1753
mp 1587 621 1754
intro 1755
= 107 108
subst 1005 1 0 621 1141
= 1 1723
+ 17 0
add0 17
law 1761
refl 1760
law 1763
subst 1759 1760 17 1762 1764
subst 1757 0 1 1758 1765
subst 651 25 5 621 1766
mp 37 621 1767
intro 1768
dne 1769
mp 1587 621 1770
intro 1771
mp 170 1756 1772
intro 1773
dne 1774
mp 1587 621 1775
intro 1776
gen 1777
mp 102 621 1778
intro 1779
dne 1780
intro 1781
intro 1782
gen 1783
gen 1784
mp 194 1621 1785
intro 1786
imp 190 89
= 8 154
imp 1789 89
all 1790
imp 1791 89
imp 1788 1792
all 1793
imp 184 1794
all 1795
imp 97 89
= 8 0
imp 1798 89
all 1799
imp 1800 89
imp 1797 1801
all 1802
ind 184
spec 97 1 621
mp 97 621 1805
intro 1806
dne 1807
intro 1808
gen 1809
mp 1803 1804 1810
= 25 229
imp 1812 89
all 1813
imp 1814 89
= 8 206
imp 1816 89
all 1817
imp 1818 89
spec 161 1 621
spec 160 17 1820
= 123 5
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
= 8 122
imp 1827 89
all 1828
imp 1829 89
imp 1826 1830
spec 1831 1 621
= 207 6
imp 1833 89
all 1834
imp 1835 89
imp 1825 1836
spec 161 17 621
spec 1837 1 1838
mp 116 1839 621
subst 1597 171 5 1640 1840
mp 1587 621 1841
intro 1842
mp 1560 1832 1843
mp 1010 1821 1844
subst 1819 171 5 1640 1845
mp 1815 621 1846
intro 1847
gen 1848
mp 174 1623 1849
intro 1850
dne 1851
mp 1792 621 1852
intro 1853
= 8 229
imp 1855 89
all 1856
imp 1857 89
spec 97 6 621
subst 1858 0 1 1758 1859
mp 1792 621 1860
intro 1861
mp 170 1854 1862
intro 1863
dne 1864
intro 1865
gen 1866
intro 1867
gen 1868
mp 1796 1811 1869
mp 185 1787 1870
intro 1871
= 171 0
imp 1873 89
= 6 171
imp 1875 89
all 1876
imp 1877 89
imp 1874 1878
imp 176 1879
all 1880
= 0 0
imp 1882 89
= 0 171
imp 1884 89
all 1885
imp 1886 89
imp 1883 1887
ind 176
refl 0
law 1890
mp 1882 621 1891
intro 1892
dne 1893
intro 1894
mp 1888 1889 1895
= 171 171
spec 1876 1 621
refl 171
law 1899
mp 1897 1898 1900
intro 1901
intro 1902
intro 1903
gen 1904
mp 1881 1896 1905
mp 177 1872 1906
intro 1907
nz 1
law 1909
+ 5 171
= 1911 1681
+ 1 6
= 1913 1679
= 6 0
imp 1914 1915
+ 1 154
= 1917 13
= 154 5
imp 1918 1919
all 1920
spec 46 171 621
spec 1921 0 1922
spec 1916 5 1923
+ 17 6
= 1925 1
+ 154 5
= 1927 1
= 1 1760
add0 5
law 1930
refl 1681
law 1932
subst 1929 1681 5 1931 1933
subst 1928 5 1681 1934 621
+ 51 13
= 1 1927
+ 51 17
+ 1938 5
= 1939 1
+ 51 18
= 1941 324
= 25 42
spec 15 5 621
spec 1943 1 1944
refl 1709
law 1946
subst 1942 8 13 1945 1947
+ 1938 1
+ 51 25
= 1949 1950
spec 1711 5 1712
spec 1951 1 1952
subst 1940 1709 1936 1948 1953
= 1927 13
= 154 1
spec 1943 51 1944
+ 17 51
= 1 1958
= 1958 1
s 1760
= 1961 171
refl 1682
law 1963
subst 1962 1681 5 1931 1964
addS 5 0
law 1966
subst 1960 1682 6 1965 1967
refl 1676
law 1969
subst 1959 1676 6 1968 1970
subst 1956 1676 1647 1957 1971
refl 7
law 1973
subst 1955 6 1647 1972 1974
subst 1928 1708 1936 1954 1975
subst 1937 7 1936 1976 1974
+ 5 324
+ 17 1647
= 1979 1
+ 17 324
= 1981 1950
+ 107 8
+ 5 108
= 1983 1984
all 1985
spec 34 5 621
spec 1986 51 1987
spec 1982 1 1988
subst 1980 1709 1936 1948 1989
= 1925 25
refl 1911
law 1992
subst 1991 171 324 1695 1993
subst 1926 1978 1936 1990 1994
subst 1926 1936 7 1977 1995
subst 1926 7 1681 1935 1996
mp 1912 1924 1997
mp 1873 1910 1998
mp 89 621 1999
intro 2000
gen 2001
mp 165 621 2002
intro 2003
dne 2004
intro 2005
gen 2006
mp 168 1908 2007
intro 2008
= 340 154
imp 2010 89
all 2011
imp 2012 89
spec 2011 1 621
+ 229 5
= 2015 171
= 1 130
refl 25
law 2018
subst 2017 25 5 621 2019
subst 1006 5 25 2020 1138
= 2015 1
+ 51 42
s 25
s 130
= 1 2025
= 2025 1
+ 42 51
+ 5 107
+ 2029 51
= 2030 1
+ 1 1938
= 1978 1709
spec 34 1 621
spec 33 51 2034
spec 2033 17 2035
+ 1 1958
+ 5 1718
= 2038 8
= 108 985
spec 15 17 621
spec 2040 51 2041
refl 2037
law 2043
subst 2039 1958 1938 2042 2044
+ 2029 1
= 2046 1984
spec 23 1 621
spec 22 17 2048
spec 2047 51 2049
subst 2031 2037 2032 2045 2050
subst 2031 2032 2023 2036 2051
s 42
= 1 2030
+ 42 0
s 2055
+ 2029 0
s 2057
= 2058 171
add0 42
law 2060
refl 2056
law 2062
subst 2059 2055 42 2061 2063
addS 42 0
law 2065
subst 2031 2056 2053 2064 2066
refl 2028
law 2068
subst 2054 2028 2053 2067 2069
= 2025 171
spec 2040 1 2041
refl 2024
law 2073
subst 2071 25 42 2072 2074
subst 2027 2053 2028 2070 2075
subst 2027 2028 2023 2052 2076
subst 2026 2024 2023 2077 2074
+ 1701 5
= 2079 1
+ 51 130
= 2081 324
refl 1950
law 2083
subst 2082 25 42 2072 2084
= 1702 1650
spec 1711 17 1712
spec 2086 1 2087
subst 2080 1950 2023 2085 2088
= 2015 13
= 229 1
= 1 1718
= 1718 1
= 1724 171
refl 1961
law 2095
subst 2094 1760 17 1762 2096
addS 17 0
law 2098
subst 2093 1961 154 2097 2099
refl 1958
law 2101
subst 2092 1958 154 2100 2102
subst 2091 1958 1938 2042 2103
refl 155
law 2105
subst 2090 154 1938 2104 2106
subst 2022 1949 2023 2089 2107
subst 2022 2023 2024 2078 2108
subst 2016 25 5 2021 2109
mp 156 2014 2110
intro 2111
mp 2013 621 2112
intro 2113
gen 2114
mp 102 621 2115
intro 2116
dne 2117
intro 2118
gen 2119
gen 2120
mp 162 2009 2121
intro 2122
* 208 107
+ 2124 1
= 2125 141
imp 2126 89
all 2127
imp 2128 89
* 506 122
+ 2130 1
= 2131 2124
imp 2132 89
all 2133
imp 2134 89
* 5 107
* 122 1
+ 2136 2137
+ 2124 2138
= 2139 141
spec 2133 2138 621
* 17 122
+ 2142 64
+ 2130 2143
* 1 107
= 2144 2145
+ 208 5
+ 506 17
= 1 2148
refl 2147
law 2150
subst 2149 2147 122 621 2151
subst 950 122 2147 2152 952
* 2148 5
+ 2142 2154
+ 2130 2155
* 2148 1
= 2156 2157
= 1 1651
refl 108
law 2160
subst 2159 108 17 621 2161
subst 1631 17 108 2162 1637
= 2156 1
* 1 208
* 107 208
+ 2136 2166
+ 2165 2167
+ 64 2168
* 2147 108
* 2148 1651
= 1 2171
= 2171 1
+ 5 208
* 2174 985
+ 17 506
+ 5 122
* 2176 2177
= 2178 1
+ 64 2136
+ 2165 2166
+ 2180 2181
* 5 17
+ 2183 2142
* 5 506
* 122 506
+ 2185 2186
+ 2184 2187
= 2188 1
+ 2136 2181
+ 64 2190
+ 2142 2187
+ 2183 2192
+ 2183 1
= 2193 2194
+ 2185 1
+ 2142 2196
+ 2142 1
+ 2185 2198
= 2197 2199
+ 2166 8
+ 2166 1
+ 5 2202
= 2201 2203
all 2204
spec 34 2136 621
spec 2205 2165 2206
spec 2200 2166 2207
refl 2191
law 2209
subst 2195 2190 2168 2208 2210
+ 2184 1
+ 2183 2198
= 2212 2213
* 17 107
+ 2215 5
+ 2216 1
+ 2215 8
= 2217 2218
all 2219
spec 23 64 621
spec 2220 2136 2221
spec 2214 2181 2222
subst 2189 2191 2169 2211 2223
* 5 985
* 208 985
+ 2225 2226
* 17 2177
* 506 2177
+ 2228 2229
= 2230 1
+ 2180 2226
+ 2184 2229
= 2233 2212
= 2229 1
* 208 1
+ 2236 2124
* 506 5
+ 2238 2130
= 2239 1
+ 2165 2124
+ 2185 2130
= 2242 2196
* 506 1
* 1 506
= 2244 2245
spec 66 208 621
spec 2246 107 2247
refl 2241
law 2249
subst 2243 2124 2166 2248 2250
+ 1 2130
= 2239 2252
spec 2246 1 2247
refl 2237
law 2255
subst 2253 2236 2165 2254 2256
subst 2240 2241 2181 2251 2257
* 506 8
+ 2238 2244
= 2259 2260
* 817 8
* 817 5
* 817 1
+ 2263 2264
= 2262 2265
all 2266
spec 74 208 621
spec 2267 1 2268
spec 2261 107 2269
subst 2235 2237 2181 2258 2270
refl 2232
law 2272
subst 2234 2226 2181 2271 2273
+ 1 2229
= 2230 2275
= 2228 1
+ 59 2136
+ 69 2142
+ 1 2142
= 2279 2280
* 1 17
= 70 2282
spec 66 5 621
spec 2283 1 2284
refl 2278
law 2286
subst 2281 59 64 2285 2287
* 107 8
* 107 1
+ 143 2290
= 2289 2291
all 2292
spec 74 5 621
spec 2293 1 2294
spec 72 107 2295
subst 2277 2278 2180 2288 2296
refl 2227
law 2298
subst 2276 2225 2180 2297 2299
subst 2231 2232 2182 2274 2300
* 2176 1
+ 70 2244
= 2302 2303
* 130 1
+ 2290 59
= 2305 2306
all 2307
spec 80 5 621
spec 2308 208 2309
spec 2304 985 2310
subst 2179 2227 2182 2301 2311
subst 2179 2182 2169 2224 2312
* 2174 108
* 2176 1651
= 2315 2302
refl 2314
law 2317
subst 2316 108 985 1656 2318
* 1 1651
= 2171 2320
+ 506 1
+ 1 506
= 2322 2323
spec 15 208 621
spec 2324 5 2325
refl 2170
law 2327
subst 2321 2147 2174 2326 2328
subst 2173 2314 2175 2319 2329
subst 2173 2175 2169 2313 2330
subst 2172 2170 2169 2331 2328
+ 2165 2136
+ 64 2333
+ 2166 2334
+ 2185 2142
+ 2183 2336
+ 2186 2337
= 2338 1
+ 2166 2333
+ 64 2340
+ 2186 2336
+ 2183 2342
= 2343 2194
= 2342 1
+ 2166 2136
+ 2165 2346
+ 2186 2142
+ 2185 2348
= 2349 2196
+ 2186 1
+ 1 2186
= 2351 2352
spec 15 2166 621
spec 2353 2136 2354
refl 2347
law 2356
subst 2350 2346 2167 2355 2357
+ 2186 2196
+ 2185 2351
= 2359 2360
* 208 817
+ 2362 8
+ 2362 1
+ 5 2364
= 2363 2365
all 2366
spec 34 2166 621
spec 2367 2165 2368
spec 2361 2136 2369
subst 2345 2347 2168 2358 2370
refl 2341
law 2372
subst 2344 2340 2168 2371 2373
+ 2186 2194
+ 2183 2351
= 2375 2376
spec 2367 64 2368
spec 2377 2333 2378
subst 2339 2341 2169 2374 2379
* 2147 1
+ 2136 2381
+ 2166 2382
+ 2186 2155
= 2384 2351
= 2155 1
+ 64 2165
+ 2136 2387
+ 2183 2185
+ 2142 2389
= 2390 1
+ 2136 2165
+ 64 2392
+ 2142 2185
+ 2183 2394
= 2395 2194
= 2198 2280
spec 15 2136 621
spec 2397 2165 2398
refl 2393
law 2400
subst 2396 2392 2333 2399 2401
+ 2142 2194
= 2403 2213
spec 2205 64 2206
spec 2404 2165 2405
subst 2391 2393 2334 2402 2406
= 2155 2198
= 2154 1
* 2174 1
* 2176 5
= 2411 1
+ 59 2236
+ 69 2238
= 2414 1
+ 64 2236
+ 2183 2238
= 2417 2194
refl 2416
law 2419
subst 2418 2236 2165 2254 2420
+ 1 2238
= 2414 2422
refl 2413
law 2424
subst 2423 59 64 2285 2425
subst 2415 2416 2387 2421 2426
spec 2304 1 2310
subst 2412 2413 2387 2427 2428
= 2154 64
refl 2381
law 2431
subst 2430 2147 2174 2326 2432
subst 2409 2410 2387 2429 2433
refl 2382
law 2435
subst 2408 2381 2387 2434 2436
subst 2386 2388 2334 2407 2437
refl 2383
law 2439
subst 2385 2382 2334 2438 2440
+ 1 2155
= 2156 2442
+ 2124 2382
refl 2444
law 2445
subst 2443 2124 2166 2248 2446
subst 2164 2383 2335 2441 2447
subst 2164 2335 2169 2380 2448
subst 2164 2169 2170 2332 2449
subst 2158 108 17 2163 2450
subst 2146 2147 122 2153 2451
mp 2140 2141 2452
intro 2453
mp 2135 621 2454
intro 2455
gen 2456
mp 111 621 2457
intro 2458
dne 2459
mp 2129 621 2460
intro 2461
gen 2462
mp 126 621 2463
intro 2464
dne 2465
intro 2466
intro 2467
gen 2468
gen 2469
gen 2470
gen 2471
mp 153 2123 2472
intro 2473
+ 208 107
+ 2475 1
= 2476 128
imp 2477 89
all 2478
imp 2479 89
+ 506 122
+ 2481 1
= 2482 2475
imp 2483 89
all 2484
imp 2485 89
+ 2475 8
= 2487 128
spec 2484 8 621
+ 2481 18
= 2490 985
+ 2148 1
= 2490 2492
= 2490 1
+ 107 208
+ 5 2495
+ 1 2496
+ 2147 108
+ 2148 1651
= 1 2499
= 2499 1
+ 2174 985
+ 2176 2177
= 2503 1
+ 1 2495
+ 5 2505
spec 1986 1 1987
spec 32 2495 2507
+ 208 985
+ 5 2509
+ 506 2177
+ 17 2511
= 2512 25
= 2511 1
+ 1 2475
+ 5 2481
= 2516 8
spec 2324 107 2325
refl 2515
law 2519
subst 2517 2475 2495 2518 2520
+ 506 8
+ 5 2322
= 2522 2523
+ 817 8
+ 817 1
+ 5 2526
= 2525 2527
all 2528
spec 34 208 621
spec 2529 1 2530
spec 2524 107 2531
subst 2514 2515 2505 2521 2532
refl 2510
law 2534
subst 2513 2509 2505 2533 2535
+ 2176 1
+ 17 2322
= 2537 2538
+ 130 1
= 2540 1983
all 2541
spec 23 5 621
spec 2542 208 2543
spec 2539 985 2544
subst 2504 2510 2506 2536 2545
subst 2504 2506 2497 2508 2546
+ 2174 108
+ 2176 1651
= 2549 2537
refl 2548
law 2551
subst 2550 108 985 1656 2552
+ 1 1651
= 2499 2554
refl 2498
law 2556
subst 2555 2147 2174 2326 2557
subst 2501 2548 2502 2553 2558
subst 2501 2502 2497 2547 2559
subst 2500 2498 2497 2560 2557
+ 2495 13
+ 122 506
+ 5 17
+ 2563 2564
= 2565 1
+ 1 2174
+ 107 2567
+ 5 2176
+ 122 2569
= 2570 1
+ 107 2174
+ 1 2572
+ 122 2176
+ 5 2574
= 2575 8
+ 122 25
+ 17 123
= 2577 2578
spec 1666 5 1667
spec 2579 208 2580
refl 2573
law 2582
subst 2576 2572 2496 2581 2583
+ 122 8
+ 5 123
= 2585 2586
spec 1666 1 1667
spec 2587 2174 2588
subst 2571 2573 2497 2584 2589
+ 208 13
+ 107 2591
+ 506 2564
+ 122 2593
= 2594 123
= 2593 1
+ 1 2147
+ 5 2148
= 2598 8
refl 2597
law 2600
subst 2599 2147 2174 2326 2601
spec 2524 5 2531
subst 2596 2597 2567 2602 2603
refl 2592
law 2605
subst 2595 2591 2567 2604 2606
+ 2563 1
+ 122 2322
= 2608 2609
+ 2147 1
= 2611 1663
all 2612
spec 23 107 621
spec 2613 208 2614
spec 2610 13 2615
subst 2566 2592 2568 2607 2616
subst 2566 2568 2497 2590 2617
+ 2495 8
+ 2563 18
= 2620 2608
refl 2619
law 2622
subst 2621 8 13 1945 2623
+ 1 18
= 2490 2625
refl 2487
law 2627
subst 2626 2475 2495 2518 2628
subst 2494 2619 2562 2624 2629
subst 2494 2562 2497 2618 2630
subst 2494 2497 2498 2561 2631
subst 2493 108 17 2163 2632
subst 2491 2147 122 2153 2633
mp 2488 2489 2634
intro 2635
mp 2486 621 2636
intro 2637
gen 2638
mp 111 621 2639
intro 2640
dne 2641
mp 2480 621 2642
intro 2643
gen 2644
mp 126 621 2645
intro 2646
dne 2647
intro 2648
intro 2649
gen 2650
gen 2651
gen 2652
gen 2653
mp 140 2474 2654
intro 2655
= 123 17
imp 2657 89
all 2658
imp 2659 89
= 382 107
imp 2661 89
all 2662
imp 2663 89
= 2585 17
spec 2662 8 621
+ 208 18
= 2667 1
= 2667 13
= 1 122
+ 208 17
= 1 2671
refl 1651
law 2673
subst 2672 1651 107 621 2674
refl 107
law 2676
subst 2670 107 1651 2675 2677
+ 1 2177
+ 1651 1
+ 2671 5
= 1 2681
= 2681 1
+ 2177 1
+ 17 208
+ 2685 5
= 2686 1
+ 5 984
spec 32 122 2507
+ 17 2147
= 2690 25
= 382 989
spec 15 122 621
spec 2692 1 2693
refl 2586
law 2695
subst 2691 123 984 2694 2696
+ 2685 1
+ 17 382
= 2698 2699
spec 2542 122 2543
spec 2700 1 2701
subst 2687 2586 2688 2697 2702
subst 2687 2688 2679 2689 2703
= 2681 13
spec 2692 5 2693
refl 2680
law 2707
subst 2705 1651 2177 2706 2708
subst 2683 2684 2679 2704 2709
subst 2682 2680 2679 2710 2708
+ 122 13
+ 208 2564
= 2713 1
+ 5 2671
= 2715 8
refl 2554
law 2717
subst 2716 1651 2177 2706 2718
all 2524
spec 34 122 621
spec 2720 1 2721
spec 1665 5 2722
subst 2714 2554 2679 2719 2723
= 2667 382
refl 2585
law 2726
subst 2725 8 13 1945 2727
subst 2668 2712 2679 2724 2728
subst 2668 2679 2680 2711 2729
subst 2669 1651 107 2678 2730
subst 2668 108 17 2163 2731
mp 2665 2666 2732
intro 2733
mp 2664 621 2734
intro 2735
gen 2736
mp 111 621 2737
intro 2738
dne 2739
mp 2660 621 2740
intro 2741
gen 2742
mp 111 621 2743
intro 2744
dne 2745
intro 2746
intro 2747
gen 2748
gen 2749
gen 2750
mp 121 2656 2751
intro 2752
= 1681 1
spec 101 0 621
= 1760 1
subst 2756 5 1 621 1931
mp 2754 2755 2757
intro 2758
intro 2759
gen 2760
gen 2761
mp 106 2753 2762
intro 2763
spec 95 1 621
spec 3 1 621
mp 3 2765 2766
intro 2767
gen 2768
mp 98 2764 2769
intro 2770
= 1679 1
spec 90 0 621
mp 2772 2773 1685
intro 2774
gen 2775
mp 93 2771 2776
intro 2777
* 69 171
* 5 171
* 17 2780
= 2779 2781
imp 84 2782
all 2783
* 59 0
* 1 0
* 5 2786
= 2785 2787
ind 84
* 69 0
= 2790 1
= 0 1
* 5 0
* 17 0
= 2794 70
= 1 2793
mul0 1
law 2797
refl 2786
law 2799
subst 2796 2786 0 2798 2800
refl 2793
law 2802
subst 2795 0 2786 2801 2803
= 1 2794
mul0 5
law 2806
subst 2805 2793 0 2807 2803
subst 2792 2793 2787 2804 2808
mul0 59
law 2810
subst 2791 0 2787 2809 2811
mp 2788 2789 2812
* 107 17
* 2814 6
= 2815 1
+ 82 69
* 2814 5
+ 2818 2814
= 2819 1
+ 83 69
* 107 69
+ 2822 2814
= 2823 1
+ 59 5
* 17 2825
+ 69 17
* 107 2827
= 2828 2290
* 17 6
= 1 2830
mulS 5 1
law 2832
refl 2780
law 2834
subst 2831 2780 2825 2833 2835
refl 2826
law 2837
subst 2829 2825 2780 2836 2838
= 1 2828
+ 69 1
* 107 2841
+ 2822 2290
= 2842 2843
* 122 8
* 122 5
+ 2846 2137
= 2845 2847
all 2848
spec 74 17 621
spec 2849 59 2850
spec 2844 5 2851
subst 2840 2826 2821 2852 2838
subst 2824 2826 2781 2839 2853
+ 1 2814
= 2819 2855
refl 2817
law 2857
subst 2856 82 83 621 2858
subst 2820 2821 2781 2854 2859
mulS 69 1
law 2861
subst 2816 2817 2781 2860 2862
intro 2863
gen 2864
mp 2784 2813 2865
gen 2866
gen 2867
mp 87 2778 2868
intro 2869
+ 107 17
* 2871 5
= 2872 1
* 1 18
* 5 2871
= 2875 1
+ 2282 64
+ 2136 2183
= 2878 1
+ 70 64
+ 143 2183
+ 143 1
= 2881 2882
spec 66 1 621
spec 65 5 2884
refl 2880
law 2886
subst 2883 64 59 2885 2887
+ 1 2183
= 2878 2889
spec 65 17 2884
refl 2877
law 2892
subst 2890 2282 70 2891 2893
subst 2879 2880 77 2888 2894
* 5 108
+ 2136 59
= 2896 2897
spec 74 1 621
spec 73 17 2899
spec 2898 5 2900
subst 2876 2877 77 2895 2901
* 2871 1
* 1 2871
= 2903 2904
spec 66 18 621
spec 2905 1 2906
subst 2873 2874 77 2902 2907
gen 2908
gen 2909
gen 2910
mp 81 2870 2911
intro 2912
* 17 1911
* 17 171
+ 69 2915
= 2914 2916
imp 72 2917
all 2918
* 5 1679
+ 59 2793
= 2920 2921
ind 72
* 17 1681
= 2924 1
= 69 1
+ 59 0
+ 69 0
= 2928 2841
refl 2927
law 2930
subst 2929 0 2793 2808 2931
= 1 2928
add0 59
law 2934
subst 2933 2927 59 2935 2931
subst 2926 2927 2921 2932 2936
= 2924 70
refl 2920
law 2939
subst 2938 1679 1 1685 2940
subst 2925 59 2921 2937 2941
mp 2922 2923 2942
* 107 1925
= 2944 1
* 17 9
* 107 578
= 2947 1
+ 68 17
* 107 18
+ 2950 107
= 2951 1
+ 71 17
+ 2814 143
+ 2954 107
= 2955 1
+ 70 17
+ 69 2957
+ 143 107
+ 2814 2959
+ 2814 1
= 2960 2961
* 107 6
= 1 2963
mulS 17 1
law 2965
refl 2915
law 2967
subst 2964 2915 2957 2966 2968
refl 2958
law 2970
subst 2962 2957 2915 2969 2971
+ 2954 1
+ 2814 2882
= 2973 2974
* 122 107
+ 2976 5
+ 2977 1
+ 2976 8
= 2978 2979
all 2980
spec 23 69 621
spec 2981 70 2982
spec 2975 17 2983
subst 2956 2958 2916 2972 2984
= 2951 985
refl 2949
law 2987
subst 2986 68 71 621 2988
subst 2952 2953 2916 2985 2989
mulS 17 8
law 2991
subst 2948 2949 2916 2990 2992
= 2944 2290
addS 5 1
law 2995
refl 2914
law 2997
subst 2994 1911 9 2996 2998
subst 2945 2946 2916 2993 2999
intro 3000
gen 3001
mp 2919 2943 3002
gen 3003
gen 3004
mp 75 2913 3005
intro 3006
* 171 5
= 2780 3008
imp 65 3009
all 3010
= 2786 48
ind 65
= 2793 1
* 0 5
= 1 3015
spec 49 1 621
refl 48
law 3018
subst 3016 48 0 3017 3019
subst 3014 0 48 3020 2798
mp 3012 3013 3021
= 2830 1
= 2827 1
+ 64 5
* 6 17
= 1 3026
spec 62 1 621
spec 61 5 3028
refl 3008
law 3030
subst 3027 3008 3025 3029 3031
= 2827 42
refl 2825
law 3034
subst 3033 59 64 621 3035
subst 3024 3025 3008 3032 3036
subst 3023 2825 3008 3037 2833
intro 3038
gen 3039
mp 3011 3022 3040
gen 3041
mp 67 3007 3042
intro 3043
* 6 171
+ 2780 171
= 3045 3046
imp 61 3047
all 3048
* 171 0
+ 2786 0
= 3050 3051
ind 61
* 6 0
= 3054 1
+ 2793 0
= 1 3056
add0 2786
law 3058
refl 3051
law 3060
subst 3057 3051 2786 3059 3061
subst 2792 2786 3051 3062 2801
mul0 171
law 3064
subst 3055 0 3051 3063 3065
mp 3052 3053 3066
* 154 6
= 3068 1
+ 58 6
+ 410 154
= 3071 1
+ 60 6
+ 69 5
+ 3074 154
= 3075 1
+ 60 5
s 3077
+ 3074 17
s 3079
= 3080 1
+ 2825 1
s 3082
+ 2827 5
s 3084
= 3085 1
+ 2825 171
+ 2827 6
= 3088 1913
refl 3087
law 3090
subst 3089 2825 2780 2836 3091
= 1 3088
addS 2825 1
law 3094
subst 3093 3087 3083 3095 3091
subst 3086 3087 3046 3092 3096
= 3080 171
+ 3074 1
+ 2841 5
= 3099 3100
+ 2814 5
+ 3102 1
+ 2961 5
= 3103 3104
all 3105
spec 29 59 621
spec 3106 1 3107
spec 3101 5 3108
refl 3078
law 3110
subst 3098 3077 3082 3109 3111
subst 3081 3083 3046 3097 3112
addS 60 5
law 3114
subst 3076 3078 3046 3113 3115
= 3071 1917
refl 3070
law 3118
subst 3117 58 60 621 3119
subst 3072 3073 3046 3116 3120
mulS 6 1
law 3122
subst 3069 3070 3046 3121 3123
intro 3124
gen 3125
mp 3049 3067 3126
gen 3127
mp 63 3044 3128
intro 3129
* 51 171
= 3131 171
imp 56 3132
all 3133
* 51 0
= 3135 0
ind 56
mul0 51
law 3138
mp 3136 3137 3139
* 51 6
= 3141 1
+ 55 51
+ 325 51
= 3144 1
+ 55 0
s 3146
+ 325 0
s 3148
= 3149 1
s 55
= 326 171
refl 3151
law 3153
subst 3152 55 1 621 3154
= 3149 171
add0 55
law 3157
refl 3147
law 3159
subst 3156 3146 55 3158 3160
subst 3150 3151 171 3155 3161
addS 55 0
law 3163
subst 3145 3147 171 3162 3164
mulS 51 1
law 3166
subst 3142 3143 171 3165 3167
intro 3168
gen 3169
mp 3134 3140 3170
mp 57 3130 3171
intro 3172
* 5 51
= 3174 1
+ 2786 1
+ 2793 5
= 3177 1
= 3177 13
refl 3176
law 3180
subst 3179 2786 0 2798 3181
subst 3178 2 1 2766 3182
mulS 1 0
law 3184
subst 3175 3176 1 3183 3185
gen 3186
mp 54 3173 3187
intro 3188
* 0 171
= 3190 0
imp 49 3191
all 3192
* 0 0
= 3194 0
ind 49
mul0 0
law 3197
mp 3195 3196 3198
* 0 6
= 3200 1
+ 48 0
+ 3015 0
= 3203 1
add0 48
law 3205
subst 3204 48 0 621 3206
mulS 0 1
law 3208
subst 3201 3202 0 3207 3209
intro 3210
gen 3211
mp 3193 3199 3212
mp 50 3189 3213
intro 3214
= 108 25
imp 3216 981
= 123 8
= 122 5
imp 3218 3219
all 3220
spec 40 17 621
spec 3221 5 3222
spec 3217 1 3223
= 130 1
= 2029 1
spec 14 5 1674
subst 3226 13 8 3227 621
subst 3225 42 8 3228 2072
mp 36 3224 3229
intro 3230
gen 3231
gen 3232
gen 3233
mp 47 3215 3234
intro 3235
+ 17 171
= 3237 1911
imp 3238 37
imp 38 3239
all 3240
= 1681 1679
imp 3242 99
ind 38
subst 2756 1679 1 1685 621
subst 806 1681 1 3245 1934
intro 3246
mp 3243 3244 3247
= 2024 9
inj 25 8
law 3250
+ 107 6
= 3252 1
subst 3253 1911 9 2996 621
= 1 3252
addS 17 1
law 3256
refl 3237
law 3258
subst 3255 3237 2024 3257 3259
subst 2027 3237 9 3254 3260
mp 3249 3251 3261
mp 36 621 3262
intro 3263
intro 3264
gen 3265
mp 3241 3248 3266
gen 3267
gen 3268
mp 41 3236 3269
intro 3270
+ 107 18
= 3272 1
+ 2871 5
= 3274 1
+ 2564 1
+ 17 107
+ 3277 1
+ 17 108
= 3278 3279
spec 2542 17 2543
spec 3280 1 3281
= 3274 13
spec 2040 5 2041
refl 19
law 3285
subst 3283 18 2564 3284 3286
subst 3275 3276 31 3282 3287
= 1 3274
+ 2871 1
+ 107 25
= 3290 3291
= 2680 2585
all 3293
spec 23 17 621
spec 3294 5 3295
spec 3292 1 3296
subst 3289 19 20 3297 3286
subst 3273 19 31 3288 3298
gen 3299
gen 3300
gen 3301
mp 35 3271 3302
intro 3303
+ 17 13
+ 130 17
= 1 3306
spec 3294 1 3295
spec 2541 5 3308
refl 26
law 3310
subst 3307 26 3305 3309 3311
= 3272 108
refl 20
law 3314
subst 3313 8 13 1945 3315
subst 3273 3305 26 3312 3316
subst 3275 20 26 3317 3297
gen 3318
gen 3319
gen 3320
mp 30 3304 3321
intro 3322
+ 18 171
+ 17 1911
= 3324 3325
imp 21 3326
all 3327
+ 8 0
+ 5 1679
= 3329 3330
ind 21
+ 18 0
= 3333 1
= 18 25
= 1 1681
refl 1679
law 3337
subst 3336 1679 1 1685 3338
refl 8
law 3340
subst 3335 1 1679 3339 3341
add0 8
law 3343
subst 3334 8 3330 3342 3344
mp 3331 3332 3345
+ 2871 6
= 3347 1
s 19
s 3274
= 3350 1
s 20
s 3272
= 3353 1
+ 17 9
+ 107 578
= 3356 108
= 1 1925
subst 3358 1911 9 2996 1993
refl 3355
law 3360
subst 3357 9 1911 3359 3361
= 1 3356
addS 17 8
law 3364
subst 3363 3355 3352 3365 3361
subst 3354 3355 3325 3362 3366
= 3350 171
refl 3349
law 3369
subst 3368 19 20 621 3370
subst 3351 3352 3325 3367 3371
addS 18 1
law 3373
subst 3348 3349 3325 3372 3374
intro 3375
gen 3376
mp 3328 3346 3377
gen 3378
gen 3379
mp 24 3323 3380
intro 3381
+ 171 5
= 1911 3383
imp 14 3384
all 3385
= 1679 2
ind 14
+ 0 5
= 1 3389
refl 2
law 3391
subst 3390 2 1 2766 3392
subst 2754 1 2 3393 1685
mp 3387 3388 3394
= 578 1
s 13
+ 6 17
= 1 3398
spec 11 1 621
spec 10 5 3400
refl 3383
law 3402
subst 3399 3383 3397 3401 3403
= 578 171
refl 9
law 3406
subst 3405 8 13 621 3407
subst 3396 3397 3383 3404 3408
subst 1926 9 3383 3409 2996
intro 3410
gen 3411
mp 3386 3395 3412
gen 3413
mp 16 3382 3414
intro 3415
+ 6 171
s 1911
= 3417 3418
imp 10 3419
all 3420
+ 171 0
= 3422 1680
ind 10
+ 6 0
= 3425 1
subst 1875 1 1679 3339 1900
add0 171
law 3428
subst 3426 171 1680 3427 3429
mp 3423 3424 3430
+ 154 6
= 3432 1
s 7
s 1927
= 3435 1
s 9
s 578
= 3438 171
refl 3437
law 3440
subst 3439 9 1911 3359 3441
= 3435 171
refl 3434
law 3444
subst 3443 7 9 621 3445
subst 3436 3437 3418 3442 3446
addS 6 1
law 3448
subst 3433 3434 3418 3447 3449
intro 3450
gen 3451
mp 3421 3431 3452
gen 3453
mp 12 3416 3454
intro 3455
+ 0 171
= 3457 171
imp 3 3458
all 3459
+ 0 0
= 3461 0
ind 3
add0 0
law 3464
mp 3462 3463 3465
+ 0 6
= 3467 1
s 2
s 3389
= 3470 171
refl 3469
law 3472
subst 3471 2 1 621 3473
addS 0 1
law 3475
subst 3468 3469 171 3474 3476
intro 3477
gen 3478
mp 3460 3466 3479
mp 4 3456 3480"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = 0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n6) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n6 + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n6 + n11) = n2) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n8 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = 0)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) ∧ ((((∃ n11 : Nat, (((Nat.succ n2) + n11) = n6)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n6 + n11) = n2)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n6 + n11) = n2) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (n8 = (n9 * n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (n3 = 0)))))) :=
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
