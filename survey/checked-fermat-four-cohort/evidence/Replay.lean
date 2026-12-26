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
z
= 0 1
bot
imp 2 3
v n1
= 5 1
imp 6 3
* 0 0
* 8 8
* 5 5
* 10 10
+ 9 11
v n0
* 13 13
= 12 14
imp 15 3
imp 7 16
imp 4 17
all 18
all 19
all 20
* 14 14
= 12 22
imp 23 3
imp 7 24
imp 4 25
all 26
all 27
all 28
imp 29 3
imp 21 30
imp 31 3"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 188 123
all 246
all 247
+ 51 1
= 249 17
imp 250 89
all 251
imp 252 89
= 249 5
imp 254 89
all 255
imp 256 89
= 249 69
imp 258 89
all 259
imp 260 89
imp 257 261
imp 253 262
all 263
all 264
* 1 1
= 266 0
imp 267 89
imp 207 268
all 269
imp 267 206
all 271
* 5 5
+ 273 266
* 0 0
= 274 275
= 5 0
imp 277 207
imp 278 89
imp 276 279
all 280
all 281
= 17 0
imp 283 89
* 17 17
* 285 285
* 273 273
+ 286 287
= 288 266
imp 289 207
imp 284 290
all 291
all 292
all 293
s 51
+ 295 1
= 296 5
imp 297 89
all 298
imp 299 89
= 59 17
imp 301 89
all 302
imp 303 89
= 1 51
imp 305 89
= 1 5
imp 306 307
imp 304 308
all 309
imp 310 89
imp 300 311
imp 312 89
imp 313 89
imp 307 89
imp 315 89
imp 306 316
imp 317 89
imp 318 89
imp 304 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 314 324
imp 300 325
all 326
= 48 5
imp 328 89
all 329
imp 330 89
imp 331 206
all 332
= 70 5
imp 334 89
all 335
imp 336 89
imp 277 89
imp 207 338
imp 337 339
all 340
all 341
= 25 69
imp 343 89
all 344
imp 345 89
imp 257 346
all 347
all 348
imp 207 123
imp 337 350
all 351
all 352
= 7 17
imp 354 89
all 355
imp 356 89
imp 357 89
imp 300 358
imp 359 89
imp 360 89
imp 304 361
imp 362 89
imp 363 89
all 364
imp 365 89
imp 314 366
imp 300 367
all 368
* 127 1
= 370 17
imp 371 89
all 372
imp 373 89
= 370 5
imp 375 89
all 376
imp 377 89
imp 337 378
imp 374 379
all 380
all 381
all 382
+ 275 1
= 384 0
imp 385 89
all 386
imp 387 89
* 51 51
= 249 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 388 394
imp 395 89
imp 215 357
all 397
all 398
imp 201 89
imp 400 219
all 401
all 402
s 273
+ 404 1
* 6 6
= 405 406
imp 407 89
all 408
imp 409 89
all 410
+ 273 1
= 412 273
imp 413 89
all 414
imp 415 89
imp 410 89
imp 416 417
imp 418 89
all 419
= 412 17
imp 421 89
all 422
imp 423 89
= 184 406
imp 425 89
all 426
imp 427 89
imp 428 89
imp 424 429
imp 430 89
s 127
= 412 432
imp 433 89
all 434
imp 435 89
s 432
+ 437 1
= 438 406
imp 439 89
all 440
imp 441 89
imp 442 89
imp 436 443
imp 444 89
imp 445 89
all 446
imp 447 89
imp 431 448
all 449
all 450
imp 431 89
all 452
imp 453 89
all 454
= 5 51
imp 456 89
imp 202 314
imp 457 458
imp 337 459
all 460
all 461
= 296 17
imp 463 89
all 464
imp 465 89
imp 201 314
imp 466 467
imp 337 468
all 469
all 470
s 142
+ 472 1
= 473 127
imp 474 89
all 475
imp 476 89
s 161
+ 478 1
= 479 163
imp 480 89
all 481
imp 482 89
imp 123 483
imp 253 484
imp 477 485
all 486
all 487
all 488
all 489
= 7 273
imp 491 89
all 492
imp 493 89
imp 300 494
all 495
imp 431 357
imp 466 497
all 498
all 499
all 497
imp 300 501
all 502
+ 285 1
= 504 127
imp 505 89
all 506
imp 507 89
= 412 127
imp 509 89
all 510
imp 511 89
+ 432 1
= 513 406
imp 514 89
all 515
imp 516 89
imp 517 89
imp 512 518
imp 519 89
imp 520 123
imp 508 521
all 522
all 523
all 524
all 521
imp 304 89
imp 526 527
imp 300 528
all 529
imp 530 89
imp 300 531
imp 532 89
imp 313 533
imp 533 313
imp 535 89
imp 534 536
imp 537 89
all 538
= 59 127
imp 540 89
all 541
imp 542 89
imp 543 89
imp 219 544
imp 300 545
all 546
= 1 17
imp 306 548
imp 543 549
all 550
imp 551 89
imp 466 552
imp 553 89
imp 547 554
imp 428 555
imp 466 556
all 557
all 558
= 296 295
imp 560 89
all 561
imp 562 89
= 59 295
imp 564 89
all 565
imp 566 89
= 1 295
imp 306 568
imp 567 569
all 570
imp 571 89
imp 563 572
imp 573 89
imp 313 527
imp 575 89
imp 576 89
all 577
imp 578 89
imp 306 579
all 580
imp 543 527
imp 313 582
all 583
imp 304 305
imp 543 585
all 586
imp 584 587
all 588
all 589
imp 587 89
imp 582 89
imp 592 89
imp 313 593
imp 594 89
imp 595 89
all 596
imp 597 89
imp 591 598
imp 598 591
imp 600 89
imp 599 601
imp 602 89
all 603
all 604
= 370 69
imp 606 89
all 607
imp 608 89
imp 374 609
all 610
all 611
all 612
imp 231 89
all 614
imp 615 89
imp 616 206
all 617
imp 304 304
imp 102 619
all 620
imp 621 89
imp 92 622
imp 623 89
imp 624 89
imp 102 625
imp 626 89
all 627
imp 257 212
all 629
= 249 6
imp 631 89
all 632
imp 633 89
all 634
= 7 432
imp 636 89
all 637
imp 638 89
* 432 1
+ 640 5
= 641 17
imp 642 89
all 643
imp 644 89
imp 645 89
imp 639 646
imp 647 89
imp 648 89
all 649
imp 650 89
all 651
all 652
= 7 127
imp 654 89
all 655
imp 656 89
+ 69 1
= 658 127
imp 659 89
imp 657 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 665 89
all 666
imp 667 89
imp 257 668
all 669
all 670
= 1 127
imp 283 672
= 249 127
imp 674 89
all 675
imp 676 89
+ 370 5
= 678 142
imp 679 89
all 680
imp 681 89
imp 682 89
imp 657 683
imp 684 89
imp 677 685
imp 686 89
imp 673 687
imp 688 89
imp 662 689
all 690
all 691
all 692
all 693
imp 277 548
+ 70 5
= 696 127
imp 697 89
all 698
imp 699 89
imp 700 89
imp 357 701
imp 702 89
imp 253 703
imp 704 89
imp 695 705
imp 706 89
imp 707 89
all 708
imp 709 89
all 710
all 711
= 59 142
imp 713 89
all 714
imp 715 89
imp 543 304
imp 716 717
all 718
imp 719 89
imp 304 720
imp 721 89
imp 722 89
imp 543 723
imp 724 89
imp 716 304
imp 543 726
all 727
imp 728 89
imp 543 729
imp 730 89
imp 731 89
imp 304 732
imp 733 89
imp 725 734
all 735
all 736
all 737
= 370 18
imp 739 89
all 740
imp 741 89
imp 742 378
imp 374 743
all 744
all 745
all 746
imp 742 374
imp 378 748
all 749
all 750
all 751
+ 17 163
+ 0 370
= 753 754
imp 755 89
all 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 337
all 762
all 763
v n5
* 765 5
+ 142 766
* 765 1
+ 127 768
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
all 774
imp 775 89
+ 127 766
+ 17 768
= 777 778
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
= 767 778
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
imp 785 792
imp 776 793
all 794
all 795
all 796
all 797
* 142 5
+ 127 799
* 142 1
+ 17 801
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
+ 17 799
+ 127 801
= 810 811
imp 812 89
all 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 809 818
all 819
all 820
all 821
= 801 127
imp 823 89
all 824
imp 825 89
imp 809 785
imp 826 827
all 828
all 829
all 830
all 831
imp 337 761
all 833
all 834
= 59 765
imp 836 89
all 837
imp 838 89
imp 839 304
imp 716 840
all 841
imp 842 89
imp 716 843
imp 844 89
imp 845 89
imp 543 846
imp 847 89
imp 543 840
all 849
imp 850 89
imp 716 851
imp 852 89
imp 853 89
imp 304 854
imp 855 89
imp 848 856
imp 776 857
all 858
all 859
all 860
all 861
imp 283 277
= 7 142
imp 864 89
all 865
imp 866 89
* 127 17
+ 868 1
= 869 142
imp 870 89
imp 867 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 677 876
imp 877 89
imp 863 878
imp 879 89
imp 662 880
all 881
all 882
all 883
all 884
imp 277 206
imp 253 665
imp 887 89
imp 886 888
imp 889 89
imp 890 89
all 891
imp 892 89
all 893
all 894
s 765
= 473 896
imp 897 89
all 898
imp 899 89
* 472 5
+ 901 127
= 902 765
* 472 1
+ 904 17
= 905 765
imp 906 219
imp 903 907
imp 900 908
all 909
all 910
all 911
all 912
all 913
all 914
= 513 765
imp 916 89
all 917
imp 918 89
* 142 127
+ 920 17
= 921 765
imp 922 89
imp 919 923
imp 924 89
= 7 765
imp 926 89
all 927
imp 928 89
+ 799 1
= 930 765
imp 931 89
imp 929 932
imp 933 89
= 127 5
= 17 1
imp 936 89
imp 935 937
imp 938 89
imp 934 939
imp 925 940
all 941
all 942
all 943
all 944
all 945
all 946
imp 689 662
imp 880 948
imp 677 949
all 950
all 951
all 952
all 953
imp 689 659
imp 880 955
all 956
all 957
all 958
all 959
+ 142 370
= 753 961
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 707 968
all 969
all 970
all 971
= 127 0
= 5 17
imp 973 974
= 249 142
imp 976 89
all 977
imp 978 89
= 184 142
imp 980 89
all 981
imp 982 89
+ 801 17
= 984 127
imp 985 89
all 986
imp 987 89
imp 988 89
imp 983 989
imp 990 89
imp 979 991
imp 992 89
imp 975 993
imp 994 89
imp 839 726
all 996
imp 997 89
imp 543 998
imp 999 89
imp 1000 89
imp 716 1001
imp 1002 89
imp 856 1003
imp 995 1004
all 1005
all 1006
all 1007
all 1008
= 25 127
imp 1010 89
all 1011
imp 1012 89
imp 725 89
all 1014
imp 1015 89
imp 1013 1016
all 1017
all 1018
all 1019
all 1016
all 1021
* 868 1
= 1023 163
imp 1024 89
all 1025
imp 1026 89
imp 337 1027
all 1028
all 1029
all 1030
imp 1027 337
imp 284 1032
all 1033
all 1034
all 1035
= 370 765
imp 1037 89
all 1038
imp 1039 89
= 370 142
imp 1041 89
all 1042
imp 1043 89
v n6
= 59 1045
imp 1046 89
all 1047
imp 1048 89
imp 839 716
imp 1049 1050
all 1051
imp 1052 89
imp 1044 1053
imp 1054 89
imp 1055 89
imp 1040 1056
imp 1057 89
* 17 765
= 59 1059
imp 1060 89
all 1061
imp 1062 89
* 17 142
= 59 1064
imp 1065 89
all 1066
imp 1067 89
* 17 127
= 59 1069
imp 1070 89
all 1071
imp 1072 89
imp 1068 1073
imp 1063 1074
imp 1058 1075
all 1076
all 1077
all 1078
all 1079
all 1080
imp 119 337
all 1082
all 1083
= 55 17
imp 1085 89
all 1086
imp 1087 89
= 59 51
imp 1089 89
all 1090
imp 1091 89
imp 304 1092
imp 543 1093
all 1094
imp 1095 89
imp 97 1096
imp 1097 89
imp 1098 89
imp 1088 1099
imp 1100 89
imp 587 1101
all 1102
all 1103
imp 543 305
imp 304 1105
all 1106
= 59 868
imp 1108 89
all 1109
imp 1110 89
imp 1111 543
imp 543 1111
imp 1113 89
imp 1112 1114
imp 1115 89
imp 1107 1116
all 1117
all 1118
all 1119
imp 716 305
imp 304 1121
all 1122
imp 1111 304
imp 304 1111
imp 1125 89
imp 1124 1126
imp 1127 89
imp 1123 1128
all 1129
all 1130
all 1131
* 285 1
= 1133 273
imp 1134 89
all 1135
imp 1136 89
imp 1137 337
all 1138
all 1139
imp 378 742
imp 374 1141
all 1142
all 1143
all 1144
imp 337 1137
all 1146
all 1147
imp 313 207
all 1149
imp 313 300
all 1151
imp 716 1105
all 1153
imp 1154 89
imp 867 89
imp 289 1156
imp 1157 89
imp 1158 89
imp 338 1159
imp 1160 89
imp 1161 89
imp 284 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1155 1173
imp 289 1174
imp 338 1175
imp 284 1176
all 1177
all 1178
all 1179
= 7 295
imp 1181 89
all 1182
imp 1183 89
imp 207 305
imp 1184 1185
all 1186
+ 17 142
+ 1188 766
+ 17 127
+ 1190 768
= 1189 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 776
all 1199
all 1200
all 1201
all 1202
imp 776 1198
all 1204
all 1205
all 1206
all 1207
+ 127 17
+ 1209 801
= 800 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 378
imp 378 1217
imp 1219 89
imp 1218 1220
imp 1221 89
all 1222
all 1223
all 1224
+ 1190 1
= 1226 5
imp 1227 89
all 1228
imp 1229 89
imp 201 1230
imp 809 1231
all 1232
all 1233
all 1234
+ 5 127
= 184 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 123
imp 809 1241
all 1242
all 1243
all 1244
= 184 127
imp 1246 89
all 1247
imp 1248 89
imp 657 119
imp 1249 1250
imp 809 1251
all 1252
all 1253
all 1254
= 295 0
= 51 1
imp 1256 1257
= 249 295
imp 1259 89
all 1260
imp 1261 89
* 295 1
+ 1263 51
= 1264 5
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 563 1269
imp 1270 89
imp 1262 1271
imp 1272 89
imp 1258 1273
imp 1274 89
s 295
s 1276
* 1277 5
+ 285 1278
* 1277 1
+ 51 1280
= 1279 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1275 1288
all 1289
= 0 1
imp 1256 1291
+ 1263 0
= 1293 5
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1262 1298
imp 1299 89
imp 1262 1300
imp 1301 89
imp 1292 1302
imp 1303 89
+ 0 1280
= 1279 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1304 1312
all 1313
+ 295 1280
= 1279 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
+ 148 766
+ 1209 768
= 1325 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 776 1333
all 1334
all 1335
all 1336
all 1337
* 1045 5
+ 765 1339
* 1045 1
+ 142 1341
= 1340 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
+ 127 1339
+ 17 1341
= 1350 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
+ 765 127
+ 1359 1339
+ 148 1341
= 1360 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1358 1368
imp 1349 1369
all 1370
all 1371
all 1372
all 1373
all 1374
* 142 142
* 127 127
+ 1376 1377
= 1378 285
imp 839 305
imp 1049 1380
all 1381
= 5 142
imp 1256 1383
= 184 295
imp 1385 89
all 1386
imp 1387 89
+ 1263 17
= 1389 765
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1388 1394
imp 1395 89
imp 1262 1396
imp 1397 89
imp 1384 1398
imp 1399 89
imp 1256 672
+ 1263 5
= 1402 142
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1184 1407
imp 1408 89
imp 1262 1409
imp 1410 89
imp 1401 1411
imp 1412 89
imp 277 306
imp 1414 89
imp 1415 89
imp 456 207
imp 1417 89
imp 1416 1418
imp 1413 1419
imp 1400 1420
imp 1382 1421
imp 1379 1422
all 1423
all 1424
all 1425
all 1426
all 1427
= 59 1377
imp 1429 89
all 1430
imp 1431 89
= 59 285
imp 1433 89
all 1434
imp 1435 89
imp 1436 305
imp 1432 1437
all 1438
imp 587 1439
all 1440
all 1441
+ 161 766
+ 868 768
= 1443 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 776 1451
all 1452
all 1453
all 1454
all 1455
+ 1064 766
+ 1069 768
= 1457 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 776 1465
all 1466
all 1467
all 1468
all 1469
* 765 127
+ 1471 1339
+ 161 1341
= 1472 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1358 1480
imp 1349 1481
all 1482
all 1483
all 1484
all 1485
all 1486
imp 1256 307
= 1402 17
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1184 1493
imp 1494 89
imp 1262 1495
imp 1496 89
imp 1488 1497
imp 1498 89
* 295 5
+ 1377 1500
+ 17 1263
= 1501 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1499 1509
all 1510
all 1511
= 1 273
imp 1256 1513
= 1402 285
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1184 1519
imp 1520 89
imp 1262 1521
imp 1522 89
imp 1514 1523
imp 1524 89
imp 1499 1525
all 1526
all 1527
+ 1377 285
= 1529 273
= 0 127
imp 1256 1531
= 1293 142
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1262 1537
imp 1538 89
imp 1262 1539
imp 1540 89
imp 1532 1541
imp 1542 89
= 51 17
imp 1256 1544
= 1264 127
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 563 1550
imp 1551 89
imp 1262 1552
imp 1553 89
imp 1545 1554
imp 1555 89
imp 1499 305
imp 1556 1557
imp 1543 1558
imp 1530 1559
all 1560
all 1561
all 1562
all 1563
+ 285 273
= 1565 266
imp 1154 587
imp 1566 1567
all 1568
all 1569
all 1570
s 148
+ 1572 1
= 1573 150
imp 1574 89
all 1575
imp 1576 89
imp 123 1577
imp 477 1578
all 1579
all 1580
all 1581
all 1582
imp 716 585
all 1584
imp 587 1585
imp 374 1586
all 1587
all 1588
all 1589
= 69 266
= 142 273
= 127 266
imp 1593 89
imp 1592 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1591 1602
imp 1154 1603
all 1604
all 1605
all 1606
* 183 183
= 513 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 508 1613
imp 1614 89
imp 520 119
imp 1615 1616
all 1617
all 1618
all 1619
= 0 17
imp 1256 1621
= 1293 127
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1262 1627
imp 1628 89
imp 1262 1629
imp 1630 89
imp 1622 1631
imp 1632 89
= 51 5
imp 1256 1634
= 1264 17
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 563 1640
imp 1641 89
imp 1262 1642
imp 1643 89
imp 1635 1644
imp 1645 89
* 295 59
= 142 1647
+ 127 266
= 1649 273
= 17 274
imp 1651 591
imp 1652 89
imp 1653 89
imp 1650 1654
imp 1655 89
imp 1656 89
imp 1648 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1646 1665
imp 1633 1666
imp 1154 1667
imp 1566 1668
all 1669
all 1670
all 1671
+ 273 285
= 1673 266
imp 1566 1674
all 1675
all 1676
all 1677
imp 1107 1154
imp 1566 1679
all 1680
all 1681
all 1682
imp 1111 305
imp 716 1684
all 1685
imp 587 1686
imp 1651 1687
all 1688
all 1689
all 1690
= 0 5
imp 1256 1692
= 1293 17
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1262 1698
imp 1699 89
imp 1262 1700
imp 1701 89
imp 1693 1702
imp 1703 89
imp 1704 1173
imp 1556 1705
imp 1154 1706
imp 289 1707
imp 338 1708
imp 284 1709
all 1710
all 1711
all 1712
imp 1154 1173
imp 289 1714
imp 338 1715
imp 284 1716
all 1717
all 1718
all 1719
imp 289 1173
imp 338 1721
imp 284 1722
all 1723
all 1724
all 1725
* 266 266
+ 287 1727
= 1728 285
imp 1729 89
imp 207 1730
imp 338 1731
all 1732
all 1733
all 1734
imp 289 89
imp 338 1736
imp 284 1737
all 1738
all 1739
all 1740
= 288 1727
imp 1742 89
imp 338 1743
imp 284 1744
all 1745
all 1746
all 1747
hyp
mp 1741 1749 1749
mp 1748 1750 1749
intro 1751
intro 1752
imp 973 89
* 1377 1377
+ 1755 286
= 1756 266
imp 1757 89
imp 284 1758
imp 1754 1759
= 142 0
imp 1761 89
* 1376 1376
+ 1763 287
= 1764 266
imp 1765 89
imp 338 1766
imp 1762 1767
all 1768
spec 1740 17 1749
spec 1769 5 1770
spec 1760 266 1771
mp 284 1772 1749
mp 338 1773 1749
mp 1742 1774 1749
intro 1775
intro 1776
intro 1777
gen 1778
gen 1779
gen 1780
mp 1748 1753 1781
intro 1782
+ 1755 1727
= 1784 273
imp 1785 89
imp 207 1786
imp 1754 1787
spec 1734 1 1749
spec 1733 17 1789
spec 1788 5 1790
mp 284 1791 1749
mp 338 1792 1749
mp 289 1793 1749
intro 1794
intro 1795
intro 1796
gen 1797
gen 1798
gen 1799
mp 1741 1783 1800
intro 1801
imp 357 1734
all 1803
all 1804
= 7 6
imp 1806 89
all 1807
imp 1808 89
= 7 183
imp 1810 89
all 1811
imp 1812 89
imp 1813 1734
spec 1804 208 1749
spec 1814 1 1815
spec 107 208 1749
mp 1809 1816 1817
gen 1818
intro 1819
all 1814
imp 1804 1821
all 1822
= 7 0
imp 1824 89
all 1825
imp 1826 89
imp 1827 1734
all 1828
ind 1804
spec 196 1 1749
= 184 0
imp 1832 89
all 1833
imp 1834 89
imp 112 201
imp 1835 1836
= 513 17
imp 1838 89
all 1839
imp 1840 89
= 513 5
imp 1842 89
all 1843
imp 1844 89
imp 123 1845
imp 1841 1846
all 1847
spec 140 208 1749
spec 1848 0 1849
spec 1837 1 1850
mp 1827 1851 1749
spec 112 1 1749
mp 112 1852 1853
mp 195 1831 1854
intro 1855
dne 1856
intro 1857
gen 1858
mp 1829 1830 1859
= 7 1045
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 289 1865
imp 1866 89
imp 1867 89
imp 338 1868
imp 1869 89
imp 1870 89
imp 284 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
+ 1755 287
= 1882 266
imp 1883 1173
imp 338 1884
imp 1754 1885
all 1886
spec 1725 5 1749
spec 1887 1 1888
spec 1723 17 1889
mp 338 1890 1749
mp 207 1891 1749
mp 1729 1892 1749
v n7
= 7 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 1734
spec 1899 1 1749
mp 1864 1900 1749
spec 1733 17 1901
spec 1788 5 1902
mp 284 1903 1749
mp 338 1904 1749
mp 289 1905 1749
intro 1906
mp 1864 1749 1749
intro 1908
intro 1909
mp 1866 1749 1910
intro 1911
dne 1912
mp 1864 1907 1913
intro 1914
mp 289 1749 1749
intro 1916
intro 1917
mp 1866 1749 1918
intro 1919
dne 1920
mp 289 1915 1921
intro 1922
mp 1867 1749 1749
intro 1924
intro 1925
mp 1869 1749 1926
intro 1927
dne 1928
mp 1867 1923 1929
intro 1930
mp 338 1749 1749
intro 1932
intro 1933
mp 1869 1749 1934
intro 1935
dne 1936
mp 338 1931 1937
intro 1938
mp 1870 1749 1749
intro 1940
intro 1941
mp 1872 1749 1942
intro 1943
dne 1944
mp 1870 1939 1945
intro 1946
mp 284 1749 1749
intro 1948
intro 1949
mp 1872 1749 1950
intro 1951
dne 1952
mp 284 1947 1953
intro 1954
mp 1873 1955 1749
mp 89 1749 1956
intro 1957
gen 1958
mp 1875 1749 1959
intro 1960
dne 1961
mp 89 1749 1962
intro 1963
gen 1964
mp 1878 1749 1965
intro 1966
dne 1967
mp 89 1749 1968
intro 1969
gen 1970
mp 1881 1893 1971
intro 1972
dne 1973
intro 1974
intro 1975
intro 1976
gen 1977
gen 1978
intro 1979
imp 867 1734
spec 1981 1 1749
imp 136 201
imp 1249 1983
spec 1848 5 1849
spec 1984 17 1985
mp 357 1986 1749
= 184 432
imp 1988 89
all 1989
imp 1990 89
= 513 6
imp 1992 89
all 1993
imp 1994 89
imp 1995 136
spec 247 5 1749
spec 1996 17 1997
mp 1991 1998 1749
mp 1013 1987 1999
mp 657 1982 2000
intro 2001
gen 2002
mp 1804 1980 2003
intro 2004
gen 2005
intro 2006
gen 2007
mp 1823 1860 2008
mp 1805 1820 2009
mp 1735 1802 2010
intro 2011
imp 839 1121
all 2013
imp 2014 89
imp 2015 1173
imp 1757 2016
imp 284 2017
imp 1754 2018
imp 1049 1105
all 2020
imp 2021 89
imp 2022 1173
imp 1765 2023
imp 338 2024
imp 1762 2025
all 2026
spec 1179 17 1749
spec 2027 5 2028
spec 2019 1 2029
mp 284 2030 1749
mp 338 2031 1749
mp 289 2032 1749
mp 1155 2033 1749
mp 1173 1749 2034
intro 2035
imp 2014 1173
imp 1757 2037
imp 284 2038
imp 1754 2039
imp 2021 1173
imp 1765 2041
imp 338 2042
imp 1762 2043
all 2044
spec 1719 17 1749
spec 2045 5 2046
spec 2040 1 2047
mp 284 2048 1749
mp 338 2049 1749
mp 289 2050 1749
mp 1154 2051 1749
mp 1173 1749 2052
intro 2053
mp 1155 2036 2054
intro 2055
dne 2056
intro 2057
intro 2058
intro 2059
gen 2060
gen 2061
gen 2062
mp 1726 2012 2063
intro 2064
imp 1413 89
all 2066
= 1 142
imp 277 2068
= 696 765
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 357 2074
imp 2075 89
imp 253 2076
imp 2077 89
imp 2069 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
spec 711 17 1749
spec 2083 295 2084
imp 929 89
imp 289 2086
imp 2087 89
imp 2088 89
imp 338 2089
imp 2090 89
imp 2091 89
imp 284 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 1881 89
= 51 142
imp 1256 2105
= 1264 765
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 563 2111
imp 2112 89
imp 1262 2113
imp 2114 89
imp 2106 2115
imp 2116 89
+ 1763 1755
= 2118 285
= 765 0
imp 2120 89
* 765 765
* 2122 2122
+ 2123 1763
= 2124 266
= 59 1894
imp 2126 89
all 2127
imp 2128 89
imp 1049 305
imp 2129 2130
all 2131
= 51 765
imp 1256 2133
= 1264 1045
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 563 2139
imp 2140 89
imp 1262 2141
imp 2142 89
imp 2134 2143
imp 2144 89
= 0 142
imp 1256 2146
= 1293 765
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 1262 2152
imp 2153 89
imp 1262 2154
imp 2155 89
imp 2147 2156
imp 2157 89
imp 2158 1173
imp 2145 2159
imp 2132 2160
imp 2125 2161
imp 1762 2162
imp 2121 2163
= 1045 0
imp 2165 89
* 1045 1045
* 2167 2167
+ 2168 287
= 2169 266
v n8
= 59 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 1105
all 2176
= 51 1045
imp 1256 2178
= 1264 1894
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 563 2184
imp 2185 89
imp 1262 2186
imp 2187 89
imp 2179 2188
imp 2189 89
imp 2190 1705
imp 2177 2191
imp 2170 2192
imp 338 2193
imp 2166 2194
all 2195
spec 1712 142 1749
spec 2196 127 2197
spec 2164 17 2198
mp 1762 2199 1749
mp 1754 2200 1749
mp 2119 2201 1749
mp 1382 2202 1749
mp 2117 2203 1749
mp 1543 2204 1749
intro 2205
imp 1256 2068
= 1402 765
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 1184 2212
imp 2213 89
imp 1262 2214
imp 2215 89
imp 2207 2216
imp 2217 89
subst 2218 1 0 1749 1749
mp 1543 2206 2219
intro 2220
= 1 765
imp 1256 2222
= 1402 1045
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 1184 2228
imp 2229 89
imp 1262 2230
imp 2231 89
imp 2223 2232
imp 2233 89
subst 2234 5 51 1749 1749
mp 2117 2221 2235
intro 2236
mp 206 1749 1749
intro 2238
intro 2239
mp 1417 1749 2240
intro 2241
dne 2242
mp 206 2237 2243
intro 2244
mp 456 1749 1749
intro 2246
intro 2247
mp 1417 1749 2248
intro 2249
dne 2250
mp 456 2245 2251
intro 2252
mp 1418 2253 1749
intro 2254
mp 1416 1749 1749
mp 1418 2255 2256
mp 2104 1749 2257
intro 2258
= 51 127
imp 1256 2260
= 1264 142
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 563 2266
imp 2267 89
imp 1262 2268
imp 2269 89
imp 2261 2270
imp 2271 89
imp 839 2130
all 2273
+ 1755 1763
= 2275 285
+ 1763 2123
= 2277 266
imp 2129 305
imp 1049 2279
all 2280
= 0 765
imp 1256 2282
= 1293 1045
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 1262 2288
imp 2289 89
imp 1262 2290
imp 2291 89
imp 2283 2292
imp 2293 89
imp 2294 1173
imp 2117 2295
imp 2281 2296
imp 2278 2297
imp 2121 2298
imp 1762 2299
+ 2123 287
= 2301 266
imp 2129 1105
all 2303
imp 2145 1705
imp 2304 2305
imp 2302 2306
imp 338 2307
imp 2121 2308
all 2309
spec 1712 127 1749
spec 2310 142 2311
spec 2300 17 2312
mp 1754 2313 1749
mp 1762 2314 1749
imp 2125 2278
+ 2168 273
= 2317 266
+ 273 2168
= 2319 266
imp 2318 2320
all 2321
spec 1677 1376 1749
spec 2322 1377 2323
spec 2316 17 2324
mp 2119 2325 1749
mp 2276 2315 2326
spec 2131 1 1749
mp 1049 2328 1749
mp 839 2329 1749
intro 2330
intro 2331
gen 2332
mp 2274 2327 2333
mp 2272 2334 1749
mp 2158 2335 1749
intro 2336
subst 2218 1 51 1749 1749
mp 2272 2337 2338
intro 2339
subst 2234 5 0 1749 1749
mp 2158 2340 2341
intro 2342
mp 305 1749 1749
intro 2344
intro 2345
mp 1414 1749 2346
intro 2347
dne 2348
mp 305 2343 2349
intro 2350
mp 277 1749 1749
intro 2352
intro 2353
mp 1414 1749 2354
intro 2355
dne 2356
mp 277 2351 2357
intro 2358
mp 1415 2359 1749
mp 2104 1749 2360
intro 2361
mp 1416 2259 2362
intro 2363
dne 2364
intro 2365
= 1 1377
imp 1256 2367
= 1402 1376
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 1184 2373
imp 2374 89
imp 1262 2375
imp 2376 89
imp 2368 2377
imp 2378 89
= 5 1376
imp 1256 2380
= 1389 2122
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 1388 2386
imp 2387 89
imp 1262 2388
imp 2389 89
imp 2381 2390
imp 2391 89
= 59 2167
imp 2393 89
all 2394
imp 2395 89
= 59 2122
imp 2397 89
all 2398
imp 2399 89
imp 2400 305
imp 2396 2401
all 2402
= 2124 1377
* 1894 1894
= 59 2405
imp 2406 89
all 2407
imp 2408 89
imp 2396 305
imp 2409 2410
all 2411
= 17 2122
imp 1256 2413
= 513 295
imp 2415 89
all 2416
imp 2417 89
+ 1263 127
= 2419 2167
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2418 2424
imp 2425 89
imp 1262 2426
imp 2427 89
imp 2414 2428
imp 2429 89
= 1 1376
imp 1256 2431
= 1402 2122
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 1184 2437
imp 2438 89
imp 1262 2439
imp 2440 89
imp 2432 2441
imp 2442 89
imp 283 306
imp 2444 89
imp 2445 89
= 17 51
imp 2447 207
imp 2448 89
imp 2446 2449
imp 2443 2450
imp 2430 2451
imp 2412 2452
imp 2404 2453
+ 2168 2123
= 2455 1376
* 2171 2171
= 59 2457
imp 2458 89
all 2459
imp 2460 89
imp 2409 305
imp 2461 2462
all 2463
= 5 2167
imp 1256 2465
= 1389 2405
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 1388 2471
imp 2472 89
imp 1262 2473
imp 2474 89
imp 2466 2475
imp 2476 89
= 1 2122
imp 1256 2478
= 1402 2167
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 1184 2484
imp 2485 89
imp 1262 2486
imp 2487 89
imp 2479 2488
imp 2489 89
imp 2490 1419
imp 2477 2491
imp 2464 2492
imp 2456 2493
all 2494
* 2405 2405
+ 2496 2168
= 2497 285
v n9
* 2499 2499
= 59 2500
imp 2501 89
all 2502
imp 2503 89
imp 2461 305
imp 2504 2505
all 2506
= 5 2405
imp 1256 2508
= 1389 2457
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 1388 2514
imp 2515 89
imp 1262 2516
imp 2517 89
imp 2509 2518
imp 2519 89
= 1 2167
imp 1256 2521
= 1402 2405
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 1184 2527
imp 2528 89
imp 1262 2529
imp 2530 89
imp 2522 2531
imp 2532 89
imp 2533 1419
imp 2520 2534
imp 2507 2535
imp 2498 2536
all 2537
all 2538
* 2457 2457
+ 2540 1377
= 2541 285
v n10
* 2543 2543
= 59 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 1380
all 2549
= 5 2457
imp 1256 2551
= 1389 2500
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 1388 2557
imp 2558 89
imp 1262 2559
imp 2560 89
imp 2552 2561
imp 2562 89
imp 2563 1420
imp 2550 2564
imp 2542 2565
all 2566
all 2567
all 2568
spec 1427 1376 1749
spec 2569 1377 2570
spec 2539 17 2571
spec 2495 5 2572
spec 2454 1 2573
mp 2119 2574 1749
imp 2129 585
all 2576
imp 2409 1437
all 2578
imp 2577 2579
spec 1441 142 1749
spec 2580 127 2581
mp 1382 2582 1749
mp 2403 2575 2583
imp 2234 2490
spec 1527 142 1749
spec 2585 5 2586
mp 1400 2587 1749
mp 2392 2584 2588
imp 2218 2443
spec 1527 127 1749
spec 2590 1 2591
mp 1413 2592 1749
mp 2379 2589 2593
mp 1419 2366 2594
mp 2104 1749 2595
intro 2596
gen 2597
mp 2067 2085 2598
intro 2599
dne 2600
mp 2103 1749 2601
intro 2602
gen 2603
mp 2067 2085 2604
intro 2605
dne 2606
intro 2607
intro 2608
intro 2609
intro 2610
gen 2611
gen 2612
gen 2613
mp 1720 2065 2614
intro 2615
= 59 1376
imp 2617 89
all 2618
imp 2619 89
imp 1432 305
imp 2620 2621
all 2622
imp 1262 1695
imp 2624 89
= 17 1263
= 1376 1647
+ 2122 266
= 2628 273
= 127 274
imp 2630 591
imp 2631 89
imp 2632 89
imp 2629 2633
imp 2634 89
imp 2635 89
imp 2627 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
= 51 1377
imp 1256 2644
= 1264 1376
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 563 2650
imp 2651 89
imp 1262 2652
imp 2653 89
imp 2645 2654
imp 2655 89
= 0 285
imp 1256 2657
= 1293 1377
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 1262 2663
imp 2664 89
imp 1262 2665
imp 2666 89
imp 2658 2667
imp 2668 89
imp 2620 2401
all 2670
+ 286 1755
= 2672 273
= 2275 266
imp 2400 2410
all 2675
= 0 1377
imp 1256 2677
= 1293 1376
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 1262 2683
imp 2684 89
imp 1262 2685
imp 2686 89
imp 2678 2687
imp 2688 89
= 51 1376
imp 1256 2690
= 1264 2122
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 563 2696
imp 2697 89
imp 1262 2698
imp 2699 89
imp 2691 2700
imp 2701 89
= 2122 1647
+ 2167 266
= 2704 273
imp 2705 1654
imp 2706 89
imp 2707 89
imp 2703 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2702 2716
imp 2689 2717
imp 2676 2718
imp 2674 2719
+ 1763 273
= 2721 266
imp 2396 1105
all 2723
= 0 1376
imp 1256 2725
= 1293 2122
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 1262 2731
imp 2732 89
imp 1262 2733
imp 2734 89
imp 2726 2735
imp 2736 89
= 2167 1647
imp 2738 1657
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 1646 2746
imp 2737 2747
imp 2724 2748
imp 2722 2749
all 2750
spec 1671 285 1749
spec 2751 1377 2752
spec 2720 5 2753
= 1756 273
= 2118 266
imp 2756 2674
+ 2123 273
= 2758 266
+ 273 2123
= 2760 266
imp 2759 2761
all 2762
spec 1677 1377 1749
spec 2763 285 2764
spec 2757 5 2765
mp 2755 2766 1749
mp 2673 2754 2767
spec 2402 1 1749
mp 2400 2769 1749
mp 2620 2770 1749
intro 2771
intro 2772
gen 2773
mp 2671 2768 2774
imp 1413 2379
spec 1527 17 1749
spec 2776 0 2777
mp 1633 2778 1749
mp 2669 2775 2779
spec 2590 51 2591
mp 2272 2781 1749
mp 2656 2780 2782
imp 1898 89
imp 289 2784
imp 2785 89
imp 2786 89
imp 338 2787
imp 2788 89
imp 2789 89
imp 284 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 1499 89
all 2802
spec 711 1 1749
spec 710 295 2804
= 7 2171
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 289 2810
imp 2811 89
imp 2812 89
imp 338 2813
imp 2814 89
imp 2815 89
imp 284 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
= 51 51
imp 2828 89
imp 206 2829
imp 2830 89
imp 2831 89
= 51 0
imp 2833 89
imp 305 2834
imp 2835 89
imp 2832 2836
= 127 1647
+ 2171 266
= 2839 273
= 142 274
imp 2841 591
imp 2842 89
imp 2843 89
imp 2840 2844
imp 2845 89
imp 2846 89
imp 2838 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2175 305
imp 543 2855
all 2856
+ 273 2167
= 2858 285
+ 285 2405
= 2860 266
= 59 2499
imp 2862 89
all 2863
imp 2864 89
imp 2865 305
imp 716 2866
all 2867
= 51 1894
imp 1256 2869
= 1264 2171
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 563 2875
imp 2876 89
imp 1262 2877
imp 2878 89
imp 2870 2879
imp 2880 89
+ 2499 266
= 2882 273
imp 2883 1654
imp 2884 89
imp 2885 89
imp 1648 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2881 2894
imp 1633 2895
imp 2868 2896
imp 2861 2897
+ 1377 273
= 2899 266
imp 839 1105
all 2901
= 765 1647
imp 2903 1657
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 1646 2911
imp 1543 2912
imp 2902 2913
imp 2900 2914
all 2915
spec 1671 5 1749
spec 2916 1045 2917
spec 2898 17 2918
+ 2167 273
= 2920 285
+ 2405 285
= 2922 266
imp 2923 2861
+ 2457 273
= 2925 266
+ 273 2457
= 2927 266
imp 2926 2928
all 2929
spec 1677 1045 1749
spec 2930 5 2931
spec 2924 17 2932
mp 2921 2933 1749
mp 2859 2919 2934
imp 2865 1121
spec 2936 1 1749
mp 2175 2937 1749
mp 543 2938 1749
intro 2939
intro 2940
gen 2941
mp 2857 2935 2942
mp 1704 2943 1749
mp 2190 2944 1749
= 7 2499
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 289 2950
imp 2951 89
imp 2952 89
imp 338 2953
imp 2954 89
imp 2955 89
imp 284 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
= 7 2543
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 289 2972
imp 2973 89
imp 2974 89
imp 338 2975
imp 2976 89
imp 2977 89
imp 284 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 1049 1684
all 2990
= 1045 273
= 868 266
imp 2993 89
imp 2992 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
* 142 59
= 3002 2122
= 59 920
imp 3004 89
all 3005
imp 3006 89
imp 3007 305
imp 2129 3008
all 3009
* 765 69
= 3011 266
= 1894 273
= 920 266
imp 3014 89
imp 3013 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3012 3023
imp 3010 3024
= 1339 266
= 2171 273
imp 3027 1594
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3026 3035
imp 2177 3036
all 3037
spec 1606 142 1749
spec 3038 59 3039
spec 3025 765 3040
mp 2991 3041 1749
= 1277 208
imp 3043 89
all 3044
= 1277 0
imp 3046 89
spec 213 1277 1749
= 0 1277
= 249 1277
imp 3050 89
all 3051
imp 3052 89
imp 1291 89
imp 257 3054
spec 204 0 1749
spec 3055 1277 3056
+ 51 1276
= 3058 1277
spec 3051 1276 1749
= 3058 1
+ 51 51
+ 51 3062
+ 51 3063
= 1 1277
= 1277 1
+ 3063 51
= 3067 1
+ 3062 51
+ 51 3069
= 3070 249
+ 3062 1
+ 51 249
= 3072 3073
+ 51 5
+ 3075 1
+ 51 8
= 3076 3077
all 3078
spec 23 51 1749
spec 3079 51 3080
spec 3074 51 3081
refl 3070
law 3083
subst 3071 3069 3063 3082 3084
+ 3063 1
+ 51 3072
= 3086 3087
spec 3079 3062 3080
spec 3088 51 3089
subst 3068 3070 3064 3085 3090
s 3063
= 1 3067
+ 3063 0
s 3094
= 3095 208
add0 3063
law 3097
refl 3095
law 3099
subst 3096 3094 3063 3098 3100
addS 3063 0
law 3102
subst 3068 3095 3092 3101 3103
refl 3067
law 3105
subst 3093 3067 3092 3104 3106
= 1276 1
s 3062
= 1 3069
= 3069 1
+ 3062 0
s 3112
= 3113 208
add0 3062
law 3115
refl 3113
law 3117
subst 3114 3112 3062 3116 3118
addS 3062 0
law 3120
subst 3111 3113 3109 3119 3121
refl 3069
law 3123
subst 3110 3069 3109 3122 3124
= 1276 208
= 1 3062
= 3062 1
+ 51 0
s 3129
= 3130 208
add0 51
law 3132
refl 3130
law 3134
subst 3131 3129 51 3133 3135
addS 51 0
law 3137
subst 3128 3130 295 3136 3138
refl 3062
law 3140
subst 3127 3062 295 3139 3141
refl 1276
law 3143
subst 3126 295 3062 3142 3144
subst 3108 3109 3069 3125 3145
subst 3108 3069 3063 3082 3146
refl 1277
law 3148
subst 3043 1276 3063 3147 3149
subst 3066 3092 3067 3107 3150
subst 3066 3067 3064 3091 3151
subst 3065 1277 3064 3152 3149
= 3058 249
refl 3058
law 3155
subst 3154 1276 3063 3147 3156
subst 3061 3064 1277 3153 3157
mp 3059 3060 3158
intro 3159
mp 3053 3057 3160
subst 3065 1277 0 1749 3149
mp 3049 3161 3162
intro 3163
mp 3047 3048 3164
= 2167 3011
* 2167 208
* 3011 208
= 3167 3168
* 2405 208
* 1045 868
* 3171 208
= 3170 3172
= 2405 3171
imp 3173 3174
* 2457 208
= 3176 236
= 2457 5
imp 3177 3178
all 3179
spec 244 2167 1749
spec 3180 3011 3181
spec 3175 1 3182
* 2405 1
* 3171 1
= 3184 3185
* 2405 1277
= 3187 1
* 295 1045
* 3189 3189
* 3011 1277
* 295 1894
* 3192 3192
= 3193 1
= 2500 1
* 765 142
* 295 3196
* 1045 765
* 295 3198
= 3199 1
* 295 69
* 765 3201
* 295 3202
* 295 868
* 1045 3204
* 295 3205
= 3206 1
* 5 1059
+ 3208 3208
+ 3208 3209
+ 3208 3210
* 3171 1277
= 1 3212
= 3212 1
* 3208 3064
* 127 1045
* 17 3216
* 3217 3064
= 3218 1
* 3208 51
* 3208 3063
+ 3220 3221
* 3217 51
* 3217 3063
+ 3223 3224
= 3225 1
+ 3208 3221
+ 3217 3224
+ 3217 1
= 3228 3229
= 3224 1
* 3208 3062
+ 3220 3232
* 3217 3062
+ 3223 3234
= 3235 1
+ 3208 3232
+ 3217 3234
= 3238 3229
= 3234 1
+ 3220 3220
+ 3223 3223
= 3242 1
+ 3208 3220
+ 3217 3223
= 3245 3229
spec 53 3208 1749
refl 3244
law 3248
subst 3246 3220 3208 3247 3249
+ 1 3223
= 3242 3251
refl 3241
law 3253
subst 3252 3220 3208 3247 3254
subst 3243 3244 3209 3250 3255
* 3217 249
* 3217 1
+ 3223 3258
= 3257 3259
* 142 1894
* 127 3261
* 3262 8
* 3262 5
* 3262 1
+ 3264 3265
= 3263 3266
all 3267
spec 74 3208 1749
spec 3268 51 3269
spec 3260 51 3270
subst 3240 3241 3209 3256 3271
refl 3237
law 3273
subst 3239 3232 3209 3272 3274
+ 1 3234
= 3235 3276
refl 3233
law 3278
subst 3277 3220 3208 3247 3279
subst 3236 3237 3210 3275 3280
spec 3260 3062 3270
subst 3231 3233 3210 3281 3282
refl 3227
law 3284
subst 3230 3221 3210 3283 3285
+ 1 3224
= 3225 3287
refl 3222
law 3289
subst 3288 3220 3208 3247 3290
subst 3226 3227 3211 3286 3291
spec 3260 3063 3270
subst 3219 3222 3211 3292 3293
* 3208 1277
* 3217 1277
= 3296 3258
refl 3295
law 3298
subst 3297 1277 3064 3152 3299
* 1 1277
= 3212 3301
= 3171 1
* 5 17
* 765 3304
* 1045 1069
= 3306 1
* 765 17
* 5 3308
* 1045 127
* 17 3310
= 3311 70
* 1 1045
= 1341 3313
spec 66 765 1749
spec 3314 17 3315
refl 3309
law 3317
subst 3312 3308 1059 3316 3318
* 5 765
* 3320 17
* 17 1045
* 3322 1
* 17 1341
= 3323 3324
* 163 1
* 127 59
= 3326 3327
all 3328
spec 86 5 1749
spec 3329 765 3330
spec 3325 17 3331
* 766 17
* 1045 17
* 3334 127
* 1 127
= 3335 3336
spec 3314 5 3315
refl 3333
law 3339
subst 3337 766 3320 3338 3340
= 1 3335
* 3334 1
* 1045 70
= 3343 3344
* 1894 5
* 3346 1
* 1894 59
= 3347 3348
all 3349
spec 86 765 1749
spec 3350 5 3351
spec 3345 17 3352
subst 3342 3333 3305 3353 3340
subst 3307 3333 3321 3341 3354
subst 3307 3321 3309 3332 3355
subst 3307 3309 3208 3319 3356
= 3171 1341
= 370 3336
spec 66 17 1749
spec 3359 5 3360
refl 3011
law 3362
subst 3358 69 3304 3361 3363
subst 3303 3305 3208 3357 3364
refl 3191
law 3366
subst 3302 3011 3208 3365 3367
subst 3214 3295 3215 3300 3368
subst 3214 3215 3211 3294 3369
subst 3213 3191 3211 3370 3367
* 3062 3209
+ 3217 3217
* 3062 3373
= 3374 1
+ 3209 3209
+ 3373 1
+ 3217 3229
= 3377 3378
+ 3262 5
+ 3380 1
+ 3262 8
= 3381 3382
all 3383
spec 23 3208 1749
spec 3384 3208 3385
spec 3379 3209 3386
* 51 3209
+ 3388 3388
* 51 3373
+ 3390 3390
= 3391 1
+ 3209 3388
+ 3373 3390
= 3394 3377
= 3390 1
* 51 3208
+ 3397 3397
* 51 3217
+ 3399 3399
= 3400 1
+ 3208 3397
+ 3217 3399
= 3403 3229
spec 56 3208 1749
refl 3402
law 3406
subst 3404 3397 3208 3405 3407
+ 1 3399
= 3400 3409
refl 3398
law 3411
subst 3410 3397 3208 3405 3412
subst 3401 3402 3209 3408 3413
* 51 3229
+ 3399 55
= 3415 3416
* 51 8
* 51 5
+ 3419 55
= 3418 3420
all 3421
spec 74 51 1749
spec 3422 3208 3423
spec 3417 3208 3424
subst 3396 3398 3209 3414 3425
refl 3393
law 3427
subst 3395 3388 3209 3426 3428
+ 1 3390
= 3391 3430
refl 3389
law 3432
subst 3431 3388 3209 3426 3433
subst 3392 3393 3376 3429 3434
* 3062 1
+ 55 55
= 3436 3437
* 3075 1
+ 55 59
= 3439 3440
all 3441
spec 80 51 1749
spec 3442 51 3443
spec 3438 3209 3444
subst 3375 3389 3376 3435 3445
subst 3375 3376 3211 3387 3446
* 3062 3202
* 3062 3205
= 3449 3436
= 3205 1
+ 3304 3304
* 765 3452
+ 1069 1069
* 1045 3454
= 3455 1
+ 3305 3305
+ 3306 3306
= 3458 1
+ 3208 3305
+ 3217 3306
= 3461 3229
refl 3460
law 3463
subst 3462 3305 3208 3357 3464
+ 1 3306
= 3458 3466
refl 3457
law 3468
subst 3467 3305 3208 3357 3469
subst 3459 3460 3209 3465 3470
+ 1069 1
* 1045 3472
+ 3306 1341
= 3473 3474
* 1894 8
* 1894 1
+ 3346 3477
= 3476 3478
all 3479
spec 74 765 1749
spec 3480 3304 3481
spec 3475 3304 3482
subst 3456 3457 3209 3471 3483
= 3205 1341
= 3204 1
* 3062 3304
* 3062 1069
= 3488 1
* 51 3304
+ 3490 3490
* 51 1069
+ 3492 3492
= 3493 1
+ 3304 3490
+ 1069 3492
= 3496 3472
spec 56 3304 1749
refl 3495
law 3499
subst 3497 3490 3304 3498 3500
+ 1 3492
= 3493 3502
refl 3491
law 3504
subst 3503 3490 3304 3498 3505
subst 3494 3495 3452 3501 3506
spec 3438 3304 3444
subst 3489 3491 3452 3507 3508
* 3062 69
* 3062 868
= 3511 3436
refl 3510
law 3513
subst 3512 69 3304 3361 3514
* 1 868
= 3204 3516
refl 3201
law 3518
subst 3517 295 3062 3142 3519
subst 3486 3510 3487 3515 3520
subst 3486 3487 3452 3509 3521
refl 3202
law 3523
subst 3485 3201 3452 3522 3524
subst 3451 3453 3209 3484 3525
refl 3448
law 3527
subst 3450 3202 3209 3526 3528
* 1 3205
= 3206 3530
refl 3203
law 3532
subst 3531 295 3062 3142 3533
subst 3207 3448 3372 3529 3534
subst 3207 3372 3211 3447 3535
subst 3207 3211 3191 3371 3536
* 295 1341
= 3538 3206
refl 142
law 3540
subst 2222 142 3201 1749 3541
subst 3539 3201 142 3542 3533
subst 3200 3203 3191 3537 3543
subst 3195 3197 3191 3544 1749
= 266 2500
= 1 3192
= 1 2499
refl 2171
law 3549
subst 3548 2171 3189 1749 3550
refl 3189
law 3552
subst 3547 3189 2171 3551 3553
refl 2457
law 3555
subst 3546 2171 3189 3554 3556
subst 3194 2457 3191 3545 3557
+ 2167 2167
+ 2167 3559
+ 2167 3560
= 1 3193
+ 1045 1045
* 3563 3563
+ 1894 1894
* 3565 3565
= 3566 1
+ 3559 3559
+ 2405 2405
+ 3569 1
+ 2405 1
+ 2405 3571
= 3570 3572
+ 2457 5
+ 3574 1
+ 2457 8
= 3575 3576
all 3577
spec 23 2167 1749
spec 3578 2167 3579
spec 3573 3559 3580
* 1045 3563
+ 3582 3582
* 1894 3565
+ 3584 3584
= 3585 1
+ 3559 3582
+ 3569 3584
= 3588 3570
+ 1894 1
* 1894 3590
+ 2405 3477
= 3591 3592
* 2171 8
* 2171 5
* 2171 1
+ 3595 3596
= 3594 3597
all 3598
spec 74 1045 1749
spec 3599 1045 3600
spec 3593 1045 3601
refl 3587
law 3603
subst 3589 3582 3559 3602 3604
+ 1 3584
= 3585 3606
refl 3583
law 3608
subst 3607 3582 3559 3602 3609
subst 3586 3587 3568 3605 3610
* 3565 1
+ 3477 3477
= 3612 3613
+ 2171 5
* 3615 1
+ 3596 59
= 3616 3617
all 3618
spec 80 1045 1749
spec 3619 1045 3620
spec 3614 3563 3621
subst 3567 3583 3568 3611 3622
subst 3567 3568 3561 3581 3623
* 3563 3189
* 3565 3192
= 3626 3612
= 3192 1
* 3062 1045
* 3062 1894
= 3630 1
* 51 1045
+ 3632 3632
* 51 1894
+ 3634 3634
= 3635 1
+ 1045 3632
+ 1894 3634
= 3638 3590
spec 56 1045 1749
refl 3637
law 3641
subst 3639 3632 1045 3640 3642
+ 1 3634
= 3635 3644
refl 3633
law 3646
subst 3645 3632 1045 3640 3647
subst 3636 3637 3563 3643 3648
spec 3438 1045 3444
subst 3631 3633 3563 3649 3650
* 1 1894
= 3192 3652
subst 3653 295 3062 3142 3553
subst 3628 3629 3563 3651 3654
refl 3625
law 3656
subst 3627 3189 3563 3655 3657
* 1 3192
= 3193 3659
refl 3190
law 3661
subst 3660 3189 3563 3655 3662
subst 3194 3625 3564 3658 3663
subst 3194 3564 3561 3624 3664
subst 3562 3190 3561 3665 3662
* 2167 3064
* 2405 3064
= 3668 1
* 2167 51
* 2167 3063
+ 3670 3671
* 2405 51
* 2405 3063
+ 3673 3674
= 3675 1
+ 2167 3671
+ 2405 3674
= 3678 3571
= 3674 1
* 2167 3062
+ 3670 3681
* 2405 3062
+ 3673 3683
= 3684 1
+ 2167 3681
+ 2405 3683
= 3687 3571
= 3683 1
+ 3670 3670
+ 3673 3673
= 3691 1
+ 2167 3670
+ 2405 3673
= 3694 3571
spec 53 2167 1749
refl 3693
law 3697
subst 3695 3670 2167 3696 3698
+ 1 3673
= 3691 3700
refl 3690
law 3702
subst 3701 3670 2167 3696 3703
subst 3692 3693 3559 3699 3704
* 2405 249
+ 3673 3184
= 3706 3707
* 2457 8
* 2457 5
* 2457 1
+ 3710 3711
= 3709 3712
all 3713
spec 74 2167 1749
spec 3714 51 3715
spec 3708 51 3716
subst 3689 3690 3559 3705 3717
refl 3686
law 3719
subst 3688 3681 3559 3718 3720
+ 1 3683
= 3684 3722
refl 3682
law 3724
subst 3723 3670 2167 3696 3725
subst 3685 3686 3560 3721 3726
spec 3708 3062 3716
subst 3680 3682 3560 3727 3728
refl 3677
law 3730
subst 3679 3671 3560 3729 3731
+ 1 3674
= 3675 3733
refl 3672
law 3735
subst 3734 3670 2167 3696 3736
subst 3676 3677 3561 3732 3737
spec 3708 3063 3716
subst 3669 3672 3561 3738 3739
= 3187 3184
* 2167 1277
refl 3742
law 3743
subst 3741 1277 3064 3152 3744
subst 3188 3667 3561 3740 3745
subst 3188 3561 3190 3666 3746
subst 3188 3190 3191 3558 3747
subst 3186 1277 208 1749 3748
mp 3169 3183 3749
mp 3166 1749 3750
intro 3751
gen 3752
mp 3045 3165 3753
intro 3754
dne 3755
refl 2122
law 3757
subst 2521 2122 3002 3756 3758
mp 3003 3042 3759
v n11
= 7 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 289 3766
imp 3767 89
imp 3768 89
imp 338 3769
imp 3770 89
imp 3771 89
imp 284 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
v n12
= 7 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 289 3789
imp 3790 89
imp 3791 89
imp 338 3792
imp 3793 89
imp 3794 89
imp 284 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
= 765 273
= 142 266
imp 3808 89
imp 3807 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
= 765 266
imp 3817 89
imp 2992 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3014 3826
imp 1382 3827
= 766 266
imp 3013 1594
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3829 3837
imp 2304 3838
all 3839
spec 1606 127 1749
spec 3840 17 3841
spec 3828 1 3842
mp 2014 3843 1749
mp 2993 3844 1749
v n13
= 7 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 289 3851
imp 3852 89
imp 3853 89
imp 338 3854
imp 3855 89
imp 3856 89
imp 284 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
v n14
= 7 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 289 3874
imp 3875 89
imp 3876 89
imp 338 3877
imp 3878 89
imp 3879 89
imp 284 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 1883 3851
imp 3892 89
imp 3893 89
imp 338 3894
imp 3895 89
imp 3896 89
imp 1754 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
spec 3889 5 1749
spec 3903 1 1749
= 1728 1377
= 473 3761
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3908 3913
imp 3914 89
imp 3915 89
imp 207 3916
imp 3917 89
imp 3918 89
imp 338 3919
imp 3920 89
spec 3798 127 1749
mp 207 1749 1749
= 288 1
+ 2122 1376
+ 2167 2122
= 3926 1
subst 3548 2171 3925 1749 3550
subst 3927 2171 1377 1749 3928
+ 266 287
= 3930 3926
= 1 285
= 1 1045
refl 765
law 3934
subst 3933 765 273 1749 3935
refl 273
law 3937
subst 3932 273 765 3936 3938
= 2704 3926
subst 2222 142 266 1749 3541
refl 266
law 3942
subst 1513 266 142 3941 3943
refl 3925
law 3945
subst 3940 142 266 3944 3946
subst 3931 765 273 3939 3947
subst 3924 3925 1377 3929 3948
mp 3908 1749 3949
s 2499
+ 3951 1
= 3952 3761
imp 3953 89
all 3954
imp 3955 89
= 473 3951
imp 3957 89
all 3958
imp 3959 89
+ 896 1
s 2543
= 3961 3962
imp 3963 89
all 3964
imp 3965 89
+ 3962 1
= 3967 5
imp 3968 89
all 3969
imp 3970 89
= 3961 5
imp 3972 89
all 3973
imp 3974 89
imp 3971 3975
imp 3966 3976
s 1045
+ 3978 1
= 3979 17
imp 3980 89
all 3981
imp 3982 89
= 3979 5
imp 3984 89
all 3985
imp 3986 89
imp 123 3987
imp 3983 3988
all 3989
s 2171
spec 140 432 1749
spec 3990 3991 3992
spec 3977 2543 3993
= 143 2499
imp 3995 89
all 3996
imp 3997 89
+ 765 1
= 3999 5
imp 4000 89
all 4001
imp 4002 89
= 3961 6
imp 4004 89
all 4005
imp 4006 89
imp 4003 4007
spec 190 127 1749
spec 4008 2171 4009
subst 3548 2171 1377 1749 3550
= 8 2122
imp 4012 89
all 4013
imp 4014 89
* 51 127
spec 56 127 1749
= 143 142
imp 4018 89
all 4019
imp 4020 89
= 249 765
imp 4022 89
all 4023
imp 4024 89
* 51 765
+ 4026 1
= 4027 766
imp 4028 89
all 4029
imp 4030 89
imp 4003 4031
imp 4025 4032
= 249 1045
imp 4034 89
all 4035
imp 4036 89
* 51 17
+ 4038 1
= 4039 1339
imp 4040 89
all 4041
imp 4042 89
imp 123 4043
imp 4037 4044
all 4045
= 4039 163
imp 4047 89
all 4048
imp 4049 89
imp 123 4050
imp 677 4051
all 4052
all 4053
spec 172 51 1749
spec 4054 127 4055
spec 4046 127 4056
spec 4033 127 4057
imp 1531 89
= 2 142
imp 4060 89
all 4061
imp 4062 89
imp 3054 257
imp 112 4064
spec 225 0 1749
spec 4065 127 4066
spec 112 127 1749
mp 4063 4067 4068
refl 0
law 4070
subst 206 0 127 1749 4071
mp 973 1749 4072
intro 4073
mp 4059 4069 4074
mp 979 4058 4075
spec 107 127 1749
mp 4021 4076 4077
subst 4015 4016 127 4017 4078
subst 4003 1377 2171 4011 4079
mp 3998 4010 4080
mp 3960 3994 4081
+ 2457 2405
= 1 3761
refl 2543
law 4085
subst 4084 2543 4083 1749 4086
s 2500
+ 4088 1
+ 2500 2457
= 4089 4090
imp 4091 89
all 4092
imp 4093 89
= 3952 4088
imp 4095 89
all 4096
imp 4097 89
s 2544
= 3967 4099
imp 4100 89
all 4101
imp 4102 89
+ 4099 1
= 4104 5
imp 4105 89
all 4106
imp 4107 89
imp 4108 3971
imp 4103 4109
s 3761
+ 4111 1
= 4112 17
imp 4113 89
all 4114
imp 4115 89
= 4112 5
imp 4117 89
all 4118
imp 4119 89
imp 123 4120
imp 4116 4121
all 4122
s 2457
spec 140 3991 1749
spec 4123 4124 4125
spec 4110 4083 4126
+ 2499 1
= 4128 2500
imp 4129 89
all 4130
imp 4131 89
+ 2543 1
= 4133 5
imp 4134 89
all 4135
imp 4136 89
= 3967 6
imp 4138 89
all 4139
imp 4140 89
imp 4137 4141
spec 190 2171 1749
spec 4142 2457 4143
= 8 2544
imp 4145 89
all 4146
imp 4147 89
* 51 2171
spec 56 2171 1749
= 4128 2499
imp 4151 89
all 4152
imp 4153 89
= 249 2499
imp 4155 89
all 4156
imp 4157 89
= 249 2543
imp 4159 89
all 4160
imp 4161 89
* 51 2543
+ 4163 1
* 2543 5
= 4164 4165
imp 4166 89
all 4167
imp 4168 89
imp 4137 4169
imp 4162 4170
= 249 3761
imp 4172 89
all 4173
imp 4174 89
* 3761 5
= 4039 4176
imp 4177 89
all 4178
imp 4179 89
imp 123 4180
imp 4175 4181
all 4182
spec 4054 2171 4055
spec 4183 2171 4184
spec 4171 2171 4185
= 0 2171
imp 4187 89
= 2 2499
imp 4189 89
all 4190
imp 4191 89
spec 4065 2171 4066
spec 112 2171 1749
mp 4192 4193 4194
= 2171 0
subst 206 0 2171 1749 4071
mp 4196 1749 4197
intro 4198
mp 4188 4195 4199
mp 4158 4186 4200
spec 107 2171 1749
mp 4154 4201 4202
subst 4148 4149 2171 4150 4203
mp 4132 4144 4204
mp 4098 4127 4205
+ 2405 2457
= 1 4090
+ 2500 1
+ 1 2500
= 4209 4210
spec 15 2457 1749
spec 4211 2405 4212
refl 4083
law 4214
subst 4208 4083 4207 4213 4215
+ 2500 2544
= 7 4217
imp 4218 89
all 4219
imp 4220 89
+ 0 2457
spec 3 2457 1749
= 4209 2500
imp 4224 89
all 4225
imp 4226 89
= 249 2457
imp 4228 89
all 4229
imp 4230 89
= 249 2500
imp 4232 89
all 4233
imp 4234 89
+ 2544 1
= 4236 5
imp 4237 89
all 4238
imp 4239 89
+ 0 2544
s 4241
+ 4242 1
+ 2500 5
= 4243 4244
imp 4245 89
all 4246
imp 4247 89
imp 4240 4248
imp 4235 4249
= 249 2544
imp 4251 89
all 4252
imp 4253 89
+ 0 17
s 4255
+ 4256 1
+ 2544 5
= 4257 4258
imp 4259 89
all 4260
imp 4261 89
imp 123 4262
imp 4254 4263
all 4264
= 4257 150
imp 4266 89
all 4267
imp 4268 89
imp 123 4269
imp 677 4270
all 4271
all 4272
spec 1582 0 1749
spec 4273 2405 4274
spec 4265 2457 4275
spec 4250 2457 4276
= 249 2171
imp 4278 89
all 4279
imp 4280 89
* 2499 5
= 249 4282
imp 4283 89
all 4284
imp 4285 89
imp 257 4286
imp 4158 4287
spec 264 1894 1749
spec 4288 1894 4289
= 0 1894
imp 4291 89
= 2 2171
imp 4293 89
all 4294
imp 4295 89
spec 4065 1894 4066
spec 112 1894 1749
mp 4296 4297 4298
= 1894 0
subst 206 0 1894 1749 4071
mp 4300 1749 4301
intro 4302
mp 4292 4299 4303
mp 4281 4290 4304
mp 4281 4305 4304
mp 4231 4277 4306
spec 107 2457 1749
mp 4227 4307 4308
subst 4221 4222 2457 4223 4309
subst 4108 4207 4083 4216 4310
mp 4094 4206 4311
subst 3971 4083 2543 4087 4312
mp 3956 4082 4313
mp 3912 3950 4314
intro 4315
mp 3915 3923 4316
intro 4317
mp 3918 1932 4318
intro 4319
mp 3921 3922 4320
intro 4321
mp 3800 3907 4322
intro 4323
mp 3905 3906 4324
intro 4325
intro 4326
= 765 1
= 273 1
mul0 0
law 4330
= 266 275
refl 1
law 4333
subst 307 1 0 1749 4334
refl 275
law 4336
subst 4332 0 1 4335 4337
subst 4329 275 0 4331 4338
subst 4328 266 0 4339 1749
mp 1761 1749 4340
intro 4341
mp 1762 4342 1749
intro 4343
mp 207 4327 4344
intro 4345
= 1045 1
= 285 1
refl 5
law 4349
subst 548 5 0 1749 4350
subst 4332 0 5 4351 4337
subst 4348 275 0 4331 4352
subst 4347 273 0 4353 1749
mp 2120 1749 4354
intro 4355
mp 2121 4356 1749
intro 4357
mp 338 4346 4358
intro 4359
mp 3808 1749 1749
intro 4361
intro 4362
mp 3810 1749 4363
intro 4364
dne 4365
mp 3808 4360 4366
intro 4367
mp 3807 1749 1749
intro 4369
intro 4370
mp 3810 1749 4371
intro 4372
dne 4373
mp 3807 4368 4374
intro 4375
mp 3811 4376 1749
mp 3891 1749 4377
intro 4378
gen 4379
mp 3813 1749 4380
intro 4381
dne 4382
mp 3868 1749 4383
intro 4384
gen 4385
mp 3816 3845 4386
intro 4387
dne 4388
intro 4389
= 1894 1
subst 4391 273 0 4353 1749
mp 2165 1749 4392
intro 4393
mp 2166 4394 1749
intro 4395
mp 338 4390 4396
intro 4397
mp 2993 1749 1749
intro 4399
intro 4400
mp 2995 1749 4401
intro 4402
dne 4403
mp 2993 4398 4404
intro 4405
mp 2992 1749 1749
intro 4407
intro 4408
mp 2995 1749 4409
intro 4410
dne 4411
mp 2992 4406 4412
intro 4413
mp 2996 4414 1749
mp 3806 1749 4415
intro 4416
gen 4417
mp 2998 1749 4418
intro 4419
dne 4420
mp 3783 1749 4421
intro 4422
gen 4423
mp 3001 3760 4424
intro 4425
dne 4426
intro 4427
+ 285 266
= 765 4429
= 59 161
imp 4431 89
all 4432
imp 4433 89
imp 4434 305
imp 2129 4435
all 4436
imp 1585 4437
imp 4430 4438
= 1045 274
imp 2175 1684
all 4441
imp 587 4442
imp 4440 4443
all 4444
spec 1690 142 1749
spec 4445 5 4446
spec 4439 1 4447
mp 2841 4448 1749
mp 587 4449 1749
mp 2991 4428 4450
intro 4451
= 142 1
= 3201 1
* 5 0
* 295 4455
* 17 0
* 295 4457
= 4458 1
* 3062 0
mul0 3062
law 4461
* 3062 4455
* 3062 4457
= 4464 3436
mul0 5
law 4466
refl 4463
law 4468
subst 4465 4455 0 4467 4469
* 1 4457
= 4458 4471
refl 4456
law 4473
subst 4472 295 3062 3142 4474
subst 4459 4463 4460 4470 4475
subst 4459 4460 0 4462 4476
* 295 70
= 4478 4458
subst 4479 0 1 4335 4474
subst 4454 4456 0 4477 4480
subst 4453 1647 0 4481 1749
mp 973 1749 4482
intro 4483
mp 1754 4484 1749
intro 4485
mp 207 4452 4486
intro 4487
* 295 48
* 0 5
* 295 4490
= 4491 1
* 3062 48
* 3062 4490
= 4494 3436
spec 49 1 1749
refl 4493
law 4497
subst 4495 48 0 4496 4498
* 1 4490
= 4491 4500
refl 4489
law 4502
subst 4501 295 3062 3142 4503
subst 4492 4493 4460 4499 4504
subst 4492 4460 0 4462 4505
* 295 64
= 4507 4491
subst 4508 0 5 4351 4503
subst 4454 4489 0 4506 4509
subst 4453 1647 0 4510 1749
mp 973 1749 4511
intro 4512
mp 1754 4513 1749
intro 4514
mp 338 4488 4515
intro 4516
mp 587 1749 1749
intro 4518
intro 4519
mp 2842 1749 4520
intro 4521
dne 4522
mp 587 4517 4523
intro 4524
mp 2841 1749 1749
intro 4526
intro 4527
mp 2842 1749 4528
intro 4529
dne 4530
mp 2841 4525 4531
intro 4532
mp 2843 1749 1749
intro 4534
intro 4535
mp 2845 1749 4536
intro 4537
dne 4538
mp 2843 4533 4539
intro 4540
mp 2840 1749 1749
intro 4542
intro 4543
mp 2845 1749 4544
intro 4545
dne 4546
mp 2840 4541 4547
intro 4548
mp 2846 1749 1749
intro 4550
intro 4551
mp 2848 1749 4552
intro 4553
dne 4554
mp 2846 4549 4555
intro 4556
mp 2838 1749 1749
intro 4558
intro 4559
mp 2848 1749 4560
intro 4561
dne 4562
mp 2838 4557 4563
intro 4564
mp 2849 4565 1749
mp 2989 1749 4566
intro 4567
gen 4568
mp 2851 1749 4569
intro 4570
dne 4571
mp 2967 1749 4572
intro 4573
gen 4574
mp 2854 2945 4575
intro 4576
dne 4577
intro 4578
imp 1256 548
= 1402 127
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 1184 4585
imp 4586 89
imp 1262 4587
imp 4588 89
imp 4580 4589
imp 4590 89
subst 4591 1 0 1749 1749
mp 1704 4579 4592
intro 4593
= 0 51
= 249 51
imp 4596 89
all 4597
imp 4598 89
spec 3055 51 3056
= 3129 51
spec 4597 0 1749
mp 4601 4602 3133
intro 4603
mp 4599 4600 4604
refl 51
law 4606
subst 305 51 0 1749 4607
mp 4595 4605 4608
intro 4609
mp 2830 1749 2240
intro 4611
dne 4612
mp 206 1749 4613
intro 4614
mp 2832 1749 4615
mp 2833 1749 1749
intro 4617
intro 4618
mp 2835 4616 4619
intro 4620
dne 4621
mp 2833 4610 4622
intro 4623
dne 4624
mp 206 1749 4625
intro 4626
mp 207 4627 2239
intro 4628
dne 4629
mp 206 4594 4630
intro 4631
= 2860 1377
imp 1256 974
= 1389 127
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 1388 4639
imp 4640 89
imp 1262 4641
imp 4642 89
imp 4634 4643
imp 4644 89
= 1 1894
imp 1256 4646
= 1402 2171
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 1184 4652
imp 4653 89
imp 1262 4654
imp 4655 89
imp 4647 4656
imp 4657 89
imp 4658 1419
imp 4645 4659
imp 2868 4660
imp 4633 4661
+ 1377 2457
= 4663 1376
= 59 2543
imp 4665 89
all 4666
imp 4667 89
imp 4668 305
imp 839 4669
all 4670
= 5 127
imp 1256 4672
= 1389 142
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 1388 4678
imp 4679 89
imp 1262 4680
imp 4681 89
imp 4673 4682
imp 4683 89
= 1 2171
imp 1256 4685
= 1402 2499
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 1184 4691
imp 4692 89
imp 1262 4693
imp 4694 89
imp 4686 4695
imp 4696 89
imp 4697 1419
imp 4684 4698
imp 4671 4699
imp 4664 4700
all 4701
+ 1376 2500
= 4703 285
= 59 3761
imp 4705 89
all 4706
imp 4707 89
imp 4708 305
imp 1049 4709
all 4710
imp 1256 3548
= 1402 2543
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 1184 4717
imp 4718 89
imp 1262 4719
imp 4720 89
imp 4712 4721
imp 4722 89
imp 4723 1419
imp 1400 4724
imp 4711 4725
imp 4704 4726
all 4727
all 4728
+ 2122 1377
= 4730 285
imp 2129 1380
all 4732
= 5 765
imp 1256 4734
= 1389 1045
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 1388 4740
imp 4741 89
imp 1262 4742
imp 4743 89
imp 4735 4744
imp 4745 89
imp 4746 1420
imp 4733 4747
imp 4731 4748
all 4749
all 4750
all 4751
spec 1427 5 1749
spec 4752 1045 4753
spec 4729 17 4754
spec 4702 1 4755
spec 4662 51 4756
mp 2859 4757 2934
mp 2857 4758 2942
mp 1499 4759 1749
mp 2190 4760 1749
mp 2837 4632 4761
mp 2827 1749 4762
intro 4763
gen 4764
mp 2803 2805 4765
intro 4766
dne 4767
intro 4768
= 2920 266
imp 1107 2177
imp 4770 4771
+ 2405 273
= 4773 266
imp 2865 1105
all 4775
imp 1107 4776
imp 4774 4777
all 4778
spec 1682 765 1749
spec 4779 1 4780
spec 4772 5 4781
mp 2629 4782 1749
mp 587 4783 1749
mp 2577 4769 4784
intro 4785
mp 2629 4786 1749
intro 4787
= 1376 0
spec 271 142 1749
= 2122 1
subst 4791 1647 0 4481 1749
mp 4789 4790 4792
mp 1761 1749 4793
intro 4794
mp 1762 4795 1749
intro 4796
mp 207 4788 4797
intro 4798
subst 4791 1647 0 4510 1749
mp 4789 4790 4800
mp 1761 1749 4801
intro 4802
mp 1762 4803 1749
intro 4804
mp 338 4799 4805
intro 4806
mp 2631 1749 4520
intro 4808
dne 4809
mp 587 4807 4810
intro 4811
mp 2630 1749 1749
intro 4813
intro 4814
mp 2631 1749 4815
intro 4816
dne 4817
mp 2630 4812 4818
intro 4819
mp 2632 1749 1749
intro 4821
intro 4822
mp 2634 1749 4823
intro 4824
dne 4825
mp 2632 4820 4826
intro 4827
mp 2629 1749 1749
intro 4829
intro 4830
mp 2634 1749 4831
intro 4832
dne 4833
mp 2629 4828 4834
intro 4835
mp 2635 1749 1749
intro 4837
intro 4838
mp 2637 1749 4839
intro 4840
dne 4841
mp 2635 4836 4842
intro 4843
mp 2627 1749 1749
intro 4845
intro 4846
mp 2637 1749 4847
intro 4848
dne 4849
mp 2627 4844 4850
intro 4851
mp 2638 4852 1749
mp 2801 1749 4853
intro 4854
gen 4855
mp 2640 1749 4856
intro 4857
dne 4858
mp 2104 1749 4859
intro 4860
gen 4861
mp 2643 2783 4862
intro 4863
dne 4864
intro 4865
= 127 1
+ 1500 0
= 4868 1
+ 1 1
= 1 1500
= 1500 1
* 3062 5
= 4873 1
+ 3419 3419
= 4875 1
+ 1 55
+ 5 3419
= 4878 8
spec 56 1 1749
refl 4877
law 4881
subst 4879 55 1 4880 4882
+ 1 3419
= 4875 4884
refl 3437
law 4886
subst 4885 55 1 4880 4887
subst 4876 4877 4870 4883 4888
spec 3438 1 3444
subst 4874 3437 4870 4889 4890
= 1500 64
refl 1263
law 4893
subst 4892 295 3062 3142 4894
subst 4872 3436 4870 4891 4895
subst 4871 1263 4870 4896 4894
+ 4870 0
add0 4870
law 4899
+ 1 0
= 4868 4901
refl 1293
law 4903
subst 4902 1263 4870 4896 4904
subst 4869 4898 4870 4900 4905
subst 4869 4870 1263 4897 4906
= 1 4868
subst 4908 1293 17 1749 4904
subst 4867 1293 1263 4907 4909
mp 2626 4866 4910
intro 4911
mp 1262 1749 1749
mp 1694 4913 1749
intro 4914
mp 2625 4912 4915
mp 2103 1749 4916
intro 4917
gen 4918
mp 1696 1749 4919
intro 4920
dne 4921
intro 4922
mp 1697 1749 1749
intro 4924
intro 4925
mp 1699 1749 4926
intro 4927
dne 4928
mp 1697 4923 4929
intro 4930
intro 4913
intro 4932
mp 1699 1749 4933
intro 4934
dne 4935
mp 1262 4931 4936
intro 4937
mp 1701 1749 1749
intro 4939
intro 4940
mp 1703 1749 4941
intro 4942
dne 4943
= 3062 295
spec 1260 51 1749
refl 295
law 4947
subst 568 295 3062 3142 4948
mp 4945 4946 4949
intro 4950
mp 1262 4944 4951
mp 1700 4938 4952
intro 4953
imp 839 585
all 4955
imp 2400 1437
all 4957
imp 4956 4958
spec 1441 17 1749
spec 4959 5 4960
mp 1154 4961 1749
mp 2623 4954 4962
intro 4963
intro 4964
intro 4965
intro 4966
intro 4967
intro 4968
gen 4969
gen 4970
gen 4971
mp 1713 2616 4972
intro 4973
imp 1111 89
imp 716 4975
imp 313 4976
all 4977
imp 839 527
imp 313 4979
all 4980
imp 4981 4956
spec 589 17 1749
spec 4982 59 4983
imp 1257 89
imp 300 4985
spec 204 51 1749
spec 4986 1 4987
mp 300 1749 1749
intro 4989
intro 4990
mp 312 1749 4991
intro 4992
dne 4993
mp 300 4988 4994
subst 307 1 51 1749 4334
mp 1257 4995 4996
intro 4997
spec 1153 1 1749
mp 543 4999 1749
mp 304 5000 1749
mp 305 4998 5001
intro 5002
imp 1432 543
imp 543 1432
imp 5005 89
imp 5004 5006
imp 304 1380
all 5008
imp 2620 716
imp 716 2620
imp 5011 89
imp 5010 5012
imp 5013 89
imp 5009 5014
imp 304 2130
all 5016
= 59 3308
imp 5018 89
all 5019
imp 5020 89
imp 5021 304
imp 304 5021
imp 5023 89
imp 5022 5024
imp 5025 89
imp 5017 5026
all 5027
spec 1131 17 1749
spec 5028 17 5029
spec 5015 1 5030
= 70 142
imp 5032 89
all 5033
imp 5034 89
mp 551 1749 1749
intro 5036
intro 5037
mp 553 1749 5038
intro 5039
dne 5040
spec 550 1 5041
mp 304 5042 1749
mp 306 5043 1749
subst 839 1 5 5044 1749
mp 5035 1749 5045
intro 5046
dne 5047
intro 5048
intro 5049
gen 5050
mp 1123 5031 5051
mp 5004 1749 1749
intro 5053
intro 5054
mp 5007 5052 5055
intro 5056
dne 5057
+ 285 1377
= 59 5059
imp 5060 89
all 5061
imp 5062 89
= 70 1377
imp 5064 89
all 5065
imp 5066 89
+ 1377 5
= 70 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 337
imp 5067 5073
spec 746 1 1749
spec 745 273 5075
spec 5074 285 5076
= 70 127
imp 5078 89
all 5079
imp 5080 89
= 70 163
imp 5082 89
all 5083
imp 5084 89
imp 5081 5085
spec 612 1 1749
spec 611 5 5087
spec 5086 5 5088
mp 304 5089 1749
mp 1436 5077 5090
+ 1377 1
+ 1 1377
= 5092 5093
spec 15 285 1749
spec 5094 273 5095
subst 4453 1565 1673 5096 1749
subst 337 127 1673 5097 1749
mp 5063 5091 5098
mp 1432 5058 5099
mp 543 1749 5100
intro 5101
mp 543 1749 1749
intro 5103
mp 544 5102 5104
intro 5105
dne 5106
mp 543 5003 5107
intro 5108
imp 3007 543
imp 543 3007
imp 5111 89
imp 5110 5112
imp 5113 89
imp 5009 5114
spec 5028 5 5029
spec 5115 1 5116
mp 1123 5117 5051
mp 1124 1749 1749
intro 5119
intro 5120
mp 1127 5118 5121
intro 5122
dne 5123
mp 1111 5124 1749
mp 304 5109 5125
mp 89 1749 5126
intro 5127
imp 1436 304
imp 304 1436
imp 5130 89
imp 5129 5131
imp 5007 89
imp 1123 5133
imp 4434 304
imp 304 4434
imp 5136 89
imp 5135 5137
imp 5138 89
imp 5009 5139
all 5140
spec 1131 5 1749
spec 5141 5 5142
spec 5134 1 5143
subst 716 1 5 5044 1749
mp 5081 1749 5145
intro 5146
dne 5147
intro 5148
intro 5149
gen 5150
mp 1107 5144 5151
mp 5129 1749 1749
intro 5153
intro 5154
mp 5132 5152 5155
intro 5156
dne 5157
= 59 1529
imp 5159 89
all 5160
imp 5161 89
= 70 1376
imp 5163 89
all 5164
imp 5165 89
+ 1376 5
= 70 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 337
imp 5166 5172
spec 745 285 5075
spec 5173 273 5174
= 70 799
imp 5176 89
all 5177
imp 5178 89
imp 5035 5179
spec 611 17 5087
spec 5180 17 5181
mp 543 5182 1749
mp 1432 5175 5183
refl 1565
law 5185
subst 4453 1565 1565 5186 1749
subst 337 127 1565 5187 1749
mp 5162 5184 5188
mp 1436 5158 5189
mp 304 1749 5190
intro 5191
mp 304 1749 1749
intro 5193
mp 527 5192 5194
intro 5195
dne 5196
mp 304 5003 5197
mp 89 1749 5198
intro 5199
mp 544 5128 5200
intro 5201
dne 5202
intro 5203
intro 5204
intro 5205
gen 5206
mp 4978 4984 5207
intro 5208
intro 5209
gen 5210
gen 5211
gen 5212
mp 1691 4974 5213
intro 5214
imp 716 544
imp 313 5216
all 5217
spec 4982 5 4983
imp 543 1121
spec 5220 1 1749
mp 304 5221 1749
mp 543 5222 1749
mp 305 4998 5223
intro 5224
= 70 2122
imp 5226 89
all 5227
imp 5228 89
+ 2122 5
= 70 5230
imp 5231 89
all 5232
imp 5233 89
imp 337 5234
imp 5229 5235
spec 1144 1 1749
spec 1143 1377 5237
spec 5236 285 5238
= 70 765
imp 5240 89
all 5241
imp 5242 89
= 70 766
imp 5244 89
all 5245
imp 5246 89
imp 5243 5247
spec 611 127 5087
spec 5248 127 5249
mp 716 5250 1749
mp 2620 5239 5251
mp 1432 5252 5183
subst 337 1529 273 1749 5253
mp 1436 5158 5254
mp 304 1749 5255
intro 5256
mp 527 5257 5194
intro 5258
dne 5259
mp 304 5225 5260
intro 5261
intro 5262
intro 5263
gen 5264
mp 5218 5219 5265
intro 5266
intro 5267
gen 5268
gen 5269
gen 5270
mp 1683 5215 5271
intro 5272
= 5059 1
= 1 1529
subst 5275 1565 1673 5096 5186
subst 5274 1565 266 1749 5276
intro 5277
gen 5278
gen 5279
gen 5280
mp 1678 5273 5281
intro 5282
+ 142 266
= 5284 273
imp 5285 2633
imp 5286 89
imp 5287 89
imp 2903 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 1262 1624
imp 5297 89
= 1045 1647
+ 765 266
= 5300 273
imp 5301 2844
imp 5302 89
imp 5303 89
imp 5299 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 563 1547
imp 5313 89
= 1894 1647
+ 1045 266
= 5316 273
= 765 274
imp 5318 591
imp 5319 89
imp 5320 89
imp 5317 5321
imp 5322 89
imp 5323 89
imp 5315 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
= 473 142
imp 5333 89
all 5334
imp 5335 89
spec 196 127 1749
= 3999 142
imp 5338 89
all 5339
imp 5340 89
= 473 765
imp 5342 89
all 5343
imp 5344 89
= 3961 1045
imp 5346 89
all 5347
imp 5348 89
+ 1045 1
= 5350 5
imp 5351 89
all 5352
imp 5353 89
imp 5354 3975
imp 5349 5355
spec 3990 142 3992
spec 5356 127 5357
* 295 17
+ 5359 51
s 5360
+ 5361 1
= 5362 5
imp 5363 89
all 5364
imp 5365 89
+ 1500 51
s 1500
+ 5368 1
= 5369 5359
imp 5370 89
all 5371
imp 5372 89
s 5359
+ 5374 1
* 295 127
= 5375 5376
imp 5377 89
all 5378
imp 5379 89
+ 5376 5
= 5362 5381
imp 5382 89
all 5383
imp 5384 89
imp 257 5385
imp 5380 5386
s 5376
+ 5388 1
* 295 142
= 5389 5390
imp 5391 89
all 5392
imp 5393 89
+ 5376 17
s 5395
+ 5396 1
+ 5390 5
= 5397 5398
imp 5399 89
all 5400
imp 5401 89
imp 123 5402
imp 5394 5403
all 5404
s 5390
+ 5406 1
= 5407 127
imp 5408 89
all 5409
imp 5410 89
+ 5390 17
s 5412
+ 5413 1
= 5414 150
imp 5415 89
all 5416
imp 5417 89
imp 123 5418
imp 5411 5419
all 5420
all 5421
spec 1582 1263 1749
spec 5422 1500 5423
spec 5405 51 5424
spec 5387 51 5425
= 7 5376
imp 5427 89
all 5428
imp 5429 89
* 1 295
* 5 295
= 5432 1
* 1 3062
* 5 3062
= 5435 1
+ 52 52
* 5 51
+ 5438 5438
= 5439 1
+ 1 52
+ 5 5438
= 5442 8
spec 53 1 1749
refl 5441
law 5445
subst 5443 52 1 5444 5446
+ 1 5438
= 5439 5448
refl 5437
law 5450
subst 5449 52 1 5444 5451
subst 5440 5441 4870 5447 5452
* 5 249
+ 5438 59
= 5454 5455
spec 74 1 1749
spec 73 51 5457
spec 5456 51 5458
subst 5436 5437 4870 5453 5459
= 5432 59
refl 5431
law 5462
subst 5461 295 3062 3142 5463
subst 5433 5434 4870 5460 5464
subst 5433 4870 1263 4897 5465
* 17 295
s 5467
+ 5468 1
= 5469 5
imp 5470 89
all 5471
imp 5472 89
= 5467 1
+ 5 5
= 1 5359
= 5359 1
* 3062 17
= 5478 1
+ 4038 4038
= 5480 1
+ 17 4038
= 5482 25
spec 56 5 1749
refl 4878
law 5485
subst 5483 3419 5 5484 5486
+ 1 4038
= 5480 5488
refl 4875
law 5490
subst 5489 3419 5 5484 5491
subst 5481 4878 5475 5487 5492
spec 3438 5 3444
subst 5479 4875 5475 5493 5494
* 1 17
= 5359 5496
refl 1500
law 5498
subst 5497 295 3062 3142 5499
subst 5477 4873 5475 5495 5500
subst 5476 1500 5475 5501 5499
* 17 3062
= 5503 1
* 17 51
+ 5505 5505
= 5506 1
+ 17 5505
= 5508 25
spec 53 5 1749
refl 5442
law 5511
subst 5509 5438 5 5510 5512
+ 1 5505
= 5506 5514
refl 5439
law 5516
subst 5515 5438 5 5510 5517
subst 5507 5442 5475 5513 5518
* 17 249
+ 5505 70
= 5520 5521
* 127 8
+ 163 370
= 5523 5524
all 5525
spec 74 5 1749
spec 5526 51 5527
spec 5522 51 5528
subst 5504 5439 5475 5519 5529
= 5467 70
refl 5432
law 5532
subst 5531 295 3062 3142 5533
subst 5474 5435 5475 5530 5534
subst 5474 5475 1500 5502 5535
= 5469 163
imp 5537 89
all 5538
imp 5539 89
imp 300 5540
imp 1262 5541
imp 1249 5542
= 513 142
imp 5544 89
all 5545
imp 5546 89
s 868
+ 5548 1
= 5549 799
imp 5550 89
all 5551
imp 5552 89
imp 123 5553
imp 253 5554
imp 5547 5555
all 5556
spec 489 1 1749
spec 488 5 5558
spec 5557 295 5559
spec 5543 295 5560
imp 136 89
imp 5562 657
spec 398 5 1749
spec 5563 1 5564
mp 215 5565 1749
mp 357 5561 5566
mp 1262 5567 4951
spec 107 295 1749
mp 563 5568 5569
subst 5473 5432 1500 5536 5570
subst 5430 5431 1263 5466 5571
mp 5373 5426 5572
spec 107 51 1749
mp 4599 5573 5574
subst 5366 5367 142 1749 5575
subst 1864 1264 127 1749 5576
mp 5345 5358 5577
+ 1376 1
= 5579 1376
imp 5580 89
all 5581
imp 5582 89
s 1376
+ 5584 1
* 472 472
= 5585 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5583 5591
imp 5592 89
+ 2122 1
= 5594 1376
imp 5595 89
all 5596
imp 5597 89
+ 2167 1
= 5599 2122
imp 5600 89
all 5601
imp 5602 89
= 412 2122
imp 5604 89
all 5605
imp 5606 89
s 2122
+ 5608 1
= 5609 406
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 5616 5354
imp 5603 5617
= 504 2167
imp 5619 89
all 5620
imp 5621 89
= 412 2167
imp 5623 89
all 5624
imp 5625 89
s 2167
+ 5627 1
= 5628 406
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5626 5633
imp 5634 89
imp 5635 123
imp 5622 5636
all 5637
spec 524 1377 1749
spec 5638 142 5639
spec 5618 127 5640
+ 3926 1
= 5642 1376
imp 5643 89
all 5644
imp 5645 89
= 5594 3926
imp 5647 89
all 5648
imp 5649 89
+ 2405 2167
= 5599 5651
imp 5652 89
all 5653
imp 5654 89
+ 5651 1
= 5656 5
imp 5657 89
all 5658
imp 5659 89
= 5599 5
imp 5661 89
all 5662
imp 5663 89
imp 5660 5664
imp 5655 5665
= 3571 17
imp 5667 89
all 5668
imp 5669 89
= 3571 5
imp 5671 89
all 5672
imp 5673 89
imp 123 5674
imp 5670 5675
all 5676
spec 140 1376 1749
spec 5677 3925 5678
spec 5666 1377 5679
+ 1376 2122
= 5681 3925
spec 5648 2122 1749
= 1 3926
+ 1 2167
= 5599 5685
spec 15 2122 1749
spec 5686 1376 5687
subst 5684 3925 5681 5688 3946
mp 5682 5683 5689
intro 5690
mp 5650 5680 5691
= 3925 1377
imp 3927 5660
spec 125 3925 1749
spec 5694 1377 5695
mp 5693 5696 1749
mp 5646 5692 5697
mp 5598 5641 5698
spec 419 127 1749
mp 5593 5699 5700
mp 5341 5578 5701
mp 5336 5337 5702
intro 5703
dne 5704
= 2171 1647
+ 1894 266
= 5707 273
imp 4440 591
imp 5709 89
imp 5710 89
imp 5708 5711
imp 5712 89
imp 5713 89
imp 5706 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
+ 142 127
+ 5723 51
= 59 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 585
all 5729
= 5724 273
= 17 266
imp 5732 89
imp 5731 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
+ 18 51
* 5741 1
= 5742 1377
+ 765 142
+ 5744 51
= 59 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 1105
all 5750
+ 1209 51
* 5752 5
= 5753 266
= 5745 273
imp 5755 1594
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5754 5763
imp 5751 5764
+ 1045 765
+ 5766 51
= 59 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 1105
all 5772
* 5724 5
= 5774 266
= 5767 273
imp 5776 1594
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5775 5784
imp 5773 5785
all 5786
spec 1606 5741 1749
spec 5787 1 5788
spec 5765 127 5789
mp 5730 5790 1749
= 1376 5753
* 1376 208
* 5753 208
= 5793 5794
* 2122 208
* 5724 17
* 5797 208
= 5796 5798
= 2122 5797
imp 5799 5800
= 3167 236
= 2167 5
imp 5802 5803
all 5804
spec 244 1376 1749
spec 5805 5753 5806
spec 5801 1 5807
* 2122 1
* 5797 1
= 5809 5810
* 2122 1277
= 5812 1
* 1277 1376
* 5753 1277
* 1277 2122
= 5816 1
* 1277 5753
* 1277 5797
= 5819 1
* 5 127
+ 5821 5821
+ 5821 5822
+ 5821 5823
+ 3304 5824
+ 3304 5825
+ 3304 5826
+ 3304 5827
+ 5 5828
+ 5 5829
+ 5 5830
+ 5 5831
* 5797 1277
= 1 5833
= 5833 1
+ 3304 5821
+ 5 5836
* 5837 3064
+ 1069 1064
+ 17 5839
* 5840 3064
= 5841 1
+ 5 5475
+ 5 5843
+ 5844 5828
+ 17 17
+ 17 5846
+ 17 5847
+ 1064 1064
+ 1064 5849
+ 1064 5850
+ 1069 5851
+ 1069 5852
+ 1069 5853
+ 1069 5854
+ 5848 5855
= 5856 1
+ 5843 5828
+ 5 5858
+ 5847 5855
+ 17 5860
= 5861 25
= 5860 1
+ 5475 5828
+ 5 5864
+ 5846 5855
+ 17 5866
= 5867 25
+ 5846 1
+ 17 25
= 5869 5870
+ 127 8
= 174 5872
all 5873
spec 23 5 1749
spec 5874 5 5875
spec 5871 5828 5876
refl 5865
law 5878
subst 5868 5864 5830 5877 5879
+ 5847 1
+ 17 5869
= 5881 5882
spec 5874 5475 5875
spec 5883 5828 5884
subst 5863 5865 5831 5880 5885
refl 5859
law 5887
subst 5862 5858 5831 5886 5888
+ 5848 1
+ 17 5881
= 5890 5891
spec 5874 5843 5875
spec 5892 5828 5893
subst 5857 5859 5832 5889 5894
* 5 3064
* 5836 3064
+ 5896 5897
* 17 3064
* 5839 3064
+ 5899 5900
= 5901 1
+ 5844 5897
+ 5848 5900
= 5904 5890
= 5900 1
+ 3304 3452
+ 3304 5907
+ 5908 5824
+ 1069 3454
+ 1069 5910
+ 5911 5851
= 5912 1
+ 5907 5824
+ 3304 5914
+ 5910 5851
+ 1069 5916
= 5917 3472
= 5916 1
+ 3452 5824
+ 3304 5920
+ 3454 5851
+ 1069 5922
= 5923 3472
+ 3454 1
+ 1069 3472
= 5925 5926
* 127 142
+ 5928 5
+ 5929 1
+ 5928 8
= 5930 5931
all 5932
spec 23 3304 1749
spec 5933 3304 5934
spec 5927 5824 5935
refl 5921
law 5937
subst 5924 5920 5826 5936 5938
+ 5910 1
+ 1069 5925
= 5940 5941
spec 5933 3452 5934
spec 5942 5824 5943
subst 5919 5921 5827 5939 5944
refl 5915
law 5946
subst 5918 5914 5827 5945 5947
+ 5911 1
+ 1069 5940
= 5949 5950
spec 5933 5907 5934
spec 5951 5824 5952
subst 5913 5915 5828 5948 5953
* 3304 3064
* 5821 3064
+ 5955 5956
* 1069 3064
* 1064 3064
+ 5958 5959
= 5960 1
+ 5908 5956
+ 5911 5959
= 5963 5949
= 5959 1
* 5821 51
* 5821 3063
+ 5966 5967
* 1064 51
* 1064 3063
+ 5969 5970
= 5971 1
+ 5821 5967
+ 1064 5970
+ 1064 1
= 5974 5975
= 5970 1
* 5821 3062
+ 5966 5978
* 1064 3062
+ 5969 5980
= 5981 1
+ 5821 5978
+ 1064 5980
= 5984 5975
= 5980 1
+ 5966 5966
+ 5969 5969
= 5988 1
+ 5821 5966
+ 1064 5969
= 5991 5975
spec 53 5821 1749
refl 5990
law 5994
subst 5992 5966 5821 5993 5995
+ 1 5969
= 5988 5997
refl 5987
law 5999
subst 5998 5966 5821 5993 6000
subst 5989 5990 5822 5996 6001
* 1064 249
* 1064 1
+ 5969 6004
= 6003 6005
* 127 765
* 6007 8
* 6007 5
* 6007 1
+ 6009 6010
= 6008 6011
all 6012
spec 74 5821 1749
spec 6013 51 6014
spec 6006 51 6015
subst 5986 5987 5822 6002 6016
refl 5983
law 6018
subst 5985 5978 5822 6017 6019
+ 1 5980
= 5981 6021
refl 5979
law 6023
subst 6022 5966 5821 5993 6024
subst 5982 5983 5823 6020 6025
spec 6006 3062 6015
subst 5977 5979 5823 6026 6027
refl 5973
law 6029
subst 5976 5967 5823 6028 6030
+ 1 5970
= 5971 6032
refl 5968
law 6034
subst 6033 5966 5821 5993 6035
subst 5972 5973 5824 6031 6036
spec 6006 3063 6015
subst 5965 5968 5824 6037 6038
refl 5962
law 6040
subst 5964 5956 5824 6039 6041
+ 1 5959
= 5960 6043
= 5958 1
* 3304 51
* 3304 3063
+ 6046 6047
* 1069 51
* 1069 3063
+ 6049 6050
= 6051 1
+ 3304 6047
+ 1069 6050
= 6054 3472
= 6050 1
* 3304 3062
+ 6046 6057
* 1069 3062
+ 6049 6059
= 6060 1
+ 3304 6057
+ 1069 6059
= 6063 3472
= 6059 1
+ 6046 6046
+ 6049 6049
= 6067 1
+ 3304 6046
+ 1069 6049
= 6070 3472
spec 53 3304 1749
refl 6069
law 6073
subst 6071 6046 3304 6072 6074
+ 1 6049
= 6067 6076
refl 6066
law 6078
subst 6077 6046 3304 6072 6079
subst 6068 6069 3452 6075 6080
* 1069 249
* 1069 1
+ 6049 6083
= 6082 6084
* 5928 8
* 5928 5
* 5928 1
+ 6087 6088
= 6086 6089
all 6090
spec 74 3304 1749
spec 6091 51 6092
spec 6085 51 6093
subst 6065 6066 3452 6081 6094
refl 6062
law 6096
subst 6064 6057 3452 6095 6097
+ 1 6059
= 6060 6099
refl 6058
law 6101
subst 6100 6046 3304 6072 6102
subst 6061 6062 5907 6098 6103
spec 6085 3062 6093
subst 6056 6058 5907 6104 6105
refl 6053
law 6107
subst 6055 6047 5907 6106 6108
+ 1 6050
= 6051 6110
refl 6048
law 6112
subst 6111 6046 3304 6072 6113
subst 6052 6053 5908 6109 6114
spec 6085 3063 6093
subst 6045 6048 5908 6115 6116
refl 5957
law 6118
subst 6044 5955 5908 6117 6119
subst 5961 5962 5909 6042 6120
* 5839 1
+ 6083 6004
= 6122 6123
* 5929 1
+ 6088 59
= 6125 6126
all 6127
spec 80 3304 1749
spec 6128 5821 6129
spec 6124 3064 6130
subst 5906 5957 5909 6121 6131
subst 5906 5909 5828 5954 6132
refl 5903
law 6134
subst 5905 5897 5828 6133 6135
+ 1 5900
= 5901 6137
= 5899 1
* 5 3063
+ 5438 6140
* 17 3063
+ 5505 6142
= 6143 1
+ 5 6140
+ 17 6142
= 6146 25
= 6142 1
+ 5438 5435
+ 5505 5503
= 6150 1
+ 5 5435
+ 17 5503
= 6153 25
refl 6152
law 6155
subst 6154 5435 5475 5530 6156
+ 1 5503
= 6150 6158
refl 6149
law 6160
subst 6159 5438 5 5510 6161
subst 6151 6152 5843 6157 6162
spec 5522 3062 5528
subst 6148 6149 5843 6163 6164
refl 6145
law 6166
subst 6147 6140 5843 6165 6167
+ 1 6142
= 6143 6169
refl 6141
law 6171
subst 6170 5438 5 5510 6172
subst 6144 6145 5844 6168 6173
spec 5522 3063 5528
subst 6139 6141 5844 6174 6175
refl 5898
law 6177
subst 6138 5896 5844 6176 6178
subst 5902 5903 5845 6136 6179
* 5840 1
+ 70 6122
= 6181 6182
* 150 1
+ 370 59
= 6184 6185
all 6186
spec 80 5 1749
spec 6187 5836 6188
spec 6183 3064 6189
subst 5842 5898 5845 6180 6190
subst 5842 5845 5832 5895 6191
* 5837 1277
* 5840 1277
= 6194 6181
refl 6193
law 6196
subst 6195 1277 3064 3152 6197
= 5833 3301
= 5797 1
+ 51 1190
* 6201 5
+ 127 142
+ 51 6203
* 6204 17
= 6205 1
* 1190 5
+ 3419 6207
* 6203 17
+ 4038 6209
= 6210 1
+ 5 6207
+ 17 6209
= 6213 25
= 6209 1
+ 69 163
+ 868 161
= 6217 1
+ 3304 163
+ 1069 161
= 6220 3472
* 1 142
= 801 6222
spec 66 127 1749
spec 6223 5 6224
refl 6219
law 6226
subst 6221 163 5821 6225 6227
+ 1 161
= 6217 6229
refl 6216
law 6231
subst 6230 69 3304 3361 6232
subst 6218 6219 5836 6228 6233
* 6203 1
+ 370 801
= 6235 6236
+ 142 5
* 6238 1
+ 801 59
= 6239 6240
all 6241
spec 80 17 1749
spec 6242 127 6243
spec 6237 5 6244
subst 6215 6216 5836 6234 6245
refl 6212
law 6247
subst 6214 6207 5836 6246 6248
+ 1 6209
= 6210 6250
refl 6208
law 6252
subst 6251 3419 5 5484 6253
subst 6211 6212 5837 6249 6254
* 6204 1
+ 55 6235
= 6256 6257
spec 3442 1190 3443
spec 6258 5 6259
subst 6206 6208 5837 6255 6260
= 5797 5496
= 5724 1
+ 1190 51
+ 6203 51
= 6265 1
+ 51 127
+ 17 6267
+ 127 249
+ 51 128
= 6269 6270
+ 142 8
+ 5 143
= 6272 6273
all 6274
spec 34 17 1749
spec 6275 51 6276
spec 6271 127 6277
+ 127 51
+ 17 6279
+ 142 51
+ 127 6281
= 6282 128
+ 1 142
= 143 6284
spec 15 127 1749
spec 6285 51 6286
refl 6280
law 6288
subst 6283 6279 6267 6287 6289
+ 6203 1
+ 127 143
= 6291 6292
+ 6238 1
= 6294 6272
all 6295
spec 23 17 1749
spec 6296 127 6297
spec 6293 51 6298
subst 6266 6280 6268 6290 6299
subst 6266 6268 6201 6278 6300
+ 1 51
= 5724 6302
spec 6285 17 6286
refl 5752
law 6305
subst 6303 1209 1190 6304 6306
subst 6263 6264 6201 6301 6307
refl 5753
law 6309
subst 6262 5752 6201 6308 6310
subst 6200 6202 5837 6261 6311
refl 5815
law 6313
subst 6199 5753 5837 6312 6314
subst 5835 6193 5838 6198 6315
subst 5835 5838 5832 6192 6316
subst 5834 5815 5832 6317 6314
* 3064 5837
* 3064 5840
= 6320 1
+ 3304 5823
+ 3304 6322
+ 3304 6323
+ 5 6324
+ 5 6325
+ 5 6326
+ 5837 6327
+ 1069 5850
+ 1069 6329
+ 1069 6330
+ 17 6331
+ 17 6332
+ 17 6333
+ 5840 6334
= 6335 1
+ 5836 6327
+ 5 6337
+ 5839 6334
+ 17 6339
= 6340 25
= 6339 1
+ 5 5827
+ 5 6343
+ 5 6344
+ 3304 6345
+ 17 5854
+ 17 6347
+ 17 6348
+ 1069 6349
= 6350 1
+ 3304 6344
+ 5 6352
+ 1069 6348
+ 17 6354
= 6355 25
= 6354 1
+ 3304 6343
+ 5 6358
+ 1069 6347
+ 17 6360
= 6361 25
+ 1069 25
+ 17 3472
= 6363 6364
+ 5928 1
+ 5 6366
= 5931 6367
all 6368
spec 34 3304 1749
spec 6369 5 6370
spec 6365 5827 6371
refl 6359
law 6373
subst 6362 6358 5829 6372 6374
spec 6365 6343 6371
subst 6357 6359 5830 6375 6376
refl 6353
law 6378
subst 6356 6352 5830 6377 6379
spec 6365 6344 6371
subst 6351 6353 5831 6380 6381
+ 5821 6327
+ 3304 6383
+ 1064 6334
+ 1069 6385
= 6386 3472
= 6385 1
+ 5821 6326
+ 5 6389
+ 1064 6333
+ 17 6391
= 6392 25
= 6391 1
+ 5821 6325
+ 5 6395
+ 1064 6332
+ 17 6397
= 6398 25
= 6397 1
+ 5821 6324
+ 5 6401
+ 1064 6331
+ 17 6403
= 6404 25
= 6403 1
+ 5821 6323
+ 3304 6407
+ 1064 6330
+ 1069 6409
= 6410 3472
= 6409 1
+ 5821 6322
+ 3304 6413
+ 1064 6329
+ 1069 6415
= 6416 3472
+ 1064 3472
+ 1069 5975
= 6418 6419
+ 6007 8
+ 6007 1
+ 5 6422
= 6421 6423
all 6424
spec 34 5821 1749
spec 6425 3304 6426
spec 6420 5823 6427
refl 6414
law 6429
subst 6417 6413 5825 6428 6430
spec 6420 6322 6427
subst 6412 6414 5826 6431 6432
refl 6408
law 6434
subst 6411 6407 5826 6433 6435
spec 6420 6323 6427
subst 6406 6408 5827 6436 6437
refl 6402
law 6439
subst 6405 6401 5827 6438 6440
+ 1064 25
+ 17 5975
= 6442 6443
spec 6425 5 6426
spec 6444 6324 6445
subst 6400 6402 6343 6441 6446
refl 6396
law 6448
subst 6399 6395 6343 6447 6449
spec 6444 6325 6445
subst 6394 6396 6344 6450 6451
refl 6390
law 6453
subst 6393 6389 6344 6452 6454
spec 6444 6326 6445
subst 6388 6390 6345 6455 6456
refl 6384
law 6458
subst 6387 6383 6345 6457 6459
+ 5839 1
= 6461 6419
spec 5933 5821 5934
spec 6462 6327 6463
subst 6342 6384 6346 6460 6464
subst 6342 6346 5831 6382 6465
refl 6338
law 6467
subst 6341 6337 5831 6466 6468
+ 5840 1
+ 17 6461
= 6470 6471
spec 5874 5836 5875
spec 6472 6327 6473
subst 6336 6338 5832 6469 6474
* 51 5837
* 3063 5837
+ 6476 6477
* 51 5840
* 3063 5840
+ 6479 6480
= 6481 1
+ 5837 6477
+ 5840 6480
= 6484 6470
= 6480 1
+ 3304 5822
+ 3304 6487
+ 5 6488
+ 5 6489
+ 5837 6490
+ 1069 5849
+ 1069 6492
+ 17 6493
+ 17 6494
+ 5840 6495
= 6496 1
+ 5836 6490
+ 5 6498
+ 5839 6495
+ 17 6500
= 6501 25
= 6500 1
+ 5 6323
+ 5 6504
+ 3304 6505
+ 17 6330
+ 17 6507
+ 1069 6508
= 6509 1
+ 3304 6504
+ 5 6511
+ 1069 6507
+ 17 6513
= 6514 25
spec 6365 6323 6371
refl 6512
law 6517
subst 6515 6511 6325 6516 6518
spec 6365 6504 6371
subst 6510 6512 6326 6519 6520
+ 5821 6490
+ 3304 6522
+ 1064 6495
+ 1069 6524
= 6525 3472
= 6524 1
+ 5821 6489
+ 5 6528
+ 1064 6494
+ 17 6530
= 6531 25
= 6530 1
+ 5821 6488
+ 5 6534
+ 1064 6493
+ 17 6536
= 6537 25
= 6536 1
+ 5821 6487
+ 3304 6540
+ 1064 6492
+ 1069 6542
= 6543 3472
spec 6420 5822 6427
refl 6541
law 6546
subst 6544 6540 6322 6545 6547
spec 6420 6487 6427
subst 6539 6541 6323 6548 6549
refl 6535
law 6551
subst 6538 6534 6323 6550 6552
spec 6444 6488 6445
subst 6533 6535 6504 6553 6554
refl 6529
law 6556
subst 6532 6528 6504 6555 6557
spec 6444 6489 6445
subst 6527 6529 6505 6558 6559
refl 6523
law 6561
subst 6526 6522 6505 6560 6562
spec 6462 6490 6463
subst 6503 6523 6506 6563 6564
subst 6503 6506 6326 6521 6565
refl 6499
law 6567
subst 6502 6498 6326 6566 6568
spec 6472 6490 6473
subst 6497 6499 6327 6569 6570
* 3062 5837
+ 6476 6572
* 3062 5840
+ 6479 6574
= 6575 1
+ 5837 6572
+ 5840 6574
= 6578 6470
= 6574 1
+ 5837 5837
+ 5840 5840
= 6582 1
+ 5836 5837
+ 5 6584
+ 5839 5840
+ 17 6586
= 6587 25
= 6586 1
+ 5 6487
+ 3304 6590
spec 6365 6487 6371
+ 5821 5837
+ 3304 6593
+ 1064 5840
+ 1069 6595
= 6596 3472
= 6595 1
+ 5821 5836
+ 5 6599
+ 1064 5839
+ 17 6601
= 6602 25
spec 6420 5821 6427
refl 6600
law 6605
subst 6603 6599 6487 6604 6606
spec 6444 5836 6445
subst 6598 6600 6590 6607 6608
refl 6594
law 6610
subst 6597 6593 6590 6609 6611
spec 6462 5837 6463
subst 6589 6594 6591 6612 6613
subst 6589 6591 6489 6592 6614
refl 6585
law 6616
subst 6588 6584 6489 6615 6617
spec 6472 5837 6473
subst 6583 6585 6490 6618 6619
+ 6476 6476
+ 6479 6479
= 6622 1
+ 5837 6476
+ 5840 6479
= 6625 6470
= 6479 1
* 51 5836
+ 3419 6628
* 51 5839
+ 4038 6630
= 6631 1
+ 5 6628
+ 17 6630
= 6634 25
= 6630 1
* 51 5821
+ 3490 6637
* 51 1064
+ 3492 6639
= 6640 1
+ 3304 6637
+ 1069 6639
= 6643 3472
spec 56 5821 1749
refl 6642
law 6646
subst 6644 6637 5821 6645 6647
+ 1 6639
= 6640 6649
refl 6638
law 6651
subst 6650 3490 3304 3498 6652
subst 6641 6642 5836 6648 6653
* 51 3472
+ 3492 55
= 6655 6656
spec 3422 3304 3423
spec 6657 5821 6658
subst 6636 6638 5836 6654 6659
refl 6633
law 6661
subst 6635 6628 5836 6660 6662
+ 1 6630
= 6631 6664
refl 6629
law 6666
subst 6665 3419 5 5484 6667
subst 6632 6633 5837 6663 6668
* 51 25
+ 4038 55
= 6670 6671
spec 3422 5 3423
spec 6672 5836 6673
subst 6627 6629 5837 6669 6674
refl 6624
law 6676
subst 6626 6476 5837 6675 6677
+ 1 6479
= 6622 6679
refl 6621
law 6681
subst 6680 6476 5837 6675 6682
subst 6623 6624 6581 6678 6683
spec 3438 5837 3444
subst 6580 6621 6581 6684 6685
subst 6580 6581 6490 6620 6686
refl 6577
law 6688
subst 6579 6572 6490 6687 6689
+ 1 6574
= 6575 6691
refl 6573
law 6693
subst 6692 6476 5837 6675 6694
subst 6576 6577 6491 6690 6695
* 3063 1
+ 55 3436
= 6697 6698
spec 3442 3062 3443
spec 6699 5837 6700
subst 6486 6573 6491 6696 6701
subst 6486 6491 6327 6571 6702
refl 6483
law 6704
subst 6485 6477 6327 6703 6705
+ 1 6480
= 6481 6707
refl 6478
law 6709
subst 6708 6476 5837 6675 6710
subst 6482 6483 6328 6706 6711
* 3064 1
+ 55 6697
= 6713 6714
spec 3442 3063 3443
spec 6715 5837 6716
subst 6321 6478 6328 6712 6717
subst 6321 6328 5832 6475 6718
* 3064 5753
* 3064 5797
= 6721 6713
refl 6720
law 6723
subst 6722 5753 5837 6312 6724
* 1 5797
= 5819 6726
refl 5818
law 6728
subst 6727 1277 3064 3152 6729
subst 5820 6720 6319 6725 6730
subst 5820 6319 5832 6719 6731
subst 5820 5832 5815 6318 6732
+ 2167 5814
+ 2167 5818
= 6734 6735
+ 1 5816
+ 1 5819
= 6737 6738
= 5816 5819
imp 6739 6740
* 1277 2167
+ 1 6742
= 6743 13
= 6742 5
imp 6744 6745
all 6746
spec 46 5814 1749
spec 6747 5818 6748
spec 6741 2167 6749
+ 2405 5816
= 6751 1
+ 2167 2405
= 4207 1
= 4083 1
= 2167 1
* 5360 5360
+ 5376 51
* 6758 6758
= 6759 1
* 295 150
+ 6761 51
* 6762 6762
* 295 148
+ 6764 51
* 6765 6765
= 6766 1
+ 127 150
+ 6768 51
* 6769 5
* 1277 6770
+ 6759 6771
+ 142 148
+ 6773 51
* 6774 17
* 1277 6775
+ 266 6776
+ 2405 5819
= 6777 6778
+ 5390 51
= 1 6780
refl 6758
law 6782
subst 6781 6758 1045 1749 6783
+ 143 51
* 6785 17
* 1277 6786
+ 2405 6787
= 6788 6778
= 1 148
refl 150
law 6791
subst 6790 150 17 1749 6792
refl 6735
law 6794
subst 6789 17 150 6793 6795
subst 6779 1045 6758 6784 6796
+ 1377 1377
+ 1377 6798
+ 1377 6799
+ 127 6800
+ 127 6801
+ 127 6802
+ 127 6803
+ 5821 6804
+ 5821 6805
+ 5821 6806
+ 5821 6807
+ 5821 6808
+ 5821 6809
+ 5821 6810
+ 5821 6811
+ 273 6812
+ 273 6813
+ 273 6814
+ 273 6815
+ 5 6816
+ 5 6817
+ 5 6818
+ 5 6819
+ 51 6820
* 6780 6780
+ 6822 6776
= 1 6823
= 6823 1
+ 51 6804
+ 5821 5824
+ 5821 6827
+ 5821 6828
+ 5821 6829
+ 273 6830
+ 273 6831
+ 273 6832
+ 273 6833
+ 5 6834
+ 5 6835
+ 5 6836
+ 5 6837
+ 6826 6838
+ 1376 1376
+ 1376 6840
+ 1376 6841
+ 142 6842
+ 142 6843
+ 142 6844
+ 142 6845
+ 51 6846
+ 1064 5851
+ 1064 6848
+ 1064 6849
+ 1064 6850
+ 285 6851
+ 285 6852
+ 285 6853
+ 285 6854
+ 17 6855
+ 17 6856
+ 17 6857
+ 17 6858
+ 6847 6859
= 6860 1
+ 6804 6838
+ 51 6862
+ 6846 6859
+ 51 6864
= 6865 249
= 6864 1
+ 5821 6803
+ 5821 6868
+ 5821 6869
+ 5821 6870
+ 5821 6871
+ 5821 6872
+ 5821 6873
+ 5821 6874
+ 273 6875
+ 273 6876
+ 273 6877
+ 273 6878
+ 5 6879
+ 5 6880
+ 5 6881
+ 5 6882
+ 127 6883
+ 1064 6845
+ 1064 6885
+ 1064 6886
+ 1064 6887
+ 1064 6888
+ 1064 6889
+ 1064 6890
+ 1064 6891
+ 285 6892
+ 285 6893
+ 285 6894
+ 285 6895
+ 17 6896
+ 17 6897
+ 17 6898
+ 17 6899
+ 142 6900
= 6901 1
+ 127 6882
+ 5 6903
+ 142 6899
+ 17 6905
= 6906 25
= 6905 1
+ 127 6881
+ 5 6909
+ 142 6898
+ 17 6911
= 6912 25
= 6911 1
+ 127 6880
+ 5 6915
+ 142 6897
+ 17 6917
= 6918 25
= 6917 1
+ 127 6879
+ 5 6921
+ 142 6896
+ 17 6923
= 6924 25
= 6923 1
+ 127 6878
+ 273 6927
+ 142 6895
+ 285 6929
= 6930 504
= 6929 1
+ 127 6877
+ 273 6933
+ 142 6894
+ 285 6935
= 6936 504
= 6935 1
+ 127 6876
+ 273 6939
+ 142 6893
+ 285 6941
= 6942 504
= 6941 1
+ 127 6875
+ 273 6945
+ 142 6892
+ 285 6947
= 6948 504
= 6947 1
+ 127 6874
+ 5821 6951
+ 142 6891
+ 1064 6953
= 6954 5975
= 6953 1
+ 127 6873
+ 5821 6957
+ 142 6890
+ 1064 6959
= 6960 5975
= 6959 1
+ 127 6872
+ 5821 6963
+ 142 6889
+ 1064 6965
= 6966 5975
= 6965 1
+ 127 6871
+ 5821 6969
+ 142 6888
+ 1064 6971
= 6972 5975
= 6971 1
+ 127 6870
+ 5821 6975
+ 142 6887
+ 1064 6977
= 6978 5975
= 6977 1
+ 127 6869
+ 5821 6981
+ 142 6886
+ 1064 6983
= 6984 5975
= 6983 1
+ 127 6868
+ 5821 6987
+ 142 6885
+ 1064 6989
= 6990 5975
+ 142 5975
+ 1064 143
= 6992 6993
+ 765 8
+ 5 3999
= 6995 6996
all 6997
spec 34 127 1749
spec 6998 5821 6999
spec 6994 6803 7000
refl 6988
law 7002
subst 6991 6987 6805 7001 7003
spec 6994 6868 7000
subst 6986 6988 6806 7004 7005
refl 6982
law 7007
subst 6985 6981 6806 7006 7008
spec 6994 6869 7000
subst 6980 6982 6807 7009 7010
refl 6976
law 7012
subst 6979 6975 6807 7011 7013
spec 6994 6870 7000
subst 6974 6976 6808 7014 7015
refl 6970
law 7017
subst 6973 6969 6808 7016 7018
spec 6994 6871 7000
subst 6968 6970 6809 7019 7020
refl 6964
law 7022
subst 6967 6963 6809 7021 7023
spec 6994 6872 7000
subst 6962 6964 6810 7024 7025
refl 6958
law 7027
subst 6961 6957 6810 7026 7028
spec 6994 6873 7000
subst 6956 6958 6811 7029 7030
refl 6952
law 7032
subst 6955 6951 6811 7031 7033
spec 6994 6874 7000
subst 6950 6952 6812 7034 7035
refl 6946
law 7037
subst 6949 6945 6812 7036 7038
+ 142 504
+ 285 143
= 7040 7041
spec 6998 273 6999
spec 7042 6875 7043
subst 6944 6946 6813 7039 7044
refl 6940
law 7046
subst 6943 6939 6813 7045 7047
spec 7042 6876 7043
subst 6938 6940 6814 7048 7049
refl 6934
law 7051
subst 6937 6933 6814 7050 7052
spec 7042 6877 7043
subst 6932 6934 6815 7053 7054
refl 6928
law 7056
subst 6931 6927 6815 7055 7057
spec 7042 6878 7043
subst 6926 6928 6816 7058 7059
refl 6922
law 7061
subst 6925 6921 6816 7060 7062
+ 142 25
+ 17 143
= 7064 7065
spec 6998 5 6999
spec 7066 6879 7067
subst 6920 6922 6817 7063 7068
refl 6916
law 7070
subst 6919 6915 6817 7069 7071
spec 7066 6880 7067
subst 6914 6916 6818 7072 7073
refl 6910
law 7075
subst 6913 6909 6818 7074 7076
spec 7066 6881 7067
subst 6908 6910 6819 7077 7078
refl 6904
law 7080
subst 6907 6903 6819 7079 7081
spec 7066 6882 7067
subst 6902 6904 6820 7082 7083
+ 6803 6838
+ 127 7085
+ 6845 6859
+ 142 7087
= 7088 143
= 7087 1
+ 5821 6802
+ 5821 7091
+ 5821 7092
+ 5821 7093
+ 5821 7094
+ 5821 7095
+ 5821 7096
+ 5821 7097
+ 273 7098
+ 273 7099
+ 273 7100
+ 273 7101
+ 5 7102
+ 5 7103
+ 5 7104
+ 5 7105
+ 127 7106
+ 1064 6844
+ 1064 7108
+ 1064 7109
+ 1064 7110
+ 1064 7111
+ 1064 7112
+ 1064 7113
+ 1064 7114
+ 285 7115
+ 285 7116
+ 285 7117
+ 285 7118
+ 17 7119
+ 17 7120
+ 17 7121
+ 17 7122
+ 142 7123
= 7124 1
+ 127 7105
+ 5 7126
+ 142 7122
+ 17 7128
= 7129 25
= 7128 1
+ 127 7104
+ 5 7132
+ 142 7121
+ 17 7134
= 7135 25
= 7134 1
+ 127 7103
+ 5 7138
+ 142 7120
+ 17 7140
= 7141 25
= 7140 1
+ 127 7102
+ 5 7144
+ 142 7119
+ 17 7146
= 7147 25
= 7146 1
+ 127 7101
+ 273 7150
+ 142 7118
+ 285 7152
= 7153 504
= 7152 1
+ 127 7100
+ 273 7156
+ 142 7117
+ 285 7158
= 7159 504
= 7158 1
+ 127 7099
+ 273 7162
+ 142 7116
+ 285 7164
= 7165 504
= 7164 1
+ 127 7098
+ 273 7168
+ 142 7115
+ 285 7170
= 7171 504
= 7170 1
+ 127 7097
+ 5821 7174
+ 142 7114
+ 1064 7176
= 7177 5975
= 7176 1
+ 127 7096
+ 5821 7180
+ 142 7113
+ 1064 7182
= 7183 5975
= 7182 1
+ 127 7095
+ 5821 7186
+ 142 7112
+ 1064 7188
= 7189 5975
= 7188 1
+ 127 7094
+ 5821 7192
+ 142 7111
+ 1064 7194
= 7195 5975
= 7194 1
+ 127 7093
+ 5821 7198
+ 142 7110
+ 1064 7200
= 7201 5975
= 7200 1
+ 127 7092
+ 5821 7204
+ 142 7109
+ 1064 7206
= 7207 5975
= 7206 1
+ 127 7091
+ 5821 7210
+ 142 7108
+ 1064 7212
= 7213 5975
spec 6994 6802 7000
refl 7211
law 7216
subst 7214 7210 6868 7215 7217
spec 6994 7091 7000
subst 7209 7211 6869 7218 7219
refl 7205
law 7221
subst 7208 7204 6869 7220 7222
spec 6994 7092 7000
subst 7203 7205 6870 7223 7224
refl 7199
law 7226
subst 7202 7198 6870 7225 7227
spec 6994 7093 7000
subst 7197 7199 6871 7228 7229
refl 7193
law 7231
subst 7196 7192 6871 7230 7232
spec 6994 7094 7000
subst 7191 7193 6872 7233 7234
refl 7187
law 7236
subst 7190 7186 6872 7235 7237
spec 6994 7095 7000
subst 7185 7187 6873 7238 7239
refl 7181
law 7241
subst 7184 7180 6873 7240 7242
spec 6994 7096 7000
subst 7179 7181 6874 7243 7244
refl 7175
law 7246
subst 7178 7174 6874 7245 7247
spec 6994 7097 7000
subst 7173 7175 6875 7248 7249
refl 7169
law 7251
subst 7172 7168 6875 7250 7252
spec 7042 7098 7043
subst 7167 7169 6876 7253 7254
refl 7163
law 7256
subst 7166 7162 6876 7255 7257
spec 7042 7099 7043
subst 7161 7163 6877 7258 7259
refl 7157
law 7261
subst 7160 7156 6877 7260 7262
spec 7042 7100 7043
subst 7155 7157 6878 7263 7264
refl 7151
law 7266
subst 7154 7150 6878 7265 7267
spec 7042 7101 7043
subst 7149 7151 6879 7268 7269
refl 7145
law 7271
subst 7148 7144 6879 7270 7272
spec 7066 7102 7067
subst 7143 7145 6880 7273 7274
refl 7139
law 7276
subst 7142 7138 6880 7275 7277
spec 7066 7103 7067
subst 7137 7139 6881 7278 7279
refl 7133
law 7281
subst 7136 7132 6881 7280 7282
spec 7066 7104 7067
subst 7131 7133 6882 7283 7284
refl 7127
law 7286
subst 7130 7126 6882 7285 7287
spec 7066 7105 7067
subst 7125 7127 6883 7288 7289
+ 6802 6838
+ 127 7291
+ 6844 6859
+ 142 7293
= 7294 143
= 7293 1
+ 5821 6801
+ 5821 7297
+ 5821 7298
+ 5821 7299
+ 5821 7300
+ 5821 7301
+ 5821 7302
+ 5821 7303
+ 273 7304
+ 273 7305
+ 273 7306
+ 273 7307
+ 5 7308
+ 5 7309
+ 5 7310
+ 5 7311
+ 127 7312
+ 1064 6843
+ 1064 7314
+ 1064 7315
+ 1064 7316
+ 1064 7317
+ 1064 7318
+ 1064 7319
+ 1064 7320
+ 285 7321
+ 285 7322
+ 285 7323
+ 285 7324
+ 17 7325
+ 17 7326
+ 17 7327
+ 17 7328
+ 142 7329
= 7330 1
+ 127 7311
+ 5 7332
+ 142 7328
+ 17 7334
= 7335 25
= 7334 1
+ 127 7310
+ 5 7338
+ 142 7327
+ 17 7340
= 7341 25
= 7340 1
+ 127 7309
+ 5 7344
+ 142 7326
+ 17 7346
= 7347 25
= 7346 1
+ 127 7308
+ 5 7350
+ 142 7325
+ 17 7352
= 7353 25
= 7352 1
+ 127 7307
+ 273 7356
+ 142 7324
+ 285 7358
= 7359 504
= 7358 1
+ 127 7306
+ 273 7362
+ 142 7323
+ 285 7364
= 7365 504
= 7364 1
+ 127 7305
+ 273 7368
+ 142 7322
+ 285 7370
= 7371 504
= 7370 1
+ 127 7304
+ 273 7374
+ 142 7321
+ 285 7376
= 7377 504
= 7376 1
+ 127 7303
+ 5821 7380
+ 142 7320
+ 1064 7382
= 7383 5975
= 7382 1
+ 127 7302
+ 5821 7386
+ 142 7319
+ 1064 7388
= 7389 5975
= 7388 1
+ 127 7301
+ 5821 7392
+ 142 7318
+ 1064 7394
= 7395 5975
= 7394 1
+ 127 7300
+ 5821 7398
+ 142 7317
+ 1064 7400
= 7401 5975
= 7400 1
+ 127 7299
+ 5821 7404
+ 142 7316
+ 1064 7406
= 7407 5975
= 7406 1
+ 127 7298
+ 5821 7410
+ 142 7315
+ 1064 7412
= 7413 5975
= 7412 1
+ 127 7297
+ 5821 7416
+ 142 7314
+ 1064 7418
= 7419 5975
spec 6994 6801 7000
refl 7417
law 7422
subst 7420 7416 7091 7421 7423
spec 6994 7297 7000
subst 7415 7417 7092 7424 7425
refl 7411
law 7427
subst 7414 7410 7092 7426 7428
spec 6994 7298 7000
subst 7409 7411 7093 7429 7430
refl 7405
law 7432
subst 7408 7404 7093 7431 7433
spec 6994 7299 7000
subst 7403 7405 7094 7434 7435
refl 7399
law 7437
subst 7402 7398 7094 7436 7438
spec 6994 7300 7000
subst 7397 7399 7095 7439 7440
refl 7393
law 7442
subst 7396 7392 7095 7441 7443
spec 6994 7301 7000
subst 7391 7393 7096 7444 7445
refl 7387
law 7447
subst 7390 7386 7096 7446 7448
spec 6994 7302 7000
subst 7385 7387 7097 7449 7450
refl 7381
law 7452
subst 7384 7380 7097 7451 7453
spec 6994 7303 7000
subst 7379 7381 7098 7454 7455
refl 7375
law 7457
subst 7378 7374 7098 7456 7458
spec 7042 7304 7043
subst 7373 7375 7099 7459 7460
refl 7369
law 7462
subst 7372 7368 7099 7461 7463
spec 7042 7305 7043
subst 7367 7369 7100 7464 7465
refl 7363
law 7467
subst 7366 7362 7100 7466 7468
spec 7042 7306 7043
subst 7361 7363 7101 7469 7470
refl 7357
law 7472
subst 7360 7356 7101 7471 7473
spec 7042 7307 7043
subst 7355 7357 7102 7474 7475
refl 7351
law 7477
subst 7354 7350 7102 7476 7478
spec 7066 7308 7067
subst 7349 7351 7103 7479 7480
refl 7345
law 7482
subst 7348 7344 7103 7481 7483
spec 7066 7309 7067
subst 7343 7345 7104 7484 7485
refl 7339
law 7487
subst 7342 7338 7104 7486 7488
spec 7066 7310 7067
subst 7337 7339 7105 7489 7490
refl 7333
law 7492
subst 7336 7332 7105 7491 7493
spec 7066 7311 7067
subst 7331 7333 7106 7494 7495
+ 6801 6838
+ 127 7497
+ 6843 6859
+ 142 7499
= 7500 143
= 7499 1
+ 5821 6800
+ 5821 7503
+ 5821 7504
+ 5821 7505
+ 5821 7506
+ 5821 7507
+ 5821 7508
+ 5821 7509
+ 273 7510
+ 273 7511
+ 273 7512
+ 273 7513
+ 5 7514
+ 5 7515
+ 5 7516
+ 5 7517
+ 127 7518
+ 1064 6842
+ 1064 7520
+ 1064 7521
+ 1064 7522
+ 1064 7523
+ 1064 7524
+ 1064 7525
+ 1064 7526
+ 285 7527
+ 285 7528
+ 285 7529
+ 285 7530
+ 17 7531
+ 17 7532
+ 17 7533
+ 17 7534
+ 142 7535
= 7536 1
+ 127 7517
+ 5 7538
+ 142 7534
+ 17 7540
= 7541 25
= 7540 1
+ 127 7516
+ 5 7544
+ 142 7533
+ 17 7546
= 7547 25
= 7546 1
+ 127 7515
+ 5 7550
+ 142 7532
+ 17 7552
= 7553 25
= 7552 1
+ 127 7514
+ 5 7556
+ 142 7531
+ 17 7558
= 7559 25
= 7558 1
+ 127 7513
+ 273 7562
+ 142 7530
+ 285 7564
= 7565 504
= 7564 1
+ 127 7512
+ 273 7568
+ 142 7529
+ 285 7570
= 7571 504
= 7570 1
+ 127 7511
+ 273 7574
+ 142 7528
+ 285 7576
= 7577 504
= 7576 1
+ 127 7510
+ 273 7580
+ 142 7527
+ 285 7582
= 7583 504
= 7582 1
+ 127 7509
+ 5821 7586
+ 142 7526
+ 1064 7588
= 7589 5975
= 7588 1
+ 127 7508
+ 5821 7592
+ 142 7525
+ 1064 7594
= 7595 5975
= 7594 1
+ 127 7507
+ 5821 7598
+ 142 7524
+ 1064 7600
= 7601 5975
= 7600 1
+ 127 7506
+ 5821 7604
+ 142 7523
+ 1064 7606
= 7607 5975
= 7606 1
+ 127 7505
+ 5821 7610
+ 142 7522
+ 1064 7612
= 7613 5975
= 7612 1
+ 127 7504
+ 5821 7616
+ 142 7521
+ 1064 7618
= 7619 5975
= 7618 1
+ 127 7503
+ 5821 7622
+ 142 7520
+ 1064 7624
= 7625 5975
spec 6994 6800 7000
refl 7623
law 7628
subst 7626 7622 7297 7627 7629
spec 6994 7503 7000
subst 7621 7623 7298 7630 7631
refl 7617
law 7633
subst 7620 7616 7298 7632 7634
spec 6994 7504 7000
subst 7615 7617 7299 7635 7636
refl 7611
law 7638
subst 7614 7610 7299 7637 7639
spec 6994 7505 7000
subst 7609 7611 7300 7640 7641
refl 7605
law 7643
subst 7608 7604 7300 7642 7644
spec 6994 7506 7000
subst 7603 7605 7301 7645 7646
refl 7599
law 7648
subst 7602 7598 7301 7647 7649
spec 6994 7507 7000
subst 7597 7599 7302 7650 7651
refl 7593
law 7653
subst 7596 7592 7302 7652 7654
spec 6994 7508 7000
subst 7591 7593 7303 7655 7656
refl 7587
law 7658
subst 7590 7586 7303 7657 7659
spec 6994 7509 7000
subst 7585 7587 7304 7660 7661
refl 7581
law 7663
subst 7584 7580 7304 7662 7664
spec 7042 7510 7043
subst 7579 7581 7305 7665 7666
refl 7575
law 7668
subst 7578 7574 7305 7667 7669
spec 7042 7511 7043
subst 7573 7575 7306 7670 7671
refl 7569
law 7673
subst 7572 7568 7306 7672 7674
spec 7042 7512 7043
subst 7567 7569 7307 7675 7676
refl 7563
law 7678
subst 7566 7562 7307 7677 7679
spec 7042 7513 7043
subst 7561 7563 7308 7680 7681
refl 7557
law 7683
subst 7560 7556 7308 7682 7684
spec 7066 7514 7067
subst 7555 7557 7309 7685 7686
refl 7551
law 7688
subst 7554 7550 7309 7687 7689
spec 7066 7515 7067
subst 7549 7551 7310 7690 7691
refl 7545
law 7693
subst 7548 7544 7310 7692 7694
spec 7066 7516 7067
subst 7543 7545 7311 7695 7696
refl 7539
law 7698
subst 7542 7538 7311 7697 7699
spec 7066 7517 7067
subst 7537 7539 7312 7700 7701
+ 6800 6838
+ 127 7703
+ 6842 6859
+ 142 7705
= 7706 143
= 7705 1
+ 5821 6799
+ 5821 7709
+ 5821 7710
+ 5821 7711
+ 5821 7712
+ 5821 7713
+ 5821 7714
+ 5821 7715
+ 273 7716
+ 273 7717
+ 273 7718
+ 273 7719
+ 5 7720
+ 5 7721
+ 5 7722
+ 5 7723
+ 1377 7724
+ 1064 6841
+ 1064 7726
+ 1064 7727
+ 1064 7728
+ 1064 7729
+ 1064 7730
+ 1064 7731
+ 1064 7732
+ 285 7733
+ 285 7734
+ 285 7735
+ 285 7736
+ 17 7737
+ 17 7738
+ 17 7739
+ 17 7740
+ 1376 7741
= 7742 1
+ 1377 7723
+ 5 7744
+ 1376 7740
+ 17 7746
= 7747 25
= 7746 1
+ 1377 7722
+ 5 7750
+ 1376 7739
+ 17 7752
= 7753 25
= 7752 1
+ 1377 7721
+ 5 7756
+ 1376 7738
+ 17 7758
= 7759 25
= 7758 1
+ 1377 7720
+ 5 7762
+ 1376 7737
+ 17 7764
= 7765 25
= 7764 1
+ 1377 7719
+ 273 7768
+ 1376 7736
+ 285 7770
= 7771 504
= 7770 1
+ 1377 7718
+ 273 7774
+ 1376 7735
+ 285 7776
= 7777 504
= 7776 1
+ 1377 7717
+ 273 7780
+ 1376 7734
+ 285 7782
= 7783 504
= 7782 1
+ 1377 7716
+ 273 7786
+ 1376 7733
+ 285 7788
= 7789 504
= 7788 1
+ 1377 7715
+ 5821 7792
+ 1376 7732
+ 1064 7794
= 7795 5975
= 7794 1
+ 1377 7714
+ 5821 7798
+ 1376 7731
+ 1064 7800
= 7801 5975
= 7800 1
+ 1377 7713
+ 5821 7804
+ 1376 7730
+ 1064 7806
= 7807 5975
= 7806 1
+ 1377 7712
+ 5821 7810
+ 1376 7729
+ 1064 7812
= 7813 5975
= 7812 1
+ 1377 7711
+ 5821 7816
+ 1376 7728
+ 1064 7818
= 7819 5975
= 7818 1
+ 1377 7710
+ 5821 7822
+ 1376 7727
+ 1064 7824
= 7825 5975
= 7824 1
+ 1377 7709
+ 5821 7828
+ 1376 7726
+ 1064 7830
= 7831 5975
+ 1376 5975
+ 1064 5579
= 7833 7834
+ 2122 8
+ 5 5594
= 7836 7837
all 7838
spec 34 1377 1749
spec 7839 5821 7840
spec 7835 6799 7841
refl 7829
law 7843
subst 7832 7828 7503 7842 7844
spec 7835 7709 7841
subst 7827 7829 7504 7845 7846
refl 7823
law 7848
subst 7826 7822 7504 7847 7849
spec 7835 7710 7841
subst 7821 7823 7505 7850 7851
refl 7817
law 7853
subst 7820 7816 7505 7852 7854
spec 7835 7711 7841
subst 7815 7817 7506 7855 7856
refl 7811
law 7858
subst 7814 7810 7506 7857 7859
spec 7835 7712 7841
subst 7809 7811 7507 7860 7861
refl 7805
law 7863
subst 7808 7804 7507 7862 7864
spec 7835 7713 7841
subst 7803 7805 7508 7865 7866
refl 7799
law 7868
subst 7802 7798 7508 7867 7869
spec 7835 7714 7841
subst 7797 7799 7509 7870 7871
refl 7793
law 7873
subst 7796 7792 7509 7872 7874
spec 7835 7715 7841
subst 7791 7793 7510 7875 7876
refl 7787
law 7878
subst 7790 7786 7510 7877 7879
+ 1376 504
+ 285 5579
= 7881 7882
spec 7839 273 7840
spec 7883 7716 7884
subst 7785 7787 7511 7880 7885
refl 7781
law 7887
subst 7784 7780 7511 7886 7888
spec 7883 7717 7884
subst 7779 7781 7512 7889 7890
refl 7775
law 7892
subst 7778 7774 7512 7891 7893
spec 7883 7718 7884
subst 7773 7775 7513 7894 7895
refl 7769
law 7897
subst 7772 7768 7513 7896 7898
spec 7883 7719 7884
subst 7767 7769 7514 7899 7900
refl 7763
law 7902
subst 7766 7762 7514 7901 7903
+ 1376 25
+ 17 5579
= 7905 7906
spec 7839 5 7840
spec 7907 7720 7908
subst 7761 7763 7515 7904 7909
refl 7757
law 7911
subst 7760 7756 7515 7910 7912
spec 7907 7721 7908
subst 7755 7757 7516 7913 7914
refl 7751
law 7916
subst 7754 7750 7516 7915 7917
spec 7907 7722 7908
subst 7749 7751 7517 7918 7919
refl 7745
law 7921
subst 7748 7744 7517 7920 7922
spec 7907 7723 7908
subst 7743 7745 7518 7923 7924
+ 6799 6838
+ 1377 7926
+ 6841 6859
+ 1376 7928
= 7929 5579
= 7928 1
+ 5821 6798
+ 5821 7932
+ 5821 7933
+ 5821 7934
+ 5821 7935
+ 5821 7936
+ 5821 7937
+ 5821 7938
+ 273 7939
+ 273 7940
+ 273 7941
+ 273 7942
+ 5 7943
+ 5 7944
+ 5 7945
+ 5 7946
+ 1377 7947
+ 1064 6840
+ 1064 7949
+ 1064 7950
+ 1064 7951
+ 1064 7952
+ 1064 7953
+ 1064 7954
+ 1064 7955
+ 285 7956
+ 285 7957
+ 285 7958
+ 285 7959
+ 17 7960
+ 17 7961
+ 17 7962
+ 17 7963
+ 1376 7964
= 7965 1
+ 1377 7946
+ 5 7967
+ 1376 7963
+ 17 7969
= 7970 25
= 7969 1
+ 1377 7945
+ 5 7973
+ 1376 7962
+ 17 7975
= 7976 25
= 7975 1
+ 1377 7944
+ 5 7979
+ 1376 7961
+ 17 7981
= 7982 25
= 7981 1
+ 1377 7943
+ 5 7985
+ 1376 7960
+ 17 7987
= 7988 25
= 7987 1
+ 1377 7942
+ 273 7991
+ 1376 7959
+ 285 7993
= 7994 504
= 7993 1
+ 1377 7941
+ 273 7997
+ 1376 7958
+ 285 7999
= 8000 504
= 7999 1
+ 1377 7940
+ 273 8003
+ 1376 7957
+ 285 8005
= 8006 504
= 8005 1
+ 1377 7939
+ 273 8009
+ 1376 7956
+ 285 8011
= 8012 504
= 8011 1
+ 1377 7938
+ 5821 8015
+ 1376 7955
+ 1064 8017
= 8018 5975
= 8017 1
+ 1377 7937
+ 5821 8021
+ 1376 7954
+ 1064 8023
= 8024 5975
= 8023 1
+ 1377 7936
+ 5821 8027
+ 1376 7953
+ 1064 8029
= 8030 5975
= 8029 1
+ 1377 7935
+ 5821 8033
+ 1376 7952
+ 1064 8035
= 8036 5975
= 8035 1
+ 1377 7934
+ 5821 8039
+ 1376 7951
+ 1064 8041
= 8042 5975
= 8041 1
+ 1377 7933
+ 5821 8045
+ 1376 7950
+ 1064 8047
= 8048 5975
= 8047 1
+ 1377 7932
+ 5821 8051
+ 1376 7949
+ 1064 8053
= 8054 5975
spec 7835 6798 7841
refl 8052
law 8057
subst 8055 8051 7709 8056 8058
spec 7835 7932 7841
subst 8050 8052 7710 8059 8060
refl 8046
law 8062
subst 8049 8045 7710 8061 8063
spec 7835 7933 7841
subst 8044 8046 7711 8064 8065
refl 8040
law 8067
subst 8043 8039 7711 8066 8068
spec 7835 7934 7841
subst 8038 8040 7712 8069 8070
refl 8034
law 8072
subst 8037 8033 7712 8071 8073
spec 7835 7935 7841
subst 8032 8034 7713 8074 8075
refl 8028
law 8077
subst 8031 8027 7713 8076 8078
spec 7835 7936 7841
subst 8026 8028 7714 8079 8080
refl 8022
law 8082
subst 8025 8021 7714 8081 8083
spec 7835 7937 7841
subst 8020 8022 7715 8084 8085
refl 8016
law 8087
subst 8019 8015 7715 8086 8088
spec 7835 7938 7841
subst 8014 8016 7716 8089 8090
refl 8010
law 8092
subst 8013 8009 7716 8091 8093
spec 7883 7939 7884
subst 8008 8010 7717 8094 8095
refl 8004
law 8097
subst 8007 8003 7717 8096 8098
spec 7883 7940 7884
subst 8002 8004 7718 8099 8100
refl 7998
law 8102
subst 8001 7997 7718 8101 8103
spec 7883 7941 7884
subst 7996 7998 7719 8104 8105
refl 7992
law 8107
subst 7995 7991 7719 8106 8108
spec 7883 7942 7884
subst 7990 7992 7720 8109 8110
refl 7986
law 8112
subst 7989 7985 7720 8111 8113
spec 7907 7943 7908
subst 7984 7986 7721 8114 8115
refl 7980
law 8117
subst 7983 7979 7721 8116 8118
spec 7907 7944 7908
subst 7978 7980 7722 8119 8120
refl 7974
law 8122
subst 7977 7973 7722 8121 8123
spec 7907 7945 7908
subst 7972 7974 7723 8124 8125
refl 7968
law 8127
subst 7971 7967 7723 8126 8128
spec 7907 7946 7908
subst 7966 7968 7724 8129 8130
+ 6798 6838
+ 1377 8132
+ 6840 6859
+ 1376 8134
= 8135 5579
= 8134 1
+ 5821 1377
+ 5821 8138
+ 5821 8139
+ 5821 8140
+ 5821 8141
+ 5821 8142
+ 5821 8143
+ 5821 8144
+ 273 8145
+ 273 8146
+ 273 8147
+ 273 8148
+ 5 8149
+ 5 8150
+ 5 8151
+ 5 8152
+ 1377 8153
+ 1064 1376
+ 1064 8155
+ 1064 8156
+ 1064 8157
+ 1064 8158
+ 1064 8159
+ 1064 8160
+ 1064 8161
+ 285 8162
+ 285 8163
+ 285 8164
+ 285 8165
+ 17 8166
+ 17 8167
+ 17 8168
+ 17 8169
+ 1376 8170
= 8171 1
+ 1377 8152
+ 5 8173
+ 1376 8169
+ 17 8175
= 8176 25
= 8175 1
+ 1377 8151
+ 5 8179
+ 1376 8168
+ 17 8181
= 8182 25
= 8181 1
+ 1377 8150
+ 5 8185
+ 1376 8167
+ 17 8187
= 8188 25
= 8187 1
+ 1377 8149
+ 5 8191
+ 1376 8166
+ 17 8193
= 8194 25
= 8193 1
+ 1377 8148
+ 273 8197
+ 1376 8165
+ 285 8199
= 8200 504
= 8199 1
+ 1377 8147
+ 273 8203
+ 1376 8164
+ 285 8205
= 8206 504
= 8205 1
+ 1377 8146
+ 273 8209
+ 1376 8163
+ 285 8211
= 8212 504
= 8211 1
+ 1377 8145
+ 273 8215
+ 1376 8162
+ 285 8217
= 8218 504
= 8217 1
+ 1377 8144
+ 5821 8221
+ 1376 8161
+ 1064 8223
= 8224 5975
= 8223 1
+ 1377 8143
+ 5821 8227
+ 1376 8160
+ 1064 8229
= 8230 5975
= 8229 1
+ 1377 8142
+ 5821 8233
+ 1376 8159
+ 1064 8235
= 8236 5975
= 8235 1
+ 1377 8141
+ 5821 8239
+ 1376 8158
+ 1064 8241
= 8242 5975
= 8241 1
+ 1377 8140
+ 5821 8245
+ 1376 8157
+ 1064 8247
= 8248 5975
= 8247 1
+ 1377 8139
+ 5821 8251
+ 1376 8156
+ 1064 8253
= 8254 5975
= 8253 1
+ 1377 8138
+ 5821 8257
+ 1376 8155
+ 1064 8259
= 8260 5975
spec 7835 1377 7841
refl 8258
law 8263
subst 8261 8257 7932 8262 8264
spec 7835 8138 7841
subst 8256 8258 7933 8265 8266
refl 8252
law 8268
subst 8255 8251 7933 8267 8269
spec 7835 8139 7841
subst 8250 8252 7934 8270 8271
refl 8246
law 8273
subst 8249 8245 7934 8272 8274
spec 7835 8140 7841
subst 8244 8246 7935 8275 8276
refl 8240
law 8278
subst 8243 8239 7935 8277 8279
spec 7835 8141 7841
subst 8238 8240 7936 8280 8281
refl 8234
law 8283
subst 8237 8233 7936 8282 8284
spec 7835 8142 7841
subst 8232 8234 7937 8285 8286
refl 8228
law 8288
subst 8231 8227 7937 8287 8289
spec 7835 8143 7841
subst 8226 8228 7938 8290 8291
refl 8222
law 8293
subst 8225 8221 7938 8292 8294
spec 7835 8144 7841
subst 8220 8222 7939 8295 8296
refl 8216
law 8298
subst 8219 8215 7939 8297 8299
spec 7883 8145 7884
subst 8214 8216 7940 8300 8301
refl 8210
law 8303
subst 8213 8209 7940 8302 8304
spec 7883 8146 7884
subst 8208 8210 7941 8305 8306
refl 8204
law 8308
subst 8207 8203 7941 8307 8309
spec 7883 8147 7884
subst 8202 8204 7942 8310 8311
refl 8198
law 8313
subst 8201 8197 7942 8312 8314
spec 7883 8148 7884
subst 8196 8198 7943 8315 8316
refl 8192
law 8318
subst 8195 8191 7943 8317 8319
spec 7907 8149 7908
subst 8190 8192 7944 8320 8321
refl 8186
law 8323
subst 8189 8185 7944 8322 8324
spec 7907 8150 7908
subst 8184 8186 7945 8325 8326
refl 8180
law 8328
subst 8183 8179 7945 8327 8329
spec 7907 8151 7908
subst 8178 8180 7946 8330 8331
refl 8174
law 8333
subst 8177 8173 7946 8332 8334
spec 7907 8152 7908
subst 8172 8174 7947 8335 8336
+ 1377 6838
+ 1377 8338
+ 1376 6859
+ 1376 8340
= 8341 5579
= 8340 1
+ 1377 6837
+ 5 8344
+ 1376 6858
+ 17 8346
= 8347 25
= 8346 1
+ 1377 6836
+ 5 8350
+ 1376 6857
+ 17 8352
= 8353 25
= 8352 1
+ 1377 6835
+ 5 8356
+ 1376 6856
+ 17 8358
= 8359 25
= 8358 1
+ 1377 6834
+ 5 8362
+ 1376 6855
+ 17 8364
= 8365 25
= 8364 1
+ 1377 6833
+ 273 8368
+ 1376 6854
+ 285 8370
= 8371 504
= 8370 1
+ 1377 6832
+ 273 8374
+ 1376 6853
+ 285 8376
= 8377 504
= 8376 1
+ 1377 6831
+ 273 8380
+ 1376 6852
+ 285 8382
= 8383 504
= 8382 1
+ 1377 6830
+ 273 8386
+ 1376 6851
+ 285 8388
= 8389 504
= 8388 1
+ 1377 6829
+ 5821 8392
+ 1376 6850
+ 1064 8394
= 8395 5975
= 8394 1
+ 1377 6828
+ 5821 8398
+ 1376 6849
+ 1064 8400
= 8401 5975
= 8400 1
+ 1377 6827
+ 5821 8404
+ 1376 6848
+ 1064 8406
= 8407 5975
= 8406 1
+ 1377 5824
+ 5821 8410
+ 1376 5851
+ 1064 8412
= 8413 5975
= 8412 1
+ 1377 5823
+ 5821 8416
+ 1376 5850
+ 1064 8418
= 8419 5975
= 8418 1
+ 1377 5822
+ 5821 8422
+ 1376 5849
+ 1064 8424
= 8425 5975
= 8424 1
+ 1377 5821
+ 5821 8428
+ 1376 1064
+ 1064 8430
= 8431 5975
+ 1 1376
= 5579 8433
spec 15 1377 1749
spec 8434 5821 8435
refl 8429
law 8437
subst 8432 8428 8138 8436 8438
spec 7835 5821 7841
subst 8427 8429 8139 8439 8440
refl 8423
law 8442
subst 8426 8422 8139 8441 8443
spec 7835 5822 7841
subst 8421 8423 8140 8444 8445
refl 8417
law 8447
subst 8420 8416 8140 8446 8448
spec 7835 5823 7841
subst 8415 8417 8141 8449 8450
refl 8411
law 8452
subst 8414 8410 8141 8451 8453
spec 7835 5824 7841
subst 8409 8411 8142 8454 8455
refl 8405
law 8457
subst 8408 8404 8142 8456 8458
spec 7835 6827 7841
subst 8403 8405 8143 8459 8460
refl 8399
law 8462
subst 8402 8398 8143 8461 8463
spec 7835 6828 7841
subst 8397 8399 8144 8464 8465
refl 8393
law 8467
subst 8396 8392 8144 8466 8468
spec 7835 6829 7841
subst 8391 8393 8145 8469 8470
refl 8387
law 8472
subst 8390 8386 8145 8471 8473
spec 7883 6830 7884
subst 8385 8387 8146 8474 8475
refl 8381
law 8477
subst 8384 8380 8146 8476 8478
spec 7883 6831 7884
subst 8379 8381 8147 8479 8480
refl 8375
law 8482
subst 8378 8374 8147 8481 8483
spec 7883 6832 7884
subst 8373 8375 8148 8484 8485
refl 8369
law 8487
subst 8372 8368 8148 8486 8488
spec 7883 6833 7884
subst 8367 8369 8149 8489 8490
refl 8363
law 8492
subst 8366 8362 8149 8491 8493
spec 7907 6834 7908
subst 8361 8363 8150 8494 8495
refl 8357
law 8497
subst 8360 8356 8150 8496 8498
spec 7907 6835 7908
subst 8355 8357 8151 8499 8500
refl 8351
law 8502
subst 8354 8350 8151 8501 8503
spec 7907 6836 7908
subst 8349 8351 8152 8504 8505
refl 8345
law 8507
subst 8348 8344 8152 8506 8508
spec 7907 6837 7908
subst 8343 8345 8153 8509 8510
refl 8339
law 8512
subst 8342 8338 8153 8511 8513
+ 6840 1
+ 1376 5579
= 8515 8516
+ 5230 1
= 8518 7836
all 8519
spec 23 1377 1749
spec 8520 1377 8521
spec 8517 6838 8522
subst 8137 8339 8154 8514 8523
subst 8137 8154 7947 8337 8524
refl 8133
law 8526
subst 8136 8132 7947 8525 8527
+ 6841 1
+ 1376 8515
= 8529 8530
spec 8520 6798 8521
spec 8531 6838 8532
subst 7931 8133 7948 8528 8533
subst 7931 7948 7724 8131 8534
refl 7927
law 8536
subst 7930 7926 7724 8535 8537
+ 6842 1
+ 1376 8529
= 8539 8540
spec 8520 6799 8521
spec 8541 6838 8542
subst 7708 7927 7725 8538 8543
subst 7708 7725 7518 7925 8544
refl 7704
law 8546
subst 7707 7703 7518 8545 8547
+ 6843 1
+ 142 8539
= 8549 8550
+ 765 5
+ 8552 1
= 8553 6995
all 8554
spec 23 127 1749
spec 8555 6800 8556
spec 8551 6838 8557
subst 7502 7704 7519 8548 8558
subst 7502 7519 7312 7702 8559
refl 7498
law 8561
subst 7501 7497 7312 8560 8562
+ 6844 1
+ 142 8549
= 8564 8565
spec 8555 6801 8556
spec 8566 6838 8567
subst 7296 7498 7313 8563 8568
subst 7296 7313 7106 7496 8569
refl 7292
law 8571
subst 7295 7291 7106 8570 8572
+ 6845 1
+ 142 8564
= 8574 8575
spec 8555 6802 8556
spec 8576 6838 8577
subst 7090 7292 7107 8573 8578
subst 7090 7107 6883 7290 8579
refl 7086
law 8581
subst 7089 7085 6883 8580 8582
+ 6846 1
+ 142 8574
= 8584 8585
spec 8555 6803 8556
spec 8586 6838 8587
subst 6867 7086 6884 8583 8588
subst 6867 6884 6820 7084 8589
refl 6863
law 8591
subst 6866 6862 6820 8590 8592
+ 6847 1
+ 51 8584
= 8594 8595
spec 3079 6804 3080
spec 8596 6838 8597
subst 6861 6863 6821 8593 8598
+ 6826 6771
+ 6847 6776
= 8601 8594
= 6776 1
+ 273 5822
+ 5 8604
* 3064 8605
+ 285 5849
+ 17 8607
* 3064 8608
= 8609 1
+ 273 6828
+ 273 8611
+ 273 8612
+ 5 8613
+ 5 8614
+ 5 8615
+ 8605 8616
+ 285 6849
+ 285 8618
+ 285 8619
+ 17 8620
+ 17 8621
+ 17 8622
+ 8608 8623
= 8624 1
+ 8604 8616
+ 5 8626
+ 8607 8623
+ 17 8628
= 8629 25
= 8628 1
+ 5 6833
+ 5 8632
+ 5 8633
+ 273 8634
+ 17 6854
+ 17 8636
+ 17 8637
+ 285 8638
= 8639 1
+ 273 8633
+ 5 8641
+ 285 8637
+ 17 8643
= 8644 25
= 8643 1
+ 273 8632
+ 5 8647
+ 285 8636
+ 17 8649
= 8650 25
+ 285 25
+ 17 504
= 8652 8653
+ 1377 8
+ 5 5092
= 8655 8656
all 8657
spec 34 273 1749
spec 8658 5 8659
spec 8654 6833 8660
refl 8648
law 8662
subst 8651 8647 6835 8661 8663
spec 8654 8632 8660
subst 8646 8648 6836 8664 8665
refl 8642
law 8667
subst 8645 8641 6836 8666 8668
spec 8654 8633 8660
subst 8640 8642 6837 8669 8670
+ 5822 8616
+ 273 8672
+ 5849 8623
+ 285 8674
= 8675 504
= 8674 1
+ 273 6829
+ 273 8678
+ 273 8679
+ 5 8680
+ 5 8681
+ 5 8682
+ 5821 8683
+ 285 6850
+ 285 8685
+ 285 8686
+ 17 8687
+ 17 8688
+ 17 8689
+ 1064 8690
= 8691 1
+ 5821 8682
+ 5 8693
+ 1064 8689
+ 17 8695
= 8696 25
= 8695 1
+ 5821 8681
+ 5 8699
+ 1064 8688
+ 17 8701
= 8702 25
= 8701 1
+ 5821 8680
+ 5 8705
+ 1064 8687
+ 17 8707
= 8708 25
= 8707 1
+ 5821 8679
+ 273 8711
+ 1064 8686
+ 285 8713
= 8714 504
= 8713 1
+ 5821 8678
+ 273 8717
+ 1064 8685
+ 285 8719
= 8720 504
+ 1064 504
+ 285 5975
= 8722 8723
spec 6425 273 6426
spec 8724 6829 8725
refl 8718
law 8727
subst 8721 8717 6831 8726 8728
spec 8724 8678 8725
subst 8716 8718 6832 8729 8730
refl 8712
law 8732
subst 8715 8711 6832 8731 8733
spec 8724 8679 8725
subst 8710 8712 6833 8734 8735
refl 8706
law 8737
subst 8709 8705 6833 8736 8738
spec 6444 8680 6445
subst 8704 8706 8632 8739 8740
refl 8700
law 8742
subst 8703 8699 8632 8741 8743
spec 6444 8681 6445
subst 8698 8700 8633 8744 8745
refl 8694
law 8747
subst 8697 8693 8633 8746 8748
spec 6444 8682 6445
subst 8692 8694 8634 8749 8750
+ 5821 8616
+ 5821 8752
+ 1064 8623
+ 1064 8754
= 8755 5975
= 8754 1
+ 5821 8615
+ 5 8758
+ 1064 8622
+ 17 8760
= 8761 25
= 8760 1
+ 5821 8614
+ 5 8764
+ 1064 8621
+ 17 8766
= 8767 25
= 8766 1
+ 5821 8613
+ 5 8770
+ 1064 8620
+ 17 8772
= 8773 25
= 8772 1
+ 5821 8612
+ 273 8776
+ 1064 8619
+ 285 8778
= 8779 504
= 8778 1
+ 5821 8611
+ 273 8782
+ 1064 8618
+ 285 8784
= 8785 504
spec 8724 6828 8725
refl 8783
law 8788
subst 8786 8782 8678 8787 8789
spec 8724 8611 8725
subst 8781 8783 8679 8790 8791
refl 8777
law 8793
subst 8780 8776 8679 8792 8794
spec 8724 8612 8725
subst 8775 8777 8680 8795 8796
refl 8771
law 8798
subst 8774 8770 8680 8797 8799
spec 6444 8613 6445
subst 8769 8771 8681 8800 8801
refl 8765
law 8803
subst 8768 8764 8681 8802 8804
spec 6444 8614 6445
subst 8763 8765 8682 8805 8806
refl 8759
law 8808
subst 8762 8758 8682 8807 8809
spec 6444 8615 6445
subst 8757 8759 8683 8810 8811
refl 8753
law 8813
subst 8756 8752 8683 8812 8814
+ 5849 1
+ 1064 5975
= 8816 8817
+ 6007 5
+ 8819 1
= 8820 6421
all 8821
spec 23 5821 1749
spec 8822 5821 8823
spec 8818 8616 8824
subst 8677 8753 8684 8815 8825
subst 8677 8684 8634 8751 8826
refl 8673
law 8828
subst 8676 8672 8634 8827 8829
+ 8607 1
+ 285 8816
= 8831 8832
+ 5068 1
= 8834 8655
all 8835
spec 23 273 1749
spec 8836 5822 8837
spec 8833 8616 8838
subst 8631 8673 8635 8830 8839
subst 8631 8635 6837 8671 8840
refl 8627
law 8842
subst 8630 8626 6837 8841 8843
+ 8608 1
+ 17 8831
= 8845 8846
spec 5874 8604 5875
spec 8847 8616 8848
subst 8625 8627 6838 8844 8849
* 51 8605
* 3063 8605
+ 8851 8852
* 51 8608
* 3063 8608
+ 8854 8855
= 8856 1
+ 8605 8852
+ 8608 8855
= 8859 8845
= 8855 1
+ 273 5824
+ 273 8862
+ 5 8863
+ 5 8864
+ 8605 8865
+ 285 5851
+ 285 8867
+ 17 8868
+ 17 8869
+ 8608 8870
= 8871 1
+ 8604 8865
+ 5 8873
+ 8607 8870
+ 17 8875
= 8876 25
= 8875 1
+ 5 8612
+ 5 8879
+ 273 8880
+ 17 8619
+ 17 8882
+ 285 8883
= 8884 1
+ 273 8879
+ 5 8886
+ 285 8882
+ 17 8888
= 8889 25
spec 8654 8612 8660
refl 8887
law 8892
subst 8890 8886 8614 8891 8893
spec 8654 8879 8660
subst 8885 8887 8615 8894 8895
+ 5822 8865
+ 273 8897
+ 5849 8870
+ 285 8899
= 8900 504
= 8899 1
+ 273 6827
+ 273 8903
+ 5 8904
+ 5 8905
+ 5821 8906
+ 285 6848
+ 285 8908
+ 17 8909
+ 17 8910
+ 1064 8911
= 8912 1
+ 5821 8905
+ 5 8914
+ 1064 8910
+ 17 8916
= 8917 25
= 8916 1
+ 5821 8904
+ 5 8920
+ 1064 8909
+ 17 8922
= 8923 25
= 8922 1
+ 5821 8903
+ 273 8926
+ 1064 8908
+ 285 8928
= 8929 504
spec 8724 6827 8725
refl 8927
law 8932
subst 8930 8926 8611 8931 8933
spec 8724 8903 8725
subst 8925 8927 8612 8934 8935
refl 8921
law 8937
subst 8924 8920 8612 8936 8938
spec 6444 8904 6445
subst 8919 8921 8879 8939 8940
refl 8915
law 8942
subst 8918 8914 8879 8941 8943
spec 6444 8905 6445
subst 8913 8915 8880 8944 8945
+ 5821 8865
+ 5821 8947
+ 1064 8870
+ 1064 8949
= 8950 5975
= 8949 1
+ 5821 8864
+ 5 8953
+ 1064 8869
+ 17 8955
= 8956 25
= 8955 1
+ 5821 8863
+ 5 8959
+ 1064 8868
+ 17 8961
= 8962 25
= 8961 1
+ 5821 8862
+ 273 8965
+ 1064 8867
+ 285 8967
= 8968 504
spec 8724 5824 8725
refl 8966
law 8971
subst 8969 8965 8903 8970 8972
spec 8724 8862 8725
subst 8964 8966 8904 8973 8974
refl 8960
law 8976
subst 8963 8959 8904 8975 8977
spec 6444 8863 6445
subst 8958 8960 8905 8978 8979
refl 8954
law 8981
subst 8957 8953 8905 8980 8982
spec 6444 8864 6445
subst 8952 8954 8906 8983 8984
refl 8948
law 8986
subst 8951 8947 8906 8985 8987
spec 8818 8865 8824
subst 8902 8948 8907 8988 8989
subst 8902 8907 8880 8946 8990
refl 8898
law 8992
subst 8901 8897 8880 8991 8993
spec 8833 8865 8838
subst 8878 8898 8881 8994 8995
subst 8878 8881 8615 8896 8996
refl 8874
law 8998
subst 8877 8873 8615 8997 8999
spec 8847 8865 8848
subst 8872 8874 8616 9000 9001
* 3062 8605
+ 8851 9003
* 3062 8608
+ 8854 9005
= 9006 1
+ 8605 9003
+ 8608 9005
= 9009 8845
= 9005 1
+ 8605 8605
+ 8608 8608
= 9013 1
+ 8604 8605
+ 5 9015
+ 8607 8608
+ 17 9017
= 9018 25
= 9017 1
+ 5 8862
+ 273 9021
spec 8654 8862 8660
+ 5822 8605
+ 273 9024
+ 5849 8608
+ 285 9026
= 9027 504
= 9026 1
+ 273 5823
+ 5 9030
+ 5821 9031
+ 285 5850
+ 17 9033
+ 1064 9034
= 9035 1
+ 5821 9030
+ 5 9037
+ 1064 9033
+ 17 9039
= 9040 25
spec 8724 5823 8725
refl 9038
law 9043
subst 9041 9037 8862 9042 9044
spec 6444 9030 6445
subst 9036 9038 9021 9045 9046
+ 5821 8605
+ 5821 9048
+ 1064 8608
+ 1064 9050
= 9051 5975
= 9050 1
+ 5821 8604
+ 5 9054
+ 1064 8607
+ 17 9056
= 9057 25
spec 8724 5822 8725
refl 9055
law 9060
subst 9058 9054 9030 9059 9061
spec 6444 8604 6445
subst 9053 9055 9031 9062 9063
refl 9049
law 9065
subst 9052 9048 9031 9064 9066
spec 8818 8605 8824
subst 9029 9049 9032 9067 9068
subst 9029 9032 9021 9047 9069
refl 9025
law 9071
subst 9028 9024 9021 9070 9072
spec 8833 8605 8838
subst 9020 9025 9022 9073 9074
subst 9020 9022 8864 9023 9075
refl 9016
law 9077
subst 9019 9015 8864 9076 9078
spec 8847 8605 8848
subst 9014 9016 8865 9079 9080
+ 8851 8851
+ 8854 8854
= 9083 1
+ 8605 8851
+ 8608 8854
= 9086 8845
= 8854 1
* 51 8604
+ 3419 9089
* 51 8607
+ 4038 9091
= 9092 1
+ 5 9089
+ 17 9091
= 9095 25
= 9091 1
* 51 273
* 51 5822
+ 9098 9099
* 51 285
* 51 5849
+ 9101 9102
= 9103 1
+ 273 9099
+ 285 9102
= 9106 504
= 9102 1
+ 6637 6637
+ 6639 6639
= 9110 1
+ 5821 6637
+ 1064 6639
= 9113 5975
refl 9112
law 9115
subst 9114 6637 5821 6645 9116
= 9110 6649
refl 9109
law 9119
subst 9118 6637 5821 6645 9120
subst 9111 9112 5822 9117 9121
* 51 5975
+ 6639 55
= 9123 9124
spec 3422 5821 3423
spec 9125 5821 9126
subst 9108 9109 5822 9122 9127
refl 9105
law 9129
subst 9107 9099 5822 9128 9130
+ 1 9102
= 9103 9132
spec 56 273 1749
refl 9100
law 9135
subst 9133 9098 273 9134 9136
subst 9104 9105 8604 9131 9137
* 51 504
+ 9101 55
= 9139 9140
spec 3422 273 3423
spec 9141 5822 9142
subst 9097 9100 8604 9138 9143
refl 9094
law 9145
subst 9096 9089 8604 9144 9146
+ 1 9091
= 9092 9148
refl 9090
law 9150
subst 9149 3419 5 5484 9151
subst 9093 9094 8605 9147 9152
spec 6672 8604 6673
subst 9088 9090 8605 9153 9154
refl 9085
law 9156
subst 9087 8851 8605 9155 9157
+ 1 8854
= 9083 9159
refl 9082
law 9161
subst 9160 8851 8605 9155 9162
subst 9084 9085 9012 9158 9163
spec 3438 8605 3444
subst 9011 9082 9012 9164 9165
subst 9011 9012 8865 9081 9166
refl 9008
law 9168
subst 9010 9003 8865 9167 9169
+ 1 9005
= 9006 9171
refl 9004
law 9173
subst 9172 8851 8605 9155 9174
subst 9007 9008 8866 9170 9175
spec 6699 8605 6700
subst 8861 9004 8866 9176 9177
subst 8861 8866 8616 9002 9178
refl 8858
law 9180
subst 8860 8852 8616 9179 9181
+ 1 8855
= 8856 9183
refl 8853
law 9185
subst 9184 8851 8605 9155 9186
subst 8857 8858 8617 9182 9187
spec 6715 8605 6716
subst 8610 8853 8617 9188 9189
subst 8610 8617 6838 8850 9190
* 3064 6770
* 3064 6775
= 9193 6713
= 6775 1
+ 127 127
+ 5 9196
+ 51 9197
* 9198 5
+ 142 142
+ 17 9200
+ 51 9201
* 9202 17
= 9203 1
* 9197 5
+ 3419 9205
* 9201 17
+ 4038 9207
= 9208 1
+ 5 9205
+ 17 9207
= 9211 25
= 9207 1
* 9196 5
+ 273 9214
* 9200 17
+ 285 9216
= 9217 504
= 9216 1
+ 163 163
+ 161 161
= 9221 1
+ 5821 163
+ 1064 161
= 9224 5975
refl 9223
law 9226
subst 9225 163 5821 6225 9227
= 9221 6229
refl 9220
law 9230
subst 9229 163 5821 6225 9231
subst 9222 9223 5822 9228 9232
* 9200 1
+ 801 801
= 9234 9235
* 8552 1
+ 768 59
= 9237 9238
all 9239
spec 80 127 1749
spec 9240 127 9241
spec 9236 5 9242
subst 9219 9220 5822 9233 9243
refl 9215
law 9245
subst 9218 9214 5822 9244 9246
* 9201 1
+ 70 9234
= 9248 9249
spec 6187 9196 6188
spec 9250 5 9251
subst 9213 9215 8604 9247 9252
refl 9210
law 9254
subst 9212 9205 8604 9253 9255
+ 1 9207
= 9208 9257
refl 9206
law 9259
subst 9258 3419 5 5484 9260
subst 9209 9210 8605 9256 9261
* 9202 1
+ 55 9248
= 9263 9264
spec 3442 9197 3443
spec 9265 5 9266
subst 9204 9206 8605 9262 9267
= 6775 5496
= 6774 1
+ 9197 51
+ 9201 51
= 9272 1
+ 51 9196
+ 5 9274
+ 17 249
+ 51 25
= 9276 9277
+ 5 128
= 5872 9279
all 9280
spec 34 5 1749
spec 9281 51 9282
spec 9278 9196 9283
+ 9196 51
+ 5 9285
+ 9200 51
+ 17 9287
= 9288 25
= 9287 1
+ 127 6267
+ 142 249
+ 51 143
= 9292 9293
spec 6998 51 6999
spec 9294 127 9295
+ 127 6279
+ 142 6281
= 9298 143
refl 9297
law 9300
subst 9299 6279 6267 6287 9301
+ 9200 1
+ 142 143
= 9303 9304
spec 8555 127 8556
spec 9305 51 9306
subst 9290 9297 9291 9302 9307
subst 9290 9291 9274 9296 9308
refl 9286
law 9310
subst 9289 9285 9274 9309 9311
+ 9201 1
+ 17 9303
= 9313 9314
spec 5874 9196 5875
spec 9315 51 9316
subst 9273 9286 9275 9312 9317
subst 9273 9275 9198 9284 9318
= 6774 6302
= 6773 1
+ 127 1236
spec 7066 127 7067
= 6773 143
spec 6285 5 6286
refl 6768
law 9326
subst 9324 150 1236 9325 9327
subst 9321 9322 9197 9323 9328
refl 6769
law 9330
subst 9320 6768 9197 9329 9331
subst 9270 9271 9198 9319 9332
refl 6770
law 9334
subst 9269 6769 9198 9333 9335
subst 9195 9199 8605 9268 9336
refl 9192
law 9338
subst 9194 6770 8605 9337 9339
* 1 6775
= 6776 9341
refl 6771
law 9343
subst 9342 1277 3064 3152 9344
subst 8603 9192 8606 9340 9345
subst 8603 8606 6838 9191 9346
refl 8600
law 9348
subst 8602 6771 6838 9347 9349
+ 1 6776
= 6823 9351
= 6822 1
* 9274 9274
+ 51 9200
* 9355 9355
= 9356 1
+ 9274 6802
+ 9355 6844
= 9359 1
+ 9196 6802
+ 51 9361
+ 9200 6844
+ 51 9363
= 9364 249
spec 9305 6802 9306
refl 9362
law 9367
subst 9365 9361 6804 9366 9368
+ 9355 1
+ 51 9303
= 9370 9371
spec 3079 9196 3080
spec 9372 6802 9373
subst 9360 9362 6826 9369 9374
* 51 9274
* 9196 9274
+ 9376 9377
* 51 9355
* 9200 9355
+ 9379 9380
= 9381 1
+ 9274 9377
+ 9355 9380
= 9384 9370
= 9380 1
+ 127 6798
+ 9387 9387
+ 142 6840
+ 9389 9389
= 9390 1
+ 6798 9387
+ 127 9392
+ 6840 9389
+ 142 9394
= 9395 143
= 9394 1
+ 127 6799
+ 1377 9398
+ 1376 143
+ 142 5579
= 9400 9401
spec 7839 127 7840
spec 9402 6799 9403
+ 1377 9387
+ 1377 9405
+ 1376 9389
+ 1376 9407
= 9408 5579
spec 9402 6798 9403
refl 9406
law 9411
subst 9409 9405 9398 9410 9412
spec 8517 9387 8522
subst 9397 9406 9399 9413 9414
subst 9397 9399 6801 9404 9415
refl 9393
law 9417
subst 9396 9392 6801 9416 9418
+ 9389 1
+ 142 8515
= 9420 9421
spec 8555 6798 8556
spec 9422 9387 9423
subst 9391 9393 6802 9419 9424
* 127 9274
+ 9426 9426
* 142 9355
+ 9428 9428
= 9429 1
+ 9387 9426
+ 9389 9428
= 9432 9420
= 9428 1
* 127 51
* 127 9196
+ 9435 9436
* 142 51
* 142 9200
+ 9438 9439
= 9440 1
+ 127 9436
+ 142 9439
= 9443 143
* 142 143
+ 1376 801
= 9445 9446
* 765 8
+ 766 768
= 9448 9449
all 9450
spec 74 127 1749
spec 9451 127 9452
spec 9447 127 9453
refl 9442
law 9455
subst 9444 9436 6798 9454 9456
+ 1 9439
= 9440 9458
spec 53 127 1749
refl 9437
law 9461
subst 9459 9435 127 9460 9462
subst 9441 9442 9387 9457 9463
* 142 249
+ 9438 801
= 9465 9466
spec 9451 51 9452
spec 9467 9196 9468
subst 9434 9437 9387 9464 9469
refl 9431
law 9471
subst 9433 9426 9387 9470 9472
+ 1 9428
= 9429 9474
refl 9427
law 9476
subst 9475 9426 9387 9470 9477
subst 9430 9431 9388 9473 9478
spec 9236 9274 9242
subst 9386 9427 9388 9479 9480
subst 9386 9388 6802 9425 9481
refl 9383
law 9483
subst 9385 9377 6802 9482 9484
+ 1 9380
= 9381 9486
= 9379 1
* 51 9196
+ 389 9489
* 51 9200
+ 389 9491
= 9492 1
+ 51 9489
+ 51 9491
= 9495 249
= 9491 1
+ 4016 4016
* 51 142
+ 9499 9499
= 9500 1
+ 127 4016
+ 142 9499
= 9503 143
refl 9502
law 9505
subst 9504 4016 127 4017 9506
+ 1 9499
= 9500 9508
refl 9498
law 9510
subst 9509 4016 127 4017 9511
subst 9501 9502 9196 9507 9512
* 51 143
+ 9499 55
= 9514 9515
spec 3422 127 3423
spec 9516 127 9517
subst 9497 9498 9196 9513 9518
refl 9494
law 9520
subst 9496 9489 9196 9519 9521
+ 1 9491
= 9492 9523
spec 56 51 1749
refl 9490
law 9526
subst 9524 389 51 9525 9527
subst 9493 9494 9274 9522 9528
* 51 249
+ 389 55
= 9530 9531
spec 3422 51 3423
spec 9532 9196 9533
subst 9488 9490 9274 9529 9534
refl 9378
law 9536
subst 9487 9376 9274 9535 9537
subst 9382 9383 9358 9485 9538
* 9355 1
+ 55 9234
= 9540 9541
spec 3442 9196 3443
spec 9542 9274 9543
subst 9357 9378 9358 9539 9544
subst 9357 9358 6826 9375 9545
* 9274 6758
* 9355 6780
= 9548 9540
= 6780 1
= 6780 6302
= 5390 1
* 3062 127
* 3062 142
= 9554 1
spec 3438 127 3444
subst 9555 9498 9196 9513 9556
= 5390 6222
refl 5376
law 9559
subst 9558 295 3062 3142 9560
subst 9552 9553 9196 9557 9561
subst 9551 5376 9196 9562 6783
subst 9550 9285 9274 9309 9563
refl 9547
law 9565
subst 9549 6758 9274 9564 9566
* 1 6780
= 6822 9568
refl 6759
law 9570
subst 9569 6758 9274 9564 9571
subst 9353 9547 9354 9567 9572
subst 9353 9354 6826 9546 9573
refl 6772
law 9575
subst 9352 6759 6826 9574 9576
subst 6825 8600 6839 9350 9577
subst 6825 6839 6821 8599 9578
subst 6824 6772 6821 9579 9576
+ 5 9197
+ 51 9581
* 9582 9582
+ 17 9201
+ 51 9584
* 9585 9585
= 9586 1
+ 9582 7104
+ 9585 7121
= 9589 1
+ 9581 7104
+ 51 9591
+ 9584 7121
+ 51 9593
= 9594 249
= 9593 1
+ 9197 7104
+ 5 9597
+ 9201 7121
+ 17 9599
= 9600 25
= 9599 1
+ 9196 7104
+ 5 9603
+ 9200 7121
+ 17 9605
= 9606 25
= 9605 1
+ 127 7132
+ 142 7134
= 9610 143
refl 9609
law 9612
subst 9611 7132 6881 7280 9613
spec 9305 7104 9306
subst 9608 9609 6909 9614 9615
subst 9608 6909 6818 7074 9616
refl 9604
law 9618
subst 9607 9603 6818 9617 9619
spec 9315 7104 9316
subst 9602 9604 6819 9620 9621
refl 9598
law 9623
subst 9601 9597 6819 9622 9624
+ 9584 1
+ 17 9313
= 9626 9627
spec 5874 9197 5875
spec 9628 7104 9629
subst 9596 9598 6820 9625 9630
refl 9592
law 9632
subst 9595 9591 6820 9631 9633
+ 9585 1
+ 51 9626
= 9635 9636
spec 3079 9581 3080
spec 9637 7104 9638
subst 9590 9592 6821 9634 9639
* 51 9582
* 9581 9582
+ 9641 9642
* 51 9585
* 9584 9585
+ 9644 9645
= 9646 1
+ 9582 9642
+ 9585 9645
= 9649 9635
= 9645 1
+ 273 8604
+ 5 9652
+ 273 7096
+ 273 9654
+ 5 9655
+ 9653 9656
+ 285 8607
+ 17 9658
+ 285 7113
+ 285 9660
+ 17 9661
+ 9659 9662
= 9663 1
+ 9652 9656
+ 5 9665
+ 9658 9662
+ 17 9667
= 9668 25
= 9667 1
+ 5 7101
+ 273 9671
spec 8654 7101 8660
+ 8604 9656
+ 273 9674
+ 8607 9662
+ 285 9676
= 9677 504
= 9676 1
+ 5 7100
+ 273 9680
spec 8654 7100 8660
+ 5822 9656
+ 273 9683
+ 5849 9662
+ 285 9685
= 9686 504
= 9685 1
+ 273 7097
+ 273 9689
+ 5 9690
+ 5821 9691
+ 285 7114
+ 285 9693
+ 17 9694
+ 1064 9695
= 9696 1
+ 5821 9690
+ 5 9698
+ 1064 9694
+ 17 9700
= 9701 25
= 9700 1
+ 5821 9689
+ 273 9704
+ 1064 9693
+ 285 9706
= 9707 504
spec 8724 7097 8725
refl 9705
law 9710
subst 9708 9704 7099 9709 9711
spec 8724 9689 8725
subst 9703 9705 7100 9712 9713
refl 9699
law 9715
subst 9702 9698 7100 9714 9716
spec 6444 9690 6445
subst 9697 9699 9680 9717 9718
+ 5821 9656
+ 5821 9720
+ 1064 9662
+ 1064 9722
= 9723 5975
= 9722 1
+ 5821 9655
+ 5 9726
+ 1064 9661
+ 17 9728
= 9729 25
= 9728 1
+ 5821 9654
+ 273 9732
+ 1064 9660
+ 285 9734
= 9735 504
spec 8724 7096 8725
refl 9733
law 9738
subst 9736 9732 9689 9737 9739
spec 8724 9654 8725
subst 9731 9733 9690 9740 9741
refl 9727
law 9743
subst 9730 9726 9690 9742 9744
spec 6444 9655 6445
subst 9725 9727 9691 9745 9746
refl 9721
law 9748
subst 9724 9720 9691 9747 9749
spec 8818 9656 8824
subst 9688 9721 9692 9750 9751
subst 9688 9692 9680 9719 9752
refl 9684
law 9754
subst 9687 9683 9680 9753 9755
spec 8833 9656 8838
subst 9679 9684 9681 9756 9757
subst 9679 9681 9671 9682 9758
refl 9675
law 9760
subst 9678 9674 9671 9759 9761
+ 9658 1
+ 285 8831
= 9763 9764
spec 8836 8604 8837
spec 9765 9656 9766
subst 9670 9675 9672 9762 9767
subst 9670 9672 7103 9673 9768
refl 9666
law 9770
subst 9669 9665 7103 9769 9771
+ 9659 1
+ 17 9763
= 9773 9774
spec 5874 9652 5875
spec 9775 9656 9776
subst 9664 9666 7104 9772 9777
* 5 9582
* 9197 9582
+ 9779 9780
* 17 9585
* 9201 9585
+ 9782 9783
= 9784 1
+ 9653 9780
+ 9659 9783
= 9787 9773
= 9783 1
+ 9653 7094
+ 9659 7111
= 9791 1
+ 9652 7094
+ 5 9793
+ 9658 7111
+ 17 9795
= 9796 25
= 9795 1
+ 8604 7094
+ 273 9799
+ 8607 7111
+ 285 9801
= 9802 504
= 9801 1
+ 5822 7094
+ 273 9805
+ 5849 7111
+ 285 9807
= 9808 504
spec 8818 7094 8824
refl 9806
law 9811
subst 9809 9805 7096 9810 9812
spec 8833 7094 8838
subst 9804 9806 9654 9813 9814
refl 9800
law 9816
subst 9803 9799 9654 9815 9817
spec 9765 7094 9766
subst 9798 9800 9655 9818 9819
refl 9794
law 9821
subst 9797 9793 9655 9820 9822
spec 9775 7094 9776
subst 9792 9794 9656 9823 9824
* 9196 9582
+ 9779 9826
* 9200 9585
+ 9782 9828
= 9829 1
+ 9653 9826
+ 9659 9828
= 9832 9773
= 9828 1
+ 5821 9387
+ 5821 9835
+ 9836 9836
+ 1064 9389
+ 1064 9838
+ 9839 9839
= 9840 1
+ 9835 9836
+ 5821 9842
+ 9838 9839
+ 1064 9844
= 9845 5975
= 9844 1
+ 9387 9836
+ 5821 9848
+ 9389 9839
+ 1064 9850
= 9851 5975
= 9850 1
+ 6798 9836
+ 127 9854
+ 6840 9839
+ 142 9856
= 9857 143
= 9856 1
+ 5821 9398
+ 5821 9860
+ 1377 9861
+ 142 6841
+ 1064 9863
+ 1064 9864
+ 1376 9865
= 9866 1
+ 1377 9860
+ 5821 9868
+ 1376 9864
+ 1064 9870
= 9871 5975
= 9870 1
+ 5821 9399
+ 1376 9863
+ 1064 9875
= 9876 5975
refl 9874
law 9878
subst 9877 9399 6801 9404 9879
spec 7835 9398 7841
subst 9873 9874 7297 9880 9881
refl 9869
law 9883
subst 9872 9868 7297 9882 9884
spec 7835 9860 7841
subst 9867 9869 7298 9885 9886
+ 1377 9836
+ 1377 9888
+ 1376 9839
+ 1376 9890
= 9891 5579
= 9890 1
+ 1377 9835
+ 5821 9894
+ 1376 9838
+ 1064 9896
= 9897 5975
= 9896 1
+ 5821 9405
+ 1064 9407
= 9901 5975
refl 9900
law 9903
subst 9902 9405 9398 9410 9904
spec 7835 9387 7841
subst 9899 9900 9860 9905 9906
refl 9895
law 9908
subst 9898 9894 9860 9907 9909
spec 7835 9835 7841
subst 9893 9895 9861 9910 9911
refl 9889
law 9913
subst 9892 9888 9861 9912 9914
spec 8517 9836 8522
subst 9859 9889 9862 9915 9916
subst 9859 9862 7298 9887 9917
refl 9855
law 9919
subst 9858 9854 7298 9918 9920
spec 9422 9836 9423
subst 9853 9855 7410 9921 9922
subst 9853 7410 7092 7426 9923
refl 9849
law 9925
subst 9852 9848 7092 9924 9926
+ 9838 1
+ 1064 9420
= 9928 9929
spec 8822 9387 8823
spec 9930 9836 9931
subst 9847 9849 7093 9927 9932
refl 9843
law 9934
subst 9846 9842 7093 9933 9935
+ 9839 1
+ 1064 9928
= 9937 9938
spec 8822 9835 8823
spec 9939 9836 9940
subst 9841 9843 7094 9936 9941
* 127 9582
+ 9943 9943
* 142 9585
+ 9945 9945
= 9946 1
+ 9836 9943
+ 9839 9945
= 9949 9937
= 9945 1
+ 127 7933
+ 142 7950
= 9953 1
+ 127 7932
+ 5821 9955
+ 142 7949
+ 1064 9957
= 9958 5975
spec 6994 6798 7000
refl 9956
law 9961
subst 9959 9955 9835 9960 9962
spec 6994 7932 7000
subst 9954 9956 9836 9963 9964
* 127 9581
+ 9435 9966
* 142 9584
+ 9438 9968
= 9969 1
+ 127 9966
+ 142 9968
= 9972 143
= 9968 1
* 127 9197
+ 163 9975
* 142 9201
+ 161 9977
= 9978 1
+ 5821 9975
+ 1064 9977
= 9981 5975
= 9977 1
+ 163 9436
+ 161 9439
= 9985 1
+ 5821 9436
+ 1064 9439
= 9988 5975
refl 9987
law 9990
subst 9989 9436 6798 9454 9991
= 9985 9458
refl 9984
law 9994
subst 9993 163 5821 6225 9995
subst 9986 9987 7932 9992 9996
* 142 25
+ 161 801
= 9998 9999
spec 9451 5 9452
spec 10000 9196 10001
subst 9983 9984 7932 9997 10002
refl 9980
law 10004
subst 9982 9975 7932 10003 10005
+ 1 9977
= 9978 10007
refl 9976
law 10009
subst 10008 163 5821 6225 10010
subst 9979 9980 7933 10006 10011
spec 10000 9197 10001
subst 9974 9976 7933 10012 10013
refl 9971
law 10015
subst 9973 9966 7933 10014 10016
+ 1 9968
= 9969 10018
refl 9967
law 10020
subst 10019 9435 127 9460 10021
subst 9970 9971 9952 10017 10022
spec 9467 9581 9468
subst 9951 9967 9952 10023 10024
subst 9951 9952 9836 9965 10025
refl 9948
law 10027
subst 9950 9943 9836 10026 10028
+ 1 9945
= 9946 10030
refl 9944
law 10032
subst 10031 9943 9836 10026 10033
subst 9947 9948 9837 10029 10034
spec 9236 9582 9242
subst 9834 9944 9837 10035 10036
subst 9834 9837 7094 9942 10037
refl 9831
law 10039
subst 9833 9826 7094 10038 10040
+ 1 9828
= 9829 10042
= 9782 1
* 5 9581
+ 5438 10045
* 17 9584
+ 5505 10047
= 10048 1
+ 5 10045
+ 17 10047
= 10051 25
= 10047 1
* 5 9197
+ 273 10054
* 17 9201
+ 285 10056
= 10057 504
= 10056 1
* 5 9196
+ 273 10060
* 17 9200
+ 285 10062
= 10063 504
* 17 143
+ 1064 70
= 10065 10066
spec 5526 127 5527
spec 10067 127 10068
refl 10061
law 10070
subst 10064 10060 5822 10069 10071
* 17 25
+ 285 70
= 10073 10074
spec 5526 5 5527
spec 10075 9196 10076
subst 10059 10061 8604 10072 10077
refl 10055
law 10079
subst 10058 10054 8604 10078 10080
spec 10075 9197 10076
subst 10053 10055 9652 10081 10082
refl 10050
law 10084
subst 10052 10045 9652 10083 10085
+ 1 10047
= 10048 10087
refl 10046
law 10089
subst 10088 5438 5 5510 10090
subst 10049 10050 9653 10086 10091
spec 5522 9581 5528
subst 10044 10046 9653 10092 10093
refl 9827
law 10095
subst 10043 9779 9653 10094 10096
subst 9830 9831 9790 10041 10097
spec 9250 9582 9251
subst 9789 9827 9790 10098 10099
subst 9789 9790 9656 9825 10100
refl 9786
law 10102
subst 9788 9780 9656 10101 10103
+ 1 9783
= 9784 10105
refl 9781
law 10107
subst 10106 9779 9653 10094 10108
subst 9785 9786 9657 10104 10109
* 9584 1
+ 70 9248
= 10111 10112
spec 6187 9197 6188
spec 10113 9582 10114
subst 9651 9781 9657 10110 10115
subst 9651 9657 7104 9778 10116
refl 9648
law 10118
subst 9650 9642 7104 10117 10119
+ 1 9645
= 9646 10121
= 9644 1
* 51 9581
+ 389 10124
* 51 9584
+ 389 10126
= 10127 1
+ 51 10124
+ 51 10126
= 10130 249
= 10126 1
* 51 9197
+ 3419 10133
* 51 9201
+ 4038 10135
= 10136 1
+ 5 10133
+ 17 10135
= 10139 25
= 10135 1
+ 3419 9489
+ 4038 9491
= 10143 1
+ 5 9489
+ 17 9491
= 10146 25
refl 10145
law 10148
subst 10147 9489 9196 9519 10149
= 10143 9523
refl 10142
law 10152
subst 10151 3419 5 5484 10153
subst 10144 10145 9197 10150 10154
spec 6672 9196 6673
subst 10141 10142 9197 10155 10156
refl 10138
law 10158
subst 10140 10133 9197 10157 10159
+ 1 10135
= 10136 10161
refl 10134
law 10163
subst 10162 3419 5 5484 10164
subst 10137 10138 9581 10160 10165
spec 6672 9197 6673
subst 10132 10134 9581 10166 10167
refl 10129
law 10169
subst 10131 10124 9581 10168 10170
+ 1 10126
= 10127 10172
refl 10125
law 10174
subst 10173 389 51 9525 10175
subst 10128 10129 9582 10171 10176
spec 9532 9581 9533
subst 10123 10125 9582 10177 10178
refl 9643
law 10180
subst 10122 9641 9582 10179 10181
subst 9647 9648 9588 10120 10182
* 9585 1
+ 55 10111
= 10184 10185
spec 3442 9581 3443
spec 10186 9582 10187
subst 9587 9643 9588 10183 10188
subst 9587 9588 6821 9640 10189
* 9582 6762
* 9585 6765
= 10192 10184
= 6765 1
+ 9581 51
+ 9584 51
= 10196 1
+ 5 9198
spec 9278 9197 9283
+ 5 9271
+ 17 9272
= 10201 25
refl 10200
law 10203
subst 10202 9271 9198 9319 10204
spec 9628 51 9629
subst 10197 10200 10198 10205 10206
subst 10197 10198 9582 10199 10207
= 6765 6302
= 6764 1
* 3062 1236
* 3062 1188
= 10212 1
+ 1236 1236
+ 1188 1188
= 10215 1
+ 5 9322
+ 142 1188
+ 17 10218
= 10219 25
refl 10217
law 10221
subst 10220 9322 9197 9323 10222
+ 1188 1
= 10224 7065
spec 5874 127 5875
spec 10225 1236 10226
subst 10216 10217 9581 10223 10227
* 51 1236
+ 10229 10229
* 51 1188
+ 10231 10231
= 10232 1
+ 1236 10229
+ 1188 10231
= 10235 10224
= 10231 1
+ 3419 4016
+ 4038 9499
= 10239 1
+ 5 4016
+ 17 9499
= 10242 25
refl 10241
law 10244
subst 10243 4016 127 4017 10245
= 10239 9508
refl 10238
law 10248
subst 10247 3419 5 5484 10249
subst 10240 10241 1236 10246 10250
spec 6672 127 6673
subst 10237 10238 1236 10251 10252
refl 10234
law 10254
subst 10236 10229 1236 10253 10255
+ 1 10231
= 10232 10257
refl 10230
law 10259
subst 10258 10229 1236 10253 10260
subst 10233 10234 10214 10256 10261
spec 3438 1236 3444
subst 10213 10230 10214 10262 10263
subst 10213 10214 9581 10228 10264
* 3062 150
* 3062 148
= 10267 3436
refl 10266
law 10269
subst 10268 150 1236 9325 10270
* 1 148
= 6764 10272
refl 6761
law 10274
subst 10273 295 3062 3142 10275
subst 10210 10266 10211 10271 10276
subst 10210 10211 9581 10265 10277
refl 6762
law 10279
subst 10209 6761 9581 10278 10280
subst 10194 10195 9582 10208 10281
refl 10191
law 10283
subst 10193 6762 9582 10282 10284
* 1 6765
= 6766 10286
refl 6763
law 10288
subst 10287 6762 9582 10282 10289
subst 6767 10191 9583 10285 10290
subst 6767 9583 6821 10190 10291
subst 6767 6821 6772 9580 10292
subst 6767 6772 6735 6797 10293
* 1264 1264
= 10295 6766
refl 17
law 10297
subst 672 17 150 6793 10298
subst 10296 150 17 10299 10289
subst 6760 6763 6735 10294 10300
= 266 6759
= 1 6758
refl 5360
law 10304
subst 10303 5360 765 1749 10305
subst 3933 765 5360 10306 3935
refl 6757
law 10308
subst 10302 5360 765 10307 10309
subst 6756 6757 6735 10301 10310
subst 6755 2122 6735 10311 1749
= 1 4083
+ 2457 1
+ 1 2457
= 10314 10315
spec 15 2405 1749
spec 10316 2167 10317
refl 5651
law 10319
subst 10313 5651 6753 10318 10320
subst 6754 5651 6735 10312 10321
= 3571 4207
= 1 5816
= 1 2457
= 2457 1
+ 5390 0
* 10327 10327
* 295 765
+ 10329 0
* 10330 10330
= 10331 1
* 3064 1376
* 3064 2122
= 10334 1
* 51 1376
* 3063 1376
+ 10336 10337
* 51 2122
* 3063 2122
+ 10339 10340
= 10341 1
+ 1376 10337
+ 2122 10340
= 10344 5594
= 10340 1
* 3062 1376
+ 10336 10347
* 3062 2122
+ 10339 10349
= 10350 1
+ 1376 10347
+ 2122 10349
= 10353 5594
= 10349 1
+ 10336 10336
+ 10339 10339
= 10357 1
+ 1376 10336
+ 2122 10339
= 10360 5594
spec 56 1376 1749
refl 10359
law 10363
subst 10361 10336 1376 10362 10364
+ 1 10339
= 10357 10366
refl 10356
law 10368
subst 10367 10336 1376 10362 10369
subst 10358 10359 6840 10365 10370
spec 3438 1376 3444
subst 10355 10356 6840 10371 10372
refl 10352
law 10374
subst 10354 10347 6840 10373 10375
+ 1 10349
= 10350 10377
refl 10348
law 10379
subst 10378 10336 1376 10362 10380
subst 10351 10352 6841 10376 10381
spec 6699 1376 6700
subst 10346 10348 6841 10382 10383
refl 10343
law 10385
subst 10345 10337 6841 10384 10386
+ 1 10340
= 10341 10388
refl 10338
law 10390
subst 10389 10336 1376 10362 10391
subst 10342 10343 6842 10387 10392
spec 6715 1376 6716
subst 10335 10338 6842 10393 10394
* 1 2122
= 5816 10396
refl 5814
law 10398
subst 10397 1277 3064 3152 10399
subst 5817 10333 6842 10395 10400
subst 10324 5814 6842 10401 10399
* 9200 9200
+ 765 765
* 10404 10404
= 10405 1
+ 6840 6840
+ 2122 2122
+ 10408 1
+ 2122 5594
= 10409 10410
+ 2167 5
+ 10412 1
+ 2167 8
= 10413 10414
all 10415
spec 23 1376 1749
spec 10416 1376 10417
spec 10411 6840 10418
+ 9439 9439
* 765 10404
+ 10421 10421
= 10422 1
+ 6840 9439
+ 10408 10421
= 10425 10409
* 765 3999
+ 2122 768
= 10427 10428
* 1045 8
+ 1339 1341
= 10430 10431
all 10432
spec 74 142 1749
spec 10433 142 10434
spec 10429 142 10435
refl 10424
law 10437
subst 10426 9439 6840 10436 10438
+ 1 10421
= 10422 10440
refl 10420
law 10442
subst 10441 9439 6840 10436 10443
subst 10423 10424 10407 10439 10444
* 10404 1
+ 768 768
= 10446 10447
+ 1045 5
* 10449 1
+ 1341 59
= 10450 10451
all 10452
spec 80 142 1749
spec 10453 142 10454
spec 10448 9200 10455
subst 10406 10420 10407 10445 10456
subst 10406 10407 6842 10419 10457
* 9200 10327
* 10404 10330
= 10460 10446
= 10330 1
+ 9200 0
add0 9200
law 10464
= 10330 4901
= 10329 1
* 3062 765
= 10468 1
+ 4026 4026
= 10470 1
+ 765 4026
= 10472 3999
spec 56 142 1749
refl 9503
law 10475
subst 10473 9499 142 10474 10476
+ 1 4026
= 10470 10478
refl 9500
law 10480
subst 10479 9499 142 10474 10481
subst 10471 9503 9200 10477 10482
spec 3438 142 3444
subst 10469 9500 9200 10483 10484
* 1 765
= 10329 10486
refl 5390
law 10488
subst 10487 295 3062 3142 10489
subst 10467 9554 9200 10485 10490
refl 10327
law 10492
subst 10466 5390 9200 10491 10493
subst 10462 10463 9200 10465 10494
refl 10459
law 10496
subst 10461 10327 9200 10495 10497
* 1 10330
= 10331 10499
refl 10328
law 10501
subst 10500 10327 9200 10495 10502
subst 10332 10459 10403 10498 10503
subst 10332 10403 6842 10458 10504
subst 10332 6842 5814 10402 10505
= 266 10331
= 1 10330
subst 10508 10327 1894 1749 10493
refl 1894
law 10510
subst 4685 1894 10327 10509 10511
subst 10507 10327 1894 10512 10502
subst 10326 10328 5814 10506 10513
refl 2405
law 10515
subst 10325 2405 5814 10514 10516
subst 10324 5814 2405 10517 10399
refl 6753
law 10519
subst 10323 2405 5814 10518 10520
subst 6752 6753 6735 10322 10521
mp 6736 6750 10522
subst 5817 5818 5815 6733 10523
* 1376 3064
* 2122 3064
= 10526 1
* 1376 51
* 1376 3063
+ 10528 10529
* 2122 51
* 2122 3063
+ 10531 10532
= 10533 1
+ 1376 10529
+ 2122 10532
= 10536 5594
= 10532 1
* 1376 3062
+ 10528 10539
* 2122 3062
+ 10531 10541
= 10542 1
+ 1376 10539
+ 2122 10541
= 10545 5594
= 10541 1
+ 10528 10528
+ 10531 10531
= 10549 1
+ 1376 10528
+ 2122 10531
= 10552 5594
spec 53 1376 1749
refl 10551
law 10555
subst 10553 10528 1376 10554 10556
+ 1 10531
= 10549 10558
refl 10548
law 10560
subst 10559 10528 1376 10554 10561
subst 10550 10551 6840 10557 10562
* 2122 249
+ 10531 5809
= 10564 10565
* 2167 8
* 2167 5
* 2167 1
+ 10568 10569
= 10567 10570
all 10571
spec 74 1376 1749
spec 10572 51 10573
spec 10566 51 10574
subst 10547 10548 6840 10563 10575
refl 10544
law 10577
subst 10546 10539 6840 10576 10578
+ 1 10541
= 10542 10580
refl 10540
law 10582
subst 10581 10528 1376 10554 10583
subst 10543 10544 6841 10579 10584
spec 10566 3062 10574
subst 10538 10540 6841 10585 10586
refl 10535
law 10588
subst 10537 10529 6841 10587 10589
+ 1 10532
= 10533 10591
refl 10530
law 10593
subst 10592 10528 1376 10554 10594
subst 10534 10535 6842 10590 10595
spec 10566 3063 10574
subst 10527 10530 6842 10596 10597
= 5812 5809
* 1376 1277
refl 10600
law 10601
subst 10599 1277 3064 3152 10602
subst 5813 10525 6842 10598 10603
subst 5813 6842 5814 10402 10604
subst 5813 5814 5815 10524 10605
subst 5811 1277 208 1749 10606
mp 5795 5808 10607
mp 5792 1749 10608
intro 10609
gen 10610
mp 3045 3165 10611
intro 10612
dne 10613
refl 1377
law 10615
subst 2431 1377 5742 10614 10616
mp 5743 5791 10617
= 2499 1647
= 1894 274
imp 10620 591
imp 10621 89
imp 10622 89
imp 2840 10623
imp 10624 89
imp 10625 89
imp 10619 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
= 2543 1647
= 2171 274
imp 10636 591
imp 10637 89
imp 10638 89
imp 2883 10639
imp 10640 89
imp 10641 89
imp 10635 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
= 2499 4478
= 2839 285
= 1894 4429
imp 1585 89
imp 10653 10654
imp 10655 89
imp 10656 89
imp 10652 10657
imp 10658 89
imp 10659 89
imp 10651 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
spec 10648 5 1749
spec 10663 1 1749
= 2499 1
+ 3189 0
= 10669 1
= 1263 3201
= 1 69
= 5599 2167
imp 10673 89
all 10674
imp 10675 89
* 3978 3978
= 5628 10677
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 10676 10682
imp 10683 89
* 69 69
+ 10685 1
= 10686 2167
imp 10687 89
all 10688
imp 10689 89
s 69
* 10691 10691
= 5628 10692
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 10690 10697
imp 10698 89
* 868 868
+ 10700 1
= 10701 2405
imp 10702 89
all 10703
imp 10704 89
s 2405
+ 10706 1
* 5548 5548
= 10707 10708
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10705 10713
imp 10714 89
= 412 2405
imp 10716 89
all 10717
imp 10718 89
= 10707 406
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10719 10724
imp 10725 89
= 69 1
imp 10726 10727
imp 10715 10728
= 504 2457
imp 10730 89
all 10731
imp 10732 89
+ 4124 1
= 10734 1608
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10733 10739
imp 10740 89
= 412 2457
imp 10742 89
all 10743
imp 10744 89
= 10734 406
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 10745 10750
imp 10751 89
imp 10752 119
imp 10741 10753
all 10754
spec 1619 2122 1749
spec 10755 59 10756
spec 10729 765 10757
= 10701 5
imp 10759 89
all 10760
imp 10761 89
= 7 10708
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 10762 10767
imp 10768 89
* 59 59
= 10685 1
* 273 266
* 285 273
= 10773 1
* 5724 266
* 5745 273
= 10776 1
* 5745 127
= 2167 10778
* 10778 208
= 3167 10780
* 5767 142
* 10782 208
= 3170 10783
= 2405 10782
imp 10784 10785
spec 3180 10778 3181
spec 10786 1 10787
* 10782 1
= 3184 10789
* 10778 1277
* 1277 2405
= 10792 1
* 1277 10778
* 1277 10782
= 10795 1
+ 6007 6007
+ 6007 10797
+ 6007 10798
+ 5928 10799
+ 5928 10800
+ 5928 10801
+ 5928 10802
+ 127 10803
+ 127 10804
+ 127 10805
+ 127 10806
* 10782 1277
= 1 10808
= 10808 1
+ 5928 6007
+ 127 10811
* 10812 3064
* 142 765
* 142 1045
+ 10814 10815
+ 142 10816
* 10817 3064
= 10818 1
+ 127 9196
+ 127 10820
+ 10821 10803
+ 142 9200
+ 142 10823
+ 10815 10815
+ 10815 10825
+ 10815 10826
+ 10814 10827
+ 10814 10828
+ 10814 10829
+ 10814 10830
+ 10824 10831
= 10832 1
+ 10820 10803
+ 127 10834
+ 10823 10831
+ 142 10836
= 10837 143
= 10836 1
+ 9196 10803
+ 127 10840
+ 9200 10831
+ 142 10842
= 10843 143
spec 9305 10803 9306
refl 10841
law 10846
subst 10844 10840 10805 10845 10847
+ 10823 1
+ 142 9303
= 10849 10850
spec 8555 9196 8556
spec 10851 10803 10852
subst 10839 10841 10806 10848 10853
refl 10835
law 10855
subst 10838 10834 10806 10854 10856
+ 10824 1
+ 142 10849
= 10858 10859
spec 8555 10820 8556
spec 10860 10803 10861
subst 10833 10835 10807 10857 10862
* 127 3064
* 10811 3064
+ 10864 10865
* 142 3064
* 10816 3064
+ 10867 10868
= 10869 1
+ 10821 10865
+ 10824 10868
= 10872 10858
= 10868 1
+ 5928 5928
+ 5928 10875
+ 5928 10876
+ 10877 10799
+ 10814 10814
+ 10814 10879
+ 10814 10880
+ 10881 10827
= 10882 1
+ 10876 10799
+ 5928 10884
+ 10880 10827
+ 10814 10886
+ 10814 1
= 10887 10888
= 10886 1
+ 10875 10799
+ 5928 10891
+ 10879 10827
+ 10814 10893
= 10894 10888
+ 10879 1
+ 10814 10888
= 10896 10897
* 765 1045
+ 10899 5
+ 10900 1
+ 10899 8
= 10901 10902
all 10903
spec 23 5928 1749
spec 10904 5928 10905
spec 10898 10799 10906
refl 10892
law 10908
subst 10895 10891 10801 10907 10909
+ 10880 1
+ 10814 10896
= 10911 10912
spec 10904 10875 10905
spec 10913 10799 10914
subst 10890 10892 10802 10910 10915
refl 10885
law 10917
subst 10889 10884 10802 10916 10918
+ 10881 1
+ 10814 10911
= 10920 10921
spec 10904 10876 10905
spec 10922 10799 10923
subst 10883 10885 10803 10919 10924
* 5928 3064
* 6007 3064
+ 10926 10927
* 10814 3064
* 10815 3064
+ 10929 10930
= 10931 1
+ 10877 10927
+ 10881 10930
= 10934 10920
= 10930 1
* 6007 51
* 6007 3063
+ 10937 10938
* 10815 51
* 10815 3063
+ 10940 10941
= 10942 1
+ 6007 10938
+ 10815 10941
+ 10815 1
= 10945 10946
= 10941 1
* 6007 3062
+ 10937 10949
* 10815 3062
+ 10940 10951
= 10952 1
+ 6007 10949
+ 10815 10951
= 10955 10946
= 10951 1
+ 10937 10937
+ 10940 10940
= 10959 1
+ 6007 10937
+ 10815 10940
= 10962 10946
spec 53 6007 1749
refl 10961
law 10965
subst 10963 10937 6007 10964 10966
+ 1 10940
= 10959 10968
refl 10958
law 10970
subst 10969 10937 6007 10964 10971
subst 10960 10961 10797 10967 10972
* 10815 249
* 10815 1
+ 10940 10975
= 10974 10976
* 765 1894
* 10978 8
* 10978 5
* 10978 1
+ 10980 10981
= 10979 10982
all 10983
spec 74 6007 1749
spec 10984 51 10985
spec 10977 51 10986
subst 10957 10958 10797 10973 10987
refl 10954
law 10989
subst 10956 10949 10797 10988 10990
+ 1 10951
= 10952 10992
refl 10950
law 10994
subst 10993 10937 6007 10964 10995
subst 10953 10954 10798 10991 10996
spec 10977 3062 10986
subst 10948 10950 10798 10997 10998
refl 10944
law 11000
subst 10947 10938 10798 10999 11001
+ 1 10941
= 10942 11003
refl 10939
law 11005
subst 11004 10937 6007 10964 11006
subst 10943 10944 10799 11002 11007
spec 10977 3063 10986
subst 10936 10939 10799 11008 11009
refl 10933
law 11011
subst 10935 10927 10799 11010 11012
+ 1 10930
= 10931 11014
= 10929 1
* 5928 51
* 5928 3063
+ 11017 11018
* 10814 51
* 10814 3063
+ 11020 11021
= 11022 1
+ 5928 11018
+ 10814 11021
= 11025 10888
= 11021 1
* 5928 3062
+ 11017 11028
* 10814 3062
+ 11020 11030
= 11031 1
+ 5928 11028
+ 10814 11030
= 11034 10888
= 11030 1
+ 11017 11017
+ 11020 11020
= 11038 1
+ 5928 11017
+ 10814 11020
= 11041 10888
spec 53 5928 1749
refl 11040
law 11044
subst 11042 11017 5928 11043 11045
+ 1 11020
= 11038 11047
refl 11037
law 11049
subst 11048 11017 5928 11043 11050
subst 11039 11040 10875 11046 11051
* 10814 249
* 10814 1
+ 11020 11054
= 11053 11055
* 10899 8
* 10899 5
* 10899 1
+ 11058 11059
= 11057 11060
all 11061
spec 74 5928 1749
spec 11062 51 11063
spec 11056 51 11064
subst 11036 11037 10875 11052 11065
refl 11033
law 11067
subst 11035 11028 10875 11066 11068
+ 1 11030
= 11031 11070
refl 11029
law 11072
subst 11071 11017 5928 11043 11073
subst 11032 11033 10876 11069 11074
spec 11056 3062 11064
subst 11027 11029 10876 11075 11076
refl 11024
law 11078
subst 11026 11018 10876 11077 11079
+ 1 11021
= 11022 11081
refl 11019
law 11083
subst 11082 11017 5928 11043 11084
subst 11023 11024 10877 11080 11085
spec 11056 3063 11064
subst 11016 11019 10877 11086 11087
refl 10928
law 11089
subst 11015 10926 10877 11088 11090
subst 10932 10933 10878 11013 11091
* 10816 1
+ 11054 10975
= 11093 11094
* 10900 1
+ 11059 59
= 11096 11097
all 11098
spec 80 5928 1749
spec 11099 6007 11100
spec 11095 3064 11101
subst 10874 10928 10878 11092 11102
subst 10874 10878 10803 10925 11103
refl 10871
law 11105
subst 10873 10865 10803 11104 11106
+ 1 10868
= 10869 11108
= 10867 1
* 127 3063
+ 9435 11111
* 142 3063
+ 9438 11113
= 11114 1
+ 127 11111
+ 142 11113
= 11117 143
= 11113 1
* 127 3062
+ 9435 11120
* 142 3062
+ 9438 11122
= 11123 1
+ 127 11120
+ 142 11122
= 11126 143
= 11122 1
+ 9435 9435
+ 9438 9438
= 11130 1
+ 127 9435
+ 142 9438
= 11133 143
refl 11132
law 11135
subst 11134 9435 127 9460 11136
+ 1 9438
= 11130 11138
refl 11129
law 11140
subst 11139 9435 127 9460 11141
subst 11131 11132 9196 11137 11142
spec 9467 51 9468
subst 11128 11129 9196 11143 11144
refl 11125
law 11146
subst 11127 11120 9196 11145 11147
+ 1 11122
= 11123 11149
refl 11121
law 11151
subst 11150 9435 127 9460 11152
subst 11124 11125 10820 11148 11153
spec 9467 3062 9468
subst 11119 11121 10820 11154 11155
refl 11116
law 11157
subst 11118 11111 10820 11156 11158
+ 1 11113
= 11114 11160
refl 11112
law 11162
subst 11161 9435 127 9460 11163
subst 11115 11116 10821 11159 11164
spec 9467 3063 9468
subst 11110 11112 10821 11165 11166
refl 10866
law 11168
subst 11109 10864 10821 11167 11169
subst 10870 10871 10822 11107 11170
* 10817 1
+ 801 11093
= 11172 11173
spec 9240 10811 9241
spec 11174 3064 11175
subst 10819 10866 10822 11171 11176
subst 10819 10822 10807 10863 11177
* 10812 1277
* 10817 1277
= 11180 11172
refl 11179
law 11182
subst 11181 1277 3064 3152 11183
= 10808 3301
= 10782 1
+ 142 765
+ 51 11187
* 11188 127
+ 765 1045
+ 51 11190
* 11191 142
= 11192 1
* 11187 127
+ 4016 11194
* 11190 142
+ 9499 11196
= 11197 1
+ 127 11194
+ 142 11196
= 11200 143
= 11196 1
+ 920 1471
* 1045 142
+ 3196 11204
= 11205 1
+ 5928 1471
+ 10814 11204
= 11208 10888
spec 3314 127 3315
refl 11207
law 11211
subst 11209 1471 6007 11210 11212
+ 1 11204
= 11205 11214
= 768 10486
spec 66 142 1749
spec 11216 127 11217
refl 11203
law 11219
subst 11215 920 5928 11218 11220
subst 11206 11207 10811 11213 11221
* 11190 1
+ 768 1341
= 11223 11224
spec 10453 765 10454
spec 11225 127 11226
subst 11202 11203 10811 11222 11227
refl 11199
law 11229
subst 11201 11194 10811 11228 11230
+ 1 11196
= 11197 11232
refl 11195
law 11234
subst 11233 4016 127 4017 11235
subst 11198 11199 10812 11231 11236
* 11191 1
+ 55 11223
= 11238 11239
spec 3442 11187 3443
spec 11240 127 11241
subst 11193 11195 10812 11237 11242
= 10782 6222
= 5767 1
+ 11187 51
+ 11190 51
= 11247 1
+ 51 765
+ 142 11249
+ 765 249
+ 51 3999
= 11251 11252
+ 1045 8
+ 5 5350
= 11254 11255
all 11256
spec 34 142 1749
spec 11257 51 11258
spec 11253 765 11259
+ 765 51
+ 142 11261
+ 1045 51
+ 765 11263
= 11264 3999
+ 1 1045
= 5350 11266
spec 15 765 1749
spec 11267 51 11268
refl 11262
law 11270
subst 11265 11261 11249 11269 11271
+ 11190 1
+ 765 5350
= 11273 11274
+ 10449 1
= 11276 11254
all 11277
spec 23 142 1749
spec 11278 765 11279
spec 11275 51 11280
subst 11248 11262 11250 11272 11281
subst 11248 11250 11188 11260 11282
= 5767 6302
spec 11267 142 11268
refl 5745
law 11286
subst 11284 5744 11187 11285 11287
subst 11245 11246 11188 11283 11288
refl 10778
law 11290
subst 11244 5745 11188 11289 11291
subst 11186 11189 10812 11243 11292
refl 10791
law 11294
subst 11185 10778 10812 11293 11295
subst 10810 11179 10813 11184 11296
subst 10810 10813 10807 11178 11297
subst 10809 10791 10807 11298 11295
* 3064 10812
* 3064 10817
= 11301 1
+ 5928 10798
+ 5928 11303
+ 5928 11304
+ 127 11305
+ 127 11306
+ 127 11307
+ 10812 11308
+ 10814 10826
+ 10814 11310
+ 10814 11311
+ 142 11312
+ 142 11313
+ 142 11314
+ 10817 11315
= 11316 1
+ 10811 11308
+ 127 11318
+ 10816 11315
+ 142 11320
= 11321 143
= 11320 1
+ 127 10802
+ 127 11324
+ 127 11325
+ 5928 11326
+ 142 10830
+ 142 11328
+ 142 11329
+ 10814 11330
= 11331 1
+ 5928 11325
+ 127 11333
+ 10814 11329
+ 142 11335
= 11336 143
= 11335 1
+ 5928 11324
+ 127 11339
+ 10814 11328
+ 142 11341
= 11342 143
+ 10814 143
+ 142 10888
= 11344 11345
+ 10899 1
+ 5 11347
= 10902 11348
all 11349
spec 34 5928 1749
spec 11350 127 11351
spec 11346 10802 11352
refl 11340
law 11354
subst 11343 11339 10804 11353 11355
spec 11346 11324 11352
subst 11338 11340 10805 11356 11357
refl 11334
law 11359
subst 11337 11333 10805 11358 11360
spec 11346 11325 11352
subst 11332 11334 10806 11361 11362
+ 6007 11308
+ 5928 11364
+ 10815 11315
+ 10814 11366
= 11367 10888
= 11366 1
+ 6007 11307
+ 127 11370
+ 10815 11314
+ 142 11372
= 11373 143
= 11372 1
+ 6007 11306
+ 127 11376
+ 10815 11313
+ 142 11378
= 11379 143
= 11378 1
+ 6007 11305
+ 127 11382
+ 10815 11312
+ 142 11384
= 11385 143
= 11384 1
+ 6007 11304
+ 5928 11388
+ 10815 11311
+ 10814 11390
= 11391 10888
= 11390 1
+ 6007 11303
+ 5928 11394
+ 10815 11310
+ 10814 11396
= 11397 10888
+ 10815 10888
+ 10814 10946
= 11399 11400
+ 10978 8
+ 10978 1
+ 5 11403
= 11402 11404
all 11405
spec 34 6007 1749
spec 11406 5928 11407
spec 11401 10798 11408
refl 11395
law 11410
subst 11398 11394 10800 11409 11411
spec 11401 11303 11408
subst 11393 11395 10801 11412 11413
refl 11389
law 11415
subst 11392 11388 10801 11414 11416
spec 11401 11304 11408
subst 11387 11389 10802 11417 11418
refl 11383
law 11420
subst 11386 11382 10802 11419 11421
+ 10815 143
+ 142 10946
= 11423 11424
spec 11406 127 11407
spec 11425 11305 11426
subst 11381 11383 11324 11422 11427
refl 11377
law 11429
subst 11380 11376 11324 11428 11430
spec 11425 11306 11426
subst 11375 11377 11325 11431 11432
refl 11371
law 11434
subst 11374 11370 11325 11433 11435
spec 11425 11307 11426
subst 11369 11371 11326 11436 11437
refl 11365
law 11439
subst 11368 11364 11326 11438 11440
+ 10816 1
= 11442 11400
spec 10904 6007 10905
spec 11443 11308 11444
subst 11323 11365 11327 11441 11445
subst 11323 11327 10806 11363 11446
refl 11319
law 11448
subst 11322 11318 10806 11447 11449
+ 10817 1
+ 142 11442
= 11451 11452
spec 8555 10811 8556
spec 11453 11308 11454
subst 11317 11319 10807 11450 11455
* 51 10812
* 3063 10812
+ 11457 11458
* 51 10817
* 3063 10817
+ 11460 11461
= 11462 1
+ 10812 11458
+ 10817 11461
= 11465 11451
= 11461 1
+ 5928 10797
+ 5928 11468
+ 127 11469
+ 127 11470
+ 10812 11471
+ 10814 10825
+ 10814 11473
+ 142 11474
+ 142 11475
+ 10817 11476
= 11477 1
+ 10811 11471
+ 127 11479
+ 10816 11476
+ 142 11481
= 11482 143
= 11481 1
+ 127 11304
+ 127 11485
+ 5928 11486
+ 142 11311
+ 142 11488
+ 10814 11489
= 11490 1
+ 5928 11485
+ 127 11492
+ 10814 11488
+ 142 11494
= 11495 143
spec 11346 11304 11352
refl 11493
law 11498
subst 11496 11492 11306 11497 11499
spec 11346 11485 11352
subst 11491 11493 11307 11500 11501
+ 6007 11471
+ 5928 11503
+ 10815 11476
+ 10814 11505
= 11506 10888
= 11505 1
+ 6007 11470
+ 127 11509
+ 10815 11475
+ 142 11511
= 11512 143
= 11511 1
+ 6007 11469
+ 127 11515
+ 10815 11474
+ 142 11517
= 11518 143
= 11517 1
+ 6007 11468
+ 5928 11521
+ 10815 11473
+ 10814 11523
= 11524 10888
spec 11401 10797 11408
refl 11522
law 11527
subst 11525 11521 11303 11526 11528
spec 11401 11468 11408
subst 11520 11522 11304 11529 11530
refl 11516
law 11532
subst 11519 11515 11304 11531 11533
spec 11425 11469 11426
subst 11514 11516 11485 11534 11535
refl 11510
law 11537
subst 11513 11509 11485 11536 11538
spec 11425 11470 11426
subst 11508 11510 11486 11539 11540
refl 11504
law 11542
subst 11507 11503 11486 11541 11543
spec 11443 11471 11444
subst 11484 11504 11487 11544 11545
subst 11484 11487 11307 11502 11546
refl 11480
law 11548
subst 11483 11479 11307 11547 11549
spec 11453 11471 11454
subst 11478 11480 11308 11550 11551
* 3062 10812
+ 11457 11553
* 3062 10817
+ 11460 11555
= 11556 1
+ 10812 11553
+ 10817 11555
= 11559 11451
= 11555 1
+ 10812 10812
+ 10817 10817
= 11563 1
+ 10811 10812
+ 127 11565
+ 10816 10817
+ 142 11567
= 11568 143
= 11567 1
+ 127 11468
+ 5928 11571
spec 11346 11468 11352
+ 6007 10812
+ 5928 11574
+ 10815 10817
+ 10814 11576
= 11577 10888
= 11576 1
+ 6007 10811
+ 127 11580
+ 10815 10816
+ 142 11582
= 11583 143
spec 11401 6007 11408
refl 11581
law 11586
subst 11584 11580 11468 11585 11587
spec 11425 10811 11426
subst 11579 11581 11571 11588 11589
refl 11575
law 11591
subst 11578 11574 11571 11590 11592
spec 11443 10812 11444
subst 11570 11575 11572 11593 11594
subst 11570 11572 11470 11573 11595
refl 11566
law 11597
subst 11569 11565 11470 11596 11598
spec 11453 10812 11454
subst 11564 11566 11471 11599 11600
+ 11457 11457
+ 11460 11460
= 11603 1
+ 10812 11457
+ 10817 11460
= 11606 11451
= 11460 1
* 51 10811
+ 4016 11609
* 51 10816
+ 9499 11611
= 11612 1
+ 127 11609
+ 142 11611
= 11615 143
= 11611 1
* 51 5928
* 51 6007
+ 11618 11619
* 51 10814
* 51 10815
+ 11621 11622
= 11623 1
+ 5928 11619
+ 10814 11622
= 11626 10888
spec 56 6007 1749
refl 11625
law 11629
subst 11627 11619 6007 11628 11630
+ 1 11622
= 11623 11632
spec 56 5928 1749
refl 11620
law 11635
subst 11633 11618 5928 11634 11636
subst 11624 11625 10811 11631 11637
* 51 10888
+ 11621 55
= 11639 11640
spec 3422 5928 3423
spec 11641 6007 11642
subst 11617 11620 10811 11638 11643
refl 11614
law 11645
subst 11616 11609 10811 11644 11646
+ 1 11611
= 11612 11648
refl 11610
law 11650
subst 11649 4016 127 4017 11651
subst 11613 11614 10812 11647 11652
spec 9516 10811 9517
subst 11608 11610 10812 11653 11654
refl 11605
law 11656
subst 11607 11457 10812 11655 11657
+ 1 11460
= 11603 11659
refl 11602
law 11661
subst 11660 11457 10812 11655 11662
subst 11604 11605 11562 11658 11663
spec 3438 10812 3444
subst 11561 11602 11562 11664 11665
subst 11561 11562 11471 11601 11666
refl 11558
law 11668
subst 11560 11553 11471 11667 11669
+ 1 11555
= 11556 11671
refl 11554
law 11673
subst 11672 11457 10812 11655 11674
subst 11557 11558 11472 11670 11675
spec 6699 10812 6700
subst 11467 11554 11472 11676 11677
subst 11467 11472 11308 11552 11678
refl 11464
law 11680
subst 11466 11458 11308 11679 11681
+ 1 11461
= 11462 11683
refl 11459
law 11685
subst 11684 11457 10812 11655 11686
subst 11463 11464 11309 11682 11687
spec 6715 10812 6716
subst 11302 11459 11309 11688 11689
subst 11302 11309 10807 11456 11690
* 3064 10778
* 3064 10782
= 11693 6713
refl 11692
law 11695
subst 11694 10778 10812 11293 11696
* 1 10782
= 10795 11698
refl 10794
law 11700
subst 11699 1277 3064 3152 11701
subst 10796 11692 11300 11697 11702
subst 10796 11300 10807 11691 11703
subst 10796 10807 10791 11299 11704
+ 2457 6742
+ 2457 10794
= 11706 11707
+ 1 10792
+ 1 10795
= 11709 11710
= 10792 10795
imp 11711 11712
* 1277 2457
+ 1 11714
= 11715 13
= 11714 5
imp 11716 11717
all 11718
spec 46 6742 1749
spec 11719 10794 11720
spec 11713 2457 11721
+ 2500 10792
= 11723 1
+ 2457 2500
= 4217 1
+ 2544 2500
= 11727 1
+ 10329 51
* 11729 11729
= 11730 1
* 295 1359
+ 11732 51
* 11733 11733
+ 1045 142
* 295 11735
+ 11736 51
* 11737 11737
= 11738 1
+ 765 1359
+ 11740 51
* 11741 127
* 1277 11742
+ 11730 11743
+ 1045 11735
+ 11745 51
* 11746 142
* 1277 11747
+ 266 11748
+ 2500 10795
= 11749 11750
+ 3189 51
= 1 11752
refl 11729
law 11754
subst 11753 11729 2171 1749 11755
+ 5350 51
* 11757 142
* 1277 11758
+ 2500 11759
= 11760 11750
= 1 11735
refl 1359
law 11763
subst 11762 1359 142 1749 11764
refl 11707
law 11766
subst 11761 142 1359 11765 11767
subst 11751 2171 11729 11756 11768
+ 2122 10408
+ 2122 11770
+ 765 11771
+ 765 11772
+ 765 11773
+ 765 11774
+ 6007 11775
+ 6007 11776
+ 6007 11777
+ 6007 11778
+ 6007 11779
+ 6007 11780
+ 6007 11781
+ 6007 11782
+ 1377 11783
+ 1377 11784
+ 1377 11785
+ 1377 11786
+ 127 11787
+ 127 11788
+ 127 11789
+ 127 11790
+ 51 11791
* 11752 11752
+ 11793 11748
= 1 11794
= 11794 1
+ 51 11775
+ 6007 10799
+ 6007 11798
+ 6007 11799
+ 6007 11800
+ 1377 11801
+ 1377 11802
+ 1377 11803
+ 1377 11804
+ 127 11805
+ 127 11806
+ 127 11807
+ 127 11808
+ 11797 11809
+ 1045 3561
+ 1045 11811
+ 1045 11812
+ 1045 11813
+ 51 11814
+ 10815 10827
+ 10815 11816
+ 10815 11817
+ 10815 11818
+ 1376 11819
+ 1376 11820
+ 1376 11821
+ 1376 11822
+ 142 11823
+ 142 11824
+ 142 11825
+ 142 11826
+ 11815 11827
= 11828 1
+ 11775 11809
+ 51 11830
+ 11814 11827
+ 51 11832
= 11833 249
= 11832 1
+ 6007 11774
+ 6007 11836
+ 6007 11837
+ 6007 11838
+ 6007 11839
+ 6007 11840
+ 6007 11841
+ 6007 11842
+ 1377 11843
+ 1377 11844
+ 1377 11845
+ 1377 11846
+ 127 11847
+ 127 11848
+ 127 11849
+ 127 11850
+ 765 11851
+ 10815 11813
+ 10815 11853
+ 10815 11854
+ 10815 11855
+ 10815 11856
+ 10815 11857
+ 10815 11858
+ 10815 11859
+ 1376 11860
+ 1376 11861
+ 1376 11862
+ 1376 11863
+ 142 11864
+ 142 11865
+ 142 11866
+ 142 11867
+ 1045 11868
= 11869 1
+ 765 11850
+ 127 11871
+ 1045 11867
+ 142 11873
= 11874 143
= 11873 1
+ 765 11849
+ 127 11877
+ 1045 11866
+ 142 11879
= 11880 143
= 11879 1
+ 765 11848
+ 127 11883
+ 1045 11865
+ 142 11885
= 11886 143
= 11885 1
+ 765 11847
+ 127 11889
+ 1045 11864
+ 142 11891
= 11892 143
= 11891 1
+ 765 11846
+ 1377 11895
+ 1045 11863
+ 1376 11897
= 11898 5579
= 11897 1
+ 765 11845
+ 1377 11901
+ 1045 11862
+ 1376 11903
= 11904 5579
= 11903 1
+ 765 11844
+ 1377 11907
+ 1045 11861
+ 1376 11909
= 11910 5579
= 11909 1
+ 765 11843
+ 1377 11913
+ 1045 11860
+ 1376 11915
= 11916 5579
= 11915 1
+ 765 11842
+ 6007 11919
+ 1045 11859
+ 10815 11921
= 11922 10946
= 11921 1
+ 765 11841
+ 6007 11925
+ 1045 11858
+ 10815 11927
= 11928 10946
= 11927 1
+ 765 11840
+ 6007 11931
+ 1045 11857
+ 10815 11933
= 11934 10946
= 11933 1
+ 765 11839
+ 6007 11937
+ 1045 11856
+ 10815 11939
= 11940 10946
= 11939 1
+ 765 11838
+ 6007 11943
+ 1045 11855
+ 10815 11945
= 11946 10946
= 11945 1
+ 765 11837
+ 6007 11949
+ 1045 11854
+ 10815 11951
= 11952 10946
= 11951 1
+ 765 11836
+ 6007 11955
+ 1045 11853
+ 10815 11957
= 11958 10946
+ 1045 10946
+ 10815 5350
= 11960 11961
+ 1894 8
+ 5 3590
= 11963 11964
all 11965
spec 34 765 1749
spec 11966 6007 11967
spec 11962 11774 11968
refl 11956
law 11970
subst 11959 11955 11776 11969 11971
spec 11962 11836 11968
subst 11954 11956 11777 11972 11973
refl 11950
law 11975
subst 11953 11949 11777 11974 11976
spec 11962 11837 11968
subst 11948 11950 11778 11977 11978
refl 11944
law 11980
subst 11947 11943 11778 11979 11981
spec 11962 11838 11968
subst 11942 11944 11779 11982 11983
refl 11938
law 11985
subst 11941 11937 11779 11984 11986
spec 11962 11839 11968
subst 11936 11938 11780 11987 11988
refl 11932
law 11990
subst 11935 11931 11780 11989 11991
spec 11962 11840 11968
subst 11930 11932 11781 11992 11993
refl 11926
law 11995
subst 11929 11925 11781 11994 11996
spec 11962 11841 11968
subst 11924 11926 11782 11997 11998
refl 11920
law 12000
subst 11923 11919 11782 11999 12001
spec 11962 11842 11968
subst 11918 11920 11783 12002 12003
refl 11914
law 12005
subst 11917 11913 11783 12004 12006
+ 1045 5579
+ 1376 5350
= 12008 12009
spec 11966 1377 11967
spec 12010 11843 12011
subst 11912 11914 11784 12007 12012
refl 11908
law 12014
subst 11911 11907 11784 12013 12015
spec 12010 11844 12011
subst 11906 11908 11785 12016 12017
refl 11902
law 12019
subst 11905 11901 11785 12018 12020
spec 12010 11845 12011
subst 11900 11902 11786 12021 12022
refl 11896
law 12024
subst 11899 11895 11786 12023 12025
spec 12010 11846 12011
subst 11894 11896 11787 12026 12027
refl 11890
law 12029
subst 11893 11889 11787 12028 12030
+ 1045 143
+ 142 5350
= 12032 12033
spec 11966 127 11967
spec 12034 11847 12035
subst 11888 11890 11788 12031 12036
refl 11884
law 12038
subst 11887 11883 11788 12037 12039
spec 12034 11848 12035
subst 11882 11884 11789 12040 12041
refl 11878
law 12043
subst 11881 11877 11789 12042 12044
spec 12034 11849 12035
subst 11876 11878 11790 12045 12046
refl 11872
law 12048
subst 11875 11871 11790 12047 12049
spec 12034 11850 12035
subst 11870 11872 11791 12050 12051
+ 11774 11809
+ 765 12053
+ 11813 11827
+ 1045 12055
= 12056 5350
= 12055 1
+ 6007 11773
+ 6007 12059
+ 6007 12060
+ 6007 12061
+ 6007 12062
+ 6007 12063
+ 6007 12064
+ 6007 12065
+ 1377 12066
+ 1377 12067
+ 1377 12068
+ 1377 12069
+ 127 12070
+ 127 12071
+ 127 12072
+ 127 12073
+ 765 12074
+ 10815 11812
+ 10815 12076
+ 10815 12077
+ 10815 12078
+ 10815 12079
+ 10815 12080
+ 10815 12081
+ 10815 12082
+ 1376 12083
+ 1376 12084
+ 1376 12085
+ 1376 12086
+ 142 12087
+ 142 12088
+ 142 12089
+ 142 12090
+ 1045 12091
= 12092 1
+ 765 12073
+ 127 12094
+ 1045 12090
+ 142 12096
= 12097 143
= 12096 1
+ 765 12072
+ 127 12100
+ 1045 12089
+ 142 12102
= 12103 143
= 12102 1
+ 765 12071
+ 127 12106
+ 1045 12088
+ 142 12108
= 12109 143
= 12108 1
+ 765 12070
+ 127 12112
+ 1045 12087
+ 142 12114
= 12115 143
= 12114 1
+ 765 12069
+ 1377 12118
+ 1045 12086
+ 1376 12120
= 12121 5579
= 12120 1
+ 765 12068
+ 1377 12124
+ 1045 12085
+ 1376 12126
= 12127 5579
= 12126 1
+ 765 12067
+ 1377 12130
+ 1045 12084
+ 1376 12132
= 12133 5579
= 12132 1
+ 765 12066
+ 1377 12136
+ 1045 12083
+ 1376 12138
= 12139 5579
= 12138 1
+ 765 12065
+ 6007 12142
+ 1045 12082
+ 10815 12144
= 12145 10946
= 12144 1
+ 765 12064
+ 6007 12148
+ 1045 12081
+ 10815 12150
= 12151 10946
= 12150 1
+ 765 12063
+ 6007 12154
+ 1045 12080
+ 10815 12156
= 12157 10946
= 12156 1
+ 765 12062
+ 6007 12160
+ 1045 12079
+ 10815 12162
= 12163 10946
= 12162 1
+ 765 12061
+ 6007 12166
+ 1045 12078
+ 10815 12168
= 12169 10946
= 12168 1
+ 765 12060
+ 6007 12172
+ 1045 12077
+ 10815 12174
= 12175 10946
= 12174 1
+ 765 12059
+ 6007 12178
+ 1045 12076
+ 10815 12180
= 12181 10946
spec 11962 11773 11968
refl 12179
law 12184
subst 12182 12178 11836 12183 12185
spec 11962 12059 11968
subst 12177 12179 11837 12186 12187
refl 12173
law 12189
subst 12176 12172 11837 12188 12190
spec 11962 12060 11968
subst 12171 12173 11838 12191 12192
refl 12167
law 12194
subst 12170 12166 11838 12193 12195
spec 11962 12061 11968
subst 12165 12167 11839 12196 12197
refl 12161
law 12199
subst 12164 12160 11839 12198 12200
spec 11962 12062 11968
subst 12159 12161 11840 12201 12202
refl 12155
law 12204
subst 12158 12154 11840 12203 12205
spec 11962 12063 11968
subst 12153 12155 11841 12206 12207
refl 12149
law 12209
subst 12152 12148 11841 12208 12210
spec 11962 12064 11968
subst 12147 12149 11842 12211 12212
refl 12143
law 12214
subst 12146 12142 11842 12213 12215
spec 11962 12065 11968
subst 12141 12143 11843 12216 12217
refl 12137
law 12219
subst 12140 12136 11843 12218 12220
spec 12010 12066 12011
subst 12135 12137 11844 12221 12222
refl 12131
law 12224
subst 12134 12130 11844 12223 12225
spec 12010 12067 12011
subst 12129 12131 11845 12226 12227
refl 12125
law 12229
subst 12128 12124 11845 12228 12230
spec 12010 12068 12011
subst 12123 12125 11846 12231 12232
refl 12119
law 12234
subst 12122 12118 11846 12233 12235
spec 12010 12069 12011
subst 12117 12119 11847 12236 12237
refl 12113
law 12239
subst 12116 12112 11847 12238 12240
spec 12034 12070 12035
subst 12111 12113 11848 12241 12242
refl 12107
law 12244
subst 12110 12106 11848 12243 12245
spec 12034 12071 12035
subst 12105 12107 11849 12246 12247
refl 12101
law 12249
subst 12104 12100 11849 12248 12250
spec 12034 12072 12035
subst 12099 12101 11850 12251 12252
refl 12095
law 12254
subst 12098 12094 11850 12253 12255
spec 12034 12073 12035
subst 12093 12095 11851 12256 12257
+ 11773 11809
+ 765 12259
+ 11812 11827
+ 1045 12261
= 12262 5350
= 12261 1
+ 6007 11772
+ 6007 12265
+ 6007 12266
+ 6007 12267
+ 6007 12268
+ 6007 12269
+ 6007 12270
+ 6007 12271
+ 1377 12272
+ 1377 12273
+ 1377 12274
+ 1377 12275
+ 127 12276
+ 127 12277
+ 127 12278
+ 127 12279
+ 765 12280
+ 10815 11811
+ 10815 12282
+ 10815 12283
+ 10815 12284
+ 10815 12285
+ 10815 12286
+ 10815 12287
+ 10815 12288
+ 1376 12289
+ 1376 12290
+ 1376 12291
+ 1376 12292
+ 142 12293
+ 142 12294
+ 142 12295
+ 142 12296
+ 1045 12297
= 12298 1
+ 765 12279
+ 127 12300
+ 1045 12296
+ 142 12302
= 12303 143
= 12302 1
+ 765 12278
+ 127 12306
+ 1045 12295
+ 142 12308
= 12309 143
= 12308 1
+ 765 12277
+ 127 12312
+ 1045 12294
+ 142 12314
= 12315 143
= 12314 1
+ 765 12276
+ 127 12318
+ 1045 12293
+ 142 12320
= 12321 143
= 12320 1
+ 765 12275
+ 1377 12324
+ 1045 12292
+ 1376 12326
= 12327 5579
= 12326 1
+ 765 12274
+ 1377 12330
+ 1045 12291
+ 1376 12332
= 12333 5579
= 12332 1
+ 765 12273
+ 1377 12336
+ 1045 12290
+ 1376 12338
= 12339 5579
= 12338 1
+ 765 12272
+ 1377 12342
+ 1045 12289
+ 1376 12344
= 12345 5579
= 12344 1
+ 765 12271
+ 6007 12348
+ 1045 12288
+ 10815 12350
= 12351 10946
= 12350 1
+ 765 12270
+ 6007 12354
+ 1045 12287
+ 10815 12356
= 12357 10946
= 12356 1
+ 765 12269
+ 6007 12360
+ 1045 12286
+ 10815 12362
= 12363 10946
= 12362 1
+ 765 12268
+ 6007 12366
+ 1045 12285
+ 10815 12368
= 12369 10946
= 12368 1
+ 765 12267
+ 6007 12372
+ 1045 12284
+ 10815 12374
= 12375 10946
= 12374 1
+ 765 12266
+ 6007 12378
+ 1045 12283
+ 10815 12380
= 12381 10946
= 12380 1
+ 765 12265
+ 6007 12384
+ 1045 12282
+ 10815 12386
= 12387 10946
spec 11962 11772 11968
refl 12385
law 12390
subst 12388 12384 12059 12389 12391
spec 11962 12265 11968
subst 12383 12385 12060 12392 12393
refl 12379
law 12395
subst 12382 12378 12060 12394 12396
spec 11962 12266 11968
subst 12377 12379 12061 12397 12398
refl 12373
law 12400
subst 12376 12372 12061 12399 12401
spec 11962 12267 11968
subst 12371 12373 12062 12402 12403
refl 12367
law 12405
subst 12370 12366 12062 12404 12406
spec 11962 12268 11968
subst 12365 12367 12063 12407 12408
refl 12361
law 12410
subst 12364 12360 12063 12409 12411
spec 11962 12269 11968
subst 12359 12361 12064 12412 12413
refl 12355
law 12415
subst 12358 12354 12064 12414 12416
spec 11962 12270 11968
subst 12353 12355 12065 12417 12418
refl 12349
law 12420
subst 12352 12348 12065 12419 12421
spec 11962 12271 11968
subst 12347 12349 12066 12422 12423
refl 12343
law 12425
subst 12346 12342 12066 12424 12426
spec 12010 12272 12011
subst 12341 12343 12067 12427 12428
refl 12337
law 12430
subst 12340 12336 12067 12429 12431
spec 12010 12273 12011
subst 12335 12337 12068 12432 12433
refl 12331
law 12435
subst 12334 12330 12068 12434 12436
spec 12010 12274 12011
subst 12329 12331 12069 12437 12438
refl 12325
law 12440
subst 12328 12324 12069 12439 12441
spec 12010 12275 12011
subst 12323 12325 12070 12442 12443
refl 12319
law 12445
subst 12322 12318 12070 12444 12446
spec 12034 12276 12035
subst 12317 12319 12071 12447 12448
refl 12313
law 12450
subst 12316 12312 12071 12449 12451
spec 12034 12277 12035
subst 12311 12313 12072 12452 12453
refl 12307
law 12455
subst 12310 12306 12072 12454 12456
spec 12034 12278 12035
subst 12305 12307 12073 12457 12458
refl 12301
law 12460
subst 12304 12300 12073 12459 12461
spec 12034 12279 12035
subst 12299 12301 12074 12462 12463
+ 11772 11809
+ 765 12465
+ 11811 11827
+ 1045 12467
= 12468 5350
= 12467 1
+ 6007 11771
+ 6007 12471
+ 6007 12472
+ 6007 12473
+ 6007 12474
+ 6007 12475
+ 6007 12476
+ 6007 12477
+ 1377 12478
+ 1377 12479
+ 1377 12480
+ 1377 12481
+ 127 12482
+ 127 12483
+ 127 12484
+ 127 12485
+ 765 12486
+ 10815 3561
+ 10815 12488
+ 10815 12489
+ 10815 12490
+ 10815 12491
+ 10815 12492
+ 10815 12493
+ 10815 12494
+ 1376 12495
+ 1376 12496
+ 1376 12497
+ 1376 12498
+ 142 12499
+ 142 12500
+ 142 12501
+ 142 12502
+ 1045 12503
= 12504 1
+ 765 12485
+ 127 12506
+ 1045 12502
+ 142 12508
= 12509 143
= 12508 1
+ 765 12484
+ 127 12512
+ 1045 12501
+ 142 12514
= 12515 143
= 12514 1
+ 765 12483
+ 127 12518
+ 1045 12500
+ 142 12520
= 12521 143
= 12520 1
+ 765 12482
+ 127 12524
+ 1045 12499
+ 142 12526
= 12527 143
= 12526 1
+ 765 12481
+ 1377 12530
+ 1045 12498
+ 1376 12532
= 12533 5579
= 12532 1
+ 765 12480
+ 1377 12536
+ 1045 12497
+ 1376 12538
= 12539 5579
= 12538 1
+ 765 12479
+ 1377 12542
+ 1045 12496
+ 1376 12544
= 12545 5579
= 12544 1
+ 765 12478
+ 1377 12548
+ 1045 12495
+ 1376 12550
= 12551 5579
= 12550 1
+ 765 12477
+ 6007 12554
+ 1045 12494
+ 10815 12556
= 12557 10946
= 12556 1
+ 765 12476
+ 6007 12560
+ 1045 12493
+ 10815 12562
= 12563 10946
= 12562 1
+ 765 12475
+ 6007 12566
+ 1045 12492
+ 10815 12568
= 12569 10946
= 12568 1
+ 765 12474
+ 6007 12572
+ 1045 12491
+ 10815 12574
= 12575 10946
= 12574 1
+ 765 12473
+ 6007 12578
+ 1045 12490
+ 10815 12580
= 12581 10946
= 12580 1
+ 765 12472
+ 6007 12584
+ 1045 12489
+ 10815 12586
= 12587 10946
= 12586 1
+ 765 12471
+ 6007 12590
+ 1045 12488
+ 10815 12592
= 12593 10946
spec 11962 11771 11968
refl 12591
law 12596
subst 12594 12590 12265 12595 12597
spec 11962 12471 11968
subst 12589 12591 12266 12598 12599
refl 12585
law 12601
subst 12588 12584 12266 12600 12602
spec 11962 12472 11968
subst 12583 12585 12267 12603 12604
refl 12579
law 12606
subst 12582 12578 12267 12605 12607
spec 11962 12473 11968
subst 12577 12579 12268 12608 12609
refl 12573
law 12611
subst 12576 12572 12268 12610 12612
spec 11962 12474 11968
subst 12571 12573 12269 12613 12614
refl 12567
law 12616
subst 12570 12566 12269 12615 12617
spec 11962 12475 11968
subst 12565 12567 12270 12618 12619
refl 12561
law 12621
subst 12564 12560 12270 12620 12622
spec 11962 12476 11968
subst 12559 12561 12271 12623 12624
refl 12555
law 12626
subst 12558 12554 12271 12625 12627
spec 11962 12477 11968
subst 12553 12555 12272 12628 12629
refl 12549
law 12631
subst 12552 12548 12272 12630 12632
spec 12010 12478 12011
subst 12547 12549 12273 12633 12634
refl 12543
law 12636
subst 12546 12542 12273 12635 12637
spec 12010 12479 12011
subst 12541 12543 12274 12638 12639
refl 12537
law 12641
subst 12540 12536 12274 12640 12642
spec 12010 12480 12011
subst 12535 12537 12275 12643 12644
refl 12531
law 12646
subst 12534 12530 12275 12645 12647
spec 12010 12481 12011
subst 12529 12531 12276 12648 12649
refl 12525
law 12651
subst 12528 12524 12276 12650 12652
spec 12034 12482 12035
subst 12523 12525 12277 12653 12654
refl 12519
law 12656
subst 12522 12518 12277 12655 12657
spec 12034 12483 12035
subst 12517 12519 12278 12658 12659
refl 12513
law 12661
subst 12516 12512 12278 12660 12662
spec 12034 12484 12035
subst 12511 12513 12279 12663 12664
refl 12507
law 12666
subst 12510 12506 12279 12665 12667
spec 12034 12485 12035
subst 12505 12507 12280 12668 12669
+ 11771 11809
+ 765 12671
+ 3561 11827
+ 1045 12673
= 12674 5350
= 12673 1
+ 6007 11770
+ 6007 12677
+ 6007 12678
+ 6007 12679
+ 6007 12680
+ 6007 12681
+ 6007 12682
+ 6007 12683
+ 1377 12684
+ 1377 12685
+ 1377 12686
+ 1377 12687
+ 127 12688
+ 127 12689
+ 127 12690
+ 127 12691
+ 2122 12692
+ 10815 3560
+ 10815 12694
+ 10815 12695
+ 10815 12696
+ 10815 12697
+ 10815 12698
+ 10815 12699
+ 10815 12700
+ 1376 12701
+ 1376 12702
+ 1376 12703
+ 1376 12704
+ 142 12705
+ 142 12706
+ 142 12707
+ 142 12708
+ 2167 12709
= 12710 1
+ 2122 12691
+ 127 12712
+ 2167 12708
+ 142 12714
= 12715 143
= 12714 1
+ 2122 12690
+ 127 12718
+ 2167 12707
+ 142 12720
= 12721 143
= 12720 1
+ 2122 12689
+ 127 12724
+ 2167 12706
+ 142 12726
= 12727 143
= 12726 1
+ 2122 12688
+ 127 12730
+ 2167 12705
+ 142 12732
= 12733 143
= 12732 1
+ 2122 12687
+ 1377 12736
+ 2167 12704
+ 1376 12738
= 12739 5579
= 12738 1
+ 2122 12686
+ 1377 12742
+ 2167 12703
+ 1376 12744
= 12745 5579
= 12744 1
+ 2122 12685
+ 1377 12748
+ 2167 12702
+ 1376 12750
= 12751 5579
= 12750 1
+ 2122 12684
+ 1377 12754
+ 2167 12701
+ 1376 12756
= 12757 5579
= 12756 1
+ 2122 12683
+ 6007 12760
+ 2167 12700
+ 10815 12762
= 12763 10946
= 12762 1
+ 2122 12682
+ 6007 12766
+ 2167 12699
+ 10815 12768
= 12769 10946
= 12768 1
+ 2122 12681
+ 6007 12772
+ 2167 12698
+ 10815 12774
= 12775 10946
= 12774 1
+ 2122 12680
+ 6007 12778
+ 2167 12697
+ 10815 12780
= 12781 10946
= 12780 1
+ 2122 12679
+ 6007 12784
+ 2167 12696
+ 10815 12786
= 12787 10946
= 12786 1
+ 2122 12678
+ 6007 12790
+ 2167 12695
+ 10815 12792
= 12793 10946
= 12792 1
+ 2122 12677
+ 6007 12796
+ 2167 12694
+ 10815 12798
= 12799 10946
+ 2167 10946
+ 10815 5599
= 12801 12802
+ 2405 8
+ 5 3571
= 12804 12805
all 12806
spec 34 2122 1749
spec 12807 6007 12808
spec 12803 11770 12809
refl 12797
law 12811
subst 12800 12796 12471 12810 12812
spec 12803 12677 12809
subst 12795 12797 12472 12813 12814
refl 12791
law 12816
subst 12794 12790 12472 12815 12817
spec 12803 12678 12809
subst 12789 12791 12473 12818 12819
refl 12785
law 12821
subst 12788 12784 12473 12820 12822
spec 12803 12679 12809
subst 12783 12785 12474 12823 12824
refl 12779
law 12826
subst 12782 12778 12474 12825 12827
spec 12803 12680 12809
subst 12777 12779 12475 12828 12829
refl 12773
law 12831
subst 12776 12772 12475 12830 12832
spec 12803 12681 12809
subst 12771 12773 12476 12833 12834
refl 12767
law 12836
subst 12770 12766 12476 12835 12837
spec 12803 12682 12809
subst 12765 12767 12477 12838 12839
refl 12761
law 12841
subst 12764 12760 12477 12840 12842
spec 12803 12683 12809
subst 12759 12761 12478 12843 12844
refl 12755
law 12846
subst 12758 12754 12478 12845 12847
+ 2167 5579
+ 1376 5599
= 12849 12850
spec 12807 1377 12808
spec 12851 12684 12852
subst 12753 12755 12479 12848 12853
refl 12749
law 12855
subst 12752 12748 12479 12854 12856
spec 12851 12685 12852
subst 12747 12749 12480 12857 12858
refl 12743
law 12860
subst 12746 12742 12480 12859 12861
spec 12851 12686 12852
subst 12741 12743 12481 12862 12863
refl 12737
law 12865
subst 12740 12736 12481 12864 12866
spec 12851 12687 12852
subst 12735 12737 12482 12867 12868
refl 12731
law 12870
subst 12734 12730 12482 12869 12871
+ 2167 143
+ 142 5599
= 12873 12874
spec 12807 127 12808
spec 12875 12688 12876
subst 12729 12731 12483 12872 12877
refl 12725
law 12879
subst 12728 12724 12483 12878 12880
spec 12875 12689 12876
subst 12723 12725 12484 12881 12882
refl 12719
law 12884
subst 12722 12718 12484 12883 12885
spec 12875 12690 12876
subst 12717 12719 12485 12886 12887
refl 12713
law 12889
subst 12716 12712 12485 12888 12890
spec 12875 12691 12876
subst 12711 12713 12486 12891 12892
+ 11770 11809
+ 2122 12894
+ 3560 11827
+ 2167 12896
= 12897 5599
= 12896 1
+ 6007 10408
+ 6007 12900
+ 6007 12901
+ 6007 12902
+ 6007 12903
+ 6007 12904
+ 6007 12905
+ 6007 12906
+ 1377 12907
+ 1377 12908
+ 1377 12909
+ 1377 12910
+ 127 12911
+ 127 12912
+ 127 12913
+ 127 12914
+ 2122 12915
+ 10815 3559
+ 10815 12917
+ 10815 12918
+ 10815 12919
+ 10815 12920
+ 10815 12921
+ 10815 12922
+ 10815 12923
+ 1376 12924
+ 1376 12925
+ 1376 12926
+ 1376 12927
+ 142 12928
+ 142 12929
+ 142 12930
+ 142 12931
+ 2167 12932
= 12933 1
+ 2122 12914
+ 127 12935
+ 2167 12931
+ 142 12937
= 12938 143
= 12937 1
+ 2122 12913
+ 127 12941
+ 2167 12930
+ 142 12943
= 12944 143
= 12943 1
+ 2122 12912
+ 127 12947
+ 2167 12929
+ 142 12949
= 12950 143
= 12949 1
+ 2122 12911
+ 127 12953
+ 2167 12928
+ 142 12955
= 12956 143
= 12955 1
+ 2122 12910
+ 1377 12959
+ 2167 12927
+ 1376 12961
= 12962 5579
= 12961 1
+ 2122 12909
+ 1377 12965
+ 2167 12926
+ 1376 12967
= 12968 5579
= 12967 1
+ 2122 12908
+ 1377 12971
+ 2167 12925
+ 1376 12973
= 12974 5579
= 12973 1
+ 2122 12907
+ 1377 12977
+ 2167 12924
+ 1376 12979
= 12980 5579
= 12979 1
+ 2122 12906
+ 6007 12983
+ 2167 12923
+ 10815 12985
= 12986 10946
= 12985 1
+ 2122 12905
+ 6007 12989
+ 2167 12922
+ 10815 12991
= 12992 10946
= 12991 1
+ 2122 12904
+ 6007 12995
+ 2167 12921
+ 10815 12997
= 12998 10946
= 12997 1
+ 2122 12903
+ 6007 13001
+ 2167 12920
+ 10815 13003
= 13004 10946
= 13003 1
+ 2122 12902
+ 6007 13007
+ 2167 12919
+ 10815 13009
= 13010 10946
= 13009 1
+ 2122 12901
+ 6007 13013
+ 2167 12918
+ 10815 13015
= 13016 10946
= 13015 1
+ 2122 12900
+ 6007 13019
+ 2167 12917
+ 10815 13021
= 13022 10946
spec 12803 10408 12809
refl 13020
law 13025
subst 13023 13019 12677 13024 13026
spec 12803 12900 12809
subst 13018 13020 12678 13027 13028
refl 13014
law 13030
subst 13017 13013 12678 13029 13031
spec 12803 12901 12809
subst 13012 13014 12679 13032 13033
refl 13008
law 13035
subst 13011 13007 12679 13034 13036
spec 12803 12902 12809
subst 13006 13008 12680 13037 13038
refl 13002
law 13040
subst 13005 13001 12680 13039 13041
spec 12803 12903 12809
subst 13000 13002 12681 13042 13043
refl 12996
law 13045
subst 12999 12995 12681 13044 13046
spec 12803 12904 12809
subst 12994 12996 12682 13047 13048
refl 12990
law 13050
subst 12993 12989 12682 13049 13051
spec 12803 12905 12809
subst 12988 12990 12683 13052 13053
refl 12984
law 13055
subst 12987 12983 12683 13054 13056
spec 12803 12906 12809
subst 12982 12984 12684 13057 13058
refl 12978
law 13060
subst 12981 12977 12684 13059 13061
spec 12851 12907 12852
subst 12976 12978 12685 13062 13063
refl 12972
law 13065
subst 12975 12971 12685 13064 13066
spec 12851 12908 12852
subst 12970 12972 12686 13067 13068
refl 12966
law 13070
subst 12969 12965 12686 13069 13071
spec 12851 12909 12852
subst 12964 12966 12687 13072 13073
refl 12960
law 13075
subst 12963 12959 12687 13074 13076
spec 12851 12910 12852
subst 12958 12960 12688 13077 13078
refl 12954
law 13080
subst 12957 12953 12688 13079 13081
spec 12875 12911 12876
subst 12952 12954 12689 13082 13083
refl 12948
law 13085
subst 12951 12947 12689 13084 13086
spec 12875 12912 12876
subst 12946 12948 12690 13087 13088
refl 12942
law 13090
subst 12945 12941 12690 13089 13091
spec 12875 12913 12876
subst 12940 12942 12691 13092 13093
refl 12936
law 13095
subst 12939 12935 12691 13094 13096
spec 12875 12914 12876
subst 12934 12936 12692 13097 13098
+ 10408 11809
+ 2122 13100
+ 3559 11827
+ 2167 13102
= 13103 5599
= 13102 1
+ 6007 2122
+ 6007 13106
+ 6007 13107
+ 6007 13108
+ 6007 13109
+ 6007 13110
+ 6007 13111
+ 6007 13112
+ 1377 13113
+ 1377 13114
+ 1377 13115
+ 1377 13116
+ 127 13117
+ 127 13118
+ 127 13119
+ 127 13120
+ 2122 13121
+ 10815 2167
+ 10815 13123
+ 10815 13124
+ 10815 13125
+ 10815 13126
+ 10815 13127
+ 10815 13128
+ 10815 13129
+ 1376 13130
+ 1376 13131
+ 1376 13132
+ 1376 13133
+ 142 13134
+ 142 13135
+ 142 13136
+ 142 13137
+ 2167 13138
= 13139 1
+ 2122 13120
+ 127 13141
+ 2167 13137
+ 142 13143
= 13144 143
= 13143 1
+ 2122 13119
+ 127 13147
+ 2167 13136
+ 142 13149
= 13150 143
= 13149 1
+ 2122 13118
+ 127 13153
+ 2167 13135
+ 142 13155
= 13156 143
= 13155 1
+ 2122 13117
+ 127 13159
+ 2167 13134
+ 142 13161
= 13162 143
= 13161 1
+ 2122 13116
+ 1377 13165
+ 2167 13133
+ 1376 13167
= 13168 5579
= 13167 1
+ 2122 13115
+ 1377 13171
+ 2167 13132
+ 1376 13173
= 13174 5579
= 13173 1
+ 2122 13114
+ 1377 13177
+ 2167 13131
+ 1376 13179
= 13180 5579
= 13179 1
+ 2122 13113
+ 1377 13183
+ 2167 13130
+ 1376 13185
= 13186 5579
= 13185 1
+ 2122 13112
+ 6007 13189
+ 2167 13129
+ 10815 13191
= 13192 10946
= 13191 1
+ 2122 13111
+ 6007 13195
+ 2167 13128
+ 10815 13197
= 13198 10946
= 13197 1
+ 2122 13110
+ 6007 13201
+ 2167 13127
+ 10815 13203
= 13204 10946
= 13203 1
+ 2122 13109
+ 6007 13207
+ 2167 13126
+ 10815 13209
= 13210 10946
= 13209 1
+ 2122 13108
+ 6007 13213
+ 2167 13125
+ 10815 13215
= 13216 10946
= 13215 1
+ 2122 13107
+ 6007 13219
+ 2167 13124
+ 10815 13221
= 13222 10946
= 13221 1
+ 2122 13106
+ 6007 13225
+ 2167 13123
+ 10815 13227
= 13228 10946
spec 12803 2122 12809
refl 13226
law 13231
subst 13229 13225 12900 13230 13232
spec 12803 13106 12809
subst 13224 13226 12901 13233 13234
refl 13220
law 13236
subst 13223 13219 12901 13235 13237
spec 12803 13107 12809
subst 13218 13220 12902 13238 13239
refl 13214
law 13241
subst 13217 13213 12902 13240 13242
spec 12803 13108 12809
subst 13212 13214 12903 13243 13244
refl 13208
law 13246
subst 13211 13207 12903 13245 13247
spec 12803 13109 12809
subst 13206 13208 12904 13248 13249
refl 13202
law 13251
subst 13205 13201 12904 13250 13252
spec 12803 13110 12809
subst 13200 13202 12905 13253 13254
refl 13196
law 13256
subst 13199 13195 12905 13255 13257
spec 12803 13111 12809
subst 13194 13196 12906 13258 13259
refl 13190
law 13261
subst 13193 13189 12906 13260 13262
spec 12803 13112 12809
subst 13188 13190 12907 13263 13264
refl 13184
law 13266
subst 13187 13183 12907 13265 13267
spec 12851 13113 12852
subst 13182 13184 12908 13268 13269
refl 13178
law 13271
subst 13181 13177 12908 13270 13272
spec 12851 13114 12852
subst 13176 13178 12909 13273 13274
refl 13172
law 13276
subst 13175 13171 12909 13275 13277
spec 12851 13115 12852
subst 13170 13172 12910 13278 13279
refl 13166
law 13281
subst 13169 13165 12910 13280 13282
spec 12851 13116 12852
subst 13164 13166 12911 13283 13284
refl 13160
law 13286
subst 13163 13159 12911 13285 13287
spec 12875 13117 12876
subst 13158 13160 12912 13288 13289
refl 13154
law 13291
subst 13157 13153 12912 13290 13292
spec 12875 13118 12876
subst 13152 13154 12913 13293 13294
refl 13148
law 13296
subst 13151 13147 12913 13295 13297
spec 12875 13119 12876
subst 13146 13148 12914 13298 13299
refl 13142
law 13301
subst 13145 13141 12914 13300 13302
spec 12875 13120 12876
subst 13140 13142 12915 13303 13304
+ 2122 11809
+ 2122 13306
+ 2167 11827
+ 2167 13308
= 13309 5599
= 13308 1
+ 2122 11808
+ 127 13312
+ 2167 11826
+ 142 13314
= 13315 143
= 13314 1
+ 2122 11807
+ 127 13318
+ 2167 11825
+ 142 13320
= 13321 143
= 13320 1
+ 2122 11806
+ 127 13324
+ 2167 11824
+ 142 13326
= 13327 143
= 13326 1
+ 2122 11805
+ 127 13330
+ 2167 11823
+ 142 13332
= 13333 143
= 13332 1
+ 2122 11804
+ 1377 13336
+ 2167 11822
+ 1376 13338
= 13339 5579
= 13338 1
+ 2122 11803
+ 1377 13342
+ 2167 11821
+ 1376 13344
= 13345 5579
= 13344 1
+ 2122 11802
+ 1377 13348
+ 2167 11820
+ 1376 13350
= 13351 5579
= 13350 1
+ 2122 11801
+ 1377 13354
+ 2167 11819
+ 1376 13356
= 13357 5579
= 13356 1
+ 2122 11800
+ 6007 13360
+ 2167 11818
+ 10815 13362
= 13363 10946
= 13362 1
+ 2122 11799
+ 6007 13366
+ 2167 11817
+ 10815 13368
= 13369 10946
= 13368 1
+ 2122 11798
+ 6007 13372
+ 2167 11816
+ 10815 13374
= 13375 10946
= 13374 1
+ 2122 10799
+ 6007 13378
+ 2167 10827
+ 10815 13380
= 13381 10946
= 13380 1
+ 2122 10798
+ 6007 13384
+ 2167 10826
+ 10815 13386
= 13387 10946
= 13386 1
+ 2122 10797
+ 6007 13390
+ 2167 10825
+ 10815 13392
= 13393 10946
= 13392 1
+ 2122 6007
+ 6007 13396
+ 2167 10815
+ 10815 13398
= 13399 10946
spec 5686 6007 5687
refl 13397
law 13402
subst 13400 13396 13106 13401 13403
spec 12803 6007 12809
subst 13395 13397 13107 13404 13405
refl 13391
law 13407
subst 13394 13390 13107 13406 13408
spec 12803 10797 12809
subst 13389 13391 13108 13409 13410
refl 13385
law 13412
subst 13388 13384 13108 13411 13413
spec 12803 10798 12809
subst 13383 13385 13109 13414 13415
refl 13379
law 13417
subst 13382 13378 13109 13416 13418
spec 12803 10799 12809
subst 13377 13379 13110 13419 13420
refl 13373
law 13422
subst 13376 13372 13110 13421 13423
spec 12803 11798 12809
subst 13371 13373 13111 13424 13425
refl 13367
law 13427
subst 13370 13366 13111 13426 13428
spec 12803 11799 12809
subst 13365 13367 13112 13429 13430
refl 13361
law 13432
subst 13364 13360 13112 13431 13433
spec 12803 11800 12809
subst 13359 13361 13113 13434 13435
refl 13355
law 13437
subst 13358 13354 13113 13436 13438
spec 12851 11801 12852
subst 13353 13355 13114 13439 13440
refl 13349
law 13442
subst 13352 13348 13114 13441 13443
spec 12851 11802 12852
subst 13347 13349 13115 13444 13445
refl 13343
law 13447
subst 13346 13342 13115 13446 13448
spec 12851 11803 12852
subst 13341 13343 13116 13449 13450
refl 13337
law 13452
subst 13340 13336 13116 13451 13453
spec 12851 11804 12852
subst 13335 13337 13117 13454 13455
refl 13331
law 13457
subst 13334 13330 13117 13456 13458
spec 12875 11805 12876
subst 13329 13331 13118 13459 13460
refl 13325
law 13462
subst 13328 13324 13118 13461 13463
spec 12875 11806 12876
subst 13323 13325 13119 13464 13465
refl 13319
law 13467
subst 13322 13318 13119 13466 13468
spec 12875 11807 12876
subst 13317 13319 13120 13469 13470
refl 13313
law 13472
subst 13316 13312 13120 13471 13473
spec 12875 11808 12876
subst 13311 13313 13121 13474 13475
refl 13307
law 13477
subst 13310 13306 13121 13476 13478
+ 3559 1
+ 2167 5599
= 13480 13481
+ 2405 5
+ 13483 1
= 13484 12804
all 13485
spec 23 2122 1749
spec 13486 2122 13487
spec 13482 11809 13488
subst 13105 13307 13122 13479 13489
subst 13105 13122 12915 13305 13490
refl 13101
law 13492
subst 13104 13100 12915 13491 13493
+ 3560 1
+ 2167 13480
= 13495 13496
spec 13486 10408 13487
spec 13497 11809 13498
subst 12899 13101 12916 13494 13499
subst 12899 12916 12692 13099 13500
refl 12895
law 13502
subst 12898 12894 12692 13501 13503
+ 3561 1
+ 2167 13495
= 13505 13506
spec 13486 11770 13487
spec 13507 11809 13508
subst 12676 12895 12693 13504 13509
subst 12676 12693 12486 12893 13510
refl 12672
law 13512
subst 12675 12671 12486 13511 13513
+ 11811 1
+ 1045 13505
= 13515 13516
+ 1894 5
+ 13518 1
= 13519 11963
all 13520
spec 23 765 1749
spec 13521 11771 13522
spec 13517 11809 13523
subst 12470 12672 12487 13514 13524
subst 12470 12487 12280 12670 13525
refl 12466
law 13527
subst 12469 12465 12280 13526 13528
+ 11812 1
+ 1045 13515
= 13530 13531
spec 13521 11772 13522
spec 13532 11809 13533
subst 12264 12466 12281 13529 13534
subst 12264 12281 12074 12464 13535
refl 12260
law 13537
subst 12263 12259 12074 13536 13538
+ 11813 1
+ 1045 13530
= 13540 13541
spec 13521 11773 13522
spec 13542 11809 13543
subst 12058 12260 12075 13539 13544
subst 12058 12075 11851 12258 13545
refl 12054
law 13547
subst 12057 12053 11851 13546 13548
+ 11814 1
+ 1045 13540
= 13550 13551
spec 13521 11774 13522
spec 13552 11809 13553
subst 11835 12054 11852 13549 13554
subst 11835 11852 11791 12052 13555
refl 11831
law 13557
subst 11834 11830 11791 13556 13558
+ 11815 1
+ 51 13550
= 13560 13561
spec 3079 11775 3080
spec 13562 11809 13563
subst 11829 11831 11792 13559 13564
+ 11797 11743
+ 11815 11748
= 13567 13560
= 11748 1
+ 1377 10797
+ 127 13570
* 3064 13571
+ 1376 10825
+ 142 13573
* 3064 13574
= 13575 1
+ 1377 11799
+ 1377 13577
+ 1377 13578
+ 127 13579
+ 127 13580
+ 127 13581
+ 13571 13582
+ 1376 11817
+ 1376 13584
+ 1376 13585
+ 142 13586
+ 142 13587
+ 142 13588
+ 13574 13589
= 13590 1
+ 13570 13582
+ 127 13592
+ 13573 13589
+ 142 13594
= 13595 143
= 13594 1
+ 127 11804
+ 127 13598
+ 127 13599
+ 1377 13600
+ 142 11822
+ 142 13602
+ 142 13603
+ 1376 13604
= 13605 1
+ 1377 13599
+ 127 13607
+ 1376 13603
+ 142 13609
= 13610 143
= 13609 1
+ 1377 13598
+ 127 13613
+ 1376 13602
+ 142 13615
= 13616 143
spec 9402 11804 9403
refl 13614
law 13619
subst 13617 13613 11806 13618 13620
spec 9402 13598 9403
subst 13612 13614 11807 13621 13622
refl 13608
law 13624
subst 13611 13607 11807 13623 13625
spec 9402 13599 9403
subst 13606 13608 11808 13626 13627
+ 10797 13582
+ 1377 13629
+ 10825 13589
+ 1376 13631
= 13632 5579
= 13631 1
+ 1377 11800
+ 1377 13635
+ 1377 13636
+ 127 13637
+ 127 13638
+ 127 13639
+ 6007 13640
+ 1376 11818
+ 1376 13642
+ 1376 13643
+ 142 13644
+ 142 13645
+ 142 13646
+ 10815 13647
= 13648 1
+ 6007 13639
+ 127 13650
+ 10815 13646
+ 142 13652
= 13653 143
= 13652 1
+ 6007 13638
+ 127 13656
+ 10815 13645
+ 142 13658
= 13659 143
= 13658 1
+ 6007 13637
+ 127 13662
+ 10815 13644
+ 142 13664
= 13665 143
= 13664 1
+ 6007 13636
+ 1377 13668
+ 10815 13643
+ 1376 13670
= 13671 5579
= 13670 1
+ 6007 13635
+ 1377 13674
+ 10815 13642
+ 1376 13676
= 13677 5579
+ 10815 5579
+ 1376 10946
= 13679 13680
spec 11406 1377 11407
spec 13681 11800 13682
refl 13675
law 13684
subst 13678 13674 11802 13683 13685
spec 13681 13635 13682
subst 13673 13675 11803 13686 13687
refl 13669
law 13689
subst 13672 13668 11803 13688 13690
spec 13681 13636 13682
subst 13667 13669 11804 13691 13692
refl 13663
law 13694
subst 13666 13662 11804 13693 13695
spec 11425 13637 11426
subst 13661 13663 13598 13696 13697
refl 13657
law 13699
subst 13660 13656 13598 13698 13700
spec 11425 13638 11426
subst 13655 13657 13599 13701 13702
refl 13651
law 13704
subst 13654 13650 13599 13703 13705
spec 11425 13639 11426
subst 13649 13651 13600 13706 13707
+ 6007 13582
+ 6007 13709
+ 10815 13589
+ 10815 13711
= 13712 10946
= 13711 1
+ 6007 13581
+ 127 13715
+ 10815 13588
+ 142 13717
= 13718 143
= 13717 1
+ 6007 13580
+ 127 13721
+ 10815 13587
+ 142 13723
= 13724 143
= 13723 1
+ 6007 13579
+ 127 13727
+ 10815 13586
+ 142 13729
= 13730 143
= 13729 1
+ 6007 13578
+ 1377 13733
+ 10815 13585
+ 1376 13735
= 13736 5579
= 13735 1
+ 6007 13577
+ 1377 13739
+ 10815 13584
+ 1376 13741
= 13742 5579
spec 13681 11799 13682
refl 13740
law 13745
subst 13743 13739 13635 13744 13746
spec 13681 13577 13682
subst 13738 13740 13636 13747 13748
refl 13734
law 13750
subst 13737 13733 13636 13749 13751
spec 13681 13578 13682
subst 13732 13734 13637 13752 13753
refl 13728
law 13755
subst 13731 13727 13637 13754 13756
spec 11425 13579 11426
subst 13726 13728 13638 13757 13758
refl 13722
law 13760
subst 13725 13721 13638 13759 13761
spec 11425 13580 11426
subst 13720 13722 13639 13762 13763
refl 13716
law 13765
subst 13719 13715 13639 13764 13766
spec 11425 13581 11426
subst 13714 13716 13640 13767 13768
refl 13710
law 13770
subst 13713 13709 13640 13769 13771
+ 10825 1
+ 10815 10946
= 13773 13774
+ 10978 5
+ 13776 1
= 13777 11402
all 13778
spec 23 6007 1749
spec 13779 6007 13780
spec 13775 13582 13781
subst 13634 13710 13641 13772 13782
subst 13634 13641 13600 13708 13783
refl 13630
law 13785
subst 13633 13629 13600 13784 13786
+ 13573 1
+ 1376 13773
= 13788 13789
spec 8520 10797 8521
spec 13790 13582 13791
subst 13597 13630 13601 13787 13792
subst 13597 13601 11808 13628 13793
refl 13593
law 13795
subst 13596 13592 11808 13794 13796
+ 13574 1
+ 142 13788
= 13798 13799
spec 8555 13570 8556
spec 13800 13582 13801
subst 13591 13593 11809 13797 13802
* 51 13571
* 3063 13571
+ 13804 13805
* 51 13574
* 3063 13574
+ 13807 13808
= 13809 1
+ 13571 13805
+ 13574 13808
= 13812 13798
= 13808 1
+ 1377 10799
+ 1377 13815
+ 127 13816
+ 127 13817
+ 13571 13818
+ 1376 10827
+ 1376 13820
+ 142 13821
+ 142 13822
+ 13574 13823
= 13824 1
+ 13570 13818
+ 127 13826
+ 13573 13823
+ 142 13828
= 13829 143
= 13828 1
+ 127 13578
+ 127 13832
+ 1377 13833
+ 142 13585
+ 142 13835
+ 1376 13836
= 13837 1
+ 1377 13832
+ 127 13839
+ 1376 13835
+ 142 13841
= 13842 143
spec 9402 13578 9403
refl 13840
law 13845
subst 13843 13839 13580 13844 13846
spec 9402 13832 9403
subst 13838 13840 13581 13847 13848
+ 10797 13818
+ 1377 13850
+ 10825 13823
+ 1376 13852
= 13853 5579
= 13852 1
+ 1377 11798
+ 1377 13856
+ 127 13857
+ 127 13858
+ 6007 13859
+ 1376 11816
+ 1376 13861
+ 142 13862
+ 142 13863
+ 10815 13864
= 13865 1
+ 6007 13858
+ 127 13867
+ 10815 13863
+ 142 13869
= 13870 143
= 13869 1
+ 6007 13857
+ 127 13873
+ 10815 13862
+ 142 13875
= 13876 143
= 13875 1
+ 6007 13856
+ 1377 13879
+ 10815 13861
+ 1376 13881
= 13882 5579
spec 13681 11798 13682
refl 13880
law 13885
subst 13883 13879 13577 13884 13886
spec 13681 13856 13682
subst 13878 13880 13578 13887 13888
refl 13874
law 13890
subst 13877 13873 13578 13889 13891
spec 11425 13857 11426
subst 13872 13874 13832 13892 13893
refl 13868
law 13895
subst 13871 13867 13832 13894 13896
spec 11425 13858 11426
subst 13866 13868 13833 13897 13898
+ 6007 13818
+ 6007 13900
+ 10815 13823
+ 10815 13902
= 13903 10946
= 13902 1
+ 6007 13817
+ 127 13906
+ 10815 13822
+ 142 13908
= 13909 143
= 13908 1
+ 6007 13816
+ 127 13912
+ 10815 13821
+ 142 13914
= 13915 143
= 13914 1
+ 6007 13815
+ 1377 13918
+ 10815 13820
+ 1376 13920
= 13921 5579
spec 13681 10799 13682
refl 13919
law 13924
subst 13922 13918 13856 13923 13925
spec 13681 13815 13682
subst 13917 13919 13857 13926 13927
refl 13913
law 13929
subst 13916 13912 13857 13928 13930
spec 11425 13816 11426
subst 13911 13913 13858 13931 13932
refl 13907
law 13934
subst 13910 13906 13858 13933 13935
spec 11425 13817 11426
subst 13905 13907 13859 13936 13937
refl 13901
law 13939
subst 13904 13900 13859 13938 13940
spec 13775 13818 13781
subst 13855 13901 13860 13941 13942
subst 13855 13860 13833 13899 13943
refl 13851
law 13945
subst 13854 13850 13833 13944 13946
spec 13790 13818 13791
subst 13831 13851 13834 13947 13948
subst 13831 13834 13581 13849 13949
refl 13827
law 13951
subst 13830 13826 13581 13950 13952
spec 13800 13818 13801
subst 13825 13827 13582 13953 13954
* 3062 13571
+ 13804 13956
* 3062 13574
+ 13807 13958
= 13959 1
+ 13571 13956
+ 13574 13958
= 13962 13798
= 13958 1
+ 13571 13571
+ 13574 13574
= 13966 1
+ 13570 13571
+ 127 13968
+ 13573 13574
+ 142 13970
= 13971 143
= 13970 1
+ 127 13815
+ 1377 13974
spec 9402 13815 9403
+ 10797 13571
+ 1377 13977
+ 10825 13574
+ 1376 13979
= 13980 5579
= 13979 1
+ 1377 10798
+ 127 13983
+ 6007 13984
+ 1376 10826
+ 142 13986
+ 10815 13987
= 13988 1
+ 6007 13983
+ 127 13990
+ 10815 13986
+ 142 13992
= 13993 143
spec 13681 10798 13682
refl 13991
law 13996
subst 13994 13990 13815 13995 13997
spec 11425 13983 11426
subst 13989 13991 13974 13998 13999
+ 6007 13571
+ 6007 14001
+ 10815 13574
+ 10815 14003
= 14004 10946
= 14003 1
+ 6007 13570
+ 127 14007
+ 10815 13573
+ 142 14009
= 14010 143
spec 13681 10797 13682
refl 14008
law 14013
subst 14011 14007 13983 14012 14014
spec 11425 13570 11426
subst 14006 14008 13984 14015 14016
refl 14002
law 14018
subst 14005 14001 13984 14017 14019
spec 13775 13571 13781
subst 13982 14002 13985 14020 14021
subst 13982 13985 13974 14000 14022
refl 13978
law 14024
subst 13981 13977 13974 14023 14025
spec 13790 13571 13791
subst 13973 13978 13975 14026 14027
subst 13973 13975 13817 13976 14028
refl 13969
law 14030
subst 13972 13968 13817 14029 14031
spec 13800 13571 13801
subst 13967 13969 13818 14032 14033
+ 13804 13804
+ 13807 13807
= 14036 1
+ 13571 13804
+ 13574 13807
= 14039 13798
= 13807 1
* 51 13570
+ 4016 14042
* 51 13573
+ 9499 14044
= 14045 1
+ 127 14042
+ 142 14044
= 14048 143
= 14044 1
* 51 1377
* 51 10797
+ 14051 14052
* 51 10825
+ 10336 14054
= 14055 1
+ 1377 14052
+ 1376 14054
= 14058 5579
= 14054 1
+ 11619 11619
+ 11622 11622
= 14062 1
+ 6007 11619
+ 10815 11622
= 14065 10946
refl 14064
law 14067
subst 14066 11619 6007 11628 14068
= 14062 11632
refl 14061
law 14071
subst 14070 11619 6007 11628 14072
subst 14063 14064 10797 14069 14073
* 51 10946
+ 11622 55
= 14075 14076
spec 3422 6007 3423
spec 14077 6007 14078
subst 14060 14061 10797 14074 14079
refl 14057
law 14081
subst 14059 14052 10797 14080 14082
+ 1 14054
= 14055 14084
spec 56 1377 1749
refl 14053
law 14087
subst 14085 14051 1377 14086 14088
subst 14056 14057 13570 14083 14089
* 51 5579
+ 10336 55
= 14091 14092
spec 3422 1377 3423
spec 14093 10797 14094
subst 14050 14053 13570 14090 14095
refl 14047
law 14097
subst 14049 14042 13570 14096 14098
+ 1 14044
= 14045 14100
refl 14043
law 14102
subst 14101 4016 127 4017 14103
subst 14046 14047 13571 14099 14104
spec 9516 13570 9517
subst 14041 14043 13571 14105 14106
refl 14038
law 14108
subst 14040 13804 13571 14107 14109
+ 1 13807
= 14036 14111
refl 14035
law 14113
subst 14112 13804 13571 14107 14114
subst 14037 14038 13965 14110 14115
spec 3438 13571 3444
subst 13964 14035 13965 14116 14117
subst 13964 13965 13818 14034 14118
refl 13961
law 14120
subst 13963 13956 13818 14119 14121
+ 1 13958
= 13959 14123
refl 13957
law 14125
subst 14124 13804 13571 14107 14126
subst 13960 13961 13819 14122 14127
spec 6699 13571 6700
subst 13814 13957 13819 14128 14129
subst 13814 13819 13582 13955 14130
refl 13811
law 14132
subst 13813 13805 13582 14131 14133
+ 1 13808
= 13809 14135
refl 13806
law 14137
subst 14136 13804 13571 14107 14138
subst 13810 13811 13583 14134 14139
spec 6715 13571 6716
subst 13576 13806 13583 14140 14141
subst 13576 13583 11809 13803 14142
* 3064 11742
* 3064 11747
= 14145 6713
= 11747 1
+ 127 10404
+ 51 14148
* 14149 127
+ 142 3563
+ 51 14151
* 14152 142
= 14153 1
* 14148 127
+ 4016 14155
* 14151 142
+ 9499 14157
= 14158 1
+ 127 14155
+ 142 14157
= 14161 143
= 14157 1
* 10404 127
+ 1377 14164
* 3563 142
+ 1376 14166
= 14167 5579
= 14166 1
+ 1471 1471
+ 11204 11204
= 14171 1
+ 6007 1471
+ 10815 11204
= 14174 10946
refl 14173
law 14176
subst 14175 1471 6007 11210 14177
= 14171 11214
refl 14170
law 14180
subst 14179 1471 6007 11210 14181
subst 14172 14173 10797 14178 14182
* 3563 1
+ 1341 1341
= 14184 14185
* 13518 1
+ 3477 59
= 14187 14188
all 14189
spec 80 765 1749
spec 14190 765 14191
spec 14186 127 14192
subst 14169 14170 10797 14183 14193
refl 14165
law 14195
subst 14168 14164 10797 14194 14196
* 14151 1
+ 801 14184
= 14198 14199
spec 9240 10404 9241
spec 14200 127 14201
subst 14163 14165 13570 14197 14202
refl 14160
law 14204
subst 14162 14155 13570 14203 14205
+ 1 14157
= 14158 14207
refl 14156
law 14209
subst 14208 4016 127 4017 14210
subst 14159 14160 13571 14206 14211
* 14152 1
+ 55 14198
= 14213 14214
spec 3442 14148 3443
spec 14215 127 14216
subst 14154 14156 13571 14212 14217
= 11747 6222
= 11746 1
+ 14148 51
+ 14151 51
= 14222 1
+ 51 10404
+ 127 14224
spec 9294 10404 9295
+ 10404 51
+ 127 14227
+ 3563 51
+ 142 14229
= 14230 143
= 14229 1
+ 765 11249
+ 1045 249
+ 51 5350
= 14234 14235
spec 11966 51 11967
spec 14236 765 14237
+ 765 11261
+ 1045 11263
= 14240 5350
refl 14239
law 14242
subst 14241 11261 11249 11269 14243
+ 3563 1
+ 1045 5350
= 14245 14246
spec 13521 765 13522
spec 14247 51 14248
subst 14232 14239 14233 14244 14249
subst 14232 14233 14224 14238 14250
refl 14228
law 14252
subst 14231 14227 14224 14251 14253
+ 14151 1
+ 142 14245
= 14255 14256
spec 8555 10404 8556
spec 14257 51 14258
subst 14223 14228 14225 14254 14259
subst 14223 14225 14149 14226 14260
= 11746 6302
= 11745 1
+ 127 765
+ 765 14264
spec 12034 765 12035
= 11745 5350
spec 11267 127 11268
refl 11740
law 14269
subst 14267 1359 14264 14268 14270
subst 14263 14265 14148 14266 14271
refl 11741
law 14273
subst 14262 11740 14148 14272 14274
subst 14220 14221 14149 14261 14275
refl 11742
law 14277
subst 14219 11741 14149 14276 14278
subst 14147 14150 13571 14218 14279
refl 14144
law 14281
subst 14146 11742 13571 14280 14282
* 1 11747
= 11748 14284
refl 11743
law 14286
subst 14285 1277 3064 3152 14287
subst 13569 14144 13572 14283 14288
subst 13569 13572 11809 14143 14289
refl 13566
law 14291
subst 13568 11743 11809 14290 14292
+ 1 11748
= 11794 14294
= 11793 1
* 14224 14224
+ 51 3563
* 14298 14298
= 14299 1
+ 14224 11773
+ 14298 11812
= 14302 1
+ 10404 11773
+ 51 14304
+ 3563 11812
+ 51 14306
= 14307 249
spec 14247 11773 14248
refl 14305
law 14310
subst 14308 14304 11775 14309 14311
+ 14298 1
+ 51 14245
= 14313 14314
spec 3079 10404 3080
spec 14315 11773 14316
subst 14303 14305 11797 14312 14317
* 51 14224
* 10404 14224
+ 14319 14320
* 51 14298
* 3563 14298
+ 14322 14323
= 14324 1
+ 14224 14320
+ 14298 14323
= 14327 14313
= 14323 1
+ 765 10408
+ 14330 14330
+ 1045 3559
+ 14332 14332
= 14333 1
+ 10408 14330
+ 765 14335
+ 3559 14332
+ 1045 14337
= 14338 5350
= 14337 1
+ 765 11770
+ 2122 14341
+ 2167 5350
+ 1045 5599
= 14343 14344
spec 12807 765 12808
spec 14345 11770 14346
+ 2122 14330
+ 2122 14348
+ 2167 14332
+ 2167 14350
= 14351 5599
spec 14345 10408 14346
refl 14349
law 14354
subst 14352 14348 14341 14353 14355
spec 13482 14330 13488
subst 14340 14349 14342 14356 14357
subst 14340 14342 11772 14347 14358
refl 14336
law 14360
subst 14339 14335 11772 14359 14361
+ 14332 1
+ 1045 13480
= 14363 14364
spec 13521 10408 13522
spec 14365 14330 14366
subst 14334 14336 11773 14362 14367
* 765 14224
+ 14369 14369
* 1045 14298
+ 14371 14371
= 14372 1
+ 14330 14369
+ 14332 14371
= 14375 14363
= 14371 1
* 765 51
+ 14378 10421
* 1045 51
+ 14380 3582
= 14381 1
+ 765 10421
+ 1045 3582
= 14384 5350
* 1045 5350
+ 2167 1341
= 14386 14387
spec 3480 765 3481
spec 14388 765 14389
refl 14383
law 14391
subst 14385 10421 10408 14390 14392
+ 1 3582
= 14381 14394
spec 53 765 1749
refl 14379
law 14397
subst 14395 14378 765 14396 14398
subst 14382 14383 14330 14393 14399
* 1045 249
+ 14380 1341
= 14401 14402
spec 3480 51 3481
spec 14403 10404 14404
subst 14377 14379 14330 14400 14405
refl 14374
law 14407
subst 14376 14369 14330 14406 14408
+ 1 14371
= 14372 14410
refl 14370
law 14412
subst 14411 14369 14330 14406 14413
subst 14373 14374 14331 14409 14414
spec 14186 14224 14192
subst 14329 14370 14331 14415 14416
subst 14329 14331 11773 14368 14417
refl 14326
law 14419
subst 14328 14320 11773 14418 14420
+ 1 14323
= 14324 14422
= 14322 1
* 51 10404
+ 389 14425
* 51 3563
+ 389 14427
= 14428 1
+ 51 14425
+ 51 14427
= 14431 249
= 14427 1
= 3633 1
= 3637 5350
spec 56 765 1749
refl 10472
law 14437
subst 14435 4026 765 14436 14438
+ 1 3632
= 3633 14440
refl 10470
law 14442
subst 14441 4026 765 14436 14443
subst 14434 10472 10404 14439 14444
* 51 5350
+ 3632 55
= 14446 14447
spec 3422 765 3423
spec 14448 765 14449
subst 14433 10470 10404 14445 14450
refl 14430
law 14452
subst 14432 14425 10404 14451 14453
+ 1 14427
= 14428 14455
refl 14426
law 14457
subst 14456 389 51 9525 14458
subst 14429 14430 14224 14454 14459
spec 9532 10404 9533
subst 14424 14426 14224 14460 14461
refl 14321
law 14463
subst 14423 14319 14224 14462 14464
subst 14325 14326 14301 14421 14465
* 14298 1
+ 55 14184
= 14467 14468
spec 3442 10404 3443
spec 14469 14224 14470
subst 14300 14321 14301 14466 14471
subst 14300 14301 11797 14318 14472
* 14224 11729
* 14298 11752
= 14475 14467
= 11752 1
= 11752 6302
= 3189 1
= 3629 1
spec 3438 765 3444
subst 14480 10470 10404 14445 14481
= 3189 3313
refl 10329
law 14484
subst 14483 295 3062 3142 14485
subst 14479 10468 10404 14482 14486
subst 14478 10329 10404 14487 11755
subst 14477 14227 14224 14251 14488
refl 14474
law 14490
subst 14476 11729 14224 14489 14491
* 1 11752
= 11793 14493
refl 11730
law 14495
subst 14494 11729 14224 14489 14496
subst 14296 14474 14297 14492 14497
subst 14296 14297 11797 14473 14498
refl 11744
law 14500
subst 14295 11730 11797 14499 14501
subst 11796 13566 11810 14293 14502
subst 11796 11810 11792 13565 14503
subst 11795 11744 11792 14504 14501
+ 127 14148
+ 51 14506
* 14507 14507
+ 142 14151
+ 51 14509
* 14510 14510
= 14511 1
+ 14507 12072
+ 14510 12089
= 14514 1
+ 14506 12072
+ 51 14516
+ 14509 12089
+ 51 14518
= 14519 249
= 14518 1
+ 14148 12072
+ 127 14522
+ 14151 12089
+ 142 14524
= 14525 143
= 14524 1
+ 10404 12072
+ 127 14528
+ 3563 12089
+ 142 14530
= 14531 143
= 14530 1
+ 765 12100
+ 1045 12102
= 14535 5350
refl 14534
law 14537
subst 14536 12100 11849 12248 14538
spec 14247 12072 14248
subst 14533 14534 11877 14539 14540
subst 14533 11877 11789 12042 14541
refl 14529
law 14543
subst 14532 14528 11789 14542 14544
spec 14257 12072 14258
subst 14527 14529 11790 14545 14546
refl 14523
law 14548
subst 14526 14522 11790 14547 14549
+ 14509 1
+ 142 14255
= 14551 14552
spec 8555 14148 8556
spec 14553 12072 14554
subst 14521 14523 11791 14550 14555
refl 14517
law 14557
subst 14520 14516 11791 14556 14558
+ 14510 1
+ 51 14551
= 14560 14561
spec 3079 14506 3080
spec 14562 12072 14563
subst 14515 14517 11792 14559 14564
* 51 14507
* 14506 14507
+ 14566 14567
* 51 14510
* 14509 14510
+ 14569 14570
= 14571 1
+ 14507 14567
+ 14510 14570
= 14574 14560
= 14570 1
+ 1377 13570
+ 127 14577
+ 1377 12064
+ 1377 14579
+ 127 14580
+ 14578 14581
+ 1376 13573
+ 142 14583
+ 1376 12081
+ 1376 14585
+ 142 14586
+ 14584 14587
= 14588 1
+ 14577 14581
+ 127 14590
+ 14583 14587
+ 142 14592
= 14593 143
= 14592 1
+ 127 12069
+ 1377 14596
spec 9402 12069 9403
+ 13570 14581
+ 1377 14599
+ 13573 14587
+ 1376 14601
= 14602 5579
= 14601 1
+ 127 12068
+ 1377 14605
spec 9402 12068 9403
+ 10797 14581
+ 1377 14608
+ 10825 14587
+ 1376 14610
= 14611 5579
= 14610 1
+ 1377 12065
+ 1377 14614
+ 127 14615
+ 6007 14616
+ 1376 12082
+ 1376 14618
+ 142 14619
+ 10815 14620
= 14621 1
+ 6007 14615
+ 127 14623
+ 10815 14619
+ 142 14625
= 14626 143
= 14625 1
+ 6007 14614
+ 1377 14629
+ 10815 14618
+ 1376 14631
= 14632 5579
spec 13681 12065 13682
refl 14630
law 14635
subst 14633 14629 12067 14634 14636
spec 13681 14614 13682
subst 14628 14630 12068 14637 14638
refl 14624
law 14640
subst 14627 14623 12068 14639 14641
spec 11425 14615 11426
subst 14622 14624 14605 14642 14643
+ 6007 14581
+ 6007 14645
+ 10815 14587
+ 10815 14647
= 14648 10946
= 14647 1
+ 6007 14580
+ 127 14651
+ 10815 14586
+ 142 14653
= 14654 143
= 14653 1
+ 6007 14579
+ 1377 14657
+ 10815 14585
+ 1376 14659
= 14660 5579
spec 13681 12064 13682
refl 14658
law 14663
subst 14661 14657 14614 14662 14664
spec 13681 14579 13682
subst 14656 14658 14615 14665 14666
refl 14652
law 14668
subst 14655 14651 14615 14667 14669
spec 11425 14580 11426
subst 14650 14652 14616 14670 14671
refl 14646
law 14673
subst 14649 14645 14616 14672 14674
spec 13775 14581 13781
subst 14613 14646 14617 14675 14676
subst 14613 14617 14605 14644 14677
refl 14609
law 14679
subst 14612 14608 14605 14678 14680
spec 13790 14581 13791
subst 14604 14609 14606 14681 14682
subst 14604 14606 14596 14607 14683
refl 14600
law 14685
subst 14603 14599 14596 14684 14686
+ 14583 1
+ 1376 13788
= 14688 14689
spec 8520 13570 8521
spec 14690 14581 14691
subst 14595 14600 14597 14687 14692
subst 14595 14597 12071 14598 14693
refl 14591
law 14695
subst 14594 14590 12071 14694 14696
+ 14584 1
+ 142 14688
= 14698 14699
spec 8555 14577 8556
spec 14700 14581 14701
subst 14589 14591 12072 14697 14702
* 127 14507
* 14148 14507
+ 14704 14705
* 142 14510
* 14151 14510
+ 14707 14708
= 14709 1
+ 14578 14705
+ 14584 14708
= 14712 14698
= 14708 1
+ 14578 12062
+ 14584 12079
= 14716 1
+ 14577 12062
+ 127 14718
+ 14583 12079
+ 142 14720
= 14721 143
= 14720 1
+ 13570 12062
+ 1377 14724
+ 13573 12079
+ 1376 14726
= 14727 5579
= 14726 1
+ 10797 12062
+ 1377 14730
+ 10825 12079
+ 1376 14732
= 14733 5579
spec 13775 12062 13781
refl 14731
law 14736
subst 14734 14730 12064 14735 14737
spec 13790 12062 13791
subst 14729 14731 14579 14738 14739
refl 14725
law 14741
subst 14728 14724 14579 14740 14742
spec 14690 12062 14691
subst 14723 14725 14580 14743 14744
refl 14719
law 14746
subst 14722 14718 14580 14745 14747
spec 14700 12062 14701
subst 14717 14719 14581 14748 14749
* 10404 14507
+ 14704 14751
* 3563 14510
+ 14707 14753
= 14754 1
+ 14578 14751
+ 14584 14753
= 14757 14698
= 14753 1
+ 6007 14330
+ 6007 14760
+ 14761 14761
+ 10815 14332
+ 10815 14763
+ 14764 14764
= 14765 1
+ 14760 14761
+ 6007 14767
+ 14763 14764
+ 10815 14769
= 14770 10946
= 14769 1
+ 14330 14761
+ 6007 14773
+ 14332 14764
+ 10815 14775
= 14776 10946
= 14775 1
+ 10408 14761
+ 765 14779
+ 3559 14764
+ 1045 14781
= 14782 5350
= 14781 1
+ 6007 14341
+ 6007 14785
+ 2122 14786
+ 1045 3560
+ 10815 14788
+ 10815 14789
+ 2167 14790
= 14791 1
+ 2122 14785
+ 6007 14793
+ 2167 14789
+ 10815 14795
= 14796 10946
= 14795 1
+ 6007 14342
+ 2167 14788
+ 10815 14800
= 14801 10946
refl 14799
law 14803
subst 14802 14342 11772 14347 14804
spec 12803 14341 12809
subst 14798 14799 12265 14805 14806
refl 14794
law 14808
subst 14797 14793 12265 14807 14809
spec 12803 14785 12809
subst 14792 14794 12266 14810 14811
+ 2122 14761
+ 2122 14813
+ 2167 14764
+ 2167 14815
= 14816 5599
= 14815 1
+ 2122 14760
+ 6007 14819
+ 2167 14763
+ 10815 14821
= 14822 10946
= 14821 1
+ 6007 14348
+ 10815 14350
= 14826 10946
refl 14825
law 14828
subst 14827 14348 14341 14353 14829
spec 12803 14330 12809
subst 14824 14825 14785 14830 14831
refl 14820
law 14833
subst 14823 14819 14785 14832 14834
spec 12803 14760 12809
subst 14818 14820 14786 14835 14836
refl 14814
law 14838
subst 14817 14813 14786 14837 14839
spec 13482 14761 13488
subst 14784 14814 14787 14840 14841
subst 14784 14787 12266 14812 14842
refl 14780
law 14844
subst 14783 14779 12266 14843 14845
spec 14365 14761 14366
subst 14778 14780 12378 14846 14847
subst 14778 12378 12060 12394 14848
refl 14774
law 14850
subst 14777 14773 12060 14849 14851
+ 14763 1
+ 10815 14363
= 14853 14854
spec 13779 14330 13780
spec 14855 14761 14856
subst 14772 14774 12061 14852 14857
refl 14768
law 14859
subst 14771 14767 12061 14858 14860
+ 14764 1
+ 10815 14853
= 14862 14863
spec 13779 14760 13780
spec 14864 14761 14865
subst 14766 14768 12062 14861 14866
* 765 14507
+ 14868 14868
* 1045 14510
+ 14870 14870
= 14871 1
+ 14761 14868
+ 14764 14870
= 14874 14862
= 14870 1
+ 765 12901
+ 1045 12918
= 14878 1
+ 765 12900
+ 6007 14880
+ 1045 12917
+ 10815 14882
= 14883 10946
spec 11962 10408 11968
refl 14881
law 14886
subst 14884 14880 14760 14885 14887
spec 11962 12900 11968
subst 14879 14881 14761 14888 14889
* 765 14506
+ 14378 14891
* 1045 14509
+ 14380 14893
= 14894 1
+ 765 14891
+ 1045 14893
= 14897 5350
= 14893 1
* 765 14148
+ 1471 14900
* 1045 14151
+ 11204 14902
= 14903 1
+ 6007 14900
+ 10815 14902
= 14906 10946
= 14902 1
+ 1471 10421
+ 11204 3582
= 14910 1
+ 6007 10421
+ 10815 3582
= 14913 10946
refl 14912
law 14915
subst 14914 10421 10408 14390 14916
= 14910 14394
refl 14909
law 14919
subst 14918 1471 6007 11210 14920
subst 14911 14912 12900 14917 14921
* 1045 143
+ 11204 1341
= 14923 14924
spec 3480 127 3481
spec 14925 10404 14926
subst 14908 14909 12900 14922 14927
refl 14905
law 14929
subst 14907 14900 12900 14928 14930
+ 1 14902
= 14903 14932
refl 14901
law 14934
subst 14933 1471 6007 11210 14935
subst 14904 14905 12901 14931 14936
spec 14925 14148 14926
subst 14899 14901 12901 14937 14938
refl 14896
law 14940
subst 14898 14891 12901 14939 14941
+ 1 14893
= 14894 14943
refl 14892
law 14945
subst 14944 14378 765 14396 14946
subst 14895 14896 14877 14942 14947
spec 14403 14506 14404
subst 14876 14892 14877 14948 14949
subst 14876 14877 14761 14890 14950
refl 14873
law 14952
subst 14875 14868 14761 14951 14953
+ 1 14870
= 14871 14955
refl 14869
law 14957
subst 14956 14868 14761 14951 14958
subst 14872 14873 14762 14954 14959
spec 14186 14507 14192
subst 14759 14869 14762 14960 14961
subst 14759 14762 12062 14867 14962
refl 14756
law 14964
subst 14758 14751 12062 14963 14965
+ 1 14753
= 14754 14967
= 14707 1
* 127 14506
+ 9435 14970
* 142 14509
+ 9438 14972
= 14973 1
+ 127 14970
+ 142 14972
= 14976 143
= 14972 1
* 127 14148
+ 1377 14979
* 142 14151
+ 1376 14981
= 14982 5579
= 14981 1
* 127 10404
+ 1377 14985
* 142 3563
+ 1376 14987
= 14988 5579
* 142 5350
+ 10815 801
= 14990 14991
spec 9451 765 9452
spec 14992 765 14993
refl 14986
law 14995
subst 14989 14985 10797 14994 14996
spec 9447 10404 9453
subst 14984 14986 13570 14997 14998
refl 14980
law 15000
subst 14983 14979 13570 14999 15001
spec 9447 14148 9453
subst 14978 14980 14577 15002 15003
refl 14975
law 15005
subst 14977 14970 14577 15004 15006
+ 1 14972
= 14973 15008
refl 14971
law 15010
subst 15009 9435 127 9460 15011
subst 14974 14975 14578 15007 15012
spec 9467 14506 9468
subst 14969 14971 14578 15013 15014
refl 14752
law 15016
subst 14968 14704 14578 15015 15017
subst 14755 14756 14715 14966 15018
spec 14200 14507 14201
subst 14714 14752 14715 15019 15020
subst 14714 14715 14581 14750 15021
refl 14711
law 15023
subst 14713 14705 14581 15022 15024
+ 1 14708
= 14709 15026
refl 14706
law 15028
subst 15027 14704 14578 15015 15029
subst 14710 14711 14582 15025 15030
* 14509 1
+ 801 14198
= 15032 15033
spec 9240 14148 9241
spec 15034 14507 15035
subst 14576 14706 14582 15031 15036
subst 14576 14582 12072 14703 15037
refl 14573
law 15039
subst 14575 14567 12072 15038 15040
+ 1 14570
= 14571 15042
= 14569 1
* 51 14506
+ 389 15045
* 51 14509
+ 389 15047
= 15048 1
+ 51 15045
+ 51 15047
= 15051 249
= 15047 1
* 51 14148
+ 4016 15054
* 51 14151
+ 9499 15056
= 15057 1
+ 127 15054
+ 142 15056
= 15060 143
= 15056 1
+ 4016 14425
+ 9499 14427
= 15064 1
+ 127 14425
+ 142 14427
= 15067 143
refl 15066
law 15069
subst 15068 14425 10404 14451 15070
= 15064 14455
refl 15063
law 15073
subst 15072 4016 127 4017 15074
subst 15065 15066 14148 15071 15075
spec 9516 10404 9517
subst 15062 15063 14148 15076 15077
refl 15059
law 15079
subst 15061 15054 14148 15078 15080
+ 1 15056
= 15057 15082
refl 15055
law 15084
subst 15083 4016 127 4017 15085
subst 15058 15059 14506 15081 15086
spec 9516 14148 9517
subst 15053 15055 14506 15087 15088
refl 15050
law 15090
subst 15052 15045 14506 15089 15091
+ 1 15047
= 15048 15093
refl 15046
law 15095
subst 15094 389 51 9525 15096
subst 15049 15050 14507 15092 15097
spec 9532 14506 9533
subst 15044 15046 14507 15098 15099
refl 14568
law 15101
subst 15043 14566 14507 15100 15102
subst 14572 14573 14513 15041 15103
* 14510 1
+ 55 15032
= 15105 15106
spec 3442 14506 3443
spec 15107 14507 15108
subst 14512 14568 14513 15104 15109
subst 14512 14513 11792 14565 15110
* 14507 11733
* 14510 11737
= 15113 15105
= 11737 1
+ 14506 51
+ 14509 51
= 15117 1
+ 127 14149
spec 9294 14148 9295
+ 127 14221
+ 142 14222
= 15122 143
refl 15121
law 15124
subst 15123 14221 14149 14261 15125
spec 14553 51 14554
subst 15118 15121 15119 15126 15127
subst 15118 15119 14507 15120 15128
= 11737 6302
= 11736 1
* 3062 14264
+ 142 1045
* 3062 15133
= 15134 1
+ 14264 14264
+ 15133 15133
= 15137 1
+ 127 14265
+ 1045 15133
+ 142 15140
= 15141 143
refl 15139
law 15143
subst 15142 14265 14148 14266 15144
+ 15133 1
= 15146 12033
spec 8555 765 8556
spec 15147 14264 15148
subst 15138 15139 14506 15145 15149
* 51 14264
+ 15151 15151
* 51 15133
+ 15153 15153
= 15154 1
+ 14264 15151
+ 15133 15153
= 15157 15146
= 15153 1
+ 4016 4026
+ 9499 3632
= 15161 1
+ 127 4026
+ 142 3632
= 15164 143
refl 15163
law 15166
subst 15165 4026 765 14436 15167
= 15161 14440
refl 15160
law 15170
subst 15169 4016 127 4017 15171
subst 15162 15163 14264 15168 15172
spec 9516 765 9517
subst 15159 15160 14264 15173 15174
refl 15156
law 15176
subst 15158 15151 14264 15175 15177
+ 1 15153
= 15154 15179
refl 15152
law 15181
subst 15180 15151 14264 15175 15182
subst 15155 15156 15136 15178 15183
spec 3438 14264 3444
subst 15135 15152 15136 15184 15185
subst 15135 15136 14506 15150 15186
* 3062 1359
* 3062 11735
= 15189 3436
refl 15188
law 15191
subst 15190 1359 14264 14268 15192
* 1 11735
= 11736 15194
refl 11732
law 15196
subst 15195 295 3062 3142 15197
subst 15131 15188 15132 15193 15198
subst 15131 15132 14506 15187 15199
refl 11733
law 15201
subst 15130 11732 14506 15200 15202
subst 15115 15116 14507 15129 15203
refl 15112
law 15205
subst 15114 11733 14507 15204 15206
* 1 11737
= 11738 15208
refl 11734
law 15210
subst 15209 11733 14507 15204 15211
subst 11739 15112 14508 15207 15212
subst 11739 14508 11792 15111 15213
subst 11739 11792 11744 14505 15214
subst 11739 11744 11707 11769 15215
= 10295 11738
subst 2222 142 1359 11765 3541
subst 15217 1359 142 15218 15211
subst 11731 11734 11707 15216 15219
= 266 11730
= 1 11729
refl 6780
law 15223
subst 15222 6780 1894 1749 15224
subst 4685 1894 6780 15225 10511
refl 6822
law 15227
subst 15221 6780 1894 15226 15228
subst 10326 6822 11707 15220 15229
subst 11728 2405 11707 15230 1749
= 1 11727
+ 1 2544
= 4236 15233
spec 15 2500 1749
spec 15234 2457 15235
refl 4090
law 15237
subst 15232 4090 11725 15236 15238
subst 11726 4090 11707 15231 15239
= 4209 4217
= 1 10792
= 1 2544
= 2544 1
* 10669 10669
+ 3192 0
* 15246 15246
= 15247 1
* 3064 2167
* 3064 2405
= 15250 1
* 51 2167
* 3063 2167
+ 15252 15253
* 51 2405
* 3063 2405
+ 15255 15256
= 15257 1
+ 2167 15253
+ 2405 15256
= 15260 3571
= 15256 1
* 3062 2167
+ 15252 15263
* 3062 2405
+ 15255 15265
= 15266 1
+ 2167 15263
+ 2405 15265
= 15269 3571
= 15265 1
+ 15252 15252
+ 15255 15255
= 15273 1
+ 2167 15252
+ 2405 15255
= 15276 3571
spec 56 2167 1749
refl 15275
law 15279
subst 15277 15252 2167 15278 15280
+ 1 15255
= 15273 15282
refl 15272
law 15284
subst 15283 15252 2167 15278 15285
subst 15274 15275 3559 15281 15286
spec 3438 2167 3444
subst 15271 15272 3559 15287 15288
refl 15268
law 15290
subst 15270 15263 3559 15289 15291
+ 1 15265
= 15266 15293
refl 15264
law 15295
subst 15294 15252 2167 15278 15296
subst 15267 15268 3560 15292 15297
spec 6699 2167 6700
subst 15262 15264 3560 15298 15299
refl 15259
law 15301
subst 15261 15253 3560 15300 15302
+ 1 15256
= 15257 15304
refl 15254
law 15306
subst 15305 15252 2167 15278 15307
subst 15258 15259 3561 15303 15308
spec 6715 2167 6716
subst 15251 15254 3561 15309 15310
* 1 2405
= 10792 15312
refl 6742
law 15314
subst 15313 1277 3064 3152 15315
subst 10793 15249 3561 15311 15316
subst 15242 6742 3561 15317 15315
* 3563 10669
* 3565 15246
= 15320 3612
= 15246 1
+ 3563 0
add0 3563
law 15324
= 15246 4901
refl 10669
law 15327
subst 15326 3189 3563 3655 15328
subst 15322 15323 3563 15325 15329
refl 15319
law 15331
subst 15321 10669 3563 15330 15332
* 1 15246
= 15247 15334
refl 15245
law 15336
subst 15335 10669 3563 15330 15337
subst 15248 15319 3564 15333 15338
subst 15248 3564 3561 3624 15339
subst 15248 3561 6742 15318 15340
= 266 15247
= 1 2543
= 1 15246
subst 15344 10669 2499 1749 15328
refl 2499
law 15346
subst 15343 2499 10669 15345 15347
subst 15342 10669 2499 15348 15337
subst 15244 15245 6742 15341 15349
refl 2500
law 15351
subst 15243 2500 6742 15350 15352
subst 15242 6742 2500 15353 15315
refl 11725
law 15355
subst 15241 2500 6742 15354 15356
subst 11724 11725 11707 15240 15357
mp 11708 11722 15358
subst 10793 10794 10791 11705 15359
subst 3188 3561 6742 15318 3746
subst 3188 6742 10791 15360 15361
subst 10790 1277 208 1749 15362
mp 10781 10788 15363
mp 10779 1749 15364
intro 15365
gen 15366
mp 3045 3165 15367
intro 15368
dne 15369
subst 2521 2122 5797 15370 3758
* 5745 1
= 15372 10778
subst 672 17 266 1749 10298
subst 1513 266 17 15374 3943
refl 5797
law 15376
subst 15373 17 266 15375 15377
subst 10777 5797 2122 15371 15378
* 1 273
= 15380 10776
= 1 5745
refl 5724
law 15383
subst 15382 5724 273 1749 15384
subst 3932 273 5724 15385 3938
refl 10775
law 15387
subst 15381 5724 273 15386 15388
subst 10774 10775 2122 15379 15389
* 1 15380
= 1 10773
* 1 64
* 5 15393
* 5 3304
* 17 15395
= 15396 1
* 5 64
* 1 15398
* 17 3304
* 5 15400
= 15401 59
= 15400 1
* 64 5
* 3304 1
* 5 70
= 15405 15406
spec 86 1 1749
spec 85 5 15408
spec 15407 5 15409
* 59 5
* 69 17
= 15412 5496
= 70 5496
spec 66 5 1749
spec 15414 1 15415
refl 15411
law 15417
subst 15413 59 64 15416 15418
= 1 15412
spec 3329 1 3330
spec 84 5 15421
subst 15420 15411 15398 15422 15418
subst 15403 15411 15404 15419 15423
subst 15403 15404 15380 15410 15424
refl 15399
law 15426
subst 15402 15398 15380 15425 15427
* 64 64
spec 15407 64 15409
* 59 64
* 69 3304
* 1 3304
= 15432 15433
refl 15431
law 15435
subst 15434 59 64 15416 15436
= 1 15432
spec 84 64 15421
subst 15438 15431 15394 15439 15436
subst 15397 15431 15429 15437 15440
subst 15397 15429 15399 15430 15441
subst 15397 15399 15391 15428 15442
* 5 266
* 5 15444
* 17 273
* 17 15446
= 15447 70
= 15446 1
* 1 59
* 5 69
= 15451 59
refl 15450
law 15453
subst 15452 59 64 15416 15454
* 64 1
spec 15407 1 15409
* 59 1
* 69 5
= 15459 64
refl 15458
law 15461
subst 15460 59 64 15416 15462
= 1 15459
spec 84 1 15421
subst 15464 15458 15444 15465 15462
subst 15449 15458 15456 15463 15466
subst 15449 15456 15450 15457 15467
subst 15449 15450 15393 15455 15468
refl 15445
law 15470
subst 15448 15444 15393 15469 15471
* 17 70
= 1133 15473
spec 3329 5 3330
spec 15474 266 15475
subst 10774 15445 15394 15472 15476
subst 10774 15394 15391 15443 15477
refl 10772
law 15479
subst 15392 10772 15391 15478 15480
* 3304 3304
= 15482 1
subst 15483 15399 15391 15428 15430
* 64 59
* 3304 69
= 15486 15405
refl 15485
law 15488
subst 15487 59 64 15416 15489
* 1 69
= 10685 15491
refl 10770
law 15493
subst 15492 59 64 15416 15494
subst 10771 15485 15429 15490 15495
subst 10771 15429 15391 15484 15496
subst 10771 15391 10772 15481 15497
subst 10771 10772 2122 15390 15498
spec 419 59 1749
subst 10769 10770 2122 15499 15500
mp 10699 10758 15501
spec 419 765 1749
mp 10684 15502 15503
refl 59
law 15505
subst 10672 59 765 15504 15506
subst 3933 765 59 15507 3935
refl 1647
law 15509
subst 10671 59 765 15508 15510
= 1 3189
subst 15512 10329 10404 14487 14485
+ 10404 0
add0 10404
law 15515
= 10669 4901
refl 10330
law 15518
subst 15517 10329 10404 14487 15519
subst 10670 15514 10404 15516 15520
subst 10670 10404 10329 15513 15521
subst 10670 10329 1647 15511 15522
= 1 10669
subst 15524 10330 2171 1749 15519
subst 10668 10330 1647 15523 15525
mp 5706 1749 15526
+ 2171 273
= 15528 1
+ 1894 17
+ 2171 127
= 15531 1
+ 17 1894
+ 127 2171
= 15534 1
+ 17 6780
+ 127 11729
= 15537 1
+ 3999 51
= 15539 5745
= 1 1359
refl 148
law 15542
subst 15541 148 127 1749 15543
subst 15540 127 148 15544 15384
= 1 11741
= 11741 1
= 14221 1
+ 17 9355
spec 6271 9200 6277
= 14228 128
= 14227 1
+ 51 142
+ 142 15553
spec 11253 142 11259
= 14239 3999
+ 1 765
= 3999 15557
spec 15 142 1749
spec 15558 51 15559
refl 9298
law 15561
subst 15556 6281 15553 15560 15562
+ 10404 1
+ 765 3999
= 15564 15565
spec 11278 142 11279
spec 15566 51 15567
subst 15552 9298 15554 15563 15568
subst 15552 15554 9355 15555 15569
refl 9288
law 15571
subst 15551 9287 9355 15570 15572
+ 14148 1
+ 127 15564
= 15574 15575
spec 6296 9200 6297
spec 15576 51 15577
subst 15548 9288 15549 15573 15578
subst 15548 15549 9202 15550 15579
= 11741 6302
= 11740 1
+ 765 128
+ 127 3999
= 15583 15584
spec 11257 17 11258
spec 15585 142 15586
= 11740 3999
spec 15558 17 15559
refl 6773
law 15590
subst 15588 148 1188 15589 15591
subst 15582 10218 9201 15587 15592
refl 6774
law 15594
subst 15581 6773 9201 15593 15595
subst 15547 9272 9202 15580 15596
subst 15546 6774 9202 15597 15595
= 15537 128
= 11729 1
= 11729 6302
subst 15601 5390 9200 10491 15224
subst 15600 9287 9355 15570 15602
refl 15536
law 15604
subst 15599 6780 9355 15603 15605
subst 15538 15549 9202 15550 15606
subst 15538 9202 6774 15598 15607
subst 15538 6774 5724 15545 15608
= 128 15537
subst 15610 6780 1894 15226 15605
subst 15535 15536 5724 15609 15611
subst 15535 5724 273 1749 15612
+ 2171 1
+ 1 2171
= 15614 15615
spec 15 1894 1749
spec 15616 17 15617
subst 15532 15533 273 15613 15618
= 15614 15531
refl 15530
law 15621
subst 15620 17 266 15375 15622
subst 15529 15530 273 15619 15623
mp 5708 1749 15624
+ 5724 17
+ 1 127
= 15627 1565
= 504 1565
refl 274
law 15630
subst 15629 266 17 15374 15631
subst 15628 273 5724 15385 15632
+ 5745 127
= 1 15634
= 15634 1
+ 6774 17
+ 11741 127
= 15638 1
= 11733 1
= 1264 6780
subst 15641 127 148 15544 6783
subst 15640 6758 1045 1749 15642
= 1 11733
= 15116 1
+ 17 9202
spec 6271 9201 6277
= 15121 128
refl 10201
law 15649
subst 15648 9272 9202 15580 15650
+ 14506 1
+ 127 15574
= 15652 15653
spec 6296 9201 6297
spec 15654 51 15655
subst 15645 10201 15646 15651 15656
subst 15645 15646 9585 15647 15657
= 11733 6302
= 11732 1
= 15132 1
= 15136 1
= 15139 128
refl 10219
law 15664
subst 15663 10218 9201 15587 15665
+ 14264 1
= 15667 15584
spec 6296 142 6297
spec 15668 1188 15669
subst 15662 10219 9584 15666 15670
= 15152 1
= 15156 15667
= 15151 1
= 15160 1
= 15163 128
refl 10242
law 15677
subst 15676 9499 142 10474 15678
= 15160 10478
spec 56 17 1749
refl 10239
law 15682
subst 15680 4038 17 15681 15683
subst 15675 10242 1188 15679 15684
* 51 128
+ 4016 55
= 15686 15687
spec 3422 17 3423
spec 15688 142 15689
subst 15674 10239 1188 15685 15690
refl 10235
law 15692
subst 15673 10231 1188 15691 15693
+ 1 15151
= 15152 15695
refl 10232
law 15697
subst 15696 10231 1188 15691 15698
subst 15672 10235 10215 15694 15699
spec 3438 1188 3444
subst 15661 10232 10215 15700 15701
subst 15661 10215 9584 15671 15702
= 15188 3436
refl 10267
law 15705
subst 15704 148 1188 15589 15706
* 1 1359
= 11732 15708
refl 6764
law 15710
subst 15709 295 3062 3142 15711
subst 15660 10267 10212 15707 15712
subst 15660 10212 9584 15703 15713
refl 6765
law 15715
subst 15659 6764 9584 15714 15716
subst 15640 10196 9585 15658 15717
subst 15644 6765 9585 15718 15716
+ 9202 17
+ 14149 127
= 15721 1
+ 9201 17
+ 51 15723
+ 14148 127
+ 51 15725
= 15726 249
= 15725 1
+ 9200 17
+ 17 15729
+ 10404 127
+ 127 15731
= 15732 128
= 15731 1
spec 15566 17 15567
subst 15734 6773 10218 15592 15735
subst 15734 10218 9201 15587 15736
refl 15730
law 15738
subst 15733 15729 9201 15737 15739
spec 15576 17 15577
subst 15728 15730 9584 15740 15741
refl 15724
law 15743
subst 15727 15723 9584 15742 15744
+ 14149 1
+ 51 15574
= 15746 15747
spec 3079 9201 3080
spec 15748 17 15749
subst 15722 15724 9585 15745 15750
= 15638 15627
refl 15637
law 15753
subst 15752 6774 9202 15597 15754
subst 15639 15720 9585 15751 15755
subst 15639 9585 6765 15719 15756
subst 15639 6765 1045 15643 15757
+ 15539 127
= 15759 15638
refl 127
law 15761
subst 2068 127 148 15544 15762
subst 15760 148 127 15763 15754
subst 15636 15637 1045 15758 15764
refl 15626
law 15766
subst 15635 15626 1045 15765 15767
subst 4391 15626 274 15633 15768
mp 4440 1749 15769
+ 1894 1045
+ 15771 51
= 59 15772
imp 15773 89
all 15774
imp 15775 89
imp 15776 1380
spec 15777 1 1749
= 1 5767
subst 15779 5745 285 1749 11287
subst 337 285 5745 15780 5183
mp 5771 15778 15781
subst 2068 127 273 1749 15762
subst 337 273 127 15783 5090
mp 716 15782 15784
intro 15785
intro 15786
gen 15787
mp 587 15770 15788
intro 15789
mp 5710 15625 15790
intro 15791
mp 5713 15527 15792
intro 15793
mp 5716 10667 15794
intro 15795
mp 10665 10666 15796
intro 15797
intro 15798
mp 5732 1749 1749
intro 15800
intro 15801
mp 5734 1749 15802
intro 15803
dne 15804
mp 5732 15799 15805
intro 15806
mp 5731 1749 1749
intro 15808
intro 15809
mp 5734 1749 15810
intro 15811
dne 15812
mp 5731 15807 15813
intro 15814
mp 5735 15815 1749
mp 10650 1749 15816
intro 15817
gen 15818
mp 5737 1749 15819
intro 15820
dne 15821
mp 10634 1749 15822
intro 15823
gen 15824
mp 5740 10618 15825
intro 15826
dne 15827
intro 15828
imp 2175 2279
spec 15830 1 1749
= 59 15533
imp 15832 89
all 15833
imp 15834 89
= 70 150
imp 15836 89
all 15837
imp 15838 89
imp 15839 337
imp 5081 15840
spec 745 5 5075
spec 15841 1045 15842
mp 304 15843 1749
+ 5 1045
= 1 15533
= 15533 1
+ 5 6758
= 15536 1
= 6785 5724
subst 15850 17 150 6793 6306
= 1 6774
subst 15852 6769 9198 9333 9331
= 15536 25
refl 15848
law 15855
subst 15854 6758 9274 9564 15856
subst 15849 9275 9198 9284 15857
subst 15849 9198 6769 15853 15858
subst 15849 6769 5752 15851 15859
= 25 15536
refl 1045
law 15862
subst 4646 1045 6758 6784 15863
subst 15861 6758 1045 15864 15856
subst 15847 15848 5752 15860 15865
refl 15845
law 15867
subst 15846 15845 5752 15866 15868
subst 337 5752 15845 15869 1749
mp 15835 15844 15870
mp 2129 15831 15871
+ 5752 5
= 15626 1
+ 6769 5
= 15637 1
= 1264 6758
subst 15877 17 150 6793 10305
subst 10194 5360 765 1749 15878
= 1 6765
subst 15880 6762 9582 10282 10280
+ 9198 5
= 15720 1
+ 9197 5
+ 51 15884
= 15724 249
= 15723 1
+ 9196 5
+ 5 15888
= 15730 25
= 15729 1
spec 9305 5 9306
subst 15891 6768 9322 9328 15892
subst 15891 9322 9197 9323 15893
refl 15889
law 15895
subst 15890 15888 9197 15894 15896
spec 9315 5 9316
subst 15887 15889 9581 15897 15898
refl 15885
law 15900
subst 15886 15884 9581 15899 15901
+ 9202 1
+ 51 9313
= 15903 15904
spec 3079 9197 3080
spec 15905 5 15906
subst 15883 15885 9582 15902 15907
= 15637 42
refl 15875
law 15910
subst 15909 6769 9198 9333 15911
subst 15876 15882 9582 15908 15912
subst 15876 9582 6762 15881 15913
subst 15876 6762 765 15879 15914
+ 6785 17
= 15916 15637
subst 15917 150 17 10299 15911
subst 15874 15875 765 15915 15918
= 70 5745
imp 15920 89
all 15921
imp 15922 89
+ 5745 5
= 70 15924
imp 15925 89
all 15926
imp 15927 89
imp 337 15928
imp 15923 15929
spec 1143 5752 5237
spec 15930 5 15931
mp 5728 15932 1749
mp 304 15933 1749
subst 337 15873 765 15919 15934
mp 1049 15872 15935
intro 15936
intro 15937
gen 15938
mp 5730 15829 15939
mp 5722 1749 15940
intro 15941
gen 15942
mp 122 5705 15943
intro 15944
dne 15945
intro 15946
= 3926 266
all 15830
imp 15949 2577
imp 15948 15950
imp 4776 587
imp 4774 15952
all 15953
spec 1570 765 1749
spec 15954 142 15955
spec 15951 127 15956
mp 5693 15957 1749
mp 2132 15958 1749
mp 1382 15947 15959
intro 15960
mp 563 1749 1749
mp 1546 15962 1749
intro 15963
mp 5314 15961 15964
mp 5332 1749 15965
intro 15966
gen 15967
mp 1548 1749 15968
intro 15969
dne 15970
intro 15971
mp 1549 1749 1749
intro 15973
intro 15974
mp 1551 1749 15975
intro 15976
dne 15977
mp 1549 15972 15978
intro 15979
intro 15962
intro 15981
mp 1551 1749 15982
intro 15983
dne 15984
mp 563 15980 15985
intro 15986
mp 1553 1749 1749
intro 15988
intro 15989
mp 1555 1749 15990
intro 15991
dne 15992
mp 1262 15993 4951
mp 1552 15987 15994
intro 15995
mp 5314 15996 15964
mp 5312 1749 15997
intro 15998
gen 15999
mp 1548 1749 16000
intro 16001
dne 16002
intro 16003
mp 1549 16004 15978
intro 16005
mp 563 16006 15985
intro 16007
mp 1552 16008 15994
intro 16009
mp 1623 4913 1749
intro 16011
mp 5298 16010 16012
mp 5296 1749 16013
intro 16014
gen 16015
mp 1625 1749 16016
intro 16017
dne 16018
intro 16019
mp 1626 1749 1749
intro 16021
intro 16022
mp 1628 1749 16023
intro 16024
dne 16025
mp 1626 16020 16026
intro 16027
mp 1628 1749 4933
intro 16029
dne 16030
mp 1262 16028 16031
intro 16032
mp 1630 1749 1749
intro 16034
intro 16035
mp 1632 1749 16036
intro 16037
dne 16038
mp 1262 16039 4951
mp 1629 16033 16040
intro 16041
imp 4591 305
imp 2272 16043
imp 2158 16044
imp 1379 16045
= 3925 273
imp 2117 1557
imp 2294 16048
imp 16047 16049
all 16050
+ 2167 285
= 16052 273
= 0 1045
imp 1256 16054
= 1293 1894
imp 16056 89
all 16057
imp 16058 89
imp 16059 89
imp 1262 16060
imp 16061 89
imp 1262 16062
imp 16063 89
imp 16055 16064
imp 16065 89
imp 16066 1558
imp 16053 16067
all 16068
all 16069
spec 1563 127 1749
spec 16070 17 16071
spec 16051 5 16072
spec 16046 1 16073
mp 1530 16074 1749
mp 1543 16075 1749
mp 1556 16076 1749
mp 1499 16077 1749
subst 4591 1 51 16078 1749
mp 1646 1749 16079
intro 16080
gen 16081
mp 2803 2805 16082
intro 16083
dne 16084
mp 1275 16042 16085
intro 16086
intro 16087
intro 16088
intro 16089
gen 16090
gen 16091
gen 16092
mp 1672 5283 16093
intro 16094
= 8 127
imp 16096 89
all 16097
imp 16098 89
imp 16099 936
imp 136 16100
spec 229 5 1749
spec 16101 1 16102
= 5092 142
imp 16104 89
all 16105
imp 16106 89
= 412 142
imp 16108 89
all 16109
imp 16110 89
= 473 406
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
imp 16111 16116
imp 16117 89
imp 16118 136
imp 16107 16119
= 504 765
imp 16121 89
all 16122
imp 16123 89
= 412 765
imp 16125 89
all 16126
imp 16127 89
= 3961 406
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16128 16133
imp 16134 89
imp 16135 123
imp 16124 16136
all 16137
spec 524 17 1749
spec 16138 5 16139
spec 16120 1 16140
mp 508 1749 1749
intro 16142
intro 16143
mp 1614 1749 16144
intro 16145
dne 16146
mp 508 16141 16147
mp 520 16148 1749
mp 123 16103 16149
= 504 142
imp 16151 89
all 16152
imp 16153 89
imp 16118 123
imp 16154 16155
spec 16138 1 16139
spec 16156 5 16157
mp 512 1749 1749
intro 16159
intro 16160
mp 519 1749 16161
intro 16162
dne 16163
mp 512 16158 16164
mp 1615 16165 1749
mp 219 16150 16166
intro 16167
intro 16168
gen 16169
gen 16170
gen 16171
mp 1620 16095 16172
intro 16173
imp 357 1606
all 16175
all 16176
imp 1813 1606
spec 16176 208 1749
spec 16178 1 16179
mp 1809 16180 1817
gen 16181
intro 16182
all 16178
imp 16176 16184
all 16185
imp 1827 1606
all 16187
ind 16176
mp 16188 16189 1859
imp 2447 89
imp 716 89
imp 313 16192
imp 16193 89
imp 16194 89
all 16195
spec 580 17 1749
mp 16191 16197 1749
imp 3816 89
= 1045 266
imp 16200 89
imp 3013 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
= 1894 266
imp 16210 89
imp 3027 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
= 17 273
imp 16220 16211
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
all 16226
= 10486 273
imp 304 2279
all 16229
* 5 1045
= 16231 266
= 127 273
= 2171 266
imp 16234 89
imp 16233 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16232 16243
imp 2857 16244
imp 2809 1606
spec 16246 1 1749
= 128 1894
imp 16248 89
all 16249
imp 16250 89
= 143 5
imp 16252 89
all 16253
imp 16254 89
imp 16255 201
imp 983 16256
spec 1848 17 1849
spec 16257 1045 16258
= 7 3308
imp 16260 89
all 16261
imp 16262 89
= 296 142
imp 16264 89
all 16265
imp 16266 89
= 296 765
imp 16268 89
all 16269
imp 16270 89
s 4038
+ 16272 1
= 16273 766
imp 16274 89
all 16275
imp 16276 89
imp 123 16277
imp 253 16278
imp 16271 16279
= 296 1045
imp 16281 89
all 16282
imp 16283 89
= 16273 1339
imp 16285 89
all 16286
imp 16287 89
imp 123 16288
imp 253 16289
imp 16284 16290
all 16291
= 296 127
imp 16293 89
all 16294
imp 16295 89
= 16273 163
imp 16297 89
all 16298
imp 16299 89
imp 123 16300
imp 253 16301
imp 16296 16302
all 16303
all 16304
spec 489 51 1749
spec 16305 127 16306
spec 16292 1 16307
spec 16280 1 16308
imp 306 2068
imp 839 16310
all 16311
imp 16312 89
imp 16267 16313
mp 16267 1749 1749
intro 16315
intro 16316
mp 16314 1749 16317
intro 16318
dne 16319
mp 16267 16309 16320
spec 4065 1 4066
mp 112 16322 1853
= 920 1
* 127 370
* 142 799
= 16326 1
* 127 0
* 127 16328
* 142 0
* 142 16330
= 16331 1
mul0 127
law 16333
= 16331 801
refl 16329
law 16336
subst 16335 16328 0 16334 16337
subst 16332 16328 0 16334 16338
* 142 801
= 16340 16331
subst 16341 0 1 4335 16337
subst 16327 16329 0 16339 16342
= 801 16326
= 1 799
refl 370
law 16346
subst 16345 370 17 1749 16347
subst 672 17 370 16348 10298
refl 16325
law 16350
subst 16344 370 17 16349 16351
subst 16324 16325 0 16343 16352
= 1 920
refl 868
law 16355
subst 16354 868 1045 1749 16356
subst 4391 868 0 16353 16357
mp 2165 1749 16358
intro 16359
subst 206 0 1 1749 4071
mp 206 16360 16361
intro 16362
mp 3054 16323 16363
mp 257 16321 16364
spec 107 1 1749
mp 107 16365 16366
subst 16263 55 1 4880 16367
subst 201 370 17 1749 16368
mp 657 16259 16369
+ 4016 1
= 16371 920
imp 16372 89
all 16373
imp 16374 89
= 128 4016
imp 16376 89
all 16377
imp 16378 89
= 143 9499
imp 16380 89
all 16381
imp 16382 89
+ 9499 1
= 16384 5
imp 16385 89
all 16386
imp 16387 89
imp 16388 16255
imp 16383 16389
= 3999 17
imp 16391 89
all 16392
imp 16393 89
imp 123 4003
imp 16394 16395
all 16396
spec 140 17 1749
spec 16397 4038 16398
spec 16390 868 16399
= 17 4038
imp 4867 16255
spec 125 17 1749
spec 16402 4038 16403
= 1 4016
refl 4038
law 16406
subst 16405 4038 17 15681 16407
mp 16401 16404 16408
mp 16379 16400 16409
+ 920 1
= 16411 920
imp 16412 89
all 16413
imp 16414 89
= 16384 3196
imp 16416 89
all 16417
imp 16418 89
+ 3196 1
= 16420 5
imp 16421 89
all 16422
imp 16423 89
imp 16424 16388
imp 16419 16425
= 4027 17
imp 16427 89
all 16428
imp 16429 89
= 4027 5
imp 16431 89
all 16432
imp 16433 89
imp 123 16434
imp 16430 16435
all 16436
spec 140 4038 1749
spec 16437 868 16438
spec 16426 868 16439
= 128 127
imp 16441 89
all 16442
imp 16443 89
= 16384 766
imp 16445 89
all 16446
imp 16447 89
imp 16255 16448
imp 4025 16449
spec 4046 17 4056
spec 16450 17 16451
imp 300 257
imp 1262 16453
imp 123 257
imp 253 16455
all 16456
spec 140 51 1749
spec 16457 295 16458
spec 16454 127 16459
spec 117 51 1749
mp 1262 16460 16461
mp 16267 16462 16320
mp 979 16452 16463
spec 107 17 1749
mp 16444 16464 16465
mp 16375 16440 16466
= 868 868
imp 16324 16424
spec 125 868 1749
spec 16469 868 16470
mp 16468 16471 16356
mp 16415 16467 16472
mp 16375 16410 16473
subst 16255 868 1045 1749 16474
mp 16251 16370 16475
mp 1898 16247 16476
spec 1605 765 16477
spec 16245 5 16478
= 70 2171
imp 16480 89
all 16481
imp 16482 89
imp 2865 585
all 16484
imp 16485 587
imp 16483 16486
spec 1589 1 1749
spec 1588 1045 16488
spec 16487 765 16489
* 1 1377
= 16491 1045
spec 2127 1377 1749
* 5 1376
= 16494 1
= 801 920
subst 16496 17 370 16348 16356
subst 16327 868 1045 1749 16497
= 1 16326
* 127 3336
* 5 142
* 142 16501
= 16502 1
* 3336 127
* 16501 1
* 5 801
= 16505 16506
spec 85 127 15408
spec 16507 127 16508
* 370 127
* 799 142
= 16511 6222
spec 6223 1 6224
refl 16510
law 16514
subst 16512 370 3336 16513 16515
= 1 16511
* 799 1
= 16518 3002
* 766 1
* 765 59
= 16520 16521
all 16522
spec 86 127 1749
spec 16523 1 16524
spec 16519 127 16525
subst 16517 16510 16500 16526 16515
subst 16503 16510 16504 16516 16527
subst 16503 16504 16491 16509 16528
= 16326 801
subst 16530 370 3336 16513 16351
subst 16327 16500 16491 16529 16531
subst 16499 16325 16491 16532 16351
subst 16495 16325 1045 16498 16533
mp 16492 16493 16534
intro 16535
mp 2129 16490 16536
mp 15949 16537 1749
mp 16230 16479 16538
= 142 208
imp 16540 89
all 16541
spec 213 127 1749
spec 3055 127 3056
imp 257 257
imp 4599 16545
spec 16457 51 16458
spec 16546 127 16547
mp 4599 16548 4604
mp 979 16549 16463
mp 979 16544 16550
subst 2068 127 0 1749 15762
mp 1531 16551 16552
intro 16553
mp 1754 16543 16554
= 16231 285
* 16231 208
* 285 208
= 16557 16558
* 17 1894
* 16560 208
* 1377 208
= 16561 16562
= 16560 1377
imp 16563 16564
* 127 2171
* 16566 208
= 16567 236
= 16566 5
imp 16568 16569
all 16570
spec 244 16231 1749
spec 16571 285 16572
spec 16565 1 16573
* 16560 1
* 1377 1
= 16575 16576
* 16560 765
= 16578 1
* 799 1045
* 285 142
* 3308 1894
= 16582 1
= 3261 1
* 142 285
* 765 1377
= 16586 1
* 17 1064
* 1377 765
= 1 16589
= 16576 16325
all 16519
spec 86 17 1749
spec 16592 17 16593
spec 16591 142 16594
refl 16581
law 16596
subst 16590 16581 16588 16595 16597
* 17 161
* 127 1471
= 16600 370
spec 11216 17 11217
refl 16599
law 16603
subst 16601 161 1064 16602 16604
* 1064 17
* 127 768
= 6010 16607
spec 16592 142 16593
spec 16608 17 16609
* 161 17
* 1471 127
= 16612 3336
refl 16611
law 16614
subst 16613 161 1064 16602 16615
= 1 16612
* 1471 1
* 765 370
= 16618 16619
* 1339 1
* 1045 59
= 16621 16622
all 16623
spec 86 142 1749
spec 16624 17 16625
spec 16620 17 16626
subst 16617 16611 16585 16627 16615
subst 16587 16611 16606 16616 16628
subst 16587 16606 16599 16610 16629
subst 16587 16599 16588 16605 16630
subst 16587 16588 16581 16598 16631
= 765 208
imp 16633 89
all 16634
spec 213 142 1749
spec 3055 142 3056
spec 16546 142 16547
mp 4599 16638 4604
spec 16454 142 16459
mp 1262 16640 16461
imp 306 2222
imp 1049 16642
all 16643
imp 16644 89
imp 16271 16645
mp 16271 1749 1749
intro 16647
intro 16648
mp 16646 1749 16649
intro 16650
dne 16651
mp 16271 16641 16652
mp 4025 16639 16653
mp 4025 16637 16654
subst 2222 142 0 1749 3541
mp 2146 16655 16656
intro 16657
mp 1762 16636 16658
= 3261 16586
* 3261 208
* 16586 208
= 16661 16662
* 765 2171
* 16664 208
* 1045 1376
* 16666 208
= 16665 16667
= 16664 16666
imp 16668 16669
* 1045 2499
* 16671 208
= 16672 236
= 16671 5
imp 16673 16674
all 16675
spec 244 3261 1749
spec 16676 16586 16677
spec 16670 1 16678
* 16664 1
* 16666 1
= 16680 16681
* 16664 1045
= 16683 1
* 3196 1894
* 16586 765
* 3198 2171
= 16687 1
* 2171 1894
* 2499 2171
= 16690 1
= 2405 1
* 1471 1471
* 11204 11204
= 16694 1
* 127 2122
* 127 16696
* 16666 1045
= 1 16698
= 16698 1
* 127 6007
* 16701 765
* 142 10815
* 16703 1045
= 16704 1
* 6007 765
* 127 16706
* 10815 1045
* 142 16708
= 16709 801
* 142 1341
= 10975 16711
spec 16523 765 16524
spec 16712 765 16713
refl 16707
law 16715
subst 16710 16706 16696 16714 16716
* 16703 1
* 142 10975
= 16718 16719
spec 16523 6007 16524
spec 16720 765 16721
subst 16705 16707 16697 16717 16722
= 16698 3313
= 16666 1
* 142 11204
= 16726 801
refl 16600
law 16728
subst 16727 1471 6007 11210 16729
* 6007 127
spec 16712 127 16713
* 11204 142
= 16733 6222
refl 16612
law 16735
subst 16734 1471 6007 11210 16736
= 1 16733
* 11204 1
* 1045 801
= 16739 16740
spec 3350 127 3351
spec 16741 127 16742
subst 16738 16612 16586 16743 16736
subst 16725 16612 16731 16737 16744
subst 16725 16731 16600 16732 16745
subst 16725 16600 16701 16730 16746
refl 16686
law 16748
subst 16724 16586 16701 16747 16749
subst 16700 16702 16697 16723 16750
subst 16699 16686 16697 16751 16749
* 6007 6007
* 10815 10815
= 16754 1
* 765 6007
* 127 16756
* 1045 10815
* 142 16758
= 16759 801
= 16758 1
* 1471 765
* 11204 1045
= 16763 3313
refl 16762
law 16765
subst 16764 1471 6007 11210 16766
= 1 16763
spec 16741 765 16742
subst 16768 16762 16756 16769 16766
subst 16761 16762 16706 16767 16770
subst 16761 16706 16696 16714 16771
refl 16757
law 16773
subst 16760 16756 16696 16772 16774
spec 16712 6007 16713
subst 16755 16757 16697 16775 16776
* 6007 1471
* 10815 11204
= 16779 10975
refl 16778
law 16781
subst 16780 1471 6007 11210 16782
* 1 11204
= 16694 16784
refl 16693
law 16786
subst 16785 1471 6007 11210 16787
subst 16695 16778 16753 16783 16788
subst 16695 16753 16697 16777 16789
subst 16695 16697 16686 16752 16790
= 266 16694
= 1 11204
refl 1471
law 16794
subst 16793 1471 1045 1749 16795
subst 4646 1045 1471 16796 15863
subst 16792 1471 1045 16797 16787
subst 16692 16693 16686 16791 16798
subst 16691 2167 16686 16799 1749
* 1 2171
= 16801 16690
= 1 3198
refl 3196
law 16804
subst 16803 3196 2171 1749 16805
refl 16689
law 16807
subst 16802 2171 3196 16806 16808
subst 16688 16689 16686 16800 16809
* 142 10978
= 1 16687
* 10814 1894
* 765 1341
= 11059 16814
spec 16624 765 16625
spec 16815 1894 16816
= 16687 16801
spec 3314 142 3315
refl 16685
law 16820
subst 16818 3196 10814 16819 16821
subst 16688 16813 16811 16817 16822
subst 16812 16685 16811 16823 16821
* 1894 765
* 142 16825
* 2171 1045
* 765 16827
= 16828 768
= 3596 16801
spec 66 1894 1749
spec 16830 765 16831
refl 16826
law 16833
subst 16829 16825 10978 16832 16834
* 765 3596
= 16680 16836
spec 16624 1894 16625
spec 16837 765 16838
subst 16684 16826 16811 16835 16839
subst 16684 16811 16685 16824 16840
subst 16684 16685 16686 16810 16841
subst 16682 765 208 1749 16842
mp 16663 16679 16843
mp 16660 1749 16844
intro 16845
gen 16846
mp 16635 16659 16847
intro 16848
dne 16849
subst 16584 16585 16581 16632 16850
= 3652 3261
= 1 3308
refl 799
law 16854
subst 16853 799 127 1749 16855
refl 3216
law 16857
subst 16852 127 799 16856 16858
subst 16583 3216 16581 16851 16859
* 5 10815
= 1 16582
* 16501 1045
* 1059 1
* 17 768
= 16864 16865
spec 3329 142 3330
spec 16866 1045 16867
= 16582 3652
spec 11216 5 11217
refl 16580
law 16871
subst 16869 799 16501 16870 16872
subst 16583 16863 16861 16868 16873
subst 16862 16580 16861 16874 16872
* 5 11204
* 17 16825
= 16877 70
= 3477 3652
spec 66 1045 1749
spec 16879 142 16880
refl 16876
law 16882
subst 16878 11204 10815 16881 16883
* 17 3477
= 16575 16885
spec 3329 1045 3330
spec 16886 142 16887
subst 16579 16876 16861 16884 16888
subst 16579 16861 16580 16875 16889
subst 16579 16580 16581 16860 16890
subst 16577 142 208 1749 16891
mp 16559 16574 16892
mp 16556 1749 16893
intro 16894
gen 16895
mp 16542 16555 16896
intro 16897
dne 16898
mp 16228 16539 16899
= 2499 273
imp 16901 16235
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
= 2543 273
= 2499 266
imp 16911 89
imp 16910 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
* 3334 3334
= 2499 16921
imp 16922 16235
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
spec 16918 766 1749
* 766 766
= 2171 16929
imp 16930 16211
imp 16931 89
spec 16925 1 1749
= 3198 1
* 765 3308
* 1045 3310
= 16936 1
* 765 273
* 765 16938
* 1045 285
* 1045 16940
= 16941 1
* 5 2122
* 5 16943
= 1 16921
= 16921 1
* 3320 3320
* 3322 3322
= 16948 1
* 765 3320
* 5 16950
* 1045 3322
* 17 16952
= 16953 70
= 16952 1
* 3320 765
spec 3325 765 3331
* 766 765
* 3334 1045
= 16959 3313
refl 16958
law 16961
subst 16960 766 3320 3338 16962
= 1 16959
spec 3345 765 3352
subst 16964 16958 16950 16965 16962
subst 16955 16958 16956 16963 16966
subst 16955 16956 16943 16957 16967
refl 16951
law 16969
subst 16954 16950 16943 16968 16970
spec 3325 3320 3331
subst 16949 16951 16944 16971 16972
* 3320 766
* 3322 3334
= 16975 3323
refl 16974
law 16977
subst 16976 766 3320 3338 16978
* 1 3334
= 16921 16980
refl 16929
law 16982
subst 16981 766 3320 3338 16983
subst 16946 16974 16947 16979 16984
subst 16946 16947 16944 16973 16985
subst 16945 16929 16944 16986 16983
* 5 3320
* 765 16988
* 17 3322
* 1045 16990
= 16991 1
* 766 3320
* 3334 3322
* 1 3322
= 16994 16995
refl 16993
law 16997
subst 16996 766 3320 3338 16998
= 1 16994
spec 3345 3320 3352
subst 17000 16993 16989 17001 16998
subst 16992 16993 16947 16999 17002
subst 16992 16947 16951 16972 17003
subst 16992 16951 16944 16971 17004
= 16941 1341
= 16940 1
* 5 766
* 17 3334
= 17009 70
refl 17008
law 17011
subst 17010 766 3320 3338 17012
* 3320 5
spec 3325 5 3331
* 766 5
* 3334 17
= 17017 5496
refl 17016
law 17019
subst 17018 766 3320 3338 17020
= 1 17017
spec 3345 5 3352
subst 17022 17016 16938 17023 17020
subst 17007 17016 17014 17021 17024
subst 17007 17014 17008 17015 17025
subst 17007 17008 16988 17013 17026
refl 16939
law 17028
subst 17006 16938 16988 17027 17029
subst 16942 16989 16944 17005 17030
subst 16942 16944 16929 16987 17031
* 1045 1341
= 17033 16941
subst 672 17 273 1749 10298
subst 17034 273 17 17035 17029
subst 16937 16939 16929 17032 17036
= 1341 16936
= 1 3310
refl 3308
law 17040
subst 17039 3308 142 1749 17041
subst 2222 142 3308 17042 3541
refl 16935
law 17044
subst 17038 3308 142 17043 17045
subst 16934 16935 16929 17037 17046
subst 10668 3196 16929 17047 16806
mp 16930 1749 17048
mp 16210 17049 1749
intro 17050
mp 16932 16933 17051
intro 17052
mp 16927 16928 17053
intro 17054
intro 17055
mp 16210 1749 1749
intro 17057
intro 17058
mp 16221 1749 17059
intro 17060
dne 17061
mp 16210 17056 17062
intro 17063
mp 16220 1749 1749
intro 17065
intro 17066
mp 16221 1749 17067
intro 17068
dne 17069
mp 16220 17064 17070
intro 17071
mp 16222 17072 1749
mp 16920 1749 17073
intro 17074
gen 17075
mp 16224 1749 17076
intro 17077
dne 17078
mp 16909 1749 17079
intro 17080
gen 17081
mp 16227 16900 17082
intro 17083
dne 17084
mp 16219 1749 17085
intro 17086
gen 17087
mp 373 1749 17088
intro 17089
dne 17090
intro 17091
= 370 1059
imp 17093 89
all 17094
imp 17095 89
imp 374 89
spec 4986 17 4987
imp 306 672
imp 716 17099
all 17100
imp 17101 89
imp 16296 17102
mp 16296 1749 1749
intro 17104
intro 17105
mp 17103 1749 17106
intro 17107
dne 17108
mp 16296 17098 17109
subst 672 17 51 1749 10298
mp 1544 17110 17111
intro 17112
= 370 1045
imp 17114 89
all 17115
imp 17116 89
spec 2131 17 1749
mp 17117 17118 1749
mp 1040 17119 1749
mp 2447 17113 17120
intro 17121
imp 17096 1040
imp 1040 17096
imp 17124 89
imp 17123 17125
= 59 3216
imp 17127 89
all 17128
imp 17129 89
imp 17130 1049
imp 1049 17130
imp 17132 89
imp 17131 17133
imp 17134 89
imp 1123 17135
spec 5141 142 5142
spec 17136 17 17137
mp 16312 1749 1749
intro 17139
intro 17140
mp 16314 1749 17141
intro 17142
dne 17143
spec 16311 1 17144
mp 716 17145 1749
mp 306 17146 1749
subst 716 1 127 17147 1749
mp 826 1749 17148
intro 17149
dne 17150
intro 17151
intro 17152
gen 17153
mp 1154 17138 17154
mp 17123 1749 1749
intro 17156
intro 17157
mp 17126 17155 17158
intro 17159
dne 17160
mp 17096 17161 1749
mp 1040 17122 17162
intro 17163
dne 17164
mp 374 1749 17165
intro 17166
mp 374 1749 1749
intro 17168
mp 17097 17167 17169
intro 17170
dne 17171
intro 17172
* 17 266
= 17174 16501
spec 17094 266 1749
= 1 1059
= 127 208
imp 17178 89
all 17179
spec 213 17 1749
spec 3055 17 3056
spec 16546 17 16547
mp 4599 17183 4604
spec 16454 17 16459
mp 1262 17185 16461
mp 16296 17186 17109
mp 677 17184 17187
mp 677 17182 17188
subst 672 17 0 1749 10298
mp 1621 17189 17190
intro 17191
mp 284 17181 17192
* 127 273
= 1059 17194
* 1059 208
* 17194 208
= 17196 17197
* 3216 208
* 16585 208
= 17199 17200
= 3216 16585
imp 17201 17202
= 16661 236
= 3261 5
imp 17204 17205
all 17206
spec 244 1059 1749
spec 17207 17194 17208
spec 17203 1 17209
* 3216 1
* 16585 1
= 17211 17212
* 3216 142
= 17214 1
* 868 765
* 17194 127
* 920 1045
= 17218 1
* 1894 1045
= 17220 1
* 163 163
* 161 161
= 17223 1
* 5 1377
* 5 17225
* 16585 142
= 1 17227
= 17227 1
* 5 5821
* 17230 127
* 16588 142
= 17232 1
* 5821 127
* 5 17234
* 1064 142
* 17 17236
= 17237 70
* 17 801
= 6004 17239
spec 3329 127 3330
spec 17240 127 17241
refl 17235
law 17243
subst 17238 17234 17225 17242 17244
* 16588 1
* 17 6004
= 17246 17247
spec 3329 5821 3330
spec 17248 127 17249
subst 17233 17235 17226 17245 17250
= 17227 6222
= 16585 1
* 5 163
= 16599 70
refl 17254
law 17256
subst 17255 163 5821 6225 17257
* 5821 5
spec 17240 5 17241
* 163 5
= 16611 5496
refl 17261
law 17263
subst 17262 163 5821 6225 17264
= 1 16611
* 161 1
* 142 70
= 17267 17268
spec 16523 5 16524
spec 17269 5 17270
subst 17266 17261 17194 17271 17264
subst 17253 17261 17259 17265 17272
subst 17253 17259 17254 17260 17273
subst 17253 17254 17230 17258 17274
refl 17217
law 17276
subst 17252 17194 17230 17275 17277
subst 17229 17231 17226 17251 17278
subst 17228 17217 17226 17279 17277
* 5821 5821
* 1064 1064
= 17282 1
* 127 5821
* 5 17284
* 142 1064
* 17 17286
= 17287 70
= 17286 1
* 163 127
* 161 142
= 17291 6222
refl 17290
law 17293
subst 17292 163 5821 6225 17294
= 1 17291
spec 17269 127 17270
subst 17296 17290 17284 17297 17294
subst 17289 17290 17234 17295 17298
subst 17289 17234 17225 17242 17299
refl 17285
law 17301
subst 17288 17284 17225 17300 17302
spec 17240 5821 17241
subst 17283 17285 17226 17303 17304
* 5821 163
* 1064 161
= 17307 6004
refl 17306
law 17309
subst 17308 163 5821 6225 17310
* 1 161
= 17223 17312
refl 17222
law 17314
subst 17313 163 5821 6225 17315
subst 17224 17306 17281 17311 17316
subst 17224 17281 17226 17305 17317
subst 17224 17226 17217 17280 17318
= 266 17223
= 1 161
refl 163
law 17322
subst 17321 163 142 1749 17323
subst 2222 142 163 17324 3541
subst 17320 163 142 17325 17315
subst 4791 17222 17217 17319 17326
subst 17221 1376 17217 17327 1749
= 3313 17220
refl 3198
law 17330
subst 17329 1045 868 16357 17331
subst 17219 3198 17217 17328 17332
* 17 6007
= 1 17218
* 1069 765
* 127 801
= 6088 17337
spec 16592 127 16593
spec 17338 765 17339
= 17218 3313
spec 6223 17 6224
refl 17216
law 17343
subst 17341 868 1069 17342 17344
subst 17219 17336 17334 17340 17345
subst 17335 17216 17334 17346 17344
* 17 1471
* 127 11204
= 17349 370
refl 17348
law 17351
subst 17350 1471 6007 11210 17352
* 127 1341
= 17211 17354
spec 16592 765 16593
spec 17355 127 17356
subst 17215 17348 17334 17353 17357
subst 17215 17334 17216 17347 17358
subst 17215 17216 17217 17333 17359
subst 17213 127 208 1749 17360
mp 17198 17210 17361
mp 17195 1749 17362
intro 17363
gen 17364
mp 17180 17193 17365
intro 17366
dne 17367
refl 16501
law 17369
subst 17177 16501 17174 17368 17370
mp 17175 17176 17371
intro 17372
mp 17096 17173 17373
mp 374 17092 17374
mp 16209 1749 17375
intro 17376
gen 17377
mp 5080 1749 17378
intro 17379
dne 17380
intro 17381
imp 5081 89
imp 5067 5081
imp 5081 5067
imp 17385 89
imp 17384 17386
all 5220
spec 5015 5 5030
mp 17101 1749 1749
intro 17390
intro 17391
mp 17103 1749 17392
intro 17393
dne 17394
spec 17100 1 17395
mp 543 17396 1749
mp 306 17397 1749
subst 839 1 17 17398 1749
mp 1044 1749 17399
intro 17400
dne 17401
intro 17402
intro 17403
gen 17404
mp 17388 17389 17405
mp 17384 1749 1749
intro 17407
intro 17408
mp 17387 17406 17409
intro 17410
dne 17411
mp 5067 17412 1749
mp 5081 1749 17413
intro 17414
mp 5081 1749 1749
intro 17416
mp 17383 17415 17417
intro 17418
dne 17419
intro 17420
= 370 1339
imp 17422 89
all 17423
imp 17424 89
imp 17117 17425
= 801 17
imp 17427 89
all 17428
imp 17429 89
= 801 69
imp 17431 89
all 17432
imp 17433 89
imp 17430 17434
all 17435
spec 612 5 1749
spec 17436 142 17437
spec 17426 127 17438
mp 5243 17439 1749
subst 378 920 285 1749 17440
mp 5067 17421 17441
mp 5081 17382 17442
mp 3826 1749 17443
intro 17444
gen 17445
mp 715 1749 17446
intro 17447
dne 17448
intro 17449
mp 716 1749 1749
intro 17451
intro 17452
mp 16193 1749 17453
intro 17454
dne 17455
mp 716 17450 17456
intro 17457
mp 313 1749 1749
intro 17459
intro 17460
mp 16193 1749 17461
intro 17462
dne 17463
mp 313 17458 17464
intro 17465
mp 16194 17466 1749
mp 16199 1749 17467
intro 17468
gen 17469
mp 16196 16198 17470
intro 17471
dne 17472
mp 1602 1749 17473
intro 17474
= 127 389
imp 17476 5733
imp 17477 89
imp 17478 89
all 17479
imp 17480 89
spec 1600 51 1749
= 17 389
= 5 266
imp 17484 89
imp 17483 17485
imp 17486 89
spec 17479 1 1749
= 1 389
refl 389
law 17490
subst 17489 389 51 9525 17491
subst 4867 51 389 17492 1749
mp 17483 1749 17493
= 17 5496
= 1 4038
refl 3419
law 17497
subst 17496 3419 5 5484 17498
subst 17495 51 17 17111 17499
subst 936 69 266 1749 17500
mp 17484 17494 17501
intro 17502
mp 17487 17488 17503
intro 17504
mp 17481 17482 17505
intro 17506
mp 1602 1749 17507
intro 17508
mp 16191 17475 17509
intro 17510
dne 17511
mp 1602 1749 17512
intro 17513
= 127 275
imp 17515 5733
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
spec 1600 0 1749
= 17 275
= 5 389
imp 17523 89
imp 17522 17524
imp 17525 89
spec 17518 51 1749
= 1 275
subst 17528 275 0 4331 4337
subst 4867 0 275 17529 1749
mp 17522 1749 17530
= 70 17
imp 17532 89
all 17533
imp 17534 89
spec 1153 5 1749
spec 102 5 1749
subst 378 0 17 17190 17537
mp 5081 17536 17538
spec 92 5 1749
mp 17535 17539 17540
subst 936 51 389 17492 17541
mp 17523 17531 17542
intro 17543
mp 17526 17527 17544
intro 17545
mp 17520 17521 17546
intro 17547
mp 1602 1749 17548
intro 17549
mp 284 17514 17550
intro 17551
dne 17552
intro 17553
intro 17554
gen 17555
gen 17556
intro 17557
imp 867 1606
spec 17559 1 1749
mp 657 17560 2000
intro 17561
gen 17562
mp 16176 17558 17563
intro 17564
gen 17565
intro 17566
gen 17567
mp 16186 16190 17568
mp 16177 16183 17569
mp 1607 16174 17570
intro 17571
= 768 5
imp 17573 89
all 17574
imp 17575 89
imp 17576 337
imp 5243 17577
spec 382 1 1749
spec 381 127 17579
spec 17578 17 17580
mp 716 17581 1749
mp 826 17582 1749
mp 543 4999 17583
mp 304 17584 1749
intro 17585
intro 17586
gen 17587
intro 17588
intro 17589
gen 17590
gen 17591
gen 17592
mp 1590 17572 17593
intro 17594
+ 472 17
+ 17596 1
= 17597 150
imp 17598 89
all 17599
imp 17600 89
= 1573 17596
imp 17602 89
all 17603
imp 17604 89
s 1359
+ 17606 1
+ 896 127
= 17607 17608
imp 17609 89
all 17610
imp 17611 89
+ 17608 1
= 17613 5
imp 17614 89
all 17615
imp 17616 89
= 17607 5
imp 17618 89
all 17619
imp 17620 89
imp 17617 17621
imp 17612 17622
s 11735
+ 17624 1
= 17625 17
imp 17626 89
all 17627
imp 17628 89
= 17625 5
imp 17630 89
all 17631
imp 17632 89
imp 123 17633
imp 17629 17634
all 17635
+ 432 5
s 150
spec 140 17638 1749
spec 17636 17637 17639
spec 17623 25 17640
= 17638 17637
= 1572 1
imp 17643 17621
spec 125 17638 1749
spec 17644 17637 17645
= 1 17596
s 143
= 473 17648
spec 11 127 1749
spec 17649 5 17650
refl 17637
law 17652
subst 17647 17637 17638 17651 17653
mp 17642 17646 17654
mp 17605 17641 17655
= 3961 142
imp 17657 89
all 17658
imp 17659 89
= 17613 6238
imp 17661 89
all 17662
imp 17663 89
imp 136 17664
imp 17660 17665
= 3979 765
imp 17667 89
all 17668
imp 17669 89
+ 3978 17
+ 17671 1
= 17672 8552
imp 17673 89
all 17674
imp 17675 89
imp 123 17676
imp 17670 17677
all 17678
s 1894
+ 17680 1
= 17681 127
imp 17682 89
all 17683
imp 17684 89
+ 17680 17
+ 17686 1
= 17687 150
imp 17688 89
all 17689
imp 17690 89
imp 123 17691
imp 17685 17692
all 17693
all 17694
spec 159 432 1749
spec 17695 17 17696
spec 17679 5 17697
spec 17666 1 17698
mp 477 17699 1749
mp 123 17700 1749
mp 17601 17656 17701
intro 17702
intro 17703
gen 17704
gen 17705
gen 17706
gen 17707
mp 1583 17595 17708
intro 17709
spec 2013 1 1749
* 273 1
= 17712 1376
imp 17713 89
all 17714
imp 17715 89
spec 1139 1 1749
spec 1138 127 17717
= 17712 1378
imp 17719 89
all 17720
imp 17721 89
= 17712 1377
imp 17723 89
all 17724
imp 17725 89
= 1133 5
imp 17727 89
all 17728
imp 17729 89
= 1133 5230
imp 17731 89
all 17732
imp 17733 89
= 1133 2122
imp 17735 89
all 17736
imp 17737 89
imp 17734 17738
imp 17730 17739
= 16576 5
imp 17741 89
all 17742
imp 17743 89
= 16576 18
imp 17745 89
all 17746
imp 17747 89
= 16576 17
imp 17749 89
all 17750
imp 17751 89
imp 17748 17752
imp 17744 17753
all 17754
spec 751 266 1749
spec 17755 1377 17756
spec 17740 285 17757
spec 1147 1 1749
spec 1146 17 17759
mp 543 17760 1749
mp 17726 17758 17761
= 1 1378
refl 1529
law 17764
subst 17763 1529 273 1749 17765
spec 1146 5 17759
mp 304 17767 1749
subst 17730 273 1529 17766 17768
mp 17722 17762 17769
mp 17716 17718 17770
mp 716 17711 17771
mp 543 17772 1749
intro 17773
intro 17774
gen 17775
intro 17776
intro 17777
gen 17778
gen 17779
gen 17780
mp 1571 17710 17781
intro 17782
+ 17 1500
+ 51 1263
= 17784 17785
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
+ 127 1500
= 17793 1502
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 1184 119
imp 1388 17801
imp 17800 17802
all 17803
spec 1254 295 1749
spec 17804 1 17805
spec 17803 51 17806
= 1501 17785
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
+ 1377 1263
= 17784 17815
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
+ 1376 1263
= 17793 17823
imp 17824 89
all 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
+ 1376 1500
= 17831 1502
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 17838 17800
imp 17830 17839
+ 142 1500
+ 127 1263
= 17841 17842
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
= 17841 1502
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 17800 17856
imp 17849 17857
all 17858
all 17859
spec 797 295 1749
spec 17860 1 17861
spec 17859 273 17862
spec 17840 51 17863
= 17784 17823
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17838 17871
= 17784 17842
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 17800 17879
all 17880
spec 821 295 1749
spec 17881 273 17882
spec 17872 1 17883
imp 4591 17838
spec 1511 5 1749
spec 17885 1 17886
mp 1499 17887 1749
mp 1509 17884 17888
mp 17822 17864 17889
+ 3926 1500
= 17891 1502
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
+ 0 51
spec 3 51 1749
= 17831 17785
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
+ 2122 1500
+ 0 1263
= 17908 17909
imp 17910 89
all 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
+ 2167 1500
= 17917 17909
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
= 17908 1502
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
+ 4255 1263
= 17891 17932
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17931 17939
imp 17924 17940
+ 2405 1500
= 17942 17909
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
+ 2405 127
+ 17950 1500
= 17951 17932
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17800 17958
imp 17949 17959
all 17960
+ 2457 1500
+ 142 1263
= 17962 17963
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
+ 2457 127
+ 17971 1500
+ 148 1263
= 17972 17973
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
all 17978
imp 17979 89
imp 17800 17980
imp 17970 17981
all 17982
all 17983
+ 765 1500
= 17985 17963
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
+ 1359 1500
= 17993 17973
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 17800 18000
imp 17992 18001
all 18002
all 18003
all 18004
spec 1374 295 1749
spec 18005 1377 18006
spec 17984 0 18007
spec 17961 285 18008
spec 17941 51 18009
= 17917 1502
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
imp 2218 18017
spec 1511 127 1749
spec 18018 0 18019
mp 1543 18020 1749
mp 17916 18010 18021
imp 1413 17931
spec 1511 17 1749
spec 18023 51 18024
mp 1556 18025 1749
mp 17907 18022 18026
subst 17898 17899 51 17900 18027
subst 17792 1529 273 1749 18028
mp 17814 17890 18029
mp 17792 17807 18030
mp 1496 1749 1749
intro 18032
intro 18033
mp 1498 1749 18034
intro 18035
dne 18036
mp 1262 18037 4951
mp 1184 1749 1749
intro 18039
intro 18040
mp 1494 18038 18041
intro 18042
dne 18043
mp 1184 18031 18044
+ 295 0
= 18046 295
spec 561 0 1749
= 18046 1
= 18046 4901
refl 18046
law 18051
subst 18050 295 3062 3142 18052
subst 18049 3112 3062 3116 18053
subst 18049 3062 295 4949 18054
mp 18047 18048 18055
intro 18056
mp 563 18045 18057
intro 18058
intro 18059
intro 18060
intro 18061
gen 18062
gen 18063
gen 18064
gen 18065
mp 1564 17783 18066
intro 18067
imp 1256 3932
= 1402 1377
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
imp 1184 18074
imp 18075 89
imp 1262 18076
imp 18077 89
imp 18069 18078
imp 18079 89
imp 18080 89
all 18081
imp 277 2367
= 696 1376
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
imp 357 18088
imp 18089 89
imp 253 18090
imp 18091 89
imp 18083 18092
imp 18093 89
imp 18094 89
all 18095
imp 18096 89
spec 711 273 1749
spec 18097 295 18098
= 5 285
imp 1256 18100
= 1389 1377
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 1388 18106
imp 18107 89
imp 1262 18108
imp 18109 89
imp 18101 18110
imp 18111 89
spec 17803 5 17806
= 17831 17842
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
+ 2122 1263
= 17793 18121
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
all 18126
imp 18127 89
imp 17931 17800
imp 18128 18129
spec 17859 285 17862
spec 18130 5 18131
= 17784 18121
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 2379 18139
imp 277 2431
= 696 2122
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
imp 357 18146
imp 18147 89
imp 253 18148
imp 18149 89
imp 18141 18150
imp 18151 89
+ 2167 370
= 753 18153
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 18152 18160
all 18161
spec 971 285 1749
spec 18162 295 18163
spec 18140 1 18164
mp 18080 18165 1749
mp 17871 18132 18166
spec 18023 5 18024
mp 4645 18168 1749
mp 18120 18167 18169
mp 17879 18113 18170
mp 18077 1749 1749
intro 18172
intro 18173
mp 18079 1749 18174
intro 18175
dne 18176
mp 1262 18177 4951
mp 18075 18178 18041
intro 18179
dne 18180
mp 1184 18171 18181
mp 4642 1749 1749
intro 18183
intro 18184
mp 4644 1749 18185
intro 18186
dne 18187
mp 1262 18188 4951
mp 1388 1749 1749
intro 18190
intro 18191
mp 4640 18189 18192
intro 18193
dne 18194
mp 1388 18182 18195
subst 2379 1 5 18196 1749
mp 18112 1749 18197
intro 18198
gen 18199
mp 18082 18099 18200
intro 18201
dne 18202
intro 18203
gen 18204
gen 18205
mp 1528 18068 18206
intro 18207
= 389 1
subst 18209 51 1 4996 9525
+ 285 1263
= 17831 18211
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
+ 868 1263
= 17831 18219
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
imp 17856 18226
imp 17849 18227
+ 1471 1500
+ 161 1263
= 18229 18230
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
imp 17800 18237
imp 17992 18238
all 18239
+ 1045 1500
= 18241 17963
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
+ 3310 1500
= 18249 18230
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
imp 17800 18256
imp 18248 18257
all 18258
all 18259
all 18240
all 18261
spec 1486 295 1749
spec 18262 5 18263
spec 18260 1 18264
spec 18240 5 18265
spec 18228 1 18266
spec 17881 1 17882
spec 17880 5 18268
= 17784 17963
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 4591 18276
imp 277 672
= 696 142
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
imp 357 18283
imp 18284 89
imp 253 18285
imp 18286 89
imp 18278 18287
imp 18288 89
+ 765 370
= 753 18290
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
imp 18289 18297
all 18298
spec 971 5 1749
spec 18299 295 18300
spec 18277 1 18301
mp 1499 18302 1749
mp 17879 18269 18303
mp 17800 18267 18304
mp 17800 18305 18304
subst 18218 1 51 1749 18306
subst 17838 389 1 18210 18307
intro 18308
spec 1186 1 1749
mp 1184 18310 18044
mp 207 18311 1749
mp 305 18309 18312
mp 1509 1749 18313
intro 18314
= 275 1
subst 18316 0 1 4335 4331
subst 18218 1 0 1749 18306
subst 17838 275 1 18317 18318
mp 1509 1749 18319
intro 18320
mp 207 18315 18321
intro 18322
dne 18323
intro 18324
gen 18325
gen 18326
mp 1512 18208 18327
intro 18328
+ 920 1339
= 18330 1473
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
+ 920 1341
= 1472 18338
imp 18339 89
all 18340
imp 18341 89
imp 18342 89
all 18343
imp 18344 89
+ 11204 3346
+ 3196 3477
= 18346 18347
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
+ 3196 3346
+ 17 3477
= 18355 18356
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
= 18346 18356
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 18363 18370
imp 18354 18371
+ 16825 3595
+ 127 3596
= 18373 18374
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
+ 127 3595
+ 17 3596
= 18382 18383
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
all 18388
imp 18389 89
= 18373 18383
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 18390 18397
imp 18381 18398
all 18399
+ 142 4282
* 2499 1
+ 127 18402
= 18401 18403
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
+ 127 4282
+ 17 18402
= 18411 18412
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
= 18401 18412
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 18419 18426
imp 18410 18427
all 18428
all 18429
spec 797 142 1749
spec 18430 163 18431
spec 18400 69 18432
spec 18372 70 18433
+ 1045 3346
+ 765 3477
= 18435 18436
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
+ 3334 3346
+ 3308 3477
= 18444 18445
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
imp 18443 18452
+ 1894 3595
= 18454 18374
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
* 1894 17
+ 18462 3595
+ 868 3596
= 18463 18464
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18461 18471
all 18472
+ 161 4282
+ 868 18402
= 18474 18475
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
imp 18410 18482
all 18483
all 18484
spec 1455 142 1749
spec 18485 127 18486
spec 18473 17 18487
spec 18453 5 18488
mp 1349 18489 1749
mp 18345 18434 18490
+ 142 3346
+ 127 3477
= 18492 18493
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
+ 1064 3346
+ 1069 3477
= 18501 18502
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 18500 18509
+ 765 3595
= 18511 18374
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
all 18516
imp 18517 89
+ 1059 3595
+ 1069 3596
= 18519 18520
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 18518 18527
all 18528
+ 1064 4282
+ 1069 18402
= 18530 18531
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18410 18538
all 18539
all 18540
spec 1469 142 1749
spec 18541 5 18542
spec 18529 1 18543
spec 18510 17 18544
mp 1358 18545 1749
mp 18337 18491 18546
intro 18547
intro 18548
gen 18549
gen 18550
gen 18551
gen 18552
gen 18553
mp 1487 18329 18554
intro 18555
+ 6007 1339
+ 5928 1341
= 18557 18558
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
+ 10815 3346
+ 10814 3477
= 18566 18567
imp 18568 89
all 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
+ 6007 3171
= 18575 18558
imp 18576 89
all 18577
imp 18578 89
spec 18572 69 1749
+ 1064 3011
* 765 70
+ 1069 18582
= 18581 18583
spec 18577 70 1749
= 18575 1
* 17 767
+ 765 3334
* 127 18588
= 18589 1
* 17 769
+ 142 1339
* 127 18592
= 18593 1
* 1 1059
+ 18595 1069
* 1045 163
+ 5928 18597
= 1 18598
= 18598 1
+ 1069 18595
+ 1 5928
= 6366 18602
spec 15 1069 1749
spec 18603 18595 18604
= 18598 6366
= 18597 1
* 765 5496
* 1045 5821
= 18609 1
* 1 3308
* 5 3310
= 18612 59
refl 18611
law 18614
subst 18613 3308 1059 3316 18615
* 10486 17
* 16231 1
* 5 1341
= 18618 18619
spec 85 765 15408
spec 18620 17 18621
* 768 17
* 1339 127
= 18624 3336
spec 3314 1 3315
refl 18623
law 18627
subst 18625 768 10486 18626 18628
= 1 18624
spec 3350 1 3351
spec 16623 17 18631
subst 18630 18623 18608 18632 18628
subst 18610 18623 18617 18629 18633
subst 18610 18617 18611 18622 18634
subst 18610 18611 18595 18616 18635
= 18597 1341
spec 3359 1 3360
refl 18582
law 18639
subst 18637 70 5496 18638 18640
subst 18607 18608 18595 18636 18641
refl 18583
law 18643
subst 18606 18582 18595 18642 18644
subst 18600 18601 18596 18605 18645
subst 18599 18583 18596 18646 18644
+ 10486 127
* 17 18648
+ 16231 142
* 127 18650
= 18651 1
* 17 10486
+ 18653 1069
* 127 16231
+ 18655 5928
= 18656 18602
= 18655 1
* 5496 765
* 5821 1
* 5 370
= 18660 18661
spec 85 17 15408
spec 18662 765 18663
* 70 765
* 163 1045
= 18666 3313
refl 18665
law 18668
subst 18667 70 5496 18638 18669
= 1 18666
spec 16592 1 16593
spec 3328 765 18672
subst 18671 18665 18653 18673 18669
subst 18658 18665 18659 18670 18674
subst 18658 18659 18595 18664 18675
refl 18654
law 18677
subst 18657 18653 18595 18676 18678
+ 16231 1
* 127 18680
+ 18655 370
= 18681 18682
* 142 8
+ 799 801
= 18684 18685
all 18686
spec 74 17 1749
spec 18687 10486 18688
spec 18683 127 18689
subst 18652 18654 18596 18679 18690
= 18593 370
= 18592 1
+ 127 10486
spec 6285 10486 6286
= 18592 143
refl 769
law 18697
subst 18696 768 10486 18626 18698
subst 18693 18694 18648 18695 18699
refl 18591
law 18701
subst 18692 769 18648 18700 18702
subst 18594 18649 18596 18691 18703
subst 18594 18596 18583 18647 18704
= 18589 370
refl 18587
law 18707
subst 18706 767 769 1749 18708
subst 18590 18591 18583 18705 18709
+ 3208 1064
= 1 18589
+ 3320 142
* 17 18713
+ 3322 765
* 127 18715
= 18716 1
* 17 3320
+ 18718 1064
* 127 3322
+ 18720 6007
+ 1 6007
= 18721 18722
= 18720 1
* 3304 765
* 17 370
= 6083 18726
spec 3329 17 3330
spec 18727 765 18728
* 69 765
* 868 1045
= 18731 3313
refl 18730
law 18733
subst 18732 69 3304 3361 18734
= 1 18731
* 127 70
= 1023 18737
spec 16592 5 16593
spec 18738 765 18739
subst 18736 18730 18718 18740 18734
subst 18724 18730 18725 18735 18741
subst 18724 18725 3208 18729 18742
refl 18719
law 18744
subst 18723 18718 3208 18743 18745
+ 3322 1
* 127 18747
+ 18720 370
= 18748 18749
spec 18687 3320 18688
spec 18750 142 18751
subst 18717 18719 18711 18746 18752
= 18588 1
+ 142 3320
spec 15558 3320 15559
= 18588 3999
refl 767
law 18758
subst 18757 766 3320 3338 18759
subst 18754 18755 18713 18756 18760
subst 18706 767 18713 18761 18708
subst 18590 18714 18711 18753 18762
subst 18712 18587 18711 18763 18708
+ 1064 3208
= 6422 18722
spec 15 1064 1749
spec 18766 3208 18767
= 18575 6422
refl 18581
law 18770
subst 18769 3011 3208 3365 18771
subst 18586 18765 18711 18768 18772
subst 18586 18711 18587 18764 18773
subst 18586 18587 18583 18710 18774
mp 18584 18585 18775
intro 18776
mp 18579 18580 18777
intro 18778
mp 18574 1749 18779
intro 18780
gen 18781
mp 772 1749 18782
intro 18783
dne 18784
mp 18565 1749 18785
intro 18786
gen 18787
mp 775 1749 18788
intro 18789
dne 18790
intro 18791
gen 18792
gen 18793
gen 18794
gen 18795
mp 1470 18556 18796
intro 18797
+ 1471 3171
= 18799 18338
imp 18800 89
all 18801
imp 18802 89
spec 18352 69 1749
+ 161 3011
+ 868 18582
= 18805 18806
spec 18801 70 1749
= 18799 1
* 767 17
* 18588 127
= 18811 1
* 769 17
* 18592 127
= 18814 1
+ 920 18597
= 1 18816
= 18816 1
+ 1 18597
= 18816 18819
refl 18806
law 18821
subst 18820 868 1069 17342 18822
subst 18818 18583 18601 18645 18823
subst 18818 18601 18596 18605 18824
subst 18817 18806 18596 18825 18822
* 18648 17
* 18650 127
= 18828 1
+ 18617 868
* 16231 127
+ 18831 920
= 18832 1
+ 18595 868
* 5 3216
+ 18835 920
+ 18835 1
= 18836 18837
refl 18834
law 18839
subst 18838 868 1069 17342 18840
+ 1 920
= 18832 18842
= 18831 1
subst 18844 18611 18595 18616 18622
refl 18830
law 18846
subst 18843 18617 18595 18845 18847
subst 18833 18834 18596 18841 18848
* 18650 1
+ 18618 801
= 18850 18851
+ 16560 5
* 18853 1
+ 16575 59
= 18854 18855
all 18856
spec 80 10486 1749
spec 18857 127 18858
spec 18852 17 18859
subst 18829 18830 18596 18849 18860
= 18814 3336
refl 18813
law 18863
subst 18862 769 18648 18700 18864
subst 18815 18827 18596 18861 18865
subst 18815 18596 18806 18826 18866
= 18811 3336
refl 18810
law 18869
subst 18868 767 769 1749 18870
subst 18812 18813 18806 18867 18871
= 1 18811
* 18713 17
* 18715 127
= 18875 1
+ 3321 161
* 3322 127
+ 18878 1471
= 18879 1
+ 3208 161
+ 3217 1471
= 18882 3229
refl 18881
law 18884
subst 18883 161 1064 16602 18885
+ 1 1471
= 18879 18887
= 18878 1
subst 18889 3309 3208 3319 3332
refl 18877
law 18891
subst 18888 3321 3208 18890 18892
subst 18880 18881 18711 18886 18893
* 18715 1
+ 3323 768
= 18895 18896
* 127 1894
+ 18898 5
* 18899 1
* 18898 1
+ 18901 59
= 18900 18902
all 18903
spec 80 3320 1749
spec 18904 142 18905
spec 18897 17 18906
subst 18876 18877 18711 18894 18907
subst 18868 767 18713 18761 18870
subst 18812 18874 18711 18908 18909
subst 18873 18810 18711 18910 18870
+ 1 3171
= 18799 18912
refl 18805
law 18914
subst 18913 161 1064 16602 18915
subst 18809 18581 18765 18772 18916
subst 18809 18765 18711 18768 18917
subst 18809 18711 18810 18911 18918
subst 18809 18810 18806 18872 18919
mp 18807 18808 18920
intro 18921
mp 18803 18804 18922
intro 18923
mp 18354 1749 18924
intro 18925
gen 18926
mp 772 1749 18927
intro 18928
dne 18929
mp 18345 1749 18930
intro 18931
gen 18932
mp 775 1749 18933
intro 18934
dne 18935
intro 18936
gen 18937
gen 18938
gen 18939
gen 18940
mp 1456 18798 18941
intro 18942
imp 1436 89
imp 1432 18944
imp 313 18945
all 18946
imp 2620 527
imp 313 18948
all 18949
imp 2620 585
all 18951
imp 18950 18952
spec 589 273 1749
spec 18953 266 18954
mp 1436 5158 1749
mp 304 1749 18956
intro 18957
mp 527 18958 5194
intro 18959
dne 18960
mp 304 5003 18961
intro 18962
mp 1432 5058 1749
mp 543 1749 18964
intro 18965
mp 544 18966 5104
intro 18967
dne 18968
mp 543 18963 18969
intro 18970
intro 18971
intro 18972
gen 18973
mp 18947 18955 18974
intro 18975
gen 18976
gen 18977
mp 1442 18943 18978
intro 18979
imp 338 456
+ 1376 1278
= 18982 1315
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
spec 1323 17 1749
+ 17 1278
= 18991 1315
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
+ 5651 1278
+ 17 1280
= 18999 19000
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
+ 2122 1278
= 19008 1281
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
+ 2167 1278
= 19016 1281
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
all 19021
imp 19022 89
+ 2405 1278
= 19024 1281
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
all 19029
imp 19030 89
= 19016 19000
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
+ 51 17
+ 19039 1280
= 18999 19040
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
imp 19038 19047
imp 19031 19048
+ 2457 1278
= 19050 1281
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
+ 127 1278
= 19058 19000
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
+ 17971 1278
= 19066 19040
imp 19067 89
all 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
imp 19065 19073
imp 19057 19074
all 19075
+ 2500 1278
+ 142 1280
= 19077 19078
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
+ 2500 127
+ 19086 1278
+ 148 1280
= 19087 19088
imp 19089 89
all 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19065 19095
imp 19085 19096
all 19097
all 19098
+ 765 1278
= 19100 19078
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
+ 1359 1278
= 19108 19088
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 19065 19115
imp 19107 19116
all 19117
all 19118
all 19119
spec 1374 1277 1749
spec 19120 1376 19121
spec 19099 51 19122
spec 19076 1377 19123
spec 19049 51 19124
spec 1289 142 1749
mp 2117 19126 1749
mp 19023 19125 19127
spec 1289 127 1749
mp 2272 19129 1749
mp 19015 19128 19130
subst 19007 3062 295 4949 19131
subst 18998 1378 285 1749 19132
mp 18989 18990 19133
intro 19134
mp 2272 19135 2338
intro 19136
mp 2117 19137 2235
intro 19138
dne 19139
intro 19140
mp 305 19141 3923
mp 1419 1749 19142
intro 19143
mp 206 2246 1749
intro 19145
intro 19146
mp 1419 1749 19147
intro 19148
mp 207 19144 19149
intro 19150
dne 19151
intro 19152
mp 456 19153 1932
mp 1419 1749 19154
intro 19155
mp 305 2352 3923
intro 19157
mp 1415 1749 19158
intro 19159
dne 19160
intro 19161
mp 1419 1749 19162
intro 19163
= 51 295
spec 4986 295 4987
mp 563 19166 18057
= 1263 142
imp 19168 89
all 19169
imp 19170 89
= 1263 765
imp 19172 89
all 19173
imp 19174 89
spec 1381 295 1749
= 1263 1045
imp 19177 89
all 19178
imp 19179 89
imp 1262 2149
imp 19181 89
spec 19178 1 1749
subst 4908 1293 4870 4906 4904
subst 4872 4870 1293 19184 4896
subst 4872 1293 765 1749 19185
mp 19172 19183 19186
intro 19187
intro 19188
mp 2148 4913 1749
intro 19190
mp 19182 19189 19191
mp 19180 1749 19192
intro 19193
gen 19194
mp 2150 1749 19195
intro 19196
dne 19197
intro 19198
mp 2151 1749 1749
intro 19200
intro 19201
mp 2153 1749 19202
intro 19203
dne 19204
mp 2151 19199 19205
intro 19206
mp 2153 1749 4933
intro 19208
dne 19209
mp 1262 19207 19210
intro 19211
mp 2155 1749 1749
intro 19213
intro 19214
mp 2157 1749 19215
intro 19216
dne 19217
mp 1262 19218 4951
mp 2154 19212 19219
mp 19175 19176 19220
imp 1262 1534
imp 19222 89
spec 19173 1 1749
subst 4872 1293 142 1749 19185
mp 19168 19224 19225
intro 19226
intro 19227
mp 1533 4913 1749
intro 19229
mp 19223 19228 19230
mp 19175 1749 19231
intro 19232
gen 19233
mp 1535 1749 19234
intro 19235
dne 19236
intro 19237
mp 1536 1749 1749
intro 19239
intro 19240
mp 1538 1749 19241
intro 19242
dne 19243
mp 1536 19238 19244
intro 19245
mp 1538 1749 4933
intro 19247
dne 19248
mp 1262 19246 19249
intro 19250
mp 1540 1749 1749
intro 19252
intro 19253
mp 1542 1749 19254
intro 19255
dne 19256
mp 1262 19257 4951
mp 1539 19251 19258
mp 19171 19221 19259
subst 568 295 51 19260 4948
mp 19165 19167 19261
intro 19262
mp 1543 19263 2219
intro 19264
mp 2158 19265 2341
intro 19266
dne 19267
mp 1419 1749 19268
intro 19269
mp 207 19164 19270
intro 19271
dne 19272
mp 1419 1749 19273
intro 19274
mp 338 19156 19275
intro 19276
dne 19277
intro 19278
imp 1388 1404
imp 19280 89
spec 1186 5 1749
mp 1388 19282 1749
intro 19283
mp 1403 18190 1749
intro 19285
mp 19281 19284 19286
mp 18981 1749 19287
intro 19288
gen 19289
mp 1405 1749 19290
intro 19291
dne 19292
intro 19293
mp 1406 1749 1749
intro 19295
intro 19296
mp 1408 1749 19297
intro 19298
dne 19299
mp 1406 19294 19300
intro 19301
mp 1408 1749 18041
intro 19303
dne 19304
mp 1184 19302 19305
intro 19306
mp 1410 1749 1749
intro 19308
intro 19309
mp 1412 1749 19310
intro 19311
dne 19312
mp 1262 19313 4951
mp 1409 19307 19314
mp 1185 19279 19315
intro 19316
imp 284 2447
imp 2418 1391
imp 19319 89
spec 1186 17 1749
mp 2418 19321 1749
intro 19322
mp 2418 1749 1749
mp 1390 19324 1749
intro 19325
mp 19320 19323 19326
mp 19318 1749 19327
intro 19328
gen 19329
mp 1392 1749 19330
intro 19331
dne 19332
intro 19333
mp 1393 1749 1749
intro 19335
intro 19336
mp 1395 1749 19337
intro 19338
dne 19339
mp 1393 19334 19340
intro 19341
mp 1395 1749 18192
intro 19343
dne 19344
mp 1388 19342 19345
intro 19346
mp 1397 1749 1749
intro 19348
intro 19349
mp 1399 1749 19350
intro 19351
dne 19352
mp 1262 19353 4951
mp 1396 19347 19354
mp 18981 19317 19355
intro 19356
intro 19357
intro 19358
intro 19359
gen 19360
gen 19361
gen 19362
gen 19363
gen 19364
mp 1428 18980 19365
intro 19366
+ 5723 1339
= 19368 1361
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
+ 5723 1341
= 1360 19376
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
+ 11735 3346
+ 5744 3477
= 19384 19385
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
+ 5744 3346
= 19393 18356
imp 19394 89
all 19395
imp 19396 89
imp 19397 89
all 19398
imp 19399 89
= 19384 18356
imp 19401 89
all 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 19400 19407
imp 19392 19408
+ 1894 765
+ 19410 3595
= 19411 18374
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
= 19411 18383
imp 19419 89
all 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
imp 18390 19425
imp 19418 19426
all 19427
spec 18430 150 18431
spec 19428 18 19429
spec 19409 25 19430
+ 1045 17
+ 19432 3346
+ 765 17
+ 19434 3477
= 19433 19435
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 18443 19442
+ 15530 3595
+ 1209 3596
= 19444 19445
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
all 19450
imp 19451 89
imp 18461 19452
all 19453
+ 148 4282
+ 1209 18402
= 19455 19456
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
imp 18410 19463
all 19464
all 19465
spec 1337 142 1749
spec 19466 127 19467
spec 19454 17 19468
spec 19443 5 19469
mp 1349 19470 1749
mp 19383 19431 19471
+ 1188 3346
+ 1190 3477
= 19473 19474
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 18500 19481
+ 17 765
+ 19483 3595
+ 1190 3596
= 19484 19485
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 18518 19492
all 19493
+ 1188 4282
+ 1190 18402
= 19495 19496
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 18410 19503
all 19504
all 19505
spec 1207 142 1749
spec 19506 5 19507
spec 19494 1 19508
spec 19482 17 19509
mp 1358 19510 1749
mp 19375 19472 19511
intro 19512
intro 19513
gen 19514
gen 19515
gen 19516
gen 19517
gen 19518
mp 1375 19367 19519
intro 19520
+ 1359 3334
= 19522 19376
imp 19523 89
all 19524
imp 19525 89
spec 19390 5 1749
spec 19524 1 1749
= 19522 1
+ 767 17
+ 18588 127
= 19531 1
+ 769 17
+ 18592 127
= 19534 1
+ 10486 1190
= 1 19368
= 19368 1
+ 1190 10486
+ 6203 16231
= 19540 1
+ 17 18648
+ 127 18680
+ 16231 128
= 19543 19544
spec 6275 10486 6276
spec 19545 127 19546
+ 17 18694
+ 142 16231
+ 127 19549
= 19550 128
refl 19548
law 19552
subst 19551 18694 18648 18695 19553
spec 6293 10486 6298
subst 19541 19548 19542 19554 19555
subst 19541 19542 19536 19547 19556
+ 6203 1339
= 19558 6291
refl 1191
law 19560
subst 19559 768 10486 18626 19561
+ 1 1339
= 19368 19563
refl 1326
law 19565
subst 19564 1209 1190 6304 19566
subst 19538 1191 19539 19562 19567
subst 19538 19539 19536 19557 19568
subst 19537 1326 19536 19569 19566
+ 18648 17
+ 18650 127
= 19572 1
+ 10486 1209
+ 16231 5723
= 19575 18680
refl 19574
law 19577
subst 19576 1209 1190 6304 19578
+ 18650 1
+ 16231 143
= 19580 19581
+ 18853 1
+ 16560 8
= 19583 19584
all 19585
spec 23 10486 1749
spec 19586 127 19587
spec 19582 17 19588
subst 19573 19574 19536 19579 19589
= 19534 15627
refl 19533
law 19592
subst 19591 769 18648 18700 19593
subst 19535 19571 19536 19590 19594
subst 19535 19536 1326 19570 19595
= 19531 15627
refl 19530
law 19598
subst 19597 767 769 1749 19599
subst 19532 19533 1326 19596 19600
+ 3320 1188
= 1 19531
+ 18713 17
+ 18715 127
= 19605 1
+ 3320 148
+ 3322 1359
= 19608 18747
refl 19607
law 19610
subst 19609 148 1188 15589 19611
+ 18715 1
+ 3322 3999
= 19613 19614
+ 18899 1
+ 18898 8
= 19616 19617
all 19618
spec 23 3320 1749
spec 19619 142 19620
spec 19615 17 19621
subst 19606 19607 19602 19612 19622
subst 19597 767 18713 18761 19599
subst 19532 19604 19602 19623 19624
subst 19603 19530 19602 19625 19599
+ 1188 3320
+ 14264 3322
= 19628 1
+ 17 18713
+ 127 18747
+ 3322 128
= 19631 19632
spec 6275 3320 6276
spec 19633 142 19634
+ 17 18755
+ 765 3322
+ 127 19637
= 19638 128
refl 19636
law 19640
subst 19639 18755 18713 18756 19641
spec 15668 3320 15669
subst 19629 19636 19630 19642 19643
subst 19629 19630 19602 19635 19644
+ 14264 3334
= 19646 15667
refl 1189
law 19648
subst 19647 766 3320 3338 19649
+ 1 3334
= 19522 19651
refl 1325
law 19653
subst 19652 148 1188 15589 19654
subst 19529 1189 19627 19650 19655
subst 19529 19627 19602 19645 19656
subst 19529 19602 19530 19626 19657
subst 19529 19530 1326 19601 19658
mp 1327 19528 19659
intro 19660
mp 19526 19527 19661
intro 19662
mp 19392 1749 19663
intro 19664
gen 19665
mp 772 1749 19666
intro 19667
dne 19668
mp 19383 1749 19669
intro 19670
gen 19671
mp 775 1749 19672
intro 19673
dne 19674
intro 19675
gen 19676
gen 19677
gen 19678
gen 19679
mp 1338 19521 19680
intro 19681
+ 1500 1
= 19683 17
imp 19684 89
imp 1184 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
all 19691
spec 670 1 1749
spec 669 295 19693
mp 1262 19694 4951
+ 1276 1
= 19696 1277
imp 19697 89
all 19698
imp 19699 89
= 296 1277
imp 19701 89
all 19702
imp 19703 89
+ 51 1278
= 19705 1315
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
all 19710
imp 19711 89
= 19705 19000
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
= 7 1277
imp 19720 89
all 19721
imp 19722 89
imp 19723 1257
imp 19704 19724
imp 19719 19725
= 184 1277
imp 19727 89
all 19728
imp 19729 89
imp 19723 119
imp 19730 19731
imp 19065 19732
all 19733
spec 1254 1277 1749
spec 19734 51 19735
spec 19726 295 19736
+ 1376 1280
= 19705 19738
imp 19739 89
all 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
+ 2122 1280
= 19705 19746
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
all 19751
imp 19752 89
= 19008 19000
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
imp 19760 19719
imp 19753 19761
+ 127 1280
= 19705 19763
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
all 19768
imp 19769 89
imp 19065 19719
imp 19770 19771
all 19772
+ 142 1278
= 19774 19763
imp 19775 89
all 19776
imp 19777 89
imp 19778 89
all 19779
imp 19780 89
= 19774 19000
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 19065 19788
imp 19781 19789
all 19790
all 19791
spec 797 1277 1749
spec 19792 51 19793
spec 19773 285 19794
spec 19762 295 19795
= 18982 1281
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
= 18991 19746
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
all 19808
imp 19809 89
imp 19760 19810
= 18991 19763
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19065 19818
all 19819
spec 821 1277 1749
spec 19820 285 19821
spec 19811 51 19822
spec 1289 17 1749
mp 1556 19824 1749
mp 19803 19823 19825
mp 19745 19796 19826
mp 18989 19827 1749
mp 19712 19737 19828
+ 295 295
= 19830 1277
spec 19702 295 1749
= 19830 1
+ 3062 3062
spec 3074 3062 3081
+ 3062 295
= 19836 3072
refl 19836
law 19838
subst 19837 295 3062 3142 19839
+ 1 295
= 19830 19841
refl 19830
law 19843
subst 19842 295 3062 3142 19844
subst 19833 19836 19834 19840 19845
subst 19833 19834 3064 19835 19846
subst 19833 3064 1277 3153 19847
mp 19831 19832 19848
intro 19849
mp 19704 19829 19850
+ 1276 51
= 19852 1277
spec 19698 51 1749
= 19852 1
= 19852 6302
refl 19852
law 19857
subst 19856 1276 3063 3147 19858
subst 19855 3067 3064 3091 19859
subst 19855 3064 1277 3153 19860
mp 19853 19854 19861
intro 19862
mp 19700 19851 19863
mp 19165 19167 19864
intro 19865
+ 5359 1
= 19867 127
imp 19868 89
imp 1184 19869
imp 19870 89
imp 19871 1413
= 19683 142
imp 19873 89
imp 1184 19874
imp 19875 89
imp 19876 2218
all 19877
= 658 765
imp 19879 89
imp 657 19880
imp 19881 89
imp 283 2222
= 678 1045
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
imp 657 19888
imp 19889 89
imp 677 19890
imp 19891 89
imp 19883 19892
imp 19893 89
imp 19882 19894
all 19895
all 19896
spec 693 17 1749
spec 19897 295 19898
spec 19878 5 19899
spec 19872 1 19900
mp 19687 19901 1749
subst 1413 1 51 1749 19902
mp 1556 19866 19903
intro 19904
mp 1184 18310 1749
mp 207 19906 1749
mp 305 19905 19907
mp 89 1749 19908
intro 19909
= 0 295
spec 3055 295 3056
mp 1262 19912 4951
+ 0 1278
= 19914 1315
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
= 19914 19000
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
imp 19723 1291
imp 3053 19929
imp 19928 19930
spec 19734 0 19735
spec 19931 295 19932
= 19914 19738
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
all 19938
imp 19939 89
= 19914 19746
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 19760 19928
imp 19947 19948
= 19914 19763
imp 19950 89
all 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
imp 19065 19928
imp 19956 19957
all 19958
spec 19792 0 19793
spec 19959 285 19960
spec 19949 295 19961
= 18982 1305
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
spec 19811 0 19822
spec 1313 17 1749
mp 1633 19971 1749
mp 19969 19970 19972
mp 19940 19962 19973
mp 18989 19974 1749
mp 19921 19933 19975
mp 3053 19976 3160
mp 19700 19977 19863
mp 19911 19913 19978
intro 19979
subst 1413 1 0 1749 19902
mp 1633 19980 19981
mp 89 1749 19982
intro 19983
mp 207 19910 19984
intro 19985
dne 19986
intro 19987
mp 19684 1749 1749
intro 19989
intro 19990
mp 19686 1749 19991
intro 19992
dne 19993
mp 19684 19988 19994
intro 19995
mp 19686 1749 18041
intro 19997
dne 19998
mp 1184 19996 19999
intro 20000
mp 19687 20001 1749
mp 89 1749 20002
intro 20003
gen 20004
mp 19689 1749 20005
intro 20006
dne 20007
mp 89 1749 20008
intro 20009
gen 20010
mp 19692 19695 20011
intro 20012
dne 20013
intro 20014
gen 20015
mp 1324 19682 20016
intro 20017
+ 1377 1278
= 20019 1305
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 1262 1295
imp 20027 89
* 1277 0
+ 285 20029
= 20030 1305
imp 20031 89
all 20032
imp 20033 89
spec 20024 0 1749
+ 273 20029
* 1277 266
+ 0 20037
= 20036 20038
spec 20032 266 1749
= 20030 1
* 1293 1293
* 4868 4868
= 20043 1
+ 266 266
+ 266 20045
+ 266 20046
* 1277 273
+ 0 20048
= 1 20049
= 20049 1
+ 0 20047
spec 3 20047 1749
= 20049 2
= 20048 1
* 3064 266
* 3064 273
= 20057 1
* 51 266
* 3063 266
+ 20059 20060
* 3063 273
+ 9098 20062
= 20063 1
+ 266 20060
+ 273 20062
= 20066 412
= 20062 1
* 3062 266
+ 20059 20069
* 3062 273
+ 9098 20071
= 20072 1
+ 266 20069
+ 273 20071
= 20075 412
= 20071 1
+ 20059 20059
+ 9098 9098
= 20079 1
+ 266 20059
+ 273 9098
= 20082 412
spec 56 266 1749
refl 20081
law 20085
subst 20083 20059 266 20084 20086
+ 1 9098
= 20079 20088
refl 20078
law 20090
subst 20089 20059 266 20084 20091
subst 20080 20081 20045 20087 20092
spec 3438 266 3444
subst 20077 20078 20045 20093 20094
refl 20074
law 20096
subst 20076 20069 20045 20095 20097
+ 1 20071
= 20072 20099
refl 20070
law 20101
subst 20100 20059 266 20084 20102
subst 20073 20074 20046 20098 20103
spec 6699 266 6700
subst 20068 20070 20046 20104 20105
refl 20065
law 20107
subst 20067 20060 20046 20106 20108
+ 1 20062
= 20063 20110
refl 20061
law 20112
subst 20111 20059 266 20084 20113
subst 20064 20065 20047 20109 20114
spec 6715 266 6716
subst 20058 20061 20047 20115 20116
= 20048 15380
refl 20037
law 20119
subst 20118 1277 3064 3152 20120
subst 20055 20056 20047 20117 20121
refl 20038
law 20123
subst 20054 20037 20047 20122 20124
subst 20051 20052 20047 20053 20125
subst 20050 20038 20047 20126 20124
* 4870 4870
* 5475 5475
= 20129 1
+ 20045 20045
+ 273 273
+ 20132 1
+ 273 412
= 20133 20134
+ 285 5
+ 20136 1
+ 285 8
= 20137 20138
all 20139
spec 23 266 1749
spec 20140 266 20141
spec 20135 20045 20142
* 1 4870
+ 20144 20144
* 5 5475
+ 20146 20146
= 20147 1
+ 20045 20144
+ 20132 20146
= 20150 20133
* 5 8
+ 273 59
= 20152 20153
spec 73 1 5457
spec 20154 1 20155
refl 20149
law 20157
subst 20151 20144 20045 20156 20158
+ 1 20146
= 20147 20160
refl 20145
law 20162
subst 20161 20144 20045 20156 20163
subst 20148 20149 20131 20159 20164
* 5475 1
+ 59 59
= 20166 20167
spec 80 1 1749
spec 79 1 20169
spec 20168 4870 20170
subst 20130 20145 20131 20165 20171
subst 20130 20131 20047 20143 20172
* 4870 1293
* 5475 4868
= 20175 20166
refl 20174
law 20177
subst 20176 1293 4870 4906 20178
* 1 4868
= 20043 20180
refl 20042
law 20182
subst 20181 1293 4870 4906 20183
subst 20044 20174 20128 20179 20184
subst 20044 20128 20047 20173 20185
subst 20044 20047 20038 20127 20186
+ 266 20029
= 20188 20043
subst 4908 1293 5 1749 4904
subst 548 5 1293 20190 4350
+ 20043 20029
= 20192 1
= 1 20043
subst 20194 20042 20047 20186 20183
+ 20047 0
add0 20047
law 20197
+ 20047 20029
+ 273 20132
+ 273 20200
+ 20201 20029
+ 20201 1
= 20202 20203
= 20029 1
* 3064 0
mul0 3064
law 20207
* 1 0
= 20029 20209
refl 20029
law 20211
subst 20210 1277 3064 3152 20212
subst 20205 20206 0 20208 20213
refl 20199
law 20215
subst 20204 20029 0 20214 20216
+ 1 20029
= 20192 20218
+ 20042 20029
refl 20220
law 20221
subst 20219 20042 20047 20186 20222
subst 20193 20199 20196 20217 20223
subst 20193 20196 20047 20198 20224
subst 20193 20047 20042 20195 20225
subst 20189 1293 5 20191 20226
subst 20041 20042 20038 20187 20227
mp 20039 20040 20228
intro 20229
mp 20034 20035 20230
intro 20231
intro 20232
mp 1294 4913 1749
intro 20234
mp 20028 20233 20235
mp 20026 1749 20236
intro 20237
gen 20238
mp 1296 1749 20239
intro 20240
dne 20241
intro 20242
mp 1297 1749 1749
intro 20244
intro 20245
mp 1299 1749 20246
intro 20247
dne 20248
mp 1297 20243 20249
intro 20250
mp 1299 1749 4933
intro 20252
dne 20253
mp 1262 20251 20254
intro 20255
mp 1301 1749 1749
intro 20257
intro 20258
mp 1303 1749 20259
intro 20260
dne 20261
mp 1262 20262 4951
mp 1300 20256 20263
intro 20264
gen 20265
mp 1314 20018 20266
intro 20267
= 20019 1281
imp 20269 89
all 20270
imp 20271 89
imp 20272 89
all 20273
imp 20274 89
imp 563 1266
imp 20276 89
= 20030 1281
imp 20278 89
all 20279
imp 20280 89
spec 20273 0 1749
+ 266 1
* 1277 20283
+ 51 20284
= 20036 20285
spec 20279 20283 1749
* 5367 5367
= 20288 1
+ 1 20047
+ 1 20290
+ 1 20291
+ 1 20292
+ 51 20293
+ 273 5
* 1277 20295
+ 51 20296
= 1 20297
= 20297 249
= 20296 1
+ 1 266
* 3064 20301
+ 5 273
* 3064 20303
= 20304 1
+ 1 20046
+ 1 20306
+ 1 20307
+ 20301 20308
+ 5 20200
+ 5 20310
+ 5 20311
+ 20303 20312
= 20313 1
+ 266 20308
+ 1 20315
+ 273 20312
+ 5 20317
= 20318 8
= 20317 1
+ 266 20307
+ 1 20321
+ 273 20311
+ 5 20323
= 20324 8
= 20323 1
+ 266 20306
+ 1 20327
+ 273 20310
+ 5 20329
= 20330 8
+ 273 8
+ 5 412
= 20332 20333
+ 5 504
= 20138 20335
all 20336
spec 34 266 1749
spec 20337 1 20338
spec 20334 20046 20339
refl 20328
law 20341
subst 20331 20327 20290 20340 20342
spec 20334 20306 20339
subst 20326 20328 20291 20343 20344
refl 20322
law 20346
subst 20325 20321 20291 20345 20347
spec 20334 20307 20339
subst 20320 20322 20292 20348 20349
refl 20316
law 20351
subst 20319 20315 20292 20350 20352
+ 20303 1
= 20354 20333
spec 23 1 1749
spec 22 266 20356
spec 20355 20308 20357
subst 20314 20316 20293 20353 20358
* 51 20301
* 3063 20301
+ 20360 20361
* 51 20303
* 3063 20303
+ 20363 20364
= 20365 1
+ 20301 20361
+ 20303 20364
= 20368 20354
= 20364 1
+ 1 20045
+ 1 20371
+ 20301 20372
+ 5 20132
+ 5 20374
+ 20303 20375
= 20376 1
+ 266 20372
+ 1 20378
+ 273 20375
+ 5 20380
= 20381 8
= 20380 1
+ 266 20371
+ 1 20384
+ 273 20374
+ 5 20386
= 20387 8
spec 20334 20045 20339
refl 20385
law 20390
subst 20388 20384 20306 20389 20391
spec 20334 20371 20339
subst 20383 20385 20307 20392 20393
refl 20379
law 20395
subst 20382 20378 20307 20394 20396
spec 20355 20372 20357
subst 20377 20379 20308 20397 20398
* 3062 20301
+ 20360 20400
* 3062 20303
+ 20363 20402
= 20403 1
+ 20301 20400
+ 20303 20402
= 20406 20354
= 20402 1
+ 20301 20301
+ 20303 20303
= 20410 1
+ 266 20301
+ 1 20412
+ 273 20303
+ 5 20414
= 20415 8
spec 20334 266 20339
refl 20413
law 20418
subst 20416 20412 20371 20417 20419
spec 20355 20301 20357
subst 20411 20413 20372 20420 20421
+ 20360 20360
+ 20363 20363
= 20424 1
+ 20301 20360
+ 20303 20363
= 20427 20354
= 20363 1
+ 55 20059
+ 3419 9098
= 20431 1
+ 1 20059
+ 5 9098
= 20434 8
refl 20433
law 20436
subst 20435 20059 266 20084 20437
= 20431 20088
refl 20430
law 20440
subst 20439 55 1 4880 20441
subst 20432 20433 20301 20438 20442
spec 3422 1 3423
spec 3421 266 20444
subst 20429 20430 20301 20443 20445
refl 20426
law 20447
subst 20428 20360 20301 20446 20448
+ 1 20363
= 20424 20450
refl 20423
law 20452
subst 20451 20360 20301 20446 20453
subst 20425 20426 20409 20449 20454
spec 3438 20301 3444
subst 20408 20423 20409 20455 20456
subst 20408 20409 20372 20422 20457
refl 20405
law 20459
subst 20407 20400 20372 20458 20460
+ 1 20402
= 20403 20462
refl 20401
law 20464
subst 20463 20360 20301 20446 20465
subst 20404 20405 20373 20461 20466
spec 6699 20301 6700
subst 20370 20401 20373 20467 20468
subst 20370 20373 20308 20399 20469
refl 20367
law 20471
subst 20369 20361 20308 20470 20472
+ 1 20364
= 20365 20474
refl 20362
law 20476
subst 20475 20360 20301 20446 20477
subst 20366 20367 20309 20473 20478
spec 6715 20301 6716
subst 20305 20362 20309 20479 20480
subst 20305 20309 20293 20359 20481
* 3064 20283
* 3064 20295
= 20484 6713
+ 1 273
= 412 20486
spec 15 266 1749
spec 20487 1 20488
refl 20483
law 20490
subst 20485 20283 20301 20489 20491
* 1 20295
= 20296 20493
refl 20284
law 20495
subst 20494 1277 3064 3152 20496
subst 20300 20483 20302 20492 20497
subst 20300 20302 20293 20482 20498
refl 20285
law 20500
subst 20299 20284 20293 20499 20501
subst 20298 20285 20294 20502 20501
+ 51 4870
* 20504 20504
+ 51 5475
* 20506 20506
= 20507 1
+ 20504 20291
+ 5 20201
+ 5 20510
+ 20506 20511
= 20512 1
+ 4870 20291
+ 51 20514
+ 5475 20511
+ 51 20516
= 20517 249
+ 5475 1
+ 5 8
= 20519 20520
spec 22 1 20356
spec 20521 20291 20522
refl 20515
law 20524
subst 20518 20514 20293 20523 20525
+ 20506 1
+ 51 20519
= 20527 20528
spec 3079 4870 3080
spec 20529 20291 20530
subst 20513 20515 20294 20526 20531
* 51 20504
* 4870 20504
+ 20533 20534
* 51 20506
* 5475 20506
+ 20536 20537
= 20538 1
+ 20504 20534
+ 20506 20537
= 20541 20527
= 20537 1
+ 20371 20371
+ 20374 20374
= 20545 1
+ 20045 20371
+ 1 20547
+ 20132 20374
+ 5 20549
= 20550 8
= 20549 1
+ 266 20384
+ 273 20386
= 20554 412
refl 20553
law 20556
subst 20555 20384 20306 20389 20557
spec 20135 20371 20142
subst 20552 20553 20327 20558 20559
subst 20552 20327 20290 20340 20560
refl 20548
law 20562
subst 20551 20547 20290 20561 20563
+ 20374 1
+ 5 20133
= 20565 20566
spec 22 20045 20356
spec 20567 20371 20568
subst 20546 20548 20291 20564 20569
* 1 20504
+ 20571 20571
* 5 20506
+ 20573 20573
= 20574 1
+ 20371 20571
+ 20374 20573
= 20577 20565
= 20573 1
+ 52 20144
+ 5438 20146
= 20581 1
+ 1 20144
+ 5 20146
= 20584 8
refl 20583
law 20586
subst 20585 20144 20045 20156 20587
= 20581 20160
refl 20580
law 20590
subst 20589 52 1 5444 20591
subst 20582 20583 20371 20588 20592
spec 5456 4870 5458
subst 20579 20580 20371 20593 20594
refl 20576
law 20596
subst 20578 20571 20371 20595 20597
+ 1 20573
= 20574 20599
refl 20572
law 20601
subst 20600 20571 20371 20595 20602
subst 20575 20576 20544 20598 20603
spec 20168 20504 20170
subst 20543 20572 20544 20604 20605
subst 20543 20544 20291 20570 20606
refl 20540
law 20608
subst 20542 20534 20291 20607 20609
+ 1 20537
= 20538 20611
= 20536 1
* 51 4870
+ 389 20614
* 51 5475
+ 389 20616
= 20617 1
+ 51 20614
+ 51 20616
= 20620 249
= 20616 1
spec 3421 1 20444
subst 20622 3437 4870 4889 20623
refl 20619
law 20625
subst 20621 20614 4870 20624 20626
+ 1 20616
= 20617 20628
refl 20615
law 20630
subst 20629 389 51 9525 20631
subst 20618 20619 20504 20627 20632
spec 9532 4870 9533
subst 20613 20615 20504 20633 20634
refl 20535
law 20636
subst 20612 20533 20504 20635 20637
subst 20539 20540 20509 20610 20638
* 20506 1
+ 55 20166
= 20640 20641
spec 3442 4870 3443
spec 20642 20504 20643
subst 20508 20535 20509 20639 20644
subst 20508 20509 20294 20532 20645
* 20504 1264
* 20506 5367
= 20648 20640
= 5367 1
+ 4870 51
+ 5475 51
= 20652 1
+ 1 249
+ 5 249
= 20655 3077
spec 34 1 1749
spec 33 51 20657
spec 20656 1 20658
+ 1 6302
+ 5 51
+ 5 20661
= 20662 8
spec 15 1 1749
spec 14 51 20664
refl 20660
law 20666
subst 20663 6302 249 20665 20667
spec 20521 51 20522
subst 20653 20660 20654 20668 20669
subst 20653 20654 20504 20659 20670
= 5367 6302
refl 1264
law 20673
subst 20672 1263 4870 4896 20674
subst 20650 20651 20504 20671 20675
refl 20647
law 20677
subst 20649 1264 20504 20676 20678
* 1 5367
= 20288 20680
refl 10295
law 20682
subst 20681 1264 20504 20676 20683
subst 20289 20647 20505 20679 20684
subst 20289 20505 20294 20646 20685
subst 20289 20294 20285 20503 20686
= 20188 20288
= 1 5367
subst 20689 1264 5 1749 20674
subst 548 5 1264 20690 4350
+ 20288 20029
= 20692 1
= 1 20288
subst 20694 10295 20294 20686 20683
+ 20294 0
add0 20294
law 20697
+ 20294 20029
+ 5 20511
+ 5 20700
+ 51 20701
+ 20702 20029
+ 20702 1
= 20703 20704
refl 20699
law 20706
subst 20705 20029 0 20214 20707
= 20692 20218
+ 10295 20029
refl 20710
law 20711
subst 20709 10295 20294 20686 20712
subst 20693 20699 20696 20708 20713
subst 20693 20696 20294 20698 20714
subst 20693 20294 10295 20695 20715
subst 20688 1264 5 20691 20716
subst 20041 10295 20285 20687 20717
mp 20286 20287 20718
intro 20719
mp 20281 20282 20720
intro 20721
intro 20722
mp 1265 15962 1749
intro 20724
mp 20277 20723 20725
mp 20275 1749 20726
intro 20727
gen 20728
mp 1267 1749 20729
intro 20730
dne 20731
intro 20732
mp 1268 1749 1749
intro 20734
intro 20735
mp 1270 1749 20736
intro 20737
dne 20738
mp 1268 20733 20739
intro 20740
mp 1270 1749 15982
intro 20742
dne 20743
mp 563 20741 20744
intro 20745
mp 1272 1749 1749
intro 20747
intro 20748
mp 1274 1749 20749
intro 20750
dne 20751
mp 1262 20752 4951
mp 1271 20746 20753
intro 20754
gen 20755
mp 1290 20268 20756
intro 20757
+ 5 142
= 513 20759
imp 20760 89
all 20761
imp 20762 89
imp 20763 136
imp 792 20764
+ 5 765
= 184 20766
imp 20767 89
all 20768
imp 20769 89
imp 20770 123
imp 1358 20771
all 20772
spec 1244 17 1749
spec 20773 5 20774
spec 20765 1 20775
mp 809 20776 1749
= 128 1236
imp 20778 89
all 20779
imp 20780 89
imp 16255 1845
imp 5547 20782
= 473 17
imp 20784 89
all 20785
imp 20786 89
= 473 5
imp 20788 89
all 20789
imp 20790 89
imp 123 20791
imp 20787 20792
all 20793
spec 140 6 1749
spec 20794 17 20795
spec 20783 42 20796
mp 1249 20797 1749
= 25 42
spec 20779 1 1749
= 128 15627
spec 15 17 1749
spec 20801 1 20802
mp 20799 20800 20803
intro 20804
mp 20781 20798 20805
mp 1240 20777 20806
mp 123 16103 20807
= 7 1190
imp 20809 89
all 20810
imp 20811 89
= 184 20759
imp 20813 89
all 20814
imp 20815 89
imp 20816 123
imp 785 20817
spec 20773 1 20774
spec 20818 5 20819
+ 17 766
+ 142 768
= 20821 20822
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
all 20827
imp 20828 89
imp 792 20829
+ 17 1339
+ 127 1341
= 20831 20832
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
imp 1358 20839
all 20840
spec 821 17 1749
spec 20841 5 20842
spec 20830 1 20843
mp 809 20844 1749
mp 818 20820 20845
= 128 1190
imp 20847 89
all 20848
imp 20849 89
+ 5 17
spec 16257 20851 16258
mp 657 20852 1749
= 18 20851
spec 20848 5 1749
spec 20801 5 20802
mp 20854 20855 20856
intro 20857
mp 20850 20853 20858
mp 20812 20846 20859
mp 219 20808 20860
intro 20861
intro 20862
intro 20863
gen 20864
gen 20865
gen 20866
mp 1255 20758 20867
intro 20868
= 184 17
imp 20870 89
all 20871
imp 20872 89
spec 196 5 1749
+ 1236 1
= 20875 17
imp 20876 89
all 20877
imp 20878 89
= 513 1188
imp 20880 89
all 20881
imp 20882 89
= 10224 5
imp 20884 89
all 20885
imp 20886 89
imp 20887 1845
imp 20883 20888
spec 20794 42 20795
spec 20889 5 20890
mp 1240 20891 1749
imp 201 20887
imp 785 20893
+ 19483 1
= 20895 5
imp 20896 89
all 20897
imp 20898 89
imp 201 20899
imp 1358 20900
all 20901
spec 1234 17 1749
spec 20902 1 20903
spec 20894 5 20904
mp 818 20905 20845
mp 357 20906 5566
mp 20879 20892 20907
mp 20873 20874 20908
intro 20909
dne 20910
intro 20911
intro 20912
gen 20913
gen 20914
gen 20915
mp 1245 20869 20916
intro 20917
= 25 183
imp 20919 89
all 20920
imp 20921 89
= 128 432
imp 20923 89
all 20924
imp 20925 89
imp 1845 136
imp 20926 20927
= 143 17
imp 20929 89
all 20930
imp 20931 89
imp 123 16255
imp 20932 20933
all 20934
spec 140 5 1749
spec 20935 6 20936
spec 20928 1 20937
spec 117 5 1749
mp 20922 20938 20939
mp 201 20940 1749
= 6291 17
imp 20942 89
all 20943
imp 20944 89
= 174 17
imp 20946 89
all 20947
imp 20948 89
= 6291 150
imp 20950 89
all 20951
imp 20952 89
+ 11187 1
= 20954 148
imp 20955 89
all 20956
imp 20957 89
= 149 5
imp 20959 89
all 20960
imp 20961 89
= 20954 5
imp 20963 89
all 20964
imp 20965 89
imp 20962 20966
imp 20958 20967
= 11273 17
imp 20969 89
all 20970
imp 20971 89
= 11273 5
imp 20973 89
all 20974
imp 20975 89
imp 123 20976
imp 20972 20977
all 20978
spec 140 1190 1749
spec 20979 25 20980
spec 20968 5 20981
= 20954 6238
imp 20983 89
all 20984
imp 20985 89
imp 4003 20986
imp 4021 20987
= 3999 765
imp 20989 89
all 20990
imp 20991 89
+ 19434 1
= 20993 8552
imp 20994 89
all 20995
imp 20996 89
imp 123 20997
imp 20992 20998
all 20999
= 5350 127
imp 21001 89
all 21002
imp 21003 89
+ 19432 1
= 21005 150
imp 21006 89
all 21007
imp 21008 89
imp 123 21009
imp 21004 21010
all 21011
all 21012
spec 159 17 1749
spec 21013 17 21014
spec 21000 127 21015
spec 20988 1 21016
mp 16444 21017 16465
= 801 5
imp 21019 89
all 21020
imp 21021 89
imp 207 4003
imp 17576 21023
spec 352 127 1749
spec 21024 1 21025
+ 148 768
= 767 21027
imp 21028 89
all 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 21034 21022
imp 21022 21034
imp 21036 89
imp 21035 21037
+ 19434 1341
= 1340 21039
imp 21040 89
all 21041
imp 21042 89
imp 21043 89
all 21044
imp 21045 89
imp 21046 17576
imp 17576 21046
imp 21048 89
imp 21047 21049
imp 21050 89
+ 127 3346
+ 1209 3477
= 21052 21053
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
all 21058
imp 21059 89
= 1341 5
imp 21061 89
all 21062
imp 21063 89
imp 21060 21064
imp 21064 21060
imp 21066 89
imp 21065 21067
imp 21068 89
all 21069
spec 1224 127 1749
spec 21070 17 21071
spec 21051 1 21072
mp 21035 1749 1749
intro 21074
intro 21075
mp 21038 21073 21076
intro 21077
dne 21078
= 1340 1351
imp 21080 89
all 21081
imp 21082 89
imp 21083 89
all 21084
imp 21085 89
= 1 150
refl 25
law 21088
subst 21087 25 5 1749 21089
subst 21086 5 25 21090 1749
mp 21034 21079 21091
mp 21022 21026 21092
mp 207 21093 1749
mp 16255 21018 21094
mp 20953 20982 21095
= 150 1
imp 21097 20962
spec 125 25 1749
spec 21098 5 21099
mp 120 21100 1749
mp 20949 21096 21101
intro 21102
imp 4867 89
imp 20791 21104
spec 204 17 1749
spec 21105 5 21106
mp 1841 21107 1749
+ 17 0
+ 127 0
= 21110 1
= 21110 128
refl 21109
law 21113
subst 21112 0 1 4335 21114
subst 21111 25 5 1749 21115
= 1 21110
add0 17
law 21118
subst 21117 21109 17 21119 21114
subst 4867 21109 5 21116 21120
mp 37 21108 21121
intro 21122
mp 207 21103 21123
mp 20945 1749 21124
intro 21125
gen 21126
mp 122 20941 21127
intro 21128
dne 21129
intro 21130
intro 21131
gen 21132
gen 21133
gen 21134
mp 1235 20918 21135
intro 21136
+ 0 801
= 810 21138
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
+ 0 768
= 20821 21146
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
imp 21153 21022
spec 763 17 1749
spec 21154 1 21155
+ 1209 799
+ 21110 801
= 21157 21158
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
all 21163
imp 21164 89
+ 1190 766
+ 21109 768
= 21166 21167
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
= 777 21146
imp 21175 89
all 21176
imp 21177 89
imp 21178 89
all 21179
imp 21180 89
imp 21174 21181
+ 1188 1339
+ 1190 1341
= 21183 21184
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
all 21189
imp 21190 89
= 18592 20832
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
imp 21191 21198
all 21199
imp 19481 18500
all 21201
all 21202
spec 1202 17 1749
spec 21203 1 21204
spec 21200 0 21205
spec 21182 5 21206
+ 5723 766
= 21208 778
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
+ 5 0
= 1 21109
add0 5
law 21218
refl 21216
law 21220
subst 21217 21216 5 21219 21221
refl 8
law 21223
spec 20830 8 20843
mp 1217 21225 1749
subst 20829 8 8 21224 21226
subst 21215 5 21216 21222 21227
mp 21165 21207 21228
mp 21145 21156 21229
intro 21230
mp 1218 1749 21231
= 21157 811
imp 21233 89
all 21234
imp 21235 89
imp 21236 89
all 21237
imp 21238 89
+ 5723 768
= 20821 21240
imp 21241 89
all 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
imp 21215 21247
spec 20841 8 20842
spec 21248 5 21249
+ 142 0
+ 21251 768
= 20821 21252
imp 21253 89
all 21254
imp 21255 89
imp 21256 89
all 21257
imp 21258 89
imp 21181 21174
imp 21198 21191
all 21261
all 19482
all 21263
spec 1207 17 1749
spec 21264 1 21265
spec 21262 0 21266
spec 21260 5 21267
imp 21022 21153
spec 834 17 1749
spec 21269 1 21270
mp 378 21271 1749
mp 21145 21268 21272
subst 21259 8 8 21224 21273
subst 21215 21216 5 21219 21274
mp 21239 21250 21275
intro 21276
mp 1219 21232 21277
intro 21278
gen 21279
gen 21280
gen 21281
mp 1225 21137 21282
intro 21283
+ 14264 1339
+ 6203 1341
= 21285 21286
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
+ 15133 3346
+ 11187 3477
= 21294 21295
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
= 19646 21286
imp 21303 89
all 21304
imp 21305 89
spec 21300 5 1749
spec 21304 1 1749
= 19646 1
+ 17 767
+ 127 18588
= 21311 1
+ 17 769
+ 127 18592
= 21314 1
= 1 19558
= 19558 1
subst 21317 19539 19536 19557 19562
subst 21316 1191 19536 21318 19561
= 21314 128
refl 21313
law 21321
subst 21320 769 18648 18700 21322
subst 21315 19542 19536 19547 21323
subst 21315 19536 1191 21319 21324
= 21311 128
refl 21310
law 21327
subst 21326 767 769 1749 21328
subst 21312 21313 1191 21325 21329
= 1 21311
subst 21326 767 18713 18761 21328
subst 21312 19630 19602 19635 21332
subst 21331 21310 19602 21333 21328
subst 21309 19627 19602 19645 19650
subst 21309 19602 21310 21334 21335
subst 21309 21310 1191 21330 21336
mp 1192 21308 21337
intro 21338
mp 21306 21307 21339
intro 21340
mp 21302 1749 21341
intro 21342
gen 21343
mp 772 1749 21344
intro 21345
dne 21346
mp 21293 1749 21347
intro 21348
gen 21349
mp 775 1749 21350
intro 21351
dne 21352
intro 21353
gen 21354
gen 21355
gen 21356
gen 21357
mp 1208 21284 21358
intro 21359
= 18588 1342
imp 21361 89
all 21362
imp 21363 89
spec 18441 5 1749
spec 21362 1 1749
= 21310 21313
+ 1 18588
+ 1 18592
= 21368 21369
= 18588 18592
imp 21370 21371
* 1894 127
+ 1045 21373
+ 1 21374
= 21375 13
= 21374 5
imp 21376 21377
all 21378
spec 46 767 1749
spec 21379 769 21380
spec 21372 17 21381
= 1 21314
subst 21383 21313 19536 21324 21322
subst 21317 19536 21313 21384 21318
subst 21309 1191 21313 21385 1749
= 1 19646
subst 21387 1189 19602 21335 19649
subst 21312 19602 1189 21388 21333
subst 21312 1189 21313 21386 21389
mp 21367 21382 21390
mp 770 21366 21391
intro 21392
mp 21364 21365 21393
intro 21394
mp 18443 1749 21395
intro 21396
gen 21397
mp 1194 1749 21398
intro 21399
dne 21400
mp 1349 1749 21401
intro 21402
gen 21403
mp 1197 1749 21404
intro 21405
dne 21406
intro 21407
gen 21408
gen 21409
gen 21410
gen 21411
mp 1203 21360 21412
intro 21413
imp 300 201
imp 1388 21415
spec 1848 295 1849
spec 21416 1 21417
mp 1184 21418 1749
imp 4985 300
imp 257 21420
spec 225 51 1749
spec 21421 1 21422
mp 206 1749 16361
intro 21424
mp 3054 16323 21425
mp 257 21423 21426
subst 305 51 1 1749 4607
mp 305 1749 21428
intro 21429
mp 4985 21427 21430
mp 300 21419 21431
mp 195 1831 21432
intro 21433
dne 21434
mp 305 1749 21435
intro 21436
mp 306 21437 2345
intro 21438
dne 21439
intro 21440
intro 21441
gen 21442
mp 1187 21414 21443
intro 21444
imp 5216 89
imp 21446 89
imp 313 21447
imp 21448 89
imp 21449 89
all 21450
imp 21451 89
imp 1155 21452
imp 21452 1155
imp 21454 89
imp 21453 21455
imp 4956 89
imp 4979 89
imp 21458 89
imp 313 21459
imp 21460 89
imp 21461 89
all 21462
imp 21463 89
imp 21457 21464
imp 21464 21457
imp 21466 89
imp 21465 21467
imp 21468 89
spec 604 17 1749
spec 21469 5 21470
mp 21453 1749 1749
intro 21472
intro 21473
mp 21456 21471 21474
intro 21475
dne 21476
mp 1155 21477 1749
= 16576 142
imp 21479 89
all 21480
* 1755 1
= 21482 1376
imp 21483 89
all 21484
imp 21485 89
* 1763 1
= 21487 273
imp 21488 89
all 21489
imp 21490 89
* 1376 1
= 21492 5
imp 21493 89
all 21494
imp 21495 89
imp 21491 21496
spec 1139 285 1749
spec 21497 127 21498
= 21487 5
imp 21500 89
all 21501
imp 21502 89
= 21482 2123
imp 21504 89
all 21505
imp 21506 89
= 21482 2168
imp 21508 89
all 21509
imp 21510 89
= 21487 2496
imp 21512 89
all 21513
imp 21514 89
+ 2496 5
= 21487 21516
imp 21517 89
all 21518
imp 21519 89
imp 21503 21520
imp 21515 21521
* 2123 1
= 21523 17
imp 21524 89
all 21525
imp 21526 89
= 21523 5
imp 21528 89
all 21529
imp 21530 89
= 21523 18
imp 21532 89
all 21533
imp 21534 89
imp 21531 21535
imp 21527 21536
all 21537
spec 1144 286 1749
spec 21538 2123 21539
spec 21522 1763 21540
= 16576 2167
imp 21542 89
all 21543
imp 21544 89
imp 21496 21491
spec 1147 285 1749
spec 21546 2122 21547
= 21492 273
imp 21549 89
all 21550
imp 21551 89
imp 21022 21552
spec 1147 17 1749
spec 21553 765 21554
mp 17117 21555 1749
mp 21545 21548 21556
mp 21511 21541 21557
= 16576 2122
imp 21559 89
all 21560
imp 21561 89
spec 21546 1376 21547
spec 21553 142 21554
mp 1040 21564 1749
mp 21562 21563 21565
mp 21507 21558 21566
subst 21503 2124 1377 1749 21567
mp 21486 21499 21568
imp 1765 2784
imp 21570 89
imp 21571 89
imp 338 21572
imp 21573 89
imp 21574 89
imp 1762 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
spec 2825 17 1749
imp 1757 1865
imp 21585 89
imp 21586 89
imp 284 21587
imp 21588 89
imp 21589 89
imp 1754 21590
imp 21591 89
imp 21592 89
all 21593
imp 21594 89
spec 21581 5 1749
spec 21593 1 1749
= 1763 208
imp 21598 89
all 21599
= 1755 0
imp 21601 89
spec 213 1755 1749
= 1377 0
imp 21604 89
spec 269 1377 1749
spec 269 127 1749
imp 16314 89
spec 1149 127 1749
mp 21608 21609 1749
mp 1754 21607 21610
mp 21605 21606 21611
mp 21602 21603 21612
* 1756 208
* 273 208
= 21614 21615
* 2118 208
= 21617 16558
imp 21618 2119
* 2124 208
= 21620 236
= 2124 5
imp 21621 21622
all 21623
spec 244 1756 1749
spec 21624 273 21625
spec 21619 1 21626
* 2118 1
= 21628 1133
* 2118 2123
= 21630 1
* 920 920
* 21632 21632
* 17223 17223
+ 21633 21634
* 273 1763
* 3196 3196
* 21637 21637
* 16693 16693
+ 21638 21639
= 21640 1
+ 2540 2496
= 21642 1
* 1376 5
* 21644 21644
* 2122 17
* 21646 21646
= 21647 1
* 142 1376
* 142 21649
* 5 21650
* 5 21651
* 285 2123
= 1 21653
= 21653 1
* 273 21650
spec 15474 21650 15475
= 21653 1133
* 765 768
= 5809 21659
spec 16624 142 16625
spec 21660 1376 21661
refl 21636
law 21663
subst 21658 1763 21650 21662 21664
subst 21655 21656 21652 21657 21665
subst 21654 21636 21652 21666 21664
* 16494 16494
* 17 2122
* 21669 21669
= 21670 1
* 1376 16494
* 5 21672
* 2122 21669
* 17 21674
= 21675 70
= 21674 1
* 5 21649
* 142 21678
* 765 2122
* 17 21680
* 765 21681
= 21682 1
* 16501 21649
spec 16866 21649 16867
* 799 21649
* 3308 21680
* 1 21680
= 21687 21688
refl 21686
law 21690
subst 21689 799 16501 16870 21691
= 1 21687
* 3308 1
= 21694 18582
spec 16624 5 16625
spec 21695 21649 21696
subst 21693 21686 21679 21697 21691
subst 21683 21686 21684 21692 21698
subst 21683 21684 21651 21685 21699
* 142 16494
* 142 21701
* 765 21669
* 765 21703
= 21704 768
= 21703 1
* 16501 1376
spec 16866 1376 16867
* 799 1376
* 3308 2122
= 21710 10396
refl 21709
law 21712
subst 21711 799 16501 16870 21713
= 1 21710
spec 21695 1376 21696
subst 21715 21709 21701 21716 21713
subst 21706 21709 21707 21714 21717
subst 21706 21707 21678 21708 21718
refl 21702
law 21720
subst 21705 21701 21678 21719 21721
spec 21660 16494 21661
subst 21677 21702 21679 21722 21723
subst 21677 21679 21651 21700 21724
refl 21673
law 21726
subst 21676 21672 21651 21725 21727
* 21669 1
* 17 5809
= 21729 21730
spec 3329 1376 3330
spec 21731 16494 21732
subst 21671 21673 21652 21728 21733
* 16494 21644
* 21669 21646
= 21736 21729
= 21646 1
* 765 1059
= 21739 1
* 16501 142
spec 16866 142 16867
* 3308 765
= 21743 10486
refl 16511
law 21745
subst 21744 799 16501 16870 21746
= 1 21743
spec 21695 142 21696
subst 21748 16511 16502 21749 21746
subst 21740 16511 21741 21747 21750
subst 21740 21741 16494 21742 21751
= 16935 768
refl 16326
law 21754
subst 21753 799 16501 16870 21755
spec 21660 5 21661
subst 21738 16326 16502 21756 21757
subst 21738 16502 16494 21752 21758
refl 21735
law 21760
subst 21737 21644 16494 21759 21761
* 1 21646
= 21647 21763
refl 21645
law 21765
subst 21764 21644 16494 21759 21766
subst 21648 21735 21668 21762 21767
subst 21648 21668 21652 21734 21768
subst 21648 21652 21636 21667 21769
= 266 21647
= 1 21646
refl 21644
law 21773
subst 21772 21644 765 1749 21774
subst 3933 765 21644 21775 3935
subst 21771 21644 765 21776 21766
subst 6756 21645 21636 21770 21777
subst 21643 2122 21636 21778 1749
+ 1727 21639
= 21780 21642
= 1 3196
refl 920
law 21783
subst 21782 920 1894 1749 21784
+ 2540 1727
= 21786 21642
= 1 1471
refl 161
law 21789
subst 21788 161 1045 1749 21790
refl 2497
law 21792
subst 21787 1045 161 21791 21793
subst 21781 1894 920 21785 21794
subst 21641 2497 21636 21779 21795
* 17 21650
* 17 21797
* 17 21798
* 17 21799
* 127 21650
* 127 21801
* 127 21802
* 127 21803
+ 21800 21804
= 1 21640
+ 21804 21800
* 765 21680
* 142 21808
* 142 21809
* 142 21810
* 142 21811
+ 21812 1
+ 1 21812
= 21813 21814
spec 15 21804 1749
spec 21815 21800 21816
+ 21804 21634
+ 21812 21639
= 21819 21813
= 21639 1
* 17 1376
* 17 21822
* 21823 21823
* 16697 16697
= 21825 1
* 21822 21823
* 17 21827
* 16696 16697
* 127 21829
= 21830 370
= 21829 1
* 1376 21823
* 17 21833
* 2122 16697
* 127 21835
= 21836 370
= 21835 1
* 17 21649
* 17 21839
* 142 21840
* 127 21680
* 127 21842
* 765 21843
= 21844 1
* 142 21839
* 17 21846
* 765 21842
* 127 21848
= 21849 370
= 21848 1
* 1064 21649
spec 16608 21649 16609
* 161 21649
* 1471 21680
= 21855 21688
refl 21854
law 21857
subst 21856 161 1064 16602 21858
= 1 21855
spec 16620 21649 16626
subst 21860 21854 21846 21861 21858
subst 21851 21854 21852 21859 21862
subst 21851 21852 21797 21853 21863
refl 21847
law 21865
subst 21850 21846 21797 21864 21866
* 1064 21839
spec 16608 21839 16609
* 161 21839
* 1471 21842
* 1 21842
= 21871 21872
refl 21870
law 21874
subst 21873 161 1064 16602 21875
= 1 21871
spec 16620 21839 16626
subst 21877 21870 21841 21878 21875
subst 21845 21870 21868 21876 21879
subst 21845 21868 21847 21869 21880
subst 21845 21847 21798 21867 21881
* 142 21823
* 142 21883
* 765 16697
* 765 21885
= 21886 768
= 21885 1
* 142 21822
* 17 21889
* 765 16696
* 127 21891
= 21892 370
= 21891 1
* 1064 1376
spec 16608 1376 16609
* 161 1376
* 1471 2122
= 21898 10396
refl 21897
law 21900
subst 21899 161 1064 16602 21901
= 1 21898
spec 16620 1376 16626
subst 21903 21897 21889 21904 21901
subst 21894 21897 21895 21902 21905
subst 21894 21895 21839 21896 21906
refl 21890
law 21908
subst 21893 21889 21839 21907 21909
* 1064 21822
spec 16608 21822 16609
* 161 21822
* 1471 16696
* 1 16696
= 21914 21915
refl 21913
law 21917
subst 21916 161 1064 16602 21918
= 1 21914
spec 16620 21822 16626
subst 21920 21913 21883 21921 21918
subst 21888 21913 21911 21919 21922
subst 21888 21911 21890 21912 21923
subst 21888 21890 21840 21910 21924
refl 21884
law 21926
subst 21887 21883 21840 21925 21927
spec 21660 21823 21661
subst 21838 21884 21841 21928 21929
subst 21838 21841 21798 21882 21930
refl 21834
law 21932
subst 21837 21833 21798 21931 21933
* 16696 1
* 127 5809
= 21935 21936
spec 16592 1376 16593
spec 21937 21823 21938
subst 21832 21834 21799 21934 21939
refl 21828
law 21941
subst 21831 21827 21799 21940 21942
* 16697 1
* 127 21935
= 21944 21945
spec 16592 21822 16593
spec 21946 21823 21947
subst 21826 21828 21800 21943 21948
* 21823 17223
* 16697 16693
= 21951 21944
= 16693 1
= 16753 1
= 16757 370
= 16756 1
spec 16608 142 16609
= 16762 10486
refl 17291
law 21959
subst 21958 161 1064 16602 21960
= 1 16762
spec 16620 142 16626
subst 21962 17291 17286 21963 21960
subst 21956 17291 17236 21961 21964
subst 21956 17236 21822 21957 21965
refl 17287
law 21967
subst 21955 17286 21822 21966 21968
spec 16608 1064 16609
subst 21954 17287 21823 21969 21970
= 16778 6010
refl 17307
law 21973
subst 21972 161 1064 16602 21974
* 1 1471
= 16693 21976
refl 17223
law 21978
subst 21977 161 1064 16602 21979
subst 21953 17307 17282 21975 21980
subst 21953 17282 21823 21971 21981
refl 21950
law 21983
subst 21952 17223 21823 21982 21984
* 1 16693
= 21639 21986
refl 21634
law 21988
subst 21987 17223 21823 21982 21989
subst 21821 21950 21824 21985 21990
subst 21821 21824 21800 21949 21991
refl 21818
law 21993
subst 21820 21634 21800 21992 21994
+ 1 21639
= 21640 21996
= 21638 1
* 127 1376
* 127 21999
* 22000 22000
* 142 2122
* 142 22002
* 22003 22003
= 22004 1
* 21999 22000
* 127 22006
* 22002 22003
* 142 22008
= 22009 801
= 22008 1
* 1376 22000
* 127 22012
* 2122 22003
* 142 22014
= 22015 801
= 22014 1
* 127 21649
* 127 22018
* 142 22019
* 142 21680
* 142 22021
* 765 22022
= 22023 1
* 142 22018
* 127 22025
* 765 22021
* 142 22027
= 22028 801
= 22027 1
* 5928 21649
* 142 768
= 11054 22032
spec 16523 142 16524
spec 22033 21649 22034
* 920 21649
* 3196 21680
= 22037 21688
refl 22036
law 22039
subst 22038 920 5928 11218 22040
= 1 22037
* 3196 1
* 765 801
= 22043 22044
spec 16624 127 16625
spec 22045 21649 22046
subst 22042 22036 22025 22047 22040
subst 22030 22036 22031 22041 22048
subst 22030 22031 21801 22035 22049
refl 22026
law 22051
subst 22029 22025 21801 22050 22052
* 5928 22018
spec 22033 22018 22034
* 920 22018
* 3196 22021
* 1 22021
= 22057 22058
refl 22056
law 22060
subst 22059 920 5928 11218 22061
= 1 22057
spec 22045 22018 22046
subst 22063 22056 22020 22064 22061
subst 22024 22056 22054 22062 22065
subst 22024 22054 22026 22055 22066
subst 22024 22026 21802 22053 22067
* 142 22000
* 142 22069
* 765 22003
* 765 22071
= 22072 768
= 22071 1
* 142 21999
* 127 22075
* 765 22002
* 142 22077
= 22078 801
= 22077 1
* 5928 1376
spec 22033 1376 22034
* 920 1376
* 3196 2122
= 22084 10396
refl 22083
law 22086
subst 22085 920 5928 11218 22087
= 1 22084
spec 22045 1376 22046
subst 22089 22083 22075 22090 22087
subst 22080 22083 22081 22088 22091
subst 22080 22081 22018 22082 22092
refl 22076
law 22094
subst 22079 22075 22018 22093 22095
* 5928 21999
spec 22033 21999 22034
* 920 21999
* 3196 22002
* 1 22002
= 22100 22101
refl 22099
law 22103
subst 22102 920 5928 11218 22104
= 1 22100
spec 22045 21999 22046
subst 22106 22099 22069 22107 22104
subst 22074 22099 22097 22105 22108
subst 22074 22097 22076 22098 22109
subst 22074 22076 22019 22096 22110
refl 22070
law 22112
subst 22073 22069 22019 22111 22113
spec 21660 22000 21661
subst 22017 22070 22020 22114 22115
subst 22017 22020 21802 22068 22116
refl 22013
law 22118
subst 22016 22012 21802 22117 22119
* 22002 1
* 142 5809
= 22121 22122
spec 16523 1376 16524
spec 22123 22000 22124
subst 22011 22013 21803 22120 22125
refl 22007
law 22127
subst 22010 22006 21803 22126 22128
* 22003 1
* 142 22121
= 22130 22131
spec 16523 21999 16524
spec 22132 22000 22133
subst 22005 22007 21804 22129 22134
* 22000 21632
* 22003 21637
= 22137 22130
= 21637 1
* 5928 5928
* 10814 10814
= 22141 1
* 142 5928
* 127 22143
* 765 10814
* 142 22145
= 22146 801
= 22145 1
* 5928 142
spec 22033 142 22034
* 920 142
* 3196 765
= 22152 10486
refl 22151
law 22154
subst 22153 920 5928 11218 22155
= 1 22152
spec 22045 142 22046
subst 22157 22151 22143 22158 22155
subst 22148 22151 22149 22156 22159
subst 22148 22149 21999 22150 22160
refl 22144
law 22162
subst 22147 22143 21999 22161 22163
spec 22033 5928 22034
subst 22142 22144 22000 22164 22165
* 5928 920
* 10814 3196
= 22168 11054
refl 22167
law 22170
subst 22169 920 5928 11218 22171
* 1 3196
= 21637 22173
refl 21632
law 22175
subst 22174 920 5928 11218 22176
subst 22139 22167 22140 22172 22177
subst 22139 22140 22000 22166 22178
refl 22136
law 22180
subst 22138 21632 22000 22179 22181
* 1 21637
= 21638 22183
refl 21633
law 22185
subst 22184 21632 22000 22179 22186
subst 21998 22136 22001 22182 22187
subst 21998 22001 21804 22135 22188
refl 21635
law 22190
subst 21997 21633 21804 22189 22191
subst 21641 21818 21807 21995 22192
subst 21641 21807 21805 21817 22193
subst 21806 21635 21805 22194 22191
* 17 285
* 17 22196
* 127 1377
* 127 22198
+ 22197 22199
* 22200 21650
+ 22199 21650
* 22202 21808
= 22203 1
* 22197 21650
* 22199 21650
+ 22205 22206
* 22199 21808
* 21650 21808
+ 22208 22209
= 22210 1
+ 21800 22206
* 127 21808
* 127 22213
* 127 22214
* 127 22215
+ 22216 22209
+ 22216 1
= 22217 22218
= 22209 1
* 22198 21650
* 127 22221
* 21649 21808
* 142 22223
= 22224 801
= 22223 1
* 1377 21650
* 127 22227
* 1376 21808
* 142 22229
= 22230 801
= 21492 16340
spec 16523 127 16524
spec 22232 21650 22233
refl 22228
law 22235
subst 22231 22227 21802 22234 22236
* 21649 1
* 142 21492
= 22238 22239
spec 16523 1377 16524
spec 22240 21650 22241
subst 22226 22228 21803 22237 22242
refl 22222
law 22244
subst 22225 22221 21803 22243 22245
* 21650 1
* 142 22238
= 22247 22248
spec 16523 22198 16524
spec 22249 21650 22250
subst 22220 22222 21804 22246 22251
refl 22212
law 22253
subst 22219 22206 21804 22252 22254
+ 1 22209
= 22210 22256
= 22208 1
* 22196 21650
* 17 22259
* 22198 21808
* 127 22261
= 22262 370
= 22261 1
* 285 21650
* 17 22265
* 1377 21808
* 127 22267
= 22268 370
spec 16591 21650 16594
refl 22266
law 22271
subst 22269 22265 21798 22270 22272
* 22198 1
* 127 16576
= 22274 22275
spec 16592 285 16593
spec 22276 21650 22277
subst 22264 22266 21799 22273 22278
refl 22260
law 22280
subst 22263 22259 21799 22279 22281
* 22199 1
* 127 22274
= 22283 22284
spec 16592 22196 16593
spec 22285 21650 22286
subst 22258 22260 21800 22282 22287
refl 22207
law 22289
subst 22257 22205 21800 22288 22290
subst 22211 22212 21805 22255 22291
* 22202 1
+ 22283 22247
= 22293 22294
+ 21650 5
* 22296 1
+ 22247 59
= 22297 22298
all 22299
spec 80 22197 1749
spec 22300 22199 22301
spec 22295 21650 22302
subst 22204 22207 21805 22292 22303
* 22200 1763
* 22202 2123
= 22306 22293
refl 22305
law 22308
subst 22307 1763 21650 21662 22309
* 1 2123
= 21630 22311
= 2118 1
+ 22199 22197
+ 21650 1
+ 1 21650
= 22315 22316
spec 15 22199 1749
spec 22317 22197 22318
+ 22199 286
+ 21650 1755
= 22321 22315
spec 16591 285 16594
refl 22320
law 22324
subst 22322 286 22197 22323 22325
+ 1 1755
= 2118 22327
spec 22232 1377 22233
refl 1756
law 22330
subst 22328 1755 22199 22329 22331
subst 22313 22320 22314 22326 22332
subst 22313 22314 22200 22319 22333
* 1756 1763
refl 22335
law 22336
subst 22312 1756 22200 22334 22337
subst 21631 22305 22201 22310 22338
subst 21631 22201 21805 22304 22339
subst 21631 21805 21635 22195 22340
subst 21631 21635 21636 21796 22341
subst 21629 1763 208 1749 22342
mp 21616 21627 22343
mp 2755 1749 22344
intro 22345
gen 22346
mp 21600 21613 22347
intro 22348
dne 22349
mp 289 1749 22350
= 7 21646
imp 22352 89
all 22353
imp 22354 89
= 296 1376
imp 22356 89
all 22357
imp 22358 89
= 296 2122
imp 22360 89
all 22361
imp 22362 89
* 2122 5
= 16273 22364
imp 22365 89
all 22366
imp 22367 89
imp 123 22368
imp 253 22369
imp 22363 22370
= 296 2167
imp 22372 89
all 22373
imp 22374 89
= 16273 10568
imp 22376 89
all 22377
imp 22378 89
imp 123 22379
imp 253 22380
imp 22375 22381
all 22382
spec 16305 1377 16306
spec 22383 1 22384
spec 22371 1 22385
= 143 1376
imp 22387 89
all 22388
imp 22389 89
imp 4003 300
imp 16271 22391
imp 123 300
imp 466 22393
all 22394
spec 140 295 1749
spec 22395 127 22396
spec 22392 1377 22397
spec 1151 127 1749
mp 21608 22399 1749
mp 16267 22398 22400
mp 973 21610 4072
intro 22402
mp 4059 4069 22403
mp 979 4058 22404
mp 4021 22405 4077
subst 4015 4016 127 4017 22406
mp 22390 22401 22407
mp 22359 22386 22408
mp 257 22409 21426
mp 107 22410 16366
subst 22355 55 1 4880 22411
subst 201 16576 142 1749 22412
mp 929 22351 22413
intro 22414
mp 2088 1932 22415
intro 22416
mp 2091 1948 22417
intro 22418
mp 2094 21597 22419
intro 22420
mp 21595 21596 22421
intro 22422
mp 21583 21584 22423
intro 22424
intro 22425
= 21644 1
* 1377 0
mul0 1377
law 22429
* 1376 0
= 21492 22431
refl 22428
law 22433
subst 22432 0 1 4335 22434
subst 22427 22428 0 22430 22435
= 1 21644
refl 16576
law 22438
subst 22437 16576 142 1749 22439
subst 4328 16576 0 22436 22440
mp 1761 1749 22441
intro 22442
mp 1762 22443 1749
intro 22444
mp 207 22426 22445
intro 22446
= 161 1
= 801 16330
refl 16328
law 22450
subst 22449 0 5 4351 22451
subst 22448 16328 0 16334 22452
subst 17321 163 765 1749 17323
subst 4347 163 0 22453 22454
mp 2120 1749 22455
intro 22456
mp 2121 22457 1749
intro 22458
mp 338 22447 22459
intro 22460
subst 22449 0 17 17190 22451
subst 16324 16328 0 16334 22462
subst 4391 868 0 22463 16357
mp 2165 1749 22464
intro 22465
mp 2166 22466 1749
intro 22467
mp 284 22461 22468
mp 2827 1749 22469
intro 22470
gen 22471
mp 21481 21569 22472
intro 22473
dne 22474
mp 2801 1749 22475
intro 22476
gen 22477
mp 5034 1749 22478
intro 22479
dne 22480
mp 2104 1749 22481
intro 22482
gen 22483
mp 715 1749 22484
intro 22485
dne 22486
intro 22487
intro 5104
mp 5216 1749 22489
intro 22490
dne 22491
mp 543 22488 22492
intro 22493
mp 5216 1749 17453
intro 22495
dne 22496
mp 716 22494 22497
intro 22498
mp 21446 1749 1749
intro 22500
intro 22501
mp 21448 1749 22502
intro 22503
dne 22504
mp 21446 22499 22505
intro 22506
mp 21448 1749 17461
intro 22508
dne 22509
mp 313 22507 22510
intro 22511
mp 21449 22512 1749
mp 2103 1749 22513
intro 22514
gen 22515
mp 21451 21478 22516
intro 22517
dne 22518
intro 22519
imp 1757 207
imp 1754 22521
imp 1765 207
imp 1762 22523
all 22524
spec 293 17 1749
spec 22525 5 22526
spec 22522 1 22527
mp 284 22528 1749
mp 289 22529 1749
mp 207 22520 22530
intro 22531
intro 22532
intro 22533
intro 22534
gen 22535
gen 22536
gen 22537
mp 1180 21445 22538
intro 22539
intro 4994
gen 22541
mp 1152 22540 22542
intro 22543
spec 3055 1 3056
spec 16454 1 16459
mp 1262 22546 16461
mp 300 22547 4994
mp 257 22545 22548
mp 1291 22549 4335
intro 22550
intro 22551
gen 22552
mp 1150 22544 22553
intro 22554
= 16576 285
imp 22556 89
all 22557
imp 22558 89
* 285 266
= 22560 273
spec 22557 266 1749
* 1377 273
= 22563 1
* 70 70
= 266 285
= 1 163
refl 70
law 22568
subst 22567 70 5 1749 22569
subst 22566 5 70 22570 3938
* 1 285
* 1 22572
= 1 17222
= 17222 1
* 5496 5496
= 17281 1
* 17 5496
* 1 22578
= 17285 59
= 17284 1
* 5496 17
spec 18662 17 18663
* 70 17
= 17290 3336
refl 22584
law 22586
subst 22585 70 5496 18638 22587
= 1 17290
spec 3328 17 18672
subst 22589 22584 22578 22590 22587
subst 22581 22584 22582 22588 22591
subst 22581 22582 22572 22583 22592
refl 22579
law 22594
subst 22580 22578 22572 22593 22595
spec 18662 5496 18663
subst 22577 22579 22573 22596 22597
* 5496 70
= 17306 18660
refl 22599
law 22601
subst 22600 70 5496 18638 22602
* 1 163
= 17222 22604
refl 22565
law 22606
subst 22605 70 5496 18638 22607
subst 22575 22599 22576 22603 22608
subst 22575 22576 22573 22598 22609
subst 22574 22565 22573 22610 22607
* 1 5496
* 17 22612
* 127 17230
= 22614 1
* 70 5496
* 163 5821
* 1 5821
= 22617 22618
refl 22616
law 22620
subst 22619 70 5496 18638 22621
= 1 22617
spec 3328 5496 18672
subst 22623 22616 22613 22624 22621
subst 22615 22616 22576 22622 22625
subst 22615 22576 22579 22597 22626
subst 22615 22579 22573 22596 22627
* 17 17174
* 127 17194
= 22630 370
= 17194 1
* 1 70
= 17254 59
refl 22633
law 22635
subst 22634 70 5496 18638 22636
* 5496 1
spec 18662 1 18663
* 70 1
= 17261 64
refl 22640
law 22642
subst 22641 70 5496 18638 22643
= 1 17261
spec 3328 1 18672
subst 22645 22640 17174 22646 22643
subst 22632 22640 22638 22644 22647
subst 22632 22638 22633 22639 22648
subst 22632 22633 22612 22637 22649
refl 22629
law 22651
subst 22631 17174 22612 22650 22652
spec 16591 266 16594
subst 22564 22629 22613 22653 22654
subst 22564 22613 22573 22628 22655
subst 22564 22573 22565 22611 22656
subst 22564 22565 273 22571 22657
mp 22561 22562 22658
intro 22659
mp 22559 1749 22660
intro 22661
gen 22662
mp 336 1749 22663
intro 22664
dne 22665
intro 22666
gen 22667
gen 22668
mp 1148 22555 22669
intro 22670
= 801 1209
imp 22672 89
all 22673
imp 22674 89
= 768 5723
imp 22676 89
all 22677
imp 22678 89
= 18684 1209
spec 22677 8 1749
* 765 18
= 22682 1
+ 3308 766
= 22684 1
= 767 143
refl 811
law 22687
subst 22686 801 17 1749 22688
+ 1 766
= 22684 22690
refl 18685
law 22692
subst 22691 799 127 1749 22693
subst 22685 811 1209 22689 22694
* 765 25
+ 3308 768
= 22696 22697
spec 10433 5 10434
spec 22698 1 22699
subst 22683 18685 1209 22695 22700
mp 22680 22681 22701
intro 22702
mp 22679 1749 22703
intro 22704
gen 22705
mp 17429 1749 22706
intro 22707
dne 22708
mp 22675 1749 22709
intro 22710
gen 22711
mp 373 1749 22712
intro 22713
dne 22714
intro 22715
intro 22716
gen 22717
gen 22718
gen 22719
mp 1145 22671 22720
intro 22721
imp 357 1139
all 22723
all 22724
imp 1813 1139
spec 22724 208 1749
spec 22726 1 22727
mp 1809 22728 1817
gen 22729
intro 22730
all 22726
imp 22724 22732
all 22733
imp 1827 1139
all 22735
ind 22724
mp 22736 22737 1859
imp 313 544
imp 22739 89
imp 22740 89
all 22741
spec 580 5 1749
mp 457 22743 1749
= 768 142
imp 22745 89
all 22746
imp 22747 89
* 920 1
= 22749 799
imp 22750 89
all 22751
imp 22752 89
imp 378 22753
= 21694 766
imp 22755 89
all 22756
imp 22757 89
imp 337 22758
all 22759
spec 1030 17 1749
spec 22760 5 22761
spec 22754 1 22762
= 16576 273
imp 22764 89
all 22765
imp 22766 89
imp 22767 378
= 184 765
imp 22769 89
all 22770
imp 22771 89
imp 1864 1139
spec 22773 5 1749
= 7 920
imp 22775 89
all 22776
imp 22777 89
= 25 17
imp 22779 89
all 22780
imp 22781 89
s 4016
+ 22783 1
= 22784 799
imp 22785 89
all 22786
imp 22787 89
imp 136 22788
imp 677 22789
imp 16267 22790
all 16280
spec 16305 17 16306
spec 22792 5 22793
spec 22791 5 22794
mp 16296 22795 17109
imp 1692 89
= 2 17
imp 22798 89
all 22799
imp 22800 89
spec 4065 5 4066
spec 112 5 1749
mp 22801 22802 22803
= 868 1
mul0 17
law 22806
= 370 16328
refl 4457
law 22809
subst 22808 0 5 4351 22810
subst 22805 4457 0 22807 22811
= 1 868
refl 69
law 22814
subst 22813 69 142 1749 22815
subst 4328 69 0 22812 22816
mp 1761 1749 22817
intro 22818
subst 206 0 5 1749 4071
mp 277 22819 22820
intro 22821
mp 22797 22804 22822
mp 253 22796 22823
spec 107 5 1749
mp 22782 22824 22825
subst 22778 3419 5 5484 22826
subst 1845 69 142 1749 22827
mp 22772 22774 22828
spec 22768 1 22829
* 1377 285
* 22831 1
= 22832 22563
imp 22833 89
all 22834
imp 22835 89
= 285 0
imp 22837 89
* 1376 1377
* 22839 1
= 22840 21644
imp 22841 89
all 22842
imp 22843 89
imp 22844 17744
imp 21605 22845
imp 4789 89
* 21646 1
= 22848 22364
imp 22849 89
all 22850
imp 22851 89
imp 22852 337
imp 22847 22853
all 22854
spec 1035 285 1749
spec 22855 273 22856
spec 22846 266 22857
spec 269 17 1749
mp 284 22859 17192
mp 22838 22858 22860
= 22840 5
imp 22862 89
all 22863
imp 22864 89
= 1376 1
= 1 22563
refl 22560
law 22868
subst 22867 22560 22573 22656 22869
subst 22575 22573 22560 22870 22610
= 266 17222
subst 22567 70 127 1749 22569
subst 2068 127 70 22873 15762
subst 22872 70 127 22874 22607
subst 22866 22565 22560 22871 22875
= 10700 1
* 5 285
* 5 22878
= 1 22831
= 22831 1
* 17 1069
* 127 22882
= 22883 1
* 127 1069
* 17 22885
= 22886 70
= 22885 1
* 3304 17
spec 18727 17 18728
* 868 127
= 22891 3336
refl 15412
law 22893
subst 22892 69 3304 3361 22894
= 1 22891
spec 18738 17 18739
subst 22896 15412 15400 22897 22894
subst 22888 15412 22889 22895 22898
subst 22888 22889 22878 22890 22899
refl 15401
law 22901
subst 22887 15400 22878 22900 22902
spec 18727 3304 18728
* 868 1069
* 1 1069
= 22905 22906
refl 15432
law 22908
subst 22907 69 3304 3361 22909
= 1 22905
spec 18738 3304 18739
subst 22911 15432 15396 22912 22909
subst 22884 15432 15482 22910 22913
subst 22884 15482 15401 22904 22914
subst 22884 15401 22879 22903 22915
* 127 285
* 127 22917
= 22918 370
= 22917 1
* 17 868
= 22921 70
refl 15451
law 22923
subst 22922 69 3304 3361 22924
* 3304 5
spec 18727 5 18728
* 868 17
= 22928 5496
refl 15459
law 22930
subst 22929 69 3304 3361 22931
= 1 22928
spec 18738 5 18739
subst 22933 15459 15446 22934 22931
subst 22920 15459 22926 22932 22935
subst 22920 22926 15451 22927 22936
subst 22920 15451 15395 22925 22937
refl 15447
law 22939
subst 22919 15446 15395 22938 22940
spec 16591 273 16594
subst 22881 15447 15396 22941 22942
subst 22881 15396 22879 22916 22943
refl 10773
law 22945
subst 22880 10773 22879 22944 22946
* 1069 1069
= 22948 1
subst 22949 15401 22879 22903 22904
* 1069 868
= 22951 6083
refl 15486
law 22953
subst 22952 69 3304 3361 22954
= 10700 3516
refl 10685
law 22957
subst 22956 69 3304 3361 22958
subst 22877 15486 15482 22955 22959
subst 22877 15482 22879 22950 22960
subst 22877 22879 10773 22947 22961
= 266 10700
subst 2222 142 69 22816 3541
subst 22963 69 142 22964 22958
subst 4791 10685 10773 22962 22965
subst 2400 1376 10773 22966 1749
subst 22865 1377 22560 22876 22967
mp 22836 22861 22968
mp 1137 22830 22969
mp 337 22763 22970
subst 4434 69 142 1749 22971
subst 21064 70 127 1749 22972
mp 22748 1749 22973
intro 22974
gen 22975
mp 5080 1749 22976
intro 22977
dne 22978
intro 22979
= 21492 1377
imp 22981 89
all 22982
imp 22983 89
= 370 2122
imp 22985 89
all 22986
imp 22987 89
= 5809 5
imp 22989 89
all 22990
imp 22991 89
imp 22992 378
imp 22988 22993
imp 337 21022
imp 17430 22995
all 22996
spec 382 5 1749
spec 22997 1377 22998
spec 22994 285 22999
= 370 766
imp 23001 89
all 23002
imp 23003 89
imp 1040 23004
spec 17436 127 17437
spec 23005 127 23006
mp 5035 23007 1749
mp 5166 23000 23008
mp 22984 23009 1749
mp 5067 17421 23010
mp 5081 22980 23011
mp 826 1749 23012
intro 23013
gen 23014
mp 542 1749 23015
intro 23016
dne 23017
intro 23018
mp 22739 1749 22489
intro 23020
dne 23021
mp 543 23019 23022
intro 23023
mp 22739 1749 17461
intro 23025
dne 23026
mp 313 23024 23027
intro 23028
mp 22740 23029 1749
mp 374 1749 23030
intro 23031
gen 23032
mp 22742 22744 23033
intro 23034
dne 23035
mp 337 1749 23036
intro 23037
subst 548 5 51 1749 4350
spec 97 1 1749
subst 304 51 5 23039 23040
mp 337 1749 23041
intro 23042
mp 457 23038 23043
intro 23044
dne 23045
mp 337 1749 23046
intro 23047
= 48 273
imp 23049 89
all 23050
imp 23051 89
= 4455 1
spec 335 0 1749
= 4457 1
spec 271 1 1749
mp 267 23056 1749
subst 307 1 0 23057 4334
subst 23055 0 1 23058 4467
mp 23053 23054 23059
intro 23060
intro 23061
spec 332 266 1749
mp 23052 23063 1749
mp 267 23062 23064
intro 23065
subst 1436 273 0 4353 1749
mp 23052 23066 23067
mp 337 1749 23068
intro 23069
mp 338 23048 23070
intro 23071
dne 23072
intro 23073
gen 23074
intro 23075
imp 867 1139
spec 23077 1 1749
mp 657 23078 2000
intro 23079
gen 23080
mp 22724 23076 23081
intro 23082
gen 23083
intro 23084
gen 23085
mp 22734 22738 23086
mp 22725 22731 23087
mp 1140 22722 23088
intro 23089
imp 1073 304
imp 304 1073
imp 23092 89
imp 23091 23093
= 59 5928
imp 23095 89
all 23096
imp 23097 89
imp 23098 543
imp 543 23098
imp 23100 89
imp 23099 23101
imp 23102 89
imp 5009 23103
imp 4434 716
imp 716 4434
imp 23106 89
imp 23105 23107
imp 23108 89
imp 1107 23109
all 23110
spec 1119 5 1749
spec 23111 17 23112
spec 23104 1 23113
mp 1123 23114 1749
mp 23091 1749 1749
intro 23116
intro 23117
mp 23094 23115 23118
intro 23119
dne 23120
subst 337 69 3304 3361 1749
mp 1073 23121 23122
intro 23123
mp 1124 1749 23124
subst 22813 69 3304 3361 22815
spec 5086 17 5088
mp 304 23127 1749
subst 337 3304 69 23126 23128
intro 23129
mp 1125 23125 23130
intro 23131
intro 23132
gen 23133
gen 23134
gen 23135
mp 1132 23090 23136
intro 23137
spec 53 17 1749
= 59 163
imp 23140 89
all 23141
imp 23142 89
imp 543 1092
imp 304 23144
all 23145
imp 23146 89
imp 1088 23147
imp 23148 89
imp 23149 89
imp 97 23150
imp 23151 89
= 55 127
imp 23153 89
all 23154
imp 23155 89
imp 716 1092
imp 543 23157
all 23158
imp 23159 89
imp 23156 23160
imp 23161 89
imp 23162 89
imp 1088 23163
imp 23164 89
= 59 9438
imp 23166 89
all 23167
imp 23168 89
imp 3007 23169
imp 4434 23170
imp 23165 23171
= 55 142
imp 23173 89
all 23174
imp 23175 89
imp 839 1092
imp 716 23177
all 23178
imp 23179 89
imp 23176 23180
imp 23181 89
imp 23182 89
imp 23156 23183
imp 23184 89
= 59 5505
imp 23186 89
all 23187
imp 23188 89
imp 1068 23189
imp 1073 23190
imp 23185 23191
all 23192
imp 1049 716
imp 839 23194
all 23195
imp 23196 89
imp 1040 23197
imp 23198 89
imp 23199 89
imp 1044 23200
imp 23201 89
imp 1063 1073
imp 1068 23203
imp 23202 23204
all 23205
all 23206
spec 1080 1 1749
spec 1079 5 23208
spec 23207 51 23209
spec 23193 17 23210
spec 23172 1 23211
spec 1103 1 1749
spec 1102 5 23213
mp 1107 23214 1749
mp 23152 23212 23215
= 5496 70
spec 23141 17 1749
subst 22567 70 5496 18638 22569
mp 23217 23218 23219
intro 23220
mp 23143 23216 23221
mp 1111 23222 1749
subst 337 5505 17 23139 23223
intro 23224
mp 1112 1749 23225
spec 5180 5 5181
mp 543 23227 1749
intro 23228
mp 1113 23226 23229
intro 23230
intro 23231
gen 23232
gen 23233
gen 23234
mp 1120 23138 23235
intro 23236
spec 97 5 1749
mp 1088 1749 23238
mp 97 1749 23040
spec 1083 1 1749
spec 1082 51 23241
mp 305 23242 5001
intro 23243
intro 23244
gen 23245
mp 1095 23240 23246
intro 23247
mp 1098 23239 23248
intro 23249
intro 23250
gen 23251
gen 23252
mp 1104 23237 23253
intro 23254
subst 378 5 1 1749 17540
intro 23256
gen 23257
gen 23258
mp 1084 23255 23259
intro 23260
= 59 6007
imp 23262 89
all 23263
imp 23264 89
= 59 3261
imp 23266 89
all 23267
imp 23268 89
= 59 10815
imp 23270 89
all 23271
imp 23272 89
imp 23273 304
imp 23269 23274
all 23275
imp 23276 89
imp 23265 23277
imp 23278 89
imp 23279 89
imp 17130 23280
imp 23281 89
imp 23282 89
all 23283
= 59 16664
imp 23285 89
all 23286
imp 23287 89
imp 23288 717
all 23289
imp 23290 89
imp 304 23291
imp 23292 89
imp 23293 89
imp 23269 23294
imp 23295 89
imp 23296 89
all 23297
imp 23298 89
spec 1021 16501 1749
spec 23299 5821 23300
= 70 5928
imp 23302 89
all 23303
imp 23304 89
= 370 6007
imp 23306 89
all 23307
imp 23308 89
= 370 3216
imp 23310 89
all 23311
imp 23312 89
mp 23279 1749 1749
intro 23314
intro 23315
mp 23281 1749 23316
intro 23317
dne 23318
mp 23276 1749 1749
intro 23320
intro 23321
mp 23278 23319 23322
intro 23323
dne 23324
spec 23275 17 23325
= 1059 1059
spec 23311 765 1749
refl 1059
law 23329
mp 23327 23328 23330
intro 23331
mp 23313 23326 23332
= 1064 1064
spec 23307 142 1749
refl 1064
law 23336
mp 23334 23335 23337
intro 23338
mp 23309 23333 23339
= 370 10814
imp 23341 89
all 23342
imp 23343 89
= 70 10814
imp 23345 89
all 23346
imp 23347 89
imp 378 21022
imp 826 23349
= 768 17
imp 23351 89
all 23352
imp 23353 89
imp 337 17576
imp 23354 23355
all 23356
spec 382 17 1749
spec 23357 5 23358
spec 23350 5928 23359
= 370 10815
imp 23361 89
all 23362
imp 23363 89
= 370 3261
imp 23365 89
all 23366
imp 23367 89
= 59 10978
imp 23369 89
all 23370
imp 23371 89
imp 23372 543
imp 23288 23373
= 70 10815
imp 23375 89
all 23376
imp 23377 89
all 23374
imp 23379 89
imp 23378 23380
= 70 3261
imp 23382 89
all 23383
imp 23384 89
imp 23381 89
imp 23386 89
imp 23385 23387
mp 23386 1749 1749
intro 23389
intro 23390
mp 23388 1749 23391
intro 23392
dne 23393
mp 23379 1749 1749
intro 23395
intro 23396
mp 23381 23394 23397
intro 23398
dne 23399
spec 23374 17 23400
mp 23368 23401 1749
mp 23364 23402 1749
mp 374 23360 23403
= 59 10899
imp 23405 89
all 23406
imp 23407 89
= 3343 1339
imp 23409 89
all 23410
imp 23411 89
imp 337 23412
all 23413
spec 1030 127 1749
spec 23414 1 23415
spec 22759 142 23416
imp 2129 1049
imp 2175 23418
= 768 1045
imp 23420 89
all 23421
imp 23422 89
all 23419
imp 23424 89
imp 23423 23425
= 768 1894
imp 23427 89
all 23428
imp 23429 89
imp 23426 89
imp 23431 89
imp 23430 23432
mp 23431 1749 1749
intro 23434
intro 23435
mp 23433 1749 23436
intro 23437
dne 23438
mp 23424 1749 1749
intro 23440
intro 23441
mp 23426 23439 23442
intro 23443
dne 23444
spec 23419 1 23445
= 16518 3261
imp 23447 89
all 23448
imp 23449 89
imp 22758 337
imp 1762 23451
imp 23412 337
imp 2121 23453
all 23454
spec 1035 127 1749
spec 23455 1 23456
spec 23452 1045 23457
mp 1754 23458 1749
subst 16345 370 5 1749 16347
mp 23385 1749 1749
intro 23461
intro 23462
mp 23388 1749 23463
intro 23464
dne 23465
subst 23288 5 370 23460 23466
mp 23450 23459 23467
mp 2129 23446 23468
= 16518 10815
imp 23470 89
all 23471
imp 23472 89
spec 23452 765 23457
mp 1754 23474 1749
mp 23378 1749 1749
intro 23476
intro 23477
mp 23381 23394 23478
intro 23479
dne 23480
subst 23372 5 370 23460 23481
mp 23473 23475 23482
mp 1049 23469 23483
mp 839 23417 23484
subst 23408 370 5 1749 23485
mp 23348 23404 23486
mp 23344 1749 23487
intro 23488
gen 23489
mp 377 23340 23490
intro 23491
dne 23492
mp 23305 1749 23493
intro 23494
gen 23495
mp 23284 23301 23496
intro 23497
dne 23498
mp 1073 1749 23499
intro 23500
= 1 1069
= 3336 0
spec 49 17 1749
subst 23503 0 5 4351 23504
refl 3304
law 23506
subst 23502 3304 0 23505 23507
spec 102 1 1749
subst 337 0 3304 23508 23509
mp 1073 1749 23510
intro 23511
mp 338 23501 23512
intro 23513
dne 23514
intro 23515
intro 23516
intro 23517
gen 23518
gen 23519
gen 23520
gen 23521
gen 23522
mp 1081 23261 23523
intro 23524
spec 372 1 1749
mp 1754 16543 1749
= 163 17
* 163 208
= 23529 235
* 161 208
* 127 208
= 23531 23532
= 161 127
imp 23533 23534
* 1471 208
= 23536 236
= 1471 5
imp 23537 23538
all 23539
spec 244 163 1749
spec 23540 17 23541
spec 23535 1 23542
= 17267 370
* 161 765
= 23545 1
* 920 5
* 3196 17
= 23548 1
subst 23549 161 1064 16602 1749
* 5 5928
= 1 23548
* 10814 17
= 23553 1
* 127 16501
* 142 1059
= 23556 1
* 5821 142
spec 17240 142 17241
* 163 142
= 23545 10486
refl 23560
law 23562
subst 23561 163 5821 6225 23563
= 1 23545
spec 17269 142 17270
subst 23565 23560 23555 23566 23563
subst 23557 23560 23558 23564 23567
subst 23557 23558 23551 23559 23568
* 127 799
* 142 3308
= 23571 801
refl 23570
law 23573
subst 23572 799 16501 16870 23574
spec 22033 5 22034
subst 23554 23570 23555 23575 23576
subst 23554 23555 23551 23569 23577
= 23548 5496
refl 23547
law 23580
subst 23579 920 5928 11218 23581
subst 23549 6087 23551 23578 23582
subst 23552 23547 23551 23583 23581
subst 23546 23558 23551 23559 23564
subst 23546 23551 23547 23584 23585
subst 23546 23547 1064 23550 23586
subst 23544 142 208 1749 23587
mp 23530 23543 23588
mp 23528 1749 23589
intro 23590
gen 23591
mp 16542 23527 23592
intro 23593
dne 23594
mp 334 23526 23595
intro 23596
mp 374 1749 23597
intro 23598
gen 23599
mp 1026 1749 23600
intro 23601
dne 23602
intro 23603
intro 23604
gen 23605
gen 23606
gen 23607
mp 1036 23525 23608
intro 23609
= 22749 161
imp 23611 89
all 23612
imp 23613 89
spec 23612 1 1749
= 23547 1
* 142 163
= 23617 801
refl 18737
law 23619
subst 23618 70 5 1749 23620
= 1 23617
= 23617 1
* 127 5496
* 142 5821
= 23625 1
* 5 920
= 23627 59
refl 3516
law 23629
subst 23628 868 1069 17342 23630
* 3336 17
spec 16507 17 16508
* 370 17
* 799 127
= 23635 3336
refl 23634
law 23637
subst 23636 370 3336 16513 23638
= 1 23635
spec 16519 17 16525
subst 23640 23634 23624 23641 23638
subst 23626 23634 23632 23639 23642
subst 23626 23632 3516 23633 23643
subst 23626 3516 22906 23631 23644
subst 23618 70 5496 18638 23620
subst 23623 23624 22906 23645 23646
subst 23622 18737 22906 23647 23620
= 6087 1
* 17 3336
= 23555 1
* 5496 127
spec 18662 127 18663
* 70 127
= 23560 6222
refl 23654
law 23656
subst 23655 70 5496 18638 23657
= 1 23560
spec 3328 127 18672
subst 23659 23654 23650 23660 23657
subst 23651 23654 23652 23658 23661
subst 23651 23652 22906 23653 23662
= 23570 370
refl 18726
law 23665
subst 23664 370 3336 16513 23666
spec 17338 1 17339
subst 23649 18726 23650 23667 23668
subst 23649 23650 22906 23663 23669
= 23547 64
refl 1023
law 23672
subst 23671 868 1069 17342 23673
subst 23616 6083 22906 23670 23674
subst 23616 22906 18737 23648 23675
subst 23616 18737 163 23621 23676
mp 1024 23615 23677
intro 23678
mp 23614 1749 23679
intro 23680
gen 23681
mp 336 1749 23682
intro 23683
dne 23684
intro 23685
gen 23686
gen 23687
gen 23688
mp 1031 23610 23689
intro 23690
imp 839 717
all 23692
imp 23693 89
imp 304 23694
imp 23695 89
imp 23696 89
imp 716 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 16444 23702
= 25 142
imp 23704 89
all 23705
imp 23706 89
imp 23707 1016
all 23708
spec 1019 5 1749
spec 23709 5 23710
spec 23703 1 23711
mp 22782 23712 22825
gen 23713
gen 23714
mp 1022 23691 23715
intro 23716
= 25 432
imp 23718 89
all 23719
imp 23720 89
imp 23721 1016
all 23722
all 23723
imp 1019 23724
all 23725
= 25 0
imp 23727 89
all 23728
imp 23729 89
imp 23730 1016
all 23731
all 23732
ind 1019
imp 543 619
all 23735
imp 23736 89
imp 92 23737
imp 23738 89
imp 23739 89
imp 304 23740
imp 23741 89
spec 1014 1 1749
imp 543 543
imp 304 23744
all 23745
imp 23746 89
imp 17535 23747
imp 23748 89
imp 23749 89
imp 337 23750
imp 23751 89
spec 617 5 1749
mp 23730 23753 1749
subst 548 5 0 23754 4350
spec 627 1 1749
subst 23752 0 5 23755 23756
mp 23742 23743 23757
intro 23758
intro 23759
gen 23760
gen 23761
mp 23733 23734 23762
imp 283 307
= 678 17
imp 23765 89
all 23766
imp 23767 89
imp 23768 89
imp 657 23769
imp 23770 89
imp 677 23771
imp 23772 89
imp 23764 23773
imp 23774 89
imp 23775 89
all 23776
spec 710 5 2804
imp 1003 89
all 23779
imp 23780 89
imp 856 89
all 23782
= 8 142
imp 23784 89
all 23785
imp 23786 89
= 25 765
imp 23788 89
all 23789
imp 23790 89
imp 23791 1016
= 25 1045
imp 23793 89
all 23794
imp 23795 89
imp 23796 1016
all 23797
spec 23798 1 1749
spec 23792 17 23799
= 7 472
imp 23801 89
all 23802
imp 23803 89
spec 247 1 1749
spec 246 127 23805
= 128 472
imp 23807 89
all 23808
imp 23809 89
spec 16257 432 16258
mp 23772 1749 1749
intro 23812
intro 23813
mp 23774 1749 23814
intro 23815
dne 23816
imp 1621 89
= 2 127
imp 23819 89
all 23820
imp 23821 89
spec 4065 17 4066
spec 112 17 1749
mp 23822 23823 23824
subst 206 0 17 1749 4071
mp 283 1749 23826
intro 23827
mp 23818 23825 23828
mp 677 23817 23829
mp 657 1749 1749
intro 23831
intro 23832
mp 23770 23830 23833
intro 23834
dne 23835
mp 657 23811 23836
mp 23810 23837 1749
mp 23804 23806 23838
mp 23787 23800 23839
imp 1049 840
all 23841
imp 23842 89
imp 716 23843
imp 23844 89
imp 23845 89
imp 839 23846
imp 23847 89
imp 23848 89
all 23849
imp 23850 89
spec 23849 1 1749
= 17 127
imp 1761 23853
+ 768 127
= 23855 142
imp 23856 89
all 23857
imp 23858 89
imp 23859 89
imp 919 23860
imp 23861 89
imp 4025 23862
imp 23863 89
imp 23854 23864
imp 23865 89
imp 1049 304
imp 716 23867
all 23868
imp 23869 89
imp 839 23870
imp 23871 89
imp 23872 89
imp 543 23873
imp 23874 89
imp 23875 23848
imp 23866 23876
imp 2120 1383
= 184 1045
imp 23879 89
all 23880
imp 23881 89
+ 1341 17
= 23883 765
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
imp 23882 23888
imp 23889 89
imp 4037 23890
imp 23891 89
imp 23878 23892
imp 23893 89
imp 2129 304
imp 543 23895
all 23896
imp 23897 89
imp 1049 23898
imp 23899 89
imp 23900 89
imp 304 23901
imp 23902 89
imp 2129 23867
all 23904
imp 23905 89
imp 839 23906
imp 23907 89
imp 23908 89
imp 1049 23909
imp 23910 89
imp 23903 23911
imp 23894 23912
all 23913
imp 2165 974
= 249 1894
imp 23916 89
all 23917
imp 23918 89
= 184 1894
imp 23920 89
all 23921
imp 23922 89
+ 3477 17
= 23924 127
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
imp 23923 23929
imp 23930 89
imp 23919 23931
imp 23932 89
imp 23915 23933
imp 23934 89
imp 2175 304
imp 543 23936
all 23937
imp 23938 89
imp 2129 23939
imp 23940 89
imp 23941 89
imp 304 23942
imp 23943 89
imp 2175 726
all 23945
imp 23946 89
imp 543 23947
imp 23948 89
imp 23949 89
imp 2129 23950
imp 23951 89
imp 23944 23952
imp 23935 23953
all 23954
all 23955
spec 1008 127 1749
spec 23956 17 23957
spec 23914 5 23958
spec 23877 1 23959
mp 995 23960 1749
mp 856 23961 1749
mp 1003 23852 23962
intro 23963
mp 23851 1749 23964
intro 23965
gen 23966
mp 23783 23840 23967
intro 23968
dne 23969
mp 23781 1749 23970
intro 23971
gen 23972
mp 23777 23778 23973
intro 23974
dne 23975
mp 1016 1749 23976
intro 23977
subst 23752 0 5 4351 23756
mp 23742 23743 23979
intro 23980
mp 1016 1749 23981
intro 23982
mp 338 23978 23983
intro 23984
dne 23985
intro 23986
gen 23987
gen 23988
intro 23989
gen 23990
mp 23726 23763 23991
mp 1020 23717 23992
intro 23993
imp 839 23867
all 23995
imp 23996 89
imp 839 23997
imp 23998 89
imp 23999 89
imp 716 24000
imp 24001 89
imp 24002 23848
imp 1049 717
all 24004
imp 24005 89
imp 304 24006
imp 24007 89
imp 24008 89
imp 839 24009
imp 24010 89
imp 543 23867
all 24012
imp 24013 89
imp 839 24014
imp 24015 89
imp 24016 89
imp 304 24017
imp 24018 89
imp 24011 24019
all 24020
spec 737 17 1749
spec 24021 127 24022
spec 24003 1 24023
= 777 20822
imp 24025 89
all 24026
imp 24027 89
imp 24028 89
all 24029
imp 24030 89
+ 765 1341
= 18592 24032
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
imp 23875 24002
imp 24039 24040
+ 765 3346
= 24042 18493
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
imp 839 23895
all 24050
imp 24051 89
imp 1049 24052
imp 24053 89
imp 24054 89
imp 716 24055
imp 24056 89
imp 24057 23903
imp 24049 24058
all 24059
+ 142 3595
= 24061 18374
imp 24062 89
all 24063
imp 24064 89
imp 24065 89
all 24066
imp 24067 89
imp 716 23936
all 24069
imp 24070 89
imp 2129 24071
imp 24072 89
imp 24073 89
imp 543 24074
imp 24075 89
imp 24076 23944
imp 24068 24077
all 24078
all 24079
spec 861 127 1749
spec 24080 5 24081
spec 24060 17 24082
spec 24041 1 24083
imp 1761 672
+ 768 5
= 24086 142
imp 24087 89
all 24088
imp 24089 89
imp 24090 89
imp 929 24091
imp 24092 89
imp 4025 24093
imp 24094 89
imp 24085 24095
imp 24096 89
= 20831 24032
imp 24098 89
all 24099
imp 24100 89
imp 24101 89
all 24102
imp 24103 89
imp 24097 24104
+ 1045 370
= 753 24106
imp 24107 89
all 24108
imp 24109 89
imp 24110 89
all 24111
imp 24112 89
imp 2080 24113
all 24114
spec 971 17 1749
spec 24115 127 24116
spec 24105 5 24117
mp 995 24118 1749
mp 24031 24084 24119
mp 856 24120 1749
mp 848 24024 24121
intro 24122
intro 24123
gen 24124
gen 24125
gen 24126
gen 24127
mp 1009 23994 24128
intro 24129
imp 283 206
+ 163 1
= 24132 142
imp 24133 89
imp 867 24134
imp 24135 89
imp 24136 89
all 24137
imp 24138 89
imp 677 24139
imp 24140 89
imp 24131 24141
imp 24142 89
imp 24143 89
all 24144
imp 19882 89
all 24146
imp 24147 89
imp 253 24148
imp 24149 89
imp 886 24150
imp 24151 89
imp 24152 89
all 24153
imp 24154 89
spec 894 17 1749
spec 24155 5 24156
+ 765 801
= 800 24158
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
all 24163
imp 24164 89
spec 24163 1 1749
+ 5 70
+ 127 4457
= 24167 24168
spec 963 0 1749
= 753 1
+ 163 17
= 24172 1
+ 142 16328
= 1 24174
= 24174 1
add0 127
law 24177
= 24174 143
refl 24168
law 24180
subst 24179 4457 0 22807 24181
subst 24176 21110 127 24178 24182
subst 24175 24168 127 24183 24181
imp 283 4672
+ 370 17
= 24186 142
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
imp 1249 24191
imp 24192 89
imp 677 24193
imp 24194 89
imp 24185 24195
imp 24196 89
imp 973 277
= 162 765
imp 24199 89
imp 929 24200
imp 24201 89
imp 24202 89
all 24203
imp 24204 89
imp 979 24205
imp 24206 89
imp 24198 24207
imp 24208 89
imp 973 2068
+ 801 5
= 24211 765
imp 24212 89
all 24213
imp 24214 89
imp 24215 89
imp 867 24216
imp 24217 89
imp 979 24218
imp 24219 89
imp 24210 24220
imp 24221 89
imp 24222 24133
imp 24209 24223
imp 1761 277
+ 3308 1
= 24226 1045
imp 24227 89
imp 1864 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
imp 4025 24233
imp 24234 89
imp 24225 24235
imp 24236 89
imp 1761 2222
= 24086 1045
imp 24239 89
all 24240
imp 24241 89
imp 24242 89
imp 929 24243
imp 24244 89
imp 4025 24245
imp 24246 89
imp 24238 24247
imp 24248 89
imp 24249 931
imp 24237 24250
all 24251
= 869 1894
imp 24253 89
imp 867 24254
imp 24255 89
imp 24256 89
all 24257
imp 24258 89
imp 677 24259
imp 24260 89
imp 863 24261
imp 24262 89
imp 283 3933
= 678 1894
imp 24265 89
all 24266
imp 24267 89
imp 24268 89
imp 657 24269
imp 24270 89
imp 677 24271
imp 24272 89
imp 24264 24273
imp 24274 89
= 658 1045
imp 24275 24276
imp 24263 24277
all 24278
all 24279
spec 959 127 1749
spec 24280 17 24281
spec 24252 1 24282
spec 24224 5 24283
mp 24143 24284 1749
mp 24197 24285 1749
subst 24173 127 24168 24184 24286
+ 5496 5
= 1 24172
= 24172 42
refl 696
law 24291
subst 24290 70 5496 18638 24292
subst 24289 696 24288 24293 24292
+ 5 5496
spec 15 5 1749
spec 20799 5496 24296
= 753 25
refl 24167
law 24299
subst 24298 70 5496 18638 24300
subst 24171 24295 24288 24297 24301
subst 24171 24288 696 24294 24302
subst 24171 696 24168 24287 24303
mp 24169 24170 24304
intro 24305
mp 965 24166 24306
intro 24307
mp 24165 1749 24308
intro 24309
gen 24310
mp 24145 24157 24311
intro 24312
dne 24313
intro 24314
gen 24315
gen 24316
gen 24317
mp 972 24130 24318
intro 24319
imp 973 283
= 16411 765
imp 24322 89
imp 929 24323
imp 24324 89
imp 24325 89
all 24326
imp 24327 89
imp 979 24328
imp 24329 89
imp 24321 24330
imp 24331 89
imp 24222 873
imp 24332 24333
imp 979 24334
imp 24249 934
imp 24237 24336
imp 4025 24337
all 24338
imp 24276 89
imp 657 24340
imp 24341 89
imp 24275 24342
imp 24263 24343
imp 677 24344
all 24345
all 24346
spec 953 127 1749
spec 24347 17 24348
spec 24339 5 24349
spec 24335 1 24350
mp 677 24351 23829
mp 880 24352 1749
mp 689 24353 1749
mp 659 1749 1749
intro 24355
intro 24356
mp 661 24354 24357
intro 24358
dne 24359
mp 659 1749 24360
intro 24361
+ 868 5
= 24363 1
mp 673 1749 1749
intro 24365
intro 24366
mp 688 1749 24367
intro 24368
dne 24369
mp 283 24370 1749
spec 3 1 1749
= 24363 13
spec 49 5 1749
= 868 5496
subst 24375 17 0 1749 22815
subst 22805 4490 0 24374 24376
refl 658
law 24378
subst 24373 69 0 24377 24379
subst 24364 2 1 24372 24380
subst 24364 1 127 24371 24381
mp 659 1749 24382
intro 24383
mp 284 24362 24384
intro 24385
dne 24386
intro 24387
intro 24388
gen 24389
gen 24390
gen 24391
gen 24392
mp 960 24320 24393
intro 24394
mp 877 1749 1749
intro 24396
intro 24397
mp 879 1749 24398
intro 24399
dne 24400
mp 677 24401 1749
= 24363 142
imp 24403 89
imp 983 24404
imp 24405 89
= 984 765
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
imp 983 24411
imp 24412 89
imp 919 24408
imp 24414 89
= 16420 1045
imp 24416 89
imp 1864 24417
imp 24418 89
imp 974 89
imp 4867 24420
+ 920 5
= 24422 765
imp 24423 89
imp 22772 24424
imp 24425 89
= 513 1045
imp 24427 89
all 24428
imp 24429 89
+ 3196 17
= 24431 1045
imp 24432 89
imp 24430 24433
imp 24434 89
+ 766 1
= 24436 1045
imp 24437 89
imp 1864 24438
imp 24439 89
= 142 5
imp 24441 937
imp 24442 89
imp 24440 24443
imp 24435 24444
= 473 1894
imp 24446 89
all 24447
imp 24448 89
+ 3198 127
= 24450 1894
imp 24451 89
imp 24449 24452
imp 24453 89
+ 1339 1
= 24455 1894
imp 24456 89
imp 1898 24457
imp 24458 89
= 765 5
imp 24460 21104
imp 24461 89
imp 24459 24462
imp 24454 24463
all 24464
= 513 2171
imp 24466 89
all 24467
imp 24468 89
+ 17220 17
= 24470 2171
imp 24471 89
imp 24469 24472
imp 24473 89
+ 3346 1
= 24475 2171
imp 24476 89
imp 2809 24477
imp 24478 89
= 1045 5
imp 24480 937
imp 24481 89
imp 24479 24482
imp 24474 24483
all 24484
all 24485
= 513 2499
imp 24487 89
all 24488
imp 24489 89
* 2171 127
+ 24491 17
= 24492 2499
imp 24493 89
imp 24490 24494
imp 24495 89
+ 3595 1
= 24497 2499
imp 24498 89
imp 2949 24499
imp 24500 89
imp 24501 939
imp 24496 24502
all 24503
all 24504
all 24505
= 921 2543
imp 24507 89
imp 919 24508
imp 24509 89
= 930 2543
imp 24511 89
imp 929 24512
imp 24513 89
imp 24514 939
imp 24510 24515
all 24516
all 24517
all 24518
all 24519
spec 946 765 1749
spec 24520 142 24521
spec 24506 127 24522
spec 24486 5 24523
spec 24465 1 24524
spec 24445 17 24525
mp 24426 24526 1749
mp 24415 24527 1749
mp 974 1749 1749
intro 24529
intro 24530
mp 24421 24528 24531
intro 24532
dne 24533
subst 24419 5 17 24534 1749
intro 24535
mp 919 1749 1749
mp 24407 24537 1749
intro 24538
mp 24415 24536 24539
mp 925 1749 24540
intro 24541
gen 24542
mp 24409 1749 24543
intro 24544
dne 24545
intro 24546
mp 24410 1749 1749
intro 24548
intro 24549
mp 24412 1749 24550
intro 24551
dne 24552
mp 24410 24547 24553
intro 24554
mp 983 1749 1749
intro 24556
intro 24557
mp 24412 1749 24558
intro 24559
dne 24560
mp 983 24555 24561
intro 24562
imp 973 1383
imp 979 24413
imp 24565 89
imp 24564 24566
mp 24565 1749 1749
intro 24568
intro 24569
mp 24567 1749 24570
intro 24571
dne 24572
mp 979 24573 1749
mp 24413 24563 24574
intro 24575
mp 870 1749 1749
intro 24577
intro 24578
mp 872 1749 24579
intro 24580
dne 24581
mp 870 24576 24582
intro 24583
mp 867 1749 1749
intro 24585
intro 24586
mp 872 1749 24587
intro 24588
dne 24589
mp 867 24584 24590
intro 24591
mp 873 24592 1749
mp 24406 1749 24593
intro 24594
gen 24595
mp 875 24402 24596
intro 24597
dne 24598
intro 24599
intro 24600
intro 24601
gen 24602
gen 24603
gen 24604
gen 24605
mp 954 24395 24606
intro 24607
spec 629 142 1749
= 249 432
imp 24610 89
all 24611
imp 24612 89
= 249 472
imp 24614 89
all 24615
imp 24616 89
imp 20791 257
imp 24617 24618
spec 16457 183 16458
spec 24619 142 24620
imp 112 634
spec 190 0 1749
spec 24622 17 24623
mp 23822 24624 23824
mp 24613 24621 24625
intro 24537
intro 24627
mp 924 1749 24628
intro 24629
dne 24630
mp 919 24626 24631
mp 4025 24609 24632
= 142 17
imp 935 89
imp 24634 24635
imp 24636 89
= 473 6
imp 24638 89
all 24639
imp 24640 89
* 208 142
+ 24642 127
= 24643 1045
imp 24644 89
imp 24641 24645
imp 24646 89
* 208 17
+ 24648 5
= 24649 1045
imp 24650 89
imp 188 24651
imp 24652 89
= 128 765
imp 24654 89
all 24655
imp 24656 89
= 3999 127
imp 24658 89
all 24659
imp 24660 89
= 8 1045
imp 24662 89
all 24663
imp 24664 89
imp 24665 4328
imp 5354 24666
spec 229 142 1749
spec 24667 17 24668
= 513 183
imp 24670 89
all 24671
imp 24672 89
* 6 127
+ 24674 17
= 24675 1894
+ 58 142
= 24677 1894
imp 24678 23787
imp 24676 24679
imp 24673 24680
= 473 432
imp 24682 89
all 24683
imp 24684 89
* 183 5
+ 24686 127
= 24687 2171
* 183 1
+ 24689 765
= 24690 2171
imp 24691 219
imp 24688 24692
imp 24685 24693
all 24694
= 3961 472
imp 24696 89
all 24697
imp 24698 89
* 432 5
+ 24700 142
= 24701 2499
+ 640 17
= 24703 2499
imp 24704 219
imp 24702 24705
imp 24699 24706
all 24707
all 24708
= 902 2543
= 905 2543
imp 24711 219
imp 24710 24712
imp 900 24713
all 24714
all 24715
all 24716
= 902 3761
= 905 3761
imp 24719 219
imp 24718 24720
imp 900 24721
all 24722
all 24723
all 24724
all 24725
spec 914 1045 1749
spec 24726 1 24727
spec 24717 5 24728
spec 24709 127 24729
spec 24695 17 24730
spec 24681 142 24731
mp 188 24732 1749
mp 24650 24733 1749
mp 24644 24734 1749
mp 24661 24669 24735
= 3961 183
imp 24737 89
all 24738
imp 24739 89
* 6 765
+ 24741 142
= 24742 1894
+ 58 17
= 24744 1894
imp 24745 24665
imp 24743 24746
imp 24740 24747
= 3979 432
imp 24749 89
all 24750
imp 24751 89
+ 24686 765
= 24753 2171
+ 24689 127
= 24755 2171
imp 24756 219
imp 24754 24757
imp 24752 24758
all 24759
= 17681 472
imp 24761 89
all 24762
imp 24763 89
+ 24700 1045
= 24765 2499
imp 24766 24705
imp 24764 24767
all 24768
all 24769
spec 24717 127 24728
spec 24770 5 24771
spec 24760 142 24772
spec 24748 17 24773
mp 24641 24774 1749
mp 24644 24775 1749
mp 24650 24776 1749
mp 24657 24736 24777
mp 24634 1749 24778
+ 24642 5
= 24643 24780
= 6284 42
imp 24782 24634
= 15557 13
imp 24784 24460
all 24785
spec 46 127 1749
spec 24786 5 24787
spec 24783 24642 24788
= 24742 1
= 24675 24744
subst 2222 142 17 24778 3541
refl 24649
law 24793
subst 24791 17 142 24792 24794
= 1 24675
subst 24796 24649 1045 1749 24794
subst 4391 24649 24780 24795 24797
subst 24790 1045 24780 24798 1749
mp 24781 24789 24799
mp 935 24779 24800
intro 24801
intro 24802
mp 24650 1749 1749
intro 24804
intro 24805
mp 24652 1749 24806
intro 24807
dne 24808
mp 24650 24803 24809
intro 24810
mp 188 1749 1749
intro 24812
intro 24813
mp 24652 1749 24814
intro 24815
dne 24816
mp 188 24811 24817
intro 24818
+ 3336 17
= 24820 1894
imp 24821 89
imp 1845 24822
imp 24823 89
subst 24824 765 208 1749 1749
mp 24653 24819 24825
intro 24826
mp 24644 1749 1749
intro 24828
intro 24829
mp 24646 1749 24830
intro 24831
dne 24832
mp 24644 24827 24833
intro 24834
mp 24641 1749 1749
intro 24836
intro 24837
mp 24646 1749 24838
intro 24839
dne 24840
mp 24641 24835 24841
intro 24842
+ 10486 142
= 24844 1894
imp 24845 89
imp 3975 24846
imp 24847 89
subst 24848 765 208 1749 1749
mp 24647 24843 24849
mp 24637 1749 24850
intro 24851
gen 24852
mp 16635 24633 24853
intro 24854
dne 24855
intro 24856
intro 24857
gen 24858
gen 24859
gen 24860
gen 24861
gen 24862
gen 24863
mp 947 24608 24864
intro 24865
* 896 17
+ 24867 142
s 24868
+ 24869 1
= 24870 24868
imp 24871 89
all 24872
imp 24873 89
spec 196 902 1749
* 896 5
+ 24876 127
+ 24877 1
= 24878 24868
imp 24879 89
all 24880
imp 24881 89
= 24870 24877
imp 24883 89
all 24884
imp 24885 89
* 3978 127
+ 24887 765
s 24888
+ 24889 1
* 3978 17
+ 24891 142
= 24890 24892
imp 24893 89
all 24894
imp 24895 89
+ 24892 1
= 24897 5
imp 24898 89
all 24899
imp 24900 89
= 24890 5
imp 24902 89
all 24903
imp 24904 89
imp 24901 24905
imp 24896 24906
* 17680 142
+ 24908 1045
s 24909
+ 24910 1
= 24911 17
imp 24912 89
all 24913
imp 24914 89
= 24911 5
imp 24916 89
all 24917
imp 24918 89
imp 123 24919
imp 24915 24920
all 24921
s 902
spec 140 24923 1749
spec 24922 905 24924
spec 24907 902 24925
+ 24867 896
+ 24927 1
= 24928 24877
imp 24929 89
all 24930
imp 24931 89
= 24870 24927
imp 24933 89
all 24934
imp 24935 89
+ 24887 3978
= 24890 24937
imp 24938 89
all 24939
imp 24940 89
+ 24937 1
= 24942 5
imp 24943 89
all 24944
imp 24945 89
imp 24946 24905
imp 24941 24947
+ 901 472
spec 24922 24949 24924
spec 24948 905 24950
+ 24867 472
+ 24952 1
= 24953 24927
imp 24954 89
all 24955
imp 24956 89
= 24870 24952
imp 24958 89
all 24959
imp 24960 89
+ 24887 896
= 24890 24962
imp 24963 89
all 24964
imp 24965 89
+ 24962 1
= 24967 5
imp 24968 89
all 24969
imp 24970 89
imp 24971 24905
imp 24966 24972
+ 901 432
spec 24922 24974 24924
spec 24973 24949 24975
= 24923 24974
= 24869 1
imp 24978 24905
spec 125 24923 1749
spec 24979 24974 24980
= 1 24952
addS 901 127
law 24983
refl 24974
law 24985
subst 24982 24974 24923 24984 24986
mp 24977 24981 24987
mp 24961 24976 24988
+ 24867 1
= 24990 24867
imp 24991 89
all 24992
imp 24993 89
+ 24887 1
= 24995 24887
imp 24996 89
all 24997
imp 24998 89
+ 24887 5
= 24967 25000
imp 25001 89
all 25002
imp 25003 89
imp 3975 25004
imp 24999 25005
+ 24908 1
= 25007 24908
imp 25008 89
all 25009
imp 25010 89
+ 24908 17
+ 25012 1
+ 24908 5
= 25013 25014
imp 25015 89
all 25016
imp 25017 89
imp 123 25018
imp 25011 25019
all 25020
* 3991 765
+ 25022 1
= 25023 127
imp 25024 89
all 25025
imp 25026 89
+ 25022 17
+ 25028 1
= 25029 150
imp 25030 89
all 25031
imp 25032 89
imp 123 25033
imp 25027 25034
all 25035
all 25036
spec 159 901 1749
spec 25037 901 25038
spec 25021 432 25039
spec 25006 472 25040
spec 107 901 1749
mp 24994 25041 25042
mp 900 25043 1749
mp 24957 24989 25044
mp 24936 24951 25045
+ 24876 1
= 25047 24877
imp 25048 89
all 25049
imp 25050 89
= 24928 24876
imp 25052 89
all 25053
imp 25054 89
= 24942 24891
imp 25056 89
all 25057
imp 25058 89
+ 24891 1
= 25060 5
imp 25061 89
all 25062
imp 25063 89
imp 25064 24946
imp 25059 25065
+ 24908 17680
+ 25067 1
= 25068 17
imp 25069 89
all 25070
imp 25071 89
= 25068 5
imp 25073 89
all 25074
imp 25075 89
imp 123 25076
imp 25072 25077
all 25078
spec 140 24949 1749
spec 25079 904 25080
spec 25066 905 25081
* 896 183
+ 25083 1
= 25084 24876
imp 25085 89
all 25086
imp 25087 89
= 24928 25083
imp 25089 89
all 25090
imp 25091 89
* 3978 432
= 24942 25093
imp 25094 89
all 25095
imp 25096 89
+ 25093 1
= 25098 5
imp 25099 89
all 25100
imp 25101 89
imp 25102 24946
imp 25097 25103
* 472 6
spec 25079 25105 25080
spec 25104 904 25106
= 24949 25105
= 24927 1
imp 25109 24946
spec 125 24949 1749
spec 25110 25105 25111
= 1 25083
mulS 472 5
law 25114
refl 25105
law 25116
subst 25113 25105 24949 25115 25117
mp 25108 25112 25118
mp 25092 25107 25119
= 3961 896
imp 25121 89
all 25122
imp 25123 89
= 3979 3978
imp 25125 89
all 25126
imp 25127 89
* 3978 5
= 25098 25129
imp 25130 89
all 25131
imp 25132 89
imp 1845 25133
imp 25128 25134
= 17681 17680
imp 25136 89
all 25137
imp 25138 89
* 17680 17
+ 25140 1
* 17680 5
= 25141 25142
imp 25143 89
all 25144
imp 25145 89
imp 123 25146
imp 25139 25147
all 25148
+ 3991 1
= 25150 127
imp 25151 89
all 25152
imp 25153 89
* 3991 17
+ 25155 1
= 25156 163
imp 25157 89
all 25158
imp 25159 89
imp 123 25160
imp 25154 25161
all 25162
all 25163
spec 172 472 1749
spec 25164 472 25165
spec 25149 6 25166
spec 25135 1 25167
spec 107 472 1749
mp 25124 25168 25169
mp 201 25170 1749
mp 25088 25120 25171
mp 25055 25082 25172
= 905 905
spec 25049 17 1749
refl 905
law 25176
mp 25174 25175 25177
intro 25178
mp 25051 25173 25179
mp 24932 25046 25180
mp 24886 24926 25181
= 905 902
= 24877 1
imp 25184 24901
spec 125 905 1749
spec 25185 902 25186
= 1 24868
refl 902
law 25189
subst 25188 902 765 1749 25190
subst 25184 765 902 25191 1749
mp 25183 25187 25192
mp 24882 25182 25193
mp 24874 24875 25194
intro 25195
imp 219 89
spec 398 1 1749
spec 397 5 25198
mp 25197 25199 1749
mp 201 25196 25200
intro 25201
dne 25202
intro 25203
intro 25204
intro 25205
gen 25206
gen 25207
gen 25208
gen 25209
gen 25210
gen 25211
mp 915 24866 25212
intro 25213
= 658 142
imp 25215 89
imp 657 25216
imp 25217 89
imp 25218 89
all 25219
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
imp 257 25224
spec 670 5 1749
spec 25225 1 25226
mp 257 25227 21426
imp 24145 89
imp 973 206
imp 934 89
all 25231
imp 25232 89
imp 979 25233
imp 25234 89
imp 25230 25235
imp 25236 89
imp 25237 89
all 25238
imp 25239 89
spec 25238 5 1749
imp 873 24332
imp 934 24237
all 25243
imp 24342 24263
all 25245
all 25246
spec 884 127 1749
spec 25247 17 25248
spec 25244 5 25249
spec 25242 1 25250
mp 662 25251 1749
mp 880 25241 25252
intro 25253
mp 25240 1749 25254
intro 25255
gen 25256
mp 664 1749 25257
intro 25258
dne 25259
mp 25229 1749 25260
intro 25261
gen 25262
mp 667 25228 25263
intro 25264
dne 25265
mp 893 1749 25266
intro 25267
= 0 0
imp 206 25269
+ 4455 1
= 25271 17
imp 25272 89
imp 357 25273
imp 25274 89
imp 25275 89
all 25276
imp 25277 89
imp 257 25278
imp 25279 89
imp 25270 25280
imp 25281 89
spec 891 0 1749
intro 4071
mp 25270 1749 25284
mp 257 22545 1749
mp 1291 25286 4335
intro 25287
dne 25288
intro 25289
mp 25279 25285 25290
intro 25291
mp 25282 25283 25292
intro 25293
mp 893 1749 25294
intro 25295
mp 207 25268 25296
intro 25297
dne 25298
gen 25299
gen 25300
mp 895 25214 25301
intro 25302
= 249 183
imp 25304 89
all 25305
imp 25306 89
imp 201 257
imp 25307 25308
spec 16457 208 16458
spec 25309 17 25310
spec 24622 1 24623
mp 112 25312 1853
mp 634 25311 25313
mp 661 1749 23833
intro 25315
dne 25316
mp 657 25314 25317
mp 677 17182 25318
mp 1621 25319 17190
intro 25320
dne 25321
intro 25322
mp 863 1749 25323
spec 874 1 1749
mp 662 25325 1749
intro 25326
intro 25327
mp 877 25324 25328
intro 25329
intro 25330
gen 25331
gen 25332
gen 25333
gen 25334
mp 885 25303 25335
intro 25336
+ 127 69
+ 0 70
= 25338 25339
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
all 25344
imp 25345 89
spec 763 1 1749
spec 762 5 25347
+ 142 69
= 25349 25339
imp 25350 89
all 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
+ 142 70
= 25338 25357
imp 25358 89
all 25359
imp 25360 89
imp 25361 89
all 25362
imp 25363 89
+ 142 163
= 25365 18290
imp 25366 89
all 25367
imp 25368 89
imp 25369 89
all 25370
imp 25371 89
+ 765 163
+ 17 370
= 25373 25374
imp 25375 89
all 25376
imp 25377 89
imp 25378 89
all 25379
imp 25380 89
= 25365 25374
imp 25382 89
all 25383
imp 25384 89
imp 25385 89
all 25386
imp 25387 89
imp 25381 25388
imp 25372 25389
+ 765 799
= 25391 811
imp 25392 89
all 25393
imp 25394 89
imp 25395 89
all 25396
imp 25397 89
= 25391 802
imp 25399 89
all 25400
imp 25401 89
imp 25402 89
all 25403
imp 25404 89
imp 809 25405
imp 25398 25406
all 25407
spec 797 1 1749
spec 796 5 25409
spec 25408 17 25410
spec 25390 0 25411
+ 127 70
= 25349 25413
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
all 25418
imp 25419 89
imp 25381 18297
spec 821 1 1749
spec 820 17 25422
spec 25421 5 25423
imp 21086 25381
imp 5243 25425
= 21052 18356
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
all 25431
imp 25432 89
imp 25433 809
imp 17117 25434
all 25435
spec 831 1 1749
spec 830 127 25437
spec 25436 17 25438
spec 25426 5 25439
mp 845 1749 1749
intro 25441
intro 25442
mp 847 1749 25443
intro 25444
dne 25445
mp 844 25446 17453
intro 25447
dne 25448
mp 716 25440 25449
mp 776 25450 1749
mp 25420 25424 25451
mp 25364 25412 25452
spec 834 1 1749
spec 833 17 25454
mp 847 1749 22489
intro 25456
dne 25457
mp 543 25455 25458
mp 25356 25453 25459
mp 25346 25348 25460
mp 304 1749 25461
mp 716 1749 25449
imp 1049 543
imp 839 25464
all 25465
imp 25466 89
imp 5243 25467
imp 25468 89
imp 25469 89
imp 5035 25470
mp 25469 1749 1749
intro 25472
intro 25473
mp 25471 1749 25474
intro 25475
dne 25476
mp 25466 1749 1749
intro 25478
intro 25479
mp 25468 25477 25480
intro 25481
dne 25482
spec 25465 1 25483
+ 765 69
= 25485 25339
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
all 25490
imp 25491 89
spec 762 127 25347
= 25485 25357
imp 25494 89
all 25495
imp 25496 89
imp 25497 89
all 25498
imp 25499 89
+ 1045 163
= 25501 18290
imp 25502 89
all 25503
imp 25504 89
imp 25505 89
all 25506
imp 25507 89
= 25501 25374
imp 25509 89
all 25510
imp 25511 89
imp 25512 89
all 25513
imp 25514 89
imp 25381 25515
imp 25508 25516
+ 1894 799
= 25518 811
imp 25519 89
all 25520
imp 25521 89
imp 25522 89
all 25523
imp 25524 89
= 25518 802
imp 25526 89
all 25527
imp 25528 89
imp 25529 89
all 25530
imp 25531 89
imp 809 25532
imp 25525 25533
all 25534
spec 796 127 25409
spec 25535 17 25536
spec 25517 0 25537
+ 765 70
= 25349 25539
imp 25540 89
all 25541
imp 25542 89
imp 25543 89
all 25544
imp 25545 89
spec 25421 127 25423
= 70 1045
imp 25548 89
all 25549
imp 25550 89
= 24042 18356
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
all 25556
imp 25557 89
imp 25558 25381
imp 25551 25559
= 370 1894
imp 25561 89
all 25562
imp 25563 89
imp 18390 809
imp 25564 25565
all 25566
spec 830 142 25437
spec 25567 17 25568
spec 25560 127 25569
mp 839 25570 1749
= 18435 18356
imp 25572 89
all 25573
imp 25574 89
imp 25575 89
all 25576
imp 25577 89
+ 17 3346
+ 1045 3477
= 25579 25580
imp 25581 89
all 25582
imp 25583 89
imp 25584 89
all 25585
imp 25586 89
imp 25578 25587
+ 17 3595
= 25589 18374
imp 25590 89
all 25591
imp 25592 89
imp 25593 89
all 25594
imp 25595 89
imp 18390 25596
all 25597
spec 821 142 1749
spec 25598 127 25599
spec 25588 17 25600
mp 1349 25601 1749
mp 24039 25571 25602
mp 25546 25547 25603
mp 25500 25538 25604
mp 543 25455 1749
mp 25356 25605 25606
mp 25492 25493 25607
mp 716 25484 25608
mp 839 25609 1749
intro 25610
intro 25611
gen 25612
mp 850 25463 25613
intro 25614
mp 853 25462 25615
intro 25616
intro 25617
intro 25618
gen 25619
gen 25620
gen 25621
gen 25622
mp 862 25337 25623
intro 25624
= 800 21138
imp 25626 89
all 25627
imp 25628 89
imp 25629 89
all 25630
imp 25631 89
+ 17 16328
= 25633 754
imp 25634 89
all 25635
imp 25636 89
spec 25630 0 1749
+ 5 4457
= 25639 25339
spec 25635 1 1749
= 25633 1
= 163 1
+ 0 163
= 1 25644
= 25644 1
+ 0 5496
spec 3 5496 1749
= 25644 2
refl 25339
law 25650
subst 25649 70 5496 18638 25651
subst 25646 25647 5496 25648 25652
subst 25645 25339 5496 25653 25651
subst 25643 5496 25339 25654 18638
subst 936 70 25339 25655 22570
= 25633 25
refl 25639
law 25658
subst 25657 4457 0 22807 25659
subst 25642 21216 5 21219 25660
subst 25642 5 25339 25656 25661
mp 25640 25641 25662
intro 25663
mp 25637 25638 25664
intro 25665
mp 25632 1749 25666
intro 25667
gen 25668
mp 336 1749 25669
intro 25670
dne 25671
intro 25672
gen 25673
gen 25674
mp 835 25625 25675
intro 25676
+ 142 3477
= 24042 25678
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
+ 1045 3595
+ 765 3596
= 25686 25687
imp 25688 89
all 25689
imp 25690 89
imp 25691 89
all 25692
imp 25693 89
* 1894 868
+ 765 25695
= 25696 25678
imp 25697 89
all 25698
imp 25699 89
spec 25692 69 1749
* 1045 69
+ 142 25702
+ 127 3344
= 25703 25704
spec 25698 70 1749
= 25696 1
* 3334 5
+ 142 25708
* 21373 17
+ 765 25710
= 25711 1
+ 127 3343
* 21373 5
+ 142 25714
= 25715 1
+ 16995 127
* 1894 163
+ 142 25718
= 1 25719
= 25719 1
+ 127 16995
spec 6285 16995 6286
= 25719 143
= 25718 1
* 1045 5496
* 1894 5821
= 25727 1
* 5 21373
= 25729 59
spec 16879 17 16880
refl 16980
law 25732
subst 25730 3334 3322 25731 25733
* 3313 17
* 5 1894
* 25736 1
* 5 3477
= 25737 25738
spec 85 1045 15408
spec 25739 17 25740
* 1341 17
* 3346 127
= 25743 3336
spec 16879 1 16880
refl 25742
law 25746
subst 25744 1341 3313 25745 25747
= 1 25743
* 3595 1
* 2171 59
= 25750 25751
all 25752
spec 86 1045 1749
spec 25753 1 25754
spec 3349 17 25755
subst 25749 25742 25726 25756 25747
subst 25728 25742 25735 25748 25757
subst 25728 25735 16980 25741 25758
subst 25728 16980 16995 25734 25759
= 25718 3477
refl 3344
law 25762
subst 25761 70 5496 18638 25763
subst 25725 25726 16995 25760 25764
refl 25704
law 25766
subst 25724 3344 16995 25765 25767
subst 25721 25722 25717 25723 25768
subst 25720 25704 25717 25769 25767
= 25715 143
= 25714 1
* 18898 5
= 25773 1
* 17 3313
* 127 25736
= 25776 1
* 5496 1045
spec 18662 1045 18663
* 70 1045
* 163 1894
= 25781 3652
refl 25780
law 25783
subst 25782 70 5496 18638 25784
= 1 25781
spec 3328 1045 18672
subst 25786 25780 25775 25787 25784
subst 25777 25780 25778 25785 25788
subst 25777 25778 16995 25779 25789
* 127 3346
= 25791 370
refl 3324
law 25793
subst 25792 1341 3313 25745 25794
* 127 3477
= 18901 25796
spec 16592 1045 16593
spec 25797 1 25798
subst 25774 3324 25775 25795 25799
subst 25774 25775 16995 25790 25800
= 25714 64
refl 3343
law 25803
subst 25802 3334 3322 25731 25804
subst 25772 3323 16995 25801 25805
refl 25713
law 25807
subst 25771 3343 16995 25806 25808
subst 25716 25722 25717 25723 25809
subst 25716 25717 25704 25770 25810
+ 142 64
= 18592 25812
= 1 21373
refl 3334
law 25815
subst 25814 3334 765 1749 25816
subst 25813 765 3334 25817 18698
subst 18693 25713 25704 25811 25818
subst 18754 769 25704 25819 1749
+ 765 5496
= 25711 25821
refl 25709
law 25823
subst 25822 3334 765 1749 25824
subst 25712 767 25704 25820 25825
* 5 3322
+ 25827 142
= 1 25711
+ 142 25827
spec 15558 25827 15559
= 25711 3999
= 25710 1
* 3322 5
* 18898 17
= 25835 1
* 17 16231
* 127 16560
= 25838 1
* 3304 1045
spec 18727 1045 18728
* 69 1045
* 868 1894
= 25843 3652
refl 25842
law 25845
subst 25844 69 3304 3361 25846
= 1 25843
spec 18738 1045 18739
subst 25848 25842 25837 25849 25846
subst 25839 25842 25840 25847 25850
subst 25839 25840 25827 25841 25851
* 17 1339
* 127 18462
= 25854 370
spec 16879 5 16880
refl 25853
law 25857
subst 25855 1339 16231 25856 25858
spec 25797 5 25798
subst 25836 25853 25837 25859 25860
subst 25836 25837 25827 25852 25861
= 25710 5496
refl 25708
law 25864
subst 25863 3334 3322 25731 25865
subst 25833 25834 25827 25862 25866
subst 25832 25708 25827 25867 25824
subst 25712 25830 25828 25831 25868
subst 25829 25709 25828 25869 25824
= 25696 3999
= 25695 1
* 1045 3304
* 1894 1069
= 25874 1
* 5 3334
* 17 21373
= 25877 70
refl 25876
law 25879
subst 25878 3334 3322 25731 25880
* 16231 17
spec 16886 17 16887
* 1339 17
* 18462 127
= 25885 3336
refl 25884
law 25887
subst 25886 1339 16231 25856 25888
= 1 25885
* 18462 1
* 1894 70
= 25891 25892
spec 25753 5 25754
spec 25893 17 25894
subst 25890 25884 25873 25895 25888
subst 25875 25884 25882 25889 25896
subst 25875 25882 25876 25883 25897
subst 25875 25876 25827 25881 25898
= 25695 3477
refl 25702
law 25901
subst 25900 69 3304 3361 25902
subst 25872 25873 25827 25899 25903
refl 25703
law 25905
subst 25871 25702 25827 25904 25906
subst 25707 25830 25828 25831 25907
subst 25707 25828 25709 25870 25908
subst 25707 25709 25704 25826 25909
mp 25705 25706 25910
intro 25911
mp 25700 25701 25912
intro 25913
mp 25694 1749 25914
intro 25915
gen 25916
mp 772 1749 25917
intro 25918
dne 25919
mp 25685 1749 25920
intro 25921
gen 25922
mp 775 1749 25923
intro 25924
dne 25925
mp 21198 1749 25926
intro 25927
gen 25928
mp 825 1749 25929
intro 25930
dne 25931
intro 25932
intro 25933
gen 25934
gen 25935
gen 25936
gen 25937
mp 832 25677 25938
intro 25939
spec 24037 1 1749
= 802 800
spec 24026 5 1749
+ 142 3308
= 1 25944
refl 800
law 25946
subst 25945 800 802 1749 25947
mp 25942 25943 25948
intro 25949
mp 24028 25941 25950
intro 25951
mp 24039 1749 25952
intro 25953
gen 25954
mp 805 1749 25955
intro 25956
dne 25957
mp 24031 1749 25958
intro 25959
gen 25960
mp 808 1749 25961
intro 25962
dne 25963
intro 25964
gen 25965
gen 25966
gen 25967
mp 822 25940 25968
intro 25969
= 1340 20832
imp 25971 89
all 25972
imp 25973 89
imp 25974 89
all 25975
imp 25976 89
= 18435 25678
imp 25978 89
all 25979
imp 25980 89
imp 25981 89
all 25982
imp 25983 89
= 18454 25687
imp 25985 89
all 25986
imp 25987 89
imp 25988 89
all 25989
imp 25990 89
+ 2171 4282
+ 1045 18402
= 25992 25993
imp 25994 89
all 25995
imp 25996 89
imp 25997 89
all 25998
imp 25999 89
* 2171 148
+ 1894 26001
= 26002 25687
imp 26003 89
all 26004
imp 26005 89
spec 25998 150 1749
* 1894 150
+ 1045 26008
* 1894 25
+ 142 26010
= 26009 26011
spec 26004 25 1749
= 26002 1
+ 21374 3346
* 2171 142
+ 1894 26016
* 2171 17
+ 26017 26018
= 26019 1
+ 765 18462
+ 26021 3346
+ 1045 24491
+ 26023 26018
= 26024 1
+ 24042 18462
+ 1045 26018
+ 26027 24491
= 26028 1
+ 25678 18462
+ 18511 24491
= 26031 1
+ 16560 142
+ 3652 26033
* 2171 150
+ 765 26035
= 1 26036
= 26036 1
+ 3652 16560
+ 142 26039
* 5 2171
+ 26041 16566
+ 765 26042
= 26043 1
+ 142 16560
+ 3652 26045
+ 765 16566
+ 26041 26047
+ 26041 1
= 26048 26049
spec 15558 16560 15559
refl 26046
law 26052
subst 26050 26045 26033 26051 26053
+ 765 26049
+ 26041 3999
= 26055 26056
spec 11257 3652 11258
spec 26057 16560 26058
subst 26044 26046 26034 26054 26059
= 26036 3999
= 26035 1
* 1894 42
* 2171 1236
= 26064 1
+ 3477 18462
+ 3595 24491
= 26067 1
+ 3652 18462
+ 26041 24491
= 26070 26049
spec 16830 17 16831
refl 26069
law 26073
subst 26071 18462 16560 26072 26074
+ 1 24491
= 26067 26076
spec 16830 1 16831
refl 26066
law 26079
subst 26077 3477 3652 26078 26080
subst 26068 26069 26039 26075 26081
* 2499 8
+ 4282 18402
= 26083 26084
all 26085
spec 74 1894 1749
spec 26086 1 26087
spec 3598 17 26088
subst 26065 26066 26039 26082 26089
= 26035 3596
refl 26010
law 26092
subst 26091 25 42 20803 26093
subst 26062 26063 26039 26090 26094
refl 26011
law 26096
subst 26061 26010 26039 26095 26097
subst 26038 26040 26034 26060 26098
subst 26037 26011 26034 26099 26097
+ 3652 142
+ 26101 16560
+ 26041 765
+ 26103 16566
= 26104 1
+ 26103 1
= 26106 26056
* 17 2499
+ 26108 5
+ 26109 1
+ 26108 8
= 26110 26111
all 26112
spec 23 3652 1749
spec 26113 142 26114
spec 26107 16560 26115
subst 26105 26046 26034 26054 26116
+ 26101 18462
+ 26103 24491
= 26119 26106
refl 26118
law 26121
subst 26120 18462 16560 26072 26122
= 26031 26076
= 18511 1
+ 142 3652
spec 15558 3652 15559
= 18511 3999
refl 25678
law 26129
subst 26128 3477 3652 26078 26130
subst 26125 26126 26101 26127 26131
refl 26030
law 26133
subst 26124 25678 26101 26132 26134
subst 26032 26118 26102 26123 26135
subst 26032 26102 26034 26117 26136
subst 26032 26034 26011 26100 26137
= 26028 26076
refl 26026
law 26140
subst 26139 24042 25678 1749 26141
subst 26029 26030 26011 26138 26142
+ 16560 765
+ 25736 26144
= 1 26028
+ 25736 765
+ 26147 16560
* 17 2171
+ 26149 1045
+ 26150 16566
= 26151 1
+ 765 16560
+ 25736 26153
+ 1045 16566
+ 26149 26155
+ 26149 1
= 26156 26157
spec 11267 16560 11268
refl 26154
law 26160
subst 26158 26153 26144 26159 26161
+ 26150 1
+ 26149 5350
= 26163 26164
* 127 2499
+ 26166 5
+ 26167 1
+ 26166 8
= 26168 26169
all 26170
spec 23 25736 1749
spec 26171 765 26172
spec 26165 16560 26173
subst 26152 26154 26145 26162 26174
+ 26147 18462
+ 26150 24491
= 26177 26163
refl 26176
law 26179
subst 26178 18462 16560 26072 26180
= 26027 1
+ 765 25736
spec 11267 25736 11268
= 26027 5350
spec 16830 5 16831
refl 24042
law 26187
subst 26185 3346 25736 26186 26188
subst 26182 26183 26147 26184 26189
subst 26139 24042 26147 26190 26141
subst 26029 26176 26148 26181 26191
subst 26029 26148 26145 26175 26192
subst 26146 26026 26145 26193 26141
+ 26144 25736
+ 16566 1045
+ 26196 26149
= 26197 1
+ 16560 26147
+ 16566 26157
+ 16566 1
+ 26149 26201
= 26200 26202
* 142 2499
+ 26204 8
+ 26204 1
+ 5 26206
= 26205 26207
all 26208
spec 34 16560 1749
spec 26209 25736 26210
spec 26203 765 26211
+ 16560 26183
+ 1045 26149
+ 16566 26214
= 26215 26201
refl 26213
law 26217
subst 26216 26183 26147 26184 26218
+ 26196 1
+ 16566 5350
= 26220 26221
+ 26204 5
+ 26223 1
= 26224 26205
all 26225
spec 23 16560 1749
spec 26226 765 26227
spec 26222 25736 26228
subst 26198 26213 26199 26219 26229
subst 26198 26199 26145 26212 26230
+ 26144 3346
+ 26196 26018
= 26233 26220
refl 26232
law 26235
subst 26234 3346 25736 26186 26236
+ 1 26018
= 26024 26238
= 26023 1
= 26023 5350
refl 26021
law 26242
subst 26241 18462 16560 26072 26243
subst 26240 26153 26144 26159 26244
refl 26022
law 26246
subst 26239 26021 26144 26245 26247
subst 26025 26232 26195 26237 26248
subst 26025 26195 26145 26231 26249
subst 26025 26145 26026 26194 26250
subst 26025 26026 26011 26143 26251
= 26019 26238
refl 26015
law 26254
subst 26253 21374 26021 1749 26255
subst 26020 26022 26011 26252 26256
+ 18898 1045
+ 25736 26258
= 1 26019
+ 26258 25736
* 142 2171
+ 26262 1894
+ 26263 26149
= 26264 1
+ 25736 1045
+ 18898 26266
+ 26262 26157
+ 26262 1
+ 26149 26269
= 26268 26270
* 765 2499
+ 26272 8
+ 26272 1
+ 5 26274
= 26273 26275
all 26276
spec 34 18898 1749
spec 26277 25736 26278
spec 26271 1045 26279
+ 1045 25736
+ 18898 26281
+ 1894 26149
+ 26262 26283
= 26284 26269
+ 1 1894
= 3590 26286
spec 15 1045 1749
spec 26287 25736 26288
refl 26282
law 26290
subst 26285 26281 26266 26289 26291
+ 26263 1
+ 26262 3590
= 26293 26294
+ 26272 5
+ 26296 1
= 26297 26273
all 26298
spec 23 18898 1749
spec 26299 1045 26300
spec 26295 25736 26301
subst 26265 26282 26267 26292 26302
subst 26265 26267 26259 26280 26303
+ 26258 3346
+ 26263 26018
= 26306 26293
refl 26305
law 26308
subst 26307 3346 25736 26186 26309
= 26017 1
+ 1045 18898
spec 26287 18898 26288
= 26017 3590
spec 16830 127 16831
refl 21374
law 26316
subst 26314 21373 18898 26315 26317
subst 26311 26312 26258 26313 26318
subst 26253 21374 26258 26319 26255
subst 26020 26305 26261 26310 26320
subst 26020 26261 26259 26304 26321
subst 26260 26015 26259 26322 26255
+ 25736 18898
+ 1045 26324
+ 26149 26262
+ 1894 26326
= 26327 1
+ 25736 26312
+ 1894 26262
+ 26149 26330
= 26331 26157
refl 26329
law 26333
subst 26332 26312 26258 26313 26334
+ 1894 26157
+ 26149 3590
= 26336 26337
+ 2171 8
+ 5 15614
= 26339 26340
all 26341
spec 34 1045 1749
spec 26342 25736 26343
spec 26338 18898 26344
subst 26328 26329 26259 26335 26345
= 26002 3590
= 26001 1
* 1894 1236
* 2171 1188
= 26350 1
+ 3346 21373
+ 26018 26016
= 26353 1
+ 25736 21373
+ 26149 26016
= 26356 26157
refl 26355
law 26358
subst 26357 21373 18898 26315 26359
+ 1 26016
= 26353 26361
refl 26352
law 26363
subst 26362 3346 25736 26186 26364
subst 26354 26355 26324 26360 26365
* 2171 25
+ 26018 3596
= 26367 26368
spec 26086 5 26087
spec 26369 127 26370
subst 26351 26352 26324 26366 26371
= 26001 3596
refl 26008
law 26374
subst 26373 150 1236 9325 26375
subst 26348 26349 26324 26372 26376
refl 26009
law 26378
subst 26347 26008 26324 26377 26379
subst 26014 26325 26259 26346 26380
subst 26014 26259 26015 26323 26381
subst 26014 26015 26011 26257 26382
mp 26012 26013 26383
intro 26384
mp 26006 26007 26385
intro 26386
mp 26000 1749 26387
intro 26388
gen 26389
mp 25681 1749 26390
intro 26391
dne 26392
mp 25991 1749 26393
intro 26394
gen 26395
mp 25684 1749 26396
intro 26397
dne 26398
mp 25984 1749 26399
intro 26400
gen 26401
mp 772 1749 26402
intro 26403
dne 26404
mp 25977 1749 26405
intro 26406
gen 26407
mp 775 1749 26408
intro 26409
dne 26410
intro 26411
intro 26412
gen 26413
gen 26414
gen 26415
gen 26416
mp 798 25970 26417
intro 26418
+ 127 161
= 801 26420
imp 26421 89
all 26422
imp 26423 89
= 801 161
imp 26425 89
all 26426
imp 26427 89
= 768 6238
imp 26429 89
all 26430
imp 26431 89
imp 26432 22748
imp 17576 26433
= 1341 18
imp 26435 89
all 26436
imp 26437 89
= 1341 17
imp 26439 89
all 26440
imp 26441 89
imp 26438 26442
imp 21064 26443
all 26444
spec 751 127 1749
spec 26445 17 26446
spec 26434 163 26447
= 163 163
spec 26426 5 1749
mp 26449 26450 17323
intro 26451
mp 26428 26448 26452
= 370 753
spec 26422 1 1749
= 799 1
= 1 26420
refl 753
law 26458
subst 26457 753 754 1749 26459
+ 0 799
= 1 26461
= 26461 1
+ 0 3336
spec 3 3336 1749
= 26461 2
refl 754
law 26467
subst 26466 370 3336 16513 26468
subst 26463 26464 3336 26465 26469
subst 26462 754 3336 26470 26468
subst 26456 3336 754 26471 16513
subst 26456 754 753 26460 26472
mp 26454 26455 26473
intro 26474
mp 26424 26453 26475
mp 826 1749 26476
intro 26477
gen 26478
mp 757 1749 26479
intro 26480
dne 26481
mp 374 1749 26482
intro 26483
gen 26484
mp 760 1749 26485
intro 26486
dne 26487
intro 26488
gen 26489
gen 26490
mp 764 26419 26491
intro 26492
= 370 20851
imp 26494 89
all 26495
imp 26496 89
= 801 18
imp 26498 89
all 26499
imp 26500 89
imp 26501 21022
imp 17430 26502
= 768 18
imp 26504 89
all 26505
imp 26506 89
imp 26507 17576
imp 23354 26508
all 26509
spec 746 17 1749
spec 26510 1 26511
spec 26503 5 26512
mp 378 26513 1749
spec 20799 1 24296
subst 21022 8 13 26515 1749
mp 26497 26514 26516
intro 26517
intro 26518
gen 26519
gen 26520
gen 26521
mp 752 26493 26522
intro 26523
= 768 127
imp 26525 89
all 26526
imp 26527 89
+ 5723 1
= 26529 142
imp 26530 89
all 26531
imp 26532 89
spec 102 142 1749
subst 21064 0 17 17190 26534
intro 26535
= 128 0
imp 26537 89
all 26538
imp 26539 89
spec 617 17 1749
+ 0 142
= 6291 26542
imp 26543 89
all 26544
imp 26545 89
+ 0 5
= 6294 26547
imp 26548 89
all 26549
imp 26550 89
= 143 0
imp 26552 89
all 26553
imp 26554 89
imp 26551 26555
= 8553 18
imp 26557 89
all 26558
imp 26559 89
imp 26560 16394
all 26561
spec 181 17 1749
spec 26562 0 26563
spec 26556 127 26564
= 26529 26542
imp 26566 89
all 26567
imp 26568 89
= 6291 5723
imp 26570 89
all 26571
imp 26572 89
= 20954 5744
imp 26574 89
all 26575
imp 26576 89
+ 5744 1
= 26578 5
imp 26579 89
all 26580
imp 26581 89
imp 26582 20966
imp 26577 26583
+ 0 127
spec 20979 1209 20980
spec 26584 26585 26586
= 1190 1209
= 6203 1
imp 26589 20966
spec 125 1190 1749
spec 26590 1209 26591
= 1 5723
refl 1209
law 26594
subst 26593 1209 1190 6304 26595
mp 26588 26592 26596
mp 26573 26587 26597
= 143 26542
imp 26599 89
all 26600
imp 26601 89
= 26578 765
imp 26603 89
all 26604
imp 26605 89
imp 4003 26582
imp 26606 26607
+ 5766 1
= 26609 17
imp 26610 89
all 26611
imp 26612 89
= 26609 5
imp 26614 89
all 26615
imp 26616 89
imp 123 26617
imp 26613 26618
all 26619
spec 140 1209 1749
spec 26620 127 26621
spec 26608 26585 26622
mp 26533 26623 1749
= 127 26585
imp 4453 4003
spec 125 127 1749
spec 26626 26585 26627
= 1 26542
spec 3 127 1749
refl 26585
law 26631
subst 26629 26585 127 26630 26632
mp 26625 26628 26633
mp 26602 26624 26634
mp 26569 26598 26635
mp 26546 26565 26636
mp 26540 26541 26637
mp 283 26536 26638
intro 26639
= 24436 142
imp 26641 89
all 26642
imp 26643 89
= 26529 766
imp 26645 89
all 26646
imp 26647 89
= 26578 3334
imp 26649 89
all 26650
imp 26651 89
+ 3334 1
= 26653 5
imp 26654 89
all 26655
imp 26656 89
imp 26657 26582
imp 26652 26658
spec 26620 801 26621
spec 26659 127 26660
= 1209 801
= 5723 1
imp 26663 26582
spec 125 1209 1749
spec 26664 801 26665
= 1 766
refl 801
law 26668
subst 26667 801 1209 1749 26669
mp 26662 26666 26670
mp 26648 26661 26671
= 24226 142
imp 26673 89
all 26674
imp 26675 89
= 24436 3308
imp 26677 89
all 26678
imp 26679 89
= 26653 3310
imp 26681 89
all 26682
imp 26683 89
+ 3310 1
= 26685 5
imp 26686 89
all 26687
imp 26688 89
imp 26689 26657
imp 26684 26690
+ 21373 1
= 26692 17
imp 26693 89
all 26694
imp 26695 89
= 26692 5
imp 26697 89
all 26698
imp 26699 89
imp 123 26700
imp 26696 26701
all 26702
spec 140 801 1749
spec 26703 799 26704
spec 26691 127 26705
= 5350 1045
imp 26707 89
all 26708
imp 26709 89
= 26653 1339
imp 26711 89
all 26712
imp 26713 89
imp 123 26714
imp 26710 26715
= 3590 1894
imp 26717 89
all 26718
imp 26719 89
+ 18462 1
= 26721 3346
imp 26722 89
all 26723
imp 26724 89
imp 123 26725
imp 26720 26726
all 26727
= 15614 127
imp 26729 89
all 26730
imp 26731 89
+ 26018 1
= 26733 163
imp 26734 89
all 26735
imp 26736 89
imp 123 26737
imp 26732 26738
all 26739
all 26740
spec 172 142 1749
spec 26741 142 26742
spec 26728 1 26743
spec 26716 5 26744
spec 107 142 1749
mp 20992 26745 26746
imp 5562 16099
spec 221 5 1749
spec 26748 1 26749
mp 215 26750 1749
mp 219 26747 26751
mp 26680 26706 26752
= 799 127
= 3308 1
imp 26755 26689
spec 125 799 1749
spec 26756 127 26757
mp 26754 26758 1749
mp 26676 26753 26759
mp 26644 26672 26760
mp 26533 26640 26761
mp 26528 1749 26762
intro 26763
= 1341 142
imp 26765 89
all 26766
imp 26767 89
spec 26766 1 1749
= 20822 5723
= 19563 6284
= 1339 142
imp 26771 26772
+ 1 18462
= 26774 13
= 18462 5
imp 26775 26776
all 26777
spec 46 768 1749
spec 26778 127 26779
spec 26773 142 26780
= 1340 1
+ 3310 1339
= 26783 1
* 1045 150
= 26785 1
= 26785 1341
refl 22696
law 26788
subst 26787 25 5 1749 26789
subst 26786 766 5723 1749 26790
= 1 26785
* 1045 128
+ 3310 1341
= 26793 26794
spec 3480 17 3481
spec 26795 1 26796
subst 26792 22696 22697 26797 26789
subst 26784 22696 5723 26791 26798
= 1340 19563
refl 20822
law 26801
subst 26800 142 3308 17042 26802
subst 26782 22697 5723 26799 26803
mp 26770 26781 26804
mp 26525 26769 26805
intro 26806
mp 26768 1749 26807
intro 26808
gen 26809
mp 122 1749 26810
intro 26811
dne 26812
mp 26528 1749 26813
intro 26814
mp 215 26764 26815
intro 26816
dne 26817
mp 26528 1749 26818
intro 26819
gen 26820
mp 22674 1749 26821
intro 26822
dne 26823
mp 17430 1749 26824
intro 26825
gen 26826
mp 373 1749 26827
intro 26828
dne 26829
intro 26830
intro 26831
gen 26832
gen 26833
gen 26834
mp 747 26524 26835
intro 26836
mp 722 1749 1749
intro 26838
intro 26839
mp 724 1749 26840
intro 26841
dne 26842
intro 5194
mp 721 26843 26844
intro 26845
dne 26846
mp 304 1749 26847
mp 724 1749 22489
intro 26849
dne 26850
mp 543 1749 26851
imp 716 543
imp 839 26853
all 26854
imp 26855 89
imp 5081 26856
imp 26857 89
imp 26858 89
imp 5035 26859
mp 26858 1749 1749
intro 26861
intro 26862
mp 26860 1749 26863
intro 26864
dne 26865
mp 26855 1749 1749
intro 26867
intro 26868
mp 26857 26866 26869
intro 26870
dne 26871
spec 26854 1 26872
mp 716 26873 1749
mp 543 26874 1749
intro 26875
intro 26876
gen 26877
mp 728 26852 26878
intro 26879
mp 731 26848 26880
intro 26881
intro 26882
gen 26883
gen 26884
gen 26885
mp 738 26837 26886
intro 26887
imp 689 89
all 26889
imp 26890 89
imp 24222 89
all 26892
imp 26893 89
spec 26892 1 1749
imp 873 24222
imp 934 24249
all 26897
imp 24342 24275
all 26899
all 26900
spec 693 127 1749
spec 26901 17 26902
spec 26898 5 26903
spec 26896 1 26904
mp 662 26905 1749
mp 689 26895 26906
intro 26907
mp 26894 1749 26908
intro 26909
gen 26910
mp 664 1749 26911
intro 26912
dne 26913
mp 26891 1749 26914
intro 26915
gen 26916
mp 667 25228 26917
intro 26918
dne 26919
mp 710 1749 26920
intro 26921
= 5 5
imp 206 26923
+ 59 17
= 26925 17
imp 26926 89
all 26927
imp 26928 89
imp 26929 89
imp 201 26930
imp 26931 89
imp 257 26932
imp 26933 89
imp 26924 26934
imp 26935 89
spec 708 5 1749
intro 4350
mp 26924 1749 26938
mp 26933 26939 25290
intro 26940
mp 26936 26937 26941
intro 26942
mp 710 1749 26943
intro 26944
mp 207 26922 26945
intro 26946
dne 26947
gen 26948
gen 26949
mp 712 26888 26950
intro 26951
mp 673 1749 25323
mp 657 1749 25317
spec 680 5 1749
mp 661 1749 24357
intro 26956
dne 26957
mp 659 26955 26958
intro 26959
mp 682 26954 26960
intro 26961
intro 26962
mp 686 26953 26963
intro 26964
intro 26965
gen 26966
gen 26967
gen 26968
gen 26969
mp 694 26952 26970
intro 26971
spec 629 1 1749
mp 257 26973 1749
imp 24139 89
all 26975
imp 26976 89
imp 24148 89
all 26978
imp 26979 89
subst 548 5 208 1749 4350
+ 24689 5
= 26982 142
imp 26983 89
all 26984
imp 26985 89
imp 26986 89
imp 1813 26987
imp 26988 89
imp 26989 89
all 26990
spec 652 1 1749
spec 651 17 26992
+ 24700 1
= 26994 765
imp 26995 89
imp 23804 26996
imp 26997 89
imp 26998 89
all 26999
imp 27000 89
imp 27001 89
all 27002
imp 27003 89
= 7 896
imp 27005 89
all 27006
imp 27007 89
+ 901 1
= 27009 1045
imp 27010 89
imp 27008 27011
imp 27012 89
imp 27013 89
all 27014
imp 27015 89
imp 27016 89
all 27017
imp 27018 89
spec 27017 1 1749
imp 1991 26984
imp 27021 89
spec 26999 5 1749
mp 1991 1749 1749
mp 26983 27024 1749
intro 27025
mp 27022 27023 27026
intro 27027
mp 27001 27020 27028
intro 27029
mp 27019 1749 27030
intro 27031
gen 27032
mp 26985 1749 27033
intro 27034
dne 27035
intro 27036
mp 26986 1749 1749
intro 27038
intro 27039
mp 26988 1749 27040
intro 27041
dne 27042
mp 26986 27037 27043
intro 27044
mp 1813 1749 1749
intro 27046
intro 27047
mp 26988 1749 27048
intro 27049
dne 27050
mp 1813 27045 27051
intro 27052
mp 26989 27053 1749
mp 27004 1749 27054
intro 27055
gen 27056
mp 26991 26993 27057
intro 27058
dne 27059
subst 26980 208 5 26981 27060
mp 26977 1749 27061
intro 27062
gen 27063
mp 211 26974 27064
intro 27065
dne 27066
intro 27067
gen 27068
gen 27069
mp 671 26972 27070
intro 27071
= 641 183
imp 27073 89
all 27074
imp 27075 89
imp 27076 89
imp 639 27077
imp 27078 89
imp 27079 89
all 27080
imp 27081 89
imp 651 27082
all 27083
= 26982 0
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
imp 1813 27089
imp 27090 89
imp 27091 89
all 27092
imp 27093 89
ind 651
+ 58 0
= 27096 0
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
imp 634 27101
imp 27102 89
spec 27092 0 1749
spec 634 1 1749
mp 634 1749 27105
* 208 0
+ 27107 0
= 27108 0
spec 27098 0 1749
* 6 0
+ 27111 0
= 27112 1
mul0 208
law 27114
add0 27107
law 27116
subst 27113 27107 0 27115 27117
mp 27109 27110 27118
intro 27119
mp 27100 27106 27120
intro 27121
mp 27103 27104 27122
intro 27123
mp 27094 27095 27124
+ 904 5
= 27126 432
imp 27127 89
all 27128
imp 27129 89
imp 27130 89
imp 23804 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
mp 645 1749 1749
intro 27137
intro 27138
mp 647 1749 27139
intro 27140
dne 27141
* 896 1
+ 27143 5
= 27144 472
imp 27145 89
all 27146
imp 27147 89
imp 27148 89
imp 27008 27149
imp 27150 89
imp 27151 89
all 27152
imp 27153 89
= 6 432
imp 27155 89
s 183
+ 27157 1
= 27158 472
imp 27159 89
all 27160
imp 27161 89
+ 904 183
= 27163 432
imp 27164 89
all 27165
imp 27166 89
imp 27167 89
imp 27162 27168
imp 27169 89
spec 27152 6 1749
= 184 472
imp 27172 89
all 27173
imp 27174 89
= 183 1
imp 27176 89
= 438 5
imp 27178 89
all 27179
imp 27180 89
imp 27177 27181
imp 1845 27182
spec 225 6 1749
spec 27183 432 27184
mp 27175 27185 1749
mp 27156 27186 1749
mp 27162 1749 27187
+ 640 6
= 27189 183
spec 27165 1 1749
+ 901 183
= 27192 1
s 641
+ 901 17
s 27195
= 27196 208
refl 27194
law 27198
subst 27197 641 17 1749 27199
addS 640 5
law 27201
subst 27193 27194 183 27200 27202
mp 27190 27191 27203
intro 27204
mp 27167 27188 27205
intro 27206
mp 27170 27171 27207
intro 27208
mp 27154 1749 27209
intro 27210
+ 904 0
= 27212 432
imp 27213 89
all 27214
imp 27215 89
imp 27216 89
imp 24617 27217
imp 27218 89
spec 27152 0 1749
spec 634 127 1749
mp 24617 1749 27221
* 432 208
+ 27223 0
= 27224 183
spec 27214 208 1749
+ 25105 0
= 27227 1
+ 640 432
= 24949 1
+ 64 1
+ 64 183
= 27231 27232
= 1 472
= 1 183
refl 6
law 27236
subst 27235 6 432 1749 27237
refl 432
law 27239
subst 27234 432 6 27238 27240
+ 58 6
refl 27242
law 27243
subst 27233 6 432 27241 27244
subst 27230 27189 183 27203 27245
mulS 432 1
law 27247
add0 27223
law 27249
subst 27228 27223 27229 27248 27250
subst 27228 27229 183 27246 27251
mp 27225 27226 27252
intro 27253
mp 27216 27222 27254
intro 27255
mp 27219 27220 27256
intro 27257
mp 27154 1749 27258
intro 27259
mp 27156 27211 27260
intro 27261
dne 27262
mp 27154 1749 27263
intro 27264
gen 27265
mp 644 27142 27266
intro 27267
dne 27268
intro 27269
mp 639 1749 1749
intro 27271
intro 27272
mp 647 1749 27273
intro 27274
dne 27275
mp 639 27270 27276
mp 27136 1749 27277
intro 27278
gen 27279
mp 650 1749 27280
intro 27281
dne 27282
intro 27283
gen 27284
mp 27084 27125 27285
gen 27286
mp 653 27072 27287
intro 27288
gen 25313
mp 635 27289 27290
intro 27291
spec 213 1 1749
mp 207 27293 25288
intro 27294
gen 27295
mp 630 27292 27296
intro 27297
mp 102 1749 23509
spec 92 1 1749
mp 92 1749 27300
intro 1749
intro 27302
gen 27303
mp 621 27301 27304
intro 27305
mp 624 27299 27306
intro 27307
gen 27308
mp 628 27298 27309
intro 27310
spec 229 1 1749
spec 228 0 27312
mp 616 27313 1749
mp 112 27314 1853
intro 27315
gen 27316
mp 618 27311 27317
intro 27318
= 801 868
imp 27320 89
all 27321
imp 27322 89
* 127 64
= 27324 69
spec 27321 64 1749
* 142 3304
= 27327 1
* 370 5
* 799 17
= 27330 5496
refl 27329
law 27332
subst 27331 370 17 1749 27333
= 1 27330
spec 16519 5 16525
subst 27335 27329 27324 27336 27333
subst 27328 27329 69 27334 27337
mp 27325 27326 27338
intro 27339
mp 27323 1749 27340
intro 27341
gen 27342
mp 373 1749 27343
intro 27344
dne 27345
intro 27346
gen 27347
gen 27348
gen 27349
mp 613 27319 27350
intro 27351
imp 716 527
imp 313 27353
all 27354
imp 27355 1585
spec 589 5 1749
spec 27356 1 27357
spec 21450 1 1749
mp 304 5103 1749
intro 27360
mp 592 17459 27361
intro 27362
mp 595 27359 27363
intro 27364
mp 21452 1749 27365
intro 27366
intro 27367
intro 27368
gen 27369
mp 584 27358 27370
mp 587 1749 27371
intro 27372
dne 27373
intro 27374
mp 599 1749 27375
intro 5003
mp 582 1749 26844
intro 27378
dne 27379
mp 304 27377 27380
intro 27381
mp 582 1749 22489
intro 27383
dne 27384
mp 543 27382 27385
intro 27386
mp 592 1749 1749
intro 27388
intro 27389
mp 594 1749 27390
intro 27391
dne 27392
mp 592 27387 27393
intro 27394
mp 594 1749 17461
intro 27396
dne 27397
mp 313 27395 27398
intro 27399
mp 595 27400 1749
mp 1155 1749 27401
intro 27402
gen 27403
mp 597 1749 27404
intro 27405
dne 27406
intro 27407
mp 600 27376 27408
intro 27409
gen 27410
gen 27411
mp 605 27352 27412
intro 27413
spec 580 1 1749
mp 306 27415 1749
imp 839 16192
imp 313 27417
spec 27418 1 1749
mp 313 27419 1749
imp 378 337
imp 5081 27421
spec 381 5 17579
spec 27422 127 27423
mp 304 27424 1749
mp 5035 27425 1749
mp 716 27420 27426
spec 27422 17 27423
mp 304 27428 1749
mp 5081 27429 1749
mp 543 27427 27430
intro 27431
mp 575 1749 26844
intro 27433
dne 27434
mp 304 27432 27435
intro 27436
mp 575 1749 17461
intro 27438
dne 27439
mp 313 27437 27440
intro 27441
mp 576 27442 1749
mp 89 1749 27443
intro 27444
gen 27445
mp 578 27416 27446
intro 27447
dne 27448
intro 27449
dne 27450
intro 27451
intro 27452
gen 27453
intro 27454
gen 27455
gen 27456
mp 590 27414 27457
intro 27458
imp 357 580
all 27460
all 27461
imp 1813 580
spec 27461 208 1749
spec 27463 1 27464
mp 1809 27465 1817
gen 27466
intro 27467
all 27463
imp 27461 27469
all 27470
imp 1827 580
all 27472
ind 27461
mp 27473 27474 1859
spec 368 1 1749
mp 300 27476 21431
mp 314 27477 1749
imp 22742 89
imp 657 580
spec 27480 1 1749
mp 357 27481 1749
mp 300 4988 1749
mp 1257 27483 4996
intro 27484
mp 306 27482 27485
imp 16196 89
spec 16195 1 1749
mp 543 17459 27430
intro 27489
mp 22740 27488 27490
intro 27491
intro 27492
mp 304 27493 27435
intro 27494
mp 313 27495 27440
intro 27496
mp 576 27497 1749
mp 27487 1749 27498
intro 27499
gen 27500
mp 578 27486 27501
intro 27502
dne 27503
intro 27504
mp 357 1749 1749
intro 27506
intro 27507
mp 359 1749 27508
intro 27509
dne 27510
mp 357 27505 27511
intro 27512
mp 359 1749 4991
intro 27514
dne 27515
mp 300 27513 27516
intro 27517
mp 360 1749 1749
intro 27519
intro 27520
mp 362 1749 27521
intro 27522
dne 27523
mp 360 27518 27524
intro 27525
mp 362 1749 26844
intro 27527
dne 27528
mp 304 27526 27529
intro 27530
mp 363 27531 1749
mp 27479 1749 27532
intro 27533
gen 27534
mp 365 27478 27535
intro 27536
dne 27537
mp 579 1749 27538
intro 27539
imp 92 89
imp 313 27541
imp 27542 89
spec 577 1 1749
mp 92 17459 27300
intro 27545
mp 27543 27544 27546
intro 27547
mp 579 1749 27548
intro 27549
mp 314 27540 27550
intro 27551
dne 27552
mp 579 1749 27553
intro 27554
= 1263 5
imp 27556 89
all 27557
imp 27558 89
imp 27559 89
imp 574 27560
imp 27561 89
spec 577 295 1749
mp 574 1749 1749
spec 102 295 1749
subst 27559 0 1 4335 27565
mp 27559 27564 27566
intro 27567
mp 27562 27563 27568
intro 27569
mp 579 1749 27570
intro 27571
mp 207 27555 27572
intro 27573
dne 27574
intro 27575
intro 27576
imp 867 580
spec 27578 1 1749
mp 657 27579 2000
intro 27580
gen 27581
mp 27461 27577 27582
intro 27583
gen 27584
intro 27585
gen 27586
mp 27471 27475 27587
mp 27462 27468 27588
mp 581 27459 27589
intro 27590
= 8 51
imp 27592 89
all 27593
imp 27594 89
imp 567 89
imp 27595 27596
imp 300 27597
all 27598
* 295 295
= 19696 27600
imp 27601 89
all 27602
imp 27603 89
= 19696 406
imp 27605 89
all 27606
imp 27607 89
imp 219 27596
imp 300 27609
all 27610
imp 27611 574
imp 27608 27612
imp 563 27613
spec 558 295 1749
spec 27614 51 27615
mp 563 27616 18057
= 19852 27600
spec 27602 51 1749
= 1 27600
= 27600 1
* 3062 3062
= 27622 1
* 51 3062
+ 27624 27624
= 27625 1
+ 3062 27624
= 27627 3072
= 27624 1
+ 389 389
= 27630 1
+ 51 389
= 27632 249
refl 27632
law 27634
subst 27633 389 51 9525 27635
+ 1 389
= 27630 27637
refl 27630
law 27639
subst 27638 389 51 9525 27640
subst 27631 27632 3062 27636 27641
spec 9532 51 9533
subst 27629 27630 3062 27642 27643
refl 27627
law 27645
subst 27628 27624 3062 27644 27646
+ 1 27624
= 27625 27648
refl 27625
law 27650
subst 27649 27624 3062 27644 27651
subst 27626 27627 19834 27647 27652
spec 3438 3062 3444
subst 27623 27625 19834 27653 27654
subst 27623 19834 3064 19835 27655
* 3062 295
= 27657 3436
refl 27657
law 27659
subst 27658 295 3062 3142 27660
= 27600 5431
refl 27600
law 27663
subst 27662 295 3062 3142 27664
subst 27621 27657 27622 27661 27665
subst 27621 27622 3064 27656 27666
subst 27620 27600 3064 27667 27664
subst 19855 3064 27600 27668 19860
mp 27618 27619 27669
intro 27670
mp 27604 27617 27671
= 296 51
imp 27673 89
all 27674
imp 27675 89
spec 196 51 1749
spec 22395 1 22396
spec 22394 51 27678
mp 300 27679 1749
mp 27595 27680 1749
mp 27676 27677 27681
intro 27682
intro 27683
intro 27684
gen 27685
mp 27599 27672 27686
mp 574 27591 27687
intro 27688
all 16155
imp 27690 544
imp 300 27691
all 27692
imp 27693 89
imp 466 27694
imp 27695 89
imp 554 27696
imp 27696 554
imp 27698 89
imp 27697 27699
spec 538 5 1749
mp 27698 1749 1749
intro 27702
intro 27703
mp 27700 27701 27704
intro 27705
dne 27706
mp 466 1749 1749
imp 16099 16192
imp 300 27709
spec 27710 1 1749
mp 300 27711 1749
imp 1845 89
imp 27713 16099
spec 402 5 1749
spec 27714 1 27715
imp 16118 89
all 27717
spec 454 17 1749
* 432 432
+ 27720 1
= 27721 142
imp 27722 89
all 27723
imp 27724 89
= 473 27720
imp 27726 89
all 27727
imp 27728 89
= 3961 5586
imp 27730 89
all 27731
imp 27732 89
+ 5586 1
= 27734 5
imp 27735 89
all 27736
imp 27737 89
imp 27738 3975
imp 27733 27739
spec 3990 1608 3992
spec 27740 127 27741
mp 27729 27742 1749
= 27721 273
imp 27744 89
all 27745
imp 27746 89
= 27734 285
imp 27748 89
all 27749
imp 27750 89
= 504 5
imp 27752 89
all 27753
imp 27754 89
imp 27755 27738
imp 27751 27756
* 896 896
+ 27758 1
= 27759 17
imp 27760 89
all 27761
imp 27762 89
= 27759 5
imp 27764 89
all 27765
imp 27766 89
imp 123 27767
imp 27763 27768
all 27769
spec 140 1608 1749
spec 27770 266 27771
spec 27757 127 27772
= 27734 69
imp 27774 89
all 27775
imp 27776 89
imp 20791 27777
imp 20787 27778
= 3961 127
imp 27780 89
all 27781
imp 27782 89
= 24990 163
imp 27784 89
all 27785
imp 27786 89
imp 123 27787
imp 27783 27788
all 27789
= 3979 127
imp 27791 89
all 27792
imp 27793 89
= 25060 163
imp 27795 89
all 27796
imp 27797 89
imp 123 27798
imp 27794 27799
all 27800
all 27801
spec 172 183 1749
spec 27802 1 27803
spec 27790 183 27804
spec 27779 1 27805
imp 136 20791
imp 477 27807
= 3961 17
imp 27809 89
all 27810
imp 27811 89
imp 123 3975
imp 27812 27813
all 27814
spec 140 183 1749
spec 27815 5 27816
spec 27808 1 27817
mp 1841 27818 1749
imp 16135 136
spec 27820 1 1749
mp 16118 27821 1749
mp 123 27819 27822
mp 1845 27806 27823
mp 1845 27824 27823
mp 27747 27773 27825
mp 16111 1749 1749
intro 27827
intro 27828
mp 16117 1749 27829
intro 27830
dne 27831
mp 16111 27826 27832
mp 27725 27743 27833
mp 5336 5337 27834
mp 89 1749 27835
intro 27836
gen 27837
mp 27718 27719 27838
intro 27839
dne 27840
intro 27841
mp 400 27716 27842
mp 219 27712 27843
mp 543 27844 1749
intro 27845
intro 27846
intro 27847
gen 27848
mp 27693 27708 27849
intro 27850
mp 27696 27707 27851
intro 27852
intro 27853
intro 27854
gen 27855
gen 27856
mp 559 27689 27857
intro 27858
mp 300 1749 4994
imp 520 89
all 27861
spec 454 5 1749
imp 17103 89
imp 1845 314
imp 16296 27865
imp 378 27866
spec 470 5 1749
spec 27867 17 27868
mp 5081 27869 1749
mp 466 27870 1749
imp 201 1845
imp 24673 27872
spec 20794 208 20795
spec 27873 17 27874
imp 136 1995
spec 190 5 1749
spec 27876 1 27877
spec 16119 1 1749
mp 520 27879 1749
mp 123 27878 27880
mp 188 27875 27881
imp 16118 867
spec 502 17 1749
mp 16296 27884 17109
spec 27883 1 27885
mp 520 27886 1749
mp 657 27882 27887
mp 1249 27871 27888
mp 27864 27889 1749
mp 89 1749 27890
intro 27891
gen 27892
mp 27862 27863 27893
intro 27894
dne 27895
intro 27896
intro 27897
intro 27898
gen 27899
mp 530 27860 27900
intro 27901
intro 27902
mp 534 1749 27903
mp 300 27476 1749
mp 314 27905 1749
all 16136
imp 27907 16192
imp 300 27908
spec 27909 1 1749
spec 341 1 1749
spec 340 17 27911
= 64 17
spec 541 5 1749
= 3304 1
subst 10672 59 64 15416 15506
subst 27915 59 17 1749 27916
mp 27913 27914 27917
intro 27918
mp 543 27912 27919
mp 16296 17186 1749
mp 677 17182 27921
mp 1621 27922 17190
intro 27923
mp 284 27920 27924
mp 206 27925 16361
intro 27926
mp 3054 16323 27927
mp 257 21423 27928
imp 1845 937
spec 204 5 1749
spec 27930 17 27931
mp 1249 27932 1749
subst 17532 51 1 4996 5510
subst 10672 59 5 27934 15506
subst 936 59 17 1749 27935
mp 974 27933 27936
intro 27937
mp 305 27938 21428
intro 27939
mp 4985 27929 27940
mp 300 27910 27941
= 5092 765
imp 27943 89
all 27944
imp 27945 89
imp 27946 27820
= 504 1045
imp 27948 89
all 27949
imp 27950 89
= 412 1045
imp 27952 89
all 27953
imp 27954 89
= 3979 406
imp 27956 89
all 27957
imp 27958 89
imp 27959 89
imp 27955 27960
imp 27961 89
imp 27962 123
imp 27951 27963
all 27964
spec 524 127 1749
spec 27965 5 27966
spec 27947 1 27967
all 871
imp 27969 89
= 504 868
imp 27971 89
all 27972
imp 27973 89
= 5092 920
imp 27975 89
all 27976
imp 27977 89
= 16411 5
imp 27979 89
all 27980
imp 27981 89
= 5092 5
imp 27983 89
all 27984
imp 27985 89
imp 27982 27986
imp 27978 27987
= 5579 17
imp 27989 89
all 27990
imp 27991 89
= 5579 5
imp 27993 89
all 27994
imp 27995 89
imp 123 27996
imp 27992 27997
all 27998
spec 140 273 1749
spec 27999 69 28000
spec 27988 127 28001
= 128 142
imp 28003 89
all 28004
imp 28005 89
= 5092 799
imp 28007 89
all 28008
imp 28009 89
imp 136 28010
imp 28006 28011
= 143 765
imp 28013 89
all 28014
imp 28015 89
= 162 766
imp 28017 89
all 28018
imp 28019 89
imp 123 28020
imp 28016 28021
all 28022
= 24226 163
imp 28024 89
all 28025
imp 28026 89
imp 123 28027
imp 24661 28028
all 28029
all 28030
spec 172 5 1749
spec 28031 17 28032
spec 28023 5 28033
spec 28012 5 28034
imp 132 89
imp 16255 89
imp 28037 23787
spec 221 17 1749
spec 28038 5 28039
mp 28036 28040 1749
mp 1013 28035 28041
mp 22782 28042 22825
mp 27974 28002 28043
= 69 127
imp 22805 27982
spec 125 69 1749
spec 28046 127 28047
mp 28045 28048 1749
mp 27970 28044 28049
mp 16154 27968 28050
mp 16118 28051 1749
intro 28052
gen 28053
mp 27690 27942 28054
mp 543 28055 27919
mp 89 1749 28056
intro 28057
all 16119
spec 27909 5 1749
mp 466 28060 1749
= 5579 765
imp 28062 89
all 28063
imp 28064 89
imp 16135 16255
imp 28065 28066
spec 27965 17 27966
spec 28067 1 28068
= 5092 868
imp 28070 89
all 28071
imp 28072 89
= 5579 920
imp 28074 89
all 28075
imp 28076 89
imp 27982 27996
imp 28077 28078
= 5594 17
imp 28080 89
all 28081
imp 28082 89
= 5594 5
imp 28084 89
all 28085
imp 28086 89
imp 123 28087
imp 28083 28088
all 28089
spec 140 285 1749
spec 28090 69 28091
spec 28079 127 28092
= 5579 799
imp 28094 89
all 28095
imp 28096 89
imp 16255 28097
imp 4021 28098
= 24226 766
imp 28100 89
all 28101
imp 28102 89
imp 123 28103
imp 20992 28104
all 28105
= 26653 163
imp 28107 89
all 28108
imp 28109 89
imp 123 28110
imp 21004 28111
all 28112
all 28113
spec 172 17 1749
spec 28114 17 28115
spec 28106 17 28116
spec 28099 5 28117
mp 16444 28118 16465
mp 132 28119 1749
mp 28073 28093 28120
mp 27970 28121 28049
mp 16107 28069 28122
mp 16118 28123 1749
intro 28124
gen 28125
mp 28059 28061 28126
mp 5081 28127 1749
mp 89 1749 28128
intro 28129
mp 215 28058 28130
intro 28131
dne 28132
mp 89 1749 28133
intro 28134
gen 28135
mp 303 1749 28136
intro 28137
dne 28138
intro 28139
mp 357 28140 27511
intro 28141
mp 300 28142 27516
intro 28143
mp 360 28144 27524
intro 28145
mp 304 28146 27529
intro 28147
mp 363 28148 1749
mp 89 1749 28149
intro 28150
gen 28151
mp 365 27906 28152
intro 28153
dne 28154
intro 28155
dne 28156
intro 28157
mp 530 1749 1749
intro 28159
intro 28160
mp 532 1749 28161
intro 28162
dne 28163
mp 530 28158 28164
intro 28165
mp 532 1749 4991
intro 28167
dne 28168
mp 300 28166 28169
intro 28170
mp 533 28171 1749
intro 28172
mp 535 27904 28173
intro 28174
gen 28175
mp 539 27859 28176
intro 28177
spec 402 1 1749
spec 401 5 28179
= 513 127
imp 28181 89
all 28182
imp 28183 89
spec 196 17 1749
+ 406 1
= 28186 127
imp 28187 89
all 28188
imp 28189 89
= 473 1608
imp 28191 89
all 28192
imp 28193 89
+ 1608 1
= 28195 5
imp 28196 89
all 28197
imp 28198 89
imp 28199 20791
imp 28194 28200
* 208 208
spec 27815 28202 27816
spec 28201 17 28203
mp 517 1749 1749
intro 28205
intro 28206
mp 519 1749 28207
intro 28208
dne 28209
mp 517 28204 28210
= 28186 285
imp 28212 89
all 28213
imp 28214 89
= 28195 1377
imp 28216 89
all 28217
imp 28218 89
imp 27986 28199
imp 28219 28220
= 27721 17
imp 28222 89
all 28223
imp 28224 89
= 27721 5
imp 28226 89
all 28227
imp 28228 89
imp 123 28229
imp 28225 28230
all 28231
spec 140 28202 1749
spec 28232 273 28233
spec 28221 17 28234
= 28195 163
imp 28236 89
all 28237
imp 28238 89
imp 201 28239
imp 1249 28240
* 432 17
+ 28242 1
= 28243 799
imp 28244 89
all 28245
imp 28246 89
imp 123 28247
imp 5547 28248
all 28249
* 472 17
+ 28251 1
= 28252 163
imp 28253 89
all 28254
imp 28255 89
imp 123 28256
imp 477 28257
all 28258
all 28259
spec 172 208 1749
spec 28260 5 28261
spec 28250 208 28262
spec 28241 5 28263
mp 357 28264 1749
mp 357 28265 1749
mp 28215 28235 28266
mp 508 28267 1749
mp 28190 28211 28268
mp 28184 28185 28269
intro 28270
mp 358 28180 28271
intro 28272
intro 28273
gen 28274
gen 28275
gen 28276
mp 525 28178 28277
intro 28278
imp 520 657
imp 16296 28280
spec 499 5 1749
spec 28281 1 28282
mp 466 28283 1749
mp 431 28284 1749
intro 28285
gen 28286
intro 28287
gen 28288
mp 503 28279 28289
intro 28290
= 504 17
imp 28292 89
all 28293
imp 28294 89
= 184 285
imp 28296 89
all 28297
imp 28298 89
= 513 1377
imp 28300 89
all 28301
imp 28302 89
imp 27986 1845
imp 28303 28304
spec 20794 273 20795
spec 28305 5 28306
spec 495 5 1749
mp 466 28308 1749
mp 28299 28307 28309
= 504 273
imp 28311 89
all 28312
imp 28313 89
= 5092 285
imp 28315 89
all 28316
imp 28317 89
imp 27755 27986
imp 28318 28319
spec 27999 266 28000
spec 28320 5 28321
= 5092 69
imp 28323 89
all 28324
imp 28325 89
imp 136 28326
imp 132 28327
spec 28031 1 28032
spec 170 5 28329
spec 28328 1 28330
mp 123 28331 1749
mp 123 28332 1749
mp 28314 28322 28333
mp 424 1749 1749
intro 28335
intro 28336
mp 430 1749 28337
intro 28338
dne 28339
mp 424 28334 28340
mp 28295 28310 28341
mp 20873 20874 28342
intro 28343
mp 215 5565 28344
intro 28345
intro 28346
gen 28347
gen 28348
mp 500 28291 28349
intro 28350
s 3419
+ 28352 1
= 28353 273
imp 28354 89
all 28355
imp 28356 89
= 7 28352
imp 28358 89
all 28359
imp 28360 89
= 184 16272
imp 28362 89
all 28363
imp 28364 89
= 16273 5
imp 28366 89
all 28367
imp 28368 89
imp 28369 201
imp 28365 28370
s 55
spec 1848 28372 1849
spec 28371 266 28373
= 208 28372
= 6 1
imp 28376 201
spec 125 208 1749
spec 28377 28372 28378
= 1 28352
= 28352 1
= 1 20661
= 20661 1
s 4901
s 21216
= 28385 208
add0 1
law 28387
refl 28384
law 28389
subst 28386 4901 1 28388 28390
addS 1 0
law 28392
subst 28383 28384 208 28391 28393
refl 6302
law 28395
subst 28382 6302 208 28394 28396
= 28352 208
refl 28372
law 28399
subst 28398 55 1 4880 28400
subst 28381 208 6302 28397 28401
subst 28381 6302 249 20665 28402
subst 28380 28372 249 28403 28400
subst 28376 6302 249 20665 28397
subst 28376 249 28372 28404 28405
mp 28375 28379 28406
mp 28361 28374 28407
= 16273 285
imp 28409 89
all 28410
imp 28411 89
imp 27755 28369
imp 28412 28413
= 22784 17
imp 28415 89
all 28416
imp 28417 89
= 22784 5
imp 28419 89
all 28420
imp 28421 89
imp 123 28422
imp 28418 28423
all 28424
spec 140 28372 1749
spec 28425 266 28426
spec 28414 266 28427
= 16273 69
imp 28429 89
all 28430
imp 28431 89
imp 123 28432
imp 253 28433
imp 466 28434
spec 16305 1 16306
spec 16304 1 28436
spec 28435 1 28437
mp 300 28438 1749
mp 300 22547 1749
mp 257 28439 28440
mp 107 28441 16366
mp 28357 28428 28442
= 266 266
imp 4329 27755
spec 125 266 1749
spec 28445 266 28446
mp 28444 28447 3943
mp 416 28443 28448
mp 28357 28408 28449
intro 28450
gen 28451
mp 496 28351 28452
intro 28453
= 479 28251
imp 28455 89
all 28456
imp 28457 89
s 1471
+ 28459 1
* 896 127
= 28460 28461
imp 28462 89
all 28463
imp 28464 89
+ 28461 1
= 28466 5
imp 28467 89
all 28468
imp 28469 89
= 28460 5
imp 28471 89
all 28472
imp 28473 89
imp 28470 28474
imp 28465 28475
s 11204
+ 28477 1
= 28478 17
imp 28479 89
all 28480
imp 28481 89
= 28478 5
imp 28483 89
all 28484
imp 28485 89
imp 123 28486
imp 28482 28487
all 28488
s 163
spec 140 28490 1749
spec 28489 24700 28491
spec 28476 70 28492
+ 161 51
+ 28494 1
= 28495 28251
imp 28496 89
all 28497
imp 28498 89
= 479 28494
imp 28500 89
all 28501
imp 28502 89
+ 1471 51
= 28460 28504
imp 28505 89
all 28506
imp 28507 89
+ 28504 1
= 28509 5
imp 28510 89
all 28511
imp 28512 89
imp 28513 28474
imp 28508 28514
+ 163 51
spec 28489 28516 28491
spec 28515 24700 28517
= 28490 28516
= 478 1
imp 28520 28474
spec 125 28490 1749
spec 28521 28516 28522
+ 51 5821
= 1 28494
= 28494 1
+ 5821 51
+ 1 1064
= 5975 28528
spec 15 5821 1749
spec 28529 51 28530
= 28494 6302
refl 28516
law 28533
subst 28532 163 5821 6225 28534
subst 28526 28527 28524 28531 28535
subst 28525 28516 28524 28536 28534
s 5821
+ 1064 51
= 1 28539
= 28539 1
+ 5821 0
s 28542
+ 1064 0
s 28544
= 28545 208
add0 5821
law 28547
refl 28543
law 28549
subst 28546 28542 5821 28548 28550
addS 5821 0
law 28552
subst 28541 28543 28538 28551 28553
refl 28527
law 28555
subst 28540 28527 28538 28554 28556
= 478 208
refl 28490
law 28559
subst 28558 163 5821 6225 28560
subst 28520 28538 28527 28557 28561
subst 28520 28527 28524 28531 28562
subst 28520 28524 28516 28537 28563
mp 28519 28523 28564
mp 28503 28518 28565
+ 161 17
+ 28567 1
= 28568 28251
imp 28569 89
all 28570
imp 28571 89
= 28495 28567
imp 28573 89
all 28574
imp 28575 89
+ 1471 127
= 28509 28577
imp 28578 89
all 28579
imp 28580 89
+ 28577 1
= 28582 5
imp 28583 89
all 28584
imp 28585 89
imp 28586 28513
imp 28581 28587
+ 11204 51
+ 28589 1
= 28590 17
imp 28591 89
all 28592
imp 28593 89
= 28590 5
imp 28595 89
all 28596
imp 28597 89
imp 123 28598
imp 28594 28599
all 28600
+ 163 5
spec 140 28516 1749
spec 28601 28602 28603
spec 28588 24700 28604
= 162 161
imp 28606 89
all 28607
imp 28608 89
+ 1471 1
= 28610 1471
imp 28611 89
all 28612
imp 28613 89
+ 1471 5
= 28509 28615
imp 28616 89
all 28617
imp 28618 89
imp 257 28619
imp 28614 28620
+ 11204 1
= 28622 11204
imp 28623 89
all 28624
imp 28625 89
+ 11204 17
+ 28627 1
+ 11204 5
= 28628 28629
imp 28630 89
all 28631
imp 28632 89
imp 123 28633
imp 28626 28634
all 28635
+ 16825 1
= 28637 127
imp 28638 89
all 28639
imp 28640 89
+ 16825 17
+ 28642 1
= 28643 150
imp 28644 89
all 28645
imp 28646 89
imp 123 28647
imp 28641 28648
all 28649
all 28650
spec 159 163 1749
spec 28651 163 28652
spec 28636 51 28653
spec 28621 5 28654
spec 107 163 1749
mp 28609 28655 28656
mp 253 28657 1749
mp 28576 28605 28658
= 28602 24700
= 28567 1
imp 28661 28586
spec 125 28602 1749
spec 28662 24700 28663
+ 5 5821
= 1 28251
= 28251 1
* 6267 5
* 15553 17
= 28669 1
+ 3419 163
+ 4038 161
= 28672 1
+ 5 163
+ 17 161
= 28675 25
refl 28674
law 28677
subst 28676 163 5821 6225 28678
= 28672 6229
refl 28671
law 28681
subst 28680 3419 5 5484 28682
subst 28673 28674 28665 28679 28683
* 15553 1
+ 55 801
= 28685 28686
spec 3442 127 3443
spec 28687 5 28688
subst 28670 28671 28665 28684 28689
= 28251 5496
= 472 1
= 1 6281
= 6281 1
s 21110
s 21251
= 28696 208
refl 28695
law 28698
subst 28697 21110 127 24178 28699
addS 127 0
law 28701
subst 28694 28695 432 28700 28702
refl 6279
law 28704
subst 28693 6279 432 28703 28705
subst 28692 6279 6267 6287 28706
refl 24700
law 28708
subst 28691 432 6267 28707 28709
subst 28667 28668 28665 28690 28710
subst 28666 24700 28665 28711 28709
+ 5821 5
spec 28529 5 28530
= 28567 42
refl 28602
law 28716
subst 28715 163 5821 6225 28717
subst 28661 28713 28665 28714 28718
subst 28661 28665 24700 28712 28719
mp 28660 28664 28720
mp 28572 28659 28721
mp 28499 28566 28722
mp 28458 28493 28723
= 28466 799
imp 28725 89
all 28726
imp 28727 89
imp 136 28728
imp 17660 28729
= 25060 766
imp 28731 89
all 28732
imp 28733 89
imp 123 28734
imp 17670 28735
all 28736
= 25141 163
imp 28738 89
all 28739
imp 28740 89
imp 123 28741
imp 17685 28742
all 28743
all 28744
spec 172 432 1749
spec 28745 17 28746
spec 28737 5 28747
spec 28730 1 28748
mp 477 28749 1749
mp 123 28750 1749
mp 28256 28724 28751
intro 28752
intro 28753
intro 28754
gen 28755
gen 28756
gen 28757
gen 28758
mp 490 28454 28759
intro 28760
imp 937 314
imp 16191 28762
imp 378 28763
spec 461 5 1749
spec 28764 1 28765
mp 337 28766 1749
spec 4986 5 4987
mp 466 28768 1749
mp 1634 28769 23039
intro 28770
mp 457 28767 28771
spec 27930 1 27931
mp 201 28773 1749
mp 202 28772 28774
intro 28775
intro 28776
intro 28777
gen 28778
gen 28779
mp 471 28761 28780
intro 28781
mp 310 1749 1749
intro 28783
intro 28784
mp 312 1749 28785
intro 28786
dne 28787
spec 309 5 28788
mp 337 28789 1749
mp 457 28790 1749
mp 119 1749 28791
intro 28792
intro 28793
intro 28794
intro 28795
gen 28796
gen 28797
mp 462 28782 28798
intro 28799
= 412 183
imp 28801 89
all 28802
imp 28803 89
= 27158 406
imp 28805 89
all 28806
imp 28807 89
imp 28808 89
imp 28804 28809
imp 28810 89
imp 28811 89
all 28812
imp 28813 89
imp 454 28814
all 28815
= 412 0
imp 28817 89
all 28818
imp 28819 89
= 249 406
imp 28821 89
all 28822
imp 28823 89
imp 28824 89
imp 28820 28825
imp 28826 89
imp 28827 89
all 28828
imp 28829 89
ind 454
spec 28828 0 1749
mp 396 28832 1749
intro 28833
mp 28830 28831 28834
= 412 472
imp 28836 89
all 28837
imp 28838 89
s 472
+ 28840 1
= 28841 406
imp 28842 89
all 28843
imp 28844 89
imp 28845 89
imp 28839 28846
imp 28847 89
imp 28848 89
all 28849
imp 28850 89
imp 520 28851
spec 450 5 1749
spec 28852 1 28853
mp 431 28854 1749
mp 448 1749 28855
intro 28856
gen 28857
mp 453 1749 28858
intro 28859
dne 28860
intro 28861
gen 28862
mp 28816 28835 28863
mp 455 28800 28864
intro 28865
= 28186 183
imp 28867 89
all 28868
imp 28869 89
s 6
* 28871 28871
= 27158 28872
imp 28873 89
all 28874
imp 28875 89
imp 28876 89
imp 28870 28877
imp 28878 89
spec 446 208 1749
* 27157 27157
= 7 28881
imp 28882 89
all 28883
imp 28884 89
imp 28885 89
imp 28199 28886
imp 28887 89
= 8 1608
imp 28889 89
all 28890
imp 28891 89
= 406 1
imp 28892 28893
imp 28199 28894
spec 229 28202 1749
spec 28895 6 28896
imp 27181 89
= 8 432
imp 28899 89
all 28900
imp 28901 89
imp 28898 28902
spec 402 6 1749
spec 28903 28202 28904
mp 28809 28905 1749
mp 28870 28897 28906
mp 428 1749 1749
intro 28908
intro 28909
mp 430 1749 28910
intro 28911
dne 28912
mp 428 28907 28913
spec 419 208 1749
subst 28888 28202 6 28914 28915
mp 28879 28880 28916
intro 28917
mp 448 1749 28918
intro 28919
spec 446 1 1749
imp 136 27755
imp 508 28922
= 5092 17
imp 28924 89
all 28925
imp 28926 89
imp 123 27986
imp 28927 28928
all 28929
spec 140 266 1749
spec 28930 5 28931
spec 28923 6 28932
mp 424 28933 28340
mp 20922 28934 20939
mp 28804 1749 28935
mp 28808 28936 1749
intro 28937
mp 28811 28921 28938
intro 28939
mp 448 1749 28940
intro 28941
mp 28809 28920 28942
intro 28943
dne 28944
intro 28945
gen 28946
gen 28947
mp 451 28866 28948
intro 28949
spec 107 266 1749
mp 416 1749 28951
spec 410 1 1749
mp 410 28952 28953
intro 28954
gen 28955
mp 420 28950 28956
intro 28957
s 266
+ 28959 4870
= 28960 28202
spec 408 4870 1749
+ 404 5475
= 28963 1
+ 1 20301
+ 51 28965
= 1 406
* 249 249
* 3075 3075
= 28969 1
+ 249 20301
spec 3079 1 3080
spec 3078 20301 28972
* 1 249
+ 9530 28974
* 51 3075
* 5 3075
+ 28976 28977
= 28978 1
+ 249 28974
+ 3075 28977
= 28981 3076
= 28977 1
+ 52 266
+ 5438 273
= 28985 20486
refl 28984
law 28987
subst 28986 52 1 5444 28988
spec 5456 1 5458
subst 28983 28984 20301 28989 28990
refl 28980
law 28992
subst 28982 28974 20301 28991 28993
+ 1 28977
= 28978 28995
= 28976 1
+ 389 3419
= 28998 1
+ 51 55
+ 51 3419
= 29001 249
refl 29000
law 29003
subst 29002 55 1 4880 29004
= 28998 4884
refl 9531
law 29007
subst 29006 389 51 9525 29008
subst 28999 29000 249 29005 29009
spec 9532 1 9533
subst 28997 9531 249 29010 29011
refl 28975
law 29013
subst 28996 9530 249 29012 29014
subst 28979 28980 28971 28994 29015
spec 3442 1 3443
spec 3441 249 29017
subst 28970 28975 28971 29016 29018
subst 28970 28971 28966 28973 29019
* 249 208
* 3075 6
= 29022 3439
refl 29021
law 29024
subst 29023 208 249 28405 29025
* 1 6
= 406 29027
refl 28202
law 29029
subst 29028 208 249 28405 29030
subst 28893 29021 28968 29026 29031
subst 28893 28968 28966 29020 29032
subst 28967 28202 28966 29033 29030
+ 51 266
+ 29035 4870
+ 51 273
+ 29037 5475
= 29038 1
+ 266 4870
+ 51 29040
+ 273 5475
+ 51 29042
= 29043 249
= 29042 1
+ 1 20283
+ 5 20295
= 29047 8
refl 29046
law 29049
subst 29048 20283 20301 20489 29050
spec 20334 1 20339
subst 29045 29046 28965 29051 29052
refl 29041
law 29054
subst 29044 29040 28965 29053 29055
+ 29037 1
+ 51 412
= 29057 29058
spec 3079 266 3080
spec 29059 4870 29060
subst 29039 29041 28966 29056 29061
+ 1 5475
= 28963 29063
= 404 1
+ 266 51
spec 20487 51 20488
+ 273 51
= 1 29068
= 29068 1
+ 266 0
s 29071
+ 273 0
s 29073
= 29074 208
add0 266
law 29076
refl 29072
law 29078
subst 29075 29071 266 29077 29079
addS 266 0
law 29081
subst 29070 29072 28959 29080 29082
refl 29066
law 29084
subst 29069 29066 28959 29083 29085
subst 29065 29066 29035 29067 29086
refl 28960
law 29088
subst 29064 28959 29035 29087 29089
subst 28964 29036 28966 29062 29090
subst 28964 28966 28202 29034 29091
mp 28961 28962 29092
intro 29093
gen 29094
mp 411 28958 29095
intro 29096
mp 201 1749 25200
intro 29098
dne 29099
intro 29100
gen 29101
gen 29102
mp 403 29097 29103
intro 29104
spec 225 1 1749
spec 224 5 29106
mp 219 29107 26751
imp 936 136
spec 125 5 1749
spec 29109 1 29110
subst 307 1 5 1749 4334
mp 119 29111 29112
mp 123 1749 29113
intro 29114
mp 315 29108 29115
intro 29116
gen 29117
gen 29118
mp 399 29105 29119
intro 29120
+ 275 0
= 29122 0
spec 386 0 1749
= 29122 1
+ 0 0
add0 0
law 29127
= 29122 4901
refl 29122
law 29130
subst 29129 275 0 4331 29131
subst 29125 29126 0 29128 29132
mp 29123 29124 29133
intro 29134
mp 388 1749 29135
= 3129 389
spec 391 0 1749
= 3129 1
subst 29139 51 389 17492 3133
mp 29137 29138 29140
intro 29141
mp 393 29136 29142
intro 29143
mp 396 29121 29144
intro 29145
= 3002 17
spec 26526 59 1749
= 3011 1
* 3308 5
= 29150 1
= 29150 64
refl 16518
law 29153
subst 29152 799 127 1749 29154
subst 29151 370 17 1749 29155
= 1 29150
spec 21695 1 21696
subst 29157 16518 3002 29158 29154
subst 29149 16518 17 29156 29159
mp 29147 29148 29160
intro 29161
mp 26528 1749 29162
intro 29163
gen 29164
mp 373 1749 29165
intro 29166
dne 29167
mp 17430 1749 29168
intro 29169
gen 29170
mp 373 1749 29171
intro 29172
dne 29173
intro 29174
intro 29175
gen 29176
gen 29177
gen 29178
mp 383 29146 29179
intro 29180
spec 326 1 1749
mp 300 29182 1749
mp 314 29183 1749
imp 657 89
imp 300 29185
imp 29186 89
imp 29187 89
imp 543 29188
imp 29189 89
imp 29190 89
all 29191
imp 29192 89
spec 29191 1 1749
spec 340 5 27911
mp 304 29195 1749
spec 3055 5 3056
spec 16454 5 16459
mp 1262 29198 16461
mp 466 29199 1749
mp 253 29197 29200
mp 1692 29201 4351
intro 29202
mp 338 29196 29203
mp 206 29204 16361
intro 29205
mp 3054 16323 29206
mp 257 21423 29207
mp 4985 29208 21430
mp 300 1749 29209
spec 352 1 1749
spec 351 5 29211
mp 304 29212 1749
mp 338 29213 29203
mp 219 29107 29214
mp 315 29215 1749
mp 357 29210 29216
intro 29217
mp 360 5193 29218
intro 29219
mp 363 29194 29220
intro 29221
intro 29222
mp 315 1749 1749
intro 29224
intro 29225
mp 317 1749 29226
intro 29227
dne 29228
mp 315 29223 29229
intro 29230
mp 306 1749 1749
intro 29232
intro 29233
mp 317 1749 29234
intro 29235
dne 29236
mp 306 29231 29237
intro 29238
mp 318 1749 1749
intro 29240
intro 29241
mp 320 1749 29242
intro 29243
dne 29244
mp 318 29239 29245
intro 29246
mp 320 1749 26844
intro 29248
dne 29249
mp 304 29247 29250
intro 29251
mp 321 29252 1749
mp 29193 1749 29253
intro 29254
gen 29255
mp 323 29184 29256
intro 29257
dne 29258
intro 29259
intro 29260
gen 29261
mp 369 29181 29262
intro 29263
= 24132 17
imp 29265 89
all 29266
imp 29267 89
= 128 163
imp 29269 89
all 29270
imp 29271 89
= 143 161
imp 29273 89
all 29274
imp 29275 89
= 162 5
imp 29277 89
all 29278
imp 29279 89
imp 29280 16255
imp 29276 29281
spec 16397 70 16398
spec 29282 5 29283
= 143 799
imp 29285 89
all 29286
imp 29287 89
imp 257 29288
spec 348 17 1749
spec 29289 1 29290
mp 257 29291 21426
mp 29272 29284 29292
imp 25643 29280
spec 125 70 1749
spec 29294 5 29295
mp 334 29296 1749
mp 29268 29293 29297
intro 29298
= 163 370
subst 29300 1 0 1749 22569
subst 25643 4457 0 22807 29301
subst 936 70 0 29302 22570
mp 277 1749 29303
intro 29304
mp 207 29299 29305
mp 132 1749 29306
intro 29307
gen 29308
mp 336 1749 29309
intro 29310
dne 29311
intro 29312
intro 29313
gen 29314
gen 29315
mp 353 29264 29316
intro 29317
+ 5505 1
= 29319 69
imp 29320 89
all 29321
imp 29322 89
= 25 5505
imp 29324 89
all 29325
imp 29326 89
= 128 9435
imp 29328 89
all 29329
imp 29330 89
+ 9435 1
= 29332 5
imp 29333 89
all 29334
imp 29335 89
imp 29336 136
imp 29331 29337
spec 20935 5438 20936
spec 29338 59 29339
= 5 5438
spec 29109 5438 29110
= 1 5505
refl 5438
law 29344
subst 29343 5438 5 5510 29345
mp 29341 29342 29346
mp 29327 29340 29347
= 29332 163
imp 29349 89
all 29350
imp 29351 89
imp 257 29352
imp 16444 29353
= 162 799
imp 29355 89
all 29356
imp 29357 89
imp 123 29358
imp 4021 29359
all 29360
spec 28031 5 28032
spec 29361 51 29362
spec 29354 1 29363
mp 22782 29364 22825
mp 257 29365 1749
mp 29323 29348 29366
intro 29367
gen 29368
gen 29369
mp 349 29318 29370
intro 29371
spec 332 1 1749
subst 304 5 0 1749 1749
mp 331 29373 29374
mp 206 1749 29375
intro 29376
intro 29377
intro 29378
gen 29379
gen 29380
mp 342 29372 29381
intro 29382
= 1 4490
refl 48
law 29385
subst 29384 48 5 1749 29386
subst 936 48 0 4496 29387
mp 277 1749 29388
intro 29389
gen 29390
mp 330 1749 29391
intro 29392
dne 29393
intro 29394
gen 29395
mp 333 29383 29396
intro 29397
imp 548 89
imp 29399 89
imp 306 29400
imp 29401 89
imp 29402 89
imp 543 29403
imp 29404 89
imp 29405 89
all 29406
imp 29407 89
spec 29406 1 1749
mp 315 29232 1749
intro 29410
mp 318 5193 29411
intro 29412
mp 321 29409 29413
intro 29414
mp 29408 1749 29415
intro 29416
dne 29417
intro 29418
intro 29419
gen 29420
mp 310 4989 29421
intro 29422
mp 313 1749 29423
intro 29424
dne 29425
intro 29426
intro 29427
gen 29428
mp 327 29398 29429
intro 29430
spec 271 17 1749
= 273 0
imp 29433 89
imp 22837 29434
= 288 275
+ 1755 266
= 29437 275
imp 21604 207
imp 29439 89
imp 29438 29440
spec 281 285 1749
spec 29441 273 29442
subst 1757 1 0 1749 1749
mp 29436 29443 29444
mp 22837 1749 1749
intro 29446
intro 29447
mp 29435 29445 29448
intro 29449
dne 29450
mp 22837 29432 29451
mp 283 1749 29452
intro 29453
intro 29454
intro 29455
gen 29456
gen 29457
gen 29458
mp 294 29431 29459
intro 29460
spec 271 5 1749
= 2 285
imp 29463 89
all 29464
imp 29465 89
= 504 0
imp 29467 89
all 29468
imp 29469 89
= 8 1377
imp 29471 89
all 29472
imp 29473 89
imp 29474 4348
imp 27986 29475
spec 229 273 1749
spec 29476 0 29477
+ 1565 1
= 29479 0
imp 29480 89
all 29481
imp 29482 89
imp 15629 89
all 29484
imp 29485 89
= 5092 1529
imp 29487 89
all 29488
imp 29489 89
+ 1529 1
= 29491 5
imp 29492 89
all 29493
imp 29494 89
imp 29495 27986
imp 29490 29496
spec 27999 274 28000
spec 29497 0 29498
= 274 274
spec 29484 266 1749
mp 29500 29501 15631
intro 29502
mp 29486 29499 29503
= 274 0
= 1565 1
imp 29506 29495
spec 125 274 1749
spec 29507 0 29508
subst 29506 275 0 4331 1749
mp 29505 29509 29510
mp 29483 29504 29511
mp 29470 29478 29512
spec 112 273 1749
mp 29466 29513 29514
mp 29433 29462 29515
mp 277 1749 29516
= 2 273
imp 29518 89
all 29519
imp 29520 89
= 8 285
imp 29522 89
all 29523
imp 29524 89
imp 29525 4329
imp 27755 29526
spec 229 266 1749
spec 29527 0 29528
= 412 1565
imp 29530 89
all 29531
imp 29532 89
= 504 1529
imp 29534 89
all 29535
imp 29536 89
imp 29495 27755
imp 29537 29538
spec 28930 274 28931
spec 29539 0 29540
+ 266 273
= 29542 274
spec 29531 273 1749
= 1 1565
+ 1 285
= 504 29546
spec 15 273 1749
spec 29547 266 29548
subst 29545 274 29542 29549 15631
mp 29543 29544 29550
intro 29551
mp 29533 29541 29552
mp 29483 29553 29511
mp 28820 29529 29554
spec 112 266 1749
mp 29521 29555 29556
mp 267 23056 29557
mp 206 29517 29558
intro 29559
intro 29560
gen 29561
gen 29562
mp 282 29461 29563
intro 29564
spec 269 1 1749
mp 207 29566 1749
mp 267 29567 1749
intro 29568
dne 29569
mp 206 1749 29570
intro 29571
mp 207 29572 2239
intro 29573
dne 29574
intro 29575
gen 29576
mp 272 29565 29577
intro 29578
= 0 266
= 249 273
imp 29581 89
all 29582
imp 29583 89
spec 3055 266 3056
spec 264 1 1749
spec 263 1 29586
mp 257 29587 21426
mp 257 29588 21426
mp 29584 29585 29589
subst 1513 266 0 1749 3943
mp 29580 29590 29591
intro 29592
intro 29593
gen 29594
mp 270 29579 29595
intro 29596
+ 389 1
= 29598 69
imp 29599 89
all 29600
imp 29601 89
= 29598 5
imp 29603 89
all 29604
imp 29605 89
imp 29606 257
imp 393 29607
spec 16457 389 16458
spec 29608 59 29609
= 51 389
imp 1257 257
spec 125 51 1749
spec 29612 389 29613
mp 29611 29614 17492
mp 393 29610 29615
= 29598 163
imp 29617 89
all 29618
imp 29619 89
imp 257 29620
imp 677 29621
= 4039 799
imp 29623 89
all 29624
imp 29625 89
imp 123 29626
imp 979 29627
all 29628
spec 4054 5 4055
spec 29629 51 29630
spec 29622 1 29631
mp 253 29632 1749
mp 257 29633 1749
mp 29602 29616 29634
intro 29635
intro 29636
gen 29637
gen 29638
mp 265 29597 29639
intro 29640
+ 17 51
+ 29642 1
= 29643 20661
imp 29644 89
all 29645
imp 29646 89
= 6294 18
imp 29648 89
all 29649
imp 29650 89
imp 29651 20932
all 29652
spec 181 5 1749
spec 29653 1 29654
spec 179 51 29655
= 184 20661
imp 29657 89
all 29658
imp 29659 89
= 29643 183
imp 29661 89
all 29662
imp 29663 89
+ 6279 1
= 29665 432
imp 29666 89
all 29667
imp 29668 89
= 29665 5
imp 29670 89
all 29671
imp 29672 89
imp 1845 29673
imp 29669 29674
+ 6281 1
= 29676 17
imp 29677 89
all 29678
imp 29679 89
= 29676 5
imp 29681 89
all 29682
imp 29683 89
imp 123 29684
imp 29680 29685
all 29686
spec 140 20661 1749
spec 29687 6 29688
spec 29675 6302 29689
= 20661 6
= 29642 1
imp 29692 29673
spec 125 20661 1749
spec 29693 6 29694
spec 20799 51 24296
= 1 29642
s 21109
= 29698 208
refl 28385
law 29700
subst 29699 21216 5 21219 29701
addS 5 0
law 29703
subst 29692 28385 6 29702 29704
refl 20661
law 29706
subst 29697 20661 6 29705 29707
subst 27176 20661 3075 29696 29708
subst 27235 6 3075 29709 27237
subst 29692 3075 6 29710 29696
mp 29691 29695 29711
mp 29664 29690 29712
= 7 20661
imp 29714 89
all 29715
imp 29716 89
spec 27873 6302 27874
mp 188 29718 1749
= 208 6302
spec 28377 6302 28378
subst 28382 6302 249 20665 28396
subst 28376 249 6302 29722 28405
mp 29720 29721 29723
mp 29717 29719 29724
mp 29660 29713 29725
mp 29647 29656 29726
intro 29727
gen 29728
gen 29729
mp 248 29641 29730
intro 29731
= 236 235
= 235 23532
imp 29734 23853
imp 28006 29735
= 23532 236
imp 29737 935
imp 20932 29738
all 29739
spec 241 5 1749
spec 29740 17 29741
spec 29736 1 29742
mp 1013 29743 28041
* 127 6
= 1 29745
refl 235
law 29747
subst 29746 235 236 1749 29748
mp 29733 29744 29749
subst 548 5 17 29750 4350
mp 37 1749 29751
intro 29752
= 23532 235
= 127 17
imp 29754 29755
imp 147 29756
* 142 208
= 29758 236
imp 29759 24441
imp 16394 29760
all 29761
spec 241 17 1749
spec 29762 5 29763
spec 29757 1 29764
mp 132 29765 1749
mp 237 29766 1749
mp 37 1749 29767
intro 29768
mp 28036 29753 29769
intro 29770
dne 29771
intro 29772
gen 29773
gen 29774
gen 29775
mp 245 29732 29776
intro 29777
= 29027 0
= 142 143
= 1 21251
refl 21110
law 29782
subst 29781 21110 127 24178 29783
subst 29780 0 1 4335 29784
subst 4453 128 17 1749 29785
intro 29786
= 27231 0
+ 3304 1
= 29789 0
imp 29790 206
spec 233 64 1749
spec 29791 1 29792
+ 3304 5
= 29794 1
* 5 183
= 1 29796
mulS 1 5
law 29798
refl 29027
law 29800
subst 29797 29027 27231 29799 29801
subst 29795 29027 0 1749 29802
mp 29788 29793 29803
mp 206 29787 29804
intro 29805
+ 29745 29027
+ 29745 0
= 29807 29808
+ 1 29796
= 29810 4901
= 29796 0
imp 29811 29812
* 17 432
+ 1 29814
= 29815 13
= 29814 5
imp 29816 29817
all 29818
spec 46 29027 1749
spec 29819 0 29820
spec 29813 29745 29821
* 142 183
+ 29823 29796
= 29824 1
* 128 6
* 6238 183
= 29827 1
* 17 6
* 127 183
= 29830 1
+ 29823 0
= 1 29832
add0 29745
law 29834
refl 29808
law 29836
subst 29833 29808 29745 29835 29837
= 1 29823
refl 29745
law 29840
subst 29839 29745 29829 1749 29841
subst 29831 29745 29808 29838 29842
* 1 183
= 29827 29844
refl 29826
law 29846
subst 29845 128 17 1749 29847
subst 29828 29829 29808 29843 29848
+ 5821 127
+ 64 29850
+ 1 29851
= 1 29827
* 15627 3075
* 20759 19039
= 29855 1
+ 1 64
+ 29857 29850
+ 5 3304
+ 29859 1
+ 5 29789
= 29860 29861
spec 22 64 20356
spec 29862 29850 29863
* 1 3075
* 127 3075
+ 29865 29866
* 5 19039
* 142 19039
+ 29868 29869
= 29870 1
+ 29857 29866
+ 29859 29869
= 29873 29860
= 29869 1
+ 127 5821
spec 6285 5821 6286
+ 9435 163
+ 9438 161
= 29879 1
+ 127 163
+ 142 161
= 29882 143
refl 29881
law 29884
subst 29883 163 5821 6225 29885
= 29879 6229
refl 29878
law 29888
subst 29887 9435 127 9460 29889
subst 29880 29881 29876 29886 29890
spec 9467 5 9468
subst 29875 29878 29876 29891 29892
subst 29875 29876 29850 29877 29893
refl 29872
law 29895
subst 29874 29866 29850 29894 29896
+ 1 29869
= 29870 29898
= 29868 1
+ 52 64
+ 5438 3304
+ 1 3304
= 29902 29903
refl 29901
law 29905
subst 29904 52 1 5444 29906
spec 5456 5 5458
subst 29900 29901 29857 29907 29908
refl 29867
law 29910
subst 29899 29865 29857 29909 29911
subst 29871 29872 29858 29897 29912
* 20759 1
+ 59 801
= 29914 29915
spec 79 127 20169
spec 29916 3075 29917
subst 29856 29867 29858 29913 29918
subst 29856 29858 29852 29864 29919
* 15627 6
* 20759 183
= 29922 29914
refl 29921
law 29924
subst 29923 6 3075 29709 29925
spec 6285 1 6286
subst 29845 128 15627 29927 29847
subst 29828 29921 29854 29926 29928
subst 29828 29854 29852 29920 29929
subst 29853 29826 29852 29930 29847
+ 29850 29857
+ 1064 142
+ 29933 29859
= 29934 1
+ 64 127
+ 1 29936
+ 5821 29937
+ 3304 142
+ 5 29939
+ 1064 29940
= 29941 1
+ 5821 29936
+ 1 29943
+ 1064 29939
+ 5 29945
= 29946 8
+ 1064 29789
+ 3304 5975
= 29948 29949
spec 6425 64 6426
spec 29950 127 29951
refl 29944
law 29953
subst 29947 29943 29851 29952 29954
+ 1064 8
+ 5 5975
= 29956 29957
spec 6425 1 6426
spec 29958 29936 29959
subst 29942 29944 29852 29955 29960
+ 127 29857
+ 5821 29962
+ 142 29859
+ 1064 29964
= 29965 5975
= 29964 1
+ 127 64
+ 1 29968
+ 142 3304
+ 5 29970
= 29971 8
spec 6285 64 6286
refl 29969
law 29974
subst 29972 29968 29936 29973 29975
spec 6998 1 6999
spec 6274 64 29977
subst 29967 29969 29937 29976 29978
refl 29963
law 29980
subst 29966 29962 29937 29979 29981
+ 29933 1
= 29983 6993
spec 8822 127 8823
spec 29984 29857 29985
subst 29935 29963 29938 29982 29986
subst 29935 29938 29852 29961 29987
+ 29850 29027
+ 29933 29796
= 29990 29983
= 29796 1
= 29796 59
subst 29993 6 3075 29709 29801
subst 29992 29865 29857 29909 29994
refl 29989
law 29996
subst 29991 29027 29857 29995 29997
= 29824 29810
= 29823 1
= 29823 801
subst 30001 6 3075 29709 29841
subst 30000 29866 29850 29894 30002
refl 29807
law 30004
subst 29999 29745 29850 30003 30005
subst 29825 29989 29932 29998 30006
subst 29825 29932 29852 29988 30007
subst 29825 29852 29826 29931 30008
subst 29825 29826 29808 29849 30009
mp 29809 29822 30010
mp 29779 29806 30011
mp 29755 1749 30012
intro 30013
gen 30014
mp 131 1749 30015
intro 30016
dne 30017
intro 30018
intro 30019
gen 30020
gen 30021
gen 30022
mp 242 29778 30023
intro 30024
+ 5 208
= 30026 0
= 208 0
imp 30027 30028
imp 232 30029
all 30030
= 4901 0
imp 30032 25269
ind 232
mp 30033 30034 25284
= 9 0
nz 8
law 30037
s 18
= 30039 1
+ 17 6
= 1 30041
addS 5 1
law 30043
refl 30026
law 30045
subst 30042 30026 9 30044 30046
subst 30040 30026 0 1749 30047
mp 30036 30038 30048
intro 30049
dne 30050
intro 30051
intro 30052
gen 30053
mp 30031 30035 30054
gen 30055
mp 234 30025 30056
intro 30057
spec 20794 1 20795
spec 1847 5 30059
imp 937 1845
imp 136 30061
spec 225 5 1749
spec 30062 1 30063
mp 123 30064 1749
mp 202 30065 1749
mp 201 30060 30066
mp 219 30067 1749
mp 20873 20874 30068
intro 30069
dne 30070
intro 30071
intro 30072
gen 30073
gen 30074
mp 230 30058 30075
intro 30076
mp 207 27293 1749
spec 475 1 1749
+ 472 5
= 30080 1
= 30080 143
+ 51 15627
+ 127 208
+ 142 6
= 1 30085
= 30085 1
+ 142 3075
= 30088 1
+ 51 6238
= 30090 249
refl 6270
law 30092
subst 30091 128 15627 29927 30093
spec 9294 1 9295
subst 30089 6270 30083 30094 30095
= 30085 143
refl 30084
law 30098
subst 30097 208 249 28405 30099
subst 30087 6269 30083 30096 30100
subst 30086 30084 30083 30101 30099
+ 6267 1
+ 15553 5
= 30104 1
+ 15553 1
= 30106 9293
spec 3079 127 3080
spec 30107 1 30108
subst 30105 6270 30083 30094 30109
= 30080 13
refl 513
law 30112
subst 30111 432 6267 28707 30113
subst 30081 30103 30083 30110 30114
subst 30081 30083 30084 30102 30115
subst 30082 208 5 26981 30116
subst 30081 150 17 10299 30117
mp 1838 30079 30118
intro 30119
mp 477 1749 30120
intro 30121
gen 30122
mp 211 30078 30123
intro 30124
dne 30125
mp 1841 1749 30126
intro 30127
= 127 128
subst 30129 0 1 4335 21120
subst 4867 25 5 1749 30130
mp 37 1749 30131
intro 30132
dne 30133
mp 1841 1749 30134
intro 30135
mp 207 30128 30136
intro 30137
dne 30138
mp 1841 1749 30139
intro 30140
gen 30141
mp 122 1749 30142
intro 30143
dne 30144
intro 30145
intro 30146
gen 30147
gen 30148
mp 226 30077 30149
intro 30150
= 8 183
imp 30152 89
all 30153
imp 30154 89
imp 400 30155
all 30156
imp 221 30157
all 30158
imp 112 89
imp 30160 616
all 30161
ind 221
mp 112 1749 1853
intro 30164
dne 30165
intro 30166
gen 30167
mp 30162 30163 30168
= 8 472
imp 30170 89
all 30171
imp 30172 89
spec 190 1 1749
spec 189 17 30174
spec 28038 1 1749
imp 16255 24641
spec 190 17 1749
spec 30177 1 30178
mp 136 30179 1749
subst 20791 208 5 26981 30180
mp 1841 1749 30181
intro 30182
mp 5562 30176 30183
mp 16099 30175 30184
subst 30173 208 5 26981 30185
mp 23721 1749 30186
intro 30187
gen 30188
mp 211 30078 30189
intro 30190
dne 30191
mp 30155 1749 30192
intro 30193
spec 112 6 1749
subst 28902 0 1 4335 30195
mp 30155 1749 30196
intro 30197
mp 207 30194 30198
intro 30199
dne 30200
intro 30201
gen 30202
intro 30203
gen 30204
mp 30159 30169 30205
mp 222 30151 30206
intro 30207
imp 30028 89
= 6 208
imp 30210 89
all 30211
imp 30212 89
imp 30209 30213
imp 213 30214
all 30215
imp 25269 89
= 0 208
imp 30218 89
all 30219
imp 30220 89
imp 30217 30221
ind 213
mp 25269 1749 4071
intro 30224
dne 30225
intro 30226
mp 30222 30223 30227
= 208 208
spec 30211 1 1749
refl 208
law 30231
mp 30229 30230 30232
intro 30233
intro 30234
intro 30235
gen 30236
mp 30216 30228 30237
mp 214 30208 30238
intro 30239
mp 201 30060 1749
spec 125 1 1749
spec 124 5 30242
subst 548 5 1 1749 4350
mp 307 30243 30244
mp 219 30241 30245
mp 20873 20874 30246
intro 30247
intro 30248
gen 30249
gen 30250
mp 205 30240 30251
intro 30252
nz 1
law 30254
= 30026 21216
+ 1 6
= 30257 4901
= 6 0
imp 30258 30259
+ 1 183
= 30261 13
= 183 5
imp 30262 30263
all 30264
spec 46 208 1749
spec 30265 0 30266
spec 30260 5 30267
= 30041 1
+ 183 5
= 30270 1
subst 30271 5 21216 21222 1749
+ 51 13
= 1 30270
+ 19039 5
= 30275 1
+ 51 18
= 30277 249
refl 3077
law 30279
subst 30278 8 13 26515 30280
+ 19039 1
= 30282 9277
spec 3079 5 3080
spec 30283 1 30284
subst 30276 3077 30273 30281 30285
= 30270 13
refl 7
law 30288
subst 30287 6 3075 29709 30289
subst 30271 3076 30273 30286 30290
subst 30274 7 30273 30291 30289
+ 17 3075
= 30293 1
spec 9278 1 9283
subst 30294 3077 30273 30281 30295
= 30041 25
subst 30297 208 249 28405 30046
subst 30269 20655 30273 30296 30298
subst 30269 30273 7 30292 30299
subst 30269 7 21216 30272 30300
mp 30256 30268 30301
mp 30028 30255 30302
mp 89 1749 30303
intro 30304
gen 30305
mp 194 1749 30306
intro 30307
dne 30308
intro 30309
gen 30310
mp 197 30253 30311
intro 30312
spec 24671 1 1749
= 17637 208
subst 548 5 25 21090 4350
= 17637 1
+ 51 42
s 25
= 1 17638
= 17638 1
+ 42 51
+ 1236 51
= 30323 1
+ 1 19039
spec 20656 17 20658
+ 1 29642
+ 5 6279
= 30328 8
spec 20801 51 20802
refl 30327
law 30331
subst 30329 29642 19039 30330 30332
= 20875 9279
spec 22 17 20356
spec 30334 51 30335
subst 30324 30327 30325 30333 30336
subst 30324 30325 30318 30326 30337
s 42
= 1 30323
+ 42 0
s 30341
+ 1236 0
s 30343
= 30344 208
add0 42
law 30346
refl 30342
law 30348
subst 30345 30341 42 30347 30349
addS 42 0
law 30351
subst 30324 30342 30339 30350 30352
refl 30322
law 30354
subst 30340 30322 30339 30353 30355
= 17638 208
refl 30319
law 30358
subst 30357 25 42 20803 30359
subst 30321 30339 30322 30356 30360
subst 30321 30322 30318 30338 30361
subst 30320 30319 30318 30362 30359
+ 6267 5
= 30364 1
+ 51 150
= 30366 249
refl 9277
law 30368
subst 30367 25 42 20803 30369
= 30103 6270
spec 3079 17 3080
spec 30371 1 30372
subst 30365 9277 30318 30370 30373
= 17637 13
= 432 1
= 1 6279
= 6279 1
= 28695 208
refl 29698
law 30380
subst 30379 21109 17 21119 30381
addS 17 0
law 30383
subst 30378 29698 183 30382 30384
refl 29642
law 30386
subst 30377 29642 183 30385 30387
subst 30376 29642 19039 30330 30388
refl 184
law 30390
subst 30375 183 19039 30389 30391
subst 30317 30282 30318 30374 30392
subst 30317 30318 30319 30363 30393
subst 30315 25 5 30316 30394
mp 185 30314 30395
intro 30396
mp 24673 1749 30397
intro 30398
gen 30399
mp 122 1749 30400
intro 30401
dne 30402
intro 30403
gen 30404
gen 30405
mp 191 30313 30406
intro 30407
spec 145 1 1749
+ 128 5
= 30410 18
= 6294 128
= 6238 127
imp 30412 30413
= 20993 8
= 19434 5
imp 30415 30416
all 30417
spec 40 128 1749
spec 30418 17 30419
spec 30414 5 30420
+ 6238 17
= 30422 1
+ 1 1236
+ 148 5
= 1 30425
= 30425 1
+ 1188 5
= 30428 1
+ 5 15627
spec 9281 1 9282
spec 32 127 30431
+ 17 6238
= 30433 25
refl 9279
law 30435
subst 30434 128 15627 29927 30436
spec 10225 1 10226
subst 30429 9279 30430 30437 30438
subst 30429 30430 30424 30432 30439
= 30425 13
refl 174
law 30442
subst 30441 150 1236 9325 30443
subst 30427 20875 30424 30440 30444
subst 30426 174 30424 30445 30443
+ 15627 5
+ 20759 17
= 30448 1
+ 1 150
+ 5 148
= 30451 8
refl 30450
law 30453
subst 30452 150 1236 9325 30454
+ 20759 1
= 30456 6273
spec 22 127 20356
spec 30457 5 30458
subst 30449 30450 30424 30455 30459
= 30422 42
refl 30410
law 30462
subst 30461 128 15627 29927 30463
subst 30423 30447 30424 30460 30464
subst 30423 30424 174 30446 30465
subst 30423 174 18 1749 30466
mp 30411 30421 30467
mp 129 30409 30468
intro 30469
mp 147 1749 30470
intro 30471
gen 30472
mp 177 1749 30473
intro 30474
dne 30475
intro 30476
gen 30477
gen 30478
gen 30479
mp 182 30408 30480
intro 30481
= 28610 161
imp 30483 89
all 30484
imp 30485 89
= 28622 1471
imp 30487 89
all 30488
imp 30489 89
+ 5821 801
+ 1471 30491
= 30492 161
spec 30488 30491 1749
+ 1064 64
+ 11204 30495
= 30496 3336
= 1 19432
refl 8552
law 30499
subst 30498 8552 142 1749 30500
subst 2222 142 8552 30501 3541
* 19432 5
+ 1064 30503
+ 11204 30504
* 19432 1
= 30505 30506
= 1 6238
refl 128
law 30509
subst 30508 128 17 1749 30510
subst 672 17 128 30511 10298
= 30505 1
+ 5821 6007
+ 10486 30514
+ 64 30515
* 8552 128
* 19432 6238
= 1 30518
= 30518 1
* 20766 15627
+ 17 1045
* 30522 20759
= 30523 1
+ 64 5821
+ 10486 6007
+ 30525 30526
+ 3304 1064
+ 16231 10815
+ 30528 30529
= 30530 1
+ 5821 30526
+ 64 30532
+ 1064 30529
+ 3304 30534
= 30535 29789
+ 1064 18680
+ 16231 5975
= 30537 30538
spec 6425 10486 6426
spec 30539 6007 30540
refl 30533
law 30542
subst 30536 30532 30515 30541 30543
+ 30528 1
= 30545 29949
+ 1069 5
+ 30547 1
+ 1069 8
= 30548 30549
all 30550
spec 23 64 1749
spec 30551 5821 30552
spec 30546 30526 30553
subst 30531 30533 30516 30544 30554
* 5 15627
* 765 15627
+ 30556 30557
* 17 20759
* 1045 20759
+ 30559 30560
= 30561 1
+ 30525 30557
+ 30528 30560
= 30564 30545
= 30560 1
+ 768 1471
+ 1339 11204
= 30568 1
+ 10486 1471
+ 16231 11204
= 30571 18680
refl 30570
law 30573
subst 30572 1471 6007 11210 30574
= 30568 11214
refl 30567
law 30577
subst 30576 768 10486 18626 30578
subst 30569 30570 30526 30575 30579
spec 3480 1 3481
spec 10432 127 30581
subst 30566 30567 30526 30580 30582
refl 30563
law 30584
subst 30565 30557 30526 30583 30585
+ 1 30560
= 30561 30587
= 30559 1
+ 59 5821
+ 69 1064
= 30591 28528
refl 30590
law 30593
subst 30592 59 64 15416 30594
spec 5526 1 5527
spec 72 127 30596
subst 30589 30590 30525 30595 30597
refl 30558
law 30599
subst 30588 30556 30525 30598 30600
subst 30562 30563 30527 30586 30601
* 30522 1
+ 70 1341
= 30603 30604
spec 6187 765 6188
spec 30605 15627 30606
subst 30524 30558 30527 30602 30607
subst 30524 30527 30516 30555 30608
* 20766 128
* 30522 6238
= 30611 30603
refl 30610
law 30613
subst 30612 128 15627 29927 30614
* 1 6238
= 30518 30616
spec 11267 5 11268
refl 30517
law 30619
subst 30617 8552 20766 30618 30620
subst 30520 30610 30521 30615 30621
subst 30520 30521 30516 30609 30622
subst 30519 30517 30516 30623 30620
+ 10486 5821
+ 64 30625
+ 6007 30626
+ 16231 1064
+ 3304 30628
+ 10815 30629
= 30630 1
+ 6007 30625
+ 64 30632
+ 10815 30628
+ 3304 30634
= 30635 29789
= 30634 1
+ 6007 5821
+ 10486 30638
+ 10815 1064
+ 16231 30640
= 30641 18680
+ 1 10815
= 10946 30643
spec 15 6007 1749
spec 30644 5821 30645
refl 30639
law 30647
subst 30642 30638 30514 30646 30648
+ 10815 18680
+ 16231 10946
= 30650 30651
spec 11406 10486 11407
spec 30652 5821 30653
subst 30637 30639 30515 30649 30654
refl 30633
law 30656
subst 30636 30632 30515 30655 30657
+ 10815 29789
+ 3304 10946
= 30659 30660
spec 11406 64 11407
spec 30661 30625 30662
subst 30631 30633 30516 30658 30663
+ 5821 9237
+ 6007 30665
+ 10815 30504
= 30667 10946
= 30504 1
+ 64 10486
+ 5821 30670
+ 3304 16231
+ 1064 30672
= 30673 1
+ 5821 10486
+ 64 30675
+ 1064 16231
+ 3304 30677
= 30678 29789
spec 28529 10486 28530
refl 30676
law 30681
subst 30679 30675 30625 30680 30682
spec 29950 10486 29951
subst 30674 30676 30626 30683 30684
= 30504 5975
= 30503 1
* 20766 1
* 30522 5
= 30689 1
+ 59 768
+ 69 1339
= 30692 1
+ 64 768
+ 3304 1339
= 30695 29789
refl 30694
law 30697
subst 30696 768 10486 18626 30698
= 30692 19563
refl 30691
law 30701
subst 30700 59 64 15416 30702
subst 30693 30694 30670 30699 30703
spec 30605 1 30606
subst 30690 30691 30670 30704 30705
= 30503 64
refl 9237
law 30708
subst 30707 8552 20766 30618 30709
subst 30687 30688 30670 30706 30710
refl 30665
law 30712
subst 30686 9237 30670 30711 30713
subst 30669 30671 30626 30685 30714
refl 30666
law 30716
subst 30668 30665 30626 30715 30717
+ 1 30504
= 30505 30719
+ 1471 30665
refl 30721
law 30722
subst 30720 1471 6007 11210 30723
subst 30513 30666 30627 30718 30724
subst 30513 30627 30516 30664 30725
subst 30513 30516 30517 30624 30726
subst 30507 128 17 30512 30727
subst 30497 8552 142 30502 30728
mp 30493 30494 30729
intro 30730
mp 30490 1749 30731
intro 30732
gen 30733
mp 131 1749 30734
intro 30735
dne 30736
mp 30486 1749 30737
intro 30738
gen 30739
mp 146 1749 30740
intro 30741
dne 30742
intro 30743
intro 30744
gen 30745
gen 30746
gen 30747
gen 30748
mp 173 30482 30749
intro 30750
+ 1359 1
= 30752 148
imp 30753 89
all 30754
imp 30755 89
+ 11735 1
= 30757 1359
imp 30758 89
all 30759
imp 30760 89
+ 1359 8
= 30762 148
spec 30759 8 1749
+ 11735 18
= 30765 15627
= 30765 21005
= 30765 1
+ 5 14264
+ 1 30769
+ 8552 128
+ 19432 6238
= 1 30772
= 30772 1
+ 20766 15627
+ 30522 20759
= 30776 1
+ 1 14264
+ 5 30778
spec 32 14264 30431
+ 765 15627
+ 5 30781
+ 1045 20759
+ 17 30783
= 30784 25
= 30783 1
+ 1 1359
+ 5 11735
= 30788 8
refl 30787
law 30790
subst 30789 1359 14264 14268 30791
spec 11966 1 11967
spec 11256 127 30793
subst 30786 30787 30778 30792 30794
refl 30782
law 30796
subst 30785 30781 30778 30795 30797
+ 30522 1
+ 17 5350
= 30799 30800
spec 5874 765 5875
spec 30801 15627 30802
subst 30777 30782 30779 30798 30803
subst 30777 30779 30770 30780 30804
+ 20766 128
+ 30522 6238
= 30807 30799
refl 30806
law 30809
subst 30808 128 15627 29927 30810
+ 1 6238
= 30772 30812
refl 30771
law 30814
subst 30813 8552 20766 30618 30815
subst 30774 30806 30775 30811 30816
subst 30774 30775 30770 30805 30817
subst 30773 30771 30770 30818 30815
+ 14264 13
+ 15133 20851
= 30821 1
+ 1 20766
+ 127 30823
+ 5 30522
+ 142 30825
= 30826 1
+ 127 20766
+ 1 30828
+ 142 30522
+ 5 30830
= 30831 8
spec 7066 765 7067
refl 30829
law 30834
subst 30832 30828 30769 30833 30835
spec 6274 20766 29977
subst 30827 30829 30770 30836 30837
+ 765 13
+ 127 30839
+ 1045 20851
+ 142 30841
= 30842 143
= 30841 1
+ 1 8552
+ 5 19432
= 30846 8
refl 30845
law 30848
subst 30847 8552 20766 30618 30849
spec 11256 5 30793
subst 30844 30845 30823 30850 30851
refl 30840
law 30853
subst 30843 30839 30823 30852 30854
spec 15147 13 15148
subst 30822 30840 30824 30855 30856
subst 30822 30824 30770 30838 30857
+ 14264 8
+ 15133 18
= 30860 15146
refl 30859
law 30862
subst 30861 8 13 26515 30863
+ 1 18
= 30765 30865
refl 30762
law 30867
subst 30866 1359 14264 14268 30868
subst 30768 30859 30820 30864 30869
subst 30768 30820 30770 30858 30870
subst 30768 30770 30771 30819 30871
subst 30767 128 17 30512 30872
subst 30766 8552 142 30502 30873
mp 30763 30764 30874
intro 30875
mp 30761 1749 30876
intro 30877
gen 30878
mp 131 1749 30879
intro 30880
dne 30881
mp 30756 1749 30882
intro 30883
gen 30884
mp 146 1749 30885
intro 30886
dne 30887
intro 30888
intro 30889
gen 30890
gen 30891
gen 30892
gen 30893
mp 160 30751 30894
intro 30895
= 6272 17
spec 24659 8 1749
+ 765 18
= 30899 1
= 30899 13
= 1 19434
refl 6238
law 30903
subst 30902 6238 127 1749 30904
subst 2068 127 6238 30905 15762
+ 1 20759
+ 19434 5
= 1 30908
= 30908 1
+ 19483 5
= 30911 1
+ 5 6284
spec 32 142 30431
+ 17 8552
= 30915 25
spec 15558 1 15559
refl 6273
law 30918
subst 30916 143 6284 30917 30919
+ 17 3999
= 20895 30921
spec 5874 142 5875
spec 30922 1 30923
subst 30912 6273 30913 30920 30924
subst 30912 30913 30907 30914 30925
= 30908 13
spec 15558 5 15559
refl 6294
law 30929
subst 30927 6238 20759 30928 30930
subst 30910 30456 30907 30926 30931
subst 30909 6294 30907 30932 30930
+ 142 13
+ 765 20851
= 30935 1
+ 5 19434
= 30937 8
refl 30812
law 30939
subst 30938 6238 20759 30928 30940
spec 11257 1 11258
spec 6997 5 30942
subst 30936 30812 30907 30941 30943
= 30899 3999
refl 6272
law 30946
subst 30945 8 13 26515 30947
subst 30900 30934 30907 30944 30948
subst 30900 30907 6294 30933 30949
subst 30901 6238 127 30906 30950
subst 30900 128 17 30512 30951
mp 30897 30898 30952
intro 30953
mp 24661 1749 30954
intro 30955
gen 30956
mp 131 1749 30957
intro 30958
dne 30959
mp 20932 1749 30960
intro 30961
gen 30962
mp 131 1749 30963
intro 30964
dne 30965
intro 30966
intro 30967
gen 30968
gen 30969
gen 30970
mp 141 30896 30971
intro 30972
= 21216 1
spec 121 0 1749
= 21109 1
subst 30976 5 1 1749 21219
mp 30974 30975 30977
intro 30978
intro 30979
gen 30980
gen 30981
mp 126 30973 30982
intro 30983
= 6302 208
spec 115 51 1749
= 1 6
subst 30987 208 249 28405 30232
subst 28383 249 208 30988 20665
mp 30985 30986 30989
intro 30990
gen 30991
mp 118 30984 30992
intro 30993
spec 110 1 1749
mp 3 30995 24372
intro 30996
gen 30997
mp 113 30994 30998
intro 30999
= 4901 1
spec 105 0 1749
mp 31001 31002 28388
intro 31003
gen 31004
mp 108 31000 31005
intro 31006
= 20209 0
spec 100 0 1749
mul0 1
law 31010
mp 31008 31009 31011
intro 31012
gen 31013
mp 103 31007 31014
intro 31015
spec 95 1 1749
mp 56 31017 4880
intro 31018
gen 31019
mp 98 31016 31020
intro 31021
spec 90 51 1749
mp 53 31023 5444
intro 31024
gen 31025
mp 93 31022 31026
intro 31027
* 69 208
* 17 236
= 31029 31030
imp 84 31031
all 31032
* 59 0
* 5 20209
= 31034 31035
ind 84
* 69 0
= 31038 1
= 4457 70
= 1 4455
refl 20209
law 31042
subst 31041 20209 0 31011 31043
refl 4455
law 31045
subst 31040 0 20209 31044 31046
= 1 4457
subst 31048 4455 0 4467 31046
subst 1291 4455 31035 31047 31049
mul0 59
law 31051
subst 31039 0 31035 31050 31052
mp 31036 31037 31053
* 868 6
= 31055 1
+ 82 69
* 868 5
+ 31058 868
= 31059 1
+ 83 69
* 127 69
+ 31062 868
= 31063 1
+ 59 5
* 17 31065
+ 69 17
* 127 31067
= 31068 370
= 1 29829
mulS 5 1
law 31071
refl 236
law 31073
subst 31070 236 31065 31072 31074
refl 31066
law 31076
subst 31069 31065 236 31075 31077
= 1 31068
* 127 658
+ 31062 370
= 31080 31081
spec 18687 59 18688
spec 31082 5 31083
subst 31079 31066 31061 31084 31077
subst 31064 31066 31030 31078 31085
+ 1 868
= 31059 31087
refl 31057
law 31089
subst 31088 82 83 1749 31090
subst 31060 31061 31030 31086 31091
mulS 69 1
law 31093
subst 31056 31057 31030 31092 31094
intro 31095
gen 31096
mp 31033 31054 31097
gen 31098
gen 31099
mp 87 31028 31100
intro 31101
* 1209 5
= 31103 1
* 1 18
* 5 1209
= 31106 1
+ 5496 64
+ 5821 3304
= 31109 1
+ 70 64
+ 163 3304
= 31112 24132
spec 66 1 1749
spec 65 5 31114
refl 31111
law 31116
subst 31113 64 59 31115 31117
= 31109 29903
spec 65 17 31114
refl 31108
law 31121
subst 31119 5496 70 31120 31122
subst 31110 31111 77 31118 31123
* 5 128
+ 5821 59
= 31125 31126
spec 73 17 5457
spec 31127 5 31128
subst 31107 31108 77 31124 31129
* 1209 1
* 1 1209
= 31131 31132
spec 66 18 1749
spec 31133 1 31134
subst 31104 31105 77 31130 31135
gen 31136
gen 31137
gen 31138
mp 81 31102 31139
intro 31140
* 17 30026
+ 69 235
= 31142 31143
imp 72 31144
all 31145
* 5 4901
+ 59 4455
= 31147 31148
ind 72
* 17 21216
= 31151 1
+ 59 0
+ 69 0
= 31154 658
refl 31153
law 31156
subst 31155 0 4455 31049 31157
= 1 31154
add0 59
law 31160
subst 31159 31153 59 31161 31157
subst 10727 31153 31148 31158 31162
= 31151 70
refl 31147
law 31165
subst 31164 4901 1 28388 31166
subst 31152 59 31148 31163 31167
mp 31149 31150 31168
* 127 30041
= 31170 1
* 17 9
* 127 30039
= 31173 1
+ 68 17
* 127 18
+ 31176 127
= 31177 1
+ 71 17
+ 868 163
+ 31180 127
= 31181 1
+ 70 17
+ 69 31183
+ 163 127
+ 868 31185
= 31186 869
mulS 17 1
law 31188
subst 29746 235 31183 31189 29748
refl 31184
law 31191
subst 31187 31183 235 31190 31192
+ 31180 1
+ 868 24132
= 31194 31195
+ 24422 1
+ 920 8
= 31197 31198
all 31199
spec 23 69 1749
spec 31200 70 31201
spec 31196 17 31202
subst 31182 31184 31143 31193 31203
= 31177 15627
refl 31175
law 31206
subst 31205 68 71 1749 31207
subst 31178 31179 31143 31204 31208
mulS 17 8
law 31210
subst 31174 31175 31143 31209 31211
= 31170 370
refl 31142
law 31214
subst 31213 30026 9 30044 31215
subst 31171 31172 31143 31212 31216
intro 31217
gen 31218
mp 31146 31169 31219
gen 31220
gen 31221
mp 75 31141 31222
intro 31223
* 208 5
= 236 31225
imp 65 31226
all 31227
= 20209 48
ind 65
subst 29384 48 0 4496 29386
subst 23053 0 48 31231 31011
mp 31229 31230 31232
= 29829 1
= 31067 1
+ 64 5
* 6 17
= 1 31237
spec 62 1 1749
spec 61 5 31239
refl 31225
law 31241
subst 31238 31225 31236 31240 31242
= 31067 42
refl 31065
law 31245
subst 31244 59 64 1749 31246
subst 31235 31236 31225 31243 31247
subst 31234 31065 31225 31248 31072
intro 31249
gen 31250
mp 31228 31233 31251
gen 31252
mp 67 31224 31253
intro 31254
* 6 208
+ 236 208
= 31256 31257
imp 61 31258
all 31259
+ 20209 0
= 27107 31261
ind 61
= 27111 1
+ 4455 0
= 1 31265
add0 20209
law 31267
refl 31261
law 31269
subst 31266 31261 20209 31268 31270
subst 1291 20209 31261 31271 31044
subst 31264 0 31261 31272 27115
mp 31262 31263 31273
* 183 6
= 31275 1
+ 24686 183
= 31277 1
+ 60 6
+ 69 5
+ 31280 183
= 31281 1
+ 60 5
s 31283
+ 31280 17
s 31285
= 31286 1
+ 31065 1
s 31288
+ 31067 5
s 31290
= 31291 1
+ 31065 208
+ 31067 6
= 31294 30257
refl 31293
law 31296
subst 31295 31065 236 31075 31297
= 1 31294
addS 31065 1
law 31300
subst 31299 31293 31289 31301 31297
subst 31292 31293 31257 31298 31302
= 31286 208
+ 31280 1
+ 658 5
= 31305 31306
+ 24363 1
+ 869 5
= 31308 31309
all 31310
spec 29 59 1749
spec 31311 1 31312
spec 31307 5 31313
refl 31284
law 31315
subst 31304 31283 31288 31314 31316
subst 31287 31289 31257 31303 31317
addS 60 5
law 31319
subst 31282 31284 31257 31318 31320
= 31277 30261
subst 31322 58 60 1749 27244
subst 31278 31279 31257 31321 31323
mulS 6 1
law 31325
subst 31276 27242 31257 31324 31326
intro 31327
gen 31328
mp 31260 31274 31329
gen 31330
mp 63 31255 31331
intro 31332
* 51 208
= 31334 208
imp 56 31335
all 31336
* 51 0
= 31338 0
ind 56
mul0 51
law 31341
mp 31339 31340 31342
* 51 6
= 31344 1
+ 55 51
+ 3419 51
= 31347 1
+ 55 0
s 31349
+ 3419 0
s 31351
= 31352 1
subst 28398 55 1 1749 28400
= 31352 208
add0 55
law 31356
refl 31350
law 31358
subst 31355 31349 55 31357 31359
subst 31353 28372 208 31354 31360
addS 55 0
law 31362
subst 31348 31350 208 31361 31363
mulS 51 1
law 31365
subst 31345 31346 208 31364 31366
intro 31367
gen 31368
mp 31337 31343 31369
mp 57 31333 31370
intro 31371
= 5438 1
+ 20209 1
+ 4455 5
= 31375 1
= 31375 13
refl 31374
law 31378
subst 31377 20209 0 31011 31379
subst 31376 2 1 24372 31380
mulS 1 0
law 31382
subst 31373 31374 1 31381 31383
gen 31384
mp 54 31372 31385
intro 31386
* 0 208
= 31388 0
imp 49 31389
all 31390
= 275 0
ind 49
mp 31392 31393 4331
* 0 6
= 31395 1
+ 48 0
+ 4490 0
= 31398 1
add0 48
law 31400
subst 31399 48 0 1749 31401
mulS 0 1
law 31403
subst 31396 31397 0 31402 31404
intro 31405
gen 31406
mp 31391 31394 31407
mp 50 31387 31408
intro 31409
= 128 25
imp 31411 29755
= 143 8
imp 31413 24441
all 31414
spec 40 17 1749
spec 31415 5 31416
spec 31412 1 31417
= 1236 1
spec 14 5 20664
subst 31419 13 8 31420 1749
subst 21097 42 8 31421 20803
mp 36 31418 31422
intro 31423
gen 31424
gen 31425
gen 31426
mp 47 31410 31427
intro 31428
+ 17 208
= 31430 30026
imp 31431 37
imp 38 31432
all 31433
= 21216 4901
imp 31435 119
ind 38
subst 30976 4901 1 28388 1749
subst 936 21216 1 31438 21222
intro 31439
mp 31436 31437 31440
= 30319 9
inj 25 8
law 31443
+ 127 6
= 31445 1
subst 31446 30026 9 30044 1749
= 1 31445
addS 17 1
law 31449
refl 31430
law 31451
subst 31448 31430 30319 31450 31452
subst 30321 31430 9 31447 31453
mp 31442 31444 31454
mp 36 1749 31455
intro 31456
intro 31457
gen 31458
mp 31434 31441 31459
gen 31460
gen 31461
mp 41 31429 31462
intro 31463
+ 127 18
= 31465 1
+ 1209 5
= 31467 1
+ 20851 1
+ 17 128
= 1226 31470
spec 5874 17 5875
spec 31471 1 31472
= 31467 13
refl 19
law 31475
subst 31474 18 20851 20856 31476
subst 31468 31469 31 31473 31477
= 1 31467
+ 1209 1
+ 127 25
= 31480 31481
spec 6296 5 6297
spec 31482 1 31483
subst 31479 19 20 31484 31476
subst 31466 19 31 31478 31485
gen 31486
gen 31487
gen 31488
mp 35 31464 31489
intro 31490
+ 17 13
+ 150 17
= 1 31493
spec 6296 1 6297
spec 5873 5 31495
refl 26
law 31497
subst 31494 26 31492 31496 31498
= 31465 128
refl 20
law 31501
subst 31500 8 13 26515 31502
subst 31466 31492 26 31499 31503
subst 31468 20 26 31504 31484
gen 31505
gen 31506
gen 31507
mp 30 31491 31508
intro 31509
+ 18 208
+ 17 30026
= 31511 31512
imp 21 31513
all 31514
+ 8 0
+ 5 4901
= 31516 31517
ind 21
+ 18 0
= 31520 1
= 18 25
= 1 21216
refl 4901
law 31524
subst 31523 4901 1 28388 31525
subst 31522 1 4901 31526 21224
add0 8
law 31528
subst 31521 8 31517 31527 31529
mp 31518 31519 31530
+ 1209 6
= 31532 1
s 19
s 31467
= 31535 1
s 20
s 31465
= 31538 1
+ 17 9
+ 127 30039
= 31541 128
refl 31540
law 31543
subst 31542 9 30026 30047 31544
= 1 31541
addS 17 8
law 31547
subst 31546 31540 31537 31548 31544
subst 31539 31540 31512 31545 31549
= 31535 208
refl 31534
law 31552
subst 31551 19 20 1749 31553
subst 31536 31537 31512 31550 31554
addS 18 1
law 31556
subst 31533 31534 31512 31555 31557
intro 31558
gen 31559
mp 31515 31531 31560
gen 31561
gen 31562
mp 24 31510 31563
intro 31564
+ 208 5
= 30026 31566
imp 14 31567
all 31568
= 4901 2
ind 14
= 1 26547
refl 2
law 31573
subst 31572 2 1 24372 31574
subst 30974 1 2 31575 28388
mp 31570 31571 31576
s 13
+ 6 17
= 1 31579
spec 11 1 1749
spec 10 5 31581
refl 31566
law 31583
subst 31580 31566 31578 31582 31584
= 30039 208
refl 9
law 31587
subst 31586 8 13 1749 31588
subst 30040 31578 31566 31585 31589
subst 30269 9 31566 31590 30044
intro 31591
gen 31592
mp 31569 31577 31593
gen 31594
mp 16 31565 31595
intro 31596
+ 6 208
s 30026
= 31598 31599
imp 10 31600
all 31601
+ 208 0
= 31603 28384
ind 10
+ 6 0
= 31606 1
subst 30210 1 4901 31526 30232
add0 208
law 31609
subst 31607 208 28384 31608 31610
mp 31604 31605 31611
+ 183 6
= 31613 1
s 7
s 30270
= 31616 1
s 9
s 30039
= 31619 208
refl 31618
law 31621
subst 31620 9 30026 30047 31622
= 31616 208
refl 31615
law 31625
subst 31624 7 9 1749 31626
subst 31617 31618 31599 31623 31627
addS 6 1
law 31629
subst 31614 31615 31599 31628 31630
intro 31631
gen 31632
mp 31602 31612 31633
gen 31634
mp 12 31597 31635
intro 31636
+ 0 208
= 31638 208
imp 3 31639
all 31640
= 29126 0
ind 3
mp 31642 31643 29128
+ 0 6
= 31645 1
s 2
s 26547
= 31648 208
refl 31647
law 31650
subst 31649 2 1 1749 31651
addS 0 1
law 31653
subst 31646 31647 208 31652 31654
intro 31655
gen 31656
mp 31641 31644 31657
mp 4 31637 31658"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = ((n2 * n2) * (n2 * n2))) → False)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = ((n2 * n2) * (n2 * n2))) → False))))))) :=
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
