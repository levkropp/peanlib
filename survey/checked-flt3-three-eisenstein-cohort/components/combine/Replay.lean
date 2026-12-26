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
  peanis_table% "v n19
z
+ 0 1
v n18
+ 3 1
= 2 4
v n17
+ 6 1
v n16
+ 8 1
= 7 9
bot
imp 10 11
imp 5 12
imp 13 11
imp 14 11
v n3
* 1 16
s 1
v n2
* 18 19
+ 17 20
v n1
* 1 22
v n0
* 18 24
+ 23 25
+ 21 26
v n30
+ 27 28
* 18 16
* 1 19
+ 30 31
* 18 22
* 1 24
+ 33 34
+ 32 35
v n31
+ 36 37
= 29 38
+ 26 32
+ 40 26
v n28
+ 41 42
+ 35 21
+ 44 35
v n29
+ 45 46
= 43 47
imp 48 11
imp 39 49
imp 50 11
imp 51 11
all 52
imp 53 11
imp 54 11
all 55
imp 56 11
imp 57 11
all 58
imp 59 11
imp 60 11
all 61
imp 62 11
imp 63 11
v n26
+ 27 65
v n27
+ 36 67
= 66 68
v n24
+ 41 70
v n25
+ 45 72
= 71 73
imp 74 11
imp 69 75
imp 76 11
imp 77 11
all 78
imp 79 11
imp 80 11
all 81
imp 82 11
imp 83 11
all 84
imp 85 11
imp 86 11
all 87
imp 88 11
imp 89 11
v n22
+ 27 91
v n23
+ 36 93
= 92 94
v n20
+ 41 96
v n21
+ 45 98
= 97 99
imp 100 11
imp 95 101
imp 102 11
imp 103 11
all 104
imp 105 11
imp 106 11
all 107
imp 108 11
imp 109 11
all 110
imp 111 11
imp 112 11
all 113
imp 114 11
v n7
v n35
* 116 117
v n6
v n34
* 119 120
+ 118 121
v n4
v n33
* 123 124
v n5
v n32
* 126 127
+ 125 128
+ 122 129
* 16 37
* 19 28
+ 131 132
* 24 46
* 22 42
+ 134 135
+ 133 136
+ 130 137
+ 138 1
* 119 117
* 116 120
+ 140 141
* 126 124
* 123 127
+ 143 144
+ 142 145
* 19 37
* 16 28
+ 147 148
* 22 46
* 24 42
+ 150 151
+ 149 152
+ 146 153
+ 154 18
= 139 155
* 116 124
* 119 127
+ 157 158
* 126 117
* 123 120
+ 160 161
+ 159 162
+ 163 129
* 16 46
* 19 42
+ 165 166
* 22 37
* 24 28
+ 168 169
+ 167 170
+ 171 136
+ 164 172
+ 173 1
* 119 124
* 116 127
+ 175 176
* 123 117
* 126 120
+ 178 179
+ 177 180
+ 181 145
* 19 46
* 16 42
+ 183 184
* 24 37
* 22 28
+ 186 187
+ 185 188
+ 189 152
+ 182 190
+ 191 1
= 174 192
imp 193 11
imp 156 194
imp 195 11
imp 196 11
all 197
imp 198 11
imp 199 11
all 200
imp 201 11
imp 202 11
all 203
imp 204 11
imp 205 11
all 206
imp 207 11
imp 208 11
all 209
imp 210 11
imp 211 11
all 212
imp 213 11
imp 214 11
all 215
imp 216 11
imp 217 11
all 218
imp 219 11
* 0 16
* 3 19
+ 221 222
* 8 22
* 6 24
+ 224 225
+ 223 226
+ 227 1
* 3 16
* 0 19
+ 229 230
* 6 22
* 8 24
+ 232 233
+ 231 234
+ 235 18
= 228 236
* 0 22
* 3 24
+ 238 239
* 6 16
* 8 19
+ 241 242
+ 240 243
+ 244 226
+ 245 1
* 3 22
* 0 24
+ 247 248
* 8 16
* 6 19
+ 250 251
+ 249 252
+ 253 234
+ 254 1
= 246 255
imp 256 11
imp 237 257
imp 258 11
imp 259 11
all 260
imp 261 11
imp 262 11
all 263
imp 264 11
imp 265 11
all 266
imp 267 11
imp 268 11
all 269
imp 270 11
* 37 37
* 28 28
+ 272 273
* 42 46
* 46 42
+ 275 276
+ 274 277
+ 278 19
* 28 37
* 37 28
+ 280 281
* 46 46
* 42 42
+ 283 284
+ 282 285
+ 286 16
= 279 287
* 37 46
* 28 42
+ 289 290
* 46 37
* 42 28
+ 292 293
+ 291 294
+ 295 277
+ 296 24
* 28 46
* 37 42
+ 298 299
* 42 37
* 46 28
+ 301 302
+ 300 303
+ 304 285
+ 305 22
= 297 306
imp 307 11
imp 288 308
imp 309 11
v n14
+ 137 311
v n15
+ 153 313
= 312 314
v n12
+ 172 316
v n13
+ 190 318
= 317 319
imp 320 11
imp 315 321
imp 322 11
imp 323 11
imp 310 324
imp 325 11
imp 326 11
all 327
imp 328 11
imp 329 11
all 330
imp 331 11
imp 332 11
all 333
imp 334 11
imp 335 11
all 336
imp 337 11
* 67 67
* 65 65
+ 339 340
* 70 72
* 72 70
+ 342 343
+ 341 344
+ 345 19
* 65 67
* 67 65
+ 347 348
* 72 72
* 70 70
+ 350 351
+ 349 352
+ 353 16
= 346 354
* 67 72
* 65 70
+ 356 357
* 72 67
* 70 65
+ 359 360
+ 358 361
+ 362 344
+ 363 24
* 65 72
* 67 70
+ 365 366
* 70 67
* 72 65
+ 368 369
+ 367 370
+ 371 352
+ 372 22
= 364 373
imp 374 11
imp 355 375
imp 376 11
* 16 67
* 19 65
+ 378 379
* 24 72
* 22 70
+ 381 382
+ 380 383
v n10
+ 384 385
* 19 67
* 16 65
+ 387 388
* 22 72
* 24 70
+ 390 391
+ 389 392
v n11
+ 393 394
= 386 395
* 16 72
* 19 70
+ 397 398
* 22 67
* 24 65
+ 400 401
+ 399 402
+ 403 383
v n8
+ 404 405
* 19 72
* 16 70
+ 407 408
* 24 67
* 22 65
+ 410 411
+ 409 412
+ 413 392
v n9
+ 414 415
= 406 416
imp 417 11
imp 396 418
imp 419 11
imp 420 11
imp 377 421
imp 422 11
imp 423 11
all 424
imp 425 11
imp 426 11
all 427
imp 428 11
imp 429 11
all 430
imp 431 11
imp 432 11
all 433
imp 434 11
* 93 93
* 91 91
+ 436 437
* 96 98
* 98 96
+ 439 440
+ 438 441
+ 442 19
* 91 93
* 93 91
+ 444 445
* 98 98
* 96 96
+ 447 448
+ 446 449
+ 450 16
= 443 451
* 93 98
* 91 96
+ 453 454
* 98 93
* 96 91
+ 456 457
+ 455 458
+ 459 441
+ 460 24
* 91 98
* 93 96
+ 462 463
* 96 93
* 98 91
+ 465 466
+ 464 467
+ 468 449
+ 469 22
= 461 470
imp 471 11
imp 452 472
imp 473 11
* 16 93
* 19 91
+ 475 476
* 24 98
* 22 96
+ 478 479
+ 477 480
+ 481 119
* 19 93
* 16 91
+ 483 484
* 22 98
* 24 96
+ 486 487
+ 485 488
+ 489 116
= 482 490
* 16 98
* 19 96
+ 492 493
* 22 93
* 24 91
+ 495 496
+ 494 497
+ 498 480
+ 499 123
* 19 98
* 16 96
+ 501 502
* 24 93
* 22 91
+ 504 505
+ 503 506
+ 507 488
+ 508 126
= 500 509
imp 510 11
imp 491 511
imp 512 11
imp 513 11
imp 474 514
imp 515 11
imp 516 11
all 517
imp 518 11
imp 519 11
all 520
imp 521 11
imp 522 11
all 523
imp 524 11
imp 525 11
all 526
imp 527 11
+ 394 116
* 311 16
* 313 19
+ 530 531
* 318 22
* 316 24
+ 533 534
+ 532 535
+ 529 536
+ 385 119
* 313 16
* 311 19
+ 539 540
* 316 22
* 318 24
+ 542 543
+ 541 544
+ 538 545
= 537 546
+ 415 126
* 311 22
* 313 24
+ 549 550
* 316 16
* 318 19
+ 552 553
+ 551 554
+ 555 535
+ 548 556
+ 405 123
* 313 22
* 311 24
+ 559 560
* 318 16
* 316 19
+ 562 563
+ 561 564
+ 565 544
+ 558 566
= 557 567
imp 568 11
imp 547 569
imp 570 11
imp 571 11
imp 528 572
imp 573 11
imp 574 11
imp 435 575
imp 576 11
imp 577 11
imp 338 578
imp 579 11
imp 580 11
imp 271 581
imp 582 11
imp 583 11
imp 220 584
imp 585 11
imp 586 11
imp 115 587
imp 588 11
imp 589 11
imp 90 590
imp 591 11
imp 592 11
imp 64 593
imp 594 11
imp 595 11
imp 15 596
imp 597 11
* 1 0
s 18
s 600
s 601
s 602
s 603
s 604
s 605
s 606
* 607 3
+ 599 608
* 607 6
* 1 8
+ 610 611
+ 609 612
v n50
* 1 93
* 18 91
+ 615 616
* 1 98
* 1 96
+ 618 619
+ 617 620
+ 614 621
+ 613 622
* 607 0
* 1 3
+ 624 625
* 1 6
* 607 8
+ 627 628
+ 626 629
v n51
* 18 93
* 1 91
+ 632 633
+ 634 620
+ 631 635
+ 630 636
= 623 637
+ 629 609
+ 639 612
v n48
* 18 96
+ 618 642
+ 615 633
+ 643 644
+ 645 620
+ 641 646
+ 640 647
+ 612 626
+ 649 629
v n49
* 18 98
+ 652 619
+ 653 644
+ 654 620
+ 651 655
+ 650 656
= 648 657
imp 658 11
imp 638 659
imp 660 11
* 1 313
* 18 311
+ 662 663
* 1 318
* 18 316
+ 665 666
+ 664 667
+ 644 653
+ 614 669
+ 668 670
* 18 313
* 1 311
+ 672 673
* 18 318
* 1 316
+ 675 676
+ 674 677
+ 644 643
+ 631 679
+ 678 680
= 671 681
+ 667 674
+ 683 667
+ 620 617
+ 685 653
+ 641 686
+ 684 687
+ 677 664
+ 689 677
+ 620 634
+ 691 643
+ 651 692
+ 690 693
= 688 694
imp 695 11
imp 682 696
imp 697 11
* 1 394
* 18 385
+ 699 700
* 1 415
* 18 405
+ 702 703
+ 701 704
+ 634 643
+ 614 706
+ 705 707
* 18 394
* 1 385
+ 709 710
* 18 415
* 1 405
+ 712 713
+ 711 714
+ 617 653
+ 631 716
+ 715 717
= 708 718
+ 704 711
+ 720 704
+ 653 634
+ 722 643
+ 641 723
+ 721 724
+ 714 701
+ 726 714
+ 643 617
+ 728 653
+ 651 729
+ 727 730
= 725 731
imp 732 11
imp 719 733
imp 734 11
* 1 116
* 1 119
+ 736 737
* 601 126
* 1 123
+ 739 740
+ 738 741
v n42
+ 742 743
* 1 126
* 601 123
+ 745 746
+ 738 747
v n43
+ 748 749
= 744 750
+ 745 740
* 601 119
+ 736 753
+ 752 754
+ 755 741
v n40
+ 756 757
* 601 116
+ 759 737
+ 752 760
+ 761 747
v n41
+ 762 763
= 758 764
imp 765 11
imp 751 766
imp 767 11
* 394 394
* 385 385
+ 769 770
* 405 415
* 415 405
+ 772 773
+ 771 774
+ 775 19
* 385 394
* 394 385
+ 777 778
* 415 415
* 405 405
+ 780 781
+ 779 782
+ 783 16
= 776 784
* 394 415
* 385 405
+ 786 787
* 415 394
* 405 385
+ 789 790
+ 788 791
+ 792 774
+ 793 24
* 385 415
* 394 405
+ 795 796
* 405 394
* 415 385
+ 798 799
+ 797 800
+ 801 782
+ 802 22
= 794 803
imp 804 11
imp 785 805
imp 806 11
* 16 394
* 19 385
+ 808 809
* 24 415
* 22 405
+ 811 812
+ 810 813
+ 814 119
* 19 394
* 16 385
+ 816 817
* 22 415
* 24 405
+ 819 820
+ 818 821
+ 822 116
= 815 823
* 16 415
* 19 405
+ 825 826
* 22 394
* 24 385
+ 828 829
+ 827 830
+ 831 813
+ 832 123
* 19 415
* 16 405
+ 834 835
* 24 394
* 22 385
+ 837 838
+ 836 839
+ 840 821
+ 841 126
= 833 842
imp 843 11
imp 824 844
imp 845 11
imp 846 11
imp 807 847
imp 848 11
imp 849 11
all 850
imp 851 11
imp 852 11
all 853
imp 854 11
imp 855 11
all 856
imp 857 11
imp 858 11
all 859
imp 860 11
* 313 394
* 311 385
+ 862 863
* 316 415
* 318 405
+ 865 866
+ 864 867
* 0 868
* 311 394
* 313 385
+ 870 871
* 318 415
* 316 405
+ 873 874
+ 872 875
* 3 876
+ 869 877
* 313 415
* 311 405
+ 879 880
* 318 394
* 316 385
+ 882 883
+ 881 884
+ 885 867
* 8 886
* 311 415
* 313 405
+ 888 889
* 316 394
* 318 385
+ 891 892
+ 890 893
+ 894 875
* 6 895
+ 887 896
+ 878 897
v n38
* 899 16
v n39
* 901 19
+ 900 902
v n37
* 904 22
v n36
* 906 24
+ 905 907
+ 903 908
+ 898 909
* 3 868
* 0 876
+ 911 912
* 6 886
* 8 895
+ 914 915
+ 913 916
* 901 16
* 899 19
+ 918 919
* 906 22
* 904 24
+ 921 922
+ 920 923
+ 917 924
= 910 925
* 0 886
* 3 895
+ 927 928
* 6 868
* 8 876
+ 930 931
+ 929 932
+ 933 897
* 899 22
* 901 24
+ 935 936
* 906 16
* 904 19
+ 938 939
+ 937 940
+ 941 908
+ 934 942
* 3 886
* 0 895
+ 944 945
* 8 868
* 6 876
+ 947 948
+ 946 949
+ 950 916
* 901 22
* 899 24
+ 952 953
* 904 16
* 906 19
+ 955 956
+ 954 957
+ 958 923
+ 951 959
= 943 960
imp 961 11
imp 926 962
imp 963 11
+ 27 3
+ 36 0
= 965 966
+ 41 8
+ 45 6
= 968 969
imp 970 11
imp 967 971
imp 972 11
imp 973 11
all 974
imp 975 11
imp 976 11
all 977
imp 978 11
imp 979 11
all 980
imp 981 11
imp 982 11
all 983
imp 984 11
imp 985 11
+ 27 311
+ 36 313
= 987 988
+ 41 316
+ 45 318
= 990 991
imp 992 11
imp 989 993
imp 994 11
imp 995 11
all 996
imp 997 11
imp 998 11
all 999
imp 1000 11
imp 1001 11
all 1002
imp 1003 11
imp 1004 11
all 1005
imp 1006 11
imp 1007 11
* 116 67
* 119 65
+ 1009 1010
* 123 72
* 126 70
+ 1012 1013
+ 1011 1014
+ 1015 481
+ 1016 1
* 119 67
* 116 65
+ 1018 1019
* 126 72
* 123 70
+ 1021 1022
+ 1020 1023
+ 1024 489
+ 1025 18
= 1017 1026
* 116 72
* 119 70
+ 1028 1029
* 126 67
* 123 65
+ 1031 1032
+ 1030 1033
+ 1034 1014
+ 1035 499
+ 1036 1
* 119 72
* 116 70
+ 1038 1039
* 123 67
* 126 65
+ 1041 1042
+ 1040 1043
+ 1044 1023
+ 1045 508
+ 1046 1
= 1037 1047
imp 1048 11
imp 1027 1049
imp 1050 11
imp 1051 11
all 1052
imp 1053 11
imp 1054 11
all 1055
imp 1056 11
imp 1057 11
all 1058
imp 1059 11
imp 1060 11
all 1061
imp 1062 11
imp 1063 11
all 1064
imp 1065 11
imp 1066 11
all 1067
imp 1068 11
imp 1069 11
all 1070
imp 1071 11
imp 1072 11
all 1073
imp 1074 11
* 16 0
* 19 3
+ 1076 1077
* 24 6
* 22 8
+ 1079 1080
+ 1078 1081
+ 1015 1082
+ 1083 1
* 19 0
* 16 3
+ 1085 1086
* 22 6
* 24 8
+ 1088 1089
+ 1087 1090
+ 1024 1091
+ 1092 18
= 1084 1093
* 16 6
* 19 8
+ 1095 1096
* 22 0
* 24 3
+ 1098 1099
+ 1097 1100
+ 1101 1081
+ 1035 1102
+ 1103 1
* 19 6
* 16 8
+ 1105 1106
* 24 0
* 22 3
+ 1108 1109
+ 1107 1110
+ 1111 1090
+ 1045 1112
+ 1113 1
= 1104 1114
imp 1115 11
imp 1094 1116
imp 1117 11
imp 1118 11
all 1119
imp 1120 11
imp 1121 11
all 1122
imp 1123 11
imp 1124 11
all 1125
imp 1126 11
imp 1127 11
all 1128
imp 1129 11
imp 1130 11
all 1131
imp 1132 11
imp 1133 11
all 1134
imp 1135 11
imp 1136 11
all 1137
imp 1138 11
imp 1139 11
all 1140
imp 1141 11
* 116 93
* 119 91
+ 1143 1144
* 123 98
* 126 96
+ 1146 1147
+ 1145 1148
+ 1149 1082
+ 1150 1
* 119 93
* 116 91
+ 1152 1153
* 126 98
* 123 96
+ 1155 1156
+ 1154 1157
+ 1158 1091
+ 1159 18
= 1151 1160
* 116 98
* 119 96
+ 1162 1163
* 126 93
* 123 91
+ 1165 1166
+ 1164 1167
+ 1168 1148
+ 1169 1102
+ 1170 1
* 119 98
* 116 96
+ 1172 1173
* 123 93
* 126 91
+ 1175 1176
+ 1174 1177
+ 1178 1157
+ 1179 1112
+ 1180 1
= 1171 1181
imp 1182 11
imp 1161 1183
imp 1184 11
imp 1185 11
all 1186
imp 1187 11
imp 1188 11
all 1189
imp 1190 11
imp 1191 11
all 1192
imp 1193 11
imp 1194 11
all 1195
imp 1196 11
imp 1197 11
all 1198
imp 1199 11
imp 1200 11
all 1201
imp 1202 11
imp 1203 11
all 1204
imp 1205 11
imp 1206 11
all 1207
imp 1208 11
+ 313 1
+ 311 1
= 1210 1211
+ 318 1
+ 316 1
= 1213 1214
imp 1215 11
imp 1212 1216
imp 1217 11
imp 1218 11
+ 394 1
+ 385 1
= 1220 1221
+ 415 1
+ 405 1
= 1223 1224
imp 1225 11
imp 1222 1226
imp 1227 11
imp 1228 11
imp 1229 11
imp 1219 1230
imp 1231 11
imp 1232 11
imp 15 1233
imp 1234 11
imp 1235 11
imp 1209 1236
imp 1237 11
imp 1238 11
imp 1142 1239
imp 1240 11
imp 1241 11
imp 1075 1242
imp 1243 11
imp 1244 11
imp 1008 1245
imp 1246 11
imp 1247 11
imp 986 1248
imp 1249 11
imp 1250 11
imp 964 1251
imp 1252 11
imp 1253 11
imp 861 1254
imp 1255 11
imp 1256 11
imp 768 1257
imp 1258 11
imp 1259 11
imp 735 1260
imp 1261 11
imp 1262 11
imp 698 1263
imp 1264 11
imp 1265 11
imp 661 1266
imp 1267 11
imp 1268 11
all 1269
imp 1270 11
imp 1271 11
all 1272
imp 1273 11
imp 1274 11
all 1275
imp 1276 11
imp 1277 11
all 1278
imp 1279 11
imp 1280 11
all 1281
imp 1282 11
imp 1283 11
all 1284
imp 1285 11
imp 1286 11
all 1287
imp 1288 11
imp 1289 11
all 1290
imp 1291 11
imp 1292 11
all 1293
imp 1294 11
imp 1295 11
all 1296
imp 1297 11
imp 1298 11
all 1299
imp 1300 11
imp 1301 11
all 1302
imp 1303 11
imp 1304 11
all 1305
imp 1306 11
imp 1307 11
all 1308
imp 1309 11
imp 1310 11
all 1311
imp 1312 11
imp 1313 11
all 1314
imp 1315 11
imp 1316 11
all 1317
imp 1318 11
imp 1319 11
all 1320
imp 1321 11
imp 1322 11
all 1323
imp 1324 11
imp 1325 11
all 1326
imp 1327 11
imp 1328 11
all 1329
imp 1330 11
imp 1331 11
all 1332
imp 1333 11
imp 1334 11
all 1335
imp 1336 11
imp 1337 11
all 1338
imp 1339 11
imp 598 1340
all 1341
all 1342
all 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
all 1351
all 1352
all 1353
all 1354
all 1355
all 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
all 1363
all 1364
all 1365
all 1366
all 1367
all 1368
+ 42 1
+ 67 1
= 1370 1371
+ 65 1
+ 72 1
= 1373 1374
imp 1375 11
imp 1372 1376
imp 1377 11
imp 1378 11
* 42 16
* 67 19
+ 1380 1381
* 72 22
* 65 24
+ 1383 1384
+ 1382 1385
+ 1386 1
* 67 16
* 42 19
+ 1388 1389
* 65 22
* 72 24
+ 1391 1392
+ 1390 1393
+ 1394 18
= 1387 1395
* 42 22
* 67 24
+ 1397 1398
* 65 16
* 72 19
+ 1400 1401
+ 1399 1402
+ 1403 1385
+ 1404 1
* 67 22
* 42 24
+ 1406 1407
* 72 16
* 65 19
+ 1409 1410
+ 1408 1411
+ 1412 1393
+ 1413 1
= 1405 1414
imp 1415 11
imp 1396 1416
imp 1417 11
imp 1418 11
all 1419
imp 1420 11
imp 1421 11
all 1422
imp 1423 11
imp 1424 11
all 1425
imp 1426 11
imp 1427 11
all 1428
imp 1429 11
+ 284 339
* 42 72
+ 348 1432
+ 1431 1433
+ 340 350
+ 1434 1435
+ 1436 1
* 67 42
* 42 67
+ 1438 1439
* 42 65
+ 1441 356
+ 1440 1442
+ 369 365
+ 1443 1444
+ 1445 24
= 1437 1446
+ 619 624
+ 608 627
+ 1448 1449
* 1 127
* 18 37
+ 1451 1452
* 1 28
* 1 46
+ 1454 1455
+ 1453 1456
+ 117 1457
+ 1450 1458
* 607 96
+ 1460 599
+ 625 610
+ 1461 1462
* 18 127
* 1 37
+ 1464 1465
+ 1466 1456
+ 906 1467
+ 1463 1468
= 1459 1469
+ 1462 1448
+ 1471 1449
* 18 46
+ 1454 1473
+ 1451 1465
+ 1474 1475
+ 1476 1456
+ 124 1477
+ 1472 1478
+ 1449 1461
+ 1480 1462
* 18 28
+ 1482 1455
+ 1483 1475
+ 1484 1456
+ 120 1485
+ 1481 1486
= 1479 1487
imp 1488 11
imp 1470 1489
imp 1490 11
+ 611 672
+ 673 675
+ 1492 1493
+ 1475 1483
+ 117 1495
+ 1494 1496
* 18 8
+ 1498 662
+ 663 665
+ 1499 1500
+ 1475 1474
+ 906 1502
+ 1501 1503
= 1497 1504
+ 1493 1499
+ 1506 1493
+ 1456 1453
+ 1508 1483
+ 124 1509
+ 1507 1510
+ 1500 1492
+ 1512 1500
+ 1456 1466
+ 1514 1474
+ 120 1515
+ 1513 1516
= 1511 1517
imp 1518 11
imp 1505 1519
imp 1520 11
+ 676 709
+ 710 712
+ 1522 1523
+ 1466 1474
+ 117 1525
+ 1524 1526
+ 666 699
+ 700 702
+ 1528 1529
+ 1453 1483
+ 906 1531
+ 1530 1532
= 1527 1533
+ 1523 1528
+ 1535 1523
+ 1483 1466
+ 1537 1474
+ 124 1538
+ 1536 1539
+ 1529 1522
+ 1541 1529
+ 1474 1453
+ 1543 1483
+ 120 1544
+ 1542 1545
= 1540 1546
imp 1547 11
imp 1534 1548
imp 1549 11
+ 713 736
+ 753 745
+ 1551 1552
+ 1553 67
+ 737 739
+ 1551 1555
+ 1556 42
= 1554 1557
+ 737 745
+ 713 759
+ 1559 1560
+ 1561 1552
+ 1562 72
* 601 405
+ 1564 736
+ 1559 1565
+ 1566 1555
+ 1567 65
= 1563 1568
imp 1569 11
imp 1558 1570
imp 1571 11
* 316 316
+ 1573 769
+ 799 795
+ 1574 1575
+ 1576 19
* 394 316
+ 1578 891
+ 770 780
+ 1579 1580
+ 1581 16
= 1577 1582
+ 883 786
* 385 316
+ 1585 789
+ 1584 1586
+ 1587 1575
+ 1588 24
+ 778 865
* 415 316
+ 1591 777
+ 1590 1592
+ 1593 1580
+ 1594 22
= 1589 1595
imp 1596 11
imp 1583 1597
imp 1598 11
* 16 316
+ 1600 816
+ 829 819
+ 1601 1602
+ 1603 116
* 19 316
+ 1605 808
+ 838 811
+ 1606 1607
+ 1608 405
= 1604 1609
+ 817 834
* 22 316
+ 1612 837
+ 1611 1613
+ 1614 1602
+ 1615 126
+ 809 825
* 24 316
+ 1618 828
+ 1617 1619
+ 1620 1607
+ 1621 119
= 1616 1622
imp 1623 11
imp 1610 1624
imp 1625 11
imp 1626 11
imp 1599 1627
imp 1628 11
imp 1629 11
all 1630
imp 1631 11
imp 1632 11
all 1633
imp 1634 11
imp 1635 11
all 1636
imp 1637 11
imp 1638 11
all 1639
imp 1640 11
* 8 316
+ 1642 862
+ 892 888
+ 1643 1644
* 96 1645
* 313 316
* 8 394
+ 1647 1648
+ 863 873
+ 1649 1650
* 0 1651
+ 1646 1652
* 8 385
+ 1654 879
* 311 316
+ 1656 882
+ 1655 1657
+ 1658 1644
* 6 1659
* 8 415
+ 871 1661
* 318 316
+ 1663 870
+ 1662 1664
+ 1665 1650
* 3 1666
+ 1660 1667
+ 1653 1668
* 93 123
* 70 16
+ 1670 1671
* 91 19
* 98 22
+ 1673 1674
+ 1672 1675
+ 1669 1676
* 0 1645
* 96 1651
+ 1678 1679
* 3 1659
* 6 1666
+ 1681 1682
+ 1680 1683
* 70 123
* 93 16
+ 1685 1686
* 98 19
* 91 22
+ 1688 1689
+ 1687 1690
+ 1684 1691
= 1677 1692
* 96 1659
* 0 1666
+ 1694 1695
* 3 1645
* 6 1651
+ 1697 1698
+ 1696 1699
+ 1700 1668
* 93 19
* 70 22
+ 1702 1703
* 98 123
* 91 16
+ 1705 1706
+ 1704 1707
+ 1708 1675
+ 1701 1709
* 0 1659
* 96 1666
+ 1711 1712
* 6 1645
* 3 1651
+ 1714 1715
+ 1713 1716
+ 1717 1683
* 70 19
* 93 22
+ 1719 1720
* 91 123
* 98 16
+ 1722 1723
+ 1721 1724
+ 1725 1690
+ 1718 1726
= 1710 1727
imp 1728 11
imp 1693 1729
imp 1730 11
+ 27 0
+ 36 96
= 1732 1733
+ 41 6
+ 45 3
= 1735 1736
imp 1737 11
imp 1734 1738
imp 1739 11
imp 1740 11
all 1741
imp 1742 11
imp 1743 11
all 1744
imp 1745 11
imp 1746 11
all 1747
imp 1748 11
imp 1749 11
all 1750
imp 1751 11
imp 1752 11
+ 27 313
+ 36 8
= 1754 1755
+ 41 318
+ 45 311
= 1757 1758
imp 1759 11
imp 1756 1760
imp 1761 11
imp 1762 11
all 1763
imp 1764 11
imp 1765 11
all 1766
imp 1767 11
imp 1768 11
all 1769
imp 1770 11
imp 1771 11
all 1772
imp 1773 11
imp 1774 11
* 116 42
+ 1776 1018
+ 1032 1021
+ 1777 1778
+ 408 483
+ 496 486
+ 1780 1781
+ 1779 1782
+ 1783 1
* 119 42
+ 1785 1009
+ 1042 1012
+ 1786 1787
+ 398 475
+ 505 478
+ 1789 1790
+ 1788 1791
+ 1792 18
= 1784 1793
+ 1019 1038
* 126 42
+ 1796 1041
+ 1795 1797
+ 1798 1778
+ 484 501
+ 382 504
+ 1800 1801
+ 1802 1781
+ 1799 1803
+ 1804 1
+ 1010 1028
* 123 42
+ 1807 1031
+ 1806 1808
+ 1809 1787
+ 476 492
+ 391 495
+ 1811 1812
+ 1813 1790
+ 1810 1814
+ 1815 1
= 1805 1816
imp 1817 11
imp 1794 1818
imp 1819 11
imp 1820 11
all 1821
imp 1822 11
imp 1823 11
all 1824
imp 1825 11
imp 1826 11
all 1827
imp 1828 11
imp 1829 11
all 1830
imp 1831 11
imp 1832 11
all 1833
imp 1834 11
imp 1835 11
all 1836
imp 1837 11
imp 1838 11
all 1839
imp 1840 11
imp 1841 11
all 1842
imp 1843 11
+ 502 1085
+ 1099 1088
+ 1845 1846
+ 1779 1847
+ 1848 1
+ 493 1076
+ 1109 1079
+ 1850 1851
+ 1788 1852
+ 1853 18
= 1849 1854
+ 1086 1105
+ 479 1108
+ 1856 1857
+ 1858 1846
+ 1799 1859
+ 1860 1
+ 1077 1095
+ 487 1098
+ 1862 1863
+ 1864 1851
+ 1810 1865
+ 1866 1
= 1861 1867
imp 1868 11
imp 1855 1869
imp 1870 11
imp 1871 11
all 1872
imp 1873 11
imp 1874 11
all 1875
imp 1876 11
imp 1877 11
all 1878
imp 1879 11
imp 1880 11
all 1881
imp 1882 11
imp 1883 11
all 1884
imp 1885 11
imp 1886 11
all 1887
imp 1888 11
imp 1889 11
all 1890
imp 1891 11
imp 1892 11
all 1893
imp 1894 11
+ 1039 1152
+ 1166 1155
+ 1896 1897
+ 1898 1847
+ 1899 1
+ 1029 1143
+ 1176 1146
+ 1901 1902
+ 1903 1852
+ 1904 18
= 1900 1905
+ 1153 1172
+ 1013 1175
+ 1907 1908
+ 1909 1897
+ 1910 1859
+ 1911 1
+ 1144 1162
+ 1022 1165
+ 1913 1914
+ 1915 1902
+ 1916 1865
+ 1917 1
= 1912 1918
imp 1919 11
imp 1906 1920
imp 1921 11
imp 1922 11
all 1923
imp 1924 11
imp 1925 11
all 1926
imp 1927 11
imp 1928 11
all 1929
imp 1930 11
imp 1931 11
all 1932
imp 1933 11
imp 1934 11
all 1935
imp 1936 11
imp 1937 11
all 1938
imp 1939 11
imp 1940 11
all 1941
imp 1942 11
imp 1943 11
all 1944
imp 1945 11
+ 96 1
= 1947 2
= 4 7
imp 1949 11
imp 1948 1950
imp 1951 11
imp 1952 11
= 9 1210
= 1211 1213
imp 1955 11
imp 1954 1956
imp 1957 11
imp 1958 11
= 1214 1220
= 1221 1223
imp 1961 11
imp 1960 1962
imp 1963 11
imp 1964 11
imp 1965 11
imp 1959 1966
imp 1967 11
imp 1968 11
imp 1953 1969
imp 1970 11
imp 1971 11
imp 1946 1972
imp 1973 11
imp 1974 11
imp 1895 1975
imp 1976 11
imp 1977 11
imp 1844 1978
imp 1979 11
imp 1980 11
imp 1775 1981
imp 1982 11
imp 1983 11
imp 1753 1984
imp 1985 11
imp 1986 11
imp 1731 1987
imp 1988 11
imp 1989 11
imp 1641 1990
imp 1991 11
imp 1992 11
imp 1572 1993
imp 1994 11
imp 1995 11
imp 1550 1996
imp 1997 11
imp 1998 11
imp 1521 1999
imp 2000 11
imp 2001 11
imp 1491 2002
imp 2003 11
* 0 0
+ 448 2005
* 0 3
* 96 6
+ 2007 2008
+ 2006 2009
* 3 3
* 6 6
+ 2011 2012
+ 2010 2013
+ 2014 1
* 0 96
* 96 0
+ 2016 2017
* 96 3
* 0 6
+ 2019 2020
+ 2018 2021
* 6 3
* 3 6
+ 2023 2024
+ 2022 2025
+ 2026 24
= 2015 2027
s 22
+ 2029 24
= 2030 28
imp 2031 11
all 2032
imp 2033 11
+ 27 37
+ 36 127
= 2035 2036
+ 41 46
+ 45 28
= 2038 2039
imp 2040 11
imp 2037 2041
imp 2042 11
imp 2043 11
all 2044
imp 2045 11
imp 2046 11
all 2047
imp 2048 11
imp 2049 11
all 2050
imp 2051 11
imp 2052 11
all 2053
imp 2054 11
imp 2055 11
+ 27 67
+ 36 42
= 2057 2058
+ 41 72
+ 45 65
= 2060 2061
imp 2062 11
imp 2059 2063
imp 2064 11
imp 2065 11
all 2066
imp 2067 11
imp 2068 11
all 2069
imp 2070 11
imp 2071 11
all 2072
imp 2073 11
imp 2074 11
all 2075
imp 2076 11
imp 2077 11
+ 27 93
+ 36 70
= 2079 2080
+ 41 98
+ 45 91
= 2082 2083
imp 2084 11
imp 2081 2085
imp 2086 11
imp 2087 11
all 2088
imp 2089 11
imp 2090 11
all 2091
imp 2092 11
imp 2093 11
all 2094
imp 2095 11
imp 2096 11
all 2097
imp 2098 11
* 116 906
+ 2100 140
+ 161 143
+ 2101 2102
* 16 127
+ 2104 147
+ 169 150
+ 2105 2106
+ 2103 2107
+ 2108 1
* 119 906
+ 2110 118
+ 179 125
+ 2111 2112
* 19 127
+ 2114 131
+ 187 134
+ 2115 2116
+ 2113 2117
+ 2118 18
= 2109 2119
+ 141 175
* 126 906
+ 2122 178
+ 2121 2123
+ 2124 2102
+ 148 183
* 22 127
+ 2127 186
+ 2126 2128
+ 2129 2106
+ 2125 2130
+ 2131 1
+ 121 157
* 123 906
+ 2134 160
+ 2133 2135
+ 2136 2112
+ 132 165
* 24 127
+ 2139 168
+ 2138 2140
+ 2141 2116
+ 2137 2142
+ 2143 1
= 2132 2144
imp 2145 11
imp 2120 2146
imp 2147 11
imp 2148 11
all 2149
imp 2150 11
imp 2151 11
all 2152
imp 2153 11
imp 2154 11
all 2155
imp 2156 11
imp 2157 11
all 2158
imp 2159 11
imp 2160 11
all 2161
imp 2162 11
imp 2163 11
all 2164
imp 2165 11
imp 2166 11
all 2167
imp 2168 11
imp 2169 11
all 2170
imp 2171 11
* 96 16
+ 2173 230
+ 232 239
+ 2174 2175
+ 2176 1
* 96 19
+ 221 2178
+ 247 225
+ 2179 2180
+ 2181 18
= 2177 2182
* 96 22
+ 2184 248
+ 229 251
+ 2185 2186
+ 2187 2175
+ 2188 1
* 96 24
+ 238 2190
+ 241 222
+ 2191 2192
+ 2193 2180
+ 2194 1
= 2189 2195
imp 2196 11
imp 2183 2197
imp 2198 11
imp 2199 11
all 2200
imp 2201 11
imp 2202 11
all 2203
imp 2204 11
imp 2205 11
all 2206
imp 2207 11
imp 2208 11
all 2209
imp 2210 11
* 127 127
+ 2212 272
+ 302 298
+ 2213 2214
+ 2215 19
* 37 127
* 127 37
+ 2217 2218
+ 273 283
+ 2219 2220
+ 2221 16
= 2216 2222
* 127 28
+ 2224 289
* 28 127
+ 2226 292
+ 2225 2227
+ 2228 2214
+ 2229 24
* 127 46
+ 281 2231
* 46 127
+ 2233 280
+ 2232 2234
+ 2235 2220
+ 2236 22
= 2230 2237
imp 2238 11
imp 2223 2239
imp 2240 11
+ 2107 313
+ 2117 8
= 2242 2243
+ 2130 318
+ 2142 311
= 2245 2246
imp 2247 11
imp 2244 2248
imp 2249 11
imp 2250 11
imp 2241 2251
imp 2252 11
imp 2253 11
all 2254
imp 2255 11
imp 2256 11
all 2257
imp 2258 11
imp 2259 11
all 2260
imp 2261 11
imp 2262 11
all 2263
imp 2264 11
+ 1431 1444
+ 2266 19
+ 1440 1435
+ 2268 16
= 2267 2269
* 65 42
+ 2271 359
+ 1442 2272
+ 2273 1444
+ 2274 24
* 72 42
+ 2276 347
+ 1433 2277
+ 2278 1435
+ 2279 22
= 2275 2280
imp 2281 11
imp 2270 2282
imp 2283 11
+ 184 387
+ 401 390
+ 2285 2286
+ 2287 394
+ 166 378
+ 411 381
+ 2289 2290
+ 2291 316
= 2288 2292
+ 388 407
+ 135 410
+ 2294 2295
+ 2296 2286
+ 2297 415
+ 379 397
+ 151 400
+ 2299 2300
+ 2301 2290
+ 2302 385
= 2298 2303
imp 2304 11
imp 2293 2305
imp 2306 11
imp 2307 11
imp 2284 2308
imp 2309 11
imp 2310 11
all 2311
imp 2312 11
imp 2313 11
all 2314
imp 2315 11
imp 2316 11
all 2317
imp 2318 11
imp 2319 11
all 2320
imp 2321 11
+ 351 436
+ 466 462
+ 2323 2324
+ 2325 19
* 93 70
* 70 93
+ 2327 2328
+ 437 447
+ 2329 2330
+ 2331 16
= 2326 2332
* 70 91
+ 2334 453
* 91 70
+ 2336 456
+ 2335 2337
+ 2338 2324
+ 2339 24
* 70 98
+ 445 2341
* 98 70
+ 2343 444
+ 2342 2344
+ 2345 2330
+ 2346 22
= 2340 2347
imp 2348 11
imp 2333 2349
imp 2350 11
+ 1782 116
+ 1791 405
= 2352 2353
+ 1803 126
+ 1814 119
= 2355 2356
imp 2357 11
imp 2354 2358
imp 2359 11
imp 2360 11
imp 2351 2361
imp 2362 11
imp 2363 11
all 2364
imp 2365 11
imp 2366 11
all 2367
imp 2368 11
imp 2369 11
all 2370
imp 2371 11
imp 2372 11
all 2373
imp 2374 11
+ 316 405
* 313 123
+ 2377 250
+ 540 533
+ 2378 2379
+ 2376 2380
* 8 123
+ 2382 539
+ 553 549
+ 2383 2384
+ 529 2385
= 2381 2386
+ 531 224
* 318 123
+ 2389 530
+ 2388 2390
+ 2391 2379
+ 538 2392
+ 242 559
* 311 123
+ 2395 562
+ 2394 2396
+ 2397 2384
+ 548 2398
= 2393 2399
imp 2400 11
imp 2387 2401
imp 2402 11
imp 2403 11
imp 2375 2404
imp 2405 11
imp 2406 11
imp 2322 2407
imp 2408 11
imp 2409 11
imp 2265 2410
imp 2411 11
imp 2412 11
imp 2211 2413
imp 2414 11
imp 2415 11
imp 2172 2416
imp 2417 11
imp 2418 11
imp 2099 2419
imp 2420 11
imp 2421 11
imp 2078 2422
imp 2423 11
imp 2424 11
imp 2056 2425
imp 2426 11
imp 2427 11
imp 1953 2428
imp 2429 11
imp 2430 11
imp 2034 2431
imp 2432 11
imp 2433 11
imp 2028 2434
imp 2435 11
imp 2436 11
all 2437
imp 2438 11
imp 2439 11
all 2440
imp 2441 11
imp 2442 11
all 2443
imp 2444 11
imp 2445 11
all 2446
imp 2447 11
imp 2448 11
all 2449
imp 2450 11
imp 2451 11
all 2452
imp 2453 11
imp 2454 11
all 2455
imp 2456 11
imp 2457 11
all 2458
imp 2459 11
imp 2460 11
all 2461
imp 2462 11
imp 2463 11
all 2464
imp 2465 11
imp 2466 11
all 2467
imp 2468 11
imp 2469 11
all 2470
imp 2471 11
imp 2472 11
all 2473
imp 2474 11
imp 2475 11
all 2476
imp 2477 11
imp 2478 11
all 2479
imp 2480 11
imp 2481 11
all 2482
imp 2483 11
imp 2484 11
all 2485
imp 2486 11
imp 2487 11
all 2488
imp 2489 11
imp 2490 11
all 2491
imp 2492 11
imp 2493 11
all 2494
imp 2495 11
imp 2496 11
all 2497
imp 2498 11
imp 2499 11
all 2500
imp 2501 11
imp 2502 11
all 2503
imp 2504 11
imp 2505 11
all 2506
imp 2507 11
imp 2508 11
all 2509
imp 2510 11
imp 2511 11
all 2512
imp 2513 11
imp 2514 11
all 2515
imp 2516 11
imp 2517 11
all 2518
imp 2519 11
imp 2520 11
all 2521
imp 2522 11
imp 2004 2523
imp 1447 2524
imp 1430 2525
imp 1379 2526
all 2527
all 2528
all 2529
all 2530
all 2531
all 2532
all 2533
all 2534
all 2535
all 2536
all 2537
all 2538
all 2539
all 2540
all 2541
all 2542
all 2543
all 2544
all 2545
all 2546
all 2547
all 2548
all 2549
all 2550
all 2551
all 2552
all 2553
all 2554
all 2555
all 2556
all 2557
all 2558
all 2559
all 2560
all 2561
all 2562
all 2563
imp 2028 2523
imp 2430 2565
all 2566
all 2567
all 2568
all 2569
all 2570
all 2571
all 2572
all 2573
all 2574
all 2575
all 2576
all 2577
all 2578
all 2579
all 2580
all 2581
all 2582
all 2583
all 2584
all 2585
all 2586
all 2587
all 2588
all 2589
all 2590
all 2591
all 2592
all 2593
all 2594
imp 2564 2595
imp 1369 2596"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n19
z
+ 0 1
v n18
+ 3 1
= 2 4
v n17
+ 6 1
v n16
+ 8 1
= 7 9
bot
imp 10 11
imp 5 12
imp 13 11
imp 14 11
v n3
* 1 16
s 1
v n2
* 18 19
+ 17 20
v n1
* 1 22
v n0
* 18 24
+ 23 25
+ 21 26
v n30
+ 27 28
* 18 16
* 1 19
+ 30 31
* 18 22
* 1 24
+ 33 34
+ 32 35
v n31
+ 36 37
= 29 38
+ 26 32
+ 40 26
v n28
+ 41 42
+ 35 21
+ 44 35
v n29
+ 45 46
= 43 47
imp 48 11
imp 39 49
imp 50 11
imp 51 11
all 52
imp 53 11
imp 54 11
all 55
imp 56 11
imp 57 11
all 58
imp 59 11
imp 60 11
all 61
imp 62 11
imp 63 11
v n26
+ 27 65
v n27
+ 36 67
= 66 68
v n24
+ 41 70
v n25
+ 45 72
= 71 73
imp 74 11
imp 69 75
imp 76 11
imp 77 11
all 78
imp 79 11
imp 80 11
all 81
imp 82 11
imp 83 11
all 84
imp 85 11
imp 86 11
all 87
imp 88 11
imp 89 11
v n22
+ 27 91
v n23
+ 36 93
= 92 94
v n20
+ 41 96
v n21
+ 45 98
= 97 99
imp 100 11
imp 95 101
imp 102 11
imp 103 11
all 104
imp 105 11
imp 106 11
all 107
imp 108 11
imp 109 11
all 110
imp 111 11
imp 112 11
all 113
imp 114 11
v n7
v n35
* 116 117
v n6
v n34
* 119 120
+ 118 121
v n4
v n33
* 123 124
v n5
v n32
* 126 127
+ 125 128
+ 122 129
* 16 37
* 19 28
+ 131 132
* 24 46
* 22 42
+ 134 135
+ 133 136
+ 130 137
+ 138 1
* 119 117
* 116 120
+ 140 141
* 126 124
* 123 127
+ 143 144
+ 142 145
* 19 37
* 16 28
+ 147 148
* 22 46
* 24 42
+ 150 151
+ 149 152
+ 146 153
+ 154 18
= 139 155
* 116 124
* 119 127
+ 157 158
* 126 117
* 123 120
+ 160 161
+ 159 162
+ 163 129
* 16 46
* 19 42
+ 165 166
* 22 37
* 24 28
+ 168 169
+ 167 170
+ 171 136
+ 164 172
+ 173 1
* 119 124
* 116 127
+ 175 176
* 123 117
* 126 120
+ 178 179
+ 177 180
+ 181 145
* 19 46
* 16 42
+ 183 184
* 24 37
* 22 28
+ 186 187
+ 185 188
+ 189 152
+ 182 190
+ 191 1
= 174 192
imp 193 11
imp 156 194
imp 195 11
imp 196 11
all 197
imp 198 11
imp 199 11
all 200
imp 201 11
imp 202 11
all 203
imp 204 11
imp 205 11
all 206
imp 207 11
imp 208 11
all 209
imp 210 11
imp 211 11
all 212
imp 213 11
imp 214 11
all 215
imp 216 11
imp 217 11
all 218
imp 219 11
* 0 16
* 3 19
+ 221 222
* 8 22
* 6 24
+ 224 225
+ 223 226
+ 227 1
* 3 16
* 0 19
+ 229 230
* 6 22
* 8 24
+ 232 233
+ 231 234
+ 235 18
= 228 236
* 0 22
* 3 24
+ 238 239
* 6 16
* 8 19
+ 241 242
+ 240 243
+ 244 226
+ 245 1
* 3 22
* 0 24
+ 247 248
* 8 16
* 6 19
+ 250 251
+ 249 252
+ 253 234
+ 254 1
= 246 255
imp 256 11
imp 237 257
imp 258 11
imp 259 11
all 260
imp 261 11
imp 262 11
all 263
imp 264 11
imp 265 11
all 266
imp 267 11
imp 268 11
all 269
imp 270 11
* 37 37
* 28 28
+ 272 273
* 42 46
* 46 42
+ 275 276
+ 274 277
+ 278 19
* 28 37
* 37 28
+ 280 281
* 46 46
* 42 42
+ 283 284
+ 282 285
+ 286 16
= 279 287
* 37 46
* 28 42
+ 289 290
* 46 37
* 42 28
+ 292 293
+ 291 294
+ 295 277
+ 296 24
* 28 46
* 37 42
+ 298 299
* 42 37
* 46 28
+ 301 302
+ 300 303
+ 304 285
+ 305 22
= 297 306
imp 307 11
imp 288 308
imp 309 11
v n14
+ 137 311
v n15
+ 153 313
= 312 314
v n12
+ 172 316
v n13
+ 190 318
= 317 319
imp 320 11
imp 315 321
imp 322 11
imp 323 11
imp 310 324
imp 325 11
imp 326 11
all 327
imp 328 11
imp 329 11
all 330
imp 331 11
imp 332 11
all 333
imp 334 11
imp 335 11
all 336
imp 337 11
* 67 67
* 65 65
+ 339 340
* 70 72
* 72 70
+ 342 343
+ 341 344
+ 345 19
* 65 67
* 67 65
+ 347 348
* 72 72
* 70 70
+ 350 351
+ 349 352
+ 353 16
= 346 354
* 67 72
* 65 70
+ 356 357
* 72 67
* 70 65
+ 359 360
+ 358 361
+ 362 344
+ 363 24
* 65 72
* 67 70
+ 365 366
* 70 67
* 72 65
+ 368 369
+ 367 370
+ 371 352
+ 372 22
= 364 373
imp 374 11
imp 355 375
imp 376 11
* 16 67
* 19 65
+ 378 379
* 24 72
* 22 70
+ 381 382
+ 380 383
v n10
+ 384 385
* 19 67
* 16 65
+ 387 388
* 22 72
* 24 70
+ 390 391
+ 389 392
v n11
+ 393 394
= 386 395
* 16 72
* 19 70
+ 397 398
* 22 67
* 24 65
+ 400 401
+ 399 402
+ 403 383
v n8
+ 404 405
* 19 72
* 16 70
+ 407 408
* 24 67
* 22 65
+ 410 411
+ 409 412
+ 413 392
v n9
+ 414 415
= 406 416
imp 417 11
imp 396 418
imp 419 11
imp 420 11
imp 377 421
imp 422 11
imp 423 11
all 424
imp 425 11
imp 426 11
all 427
imp 428 11
imp 429 11
all 430
imp 431 11
imp 432 11
all 433
imp 434 11
* 93 93
* 91 91
+ 436 437
* 96 98
* 98 96
+ 439 440
+ 438 441
+ 442 19
* 91 93
* 93 91
+ 444 445
* 98 98
* 96 96
+ 447 448
+ 446 449
+ 450 16
= 443 451
* 93 98
* 91 96
+ 453 454
* 98 93
* 96 91
+ 456 457
+ 455 458
+ 459 441
+ 460 24
* 91 98
* 93 96
+ 462 463
* 96 93
* 98 91
+ 465 466
+ 464 467
+ 468 449
+ 469 22
= 461 470
imp 471 11
imp 452 472
imp 473 11
* 16 93
* 19 91
+ 475 476
* 24 98
* 22 96
+ 478 479
+ 477 480
+ 481 119
* 19 93
* 16 91
+ 483 484
* 22 98
* 24 96
+ 486 487
+ 485 488
+ 489 116
= 482 490
* 16 98
* 19 96
+ 492 493
* 22 93
* 24 91
+ 495 496
+ 494 497
+ 498 480
+ 499 123
* 19 98
* 16 96
+ 501 502
* 24 93
* 22 91
+ 504 505
+ 503 506
+ 507 488
+ 508 126
= 500 509
imp 510 11
imp 491 511
imp 512 11
imp 513 11
imp 474 514
imp 515 11
imp 516 11
all 517
imp 518 11
imp 519 11
all 520
imp 521 11
imp 522 11
all 523
imp 524 11
imp 525 11
all 526
imp 527 11
+ 394 116
* 311 16
* 313 19
+ 530 531
* 318 22
* 316 24
+ 533 534
+ 532 535
+ 529 536
+ 385 119
* 313 16
* 311 19
+ 539 540
* 316 22
* 318 24
+ 542 543
+ 541 544
+ 538 545
= 537 546
+ 415 126
* 311 22
* 313 24
+ 549 550
* 316 16
* 318 19
+ 552 553
+ 551 554
+ 555 535
+ 548 556
+ 405 123
* 313 22
* 311 24
+ 559 560
* 318 16
* 316 19
+ 562 563
+ 561 564
+ 565 544
+ 558 566
= 557 567
imp 568 11
imp 547 569
imp 570 11
imp 571 11
imp 528 572
imp 573 11
imp 574 11
imp 435 575
imp 576 11
imp 577 11
imp 338 578
imp 579 11
imp 580 11
imp 271 581
imp 582 11
imp 583 11
imp 220 584
imp 585 11
imp 586 11
imp 115 587
imp 588 11
imp 589 11
imp 90 590
imp 591 11
imp 592 11
imp 64 593
imp 594 11
imp 595 11
imp 15 596
imp 597 11
* 1 0
s 18
s 600
s 601
s 602
s 603
s 604
s 605
s 606
* 607 3
+ 599 608
* 607 6
* 1 8
+ 610 611
+ 609 612
v n50
* 1 93
* 18 91
+ 615 616
* 1 98
* 1 96
+ 618 619
+ 617 620
+ 614 621
+ 613 622
* 607 0
* 1 3
+ 624 625
* 1 6
* 607 8
+ 627 628
+ 626 629
v n51
* 18 93
* 1 91
+ 632 633
+ 634 620
+ 631 635
+ 630 636
= 623 637
+ 629 609
+ 639 612
v n48
* 18 96
+ 618 642
+ 615 633
+ 643 644
+ 645 620
+ 641 646
+ 640 647
+ 612 626
+ 649 629
v n49
* 18 98
+ 652 619
+ 653 644
+ 654 620
+ 651 655
+ 650 656
= 648 657
imp 658 11
imp 638 659
imp 660 11
* 1 313
* 18 311
+ 662 663
* 1 318
* 18 316
+ 665 666
+ 664 667
+ 644 653
+ 614 669
+ 668 670
* 18 313
* 1 311
+ 672 673
* 18 318
* 1 316
+ 675 676
+ 674 677
+ 644 643
+ 631 679
+ 678 680
= 671 681
+ 667 674
+ 683 667
+ 620 617
+ 685 653
+ 641 686
+ 684 687
+ 677 664
+ 689 677
+ 620 634
+ 691 643
+ 651 692
+ 690 693
= 688 694
imp 695 11
imp 682 696
imp 697 11
* 1 394
* 18 385
+ 699 700
* 1 415
* 18 405
+ 702 703
+ 701 704
+ 634 643
+ 614 706
+ 705 707
* 18 394
* 1 385
+ 709 710
* 18 415
* 1 405
+ 712 713
+ 711 714
+ 617 653
+ 631 716
+ 715 717
= 708 718
+ 704 711
+ 720 704
+ 653 634
+ 722 643
+ 641 723
+ 721 724
+ 714 701
+ 726 714
+ 643 617
+ 728 653
+ 651 729
+ 727 730
= 725 731
imp 732 11
imp 719 733
imp 734 11
* 1 116
* 1 119
+ 736 737
* 601 126
* 1 123
+ 739 740
+ 738 741
v n42
+ 742 743
* 1 126
* 601 123
+ 745 746
+ 738 747
v n43
+ 748 749
= 744 750
+ 745 740
* 601 119
+ 736 753
+ 752 754
+ 755 741
v n40
+ 756 757
* 601 116
+ 759 737
+ 752 760
+ 761 747
v n41
+ 762 763
= 758 764
imp 765 11
imp 751 766
imp 767 11
* 394 394
* 385 385
+ 769 770
* 405 415
* 415 405
+ 772 773
+ 771 774
+ 775 19
* 385 394
* 394 385
+ 777 778
* 415 415
* 405 405
+ 780 781
+ 779 782
+ 783 16
= 776 784
* 394 415
* 385 405
+ 786 787
* 415 394
* 405 385
+ 789 790
+ 788 791
+ 792 774
+ 793 24
* 385 415
* 394 405
+ 795 796
* 405 394
* 415 385
+ 798 799
+ 797 800
+ 801 782
+ 802 22
= 794 803
imp 804 11
imp 785 805
imp 806 11
* 16 394
* 19 385
+ 808 809
* 24 415
* 22 405
+ 811 812
+ 810 813
+ 814 119
* 19 394
* 16 385
+ 816 817
* 22 415
* 24 405
+ 819 820
+ 818 821
+ 822 116
= 815 823
* 16 415
* 19 405
+ 825 826
* 22 394
* 24 385
+ 828 829
+ 827 830
+ 831 813
+ 832 123
* 19 415
* 16 405
+ 834 835
* 24 394
* 22 385
+ 837 838
+ 836 839
+ 840 821
+ 841 126
= 833 842
imp 843 11
imp 824 844
imp 845 11
imp 846 11
imp 807 847
imp 848 11
imp 849 11
all 850
imp 851 11
imp 852 11
all 853
imp 854 11
imp 855 11
all 856
imp 857 11
imp 858 11
all 859
imp 860 11
* 313 394
* 311 385
+ 862 863
* 316 415
* 318 405
+ 865 866
+ 864 867
* 0 868
* 311 394
* 313 385
+ 870 871
* 318 415
* 316 405
+ 873 874
+ 872 875
* 3 876
+ 869 877
* 313 415
* 311 405
+ 879 880
* 318 394
* 316 385
+ 882 883
+ 881 884
+ 885 867
* 8 886
* 311 415
* 313 405
+ 888 889
* 316 394
* 318 385
+ 891 892
+ 890 893
+ 894 875
* 6 895
+ 887 896
+ 878 897
v n38
* 899 16
v n39
* 901 19
+ 900 902
v n37
* 904 22
v n36
* 906 24
+ 905 907
+ 903 908
+ 898 909
* 3 868
* 0 876
+ 911 912
* 6 886
* 8 895
+ 914 915
+ 913 916
* 901 16
* 899 19
+ 918 919
* 906 22
* 904 24
+ 921 922
+ 920 923
+ 917 924
= 910 925
* 0 886
* 3 895
+ 927 928
* 6 868
* 8 876
+ 930 931
+ 929 932
+ 933 897
* 899 22
* 901 24
+ 935 936
* 906 16
* 904 19
+ 938 939
+ 937 940
+ 941 908
+ 934 942
* 3 886
* 0 895
+ 944 945
* 8 868
* 6 876
+ 947 948
+ 946 949
+ 950 916
* 901 22
* 899 24
+ 952 953
* 904 16
* 906 19
+ 955 956
+ 954 957
+ 958 923
+ 951 959
= 943 960
imp 961 11
imp 926 962
imp 963 11
+ 27 3
+ 36 0
= 965 966
+ 41 8
+ 45 6
= 968 969
imp 970 11
imp 967 971
imp 972 11
imp 973 11
all 974
imp 975 11
imp 976 11
all 977
imp 978 11
imp 979 11
all 980
imp 981 11
imp 982 11
all 983
imp 984 11
imp 985 11
+ 27 311
+ 36 313
= 987 988
+ 41 316
+ 45 318
= 990 991
imp 992 11
imp 989 993
imp 994 11
imp 995 11
all 996
imp 997 11
imp 998 11
all 999
imp 1000 11
imp 1001 11
all 1002
imp 1003 11
imp 1004 11
all 1005
imp 1006 11
imp 1007 11
* 116 67
* 119 65
+ 1009 1010
* 123 72
* 126 70
+ 1012 1013
+ 1011 1014
+ 1015 481
+ 1016 1
* 119 67
* 116 65
+ 1018 1019
* 126 72
* 123 70
+ 1021 1022
+ 1020 1023
+ 1024 489
+ 1025 18
= 1017 1026
* 116 72
* 119 70
+ 1028 1029
* 126 67
* 123 65
+ 1031 1032
+ 1030 1033
+ 1034 1014
+ 1035 499
+ 1036 1
* 119 72
* 116 70
+ 1038 1039
* 123 67
* 126 65
+ 1041 1042
+ 1040 1043
+ 1044 1023
+ 1045 508
+ 1046 1
= 1037 1047
imp 1048 11
imp 1027 1049
imp 1050 11
imp 1051 11
all 1052
imp 1053 11
imp 1054 11
all 1055
imp 1056 11
imp 1057 11
all 1058
imp 1059 11
imp 1060 11
all 1061
imp 1062 11
imp 1063 11
all 1064
imp 1065 11
imp 1066 11
all 1067
imp 1068 11
imp 1069 11
all 1070
imp 1071 11
imp 1072 11
all 1073
imp 1074 11
* 16 0
* 19 3
+ 1076 1077
* 24 6
* 22 8
+ 1079 1080
+ 1078 1081
+ 1015 1082
+ 1083 1
* 19 0
* 16 3
+ 1085 1086
* 22 6
* 24 8
+ 1088 1089
+ 1087 1090
+ 1024 1091
+ 1092 18
= 1084 1093
* 16 6
* 19 8
+ 1095 1096
* 22 0
* 24 3
+ 1098 1099
+ 1097 1100
+ 1101 1081
+ 1035 1102
+ 1103 1
* 19 6
* 16 8
+ 1105 1106
* 24 0
* 22 3
+ 1108 1109
+ 1107 1110
+ 1111 1090
+ 1045 1112
+ 1113 1
= 1104 1114
imp 1115 11
imp 1094 1116
imp 1117 11
imp 1118 11
all 1119
imp 1120 11
imp 1121 11
all 1122
imp 1123 11
imp 1124 11
all 1125
imp 1126 11
imp 1127 11
all 1128
imp 1129 11
imp 1130 11
all 1131
imp 1132 11
imp 1133 11
all 1134
imp 1135 11
imp 1136 11
all 1137
imp 1138 11
imp 1139 11
all 1140
imp 1141 11
* 116 93
* 119 91
+ 1143 1144
* 123 98
* 126 96
+ 1146 1147
+ 1145 1148
+ 1149 1082
+ 1150 1
* 119 93
* 116 91
+ 1152 1153
* 126 98
* 123 96
+ 1155 1156
+ 1154 1157
+ 1158 1091
+ 1159 18
= 1151 1160
* 116 98
* 119 96
+ 1162 1163
* 126 93
* 123 91
+ 1165 1166
+ 1164 1167
+ 1168 1148
+ 1169 1102
+ 1170 1
* 119 98
* 116 96
+ 1172 1173
* 123 93
* 126 91
+ 1175 1176
+ 1174 1177
+ 1178 1157
+ 1179 1112
+ 1180 1
= 1171 1181
imp 1182 11
imp 1161 1183
imp 1184 11
imp 1185 11
all 1186
imp 1187 11
imp 1188 11
all 1189
imp 1190 11
imp 1191 11
all 1192
imp 1193 11
imp 1194 11
all 1195
imp 1196 11
imp 1197 11
all 1198
imp 1199 11
imp 1200 11
all 1201
imp 1202 11
imp 1203 11
all 1204
imp 1205 11
imp 1206 11
all 1207
imp 1208 11
+ 313 1
+ 311 1
= 1210 1211
+ 318 1
+ 316 1
= 1213 1214
imp 1215 11
imp 1212 1216
imp 1217 11
imp 1218 11
+ 394 1
+ 385 1
= 1220 1221
+ 415 1
+ 405 1
= 1223 1224
imp 1225 11
imp 1222 1226
imp 1227 11
imp 1228 11
imp 1229 11
imp 1219 1230
imp 1231 11
imp 1232 11
imp 15 1233
imp 1234 11
imp 1235 11
imp 1209 1236
imp 1237 11
imp 1238 11
imp 1142 1239
imp 1240 11
imp 1241 11
imp 1075 1242
imp 1243 11
imp 1244 11
imp 1008 1245
imp 1246 11
imp 1247 11
imp 986 1248
imp 1249 11
imp 1250 11
imp 964 1251
imp 1252 11
imp 1253 11
imp 861 1254
imp 1255 11
imp 1256 11
imp 768 1257
imp 1258 11
imp 1259 11
imp 735 1260
imp 1261 11
imp 1262 11
imp 698 1263
imp 1264 11
imp 1265 11
imp 661 1266
imp 1267 11
imp 1268 11
all 1269
imp 1270 11
imp 1271 11
all 1272
imp 1273 11
imp 1274 11
all 1275
imp 1276 11
imp 1277 11
all 1278
imp 1279 11
imp 1280 11
all 1281
imp 1282 11
imp 1283 11
all 1284
imp 1285 11
imp 1286 11
all 1287
imp 1288 11
imp 1289 11
all 1290
imp 1291 11
imp 1292 11
all 1293
imp 1294 11
imp 1295 11
all 1296
imp 1297 11
imp 1298 11
all 1299
imp 1300 11
imp 1301 11
all 1302
imp 1303 11
imp 1304 11
all 1305
imp 1306 11
imp 1307 11
all 1308
imp 1309 11
imp 1310 11
all 1311
imp 1312 11
imp 1313 11
all 1314
imp 1315 11
imp 1316 11
all 1317
imp 1318 11
imp 1319 11
all 1320
imp 1321 11
imp 1322 11
all 1323
imp 1324 11
imp 1325 11
all 1326
imp 1327 11
imp 1328 11
all 1329
imp 1330 11
imp 1331 11
all 1332
imp 1333 11
imp 1334 11
all 1335
imp 1336 11
imp 1337 11
all 1338
imp 1339 11
imp 598 1340
all 1341
all 1342
all 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
all 1351
all 1352
all 1353
all 1354
all 1355
all 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
all 1363
all 1364
all 1365
all 1366
all 1367
all 1368
imp 1369 1369
+ 42 1
+ 67 1
= 1371 1372
+ 65 1
+ 72 1
= 1374 1375
imp 1376 11
imp 1373 1377
imp 1378 11
imp 1379 11
* 42 16
* 67 19
+ 1381 1382
* 72 22
* 65 24
+ 1384 1385
+ 1383 1386
+ 1387 1
* 67 16
* 42 19
+ 1389 1390
* 65 22
* 72 24
+ 1392 1393
+ 1391 1394
+ 1395 18
= 1388 1396
* 42 22
* 67 24
+ 1398 1399
* 65 16
* 72 19
+ 1401 1402
+ 1400 1403
+ 1404 1386
+ 1405 1
* 67 22
* 42 24
+ 1407 1408
* 72 16
* 65 19
+ 1410 1411
+ 1409 1412
+ 1413 1394
+ 1414 1
= 1406 1415
imp 1416 11
imp 1397 1417
imp 1418 11
imp 1419 11
all 1420
imp 1421 11
imp 1422 11
all 1423
imp 1424 11
imp 1425 11
all 1426
imp 1427 11
imp 1428 11
all 1429
imp 1430 11
+ 284 339
* 42 72
+ 348 1433
+ 1432 1434
+ 340 350
+ 1435 1436
+ 1437 1
* 67 42
* 42 67
+ 1439 1440
* 42 65
+ 1442 356
+ 1441 1443
+ 369 365
+ 1444 1445
+ 1446 24
= 1438 1447
+ 619 624
+ 608 627
+ 1449 1450
* 1 127
* 18 37
+ 1452 1453
* 1 28
* 1 46
+ 1455 1456
+ 1454 1457
+ 117 1458
+ 1451 1459
* 607 96
+ 1461 599
+ 625 610
+ 1462 1463
* 18 127
* 1 37
+ 1465 1466
+ 1467 1457
+ 906 1468
+ 1464 1469
= 1460 1470
+ 1463 1449
+ 1472 1450
* 18 46
+ 1455 1474
+ 1452 1466
+ 1475 1476
+ 1477 1457
+ 124 1478
+ 1473 1479
+ 1450 1462
+ 1481 1463
* 18 28
+ 1483 1456
+ 1484 1476
+ 1485 1457
+ 120 1486
+ 1482 1487
= 1480 1488
imp 1489 11
imp 1471 1490
imp 1491 11
+ 611 672
+ 673 675
+ 1493 1494
+ 1476 1484
+ 117 1496
+ 1495 1497
* 18 8
+ 1499 662
+ 663 665
+ 1500 1501
+ 1476 1475
+ 906 1503
+ 1502 1504
= 1498 1505
+ 1494 1500
+ 1507 1494
+ 1457 1454
+ 1509 1484
+ 124 1510
+ 1508 1511
+ 1501 1493
+ 1513 1501
+ 1457 1467
+ 1515 1475
+ 120 1516
+ 1514 1517
= 1512 1518
imp 1519 11
imp 1506 1520
imp 1521 11
+ 676 709
+ 710 712
+ 1523 1524
+ 1467 1475
+ 117 1526
+ 1525 1527
+ 666 699
+ 700 702
+ 1529 1530
+ 1454 1484
+ 906 1532
+ 1531 1533
= 1528 1534
+ 1524 1529
+ 1536 1524
+ 1484 1467
+ 1538 1475
+ 124 1539
+ 1537 1540
+ 1530 1523
+ 1542 1530
+ 1475 1454
+ 1544 1484
+ 120 1545
+ 1543 1546
= 1541 1547
imp 1548 11
imp 1535 1549
imp 1550 11
+ 713 736
+ 753 745
+ 1552 1553
+ 1554 67
+ 737 739
+ 1552 1556
+ 1557 42
= 1555 1558
+ 737 745
+ 713 759
+ 1560 1561
+ 1562 1553
+ 1563 72
* 601 405
+ 1565 736
+ 1560 1566
+ 1567 1556
+ 1568 65
= 1564 1569
imp 1570 11
imp 1559 1571
imp 1572 11
* 316 316
+ 1574 769
+ 799 795
+ 1575 1576
+ 1577 19
* 394 316
+ 1579 891
+ 770 780
+ 1580 1581
+ 1582 16
= 1578 1583
+ 883 786
* 385 316
+ 1586 789
+ 1585 1587
+ 1588 1576
+ 1589 24
+ 778 865
* 415 316
+ 1592 777
+ 1591 1593
+ 1594 1581
+ 1595 22
= 1590 1596
imp 1597 11
imp 1584 1598
imp 1599 11
* 16 316
+ 1601 816
+ 829 819
+ 1602 1603
+ 1604 116
* 19 316
+ 1606 808
+ 838 811
+ 1607 1608
+ 1609 405
= 1605 1610
+ 817 834
* 22 316
+ 1613 837
+ 1612 1614
+ 1615 1603
+ 1616 126
+ 809 825
* 24 316
+ 1619 828
+ 1618 1620
+ 1621 1608
+ 1622 119
= 1617 1623
imp 1624 11
imp 1611 1625
imp 1626 11
imp 1627 11
imp 1600 1628
imp 1629 11
imp 1630 11
all 1631
imp 1632 11
imp 1633 11
all 1634
imp 1635 11
imp 1636 11
all 1637
imp 1638 11
imp 1639 11
all 1640
imp 1641 11
* 8 316
+ 1643 862
+ 892 888
+ 1644 1645
* 96 1646
* 313 316
* 8 394
+ 1648 1649
+ 863 873
+ 1650 1651
* 0 1652
+ 1647 1653
* 8 385
+ 1655 879
* 311 316
+ 1657 882
+ 1656 1658
+ 1659 1645
* 6 1660
* 8 415
+ 871 1662
* 318 316
+ 1664 870
+ 1663 1665
+ 1666 1651
* 3 1667
+ 1661 1668
+ 1654 1669
* 93 123
* 70 16
+ 1671 1672
* 91 19
* 98 22
+ 1674 1675
+ 1673 1676
+ 1670 1677
* 0 1646
* 96 1652
+ 1679 1680
* 3 1660
* 6 1667
+ 1682 1683
+ 1681 1684
* 70 123
* 93 16
+ 1686 1687
* 98 19
* 91 22
+ 1689 1690
+ 1688 1691
+ 1685 1692
= 1678 1693
* 96 1660
* 0 1667
+ 1695 1696
* 3 1646
* 6 1652
+ 1698 1699
+ 1697 1700
+ 1701 1669
* 93 19
* 70 22
+ 1703 1704
* 98 123
* 91 16
+ 1706 1707
+ 1705 1708
+ 1709 1676
+ 1702 1710
* 0 1660
* 96 1667
+ 1712 1713
* 6 1646
* 3 1652
+ 1715 1716
+ 1714 1717
+ 1718 1684
* 70 19
* 93 22
+ 1720 1721
* 91 123
* 98 16
+ 1723 1724
+ 1722 1725
+ 1726 1691
+ 1719 1727
= 1711 1728
imp 1729 11
imp 1694 1730
imp 1731 11
+ 27 0
+ 36 96
= 1733 1734
+ 41 6
+ 45 3
= 1736 1737
imp 1738 11
imp 1735 1739
imp 1740 11
imp 1741 11
all 1742
imp 1743 11
imp 1744 11
all 1745
imp 1746 11
imp 1747 11
all 1748
imp 1749 11
imp 1750 11
all 1751
imp 1752 11
imp 1753 11
+ 27 313
+ 36 8
= 1755 1756
+ 41 318
+ 45 311
= 1758 1759
imp 1760 11
imp 1757 1761
imp 1762 11
imp 1763 11
all 1764
imp 1765 11
imp 1766 11
all 1767
imp 1768 11
imp 1769 11
all 1770
imp 1771 11
imp 1772 11
all 1773
imp 1774 11
imp 1775 11
* 116 42
+ 1777 1018
+ 1032 1021
+ 1778 1779
+ 408 483
+ 496 486
+ 1781 1782
+ 1780 1783
+ 1784 1
* 119 42
+ 1786 1009
+ 1042 1012
+ 1787 1788
+ 398 475
+ 505 478
+ 1790 1791
+ 1789 1792
+ 1793 18
= 1785 1794
+ 1019 1038
* 126 42
+ 1797 1041
+ 1796 1798
+ 1799 1779
+ 484 501
+ 382 504
+ 1801 1802
+ 1803 1782
+ 1800 1804
+ 1805 1
+ 1010 1028
* 123 42
+ 1808 1031
+ 1807 1809
+ 1810 1788
+ 476 492
+ 391 495
+ 1812 1813
+ 1814 1791
+ 1811 1815
+ 1816 1
= 1806 1817
imp 1818 11
imp 1795 1819
imp 1820 11
imp 1821 11
all 1822
imp 1823 11
imp 1824 11
all 1825
imp 1826 11
imp 1827 11
all 1828
imp 1829 11
imp 1830 11
all 1831
imp 1832 11
imp 1833 11
all 1834
imp 1835 11
imp 1836 11
all 1837
imp 1838 11
imp 1839 11
all 1840
imp 1841 11
imp 1842 11
all 1843
imp 1844 11
+ 502 1085
+ 1099 1088
+ 1846 1847
+ 1780 1848
+ 1849 1
+ 493 1076
+ 1109 1079
+ 1851 1852
+ 1789 1853
+ 1854 18
= 1850 1855
+ 1086 1105
+ 479 1108
+ 1857 1858
+ 1859 1847
+ 1800 1860
+ 1861 1
+ 1077 1095
+ 487 1098
+ 1863 1864
+ 1865 1852
+ 1811 1866
+ 1867 1
= 1862 1868
imp 1869 11
imp 1856 1870
imp 1871 11
imp 1872 11
all 1873
imp 1874 11
imp 1875 11
all 1876
imp 1877 11
imp 1878 11
all 1879
imp 1880 11
imp 1881 11
all 1882
imp 1883 11
imp 1884 11
all 1885
imp 1886 11
imp 1887 11
all 1888
imp 1889 11
imp 1890 11
all 1891
imp 1892 11
imp 1893 11
all 1894
imp 1895 11
+ 1039 1152
+ 1166 1155
+ 1897 1898
+ 1899 1848
+ 1900 1
+ 1029 1143
+ 1176 1146
+ 1902 1903
+ 1904 1853
+ 1905 18
= 1901 1906
+ 1153 1172
+ 1013 1175
+ 1908 1909
+ 1910 1898
+ 1911 1860
+ 1912 1
+ 1144 1162
+ 1022 1165
+ 1914 1915
+ 1916 1903
+ 1917 1866
+ 1918 1
= 1913 1919
imp 1920 11
imp 1907 1921
imp 1922 11
imp 1923 11
all 1924
imp 1925 11
imp 1926 11
all 1927
imp 1928 11
imp 1929 11
all 1930
imp 1931 11
imp 1932 11
all 1933
imp 1934 11
imp 1935 11
all 1936
imp 1937 11
imp 1938 11
all 1939
imp 1940 11
imp 1941 11
all 1942
imp 1943 11
imp 1944 11
all 1945
imp 1946 11
+ 96 1
= 1948 2
= 4 7
imp 1950 11
imp 1949 1951
imp 1952 11
imp 1953 11
= 9 1210
= 1211 1213
imp 1956 11
imp 1955 1957
imp 1958 11
imp 1959 11
= 1214 1220
= 1221 1223
imp 1962 11
imp 1961 1963
imp 1964 11
imp 1965 11
imp 1966 11
imp 1960 1967
imp 1968 11
imp 1969 11
imp 1954 1970
imp 1971 11
imp 1972 11
imp 1947 1973
imp 1974 11
imp 1975 11
imp 1896 1976
imp 1977 11
imp 1978 11
imp 1845 1979
imp 1980 11
imp 1981 11
imp 1776 1982
imp 1983 11
imp 1984 11
imp 1754 1985
imp 1986 11
imp 1987 11
imp 1732 1988
imp 1989 11
imp 1990 11
imp 1642 1991
imp 1992 11
imp 1993 11
imp 1573 1994
imp 1995 11
imp 1996 11
imp 1551 1997
imp 1998 11
imp 1999 11
imp 1522 2000
imp 2001 11
imp 2002 11
imp 1492 2003
imp 2004 11
* 0 0
+ 448 2006
* 0 3
* 96 6
+ 2008 2009
+ 2007 2010
* 3 3
* 6 6
+ 2012 2013
+ 2011 2014
+ 2015 1
* 0 96
* 96 0
+ 2017 2018
* 96 3
* 0 6
+ 2020 2021
+ 2019 2022
* 6 3
* 3 6
+ 2024 2025
+ 2023 2026
+ 2027 24
= 2016 2028
s 22
+ 2030 24
= 2031 28
imp 2032 11
all 2033
imp 2034 11
+ 27 37
+ 36 127
= 2036 2037
+ 41 46
+ 45 28
= 2039 2040
imp 2041 11
imp 2038 2042
imp 2043 11
imp 2044 11
all 2045
imp 2046 11
imp 2047 11
all 2048
imp 2049 11
imp 2050 11
all 2051
imp 2052 11
imp 2053 11
all 2054
imp 2055 11
imp 2056 11
+ 27 67
+ 36 42
= 2058 2059
+ 41 72
+ 45 65
= 2061 2062
imp 2063 11
imp 2060 2064
imp 2065 11
imp 2066 11
all 2067
imp 2068 11
imp 2069 11
all 2070
imp 2071 11
imp 2072 11
all 2073
imp 2074 11
imp 2075 11
all 2076
imp 2077 11
imp 2078 11
+ 27 93
+ 36 70
= 2080 2081
+ 41 98
+ 45 91
= 2083 2084
imp 2085 11
imp 2082 2086
imp 2087 11
imp 2088 11
all 2089
imp 2090 11
imp 2091 11
all 2092
imp 2093 11
imp 2094 11
all 2095
imp 2096 11
imp 2097 11
all 2098
imp 2099 11
* 116 906
+ 2101 140
+ 161 143
+ 2102 2103
* 16 127
+ 2105 147
+ 169 150
+ 2106 2107
+ 2104 2108
+ 2109 1
* 119 906
+ 2111 118
+ 179 125
+ 2112 2113
* 19 127
+ 2115 131
+ 187 134
+ 2116 2117
+ 2114 2118
+ 2119 18
= 2110 2120
+ 141 175
* 126 906
+ 2123 178
+ 2122 2124
+ 2125 2103
+ 148 183
* 22 127
+ 2128 186
+ 2127 2129
+ 2130 2107
+ 2126 2131
+ 2132 1
+ 121 157
* 123 906
+ 2135 160
+ 2134 2136
+ 2137 2113
+ 132 165
* 24 127
+ 2140 168
+ 2139 2141
+ 2142 2117
+ 2138 2143
+ 2144 1
= 2133 2145
imp 2146 11
imp 2121 2147
imp 2148 11
imp 2149 11
all 2150
imp 2151 11
imp 2152 11
all 2153
imp 2154 11
imp 2155 11
all 2156
imp 2157 11
imp 2158 11
all 2159
imp 2160 11
imp 2161 11
all 2162
imp 2163 11
imp 2164 11
all 2165
imp 2166 11
imp 2167 11
all 2168
imp 2169 11
imp 2170 11
all 2171
imp 2172 11
* 96 16
+ 2174 230
+ 232 239
+ 2175 2176
+ 2177 1
* 96 19
+ 221 2179
+ 247 225
+ 2180 2181
+ 2182 18
= 2178 2183
* 96 22
+ 2185 248
+ 229 251
+ 2186 2187
+ 2188 2176
+ 2189 1
* 96 24
+ 238 2191
+ 241 222
+ 2192 2193
+ 2194 2181
+ 2195 1
= 2190 2196
imp 2197 11
imp 2184 2198
imp 2199 11
imp 2200 11
all 2201
imp 2202 11
imp 2203 11
all 2204
imp 2205 11
imp 2206 11
all 2207
imp 2208 11
imp 2209 11
all 2210
imp 2211 11
* 127 127
+ 2213 272
+ 302 298
+ 2214 2215
+ 2216 19
* 37 127
* 127 37
+ 2218 2219
+ 273 283
+ 2220 2221
+ 2222 16
= 2217 2223
* 127 28
+ 2225 289
* 28 127
+ 2227 292
+ 2226 2228
+ 2229 2215
+ 2230 24
* 127 46
+ 281 2232
* 46 127
+ 2234 280
+ 2233 2235
+ 2236 2221
+ 2237 22
= 2231 2238
imp 2239 11
imp 2224 2240
imp 2241 11
+ 2108 313
+ 2118 8
= 2243 2244
+ 2131 318
+ 2143 311
= 2246 2247
imp 2248 11
imp 2245 2249
imp 2250 11
imp 2251 11
imp 2242 2252
imp 2253 11
imp 2254 11
all 2255
imp 2256 11
imp 2257 11
all 2258
imp 2259 11
imp 2260 11
all 2261
imp 2262 11
imp 2263 11
all 2264
imp 2265 11
+ 1432 1445
+ 2267 19
+ 1441 1436
+ 2269 16
= 2268 2270
* 65 42
+ 2272 359
+ 1443 2273
+ 2274 1445
+ 2275 24
* 72 42
+ 2277 347
+ 1434 2278
+ 2279 1436
+ 2280 22
= 2276 2281
imp 2282 11
imp 2271 2283
imp 2284 11
+ 184 387
+ 401 390
+ 2286 2287
+ 2288 394
+ 166 378
+ 411 381
+ 2290 2291
+ 2292 316
= 2289 2293
+ 388 407
+ 135 410
+ 2295 2296
+ 2297 2287
+ 2298 415
+ 379 397
+ 151 400
+ 2300 2301
+ 2302 2291
+ 2303 385
= 2299 2304
imp 2305 11
imp 2294 2306
imp 2307 11
imp 2308 11
imp 2285 2309
imp 2310 11
imp 2311 11
all 2312
imp 2313 11
imp 2314 11
all 2315
imp 2316 11
imp 2317 11
all 2318
imp 2319 11
imp 2320 11
all 2321
imp 2322 11
+ 351 436
+ 466 462
+ 2324 2325
+ 2326 19
* 93 70
* 70 93
+ 2328 2329
+ 437 447
+ 2330 2331
+ 2332 16
= 2327 2333
* 70 91
+ 2335 453
* 91 70
+ 2337 456
+ 2336 2338
+ 2339 2325
+ 2340 24
* 70 98
+ 445 2342
* 98 70
+ 2344 444
+ 2343 2345
+ 2346 2331
+ 2347 22
= 2341 2348
imp 2349 11
imp 2334 2350
imp 2351 11
+ 1783 116
+ 1792 405
= 2353 2354
+ 1804 126
+ 1815 119
= 2356 2357
imp 2358 11
imp 2355 2359
imp 2360 11
imp 2361 11
imp 2352 2362
imp 2363 11
imp 2364 11
all 2365
imp 2366 11
imp 2367 11
all 2368
imp 2369 11
imp 2370 11
all 2371
imp 2372 11
imp 2373 11
all 2374
imp 2375 11
+ 316 405
* 313 123
+ 2378 250
+ 540 533
+ 2379 2380
+ 2377 2381
* 8 123
+ 2383 539
+ 553 549
+ 2384 2385
+ 529 2386
= 2382 2387
+ 531 224
* 318 123
+ 2390 530
+ 2389 2391
+ 2392 2380
+ 538 2393
+ 242 559
* 311 123
+ 2396 562
+ 2395 2397
+ 2398 2385
+ 548 2399
= 2394 2400
imp 2401 11
imp 2388 2402
imp 2403 11
imp 2404 11
imp 2376 2405
imp 2406 11
imp 2407 11
imp 2323 2408
imp 2409 11
imp 2410 11
imp 2266 2411
imp 2412 11
imp 2413 11
imp 2212 2414
imp 2415 11
imp 2416 11
imp 2173 2417
imp 2418 11
imp 2419 11
imp 2100 2420
imp 2421 11
imp 2422 11
imp 2079 2423
imp 2424 11
imp 2425 11
imp 2057 2426
imp 2427 11
imp 2428 11
imp 1954 2429
imp 2430 11
imp 2431 11
imp 2035 2432
imp 2433 11
imp 2434 11
imp 2029 2435
imp 2436 11
imp 2437 11
all 2438
imp 2439 11
imp 2440 11
all 2441
imp 2442 11
imp 2443 11
all 2444
imp 2445 11
imp 2446 11
all 2447
imp 2448 11
imp 2449 11
all 2450
imp 2451 11
imp 2452 11
all 2453
imp 2454 11
imp 2455 11
all 2456
imp 2457 11
imp 2458 11
all 2459
imp 2460 11
imp 2461 11
all 2462
imp 2463 11
imp 2464 11
all 2465
imp 2466 11
imp 2467 11
all 2468
imp 2469 11
imp 2470 11
all 2471
imp 2472 11
imp 2473 11
all 2474
imp 2475 11
imp 2476 11
all 2477
imp 2478 11
imp 2479 11
all 2480
imp 2481 11
imp 2482 11
all 2483
imp 2484 11
imp 2485 11
all 2486
imp 2487 11
imp 2488 11
all 2489
imp 2490 11
imp 2491 11
all 2492
imp 2493 11
imp 2494 11
all 2495
imp 2496 11
imp 2497 11
all 2498
imp 2499 11
imp 2500 11
all 2501
imp 2502 11
imp 2503 11
all 2504
imp 2505 11
imp 2506 11
all 2507
imp 2508 11
imp 2509 11
all 2510
imp 2511 11
imp 2512 11
all 2513
imp 2514 11
imp 2515 11
all 2516
imp 2517 11
imp 2518 11
all 2519
imp 2520 11
imp 2521 11
all 2522
imp 2523 11
imp 2005 2524
imp 1448 2525
imp 1431 2526
imp 1380 2527
all 2528
all 2529
all 2530
all 2531
all 2532
all 2533
all 2534
all 2535
all 2536
all 2537
all 2538
all 2539
all 2540
all 2541
all 2542
all 2543
all 2544
all 2545
all 2546
all 2547
all 2548
all 2549
all 2550
all 2551
all 2552
all 2553
all 2554
all 2555
all 2556
all 2557
all 2558
all 2559
all 2560
all 2561
all 2562
all 2563
all 2564
imp 2565 2565
+ 631 621
+ 613 2567
v n52
+ 2569 635
+ 630 2570
= 2568 2571
+ 651 646
+ 640 2573
+ 614 655
+ 650 2575
= 2574 2576
imp 2577 11
imp 2572 2578
imp 2579 11
+ 631 669
+ 668 2581
+ 2569 679
+ 678 2583
= 2582 2584
+ 651 686
+ 684 2586
+ 614 692
+ 690 2588
= 2587 2589
imp 2590 11
imp 2585 2591
imp 2592 11
+ 631 706
+ 705 2594
+ 2569 716
+ 715 2596
= 2595 2597
+ 651 723
+ 721 2599
+ 614 729
+ 727 2601
= 2600 2602
imp 2603 11
imp 2598 2604
imp 2605 11
+ 742 749
v n44
+ 748 2608
= 2607 2609
+ 756 763
+ 762 743
= 2611 2612
imp 2613 11
imp 2610 2614
imp 2615 11
* 757 19
+ 918 2617
+ 935 922
+ 2618 2619
+ 898 2620
* 757 16
+ 2622 902
+ 905 953
+ 2623 2624
+ 917 2625
= 2621 2626
* 757 24
+ 952 2628
+ 955 919
+ 2629 2630
+ 2631 2619
+ 934 2632
* 757 22
+ 2634 936
+ 900 939
+ 2635 2636
+ 2637 2624
+ 951 2638
= 2633 2639
imp 2640 11
imp 2627 2641
imp 2642 11
imp 2643 1251
imp 2644 11
imp 2645 11
imp 861 2646
imp 2647 11
imp 2648 11
imp 2616 2649
imp 2650 11
imp 2651 11
imp 2606 2652
imp 2653 11
imp 2654 11
imp 2593 2655
imp 2656 11
imp 2657 11
imp 2580 2658
imp 2659 11
imp 2660 11
all 2661
imp 2662 11
imp 2663 11
all 2664
imp 2665 11
imp 2666 11
all 2667
imp 2668 11
imp 2669 11
all 2670
imp 2671 11
imp 2672 11
all 2673
imp 2674 11
imp 2675 11
all 2676
imp 2677 11
imp 2678 11
all 2679
imp 2680 11
imp 2681 11
all 2682
imp 2683 11
imp 2684 11
all 2685
imp 2686 11
imp 2687 11
all 2688
imp 2689 11
imp 2690 11
all 2691
imp 2692 11
imp 2693 11
all 2694
imp 2695 11
imp 2696 11
all 2697
imp 2698 11
imp 2699 11
all 2700
imp 2701 11
imp 2702 11
all 2703
imp 2704 11
imp 2705 11
all 2706
imp 2707 11
imp 2708 11
all 2709
imp 2710 11
imp 2711 11
all 2712
imp 2713 11
imp 2714 11
all 2715
imp 2716 11
imp 2717 11
all 2718
imp 2719 11
imp 2720 11
all 2721
imp 2722 11
imp 2723 11
all 2724
imp 2725 11
imp 2726 11
all 2727
imp 2728 11
imp 2729 11
all 2730
+ 98 1
= 2732 1948
imp 5 11
imp 2733 2734
imp 2735 11
imp 2736 11
+ 27 127
+ 36 124
= 2738 2739
+ 41 28
+ 45 37
= 2741 2742
imp 2743 11
imp 2740 2744
imp 2745 11
imp 2746 11
all 2747
imp 2748 11
imp 2749 11
all 2750
imp 2751 11
imp 2752 11
all 2753
imp 2754 11
imp 2755 11
all 2756
imp 2757 11
imp 2758 11
+ 27 42
+ 36 46
= 2760 2761
+ 41 65
+ 45 67
= 2763 2764
imp 2765 11
imp 2762 2766
imp 2767 11
imp 2768 11
all 2769
imp 2770 11
imp 2771 11
all 2772
imp 2773 11
imp 2774 11
all 2775
imp 2776 11
imp 2777 11
all 2778
imp 2779 11
imp 2780 11
+ 27 70
+ 36 72
= 2782 2783
+ 41 91
+ 45 93
= 2785 2786
imp 2787 11
imp 2784 2788
imp 2789 11
imp 2790 11
all 2791
imp 2792 11
imp 2793 11
all 2794
imp 2795 11
imp 2796 11
all 2797
imp 2798 11
imp 2799 11
all 2800
imp 2801 11
* 116 904
+ 2803 2111
+ 2804 180
* 16 124
+ 2806 2115
+ 2807 188
+ 2805 2808
+ 2809 1
* 119 904
+ 2811 2101
+ 2812 162
* 19 124
+ 2814 2105
+ 2815 170
+ 2813 2816
+ 2817 18
= 2810 2818
* 126 904
+ 2820 2135
+ 122 2821
+ 2822 180
* 22 124
+ 2824 2140
+ 133 2825
+ 2826 188
+ 2823 2827
+ 2828 1
* 123 904
+ 2830 2123
+ 142 2831
+ 2832 162
* 24 124
+ 2834 2128
+ 149 2835
+ 2836 170
+ 2833 2837
+ 2838 1
= 2829 2839
imp 2840 11
imp 2819 2841
imp 2842 11
imp 2843 11
all 2844
imp 2845 11
imp 2846 11
all 2847
imp 2848 11
imp 2849 11
all 2850
imp 2851 11
imp 2852 11
all 2853
imp 2854 11
imp 2855 11
all 2856
imp 2857 11
imp 2858 11
all 2859
imp 2860 11
imp 2861 11
all 2862
imp 2863 11
imp 2864 11
all 2865
imp 2866 11
+ 1724 2179
+ 2868 249
+ 2869 1
+ 2174 1689
+ 2871 240
+ 2872 18
= 2870 2873
+ 1675 2191
+ 2875 223
+ 2876 249
+ 2877 1
* 98 24
+ 2185 2879
+ 2880 231
+ 2881 240
+ 2882 1
= 2878 2883
imp 2884 11
imp 2874 2885
imp 2886 11
imp 2887 11
all 2888
imp 2889 11
imp 2890 11
all 2891
imp 2892 11
imp 2893 11
all 2894
imp 2895 11
imp 2896 11
all 2897
imp 2898 11
* 124 124
+ 2900 2213
+ 2901 282
+ 2902 19
* 127 124
* 124 127
+ 2904 2905
+ 2906 274
+ 2907 16
= 2903 2908
* 124 37
+ 2910 2225
* 37 124
+ 2912 2227
+ 2911 2913
+ 2914 282
+ 2915 24
* 124 28
+ 2219 2917
* 28 124
+ 2919 2218
+ 2918 2920
+ 2921 274
+ 2922 22
= 2916 2923
imp 2924 11
imp 2909 2925
imp 2926 11
+ 2808 8
+ 2816 6
= 2928 2929
+ 2827 311
+ 2837 313
= 2931 2932
imp 2933 11
imp 2930 2934
imp 2935 11
imp 2936 11
imp 2927 2937
imp 2938 11
imp 2939 11
all 2940
imp 2941 11
imp 2942 11
all 2943
imp 2944 11
imp 2945 11
all 2946
imp 2947 11
imp 2948 11
all 2949
imp 2950 11
+ 285 349
+ 2952 19
+ 277 341
+ 2954 16
= 2953 2955
* 46 67
+ 2957 1442
* 67 46
+ 2959 2272
+ 2958 2960
+ 2961 349
+ 2962 24
* 46 65
+ 1440 2964
* 65 46
+ 2966 1439
+ 2965 2967
+ 2968 341
+ 2969 22
= 2963 2970
imp 2971 11
imp 2956 2972
imp 2973 11
+ 167 412
+ 2975 316
+ 185 402
+ 2977 318
= 2976 2978
+ 380 152
+ 2980 412
+ 2981 385
+ 389 136
+ 2983 402
+ 2984 394
= 2982 2985
imp 2986 11
imp 2979 2987
imp 2988 11
imp 2989 11
imp 2974 2990
imp 2991 11
imp 2992 11
all 2993
imp 2994 11
imp 2995 11
all 2996
imp 2997 11
imp 2998 11
all 2999
imp 3000 11
imp 3001 11
all 3002
imp 3003 11
+ 352 446
+ 3005 19
+ 344 438
+ 3007 16
= 3006 3008
* 72 93
+ 3010 2335
* 93 72
+ 3012 2337
+ 3011 3013
+ 3014 446
+ 3015 24
* 72 91
+ 2329 3017
* 91 72
+ 3019 2328
+ 3018 3020
+ 3021 438
+ 3022 22
= 3016 3023
imp 3024 11
imp 3009 3025
imp 3026 11
+ 399 506
+ 3028 405
+ 409 497
+ 3030 415
= 3029 3031
+ 477 392
+ 3033 506
+ 3034 123
+ 485 383
+ 3036 497
+ 3037 116
= 3035 3038
imp 3039 11
imp 3032 3040
imp 3041 11
imp 3042 11
imp 3027 3043
imp 3044 11
imp 3045 11
all 3046
imp 3047 11
imp 3048 11
all 3049
imp 3050 11
imp 3051 11
all 3052
imp 3053 11
imp 3054 11
all 3055
imp 3056 11
+ 318 415
* 8 126
* 6 123
+ 3059 3060
+ 539 560
+ 3061 3062
+ 3058 3063
* 6 126
+ 3065 2383
+ 530 550
+ 3066 3067
+ 2377 3068
= 3064 3069
+ 250 225
* 311 126
+ 3072 2378
+ 3071 3073
+ 3074 3062
+ 529 3075
+ 241 233
* 313 126
+ 3078 2396
+ 3077 3079
+ 3080 3067
+ 538 3081
= 3076 3082
imp 3083 11
imp 3070 3084
imp 3085 11
imp 3086 11
imp 3057 3087
imp 3088 11
imp 3089 11
imp 3004 3090
imp 3091 11
imp 3092 11
imp 2951 3093
imp 3094 11
imp 3095 11
imp 2899 3096
imp 3097 11
imp 3098 11
imp 2867 3099
imp 3100 11
imp 3101 11
imp 2802 3102
imp 3103 11
imp 3104 11
imp 2781 3105
imp 3106 11
imp 3107 11
imp 2759 3108
imp 3109 11
imp 3110 11
imp 2737 3111
imp 3112 11
+ 2569 621
+ 613 3114
v n53
+ 3116 635
+ 630 3117
= 3115 3118
+ 614 646
+ 640 3120
+ 631 655
+ 650 3122
= 3121 3123
imp 3124 11
imp 3119 3125
imp 3126 11
+ 2569 669
+ 668 3128
+ 3116 679
+ 678 3130
= 3129 3131
+ 614 686
+ 684 3133
+ 631 692
+ 690 3135
= 3134 3136
imp 3137 11
imp 3132 3138
imp 3139 11
+ 2569 706
+ 705 3141
+ 3116 716
+ 715 3143
= 3142 3144
+ 614 723
+ 721 3146
+ 631 729
+ 727 3148
= 3147 3149
imp 3150 11
imp 3145 3151
imp 3152 11
+ 742 2608
v n45
+ 748 3155
= 3154 3156
+ 756 743
+ 762 749
= 3158 3159
imp 3160 11
imp 3157 3161
imp 3162 11
* 763 19
+ 2622 3164
+ 3165 954
+ 898 3166
* 763 16
+ 3168 2617
+ 3169 937
+ 917 3170
= 3167 3171
* 763 24
+ 2634 3173
+ 3174 903
+ 3175 954
+ 934 3176
* 763 22
+ 3178 2628
+ 3179 920
+ 3180 937
+ 951 3181
= 3177 3182
imp 3183 11
imp 3172 3184
imp 3185 11
imp 3186 1251
imp 3187 11
imp 3188 11
imp 861 3189
imp 3190 11
imp 3191 11
imp 3163 3192
imp 3193 11
imp 3194 11
imp 3153 3195
imp 3196 11
imp 3197 11
imp 3140 3198
imp 3199 11
imp 3200 11
imp 3127 3201
imp 3202 11
imp 3203 11
all 3204
imp 3205 11
imp 3206 11
all 3207
imp 3208 11
imp 3209 11
all 3210
imp 3211 11
imp 3212 11
all 3213
imp 3214 11
imp 3215 11
all 3216
imp 3217 11
imp 3218 11
all 3219
imp 3220 11
imp 3221 11
all 3222
imp 3223 11
imp 3224 11
all 3225
imp 3226 11
imp 3227 11
all 3228
imp 3229 11
imp 3230 11
all 3231
imp 3232 11
imp 3233 11
all 3234
imp 3235 11
imp 3236 11
all 3237
imp 3238 11
imp 3239 11
all 3240
imp 3241 11
imp 3242 11
all 3243
imp 3244 11
imp 3245 11
all 3246
imp 3247 11
imp 3248 11
all 3249
imp 3250 11
imp 3251 11
all 3252
imp 3253 11
imp 3254 11
all 3255
imp 3256 11
imp 3257 11
all 3258
imp 3259 11
imp 3260 11
all 3261
imp 3262 11
imp 3263 11
all 3264
imp 3265 11
imp 3266 11
all 3267
imp 3268 11
imp 3269 11
all 3270
imp 3271 11
imp 3272 11
all 3273
imp 3274 11
imp 3113 3275
+ 91 1
= 3277 2732
imp 1949 11
imp 3278 3279
imp 3280 11
imp 3281 11
+ 27 124
+ 36 120
= 3283 3284
+ 41 37
+ 45 127
= 3286 3287
imp 3288 11
imp 3285 3289
imp 3290 11
imp 3291 11
all 3292
imp 3293 11
imp 3294 11
all 3295
imp 3296 11
imp 3297 11
all 3298
imp 3299 11
imp 3300 11
all 3301
imp 3302 11
imp 3303 11
+ 27 46
+ 36 28
= 3305 3306
+ 41 67
+ 45 42
= 3308 3309
imp 3310 11
imp 3307 3311
imp 3312 11
imp 3313 11
all 3314
imp 3315 11
imp 3316 11
all 3317
imp 3318 11
imp 3319 11
all 3320
imp 3321 11
imp 3322 11
all 3323
imp 3324 11
imp 3325 11
+ 27 72
+ 36 65
= 3327 3328
+ 41 93
+ 45 70
= 3330 3331
imp 3332 11
imp 3329 3333
imp 3334 11
imp 3335 11
all 3336
imp 3337 11
imp 3338 11
all 3339
imp 3340 11
imp 3341 11
all 3342
imp 3343 11
imp 3344 11
all 3345
imp 3346 11
* 116 899
+ 3348 2811
+ 3349 2136
* 16 120
+ 3351 2814
+ 3352 2141
+ 3350 3353
+ 3354 1
* 119 899
+ 3356 2803
+ 3357 2124
* 19 120
+ 3359 2806
+ 3360 2129
+ 3358 3361
+ 3362 18
= 3355 3363
* 126 899
+ 3365 2830
+ 2102 3366
+ 3367 2136
* 22 120
+ 3369 2834
+ 2106 3370
+ 3371 2141
+ 3368 3372
+ 3373 1
* 123 899
+ 3375 2820
+ 2112 3376
+ 3377 2124
* 24 120
+ 3379 2824
+ 2116 3380
+ 3381 2129
+ 3378 3382
+ 3383 1
= 3374 3384
imp 3385 11
imp 3364 3386
imp 3387 11
imp 3388 11
all 3389
imp 3390 11
imp 3391 11
all 3392
imp 3393 11
imp 3394 11
all 3395
imp 3396 11
imp 3397 11
all 3398
imp 3399 11
imp 3400 11
all 3401
imp 3402 11
imp 3403 11
all 3404
imp 3405 11
imp 3406 11
all 3407
imp 3408 11
imp 3409 11
all 3410
imp 3411 11
+ 1707 1689
+ 3413 2192
+ 3414 1
+ 1724 1674
+ 3416 2186
+ 3417 18
= 3415 3418
+ 1690 2879
+ 3420 2175
+ 3421 2192
+ 3422 1
* 91 24
+ 1675 3424
+ 3425 2180
+ 3426 2186
+ 3427 1
= 3423 3428
imp 3429 11
imp 3419 3430
imp 3431 11
imp 3432 11
all 3433
imp 3434 11
imp 3435 11
all 3436
imp 3437 11
imp 3438 11
all 3439
imp 3440 11
imp 3441 11
all 3442
imp 3443 11
* 120 120
+ 3445 2900
+ 3446 2220
+ 3447 19
* 124 120
* 120 124
+ 3449 3450
+ 3451 2214
+ 3452 16
= 3448 3453
* 120 127
+ 3455 2910
* 127 120
+ 3457 2912
+ 3456 3458
+ 3459 2220
+ 3460 24
* 120 37
+ 2905 3462
* 37 120
+ 3464 2904
+ 3463 3465
+ 3466 2214
+ 3467 22
= 3461 3468
imp 3469 11
imp 3454 3470
imp 3471 11
+ 3353 6
+ 3361 3
= 3473 3474
+ 3372 313
+ 3382 8
= 3476 3477
imp 3478 11
imp 3475 3479
imp 3480 11
imp 3481 11
imp 3472 3482
imp 3483 11
imp 3484 11
all 3485
imp 3486 11
imp 3487 11
all 3488
imp 3489 11
imp 3490 11
all 3491
imp 3492 11
imp 3493 11
all 3494
imp 3495 11
+ 2221 1441
+ 3497 19
+ 2215 1432
+ 3499 16
= 3498 3500
+ 290 2957
+ 293 2959
+ 3502 3503
+ 3504 1441
+ 3505 24
* 28 67
+ 276 3507
* 67 28
+ 3509 275
+ 3508 3510
+ 3511 1432
+ 3512 22
= 3506 3513
imp 3514 11
imp 3501 3515
imp 3516 11
+ 2127 2301
+ 3518 318
+ 2139 2296
+ 3520 311
= 3519 3521
+ 2286 2117
+ 3523 2301
+ 3524 394
+ 2290 2107
+ 3526 2296
+ 3527 316
= 3525 3528
imp 3529 11
imp 3522 3530
imp 3531 11
imp 3532 11
imp 3517 3533
imp 3534 11
imp 3535 11
all 3536
imp 3537 11
imp 3538 11
all 3539
imp 3540 11
imp 3541 11
all 3542
imp 3543 11
imp 3544 11
all 3545
imp 3546 11
+ 1436 2330
+ 3548 19
+ 1445 2324
+ 3550 16
= 3549 3551
+ 357 3010
+ 360 3012
+ 3553 3554
+ 3555 2330
+ 3556 24
* 65 93
+ 343 3558
* 93 65
+ 3560 342
+ 3559 3561
+ 3562 2324
+ 3563 22
= 3557 3564
imp 3565 11
imp 3552 3566
imp 3567 11
+ 2295 1813
+ 3569 415
+ 2300 1802
+ 3571 385
= 3570 3572
+ 1781 2291
+ 3574 1813
+ 3575 123
+ 1790 2287
+ 3577 1802
+ 3578 126
= 3576 3579
imp 3580 11
imp 3573 3581
imp 3582 11
imp 3583 11
imp 3568 3584
imp 3585 11
imp 3586 11
all 3587
imp 3588 11
imp 3589 11
all 3590
imp 3591 11
imp 3592 11
all 3593
imp 3594 11
imp 3595 11
all 3596
imp 3597 11
+ 311 385
* 6 119
* 3 126
+ 3600 3601
+ 224 550
+ 3602 3603
+ 3599 3604
* 3 119
+ 3606 3065
+ 559 233
+ 3607 3608
+ 3058 3609
= 3605 3610
* 313 119
+ 3612 3059
+ 2176 3613
+ 3614 3603
+ 2377 3615
* 8 119
+ 3617 3078
+ 2181 3618
+ 3619 3608
+ 529 3620
= 3616 3621
imp 3622 11
imp 3611 3623
imp 3624 11
imp 3625 11
imp 3598 3626
imp 3627 11
imp 3628 11
imp 3547 3629
imp 3630 11
imp 3631 11
imp 3496 3632
imp 3633 11
imp 3634 11
imp 3444 3635
imp 3636 11
imp 3637 11
imp 3412 3638
imp 3639 11
imp 3640 11
imp 3347 3641
imp 3642 11
imp 3643 11
imp 3326 3644
imp 3645 11
imp 3646 11
imp 3304 3647
imp 3648 11
imp 3649 11
imp 3282 3650
imp 3651 11
+ 3116 621
+ 613 3653
v n54
+ 3655 635
+ 630 3656
= 3654 3657
+ 631 646
+ 640 3659
+ 2569 655
+ 650 3661
= 3660 3662
imp 3663 11
imp 3658 3664
imp 3665 11
+ 3116 669
+ 668 3667
+ 3655 679
+ 678 3669
= 3668 3670
+ 631 686
+ 684 3672
+ 2569 692
+ 690 3674
= 3673 3675
imp 3676 11
imp 3671 3677
imp 3678 11
+ 3116 706
+ 705 3680
+ 3655 716
+ 715 3682
= 3681 3683
+ 631 723
+ 721 3685
+ 2569 729
+ 727 3687
= 3686 3688
imp 3689 11
imp 3684 3690
imp 3691 11
+ 742 3155
v n46
+ 748 3694
= 3693 3695
+ 756 749
+ 762 2608
= 3697 3698
imp 3699 11
imp 3696 3700
imp 3701 11
* 743 19
+ 3168 3703
+ 3704 2635
+ 898 3705
* 743 16
+ 3707 3164
+ 3708 2629
+ 917 3709
= 3706 3710
* 743 24
+ 3178 3712
+ 3713 2618
+ 3714 2635
+ 934 3715
* 743 22
+ 3717 3173
+ 3718 2623
+ 3719 2629
+ 951 3720
= 3716 3721
imp 3722 11
imp 3711 3723
imp 3724 11
imp 3725 1251
imp 3726 11
imp 3727 11
imp 861 3728
imp 3729 11
imp 3730 11
imp 3702 3731
imp 3732 11
imp 3733 11
imp 3692 3734
imp 3735 11
imp 3736 11
imp 3679 3737
imp 3738 11
imp 3739 11
imp 3666 3740
imp 3741 11
imp 3742 11
all 3743
imp 3744 11
imp 3745 11
all 3746
imp 3747 11
imp 3748 11
all 3749
imp 3750 11
imp 3751 11
all 3752
imp 3753 11
imp 3754 11
all 3755
imp 3756 11
imp 3757 11
all 3758
imp 3759 11
imp 3760 11
all 3761
imp 3762 11
imp 3763 11
all 3764
imp 3765 11
imp 3766 11
all 3767
imp 3768 11
imp 3769 11
all 3770
imp 3771 11
imp 3772 11
all 3773
imp 3774 11
imp 3775 11
all 3776
imp 3777 11
imp 3778 11
all 3779
imp 3780 11
imp 3781 11
all 3782
imp 3783 11
imp 3784 11
all 3785
imp 3786 11
imp 3787 11
all 3788
imp 3789 11
imp 3790 11
all 3791
imp 3792 11
imp 3793 11
all 3794
imp 3795 11
imp 3796 11
all 3797
imp 3798 11
imp 3799 11
all 3800
imp 3801 11
imp 3802 11
all 3803
imp 3804 11
imp 3805 11
all 3806
imp 3807 11
imp 3808 11
all 3809
imp 3810 11
imp 3811 11
all 3812
imp 3813 11
imp 3652 3814
all 3815
+ 93 1
= 3817 3277
imp 2733 11
imp 3818 3819
imp 3820 11
imp 3821 11
+ 27 120
+ 36 117
= 3823 3824
+ 41 127
+ 45 124
= 3826 3827
imp 3828 11
imp 3825 3829
imp 3830 11
imp 3831 11
all 3832
imp 3833 11
imp 3834 11
all 3835
imp 3836 11
imp 3837 11
all 3838
imp 3839 11
imp 3840 11
all 3841
imp 3842 11
imp 3843 11
* 116 901
+ 3845 3356
+ 3846 2831
* 16 117
+ 3848 3359
+ 3849 2835
+ 3847 3850
+ 3851 1
* 119 901
+ 3853 3348
+ 3854 2821
* 19 117
+ 3856 3351
+ 3857 2825
+ 3855 3858
+ 3859 18
= 3852 3860
* 126 901
+ 3862 3375
+ 2804 3863
+ 3864 2831
* 22 117
+ 3866 3379
+ 2807 3867
+ 3868 2835
+ 3865 3869
+ 3870 1
* 123 901
+ 3872 3365
+ 2812 3873
+ 3874 2821
* 24 117
+ 3876 3369
+ 2815 3877
+ 3878 2825
+ 3875 3879
+ 3880 1
= 3871 3881
imp 3882 11
imp 3861 3883
imp 3884 11
imp 3885 11
all 3886
imp 3887 11
imp 3888 11
all 3889
imp 3890 11
imp 3891 11
all 3892
imp 3893 11
imp 3894 11
all 3895
imp 3896 11
imp 3897 11
all 3898
imp 3899 11
imp 3900 11
all 3901
imp 3902 11
imp 3903 11
all 3904
imp 3905 11
imp 3906 11
all 3907
imp 3908 11
+ 1687 1674
+ 3910 2880
+ 3911 1
+ 1707 1703
+ 3913 2875
+ 3914 18
= 3912 3915
+ 1721 3424
+ 3917 2868
+ 3918 2880
+ 3919 1
* 93 24
+ 1690 3921
+ 3922 2871
+ 3923 2875
+ 3924 1
= 3920 3925
imp 3926 11
imp 3916 3927
imp 3928 11
imp 3929 11
all 3930
imp 3931 11
imp 3932 11
all 3933
imp 3934 11
imp 3935 11
all 3936
imp 3937 11
imp 3938 11
all 3939
imp 3940 11
* 117 117
+ 3942 3445
+ 3943 2906
+ 3944 19
* 120 117
* 117 120
+ 3946 3947
+ 3948 2901
+ 3949 16
= 3945 3950
* 117 124
+ 3952 3455
* 124 117
+ 3954 3457
+ 3953 3955
+ 3956 2906
+ 3957 24
* 117 127
+ 3450 3959
* 127 117
+ 3961 3449
+ 3960 3962
+ 3963 2901
+ 3964 22
= 3958 3965
imp 3966 11
imp 3951 3967
imp 3968 11
+ 3850 3
+ 3858 0
= 3970 3971
+ 3869 8
+ 3879 6
= 3973 3974
imp 3975 11
imp 3972 3976
imp 3977 11
imp 3978 11
imp 3969 3979
imp 3980 11
imp 3981 11
all 3982
imp 3983 11
imp 3984 11
all 3985
imp 3986 11
imp 3987 11
all 3988
imp 3989 11
imp 3990 11
all 3991
imp 3992 11
+ 384 119
= 3994 395
+ 404 123
+ 414 126
= 3996 3997
imp 3998 11
imp 3995 3999
imp 4000 11
imp 4001 11
imp 377 4002
imp 4003 11
imp 4004 11
all 4005
imp 4006 11
imp 4007 11
all 4008
imp 4009 11
imp 4010 11
all 4011
imp 4012 11
imp 4013 11
all 4014
imp 4015 11
+ 313 394
* 3 116
+ 4018 230
+ 4019 234
+ 4017 4020
* 0 116
+ 4022 222
+ 4023 226
+ 3599 4024
= 4021 4025
* 8 116
+ 4027 251
+ 249 4028
+ 4029 234
+ 3058 4030
* 6 116
+ 4032 242
+ 240 4033
+ 4034 226
+ 2377 4035
= 4031 4036
imp 4037 11
imp 4026 4038
imp 4039 11
imp 4040 11
imp 4016 4041
imp 4042 11
imp 4043 11
imp 338 4044
imp 4045 11
imp 4046 11
imp 3993 4047
imp 4048 11
imp 4049 11
imp 3941 4050
imp 4051 11
imp 4052 11
imp 3909 4053
imp 4054 11
imp 4055 11
imp 89 4056
imp 4057 11
imp 4058 11
imp 64 4059
imp 4060 11
imp 4061 11
imp 3844 4062
imp 4063 11
imp 4064 11
imp 3822 4065
imp 4066 11
+ 3655 621
+ 613 4068
v n55
+ 4070 635
+ 630 4071
= 4069 4072
+ 2569 646
+ 640 4074
+ 3116 655
+ 650 4076
= 4075 4077
imp 4078 11
imp 4073 4079
imp 4080 11
+ 3655 669
+ 668 4082
+ 4070 679
+ 678 4084
= 4083 4085
+ 2569 686
+ 684 4087
+ 3116 692
+ 690 4089
= 4088 4090
imp 4091 11
imp 4086 4092
imp 4093 11
+ 3655 706
+ 705 4095
+ 4070 716
+ 715 4097
= 4096 4098
+ 2569 723
+ 721 4100
+ 3116 729
+ 727 4102
= 4101 4103
imp 4104 11
imp 4099 4105
imp 4106 11
+ 742 3694
v n47
+ 748 4109
= 4108 4110
+ 756 2608
+ 762 3155
= 4112 4113
imp 4114 11
imp 4111 4115
imp 4116 11
* 749 19
+ 3707 4118
+ 4119 3179
+ 898 4120
* 749 16
+ 4122 3703
+ 4123 3174
+ 917 4124
= 4121 4125
* 749 24
+ 3717 4127
+ 4128 3165
+ 4129 3179
+ 934 4130
* 749 22
+ 4132 3712
+ 4133 3169
+ 4134 3174
+ 951 4135
= 4131 4136
imp 4137 11
imp 4126 4138
imp 4139 11
imp 4140 1251
imp 4141 11
imp 4142 11
imp 861 4143
imp 4144 11
imp 4145 11
imp 4117 4146
imp 4147 11
imp 4148 11
imp 4107 4149
imp 4150 11
imp 4151 11
imp 4094 4152
imp 4153 11
imp 4154 11
imp 4081 4155
imp 4156 11
imp 4157 11
all 4158
imp 4159 11
imp 4160 11
all 4161
imp 4162 11
imp 4163 11
all 4164
imp 4165 11
imp 4166 11
all 4167
imp 4168 11
imp 4169 11
all 4170
imp 4171 11
imp 4172 11
all 4173
imp 4174 11
imp 4175 11
all 4176
imp 4177 11
imp 4178 11
all 4179
imp 4180 11
imp 4181 11
all 4182
imp 4183 11
imp 4184 11
all 4185
imp 4186 11
imp 4187 11
all 4188
imp 4189 11
imp 4190 11
all 4191
imp 4192 11
imp 4193 11
all 4194
imp 4195 11
imp 4196 11
all 4197
imp 4198 11
imp 4199 11
all 4200
imp 4201 11
imp 4202 11
all 4203
imp 4204 11
imp 4205 11
all 4206
imp 4207 11
imp 4208 11
all 4209
imp 4210 11
imp 4211 11
all 4212
imp 4213 11
imp 4214 11
all 4215
imp 4216 11
imp 4217 11
all 4218
imp 4219 11
imp 4220 11
all 4221
imp 4222 11
imp 4223 11
all 4224
imp 4225 11
imp 4226 11
all 4227
imp 4228 11
imp 4067 4229
all 4230
all 4231
+ 70 1
= 4233 3817
imp 3278 11
imp 4234 4235
imp 4236 11
imp 4237 11
+ 27 117
+ 36 906
= 4239 4240
+ 41 124
+ 45 120
= 4242 4243
imp 4244 11
imp 4241 4245
imp 4246 11
imp 4247 11
all 4248
imp 4249 11
imp 4250 11
all 4251
imp 4252 11
imp 4253 11
all 4254
imp 4255 11
imp 4256 11
all 4257
imp 4258 11
imp 4259 11
* 116 757
+ 4261 3853
+ 4262 3376
* 16 906
+ 4264 3856
+ 4265 3380
+ 4263 4266
+ 4267 1
* 119 757
+ 4269 3845
+ 4270 3366
* 19 906
+ 4272 3848
+ 4273 3370
+ 4271 4274
+ 4275 18
= 4268 4276
* 126 757
+ 4278 3872
+ 3349 4279
+ 4280 3376
* 22 906
+ 4282 3876
+ 3352 4283
+ 4284 3380
+ 4281 4285
+ 4286 1
* 123 757
+ 4288 3862
+ 3357 4289
+ 4290 3366
* 24 906
+ 4292 3866
+ 3360 4293
+ 4294 3370
+ 4291 4295
+ 4296 1
= 4287 4297
imp 4298 11
imp 4277 4299
imp 4300 11
imp 4301 11
all 4302
imp 4303 11
imp 4304 11
all 4305
imp 4306 11
imp 4307 11
all 4308
imp 4309 11
imp 4310 11
all 4311
imp 4312 11
imp 4313 11
all 4314
imp 4315 11
imp 4316 11
all 4317
imp 4318 11
imp 4319 11
all 4320
imp 4321 11
imp 4322 11
all 4323
imp 4324 11
+ 1672 1703
+ 4326 3425
+ 4327 1
+ 1687 1720
+ 4329 3420
+ 4330 18
= 4328 4331
+ 1704 3921
+ 4333 3413
+ 4334 3425
+ 4335 1
* 70 24
+ 1721 4337
+ 4338 3416
+ 4339 3420
+ 4340 1
= 4336 4341
imp 4342 11
imp 4332 4343
imp 4344 11
imp 4345 11
all 4346
imp 4347 11
imp 4348 11
all 4349
imp 4350 11
imp 4351 11
all 4352
imp 4353 11
imp 4354 11
all 4355
imp 4356 11
* 906 906
+ 4358 3942
+ 4359 3451
+ 4360 19
* 117 906
* 906 117
+ 4362 4363
+ 4364 3446
+ 4365 16
= 4361 4366
* 906 120
+ 4368 3952
* 120 906
+ 4370 3954
+ 4369 4371
+ 4372 3451
+ 4373 24
* 906 124
+ 3947 4375
* 124 906
+ 4377 3946
+ 4376 4378
+ 4379 3446
+ 4380 22
= 4374 4381
imp 4382 11
imp 4367 4383
imp 4384 11
+ 4266 0
+ 4274 96
= 4386 4387
+ 4285 6
+ 4295 3
= 4389 4390
imp 4391 11
imp 4388 4392
imp 4393 11
imp 4394 11
imp 4385 4395
imp 4396 11
imp 4397 11
all 4398
imp 4399 11
imp 4400 11
all 4401
imp 4402 11
imp 4403 11
all 4404
imp 4405 11
imp 4406 11
all 4407
imp 4408 11
+ 2288 119
+ 2292 116
= 4410 4411
+ 2298 123
+ 2303 126
= 4413 4414
imp 4415 11
imp 4412 4416
imp 4417 11
imp 4418 11
imp 2285 4419
imp 4420 11
imp 4421 11
all 4422
imp 4423 11
imp 4424 11
all 4425
imp 4426 11
imp 4427 11
all 4428
imp 4429 11
imp 4430 11
all 4431
imp 4432 11
+ 8 316
+ 4434 2182
+ 4017 2177
= 4435 4436
+ 3599 2195
+ 3058 2189
= 4438 4439
imp 4440 11
imp 4437 4441
imp 4442 11
imp 4443 11
imp 4433 4444
imp 4445 11
imp 4446 11
imp 2266 4447
imp 4448 11
imp 4449 11
imp 4409 4450
imp 4451 11
imp 4452 11
imp 4357 4453
imp 4454 11
imp 4455 11
imp 4325 4456
imp 4457 11
imp 4458 11
imp 2078 4459
imp 4460 11
imp 4461 11
imp 2057 4462
imp 4463 11
imp 4464 11
imp 4260 4465
imp 4466 11
imp 4467 11
imp 4238 4468
imp 4469 11
+ 4070 621
+ 613 4471
v n56
+ 4473 635
+ 630 4474
= 4472 4475
+ 3116 646
+ 640 4477
+ 3655 655
+ 650 4479
= 4478 4480
imp 4481 11
imp 4476 4482
imp 4483 11
+ 4070 669
+ 668 4485
+ 4473 679
+ 678 4487
= 4486 4488
+ 3116 686
+ 684 4490
+ 3655 692
+ 690 4492
= 4491 4493
imp 4494 11
imp 4489 4495
imp 4496 11
+ 4070 706
+ 705 4498
+ 4473 716
+ 715 4500
= 4499 4501
+ 3116 723
+ 721 4503
+ 3655 729
+ 727 4505
= 4504 4506
imp 4507 11
imp 4502 4508
imp 4509 11
+ 742 4109
+ 748 641
= 4511 4512
+ 756 3155
+ 762 3694
= 4514 4515
imp 4516 11
imp 4513 4517
imp 4518 11
* 2608 19
+ 4122 4520
+ 4521 3718
+ 898 4522
* 2608 16
+ 4524 4118
+ 4525 3713
+ 917 4526
= 4523 4527
* 2608 24
+ 4132 4529
+ 4530 3704
+ 4531 3718
+ 934 4532
* 2608 22
+ 4534 4127
+ 4535 3708
+ 4536 3713
+ 951 4537
= 4533 4538
imp 4539 11
imp 4528 4540
imp 4541 11
imp 4542 1251
imp 4543 11
imp 4544 11
imp 861 4545
imp 4546 11
imp 4547 11
imp 4519 4548
imp 4549 11
imp 4550 11
imp 4510 4551
imp 4552 11
imp 4553 11
imp 4497 4554
imp 4555 11
imp 4556 11
imp 4484 4557
imp 4558 11
imp 4559 11
all 4560
imp 4561 11
imp 4562 11
all 4563
imp 4564 11
imp 4565 11
all 4566
imp 4567 11
imp 4568 11
all 4569
imp 4570 11
imp 4571 11
all 4572
imp 4573 11
imp 4574 11
all 4575
imp 4576 11
imp 4577 11
all 4578
imp 4579 11
imp 4580 11
all 4581
imp 4582 11
imp 4583 11
all 4584
imp 4585 11
imp 4586 11
all 4587
imp 4588 11
imp 4589 11
all 4590
imp 4591 11
imp 4592 11
all 4593
imp 4594 11
imp 4595 11
all 4596
imp 4597 11
imp 4598 11
all 4599
imp 4600 11
imp 4601 11
all 4602
imp 4603 11
imp 4604 11
all 4605
imp 4606 11
imp 4607 11
all 4608
imp 4609 11
imp 4610 11
all 4611
imp 4612 11
imp 4613 11
all 4614
imp 4615 11
imp 4616 11
all 4617
imp 4618 11
imp 4619 11
all 4620
imp 4621 11
imp 4622 11
all 4623
imp 4624 11
imp 4625 11
all 4626
imp 4627 11
imp 4628 11
all 4629
imp 4630 11
imp 4470 4631
all 4632
all 4633
all 4634
= 1375 4233
imp 3818 11
imp 4636 4637
imp 4638 11
imp 4639 11
+ 27 906
+ 36 904
= 4641 4642
+ 41 120
+ 45 117
= 4644 4645
imp 4646 11
imp 4643 4647
imp 4648 11
imp 4649 11
all 4650
imp 4651 11
imp 4652 11
all 4653
imp 4654 11
imp 4655 11
all 4656
imp 4657 11
imp 4658 11
all 4659
imp 4660 11
imp 4661 11
* 116 763
+ 4663 4269
+ 4664 3873
* 16 904
+ 4666 4272
+ 4667 3877
+ 4665 4668
+ 4669 1
* 119 763
+ 4671 4261
+ 4672 3863
* 19 904
+ 4674 4264
+ 4675 3867
+ 4673 4676
+ 4677 18
= 4670 4678
* 126 763
+ 4680 4288
+ 3846 4681
+ 4682 3873
* 22 904
+ 4684 4292
+ 3849 4685
+ 4686 3877
+ 4683 4687
+ 4688 1
* 123 763
+ 4690 4278
+ 3854 4691
+ 4692 3863
* 24 904
+ 4694 4282
+ 3857 4695
+ 4696 3867
+ 4693 4697
+ 4698 1
= 4689 4699
imp 4700 11
imp 4679 4701
imp 4702 11
imp 4703 11
all 4704
imp 4705 11
imp 4706 11
all 4707
imp 4708 11
imp 4709 11
all 4710
imp 4711 11
imp 4712 11
all 4713
imp 4714 11
imp 4715 11
all 4716
imp 4717 11
imp 4718 11
all 4719
imp 4720 11
imp 4721 11
all 4722
imp 4723 11
imp 4724 11
all 4725
imp 4726 11
+ 1410 1720
+ 4728 3922
+ 4729 1
+ 1672 1402
+ 4731 3917
+ 4732 18
= 4730 4733
+ 1384 4337
+ 4735 3910
+ 4736 3922
+ 4737 1
+ 1704 1393
+ 4739 3913
+ 4740 3917
+ 4741 1
= 4738 4742
imp 4743 11
imp 4734 4744
imp 4745 11
imp 4746 11
all 4747
imp 4748 11
imp 4749 11
all 4750
imp 4751 11
imp 4752 11
all 4753
imp 4754 11
imp 4755 11
all 4756
imp 4757 11
* 904 904
+ 4759 4358
+ 4760 3948
+ 4761 19
* 906 904
* 904 906
+ 4763 4764
+ 4765 3943
+ 4766 16
= 4762 4767
* 904 117
+ 4769 4368
* 117 904
+ 4771 4370
+ 4770 4772
+ 4773 3948
+ 4774 24
* 904 120
+ 4363 4776
* 120 904
+ 4778 4362
+ 4777 4779
+ 4780 3943
+ 4781 22
= 4775 4782
imp 4783 11
imp 4768 4784
imp 4785 11
+ 4668 96
+ 4676 98
= 4787 4788
+ 4687 3
+ 4697 0
= 4790 4791
imp 4792 11
imp 4789 4793
imp 4794 11
imp 4795 11
imp 4786 4796
imp 4797 11
imp 4798 11
all 4799
imp 4800 11
imp 4801 11
all 4802
imp 4803 11
imp 4804 11
all 4805
imp 4806 11
imp 4807 11
all 4808
imp 4809 11
+ 2827 405
= 4811 2932
imp 4812 11
imp 2930 4813
imp 4814 11
imp 4815 11
imp 2927 4816
imp 4817 11
imp 4818 11
all 4819
imp 4820 11
imp 4821 11
all 4822
imp 4823 11
imp 4824 11
all 4825
imp 4826 11
imp 4827 11
all 4828
imp 4829 11
+ 2975 119
+ 2977 116
= 4831 4832
+ 2981 123
+ 2984 126
= 4834 4835
imp 4836 11
imp 4833 4837
imp 4838 11
imp 4839 11
imp 2974 4840
imp 4841 11
imp 4842 11
all 4843
imp 4844 11
imp 4845 11
all 4846
imp 4847 11
imp 4848 11
all 4849
imp 4850 11
imp 4851 11
all 4852
imp 4853 11
+ 6 318
+ 4855 2872
+ 4434 2869
= 4856 4857
+ 4017 2882
+ 311 123
+ 4860 2877
= 4859 4861
imp 4862 11
imp 4858 4863
imp 4864 11
imp 4865 11
imp 4854 4866
imp 4867 11
imp 4868 11
imp 4830 4869
imp 4870 11
imp 4871 11
imp 4810 4872
imp 4873 11
imp 4874 11
imp 4758 4875
imp 4876 11
imp 4877 11
imp 4727 4878
imp 4879 11
imp 4880 11
imp 2780 4881
imp 4882 11
imp 4883 11
imp 2759 4884
imp 4885 11
imp 4886 11
imp 4662 4887
imp 4888 11
imp 4889 11
imp 4640 4890
imp 4891 11
+ 4473 621
+ 613 4893
v n57
+ 4895 635
+ 630 4896
= 4894 4897
+ 3655 646
+ 640 4899
+ 4070 655
+ 650 4901
= 4900 4902
imp 4903 11
imp 4898 4904
imp 4905 11
+ 4473 669
+ 668 4907
+ 4895 679
+ 678 4909
= 4908 4910
+ 3655 686
+ 684 4912
+ 4070 692
+ 690 4914
= 4913 4915
imp 4916 11
imp 4911 4917
imp 4918 11
+ 4473 706
+ 705 4920
+ 4895 716
+ 715 4922
= 4921 4923
+ 3655 723
+ 721 4925
+ 4070 729
+ 727 4927
= 4926 4928
imp 4929 11
imp 4924 4930
imp 4931 11
+ 742 641
+ 748 651
= 4933 4934
+ 756 3694
+ 762 4109
= 4936 4937
imp 4938 11
imp 4935 4939
imp 4940 11
* 3155 19
+ 4524 4942
+ 4943 4133
+ 898 4944
* 3155 16
+ 4946 4520
+ 4947 4128
+ 917 4948
= 4945 4949
* 3155 24
+ 4534 4951
+ 4952 4119
+ 4953 4133
+ 934 4954
* 3155 22
+ 4956 4529
+ 4957 4123
+ 4958 4128
+ 951 4959
= 4955 4960
imp 4961 11
imp 4950 4962
imp 4963 11
imp 4964 1251
imp 4965 11
imp 4966 11
imp 861 4967
imp 4968 11
imp 4969 11
imp 4941 4970
imp 4971 11
imp 4972 11
imp 4932 4973
imp 4974 11
imp 4975 11
imp 4919 4976
imp 4977 11
imp 4978 11
imp 4906 4979
imp 4980 11
imp 4981 11
all 4982
imp 4983 11
imp 4984 11
all 4985
imp 4986 11
imp 4987 11
all 4988
imp 4989 11
imp 4990 11
all 4991
imp 4992 11
imp 4993 11
all 4994
imp 4995 11
imp 4996 11
all 4997
imp 4998 11
imp 4999 11
all 5000
imp 5001 11
imp 5002 11
all 5003
imp 5004 11
imp 5005 11
all 5006
imp 5007 11
imp 5008 11
all 5009
imp 5010 11
imp 5011 11
all 5012
imp 5013 11
imp 5014 11
all 5015
imp 5016 11
imp 5017 11
all 5018
imp 5019 11
imp 5020 11
all 5021
imp 5022 11
imp 5023 11
all 5024
imp 5025 11
imp 5026 11
all 5027
imp 5028 11
imp 5029 11
all 5030
imp 5031 11
imp 5032 11
all 5033
imp 5034 11
imp 5035 11
all 5036
imp 5037 11
imp 5038 11
all 5039
imp 5040 11
imp 5041 11
all 5042
imp 5043 11
imp 5044 11
all 5045
imp 5046 11
imp 5047 11
all 5048
imp 5049 11
imp 5050 11
all 5051
imp 5052 11
imp 4892 5053
all 5054
all 5055
all 5056
all 5057
imp 4234 11
imp 1376 5059
imp 5060 11
imp 5061 11
+ 27 904
+ 36 899
= 5063 5064
+ 41 117
+ 45 906
= 5066 5067
imp 5068 11
imp 5065 5069
imp 5070 11
imp 5071 11
all 5072
imp 5073 11
imp 5074 11
all 5075
imp 5076 11
imp 5077 11
all 5078
imp 5079 11
imp 5080 11
all 5081
imp 5082 11
imp 5083 11
* 116 743
+ 5085 4671
+ 5086 4289
* 16 899
+ 5088 4674
+ 5089 4293
+ 5087 5090
+ 5091 1
* 119 743
+ 5093 4663
+ 5094 4279
* 19 899
+ 5096 4666
+ 5097 4283
+ 5095 5098
+ 5099 18
= 5092 5100
* 126 743
+ 5102 4690
+ 4262 5103
+ 5104 4289
* 22 899
+ 5106 4694
+ 4265 5107
+ 5108 4293
+ 5105 5109
+ 5110 1
* 123 743
+ 5112 4680
+ 4270 5113
+ 5114 4279
* 24 899
+ 5116 4684
+ 4273 5117
+ 5118 4283
+ 5115 5119
+ 5120 1
= 5111 5121
imp 5122 11
imp 5101 5123
imp 5124 11
imp 5125 11
all 5126
imp 5127 11
imp 5128 11
all 5129
imp 5130 11
imp 5131 11
all 5132
imp 5133 11
imp 5134 11
all 5135
imp 5136 11
imp 5137 11
all 5138
imp 5139 11
imp 5140 11
all 5141
imp 5142 11
imp 5143 11
all 5144
imp 5145 11
imp 5146 11
all 5147
imp 5148 11
+ 1403 4338
+ 5150 1
+ 1412 4333
+ 5152 18
= 5151 5153
+ 1394 4326
+ 5155 4338
+ 5156 1
+ 1386 4329
+ 5158 4333
+ 5159 1
= 5157 5160
imp 5161 11
imp 5154 5162
imp 5163 11
imp 5164 11
all 5165
imp 5166 11
imp 5167 11
all 5168
imp 5169 11
imp 5170 11
all 5171
imp 5172 11
imp 5173 11
all 5174
imp 5175 11
* 899 899
+ 5177 4759
+ 5178 4364
+ 5179 19
* 904 899
* 899 904
+ 5181 5182
+ 5183 4359
+ 5184 16
= 5180 5185
* 899 906
+ 5187 4769
* 906 899
+ 5189 4771
+ 5188 5190
+ 5191 4364
+ 5192 24
* 899 117
+ 4764 5194
* 117 899
+ 5196 4763
+ 5195 5197
+ 5198 4359
+ 5199 22
= 5193 5200
imp 5201 11
imp 5186 5202
imp 5203 11
+ 5090 98
+ 5098 91
= 5205 5206
+ 5109 0
+ 5119 96
= 5208 5209
imp 5210 11
imp 5207 5211
imp 5212 11
imp 5213 11
imp 5204 5214
imp 5215 11
imp 5216 11
all 5217
imp 5218 11
imp 5219 11
all 5220
imp 5221 11
imp 5222 11
all 5223
imp 5224 11
imp 5225 11
all 5226
imp 5227 11
+ 3372 405
+ 3382 415
= 5229 5230
imp 5231 11
imp 3475 5232
imp 5233 11
imp 5234 11
imp 3472 5235
imp 5236 11
imp 5237 11
all 5238
imp 5239 11
imp 5240 11
all 5241
imp 5242 11
imp 5243 11
all 5244
imp 5245 11
imp 5246 11
all 5247
imp 5248 11
+ 3518 119
+ 3520 116
= 5250 5251
+ 3524 123
+ 3527 126
= 5253 5254
imp 5255 11
imp 5252 5256
imp 5257 11
imp 5258 11
imp 3517 5259
imp 5260 11
imp 5261 11
all 5262
imp 5263 11
imp 5264 11
all 5265
imp 5266 11
imp 5267 11
all 5268
imp 5269 11
imp 5270 11
all 5271
imp 5272 11
+ 3 311
+ 5274 3417
+ 4855 3414
= 5275 5276
+ 8 126
+ 5278 3427
+ 313 123
+ 5280 3422
= 5279 5281
imp 5282 11
imp 5277 5283
imp 5284 11
imp 5285 11
imp 5273 5286
imp 5287 11
imp 5288 11
imp 5249 5289
imp 5290 11
imp 5291 11
imp 5228 5292
imp 5293 11
imp 5294 11
imp 5176 5295
imp 5296 11
imp 5297 11
imp 5149 5298
imp 5299 11
imp 5300 11
imp 3325 5301
imp 5302 11
imp 5303 11
imp 3304 5304
imp 5305 11
imp 5306 11
imp 5084 5307
imp 5308 11
imp 5309 11
imp 5062 5310
imp 5311 11
+ 4895 621
+ 613 5313
v n58
+ 5315 635
+ 630 5316
= 5314 5317
+ 4070 646
+ 640 5319
+ 4473 655
+ 650 5321
= 5320 5322
imp 5323 11
imp 5318 5324
imp 5325 11
+ 4895 669
+ 668 5327
+ 5315 679
+ 678 5329
= 5328 5330
+ 4070 686
+ 684 5332
+ 4473 692
+ 690 5334
= 5333 5335
imp 5336 11
imp 5331 5337
imp 5338 11
+ 4895 706
+ 705 5340
+ 5315 716
+ 715 5342
= 5341 5343
+ 4070 723
+ 721 5345
+ 4473 729
+ 727 5347
= 5346 5348
imp 5349 11
imp 5344 5350
imp 5351 11
+ 742 651
+ 748 614
= 5353 5354
+ 756 4109
+ 762 641
= 5356 5357
imp 5358 11
imp 5355 5359
imp 5360 11
* 3694 19
+ 4946 5362
+ 5363 4535
+ 898 5364
* 3694 16
+ 5366 4942
+ 5367 4530
+ 917 5368
= 5365 5369
* 3694 24
+ 4956 5371
+ 5372 4521
+ 5373 4535
+ 934 5374
* 3694 22
+ 5376 4951
+ 5377 4525
+ 5378 4530
+ 951 5379
= 5375 5380
imp 5381 11
imp 5370 5382
imp 5383 11
imp 5384 1251
imp 5385 11
imp 5386 11
imp 861 5387
imp 5388 11
imp 5389 11
imp 5361 5390
imp 5391 11
imp 5392 11
imp 5352 5393
imp 5394 11
imp 5395 11
imp 5339 5396
imp 5397 11
imp 5398 11
imp 5326 5399
imp 5400 11
imp 5401 11
all 5402
imp 5403 11
imp 5404 11
all 5405
imp 5406 11
imp 5407 11
all 5408
imp 5409 11
imp 5410 11
all 5411
imp 5412 11
imp 5413 11
all 5414
imp 5415 11
imp 5416 11
all 5417
imp 5418 11
imp 5419 11
all 5420
imp 5421 11
imp 5422 11
all 5423
imp 5424 11
imp 5425 11
all 5426
imp 5427 11
imp 5428 11
all 5429
imp 5430 11
imp 5431 11
all 5432
imp 5433 11
imp 5434 11
all 5435
imp 5436 11
imp 5437 11
all 5438
imp 5439 11
imp 5440 11
all 5441
imp 5442 11
imp 5443 11
all 5444
imp 5445 11
imp 5446 11
all 5447
imp 5448 11
imp 5449 11
all 5450
imp 5451 11
imp 5452 11
all 5453
imp 5454 11
imp 5455 11
all 5456
imp 5457 11
imp 5458 11
all 5459
imp 5460 11
imp 5461 11
all 5462
imp 5463 11
imp 5464 11
all 5465
imp 5466 11
imp 5467 11
all 5468
imp 5469 11
imp 5470 11
all 5471
imp 5472 11
imp 5312 5473
all 5474
all 5475
all 5476
all 5477
all 5478
= 1372 1374
imp 4636 11
imp 5480 5481
imp 5482 11
imp 5483 11
+ 27 899
+ 36 901
= 5485 5486
+ 41 906
+ 45 904
= 5488 5489
imp 5490 11
imp 5487 5491
imp 5492 11
imp 5493 11
all 5494
imp 5495 11
imp 5496 11
all 5497
imp 5498 11
imp 5499 11
all 5500
imp 5501 11
imp 5502 11
all 5503
imp 5504 11
imp 5505 11
* 116 749
+ 5507 5093
+ 5508 4691
* 16 901
+ 5510 5096
+ 5511 4695
+ 5509 5512
+ 5513 1
* 119 749
+ 5515 5085
+ 5516 4681
* 19 901
+ 5518 5088
+ 5519 4685
+ 5517 5520
+ 5521 18
= 5514 5522
* 126 749
+ 5524 5112
+ 4664 5525
+ 5526 4691
* 22 901
+ 5528 5116
+ 4667 5529
+ 5530 4695
+ 5527 5531
+ 5532 1
* 123 749
+ 5534 5102
+ 4672 5535
+ 5536 4681
* 24 901
+ 5538 5106
+ 4675 5539
+ 5540 4685
+ 5537 5541
+ 5542 1
= 5533 5543
imp 5544 11
imp 5523 5545
imp 5546 11
imp 5547 11
all 5548
imp 5549 11
imp 5550 11
all 5551
imp 5552 11
imp 5553 11
all 5554
imp 5555 11
imp 5556 11
all 5557
imp 5558 11
imp 5559 11
all 5560
imp 5561 11
imp 5562 11
all 5563
imp 5564 11
imp 5565 11
all 5566
imp 5567 11
imp 5568 11
all 5569
imp 5570 11
+ 1389 1411
+ 5572 4739
+ 5573 1
+ 1401 1382
+ 5575 4735
+ 5576 18
= 5574 5577
+ 1407 1385
+ 5579 4728
+ 5580 4739
+ 5581 1
+ 1392 1399
+ 5583 4731
+ 5584 4735
+ 5585 1
= 5582 5586
imp 5587 11
imp 5578 5588
imp 5589 11
imp 5590 11
all 5591
imp 5592 11
imp 5593 11
all 5594
imp 5595 11
imp 5596 11
all 5597
imp 5598 11
imp 5599 11
all 5600
imp 5601 11
* 901 901
+ 5603 5177
+ 5604 4765
+ 5605 19
* 899 901
* 901 899
+ 5607 5608
+ 5609 4760
+ 5610 16
= 5606 5611
* 901 904
+ 5613 5187
* 904 901
+ 5615 5189
+ 5614 5616
+ 5617 4765
+ 5618 24
* 901 906
+ 5182 5620
* 906 901
+ 5622 5181
+ 5621 5623
+ 5624 4760
+ 5625 22
= 5619 5626
imp 5627 11
imp 5612 5628
imp 5629 11
+ 5512 91
+ 5520 93
= 5631 5632
+ 5531 96
+ 5541 98
= 5634 5635
imp 5636 11
imp 5633 5637
imp 5638 11
imp 5639 11
imp 5630 5640
imp 5641 11
imp 5642 11
all 5643
imp 5644 11
imp 5645 11
all 5646
imp 5647 11
imp 5648 11
all 5649
imp 5650 11
imp 5651 11
all 5652
imp 5653 11
+ 3850 385
= 5655 3971
+ 3869 405
+ 3879 415
= 5657 5658
imp 5659 11
imp 5656 5660
imp 5661 11
imp 5662 11
imp 3969 5663
imp 5664 11
imp 5665 11
all 5666
imp 5667 11
imp 5668 11
all 5669
imp 5670 11
imp 5671 11
all 5672
imp 5673 11
imp 5674 11
all 5675
imp 5676 11
+ 137 119
+ 153 116
= 5678 5679
+ 172 123
+ 190 126
= 5681 5682
imp 5683 11
imp 5680 5684
imp 5685 11
imp 5686 11
imp 310 5687
imp 5688 11
imp 5689 11
all 5690
imp 5691 11
imp 5692 11
all 5693
imp 5694 11
imp 5695 11
all 5696
imp 5697 11
imp 5698 11
all 5699
imp 5700 11
+ 0 313
+ 5702 3914
+ 3 119
+ 5704 3911
= 5703 5705
+ 6 126
+ 5707 3924
+ 8 123
+ 5709 3919
= 5708 5710
imp 5711 11
imp 5706 5712
imp 5713 11
imp 5714 11
imp 5701 5715
imp 5716 11
imp 5717 11
imp 5677 5718
imp 5719 11
imp 5720 11
imp 5654 5721
imp 5722 11
imp 5723 11
imp 5602 5724
imp 5725 11
imp 5726 11
imp 5571 5727
imp 5728 11
imp 5729 11
imp 63 5730
imp 5731 11
imp 5732 11
imp 3844 5733
imp 5734 11
imp 5735 11
imp 5506 5736
imp 5737 11
imp 5738 11
imp 5484 5739
imp 5740 11
+ 5315 621
+ 613 5742
v n59
+ 5744 635
+ 630 5745
= 5743 5746
+ 4473 646
+ 640 5748
+ 4895 655
+ 650 5750
= 5749 5751
imp 5752 11
imp 5747 5753
imp 5754 11
+ 5315 669
+ 668 5756
+ 5744 679
+ 678 5758
= 5757 5759
+ 4473 686
+ 684 5761
+ 4895 692
+ 690 5763
= 5762 5764
imp 5765 11
imp 5760 5766
imp 5767 11
+ 5315 706
+ 705 5769
+ 5744 716
+ 715 5771
= 5770 5772
+ 4473 723
+ 721 5774
+ 4895 729
+ 727 5776
= 5775 5777
imp 5778 11
imp 5773 5779
imp 5780 11
+ 742 614
+ 748 631
= 5782 5783
+ 756 641
+ 762 651
= 5785 5786
imp 5787 11
imp 5784 5788
imp 5789 11
* 4109 19
+ 5366 5791
+ 5792 4957
+ 898 5793
* 4109 16
+ 5795 5362
+ 5796 4952
+ 917 5797
= 5794 5798
* 4109 24
+ 5376 5800
+ 5801 4943
+ 5802 4957
+ 934 5803
* 4109 22
+ 5805 5371
+ 5806 4947
+ 5807 4952
+ 951 5808
= 5804 5809
imp 5810 11
imp 5799 5811
imp 5812 11
imp 5813 1251
imp 5814 11
imp 5815 11
imp 861 5816
imp 5817 11
imp 5818 11
imp 5790 5819
imp 5820 11
imp 5821 11
imp 5781 5822
imp 5823 11
imp 5824 11
imp 5768 5825
imp 5826 11
imp 5827 11
imp 5755 5828
imp 5829 11
imp 5830 11
all 5831
imp 5832 11
imp 5833 11
all 5834
imp 5835 11
imp 5836 11
all 5837
imp 5838 11
imp 5839 11
all 5840
imp 5841 11
imp 5842 11
all 5843
imp 5844 11
imp 5845 11
all 5846
imp 5847 11
imp 5848 11
all 5849
imp 5850 11
imp 5851 11
all 5852
imp 5853 11
imp 5854 11
all 5855
imp 5856 11
imp 5857 11
all 5858
imp 5859 11
imp 5860 11
all 5861
imp 5862 11
imp 5863 11
all 5864
imp 5865 11
imp 5866 11
all 5867
imp 5868 11
imp 5869 11
all 5870
imp 5871 11
imp 5872 11
all 5873
imp 5874 11
imp 5875 11
all 5876
imp 5877 11
imp 5878 11
all 5879
imp 5880 11
imp 5881 11
all 5882
imp 5883 11
imp 5884 11
all 5885
imp 5886 11
imp 5887 11
all 5888
imp 5889 11
imp 5890 11
all 5891
imp 5892 11
imp 5893 11
all 5894
imp 5895 11
imp 5896 11
all 5897
imp 5898 11
imp 5899 11
all 5900
imp 5901 11
imp 5741 5902
all 5903
all 5904
all 5905
all 5906
all 5907
all 5908
+ 27 901
+ 36 757
= 5910 5911
+ 41 904
+ 45 899
= 5913 5914
imp 5915 11
imp 5912 5916
imp 5917 11
imp 5918 11
all 5919
imp 5920 11
imp 5921 11
all 5922
imp 5923 11
imp 5924 11
all 5925
imp 5926 11
imp 5927 11
all 5928
imp 5929 11
imp 5930 11
* 116 2608
+ 5932 5515
+ 5933 5113
* 16 757
+ 5935 5518
+ 5936 5117
+ 5934 5937
+ 5938 1
* 119 2608
+ 5940 5507
+ 5941 5103
* 19 757
+ 5943 5510
+ 5944 5107
+ 5942 5945
+ 5946 18
= 5939 5947
* 126 2608
+ 5949 5534
+ 5086 5950
+ 5951 5113
* 22 757
+ 5953 5538
+ 5089 5954
+ 5955 5117
+ 5952 5956
+ 5957 1
* 123 2608
+ 5959 5524
+ 5094 5960
+ 5961 5103
* 24 757
+ 5963 5528
+ 5097 5964
+ 5965 5107
+ 5962 5966
+ 5967 1
= 5958 5968
imp 5969 11
imp 5948 5970
imp 5971 11
imp 5972 11
all 5973
imp 5974 11
imp 5975 11
all 5976
imp 5977 11
imp 5978 11
all 5979
imp 5980 11
imp 5981 11
all 5982
imp 5983 11
imp 5984 11
all 5985
imp 5986 11
imp 5987 11
all 5988
imp 5989 11
imp 5990 11
all 5991
imp 5992 11
imp 5993 11
all 5994
imp 5995 11
* 757 757
+ 5997 5603
+ 5998 5183
+ 5999 19
* 901 757
* 757 901
+ 6001 6002
+ 6003 5178
+ 6004 16
= 6000 6005
* 757 899
+ 6007 5613
* 899 757
+ 6009 5615
+ 6008 6010
+ 6011 5183
+ 6012 24
* 757 904
+ 5608 6014
* 904 757
+ 6016 5607
+ 6015 6017
+ 6018 5178
+ 6019 22
= 6013 6020
imp 6021 11
imp 6006 6022
imp 6023 11
+ 5937 93
+ 5945 70
= 6025 6026
+ 5956 98
+ 5966 91
= 6028 6029
imp 6030 11
imp 6027 6031
imp 6032 11
imp 6033 11
imp 6024 6034
imp 6035 11
imp 6036 11
all 6037
imp 6038 11
imp 6039 11
all 6040
imp 6041 11
imp 6042 11
all 6043
imp 6044 11
imp 6045 11
all 6046
imp 6047 11
+ 4266 385
+ 4274 394
= 6049 6050
+ 4285 405
+ 4295 415
= 6052 6053
imp 6054 11
imp 6051 6055
imp 6056 11
imp 6057 11
imp 4385 6058
imp 6059 11
imp 6060 11
all 6061
imp 6062 11
imp 6063 11
all 6064
imp 6065 11
imp 6066 11
all 6067
imp 6068 11
imp 6069 11
all 6070
imp 6071 11
+ 2108 119
+ 2118 116
= 6073 6074
+ 2131 123
+ 2143 126
= 6076 6077
imp 6078 11
imp 6075 6079
imp 6080 11
imp 6081 11
imp 2242 6082
imp 6083 11
imp 6084 11
all 6085
imp 6086 11
imp 6087 11
all 6088
imp 6089 11
imp 6090 11
all 6091
imp 6092 11
imp 6093 11
all 6094
imp 6095 11
+ 96 116
+ 6097 4330
+ 0 119
+ 6099 4327
= 6098 6100
+ 3 126
+ 6102 4340
+ 6 123
+ 6104 4335
= 6103 6105
imp 6106 11
imp 6101 6107
imp 6108 11
imp 6109 11
imp 6096 6110
imp 6111 11
imp 6112 11
imp 6072 6113
imp 6114 11
imp 6115 11
imp 6048 6116
imp 6117 11
imp 6118 11
imp 1431 6119
imp 6120 11
imp 6121 11
imp 5996 6122
imp 6123 11
imp 6124 11
imp 2056 6125
imp 6126 11
imp 6127 11
imp 4260 6128
imp 6129 11
imp 6130 11
imp 5931 6131
imp 6132 11
imp 6133 11
imp 1380 6134
imp 6135 11
+ 5744 621
+ 613 6137
v n60
+ 6139 635
+ 630 6140
= 6138 6141
+ 4895 646
+ 640 6143
+ 5315 655
+ 650 6145
= 6144 6146
imp 6147 11
imp 6142 6148
imp 6149 11
+ 5744 669
+ 668 6151
+ 6139 679
+ 678 6153
= 6152 6154
+ 4895 686
+ 684 6156
+ 5315 692
+ 690 6158
= 6157 6159
imp 6160 11
imp 6155 6161
imp 6162 11
+ 5744 706
+ 705 6164
+ 6139 716
+ 715 6166
= 6165 6167
+ 4895 723
+ 721 6169
+ 5315 729
+ 727 6171
= 6170 6172
imp 6173 11
imp 6168 6174
imp 6175 11
+ 742 631
+ 748 2569
= 6177 6178
+ 756 651
+ 762 614
= 6180 6181
imp 6182 11
imp 6179 6183
imp 6184 11
* 641 19
+ 5795 6186
+ 6187 5377
+ 898 6188
* 641 16
+ 6190 5791
+ 6191 5372
+ 917 6192
= 6189 6193
* 641 24
+ 5805 6195
+ 6196 5363
+ 6197 5377
+ 934 6198
* 641 22
+ 6200 5800
+ 6201 5367
+ 6202 5372
+ 951 6203
= 6199 6204
imp 6205 11
imp 6194 6206
imp 6207 11
imp 6208 1251
imp 6209 11
imp 6210 11
imp 861 6211
imp 6212 11
imp 6213 11
imp 6185 6214
imp 6215 11
imp 6216 11
imp 6176 6217
imp 6218 11
imp 6219 11
imp 6163 6220
imp 6221 11
imp 6222 11
imp 6150 6223
imp 6224 11
imp 6225 11
all 6226
imp 6227 11
imp 6228 11
all 6229
imp 6230 11
imp 6231 11
all 6232
imp 6233 11
imp 6234 11
all 6235
imp 6236 11
imp 6237 11
all 6238
imp 6239 11
imp 6240 11
all 6241
imp 6242 11
imp 6243 11
all 6244
imp 6245 11
imp 6246 11
all 6247
imp 6248 11
imp 6249 11
all 6250
imp 6251 11
imp 6252 11
all 6253
imp 6254 11
imp 6255 11
all 6256
imp 6257 11
imp 6258 11
all 6259
imp 6260 11
imp 6261 11
all 6262
imp 6263 11
imp 6264 11
all 6265
imp 6266 11
imp 6267 11
all 6268
imp 6269 11
imp 6270 11
all 6271
imp 6272 11
imp 6273 11
all 6274
imp 6275 11
imp 6276 11
all 6277
imp 6278 11
imp 6279 11
all 6280
imp 6281 11
imp 6282 11
all 6283
imp 6284 11
imp 6285 11
all 6286
imp 6287 11
imp 6288 11
all 6289
imp 6290 11
imp 6291 11
all 6292
imp 6293 11
imp 6294 11
all 6295
imp 6296 11
imp 6136 6297
all 6298
all 6299
all 6300
all 6301
all 6302
all 6303
all 6304
+ 46 1
= 6306 1371
imp 5480 11
imp 6307 6308
imp 6309 11
imp 6310 11
+ 27 757
+ 36 763
= 6312 6313
+ 41 899
+ 45 901
= 6315 6316
imp 6317 11
imp 6314 6318
imp 6319 11
imp 6320 11
all 6321
imp 6322 11
imp 6323 11
all 6324
imp 6325 11
imp 6326 11
all 6327
imp 6328 11
imp 6329 11
all 6330
imp 6331 11
imp 6332 11
* 116 3155
+ 6334 5940
+ 6335 5535
* 16 763
+ 6337 5943
+ 6338 5539
+ 6336 6339
+ 6340 1
* 119 3155
+ 6342 5932
+ 6343 5525
* 19 763
+ 6345 5935
+ 6346 5529
+ 6344 6347
+ 6348 18
= 6341 6349
* 126 3155
+ 6351 5959
+ 5508 6352
+ 6353 5535
* 22 763
+ 6355 5963
+ 5511 6356
+ 6357 5539
+ 6354 6358
+ 6359 1
* 123 3155
+ 6361 5949
+ 5516 6362
+ 6363 5525
* 24 763
+ 6365 5953
+ 5519 6366
+ 6367 5529
+ 6364 6368
+ 6369 1
= 6360 6370
imp 6371 11
imp 6350 6372
imp 6373 11
imp 6374 11
all 6375
imp 6376 11
imp 6377 11
all 6378
imp 6379 11
imp 6380 11
all 6381
imp 6382 11
imp 6383 11
all 6384
imp 6385 11
imp 6386 11
all 6387
imp 6388 11
imp 6389 11
all 6390
imp 6391 11
imp 6392 11
all 6393
imp 6394 11
imp 6395 11
all 6396
imp 6397 11
* 46 16
+ 6399 1390
+ 6400 5583
+ 6401 1
* 46 19
+ 1381 6403
+ 6404 5579
+ 6405 18
= 6402 6406
* 46 22
+ 6408 1408
+ 6409 5572
+ 6410 5583
+ 6411 1
* 46 24
+ 1398 6413
+ 6414 5575
+ 6415 5579
+ 6416 1
= 6412 6417
imp 6418 11
imp 6407 6419
imp 6420 11
imp 6421 11
all 6422
imp 6423 11
imp 6424 11
all 6425
imp 6426 11
imp 6427 11
all 6428
imp 6429 11
imp 6430 11
all 6431
imp 6432 11
* 763 763
+ 6434 5997
+ 6435 5609
+ 6436 19
* 757 763
* 763 757
+ 6438 6439
+ 6440 5604
+ 6441 16
= 6437 6442
* 763 901
+ 6444 6007
* 901 763
+ 6446 6009
+ 6445 6447
+ 6448 5609
+ 6449 24
* 763 899
+ 6002 6451
* 899 763
+ 6453 6001
+ 6452 6454
+ 6455 5604
+ 6456 22
= 6450 6457
imp 6458 11
imp 6443 6459
imp 6460 11
+ 6339 70
+ 6347 72
= 6462 6463
+ 6358 316
+ 6368 93
= 6465 6466
imp 6467 11
imp 6464 6468
imp 6469 11
imp 6470 11
imp 6461 6471
imp 6472 11
imp 6473 11
all 6474
imp 6475 11
imp 6476 11
all 6477
imp 6478 11
imp 6479 11
all 6480
imp 6481 11
imp 6482 11
all 6483
imp 6484 11
+ 4668 385
+ 4676 394
= 6486 6487
+ 4687 405
+ 4697 415
= 6489 6490
imp 6491 11
imp 6488 6492
imp 6493 11
imp 6494 11
imp 4786 6495
imp 6496 11
imp 6497 11
all 6498
imp 6499 11
imp 6500 11
all 6501
imp 6502 11
imp 6503 11
all 6504
imp 6505 11
imp 6506 11
all 6507
imp 6508 11
+ 2808 119
+ 2816 116
= 6510 6511
+ 2827 123
+ 2837 126
= 6513 6514
imp 6515 11
imp 6512 6516
imp 6517 11
imp 6518 11
imp 2927 6519
imp 6520 11
imp 6521 11
all 6522
imp 6523 11
imp 6524 11
all 6525
imp 6526 11
imp 6527 11
all 6528
imp 6529 11
imp 6530 11
all 6531
imp 6532 11
+ 98 116
+ 6534 4732
+ 96 119
+ 6536 4729
= 6535 6537
+ 0 126
+ 6539 4741
+ 558 4737
= 6540 6541
imp 6542 11
imp 6538 6543
imp 6544 11
imp 6545 11
imp 6533 6546
imp 6547 11
imp 6548 11
imp 6509 6549
imp 6550 11
imp 6551 11
imp 6485 6552
imp 6553 11
imp 6554 11
imp 6433 6555
imp 6556 11
imp 6557 11
imp 6398 6558
imp 6559 11
imp 6560 11
imp 2758 6561
imp 6562 11
imp 6563 11
imp 4662 6564
imp 6565 11
imp 6566 11
imp 6333 6567
imp 6568 11
imp 6569 11
imp 6311 6570
imp 6571 11
+ 6139 621
+ 613 6573
v n61
+ 6575 635
+ 630 6576
= 6574 6577
+ 5315 646
+ 640 6579
+ 5744 655
+ 650 6581
= 6580 6582
imp 6583 11
imp 6578 6584
imp 6585 11
+ 6139 669
+ 668 6587
+ 6575 679
+ 678 6589
= 6588 6590
+ 5315 686
+ 684 6592
+ 5744 692
+ 690 6594
= 6593 6595
imp 6596 11
imp 6591 6597
imp 6598 11
+ 6139 706
+ 705 6600
+ 6575 716
+ 715 6602
= 6601 6603
+ 5315 723
+ 721 6605
+ 5744 729
+ 727 6607
= 6606 6608
imp 6609 11
imp 6604 6610
imp 6611 11
+ 742 2569
+ 748 3116
= 6613 6614
+ 756 614
+ 762 631
= 6616 6617
imp 6618 11
imp 6615 6619
imp 6620 11
* 651 19
+ 6190 6622
+ 6623 5806
+ 898 6624
* 651 16
+ 6626 6186
+ 6627 5801
+ 917 6628
= 6625 6629
* 651 24
+ 6200 6631
+ 6632 5792
+ 6633 5806
+ 934 6634
* 651 22
+ 6636 6195
+ 6637 5796
+ 6638 5801
+ 951 6639
= 6635 6640
imp 6641 11
imp 6630 6642
imp 6643 11
imp 6644 1251
imp 6645 11
imp 6646 11
imp 861 6647
imp 6648 11
imp 6649 11
imp 6621 6650
imp 6651 11
imp 6652 11
imp 6612 6653
imp 6654 11
imp 6655 11
imp 6599 6656
imp 6657 11
imp 6658 11
imp 6586 6659
imp 6660 11
imp 6661 11
all 6662
imp 6663 11
imp 6664 11
all 6665
imp 6666 11
imp 6667 11
all 6668
imp 6669 11
imp 6670 11
all 6671
imp 6672 11
imp 6673 11
all 6674
imp 6675 11
imp 6676 11
all 6677
imp 6678 11
imp 6679 11
all 6680
imp 6681 11
imp 6682 11
all 6683
imp 6684 11
imp 6685 11
all 6686
imp 6687 11
imp 6688 11
all 6689
imp 6690 11
imp 6691 11
all 6692
imp 6693 11
imp 6694 11
all 6695
imp 6696 11
imp 6697 11
all 6698
imp 6699 11
imp 6700 11
all 6701
imp 6702 11
imp 6703 11
all 6704
imp 6705 11
imp 6706 11
all 6707
imp 6708 11
imp 6709 11
all 6710
imp 6711 11
imp 6712 11
all 6713
imp 6714 11
imp 6715 11
all 6716
imp 6717 11
imp 6718 11
all 6719
imp 6720 11
imp 6721 11
all 6722
imp 6723 11
imp 6724 11
all 6725
imp 6726 11
imp 6727 11
all 6728
imp 6729 11
imp 6730 11
all 6731
imp 6732 11
imp 6572 6733
all 6734
all 6735
all 6736
all 6737
all 6738
all 6739
all 6740
all 6741
+ 28 1
= 6743 6306
imp 1373 11
imp 6744 6745
imp 6746 11
imp 6747 11
+ 27 763
+ 36 743
= 6749 6750
+ 41 901
+ 45 757
= 6752 6753
imp 6754 11
imp 6751 6755
imp 6756 11
imp 6757 11
all 6758
imp 6759 11
imp 6760 11
all 6761
imp 6762 11
imp 6763 11
all 6764
imp 6765 11
imp 6766 11
all 6767
imp 6768 11
imp 6769 11
* 116 3694
+ 6771 6342
+ 6772 5960
* 16 743
+ 6774 6345
+ 6775 5964
+ 6773 6776
+ 6777 1
* 119 3694
+ 6779 6334
+ 6780 5950
* 19 743
+ 6782 6337
+ 6783 5954
+ 6781 6784
+ 6785 18
= 6778 6786
* 126 3694
+ 6788 6361
+ 5933 6789
+ 6790 5960
* 22 743
+ 6792 6365
+ 5936 6793
+ 6794 5964
+ 6791 6795
+ 6796 1
* 123 3694
+ 6798 6351
+ 5941 6799
+ 6800 5950
* 24 743
+ 6802 6355
+ 5944 6803
+ 6804 5954
+ 6801 6805
+ 6806 1
= 6797 6807
imp 6808 11
imp 6787 6809
imp 6810 11
imp 6811 11
all 6812
imp 6813 11
imp 6814 11
all 6815
imp 6816 11
imp 6817 11
all 6818
imp 6819 11
imp 6820 11
all 6821
imp 6822 11
imp 6823 11
all 6824
imp 6825 11
imp 6826 11
all 6827
imp 6828 11
imp 6829 11
all 6830
imp 6831 11
imp 6832 11
all 6833
imp 6834 11
* 28 16
+ 6836 6403
+ 6837 1409
+ 6838 1
* 28 19
+ 6399 6840
+ 6841 1400
+ 6842 18
= 6839 6843
* 28 22
+ 6845 6413
+ 6846 1383
+ 6847 1409
+ 6848 1
* 28 24
+ 6408 6850
+ 6851 1391
+ 6852 1400
+ 6853 1
= 6849 6854
imp 6855 11
imp 6844 6856
imp 6857 11
imp 6858 11
all 6859
imp 6860 11
imp 6861 11
all 6862
imp 6863 11
imp 6864 11
all 6865
imp 6866 11
imp 6867 11
all 6868
imp 6869 11
* 743 743
+ 6871 6434
+ 6872 6003
+ 6873 19
* 763 743
* 743 763
+ 6875 6876
+ 6877 5998
+ 6878 16
= 6874 6879
* 743 757
+ 6881 6444
* 757 743
+ 6883 6446
+ 6882 6884
+ 6885 6003
+ 6886 24
* 743 901
+ 6439 6888
* 901 743
+ 6890 6438
+ 6889 6891
+ 6892 5998
+ 6893 22
= 6887 6894
imp 6895 11
imp 6880 6896
imp 6897 11
+ 6776 72
+ 6784 65
= 6899 6900
+ 6795 316
+ 6805 318
= 6902 6903
imp 6904 11
imp 6901 6905
imp 6906 11
imp 6907 11
imp 6898 6908
imp 6909 11
imp 6910 11
all 6911
imp 6912 11
imp 6913 11
all 6914
imp 6915 11
imp 6916 11
all 6917
imp 6918 11
imp 6919 11
all 6920
imp 6921 11
+ 5090 385
+ 5098 394
= 6923 6924
+ 5109 405
+ 5119 415
= 6926 6927
imp 6928 11
imp 6925 6929
imp 6930 11
imp 6931 11
imp 5204 6932
imp 6933 11
imp 6934 11
all 6935
imp 6936 11
imp 6937 11
all 6938
imp 6939 11
imp 6940 11
all 6941
imp 6942 11
imp 6943 11
all 6944
imp 6945 11
+ 3353 119
+ 3361 116
= 6947 6948
+ 3372 123
+ 3382 126
= 6950 6951
imp 6952 11
imp 6949 6953
imp 6954 11
imp 6955 11
imp 3472 6956
imp 6957 11
imp 6958 11
all 6959
imp 6960 11
imp 6961 11
all 6962
imp 6963 11
imp 6964 11
all 6965
imp 6966 11
imp 6967 11
all 6968
imp 6969 11
+ 91 116
+ 6971 5152
+ 98 119
+ 6973 5150
= 6972 6974
+ 548 5159
+ 558 5156
= 6976 6977
imp 6978 11
imp 6975 6979
imp 6980 11
imp 6981 11
imp 6970 6982
imp 6983 11
imp 6984 11
imp 6946 6985
imp 6986 11
imp 6987 11
imp 6922 6988
imp 6989 11
imp 6990 11
imp 6870 6991
imp 6992 11
imp 6993 11
imp 6835 6994
imp 6995 11
imp 6996 11
imp 3303 6997
imp 6998 11
imp 6999 11
imp 5084 7000
imp 7001 11
imp 7002 11
imp 6770 7003
imp 7004 11
imp 7005 11
imp 6748 7006
imp 7007 11
+ 6575 621
+ 613 7009
v n62
+ 7011 635
+ 630 7012
= 7010 7013
+ 5744 646
+ 640 7015
+ 6139 655
+ 650 7017
= 7016 7018
imp 7019 11
imp 7014 7020
imp 7021 11
+ 6575 669
+ 668 7023
+ 7011 679
+ 678 7025
= 7024 7026
+ 5744 686
+ 684 7028
+ 6139 692
+ 690 7030
= 7029 7031
imp 7032 11
imp 7027 7033
imp 7034 11
+ 6575 706
+ 705 7036
+ 7011 716
+ 715 7038
= 7037 7039
+ 5744 723
+ 721 7041
+ 6139 729
+ 727 7043
= 7042 7044
imp 7045 11
imp 7040 7046
imp 7047 11
+ 742 3116
+ 748 3655
= 7049 7050
+ 756 631
+ 762 2569
= 7052 7053
imp 7054 11
imp 7051 7055
imp 7056 11
* 614 19
+ 6626 7058
+ 7059 6201
+ 898 7060
* 614 16
+ 7062 6622
+ 7063 6196
+ 917 7064
= 7061 7065
* 614 24
+ 6636 7067
+ 7068 6187
+ 7069 6201
+ 934 7070
* 614 22
+ 7072 6631
+ 7073 6191
+ 7074 6196
+ 951 7075
= 7071 7076
imp 7077 11
imp 7066 7078
imp 7079 11
imp 7080 1251
imp 7081 11
imp 7082 11
imp 861 7083
imp 7084 11
imp 7085 11
imp 7057 7086
imp 7087 11
imp 7088 11
imp 7048 7089
imp 7090 11
imp 7091 11
imp 7035 7092
imp 7093 11
imp 7094 11
imp 7022 7095
imp 7096 11
imp 7097 11
all 7098
imp 7099 11
imp 7100 11
all 7101
imp 7102 11
imp 7103 11
all 7104
imp 7105 11
imp 7106 11
all 7107
imp 7108 11
imp 7109 11
all 7110
imp 7111 11
imp 7112 11
all 7113
imp 7114 11
imp 7115 11
all 7116
imp 7117 11
imp 7118 11
all 7119
imp 7120 11
imp 7121 11
all 7122
imp 7123 11
imp 7124 11
all 7125
imp 7126 11
imp 7127 11
all 7128
imp 7129 11
imp 7130 11
all 7131
imp 7132 11
imp 7133 11
all 7134
imp 7135 11
imp 7136 11
all 7137
imp 7138 11
imp 7139 11
all 7140
imp 7141 11
imp 7142 11
all 7143
imp 7144 11
imp 7145 11
all 7146
imp 7147 11
imp 7148 11
all 7149
imp 7150 11
imp 7151 11
all 7152
imp 7153 11
imp 7154 11
all 7155
imp 7156 11
imp 7157 11
all 7158
imp 7159 11
imp 7160 11
all 7161
imp 7162 11
imp 7163 11
all 7164
imp 7165 11
imp 7166 11
all 7167
imp 7168 11
imp 7008 7169
all 7170
all 7171
all 7172
all 7173
all 7174
all 7175
all 7176
all 7177
all 7178
+ 37 1
= 7180 6743
imp 6307 11
imp 7181 7182
imp 7183 11
imp 7184 11
+ 27 743
+ 36 749
= 7186 7187
+ 41 757
+ 45 763
= 7189 7190
imp 7191 11
imp 7188 7192
imp 7193 11
imp 7194 11
all 7195
imp 7196 11
imp 7197 11
all 7198
imp 7199 11
imp 7200 11
all 7201
imp 7202 11
imp 7203 11
all 7204
imp 7205 11
imp 7206 11
* 116 4109
+ 7208 6779
+ 7209 6362
* 16 749
+ 7211 6782
+ 7212 6366
+ 7210 7213
+ 7214 1
* 119 4109
+ 7216 6771
+ 7217 6352
* 19 749
+ 7219 6774
+ 7220 6356
+ 7218 7221
+ 7222 18
= 7215 7223
* 126 4109
+ 7225 6798
+ 6335 7226
+ 7227 6362
* 22 749
+ 7229 6802
+ 6338 7230
+ 7231 6366
+ 7228 7232
+ 7233 1
* 123 4109
+ 7235 6788
+ 6343 7236
+ 7237 6352
* 24 749
+ 7239 6792
+ 6346 7240
+ 7241 6356
+ 7238 7242
+ 7243 1
= 7234 7244
imp 7245 11
imp 7224 7246
imp 7247 11
imp 7248 11
all 7249
imp 7250 11
imp 7251 11
all 7252
imp 7253 11
imp 7254 11
all 7255
imp 7256 11
imp 7257 11
all 7258
imp 7259 11
imp 7260 11
all 7261
imp 7262 11
imp 7263 11
all 7264
imp 7265 11
imp 7266 11
all 7267
imp 7268 11
imp 7269 11
all 7270
imp 7271 11
* 37 16
+ 7273 6840
+ 7274 6414
+ 7275 1
* 37 19
+ 6836 7277
+ 7278 6409
+ 7279 18
= 7276 7280
* 37 22
+ 7282 6850
+ 7283 6400
+ 7284 6414
+ 7285 1
* 37 24
+ 6845 7287
+ 7288 6404
+ 7289 6409
+ 7290 1
= 7286 7291
imp 7292 11
imp 7281 7293
imp 7294 11
imp 7295 11
all 7296
imp 7297 11
imp 7298 11
all 7299
imp 7300 11
imp 7301 11
all 7302
imp 7303 11
imp 7304 11
all 7305
imp 7306 11
* 749 749
+ 7308 6871
+ 7309 6440
+ 7310 19
* 743 749
* 749 743
+ 7312 7313
+ 7314 6435
+ 7315 16
= 7311 7316
* 749 763
+ 7318 6881
* 763 749
+ 7320 6883
+ 7319 7321
+ 7322 6440
+ 7323 24
* 749 757
+ 6876 7325
* 757 749
+ 7327 6875
+ 7326 7328
+ 7329 6435
+ 7330 22
= 7324 7331
imp 7332 11
imp 7317 7333
imp 7334 11
+ 7213 311
+ 7221 67
= 7336 7337
+ 7232 316
+ 7242 318
= 7339 7340
imp 7341 11
imp 7338 7342
imp 7343 11
imp 7344 11
imp 7335 7345
imp 7346 11
imp 7347 11
all 7348
imp 7349 11
imp 7350 11
all 7351
imp 7352 11
imp 7353 11
all 7354
imp 7355 11
imp 7356 11
all 7357
imp 7358 11
+ 5512 385
+ 5520 394
= 7360 7361
+ 5531 405
+ 5541 415
= 7363 7364
imp 7365 11
imp 7362 7366
imp 7367 11
imp 7368 11
imp 5630 7369
imp 7370 11
imp 7371 11
all 7372
imp 7373 11
imp 7374 11
all 7375
imp 7376 11
imp 7377 11
all 7378
imp 7379 11
imp 7380 11
all 7381
imp 7382 11
+ 3850 119
+ 3858 116
= 7384 7385
+ 3869 123
+ 3879 126
= 7387 7388
imp 7389 11
imp 7386 7390
imp 7391 11
imp 7392 11
imp 3969 7393
imp 7394 11
imp 7395 11
all 7396
imp 7397 11
imp 7398 11
all 7399
imp 7400 11
imp 7401 11
all 7402
imp 7403 11
imp 7404 11
all 7405
imp 7406 11
+ 93 116
+ 7408 5576
+ 538 5573
= 7409 7410
+ 548 5585
+ 558 5581
= 7412 7413
imp 7414 11
imp 7411 7415
imp 7416 11
imp 7417 11
imp 7407 7418
imp 7419 11
imp 7420 11
imp 7383 7421
imp 7422 11
imp 7423 11
imp 7359 7424
imp 7425 11
imp 7426 11
imp 7307 7427
imp 7428 11
imp 7429 11
imp 7272 7430
imp 7431 11
imp 7432 11
imp 3843 7433
imp 7434 11
imp 7435 11
imp 5506 7436
imp 7437 11
imp 7438 11
imp 7207 7439
imp 7440 11
imp 7441 11
imp 7185 7442
imp 7443 11
+ 7011 621
+ 613 7445
v n63
+ 7447 635
+ 630 7448
= 7446 7449
+ 6139 646
+ 640 7451
+ 6575 655
+ 650 7453
= 7452 7454
imp 7455 11
imp 7450 7456
imp 7457 11
+ 7011 669
+ 668 7459
+ 7447 679
+ 678 7461
= 7460 7462
+ 6139 686
+ 684 7464
+ 6575 692
+ 690 7466
= 7465 7467
imp 7468 11
imp 7463 7469
imp 7470 11
+ 7011 706
+ 705 7472
+ 7447 716
+ 715 7474
= 7473 7475
+ 6139 723
+ 721 7477
+ 6575 729
+ 727 7479
= 7478 7480
imp 7481 11
imp 7476 7482
imp 7483 11
+ 742 3655
+ 748 4070
= 7485 7486
+ 756 2569
+ 762 3116
= 7488 7489
imp 7490 11
imp 7487 7491
imp 7492 11
* 631 19
+ 7062 7494
+ 7495 6637
+ 898 7496
* 631 16
+ 7498 7058
+ 7499 6632
+ 917 7500
= 7497 7501
* 631 24
+ 7072 7503
+ 7504 6623
+ 7505 6637
+ 934 7506
* 631 22
+ 7508 7067
+ 7509 6627
+ 7510 6632
+ 951 7511
= 7507 7512
imp 7513 11
imp 7502 7514
imp 7515 11
imp 7516 1251
imp 7517 11
imp 7518 11
imp 861 7519
imp 7520 11
imp 7521 11
imp 7493 7522
imp 7523 11
imp 7524 11
imp 7484 7525
imp 7526 11
imp 7527 11
imp 7471 7528
imp 7529 11
imp 7530 11
imp 7458 7531
imp 7532 11
imp 7533 11
all 7534
imp 7535 11
imp 7536 11
all 7537
imp 7538 11
imp 7539 11
all 7540
imp 7541 11
imp 7542 11
all 7543
imp 7544 11
imp 7545 11
all 7546
imp 7547 11
imp 7548 11
all 7549
imp 7550 11
imp 7551 11
all 7552
imp 7553 11
imp 7554 11
all 7555
imp 7556 11
imp 7557 11
all 7558
imp 7559 11
imp 7560 11
all 7561
imp 7562 11
imp 7563 11
all 7564
imp 7565 11
imp 7566 11
all 7567
imp 7568 11
imp 7569 11
all 7570
imp 7571 11
imp 7572 11
all 7573
imp 7574 11
imp 7575 11
all 7576
imp 7577 11
imp 7578 11
all 7579
imp 7580 11
imp 7581 11
all 7582
imp 7583 11
imp 7584 11
all 7585
imp 7586 11
imp 7587 11
all 7588
imp 7589 11
imp 7590 11
all 7591
imp 7592 11
imp 7593 11
all 7594
imp 7595 11
imp 7596 11
all 7597
imp 7598 11
imp 7599 11
all 7600
imp 7601 11
imp 7602 11
all 7603
imp 7604 11
imp 7444 7605
all 7606
all 7607
all 7608
all 7609
all 7610
all 7611
all 7612
all 7613
all 7614
all 7615
+ 127 1
= 7617 7180
imp 6744 11
imp 7618 7619
imp 7620 11
imp 7621 11
+ 27 749
+ 36 2608
= 7623 7624
+ 41 763
+ 45 743
= 7626 7627
imp 7628 11
imp 7625 7629
imp 7630 11
imp 7631 11
all 7632
imp 7633 11
imp 7634 11
all 7635
imp 7636 11
imp 7637 11
all 7638
imp 7639 11
imp 7640 11
all 7641
imp 7642 11
imp 7643 11
* 116 641
+ 7645 7216
+ 7646 6799
* 16 2608
+ 7648 7219
+ 7649 6803
+ 7647 7650
+ 7651 1
* 119 641
+ 7653 7208
+ 7654 6789
* 19 2608
+ 7656 7211
+ 7657 6793
+ 7655 7658
+ 7659 18
= 7652 7660
* 126 641
+ 7662 7235
+ 6772 7663
+ 7664 6799
* 22 2608
+ 7666 7239
+ 6775 7667
+ 7668 6803
+ 7665 7669
+ 7670 1
* 123 641
+ 7672 7225
+ 6780 7673
+ 7674 6789
* 24 2608
+ 7676 7229
+ 6783 7677
+ 7678 6793
+ 7675 7679
+ 7680 1
= 7671 7681
imp 7682 11
imp 7661 7683
imp 7684 11
imp 7685 11
all 7686
imp 7687 11
imp 7688 11
all 7689
imp 7690 11
imp 7691 11
all 7692
imp 7693 11
imp 7694 11
all 7695
imp 7696 11
imp 7697 11
all 7698
imp 7699 11
imp 7700 11
all 7701
imp 7702 11
imp 7703 11
all 7704
imp 7705 11
imp 7706 11
all 7707
imp 7708 11
* 127 16
+ 7710 7277
+ 7711 6851
+ 7712 1
* 127 19
+ 7273 7714
+ 7715 6846
+ 7716 18
= 7713 7717
* 127 22
+ 7719 7287
+ 7720 6837
+ 7721 6851
+ 7722 1
* 127 24
+ 7282 7724
+ 7725 6841
+ 7726 6846
+ 7727 1
= 7723 7728
imp 7729 11
imp 7718 7730
imp 7731 11
imp 7732 11
all 7733
imp 7734 11
imp 7735 11
all 7736
imp 7737 11
imp 7738 11
all 7739
imp 7740 11
imp 7741 11
all 7742
imp 7743 11
* 2608 2608
+ 7745 7308
+ 7746 6877
+ 7747 19
* 749 2608
* 2608 749
+ 7749 7750
+ 7751 6872
+ 7752 16
= 7748 7753
* 2608 743
+ 7755 7318
* 743 2608
+ 7757 7320
+ 7756 7758
+ 7759 6877
+ 7760 24
* 2608 763
+ 7313 7762
* 763 2608
+ 7764 7312
+ 7763 7765
+ 7766 6872
+ 7767 22
= 7761 7768
imp 7769 11
imp 7754 7770
imp 7771 11
+ 7650 311
+ 7658 313
= 7773 7774
+ 7669 316
+ 7679 318
= 7776 7777
imp 7778 11
imp 7775 7779
imp 7780 11
imp 7781 11
imp 7772 7782
imp 7783 11
imp 7784 11
all 7785
imp 7786 11
imp 7787 11
all 7788
imp 7789 11
imp 7790 11
all 7791
imp 7792 11
imp 7793 11
all 7794
imp 7795 11
+ 5937 385
+ 5945 394
= 7797 7798
+ 5956 405
+ 5966 415
= 7800 7801
imp 7802 11
imp 7799 7803
imp 7804 11
imp 7805 11
imp 6024 7806
imp 7807 11
imp 7808 11
all 7809
imp 7810 11
imp 7811 11
all 7812
imp 7813 11
imp 7814 11
all 7815
imp 7816 11
imp 7817 11
all 7818
imp 7819 11
+ 4266 119
+ 4274 116
= 7821 7822
+ 4285 123
+ 4295 126
= 7824 7825
imp 7826 11
imp 7823 7827
imp 7828 11
imp 7829 11
imp 4385 7830
imp 7831 11
imp 7832 11
all 7833
imp 7834 11
imp 7835 11
all 7836
imp 7837 11
imp 7838 11
all 7839
imp 7840 11
imp 7841 11
all 7842
imp 7843 11
+ 529 1395
+ 538 1387
= 7845 7846
+ 548 1414
+ 558 1405
= 7848 7849
imp 7850 11
imp 7847 7851
imp 7852 11
imp 7853 11
imp 7844 7854
imp 7855 11
imp 7856 11
imp 7820 7857
imp 7858 11
imp 7859 11
imp 7796 7860
imp 7861 11
imp 7862 11
imp 7744 7863
imp 7864 11
imp 7865 11
imp 7709 7866
imp 7867 11
imp 7868 11
imp 4259 7869
imp 7870 11
imp 7871 11
imp 5931 7872
imp 7873 11
imp 7874 11
imp 7644 7875
imp 7876 11
imp 7877 11
imp 7622 7878
imp 7879 11
+ 7447 621
+ 613 7881
v n64
+ 7883 635
+ 630 7884
= 7882 7885
+ 6575 646
+ 640 7887
+ 7011 655
+ 650 7889
= 7888 7890
imp 7891 11
imp 7886 7892
imp 7893 11
+ 7447 669
+ 668 7895
+ 7883 679
+ 678 7897
= 7896 7898
+ 6575 686
+ 684 7900
+ 7011 692
+ 690 7902
= 7901 7903
imp 7904 11
imp 7899 7905
imp 7906 11
+ 7447 706
+ 705 7908
+ 7883 716
+ 715 7910
= 7909 7911
+ 6575 723
+ 721 7913
+ 7011 729
+ 727 7915
= 7914 7916
imp 7917 11
imp 7912 7918
imp 7919 11
+ 742 4070
+ 748 4473
= 7921 7922
+ 756 3116
+ 762 3655
= 7924 7925
imp 7926 11
imp 7923 7927
imp 7928 11
* 2569 19
+ 7498 7930
+ 7931 7073
+ 898 7932
* 2569 16
+ 7934 7494
+ 7935 7068
+ 917 7936
= 7933 7937
* 2569 24
+ 7508 7939
+ 7940 7059
+ 7941 7073
+ 934 7942
* 2569 22
+ 7944 7503
+ 7945 7063
+ 7946 7068
+ 951 7947
= 7943 7948
imp 7949 11
imp 7938 7950
imp 7951 11
imp 7952 1251
imp 7953 11
imp 7954 11
imp 861 7955
imp 7956 11
imp 7957 11
imp 7929 7958
imp 7959 11
imp 7960 11
imp 7920 7961
imp 7962 11
imp 7963 11
imp 7907 7964
imp 7965 11
imp 7966 11
imp 7894 7967
imp 7968 11
imp 7969 11
all 7970
imp 7971 11
imp 7972 11
all 7973
imp 7974 11
imp 7975 11
all 7976
imp 7977 11
imp 7978 11
all 7979
imp 7980 11
imp 7981 11
all 7982
imp 7983 11
imp 7984 11
all 7985
imp 7986 11
imp 7987 11
all 7988
imp 7989 11
imp 7990 11
all 7991
imp 7992 11
imp 7993 11
all 7994
imp 7995 11
imp 7996 11
all 7997
imp 7998 11
imp 7999 11
all 8000
imp 8001 11
imp 8002 11
all 8003
imp 8004 11
imp 8005 11
all 8006
imp 8007 11
imp 8008 11
all 8009
imp 8010 11
imp 8011 11
all 8012
imp 8013 11
imp 8014 11
all 8015
imp 8016 11
imp 8017 11
all 8018
imp 8019 11
imp 8020 11
all 8021
imp 8022 11
imp 8023 11
all 8024
imp 8025 11
imp 8026 11
all 8027
imp 8028 11
imp 8029 11
all 8030
imp 8031 11
imp 8032 11
all 8033
imp 8034 11
imp 8035 11
all 8036
imp 8037 11
imp 8038 11
all 8039
imp 8040 11
imp 7880 8041
all 8042
all 8043
all 8044
all 8045
all 8046
all 8047
all 8048
all 8049
all 8050
all 8051
all 8052
+ 124 1
= 8054 7617
imp 7181 11
imp 8055 8056
imp 8057 11
imp 8058 11
+ 27 2608
+ 36 3155
= 8060 8061
+ 41 743
+ 45 749
= 8063 8064
imp 8065 11
imp 8062 8066
imp 8067 11
imp 8068 11
all 8069
imp 8070 11
imp 8071 11
all 8072
imp 8073 11
imp 8074 11
all 8075
imp 8076 11
imp 8077 11
all 8078
imp 8079 11
imp 8080 11
* 116 651
+ 8082 7653
+ 8083 7236
* 16 3155
+ 8085 7656
+ 8086 7240
+ 8084 8087
+ 8088 1
* 119 651
+ 8090 7645
+ 8091 7226
* 19 3155
+ 8093 7648
+ 8094 7230
+ 8092 8095
+ 8096 18
= 8089 8097
* 126 651
+ 8099 7672
+ 7209 8100
+ 8101 7236
* 22 3155
+ 8103 7676
+ 7212 8104
+ 8105 7240
+ 8102 8106
+ 8107 1
* 123 651
+ 8109 7662
+ 7217 8110
+ 8111 7226
* 24 3155
+ 8113 7666
+ 7220 8114
+ 8115 7230
+ 8112 8116
+ 8117 1
= 8108 8118
imp 8119 11
imp 8098 8120
imp 8121 11
imp 8122 11
all 8123
imp 8124 11
imp 8125 11
all 8126
imp 8127 11
imp 8128 11
all 8129
imp 8130 11
imp 8131 11
all 8132
imp 8133 11
imp 8134 11
all 8135
imp 8136 11
imp 8137 11
all 8138
imp 8139 11
imp 8140 11
all 8141
imp 8142 11
imp 8143 11
all 8144
imp 8145 11
* 124 16
+ 8147 7714
+ 224 7287
+ 8148 8149
+ 8150 1
* 124 19
+ 7710 8152
+ 7282 233
+ 8153 8154
+ 8155 18
= 8151 8156
* 124 22
+ 8158 7724
+ 7273 242
+ 8159 8160
+ 8161 8149
+ 8162 1
* 124 24
+ 7719 8164
+ 250 7277
+ 8165 8166
+ 8167 8154
+ 8168 1
= 8163 8169
imp 8170 11
imp 8157 8171
imp 8172 11
imp 8173 11
all 8174
imp 8175 11
imp 8176 11
all 8177
imp 8178 11
imp 8179 11
all 8180
imp 8181 11
imp 8182 11
all 8183
imp 8184 11
* 3155 3155
+ 8186 7745
+ 8187 7314
+ 8188 19
* 2608 3155
* 3155 2608
+ 8190 8191
+ 8192 7309
+ 8193 16
= 8189 8194
* 3155 749
+ 8196 7755
* 749 3155
+ 8198 7757
+ 8197 8199
+ 8200 7314
+ 8201 24
* 3155 743
+ 7750 8203
* 743 3155
+ 8205 7749
+ 8204 8206
+ 8207 7309
+ 8208 22
= 8202 8209
imp 8210 11
imp 8195 8211
imp 8212 11
+ 8087 311
+ 8095 313
= 8214 8215
+ 8106 316
+ 8116 318
= 8217 8218
imp 8219 11
imp 8216 8220
imp 8221 11
imp 8222 11
imp 8213 8223
imp 8224 11
imp 8225 11
all 8226
imp 8227 11
imp 8228 11
all 8229
imp 8230 11
imp 8231 11
all 8232
imp 8233 11
imp 8234 11
all 8235
imp 8236 11
+ 6339 385
+ 6347 394
= 8238 8239
+ 6358 405
+ 6368 415
= 8241 8242
imp 8243 11
imp 8240 8244
imp 8245 11
imp 8246 11
imp 6461 8247
imp 8248 11
imp 8249 11
all 8250
imp 8251 11
imp 8252 11
all 8253
imp 8254 11
imp 8255 11
all 8256
imp 8257 11
imp 8258 11
all 8259
imp 8260 11
+ 4668 119
+ 4676 116
= 8262 8263
+ 4687 123
+ 4697 126
= 8265 8266
imp 8267 11
imp 8264 8268
imp 8269 11
imp 8270 11
imp 4786 8271
imp 8272 11
imp 8273 11
all 8274
imp 8275 11
imp 8276 11
all 8277
imp 8278 11
imp 8279 11
all 8280
imp 8281 11
imp 8282 11
all 8283
imp 8284 11
+ 1407 534
+ 6404 8286
+ 529 8287
+ 542 1399
+ 6400 8289
+ 538 8290
= 8288 8291
+ 552 1382
+ 6414 8293
+ 8294 8286
+ 548 8295
+ 1389 563
+ 6409 8297
+ 8298 8289
+ 558 8299
= 8296 8300
imp 8301 11
imp 8292 8302
imp 8303 11
imp 8304 11
imp 8285 8305
imp 8306 11
imp 8307 11
imp 8261 8308
imp 8309 11
imp 8310 11
imp 8237 8311
imp 8312 11
imp 8313 11
imp 8185 8314
imp 8315 11
imp 8316 11
imp 8146 8317
imp 8318 11
imp 8319 11
imp 4661 8320
imp 8321 11
imp 8322 11
imp 6333 8323
imp 8324 11
imp 8325 11
imp 8081 8326
imp 8327 11
imp 8328 11
imp 8059 8329
imp 8330 11
+ 7883 621
+ 613 8332
v n65
+ 8334 635
+ 630 8335
= 8333 8336
+ 7011 646
+ 640 8338
+ 7447 655
+ 650 8340
= 8339 8341
imp 8342 11
imp 8337 8343
imp 8344 11
+ 7883 669
+ 668 8346
+ 8334 679
+ 678 8348
= 8347 8349
+ 7011 686
+ 684 8351
+ 7447 692
+ 690 8353
= 8352 8354
imp 8355 11
imp 8350 8356
imp 8357 11
+ 7883 706
+ 705 8359
+ 8334 716
+ 715 8361
= 8360 8362
+ 7011 723
+ 721 8364
+ 7447 729
+ 727 8366
= 8365 8367
imp 8368 11
imp 8363 8369
imp 8370 11
+ 742 4473
+ 748 4895
= 8372 8373
+ 756 3655
+ 762 4070
= 8375 8376
imp 8377 11
imp 8374 8378
imp 8379 11
* 3116 19
+ 7934 8381
+ 7508 907
+ 8382 8383
+ 898 8384
* 3116 16
+ 8386 7930
+ 921 7503
+ 8387 8388
+ 917 8389
= 8385 8390
* 3116 24
+ 7944 8392
+ 938 7494
+ 8393 8394
+ 8395 8383
+ 934 8396
* 3116 22
+ 8398 7939
+ 7498 956
+ 8399 8400
+ 8401 8388
+ 951 8402
= 8397 8403
imp 8404 11
imp 8391 8405
imp 8406 11
imp 8407 1251
imp 8408 11
imp 8409 11
imp 861 8410
imp 8411 11
imp 8412 11
imp 8380 8413
imp 8414 11
imp 8415 11
imp 8371 8416
imp 8417 11
imp 8418 11
imp 8358 8419
imp 8420 11
imp 8421 11
imp 8345 8422
imp 8423 11
imp 8424 11
all 8425
imp 8426 11
imp 8427 11
all 8428
imp 8429 11
imp 8430 11
all 8431
imp 8432 11
imp 8433 11
all 8434
imp 8435 11
imp 8436 11
all 8437
imp 8438 11
imp 8439 11
all 8440
imp 8441 11
imp 8442 11
all 8443
imp 8444 11
imp 8445 11
all 8446
imp 8447 11
imp 8448 11
all 8449
imp 8450 11
imp 8451 11
all 8452
imp 8453 11
imp 8454 11
all 8455
imp 8456 11
imp 8457 11
all 8458
imp 8459 11
imp 8460 11
all 8461
imp 8462 11
imp 8463 11
all 8464
imp 8465 11
imp 8466 11
all 8467
imp 8468 11
imp 8469 11
all 8470
imp 8471 11
imp 8472 11
all 8473
imp 8474 11
imp 8475 11
all 8476
imp 8477 11
imp 8478 11
all 8479
imp 8480 11
imp 8481 11
all 8482
imp 8483 11
imp 8484 11
all 8485
imp 8486 11
imp 8487 11
all 8488
imp 8489 11
imp 8490 11
all 8491
imp 8492 11
imp 8493 11
all 8494
imp 8495 11
imp 8331 8496
all 8497
all 8498
all 8499
all 8500
all 8501
all 8502
all 8503
all 8504
all 8505
all 8506
all 8507
all 8508
+ 120 1
= 8510 8054
imp 7618 11
imp 8511 8512
imp 8513 11
imp 8514 11
+ 27 3155
+ 36 3694
= 8516 8517
+ 41 749
+ 45 2608
= 8519 8520
imp 8521 11
imp 8518 8522
imp 8523 11
imp 8524 11
all 8525
imp 8526 11
imp 8527 11
all 8528
imp 8529 11
imp 8530 11
all 8531
imp 8532 11
imp 8533 11
all 8534
imp 8535 11
imp 8536 11
* 116 614
+ 8538 8090
+ 8539 7673
* 16 3694
+ 8541 8093
+ 8542 7677
+ 8540 8543
+ 8544 1
* 119 614
+ 8546 8082
+ 8547 7663
* 19 3694
+ 8549 8085
+ 8550 7667
+ 8548 8551
+ 8552 18
= 8545 8553
* 126 614
+ 8555 8109
+ 7646 8556
+ 8557 7673
* 22 3694
+ 8559 8113
+ 7649 8560
+ 8561 7677
+ 8558 8562
+ 8563 1
* 123 614
+ 8565 8099
+ 7654 8566
+ 8567 7663
* 24 3694
+ 8569 8103
+ 7657 8570
+ 8571 7667
+ 8568 8572
+ 8573 1
= 8564 8574
imp 8575 11
imp 8554 8576
imp 8577 11
imp 8578 11
all 8579
imp 8580 11
imp 8581 11
all 8582
imp 8583 11
imp 8584 11
all 8585
imp 8586 11
imp 8587 11
all 8588
imp 8589 11
imp 8590 11
all 8591
imp 8592 11
imp 8593 11
all 8594
imp 8595 11
imp 8596 11
all 8597
imp 8598 11
imp 8599 11
all 8600
imp 8601 11
* 120 16
+ 8603 8152
+ 8604 226
+ 8605 1
* 120 19
+ 8147 8607
+ 8608 234
+ 8609 18
= 8606 8610
* 120 22
+ 8612 8164
+ 8613 243
+ 8614 226
+ 8615 1
* 120 24
+ 8158 8617
+ 8618 252
+ 8619 234
+ 8620 1
= 8616 8621
imp 8622 11
imp 8611 8623
imp 8624 11
imp 8625 11
all 8626
imp 8627 11
imp 8628 11
all 8629
imp 8630 11
imp 8631 11
all 8632
imp 8633 11
imp 8634 11
all 8635
imp 8636 11
* 3694 3694
+ 8638 8186
+ 8639 7751
+ 8640 19
* 3155 3694
* 3694 3155
+ 8642 8643
+ 8644 7746
+ 8645 16
= 8641 8646
* 3694 2608
+ 8648 8196
* 2608 3694
+ 8650 8198
+ 8649 8651
+ 8652 7751
+ 8653 24
* 3694 749
+ 8191 8655
* 749 3694
+ 8657 8190
+ 8656 8658
+ 8659 7746
+ 8660 22
= 8654 8661
imp 8662 11
imp 8647 8663
imp 8664 11
+ 8543 311
+ 8551 313
= 8666 8667
+ 8562 316
+ 8572 318
= 8669 8670
imp 8671 11
imp 8668 8672
imp 8673 11
imp 8674 11
imp 8665 8675
imp 8676 11
imp 8677 11
all 8678
imp 8679 11
imp 8680 11
all 8681
imp 8682 11
imp 8683 11
all 8684
imp 8685 11
imp 8686 11
all 8687
imp 8688 11
+ 6776 385
+ 6784 394
= 8690 8691
+ 6795 405
+ 6805 415
= 8693 8694
imp 8695 11
imp 8692 8696
imp 8697 11
imp 8698 11
imp 6898 8699
imp 8700 11
imp 8701 11
all 8702
imp 8703 11
imp 8704 11
all 8705
imp 8706 11
imp 8707 11
all 8708
imp 8709 11
imp 8710 11
all 8711
imp 8712 11
+ 5090 119
+ 5098 116
= 8714 8715
+ 5109 123
+ 5119 126
= 8717 8718
imp 8719 11
imp 8716 8720
imp 8721 11
imp 8722 11
imp 5204 8723
imp 8724 11
imp 8725 11
all 8726
imp 8727 11
imp 8728 11
all 8729
imp 8730 11
imp 8731 11
all 8732
imp 8733 11
imp 8734 11
all 8735
imp 8736 11
+ 6841 535
+ 529 8738
+ 6837 544
+ 538 8740
= 8739 8741
+ 6851 554
+ 8743 535
+ 548 8744
+ 6846 564
+ 8746 544
+ 558 8747
= 8745 8748
imp 8749 11
imp 8742 8750
imp 8751 11
imp 8752 11
imp 8737 8753
imp 8754 11
imp 8755 11
imp 8713 8756
imp 8757 11
imp 8758 11
imp 8689 8759
imp 8760 11
imp 8761 11
imp 8637 8762
imp 8763 11
imp 8764 11
imp 8602 8765
imp 8766 11
imp 8767 11
imp 5083 8768
imp 8769 11
imp 8770 11
imp 6770 8771
imp 8772 11
imp 8773 11
imp 8537 8774
imp 8775 11
imp 8776 11
imp 8515 8777
imp 8778 11
+ 8334 621
+ 613 8780
v n66
+ 8782 635
+ 630 8783
= 8781 8784
+ 7447 646
+ 640 8786
+ 7883 655
+ 650 8788
= 8787 8789
imp 8790 11
imp 8785 8791
imp 8792 11
+ 8334 669
+ 668 8794
+ 8782 679
+ 678 8796
= 8795 8797
+ 7447 686
+ 684 8799
+ 7883 692
+ 690 8801
= 8800 8802
imp 8803 11
imp 8798 8804
imp 8805 11
+ 8334 706
+ 705 8807
+ 8782 716
+ 715 8809
= 8808 8810
+ 7447 723
+ 721 8812
+ 7883 729
+ 727 8814
= 8813 8815
imp 8816 11
imp 8811 8817
imp 8818 11
+ 742 4895
+ 748 5315
= 8820 8821
+ 756 4070
+ 762 4473
= 8823 8824
imp 8825 11
imp 8822 8826
imp 8827 11
* 3655 19
+ 8386 8829
+ 8830 908
+ 898 8831
* 3655 16
+ 8833 8381
+ 8834 923
+ 917 8835
= 8832 8836
* 3655 24
+ 8398 8838
+ 8839 940
+ 8840 908
+ 934 8841
* 3655 22
+ 8843 8392
+ 8844 957
+ 8845 923
+ 951 8846
= 8842 8847
imp 8848 11
imp 8837 8849
imp 8850 11
imp 8851 1251
imp 8852 11
imp 8853 11
imp 861 8854
imp 8855 11
imp 8856 11
imp 8828 8857
imp 8858 11
imp 8859 11
imp 8819 8860
imp 8861 11
imp 8862 11
imp 8806 8863
imp 8864 11
imp 8865 11
imp 8793 8866
imp 8867 11
imp 8868 11
all 8869
imp 8870 11
imp 8871 11
all 8872
imp 8873 11
imp 8874 11
all 8875
imp 8876 11
imp 8877 11
all 8878
imp 8879 11
imp 8880 11
all 8881
imp 8882 11
imp 8883 11
all 8884
imp 8885 11
imp 8886 11
all 8887
imp 8888 11
imp 8889 11
all 8890
imp 8891 11
imp 8892 11
all 8893
imp 8894 11
imp 8895 11
all 8896
imp 8897 11
imp 8898 11
all 8899
imp 8900 11
imp 8901 11
all 8902
imp 8903 11
imp 8904 11
all 8905
imp 8906 11
imp 8907 11
all 8908
imp 8909 11
imp 8910 11
all 8911
imp 8912 11
imp 8913 11
all 8914
imp 8915 11
imp 8916 11
all 8917
imp 8918 11
imp 8919 11
all 8920
imp 8921 11
imp 8922 11
all 8923
imp 8924 11
imp 8925 11
all 8926
imp 8927 11
imp 8928 11
all 8929
imp 8930 11
imp 8931 11
all 8932
imp 8933 11
imp 8934 11
all 8935
imp 8936 11
imp 8937 11
all 8938
imp 8939 11
imp 8779 8940
all 8941
all 8942
all 8943
all 8944
all 8945
all 8946
all 8947
all 8948
all 8949
all 8950
all 8951
all 8952
all 8953
+ 117 1
= 8955 8510
imp 8055 11
imp 8956 8957
imp 8958 11
imp 8959 11
+ 27 3694
+ 36 4109
= 8961 8962
+ 41 2608
+ 45 3155
= 8964 8965
imp 8966 11
imp 8963 8967
imp 8968 11
imp 8969 11
all 8970
imp 8971 11
imp 8972 11
all 8973
imp 8974 11
imp 8975 11
all 8976
imp 8977 11
imp 8978 11
all 8979
imp 8980 11
imp 8981 11
* 116 631
+ 8983 8546
+ 8984 8110
* 16 4109
+ 8986 8549
+ 8987 8114
+ 8985 8988
+ 8989 1
* 119 631
+ 8991 8538
+ 8992 8100
* 19 4109
+ 8994 8541
+ 8995 8104
+ 8993 8996
+ 8997 18
= 8990 8998
* 126 631
+ 9000 8565
+ 8083 9001
+ 9002 8110
* 22 4109
+ 9004 8569
+ 8086 9005
+ 9006 8114
+ 9003 9007
+ 9008 1
* 123 631
+ 9010 8555
+ 8091 9011
+ 9012 8100
* 24 4109
+ 9014 8559
+ 8094 9015
+ 9016 8104
+ 9013 9017
+ 9018 1
= 9009 9019
imp 9020 11
imp 8999 9021
imp 9022 11
imp 9023 11
all 9024
imp 9025 11
imp 9026 11
all 9027
imp 9028 11
imp 9029 11
all 9030
imp 9031 11
imp 9032 11
all 9033
imp 9034 11
imp 9035 11
all 9036
imp 9037 11
imp 9038 11
all 9039
imp 9040 11
imp 9041 11
all 9042
imp 9043 11
imp 9044 11
all 9045
imp 9046 11
* 117 16
+ 9048 222
+ 9049 226
+ 9050 1
* 117 19
+ 229 9052
+ 9053 234
+ 9054 18
= 9051 9055
* 117 22
+ 9057 239
+ 9058 243
+ 9059 226
+ 9060 1
* 117 24
+ 247 9062
+ 9063 252
+ 9064 234
+ 9065 1
= 9061 9066
imp 9067 11
imp 9056 9068
imp 9069 11
imp 9070 11
all 9071
imp 9072 11
imp 9073 11
all 9074
imp 9075 11
imp 9076 11
all 9077
imp 9078 11
imp 9079 11
all 9080
imp 9081 11
* 4109 4109
+ 9083 8638
+ 9084 8192
+ 9085 19
* 3694 4109
* 4109 3694
+ 9087 9088
+ 9089 8187
+ 9090 16
= 9086 9091
* 4109 3155
+ 9093 8648
* 3155 4109
+ 9095 8650
+ 9094 9096
+ 9097 8192
+ 9098 24
* 4109 2608
+ 8643 9100
* 2608 4109
+ 9102 8642
+ 9101 9103
+ 9104 8187
+ 9105 22
= 9099 9106
imp 9107 11
imp 9092 9108
imp 9109 11
+ 8988 311
+ 8996 313
= 9111 9112
+ 9007 316
+ 9017 318
= 9114 9115
imp 9116 11
imp 9113 9117
imp 9118 11
imp 9119 11
imp 9110 9120
imp 9121 11
imp 9122 11
all 9123
imp 9124 11
imp 9125 11
all 9126
imp 9127 11
imp 9128 11
all 9129
imp 9130 11
imp 9131 11
all 9132
imp 9133 11
+ 7213 385
+ 7221 394
= 9135 9136
+ 7232 405
+ 7242 415
= 9138 9139
imp 9140 11
imp 9137 9141
imp 9142 11
imp 9143 11
imp 7335 9144
imp 9145 11
imp 9146 11
all 9147
imp 9148 11
imp 9149 11
all 9150
imp 9151 11
imp 9152 11
all 9153
imp 9154 11
imp 9155 11
all 9156
imp 9157 11
+ 5512 119
+ 5520 116
= 9159 9160
+ 5531 123
+ 5541 126
= 9162 9163
imp 9164 11
imp 9161 9165
imp 9166 11
imp 9167 11
imp 5630 9168
imp 9169 11
imp 9170 11
all 9171
imp 9172 11
imp 9173 11
all 9174
imp 9175 11
imp 9176 11
all 9177
imp 9178 11
imp 9179 11
all 9180
imp 9181 11
+ 530 7277
+ 9183 535
+ 529 9184
+ 7273 540
+ 9186 544
+ 538 9187
= 9185 9188
+ 549 7287
+ 9190 554
+ 9191 535
+ 548 9192
+ 7282 560
+ 9194 564
+ 9195 544
+ 558 9196
= 9193 9197
imp 9198 11
imp 9189 9199
imp 9200 11
imp 9201 11
imp 9182 9202
imp 9203 11
imp 9204 11
imp 9158 9205
imp 9206 11
imp 9207 11
imp 9134 9208
imp 9209 11
imp 9210 11
imp 9082 9211
imp 9212 11
imp 9213 11
imp 9047 9214
imp 9215 11
imp 9216 11
imp 5505 9217
imp 9218 11
imp 9219 11
imp 7207 9220
imp 9221 11
imp 9222 11
imp 8982 9223
imp 9224 11
imp 9225 11
imp 8960 9226
imp 9227 11
+ 8782 621
+ 613 9229
v n67
+ 9231 635
+ 630 9232
= 9230 9233
+ 7883 646
+ 640 9235
+ 8334 655
+ 650 9237
= 9236 9238
imp 9239 11
imp 9234 9240
imp 9241 11
+ 8782 669
+ 668 9243
+ 9231 679
+ 678 9245
= 9244 9246
+ 7883 686
+ 684 9248
+ 8334 692
+ 690 9250
= 9249 9251
imp 9252 11
imp 9247 9253
imp 9254 11
+ 8782 706
+ 705 9256
+ 9231 716
+ 715 9258
= 9257 9259
+ 7883 723
+ 721 9261
+ 8334 729
+ 727 9263
= 9262 9264
imp 9265 11
imp 9260 9266
imp 9267 11
+ 742 5315
+ 748 5744
= 9269 9270
+ 756 4473
+ 762 4895
= 9272 9273
imp 9274 11
imp 9271 9275
imp 9276 11
* 4070 19
+ 900 9278
+ 9279 908
+ 898 9280
* 4070 16
+ 9282 919
+ 9283 923
+ 917 9284
= 9281 9285
* 4070 24
+ 935 9287
+ 9288 940
+ 9289 908
+ 934 9290
* 4070 22
+ 9292 953
+ 9293 957
+ 9294 923
+ 951 9295
= 9291 9296
imp 9297 11
imp 9286 9298
imp 9299 11
imp 9300 1251
imp 9301 11
imp 9302 11
imp 861 9303
imp 9304 11
imp 9305 11
imp 9277 9306
imp 9307 11
imp 9308 11
imp 9268 9309
imp 9310 11
imp 9311 11
imp 9255 9312
imp 9313 11
imp 9314 11
imp 9242 9315
imp 9316 11
imp 9317 11
all 9318
imp 9319 11
imp 9320 11
all 9321
imp 9322 11
imp 9323 11
all 9324
imp 9325 11
imp 9326 11
all 9327
imp 9328 11
imp 9329 11
all 9330
imp 9331 11
imp 9332 11
all 9333
imp 9334 11
imp 9335 11
all 9336
imp 9337 11
imp 9338 11
all 9339
imp 9340 11
imp 9341 11
all 9342
imp 9343 11
imp 9344 11
all 9345
imp 9346 11
imp 9347 11
all 9348
imp 9349 11
imp 9350 11
all 9351
imp 9352 11
imp 9353 11
all 9354
imp 9355 11
imp 9356 11
all 9357
imp 9358 11
imp 9359 11
all 9360
imp 9361 11
imp 9362 11
all 9363
imp 9364 11
imp 9365 11
all 9366
imp 9367 11
imp 9368 11
all 9369
imp 9370 11
imp 9371 11
all 9372
imp 9373 11
imp 9374 11
all 9375
imp 9376 11
imp 9377 11
all 9378
imp 9379 11
imp 9380 11
all 9381
imp 9382 11
imp 9383 11
all 9384
imp 9385 11
imp 9386 11
all 9387
imp 9388 11
imp 9228 9389
all 9390
all 9391
all 9392
all 9393
all 9394
all 9395
all 9396
all 9397
all 9398
all 9399
all 9400
all 9401
all 9402
all 9403
+ 906 1
= 9405 8955
imp 8511 11
imp 9406 9407
imp 9408 11
imp 9409 11
+ 27 4109
+ 36 641
= 9411 9412
+ 41 3155
+ 45 3694
= 9414 9415
imp 9416 11
imp 9413 9417
imp 9418 11
imp 9419 11
all 9420
imp 9421 11
imp 9422 11
all 9423
imp 9424 11
imp 9425 11
all 9426
imp 9427 11
imp 9428 11
all 9429
imp 9430 11
imp 9431 11
* 116 2569
+ 9433 8991
+ 9434 8566
* 16 641
+ 9436 8994
+ 9437 8570
+ 9435 9438
+ 9439 1
* 119 2569
+ 9441 8983
+ 9442 8556
* 19 641
+ 9444 8986
+ 9445 8560
+ 9443 9446
+ 9447 18
= 9440 9448
* 126 2569
+ 9450 9010
+ 8539 9451
+ 9452 8566
* 22 641
+ 9454 9014
+ 8542 9455
+ 9456 8570
+ 9453 9457
+ 9458 1
* 123 2569
+ 9460 9000
+ 8547 9461
+ 9462 8556
* 24 641
+ 9464 9004
+ 8550 9465
+ 9466 8560
+ 9463 9467
+ 9468 1
= 9459 9469
imp 9470 11
imp 9449 9471
imp 9472 11
imp 9473 11
all 9474
imp 9475 11
imp 9476 11
all 9477
imp 9478 11
imp 9479 11
all 9480
imp 9481 11
imp 9482 11
all 9483
imp 9484 11
imp 9485 11
all 9486
imp 9487 11
imp 9488 11
all 9489
imp 9490 11
imp 9491 11
all 9492
imp 9493 11
imp 9494 11
all 9495
imp 9496 11
* 641 641
+ 9498 9083
+ 9499 8644
+ 9500 19
* 4109 641
* 641 4109
+ 9502 9503
+ 9504 8639
+ 9505 16
= 9501 9506
* 641 3694
+ 9508 9093
* 3694 641
+ 9510 9095
+ 9509 9511
+ 9512 8644
+ 9513 24
* 641 3155
+ 9088 9515
* 3155 641
+ 9517 9087
+ 9516 9518
+ 9519 8639
+ 9520 22
= 9514 9521
imp 9522 11
imp 9507 9523
imp 9524 11
+ 9438 311
+ 9446 313
= 9526 9527
+ 9457 316
+ 9467 318
= 9529 9530
imp 9531 11
imp 9528 9532
imp 9533 11
imp 9534 11
imp 9525 9535
imp 9536 11
imp 9537 11
all 9538
imp 9539 11
imp 9540 11
all 9541
imp 9542 11
imp 9543 11
all 9544
imp 9545 11
imp 9546 11
all 9547
imp 9548 11
+ 7650 385
+ 7658 394
= 9550 9551
+ 7669 405
+ 7679 415
= 9553 9554
imp 9555 11
imp 9552 9556
imp 9557 11
imp 9558 11
imp 7772 9559
imp 9560 11
imp 9561 11
all 9562
imp 9563 11
imp 9564 11
all 9565
imp 9566 11
imp 9567 11
all 9568
imp 9569 11
imp 9570 11
all 9571
imp 9572 11
+ 5937 119
+ 5945 116
= 9574 9575
+ 5956 123
+ 5966 126
= 9577 9578
imp 9579 11
imp 9576 9580
imp 9581 11
imp 9582 11
imp 6024 9583
imp 9584 11
imp 9585 11
all 9586
imp 9587 11
imp 9588 11
all 9589
imp 9590 11
imp 9591 11
all 9592
imp 9593 11
imp 9594 11
all 9595
imp 9596 11
imp 9597 572
imp 9598 11
imp 9599 11
imp 9573 9600
imp 9601 11
imp 9602 11
imp 9549 9603
imp 9604 11
imp 9605 11
imp 271 9606
imp 9607 11
imp 9608 11
imp 9497 9609
imp 9610 11
imp 9611 11
imp 5930 9612
imp 9613 11
imp 9614 11
imp 7644 9615
imp 9616 11
imp 9617 11
imp 9432 9618
imp 9619 11
imp 9620 11
imp 9410 9621
imp 9622 11
+ 9231 621
+ 613 9624
v n68
+ 9626 635
+ 630 9627
= 9625 9628
+ 8334 646
+ 640 9630
+ 8782 655
+ 650 9632
= 9631 9633
imp 9634 11
imp 9629 9635
imp 9636 11
+ 9231 669
+ 668 9638
+ 9626 679
+ 678 9640
= 9639 9641
+ 8334 686
+ 684 9643
+ 8782 692
+ 690 9645
= 9644 9646
imp 9647 11
imp 9642 9648
imp 9649 11
+ 9231 706
+ 705 9651
+ 9626 716
+ 715 9653
= 9652 9654
+ 8334 723
+ 721 9656
+ 8782 729
+ 727 9658
= 9657 9659
imp 9660 11
imp 9655 9661
imp 9662 11
+ 742 5744
+ 748 6139
= 9664 9665
+ 756 4895
+ 762 5315
= 9667 9668
imp 9669 11
imp 9666 9670
imp 9671 11
imp 9672 1257
imp 9673 11
imp 9674 11
imp 9663 9675
imp 9676 11
imp 9677 11
imp 9650 9678
imp 9679 11
imp 9680 11
imp 9637 9681
imp 9682 11
imp 9683 11
all 9684
imp 9685 11
imp 9686 11
all 9687
imp 9688 11
imp 9689 11
all 9690
imp 9691 11
imp 9692 11
all 9693
imp 9694 11
imp 9695 11
all 9696
imp 9697 11
imp 9698 11
all 9699
imp 9700 11
imp 9701 11
all 9702
imp 9703 11
imp 9704 11
all 9705
imp 9706 11
imp 9707 11
all 9708
imp 9709 11
imp 9710 11
all 9711
imp 9712 11
imp 9713 11
all 9714
imp 9715 11
imp 9716 11
all 9717
imp 9718 11
imp 9719 11
all 9720
imp 9721 11
imp 9722 11
all 9723
imp 9724 11
imp 9725 11
all 9726
imp 9727 11
imp 9728 11
all 9729
imp 9730 11
imp 9731 11
all 9732
imp 9733 11
imp 9734 11
all 9735
imp 9736 11
imp 9737 11
all 9738
imp 9739 11
imp 9740 11
all 9741
imp 9742 11
imp 9743 11
all 9744
imp 9745 11
imp 9746 11
all 9747
imp 9748 11
imp 9749 11
all 9750
imp 9751 11
imp 9752 11
all 9753
imp 9754 11
imp 9623 9755
all 9756
all 9757
all 9758
all 9759
all 9760
all 9761
all 9762
all 9763
all 9764
all 9765
all 9766
all 9767
all 9768
all 9769
all 9770
+ 904 1
= 9772 9405
= 8955 9
imp 9774 11
imp 9773 9775
imp 9776 11
imp 9777 11
+ 27 641
+ 36 651
= 9779 9780
+ 41 3694
+ 45 4109
= 9782 9783
imp 9784 11
imp 9781 9785
imp 9786 11
imp 9787 11
all 9788
imp 9789 11
imp 9790 11
all 9791
imp 9792 11
imp 9793 11
all 9794
imp 9795 11
imp 9796 11
all 9797
imp 9798 11
imp 9799 11
= 97 6316
imp 9801 11
imp 6314 9802
imp 9803 11
imp 9804 11
all 9805
imp 9806 11
imp 9807 11
all 9808
imp 9809 11
imp 9810 11
all 9811
imp 9812 11
imp 9813 11
all 9814
imp 9815 11
* 116 3116
+ 9817 9441
+ 9818 9011
* 16 651
+ 9820 9444
+ 9821 9015
+ 9819 9822
+ 9823 1
* 119 3116
+ 9825 9433
+ 9826 9001
* 19 651
+ 9828 9436
+ 9829 9005
+ 9827 9830
+ 9831 18
= 9824 9832
* 126 3116
+ 9834 9460
+ 8984 9835
+ 9836 9011
* 22 651
+ 9838 9464
+ 8987 9839
+ 9840 9015
+ 9837 9841
+ 9842 1
* 123 3116
+ 9844 9450
+ 8992 9845
+ 9846 9001
* 24 651
+ 9848 9454
+ 8995 9849
+ 9850 9005
+ 9847 9851
+ 9852 1
= 9843 9853
imp 9854 11
imp 9833 9855
imp 9856 11
imp 9857 11
all 9858
imp 9859 11
imp 9860 11
all 9861
imp 9862 11
imp 9863 11
all 9864
imp 9865 11
imp 9866 11
all 9867
imp 9868 11
imp 9869 11
all 9870
imp 9871 11
imp 9872 11
all 9873
imp 9874 11
imp 9875 11
all 9876
imp 9877 11
imp 9878 11
all 9879
imp 9880 11
* 651 651
+ 9882 9498
+ 9883 9089
+ 9884 19
* 641 651
* 651 641
+ 9886 9887
+ 9888 9084
+ 9889 16
= 9885 9890
* 651 4109
+ 9892 9508
* 4109 651
+ 9894 9510
+ 9893 9895
+ 9896 9089
+ 9897 24
* 651 3694
+ 9503 9899
* 3694 651
+ 9901 9502
+ 9900 9902
+ 9903 9084
+ 9904 22
= 9898 9905
imp 9906 11
imp 9891 9907
imp 9908 11
+ 9822 311
+ 9830 313
= 9910 9911
+ 9841 316
+ 9851 318
= 9913 9914
imp 9915 11
imp 9912 9916
imp 9917 11
imp 9918 11
imp 9909 9919
imp 9920 11
imp 9921 11
all 9922
imp 9923 11
imp 9924 11
all 9925
imp 9926 11
imp 9927 11
all 9928
imp 9929 11
imp 9930 11
all 9931
imp 9932 11
+ 8087 385
+ 8095 394
= 9934 9935
+ 8106 405
+ 8116 415
= 9937 9938
imp 9939 11
imp 9936 9940
imp 9941 11
imp 9942 11
imp 8213 9943
imp 9944 11
imp 9945 11
all 9946
imp 9947 11
imp 9948 11
all 9949
imp 9950 11
imp 9951 11
all 9952
imp 9953 11
imp 9954 11
all 9955
imp 9956 11
* 96 901
* 901 96
+ 9958 9959
+ 6435 9960
+ 9961 19
+ 5603 448
+ 6440 9963
+ 9964 16
= 9962 9965
* 757 96
+ 6444 9967
* 96 757
+ 6446 9969
+ 9968 9970
+ 9971 9960
+ 9972 24
* 763 96
+ 6002 9974
* 96 763
+ 9976 6001
+ 9975 9977
+ 9978 9963
+ 9979 22
= 9973 9980
imp 9981 11
imp 9966 9982
imp 9983 11
+ 5538 479
+ 6338 9985
+ 9986 119
+ 5528 487
+ 6346 9988
+ 9989 116
= 9987 9990
+ 5510 493
+ 9992 6356
+ 9993 9985
+ 9994 123
+ 5518 502
+ 9996 6366
+ 9997 9988
+ 9998 126
= 9995 9999
imp 10000 11
imp 9991 10001
imp 10002 11
imp 10003 11
imp 9984 10004
imp 10005 11
imp 10006 11
all 10007
imp 10008 11
imp 10009 11
all 10010
imp 10011 11
imp 10012 11
all 10013
imp 10014 11
imp 10015 11
all 10016
imp 10017 11
imp 10018 572
imp 10019 11
imp 10020 11
imp 9957 10021
imp 10022 11
imp 10023 11
imp 9933 10024
imp 10025 11
imp 10026 11
imp 271 10027
imp 10028 11
imp 10029 11
imp 9881 10030
imp 10031 11
imp 10032 11
imp 9816 10033
imp 10034 11
imp 10035 11
imp 8081 10036
imp 10037 11
imp 10038 11
imp 9800 10039
imp 10040 11
imp 10041 11
imp 9778 10042
imp 10043 11
+ 9626 621
+ 613 10045
v n69
+ 10047 635
+ 630 10048
= 10046 10049
+ 8782 646
+ 640 10051
+ 9231 655
+ 650 10053
= 10052 10054
imp 10055 11
imp 10050 10056
imp 10057 11
+ 9626 669
+ 668 10059
+ 10047 679
+ 678 10061
= 10060 10062
+ 8782 686
+ 684 10064
+ 9231 692
+ 690 10066
= 10065 10067
imp 10068 11
imp 10063 10069
imp 10070 11
+ 9626 706
+ 705 10072
+ 10047 716
+ 715 10074
= 10073 10075
+ 8782 723
+ 721 10077
+ 9231 729
+ 727 10079
= 10078 10080
imp 10081 11
imp 10076 10082
imp 10083 11
+ 742 6139
+ 748 6575
= 10085 10086
+ 762 5744
= 758 10088
imp 10089 11
imp 10087 10090
imp 10091 11
imp 10092 1257
imp 10093 11
imp 10094 11
imp 10084 10095
imp 10096 11
imp 10097 11
imp 10071 10098
imp 10099 11
imp 10100 11
imp 10058 10101
imp 10102 11
imp 10103 11
all 10104
imp 10105 11
imp 10106 11
all 10107
imp 10108 11
imp 10109 11
all 10110
imp 10111 11
imp 10112 11
all 10113
imp 10114 11
imp 10115 11
all 10116
imp 10117 11
imp 10118 11
all 10119
imp 10120 11
imp 10121 11
all 10122
imp 10123 11
imp 10124 11
all 10125
imp 10126 11
imp 10127 11
all 10128
imp 10129 11
imp 10130 11
all 10131
imp 10132 11
imp 10133 11
all 10134
imp 10135 11
imp 10136 11
all 10137
imp 10138 11
imp 10139 11
all 10140
imp 10141 11
imp 10142 11
all 10143
imp 10144 11
imp 10145 11
all 10146
imp 10147 11
imp 10148 11
all 10149
imp 10150 11
imp 10151 11
all 10152
imp 10153 11
imp 10154 11
all 10155
imp 10156 11
imp 10157 11
all 10158
imp 10159 11
imp 10160 11
all 10161
imp 10162 11
imp 10163 11
all 10164
imp 10165 11
imp 10166 11
all 10167
imp 10168 11
imp 10169 11
all 10170
imp 10171 11
imp 10172 11
all 10173
imp 10174 11
imp 10044 10175
all 10176
all 10177
all 10178
all 10179
all 10180
all 10181
all 10182
all 10183
all 10184
all 10185
all 10186
all 10187
all 10188
all 10189
all 10190
all 10191
+ 899 1
= 10193 9772
imp 10194 12
imp 10195 11
imp 10196 11
+ 27 651
+ 36 614
= 10198 10199
+ 41 4109
+ 45 641
= 10201 10202
imp 10203 11
imp 10200 10204
imp 10205 11
imp 10206 11
all 10207
imp 10208 11
imp 10209 11
all 10210
imp 10211 11
imp 10212 11
all 10213
imp 10214 11
imp 10215 11
all 10216
imp 10217 11
imp 10218 11
imp 6751 101
imp 10220 11
imp 10221 11
all 10222
imp 10223 11
imp 10224 11
all 10225
imp 10226 11
imp 10227 11
all 10228
imp 10229 11
imp 10230 11
all 10231
imp 10232 11
* 116 3655
+ 10234 9825
+ 10235 9461
* 16 614
+ 10237 9828
+ 10238 9465
+ 10236 10239
+ 10240 1
* 119 3655
+ 10242 9817
+ 10243 9451
* 19 614
+ 10245 9820
+ 10246 9455
+ 10244 10247
+ 10248 18
= 10241 10249
* 126 3655
+ 10251 9844
+ 9434 10252
+ 10253 9461
* 22 614
+ 10255 9848
+ 9437 10256
+ 10257 9465
+ 10254 10258
+ 10259 1
* 123 3655
+ 10261 9834
+ 9442 10262
+ 10263 9451
* 24 614
+ 10265 9838
+ 9445 10266
+ 10267 9455
+ 10264 10268
+ 10269 1
= 10260 10270
imp 10271 11
imp 10250 10272
imp 10273 11
imp 10274 11
all 10275
imp 10276 11
imp 10277 11
all 10278
imp 10279 11
imp 10280 11
all 10281
imp 10282 11
imp 10283 11
all 10284
imp 10285 11
imp 10286 11
all 10287
imp 10288 11
imp 10289 11
all 10290
imp 10291 11
imp 10292 11
all 10293
imp 10294 11
imp 10295 11
all 10296
imp 10297 11
* 614 614
+ 10299 9882
+ 10300 9504
+ 10301 19
* 651 614
* 614 651
+ 10303 10304
+ 10305 9499
+ 10306 16
= 10302 10307
* 614 641
+ 10309 9892
* 641 614
+ 10311 9894
+ 10310 10312
+ 10313 9504
+ 10314 24
* 614 4109
+ 9887 10316
* 4109 614
+ 10318 9886
+ 10317 10319
+ 10320 9499
+ 10321 22
= 10315 10322
imp 10323 11
imp 10308 10324
imp 10325 11
+ 10239 311
+ 10247 313
= 10327 10328
+ 10258 316
+ 10268 318
= 10330 10331
imp 10332 11
imp 10329 10333
imp 10334 11
imp 10335 11
imp 10326 10336
imp 10337 11
imp 10338 11
all 10339
imp 10340 11
imp 10341 11
all 10342
imp 10343 11
imp 10344 11
all 10345
imp 10346 11
imp 10347 11
all 10348
imp 10349 11
+ 8543 385
+ 8551 394
= 10351 10352
+ 8562 405
+ 8572 415
= 10354 10355
imp 10356 11
imp 10353 10357
imp 10358 11
imp 10359 11
imp 8665 10360
imp 10361 11
imp 10362 11
all 10363
imp 10364 11
imp 10365 11
all 10366
imp 10367 11
imp 10368 11
all 10369
imp 10370 11
imp 10371 11
all 10372
imp 10373 11
+ 6872 441
+ 10375 19
+ 6877 449
+ 10377 16
= 10376 10378
* 743 98
+ 10380 9974
* 98 743
+ 10382 9976
+ 10381 10383
+ 10384 441
+ 10385 24
* 763 98
* 743 96
+ 10387 10388
* 96 743
* 98 763
+ 10390 10391
+ 10389 10392
+ 10393 449
+ 10394 22
= 10386 10395
imp 10396 11
imp 10379 10397
imp 10398 11
+ 6775 480
+ 10400 119
+ 6783 488
+ 10402 116
= 10401 10403
+ 494 6793
+ 10405 480
+ 10406 123
+ 503 6803
+ 10408 488
+ 10409 126
= 10407 10410
imp 10411 11
imp 10404 10412
imp 10413 11
imp 10414 11
imp 10399 10415
imp 10416 11
imp 10417 11
all 10418
imp 10419 11
imp 10420 11
all 10421
imp 10422 11
imp 10423 11
all 10424
imp 10425 11
imp 10426 11
all 10427
imp 10428 11
imp 10429 572
imp 10430 11
imp 10431 11
imp 10374 10432
imp 10433 11
imp 10434 11
imp 10350 10435
imp 10436 11
imp 10437 11
imp 271 10438
imp 10439 11
imp 10440 11
imp 10298 10441
imp 10442 11
imp 10443 11
imp 10233 10444
imp 10445 11
imp 10446 11
imp 8537 10447
imp 10448 11
imp 10449 11
imp 10219 10450
imp 10451 11
imp 10452 11
imp 10197 10453
imp 10454 11
+ 10047 621
+ 613 10456
v n70
+ 10458 635
+ 630 10459
= 10457 10460
+ 9231 646
+ 640 10462
+ 9626 655
+ 650 10464
= 10463 10465
imp 10466 11
imp 10461 10467
imp 10468 11
+ 10047 669
+ 668 10470
+ 10458 679
+ 678 10472
= 10471 10473
+ 9231 686
+ 684 10475
+ 9626 692
+ 690 10477
= 10476 10478
imp 10479 11
imp 10474 10480
imp 10481 11
+ 10047 706
+ 705 10483
+ 10458 716
+ 715 10485
= 10484 10486
+ 9231 723
+ 721 10488
+ 9626 729
+ 727 10490
= 10489 10491
imp 10492 11
imp 10487 10493
imp 10494 11
+ 742 6575
+ 748 7011
= 10496 10497
imp 10498 766
imp 10499 11
imp 10500 1257
imp 10501 11
imp 10502 11
imp 10495 10503
imp 10504 11
imp 10505 11
imp 10482 10506
imp 10507 11
imp 10508 11
imp 10469 10509
imp 10510 11
imp 10511 11
all 10512
imp 10513 11
imp 10514 11
all 10515
imp 10516 11
imp 10517 11
all 10518
imp 10519 11
imp 10520 11
all 10521
imp 10522 11
imp 10523 11
all 10524
imp 10525 11
imp 10526 11
all 10527
imp 10528 11
imp 10529 11
all 10530
imp 10531 11
imp 10532 11
all 10533
imp 10534 11
imp 10535 11
all 10536
imp 10537 11
imp 10538 11
all 10539
imp 10540 11
imp 10541 11
all 10542
imp 10543 11
imp 10544 11
all 10545
imp 10546 11
imp 10547 11
all 10548
imp 10549 11
imp 10550 11
all 10551
imp 10552 11
imp 10553 11
all 10554
imp 10555 11
imp 10556 11
all 10557
imp 10558 11
imp 10559 11
all 10560
imp 10561 11
imp 10562 11
all 10563
imp 10564 11
imp 10565 11
all 10566
imp 10567 11
imp 10568 11
all 10569
imp 10570 11
imp 10571 11
all 10572
imp 10573 11
imp 10574 11
all 10575
imp 10576 11
imp 10577 11
all 10578
imp 10579 11
imp 10580 11
all 10581
imp 10582 11
imp 10455 10583
all 10584
all 10585
all 10586
all 10587
all 10588
all 10589
all 10590
all 10591
all 10592
all 10593
all 10594
all 10595
all 10596
all 10597
all 10598
all 10599
all 10600
+ 901 1
= 10602 4
imp 10603 12
imp 10604 11
imp 10605 11
+ 27 614
+ 36 631
= 10607 10608
+ 41 641
+ 45 651
= 10610 10611
imp 10612 11
imp 10609 10613
imp 10614 11
imp 10615 11
all 10616
imp 10617 11
imp 10618 11
all 10619
imp 10620 11
imp 10621 11
all 10622
imp 10623 11
imp 10624 11
all 10625
imp 10626 11
imp 10627 11
= 92 7187
imp 10629 101
imp 10630 11
imp 10631 11
all 10632
imp 10633 11
imp 10634 11
all 10635
imp 10636 11
imp 10637 11
all 10638
imp 10639 11
imp 10640 11
all 10641
imp 10642 11
* 116 4070
+ 10644 10242
+ 10645 9845
* 16 631
+ 10647 10245
+ 10648 9849
+ 10646 10649
+ 10650 1
* 119 4070
+ 10652 10234
+ 10653 9835
* 19 631
+ 10655 10237
+ 10656 9839
+ 10654 10657
+ 10658 18
= 10651 10659
* 126 4070
+ 10661 10261
+ 9818 10662
+ 10663 9845
* 22 631
+ 10665 10265
+ 9821 10666
+ 10667 9849
+ 10664 10668
+ 10669 1
* 123 4070
+ 10671 10251
+ 9826 10672
+ 10673 9835
* 24 631
+ 10675 10255
+ 9829 10676
+ 10677 9839
+ 10674 10678
+ 10679 1
= 10670 10680
imp 10681 11
imp 10660 10682
imp 10683 11
imp 10684 11
all 10685
imp 10686 11
imp 10687 11
all 10688
imp 10689 11
imp 10690 11
all 10691
imp 10692 11
imp 10693 11
all 10694
imp 10695 11
imp 10696 11
all 10697
imp 10698 11
imp 10699 11
all 10700
imp 10701 11
imp 10702 11
all 10703
imp 10704 11
imp 10705 11
all 10706
imp 10707 11
* 631 631
+ 10709 10299
+ 10710 9888
+ 10711 19
* 614 631
* 631 614
+ 10713 10714
+ 10715 9883
+ 10716 16
= 10712 10717
* 631 651
+ 10719 10309
* 651 631
+ 10721 10311
+ 10720 10722
+ 10723 9888
+ 10724 24
* 631 641
+ 10304 10726
* 641 631
+ 10728 10303
+ 10727 10729
+ 10730 9883
+ 10731 22
= 10725 10732
imp 10733 11
imp 10718 10734
imp 10735 11
+ 10649 311
+ 10657 313
= 10737 10738
+ 10668 316
+ 10678 318
= 10740 10741
imp 10742 11
imp 10739 10743
imp 10744 11
imp 10745 11
imp 10736 10746
imp 10747 11
imp 10748 11
all 10749
imp 10750 11
imp 10751 11
all 10752
imp 10753 11
imp 10754 11
all 10755
imp 10756 11
imp 10757 11
all 10758
imp 10759 11
+ 8988 385
+ 8996 394
= 10761 10762
+ 9007 405
+ 9017 415
= 10764 10765
imp 10766 11
imp 10763 10767
imp 10768 11
imp 10769 11
imp 9110 10770
imp 10771 11
imp 10772 11
all 10773
imp 10774 11
imp 10775 11
all 10776
imp 10777 11
imp 10778 11
all 10779
imp 10780 11
imp 10781 11
all 10782
imp 10783 11
+ 7308 437
+ 10785 441
+ 10786 19
* 91 749
* 749 91
+ 10788 10789
+ 10790 449
+ 10791 16
= 10787 10792
* 749 98
+ 10794 454
* 98 749
+ 10796 457
+ 10795 10797
+ 10798 441
+ 10799 24
* 749 96
+ 462 10801
* 96 749
+ 10803 466
+ 10802 10804
+ 10805 449
+ 10806 22
= 10800 10807
imp 10808 11
imp 10793 10809
imp 10810 11
+ 7211 476
+ 10812 480
+ 10813 119
+ 7219 484
+ 10815 488
+ 10816 116
= 10814 10817
+ 7229 496
+ 494 10819
+ 10820 480
+ 10821 123
+ 7239 505
+ 503 10823
+ 10824 488
+ 10825 126
= 10822 10826
imp 10827 11
imp 10818 10828
imp 10829 11
imp 10830 11
imp 10811 10831
imp 10832 11
imp 10833 11
all 10834
imp 10835 11
imp 10836 11
all 10837
imp 10838 11
imp 10839 11
all 10840
imp 10841 11
imp 10842 11
all 10843
imp 10844 11
imp 10845 572
imp 10846 11
imp 10847 11
imp 10784 10848
imp 10849 11
imp 10850 11
imp 10760 10851
imp 10852 11
imp 10853 11
imp 271 10854
imp 10855 11
imp 10856 11
imp 10708 10857
imp 10858 11
imp 10859 11
imp 10643 10860
imp 10861 11
imp 10862 11
imp 8982 10863
imp 10864 11
imp 10865 11
imp 10628 10866
imp 10867 11
imp 10868 11
imp 10606 10869
imp 10870 11
+ 10458 621
+ 613 10872
v n71
+ 10874 635
+ 630 10875
= 10873 10876
+ 9626 646
+ 640 10878
+ 10047 655
+ 650 10880
= 10879 10881
imp 10882 11
imp 10877 10883
imp 10884 11
+ 10458 669
+ 668 10886
+ 10874 679
+ 678 10888
= 10887 10889
+ 9626 686
+ 684 10891
+ 10047 692
+ 690 10893
= 10892 10894
imp 10895 11
imp 10890 10896
imp 10897 11
+ 10458 706
+ 705 10899
+ 10874 716
+ 715 10901
= 10900 10902
+ 9626 723
+ 721 10904
+ 10047 729
+ 727 10906
= 10905 10907
imp 10908 11
imp 10903 10909
imp 10910 11
+ 748 7447
= 744 10912
imp 10913 766
imp 10914 11
imp 10915 1257
imp 10916 11
imp 10917 11
imp 10911 10918
imp 10919 11
imp 10920 11
imp 10898 10921
imp 10922 11
imp 10923 11
imp 10885 10924
imp 10925 11
imp 10926 11
all 10927
imp 10928 11
imp 10929 11
all 10930
imp 10931 11
imp 10932 11
all 10933
imp 10934 11
imp 10935 11
all 10936
imp 10937 11
imp 10938 11
all 10939
imp 10940 11
imp 10941 11
all 10942
imp 10943 11
imp 10944 11
all 10945
imp 10946 11
imp 10947 11
all 10948
imp 10949 11
imp 10950 11
all 10951
imp 10952 11
imp 10953 11
all 10954
imp 10955 11
imp 10956 11
all 10957
imp 10958 11
imp 10959 11
all 10960
imp 10961 11
imp 10962 11
all 10963
imp 10964 11
imp 10965 11
all 10966
imp 10967 11
imp 10968 11
all 10969
imp 10970 11
imp 10971 11
all 10972
imp 10973 11
imp 10974 11
all 10975
imp 10976 11
imp 10977 11
all 10978
imp 10979 11
imp 10980 11
all 10981
imp 10982 11
imp 10983 11
all 10984
imp 10985 11
imp 10986 11
all 10987
imp 10988 11
imp 10989 11
all 10990
imp 10991 11
imp 10992 11
all 10993
imp 10994 11
imp 10995 11
all 10996
imp 10997 11
imp 10871 10998
all 10999
all 11000
all 11001
all 11002
all 11003
all 11004
all 11005
all 11006
all 11007
all 11008
all 11009
all 11010
all 11011
all 11012
all 11013
all 11014
all 11015
all 11016
+ 27 631
+ 36 2569
= 11018 11019
+ 41 651
+ 45 614
= 11021 11022
imp 11023 11
imp 11020 11024
imp 11025 11
imp 11026 11
all 11027
imp 11028 11
imp 11029 11
all 11030
imp 11031 11
imp 11032 11
all 11033
imp 11034 11
imp 11035 11
all 11036
imp 11037 11
imp 11038 11
* 116 4473
+ 11040 10652
+ 11041 10262
* 16 2569
+ 11043 10655
+ 11044 10266
+ 11042 11045
+ 11046 1
* 119 4473
+ 11048 10644
+ 11049 10252
* 19 2569
+ 11051 10647
+ 11052 10256
+ 11050 11053
+ 11054 18
= 11047 11055
* 126 4473
+ 11057 10671
+ 10235 11058
+ 11059 10262
* 22 2569
+ 11061 10675
+ 10238 11062
+ 11063 10266
+ 11060 11064
+ 11065 1
* 123 4473
+ 11067 10661
+ 10243 11068
+ 11069 10252
* 24 2569
+ 11071 10665
+ 10246 11072
+ 11073 10256
+ 11070 11074
+ 11075 1
= 11066 11076
imp 11077 11
imp 11056 11078
imp 11079 11
imp 11080 11
all 11081
imp 11082 11
imp 11083 11
all 11084
imp 11085 11
imp 11086 11
all 11087
imp 11088 11
imp 11089 11
all 11090
imp 11091 11
imp 11092 11
all 11093
imp 11094 11
imp 11095 11
all 11096
imp 11097 11
imp 11098 11
all 11099
imp 11100 11
imp 11101 11
all 11102
imp 11103 11
* 2569 2569
+ 11105 10709
+ 11106 10305
+ 11107 19
* 631 2569
* 2569 631
+ 11109 11110
+ 11111 10300
+ 11112 16
= 11108 11113
* 2569 614
+ 11115 10719
* 614 2569
+ 11117 10721
+ 11116 11118
+ 11119 10305
+ 11120 24
* 2569 651
+ 10714 11122
* 651 2569
+ 11124 10713
+ 11123 11125
+ 11126 10300
+ 11127 22
= 11121 11128
imp 11129 11
imp 11114 11130
imp 11131 11
+ 11045 311
+ 11053 313
= 11133 11134
+ 11064 316
+ 11074 318
= 11136 11137
imp 11138 11
imp 11135 11139
imp 11140 11
imp 11141 11
imp 11132 11142
imp 11143 11
imp 11144 11
all 11145
imp 11146 11
imp 11147 11
all 11148
imp 11149 11
imp 11150 11
all 11151
imp 11152 11
imp 11153 11
all 11154
imp 11155 11
+ 9438 385
+ 9446 394
= 11157 11158
+ 9457 405
+ 9467 415
= 11160 11161
imp 11162 11
imp 11159 11163
imp 11164 11
imp 11165 11
imp 9525 11166
imp 11167 11
imp 11168 11
all 11169
imp 11170 11
imp 11171 11
all 11172
imp 11173 11
imp 11174 11
all 11175
imp 11176 11
imp 11177 11
all 11178
imp 11179 11
imp 11180 575
imp 11181 11
imp 11182 11
imp 11156 11183
imp 11184 11
imp 11185 11
imp 271 11186
imp 11187 11
imp 11188 11
imp 11104 11189
imp 11190 11
imp 11191 11
imp 115 11192
imp 11193 11
imp 11194 11
imp 9432 11195
imp 11196 11
imp 11197 11
imp 11039 11198
imp 11199 11
imp 11200 11
imp 15 11201
imp 11202 11
+ 10874 621
+ 613 11204
v n72
+ 11206 635
+ 630 11207
= 11205 11208
+ 10047 646
+ 640 11210
+ 10458 655
+ 650 11212
= 11211 11213
imp 11214 11
imp 11209 11215
imp 11216 11
+ 10874 669
+ 668 11218
+ 11206 679
+ 678 11220
= 11219 11221
+ 10047 686
+ 684 11223
+ 10458 692
+ 690 11225
= 11224 11226
imp 11227 11
imp 11222 11228
imp 11229 11
+ 10874 706
+ 705 11231
+ 11206 716
+ 715 11233
= 11232 11234
+ 10047 723
+ 721 11236
+ 10458 729
+ 727 11238
= 11237 11239
imp 11240 11
imp 11235 11241
imp 11242 11
imp 11243 1260
imp 11244 11
imp 11245 11
imp 11230 11246
imp 11247 11
imp 11248 11
imp 11217 11249
imp 11250 11
imp 11251 11
all 11252
imp 11253 11
imp 11254 11
all 11255
imp 11256 11
imp 11257 11
all 11258
imp 11259 11
imp 11260 11
all 11261
imp 11262 11
imp 11263 11
all 11264
imp 11265 11
imp 11266 11
all 11267
imp 11268 11
imp 11269 11
all 11270
imp 11271 11
imp 11272 11
all 11273
imp 11274 11
imp 11275 11
all 11276
imp 11277 11
imp 11278 11
all 11279
imp 11280 11
imp 11281 11
all 11282
imp 11283 11
imp 11284 11
all 11285
imp 11286 11
imp 11287 11
all 11288
imp 11289 11
imp 11290 11
all 11291
imp 11292 11
imp 11293 11
all 11294
imp 11295 11
imp 11296 11
all 11297
imp 11298 11
imp 11299 11
all 11300
imp 11301 11
imp 11302 11
all 11303
imp 11304 11
imp 11305 11
all 11306
imp 11307 11
imp 11308 11
all 11309
imp 11310 11
imp 11311 11
all 11312
imp 11313 11
imp 11314 11
all 11315
imp 11316 11
imp 11317 11
all 11318
imp 11319 11
imp 11320 11
all 11321
imp 11322 11
imp 11203 11323
all 11324
all 11325
all 11326
all 11327
all 11328
all 11329
all 11330
all 11331
all 11332
all 11333
all 11334
all 11335
all 11336
all 11337
all 11338
all 11339
all 11340
all 11341
all 11342
+ 27 2569
+ 36 3116
= 11344 11345
+ 41 614
+ 45 631
= 11347 11348
imp 11349 11
imp 11346 11350
imp 11351 11
imp 11352 11
all 11353
imp 11354 11
imp 11355 11
all 11356
imp 11357 11
imp 11358 11
all 11359
imp 11360 11
imp 11361 11
all 11362
imp 11363 11
imp 11364 11
= 71 9783
imp 11366 11
imp 9781 11367
imp 11368 11
imp 11369 11
all 11370
imp 11371 11
imp 11372 11
all 11373
imp 11374 11
imp 11375 11
all 11376
imp 11377 11
imp 11378 11
all 11379
imp 11380 11
imp 11381 11
* 116 4895
+ 11383 11048
+ 11384 10672
* 16 3116
+ 11386 11051
+ 10675 135
+ 11387 11388
+ 11385 11389
+ 11390 1
* 119 4895
+ 11392 11040
+ 11393 10662
* 19 3116
+ 11395 11043
+ 10665 151
+ 11396 11397
+ 11394 11398
+ 11399 18
= 11391 11400
* 126 4895
+ 11402 11067
+ 10645 11403
+ 11404 10672
+ 10647 166
* 22 3116
+ 11407 11071
+ 11406 11408
+ 11409 11388
+ 11405 11410
+ 11411 1
* 123 4895
+ 11413 11057
+ 10653 11414
+ 11415 10662
+ 10655 184
* 24 3116
+ 11418 11061
+ 11417 11419
+ 11420 11397
+ 11416 11421
+ 11422 1
= 11412 11423
imp 11424 11
imp 11401 11425
imp 11426 11
imp 11427 11
all 11428
imp 11429 11
imp 11430 11
all 11431
imp 11432 11
imp 11433 11
all 11434
imp 11435 11
imp 11436 11
all 11437
imp 11438 11
imp 11439 11
all 11440
imp 11441 11
imp 11442 11
all 11443
imp 11444 11
imp 11445 11
all 11446
imp 11447 11
imp 11448 11
all 11449
imp 11450 11
* 3116 3116
+ 11452 11105
+ 11453 10715
+ 11454 19
* 2569 3116
* 3116 2569
+ 11456 11457
+ 11458 10710
+ 11459 16
= 11455 11460
* 3116 631
+ 11462 11115
* 631 3116
+ 11464 11117
+ 11463 11465
+ 11466 10715
+ 11467 24
* 3116 614
+ 11110 11469
* 614 3116
+ 11471 11109
+ 11470 11472
+ 11473 10710
+ 11474 22
= 11468 11475
imp 11476 11
imp 11461 11477
imp 11478 11
+ 11387 10676
+ 11480 311
+ 11396 10666
+ 11482 313
= 11481 11483
+ 10648 11408
+ 11485 10676
+ 11486 316
+ 10656 11419
+ 11488 10666
+ 11489 318
= 11487 11490
imp 11491 11
imp 11484 11492
imp 11493 11
imp 11494 11
imp 11479 11495
imp 11496 11
imp 11497 11
all 11498
imp 11499 11
imp 11500 11
all 11501
imp 11502 11
imp 11503 11
all 11504
imp 11505 11
imp 11506 11
all 11507
imp 11508 11
* 70 4109
* 4109 70
+ 11510 11511
+ 9883 11512
+ 11513 19
+ 9083 351
+ 9888 11515
+ 11516 16
= 11514 11517
* 641 70
+ 9892 11519
* 70 641
+ 9894 11521
+ 11520 11522
+ 11523 11512
+ 11524 24
* 651 70
+ 9503 11526
* 70 651
+ 11528 9502
+ 11527 11529
+ 11530 11515
+ 11531 22
= 11525 11532
imp 11533 11
imp 11518 11534
imp 11535 11
+ 9014 382
+ 9821 11537
+ 11538 385
+ 9004 391
+ 9829 11540
+ 11541 394
= 11539 11542
+ 8986 398
+ 11544 9839
+ 11545 11537
+ 11546 405
+ 8994 408
+ 11548 9849
+ 11549 11540
+ 11550 415
= 11547 11551
imp 11552 11
imp 11543 11553
imp 11554 11
imp 11555 11
imp 11536 11556
imp 11557 11
imp 11558 11
all 11559
imp 11560 11
imp 11561 11
all 11562
imp 11563 11
imp 11564 11
all 11565
imp 11566 11
imp 11567 11
all 11568
imp 11569 11
imp 11570 575
imp 11571 11
imp 11572 11
imp 11509 11573
imp 11574 11
imp 11575 11
imp 271 11576
imp 11577 11
imp 11578 11
imp 11451 11579
imp 11580 11
imp 11581 11
imp 115 11582
imp 11583 11
imp 11584 11
imp 11382 11585
imp 11586 11
imp 11587 11
imp 11365 11588
imp 11589 11
imp 11590 11
imp 15 11591
imp 11592 11
+ 11206 621
+ 613 11594
v n73
+ 11596 635
+ 630 11597
= 11595 11598
+ 10458 646
+ 640 11600
+ 10874 655
+ 650 11602
= 11601 11603
imp 11604 11
imp 11599 11605
imp 11606 11
+ 11206 669
+ 668 11608
+ 11596 679
+ 678 11610
= 11609 11611
+ 10458 686
+ 684 11613
+ 10874 692
+ 690 11615
= 11614 11616
imp 11617 11
imp 11612 11618
imp 11619 11
+ 11206 706
+ 705 11621
+ 11596 716
+ 715 11623
= 11622 11624
+ 10458 723
+ 721 11626
+ 10874 729
+ 727 11628
= 11627 11629
imp 11630 11
imp 11625 11631
imp 11632 11
imp 11633 1260
imp 11634 11
imp 11635 11
imp 11620 11636
imp 11637 11
imp 11638 11
imp 11607 11639
imp 11640 11
imp 11641 11
all 11642
imp 11643 11
imp 11644 11
all 11645
imp 11646 11
imp 11647 11
all 11648
imp 11649 11
imp 11650 11
all 11651
imp 11652 11
imp 11653 11
all 11654
imp 11655 11
imp 11656 11
all 11657
imp 11658 11
imp 11659 11
all 11660
imp 11661 11
imp 11662 11
all 11663
imp 11664 11
imp 11665 11
all 11666
imp 11667 11
imp 11668 11
all 11669
imp 11670 11
imp 11671 11
all 11672
imp 11673 11
imp 11674 11
all 11675
imp 11676 11
imp 11677 11
all 11678
imp 11679 11
imp 11680 11
all 11681
imp 11682 11
imp 11683 11
all 11684
imp 11685 11
imp 11686 11
all 11687
imp 11688 11
imp 11689 11
all 11690
imp 11691 11
imp 11692 11
all 11693
imp 11694 11
imp 11695 11
all 11696
imp 11697 11
imp 11698 11
all 11699
imp 11700 11
imp 11701 11
all 11702
imp 11703 11
imp 11704 11
all 11705
imp 11706 11
imp 11707 11
all 11708
imp 11709 11
imp 11710 11
all 11711
imp 11712 11
imp 11593 11713
all 11714
all 11715
all 11716
all 11717
all 11718
all 11719
all 11720
all 11721
all 11722
all 11723
all 11724
all 11725
all 11726
all 11727
all 11728
all 11729
all 11730
all 11731
all 11732
all 11733
+ 27 3116
+ 36 3655
= 11735 11736
+ 41 631
+ 45 2569
= 11738 11739
imp 11740 11
imp 11737 11741
imp 11742 11
imp 11743 11
all 11744
imp 11745 11
imp 11746 11
all 11747
imp 11748 11
imp 11749 11
all 11750
imp 11751 11
imp 11752 11
all 11753
imp 11754 11
imp 11755 11
imp 10200 75
imp 11757 11
imp 11758 11
all 11759
imp 11760 11
imp 11761 11
all 11762
imp 11763 11
imp 11764 11
all 11765
imp 11766 11
imp 11767 11
all 11768
imp 11769 11
imp 11770 11
* 116 5315
+ 11772 11392
+ 11773 11068
* 16 3655
+ 11775 11395
+ 11776 136
+ 11774 11777
+ 11778 1
* 119 5315
+ 11780 11383
+ 11781 11058
* 19 3655
+ 11783 11386
+ 11784 152
+ 11782 11785
+ 11786 18
= 11779 11787
* 126 5315
+ 11789 11413
+ 11041 11790
+ 11791 11068
* 22 3655
+ 11793 11418
+ 167 11794
+ 11795 136
+ 11792 11796
+ 11797 1
* 123 5315
+ 11799 11402
+ 11049 11800
+ 11801 11058
* 24 3655
+ 11803 11407
+ 185 11804
+ 11805 152
+ 11802 11806
+ 11807 1
= 11798 11808
imp 11809 11
imp 11788 11810
imp 11811 11
imp 11812 11
all 11813
imp 11814 11
imp 11815 11
all 11816
imp 11817 11
imp 11818 11
all 11819
imp 11820 11
imp 11821 11
all 11822
imp 11823 11
imp 11824 11
all 11825
imp 11826 11
imp 11827 11
all 11828
imp 11829 11
imp 11830 11
all 11831
imp 11832 11
imp 11833 11
all 11834
imp 11835 11
* 3655 3655
+ 11837 11452
+ 11838 11111
+ 11839 19
* 3116 3655
* 3655 3116
+ 11841 11842
+ 11843 11106
+ 11844 16
= 11840 11845
* 3655 2569
+ 11847 11462
* 2569 3655
+ 11849 11464
+ 11848 11850
+ 11851 11111
+ 11852 24
* 3655 631
+ 11457 11854
* 631 3655
+ 11856 11456
+ 11855 11857
+ 11858 11106
+ 11859 22
= 11853 11860
imp 11861 11
imp 11846 11862
imp 11863 11
+ 11776 11072
+ 11865 311
+ 11784 11062
+ 11867 313
= 11866 11868
+ 11044 11794
+ 11870 11072
+ 11871 316
+ 11052 11804
+ 11873 11062
+ 11874 318
= 11872 11875
imp 11876 11
imp 11869 11877
imp 11878 11
imp 11879 11
imp 11864 11880
imp 11881 11
imp 11882 11
all 11883
imp 11884 11
imp 11885 11
all 11886
imp 11887 11
imp 11888 11
all 11889
imp 11890 11
imp 11891 11
all 11892
imp 11893 11
+ 10300 344
+ 11895 19
+ 10305 352
+ 11897 16
= 11896 11898
* 614 72
+ 11900 11526
* 72 614
+ 11902 11528
+ 11901 11903
+ 11904 344
+ 11905 24
* 651 72
* 614 70
+ 11907 11908
* 70 614
* 72 651
+ 11910 11911
+ 11909 11912
+ 11913 352
+ 11914 22
= 11906 11915
imp 11916 11
imp 11899 11917
imp 11918 11
+ 10238 383
+ 11920 385
+ 10246 392
+ 11922 394
= 11921 11923
+ 399 10256
+ 11925 383
+ 11926 405
+ 409 10266
+ 11928 392
+ 11929 415
= 11927 11930
imp 11931 11
imp 11924 11932
imp 11933 11
imp 11934 11
imp 11919 11935
imp 11936 11
imp 11937 11
all 11938
imp 11939 11
imp 11940 11
all 11941
imp 11942 11
imp 11943 11
all 11944
imp 11945 11
imp 11946 11
all 11947
imp 11948 11
imp 11949 575
imp 11950 11
imp 11951 11
imp 11894 11952
imp 11953 11
imp 11954 11
imp 271 11955
imp 11956 11
imp 11957 11
imp 11836 11958
imp 11959 11
imp 11960 11
imp 115 11961
imp 11962 11
imp 11963 11
imp 11771 11964
imp 11965 11
imp 11966 11
imp 11756 11967
imp 11968 11
imp 11969 11
imp 15 11970
imp 11971 11
+ 11596 621
+ 613 11973
v n74
+ 11975 635
+ 630 11976
= 11974 11977
+ 10874 646
+ 640 11979
+ 11206 655
+ 650 11981
= 11980 11982
imp 11983 11
imp 11978 11984
imp 11985 11
+ 11596 669
+ 668 11987
+ 11975 679
+ 678 11989
= 11988 11990
+ 10874 686
+ 684 11992
+ 11206 692
+ 690 11994
= 11993 11995
imp 11996 11
imp 11991 11997
imp 11998 11
+ 11596 706
+ 705 12000
+ 11975 716
+ 715 12002
= 12001 12003
+ 10874 723
+ 721 12005
+ 11206 729
+ 727 12007
= 12006 12008
imp 12009 11
imp 12004 12010
imp 12011 11
imp 12012 1260
imp 12013 11
imp 12014 11
imp 11999 12015
imp 12016 11
imp 12017 11
imp 11986 12018
imp 12019 11
imp 12020 11
all 12021
imp 12022 11
imp 12023 11
all 12024
imp 12025 11
imp 12026 11
all 12027
imp 12028 11
imp 12029 11
all 12030
imp 12031 11
imp 12032 11
all 12033
imp 12034 11
imp 12035 11
all 12036
imp 12037 11
imp 12038 11
all 12039
imp 12040 11
imp 12041 11
all 12042
imp 12043 11
imp 12044 11
all 12045
imp 12046 11
imp 12047 11
all 12048
imp 12049 11
imp 12050 11
all 12051
imp 12052 11
imp 12053 11
all 12054
imp 12055 11
imp 12056 11
all 12057
imp 12058 11
imp 12059 11
all 12060
imp 12061 11
imp 12062 11
all 12063
imp 12064 11
imp 12065 11
all 12066
imp 12067 11
imp 12068 11
all 12069
imp 12070 11
imp 12071 11
all 12072
imp 12073 11
imp 12074 11
all 12075
imp 12076 11
imp 12077 11
all 12078
imp 12079 11
imp 12080 11
all 12081
imp 12082 11
imp 12083 11
all 12084
imp 12085 11
imp 12086 11
all 12087
imp 12088 11
imp 12089 11
all 12090
imp 12091 11
imp 11972 12092
all 12093
all 12094
all 12095
all 12096
all 12097
all 12098
all 12099
all 12100
all 12101
all 12102
all 12103
all 12104
all 12105
all 12106
all 12107
all 12108
all 12109
all 12110
all 12111
all 12112
all 12113
+ 27 3655
+ 36 4070
= 12115 12116
+ 41 2569
+ 45 3116
= 12118 12119
imp 12120 11
imp 12117 12121
imp 12122 11
imp 12123 11
all 12124
imp 12125 11
imp 12126 11
all 12127
imp 12128 11
imp 12129 11
all 12130
imp 12131 11
imp 12132 11
all 12133
imp 12134 11
imp 12135 11
= 66 10608
imp 12137 75
imp 12138 11
imp 12139 11
all 12140
imp 12141 11
imp 12142 11
all 12143
imp 12144 11
imp 12145 11
all 12146
imp 12147 11
imp 12148 11
all 12149
imp 12150 11
imp 12151 11
* 116 5744
+ 12153 11780
+ 12154 11414
* 16 4070
+ 12156 132
+ 12157 136
+ 12155 12158
+ 12159 1
* 119 5744
+ 12161 11772
+ 12162 11403
* 19 4070
+ 12164 148
+ 12165 152
+ 12163 12166
+ 12167 18
= 12160 12168
* 126 5744
+ 12170 11799
+ 11384 12171
+ 12172 11414
* 22 4070
+ 12174 169
+ 167 12175
+ 12176 136
+ 12173 12177
+ 12178 1
* 123 5744
+ 12180 11789
+ 11393 12181
+ 12182 11403
* 24 4070
+ 12184 187
+ 185 12185
+ 12186 152
+ 12183 12187
+ 12188 1
= 12179 12189
imp 12190 11
imp 12169 12191
imp 12192 11
imp 12193 11
all 12194
imp 12195 11
imp 12196 11
all 12197
imp 12198 11
imp 12199 11
all 12200
imp 12201 11
imp 12202 11
all 12203
imp 12204 11
imp 12205 11
all 12206
imp 12207 11
imp 12208 11
all 12209
imp 12210 11
imp 12211 11
all 12212
imp 12213 11
imp 12214 11
all 12215
imp 12216 11
* 4070 4070
+ 12218 11837
+ 12219 11458
+ 12220 19
* 3655 4070
* 4070 3655
+ 12222 12223
+ 12224 11453
+ 12225 16
= 12221 12226
* 4070 3116
+ 12228 11847
* 3116 4070
+ 12230 11849
+ 12229 12231
+ 12232 11458
+ 12233 24
* 4070 2569
+ 11842 12235
* 2569 4070
+ 12237 11841
+ 12236 12238
+ 12239 11453
+ 12240 22
= 12234 12241
imp 12242 11
imp 12227 12243
imp 12244 11
+ 12156 11783
+ 12246 11419
+ 12247 311
+ 12164 11775
+ 12249 11408
+ 12250 313
= 12248 12251
+ 12174 11803
+ 11387 12253
+ 12254 11419
+ 12255 316
+ 12184 11793
+ 11396 12257
+ 12258 11408
+ 12259 318
= 12256 12260
imp 12261 11
imp 12252 12262
imp 12263 11
imp 12264 11
imp 12245 12265
imp 12266 11
imp 12267 11
all 12268
imp 12269 11
imp 12270 11
all 12271
imp 12272 11
imp 12273 11
all 12274
imp 12275 11
imp 12276 11
all 12277
imp 12278 11
+ 10709 340
+ 12280 344
+ 12281 19
* 65 631
* 631 65
+ 12283 12284
+ 12285 352
+ 12286 16
= 12282 12287
* 631 72
+ 12289 357
* 72 631
+ 12291 360
+ 12290 12292
+ 12293 344
+ 12294 24
* 631 70
+ 365 12296
* 70 631
+ 12298 369
+ 12297 12299
+ 12300 352
+ 12301 22
= 12295 12302
imp 12303 11
imp 12288 12304
imp 12305 11
+ 10647 379
+ 12307 383
+ 12308 385
+ 10655 388
+ 12310 392
+ 12311 394
= 12309 12312
+ 10665 401
+ 399 12314
+ 12315 383
+ 12316 405
+ 10675 411
+ 409 12318
+ 12319 392
+ 12320 415
= 12317 12321
imp 12322 11
imp 12313 12323
imp 12324 11
imp 12325 11
imp 12306 12326
imp 12327 11
imp 12328 11
all 12329
imp 12330 11
imp 12331 11
all 12332
imp 12333 11
imp 12334 11
all 12335
imp 12336 11
imp 12337 11
all 12338
imp 12339 11
imp 12340 575
imp 12341 11
imp 12342 11
imp 12279 12343
imp 12344 11
imp 12345 11
imp 271 12346
imp 12347 11
imp 12348 11
imp 12217 12349
imp 12350 11
imp 12351 11
imp 115 12352
imp 12353 11
imp 12354 11
imp 12152 12355
imp 12356 11
imp 12357 11
imp 12136 12358
imp 12359 11
imp 12360 11
imp 15 12361
imp 12362 11
+ 11975 621
+ 613 12364
v n75
+ 12366 635
+ 630 12367
= 12365 12368
+ 11206 646
+ 640 12370
+ 11596 655
+ 650 12372
= 12371 12373
imp 12374 11
imp 12369 12375
imp 12376 11
+ 11975 669
+ 668 12378
+ 12366 679
+ 678 12380
= 12379 12381
+ 11206 686
+ 684 12383
+ 11596 692
+ 690 12385
= 12384 12386
imp 12387 11
imp 12382 12388
imp 12389 11
+ 11975 706
+ 705 12391
+ 12366 716
+ 715 12393
= 12392 12394
+ 11206 723
+ 721 12396
+ 11596 729
+ 727 12398
= 12397 12399
imp 12400 11
imp 12395 12401
imp 12402 11
imp 12403 1260
imp 12404 11
imp 12405 11
imp 12390 12406
imp 12407 11
imp 12408 11
imp 12377 12409
imp 12410 11
imp 12411 11
all 12412
imp 12413 11
imp 12414 11
all 12415
imp 12416 11
imp 12417 11
all 12418
imp 12419 11
imp 12420 11
all 12421
imp 12422 11
imp 12423 11
all 12424
imp 12425 11
imp 12426 11
all 12427
imp 12428 11
imp 12429 11
all 12430
imp 12431 11
imp 12432 11
all 12433
imp 12434 11
imp 12435 11
all 12436
imp 12437 11
imp 12438 11
all 12439
imp 12440 11
imp 12441 11
all 12442
imp 12443 11
imp 12444 11
all 12445
imp 12446 11
imp 12447 11
all 12448
imp 12449 11
imp 12450 11
all 12451
imp 12452 11
imp 12453 11
all 12454
imp 12455 11
imp 12456 11
all 12457
imp 12458 11
imp 12459 11
all 12460
imp 12461 11
imp 12462 11
all 12463
imp 12464 11
imp 12465 11
all 12466
imp 12467 11
imp 12468 11
all 12469
imp 12470 11
imp 12471 11
all 12472
imp 12473 11
imp 12474 11
all 12475
imp 12476 11
imp 12477 11
all 12478
imp 12479 11
imp 12480 11
all 12481
imp 12482 11
imp 12363 12483
all 12484
all 12485
all 12486
all 12487
all 12488
all 12489
all 12490
all 12491
all 12492
all 12493
all 12494
all 12495
all 12496
all 12497
all 12498
all 12499
all 12500
all 12501
all 12502
all 12503
all 12504
all 12505
+ 27 4070
+ 36 4473
= 12507 12508
+ 41 3116
+ 45 3655
= 12510 12511
imp 12512 11
imp 12509 12513
imp 12514 11
imp 12515 11
all 12516
imp 12517 11
imp 12518 11
all 12519
imp 12520 11
imp 12521 11
all 12522
imp 12523 11
imp 12524 11
all 12525
imp 12526 11
imp 12527 11
* 116 6139
+ 12529 12161
+ 12530 11800
+ 12531 137
+ 12532 1
* 119 6139
+ 12534 12153
+ 12535 11790
+ 12536 153
+ 12537 18
= 12533 12538
* 126 6139
+ 12540 12180
+ 11773 12541
+ 12542 11800
+ 12543 172
+ 12544 1
* 123 6139
+ 12546 12170
+ 11781 12547
+ 12548 11790
+ 12549 190
+ 12550 1
= 12545 12551
imp 12552 11
imp 12539 12553
imp 12554 11
imp 12555 11
all 12556
imp 12557 11
imp 12558 11
all 12559
imp 12560 11
imp 12561 11
all 12562
imp 12563 11
imp 12564 11
all 12565
imp 12566 11
imp 12567 11
all 12568
imp 12569 11
imp 12570 11
all 12571
imp 12572 11
imp 12573 11
all 12574
imp 12575 11
imp 12576 11
all 12577
imp 12578 11
* 4473 4473
+ 12580 12218
+ 12581 11843
+ 12582 19
* 4070 4473
* 4473 4070
+ 12584 12585
+ 12586 11838
+ 12587 16
= 12583 12588
* 4473 3655
+ 12590 12228
* 3655 4473
+ 12592 12230
+ 12591 12593
+ 12594 11843
+ 12595 24
* 4473 3116
+ 12223 12597
* 3116 4473
+ 12599 12222
+ 12598 12600
+ 12601 11838
+ 12602 22
= 12596 12603
imp 12604 11
imp 12589 12605
imp 12606 11
* 16 4473
+ 12608 12164
+ 12609 11804
+ 12610 311
* 19 4473
+ 12612 12156
+ 12613 11794
+ 12614 313
= 12611 12615
* 22 4473
+ 12617 12184
+ 11776 12618
+ 12619 11804
+ 12620 316
* 24 4473
+ 12622 12174
+ 11784 12623
+ 12624 11794
+ 12625 318
= 12621 12626
imp 12627 11
imp 12616 12628
imp 12629 11
imp 12630 11
imp 12607 12631
imp 12632 11
imp 12633 11
all 12634
imp 12635 11
imp 12636 11
all 12637
imp 12638 11
imp 12639 11
all 12640
imp 12641 11
imp 12642 11
all 12643
imp 12644 11
imp 12645 578
imp 12646 11
imp 12647 11
imp 271 12648
imp 12649 11
imp 12650 11
imp 12579 12651
imp 12652 11
imp 12653 11
imp 115 12654
imp 12655 11
imp 12656 11
imp 90 12657
imp 12658 11
imp 12659 11
imp 12528 12660
imp 12661 11
imp 12662 11
imp 15 12663
imp 12664 11
+ 12366 621
+ 613 12666
v n76
+ 12668 635
+ 630 12669
= 12667 12670
+ 11596 646
+ 640 12672
+ 11975 655
+ 650 12674
= 12673 12675
imp 12676 11
imp 12671 12677
imp 12678 11
+ 12366 669
+ 668 12680
+ 12668 679
+ 678 12682
= 12681 12683
+ 11596 686
+ 684 12685
+ 11975 692
+ 690 12687
= 12686 12688
imp 12689 11
imp 12684 12690
imp 12691 11
+ 12366 706
+ 705 12693
+ 12668 716
+ 715 12695
= 12694 12696
+ 11596 723
+ 721 12698
+ 11975 729
+ 727 12700
= 12699 12701
imp 12702 11
imp 12697 12703
imp 12704 11
imp 12705 1260
imp 12706 11
imp 12707 11
imp 12692 12708
imp 12709 11
imp 12710 11
imp 12679 12711
imp 12712 11
imp 12713 11
all 12714
imp 12715 11
imp 12716 11
all 12717
imp 12718 11
imp 12719 11
all 12720
imp 12721 11
imp 12722 11
all 12723
imp 12724 11
imp 12725 11
all 12726
imp 12727 11
imp 12728 11
all 12729
imp 12730 11
imp 12731 11
all 12732
imp 12733 11
imp 12734 11
all 12735
imp 12736 11
imp 12737 11
all 12738
imp 12739 11
imp 12740 11
all 12741
imp 12742 11
imp 12743 11
all 12744
imp 12745 11
imp 12746 11
all 12747
imp 12748 11
imp 12749 11
all 12750
imp 12751 11
imp 12752 11
all 12753
imp 12754 11
imp 12755 11
all 12756
imp 12757 11
imp 12758 11
all 12759
imp 12760 11
imp 12761 11
all 12762
imp 12763 11
imp 12764 11
all 12765
imp 12766 11
imp 12767 11
all 12768
imp 12769 11
imp 12770 11
all 12771
imp 12772 11
imp 12773 11
all 12774
imp 12775 11
imp 12776 11
all 12777
imp 12778 11
imp 12779 11
all 12780
imp 12781 11
imp 12782 11
all 12783
imp 12784 11
imp 12665 12785
all 12786
all 12787
all 12788
all 12789
all 12790
all 12791
all 12792
all 12793
all 12794
all 12795
all 12796
all 12797
all 12798
all 12799
all 12800
all 12801
all 12802
all 12803
all 12804
all 12805
all 12806
all 12807
all 12808
+ 27 4473
+ 36 4895
= 12810 12811
+ 45 4070
= 43 12813
imp 12814 11
imp 12812 12815
imp 12816 11
imp 12817 11
all 12818
imp 12819 11
imp 12820 11
all 12821
imp 12822 11
imp 12823 11
all 12824
imp 12825 11
imp 12826 11
all 12827
imp 12828 11
imp 12829 11
* 116 6575
+ 12831 12534
+ 12180 128
+ 12832 12833
+ 12834 137
+ 12835 1
* 119 6575
+ 12837 12529
+ 12170 144
+ 12838 12839
+ 12840 153
+ 12841 18
= 12836 12842
+ 12153 158
* 126 6575
+ 12845 12546
+ 12844 12846
+ 12847 12833
+ 12848 172
+ 12849 1
+ 12161 176
* 123 6575
+ 12852 12540
+ 12851 12853
+ 12854 12839
+ 12855 190
+ 12856 1
= 12850 12857
imp 12858 11
imp 12843 12859
imp 12860 11
imp 12861 11
all 12862
imp 12863 11
imp 12864 11
all 12865
imp 12866 11
imp 12867 11
all 12868
imp 12869 11
imp 12870 11
all 12871
imp 12872 11
imp 12873 11
all 12874
imp 12875 11
imp 12876 11
all 12877
imp 12878 11
imp 12879 11
all 12880
imp 12881 11
imp 12882 11
all 12883
imp 12884 11
* 4895 4895
+ 12886 12580
* 42 4070
* 4070 42
+ 12888 12889
+ 12887 12890
+ 12891 19
* 4473 4895
* 4895 4473
+ 12893 12894
+ 12218 284
+ 12895 12896
+ 12897 16
= 12892 12898
* 4895 4070
* 4473 42
+ 12900 12901
* 4070 4895
* 42 4473
+ 12903 12904
+ 12902 12905
+ 12906 12890
+ 12907 24
* 4895 42
+ 12585 12909
* 42 4895
+ 12911 12584
+ 12910 12912
+ 12913 12896
+ 12914 22
= 12908 12915
imp 12916 11
imp 12899 12917
imp 12918 11
* 16 4895
+ 12920 12612
+ 12184 135
+ 12921 12922
+ 12923 311
* 19 4895
+ 12925 12608
+ 12174 151
+ 12926 12927
+ 12928 313
= 12924 12929
+ 12156 166
* 22 4895
+ 12932 12622
+ 12931 12933
+ 12934 12922
+ 12935 316
+ 12164 184
* 24 4895
+ 12938 12617
+ 12937 12939
+ 12940 12927
+ 12941 318
= 12936 12942
imp 12943 11
imp 12930 12944
imp 12945 11
imp 12946 11
imp 12919 12947
imp 12948 11
imp 12949 11
all 12950
imp 12951 11
imp 12952 11
all 12953
imp 12954 11
imp 12955 11
all 12956
imp 12957 11
imp 12958 11
all 12959
imp 12960 11
imp 12961 578
imp 12962 11
imp 12963 11
imp 271 12964
imp 12965 11
imp 12966 11
imp 12885 12967
imp 12968 11
imp 12969 11
imp 115 12970
imp 12971 11
imp 12972 11
imp 90 12973
imp 12974 11
imp 12975 11
imp 12830 12976
imp 12977 11
imp 12978 11
imp 15 12979
imp 12980 11
+ 12668 621
+ 613 12982
v n77
+ 12984 635
+ 630 12985
= 12983 12986
+ 12366 655
+ 650 12988
= 648 12989
imp 12990 11
imp 12987 12991
imp 12992 11
+ 12668 669
+ 668 12994
+ 12984 679
+ 678 12996
= 12995 12997
+ 12366 692
+ 690 12999
= 688 13000
imp 13001 11
imp 12998 13002
imp 13003 11
+ 12668 706
+ 705 13005
+ 12984 716
+ 715 13007
= 13006 13008
+ 12366 729
+ 727 13010
= 725 13011
imp 13012 11
imp 13009 13013
imp 13014 11
imp 13015 1260
imp 13016 11
imp 13017 11
imp 13004 13018
imp 13019 11
imp 13020 11
imp 12993 13021
imp 13022 11
imp 13023 11
all 13024
imp 13025 11
imp 13026 11
all 13027
imp 13028 11
imp 13029 11
all 13030
imp 13031 11
imp 13032 11
all 13033
imp 13034 11
imp 13035 11
all 13036
imp 13037 11
imp 13038 11
all 13039
imp 13040 11
imp 13041 11
all 13042
imp 13043 11
imp 13044 11
all 13045
imp 13046 11
imp 13047 11
all 13048
imp 13049 11
imp 13050 11
all 13051
imp 13052 11
imp 13053 11
all 13054
imp 13055 11
imp 13056 11
all 13057
imp 13058 11
imp 13059 11
all 13060
imp 13061 11
imp 13062 11
all 13063
imp 13064 11
imp 13065 11
all 13066
imp 13067 11
imp 13068 11
all 13069
imp 13070 11
imp 13071 11
all 13072
imp 13073 11
imp 13074 11
all 13075
imp 13076 11
imp 13077 11
all 13078
imp 13079 11
imp 13080 11
all 13081
imp 13082 11
imp 13083 11
all 13084
imp 13085 11
imp 13086 11
all 13087
imp 13088 11
imp 13089 11
all 13090
imp 13091 11
imp 13092 11
all 13093
imp 13094 11
imp 12981 13095
all 13096
all 13097
all 13098
all 13099
all 13100
all 13101
all 13102
all 13103
all 13104
all 13105
all 13106
all 13107
all 13108
all 13109
all 13110
all 13111
all 13112
all 13113
all 13114
all 13115
all 13116
all 13117
all 13118
all 13119
+ 27 4895
+ 36 5315
= 13121 13122
imp 13123 49
imp 13124 11
imp 13125 11
all 13126
imp 13127 11
imp 13128 11
all 13129
imp 13130 11
imp 13131 11
all 13132
imp 13133 11
imp 13134 11
all 13135
imp 13136 11
imp 13137 11
* 116 7011
+ 13139 12837
+ 13140 129
+ 13141 137
+ 13142 1
* 119 7011
+ 13144 12831
+ 13145 145
+ 13146 153
+ 13147 18
= 13143 13148
* 126 7011
+ 13150 12852
+ 159 13151
+ 13152 129
+ 13153 172
+ 13154 1
* 123 7011
+ 13156 12845
+ 177 13157
+ 13158 145
+ 13159 190
+ 13160 1
= 13155 13161
imp 13162 11
imp 13149 13163
imp 13164 11
imp 13165 11
all 13166
imp 13167 11
imp 13168 11
all 13169
imp 13170 11
imp 13171 11
all 13172
imp 13173 11
imp 13174 11
all 13175
imp 13176 11
imp 13177 11
all 13178
imp 13179 11
imp 13180 11
all 13181
imp 13182 11
imp 13183 11
all 13184
imp 13185 11
imp 13186 11
all 13187
imp 13188 11
* 5315 5315
+ 13190 12886
+ 13191 277
+ 13192 19
* 4895 5315
* 5315 4895
+ 13194 13195
+ 13196 285
+ 13197 16
= 13193 13198
* 5315 46
+ 13200 12909
* 46 5315
+ 13202 12911
+ 13201 13203
+ 13204 277
+ 13205 24
* 4895 46
* 5315 42
+ 13207 13208
* 42 5315
* 46 4895
+ 13210 13211
+ 13209 13212
+ 13213 285
+ 13214 22
= 13206 13215
imp 13216 11
imp 13199 13217
imp 13218 11
* 16 5315
+ 13220 12925
+ 13221 136
+ 13222 311
* 19 5315
+ 13224 12920
+ 13225 152
+ 13226 313
= 13223 13227
* 22 5315
+ 13229 12938
+ 167 13230
+ 13231 136
+ 13232 316
* 24 5315
+ 13234 12932
+ 185 13235
+ 13236 152
+ 13237 318
= 13233 13238
imp 13239 11
imp 13228 13240
imp 13241 11
imp 13242 11
imp 13219 13243
imp 13244 11
imp 13245 11
all 13246
imp 13247 11
imp 13248 11
all 13249
imp 13250 11
imp 13251 11
all 13252
imp 13253 11
imp 13254 11
all 13255
imp 13256 11
imp 13257 578
imp 13258 11
imp 13259 11
imp 271 13260
imp 13261 11
imp 13262 11
imp 13189 13263
imp 13264 11
imp 13265 11
imp 115 13266
imp 13267 11
imp 13268 11
imp 90 13269
imp 13270 11
imp 13271 11
imp 13138 13272
imp 13273 11
imp 13274 11
imp 15 13275
imp 13276 11
+ 12984 621
+ 613 13278
v n78
+ 13280 635
+ 630 13281
= 13279 13282
imp 13283 659
imp 13284 11
+ 12984 669
+ 668 13286
+ 13280 679
+ 678 13288
= 13287 13289
imp 13290 696
imp 13291 11
+ 12984 706
+ 705 13293
+ 13280 716
+ 715 13295
= 13294 13296
imp 13297 733
imp 13298 11
imp 13299 1260
imp 13300 11
imp 13301 11
imp 13292 13302
imp 13303 11
imp 13304 11
imp 13285 13305
imp 13306 11
imp 13307 11
all 13308
imp 13309 11
imp 13310 11
all 13311
imp 13312 11
imp 13313 11
all 13314
imp 13315 11
imp 13316 11
all 13317
imp 13318 11
imp 13319 11
all 13320
imp 13321 11
imp 13322 11
all 13323
imp 13324 11
imp 13325 11
all 13326
imp 13327 11
imp 13328 11
all 13329
imp 13330 11
imp 13331 11
all 13332
imp 13333 11
imp 13334 11
all 13335
imp 13336 11
imp 13337 11
all 13338
imp 13339 11
imp 13340 11
all 13341
imp 13342 11
imp 13343 11
all 13344
imp 13345 11
imp 13346 11
all 13347
imp 13348 11
imp 13349 11
all 13350
imp 13351 11
imp 13352 11
all 13353
imp 13354 11
imp 13355 11
all 13356
imp 13357 11
imp 13358 11
all 13359
imp 13360 11
imp 13361 11
all 13362
imp 13363 11
imp 13364 11
all 13365
imp 13366 11
imp 13367 11
all 13368
imp 13369 11
imp 13370 11
all 13371
imp 13372 11
imp 13373 11
all 13374
imp 13375 11
imp 13376 11
all 13377
imp 13378 11
imp 13277 13379
all 13380
all 13381
all 13382
all 13383
all 13384
all 13385
all 13386
all 13387
all 13388
all 13389
all 13390
all 13391
all 13392
all 13393
all 13394
all 13395
all 13396
all 13397
all 13398
all 13399
all 13400
all 13401
all 13402
all 13403
all 13404
+ 36 5744
= 29 13406
imp 13407 49
imp 13408 11
imp 13409 11
all 13410
imp 13411 11
imp 13412 11
all 13413
imp 13414 11
imp 13415 11
all 13416
imp 13417 11
imp 13418 11
all 13419
imp 13420 11
imp 13421 11
* 116 7447
+ 13423 121
+ 13424 129
+ 13425 137
+ 13426 1
* 119 7447
+ 13428 141
+ 13429 145
+ 13430 153
+ 13431 18
= 13427 13432
* 126 7447
+ 13434 161
+ 159 13435
+ 13436 129
+ 13437 172
+ 13438 1
* 123 7447
+ 13440 179
+ 177 13441
+ 13442 145
+ 13443 190
+ 13444 1
= 13439 13445
imp 13446 11
imp 13433 13447
imp 13448 11
imp 13449 11
all 13450
imp 13451 11
imp 13452 11
all 13453
imp 13454 11
imp 13455 11
all 13456
imp 13457 11
imp 13458 11
all 13459
imp 13460 11
imp 13461 11
all 13462
imp 13463 11
imp 13464 11
all 13465
imp 13466 11
imp 13467 11
all 13468
imp 13469 11
imp 13470 11
all 13471
imp 13472 11
* 5744 5744
+ 13474 273
+ 13475 277
+ 13476 19
* 28 5744
* 5744 28
+ 13478 13479
+ 13480 285
+ 13481 16
= 13477 13482
* 5744 46
+ 13484 290
* 46 5744
+ 13486 293
+ 13485 13487
+ 13488 277
+ 13489 24
* 5744 42
+ 298 13491
* 42 5744
+ 13493 302
+ 13492 13494
+ 13495 285
+ 13496 22
= 13490 13497
imp 13498 11
imp 13483 13499
imp 13500 11
* 16 5744
+ 13502 132
+ 13503 136
+ 13504 311
* 19 5744
+ 13506 148
+ 13507 152
+ 13508 313
= 13505 13509
* 22 5744
+ 13511 169
+ 167 13512
+ 13513 136
+ 13514 316
* 24 5744
+ 13516 187
+ 185 13517
+ 13518 152
+ 13519 318
= 13515 13520
imp 13521 11
imp 13510 13522
imp 13523 11
imp 13524 11
imp 13501 13525
imp 13526 11
imp 13527 11
all 13528
imp 13529 11
imp 13530 11
all 13531
imp 13532 11
imp 13533 11
all 13534
imp 13535 11
imp 13536 11
all 13537
imp 13538 11
imp 13539 578
imp 13540 11
imp 13541 11
imp 271 13542
imp 13543 11
imp 13544 11
imp 13473 13545
imp 13546 11
imp 13547 11
imp 115 13548
imp 13549 11
imp 13550 11
imp 90 13551
imp 13552 11
imp 13553 11
imp 13422 13554
imp 13555 11
imp 13556 11
imp 15 13557
imp 13558 11
v n79
+ 13560 635
+ 630 13561
= 623 13562
imp 13563 659
imp 13564 11
+ 13560 679
+ 678 13566
= 671 13567
imp 13568 696
imp 13569 11
+ 13560 716
+ 715 13571
= 708 13572
imp 13573 733
imp 13574 11
imp 13575 1260
imp 13576 11
imp 13577 11
imp 13570 13578
imp 13579 11
imp 13580 11
imp 13565 13581
imp 13582 11
imp 13583 11
all 13584
imp 13585 11
imp 13586 11
all 13587
imp 13588 11
imp 13589 11
all 13590
imp 13591 11
imp 13592 11
all 13593
imp 13594 11
imp 13595 11
all 13596
imp 13597 11
imp 13598 11
all 13599
imp 13600 11
imp 13601 11
all 13602
imp 13603 11
imp 13604 11
all 13605
imp 13606 11
imp 13607 11
all 13608
imp 13609 11
imp 13610 11
all 13611
imp 13612 11
imp 13613 11
all 13614
imp 13615 11
imp 13616 11
all 13617
imp 13618 11
imp 13619 11
all 13620
imp 13621 11
imp 13622 11
all 13623
imp 13624 11
imp 13625 11
all 13626
imp 13627 11
imp 13628 11
all 13629
imp 13630 11
imp 13631 11
all 13632
imp 13633 11
imp 13634 11
all 13635
imp 13636 11
imp 13637 11
all 13638
imp 13639 11
imp 13640 11
all 13641
imp 13642 11
imp 13643 11
all 13644
imp 13645 11
imp 13646 11
all 13647
imp 13648 11
imp 13649 11
all 13650
imp 13651 11
imp 13652 11
all 13653
imp 13654 11
imp 13559 13655
all 13656
all 13657
all 13658
all 13659
all 13660
all 13661
all 13662
all 13663
all 13664
all 13665
all 13666
all 13667
all 13668
all 13669
all 13670
all 13671
all 13672
all 13673
all 13674
all 13675
all 13676
all 13677
all 13678
all 13679
all 13680
all 13681
hyp
mp 1369 13683 13683
spec 1368 42 13684
spec 13682 67 13685
spec 13405 65 13686
spec 13120 72 13687
spec 12809 70 13688
spec 12506 93 13689
spec 12114 91 13690
spec 11734 98 13691
spec 11343 96 13692
spec 11017 0 13693
spec 10601 3 13694
spec 10192 6 13695
spec 9771 8 13696
spec 9404 313 13697
spec 8954 311 13698
spec 8509 318 13699
spec 8053 316 13700
spec 7616 394 13701
spec 7179 385 13702
spec 6742 415 13703
spec 6305 405 13704
spec 5909 116 13705
spec 5479 119 13706
spec 5058 126 13707
spec 4635 123 13708
spec 4232 16 13709
spec 3816 19 13710
spec 3276 22 13711
mp 2431 13712 13683
= 2031 37
imp 13714 11
all 13715
imp 13716 11
imp 13717 2432
imp 13718 11
imp 13719 11
imp 2029 13720
imp 13721 11
imp 13722 11
all 13723
imp 13724 11
imp 13725 11
all 13726
imp 13727 11
imp 13728 11
all 13729
imp 13730 11
imp 13731 11
all 13732
imp 13733 11
imp 13734 11
all 13735
imp 13736 11
imp 13737 11
all 13738
imp 13739 11
imp 13740 11
all 13741
imp 13742 11
imp 13743 11
all 13744
imp 13745 11
imp 13746 11
all 13747
imp 13748 11
imp 13749 11
all 13750
imp 13751 11
imp 13752 11
all 13753
imp 13754 11
imp 13755 11
all 13756
imp 13757 11
imp 13758 11
all 13759
imp 13760 11
imp 13761 11
all 13762
imp 13763 11
imp 13764 11
all 13765
imp 13766 11
imp 13767 11
all 13768
imp 13769 11
imp 13770 11
all 13771
imp 13772 11
imp 13773 11
all 13774
imp 13775 11
imp 13776 11
all 13777
imp 13778 11
imp 13779 11
all 13780
imp 13781 11
imp 13782 11
all 13783
imp 13784 11
imp 13785 11
all 13786
imp 13787 11
imp 13788 11
all 13789
imp 13790 11
imp 13791 11
all 13792
imp 13793 11
imp 13794 11
all 13795
imp 13796 11
imp 13797 11
all 13798
imp 13799 11
imp 13800 11
all 13801
imp 13802 11
imp 13803 11
all 13804
imp 13805 11
imp 13806 11
all 13807
imp 13808 11
= 2031 127
imp 13810 11
all 13811
imp 13812 11
imp 13813 2432
imp 13814 11
imp 13815 11
imp 2029 13816
imp 13817 11
imp 13818 11
all 13819
imp 13820 11
imp 13821 11
all 13822
imp 13823 11
imp 13824 11
all 13825
imp 13826 11
imp 13827 11
all 13828
imp 13829 11
imp 13830 11
all 13831
imp 13832 11
imp 13833 11
all 13834
imp 13835 11
imp 13836 11
all 13837
imp 13838 11
imp 13839 11
all 13840
imp 13841 11
imp 13842 11
all 13843
imp 13844 11
imp 13845 11
all 13846
imp 13847 11
imp 13848 11
all 13849
imp 13850 11
imp 13851 11
all 13852
imp 13853 11
imp 13854 11
all 13855
imp 13856 11
imp 13857 11
all 13858
imp 13859 11
imp 13860 11
all 13861
imp 13862 11
imp 13863 11
all 13864
imp 13865 11
imp 13866 11
all 13867
imp 13868 11
imp 13869 11
all 13870
imp 13871 11
imp 13872 11
all 13873
imp 13874 11
imp 13875 11
all 13876
imp 13877 11
imp 13878 11
all 13879
imp 13880 11
imp 13881 11
all 13882
imp 13883 11
imp 13884 11
all 13885
imp 13886 11
imp 13887 11
all 13888
imp 13889 11
imp 13890 11
all 13891
imp 13892 11
imp 13893 11
all 13894
imp 13895 11
imp 13896 11
all 13897
imp 13898 11
imp 13899 11
all 13900
imp 13901 11
imp 13902 11
all 13903
imp 13904 11
= 2031 124
imp 13906 11
all 13907
imp 13908 11
imp 13909 2432
imp 13910 11
imp 13911 11
imp 2029 13912
imp 13913 11
imp 13914 11
all 13915
imp 13916 11
imp 13917 11
all 13918
imp 13919 11
imp 13920 11
all 13921
imp 13922 11
imp 13923 11
all 13924
imp 13925 11
imp 13926 11
all 13927
imp 13928 11
imp 13929 11
all 13930
imp 13931 11
imp 13932 11
all 13933
imp 13934 11
imp 13935 11
all 13936
imp 13937 11
imp 13938 11
all 13939
imp 13940 11
imp 13941 11
all 13942
imp 13943 11
imp 13944 11
all 13945
imp 13946 11
imp 13947 11
all 13948
imp 13949 11
imp 13950 11
all 13951
imp 13952 11
imp 13953 11
all 13954
imp 13955 11
imp 13956 11
all 13957
imp 13958 11
imp 13959 11
all 13960
imp 13961 11
imp 13962 11
all 13963
imp 13964 11
imp 13965 11
all 13966
imp 13967 11
imp 13968 11
all 13969
imp 13970 11
imp 13971 11
all 13972
imp 13973 11
imp 13974 11
all 13975
imp 13976 11
imp 13977 11
all 13978
imp 13979 11
imp 13980 11
all 13981
imp 13982 11
imp 13983 11
all 13984
imp 13985 11
imp 13986 11
all 13987
imp 13988 11
imp 13989 11
all 13990
imp 13991 11
imp 13992 11
all 13993
imp 13994 11
imp 13995 11
all 13996
imp 13997 11
imp 13998 11
all 13999
imp 14000 11
= 2031 120
imp 14002 11
all 14003
imp 14004 11
imp 14005 2432
imp 14006 11
imp 14007 11
imp 2029 14008
imp 14009 11
imp 14010 11
all 14011
imp 14012 11
imp 14013 11
all 14014
imp 14015 11
imp 14016 11
all 14017
imp 14018 11
imp 14019 11
all 14020
imp 14021 11
imp 14022 11
all 14023
imp 14024 11
imp 14025 11
all 14026
imp 14027 11
imp 14028 11
all 14029
imp 14030 11
imp 14031 11
all 14032
imp 14033 11
imp 14034 11
all 14035
imp 14036 11
imp 14037 11
all 14038
imp 14039 11
imp 14040 11
all 14041
imp 14042 11
imp 14043 11
all 14044
imp 14045 11
imp 14046 11
all 14047
imp 14048 11
imp 14049 11
all 14050
imp 14051 11
imp 14052 11
all 14053
imp 14054 11
imp 14055 11
all 14056
imp 14057 11
imp 14058 11
all 14059
imp 14060 11
imp 14061 11
all 14062
imp 14063 11
imp 14064 11
all 14065
imp 14066 11
imp 14067 11
all 14068
imp 14069 11
imp 14070 11
all 14071
imp 14072 11
imp 14073 11
all 14074
imp 14075 11
imp 14076 11
all 14077
imp 14078 11
imp 14079 11
all 14080
imp 14081 11
imp 14082 11
all 14083
imp 14084 11
imp 14085 11
all 14086
imp 14087 11
imp 14088 11
all 14089
imp 14090 11
imp 14091 11
all 14092
imp 14093 11
imp 14094 11
all 14095
imp 14096 11
= 2031 117
imp 14098 11
all 14099
imp 14100 11
imp 14101 2432
imp 14102 11
imp 14103 11
imp 2029 14104
imp 14105 11
imp 14106 11
all 14107
imp 14108 11
imp 14109 11
all 14110
imp 14111 11
imp 14112 11
all 14113
imp 14114 11
imp 14115 11
all 14116
imp 14117 11
imp 14118 11
all 14119
imp 14120 11
imp 14121 11
all 14122
imp 14123 11
imp 14124 11
all 14125
imp 14126 11
imp 14127 11
all 14128
imp 14129 11
imp 14130 11
all 14131
imp 14132 11
imp 14133 11
all 14134
imp 14135 11
imp 14136 11
all 14137
imp 14138 11
imp 14139 11
all 14140
imp 14141 11
imp 14142 11
all 14143
imp 14144 11
imp 14145 11
all 14146
imp 14147 11
imp 14148 11
all 14149
imp 14150 11
imp 14151 11
all 14152
imp 14153 11
imp 14154 11
all 14155
imp 14156 11
imp 14157 11
all 14158
imp 14159 11
imp 14160 11
all 14161
imp 14162 11
imp 14163 11
all 14164
imp 14165 11
imp 14166 11
all 14167
imp 14168 11
imp 14169 11
all 14170
imp 14171 11
imp 14172 11
all 14173
imp 14174 11
imp 14175 11
all 14176
imp 14177 11
imp 14178 11
all 14179
imp 14180 11
imp 14181 11
all 14182
imp 14183 11
imp 14184 11
all 14185
imp 14186 11
imp 14187 11
all 14188
imp 14189 11
imp 14190 11
all 14191
imp 14192 11
= 2031 906
imp 14194 11
all 14195
imp 14196 11
imp 14197 2432
imp 14198 11
imp 14199 11
imp 2029 14200
imp 14201 11
imp 14202 11
all 14203
imp 14204 11
imp 14205 11
all 14206
imp 14207 11
imp 14208 11
all 14209
imp 14210 11
imp 14211 11
all 14212
imp 14213 11
imp 14214 11
all 14215
imp 14216 11
imp 14217 11
all 14218
imp 14219 11
imp 14220 11
all 14221
imp 14222 11
imp 14223 11
all 14224
imp 14225 11
imp 14226 11
all 14227
imp 14228 11
imp 14229 11
all 14230
imp 14231 11
imp 14232 11
all 14233
imp 14234 11
imp 14235 11
all 14236
imp 14237 11
imp 14238 11
all 14239
imp 14240 11
imp 14241 11
all 14242
imp 14243 11
imp 14244 11
all 14245
imp 14246 11
imp 14247 11
all 14248
imp 14249 11
imp 14250 11
all 14251
imp 14252 11
imp 14253 11
all 14254
imp 14255 11
imp 14256 11
all 14257
imp 14258 11
imp 14259 11
all 14260
imp 14261 11
imp 14262 11
all 14263
imp 14264 11
imp 14265 11
all 14266
imp 14267 11
imp 14268 11
all 14269
imp 14270 11
imp 14271 11
all 14272
imp 14273 11
imp 14274 11
all 14275
imp 14276 11
imp 14277 11
all 14278
imp 14279 11
imp 14280 11
all 14281
imp 14282 11
imp 14283 11
all 14284
imp 14285 11
imp 14286 11
all 14287
imp 14288 11
= 2031 904
imp 14290 11
all 14291
imp 14292 11
imp 14293 2432
imp 14294 11
imp 14295 11
imp 2029 14296
imp 14297 11
imp 14298 11
all 14299
imp 14300 11
imp 14301 11
all 14302
imp 14303 11
imp 14304 11
all 14305
imp 14306 11
imp 14307 11
all 14308
imp 14309 11
imp 14310 11
all 14311
imp 14312 11
imp 14313 11
all 14314
imp 14315 11
imp 14316 11
all 14317
imp 14318 11
imp 14319 11
all 14320
imp 14321 11
imp 14322 11
all 14323
imp 14324 11
imp 14325 11
all 14326
imp 14327 11
imp 14328 11
all 14329
imp 14330 11
imp 14331 11
all 14332
imp 14333 11
imp 14334 11
all 14335
imp 14336 11
imp 14337 11
all 14338
imp 14339 11
imp 14340 11
all 14341
imp 14342 11
imp 14343 11
all 14344
imp 14345 11
imp 14346 11
all 14347
imp 14348 11
imp 14349 11
all 14350
imp 14351 11
imp 14352 11
all 14353
imp 14354 11
imp 14355 11
all 14356
imp 14357 11
imp 14358 11
all 14359
imp 14360 11
imp 14361 11
all 14362
imp 14363 11
imp 14364 11
all 14365
imp 14366 11
imp 14367 11
all 14368
imp 14369 11
imp 14370 11
all 14371
imp 14372 11
imp 14373 11
all 14374
imp 14375 11
imp 14376 11
all 14377
imp 14378 11
imp 14379 11
all 14380
imp 14381 11
imp 14382 11
all 14383
imp 14384 11
= 2031 899
imp 14386 11
all 14387
imp 14388 11
imp 14389 2432
imp 14390 11
imp 14391 11
imp 2029 14392
imp 14393 11
imp 14394 11
all 14395
imp 14396 11
imp 14397 11
all 14398
imp 14399 11
imp 14400 11
all 14401
imp 14402 11
imp 14403 11
all 14404
imp 14405 11
imp 14406 11
all 14407
imp 14408 11
imp 14409 11
all 14410
imp 14411 11
imp 14412 11
all 14413
imp 14414 11
imp 14415 11
all 14416
imp 14417 11
imp 14418 11
all 14419
imp 14420 11
imp 14421 11
all 14422
imp 14423 11
imp 14424 11
all 14425
imp 14426 11
imp 14427 11
all 14428
imp 14429 11
imp 14430 11
all 14431
imp 14432 11
imp 14433 11
all 14434
imp 14435 11
imp 14436 11
all 14437
imp 14438 11
imp 14439 11
all 14440
imp 14441 11
imp 14442 11
all 14443
imp 14444 11
imp 14445 11
all 14446
imp 14447 11
imp 14448 11
all 14449
imp 14450 11
imp 14451 11
all 14452
imp 14453 11
imp 14454 11
all 14455
imp 14456 11
imp 14457 11
all 14458
imp 14459 11
imp 14460 11
all 14461
imp 14462 11
imp 14463 11
all 14464
imp 14465 11
imp 14466 11
all 14467
imp 14468 11
imp 14469 11
all 14470
imp 14471 11
imp 14472 11
all 14473
imp 14474 11
imp 14475 11
all 14476
imp 14477 11
imp 14478 11
all 14479
imp 14480 11
= 2031 901
imp 14482 11
all 14483
imp 14484 11
imp 14485 2432
imp 14486 11
imp 14487 11
imp 2029 14488
imp 14489 11
imp 14490 11
all 14491
imp 14492 11
imp 14493 11
all 14494
imp 14495 11
imp 14496 11
all 14497
imp 14498 11
imp 14499 11
all 14500
imp 14501 11
imp 14502 11
all 14503
imp 14504 11
imp 14505 11
all 14506
imp 14507 11
imp 14508 11
all 14509
imp 14510 11
imp 14511 11
all 14512
imp 14513 11
imp 14514 11
all 14515
imp 14516 11
imp 14517 11
all 14518
imp 14519 11
imp 14520 11
all 14521
imp 14522 11
imp 14523 11
all 14524
imp 14525 11
imp 14526 11
all 14527
imp 14528 11
imp 14529 11
all 14530
imp 14531 11
imp 14532 11
all 14533
imp 14534 11
imp 14535 11
all 14536
imp 14537 11
imp 14538 11
all 14539
imp 14540 11
imp 14541 11
all 14542
imp 14543 11
imp 14544 11
all 14545
imp 14546 11
imp 14547 11
all 14548
imp 14549 11
imp 14550 11
all 14551
imp 14552 11
imp 14553 11
all 14554
imp 14555 11
imp 14556 11
all 14557
imp 14558 11
imp 14559 11
all 14560
imp 14561 11
imp 14562 11
all 14563
imp 14564 11
imp 14565 11
all 14566
imp 14567 11
imp 14568 11
all 14569
imp 14570 11
imp 14571 11
all 14572
imp 14573 11
imp 14574 11
all 14575
imp 14576 11
= 2031 757
imp 14578 11
all 14579
imp 14580 11
imp 14581 2432
imp 14582 11
imp 14583 11
imp 2029 14584
imp 14585 11
imp 14586 11
all 14587
imp 14588 11
imp 14589 11
all 14590
imp 14591 11
imp 14592 11
all 14593
imp 14594 11
imp 14595 11
all 14596
imp 14597 11
imp 14598 11
all 14599
imp 14600 11
imp 14601 11
all 14602
imp 14603 11
imp 14604 11
all 14605
imp 14606 11
imp 14607 11
all 14608
imp 14609 11
imp 14610 11
all 14611
imp 14612 11
imp 14613 11
all 14614
imp 14615 11
imp 14616 11
all 14617
imp 14618 11
imp 14619 11
all 14620
imp 14621 11
imp 14622 11
all 14623
imp 14624 11
imp 14625 11
all 14626
imp 14627 11
imp 14628 11
all 14629
imp 14630 11
imp 14631 11
all 14632
imp 14633 11
imp 14634 11
all 14635
imp 14636 11
imp 14637 11
all 14638
imp 14639 11
imp 14640 11
all 14641
imp 14642 11
imp 14643 11
all 14644
imp 14645 11
imp 14646 11
all 14647
imp 14648 11
imp 14649 11
all 14650
imp 14651 11
imp 14652 11
all 14653
imp 14654 11
imp 14655 11
all 14656
imp 14657 11
imp 14658 11
all 14659
imp 14660 11
imp 14661 11
all 14662
imp 14663 11
imp 14664 11
all 14665
imp 14666 11
imp 14667 11
all 14668
imp 14669 11
imp 14670 11
all 14671
imp 14672 11
= 2031 763
imp 14674 11
all 14675
imp 14676 11
imp 14677 2432
imp 14678 11
imp 14679 11
imp 2029 14680
imp 14681 11
imp 14682 11
all 14683
imp 14684 11
imp 14685 11
all 14686
imp 14687 11
imp 14688 11
all 14689
imp 14690 11
imp 14691 11
all 14692
imp 14693 11
imp 14694 11
all 14695
imp 14696 11
imp 14697 11
all 14698
imp 14699 11
imp 14700 11
all 14701
imp 14702 11
imp 14703 11
all 14704
imp 14705 11
imp 14706 11
all 14707
imp 14708 11
imp 14709 11
all 14710
imp 14711 11
imp 14712 11
all 14713
imp 14714 11
imp 14715 11
all 14716
imp 14717 11
imp 14718 11
all 14719
imp 14720 11
imp 14721 11
all 14722
imp 14723 11
imp 14724 11
all 14725
imp 14726 11
imp 14727 11
all 14728
imp 14729 11
imp 14730 11
all 14731
imp 14732 11
imp 14733 11
all 14734
imp 14735 11
imp 14736 11
all 14737
imp 14738 11
imp 14739 11
all 14740
imp 14741 11
imp 14742 11
all 14743
imp 14744 11
imp 14745 11
all 14746
imp 14747 11
imp 14748 11
all 14749
imp 14750 11
imp 14751 11
all 14752
imp 14753 11
imp 14754 11
all 14755
imp 14756 11
imp 14757 11
all 14758
imp 14759 11
imp 14760 11
all 14761
imp 14762 11
imp 14763 11
all 14764
imp 14765 11
imp 14766 11
all 14767
imp 14768 11
= 2031 743
imp 14770 11
all 14771
imp 14772 11
imp 14773 2432
imp 14774 11
imp 14775 11
imp 2029 14776
imp 14777 11
imp 14778 11
all 14779
imp 14780 11
imp 14781 11
all 14782
imp 14783 11
imp 14784 11
all 14785
imp 14786 11
imp 14787 11
all 14788
imp 14789 11
imp 14790 11
all 14791
imp 14792 11
imp 14793 11
all 14794
imp 14795 11
imp 14796 11
all 14797
imp 14798 11
imp 14799 11
all 14800
imp 14801 11
imp 14802 11
all 14803
imp 14804 11
imp 14805 11
all 14806
imp 14807 11
imp 14808 11
all 14809
imp 14810 11
imp 14811 11
all 14812
imp 14813 11
imp 14814 11
all 14815
imp 14816 11
imp 14817 11
all 14818
imp 14819 11
imp 14820 11
all 14821
imp 14822 11
imp 14823 11
all 14824
imp 14825 11
imp 14826 11
all 14827
imp 14828 11
imp 14829 11
all 14830
imp 14831 11
imp 14832 11
all 14833
imp 14834 11
imp 14835 11
all 14836
imp 14837 11
imp 14838 11
all 14839
imp 14840 11
imp 14841 11
all 14842
imp 14843 11
imp 14844 11
all 14845
imp 14846 11
imp 14847 11
all 14848
imp 14849 11
imp 14850 11
all 14851
imp 14852 11
imp 14853 11
all 14854
imp 14855 11
imp 14856 11
all 14857
imp 14858 11
imp 14859 11
all 14860
imp 14861 11
imp 14862 11
all 14863
imp 14864 11
= 2031 749
imp 14866 11
all 14867
imp 14868 11
imp 14869 2432
imp 14870 11
imp 14871 11
imp 2029 14872
imp 14873 11
imp 14874 11
all 14875
imp 14876 11
imp 14877 11
all 14878
imp 14879 11
imp 14880 11
all 14881
imp 14882 11
imp 14883 11
all 14884
imp 14885 11
imp 14886 11
all 14887
imp 14888 11
imp 14889 11
all 14890
imp 14891 11
imp 14892 11
all 14893
imp 14894 11
imp 14895 11
all 14896
imp 14897 11
imp 14898 11
all 14899
imp 14900 11
imp 14901 11
all 14902
imp 14903 11
imp 14904 11
all 14905
imp 14906 11
imp 14907 11
all 14908
imp 14909 11
imp 14910 11
all 14911
imp 14912 11
imp 14913 11
all 14914
imp 14915 11
imp 14916 11
all 14917
imp 14918 11
imp 14919 11
all 14920
imp 14921 11
imp 14922 11
all 14923
imp 14924 11
imp 14925 11
all 14926
imp 14927 11
imp 14928 11
all 14929
imp 14930 11
imp 14931 11
all 14932
imp 14933 11
imp 14934 11
all 14935
imp 14936 11
imp 14937 11
all 14938
imp 14939 11
imp 14940 11
all 14941
imp 14942 11
imp 14943 11
all 14944
imp 14945 11
imp 14946 11
all 14947
imp 14948 11
imp 14949 11
all 14950
imp 14951 11
imp 14952 11
all 14953
imp 14954 11
imp 14955 11
all 14956
imp 14957 11
imp 14958 11
all 14959
imp 14960 11
= 2031 2608
imp 14962 11
all 14963
imp 14964 11
imp 14965 2432
imp 14966 11
imp 14967 11
imp 2029 14968
imp 14969 11
imp 14970 11
all 14971
imp 14972 11
imp 14973 11
all 14974
imp 14975 11
imp 14976 11
all 14977
imp 14978 11
imp 14979 11
all 14980
imp 14981 11
imp 14982 11
all 14983
imp 14984 11
imp 14985 11
all 14986
imp 14987 11
imp 14988 11
all 14989
imp 14990 11
imp 14991 11
all 14992
imp 14993 11
imp 14994 11
all 14995
imp 14996 11
imp 14997 11
all 14998
imp 14999 11
imp 15000 11
all 15001
imp 15002 11
imp 15003 11
all 15004
imp 15005 11
imp 15006 11
all 15007
imp 15008 11
imp 15009 11
all 15010
imp 15011 11
imp 15012 11
all 15013
imp 15014 11
imp 15015 11
all 15016
imp 15017 11
imp 15018 11
all 15019
imp 15020 11
imp 15021 11
all 15022
imp 15023 11
imp 15024 11
all 15025
imp 15026 11
imp 15027 11
all 15028
imp 15029 11
imp 15030 11
all 15031
imp 15032 11
imp 15033 11
all 15034
imp 15035 11
imp 15036 11
all 15037
imp 15038 11
imp 15039 11
all 15040
imp 15041 11
imp 15042 11
all 15043
imp 15044 11
imp 15045 11
all 15046
imp 15047 11
imp 15048 11
all 15049
imp 15050 11
imp 15051 11
all 15052
imp 15053 11
imp 15054 11
all 15055
imp 15056 11
= 2031 3155
imp 15058 11
all 15059
imp 15060 11
imp 15061 2432
imp 15062 11
imp 15063 11
imp 2029 15064
imp 15065 11
imp 15066 11
all 15067
imp 15068 11
imp 15069 11
all 15070
imp 15071 11
imp 15072 11
all 15073
imp 15074 11
imp 15075 11
all 15076
imp 15077 11
imp 15078 11
all 15079
imp 15080 11
imp 15081 11
all 15082
imp 15083 11
imp 15084 11
all 15085
imp 15086 11
imp 15087 11
all 15088
imp 15089 11
imp 15090 11
all 15091
imp 15092 11
imp 15093 11
all 15094
imp 15095 11
imp 15096 11
all 15097
imp 15098 11
imp 15099 11
all 15100
imp 15101 11
imp 15102 11
all 15103
imp 15104 11
imp 15105 11
all 15106
imp 15107 11
imp 15108 11
all 15109
imp 15110 11
imp 15111 11
all 15112
imp 15113 11
imp 15114 11
all 15115
imp 15116 11
imp 15117 11
all 15118
imp 15119 11
imp 15120 11
all 15121
imp 15122 11
imp 15123 11
all 15124
imp 15125 11
imp 15126 11
all 15127
imp 15128 11
imp 15129 11
all 15130
imp 15131 11
imp 15132 11
all 15133
imp 15134 11
imp 15135 11
all 15136
imp 15137 11
imp 15138 11
all 15139
imp 15140 11
imp 15141 11
all 15142
imp 15143 11
imp 15144 11
all 15145
imp 15146 11
imp 15147 11
all 15148
imp 15149 11
imp 15150 11
all 15151
imp 15152 11
= 2031 3694
imp 15154 11
all 15155
imp 15156 11
imp 15157 2432
imp 15158 11
imp 15159 11
imp 2029 15160
imp 15161 11
imp 15162 11
all 15163
imp 15164 11
imp 15165 11
all 15166
imp 15167 11
imp 15168 11
all 15169
imp 15170 11
imp 15171 11
all 15172
imp 15173 11
imp 15174 11
all 15175
imp 15176 11
imp 15177 11
all 15178
imp 15179 11
imp 15180 11
all 15181
imp 15182 11
imp 15183 11
all 15184
imp 15185 11
imp 15186 11
all 15187
imp 15188 11
imp 15189 11
all 15190
imp 15191 11
imp 15192 11
all 15193
imp 15194 11
imp 15195 11
all 15196
imp 15197 11
imp 15198 11
all 15199
imp 15200 11
imp 15201 11
all 15202
imp 15203 11
imp 15204 11
all 15205
imp 15206 11
imp 15207 11
all 15208
imp 15209 11
imp 15210 11
all 15211
imp 15212 11
imp 15213 11
all 15214
imp 15215 11
imp 15216 11
all 15217
imp 15218 11
imp 15219 11
all 15220
imp 15221 11
imp 15222 11
all 15223
imp 15224 11
imp 15225 11
all 15226
imp 15227 11
imp 15228 11
all 15229
imp 15230 11
imp 15231 11
all 15232
imp 15233 11
imp 15234 11
all 15235
imp 15236 11
imp 15237 11
all 15238
imp 15239 11
imp 15240 11
all 15241
imp 15242 11
imp 15243 11
all 15244
imp 15245 11
imp 15246 11
all 15247
imp 15248 11
= 2031 4109
imp 15250 11
all 15251
imp 15252 11
imp 15253 2432
imp 15254 11
imp 15255 11
imp 2029 15256
imp 15257 11
imp 15258 11
all 15259
imp 15260 11
imp 15261 11
all 15262
imp 15263 11
imp 15264 11
all 15265
imp 15266 11
imp 15267 11
all 15268
imp 15269 11
imp 15270 11
all 15271
imp 15272 11
imp 15273 11
all 15274
imp 15275 11
imp 15276 11
all 15277
imp 15278 11
imp 15279 11
all 15280
imp 15281 11
imp 15282 11
all 15283
imp 15284 11
imp 15285 11
all 15286
imp 15287 11
imp 15288 11
all 15289
imp 15290 11
imp 15291 11
all 15292
imp 15293 11
imp 15294 11
all 15295
imp 15296 11
imp 15297 11
all 15298
imp 15299 11
imp 15300 11
all 15301
imp 15302 11
imp 15303 11
all 15304
imp 15305 11
imp 15306 11
all 15307
imp 15308 11
imp 15309 11
all 15310
imp 15311 11
imp 15312 11
all 15313
imp 15314 11
imp 15315 11
all 15316
imp 15317 11
imp 15318 11
all 15319
imp 15320 11
imp 15321 11
all 15322
imp 15323 11
imp 15324 11
all 15325
imp 15326 11
imp 15327 11
all 15328
imp 15329 11
imp 15330 11
all 15331
imp 15332 11
imp 15333 11
all 15334
imp 15335 11
imp 15336 11
all 15337
imp 15338 11
imp 15339 11
all 15340
imp 15341 11
imp 15342 11
all 15343
imp 15344 11
= 2031 641
imp 15346 11
all 15347
imp 15348 11
imp 15349 2432
imp 15350 11
imp 15351 11
imp 2029 15352
imp 15353 11
imp 15354 11
all 15355
imp 15356 11
imp 15357 11
all 15358
imp 15359 11
imp 15360 11
all 15361
imp 15362 11
imp 15363 11
all 15364
imp 15365 11
imp 15366 11
all 15367
imp 15368 11
imp 15369 11
all 15370
imp 15371 11
imp 15372 11
all 15373
imp 15374 11
imp 15375 11
all 15376
imp 15377 11
imp 15378 11
all 15379
imp 15380 11
imp 15381 11
all 15382
imp 15383 11
imp 15384 11
all 15385
imp 15386 11
imp 15387 11
all 15388
imp 15389 11
imp 15390 11
all 15391
imp 15392 11
imp 15393 11
all 15394
imp 15395 11
imp 15396 11
all 15397
imp 15398 11
imp 15399 11
all 15400
imp 15401 11
imp 15402 11
all 15403
imp 15404 11
imp 15405 11
all 15406
imp 15407 11
imp 15408 11
all 15409
imp 15410 11
imp 15411 11
all 15412
imp 15413 11
imp 15414 11
all 15415
imp 15416 11
imp 15417 11
all 15418
imp 15419 11
imp 15420 11
all 15421
imp 15422 11
imp 15423 11
all 15424
imp 15425 11
imp 15426 11
all 15427
imp 15428 11
imp 15429 11
all 15430
imp 15431 11
imp 15432 11
all 15433
imp 15434 11
imp 15435 11
all 15436
imp 15437 11
imp 15438 11
all 15439
imp 15440 11
= 2031 651
imp 15442 11
all 15443
imp 15444 11
imp 15445 2432
imp 15446 11
imp 15447 11
imp 2029 15448
imp 15449 11
imp 15450 11
all 15451
imp 15452 11
imp 15453 11
all 15454
imp 15455 11
imp 15456 11
all 15457
imp 15458 11
imp 15459 11
all 15460
imp 15461 11
imp 15462 11
all 15463
imp 15464 11
imp 15465 11
all 15466
imp 15467 11
imp 15468 11
all 15469
imp 15470 11
imp 15471 11
all 15472
imp 15473 11
imp 15474 11
all 15475
imp 15476 11
imp 15477 11
all 15478
imp 15479 11
imp 15480 11
all 15481
imp 15482 11
imp 15483 11
all 15484
imp 15485 11
imp 15486 11
all 15487
imp 15488 11
imp 15489 11
all 15490
imp 15491 11
imp 15492 11
all 15493
imp 15494 11
imp 15495 11
all 15496
imp 15497 11
imp 15498 11
all 15499
imp 15500 11
imp 15501 11
all 15502
imp 15503 11
imp 15504 11
all 15505
imp 15506 11
imp 15507 11
all 15508
imp 15509 11
imp 15510 11
all 15511
imp 15512 11
imp 15513 11
all 15514
imp 15515 11
imp 15516 11
all 15517
imp 15518 11
imp 15519 11
all 15520
imp 15521 11
imp 15522 11
all 15523
imp 15524 11
imp 15525 11
all 15526
imp 15527 11
imp 15528 11
all 15529
imp 15530 11
imp 15531 11
all 15532
imp 15533 11
imp 15534 11
all 15535
imp 15536 11
= 2031 614
imp 15538 11
all 15539
imp 15540 11
imp 15541 2432
imp 15542 11
imp 15543 11
imp 2029 15544
imp 15545 11
imp 15546 11
all 15547
imp 15548 11
imp 15549 11
all 15550
imp 15551 11
imp 15552 11
all 15553
imp 15554 11
imp 15555 11
all 15556
imp 15557 11
imp 15558 11
all 15559
imp 15560 11
imp 15561 11
all 15562
imp 15563 11
imp 15564 11
all 15565
imp 15566 11
imp 15567 11
all 15568
imp 15569 11
imp 15570 11
all 15571
imp 15572 11
imp 15573 11
all 15574
imp 15575 11
imp 15576 11
all 15577
imp 15578 11
imp 15579 11
all 15580
imp 15581 11
imp 15582 11
all 15583
imp 15584 11
imp 15585 11
all 15586
imp 15587 11
imp 15588 11
all 15589
imp 15590 11
imp 15591 11
all 15592
imp 15593 11
imp 15594 11
all 15595
imp 15596 11
imp 15597 11
all 15598
imp 15599 11
imp 15600 11
all 15601
imp 15602 11
imp 15603 11
all 15604
imp 15605 11
imp 15606 11
all 15607
imp 15608 11
imp 15609 11
all 15610
imp 15611 11
imp 15612 11
all 15613
imp 15614 11
imp 15615 11
all 15616
imp 15617 11
imp 15618 11
all 15619
imp 15620 11
imp 15621 11
all 15622
imp 15623 11
imp 15624 11
all 15625
imp 15626 11
imp 15627 11
all 15628
imp 15629 11
imp 15630 11
all 15631
imp 15632 11
= 2031 631
imp 15634 11
all 15635
imp 15636 11
imp 15637 2432
imp 15638 11
imp 15639 11
imp 2029 15640
imp 15641 11
imp 15642 11
all 15643
imp 15644 11
imp 15645 11
all 15646
imp 15647 11
imp 15648 11
all 15649
imp 15650 11
imp 15651 11
all 15652
imp 15653 11
imp 15654 11
all 15655
imp 15656 11
imp 15657 11
all 15658
imp 15659 11
imp 15660 11
all 15661
imp 15662 11
imp 15663 11
all 15664
imp 15665 11
imp 15666 11
all 15667
imp 15668 11
imp 15669 11
all 15670
imp 15671 11
imp 15672 11
all 15673
imp 15674 11
imp 15675 11
all 15676
imp 15677 11
imp 15678 11
all 15679
imp 15680 11
imp 15681 11
all 15682
imp 15683 11
imp 15684 11
all 15685
imp 15686 11
imp 15687 11
all 15688
imp 15689 11
imp 15690 11
all 15691
imp 15692 11
imp 15693 11
all 15694
imp 15695 11
imp 15696 11
all 15697
imp 15698 11
imp 15699 11
all 15700
imp 15701 11
imp 15702 11
all 15703
imp 15704 11
imp 15705 11
all 15706
imp 15707 11
imp 15708 11
all 15709
imp 15710 11
imp 15711 11
all 15712
imp 15713 11
imp 15714 11
all 15715
imp 15716 11
imp 15717 11
all 15718
imp 15719 11
imp 15720 11
all 15721
imp 15722 11
imp 15723 11
all 15724
imp 15725 11
imp 15726 11
all 15727
imp 15728 11
= 2031 2569
imp 15730 11
all 15731
imp 15732 11
imp 15733 2432
imp 15734 11
imp 15735 11
imp 2029 15736
imp 15737 11
imp 15738 11
all 15739
imp 15740 11
imp 15741 11
all 15742
imp 15743 11
imp 15744 11
all 15745
imp 15746 11
imp 15747 11
all 15748
imp 15749 11
imp 15750 11
all 15751
imp 15752 11
imp 15753 11
all 15754
imp 15755 11
imp 15756 11
all 15757
imp 15758 11
imp 15759 11
all 15760
imp 15761 11
imp 15762 11
all 15763
imp 15764 11
imp 15765 11
all 15766
imp 15767 11
imp 15768 11
all 15769
imp 15770 11
imp 15771 11
all 15772
imp 15773 11
imp 15774 11
all 15775
imp 15776 11
imp 15777 11
all 15778
imp 15779 11
imp 15780 11
all 15781
imp 15782 11
imp 15783 11
all 15784
imp 15785 11
imp 15786 11
all 15787
imp 15788 11
imp 15789 11
all 15790
imp 15791 11
imp 15792 11
all 15793
imp 15794 11
imp 15795 11
all 15796
imp 15797 11
imp 15798 11
all 15799
imp 15800 11
imp 15801 11
all 15802
imp 15803 11
imp 15804 11
all 15805
imp 15806 11
imp 15807 11
all 15808
imp 15809 11
imp 15810 11
all 15811
imp 15812 11
imp 15813 11
all 15814
imp 15815 11
imp 15816 11
all 15817
imp 15818 11
imp 15819 11
all 15820
imp 15821 11
imp 15822 11
all 15823
imp 15824 11
= 2031 3116
imp 15826 11
all 15827
imp 15828 11
imp 15829 2432
imp 15830 11
imp 15831 11
imp 2029 15832
imp 15833 11
imp 15834 11
all 15835
imp 15836 11
imp 15837 11
all 15838
imp 15839 11
imp 15840 11
all 15841
imp 15842 11
imp 15843 11
all 15844
imp 15845 11
imp 15846 11
all 15847
imp 15848 11
imp 15849 11
all 15850
imp 15851 11
imp 15852 11
all 15853
imp 15854 11
imp 15855 11
all 15856
imp 15857 11
imp 15858 11
all 15859
imp 15860 11
imp 15861 11
all 15862
imp 15863 11
imp 15864 11
all 15865
imp 15866 11
imp 15867 11
all 15868
imp 15869 11
imp 15870 11
all 15871
imp 15872 11
imp 15873 11
all 15874
imp 15875 11
imp 15876 11
all 15877
imp 15878 11
imp 15879 11
all 15880
imp 15881 11
imp 15882 11
all 15883
imp 15884 11
imp 15885 11
all 15886
imp 15887 11
imp 15888 11
all 15889
imp 15890 11
imp 15891 11
all 15892
imp 15893 11
imp 15894 11
all 15895
imp 15896 11
imp 15897 11
all 15898
imp 15899 11
imp 15900 11
all 15901
imp 15902 11
imp 15903 11
all 15904
imp 15905 11
imp 15906 11
all 15907
imp 15908 11
imp 15909 11
all 15910
imp 15911 11
imp 15912 11
all 15913
imp 15914 11
imp 15915 11
all 15916
imp 15917 11
imp 15918 11
all 15919
imp 15920 11
= 2031 3655
imp 15922 11
all 15923
imp 15924 11
imp 15925 2432
imp 15926 11
imp 15927 11
imp 2029 15928
imp 15929 11
imp 15930 11
all 15931
imp 15932 11
imp 15933 11
all 15934
imp 15935 11
imp 15936 11
all 15937
imp 15938 11
imp 15939 11
all 15940
imp 15941 11
imp 15942 11
all 15943
imp 15944 11
imp 15945 11
all 15946
imp 15947 11
imp 15948 11
all 15949
imp 15950 11
imp 15951 11
all 15952
imp 15953 11
imp 15954 11
all 15955
imp 15956 11
imp 15957 11
all 15958
imp 15959 11
imp 15960 11
all 15961
imp 15962 11
imp 15963 11
all 15964
imp 15965 11
imp 15966 11
all 15967
imp 15968 11
imp 15969 11
all 15970
imp 15971 11
imp 15972 11
all 15973
imp 15974 11
imp 15975 11
all 15976
imp 15977 11
imp 15978 11
all 15979
imp 15980 11
imp 15981 11
all 15982
imp 15983 11
imp 15984 11
all 15985
imp 15986 11
imp 15987 11
all 15988
imp 15989 11
imp 15990 11
all 15991
imp 15992 11
imp 15993 11
all 15994
imp 15995 11
imp 15996 11
all 15997
imp 15998 11
imp 15999 11
all 16000
imp 16001 11
imp 16002 11
all 16003
imp 16004 11
imp 16005 11
all 16006
imp 16007 11
imp 16008 11
all 16009
imp 16010 11
imp 16011 11
all 16012
imp 16013 11
imp 16014 11
all 16015
imp 16016 11
+ 7746 7763
+ 16018 6872
+ 16019 1
+ 7751 7756
+ 16021 6877
+ 16022 70
= 16020 16023
+ 4526 1
+ 4522 18
= 16025 16026
+ 4537 1
+ 4532 1
= 16028 16029
imp 16030 11
imp 16027 16031
imp 16032 11
imp 16033 11
all 16034
imp 16035 11
imp 16036 11
all 16037
imp 16038 11
imp 16039 11
all 16040
imp 16041 11
imp 16042 11
all 16043
imp 16044 11
+ 2608 1
+ 749 1
= 16046 16047
+ 743 1
+ 763 1
= 16049 16050
imp 16051 11
imp 16048 16052
imp 16053 11
imp 16054 11
+ 3155 1
= 16056 16046
= 16047 16049
imp 16058 11
imp 16057 16059
imp 16060 11
imp 16061 11
+ 4948 1
+ 4944 18
= 16063 16064
+ 4959 1
+ 4954 1
= 16066 16067
imp 16068 11
imp 16065 16069
imp 16070 11
imp 16071 11
all 16072
imp 16073 11
imp 16074 11
all 16075
imp 16076 11
imp 16077 11
all 16078
imp 16079 11
imp 16080 11
all 16081
imp 16082 11
+ 8187 8204
+ 16084 7309
+ 16085 1
+ 8192 8197
+ 16087 7314
+ 16088 24
= 16086 16089
* 1 70
+ 16091 632
+ 633 618
+ 16092 16093
+ 2569 16094
+ 1451 16095
* 18 70
+ 16097 615
+ 16098 16093
+ 3116 16099
+ 1464 16100
= 16096 16101
+ 633 652
+ 16091 615
+ 16103 16104
+ 16105 16093
+ 614 16106
+ 1473 16107
+ 616 618
+ 16109 16104
+ 16110 16093
+ 631 16111
+ 1482 16112
= 16108 16113
imp 16114 11
imp 16102 16115
imp 16116 11
+ 16104 16109
+ 2569 16118
+ 1495 16119
+ 16104 16103
+ 3116 16121
+ 1502 16122
= 16120 16123
+ 16093 16092
+ 16125 16109
+ 614 16126
+ 1508 16127
+ 16093 16098
+ 16129 16103
+ 631 16130
+ 1514 16131
= 16128 16132
imp 16133 11
imp 16124 16134
imp 16135 11
+ 16098 16103
+ 2569 16137
+ 1525 16138
+ 16092 16109
+ 3116 16140
+ 1531 16141
= 16139 16142
+ 16109 16098
+ 16144 16103
+ 614 16145
+ 1537 16146
+ 16103 16092
+ 16148 16109
+ 631 16149
+ 1543 16150
= 16147 16151
imp 16152 11
imp 16143 16153
imp 16154 11
+ 1554 2608
+ 1557 3155
= 16156 16157
+ 1563 743
+ 1568 749
= 16159 16160
imp 16161 11
imp 16158 16162
imp 16163 11
* 757 123
+ 16165 3168
+ 902 935
+ 16166 16167
+ 1670 16168
* 763 123
+ 16170 2622
+ 919 952
+ 16171 16172
+ 1685 16173
= 16169 16174
+ 2617 3178
* 899 123
+ 16177 918
+ 16176 16178
+ 16179 16167
+ 1702 16180
+ 3164 2634
* 901 123
+ 16183 900
+ 16182 16184
+ 16185 16172
+ 1719 16186
= 16181 16187
imp 16188 11
imp 16175 16189
imp 16190 11
imp 16191 1988
imp 16192 11
imp 16193 11
imp 1642 16194
imp 16195 11
imp 16196 11
imp 16164 16197
imp 16198 11
imp 16199 11
imp 16155 16200
imp 16201 11
imp 16202 11
imp 16136 16203
imp 16204 11
imp 16205 11
imp 16117 16206
imp 16207 11
imp 16208 2524
imp 16090 16209
imp 16083 16210
imp 16062 16211
+ 3694 1
= 16213 16056
imp 16048 11
imp 16214 16215
imp 16216 11
imp 16217 11
+ 5368 1
+ 5364 18
= 16219 16220
+ 5379 1
+ 5374 1
= 16222 16223
imp 16224 11
imp 16221 16225
imp 16226 11
imp 16227 11
all 16228
imp 16229 11
imp 16230 11
all 16231
imp 16232 11
imp 16233 11
all 16234
imp 16235 11
imp 16236 11
all 16237
imp 16238 11
+ 8639 8656
+ 16240 7746
+ 16241 1
+ 8644 8649
+ 16243 7751
+ 16244 24
= 16242 16245
+ 618 1461
+ 16247 626
* 1 72
+ 16249 16097
+ 16250 644
+ 3116 16251
+ 16248 16252
* 607 98
+ 16254 619
+ 16255 609
* 18 72
+ 16257 16091
+ 16258 644
+ 3655 16259
+ 16256 16260
= 16253 16261
+ 609 16247
+ 16263 626
+ 16249 16091
+ 617 16265
+ 16266 644
+ 631 16267
+ 16264 16268
+ 626 16255
+ 16270 609
+ 634 16265
+ 16272 644
+ 2569 16273
+ 16271 16274
= 16269 16275
imp 16276 11
imp 16262 16277
imp 16278 11
+ 627 1499
+ 16280 664
+ 16265 634
+ 3116 16282
+ 16281 16283
* 18 6
+ 16285 611
+ 16286 674
+ 16265 617
+ 3655 16288
+ 16287 16289
= 16284 16290
+ 664 16286
+ 16292 664
+ 644 16250
+ 16294 634
+ 631 16295
+ 16293 16296
+ 674 16280
+ 16298 674
+ 644 16258
+ 16300 617
+ 2569 16301
+ 16299 16302
= 16297 16303
imp 16304 11
imp 16291 16305
imp 16306 11
+ 667 701
+ 16258 617
+ 3116 16309
+ 16308 16310
+ 677 711
+ 16250 634
+ 3655 16313
+ 16312 16314
= 16311 16315
+ 701 677
+ 16317 701
+ 634 16258
+ 16319 617
+ 631 16320
+ 16318 16321
+ 711 667
+ 16323 711
+ 617 16250
+ 16325 634
+ 2569 16326
+ 16324 16327
= 16322 16328
imp 16329 11
imp 16316 16330
imp 16331 11
+ 702 713
+ 16333 760
+ 16334 3155
+ 16333 754
+ 16336 3694
= 16335 16337
+ 702 1565
+ 738 16339
+ 16340 760
+ 16341 749
* 601 415
+ 16343 713
+ 738 16344
+ 16345 754
+ 16346 2608
= 16342 16347
imp 16348 11
imp 16338 16349
imp 16350 11
* 318 318
+ 16352 1574
+ 16353 779
+ 16354 19
* 316 318
+ 16356 1664
+ 16357 771
+ 16358 16
= 16355 16359
* 394 318
+ 16361 1586
+ 884 16362
+ 16363 779
+ 16364 24
* 385 318
+ 16366 1579
+ 893 16367
+ 16368 771
+ 16369 22
= 16365 16370
imp 16371 11
imp 16360 16372
imp 16373 11
* 16 318
+ 16375 1606
+ 16376 839
+ 16377 405
* 19 318
+ 16379 1601
+ 16380 830
+ 16381 415
= 16378 16382
* 22 318
+ 16384 1619
+ 810 16385
+ 16386 839
+ 16387 126
* 24 318
+ 16389 1613
+ 818 16390
+ 16391 830
+ 16392 116
= 16388 16393
imp 16394 11
imp 16383 16395
imp 16396 11
imp 16397 11
imp 16374 16398
imp 16399 11
imp 16400 11
all 16401
imp 16402 11
imp 16403 11
all 16404
imp 16405 11
imp 16406 11
all 16407
imp 16408 11
imp 16409 11
all 16410
imp 16411 11
* 6 318
+ 16413 1643
+ 16414 872
* 98 16415
* 8 318
* 6 316
+ 16417 16418
+ 16419 864
* 96 16420
+ 16416 16421
* 6 394
+ 16423 1655
* 313 318
+ 16425 1657
+ 16424 16426
+ 16427 872
* 3 16428
* 6 385
+ 1649 16430
* 311 318
+ 16432 1648
+ 16431 16433
+ 16434 864
* 0 16435
+ 16429 16436
+ 16422 16437
* 763 126
* 743 123
+ 16439 16440
+ 2622 952
+ 16441 16442
+ 16438 16443
* 96 16415
* 98 16420
+ 16445 16446
* 0 16428
* 3 16435
+ 16448 16449
+ 16447 16450
* 743 126
+ 16452 16170
+ 918 2634
+ 16453 16454
+ 16451 16455
= 16444 16456
* 98 16428
* 96 16435
+ 16458 16459
* 0 16415
* 3 16420
+ 16461 16462
+ 16460 16463
+ 16464 16437
+ 3168 3717
* 901 126
+ 16467 16165
+ 16466 16468
+ 16469 16442
+ 16465 16470
* 96 16428
* 98 16435
+ 16472 16473
* 3 16415
* 0 16420
+ 16475 16476
+ 16474 16477
+ 16478 16450
+ 3707 3178
* 757 126
+ 16481 16183
+ 16480 16482
+ 16483 16454
+ 16479 16484
= 16471 16485
imp 16486 11
imp 16457 16487
imp 16488 11
+ 27 96
+ 36 98
= 16490 16491
+ 41 3
+ 45 0
= 16493 16494
imp 16495 11
imp 16492 16496
imp 16497 11
imp 16498 11
all 16499
imp 16500 11
imp 16501 11
all 16502
imp 16503 11
imp 16504 11
all 16505
imp 16506 11
imp 16507 11
all 16508
imp 16509 11
imp 16510 11
+ 27 8
+ 36 6
= 16512 16513
+ 41 311
+ 45 313
= 16515 16516
imp 16517 11
imp 16514 16518
imp 16519 11
imp 16520 11
all 16521
imp 16522 11
imp 16523 11
all 16524
imp 16525 11
imp 16526 11
all 16527
imp 16528 11
imp 16529 11
all 16530
imp 16531 11
imp 16532 11
* 116 46
+ 16534 1786
+ 16535 1043
+ 16536 3028
+ 16537 1
* 119 46
+ 16539 1777
+ 16540 1033
+ 16541 3030
+ 16542 18
= 16538 16543
* 126 46
+ 16545 1808
+ 1011 16546
+ 16547 1043
+ 16548 3034
+ 16549 1
* 123 46
+ 16551 1797
+ 1020 16552
+ 16553 1033
+ 16554 3037
+ 16555 1
= 16550 16556
imp 16557 11
imp 16544 16558
imp 16559 11
imp 16560 11
all 16561
imp 16562 11
imp 16563 11
all 16564
imp 16565 11
imp 16566 11
all 16567
imp 16568 11
imp 16569 11
all 16570
imp 16571 11
imp 16572 11
all 16573
imp 16574 11
imp 16575 11
all 16576
imp 16577 11
imp 16578 11
all 16579
imp 16580 11
imp 16581 11
all 16582
imp 16583 11
+ 494 1110
+ 16536 16585
+ 16586 1
+ 503 1100
+ 16541 16588
+ 16589 18
= 16587 16590
+ 1078 488
+ 16592 1110
+ 16548 16593
+ 16594 1
+ 1087 480
+ 16596 1100
+ 16554 16597
+ 16598 1
= 16595 16599
imp 16600 11
imp 16591 16601
imp 16602 11
imp 16603 11
all 16604
imp 16605 11
imp 16606 11
all 16607
imp 16608 11
imp 16609 11
all 16610
imp 16611 11
imp 16612 11
all 16613
imp 16614 11
imp 16615 11
all 16616
imp 16617 11
imp 16618 11
all 16619
imp 16620 11
imp 16621 11
all 16622
imp 16623 11
imp 16624 11
all 16625
imp 16626 11
+ 1030 1177
+ 16628 16585
+ 16629 1
+ 1040 1167
+ 16631 16588
+ 16632 18
= 16630 16633
+ 1145 1023
+ 16635 1177
+ 16636 16593
+ 16637 1
+ 1154 1014
+ 16639 1167
+ 16640 16597
+ 16641 1
= 16638 16642
imp 16643 11
imp 16634 16644
imp 16645 11
imp 16646 11
all 16647
imp 16648 11
imp 16649 11
all 16650
imp 16651 11
imp 16652 11
all 16653
imp 16654 11
imp 16655 11
all 16656
imp 16657 11
imp 16658 11
all 16659
imp 16660 11
imp 16661 11
all 16662
imp 16663 11
imp 16664 11
all 16665
imp 16666 11
imp 16667 11
all 16668
imp 16669 11
imp 1212 11
imp 10 16671
imp 16672 11
imp 16673 11
imp 1222 11
imp 1215 16675
imp 16676 11
imp 16677 11
imp 16678 11
imp 16674 16679
imp 16680 11
imp 16681 11
imp 2737 16682
imp 16683 11
imp 16684 11
imp 16670 16685
imp 16686 11
imp 16687 11
imp 16627 16688
imp 16689 11
imp 16690 11
imp 16584 16691
imp 16692 11
imp 16693 11
imp 16533 16694
imp 16695 11
imp 16696 11
imp 16511 16697
imp 16698 11
imp 16699 11
imp 16489 16700
imp 16701 11
imp 16702 11
imp 16412 16703
imp 16704 11
imp 16705 11
imp 16351 16706
imp 16707 11
imp 16708 11
imp 16332 16709
imp 16710 11
imp 16711 11
imp 16307 16712
imp 16713 11
imp 16714 11
imp 16279 16715
imp 16716 11
imp 16717 2524
imp 16246 16718
imp 16239 16719
imp 16218 16720
all 16721
+ 4109 1
= 16723 16213
imp 16057 11
imp 16724 16725
imp 16726 11
imp 16727 11
+ 5797 1
+ 5793 18
= 16729 16730
+ 5808 1
+ 5803 1
= 16732 16733
imp 16734 11
imp 16731 16735
imp 16736 11
imp 16737 11
all 16738
imp 16739 11
imp 16740 11
all 16741
imp 16742 11
imp 16743 11
all 16744
imp 16745 11
imp 16746 11
all 16747
imp 16748 11
+ 9084 9101
+ 16750 8187
+ 16751 1
+ 9089 9094
+ 16753 8192
+ 16754 24
= 16752 16755
+ 633 16254
+ 16757 1462
* 1 65
+ 16759 16257
+ 16760 16104
+ 3655 16761
+ 16758 16762
* 607 91
+ 16764 618
+ 16765 1449
* 18 65
+ 16767 16249
+ 16768 16104
+ 4070 16769
+ 16766 16770
= 16763 16771
+ 1449 16757
+ 16773 1462
+ 16759 16249
+ 16092 16775
+ 16776 16104
+ 2569 16777
+ 16774 16778
+ 1462 16765
+ 16780 1449
+ 16098 16775
+ 16782 16104
+ 3116 16783
+ 16781 16784
= 16779 16785
imp 16786 11
imp 16772 16787
imp 16788 11
+ 625 16285
+ 16790 1493
+ 16775 16098
+ 3655 16792
+ 16791 16793
* 18 3
+ 16795 627
+ 16796 1500
+ 16775 16092
+ 4070 16798
+ 16797 16799
= 16794 16800
+ 1493 16796
+ 16802 1493
+ 16104 16760
+ 16804 16098
+ 2569 16805
+ 16803 16806
+ 1500 16790
+ 16808 1500
+ 16104 16768
+ 16810 16092
+ 3116 16811
+ 16809 16812
= 16807 16813
imp 16814 11
imp 16801 16815
imp 16816 11
+ 1494 1523
+ 16768 16092
+ 3655 16819
+ 16818 16820
+ 1501 1529
+ 16760 16098
+ 4070 16823
+ 16822 16824
= 16821 16825
+ 1523 1501
+ 16827 1523
+ 16098 16768
+ 16829 16092
+ 2569 16830
+ 16828 16831
+ 1529 1494
+ 16833 1529
+ 16092 16760
+ 16835 16098
+ 3116 16836
+ 16834 16837
= 16832 16838
imp 16839 11
imp 16826 16840
imp 16841 11
+ 710 702
+ 16843 1566
+ 16844 3694
+ 16843 1561
+ 16846 4109
= 16845 16847
+ 710 16343
+ 1552 16849
+ 16850 1566
+ 16851 2608
* 601 385
+ 16853 702
+ 1552 16854
+ 16855 1561
+ 16856 3155
= 16852 16857
imp 16858 11
imp 16848 16859
imp 16860 11
* 311 311
+ 16862 16352
+ 16863 1580
+ 16864 19
* 318 311
+ 16866 16432
+ 16867 1575
+ 16868 16
= 16865 16869
* 316 311
+ 16871 16361
+ 1658 16872
+ 16873 1580
+ 16874 24
* 394 311
+ 16876 16356
+ 1665 16877
+ 16878 1575
+ 16879 22
= 16875 16880
imp 16881 11
imp 16870 16882
imp 16883 11
* 16 311
+ 16885 16379
+ 16886 1620
+ 16887 415
* 19 311
+ 16889 16375
+ 16890 1614
+ 16891 385
= 16888 16892
* 22 311
+ 16894 16389
+ 1602 16895
+ 16896 1620
+ 16897 126
* 24 311
+ 16899 16384
+ 1607 16900
+ 16901 1614
+ 16902 119
= 16898 16903
imp 16904 11
imp 16893 16905
imp 16906 11
imp 16907 11
imp 16884 16908
imp 16909 11
imp 16910 11
all 16911
imp 16912 11
imp 16913 11
all 16914
imp 16915 11
imp 16916 11
all 16917
imp 16918 11
imp 16919 11
all 16920
imp 16921 11
* 3 311
+ 16923 16413
+ 16924 1650
* 91 16925
* 6 311
* 3 318
+ 16927 16928
+ 16929 1644
* 98 16930
+ 16926 16931
* 3 316
+ 16933 16423
* 8 311
+ 16935 16425
+ 16934 16936
+ 16937 1650
* 0 16938
* 3 394
+ 16418 16940
* 313 311
+ 16942 16417
+ 16941 16943
+ 16944 1644
* 96 16945
+ 16939 16946
+ 16932 16947
* 743 119
* 749 126
+ 16949 16950
+ 16951 16182
+ 16948 16952
* 98 16925
* 91 16930
+ 16954 16955
* 96 16938
* 0 16945
+ 16957 16958
+ 16956 16959
* 749 119
+ 16961 16452
+ 16962 16176
+ 16960 16963
= 16953 16964
* 91 16938
* 98 16945
+ 16966 16967
* 96 16925
* 0 16930
+ 16969 16970
+ 16968 16971
+ 16972 16947
+ 3703 4132
* 757 119
+ 16975 16439
+ 16974 16976
+ 16977 16182
+ 16973 16978
* 98 16938
* 91 16945
+ 16980 16981
* 0 16925
* 96 16930
+ 16983 16984
+ 16982 16985
+ 16986 16959
+ 4118 3717
* 763 119
+ 16989 16481
+ 16988 16990
+ 16991 16176
+ 16987 16992
= 16979 16993
imp 16994 11
imp 16965 16995
imp 16996 11
+ 27 98
+ 36 91
= 16998 16999
+ 41 0
+ 45 96
= 17001 17002
imp 17003 11
imp 17000 17004
imp 17005 11
imp 17006 11
all 17007
imp 17008 11
imp 17009 11
all 17010
imp 17011 11
imp 17012 11
all 17013
imp 17014 11
imp 17015 11
all 17016
imp 17017 11
imp 17018 11
+ 27 6
+ 36 3
= 17020 17021
+ 41 313
+ 45 8
= 17023 17024
imp 17025 11
imp 17022 17026
imp 17027 11
imp 17028 11
all 17029
imp 17030 11
imp 17031 11
all 17032
imp 17033 11
imp 17034 11
all 17035
imp 17036 11
imp 17037 11
all 17038
imp 17039 11
imp 17040 11
* 116 28
+ 17042 16539
+ 17043 1809
+ 17044 3569
+ 17045 1
* 119 28
+ 17047 16534
+ 17048 1798
+ 17049 3571
+ 17050 18
= 17046 17051
* 126 28
+ 17053 16551
+ 1778 17054
+ 17055 1809
+ 17056 3575
+ 17057 1
* 123 28
+ 17059 16545
+ 1787 17060
+ 17061 1798
+ 17062 3578
+ 17063 1
= 17058 17064
imp 17065 11
imp 17052 17066
imp 17067 11
imp 17068 11
all 17069
imp 17070 11
imp 17071 11
all 17072
imp 17073 11
imp 17074 11
all 17075
imp 17076 11
imp 17077 11
all 17078
imp 17079 11
imp 17080 11
all 17081
imp 17082 11
imp 17083 11
all 17084
imp 17085 11
imp 17086 11
all 17087
imp 17088 11
imp 17089 11
all 17090
imp 17091 11
+ 1801 1864
+ 17044 17093
+ 17094 1
+ 1812 1858
+ 17049 17096
+ 17097 18
= 17095 17098
+ 1846 1791
+ 17100 1864
+ 17056 17101
+ 17102 1
+ 1851 1782
+ 17104 1858
+ 17062 17105
+ 17106 1
= 17103 17107
imp 17108 11
imp 17099 17109
imp 17110 11
imp 17111 11
all 17112
imp 17113 11
imp 17114 11
all 17115
imp 17116 11
imp 17117 11
all 17118
imp 17119 11
imp 17120 11
all 17121
imp 17122 11
imp 17123 11
all 17124
imp 17125 11
imp 17126 11
all 17127
imp 17128 11
imp 17129 11
all 17130
imp 17131 11
imp 17132 11
all 17133
imp 17134 11
+ 1796 1915
+ 17136 17093
+ 17137 1
+ 1807 1909
+ 17139 17096
+ 17140 18
= 17138 17141
+ 1897 1788
+ 17143 1915
+ 17144 17101
+ 17145 1
+ 1902 1779
+ 17147 1909
+ 17148 17105
+ 17149 1
= 17146 17150
imp 17151 11
imp 17142 17152
imp 17153 11
imp 17154 11
all 17155
imp 17156 11
imp 17157 11
all 17158
imp 17159 11
imp 17160 11
all 17161
imp 17162 11
imp 17163 11
all 17164
imp 17165 11
imp 17166 11
all 17167
imp 17168 11
imp 17169 11
all 17170
imp 17171 11
imp 17172 11
all 17173
imp 17174 11
imp 17175 11
all 17176
imp 17177 11
imp 1955 11
imp 1950 17179
imp 17180 11
imp 17181 11
imp 1961 11
imp 1956 17183
imp 17184 11
imp 17185 11
imp 17186 11
imp 17182 17187
imp 17188 11
imp 17189 11
imp 3282 17190
imp 17191 11
imp 17192 11
imp 17178 17193
imp 17194 11
imp 17195 11
imp 17135 17196
imp 17197 11
imp 17198 11
imp 17092 17199
imp 17200 11
imp 17201 11
imp 17041 17202
imp 17203 11
imp 17204 11
imp 17019 17205
imp 17206 11
imp 17207 11
imp 16997 17208
imp 17209 11
imp 17210 11
imp 16922 17211
imp 17212 11
imp 17213 11
imp 16861 17214
imp 17215 11
imp 17216 11
imp 16842 17217
imp 17218 11
imp 17219 11
imp 16817 17220
imp 17221 11
imp 17222 11
imp 16789 17223
imp 17224 11
imp 17225 2524
imp 16756 17226
imp 16749 17227
imp 16728 17228
all 17229
all 17230
+ 641 1
= 17232 16723
imp 16214 11
imp 17233 17234
imp 17235 11
imp 17236 11
+ 6192 1
+ 6188 18
= 17238 17239
+ 6203 1
+ 6198 1
= 17241 17242
imp 17243 11
imp 17240 17244
imp 17245 11
imp 17246 11
all 17247
imp 17248 11
imp 17249 11
all 17250
imp 17251 11
imp 17252 11
all 17253
imp 17254 11
imp 17255 11
all 17256
imp 17257 11
+ 9499 9516
+ 17259 8639
+ 17260 1
+ 9504 9509
+ 17262 8644
+ 17263 24
= 17261 17264
+ 615 16764
+ 17266 16255
* 1 67
+ 17268 16767
+ 17269 16265
+ 4070 17270
+ 17267 17271
* 607 93
+ 17273 633
+ 17274 16247
* 18 67
+ 17276 16759
+ 17277 16265
+ 4473 17278
+ 17275 17279
= 17272 17280
+ 16247 17266
+ 17282 16255
+ 17268 16759
+ 16250 17284
+ 17285 16265
+ 3116 17286
+ 17283 17287
+ 16255 17274
+ 17289 16247
+ 16258 17284
+ 17291 16265
+ 3655 17292
+ 17290 17293
= 17288 17294
imp 17295 11
imp 17281 17296
imp 17297 11
+ 599 16795
+ 17299 16280
+ 17284 16258
+ 4070 17301
+ 17300 17302
* 18 0
+ 17304 625
+ 17305 16286
+ 17284 16250
+ 4473 17307
+ 17306 17308
= 17303 17309
+ 16280 17305
+ 17311 16280
+ 16265 17269
+ 17313 16258
+ 3116 17314
+ 17312 17315
+ 16286 17299
+ 17317 16286
+ 16265 17277
+ 17319 16250
+ 3655 17320
+ 17318 17321
= 17316 17322
imp 17323 11
imp 17310 17324
imp 17325 11
+ 17277 16250
+ 4070 17327
+ 668 17328
+ 17269 16258
+ 4473 17330
+ 678 17331
= 17329 17332
+ 16258 17277
+ 17334 16250
+ 3116 17335
+ 684 17336
+ 16250 17269
+ 17338 16258
+ 3655 17339
+ 690 17340
= 17337 17341
imp 17342 11
imp 17333 17343
imp 17344 11
+ 699 710
+ 17346 16344
+ 17347 4109
+ 17346 16339
+ 17349 641
= 17348 17350
+ 699 16853
+ 16333 17352
+ 17353 16344
+ 17354 3155
* 601 394
+ 17356 710
+ 16333 17357
+ 17358 16339
+ 17359 3694
= 17355 17360
imp 17361 11
imp 17351 17362
imp 17363 11
* 313 313
+ 17365 16862
+ 17366 16357
+ 17367 19
* 311 313
+ 17369 16942
+ 17370 16353
+ 17371 16
= 17368 17372
* 318 313
+ 17374 16871
+ 16426 17375
+ 17376 16357
+ 17377 24
* 316 313
+ 17379 16866
+ 16433 17380
+ 17381 16353
+ 17382 22
= 17378 17383
imp 17384 11
imp 17373 17385
imp 17386 11
* 16 313
+ 17388 16889
+ 17389 16390
+ 17390 116
* 19 313
+ 17392 16885
+ 17393 16385
+ 17394 394
= 17391 17395
* 22 313
+ 17397 16899
+ 16376 17398
+ 17399 16390
+ 17400 126
* 24 313
+ 17402 16894
+ 16380 17403
+ 17404 16385
+ 17405 119
= 17401 17406
imp 17407 11
imp 17396 17408
imp 17409 11
imp 17410 11
imp 17387 17411
imp 17412 11
imp 17413 11
all 17414
imp 17415 11
imp 17416 11
all 17417
imp 17418 11
imp 17419 11
all 17420
imp 17421 11
imp 17422 11
all 17423
imp 17424 11
* 0 313
+ 17426 16923
+ 17427 16419
* 93 17428
* 3 313
* 0 311
+ 17430 17431
+ 17432 16414
* 91 17433
+ 17429 17434
* 0 318
+ 17436 16933
* 6 313
+ 17438 16935
+ 17437 17439
+ 17440 16419
* 96 17441
* 0 316
+ 16928 17443
* 8 313
+ 17445 16927
+ 17444 17446
+ 17447 16414
* 98 17448
+ 17442 17449
+ 17435 17450
* 749 116
+ 17452 4524
+ 3703 3178
+ 17453 17454
+ 17451 17455
* 91 17428
* 93 17433
+ 17457 17458
* 98 17441
* 96 17448
+ 17460 17461
+ 17459 17462
* 2608 116
+ 17464 4122
+ 3164 3717
+ 17465 17466
+ 17463 17467
= 17456 17468
* 93 17441
* 91 17448
+ 17470 17471
* 98 17428
* 96 17433
+ 17473 17474
+ 17472 17475
+ 17476 17450
+ 4118 4534
* 763 116
+ 17479 3707
+ 17478 17480
+ 17481 17454
+ 17477 17482
* 91 17441
* 93 17448
+ 17484 17485
* 96 17428
* 98 17433
+ 17487 17488
+ 17486 17489
+ 17490 17462
+ 4520 4132
* 743 116
+ 17493 3168
+ 17492 17494
+ 17495 17466
+ 17491 17496
= 17483 17497
imp 17498 11
imp 17469 17499
imp 17500 11
imp 115 11
* 116 37
+ 17503 17047
+ 17504 16552
+ 17505 384
+ 17506 1
* 119 37
+ 17508 17042
+ 17509 16546
+ 17510 393
+ 17511 18
= 17507 17512
* 126 37
+ 17514 17059
+ 16535 17515
+ 17516 16552
+ 17517 404
+ 17518 1
* 123 37
+ 17520 17053
+ 16540 17521
+ 17522 16546
+ 17523 414
+ 17524 1
= 17519 17525
imp 17526 11
imp 17513 17527
imp 17528 11
imp 17529 11
all 17530
imp 17531 11
imp 17532 11
all 17533
imp 17534 11
imp 17535 11
all 17536
imp 17537 11
imp 17538 11
all 17539
imp 17540 11
imp 17541 11
all 17542
imp 17543 11
imp 17544 11
all 17545
imp 17546 11
imp 17547 11
all 17548
imp 17549 11
imp 17550 11
all 17551
imp 17552 11
+ 17505 481
+ 17554 1
+ 17510 489
+ 17556 18
= 17555 17557
+ 17517 499
+ 17559 1
+ 17523 508
+ 17561 1
= 17560 17562
imp 17563 11
imp 17558 17564
imp 17565 11
imp 17566 11
all 17567
imp 17568 11
imp 17569 11
all 17570
imp 17571 11
imp 17572 11
all 17573
imp 17574 11
imp 17575 11
all 17576
imp 17577 11
imp 17578 11
all 17579
imp 17580 11
imp 17581 11
all 17582
imp 17583 11
imp 17584 11
all 17585
imp 17586 11
imp 17587 11
all 17588
imp 17589 11
imp 1219 11
imp 15 17591
imp 17592 11
imp 17593 11
imp 3822 17594
imp 17595 11
imp 17596 11
imp 1075 17597
imp 17598 11
imp 17599 11
imp 17590 17600
imp 17601 11
imp 17602 11
imp 17553 17603
imp 17604 11
imp 17605 11
imp 986 17606
imp 17607 11
imp 17608 11
imp 17502 17609
imp 17610 11
imp 17611 11
imp 17501 17612
imp 17613 11
imp 17614 11
imp 17425 17615
imp 17616 11
imp 17617 11
imp 17364 17618
imp 17619 11
imp 17620 11
imp 17345 17621
imp 17622 11
imp 17623 11
imp 17326 17624
imp 17625 11
imp 17626 11
imp 17298 17627
imp 17628 11
imp 17629 2524
imp 17265 17630
imp 17258 17631
imp 17237 17632
all 17633
all 17634
all 17635
+ 651 1
= 17637 17232
imp 16724 11
imp 17638 17639
imp 17640 11
imp 17641 11
+ 6628 1
+ 6624 18
= 17643 17644
+ 6639 1
+ 6634 1
= 17646 17647
imp 17648 11
imp 17645 17649
imp 17650 11
imp 17651 11
all 17652
imp 17653 11
imp 17654 11
all 17655
imp 17656 11
imp 17657 11
all 17658
imp 17659 11
imp 17660 11
all 17661
imp 17662 11
+ 9883 9900
+ 17664 9084
+ 17665 1
+ 9888 9893
+ 17667 9089
+ 17668 24
= 17666 17669
+ 16091 17273
+ 17671 16765
* 1 42
+ 17673 17276
+ 17674 16775
+ 4473 17675
+ 17672 17676
* 607 70
+ 17678 615
+ 17679 16757
* 18 42
+ 17681 17268
+ 17682 16775
+ 4895 17683
+ 17680 17684
= 17677 17685
+ 16757 17671
+ 17687 16765
+ 17673 17268
+ 16760 17689
+ 17690 16775
+ 3655 17691
+ 17688 17692
+ 16765 17679
+ 17694 16757
+ 16768 17689
+ 17696 16775
+ 4070 17697
+ 17695 17698
= 17693 17699
imp 17700 11
imp 17686 17701
imp 17702 11
+ 619 17304
+ 17704 16790
+ 17689 16768
+ 4473 17706
+ 17705 17707
+ 642 599
+ 17709 16796
+ 17689 16760
+ 4895 17711
+ 17710 17712
= 17708 17713
+ 16790 17709
+ 17715 16790
+ 16775 17674
+ 17717 16768
+ 3655 17718
+ 17716 17719
+ 16796 17704
+ 17721 16796
+ 16775 17682
+ 17723 16760
+ 4070 17724
+ 17722 17725
= 17720 17726
imp 17727 11
imp 17714 17728
imp 17729 11
+ 17682 16760
+ 4473 17731
+ 1495 17732
+ 17674 16768
+ 4895 17734
+ 1502 17735
= 17733 17736
+ 16768 17682
+ 17738 16760
+ 3655 17739
+ 1508 17740
+ 16760 17674
+ 17742 16768
+ 4070 17743
+ 1514 17744
= 17741 17745
imp 17746 11
imp 17737 17747
imp 17748 11
+ 676 699
+ 17750 16854
+ 17751 641
+ 17750 16849
+ 17753 651
= 17752 17754
+ 676 17356
+ 16843 17756
+ 17757 16854
+ 17758 3694
* 601 316
+ 17760 699
+ 16843 17761
+ 17762 16849
+ 17763 4109
= 17759 17764
imp 17765 11
imp 17755 17766
imp 17767 11
* 8 8
+ 17769 17365
+ 17770 16867
+ 17771 19
* 313 8
+ 17773 17445
+ 17774 16863
+ 17775 16
= 17772 17776
* 311 8
+ 17778 17374
+ 16936 17779
+ 17780 16867
+ 17781 24
* 318 8
+ 17783 17369
+ 16943 17784
+ 17785 16863
+ 17786 22
= 17782 17787
imp 17788 11
imp 17777 17789
imp 17790 11
+ 1106 17392
+ 17792 16900
+ 17793 116
+ 1096 17388
+ 17795 16895
+ 17796 405
= 17794 17797
+ 1080 17402
+ 16886 17799
+ 17800 16900
+ 17801 126
+ 1089 17397
+ 16890 17803
+ 17804 16895
+ 17805 119
= 17802 17806
imp 17807 11
imp 17798 17808
imp 17809 11
imp 17810 11
imp 17791 17811
imp 17812 11
imp 17813 11
all 17814
imp 17815 11
imp 17816 11
all 17817
imp 17818 11
imp 17819 11
all 17820
imp 17821 11
imp 17822 11
all 17823
imp 17824 11
* 96 8
+ 17826 17426
+ 17827 16929
* 70 17828
* 0 8
* 96 313
+ 17830 17831
+ 17832 16924
* 93 17833
+ 17829 17834
* 96 311
+ 17836 17436
* 3 8
+ 17838 17438
+ 17837 17839
+ 17840 16929
* 98 17841
* 96 318
+ 17431 17843
* 6 8
+ 17845 17430
+ 17844 17846
+ 17847 16924
* 91 17848
+ 17842 17849
+ 17835 17850
* 2608 123
+ 17852 4946
+ 17853 16988
+ 17851 17854
* 93 17828
* 70 17833
+ 17856 17857
* 91 17841
* 98 17848
+ 17859 17860
+ 17858 17861
* 3155 123
+ 17863 4524
+ 17864 16974
+ 17862 17865
= 17855 17866
* 70 17841
* 93 17848
+ 17868 17869
* 91 17828
* 98 17833
+ 17871 17872
+ 17870 17873
+ 17874 17850
+ 4520 4956
+ 16440 4122
+ 17876 17877
+ 17878 16988
+ 17875 17879
* 93 17841
* 70 17848
+ 17881 17882
* 98 17828
* 91 17833
+ 17884 17885
+ 17883 17886
+ 17887 17861
+ 4942 4534
* 749 123
+ 17890 3707
+ 17889 17891
+ 17892 16974
+ 17888 17893
= 17880 17894
imp 17895 11
imp 17867 17896
imp 17897 11
imp 2100 11
+ 176 17508
+ 17900 17060
+ 17901 2288
+ 17902 1
+ 158 17503
+ 17904 17054
+ 17905 2292
+ 17906 18
= 17903 17907
+ 128 17520
+ 17043 17909
+ 17910 17060
+ 17911 2298
+ 17912 1
+ 144 17514
+ 17048 17914
+ 17915 17054
+ 17916 2303
+ 17917 1
= 17913 17918
imp 17919 11
imp 17908 17920
imp 17921 11
imp 17922 11
all 17923
imp 17924 11
imp 17925 11
all 17926
imp 17927 11
imp 17928 11
all 17929
imp 17930 11
imp 17931 11
all 17932
imp 17933 11
imp 17934 11
all 17935
imp 17936 11
imp 17937 11
all 17938
imp 17939 11
imp 17940 11
all 17941
imp 17942 11
imp 17943 11
all 17944
imp 17945 11
+ 17901 1783
+ 17947 1
+ 17905 1792
+ 17949 18
= 17948 17950
+ 17911 1804
+ 17952 1
+ 17916 1815
+ 17954 1
= 17953 17955
imp 17956 11
imp 17951 17957
imp 17958 11
imp 17959 11
all 17960
imp 17961 11
imp 17962 11
all 17963
imp 17964 11
imp 17965 11
all 17966
imp 17967 11
imp 17968 11
all 17969
imp 17970 11
imp 17971 11
all 17972
imp 17973 11
imp 17974 11
all 17975
imp 17976 11
imp 17977 11
all 17978
imp 17979 11
imp 17980 11
all 17981
imp 17982 11
imp 1960 11
imp 1954 17984
imp 17985 11
imp 17986 11
imp 4238 17987
imp 17988 11
imp 17989 11
imp 1845 17990
imp 17991 11
imp 17992 11
imp 17983 17993
imp 17994 11
imp 17995 11
imp 17946 17996
imp 17997 11
imp 17998 11
imp 1754 17999
imp 18000 11
imp 18001 11
imp 17899 18002
imp 18003 11
imp 18004 11
imp 17898 18005
imp 18006 11
imp 18007 11
imp 17825 18008
imp 18009 11
imp 18010 11
imp 17768 18011
imp 18012 11
imp 18013 11
imp 17749 18014
imp 18015 11
imp 18016 11
imp 17730 18017
imp 18018 11
imp 18019 11
imp 17703 18020
imp 18021 11
imp 18022 2524
imp 17670 18023
imp 17663 18024
imp 17642 18025
all 18026
all 18027
all 18028
all 18029
+ 614 1
= 18031 17637
imp 17233 11
imp 18032 18033
imp 18034 11
imp 18035 11
+ 7064 1
+ 7060 18
= 18037 18038
+ 7075 1
+ 7070 1
= 18040 18041
imp 18042 11
imp 18039 18043
imp 18044 11
imp 18045 11
all 18046
imp 18047 11
imp 18048 11
all 18049
imp 18050 11
imp 18051 11
all 18052
imp 18053 11
imp 18054 11
all 18055
imp 18056 11
+ 10300 10317
+ 18058 9499
+ 18059 1
+ 10305 10310
+ 18061 9504
+ 18062 24
= 18060 18063
+ 16249 17678
+ 18065 17274
+ 1456 17681
+ 18067 17284
+ 4895 18068
+ 18066 18069
* 607 72
+ 18071 16091
+ 18072 17266
+ 1474 17673
+ 18074 17284
+ 5315 18075
+ 18073 18076
= 18070 18077
+ 17266 18065
+ 18079 17274
+ 1456 17673
+ 17269 18081
+ 18082 17284
+ 4070 18083
+ 18080 18084
+ 17274 18072
+ 18086 17266
+ 17277 18081
+ 18088 17284
+ 4473 18089
+ 18087 18090
= 18085 18091
imp 18092 11
imp 18078 18093
imp 18094 11
+ 643 17299
+ 18081 17277
+ 4895 18097
+ 18096 18098
+ 653 17305
+ 18081 17269
+ 5315 18101
+ 18100 18102
= 18099 18103
+ 17299 653
+ 18105 17299
+ 17284 18067
+ 18107 17277
+ 4070 18108
+ 18106 18109
+ 17305 643
+ 18111 17305
+ 17284 18074
+ 18113 17269
+ 4473 18114
+ 18112 18115
= 18110 18116
imp 18117 11
imp 18104 18118
imp 18119 11
+ 18074 17269
+ 4895 18121
+ 16281 18122
+ 18067 17277
+ 5315 18124
+ 16287 18125
= 18123 18126
+ 17277 18074
+ 18128 17269
+ 4070 18129
+ 16293 18130
+ 17269 18067
+ 18132 17277
+ 4473 18133
+ 16299 18134
= 18131 18135
imp 18136 11
imp 18127 18137
imp 18138 11
+ 665 676
+ 17356 745
+ 18140 18141
+ 18142 651
+ 699 739
+ 18140 18144
+ 18145 614
= 18143 18146
+ 699 745
+ 665 17760
+ 18148 18149
+ 18150 18141
+ 18151 4109
* 601 318
+ 18153 676
+ 18148 18154
+ 18155 18144
+ 18156 641
= 18152 18157
imp 18158 11
imp 18147 18159
imp 18160 11
+ 2013 17769
* 415 313
+ 18163 879
+ 18162 18164
+ 18165 19
* 8 6
+ 18167 17845
+ 17365 780
+ 18168 18169
+ 18170 16
= 18166 18171
+ 17438 1662
* 313 6
* 415 8
+ 18174 18175
+ 18173 18176
+ 18177 18164
+ 18178 24
* 6 415
+ 17445 18180
* 415 6
+ 18182 17773
+ 18181 18183
+ 18184 18169
+ 18185 22
= 18179 18186
imp 18187 11
imp 18172 18188
imp 18189 11
+ 17402 819
+ 1097 18191
+ 18192 116
+ 17397 811
+ 1107 18194
+ 18195 405
= 18193 18196
+ 17388 834
+ 18198 1090
+ 18199 18191
+ 18200 126
+ 17392 825
+ 18202 1081
+ 18203 18194
+ 18204 119
= 18201 18205
imp 18206 11
imp 18197 18207
imp 18208 11
imp 18209 11
imp 18190 18210
imp 18211 11
imp 18212 11
all 18213
imp 18214 11
imp 18215 11
all 18216
imp 18217 11
imp 18218 11
all 18219
imp 18220 11
imp 18221 11
all 18222
imp 18223 11
* 98 6
+ 18225 17826
+ 18226 17432
* 72 18227
* 98 8
+ 2009 18229
+ 18230 17427
* 70 18231
+ 18228 18232
* 98 313
+ 18234 17836
+ 2021 17838
+ 18235 18236
+ 18237 17432
* 91 18238
* 98 311
+ 17831 18240
+ 2025 17830
+ 18241 18242
+ 18243 17427
* 93 18244
+ 18239 18245
+ 18233 18246
+ 17863 5366
+ 18248 17492
+ 18247 18249
* 70 18227
* 72 18231
+ 18251 18252
* 93 18238
* 91 18244
+ 18254 18255
+ 18253 18256
* 3694 123
+ 18258 4946
+ 18259 17478
+ 18257 18260
= 18250 18261
* 72 18238
* 70 18244
+ 18263 18264
* 93 18227
* 91 18231
+ 18266 18267
+ 18265 18268
+ 18269 18246
+ 4942 5376
+ 17890 4524
+ 18271 18272
+ 18273 17492
+ 18270 18274
* 70 18238
* 72 18244
+ 18276 18277
* 91 18227
* 93 18231
+ 18279 18280
+ 18278 18281
+ 18282 18256
+ 5362 4956
+ 17852 4122
+ 18284 18285
+ 18286 17478
+ 18283 18287
= 18275 18288
imp 18289 11
imp 18262 18290
imp 18291 11
imp 2802 11
+ 159 17521
+ 18294 2975
+ 18295 1
+ 177 17515
+ 18297 2977
+ 18298 18
= 18296 18299
+ 17504 145
+ 18301 17521
+ 18302 2981
+ 18303 1
+ 17509 129
+ 18305 17515
+ 18306 2984
+ 18307 1
= 18304 18308
imp 18309 11
imp 18300 18310
imp 18311 11
imp 18312 11
all 18313
imp 18314 11
imp 18315 11
all 18316
imp 18317 11
imp 18318 11
all 18319
imp 18320 11
imp 18321 11
all 18322
imp 18323 11
imp 18324 11
all 18325
imp 18326 11
imp 18327 11
all 18328
imp 18329 11
imp 18330 11
all 18331
imp 18332 11
imp 18333 11
all 18334
imp 18335 11
+ 18294 3028
+ 18337 1
+ 18297 3030
+ 18339 18
= 18338 18340
+ 18302 3034
+ 18342 1
+ 18306 3037
+ 18344 1
= 18343 18345
imp 18346 11
imp 18341 18347
imp 18348 11
imp 18349 11
all 18350
imp 18351 11
imp 18352 11
all 18353
imp 18354 11
imp 18355 11
all 18356
imp 18357 11
imp 18358 11
all 18359
imp 18360 11
imp 18361 11
all 18362
imp 18363 11
imp 18364 11
all 18365
imp 18366 11
imp 18367 11
all 18368
imp 18369 11
imp 18370 11
all 18371
imp 18372 11
imp 16674 11
imp 2737 18374
imp 18375 11
imp 18376 11
imp 4640 18377
imp 18378 11
imp 18379 11
imp 16584 18380
imp 18381 11
imp 18382 11
imp 18373 18383
imp 18384 11
imp 18385 11
imp 18336 18386
imp 18387 11
imp 18388 11
imp 16511 18389
imp 18390 11
imp 18391 11
imp 18293 18392
imp 18393 11
imp 18394 11
imp 18292 18395
imp 18396 11
imp 18397 11
imp 18224 18398
imp 18399 11
imp 18400 11
imp 18161 18401
imp 18402 11
imp 18403 11
imp 18139 18404
imp 18405 11
imp 18406 11
imp 18120 18407
imp 18408 11
imp 18409 11
imp 18095 18410
imp 18411 11
imp 18412 2524
imp 18064 18413
imp 18057 18414
imp 18036 18415
all 18416
all 18417
all 18418
all 18419
all 18420
+ 631 1
= 18422 18031
imp 17638 11
imp 18423 18424
imp 18425 11
imp 18426 11
+ 7500 1
+ 7496 18
= 18428 18429
+ 7511 1
+ 7506 1
= 18431 18432
imp 18433 11
imp 18430 18434
imp 18435 11
imp 18436 11
all 18437
imp 18438 11
imp 18439 11
all 18440
imp 18441 11
imp 18442 11
all 18443
imp 18444 11
imp 18445 11
all 18446
imp 18447 11
+ 10710 10727
+ 18449 9883
+ 18450 1
+ 10715 10720
+ 18452 9888
+ 18453 24
= 18451 18454
+ 16759 18071
+ 18456 17679
+ 1475 17689
+ 5315 18458
+ 18457 18459
* 607 65
+ 18461 16249
+ 18462 17671
+ 1484 17689
+ 5744 18464
+ 18463 18465
= 18460 18466
+ 17671 18456
+ 18468 17679
+ 17674 1457
+ 18470 17689
+ 4473 18471
+ 18469 18472
+ 17679 18462
+ 18474 17671
+ 17682 1457
+ 18476 17689
+ 4895 18477
+ 18475 18478
= 18473 18479
imp 18480 11
imp 18467 18481
imp 18482 11
+ 16103 17704
+ 1457 17682
+ 5315 18485
+ 18484 18486
+ 16109 17709
+ 1457 17674
+ 5744 18489
+ 18488 18490
= 18487 18491
+ 17704 16109
+ 18493 17704
+ 17689 1475
+ 18495 17682
+ 4473 18496
+ 18494 18497
+ 17709 16103
+ 18499 17709
+ 17689 1484
+ 18501 17674
+ 4895 18502
+ 18500 18503
= 18498 18504
imp 18505 11
imp 18492 18506
imp 18507 11
+ 1484 17674
+ 5315 18509
+ 16791 18510
+ 1475 17682
+ 5744 18512
+ 16797 18513
= 18511 18514
+ 17682 1484
+ 18516 17674
+ 4473 18517
+ 16803 18518
+ 17674 1475
+ 18520 17682
+ 4895 18521
+ 16809 18522
= 18519 18523
imp 18524 11
imp 18515 18525
imp 18526 11
+ 673 665
+ 18528 1553
+ 18529 614
+ 18528 1556
+ 18531 631
= 18530 18532
+ 673 18153
+ 1560 18534
+ 18535 1553
+ 18536 641
* 601 311
+ 18538 665
+ 1560 18539
+ 18540 1556
+ 18541 651
= 18537 18542
imp 18543 11
imp 18533 18544
imp 18545 11
+ 2014 1576
+ 18547 19
+ 2026 1581
+ 18549 16
= 18548 18550
* 3 385
+ 18552 18180
* 385 3
+ 18554 18182
+ 18553 18555
+ 18556 1576
+ 18557 24
* 3 415
+ 16430 18559
* 415 3
* 385 6
+ 18561 18562
+ 18560 18563
+ 18564 1581
+ 18565 22
= 18558 18566
imp 18567 11
imp 18551 18568
imp 18569 11
+ 1857 1603
+ 18571 116
+ 1863 1608
+ 18573 405
= 18572 18574
+ 1612 1852
+ 18576 1603
+ 18577 126
+ 1618 1847
+ 18579 1608
+ 18580 119
= 18578 18581
imp 18582 11
imp 18575 18583
imp 18584 11
imp 18585 11
imp 18570 18586
imp 18587 11
imp 18588 11
all 18589
imp 18590 11
imp 18591 11
all 18592
imp 18593 11
imp 18594 11
all 18595
imp 18596 11
imp 18597 11
all 18598
imp 18599 11
* 91 3
+ 18601 18225
+ 18602 17832
* 65 18603
* 98 3
* 91 6
+ 18605 18606
+ 18607 17827
* 72 18608
+ 18604 18609
* 91 8
+ 18611 18234
+ 18612 2022
+ 18613 17832
* 93 18614
* 91 313
+ 18229 18616
+ 18617 2010
+ 18618 17827
* 70 18619
+ 18615 18620
+ 18610 18621
+ 18258 5795
+ 18623 17889
+ 18622 18624
* 72 18603
* 65 18608
+ 18626 18627
* 70 18614
* 93 18619
+ 18629 18630
+ 18628 18631
* 4109 123
+ 18633 5366
+ 18634 17876
+ 18632 18635
= 18625 18636
* 65 18614
* 72 18619
+ 18638 18639
* 70 18603
* 93 18608
+ 18641 18642
+ 18640 18643
+ 18644 18621
+ 5362 5805
+ 18646 17853
+ 18647 17889
+ 18645 18648
* 72 18614
* 65 18619
+ 18650 18651
* 93 18603
* 70 18608
+ 18653 18654
+ 18652 18655
+ 18656 18631
+ 5791 5376
+ 18658 17864
+ 18659 17876
+ 18657 18660
= 18649 18661
imp 18662 11
imp 18637 18663
imp 18664 11
imp 3347 11
+ 2122 17914
+ 18667 3518
+ 18668 1
+ 2134 17909
+ 18670 3520
+ 18671 18
= 18669 18672
+ 17900 2113
+ 18674 17914
+ 18675 3524
+ 18676 1
+ 17904 2103
+ 18678 17909
+ 18679 3527
+ 18680 1
= 18677 18681
imp 18682 11
imp 18673 18683
imp 18684 11
imp 18685 11
all 18686
imp 18687 11
imp 18688 11
all 18689
imp 18690 11
imp 18691 11
all 18692
imp 18693 11
imp 18694 11
all 18695
imp 18696 11
imp 18697 11
all 18698
imp 18699 11
imp 18700 11
all 18701
imp 18702 11
imp 18703 11
all 18704
imp 18705 11
imp 18706 11
all 18707
imp 18708 11
+ 18667 3569
+ 18710 1
+ 18670 3571
+ 18712 18
= 18711 18713
+ 18675 3575
+ 18715 1
+ 18679 3578
+ 18717 1
= 18716 18718
imp 18719 11
imp 18714 18720
imp 18721 11
imp 18722 11
all 18723
imp 18724 11
imp 18725 11
all 18726
imp 18727 11
imp 18728 11
all 18729
imp 18730 11
imp 18731 11
all 18732
imp 18733 11
imp 18734 11
all 18735
imp 18736 11
imp 18737 11
all 18738
imp 18739 11
imp 18740 11
all 18741
imp 18742 11
imp 18743 11
all 18744
imp 18745 11
imp 17182 11
imp 3282 18747
imp 18748 11
imp 18749 11
imp 5062 18750
imp 18751 11
imp 18752 11
imp 17092 18753
imp 18754 11
imp 18755 11
imp 18746 18756
imp 18757 11
imp 18758 11
imp 18709 18759
imp 18760 11
imp 18761 11
imp 17019 18762
imp 18763 11
imp 18764 11
imp 18666 18765
imp 18766 11
imp 18767 11
imp 18665 18768
imp 18769 11
imp 18770 11
imp 18600 18771
imp 18772 11
imp 18773 11
imp 18546 18774
imp 18775 11
imp 18776 11
imp 18527 18777
imp 18778 11
imp 18779 11
imp 18508 18780
imp 18781 11
imp 18782 11
imp 18483 18783
imp 18784 11
imp 18785 2524
imp 18455 18786
imp 18448 18787
imp 18427 18788
all 18789
all 18790
all 18791
all 18792
all 18793
all 18794
+ 2569 1
= 18796 18422
imp 18032 11
imp 18797 18798
imp 18799 11
imp 18800 11
+ 7936 1
+ 7932 18
= 18802 18803
+ 7947 1
+ 7942 1
= 18805 18806
imp 18807 11
imp 18804 18808
imp 18809 11
imp 18810 11
all 18811
imp 18812 11
imp 18813 11
all 18814
imp 18815 11
imp 18816 11
all 18817
imp 18818 11
imp 18819 11
all 18820
imp 18821 11
+ 11106 11123
+ 18823 10300
+ 18824 1
+ 11111 11116
+ 18826 10305
+ 18827 24
= 18825 18828
+ 17268 18461
+ 18830 18072
+ 1466 1483
+ 18832 18081
+ 5744 18833
+ 18831 18834
* 607 67
+ 18836 16759
+ 18837 18065
+ 1453 1455
+ 18839 18081
+ 6139 18840
+ 18838 18841
= 18835 18842
+ 18065 18830
+ 18844 18072
+ 1466 1455
+ 18067 18846
+ 18847 18081
+ 4895 18848
+ 18845 18849
+ 18072 18837
+ 18851 18065
+ 18074 18846
+ 18853 18081
+ 5315 18854
+ 18852 18855
= 18850 18856
imp 18857 11
imp 18843 18858
imp 18859 11
+ 617 643
+ 18846 18074
+ 5744 18862
+ 18861 18863
+ 634 653
+ 18846 18067
+ 6139 18866
+ 18865 18867
= 18864 18868
+ 643 634
+ 18870 643
+ 18081 18832
+ 18872 18074
+ 4895 18873
+ 18871 18874
+ 653 617
+ 18876 653
+ 18081 18839
+ 18878 18067
+ 5315 18879
+ 18877 18880
= 18875 18881
imp 18882 11
imp 18869 18883
imp 18884 11
+ 18839 18067
+ 5744 18886
+ 17300 18887
+ 18832 18074
+ 6139 18889
+ 17306 18890
= 18888 18891
+ 18074 18839
+ 18893 18067
+ 4895 18894
+ 17312 18895
+ 18067 18832
+ 18897 18074
+ 5315 18898
+ 17318 18899
= 18896 18900
imp 18901 11
imp 18892 18902
imp 18903 11
+ 662 736
+ 18905 1553
+ 18906 631
+ 18905 1556
+ 18908 2569
= 18907 18909
+ 662 759
+ 1560 18911
+ 18912 1553
+ 18913 651
* 601 313
+ 18915 736
+ 1560 18916
+ 18917 1556
+ 18918 614
= 18914 18919
imp 18920 11
imp 18910 18921
imp 18922 11
+ 2006 769
+ 18924 1576
+ 18925 19
* 394 0
* 0 394
+ 18927 18928
+ 18929 1581
+ 18930 16
= 18926 18931
* 0 385
+ 18933 786
* 385 0
+ 18935 789
+ 18934 18936
+ 18937 1576
+ 18938 24
* 0 415
+ 778 18940
* 415 0
+ 18942 777
+ 18941 18943
+ 18944 1581
+ 18945 22
= 18939 18946
imp 18947 11
imp 18932 18948
imp 18949 11
+ 1076 816
+ 18951 1603
+ 18952 116
+ 1085 808
+ 18954 1608
+ 18955 405
= 18953 18956
+ 1098 837
+ 1612 18958
+ 18959 1603
+ 18960 126
+ 1108 828
+ 1618 18962
+ 18963 1608
+ 18964 119
= 18961 18965
imp 18966 11
imp 18957 18967
imp 18968 11
imp 18969 11
imp 18950 18970
imp 18971 11
imp 18972 11
all 18973
imp 18974 11
imp 18975 11
all 18976
imp 18977 11
imp 18978 11
all 18979
imp 18980 11
imp 18981 11
all 18982
imp 18983 11
* 93 0
+ 18985 18601
+ 18986 18230
* 67 18987
* 91 0
* 93 3
+ 18989 18990
+ 18991 18226
* 65 18992
+ 18988 18993
* 93 6
+ 18995 18611
* 98 0
+ 18997 2020
+ 18996 18998
+ 18999 18230
* 70 19000
* 93 8
+ 18606 19002
+ 2018 18605
+ 19003 19004
+ 19005 18226
* 72 19006
+ 19001 19007
+ 18994 19008
+ 18633 6190
+ 19010 18284
+ 19009 19011
* 65 18987
* 67 18992
+ 19013 19014
* 72 19000
* 70 19006
+ 19016 19017
+ 19015 19018
* 641 123
+ 19020 5795
+ 19021 18271
+ 19019 19022
= 19012 19023
* 67 19000
* 65 19006
+ 19025 19026
* 72 18987
* 70 18992
+ 19028 19029
+ 19027 19030
+ 19031 19008
+ 5791 6200
+ 19033 18248
+ 19034 18284
+ 19032 19035
* 65 19000
* 67 19006
+ 19037 19038
* 70 18987
* 72 18992
+ 19040 19041
+ 19039 19042
+ 19043 19018
+ 6186 5805
+ 19045 18259
+ 19046 18271
+ 19044 19047
= 19036 19048
imp 19049 11
imp 19024 19050
imp 19051 11
+ 130 384
+ 19053 1
+ 146 393
+ 19055 18
= 19054 19056
+ 164 404
+ 19058 1
+ 182 414
+ 19060 1
= 19059 19061
imp 19062 11
imp 19057 19063
imp 19064 11
imp 19065 11
all 19066
imp 19067 11
imp 19068 11
all 19069
imp 19070 11
imp 19071 11
all 19072
imp 19073 11
imp 19074 11
all 19075
imp 19076 11
imp 19077 11
all 19078
imp 19079 11
imp 19080 11
all 19081
imp 19082 11
imp 19083 11
all 19084
imp 19085 11
imp 19086 11
all 19087
imp 19088 11
imp 15 11
imp 3822 19090
imp 19091 11
imp 19092 11
imp 5484 19093
imp 19094 11
imp 19095 11
imp 17553 19096
imp 19097 11
imp 19098 11
imp 19089 19099
imp 19100 11
imp 19101 11
imp 220 19102
imp 19103 11
imp 19104 11
imp 17502 19105
imp 19106 11
imp 19107 11
imp 90 19108
imp 19109 11
imp 19110 11
imp 19052 19111
imp 19112 11
imp 19113 11
imp 18984 19114
imp 19115 11
imp 19116 11
imp 18923 19117
imp 19118 11
imp 19119 11
imp 18904 19120
imp 19121 11
imp 19122 11
imp 18885 19123
imp 19124 11
imp 19125 11
imp 18860 19126
imp 19127 11
imp 19128 2524
imp 18829 19129
imp 18822 19130
imp 18801 19131
all 19132
all 19133
all 19134
all 19135
all 19136
all 19137
all 19138
+ 3116 1
= 19140 18796
imp 18423 11
imp 19141 19142
imp 19143 11
imp 19144 11
+ 8387 7504
+ 19146 1
+ 8382 7509
+ 19148 18
= 19147 19149
+ 8399 7499
+ 19151 7504
+ 19152 1
+ 8393 7495
+ 19154 7509
+ 19155 1
= 19153 19156
imp 19157 11
imp 19150 19158
imp 19159 11
imp 19160 11
all 19161
imp 19162 11
imp 19163 11
all 19164
imp 19165 11
imp 19166 11
all 19167
imp 19168 11
imp 19169 11
all 19170
imp 19171 11
+ 11453 11470
+ 19173 10710
+ 19174 1
+ 11458 11463
+ 19176 10715
+ 19177 24
= 19175 19178
+ 17673 18836
+ 19180 18462
+ 6139 1458
+ 19181 19182
* 607 42
+ 19184 17268
+ 19185 18456
+ 6575 1468
+ 19186 19187
= 19183 19188
+ 18456 19180
+ 19190 18462
+ 5315 1478
+ 19191 19192
+ 18462 19185
+ 19194 18456
+ 5744 1486
+ 19195 19196
= 19193 19197
imp 19198 11
imp 19189 19199
imp 19200 11
+ 16092 16103
+ 6139 1496
+ 19202 19203
+ 16098 16109
+ 6575 1503
+ 19205 19206
= 19204 19207
+ 16103 16098
+ 19209 16103
+ 5315 1510
+ 19210 19211
+ 16109 16092
+ 19213 16109
+ 5744 1516
+ 19214 19215
= 19212 19216
imp 19217 11
imp 19208 19218
imp 19219 11
+ 6139 1526
+ 17705 19221
+ 6575 1532
+ 17710 19223
= 19222 19224
+ 5315 1539
+ 17716 19226
+ 5744 1545
+ 17722 19228
= 19227 19229
imp 19230 11
imp 19225 19231
imp 19232 11
+ 1554 2569
+ 1557 3116
= 19234 19235
+ 1563 614
+ 1568 631
= 19237 19238
imp 19239 11
imp 19236 19240
imp 19241 11
* 70 96
+ 19243 18985
+ 19244 18607
* 42 19245
* 70 0
+ 463 19247
+ 19248 18602
* 67 19249
+ 19246 19250
* 70 3
+ 19252 18995
+ 454 18997
+ 19253 19254
+ 19255 18607
* 72 19256
* 70 6
+ 18990 19258
+ 440 18989
+ 19259 19260
+ 19261 18602
* 65 19262
+ 19257 19263
+ 19251 19264
+ 19020 6626
+ 19266 18658
+ 19265 19267
* 67 19245
* 42 19249
+ 19269 19270
* 65 19256
* 72 19262
+ 19272 19273
+ 19271 19274
* 651 123
+ 19276 6190
+ 19277 18646
+ 19275 19278
= 19268 19279
* 42 19256
* 67 19262
+ 19281 19282
* 65 19245
* 72 19249
+ 19284 19285
+ 19283 19286
+ 19287 19264
+ 6186 6636
+ 19289 18623
+ 19290 18658
+ 19288 19291
* 67 19256
* 42 19262
+ 19293 19294
* 72 19245
* 65 19249
+ 19296 19297
+ 19295 19298
+ 19299 19274
+ 6622 6200
+ 19301 18634
+ 19302 18646
+ 19300 19303
= 19292 19304
imp 19305 11
imp 19280 19306
imp 19307 11
+ 2104 2288
+ 19309 1
+ 2114 2292
+ 19311 18
= 19310 19312
+ 2126 2298
+ 19314 1
+ 2138 2303
+ 19316 1
= 19315 19317
imp 19318 11
imp 19313 19319
imp 19320 11
imp 19321 11
all 19322
imp 19323 11
imp 19324 11
all 19325
imp 19326 11
imp 19327 11
all 19328
imp 19329 11
imp 19330 11
all 19331
imp 19332 11
imp 19333 11
all 19334
imp 19335 11
imp 19336 11
all 19337
imp 19338 11
imp 19339 11
all 19340
imp 19341 11
imp 19342 11
all 19343
imp 19344 11
imp 1954 11
imp 4238 19346
imp 19347 11
imp 19348 11
imp 1380 19349
imp 19350 11
imp 19351 11
imp 17946 19352
imp 19353 11
imp 19354 11
imp 19345 19355
imp 19356 11
imp 19357 11
imp 2173 19358
imp 19359 11
imp 19360 11
imp 17899 19361
imp 19362 11
imp 19363 11
imp 2079 19364
imp 19365 11
imp 19366 11
imp 19308 19367
imp 19368 11
imp 19369 11
imp 1642 19370
imp 19371 11
imp 19372 11
imp 19242 19373
imp 19374 11
imp 19375 11
imp 19233 19376
imp 19377 11
imp 19378 11
imp 19220 19379
imp 19380 11
imp 19381 11
imp 19201 19382
imp 19383 11
imp 19384 2524
imp 19179 19385
imp 19172 19386
imp 19145 19387
all 19388
all 19389
all 19390
all 19391
all 19392
all 19393
all 19394
all 19395
+ 3655 1
= 19397 19140
imp 18797 11
imp 19398 19399
imp 19400 11
imp 19401 11
+ 8834 7940
+ 19403 1
+ 8830 7945
+ 19405 18
= 19404 19406
+ 8844 7935
+ 19408 7940
+ 19409 1
+ 8839 7931
+ 19411 7945
+ 19412 1
= 19410 19413
imp 19414 11
imp 19407 19415
imp 19416 11
imp 19417 11
all 19418
imp 19419 11
imp 19420 11
all 19421
imp 19422 11
imp 19423 11
all 19424
imp 19425 11
imp 19426 11
all 19427
imp 19428 11
+ 11838 11855
+ 19430 11106
+ 19431 1
+ 11843 11848
+ 19433 11111
+ 19434 24
= 19432 19435
+ 1456 19184
+ 19437 18837
* 1 124
+ 19439 1465
+ 19440 18846
+ 6575 19441
+ 19438 19442
* 607 46
+ 19444 17673
+ 19445 18830
* 18 124
+ 19447 1452
+ 19448 18846
+ 7011 19449
+ 19446 19450
= 19443 19451
+ 18830 19437
+ 19453 18837
+ 19439 1452
+ 18832 19455
+ 19456 18846
+ 5744 19457
+ 19454 19458
+ 18837 19445
+ 19460 18830
+ 18839 19455
+ 19462 18846
+ 6139 19463
+ 19461 19464
= 19459 19465
imp 19466 11
imp 19452 19467
imp 19468 11
+ 16250 617
+ 19455 18839
+ 6575 19471
+ 19470 19472
+ 16258 634
+ 19455 18832
+ 7011 19475
+ 19474 19476
= 19473 19477
+ 617 16258
+ 19479 617
+ 18846 19440
+ 19481 18839
+ 5744 19482
+ 19480 19483
+ 634 16250
+ 19485 634
+ 18846 19448
+ 19487 18832
+ 6139 19488
+ 19486 19489
= 19484 19490
imp 19491 11
imp 19478 19492
imp 19493 11
+ 599 712
+ 643 19495
+ 19448 18832
+ 6575 19497
+ 19496 19498
+ 17304 702
+ 653 19500
+ 19440 18839
+ 7011 19502
+ 19501 19503
= 19499 19504
+ 19495 653
+ 19506 19495
+ 18839 19448
+ 19508 18832
+ 5744 19509
+ 19507 19510
+ 19500 643
+ 19512 19500
+ 18832 19440
+ 19514 18839
+ 6139 19515
+ 19513 19516
= 19511 19517
imp 19518 11
imp 19505 19519
imp 19520 11
+ 1554 3116
+ 1557 3655
= 19522 19523
+ 1563 631
+ 1568 2569
= 19525 19526
imp 19527 11
imp 19524 19528
imp 19529 11
* 72 98
+ 19531 19243
* 93 415
+ 18989 19533
+ 19532 19534
* 46 19535
* 72 96
+ 2342 19537
* 91 415
+ 18985 19539
+ 19538 19540
* 42 19541
+ 19536 19542
* 72 0
* 70 415
+ 19544 19545
+ 19546 455
+ 19547 19534
* 65 19548
* 72 415
+ 19247 19550
+ 19551 464
+ 19552 19540
* 67 19553
+ 19549 19554
+ 19543 19555
+ 19276 7062
+ 19557 19045
+ 19556 19558
* 42 19535
* 46 19541
+ 19560 19561
* 67 19548
* 65 19553
+ 19563 19564
+ 19562 19565
* 614 123
+ 19567 6626
+ 19568 19033
+ 19566 19569
= 19559 19570
* 46 19548
* 42 19553
+ 19572 19573
* 67 19535
* 65 19541
+ 19575 19576
+ 19574 19577
+ 19578 19555
+ 6622 7072
+ 19580 19010
+ 19581 19045
+ 19579 19582
* 42 19548
* 46 19553
+ 19584 19585
* 65 19535
* 67 19541
+ 19587 19588
+ 19586 19589
+ 19590 19565
+ 7058 6636
+ 19592 19021
+ 19593 19033
+ 19591 19594
= 19583 19595
imp 19596 11
imp 19571 19597
imp 19598 11
= 1758 2786
imp 19600 11
imp 2784 19601
imp 19602 11
imp 19603 11
all 19604
imp 19605 11
imp 19606 11
all 19607
imp 19608 11
imp 19609 11
all 19610
imp 19611 11
imp 19612 11
all 19613
imp 19614 11
imp 19615 11
+ 410 1088
+ 167 19617
+ 2805 19618
+ 19619 1
+ 400 1079
+ 185 19621
+ 2813 19622
+ 19623 18
= 19620 19624
+ 378 1105
+ 19626 152
+ 19627 19617
+ 2823 19628
+ 19629 1
+ 387 1095
+ 19631 136
+ 19632 19621
+ 2833 19633
+ 19634 1
= 19630 19635
imp 19636 11
imp 19625 19637
imp 19638 11
imp 19639 11
all 19640
imp 19641 11
imp 19642 11
all 19643
imp 19644 11
imp 19645 11
all 19646
imp 19647 11
imp 19648 11
all 19649
imp 19650 11
imp 19651 11
all 19652
imp 19653 11
imp 19654 11
all 19655
imp 19656 11
imp 19657 11
all 19658
imp 19659 11
imp 19660 11
all 19661
imp 19662 11
+ 18294 19618
+ 19664 1
+ 18297 19622
+ 19666 18
= 19665 19667
+ 18302 19628
+ 19669 1
+ 18306 19633
+ 19671 1
= 19670 19672
imp 19673 11
imp 19668 19674
imp 19675 11
imp 19676 11
all 19677
imp 19678 11
imp 19679 11
all 19680
imp 19681 11
imp 19682 11
all 19683
imp 19684 11
imp 19685 11
all 19686
imp 19687 11
imp 19688 11
all 19689
imp 19690 11
imp 19691 11
all 19692
imp 19693 11
imp 19694 11
all 19695
imp 19696 11
imp 19697 11
all 19698
imp 19699 11
= 2 1223
imp 19701 11
imp 2733 19702
imp 19703 11
imp 19704 11
imp 19705 11
imp 4640 19706
imp 19707 11
imp 19708 11
imp 6311 19709
imp 19710 11
imp 19711 11
imp 19700 19712
imp 19713 11
imp 19714 11
imp 19663 19715
imp 19716 11
imp 19717 11
imp 2867 19718
imp 19719 11
imp 19720 11
imp 19616 19721
imp 19722 11
imp 19723 11
imp 2781 19724
imp 19725 11
imp 19726 11
imp 19599 19727
imp 19728 11
imp 19729 11
imp 1642 19730
imp 19731 11
imp 19732 11
imp 19530 19733
imp 19734 11
imp 19735 11
imp 19521 19736
imp 19737 11
imp 19738 11
imp 19494 19739
imp 19740 11
imp 19741 11
imp 19469 19742
imp 19743 11
imp 19744 2524
imp 19436 19745
imp 19429 19746
imp 19402 19747
all 19748
all 19749
all 19750
all 19751
all 19752
all 19753
all 19754
all 19755
all 19756
+ 4070 1
= 19758 19397
imp 19141 11
imp 19759 19760
imp 19761 11
imp 19762 11
+ 9282 8829
+ 19764 8393
+ 19765 1
+ 8833 9278
+ 19767 8399
+ 19768 18
= 19766 19769
+ 9292 8838
+ 19771 8387
+ 19772 8393
+ 19773 1
+ 8843 9287
+ 19775 8382
+ 19776 8399
+ 19777 1
= 19774 19778
imp 19779 11
imp 19770 19780
imp 19781 11
imp 19782 11
all 19783
imp 19784 11
imp 19785 11
all 19786
imp 19787 11
imp 19788 11
all 19789
imp 19790 11
imp 19791 11
all 19792
imp 19793 11
+ 12219 12236
+ 19795 11453
+ 19796 1
+ 12224 12229
+ 19798 11458
+ 19799 24
= 19797 19800
+ 1455 19444
+ 19802 19185
* 1 120
+ 19804 19447
+ 19805 1476
+ 7011 19806
+ 19803 19807
* 607 28
+ 19809 1456
+ 19810 19180
* 18 120
+ 19812 19439
+ 19813 1476
+ 7447 19814
+ 19811 19815
= 19808 19816
+ 19180 19802
+ 19818 19185
+ 19804 19439
+ 1454 19820
+ 19821 1476
+ 6139 19822
+ 19819 19823
+ 19185 19810
+ 19825 19180
+ 1467 19820
+ 19827 1476
+ 6575 19828
+ 19826 19829
= 19824 19830
imp 19831 11
imp 19817 19832
imp 19833 11
+ 16760 16092
+ 19820 1467
+ 7011 19836
+ 19835 19837
+ 16768 16098
+ 19820 1454
+ 7447 19840
+ 19839 19841
= 19838 19842
+ 16092 16768
+ 19844 16092
+ 1476 19805
+ 19846 1467
+ 6139 19847
+ 19845 19848
+ 16098 16760
+ 19850 16098
+ 1476 19813
+ 19852 1454
+ 6575 19853
+ 19851 19854
= 19849 19855
imp 19856 11
imp 19843 19857
imp 19858 11
+ 16103 1524
+ 19813 1454
+ 7011 19861
+ 19860 19862
+ 16109 1530
+ 19805 1467
+ 7447 19865
+ 19864 19866
= 19863 19867
+ 1524 16109
+ 19869 1524
+ 1467 19813
+ 19871 1454
+ 6139 19872
+ 19870 19873
+ 1530 16103
+ 19875 1530
+ 1454 19805
+ 19877 1467
+ 6575 19878
+ 19876 19879
= 19874 19880
imp 19881 11
imp 19868 19882
imp 19883 11
+ 1554 3655
+ 1557 4070
= 19885 19886
+ 1563 2569
+ 1568 3116
= 19888 19889
imp 19890 11
imp 19887 19891
imp 19892 11
* 65 91
+ 19894 19531
* 93 385
+ 19896 19545
+ 19895 19897
* 28 19898
* 65 98
+ 3017 19900
* 70 385
+ 19902 19533
+ 19901 19903
* 46 19904
+ 19899 19905
* 65 385
+ 19907 19550
+ 19908 2336
+ 19909 19897
* 67 19910
* 72 385
* 65 415
+ 19912 19913
+ 19914 2343
+ 19915 19903
* 42 19916
+ 19911 19917
+ 19906 19918
+ 19567 7498
+ 19920 19301
+ 19919 19921
* 46 19898
* 28 19904
+ 19923 19924
* 42 19910
* 67 19916
+ 19926 19927
+ 19925 19928
* 631 123
+ 19930 7062
+ 19931 19289
+ 19929 19932
= 19922 19933
* 28 19910
* 46 19916
+ 19935 19936
* 42 19898
* 67 19904
+ 19938 19939
+ 19937 19940
+ 19941 19918
+ 7058 7508
+ 19943 19266
+ 19944 19301
+ 19942 19945
* 46 19910
* 28 19916
+ 19947 19948
* 67 19898
* 42 19904
+ 19950 19951
+ 19949 19952
+ 19953 19928
+ 7494 7072
+ 19955 19277
+ 19956 19289
+ 19954 19957
= 19946 19958
imp 19959 11
imp 19934 19960
imp 19961 11
imp 3329 1761
imp 19963 11
imp 19964 11
all 19965
imp 19966 11
imp 19967 11
all 19968
imp 19969 11
imp 19970 11
all 19971
imp 19972 11
imp 19973 11
all 19974
imp 19975 11
imp 19976 11
+ 2127 1847
+ 3350 19978
+ 19979 1
+ 2139 1852
+ 3358 19981
+ 19982 18
= 19980 19983
+ 1857 2117
+ 19985 1847
+ 3368 19986
+ 19987 1
+ 1863 2107
+ 19989 1852
+ 3378 19990
+ 19991 1
= 19988 19992
imp 19993 11
imp 19984 19994
imp 19995 11
imp 19996 11
all 19997
imp 19998 11
imp 19999 11
all 20000
imp 20001 11
imp 20002 11
all 20003
imp 20004 11
imp 20005 11
all 20006
imp 20007 11
imp 20008 11
all 20009
imp 20010 11
imp 20011 11
all 20012
imp 20013 11
imp 20014 11
all 20015
imp 20016 11
imp 20017 11
all 20018
imp 20019 11
+ 18667 19978
+ 20021 1
+ 18670 19981
+ 20023 18
= 20022 20024
+ 18675 19986
+ 20026 1
+ 18679 19990
+ 20028 1
= 20027 20029
imp 20030 11
imp 20025 20031
imp 20032 11
imp 20033 11
all 20034
imp 20035 11
imp 20036 11
all 20037
imp 20038 11
imp 20039 11
all 20040
imp 20041 11
imp 20042 11
all 20043
imp 20044 11
imp 20045 11
all 20046
imp 20047 11
imp 20048 11
all 20049
imp 20050 11
imp 20051 11
all 20052
imp 20053 11
imp 20054 11
all 20055
imp 20056 11
imp 3278 1963
imp 20058 11
imp 20059 11
imp 20060 11
imp 5062 20061
imp 20062 11
imp 20063 11
imp 6748 20064
imp 20065 11
imp 20066 11
imp 20057 20067
imp 20068 11
imp 20069 11
imp 20020 20070
imp 20071 11
imp 20072 11
imp 3412 20073
imp 20074 11
imp 20075 11
imp 19977 20076
imp 20077 11
imp 20078 11
imp 3326 20079
imp 20080 11
imp 20081 11
imp 19962 20082
imp 20083 11
imp 20084 11
imp 1642 20085
imp 20086 11
imp 20087 11
imp 19893 20088
imp 20089 11
imp 20090 11
imp 19884 20091
imp 20092 11
imp 20093 11
imp 19859 20094
imp 20095 11
imp 20096 11
imp 19834 20097
imp 20098 11
imp 20099 2524
imp 19801 20100
imp 19794 20101
imp 19763 20102
all 20103
all 20104
all 20105
all 20106
all 20107
all 20108
all 20109
all 20110
all 20111
all 20112
+ 4473 1
= 20114 19758
imp 19398 11
imp 20115 20116
imp 20117 11
imp 20118 11
* 4473 16
+ 20120 9278
+ 20121 8839
+ 20122 1
* 4473 19
+ 9282 20124
+ 20125 8844
+ 20126 18
= 20123 20127
* 4473 22
+ 20129 9287
+ 20130 8834
+ 20131 8839
+ 20132 1
* 4473 24
+ 9292 20134
+ 20135 8830
+ 20136 8844
+ 20137 1
= 20133 20138
imp 20139 11
imp 20128 20140
imp 20141 11
imp 20142 11
all 20143
imp 20144 11
imp 20145 11
all 20146
imp 20147 11
imp 20148 11
all 20149
imp 20150 11
imp 20151 11
all 20152
imp 20153 11
+ 12581 12598
+ 20155 11838
+ 20156 1
+ 12586 12591
+ 20158 11843
+ 20159 24
= 20157 20160
+ 1466 19809
+ 20162 19445
* 1 117
+ 20164 19812
+ 20165 19455
+ 7447 20166
+ 20163 20167
* 607 37
+ 20169 1455
+ 20170 19437
* 18 117
+ 20172 19804
+ 20173 19455
+ 7883 20174
+ 20171 20175
= 20168 20176
+ 19437 20162
+ 20178 19445
+ 20164 19804
+ 19440 20180
+ 20181 19455
+ 6575 20182
+ 20179 20183
+ 19445 20170
+ 20185 19437
+ 19448 20180
+ 20187 19455
+ 7011 20188
+ 20186 20189
= 20184 20190
imp 20191 11
imp 20177 20192
imp 20193 11
+ 17269 16250
+ 20180 19448
+ 7447 20196
+ 20195 20197
+ 17277 16258
+ 20180 19440
+ 7883 20200
+ 20199 20201
= 20198 20202
+ 16250 17277
+ 20204 16250
+ 19455 20165
+ 20206 19448
+ 6575 20207
+ 20205 20208
+ 16258 17269
+ 20210 16258
+ 19455 20173
+ 20212 19440
+ 7011 20213
+ 20211 20214
= 20209 20215
imp 20216 11
imp 20203 20217
imp 20218 11
+ 615 709
+ 20220 1524
+ 20173 19440
+ 7447 20222
+ 20221 20223
+ 632 699
+ 20225 1530
+ 20165 19448
+ 7883 20227
+ 20226 20228
= 20224 20229
+ 1524 20225
+ 20231 1524
+ 19448 20173
+ 20233 19440
+ 6575 20234
+ 20232 20235
+ 1530 20220
+ 20237 1530
+ 19440 20165
+ 20239 19448
+ 7011 20240
+ 20238 20241
= 20236 20242
imp 20243 11
imp 20230 20244
imp 20245 11
+ 1554 4070
+ 1557 4473
= 20247 20248
+ 1563 3116
+ 1568 3655
= 20250 20251
imp 20252 11
imp 20249 20253
imp 20254 11
* 67 93
* 65 394
+ 20256 20257
+ 19902 19550
+ 20258 20259
* 37 20260
* 67 394
+ 3558 20262
+ 19912 19545
+ 20263 20264
* 28 20265
+ 20261 20266
* 67 385
+ 20268 19913
* 70 394
+ 3010 20270
+ 20269 20271
+ 20272 20259
* 42 20273
* 67 415
+ 19907 20275
* 72 394
+ 2329 20277
+ 20276 20278
+ 20279 20264
* 46 20280
+ 20274 20281
+ 20267 20282
+ 19930 7934
+ 20284 19592
+ 20283 20285
* 28 20260
* 37 20265
+ 20287 20288
* 46 20273
* 42 20280
+ 20290 20291
+ 20289 20292
* 2569 123
+ 20294 7498
+ 20295 19580
+ 20293 20296
= 20286 20297
* 37 20273
* 28 20280
+ 20299 20300
* 46 20260
* 42 20265
+ 20302 20303
+ 20301 20304
+ 20305 20282
+ 7494 7944
+ 20307 19557
+ 20308 19592
+ 20306 20309
* 28 20273
* 37 20280
+ 20311 20312
* 42 20260
* 46 20265
+ 20314 20315
+ 20313 20316
+ 20317 20292
+ 7930 7508
+ 20319 19568
+ 20320 19580
+ 20318 20321
= 20310 20322
imp 20323 11
imp 20298 20324
imp 20325 11
= 1755 68
imp 20327 1761
imp 20328 11
imp 20329 11
all 20330
imp 20331 11
imp 20332 11
all 20333
imp 20334 11
imp 20335 11
all 20336
imp 20337 11
imp 20338 11
all 20339
imp 20340 11
imp 20341 11
+ 131 1085
+ 20343 1847
+ 3847 20344
+ 20345 1
+ 147 1076
+ 20347 1852
+ 3855 20348
+ 20349 18
= 20346 20350
+ 168 1108
+ 1857 20352
+ 20353 1847
+ 3865 20354
+ 20355 1
+ 186 1098
+ 1863 20357
+ 20358 1852
+ 3875 20359
+ 20360 1
= 20356 20361
imp 20362 11
imp 20351 20363
imp 20364 11
imp 20365 11
all 20366
imp 20367 11
imp 20368 11
all 20369
imp 20370 11
imp 20371 11
all 20372
imp 20373 11
imp 20374 11
all 20375
imp 20376 11
imp 20377 11
all 20378
imp 20379 11
imp 20380 11
all 20381
imp 20382 11
imp 20383 11
all 20384
imp 20385 11
imp 20386 11
all 20387
imp 20388 11
+ 130 20344
+ 20390 1
+ 146 20348
+ 20392 18
= 20391 20393
+ 164 20354
+ 20395 1
+ 182 20359
+ 20397 1
= 20396 20398
imp 20399 11
imp 20394 20400
imp 20401 11
imp 20402 11
all 20403
imp 20404 11
imp 20405 11
all 20406
imp 20407 11
imp 20408 11
all 20409
imp 20410 11
imp 20411 11
all 20412
imp 20413 11
imp 20414 11
all 20415
imp 20416 11
imp 20417 11
all 20418
imp 20419 11
imp 20420 11
all 20421
imp 20422 11
imp 20423 11
all 20424
imp 20425 11
= 3817 1220
imp 20427 1963
imp 20428 11
imp 20429 11
imp 20430 11
imp 5484 20431
imp 20432 11
imp 20433 11
imp 7185 20434
imp 20435 11
imp 20436 11
imp 20426 20437
imp 20438 11
imp 20439 11
imp 20389 20440
imp 20441 11
imp 20442 11
imp 3909 20443
imp 20444 11
imp 20445 11
imp 20342 20446
imp 20447 11
imp 20448 11
imp 64 20449
imp 20450 11
imp 20451 11
imp 20326 20452
imp 20453 11
imp 20454 11
imp 1642 20455
imp 20456 11
imp 20457 11
imp 20255 20458
imp 20459 11
imp 20460 11
imp 20246 20461
imp 20462 11
imp 20463 11
imp 20219 20464
imp 20465 11
imp 20466 11
imp 20194 20467
imp 20468 11
imp 20469 2524
imp 20161 20470
imp 20154 20471
imp 20119 20472
all 20473
all 20474
all 20475
all 20476
all 20477
all 20478
all 20479
all 20480
all 20481
all 20482
all 20483
+ 4895 1
= 20485 20114
imp 19759 11
imp 20486 20487
imp 20488 11
imp 20489 11
* 4895 16
+ 20491 20124
+ 20492 19775
+ 20493 1
* 4895 19
+ 20120 20495
+ 20496 19771
+ 20497 18
= 20494 20498
* 4895 22
+ 20500 20134
+ 20501 19764
+ 20502 19775
+ 20503 1
* 4895 24
+ 20129 20505
+ 20506 19767
+ 20507 19771
+ 20508 1
= 20504 20509
imp 20510 11
imp 20499 20511
imp 20512 11
imp 20513 11
all 20514
imp 20515 11
imp 20516 11
all 20517
imp 20518 11
imp 20519 11
all 20520
imp 20521 11
imp 20522 11
all 20523
imp 20524 11
* 4895 3655
+ 12585 20526
+ 12887 20527
+ 20528 12219
+ 20529 1
+ 12900 12590
+ 12895 20531
+ 20532 12224
+ 20533 24
= 20530 20534
+ 1452 20169
+ 20536 19810
* 1 906
+ 20538 20172
+ 20539 19820
+ 7883 20540
+ 20537 20541
* 607 127
+ 20543 1466
+ 20544 19802
* 18 906
+ 20546 20164
+ 20547 19820
+ 8334 20548
+ 20545 20549
= 20542 20550
+ 19802 20536
+ 20552 19810
+ 20538 20164
+ 19805 20554
+ 20555 19820
+ 7011 20556
+ 20553 20557
+ 19810 20544
+ 20559 19802
+ 19813 20554
+ 20561 19820
+ 7447 20562
+ 20560 20563
= 20558 20564
imp 20565 11
imp 20551 20566
imp 20567 11
+ 17674 16760
+ 20554 19813
+ 7883 20570
+ 20569 20571
+ 17682 16768
+ 20554 19805
+ 8334 20574
+ 20573 20575
= 20572 20576
+ 16760 17682
+ 20578 16760
+ 19820 20539
+ 20580 19813
+ 7011 20581
+ 20579 20582
+ 16768 17674
+ 20584 16768
+ 19820 20547
+ 20586 19805
+ 7447 20587
+ 20585 20588
= 20583 20589
imp 20590 11
imp 20577 20591
imp 20592 11
+ 20547 19805
+ 7883 20594
+ 1525 20595
+ 20539 19813
+ 8334 20597
+ 1531 20598
= 20596 20599
+ 19813 20547
+ 20601 19805
+ 7011 20602
+ 1537 20603
+ 19805 20539
+ 20605 19813
+ 7447 20606
+ 1543 20607
= 20604 20608
imp 20609 11
imp 20600 20610
imp 20611 11
+ 1554 4473
+ 1557 4895
= 20613 20614
+ 1563 3655
+ 1568 4070
= 20616 20617
imp 20618 11
imp 20615 20619
imp 20620 11
* 42 316
+ 20622 20262
+ 20623 19914
* 127 20624
* 67 316
* 42 394
+ 20626 20627
+ 20628 19908
* 37 20629
+ 20625 20630
* 42 385
+ 20632 20275
* 65 316
+ 20634 20277
+ 20633 20635
+ 20636 19914
* 46 20637
* 42 415
+ 20268 20639
* 72 316
+ 20641 20257
+ 20640 20642
+ 20643 19908
* 28 20644
+ 20638 20645
+ 20631 20646
+ 20294 8386
+ 20648 19955
+ 20647 20649
* 37 20624
* 127 20629
+ 20651 20652
* 28 20637
* 46 20644
+ 20654 20655
+ 20653 20656
* 3116 123
+ 20658 7934
+ 20659 19943
+ 20657 20660
= 20650 20661
* 127 20637
* 37 20644
+ 20663 20664
* 28 20624
* 46 20629
+ 20666 20667
+ 20665 20668
+ 20669 20646
+ 7930 8398
+ 20671 19920
+ 20672 19955
+ 20670 20673
* 37 20637
* 127 20644
+ 20675 20676
* 46 20624
* 28 20629
+ 20678 20679
+ 20677 20680
+ 20681 20656
+ 8381 7944
+ 20683 19931
+ 20684 19943
+ 20682 20685
= 20674 20686
imp 20687 11
imp 20662 20688
imp 20689 11
+ 4263 1848
+ 20691 1
+ 4271 1853
+ 20693 18
= 20692 20694
+ 4281 1860
+ 20696 1
+ 4291 1866
+ 20698 1
= 20697 20699
imp 20700 11
imp 20695 20701
imp 20702 11
imp 20703 11
all 20704
imp 20705 11
imp 20706 11
all 20707
imp 20708 11
imp 20709 11
all 20710
imp 20711 11
imp 20712 11
all 20713
imp 20714 11
imp 20715 11
all 20716
imp 20717 11
imp 20718 11
all 20719
imp 20720 11
imp 20721 11
all 20722
imp 20723 11
imp 20724 11
all 20725
imp 20726 11
+ 2104 1848
+ 20728 1
+ 2114 1853
+ 20730 18
= 20729 20731
+ 2126 1860
+ 20733 1
+ 2138 1866
+ 20735 1
= 20734 20736
imp 20737 11
imp 20732 20738
imp 20739 11
imp 20740 11
all 20741
imp 20742 11
imp 20743 11
all 20744
imp 20745 11
imp 20746 11
all 20747
imp 20748 11
imp 20749 11
all 20750
imp 20751 11
imp 20752 11
all 20753
imp 20754 11
imp 20755 11
all 20756
imp 20757 11
imp 20758 11
all 20759
imp 20760 11
imp 20761 11
all 20762
imp 20763 11
imp 1380 1967
imp 20765 11
imp 20766 11
imp 7622 20767
imp 20768 11
imp 20769 11
imp 20764 20770
imp 20771 11
imp 20772 11
imp 20727 20773
imp 20774 11
imp 20775 11
imp 4325 20776
imp 20777 11
imp 20778 11
imp 1776 20779
imp 20780 11
imp 20781 11
imp 2057 20782
imp 20783 11
imp 20784 11
imp 20690 20785
imp 20786 11
imp 20787 11
imp 1642 20788
imp 20789 11
imp 20790 11
imp 20621 20791
imp 20792 11
imp 20793 11
imp 20612 20794
imp 20795 11
imp 20796 11
imp 20593 20797
imp 20798 11
imp 20799 11
imp 20568 20800
imp 20801 11
imp 20802 2524
imp 20535 20803
imp 20525 20804
imp 20490 20805
all 20806
all 20807
all 20808
all 20809
all 20810
all 20811
all 20812
all 20813
all 20814
all 20815
all 20816
all 20817
+ 5315 1
= 20819 20485
imp 20115 11
imp 20820 20821
imp 20822 11
imp 20823 11
* 5315 16
+ 20825 20495
+ 20826 20135
+ 20827 1
* 5315 19
+ 20491 20829
+ 20830 20130
+ 20831 18
= 20828 20832
* 5315 22
+ 20834 20505
+ 20835 20121
+ 20836 20135
+ 20837 1
* 5315 24
+ 20500 20839
+ 20840 20125
+ 20841 20130
+ 20842 1
= 20838 20843
imp 20844 11
imp 20833 20845
imp 20846 11
imp 20847 11
all 20848
imp 20849 11
imp 20850 11
all 20851
imp 20852 11
imp 20853 11
all 20854
imp 20855 11
imp 20856 11
all 20857
imp 20858 11
* 5315 4070
+ 12894 20860
+ 13191 20861
+ 20862 12581
+ 20863 1
* 5315 4473
+ 20865 12900
+ 13196 20866
+ 20867 12586
+ 20868 24
= 20864 20869
+ 19439 20543
+ 20871 20170
* 1 904
+ 20873 20546
+ 20874 20180
+ 8334 20875
+ 20872 20876
* 607 124
+ 20878 1452
+ 20879 20162
* 18 904
+ 20881 20538
+ 20882 20180
+ 8782 20883
+ 20880 20884
= 20877 20885
+ 20162 20871
+ 20887 20170
+ 20873 20538
+ 20165 20889
+ 20890 20180
+ 7447 20891
+ 20888 20892
+ 20170 20879
+ 20894 20162
+ 20173 20889
+ 20896 20180
+ 7883 20897
+ 20895 20898
= 20893 20899
imp 20900 11
imp 20886 20901
imp 20902 11
+ 17268 675
+ 18067 20904
+ 20889 20173
+ 8334 20906
+ 20905 20907
+ 17276 665
+ 18074 20909
+ 20889 20165
+ 8782 20911
+ 20910 20912
= 20908 20913
+ 20904 18074
+ 20915 20904
+ 20180 20874
+ 20917 20173
+ 7447 20918
+ 20916 20919
+ 20909 18067
+ 20921 20909
+ 20180 20882
+ 20923 20165
+ 7883 20924
+ 20922 20925
= 20920 20926
imp 20927 11
imp 20914 20928
imp 20929 11
+ 20882 20165
+ 8334 20931
+ 1525 20932
+ 20874 20173
+ 8782 20934
+ 1531 20935
= 20933 20936
+ 20173 20882
+ 20938 20165
+ 7447 20939
+ 1537 20940
+ 20165 20874
+ 20942 20173
+ 7883 20943
+ 1543 20944
= 20941 20945
imp 20946 11
imp 20937 20947
imp 20948 11
+ 1554 4895
+ 1557 5315
= 20950 20951
+ 1563 4070
+ 1568 4473
= 20953 20954
imp 20955 11
imp 20952 20956
imp 20957 11
* 46 316
+ 20959 20627
+ 892 20275
+ 20960 20961
* 124 20962
* 46 394
+ 20622 20964
+ 20268 873
+ 20965 20966
* 127 20967
+ 20963 20968
* 46 385
+ 20970 20639
+ 20626 882
+ 20971 20972
+ 20973 20961
* 28 20974
* 46 415
+ 20632 20976
+ 1664 20262
+ 20977 20978
+ 20979 20966
* 37 20980
+ 20975 20981
+ 20969 20982
+ 20658 8833
+ 20984 20319
+ 20983 20985
* 127 20962
* 124 20967
+ 20987 20988
* 37 20974
* 28 20980
+ 20990 20991
+ 20989 20992
* 3655 123
+ 20994 8386
+ 20995 20307
+ 20993 20996
= 20986 20997
* 124 20974
* 127 20980
+ 20999 21000
* 37 20962
* 28 20967
+ 21002 21003
+ 21001 21004
+ 21005 20982
+ 8381 8843
+ 21007 20284
+ 21008 20319
+ 21006 21009
* 127 20974
* 124 20980
+ 21011 21012
* 28 20962
* 37 20967
+ 21014 21015
+ 21013 21016
+ 21017 20992
+ 8829 8398
+ 21019 20295
+ 21020 20307
+ 21018 21021
= 21010 21022
imp 21023 11
imp 20998 21024
imp 21025 11
= 1736 2742
imp 21027 11
imp 2740 21028
imp 21029 11
imp 21030 11
all 21031
imp 21032 11
imp 21033 11
all 21034
imp 21035 11
imp 21036 11
all 21037
imp 21038 11
imp 21039 11
all 21040
imp 21041 11
imp 21042 11
+ 3876 486
+ 4667 21044
+ 4665 21045
+ 21046 1
+ 3866 478
+ 4675 21048
+ 4673 21049
+ 21050 18
= 21047 21051
+ 3848 501
+ 21053 4685
+ 21054 21044
+ 4683 21055
+ 21056 1
+ 3856 492
+ 21058 4695
+ 21059 21048
+ 4693 21060
+ 21061 1
= 21057 21062
imp 21063 11
imp 21052 21064
imp 21065 11
imp 21066 11
all 21067
imp 21068 11
imp 21069 11
all 21070
imp 21071 11
imp 21072 11
all 21073
imp 21074 11
imp 21075 11
all 21076
imp 21077 11
imp 21078 11
all 21079
imp 21080 11
imp 21081 11
all 21082
imp 21083 11
imp 21084 11
all 21085
imp 21086 11
imp 21087 11
all 21088
imp 21089 11
+ 4665 1848
+ 21091 1
+ 4673 1853
+ 21093 18
= 21092 21094
+ 4683 1860
+ 21096 1
+ 4693 1866
+ 21098 1
= 21097 21099
imp 21100 11
imp 21095 21101
imp 21102 11
imp 21103 11
all 21104
imp 21105 11
imp 21106 11
all 21107
imp 21108 11
imp 21109 11
all 21110
imp 21111 11
imp 21112 11
all 21113
imp 21114 11
imp 21115 11
all 21116
imp 21117 11
imp 21118 11
all 21119
imp 21120 11
imp 21121 11
all 21122
imp 21123 11
imp 21124 11
all 21125
imp 21126 11
+ 178 1155
+ 2804 21128
+ 21129 1848
+ 21130 1
+ 160 1146
+ 2812 21132
+ 21133 1853
+ 21134 18
= 21131 21135
+ 118 1172
+ 21137 2821
+ 21138 21128
+ 21139 1860
+ 21140 1
+ 140 1162
+ 21142 2831
+ 21143 21132
+ 21144 1866
+ 21145 1
= 21141 21146
imp 21147 11
imp 21136 21148
imp 21149 11
imp 21150 11
all 21151
imp 21152 11
imp 21153 11
all 21154
imp 21155 11
imp 21156 11
all 21157
imp 21158 11
imp 21159 11
all 21160
imp 21161 11
imp 21162 11
all 21163
imp 21164 11
imp 21165 11
all 21166
imp 21167 11
imp 21168 11
all 21169
imp 21170 11
imp 21171 11
all 21172
imp 21173 11
= 1372 1213
imp 21175 11
imp 6307 21176
imp 21177 11
imp 21178 11
imp 21179 1967
imp 21180 11
imp 21181 11
imp 8059 21182
imp 21183 11
imp 21184 11
imp 21174 21185
imp 21186 11
imp 21187 11
imp 21127 21188
imp 21189 11
imp 21190 11
imp 21090 21191
imp 21192 11
imp 21193 11
imp 1776 21194
imp 21195 11
imp 21196 11
imp 21043 21197
imp 21198 11
imp 21199 11
imp 21026 21200
imp 21201 11
imp 21202 11
imp 1642 21203
imp 21204 11
imp 21205 11
imp 20958 21206
imp 21207 11
imp 21208 11
imp 20949 21209
imp 21210 11
imp 21211 11
imp 20930 21212
imp 21213 11
imp 21214 11
imp 20903 21215
imp 21216 11
imp 21217 2524
imp 20870 21218
imp 20859 21219
imp 20824 21220
all 21221
all 21222
all 21223
all 21224
all 21225
all 21226
all 21227
all 21228
all 21229
all 21230
all 21231
all 21232
all 21233
+ 5744 1
= 21235 20819
imp 20486 11
imp 21236 21237
imp 21238 11
imp 21239 11
* 5744 16
+ 21241 20829
+ 21242 20506
+ 21243 1
* 5744 19
+ 20825 21245
+ 21246 20501
+ 21247 18
= 21244 21248
* 5744 22
+ 21250 20839
+ 21251 20492
+ 21252 20506
+ 21253 1
* 5744 24
+ 20834 21255
+ 21256 20496
+ 21257 20501
+ 21258 1
= 21254 21259
imp 21260 11
imp 21249 21261
imp 21262 11
imp 21263 11
all 21264
imp 21265 11
imp 21266 11
all 21267
imp 21268 11
imp 21269 11
all 21270
imp 21271 11
imp 21272 11
all 21273
imp 21274 11
+ 13474 13190
* 5744 4473
+ 13195 21277
+ 21276 21278
+ 21279 12887
+ 21280 1
* 5315 5744
* 5744 5315
+ 21282 21283
* 5744 4895
+ 21285 20865
+ 21284 21286
+ 21287 12895
+ 21288 24
= 21281 21289
+ 19804 20878
+ 21291 20544
* 1 899
+ 21293 20881
+ 21294 20554
+ 8782 21295
+ 21292 21296
* 607 120
+ 21298 19439
+ 21299 20536
* 18 899
+ 21301 20873
+ 21302 20554
+ 9231 21303
+ 21300 21304
= 21297 21305
+ 20536 21291
+ 21307 20544
+ 21293 20873
+ 20539 21309
+ 21310 20554
+ 7883 21311
+ 21308 21312
+ 20544 21299
+ 21314 20536
+ 20547 21309
+ 21316 20554
+ 8334 21317
+ 21315 21318
= 21313 21319
imp 21320 11
imp 21306 21321
imp 21322 11
+ 1475 1494
+ 21309 20547
+ 8782 21325
+ 21324 21326
+ 1484 1501
+ 21309 20539
+ 9231 21329
+ 21328 21330
= 21327 21331
+ 1494 1484
+ 21333 1494
+ 20554 21294
+ 21335 20547
+ 7883 21336
+ 21334 21337
+ 1501 1475
+ 21339 1501
+ 20554 21302
+ 21341 20539
+ 8334 21342
+ 21340 21343
= 21338 21344
imp 21345 11
imp 21332 21346
imp 21347 11
+ 21302 20539
+ 8782 21349
+ 1525 21350
+ 21294 20547
+ 9231 21352
+ 1531 21353
= 21351 21354
+ 20547 21302
+ 21356 20539
+ 7883 21357
+ 1537 21358
+ 20539 21294
+ 21360 20547
+ 8334 21361
+ 1543 21362
= 21359 21363
imp 21364 11
imp 21355 21365
imp 21366 11
+ 1554 5315
+ 1557 5744
= 21368 21369
+ 1563 4473
+ 1568 4895
= 21371 21372
imp 21373 11
imp 21370 21374
imp 21375 11
* 28 316
+ 21377 20964
+ 21378 1645
* 120 21379
* 28 394
+ 20959 21381
+ 21382 1651
* 124 21383
+ 21380 21384
* 28 385
+ 21386 20976
+ 21387 1658
+ 21388 1645
* 37 21389
* 28 415
+ 20970 21391
+ 21392 1665
+ 21393 1651
* 127 21394
+ 21390 21395
+ 21385 21396
+ 20994 9282
+ 21398 20683
+ 21397 21399
* 124 21379
* 120 21383
+ 21401 21402
* 127 21389
* 37 21394
+ 21404 21405
+ 21403 21406
* 4070 123
+ 21408 8833
+ 21409 20671
+ 21407 21410
= 21400 21411
* 120 21389
* 124 21394
+ 21413 21414
* 127 21379
* 37 21383
+ 21416 21417
+ 21415 21418
+ 21419 21396
+ 8829 9292
+ 21421 20648
+ 21422 20683
+ 21420 21423
* 124 21389
* 120 21394
+ 21425 21426
* 37 21379
* 127 21383
+ 21428 21429
+ 21427 21430
+ 21431 21406
+ 9278 8843
+ 21433 20659
+ 21434 20671
+ 21432 21435
= 21424 21436
imp 21437 11
imp 21412 21438
imp 21439 11
imp 3285 1739
imp 21441 11
imp 21442 11
all 21443
imp 21444 11
imp 21445 11
all 21446
imp 21447 11
imp 21448 11
all 21449
imp 21450 11
imp 21451 11
all 21452
imp 21453 11
imp 21454 11
+ 5089 1782
+ 5087 21456
+ 21457 1
+ 5097 1791
+ 5095 21459
+ 21460 18
= 21458 21461
+ 1801 5107
+ 21463 1782
+ 5105 21464
+ 21465 1
+ 1812 5117
+ 21467 1791
+ 5115 21468
+ 21469 1
= 21466 21470
imp 21471 11
imp 21462 21472
imp 21473 11
imp 21474 11
all 21475
imp 21476 11
imp 21477 11
all 21478
imp 21479 11
imp 21480 11
all 21481
imp 21482 11
imp 21483 11
all 21484
imp 21485 11
imp 21486 11
all 21487
imp 21488 11
imp 21489 11
all 21490
imp 21491 11
imp 21492 11
all 21493
imp 21494 11
imp 21495 11
all 21496
imp 21497 11
+ 5087 1848
+ 21499 1
+ 5095 1853
+ 21501 18
= 21500 21502
+ 5105 1860
+ 21504 1
+ 5115 1866
+ 21506 1
= 21505 21507
imp 21508 11
imp 21503 21509
imp 21510 11
imp 21511 11
all 21512
imp 21513 11
imp 21514 11
all 21515
imp 21516 11
imp 21517 11
all 21518
imp 21519 11
imp 21520 11
all 21521
imp 21522 11
imp 21523 11
all 21524
imp 21525 11
imp 21526 11
all 21527
imp 21528 11
imp 21529 11
all 21530
imp 21531 11
imp 21532 11
all 21533
imp 21534 11
+ 3349 1898
+ 21536 1848
+ 21537 1
+ 3357 1903
+ 21539 1853
+ 21540 18
= 21538 21541
+ 1908 3366
+ 21543 1898
+ 21544 1860
+ 21545 1
+ 1914 3376
+ 21547 1903
+ 21548 1866
+ 21549 1
= 21546 21550
imp 21551 11
imp 21542 21552
imp 21553 11
imp 21554 11
all 21555
imp 21556 11
imp 21557 11
all 21558
imp 21559 11
imp 21560 11
all 21561
imp 21562 11
imp 21563 11
all 21564
imp 21565 11
imp 21566 11
all 21567
imp 21568 11
imp 21569 11
all 21570
imp 21571 11
imp 21572 11
all 21573
imp 21574 11
imp 21575 11
all 21576
imp 21577 11
imp 6744 1957
imp 21579 11
imp 21580 11
imp 21581 1967
imp 21582 11
imp 21583 11
imp 8515 21584
imp 21585 11
imp 21586 11
imp 21578 21587
imp 21588 11
imp 21589 11
imp 21535 21590
imp 21591 11
imp 21592 11
imp 21498 21593
imp 21594 11
imp 21595 11
imp 1776 21596
imp 21597 11
imp 21598 11
imp 21455 21599
imp 21600 11
imp 21601 11
imp 21440 21602
imp 21603 11
imp 21604 11
imp 1642 21605
imp 21606 11
imp 21607 11
imp 21376 21608
imp 21609 11
imp 21610 11
imp 21367 21611
imp 21612 11
imp 21613 11
imp 21348 21614
imp 21615 11
imp 21616 11
imp 21323 21617
imp 21618 11
imp 21619 2524
imp 21290 21620
imp 21275 21621
imp 21240 21622
all 21623
all 21624
all 21625
all 21626
all 21627
all 21628
all 21629
all 21630
all 21631
all 21632
all 21633
all 21634
all 21635
all 21636
+ 6139 1
= 21638 21235
imp 20820 11
imp 21639 21640
imp 21641 11
imp 21642 11
* 6139 16
+ 21644 21245
+ 21645 20840
+ 21646 1
* 6139 19
+ 21241 21648
+ 21649 20835
+ 21650 18
= 21647 21651
* 6139 22
+ 21653 21255
+ 21654 20826
+ 21655 20840
+ 21656 1
* 6139 24
+ 21250 21658
+ 21659 20830
+ 21660 20835
+ 21661 1
= 21657 21662
imp 21663 11
imp 21652 21664
imp 21665 11
imp 21666 11
all 21667
imp 21668 11
imp 21669 11
all 21670
imp 21671 11
imp 21672 11
all 21673
imp 21674 11
imp 21675 11
all 21676
imp 21677 11
* 6139 6139
+ 21679 13474
* 6139 4895
+ 21283 21681
+ 21680 21682
+ 21683 13191
+ 21684 1
* 5744 6139
* 6139 5744
+ 21686 21687
* 6139 5315
+ 21689 21285
+ 21688 21690
+ 21691 13196
+ 21692 24
= 21685 21693
+ 20164 21298
+ 21695 20879
* 1 901
+ 21697 21301
+ 21698 20889
+ 9231 21699
+ 21696 21700
* 607 117
+ 21702 19804
+ 21703 20871
* 18 901
+ 21705 21293
+ 21706 20889
+ 9626 21707
+ 21704 21708
= 21701 21709
+ 20871 21695
+ 21711 20879
+ 21697 21293
+ 20874 21713
+ 21714 20889
+ 8334 21715
+ 21712 21716
+ 20879 21703
+ 21718 20871
+ 20882 21713
+ 21720 20889
+ 8782 21721
+ 21719 21722
= 21717 21723
imp 21724 11
imp 21710 21725
imp 21726 11
+ 1466 672
+ 21728 1494
+ 21713 20882
+ 9231 21730
+ 21729 21731
+ 1453 662
+ 21733 1501
+ 21713 20874
+ 9626 21735
+ 21734 21736
= 21732 21737
+ 1494 21733
+ 21739 1494
+ 20889 21698
+ 21741 20882
+ 8334 21742
+ 21740 21743
+ 1501 21728
+ 21745 1501
+ 20889 21706
+ 21747 20874
+ 8782 21748
+ 21746 21749
= 21744 21750
imp 21751 11
imp 21738 21752
imp 21753 11
+ 21706 20874
+ 9231 21755
+ 1525 21756
+ 21698 20882
+ 9626 21758
+ 1531 21759
= 21757 21760
+ 20882 21706
+ 21762 20874
+ 8334 21763
+ 1537 21764
+ 20874 21698
+ 21766 20882
+ 8782 21767
+ 1543 21768
= 21765 21769
imp 21770 11
imp 21761 21771
imp 21772 11
+ 1554 5744
+ 1557 6139
= 21774 21775
+ 1563 4895
+ 1568 5315
= 21777 21778
imp 21779 11
imp 21776 21780
imp 21781 11
* 37 316
+ 21783 862
+ 21784 1645
* 117 21785
* 37 394
+ 1648 21787
+ 21788 1651
* 120 21789
+ 21786 21790
* 37 385
+ 21792 879
+ 21793 1658
+ 21794 1645
* 127 21795
* 37 415
+ 871 21797
+ 21798 1665
+ 21799 1651
* 124 21800
+ 21796 21801
+ 21791 21802
+ 21408 20120
+ 21804 21019
+ 21803 21805
* 120 21785
* 117 21789
+ 21807 21808
* 124 21795
* 127 21800
+ 21810 21811
+ 21809 21812
* 4473 123
+ 21814 9282
+ 21815 21007
+ 21813 21816
= 21806 21817
* 117 21795
* 120 21800
+ 21819 21820
* 124 21785
* 127 21789
+ 21822 21823
+ 21821 21824
+ 21825 21802
+ 9278 20129
+ 21827 20984
+ 21828 21019
+ 21826 21829
* 120 21795
* 117 21800
+ 21831 21832
* 127 21785
* 124 21789
+ 21834 21835
+ 21833 21836
+ 21837 21812
+ 20124 9292
+ 21839 20995
+ 21840 21007
+ 21838 21841
= 21830 21842
imp 21843 11
imp 21818 21844
imp 21845 11
= 1733 3824
imp 21847 1739
imp 21848 11
imp 21849 11
all 21850
imp 21851 11
imp 21852 11
all 21853
imp 21854 11
imp 21855 11
all 21856
imp 21857 11
imp 21858 11
all 21859
imp 21860 11
imp 21861 11
+ 5510 483
+ 21863 1782
+ 5509 21864
+ 21865 1
+ 5518 475
+ 21867 1791
+ 5517 21868
+ 21869 18
= 21866 21870
+ 5528 504
+ 1801 21872
+ 21873 1782
+ 5527 21874
+ 21875 1
+ 5538 495
+ 1812 21877
+ 21878 1791
+ 5537 21879
+ 21880 1
= 21876 21881
imp 21882 11
imp 21871 21883
imp 21884 11
imp 21885 11
all 21886
imp 21887 11
imp 21888 11
all 21889
imp 21890 11
imp 21891 11
all 21892
imp 21893 11
imp 21894 11
all 21895
imp 21896 11
imp 21897 11
all 21898
imp 21899 11
imp 21900 11
all 21901
imp 21902 11
imp 21903 11
all 21904
imp 21905 11
imp 21906 11
all 21907
imp 21908 11
+ 5509 1848
+ 21910 1
+ 5517 1853
+ 21912 18
= 21911 21913
+ 5527 1860
+ 21915 1
+ 5537 1866
+ 21917 1
= 21916 21918
imp 21919 11
imp 21914 21920
imp 21921 11
imp 21922 11
all 21923
imp 21924 11
imp 21925 11
all 21926
imp 21927 11
imp 21928 11
all 21929
imp 21930 11
imp 21931 11
all 21932
imp 21933 11
imp 21934 11
all 21935
imp 21936 11
imp 21937 11
all 21938
imp 21939 11
imp 21940 11
all 21941
imp 21942 11
imp 21943 11
all 21944
imp 21945 11
+ 3845 1152
+ 21947 1898
+ 21948 1848
+ 21949 1
+ 3853 1143
+ 21951 1903
+ 21952 1853
+ 21953 18
= 21950 21954
+ 3862 1175
+ 1908 21956
+ 21957 1898
+ 21958 1860
+ 21959 1
+ 3872 1165
+ 1914 21961
+ 21962 1903
+ 21963 1866
+ 21964 1
= 21960 21965
imp 21966 11
imp 21955 21967
imp 21968 11
imp 21969 11
all 21970
imp 21971 11
imp 21972 11
all 21973
imp 21974 11
imp 21975 11
all 21976
imp 21977 11
imp 21978 11
all 21979
imp 21980 11
imp 21981 11
all 21982
imp 21983 11
imp 21984 11
all 21985
imp 21986 11
imp 21987 11
all 21988
imp 21989 11
imp 21990 11
all 21991
imp 21992 11
= 7180 1210
imp 21994 1957
imp 21995 11
imp 21996 11
imp 21997 1967
imp 21998 11
imp 21999 11
imp 8960 22000
imp 22001 11
imp 22002 11
imp 21993 22003
imp 22004 11
imp 22005 11
imp 21946 22006
imp 22007 11
imp 22008 11
imp 21909 22009
imp 22010 11
imp 22011 11
imp 1776 22012
imp 22013 11
imp 22014 11
imp 21862 22015
imp 22016 11
imp 22017 11
imp 21846 22018
imp 22019 11
imp 22020 11
imp 1642 22021
imp 22022 11
imp 22023 11
imp 21782 22024
imp 22025 11
imp 22026 11
imp 21773 22027
imp 22028 11
imp 22029 11
imp 21754 22030
imp 22031 11
imp 22032 11
imp 21727 22033
imp 22034 11
imp 22035 2524
imp 21694 22036
imp 21678 22037
imp 21643 22038
all 22039
all 22040
all 22041
all 22042
all 22043
all 22044
all 22045
all 22046
all 22047
all 22048
all 22049
all 22050
all 22051
all 22052
all 22053
+ 6575 1
= 22055 21638
imp 21236 11
imp 22056 22057
imp 22058 11
imp 22059 11
* 6575 16
+ 22061 21648
+ 22062 21256
+ 22063 1
* 6575 19
+ 21644 22065
+ 22066 21251
+ 22067 18
= 22064 22068
* 6575 22
+ 22070 21658
+ 22071 21242
+ 22072 21256
+ 22073 1
* 6575 24
+ 21653 22075
+ 22076 21246
+ 22077 21251
+ 22078 1
= 22074 22079
imp 22080 11
imp 22069 22081
imp 22082 11
imp 22083 11
all 22084
imp 22085 11
imp 22086 11
all 22087
imp 22088 11
imp 22089 11
all 22090
imp 22091 11
imp 22092 11
all 22093
imp 22094 11
* 6575 6575
+ 22096 21679
* 6575 5315
+ 21687 22098
+ 22097 22099
+ 22100 21276
+ 22101 1
* 6139 6575
* 6575 6139
+ 22103 22104
* 6575 5744
+ 22106 21689
+ 22105 22107
+ 22108 21284
+ 22109 24
= 22102 22110
+ 20538 21702
+ 22112 21299
* 1 757
+ 22114 21705
+ 22115 21309
+ 9626 22116
+ 22113 22117
* 607 906
+ 22119 20164
+ 22120 21291
* 18 757
+ 22122 21697
+ 22123 21309
+ 10047 22124
+ 22121 22125
= 22118 22126
+ 21291 22112
+ 22128 21299
+ 22114 21697
+ 21294 22130
+ 22131 21309
+ 8782 22132
+ 22129 22133
+ 21299 22120
+ 22135 21291
+ 21302 22130
+ 22137 21309
+ 9231 22138
+ 22136 22139
= 22134 22140
imp 22141 11
imp 22127 22142
imp 22143 11
+ 22130 21302
+ 9626 22145
+ 1495 22146
+ 22130 21294
+ 10047 22148
+ 1502 22149
= 22147 22150
+ 21309 22115
+ 22152 21302
+ 8782 22153
+ 1508 22154
+ 21309 22123
+ 22156 21294
+ 9231 22157
+ 1514 22158
= 22155 22159
imp 22160 11
imp 22151 22161
imp 22162 11
+ 22123 21294
+ 9626 22164
+ 1525 22165
+ 22115 21302
+ 10047 22167
+ 1531 22168
= 22166 22169
+ 21302 22123
+ 22171 21294
+ 8782 22172
+ 1537 22173
+ 21294 22115
+ 22175 21302
+ 9231 22176
+ 1543 22177
= 22174 22178
imp 22179 11
imp 22170 22180
imp 22181 11
+ 1554 6139
+ 1557 6575
= 22183 22184
+ 1563 5315
+ 1568 5744
= 22186 22187
imp 22188 11
imp 22185 22189
imp 22190 11
* 906 1646
* 117 1652
+ 22192 22193
* 124 1660
* 120 1667
+ 22195 22196
+ 22194 22197
+ 21814 20491
+ 22199 21433
+ 22198 22200
* 117 1646
* 906 1652
+ 22202 22203
* 120 1660
* 124 1667
+ 22205 22206
+ 22204 22207
* 4895 123
+ 22209 20120
+ 22210 21421
+ 22208 22211
= 22201 22212
* 906 1660
* 117 1667
+ 22214 22215
* 120 1646
* 124 1652
+ 22217 22218
+ 22216 22219
+ 22220 22197
+ 20124 20500
+ 22222 21398
+ 22223 21433
+ 22221 22224
* 117 1660
* 906 1667
+ 22226 22227
* 124 1646
* 120 1652
+ 22229 22230
+ 22228 22231
+ 22232 22207
+ 20495 20129
+ 22234 21409
+ 22235 21421
+ 22233 22236
= 22225 22237
imp 22238 11
imp 22213 22239
imp 22240 11
+ 5934 1783
+ 22242 1
+ 5942 1792
+ 22244 18
= 22243 22245
+ 5952 1804
+ 22247 1
+ 5962 1815
+ 22249 1
= 22248 22250
imp 22251 11
imp 22246 22252
imp 22253 11
imp 22254 11
all 22255
imp 22256 11
imp 22257 11
all 22258
imp 22259 11
imp 22260 11
all 22261
imp 22262 11
imp 22263 11
all 22264
imp 22265 11
imp 22266 11
all 22267
imp 22268 11
imp 22269 11
all 22270
imp 22271 11
imp 22272 11
all 22273
imp 22274 11
imp 22275 11
all 22276
imp 22277 11
+ 5934 1848
+ 22279 1
+ 5942 1853
+ 22281 18
= 22280 22282
+ 5952 1860
+ 22284 1
+ 5962 1866
+ 22286 1
= 22285 22287
imp 22288 11
imp 22283 22289
imp 22290 11
imp 22291 11
all 22292
imp 22293 11
imp 22294 11
all 22295
imp 22296 11
imp 22297 11
all 22298
imp 22299 11
imp 22300 11
all 22301
imp 22302 11
imp 22303 11
all 22304
imp 22305 11
imp 22306 11
all 22307
imp 22308 11
imp 22309 11
all 22310
imp 22311 11
imp 22312 11
all 22313
imp 22314 11
imp 9410 1970
imp 22316 11
imp 22317 11
imp 1947 22318
imp 22319 11
imp 22320 11
imp 22315 22321
imp 22322 11
imp 22323 11
imp 22278 22324
imp 22325 11
imp 22326 11
imp 1776 22327
imp 22328 11
imp 22329 11
imp 1754 22330
imp 22331 11
imp 22332 11
imp 22241 22333
imp 22334 11
imp 22335 11
imp 1642 22336
imp 22337 11
imp 22338 11
imp 22191 22339
imp 22340 11
imp 22341 11
imp 22182 22342
imp 22343 11
imp 22344 11
imp 22163 22345
imp 22346 11
imp 22347 11
imp 22144 22348
imp 22349 11
imp 22350 2524
imp 22111 22351
imp 22095 22352
imp 22060 22353
all 22354
all 22355
all 22356
all 22357
all 22358
all 22359
all 22360
all 22361
all 22362
all 22363
all 22364
all 22365
all 22366
all 22367
all 22368
all 22369
+ 7011 1
= 22371 22055
imp 21639 11
imp 22372 22373
imp 22374 11
imp 22375 11
* 7011 16
+ 22377 22065
+ 22378 21659
+ 22379 1
* 7011 19
+ 22061 22381
+ 22382 21654
+ 22383 18
= 22380 22384
* 7011 22
+ 22386 22075
+ 22387 21645
+ 22388 21659
+ 22389 1
* 7011 24
+ 22070 22391
+ 22392 21649
+ 22393 21654
+ 22394 1
= 22390 22395
imp 22396 11
imp 22385 22397
imp 22398 11
imp 22399 11
all 22400
imp 22401 11
imp 22402 11
all 22403
imp 22404 11
imp 22405 11
all 22406
imp 22407 11
imp 22408 11
all 22409
imp 22410 11
* 7011 7011
+ 22412 22096
* 7011 5744
+ 22104 22414
+ 22413 22415
+ 22416 21680
+ 22417 1
* 6575 7011
* 7011 6575
+ 22419 22420
* 7011 6139
+ 22422 22106
+ 22421 22423
+ 22424 21688
+ 22425 24
= 22418 22426
+ 20873 22119
+ 21702 627
+ 22428 22429
* 1 763
+ 22431 22122
+ 22432 21713
+ 10047 22433
+ 22430 22434
* 607 904
+ 22436 20538
+ 20164 610
+ 22437 22438
* 18 763
+ 22440 22114
+ 22441 21713
+ 10458 22442
+ 22439 22443
= 22435 22444
+ 22438 22428
+ 22446 22429
+ 22431 22114
+ 21698 22448
+ 22449 21713
+ 9231 22450
+ 22447 22451
+ 22429 22437
+ 22453 22438
+ 21706 22448
+ 22455 21713
+ 9626 22456
+ 22454 22457
= 22452 22458
imp 22459 11
imp 22445 22460
imp 22461 11
+ 22448 21706
+ 10047 22463
+ 1495 22464
+ 22448 21698
+ 10458 22466
+ 1502 22467
= 22465 22468
+ 21713 22432
+ 22470 21706
+ 9231 22471
+ 1508 22472
+ 21713 22441
+ 22474 21698
+ 9626 22475
+ 1514 22476
= 22473 22477
imp 22478 11
imp 22469 22479
imp 22480 11
+ 22441 21698
+ 10047 22482
+ 1525 22483
+ 22432 21706
+ 10458 22485
+ 1531 22486
= 22484 22487
+ 21706 22441
+ 22489 21698
+ 9231 22490
+ 1537 22491
+ 21698 22432
+ 22493 21706
+ 9626 22494
+ 1543 22495
= 22492 22496
imp 22497 11
imp 22488 22498
imp 22499 11
+ 1554 6575
+ 1557 7011
= 22501 22502
+ 1563 5744
+ 1568 6139
= 22504 22505
imp 22506 11
imp 22503 22507
imp 22508 11
* 904 1646
+ 22510 22203
+ 1661 22215
+ 22511 22512
+ 22209 20825
+ 22514 21839
+ 22513 22515
* 904 1652
+ 22192 22517
+ 22226 1683
+ 22518 22519
* 5315 123
+ 22521 20491
+ 22522 21827
+ 22520 22523
= 22516 22524
* 904 1660
+ 22526 22227
+ 22202 1699
+ 22527 22528
+ 22529 22512
+ 20495 20834
+ 22531 21804
+ 22532 21839
+ 22530 22533
* 904 1667
+ 22214 22535
+ 1715 22193
+ 22536 22537
+ 22538 22519
+ 20829 20500
+ 22540 21815
+ 22541 21827
+ 22539 22542
= 22534 22543
imp 22544 11
imp 22525 22545
imp 22546 11
+ 5534 1021
+ 6335 22548
+ 22549 1783
+ 22550 1
+ 5524 1012
+ 6343 22552
+ 22553 1792
+ 22554 18
= 22551 22555
+ 5507 1038
+ 22557 6352
+ 22558 22548
+ 22559 1804
+ 22560 1
+ 5515 1028
+ 22562 6362
+ 22563 22552
+ 22564 1815
+ 22565 1
= 22561 22566
imp 22567 11
imp 22556 22568
imp 22569 11
imp 22570 11
all 22571
imp 22572 11
imp 22573 11
all 22574
imp 22575 11
imp 22576 11
all 22577
imp 22578 11
imp 22579 11
all 22580
imp 22581 11
imp 22582 11
all 22583
imp 22584 11
imp 22585 11
all 22586
imp 22587 11
imp 22588 11
all 22589
imp 22590 11
imp 22591 11
all 22592
imp 22593 11
+ 22549 1848
+ 22595 1
+ 22553 1853
+ 22597 18
= 22596 22598
+ 22559 1860
+ 22600 1
+ 22564 1866
+ 22602 1
= 22601 22603
imp 22604 11
imp 22599 22605
imp 22606 11
imp 22607 11
all 22608
imp 22609 11
imp 22610 11
all 22611
imp 22612 11
imp 22613 11
all 22614
imp 22615 11
imp 22616 11
all 22617
imp 22618 11
imp 22619 11
all 22620
imp 22621 11
imp 22622 11
all 22623
imp 22624 11
imp 22625 11
all 22626
imp 22627 11
imp 22628 11
all 22629
imp 22630 11
= 8955 7
imp 22632 11
imp 9773 22633
imp 22634 11
imp 22635 11
imp 22636 1970
imp 22637 11
imp 22638 11
imp 1947 22639
imp 22640 11
imp 22641 11
imp 22631 22642
imp 22643 11
imp 22644 11
imp 22594 22645
imp 22646 11
imp 22647 11
imp 1776 22648
imp 22649 11
imp 22650 11
imp 1754 22651
imp 22652 11
imp 22653 11
imp 22547 22654
imp 22655 11
imp 22656 11
imp 1642 22657
imp 22658 11
imp 22659 11
imp 22509 22660
imp 22661 11
imp 22662 11
imp 22500 22663
imp 22664 11
imp 22665 11
imp 22481 22666
imp 22667 11
imp 22668 11
imp 22462 22669
imp 22670 11
imp 22671 2524
imp 22427 22672
imp 22411 22673
imp 22376 22674
all 22675
all 22676
all 22677
all 22678
all 22679
all 22680
all 22681
all 22682
all 22683
all 22684
all 22685
all 22686
all 22687
all 22688
all 22689
all 22690
all 22691
+ 7447 1
= 22693 22371
imp 22056 11
imp 22694 22695
imp 22696 11
imp 22697 11
* 7447 16
+ 22699 22381
+ 22700 22076
+ 22701 1
* 7447 19
+ 22377 22703
+ 22704 22071
+ 22705 18
= 22702 22706
* 7447 22
+ 22708 22391
+ 22709 22062
+ 22710 22076
+ 22711 1
* 7447 24
+ 22386 22713
+ 22714 22066
+ 22715 22071
+ 22716 1
= 22712 22717
imp 22718 11
imp 22707 22719
imp 22720 11
imp 22721 11
all 22722
imp 22723 11
imp 22724 11
all 22725
imp 22726 11
imp 22727 11
all 22728
imp 22729 11
imp 22730 11
all 22731
imp 22732 11
* 7447 7447
+ 22734 22412
* 7447 6139
+ 22420 22736
+ 22735 22737
+ 22738 22097
+ 22739 1
* 7011 7447
* 7447 7011
+ 22741 22742
* 7447 6575
+ 22744 22422
+ 22743 22745
+ 22746 22105
+ 22747 24
= 22740 22748
+ 21293 22436
+ 22750 1450
* 1 743
+ 22752 22440
+ 22753 22130
+ 10458 22754
+ 22751 22755
* 607 899
+ 22757 20873
+ 22758 1463
* 18 743
+ 22760 22431
+ 22761 22130
+ 10874 22762
+ 22759 22763
= 22756 22764
+ 1463 22750
+ 22766 1450
+ 22752 22431
+ 22115 22768
+ 22769 22130
+ 9626 22770
+ 22767 22771
+ 1450 22758
+ 22773 1463
+ 22123 22768
+ 22775 22130
+ 10047 22776
+ 22774 22777
= 22772 22778
imp 22779 11
imp 22765 22780
imp 22781 11
+ 22768 22123
+ 10458 22783
+ 1495 22784
+ 22768 22115
+ 10874 22786
+ 1502 22787
= 22785 22788
+ 22130 22753
+ 22790 22123
+ 9626 22791
+ 1508 22792
+ 22130 22761
+ 22794 22115
+ 10047 22795
+ 1514 22796
= 22793 22797
imp 22798 11
imp 22789 22799
imp 22800 11
+ 22761 22115
+ 10458 22802
+ 1525 22803
+ 22753 22123
+ 10874 22805
+ 1531 22806
= 22804 22807
+ 22123 22761
+ 22809 22115
+ 9626 22810
+ 1537 22811
+ 22115 22753
+ 22813 22123
+ 10047 22814
+ 1543 22815
= 22812 22816
imp 22817 11
imp 22808 22818
imp 22819 11
+ 1554 7011
+ 1557 7447
= 22821 22822
+ 1563 6139
+ 1568 6575
= 22824 22825
imp 22826 11
imp 22823 22827
imp 22828 11
* 899 1646
+ 22830 22517
+ 22831 1669
+ 22521 21241
+ 22833 22234
+ 22832 22834
* 899 1652
+ 22510 22836
+ 22837 1684
* 5744 123
+ 22839 20825
+ 22840 22222
+ 22838 22841
= 22835 22842
* 899 1660
+ 22844 22535
+ 22845 1700
+ 22846 1669
+ 20829 21250
+ 22848 22199
+ 22849 22234
+ 22847 22850
* 899 1667
+ 22526 22852
+ 22853 1717
+ 22854 1684
+ 21245 20834
+ 22856 22210
+ 22857 22222
+ 22855 22858
= 22851 22859
imp 22860 11
imp 22843 22861
imp 22862 11
+ 6772 1779
+ 22864 1783
+ 22865 1
+ 6780 1788
+ 22867 1792
+ 22868 18
= 22866 22869
+ 1796 6789
+ 22871 1779
+ 22872 1804
+ 22873 1
+ 1807 6799
+ 22875 1788
+ 22876 1815
+ 22877 1
= 22874 22878
imp 22879 11
imp 22870 22880
imp 22881 11
imp 22882 11
all 22883
imp 22884 11
imp 22885 11
all 22886
imp 22887 11
imp 22888 11
all 22889
imp 22890 11
imp 22891 11
all 22892
imp 22893 11
imp 22894 11
all 22895
imp 22896 11
imp 22897 11
all 22898
imp 22899 11
imp 22900 11
all 22901
imp 22902 11
imp 22903 11
all 22904
imp 22905 11
+ 22864 1848
+ 22907 1
+ 22867 1853
+ 22909 18
= 22908 22910
+ 22872 1860
+ 22912 1
+ 22876 1866
+ 22914 1
= 22913 22915
imp 22916 11
imp 22911 22917
imp 22918 11
imp 22919 11
all 22920
imp 22921 11
imp 22922 11
all 22923
imp 22924 11
imp 22925 11
all 22926
imp 22927 11
imp 22928 11
all 22929
imp 22930 11
imp 22931 11
all 22932
imp 22933 11
imp 22934 11
all 22935
imp 22936 11
imp 22937 11
all 22938
imp 22939 11
imp 22940 11
all 22941
imp 22942 11
imp 10194 1951
imp 22944 11
imp 22945 11
imp 22946 1970
imp 22947 11
imp 22948 11
imp 1947 22949
imp 22950 11
imp 22951 11
imp 22943 22952
imp 22953 11
imp 22954 11
imp 22906 22955
imp 22956 11
imp 22957 11
imp 1776 22958
imp 22959 11
imp 22960 11
imp 1754 22961
imp 22962 11
imp 22963 11
imp 22863 22964
imp 22965 11
imp 22966 11
imp 1642 22967
imp 22968 11
imp 22969 11
imp 22829 22970
imp 22971 11
imp 22972 11
imp 22820 22973
imp 22974 11
imp 22975 11
imp 22801 22976
imp 22977 11
imp 22978 11
imp 22782 22979
imp 22980 11
imp 22981 2524
imp 22749 22982
imp 22733 22983
imp 22698 22984
all 22985
all 22986
all 22987
all 22988
all 22989
all 22990
all 22991
all 22992
all 22993
all 22994
all 22995
all 22996
all 22997
all 22998
all 22999
all 23000
all 23001
all 23002
+ 7883 1
= 23004 22693
imp 22372 11
imp 23005 23006
imp 23007 11
imp 23008 11
* 7883 16
+ 23010 22703
+ 23011 22392
+ 23012 1
* 7883 19
+ 22699 23014
+ 23015 22387
+ 23016 18
= 23013 23017
* 7883 22
+ 23019 22713
+ 23020 22378
+ 23021 22392
+ 23022 1
* 7883 24
+ 22708 23024
+ 23025 22382
+ 23026 22387
+ 23027 1
= 23023 23028
imp 23029 11
imp 23018 23030
imp 23031 11
imp 23032 11
all 23033
imp 23034 11
imp 23035 11
all 23036
imp 23037 11
imp 23038 11
all 23039
imp 23040 11
imp 23041 11
all 23042
imp 23043 11
* 7883 7883
+ 23045 22734
* 7883 6575
+ 22742 23047
+ 23046 23048
+ 23049 22413
+ 23050 1
* 7447 7883
* 7883 7447
+ 23052 23053
* 7883 7011
+ 23055 22744
+ 23054 23056
+ 23057 22421
+ 23058 24
= 23051 23059
+ 21697 624
+ 23061 1450
* 1 749
+ 23063 22760
+ 23064 22448
+ 10874 23065
+ 23062 23066
* 607 901
+ 23068 599
+ 23069 1463
* 18 749
+ 23071 22752
+ 23072 22448
+ 11206 23073
+ 23070 23074
= 23067 23075
+ 1463 23061
+ 23077 1450
+ 23063 22752
+ 22432 23079
+ 23080 22448
+ 10047 23081
+ 23078 23082
+ 1450 23069
+ 23084 1463
+ 22441 23079
+ 23086 22448
+ 10458 23087
+ 23085 23088
= 23083 23089
imp 23090 11
imp 23076 23091
imp 23092 11
+ 23079 22441
+ 10874 23094
+ 1495 23095
+ 23079 22432
+ 11206 23097
+ 1502 23098
= 23096 23099
+ 22448 23064
+ 23101 22441
+ 10047 23102
+ 1508 23103
+ 22448 23072
+ 23105 22432
+ 10458 23106
+ 1514 23107
= 23104 23108
imp 23109 11
imp 23100 23110
imp 23111 11
+ 23072 22432
+ 10874 23113
+ 1525 23114
+ 23064 22441
+ 11206 23116
+ 1531 23117
= 23115 23118
+ 22441 23072
+ 23120 22432
+ 10047 23121
+ 1537 23122
+ 22432 23064
+ 23124 22441
+ 10458 23125
+ 1543 23126
= 23123 23127
imp 23128 11
imp 23119 23129
imp 23130 11
+ 1554 7447
+ 1557 7883
= 23132 23133
+ 1563 6575
+ 1568 7011
= 23135 23136
imp 23137 11
imp 23134 23138
imp 23139 11
* 901 1646
+ 23141 1653
+ 23142 1669
+ 22839 21644
+ 23144 22540
+ 23143 23145
* 901 1652
+ 1679 23147
+ 23148 1684
* 6139 123
+ 23150 21241
+ 23151 22531
+ 23149 23152
= 23146 23153
* 901 1660
+ 23155 1696
+ 23156 1700
+ 23157 1669
+ 21245 21653
+ 23159 22514
+ 23160 22540
+ 23158 23161
* 901 1667
+ 1712 23163
+ 23164 1717
+ 23165 1684
+ 21648 21250
+ 23167 22522
+ 23168 22531
+ 23166 23169
= 23162 23170
imp 23171 11
imp 23154 23172
imp 23173 11
+ 7208 1018
+ 23175 1779
+ 23176 1783
+ 23177 1
+ 7216 1009
+ 23179 1788
+ 23180 1792
+ 23181 18
= 23178 23182
+ 7225 1041
+ 1796 23184
+ 23185 1779
+ 23186 1804
+ 23187 1
+ 7235 1031
+ 1807 23189
+ 23190 1788
+ 23191 1815
+ 23192 1
= 23188 23193
imp 23194 11
imp 23183 23195
imp 23196 11
imp 23197 11
all 23198
imp 23199 11
imp 23200 11
all 23201
imp 23202 11
imp 23203 11
all 23204
imp 23205 11
imp 23206 11
all 23207
imp 23208 11
imp 23209 11
all 23210
imp 23211 11
imp 23212 11
all 23213
imp 23214 11
imp 23215 11
all 23216
imp 23217 11
imp 23218 11
all 23219
imp 23220 11
+ 23176 1848
+ 23222 1
+ 23180 1853
+ 23224 18
= 23223 23225
+ 23186 1860
+ 23227 1
+ 23191 1866
+ 23229 1
= 23228 23230
imp 23231 11
imp 23226 23232
imp 23233 11
imp 23234 11
all 23235
imp 23236 11
imp 23237 11
all 23238
imp 23239 11
imp 23240 11
all 23241
imp 23242 11
imp 23243 11
all 23244
imp 23245 11
imp 23246 11
all 23247
imp 23248 11
imp 23249 11
all 23250
imp 23251 11
imp 23252 11
all 23253
imp 23254 11
imp 23255 11
all 23256
imp 23257 11
= 10602 2
imp 23259 1951
imp 23260 11
imp 23261 11
imp 23262 1970
imp 23263 11
imp 23264 11
imp 1947 23265
imp 23266 11
imp 23267 11
imp 23258 23268
imp 23269 11
imp 23270 11
imp 23221 23271
imp 23272 11
imp 23273 11
imp 1776 23274
imp 23275 11
imp 23276 11
imp 1754 23277
imp 23278 11
imp 23279 11
imp 23174 23280
imp 23281 11
imp 23282 11
imp 1642 23283
imp 23284 11
imp 23285 11
imp 23140 23286
imp 23287 11
imp 23288 11
imp 23131 23289
imp 23290 11
imp 23291 11
imp 23112 23292
imp 23293 11
imp 23294 11
imp 23093 23295
imp 23296 11
imp 23297 2524
imp 23060 23298
imp 23044 23299
imp 23009 23300
all 23301
all 23302
all 23303
all 23304
all 23305
all 23306
all 23307
all 23308
all 23309
all 23310
all 23311
all 23312
all 23313
all 23314
all 23315
all 23316
all 23317
all 23318
all 23319
+ 8334 1
= 23321 23004
imp 22694 11
imp 23322 23323
imp 23324 11
imp 23325 11
* 8334 16
+ 23327 23014
+ 23328 22714
+ 23329 1
* 8334 19
+ 23010 23331
+ 23332 22709
+ 23333 18
= 23330 23334
* 8334 22
+ 23336 23024
+ 23337 22700
+ 23338 22714
+ 23339 1
* 8334 24
+ 23019 23341
+ 23342 22704
+ 23343 22709
+ 23344 1
= 23340 23345
imp 23346 11
imp 23335 23347
imp 23348 11
imp 23349 11
all 23350
imp 23351 11
imp 23352 11
all 23353
imp 23354 11
imp 23355 11
all 23356
imp 23357 11
imp 23358 11
all 23359
imp 23360 11
* 8334 8334
+ 23362 23045
* 8334 7011
+ 23053 23364
+ 23363 23365
+ 23366 22735
+ 23367 1
* 7883 8334
* 8334 7883
+ 23369 23370
* 8334 7447
+ 23372 23055
+ 23371 23373
+ 23374 22743
+ 23375 24
= 23368 23376
* 1 2608
+ 23378 23071
+ 23379 22768
+ 11206 23380
+ 1451 23381
* 18 2608
+ 23383 23063
+ 23384 22768
+ 11596 23385
+ 1464 23386
= 23382 23387
+ 23378 23063
+ 22753 23389
+ 23390 22768
+ 10458 23391
+ 1473 23392
+ 22761 23389
+ 23394 22768
+ 10874 23395
+ 1482 23396
= 23393 23397
imp 23398 11
imp 23388 23399
imp 23400 11
+ 23389 22761
+ 11206 23402
+ 1495 23403
+ 23389 22753
+ 11596 23405
+ 1502 23406
= 23404 23407
+ 22768 23379
+ 23409 22761
+ 10458 23410
+ 1508 23411
+ 22768 23384
+ 23413 22753
+ 10874 23414
+ 1514 23415
= 23412 23416
imp 23417 11
imp 23408 23418
imp 23419 11
+ 23384 22753
+ 11206 23421
+ 1525 23422
+ 23379 22761
+ 11596 23424
+ 1531 23425
= 23423 23426
+ 22761 23384
+ 23428 22753
+ 10458 23429
+ 1537 23430
+ 22753 23379
+ 23432 22761
+ 10874 23433
+ 1543 23434
= 23431 23435
imp 23436 11
imp 23427 23437
imp 23438 11
+ 1554 7883
+ 1557 8334
= 23440 23441
+ 1563 7011
+ 1568 7447
= 23443 23444
imp 23445 11
imp 23442 23446
imp 23447 11
+ 23150 22061
+ 23449 22856
+ 1670 23450
* 6575 123
+ 23452 21644
+ 23453 22848
+ 1685 23454
= 23451 23455
+ 21648 22070
+ 23457 22833
+ 23458 22856
+ 1702 23459
+ 22065 21653
+ 23461 22840
+ 23462 22848
+ 1719 23463
= 23460 23464
imp 23465 11
imp 23456 23466
imp 23467 11
imp 23468 1988
imp 23469 11
imp 23470 11
imp 1642 23471
imp 23472 11
imp 23473 11
imp 23448 23474
imp 23475 11
imp 23476 11
imp 23439 23477
imp 23478 11
imp 23479 11
imp 23420 23480
imp 23481 11
imp 23482 11
imp 23401 23483
imp 23484 11
imp 23485 2524
imp 23377 23486
imp 23361 23487
imp 23326 23488
all 23489
all 23490
all 23491
all 23492
all 23493
all 23494
all 23495
all 23496
all 23497
all 23498
all 23499
all 23500
all 23501
all 23502
all 23503
all 23504
all 23505
all 23506
all 23507
all 23508
+ 8782 1
= 23510 23321
imp 23005 11
imp 23511 23512
imp 23513 11
imp 23514 11
* 8782 16
+ 23516 23331
+ 1384 23024
+ 23517 23518
+ 23519 1
* 8782 19
+ 23327 23521
+ 23019 1393
+ 23522 23523
+ 23524 18
= 23520 23525
* 8782 22
+ 23527 23341
+ 23010 1402
+ 23528 23529
+ 23530 23518
+ 23531 1
* 8782 24
+ 23336 23533
+ 1410 23014
+ 23534 23535
+ 23536 23523
+ 23537 1
= 23532 23538
imp 23539 11
imp 23526 23540
imp 23541 11
imp 23542 11
all 23543
imp 23544 11
imp 23545 11
all 23546
imp 23547 11
imp 23548 11
all 23549
imp 23550 11
imp 23551 11
all 23552
imp 23553 11
* 8782 8782
+ 23555 23362
* 8782 7447
+ 23370 23557
+ 23556 23558
+ 23559 23046
+ 23560 1
* 8334 8782
* 8782 8334
+ 23562 23563
* 8782 7883
+ 23565 23372
+ 23564 23566
+ 23567 23054
+ 23568 24
= 23561 23569
* 1 3155
+ 23571 23383
+ 23572 23079
+ 11596 23573
+ 1451 23574
* 18 3155
+ 23576 23378
+ 23577 23079
+ 11975 23578
+ 1464 23579
= 23575 23580
+ 23571 23378
+ 23064 23582
+ 23583 23079
+ 10874 23584
+ 1473 23585
+ 23072 23582
+ 23587 23079
+ 11206 23588
+ 1482 23589
= 23586 23590
imp 23591 11
imp 23581 23592
imp 23593 11
+ 23582 23072
+ 11596 23595
+ 1495 23596
+ 23582 23064
+ 11975 23598
+ 1502 23599
= 23597 23600
+ 23079 23572
+ 23602 23072
+ 10874 23603
+ 1508 23604
+ 23079 23577
+ 23606 23064
+ 11206 23607
+ 1514 23608
= 23605 23609
imp 23610 11
imp 23601 23611
imp 23612 11
+ 23577 23064
+ 11596 23614
+ 1525 23615
+ 23572 23072
+ 11975 23617
+ 1531 23618
= 23616 23619
+ 23072 23577
+ 23621 23064
+ 10874 23622
+ 1537 23623
+ 23064 23572
+ 23625 23072
+ 11206 23626
+ 1543 23627
= 23624 23628
imp 23629 11
imp 23620 23630
imp 23631 11
+ 1554 8334
+ 1557 8782
= 23633 23634
+ 1563 7447
+ 1568 7883
= 23636 23637
imp 23638 11
imp 23635 23639
imp 23640 11
+ 23452 22377
+ 21648 1675
+ 23642 23643
+ 1670 23644
* 7011 123
+ 23646 22061
+ 1689 21653
+ 23647 23648
+ 1685 23649
= 23645 23650
+ 22065 22386
+ 1706 21644
+ 23652 23653
+ 23654 23643
+ 1702 23655
+ 22381 22070
+ 23150 1724
+ 23657 23658
+ 23659 23648
+ 1719 23660
= 23656 23661
imp 23662 11
imp 23651 23663
imp 23664 11
imp 23665 1988
imp 23666 11
imp 23667 11
imp 1642 23668
imp 23669 11
imp 23670 11
imp 23641 23671
imp 23672 11
imp 23673 11
imp 23632 23674
imp 23675 11
imp 23676 11
imp 23613 23677
imp 23678 11
imp 23679 11
imp 23594 23680
imp 23681 11
imp 23682 2524
imp 23570 23683
imp 23554 23684
imp 23515 23685
all 23686
all 23687
all 23688
all 23689
all 23690
all 23691
all 23692
all 23693
all 23694
all 23695
all 23696
all 23697
all 23698
all 23699
all 23700
all 23701
all 23702
all 23703
all 23704
all 23705
all 23706
+ 9231 1
= 23708 23510
imp 23322 11
imp 23709 23710
imp 23711 11
imp 23712 11
* 9231 16
+ 23714 23521
+ 23715 1386
+ 23716 1
* 9231 19
+ 23516 23718
+ 23719 1394
+ 23720 18
= 23717 23721
* 9231 22
+ 23723 23533
+ 23724 1403
+ 23725 1386
+ 23726 1
* 9231 24
+ 23527 23728
+ 23729 1412
+ 23730 1394
+ 23731 1
= 23727 23732
imp 23733 11
imp 23722 23734
imp 23735 11
imp 23736 11
all 23737
imp 23738 11
imp 23739 11
all 23740
imp 23741 11
imp 23742 11
all 23743
imp 23744 11
imp 23745 11
all 23746
imp 23747 11
* 9231 9231
+ 23749 23555
* 9231 7883
+ 23563 23751
+ 23750 23752
+ 23753 23363
+ 23754 1
* 8782 9231
* 9231 8782
+ 23756 23757
* 9231 8334
+ 23759 23565
+ 23758 23760
+ 23761 23371
+ 23762 24
= 23755 23763
* 1 3694
+ 23765 23576
+ 23766 23389
+ 11975 23767
+ 1451 23768
* 18 3694
+ 23770 23571
+ 23771 23389
+ 12366 23772
+ 1464 23773
= 23769 23774
+ 23765 23571
+ 23379 23776
+ 23777 23389
+ 11206 23778
+ 1473 23779
+ 23384 23776
+ 23781 23389
+ 11596 23782
+ 1482 23783
= 23780 23784
imp 23785 11
imp 23775 23786
imp 23787 11
+ 23776 23384
+ 11975 23789
+ 1495 23790
+ 23776 23379
+ 12366 23792
+ 1502 23793
= 23791 23794
+ 23389 23766
+ 23796 23384
+ 11206 23797
+ 1508 23798
+ 23389 23771
+ 23800 23379
+ 11596 23801
+ 1514 23802
= 23799 23803
imp 23804 11
imp 23795 23805
imp 23806 11
+ 23771 23379
+ 11975 23808
+ 1525 23809
+ 23766 23384
+ 12366 23811
+ 1531 23812
= 23810 23813
+ 23384 23771
+ 23815 23379
+ 11206 23816
+ 1537 23817
+ 23379 23766
+ 23819 23384
+ 11596 23820
+ 1543 23821
= 23818 23822
imp 23823 11
imp 23814 23824
imp 23825 11
+ 1554 8782
+ 1557 9231
= 23827 23828
+ 1563 7883
+ 1568 8334
= 23830 23831
imp 23832 11
imp 23829 23833
imp 23834 11
+ 23646 22699
+ 23836 1676
+ 1670 23837
* 7447 123
+ 23839 22377
+ 23840 1691
+ 1685 23841
= 23838 23842
+ 22381 22708
+ 23844 1708
+ 23845 1676
+ 1702 23846
+ 22703 22386
+ 23848 1725
+ 23849 1691
+ 1719 23850
= 23847 23851
imp 23852 11
imp 23843 23853
imp 23854 11
imp 23855 1988
imp 23856 11
imp 23857 11
imp 1642 23858
imp 23859 11
imp 23860 11
imp 23835 23861
imp 23862 11
imp 23863 11
imp 23826 23864
imp 23865 11
imp 23866 11
imp 23807 23867
imp 23868 11
imp 23869 11
imp 23788 23870
imp 23871 11
imp 23872 2524
imp 23764 23873
imp 23748 23874
imp 23713 23875
all 23876
all 23877
all 23878
all 23879
all 23880
all 23881
all 23882
all 23883
all 23884
all 23885
all 23886
all 23887
all 23888
all 23889
all 23890
all 23891
all 23892
all 23893
all 23894
all 23895
all 23896
all 23897
+ 9626 1
= 23899 23708
imp 23511 11
imp 23900 23901
imp 23902 11
imp 23903 11
* 9626 16
+ 23905 1382
+ 23906 1386
+ 23907 1
* 9626 19
+ 1389 23909
+ 23910 1394
+ 23911 18
= 23908 23912
* 9626 22
+ 23914 1399
+ 23915 1403
+ 23916 1386
+ 23917 1
* 9626 24
+ 1407 23919
+ 23920 1412
+ 23921 1394
+ 23922 1
= 23918 23923
imp 23924 11
imp 23913 23925
imp 23926 11
imp 23927 11
all 23928
imp 23929 11
imp 23930 11
all 23931
imp 23932 11
imp 23933 11
all 23934
imp 23935 11
imp 23936 11
all 23937
imp 23938 11
* 9626 9626
+ 23940 23749
* 9626 8334
+ 23757 23942
+ 23941 23943
+ 23944 23556
+ 23945 1
* 9231 9626
* 9626 9231
+ 23947 23948
* 9626 8782
+ 23950 23759
+ 23949 23951
+ 23952 23564
+ 23953 24
= 23946 23954
* 1 4109
+ 23956 23770
+ 23957 23582
+ 12366 23958
+ 1451 23959
* 18 4109
+ 23961 23765
+ 23962 23582
+ 12668 23963
+ 1464 23964
= 23960 23965
+ 23956 23765
+ 23572 23967
+ 23968 23582
+ 11596 23969
+ 1473 23970
+ 23577 23967
+ 23972 23582
+ 11975 23973
+ 1482 23974
= 23971 23975
imp 23976 11
imp 23966 23977
imp 23978 11
+ 23967 23577
+ 12366 23980
+ 1495 23981
+ 23967 23572
+ 12668 23983
+ 1502 23984
= 23982 23985
+ 23582 23957
+ 23987 23577
+ 11596 23988
+ 1508 23989
+ 23582 23962
+ 23991 23572
+ 11975 23992
+ 1514 23993
= 23990 23994
imp 23995 11
imp 23986 23996
imp 23997 11
+ 23962 23572
+ 12366 23999
+ 1525 24000
+ 23957 23577
+ 12668 24002
+ 1531 24003
= 24001 24004
+ 23577 23962
+ 24006 23572
+ 11596 24007
+ 1537 24008
+ 23572 23957
+ 24010 23577
+ 11975 24011
+ 1543 24012
= 24009 24013
imp 24014 11
imp 24005 24015
imp 24016 11
+ 1554 9231
+ 1557 9626
= 24018 24019
+ 1563 8334
+ 1568 8782
= 24021 24022
imp 24023 11
imp 24020 24024
imp 24025 11
+ 1671 23010
+ 24027 1676
+ 1670 24028
* 7883 123
+ 24030 1687
+ 24031 1691
+ 1685 24032
= 24029 24033
+ 1703 23019
+ 24035 1708
+ 24036 1676
+ 1702 24037
+ 23014 1721
+ 24039 1725
+ 24040 1691
+ 1719 24041
= 24038 24042
imp 24043 11
imp 24034 24044
imp 24045 11
imp 24046 1988
imp 24047 11
imp 24048 11
imp 1642 24049
imp 24050 11
imp 24051 11
imp 24026 24052
imp 24053 11
imp 24054 11
imp 24017 24055
imp 24056 11
imp 24057 11
imp 23998 24058
imp 24059 11
imp 24060 11
imp 23979 24061
imp 24062 11
imp 24063 2524
imp 23955 24064
imp 23939 24065
imp 23904 24066
all 24067
all 24068
all 24069
all 24070
all 24071
all 24072
all 24073
all 24074
all 24075
all 24076
all 24077
all 24078
all 24079
all 24080
all 24081
all 24082
all 24083
all 24084
all 24085
all 24086
all 24087
all 24088
all 24089
+ 10047 1
= 24091 23899
imp 23709 11
imp 24092 24093
imp 24094 11
imp 24095 11
* 10047 10047
+ 24097 23940
* 10047 8782
+ 23948 24099
+ 24098 24100
+ 24101 23750
+ 24102 1
* 9626 10047
* 10047 9626
+ 24104 24105
* 10047 9231
+ 24107 23950
+ 24106 24108
+ 24109 23758
+ 24110 24
= 24103 24111
* 1 641
+ 24113 23961
+ 24114 23776
+ 12668 24115
+ 1451 24116
* 18 641
+ 24118 23956
+ 24119 23776
+ 12984 24120
+ 1464 24121
= 24117 24122
+ 24113 23956
+ 23766 24124
+ 24125 23776
+ 11975 24126
+ 1473 24127
+ 23771 24124
+ 24129 23776
+ 12366 24130
+ 1482 24131
= 24128 24132
imp 24133 11
imp 24123 24134
imp 24135 11
+ 24124 23771
+ 12668 24137
+ 1495 24138
+ 24124 23766
+ 12984 24140
+ 1502 24141
= 24139 24142
+ 23776 24114
+ 24144 23771
+ 11975 24145
+ 1508 24146
+ 23776 24119
+ 24148 23766
+ 12366 24149
+ 1514 24150
= 24147 24151
imp 24152 11
imp 24143 24153
imp 24154 11
+ 24119 23766
+ 12668 24156
+ 1525 24157
+ 24114 23771
+ 12984 24159
+ 1531 24160
= 24158 24161
+ 23771 24119
+ 24163 23766
+ 11975 24164
+ 1537 24165
+ 23766 24114
+ 24167 23771
+ 12366 24168
+ 1543 24169
= 24166 24170
imp 24171 11
imp 24162 24172
imp 24173 11
+ 1554 9626
+ 1557 10047
= 24175 24176
+ 1563 8782
+ 1568 9231
= 24178 24179
imp 24180 11
imp 24177 24181
imp 24182 11
imp 24183 1994
imp 24184 11
imp 24185 11
imp 24174 24186
imp 24187 11
imp 24188 11
imp 24155 24189
imp 24190 11
imp 24191 11
imp 24136 24192
imp 24193 11
imp 24194 2524
imp 24112 24195
imp 1431 24196
imp 24096 24197
all 24198
all 24199
all 24200
all 24201
all 24202
all 24203
all 24204
all 24205
all 24206
all 24207
all 24208
all 24209
all 24210
all 24211
all 24212
all 24213
all 24214
all 24215
all 24216
all 24217
all 24218
all 24219
all 24220
all 24221
+ 10458 1
= 24223 24091
= 23899 1375
imp 24225 11
imp 24224 24226
imp 24227 11
imp 24228 11
* 10458 10458
+ 24230 24097
* 10458 72
+ 24105 24232
+ 24231 24233
+ 23940 350
+ 24234 24235
+ 24236 1
* 10047 10458
* 10458 10047
+ 24238 24239
* 10458 9626
* 10047 72
+ 24241 24242
+ 24240 24243
* 72 9626
* 9626 72
+ 24245 24246
+ 24244 24247
+ 24248 24
= 24237 24249
* 1 651
+ 24251 24118
+ 24252 23967
+ 12984 24253
+ 1451 24254
* 18 651
+ 24256 24113
+ 24257 23967
+ 13280 24258
+ 1464 24259
= 24255 24260
+ 24251 24113
+ 23957 24262
+ 24263 23967
+ 12366 24264
+ 1473 24265
+ 23962 24262
+ 24267 23967
+ 12668 24268
+ 1482 24269
= 24266 24270
imp 24271 11
imp 24261 24272
imp 24273 11
+ 24262 23962
+ 12984 24275
+ 1495 24276
+ 24262 23957
+ 13280 24278
+ 1502 24279
= 24277 24280
+ 23967 24252
+ 24282 23962
+ 12366 24283
+ 1508 24284
+ 23967 24257
+ 24286 23957
+ 12668 24287
+ 1514 24288
= 24285 24289
imp 24290 11
imp 24281 24291
imp 24292 11
+ 24257 23957
+ 12984 24294
+ 1525 24295
+ 24252 23962
+ 13280 24297
+ 1531 24298
= 24296 24299
+ 23962 24257
+ 24301 23957
+ 12366 24302
+ 1537 24303
+ 23957 24252
+ 24305 23962
+ 12668 24306
+ 1543 24307
= 24304 24308
imp 24309 11
imp 24300 24310
imp 24311 11
+ 1554 10047
+ 1557 10458
= 24313 24314
+ 1568 9626
= 1564 24316
imp 24317 11
imp 24315 24318
imp 24319 11
imp 24320 1994
imp 24321 11
imp 24322 11
imp 24312 24323
imp 24324 11
imp 24325 11
imp 24293 24326
imp 24327 11
imp 24328 11
imp 24274 24329
imp 24330 11
imp 24331 2524
imp 24250 24332
imp 1431 24333
imp 24229 24334
all 24335
all 24336
all 24337
all 24338
all 24339
all 24340
all 24341
all 24342
all 24343
all 24344
all 24345
all 24346
all 24347
all 24348
all 24349
all 24350
all 24351
all 24352
all 24353
all 24354
all 24355
all 24356
all 24357
all 24358
all 24359
+ 10874 1
= 24361 24223
imp 24362 1377
imp 24363 11
imp 24364 11
* 10874 10874
+ 24366 24230
* 10458 65
* 10874 72
+ 24368 24369
+ 24367 24370
+ 24371 1436
+ 24372 1
* 10458 10874
* 10874 10458
+ 24374 24375
* 10874 65
+ 24377 24232
+ 24376 24378
+ 24379 1445
+ 24380 24
= 24373 24381
* 1 614
+ 24383 24256
+ 24384 24124
+ 13280 24385
+ 1451 24386
* 18 614
+ 24388 24251
+ 24389 24124
+ 13560 24390
+ 1464 24391
= 24387 24392
+ 24383 24251
+ 24114 24394
+ 24395 24124
+ 12668 24396
+ 1473 24397
+ 24119 24394
+ 24399 24124
+ 12984 24400
+ 1482 24401
= 24398 24402
imp 24403 11
imp 24393 24404
imp 24405 11
+ 24394 24119
+ 13280 24407
+ 1495 24408
+ 24394 24114
+ 13560 24410
+ 1502 24411
= 24409 24412
+ 24124 24384
+ 24414 24119
+ 12668 24415
+ 1508 24416
+ 24124 24389
+ 24418 24114
+ 12984 24419
+ 1514 24420
= 24417 24421
imp 24422 11
imp 24413 24423
imp 24424 11
+ 24389 24114
+ 13280 24426
+ 1525 24427
+ 24384 24119
+ 13560 24429
+ 1531 24430
= 24428 24431
+ 24119 24389
+ 24433 24114
+ 12668 24434
+ 1537 24435
+ 24114 24384
+ 24437 24119
+ 12984 24438
+ 1543 24439
= 24436 24440
imp 24441 11
imp 24432 24442
imp 24443 11
+ 1554 10458
+ 1557 10874
= 24445 24446
imp 24447 1571
imp 24448 11
imp 24449 1994
imp 24450 11
imp 24451 11
imp 24444 24452
imp 24453 11
imp 24454 11
imp 24425 24455
imp 24456 11
imp 24457 11
imp 24406 24458
imp 24459 11
imp 24460 2524
imp 24382 24461
imp 1431 24462
imp 24365 24463
all 24464
all 24465
all 24466
all 24467
all 24468
all 24469
all 24470
all 24471
all 24472
all 24473
all 24474
all 24475
all 24476
all 24477
all 24478
all 24479
all 24480
all 24481
all 24482
all 24483
all 24484
all 24485
all 24486
all 24487
all 24488
all 24489
+ 11206 1
= 24491 1372
imp 24492 1377
imp 24493 11
imp 24494 11
* 11206 11206
+ 24496 339
* 11206 72
+ 348 24498
+ 24497 24499
+ 24500 1436
+ 24501 1
* 67 11206
* 11206 67
+ 24503 24504
* 11206 65
+ 24506 356
+ 24505 24507
+ 24508 1445
+ 24509 24
= 24502 24510
* 1 631
+ 24512 24388
+ 24513 24262
+ 13560 24514
+ 1451 24515
v n80
* 18 631
+ 24518 24383
+ 24519 24262
+ 24517 24520
+ 1464 24521
= 24516 24522
+ 24512 24383
+ 24252 24524
+ 24525 24262
+ 12984 24526
+ 1473 24527
+ 24257 24524
+ 24529 24262
+ 13280 24530
+ 1482 24531
= 24528 24532
imp 24533 11
imp 24523 24534
imp 24535 11
+ 24524 24257
+ 13560 24537
+ 1495 24538
+ 24524 24252
+ 24517 24540
+ 1502 24541
= 24539 24542
+ 24262 24513
+ 24544 24257
+ 12984 24545
+ 1508 24546
+ 24262 24519
+ 24548 24252
+ 13280 24549
+ 1514 24550
= 24547 24551
imp 24552 11
imp 24543 24553
imp 24554 11
+ 24519 24252
+ 13560 24556
+ 1525 24557
+ 24513 24257
+ 24517 24559
+ 1531 24560
= 24558 24561
+ 24257 24519
+ 24563 24252
+ 12984 24564
+ 1537 24565
+ 24252 24513
+ 24567 24257
+ 13280 24568
+ 1543 24569
= 24566 24570
imp 24571 11
imp 24562 24572
imp 24573 11
+ 1557 11206
= 1555 24575
imp 24576 1571
imp 24577 11
imp 24578 1994
imp 24579 11
imp 24580 11
imp 24574 24581
imp 24582 11
imp 24583 11
imp 24555 24584
imp 24585 11
imp 24586 11
imp 24536 24587
imp 24588 11
imp 24589 2524
imp 24511 24590
imp 1431 24591
imp 24495 24592
all 24593
all 24594
all 24595
all 24596
all 24597
all 24598
all 24599
all 24600
all 24601
all 24602
all 24603
all 24604
all 24605
all 24606
all 24607
all 24608
all 24609
all 24610
all 24611
all 24612
all 24613
all 24614
all 24615
all 24616
all 24617
all 24618
all 24619
* 1 2569
+ 24621 24518
+ 24622 24394
+ 24517 24623
+ 1451 24624
v n81
* 18 2569
+ 24627 24512
+ 24628 24394
+ 24626 24629
+ 1464 24630
= 24625 24631
+ 24621 24512
+ 24384 24633
+ 24634 24394
+ 13280 24635
+ 1473 24636
+ 24389 24633
+ 24638 24394
+ 13560 24639
+ 1482 24640
= 24637 24641
imp 24642 11
imp 24632 24643
imp 24644 11
+ 24633 24389
+ 24517 24646
+ 1495 24647
+ 24633 24384
+ 24626 24649
+ 1502 24650
= 24648 24651
+ 24394 24622
+ 24653 24389
+ 13280 24654
+ 1508 24655
+ 24394 24628
+ 24657 24384
+ 13560 24658
+ 1514 24659
= 24656 24660
imp 24661 11
imp 24652 24662
imp 24663 11
+ 24628 24384
+ 24517 24665
+ 1525 24666
+ 24622 24389
+ 24626 24668
+ 1531 24669
= 24667 24670
+ 24389 24628
+ 24672 24384
+ 13280 24673
+ 1537 24674
+ 24384 24622
+ 24676 24389
+ 13560 24677
+ 1543 24678
= 24675 24679
imp 24680 11
imp 24671 24681
imp 24682 11
imp 24683 1997
imp 24684 11
imp 24685 11
imp 24664 24686
imp 24687 11
imp 24688 11
imp 24645 24689
imp 24690 11
imp 24691 2524
imp 1448 24692
imp 1431 24693
imp 1380 24694
all 24695
all 24696
all 24697
all 24698
all 24699
all 24700
all 24701
all 24702
all 24703
all 24704
all 24705
all 24706
all 24707
all 24708
all 24709
all 24710
all 24711
all 24712
all 24713
all 24714
all 24715
all 24716
all 24717
all 24718
all 24719
all 24720
all 24721
all 24722
* 1 3116
+ 24724 24627
+ 24512 1456
+ 24725 24726
+ 24626 24727
+ 1451 24728
v n82
* 18 3116
+ 24731 24621
+ 24732 24726
+ 24730 24733
+ 1464 24734
= 24729 24735
+ 24512 1474
+ 24724 24621
+ 24737 24738
+ 24739 24726
+ 13560 24740
+ 1473 24741
+ 24518 1456
+ 24743 24738
+ 24744 24726
+ 24517 24745
+ 1482 24746
= 24742 24747
imp 24748 11
imp 24736 24749
imp 24750 11
+ 24738 24743
+ 24626 24752
+ 1495 24753
+ 24738 24737
+ 24730 24755
+ 1502 24756
= 24754 24757
+ 24726 24725
+ 24759 24743
+ 13560 24760
+ 1508 24761
+ 24726 24732
+ 24763 24737
+ 24517 24764
+ 1514 24765
= 24762 24766
imp 24767 11
imp 24758 24768
imp 24769 11
+ 24732 24737
+ 24626 24771
+ 1525 24772
+ 24725 24743
+ 24730 24774
+ 1531 24775
= 24773 24776
+ 24743 24732
+ 24778 24737
+ 13560 24779
+ 1537 24780
+ 24737 24725
+ 24782 24743
+ 24517 24783
+ 1543 24784
= 24781 24785
imp 24786 11
imp 24777 24787
imp 24788 11
imp 24789 1997
imp 24790 11
imp 24791 11
imp 24770 24792
imp 24793 11
imp 24794 11
imp 24751 24795
imp 24796 11
imp 24797 2524
imp 1448 24798
imp 1431 24799
imp 1380 24800
all 24801
all 24802
all 24803
all 24804
all 24805
all 24806
all 24807
all 24808
all 24809
all 24810
all 24811
all 24812
all 24813
all 24814
all 24815
all 24816
all 24817
all 24818
all 24819
all 24820
all 24821
all 24822
all 24823
all 24824
all 24825
all 24826
all 24827
all 24828
all 24829
* 1 3655
+ 24831 24731
+ 24832 1457
+ 24730 24833
+ 1451 24834
v n83
* 18 3655
+ 24837 24724
+ 24838 1457
+ 24836 24839
+ 1464 24840
= 24835 24841
+ 24831 24724
+ 1475 24843
+ 24844 1457
+ 24517 24845
+ 1473 24846
+ 1484 24843
+ 24848 1457
+ 24626 24849
+ 1482 24850
= 24847 24851
imp 24852 11
imp 24842 24853
imp 24854 11
+ 24843 1484
+ 24730 24856
+ 1495 24857
+ 24843 1475
+ 24836 24859
+ 1502 24860
= 24858 24861
+ 1457 24832
+ 24863 1484
+ 24517 24864
+ 1508 24865
+ 1457 24838
+ 24867 1475
+ 24626 24868
+ 1514 24869
= 24866 24870
imp 24871 11
imp 24862 24872
imp 24873 11
+ 24838 1475
+ 24730 24875
+ 1525 24876
+ 24832 1484
+ 24836 24878
+ 1531 24879
= 24877 24880
+ 1484 24838
+ 24882 1475
+ 24517 24883
+ 1537 24884
+ 1475 24832
+ 24886 1484
+ 24626 24887
+ 1543 24888
= 24885 24889
imp 24890 11
imp 24881 24891
imp 24892 11
imp 24893 1997
imp 24894 11
imp 24895 11
imp 24874 24896
imp 24897 11
imp 24898 11
imp 24855 24899
imp 24900 11
imp 24901 2524
imp 1448 24902
imp 1431 24903
imp 1380 24904
all 24905
all 24906
all 24907
all 24908
all 24909
all 24910
all 24911
all 24912
all 24913
all 24914
all 24915
all 24916
all 24917
all 24918
all 24919
all 24920
all 24921
all 24922
all 24923
all 24924
all 24925
all 24926
all 24927
all 24928
all 24929
all 24930
all 24931
all 24932
all 24933
all 24934
* 1 4070
+ 24936 1453
+ 24937 1457
+ 24836 24938
+ 1451 24939
v n84
* 18 4070
+ 24942 1466
+ 24943 1457
+ 24941 24944
+ 1464 24945
= 24940 24946
+ 24936 1466
+ 1475 24948
+ 24949 1457
+ 24626 24950
+ 1473 24951
+ 1484 24948
+ 24953 1457
+ 24730 24954
+ 1482 24955
= 24952 24956
imp 24957 11
imp 24947 24958
imp 24959 11
+ 24948 1484
+ 24836 24961
+ 1495 24962
+ 24948 1475
+ 24941 24964
+ 1502 24965
= 24963 24966
+ 1457 24937
+ 24968 1484
+ 24626 24969
+ 1508 24970
+ 1457 24943
+ 24972 1475
+ 24730 24973
+ 1514 24974
= 24971 24975
imp 24976 11
imp 24967 24977
imp 24978 11
+ 24943 1475
+ 24836 24980
+ 1525 24981
+ 24937 1484
+ 24941 24983
+ 1531 24984
= 24982 24985
+ 1484 24943
+ 24987 1475
+ 24626 24988
+ 1537 24989
+ 1475 24937
+ 24991 1484
+ 24730 24992
+ 1543 24993
= 24990 24994
imp 24995 11
imp 24986 24996
imp 24997 11
imp 24998 1997
imp 24999 11
imp 25000 11
imp 24979 25001
imp 25002 11
imp 25003 11
imp 24960 25004
imp 25005 11
imp 25006 2524
imp 1448 25007
imp 1431 25008
imp 1380 25009
all 25010
all 25011
all 25012
all 25013
all 25014
all 25015
all 25016
all 25017
all 25018
all 25019
all 25020
all 25021
all 25022
all 25023
all 25024
all 25025
all 25026
all 25027
all 25028
all 25029
all 25030
all 25031
all 25032
all 25033
all 25034
all 25035
all 25036
all 25037
all 25038
all 25039
all 25040
+ 24941 1458
+ 1451 25042
v n85
+ 25044 1468
+ 1464 25045
= 25043 25046
+ 24730 1478
+ 1473 25048
+ 24836 1486
+ 1482 25050
= 25049 25051
imp 25052 11
imp 25047 25053
imp 25054 11
+ 24941 1496
+ 1495 25056
+ 25044 1503
+ 1502 25058
= 25057 25059
+ 24730 1510
+ 1508 25061
+ 24836 1516
+ 1514 25063
= 25062 25064
imp 25065 11
imp 25060 25066
imp 25067 11
+ 24941 1526
+ 1525 25069
+ 25044 1532
+ 1531 25071
= 25070 25072
+ 24730 1539
+ 1537 25074
+ 24836 1545
+ 1543 25076
= 25075 25077
imp 25078 11
imp 25073 25079
imp 25080 11
imp 25081 1997
imp 25082 11
imp 25083 11
imp 25068 25084
imp 25085 11
imp 25086 11
imp 25055 25087
imp 25088 11
imp 25089 2524
imp 1448 25090
imp 1431 25091
imp 1380 25092
all 25093
all 25094
all 25095
all 25096
all 25097
all 25098
all 25099
all 25100
all 25101
all 25102
all 25103
all 25104
all 25105
all 25106
all 25107
all 25108
all 25109
all 25110
all 25111
all 25112
all 25113
all 25114
all 25115
all 25116
all 25117
all 25118
all 25119
all 25120
all 25121
all 25122
all 25123
all 25124
+ 25044 1458
+ 1451 25126
v n86
+ 25128 1468
+ 1464 25129
= 25127 25130
+ 24941 1486
+ 1482 25132
= 1480 25133
imp 25134 11
imp 25131 25135
imp 25136 11
+ 25044 1496
+ 1495 25138
+ 25128 1503
+ 1502 25140
= 25139 25141
+ 24941 1516
+ 1514 25143
= 1512 25144
imp 25145 11
imp 25142 25146
imp 25147 11
+ 25044 1526
+ 1525 25149
+ 25128 1532
+ 1531 25151
= 25150 25152
+ 24941 1545
+ 1543 25154
= 1541 25155
imp 25156 11
imp 25153 25157
imp 25158 11
imp 25159 1997
imp 25160 11
imp 25161 11
imp 25148 25162
imp 25163 11
imp 25164 11
imp 25137 25165
imp 25166 11
imp 25167 2524
imp 1448 25168
imp 1431 25169
imp 1380 25170
all 25171
all 25172
all 25173
all 25174
all 25175
all 25176
all 25177
all 25178
all 25179
all 25180
all 25181
all 25182
all 25183
all 25184
all 25185
all 25186
all 25187
all 25188
all 25189
all 25190
all 25191
all 25192
all 25193
all 25194
all 25195
all 25196
all 25197
all 25198
all 25199
all 25200
all 25201
all 25202
all 25203
+ 25128 1458
+ 1451 25205
v n87
+ 25207 1468
+ 1464 25208
= 25206 25209
imp 25210 1490
imp 25211 11
+ 25128 1496
+ 1495 25213
+ 25207 1503
+ 1502 25215
= 25214 25216
imp 25217 1520
imp 25218 11
+ 25128 1526
+ 1525 25220
+ 25207 1532
+ 1531 25222
= 25221 25223
imp 25224 1549
imp 25225 11
imp 25226 1997
imp 25227 11
imp 25228 11
imp 25219 25229
imp 25230 11
imp 25231 11
imp 25212 25232
imp 25233 11
imp 25234 2524
imp 1448 25235
imp 1431 25236
imp 1380 25237
all 25238
all 25239
all 25240
all 25241
all 25242
all 25243
all 25244
all 25245
all 25246
all 25247
all 25248
all 25249
all 25250
all 25251
all 25252
all 25253
all 25254
all 25255
all 25256
all 25257
all 25258
all 25259
all 25260
all 25261
all 25262
all 25263
all 25264
all 25265
all 25266
all 25267
all 25268
all 25269
all 25270
all 25271
v n88
+ 25273 1468
+ 1464 25274
= 1460 25275
imp 25276 1490
imp 25277 11
+ 25273 1503
+ 1502 25279
= 1498 25280
imp 25281 1520
imp 25282 11
+ 25273 1532
+ 1531 25284
= 1528 25285
imp 25286 1549
imp 25287 11
imp 25288 1997
imp 25289 11
imp 25290 11
imp 25283 25291
imp 25292 11
imp 25293 11
imp 25278 25294
imp 25295 11
imp 25296 2524
imp 1448 25297
imp 1431 25298
imp 1380 25299
all 25300
all 25301
all 25302
all 25303
all 25304
all 25305
all 25306
all 25307
all 25308
all 25309
all 25310
all 25311
all 25312
all 25313
all 25314
all 25315
all 25316
all 25317
all 25318
all 25319
all 25320
all 25321
all 25322
all 25323
all 25324
all 25325
all 25326
all 25327
all 25328
all 25329
all 25330
all 25331
all 25332
all 25333
all 25334
mp 2565 13683 13683
spec 2564 2569 25336
spec 25335 631 25337
spec 25272 614 25338
spec 25204 651 25339
spec 25125 93 25340
spec 25041 91 25341
spec 24935 98 25342
spec 24830 96 25343
spec 24723 2608 25344
spec 24620 749 25345
spec 24490 743 25346
spec 24360 763 25347
spec 24222 757 25348
spec 24090 901 25349
spec 23898 899 25350
spec 23707 904 25351
spec 23509 0 25352
spec 23320 3 25353
spec 23003 6 25354
spec 22692 8 25355
spec 22370 313 25356
spec 22054 311 25357
spec 21637 318 25358
spec 21234 316 25359
spec 20818 394 25360
spec 20484 385 25361
spec 20113 415 25362
spec 19757 405 25363
spec 19396 116 25364
spec 19139 119 25365
spec 18795 126 25366
spec 18421 123 25367
spec 18030 16 25368
spec 17636 19 25369
spec 17231 22 25370
spec 16722 24 25371
spec 16212 70 25372
mp 16055 25373 13683
mp 16045 25374 13683
mp 16024 25375 13683
mp 2660 25376 13683
mp 16017 13683 25377
intro 25378
gen 25379
mp 2662 13683 25380
intro 25381
dne 25382
mp 15921 13683 25383
intro 25384
gen 25385
mp 2665 13683 25386
intro 25387
dne 25388
mp 15825 13683 25389
intro 25390
gen 25391
mp 2668 13683 25392
intro 25393
dne 25394
mp 15729 13683 25395
intro 25396
gen 25397
mp 2671 13683 25398
intro 25399
dne 25400
mp 15633 13683 25401
intro 25402
gen 25403
mp 2674 13683 25404
intro 25405
dne 25406
mp 15537 13683 25407
intro 25408
gen 25409
mp 2677 13683 25410
intro 25411
dne 25412
mp 15441 13683 25413
intro 25414
gen 25415
mp 2680 13683 25416
intro 25417
dne 25418
mp 15345 13683 25419
intro 25420
gen 25421
mp 2683 13683 25422
intro 25423
dne 25424
mp 15249 13683 25425
intro 25426
gen 25427
mp 2686 13683 25428
intro 25429
dne 25430
mp 15153 13683 25431
intro 25432
gen 25433
mp 2689 13683 25434
intro 25435
dne 25436
mp 15057 13683 25437
intro 25438
gen 25439
mp 2692 13683 25440
intro 25441
dne 25442
mp 14961 13683 25443
intro 25444
gen 25445
mp 2695 13683 25446
intro 25447
dne 25448
mp 14865 13683 25449
intro 25450
gen 25451
mp 2698 13683 25452
intro 25453
dne 25454
mp 14769 13683 25455
intro 25456
gen 25457
mp 2701 13683 25458
intro 25459
dne 25460
mp 14673 13683 25461
intro 25462
gen 25463
mp 2704 13683 25464
intro 25465
dne 25466
mp 14577 13683 25467
intro 25468
gen 25469
mp 2707 13683 25470
intro 25471
dne 25472
mp 14481 13683 25473
intro 25474
gen 25475
mp 2710 13683 25476
intro 25477
dne 25478
mp 14385 13683 25479
intro 25480
gen 25481
mp 2713 13683 25482
intro 25483
dne 25484
mp 14289 13683 25485
intro 25486
gen 25487
mp 2716 13683 25488
intro 25489
dne 25490
mp 14193 13683 25491
intro 25492
gen 25493
mp 2719 13683 25494
intro 25495
dne 25496
mp 14097 13683 25497
intro 25498
gen 25499
mp 2722 13683 25500
intro 25501
dne 25502
mp 14001 13683 25503
intro 25504
gen 25505
mp 2725 13683 25506
intro 25507
dne 25508
mp 13905 13683 25509
intro 25510
gen 25511
mp 2728 13683 25512
intro 25513
dne 25514
mp 13809 13683 25515
intro 25516
gen 25517
mp 2731 13713 25518
intro 25519
dne 25520
intro 25521
mp 2404 13683 13683
intro 25523
intro 25524
mp 2406 13683 25525
intro 25526
dne 25527
mp 2404 25522 25528
intro 25529
mp 2376 13683 13683
intro 25531
intro 25532
mp 2406 13683 25533
intro 25534
dne 25535
mp 2376 25530 25536
intro 25537
mp 2407 13683 13683
intro 25539
intro 25540
mp 2409 13683 25541
intro 25542
dne 25543
mp 2407 25538 25544
intro 25545
mp 2323 13683 13683
intro 25547
intro 25548
mp 2409 13683 25549
intro 25550
dne 25551
mp 2323 25546 25552
intro 25553
mp 2410 13683 13683
intro 25555
intro 25556
mp 2412 13683 25557
intro 25558
dne 25559
mp 2410 25554 25560
intro 25561
mp 2266 13683 13683
intro 25563
intro 25564
mp 2412 13683 25565
intro 25566
dne 25567
mp 2266 25562 25568
intro 25569
mp 2413 13683 13683
intro 25571
intro 25572
mp 2415 13683 25573
intro 25574
dne 25575
mp 2413 25570 25576
intro 25577
mp 2212 13683 13683
intro 25579
intro 25580
mp 2415 13683 25581
intro 25582
dne 25583
mp 2212 25578 25584
intro 25585
mp 2416 13683 13683
intro 25587
intro 25588
mp 2418 13683 25589
intro 25590
dne 25591
mp 2416 25586 25592
intro 25593
mp 2173 13683 13683
intro 25595
intro 25596
mp 2418 13683 25597
intro 25598
dne 25599
mp 2173 25594 25600
intro 25601
mp 2419 13683 13683
intro 25603
intro 25604
mp 2421 13683 25605
intro 25606
dne 25607
mp 2419 25602 25608
intro 25609
mp 2100 13683 13683
intro 25611
intro 25612
mp 2421 13683 25613
intro 25614
dne 25615
mp 2100 25610 25616
intro 25617
mp 2422 13683 13683
intro 25619
intro 25620
mp 2424 13683 25621
intro 25622
dne 25623
mp 2422 25618 25624
intro 25625
mp 2079 13683 13683
intro 25627
intro 25628
mp 2424 13683 25629
intro 25630
dne 25631
mp 2079 25626 25632
intro 25633
mp 2425 13683 13683
intro 25635
intro 25636
mp 2427 13683 25637
intro 25638
dne 25639
mp 2425 25634 25640
intro 25641
mp 2057 13683 13683
intro 25643
intro 25644
mp 2427 13683 25645
intro 25646
dne 25647
mp 2057 25642 25648
intro 25649
mp 2428 13683 13683
intro 25651
intro 25652
mp 2430 13683 25653
intro 25654
dne 25655
mp 2428 25650 25656
intro 25657
mp 1954 13683 13683
intro 25659
intro 25660
mp 2430 13683 25661
intro 25662
dne 25663
mp 1954 25658 25664
intro 25665
mp 2431 25666 13683
intro 25667
intro 25668
gen 25669
gen 25670
gen 25671
gen 25672
gen 25673
gen 25674
gen 25675
gen 25676
gen 25677
gen 25678
gen 25679
gen 25680
gen 25681
gen 25682
gen 25683
gen 25684
gen 25685
gen 25686
gen 25687
gen 25688
gen 25689
gen 25690
gen 25691
gen 25692
gen 25693
gen 25694
gen 25695
gen 25696
gen 25697
intro 25698
intro 25699
intro 25700
intro 13683
mp 2566 25701 25702
intro 25703
mp 1370 25704 25702"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, ((((((((n8 + 0) = (n9 + 0)) → (((n10 + 0) = (n11 + 0)) → False)) → False) → False) → ((((((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((((0 * n28) + ((Nat.succ 0) * n29)) + ((0 * n30) + ((Nat.succ 0) * n31))) + n1) = (((((Nat.succ 0) * n28) + (0 * n29)) + (((Nat.succ 0) * n30) + (0 * n31))) + n0)) → (((((((0 * n30) + ((Nat.succ 0) * n31)) + (((Nat.succ 0) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ 0) * n31))) + n3) = ((((((Nat.succ 0) * n30) + (0 * n31)) + ((0 * n28) + ((Nat.succ 0) * n29))) + (((Nat.succ 0) * n30) + (0 * n31))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((((0 * n28) + ((Nat.succ 0) * n29)) + ((0 * n30) + ((Nat.succ 0) * n31))) + n5) = (((((Nat.succ 0) * n28) + (0 * n29)) + (((Nat.succ 0) * n30) + (0 * n31))) + n4)) → (((((((0 * n30) + ((Nat.succ 0) * n31)) + (((Nat.succ 0) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ 0) * n31))) + n7) = ((((((Nat.succ 0) * n30) + (0 * n31)) + ((0 * n28) + ((Nat.succ 0) * n29))) + (((Nat.succ 0) * n30) + (0 * n31))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((((0 * n28) + ((Nat.succ 0) * n29)) + ((0 * n30) + ((Nat.succ 0) * n31))) + n9) = (((((Nat.succ 0) * n28) + (0 * n29)) + (((Nat.succ 0) * n30) + (0 * n31))) + n8)) → (((((((0 * n30) + ((Nat.succ 0) * n31)) + (((Nat.succ 0) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ 0) * n31))) + n11) = ((((((Nat.succ 0) * n30) + (0 * n31)) + ((0 * n28) + ((Nat.succ 0) * n29))) + (((Nat.succ 0) * n30) + (0 * n31))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((((((((n28 * n0) + (n29 * n1)) + ((n31 * n2) + (n30 * n3))) + (((n32 * n4) + (n33 * n5)) + ((n35 * n6) + (n34 * n7)))) + 0) = (((((n29 * n0) + (n28 * n1)) + ((n30 * n2) + (n31 * n3))) + (((n33 * n4) + (n32 * n5)) + ((n34 * n6) + (n35 * n7)))) + (Nat.succ 0))) → ((((((((n28 * n2) + (n29 * n3)) + ((n30 * n0) + (n31 * n1))) + ((n31 * n2) + (n30 * n3))) + ((((n32 * n6) + (n33 * n7)) + ((n34 * n4) + (n35 * n5))) + ((n35 * n6) + (n34 * n7)))) + 0) = ((((((n29 * n2) + (n28 * n3)) + ((n31 * n0) + (n30 * n1))) + ((n30 * n2) + (n31 * n3))) + ((((n33 * n6) + (n32 * n7)) + ((n35 * n4) + (n34 * n5))) + ((n34 * n6) + (n35 * n7)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((((n12 * n28) + (n13 * n29)) + ((n15 * n30) + (n14 * n31))) + 0) = ((((n13 * n28) + (n12 * n29)) + ((n14 * n30) + (n15 * n31))) + (Nat.succ 0))) → (((((((n12 * n30) + (n13 * n31)) + ((n14 * n28) + (n15 * n29))) + ((n15 * n30) + (n14 * n31))) + 0) = (((((n13 * n30) + (n12 * n31)) + ((n15 * n28) + (n14 * n29))) + ((n14 * n30) + (n15 * n31))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n29) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n28)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n31) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n30)) → False)) → False) → ((((((((n28 * n0) + (n29 * n1)) + ((n31 * n2) + (n30 * n3))) + n17) = ((((n29 * n0) + (n28 * n1)) + ((n30 * n2) + (n31 * n3))) + n16)) → (((((((n28 * n2) + (n29 * n3)) + ((n30 * n0) + (n31 * n1))) + ((n31 * n2) + (n30 * n3))) + n19) = (((((n29 * n2) + (n28 * n3)) + ((n31 * n0) + (n30 * n1))) + ((n30 * n2) + (n31 * n3))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n29) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n28)) → (((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n31) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n30)) → False)) → False) → ((((((((n28 * n4) + (n29 * n5)) + ((n31 * n6) + (n30 * n7))) + n21) = ((((n29 * n4) + (n28 * n5)) + ((n30 * n6) + (n31 * n7))) + n20)) → (((((((n28 * n6) + (n29 * n7)) + ((n30 * n4) + (n31 * n5))) + ((n31 * n6) + (n30 * n7))) + n23) = (((((n29 * n6) + (n28 * n7)) + ((n31 * n4) + (n30 * n5))) + ((n30 * n6) + (n31 * n7))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n29) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n28)) → (((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n31) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n30)) → False)) → False) → ((((((((n28 * n8) + (n29 * n9)) + ((n31 * n10) + (n30 * n11))) + n25) = ((((n29 * n8) + (n28 * n9)) + ((n30 * n10) + (n31 * n11))) + n24)) → (((((((n28 * n10) + (n29 * n11)) + ((n30 * n8) + (n31 * n9))) + ((n31 * n10) + (n30 * n11))) + n27) = (((((n29 * n10) + (n28 * n11)) + ((n31 * n8) + (n30 * n9))) + ((n30 * n10) + (n31 * n11))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n16 + n20) + (((n13 * n24) + (n12 * n25)) + ((n14 * n26) + (n15 * n27)))) = ((n17 + n21) + (((n12 * n24) + (n13 * n25)) + ((n15 * n26) + (n14 * n27))))) → ((((n18 + n22) + ((((n13 * n26) + (n12 * n27)) + ((n15 * n24) + (n14 * n25))) + ((n14 * n26) + (n15 * n27)))) = ((n19 + n23) + ((((n12 * n26) + (n13 * n27)) + ((n14 * n24) + (n15 * n25))) + ((n15 * n26) + (n14 * n27))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, (((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, (((∀ n41 : Nat, (((∀ n42 : Nat, (((∀ n43 : Nat, (((∀ n44 : Nat, (((∀ n45 : Nat, (((∀ n46 : Nat, (((∀ n47 : Nat, (((∀ n48 : Nat, (((∀ n49 : Nat, (((∀ n50 : Nat, (((∀ n51 : Nat, ((((((((((0 * n32) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n33)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n34) + (0 * n35))) + (n1 + (((0 * n28) + ((Nat.succ 0) * n29)) + ((0 * n30) + (0 * n31))))) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n32) + (0 * n33)) + ((0 * n34) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n35))) + (n0 + ((((Nat.succ 0) * n28) + (0 * n29)) + ((0 * n30) + (0 * n31)))))) → (((((((0 * n34) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n35)) + ((0 * n32) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n33))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n34) + (0 * n35))) + (n3 + ((((0 * n30) + ((Nat.succ 0) * n31)) + ((0 * n28) + (0 * n29))) + ((0 * n30) + (0 * n31))))) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n34) + (0 * n35)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n32) + (0 * n33))) + ((0 * n34) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n35))) + (n2 + (((((Nat.succ 0) * n30) + (0 * n31)) + ((0 * n28) + (0 * n29))) + ((0 * n30) + (0 * n31)))))) → False)) → False) → ((((((((((0 * n36) + ((Nat.succ 0) * n37)) + ((0 * n38) + ((Nat.succ 0) * n39))) + (n1 + (((0 * n28) + (0 * n29)) + (((Nat.succ 0) * n30) + (0 * n31))))) = (((((Nat.succ 0) * n36) + (0 * n37)) + (((Nat.succ 0) * n38) + (0 * n39))) + (n0 + (((0 * n28) + (0 * n29)) + ((0 * n30) + ((Nat.succ 0) * n31)))))) → (((((((0 * n38) + ((Nat.succ 0) * n39)) + (((Nat.succ 0) * n36) + (0 * n37))) + ((0 * n38) + ((Nat.succ 0) * n39))) + (n3 + ((((0 * n30) + (0 * n31)) + ((0 * n28) + ((Nat.succ 0) * n29))) + (((Nat.succ 0) * n30) + (0 * n31))))) = ((((((Nat.succ 0) * n38) + (0 * n39)) + ((0 * n36) + ((Nat.succ 0) * n37))) + (((Nat.succ 0) * n38) + (0 * n39))) + (n2 + ((((0 * n30) + (0 * n31)) + (((Nat.succ 0) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ 0) * n31)))))) → False)) → False) → ((((((((((0 * n40) + ((Nat.succ 0) * n41)) + ((0 * n42) + ((Nat.succ 0) * n43))) + (n1 + ((((Nat.succ 0) * n28) + (0 * n29)) + ((0 * n30) + ((Nat.succ 0) * n31))))) = (((((Nat.succ 0) * n40) + (0 * n41)) + (((Nat.succ 0) * n42) + (0 * n43))) + (n0 + (((0 * n28) + ((Nat.succ 0) * n29)) + (((Nat.succ 0) * n30) + (0 * n31)))))) → (((((((0 * n42) + ((Nat.succ 0) * n43)) + (((Nat.succ 0) * n40) + (0 * n41))) + ((0 * n42) + ((Nat.succ 0) * n43))) + (n3 + (((((Nat.succ 0) * n30) + (0 * n31)) + (((Nat.succ 0) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ 0) * n31))))) = ((((((Nat.succ 0) * n42) + (0 * n43)) + ((0 * n40) + ((Nat.succ 0) * n41))) + (((Nat.succ 0) * n42) + (0 * n43))) + (n2 + ((((0 * n30) + ((Nat.succ 0) * n31)) + ((0 * n28) + ((Nat.succ 0) * n29))) + (((Nat.succ 0) * n30) + (0 * n31)))))) → False)) → False) → ((((((((((0 * n44) + (0 * n45)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n46) + (0 * n47))) + n9) = ((((0 * n44) + (0 * n45)) + ((0 * n46) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n47))) + n8)) → (((((((0 * n46) + (0 * n47)) + ((0 * n44) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n45))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n46) + (0 * n47))) + n11) = (((((0 * n46) + (0 * n47)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n44) + (0 * n45))) + ((0 * n46) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n47))) + n10)) → False)) → False) → (((((∀ n52 : Nat, (((∀ n53 : Nat, (((∀ n54 : Nat, (((∀ n55 : Nat, ((((((((((n44 * n44) + (n45 * n45)) + ((n47 * n46) + (n46 * n47))) + n53) = ((((n45 * n44) + (n44 * n45)) + ((n46 * n46) + (n47 * n47))) + n52)) → (((((((n44 * n46) + (n45 * n47)) + ((n46 * n44) + (n47 * n45))) + ((n47 * n46) + (n46 * n47))) + n55) = (((((n45 * n46) + (n44 * n47)) + ((n47 * n44) + (n46 * n45))) + ((n46 * n46) + (n47 * n47))) + n54)) → False)) → False) → ((((((((n52 * n44) + (n53 * n45)) + ((n55 * n46) + (n54 * n47))) + n49) = ((((n53 * n44) + (n52 * n45)) + ((n54 * n46) + (n55 * n47))) + n48)) → (((((((n52 * n46) + (n53 * n47)) + ((n54 * n44) + (n55 * n45))) + ((n55 * n46) + (n54 * n47))) + n51) = (((((n53 * n46) + (n52 * n47)) + ((n55 * n44) + (n54 * n45))) + ((n54 * n46) + (n55 * n47))) + n50)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((((n32 * (((n36 * n40) + (n37 * n41)) + ((n39 * n42) + (n38 * n43)))) + (n33 * (((n37 * n40) + (n36 * n41)) + ((n38 * n42) + (n39 * n43))))) + ((n35 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n34 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43)))))) + (((n13 * n48) + (n12 * n49)) + ((n14 * n50) + (n15 * n51)))) = ((((n33 * (((n36 * n40) + (n37 * n41)) + ((n39 * n42) + (n38 * n43)))) + (n32 * (((n37 * n40) + (n36 * n41)) + ((n38 * n42) + (n39 * n43))))) + ((n34 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n35 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43)))))) + (((n12 * n48) + (n13 * n49)) + ((n15 * n50) + (n14 * n51))))) → (((((((n32 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n33 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43))))) + ((n34 * (((n36 * n40) + (n37 * n41)) + ((n39 * n42) + (n38 * n43)))) + (n35 * (((n37 * n40) + (n36 * n41)) + ((n38 * n42) + (n39 * n43)))))) + ((n35 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n34 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43)))))) + ((((n13 * n50) + (n12 * n51)) + ((n15 * n48) + (n14 * n49))) + ((n14 * n50) + (n15 * n51)))) = (((((n33 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n32 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43))))) + ((n35 * (((n36 * n40) + (n37 * n41)) + ((n39 * n42) + (n38 * n43)))) + (n34 * (((n37 * n40) + (n36 * n41)) + ((n38 * n42) + (n39 * n43)))))) + ((n34 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n35 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43)))))) + ((((n12 * n50) + (n13 * n51)) + ((n14 * n48) + (n15 * n49))) + ((n15 * n50) + (n14 * n51))))) → False)) → False) → ((((((∀ n52 : Nat, (((∀ n53 : Nat, (((∀ n54 : Nat, (((∀ n55 : Nat, ((((((((0 * n52) + ((Nat.succ 0) * n53)) + ((0 * n54) + ((Nat.succ 0) * n55))) + n37) = (((((Nat.succ 0) * n52) + (0 * n53)) + (((Nat.succ 0) * n54) + (0 * n55))) + n36)) → (((((((0 * n54) + ((Nat.succ 0) * n55)) + (((Nat.succ 0) * n52) + (0 * n53))) + ((0 * n54) + ((Nat.succ 0) * n55))) + n39) = ((((((Nat.succ 0) * n54) + (0 * n55)) + ((0 * n52) + ((Nat.succ 0) * n53))) + (((Nat.succ 0) * n54) + (0 * n55))) + n38)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n52 : Nat, (((∀ n53 : Nat, (((∀ n54 : Nat, (((∀ n55 : Nat, ((((((((0 * n52) + ((Nat.succ 0) * n53)) + ((0 * n54) + ((Nat.succ 0) * n55))) + n41) = (((((Nat.succ 0) * n52) + (0 * n53)) + (((Nat.succ 0) * n54) + (0 * n55))) + n40)) → (((((((0 * n54) + ((Nat.succ 0) * n55)) + (((Nat.succ 0) * n52) + (0 * n53))) + ((0 * n54) + ((Nat.succ 0) * n55))) + n43) = ((((((Nat.succ 0) * n54) + (0 * n55)) + ((0 * n52) + ((Nat.succ 0) * n53))) + (((Nat.succ 0) * n54) + (0 * n55))) + n42)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((((∀ n52 : Nat, (((∀ n53 : Nat, (((∀ n54 : Nat, (((∀ n55 : Nat, (((∀ n56 : Nat, (((∀ n57 : Nat, (((∀ n58 : Nat, (((∀ n59 : Nat, (((((((((n52 * n32) + (n53 * n33)) + ((n55 * n34) + (n54 * n35))) + (((n56 * n36) + (n57 * n37)) + ((n59 * n38) + (n58 * n39)))) + 0) = (((((n53 * n32) + (n52 * n33)) + ((n54 * n34) + (n55 * n35))) + (((n57 * n36) + (n56 * n37)) + ((n58 * n38) + (n59 * n39)))) + (Nat.succ 0))) → ((((((((n52 * n34) + (n53 * n35)) + ((n54 * n32) + (n55 * n33))) + ((n55 * n34) + (n54 * n35))) + ((((n56 * n38) + (n57 * n39)) + ((n58 * n36) + (n59 * n37))) + ((n59 * n38) + (n58 * n39)))) + 0) = ((((((n53 * n34) + (n52 * n35)) + ((n55 * n32) + (n54 * n33))) + ((n54 * n34) + (n55 * n35))) + ((((n57 * n38) + (n56 * n39)) + ((n59 * n36) + (n58 * n37))) + ((n58 * n38) + (n59 * n39)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n52 : Nat, (((∀ n53 : Nat, (((∀ n54 : Nat, (((∀ n55 : Nat, (((∀ n56 : Nat, (((∀ n57 : Nat, (((∀ n58 : Nat, (((∀ n59 : Nat, (((((((((n52 * n32) + (n53 * n33)) + ((n55 * n34) + (n54 * n35))) + (((n56 * n40) + (n57 * n41)) + ((n59 * n42) + (n58 * n43)))) + 0) = (((((n53 * n32) + (n52 * n33)) + ((n54 * n34) + (n55 * n35))) + (((n57 * n40) + (n56 * n41)) + ((n58 * n42) + (n59 * n43)))) + (Nat.succ 0))) → ((((((((n52 * n34) + (n53 * n35)) + ((n54 * n32) + (n55 * n33))) + ((n55 * n34) + (n54 * n35))) + ((((n56 * n42) + (n57 * n43)) + ((n58 * n40) + (n59 * n41))) + ((n59 * n42) + (n58 * n43)))) + 0) = ((((((n53 * n34) + (n52 * n35)) + ((n55 * n32) + (n54 * n33))) + ((n54 * n34) + (n55 * n35))) + ((((n57 * n42) + (n56 * n43)) + ((n59 * n40) + (n58 * n41))) + ((n58 * n42) + (n59 * n43)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n52 : Nat, (((∀ n53 : Nat, (((∀ n54 : Nat, (((∀ n55 : Nat, (((∀ n56 : Nat, (((∀ n57 : Nat, (((∀ n58 : Nat, (((∀ n59 : Nat, (((((((((n52 * n36) + (n53 * n37)) + ((n55 * n38) + (n54 * n39))) + (((n56 * n40) + (n57 * n41)) + ((n59 * n42) + (n58 * n43)))) + 0) = (((((n53 * n36) + (n52 * n37)) + ((n54 * n38) + (n55 * n39))) + (((n57 * n40) + (n56 * n41)) + ((n58 * n42) + (n59 * n43)))) + (Nat.succ 0))) → ((((((((n52 * n38) + (n53 * n39)) + ((n54 * n36) + (n55 * n37))) + ((n55 * n38) + (n54 * n39))) + ((((n56 * n42) + (n57 * n43)) + ((n58 * n40) + (n59 * n41))) + ((n59 * n42) + (n58 * n43)))) + 0) = ((((((n53 * n38) + (n52 * n39)) + ((n55 * n36) + (n54 * n37))) + ((n54 * n38) + (n55 * n39))) + ((((n57 * n42) + (n56 * n43)) + ((n59 * n40) + (n58 * n41))) + ((n58 * n42) + (n59 * n43)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((n32 + 0) = (n33 + 0)) → (((n34 + 0) = (n35 + 0)) → False)) → False) → False) → ((((((((n36 + 0) = (n37 + 0)) → (((n38 + 0) = (n39 + 0)) → False)) → False) → False) → ((((((n40 + 0) = (n41 + 0)) → (((n42 + 0) = (n43 + 0)) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (∀ n29 : Nat, (∀ n30 : Nat, (∀ n31 : Nat, (∀ n32 : Nat, (∀ n33 : Nat, (∀ n34 : Nat, (∀ n35 : Nat, (∀ n36 : Nat, ((((((n8 + 0) = (n9 + 0)) → (((n10 + 0) = (n11 + 0)) → False)) → False) → False) → (((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, ((((((((n12 * n37) + (n13 * n38)) + ((n15 * n39) + (n14 * n40))) + 0) = ((((n13 * n37) + (n12 * n38)) + ((n14 * n39) + (n15 * n40))) + (Nat.succ 0))) → (((((((n12 * n39) + (n13 * n40)) + ((n14 * n37) + (n15 * n38))) + ((n15 * n39) + (n14 * n40))) + 0) = (((((n13 * n39) + (n12 * n40)) + ((n15 * n37) + (n14 * n38))) + ((n14 * n39) + (n15 * n40))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n8 * n8) + (n9 * n9)) + ((n9 * n10) + (n8 * n11))) + ((n10 * n10) + (n11 * n11))) + 0) = (((((n9 * n8) + (n8 * n9)) + ((n8 * n10) + (n9 * n11))) + ((n11 * n10) + (n10 * n11))) + n36)) → ((((((((((0 * n16) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n17)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n18) + (0 * n19))) + (n1 + (((0 * n4) + ((Nat.succ 0) * n5)) + ((0 * n6) + (0 * n7))))) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n16) + (0 * n17)) + ((0 * n18) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n19))) + (n0 + ((((Nat.succ 0) * n4) + (0 * n5)) + ((0 * n6) + (0 * n7)))))) → (((((((0 * n18) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n19)) + ((0 * n16) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n17))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n18) + (0 * n19))) + (n3 + ((((0 * n6) + ((Nat.succ 0) * n7)) + ((0 * n4) + (0 * n5))) + ((0 * n6) + (0 * n7))))) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n18) + (0 * n19)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n16) + (0 * n17))) + ((0 * n18) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n19))) + (n2 + (((((Nat.succ 0) * n6) + (0 * n7)) + ((0 * n4) + (0 * n5))) + ((0 * n6) + (0 * n7)))))) → False)) → False) → ((((((((((0 * n20) + ((Nat.succ 0) * n21)) + ((0 * n22) + ((Nat.succ 0) * n23))) + (n1 + (((0 * n4) + (0 * n5)) + (((Nat.succ 0) * n6) + (0 * n7))))) = (((((Nat.succ 0) * n20) + (0 * n21)) + (((Nat.succ 0) * n22) + (0 * n23))) + (n0 + (((0 * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ 0) * n7)))))) → (((((((0 * n22) + ((Nat.succ 0) * n23)) + (((Nat.succ 0) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ 0) * n23))) + (n3 + ((((0 * n6) + (0 * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7))))) = ((((((Nat.succ 0) * n22) + (0 * n23)) + ((0 * n20) + ((Nat.succ 0) * n21))) + (((Nat.succ 0) * n22) + (0 * n23))) + (n2 + ((((0 * n6) + (0 * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7)))))) → False)) → False) → ((((((((((0 * n24) + ((Nat.succ 0) * n25)) + ((0 * n26) + ((Nat.succ 0) * n27))) + (n1 + ((((Nat.succ 0) * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ 0) * n7))))) = (((((Nat.succ 0) * n24) + (0 * n25)) + (((Nat.succ 0) * n26) + (0 * n27))) + (n0 + (((0 * n4) + ((Nat.succ 0) * n5)) + (((Nat.succ 0) * n6) + (0 * n7)))))) → (((((((0 * n26) + ((Nat.succ 0) * n27)) + (((Nat.succ 0) * n24) + (0 * n25))) + ((0 * n26) + ((Nat.succ 0) * n27))) + (n3 + (((((Nat.succ 0) * n6) + (0 * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7))))) = ((((((Nat.succ 0) * n26) + (0 * n27)) + ((0 * n24) + ((Nat.succ 0) * n25))) + (((Nat.succ 0) * n26) + (0 * n27))) + (n2 + ((((0 * n6) + ((Nat.succ 0) * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7)))))) → False)) → False) → ((((((((((0 * n28) + (0 * n29)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n30) + (0 * n31))) + n9) = ((((0 * n28) + (0 * n29)) + ((0 * n30) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n31))) + n8)) → (((((((0 * n30) + (0 * n31)) + ((0 * n28) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n29))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n30) + (0 * n31))) + n11) = (((((0 * n30) + (0 * n31)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n31))) + n10)) → False)) → False) → (((((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, ((((((((((n28 * n28) + (n29 * n29)) + ((n31 * n30) + (n30 * n31))) + n38) = ((((n29 * n28) + (n28 * n29)) + ((n30 * n30) + (n31 * n31))) + n37)) → (((((((n28 * n30) + (n29 * n31)) + ((n30 * n28) + (n31 * n29))) + ((n31 * n30) + (n30 * n31))) + n40) = (((((n29 * n30) + (n28 * n31)) + ((n31 * n28) + (n30 * n29))) + ((n30 * n30) + (n31 * n31))) + n39)) → False)) → False) → ((((((((n37 * n28) + (n38 * n29)) + ((n40 * n30) + (n39 * n31))) + n33) = ((((n38 * n28) + (n37 * n29)) + ((n39 * n30) + (n40 * n31))) + n32)) → (((((((n37 * n30) + (n38 * n31)) + ((n39 * n28) + (n40 * n29))) + ((n40 * n30) + (n39 * n31))) + n35) = (((((n38 * n30) + (n37 * n31)) + ((n40 * n28) + (n39 * n29))) + ((n39 * n30) + (n40 * n31))) + n34)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((((n16 * (((n20 * n24) + (n21 * n25)) + ((n23 * n26) + (n22 * n27)))) + (n17 * (((n21 * n24) + (n20 * n25)) + ((n22 * n26) + (n23 * n27))))) + ((n19 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n18 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27)))))) + (((n13 * n32) + (n12 * n33)) + ((n14 * n34) + (n15 * n35)))) = ((((n17 * (((n20 * n24) + (n21 * n25)) + ((n23 * n26) + (n22 * n27)))) + (n16 * (((n21 * n24) + (n20 * n25)) + ((n22 * n26) + (n23 * n27))))) + ((n18 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n19 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27)))))) + (((n12 * n32) + (n13 * n33)) + ((n15 * n34) + (n14 * n35))))) → (((((((n16 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n17 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27))))) + ((n18 * (((n20 * n24) + (n21 * n25)) + ((n23 * n26) + (n22 * n27)))) + (n19 * (((n21 * n24) + (n20 * n25)) + ((n22 * n26) + (n23 * n27)))))) + ((n19 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n18 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27)))))) + ((((n13 * n34) + (n12 * n35)) + ((n15 * n32) + (n14 * n33))) + ((n14 * n34) + (n15 * n35)))) = (((((n17 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n16 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27))))) + ((n19 * (((n20 * n24) + (n21 * n25)) + ((n23 * n26) + (n22 * n27)))) + (n18 * (((n21 * n24) + (n20 * n25)) + ((n22 * n26) + (n23 * n27)))))) + ((n18 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n19 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27)))))) + ((((n12 * n34) + (n13 * n35)) + ((n14 * n32) + (n15 * n33))) + ((n15 * n34) + (n14 * n35))))) → False)) → False) → ((((((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, ((((((((0 * n37) + ((Nat.succ 0) * n38)) + ((0 * n39) + ((Nat.succ 0) * n40))) + n21) = (((((Nat.succ 0) * n37) + (0 * n38)) + (((Nat.succ 0) * n39) + (0 * n40))) + n20)) → (((((((0 * n39) + ((Nat.succ 0) * n40)) + (((Nat.succ 0) * n37) + (0 * n38))) + ((0 * n39) + ((Nat.succ 0) * n40))) + n23) = ((((((Nat.succ 0) * n39) + (0 * n40)) + ((0 * n37) + ((Nat.succ 0) * n38))) + (((Nat.succ 0) * n39) + (0 * n40))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, ((((((((0 * n37) + ((Nat.succ 0) * n38)) + ((0 * n39) + ((Nat.succ 0) * n40))) + n25) = (((((Nat.succ 0) * n37) + (0 * n38)) + (((Nat.succ 0) * n39) + (0 * n40))) + n24)) → (((((((0 * n39) + ((Nat.succ 0) * n40)) + (((Nat.succ 0) * n37) + (0 * n38))) + ((0 * n39) + ((Nat.succ 0) * n40))) + n27) = ((((((Nat.succ 0) * n39) + (0 * n40)) + ((0 * n37) + ((Nat.succ 0) * n38))) + (((Nat.succ 0) * n39) + (0 * n40))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, (((∀ n41 : Nat, (((∀ n42 : Nat, (((∀ n43 : Nat, (((∀ n44 : Nat, (((((((((n37 * n16) + (n38 * n17)) + ((n40 * n18) + (n39 * n19))) + (((n41 * n20) + (n42 * n21)) + ((n44 * n22) + (n43 * n23)))) + 0) = (((((n38 * n16) + (n37 * n17)) + ((n39 * n18) + (n40 * n19))) + (((n42 * n20) + (n41 * n21)) + ((n43 * n22) + (n44 * n23)))) + (Nat.succ 0))) → ((((((((n37 * n18) + (n38 * n19)) + ((n39 * n16) + (n40 * n17))) + ((n40 * n18) + (n39 * n19))) + ((((n41 * n22) + (n42 * n23)) + ((n43 * n20) + (n44 * n21))) + ((n44 * n22) + (n43 * n23)))) + 0) = ((((((n38 * n18) + (n37 * n19)) + ((n40 * n16) + (n39 * n17))) + ((n39 * n18) + (n40 * n19))) + ((((n42 * n22) + (n41 * n23)) + ((n44 * n20) + (n43 * n21))) + ((n43 * n22) + (n44 * n23)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, (((∀ n41 : Nat, (((∀ n42 : Nat, (((∀ n43 : Nat, (((∀ n44 : Nat, (((((((((n37 * n16) + (n38 * n17)) + ((n40 * n18) + (n39 * n19))) + (((n41 * n24) + (n42 * n25)) + ((n44 * n26) + (n43 * n27)))) + 0) = (((((n38 * n16) + (n37 * n17)) + ((n39 * n18) + (n40 * n19))) + (((n42 * n24) + (n41 * n25)) + ((n43 * n26) + (n44 * n27)))) + (Nat.succ 0))) → ((((((((n37 * n18) + (n38 * n19)) + ((n39 * n16) + (n40 * n17))) + ((n40 * n18) + (n39 * n19))) + ((((n41 * n26) + (n42 * n27)) + ((n43 * n24) + (n44 * n25))) + ((n44 * n26) + (n43 * n27)))) + 0) = ((((((n38 * n18) + (n37 * n19)) + ((n40 * n16) + (n39 * n17))) + ((n39 * n18) + (n40 * n19))) + ((((n42 * n26) + (n41 * n27)) + ((n44 * n24) + (n43 * n25))) + ((n43 * n26) + (n44 * n27)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, (((∀ n41 : Nat, (((∀ n42 : Nat, (((∀ n43 : Nat, (((∀ n44 : Nat, (((((((((n37 * n20) + (n38 * n21)) + ((n40 * n22) + (n39 * n23))) + (((n41 * n24) + (n42 * n25)) + ((n44 * n26) + (n43 * n27)))) + 0) = (((((n38 * n20) + (n37 * n21)) + ((n39 * n22) + (n40 * n23))) + (((n42 * n24) + (n41 * n25)) + ((n43 * n26) + (n44 * n27)))) + (Nat.succ 0))) → ((((((((n37 * n22) + (n38 * n23)) + ((n39 * n20) + (n40 * n21))) + ((n40 * n22) + (n39 * n23))) + ((((n41 * n26) + (n42 * n27)) + ((n43 * n24) + (n44 * n25))) + ((n44 * n26) + (n43 * n27)))) + 0) = ((((((n38 * n22) + (n37 * n23)) + ((n40 * n20) + (n39 * n21))) + ((n39 * n22) + (n40 * n23))) + ((((n42 * n26) + (n41 * n27)) + ((n44 * n24) + (n43 * n25))) + ((n43 * n26) + (n44 * n27)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((n16 + 0) = (n17 + 0)) → (((n18 + 0) = (n19 + 0)) → False)) → False) → False) → ((((((((n20 + 0) = (n21 + 0)) → (((n22 + 0) = (n23 + 0)) → False)) → False) → False) → ((((((n24 + 0) = (n25 + 0)) → (((n26 + 0) = (n27 + 0)) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, (((∀ n41 : Nat, (((∀ n42 : Nat, (((∀ n43 : Nat, (((∀ n44 : Nat, (((∀ n45 : Nat, (((∀ n46 : Nat, (((∀ n47 : Nat, (((∀ n48 : Nat, (((∀ n49 : Nat, (((∀ n50 : Nat, (((∀ n51 : Nat, (((∀ n52 : Nat, (((∀ n53 : Nat, (((∀ n54 : Nat, (((∀ n55 : Nat, (((∀ n56 : Nat, (((∀ n57 : Nat, (((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, (((∀ n62 : Nat, (((∀ n63 : Nat, (((∀ n64 : Nat, (((∀ n65 : Nat, (((((((((n45 * n45) + (n46 * n46)) + ((n46 * n47) + (n45 * n48))) + ((n47 * n47) + (n48 * n48))) + 0) = (((((n46 * n45) + (n45 * n46)) + ((n45 * n47) + (n46 * n48))) + ((n48 * n47) + (n47 * n48))) + n65)) → (((((∀ n66 : Nat, ((((Nat.succ n65) + n66) = n36) → False)) → False) → ((((((((n45 + 0) = (n46 + 0)) → (((n47 + 0) = (n48 + 0)) → False)) → False) → False) → ((((((∀ n66 : Nat, (((∀ n67 : Nat, (((∀ n68 : Nat, (((∀ n69 : Nat, ((((((((0 * n66) + ((Nat.succ 0) * n67)) + ((0 * n68) + ((Nat.succ 0) * n69))) + n38) = (((((Nat.succ 0) * n66) + (0 * n67)) + (((Nat.succ 0) * n68) + (0 * n69))) + n37)) → (((((((0 * n68) + ((Nat.succ 0) * n69)) + (((Nat.succ 0) * n66) + (0 * n67))) + ((0 * n68) + ((Nat.succ 0) * n69))) + n40) = ((((((Nat.succ 0) * n68) + (0 * n69)) + ((0 * n66) + ((Nat.succ 0) * n67))) + (((Nat.succ 0) * n68) + (0 * n69))) + n39)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n66 : Nat, (((∀ n67 : Nat, (((∀ n68 : Nat, (((∀ n69 : Nat, ((((((((0 * n66) + ((Nat.succ 0) * n67)) + ((0 * n68) + ((Nat.succ 0) * n69))) + n42) = (((((Nat.succ 0) * n66) + (0 * n67)) + (((Nat.succ 0) * n68) + (0 * n69))) + n41)) → (((((((0 * n68) + ((Nat.succ 0) * n69)) + (((Nat.succ 0) * n66) + (0 * n67))) + ((0 * n68) + ((Nat.succ 0) * n69))) + n44) = ((((((Nat.succ 0) * n68) + (0 * n69)) + ((0 * n66) + ((Nat.succ 0) * n67))) + (((Nat.succ 0) * n68) + (0 * n69))) + n43)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((((∀ n66 : Nat, (((∀ n67 : Nat, (((∀ n68 : Nat, (((∀ n69 : Nat, ((((((((0 * n66) + ((Nat.succ 0) * n67)) + ((0 * n68) + ((Nat.succ 0) * n69))) + n46) = (((((Nat.succ 0) * n66) + (0 * n67)) + (((Nat.succ 0) * n68) + (0 * n69))) + n45)) → (((((((0 * n68) + ((Nat.succ 0) * n69)) + (((Nat.succ 0) * n66) + (0 * n67))) + ((0 * n68) + ((Nat.succ 0) * n69))) + n48) = ((((((Nat.succ 0) * n68) + (0 * n69)) + ((0 * n66) + ((Nat.succ 0) * n67))) + (((Nat.succ 0) * n68) + (0 * n69))) + n47)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n66 : Nat, (((∀ n67 : Nat, (((∀ n68 : Nat, (((∀ n69 : Nat, (((∀ n70 : Nat, (((∀ n71 : Nat, (((∀ n72 : Nat, (((∀ n73 : Nat, (((((((((n66 * n37) + (n67 * n38)) + ((n69 * n39) + (n68 * n40))) + (((n70 * n41) + (n71 * n42)) + ((n73 * n43) + (n72 * n44)))) + 0) = (((((n67 * n37) + (n66 * n38)) + ((n68 * n39) + (n69 * n40))) + (((n71 * n41) + (n70 * n42)) + ((n72 * n43) + (n73 * n44)))) + (Nat.succ 0))) → ((((((((n66 * n39) + (n67 * n40)) + ((n68 * n37) + (n69 * n38))) + ((n69 * n39) + (n68 * n40))) + ((((n70 * n43) + (n71 * n44)) + ((n72 * n41) + (n73 * n42))) + ((n73 * n43) + (n72 * n44)))) + 0) = ((((((n67 * n39) + (n66 * n40)) + ((n69 * n37) + (n68 * n38))) + ((n68 * n39) + (n69 * n40))) + ((((n71 * n43) + (n70 * n44)) + ((n73 * n41) + (n72 * n42))) + ((n72 * n43) + (n73 * n44)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n66 : Nat, (((∀ n67 : Nat, (((∀ n68 : Nat, (((∀ n69 : Nat, ((((((((n49 * n66) + (n50 * n67)) + ((n52 * n68) + (n51 * n69))) + 0) = ((((n50 * n66) + (n49 * n67)) + ((n51 * n68) + (n52 * n69))) + (Nat.succ 0))) → (((((((n49 * n68) + (n50 * n69)) + ((n51 * n66) + (n52 * n67))) + ((n52 * n68) + (n51 * n69))) + 0) = (((((n50 * n68) + (n49 * n69)) + ((n52 * n66) + (n51 * n67))) + ((n51 * n68) + (n52 * n69))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n66 : Nat, (((∀ n67 : Nat, (((∀ n68 : Nat, (((∀ n69 : Nat, ((((((((((n37 * n37) + (n38 * n38)) + ((n40 * n39) + (n39 * n40))) + n67) = ((((n38 * n37) + (n37 * n38)) + ((n39 * n39) + (n40 * n40))) + n66)) → (((((((n37 * n39) + (n38 * n40)) + ((n39 * n37) + (n40 * n38))) + ((n40 * n39) + (n39 * n40))) + n69) = (((((n38 * n39) + (n37 * n40)) + ((n40 * n37) + (n39 * n38))) + ((n39 * n39) + (n40 * n40))) + n68)) → False)) → False) → ((((((((n66 * n37) + (n67 * n38)) + ((n69 * n39) + (n68 * n40))) + n54) = ((((n67 * n37) + (n66 * n38)) + ((n68 * n39) + (n69 * n40))) + n53)) → (((((((n66 * n39) + (n67 * n40)) + ((n68 * n37) + (n69 * n38))) + ((n69 * n39) + (n68 * n40))) + n56) = (((((n67 * n39) + (n66 * n40)) + ((n69 * n37) + (n68 * n38))) + ((n68 * n39) + (n69 * n40))) + n55)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n66 : Nat, (((∀ n67 : Nat, (((∀ n68 : Nat, (((∀ n69 : Nat, ((((((((((n41 * n41) + (n42 * n42)) + ((n44 * n43) + (n43 * n44))) + n67) = ((((n42 * n41) + (n41 * n42)) + ((n43 * n43) + (n44 * n44))) + n66)) → (((((((n41 * n43) + (n42 * n44)) + ((n43 * n41) + (n44 * n42))) + ((n44 * n43) + (n43 * n44))) + n69) = (((((n42 * n43) + (n41 * n44)) + ((n44 * n41) + (n43 * n42))) + ((n43 * n43) + (n44 * n44))) + n68)) → False)) → False) → ((((((((n66 * n41) + (n67 * n42)) + ((n69 * n43) + (n68 * n44))) + n58) = ((((n67 * n41) + (n66 * n42)) + ((n68 * n43) + (n69 * n44))) + n57)) → (((((((n66 * n43) + (n67 * n44)) + ((n68 * n41) + (n69 * n42))) + ((n69 * n43) + (n68 * n44))) + n60) = (((((n67 * n43) + (n66 * n44)) + ((n69 * n41) + (n68 * n42))) + ((n68 * n43) + (n69 * n44))) + n59)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n66 : Nat, (((∀ n67 : Nat, (((∀ n68 : Nat, (((∀ n69 : Nat, ((((((((((n45 * n45) + (n46 * n46)) + ((n48 * n47) + (n47 * n48))) + n67) = ((((n46 * n45) + (n45 * n46)) + ((n47 * n47) + (n48 * n48))) + n66)) → (((((((n45 * n47) + (n46 * n48)) + ((n47 * n45) + (n48 * n46))) + ((n48 * n47) + (n47 * n48))) + n69) = (((((n46 * n47) + (n45 * n48)) + ((n48 * n45) + (n47 * n46))) + ((n47 * n47) + (n48 * n48))) + n68)) → False)) → False) → ((((((((n66 * n45) + (n67 * n46)) + ((n69 * n47) + (n68 * n48))) + n62) = ((((n67 * n45) + (n66 * n46)) + ((n68 * n47) + (n69 * n48))) + n61)) → (((((((n66 * n47) + (n67 * n48)) + ((n68 * n45) + (n69 * n46))) + ((n69 * n47) + (n68 * n48))) + n64) = (((((n67 * n47) + (n66 * n48)) + ((n69 * n45) + (n68 * n46))) + ((n68 * n47) + (n69 * n48))) + n63)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n53 + n57) + (((n50 * n61) + (n49 * n62)) + ((n51 * n63) + (n52 * n64)))) = ((n54 + n58) + (((n49 * n61) + (n50 * n62)) + ((n52 * n63) + (n51 * n64))))) → ((((n55 + n59) + ((((n50 * n63) + (n49 * n64)) + ((n52 * n61) + (n51 * n62))) + ((n51 * n63) + (n52 * n64)))) = ((n56 + n60) + ((((n49 * n63) + (n50 * n64)) + ((n51 * n61) + (n52 * n62))) + ((n52 * n63) + (n51 * n64))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((((((((n8 + 0) = (n9 + 0)) → (((n10 + 0) = (n11 + 0)) → False)) → False) → False) → ((((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n1) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n0)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n3) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n5) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n4)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n7) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n9) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n8)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n11) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, (((((((((n29 * n0) + (n30 * n1)) + ((n32 * n2) + (n31 * n3))) + (((n33 * n4) + (n34 * n5)) + ((n36 * n6) + (n35 * n7)))) + 0) = (((((n30 * n0) + (n29 * n1)) + ((n31 * n2) + (n32 * n3))) + (((n34 * n4) + (n33 * n5)) + ((n35 * n6) + (n36 * n7)))) + (Nat.succ 0))) → ((((((((n29 * n2) + (n30 * n3)) + ((n31 * n0) + (n32 * n1))) + ((n32 * n2) + (n31 * n3))) + ((((n33 * n6) + (n34 * n7)) + ((n35 * n4) + (n36 * n5))) + ((n36 * n6) + (n35 * n7)))) + 0) = ((((((n30 * n2) + (n29 * n3)) + ((n32 * n0) + (n31 * n1))) + ((n31 * n2) + (n32 * n3))) + ((((n34 * n6) + (n33 * n7)) + ((n36 * n4) + (n35 * n5))) + ((n35 * n6) + (n36 * n7)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((n12 * n29) + (n13 * n30)) + ((n15 * n31) + (n14 * n32))) + 0) = ((((n13 * n29) + (n12 * n30)) + ((n14 * n31) + (n15 * n32))) + (Nat.succ 0))) → (((((((n12 * n31) + (n13 * n32)) + ((n14 * n29) + (n15 * n30))) + ((n15 * n31) + (n14 * n32))) + 0) = (((((n13 * n31) + (n12 * n32)) + ((n15 * n29) + (n14 * n30))) + ((n14 * n31) + (n15 * n32))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n30) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n29)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n32) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n31)) → False)) → False) → ((((((((n29 * n0) + (n30 * n1)) + ((n32 * n2) + (n31 * n3))) + n17) = ((((n30 * n0) + (n29 * n1)) + ((n31 * n2) + (n32 * n3))) + n16)) → (((((((n29 * n2) + (n30 * n3)) + ((n31 * n0) + (n32 * n1))) + ((n32 * n2) + (n31 * n3))) + n19) = (((((n30 * n2) + (n29 * n3)) + ((n32 * n0) + (n31 * n1))) + ((n31 * n2) + (n32 * n3))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n30) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n29)) → (((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n32) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n31)) → False)) → False) → ((((((((n29 * n4) + (n30 * n5)) + ((n32 * n6) + (n31 * n7))) + n21) = ((((n30 * n4) + (n29 * n5)) + ((n31 * n6) + (n32 * n7))) + n20)) → (((((((n29 * n6) + (n30 * n7)) + ((n31 * n4) + (n32 * n5))) + ((n32 * n6) + (n31 * n7))) + n23) = (((((n30 * n6) + (n29 * n7)) + ((n32 * n4) + (n31 * n5))) + ((n31 * n6) + (n32 * n7))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n30) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n29)) → (((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n32) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n31)) → False)) → False) → ((((((((n29 * n8) + (n30 * n9)) + ((n32 * n10) + (n31 * n11))) + n25) = ((((n30 * n8) + (n29 * n9)) + ((n31 * n10) + (n32 * n11))) + n24)) → (((((((n29 * n10) + (n30 * n11)) + ((n31 * n8) + (n32 * n9))) + ((n32 * n10) + (n31 * n11))) + n27) = (((((n30 * n10) + (n29 * n11)) + ((n32 * n8) + (n31 * n9))) + ((n31 * n10) + (n32 * n11))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n16 + n20) + (((n13 * n24) + (n12 * n25)) + ((n14 * n26) + (n15 * n27)))) = ((n17 + n21) + (((n12 * n24) + (n13 * n25)) + ((n15 * n26) + (n14 * n27))))) → ((((n18 + n22) + ((((n13 * n26) + (n12 * n27)) + ((n15 * n24) + (n14 * n25))) + ((n14 * n26) + (n15 * n27)))) = ((n19 + n23) + ((((n12 * n26) + (n13 * n27)) + ((n14 * n24) + (n15 * n25))) + ((n15 * n26) + (n14 * n27))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n8 * n8) + (n9 * n9)) + ((n9 * n10) + (n8 * n11))) + ((n10 * n10) + (n11 * n11))) + 0) = (((((n9 * n8) + (n8 * n9)) + ((n8 * n10) + (n9 * n11))) + ((n11 * n10) + (n10 * n11))) + n28)) → ((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, (((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, (((∀ n41 : Nat, (((∀ n42 : Nat, (((∀ n43 : Nat, (((∀ n44 : Nat, (((∀ n45 : Nat, (((∀ n46 : Nat, (((∀ n47 : Nat, (((∀ n48 : Nat, (((∀ n49 : Nat, (((∀ n50 : Nat, (((∀ n51 : Nat, (((∀ n52 : Nat, (((∀ n53 : Nat, (((∀ n54 : Nat, (((∀ n55 : Nat, (((∀ n56 : Nat, (((∀ n57 : Nat, (((((((((n37 * n37) + (n38 * n38)) + ((n38 * n39) + (n37 * n40))) + ((n39 * n39) + (n40 * n40))) + 0) = (((((n38 * n37) + (n37 * n38)) + ((n37 * n39) + (n38 * n40))) + ((n40 * n39) + (n39 * n40))) + n57)) → (((((∀ n58 : Nat, ((((Nat.succ n57) + n58) = n28) → False)) → False) → ((((((((n37 + 0) = (n38 + 0)) → (((n39 + 0) = (n40 + 0)) → False)) → False) → False) → ((((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n30) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n29)) → (((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n32) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n34) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n33)) → (((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n36) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n35)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n38) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n37)) → (((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n40) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n39)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, (((∀ n62 : Nat, (((∀ n63 : Nat, (((∀ n64 : Nat, (((∀ n65 : Nat, (((((((((n58 * n29) + (n59 * n30)) + ((n61 * n31) + (n60 * n32))) + (((n62 * n33) + (n63 * n34)) + ((n65 * n35) + (n64 * n36)))) + 0) = (((((n59 * n29) + (n58 * n30)) + ((n60 * n31) + (n61 * n32))) + (((n63 * n33) + (n62 * n34)) + ((n64 * n35) + (n65 * n36)))) + (Nat.succ 0))) → ((((((((n58 * n31) + (n59 * n32)) + ((n60 * n29) + (n61 * n30))) + ((n61 * n31) + (n60 * n32))) + ((((n62 * n35) + (n63 * n36)) + ((n64 * n33) + (n65 * n34))) + ((n65 * n35) + (n64 * n36)))) + 0) = ((((((n59 * n31) + (n58 * n32)) + ((n61 * n29) + (n60 * n30))) + ((n60 * n31) + (n61 * n32))) + ((((n63 * n35) + (n62 * n36)) + ((n65 * n33) + (n64 * n34))) + ((n64 * n35) + (n65 * n36)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((n41 * n58) + (n42 * n59)) + ((n44 * n60) + (n43 * n61))) + 0) = ((((n42 * n58) + (n41 * n59)) + ((n43 * n60) + (n44 * n61))) + (Nat.succ 0))) → (((((((n41 * n60) + (n42 * n61)) + ((n43 * n58) + (n44 * n59))) + ((n44 * n60) + (n43 * n61))) + 0) = (((((n42 * n60) + (n41 * n61)) + ((n44 * n58) + (n43 * n59))) + ((n43 * n60) + (n44 * n61))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((((n29 * n29) + (n30 * n30)) + ((n32 * n31) + (n31 * n32))) + n59) = ((((n30 * n29) + (n29 * n30)) + ((n31 * n31) + (n32 * n32))) + n58)) → (((((((n29 * n31) + (n30 * n32)) + ((n31 * n29) + (n32 * n30))) + ((n32 * n31) + (n31 * n32))) + n61) = (((((n30 * n31) + (n29 * n32)) + ((n32 * n29) + (n31 * n30))) + ((n31 * n31) + (n32 * n32))) + n60)) → False)) → False) → ((((((((n58 * n29) + (n59 * n30)) + ((n61 * n31) + (n60 * n32))) + n46) = ((((n59 * n29) + (n58 * n30)) + ((n60 * n31) + (n61 * n32))) + n45)) → (((((((n58 * n31) + (n59 * n32)) + ((n60 * n29) + (n61 * n30))) + ((n61 * n31) + (n60 * n32))) + n48) = (((((n59 * n31) + (n58 * n32)) + ((n61 * n29) + (n60 * n30))) + ((n60 * n31) + (n61 * n32))) + n47)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((((n33 * n33) + (n34 * n34)) + ((n36 * n35) + (n35 * n36))) + n59) = ((((n34 * n33) + (n33 * n34)) + ((n35 * n35) + (n36 * n36))) + n58)) → (((((((n33 * n35) + (n34 * n36)) + ((n35 * n33) + (n36 * n34))) + ((n36 * n35) + (n35 * n36))) + n61) = (((((n34 * n35) + (n33 * n36)) + ((n36 * n33) + (n35 * n34))) + ((n35 * n35) + (n36 * n36))) + n60)) → False)) → False) → ((((((((n58 * n33) + (n59 * n34)) + ((n61 * n35) + (n60 * n36))) + n50) = ((((n59 * n33) + (n58 * n34)) + ((n60 * n35) + (n61 * n36))) + n49)) → (((((((n58 * n35) + (n59 * n36)) + ((n60 * n33) + (n61 * n34))) + ((n61 * n35) + (n60 * n36))) + n52) = (((((n59 * n35) + (n58 * n36)) + ((n61 * n33) + (n60 * n34))) + ((n60 * n35) + (n61 * n36))) + n51)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((((n37 * n37) + (n38 * n38)) + ((n40 * n39) + (n39 * n40))) + n59) = ((((n38 * n37) + (n37 * n38)) + ((n39 * n39) + (n40 * n40))) + n58)) → (((((((n37 * n39) + (n38 * n40)) + ((n39 * n37) + (n40 * n38))) + ((n40 * n39) + (n39 * n40))) + n61) = (((((n38 * n39) + (n37 * n40)) + ((n40 * n37) + (n39 * n38))) + ((n39 * n39) + (n40 * n40))) + n60)) → False)) → False) → ((((((((n58 * n37) + (n59 * n38)) + ((n61 * n39) + (n60 * n40))) + n54) = ((((n59 * n37) + (n58 * n38)) + ((n60 * n39) + (n61 * n40))) + n53)) → (((((((n58 * n39) + (n59 * n40)) + ((n60 * n37) + (n61 * n38))) + ((n61 * n39) + (n60 * n40))) + n56) = (((((n59 * n39) + (n58 * n40)) + ((n61 * n37) + (n60 * n38))) + ((n60 * n39) + (n61 * n40))) + n55)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n45 + n49) + (((n42 * n53) + (n41 * n54)) + ((n43 * n55) + (n44 * n56)))) = ((n46 + n50) + (((n41 * n53) + (n42 * n54)) + ((n44 * n55) + (n43 * n56))))) → ((((n47 + n51) + ((((n42 * n55) + (n41 * n56)) + ((n44 * n53) + (n43 * n54))) + ((n43 * n55) + (n44 * n56)))) = ((n48 + n52) + ((((n41 * n55) + (n42 * n56)) + ((n43 * n53) + (n44 * n54))) + ((n44 * n55) + (n43 * n56))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, ((((((n8 + 0) = (n9 + 0)) ∧ ((n10 + 0) = (n11 + 0))) → False) ∧ (((∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, ((((((0 * n28) + ((Nat.succ 0) * n29)) + ((0 * n30) + ((Nat.succ 0) * n31))) + n1) = (((((Nat.succ 0) * n28) + (0 * n29)) + (((Nat.succ 0) * n30) + (0 * n31))) + n0)) ∧ ((((((0 * n30) + ((Nat.succ 0) * n31)) + (((Nat.succ 0) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ 0) * n31))) + n3) = ((((((Nat.succ 0) * n30) + (0 * n31)) + ((0 * n28) + ((Nat.succ 0) * n29))) + (((Nat.succ 0) * n30) + (0 * n31))) + n2))))))) → False) ∧ (((∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, ((((((0 * n28) + ((Nat.succ 0) * n29)) + ((0 * n30) + ((Nat.succ 0) * n31))) + n5) = (((((Nat.succ 0) * n28) + (0 * n29)) + (((Nat.succ 0) * n30) + (0 * n31))) + n4)) ∧ ((((((0 * n30) + ((Nat.succ 0) * n31)) + (((Nat.succ 0) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ 0) * n31))) + n7) = ((((((Nat.succ 0) * n30) + (0 * n31)) + ((0 * n28) + ((Nat.succ 0) * n29))) + (((Nat.succ 0) * n30) + (0 * n31))) + n6))))))) → False) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, ((((((0 * n28) + ((Nat.succ 0) * n29)) + ((0 * n30) + ((Nat.succ 0) * n31))) + n9) = (((((Nat.succ 0) * n28) + (0 * n29)) + (((Nat.succ 0) * n30) + (0 * n31))) + n8)) ∧ ((((((0 * n30) + ((Nat.succ 0) * n31)) + (((Nat.succ 0) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ 0) * n31))) + n11) = ((((((Nat.succ 0) * n30) + (0 * n31)) + ((0 * n28) + ((Nat.succ 0) * n29))) + (((Nat.succ 0) * n30) + (0 * n31))) + n10))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (((((((n28 * n0) + (n29 * n1)) + ((n31 * n2) + (n30 * n3))) + (((n32 * n4) + (n33 * n5)) + ((n35 * n6) + (n34 * n7)))) + 0) = (((((n29 * n0) + (n28 * n1)) + ((n30 * n2) + (n31 * n3))) + (((n33 * n4) + (n32 * n5)) + ((n34 * n6) + (n35 * n7)))) + (Nat.succ 0))) ∧ (((((((n28 * n2) + (n29 * n3)) + ((n30 * n0) + (n31 * n1))) + ((n31 * n2) + (n30 * n3))) + ((((n32 * n6) + (n33 * n7)) + ((n34 * n4) + (n35 * n5))) + ((n35 * n6) + (n34 * n7)))) + 0) = ((((((n29 * n2) + (n28 * n3)) + ((n31 * n0) + (n30 * n1))) + ((n30 * n2) + (n31 * n3))) + ((((n33 * n6) + (n32 * n7)) + ((n35 * n4) + (n34 * n5))) + ((n34 * n6) + (n35 * n7)))) + 0))))))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, ((((((n12 * n28) + (n13 * n29)) + ((n15 * n30) + (n14 * n31))) + 0) = ((((n13 * n28) + (n12 * n29)) + ((n14 * n30) + (n15 * n31))) + (Nat.succ 0))) ∧ ((((((n12 * n30) + (n13 * n31)) + ((n14 * n28) + (n15 * n29))) + ((n15 * n30) + (n14 * n31))) + 0) = (((((n13 * n30) + (n12 * n31)) + ((n15 * n28) + (n14 * n29))) + ((n14 * n30) + (n15 * n31))) + 0))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n29) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n28)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n31) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n30))) ∧ ((((((n28 * n0) + (n29 * n1)) + ((n31 * n2) + (n30 * n3))) + n17) = ((((n29 * n0) + (n28 * n1)) + ((n30 * n2) + (n31 * n3))) + n16)) ∧ ((((((n28 * n2) + (n29 * n3)) + ((n30 * n0) + (n31 * n1))) + ((n31 * n2) + (n30 * n3))) + n19) = (((((n29 * n2) + (n28 * n3)) + ((n31 * n0) + (n30 * n1))) + ((n30 * n2) + (n31 * n3))) + n18)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n29) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n28)) ∧ ((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n31) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n30))) ∧ ((((((n28 * n4) + (n29 * n5)) + ((n31 * n6) + (n30 * n7))) + n21) = ((((n29 * n4) + (n28 * n5)) + ((n30 * n6) + (n31 * n7))) + n20)) ∧ ((((((n28 * n6) + (n29 * n7)) + ((n30 * n4) + (n31 * n5))) + ((n31 * n6) + (n30 * n7))) + n23) = (((((n29 * n6) + (n28 * n7)) + ((n31 * n4) + (n30 * n5))) + ((n30 * n6) + (n31 * n7))) + n22)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n29) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n28)) ∧ ((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n31) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n30))) ∧ ((((((n28 * n8) + (n29 * n9)) + ((n31 * n10) + (n30 * n11))) + n25) = ((((n29 * n8) + (n28 * n9)) + ((n30 * n10) + (n31 * n11))) + n24)) ∧ ((((((n28 * n10) + (n29 * n11)) + ((n30 * n8) + (n31 * n9))) + ((n31 * n10) + (n30 * n11))) + n27) = (((((n29 * n10) + (n28 * n11)) + ((n31 * n8) + (n30 * n9))) + ((n30 * n10) + (n31 * n11))) + n26)))))))) ∧ ((((n16 + n20) + (((n13 * n24) + (n12 * n25)) + ((n14 * n26) + (n15 * n27)))) = ((n17 + n21) + (((n12 * n24) + (n13 * n25)) + ((n15 * n26) + (n14 * n27))))) ∧ (((n18 + n22) + ((((n13 * n26) + (n12 * n27)) + ((n15 * n24) + (n14 * n25))) + ((n14 * n26) + (n15 * n27)))) = ((n19 + n23) + ((((n12 * n26) + (n13 * n27)) + ((n14 * n24) + (n15 * n25))) + ((n15 * n26) + (n14 * n27))))))))))))))) → (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, (∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, (∃ n41 : Nat, (∃ n42 : Nat, (∃ n43 : Nat, (∃ n44 : Nat, (∃ n45 : Nat, (∃ n46 : Nat, (∃ n47 : Nat, (∃ n48 : Nat, (∃ n49 : Nat, (∃ n50 : Nat, (∃ n51 : Nat, (((((((0 * n32) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n33)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n34) + (0 * n35))) + (n1 + (((0 * n28) + ((Nat.succ 0) * n29)) + ((0 * n30) + (0 * n31))))) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n32) + (0 * n33)) + ((0 * n34) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n35))) + (n0 + ((((Nat.succ 0) * n28) + (0 * n29)) + ((0 * n30) + (0 * n31)))))) ∧ ((((((0 * n34) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n35)) + ((0 * n32) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n33))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n34) + (0 * n35))) + (n3 + ((((0 * n30) + ((Nat.succ 0) * n31)) + ((0 * n28) + (0 * n29))) + ((0 * n30) + (0 * n31))))) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n34) + (0 * n35)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n32) + (0 * n33))) + ((0 * n34) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n35))) + (n2 + (((((Nat.succ 0) * n30) + (0 * n31)) + ((0 * n28) + (0 * n29))) + ((0 * n30) + (0 * n31))))))) ∧ (((((((0 * n36) + ((Nat.succ 0) * n37)) + ((0 * n38) + ((Nat.succ 0) * n39))) + (n1 + (((0 * n28) + (0 * n29)) + (((Nat.succ 0) * n30) + (0 * n31))))) = (((((Nat.succ 0) * n36) + (0 * n37)) + (((Nat.succ 0) * n38) + (0 * n39))) + (n0 + (((0 * n28) + (0 * n29)) + ((0 * n30) + ((Nat.succ 0) * n31)))))) ∧ ((((((0 * n38) + ((Nat.succ 0) * n39)) + (((Nat.succ 0) * n36) + (0 * n37))) + ((0 * n38) + ((Nat.succ 0) * n39))) + (n3 + ((((0 * n30) + (0 * n31)) + ((0 * n28) + ((Nat.succ 0) * n29))) + (((Nat.succ 0) * n30) + (0 * n31))))) = ((((((Nat.succ 0) * n38) + (0 * n39)) + ((0 * n36) + ((Nat.succ 0) * n37))) + (((Nat.succ 0) * n38) + (0 * n39))) + (n2 + ((((0 * n30) + (0 * n31)) + (((Nat.succ 0) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ 0) * n31))))))) ∧ (((((((0 * n40) + ((Nat.succ 0) * n41)) + ((0 * n42) + ((Nat.succ 0) * n43))) + (n1 + ((((Nat.succ 0) * n28) + (0 * n29)) + ((0 * n30) + ((Nat.succ 0) * n31))))) = (((((Nat.succ 0) * n40) + (0 * n41)) + (((Nat.succ 0) * n42) + (0 * n43))) + (n0 + (((0 * n28) + ((Nat.succ 0) * n29)) + (((Nat.succ 0) * n30) + (0 * n31)))))) ∧ ((((((0 * n42) + ((Nat.succ 0) * n43)) + (((Nat.succ 0) * n40) + (0 * n41))) + ((0 * n42) + ((Nat.succ 0) * n43))) + (n3 + (((((Nat.succ 0) * n30) + (0 * n31)) + (((Nat.succ 0) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ 0) * n31))))) = ((((((Nat.succ 0) * n42) + (0 * n43)) + ((0 * n40) + ((Nat.succ 0) * n41))) + (((Nat.succ 0) * n42) + (0 * n43))) + (n2 + ((((0 * n30) + ((Nat.succ 0) * n31)) + ((0 * n28) + ((Nat.succ 0) * n29))) + (((Nat.succ 0) * n30) + (0 * n31))))))) ∧ (((((((0 * n44) + (0 * n45)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n46) + (0 * n47))) + n9) = ((((0 * n44) + (0 * n45)) + ((0 * n46) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n47))) + n8)) ∧ ((((((0 * n46) + (0 * n47)) + ((0 * n44) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n45))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n46) + (0 * n47))) + n11) = (((((0 * n46) + (0 * n47)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n44) + (0 * n45))) + ((0 * n46) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n47))) + n10))) ∧ ((∃ n52 : Nat, (∃ n53 : Nat, (∃ n54 : Nat, (∃ n55 : Nat, (((((((n44 * n44) + (n45 * n45)) + ((n47 * n46) + (n46 * n47))) + n53) = ((((n45 * n44) + (n44 * n45)) + ((n46 * n46) + (n47 * n47))) + n52)) ∧ ((((((n44 * n46) + (n45 * n47)) + ((n46 * n44) + (n47 * n45))) + ((n47 * n46) + (n46 * n47))) + n55) = (((((n45 * n46) + (n44 * n47)) + ((n47 * n44) + (n46 * n45))) + ((n46 * n46) + (n47 * n47))) + n54))) ∧ ((((((n52 * n44) + (n53 * n45)) + ((n55 * n46) + (n54 * n47))) + n49) = ((((n53 * n44) + (n52 * n45)) + ((n54 * n46) + (n55 * n47))) + n48)) ∧ ((((((n52 * n46) + (n53 * n47)) + ((n54 * n44) + (n55 * n45))) + ((n55 * n46) + (n54 * n47))) + n51) = (((((n53 * n46) + (n52 * n47)) + ((n55 * n44) + (n54 * n45))) + ((n54 * n46) + (n55 * n47))) + n50)))))))) ∧ (((((((n32 * (((n36 * n40) + (n37 * n41)) + ((n39 * n42) + (n38 * n43)))) + (n33 * (((n37 * n40) + (n36 * n41)) + ((n38 * n42) + (n39 * n43))))) + ((n35 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n34 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43)))))) + (((n13 * n48) + (n12 * n49)) + ((n14 * n50) + (n15 * n51)))) = ((((n33 * (((n36 * n40) + (n37 * n41)) + ((n39 * n42) + (n38 * n43)))) + (n32 * (((n37 * n40) + (n36 * n41)) + ((n38 * n42) + (n39 * n43))))) + ((n34 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n35 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43)))))) + (((n12 * n48) + (n13 * n49)) + ((n15 * n50) + (n14 * n51))))) ∧ ((((((n32 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n33 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43))))) + ((n34 * (((n36 * n40) + (n37 * n41)) + ((n39 * n42) + (n38 * n43)))) + (n35 * (((n37 * n40) + (n36 * n41)) + ((n38 * n42) + (n39 * n43)))))) + ((n35 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n34 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43)))))) + ((((n13 * n50) + (n12 * n51)) + ((n15 * n48) + (n14 * n49))) + ((n14 * n50) + (n15 * n51)))) = (((((n33 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n32 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43))))) + ((n35 * (((n36 * n40) + (n37 * n41)) + ((n39 * n42) + (n38 * n43)))) + (n34 * (((n37 * n40) + (n36 * n41)) + ((n38 * n42) + (n39 * n43)))))) + ((n34 * ((((n36 * n42) + (n37 * n43)) + ((n38 * n40) + (n39 * n41))) + ((n39 * n42) + (n38 * n43)))) + (n35 * ((((n37 * n42) + (n36 * n43)) + ((n39 * n40) + (n38 * n41))) + ((n38 * n42) + (n39 * n43)))))) + ((((n12 * n50) + (n13 * n51)) + ((n14 * n48) + (n15 * n49))) + ((n15 * n50) + (n14 * n51)))))) ∧ (((∃ n52 : Nat, (∃ n53 : Nat, (∃ n54 : Nat, (∃ n55 : Nat, ((((((0 * n52) + ((Nat.succ 0) * n53)) + ((0 * n54) + ((Nat.succ 0) * n55))) + n37) = (((((Nat.succ 0) * n52) + (0 * n53)) + (((Nat.succ 0) * n54) + (0 * n55))) + n36)) ∧ ((((((0 * n54) + ((Nat.succ 0) * n55)) + (((Nat.succ 0) * n52) + (0 * n53))) + ((0 * n54) + ((Nat.succ 0) * n55))) + n39) = ((((((Nat.succ 0) * n54) + (0 * n55)) + ((0 * n52) + ((Nat.succ 0) * n53))) + (((Nat.succ 0) * n54) + (0 * n55))) + n38))))))) → False) ∧ (((∃ n52 : Nat, (∃ n53 : Nat, (∃ n54 : Nat, (∃ n55 : Nat, ((((((0 * n52) + ((Nat.succ 0) * n53)) + ((0 * n54) + ((Nat.succ 0) * n55))) + n41) = (((((Nat.succ 0) * n52) + (0 * n53)) + (((Nat.succ 0) * n54) + (0 * n55))) + n40)) ∧ ((((((0 * n54) + ((Nat.succ 0) * n55)) + (((Nat.succ 0) * n52) + (0 * n53))) + ((0 * n54) + ((Nat.succ 0) * n55))) + n43) = ((((((Nat.succ 0) * n54) + (0 * n55)) + ((0 * n52) + ((Nat.succ 0) * n53))) + (((Nat.succ 0) * n54) + (0 * n55))) + n42))))))) → False) ∧ ((∃ n52 : Nat, (∃ n53 : Nat, (∃ n54 : Nat, (∃ n55 : Nat, (∃ n56 : Nat, (∃ n57 : Nat, (∃ n58 : Nat, (∃ n59 : Nat, (((((((n52 * n32) + (n53 * n33)) + ((n55 * n34) + (n54 * n35))) + (((n56 * n36) + (n57 * n37)) + ((n59 * n38) + (n58 * n39)))) + 0) = (((((n53 * n32) + (n52 * n33)) + ((n54 * n34) + (n55 * n35))) + (((n57 * n36) + (n56 * n37)) + ((n58 * n38) + (n59 * n39)))) + (Nat.succ 0))) ∧ (((((((n52 * n34) + (n53 * n35)) + ((n54 * n32) + (n55 * n33))) + ((n55 * n34) + (n54 * n35))) + ((((n56 * n38) + (n57 * n39)) + ((n58 * n36) + (n59 * n37))) + ((n59 * n38) + (n58 * n39)))) + 0) = ((((((n53 * n34) + (n52 * n35)) + ((n55 * n32) + (n54 * n33))) + ((n54 * n34) + (n55 * n35))) + ((((n57 * n38) + (n56 * n39)) + ((n59 * n36) + (n58 * n37))) + ((n58 * n38) + (n59 * n39)))) + 0))))))))))) ∧ ((∃ n52 : Nat, (∃ n53 : Nat, (∃ n54 : Nat, (∃ n55 : Nat, (∃ n56 : Nat, (∃ n57 : Nat, (∃ n58 : Nat, (∃ n59 : Nat, (((((((n52 * n32) + (n53 * n33)) + ((n55 * n34) + (n54 * n35))) + (((n56 * n40) + (n57 * n41)) + ((n59 * n42) + (n58 * n43)))) + 0) = (((((n53 * n32) + (n52 * n33)) + ((n54 * n34) + (n55 * n35))) + (((n57 * n40) + (n56 * n41)) + ((n58 * n42) + (n59 * n43)))) + (Nat.succ 0))) ∧ (((((((n52 * n34) + (n53 * n35)) + ((n54 * n32) + (n55 * n33))) + ((n55 * n34) + (n54 * n35))) + ((((n56 * n42) + (n57 * n43)) + ((n58 * n40) + (n59 * n41))) + ((n59 * n42) + (n58 * n43)))) + 0) = ((((((n53 * n34) + (n52 * n35)) + ((n55 * n32) + (n54 * n33))) + ((n54 * n34) + (n55 * n35))) + ((((n57 * n42) + (n56 * n43)) + ((n59 * n40) + (n58 * n41))) + ((n58 * n42) + (n59 * n43)))) + 0))))))))))) ∧ ((∃ n52 : Nat, (∃ n53 : Nat, (∃ n54 : Nat, (∃ n55 : Nat, (∃ n56 : Nat, (∃ n57 : Nat, (∃ n58 : Nat, (∃ n59 : Nat, (((((((n52 * n36) + (n53 * n37)) + ((n55 * n38) + (n54 * n39))) + (((n56 * n40) + (n57 * n41)) + ((n59 * n42) + (n58 * n43)))) + 0) = (((((n53 * n36) + (n52 * n37)) + ((n54 * n38) + (n55 * n39))) + (((n57 * n40) + (n56 * n41)) + ((n58 * n42) + (n59 * n43)))) + (Nat.succ 0))) ∧ (((((((n52 * n38) + (n53 * n39)) + ((n54 * n36) + (n55 * n37))) + ((n55 * n38) + (n54 * n39))) + ((((n56 * n42) + (n57 * n43)) + ((n58 * n40) + (n59 * n41))) + ((n59 * n42) + (n58 * n43)))) + 0) = ((((((n53 * n38) + (n52 * n39)) + ((n55 * n36) + (n54 * n37))) + ((n54 * n38) + (n55 * n39))) + ((((n57 * n42) + (n56 * n43)) + ((n59 * n40) + (n58 * n41))) + ((n58 * n42) + (n59 * n43)))) + 0))))))))))) ∧ (((((n32 + 0) = (n33 + 0)) ∧ ((n34 + 0) = (n35 + 0))) → False) ∧ (((((n36 + 0) = (n37 + 0)) ∧ ((n38 + 0) = (n39 + 0))) → False) ∧ ((((n40 + 0) = (n41 + 0)) ∧ ((n42 + 0) = (n43 + 0))) → False))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (∀ n29 : Nat, (∀ n30 : Nat, (∀ n31 : Nat, (∀ n32 : Nat, (∀ n33 : Nat, (∀ n34 : Nat, (∀ n35 : Nat, (∀ n36 : Nat, (((((n8 + 0) = (n9 + 0)) ∧ ((n10 + 0) = (n11 + 0))) → False) → ((∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, ((((((n12 * n37) + (n13 * n38)) + ((n15 * n39) + (n14 * n40))) + 0) = ((((n13 * n37) + (n12 * n38)) + ((n14 * n39) + (n15 * n40))) + (Nat.succ 0))) ∧ ((((((n12 * n39) + (n13 * n40)) + ((n14 * n37) + (n15 * n38))) + ((n15 * n39) + (n14 * n40))) + 0) = (((((n13 * n39) + (n12 * n40)) + ((n15 * n37) + (n14 * n38))) + ((n14 * n39) + (n15 * n40))) + 0))))))) → (((((((n8 * n8) + (n9 * n9)) + ((n9 * n10) + (n8 * n11))) + ((n10 * n10) + (n11 * n11))) + 0) = (((((n9 * n8) + (n8 * n9)) + ((n8 * n10) + (n9 * n11))) + ((n11 * n10) + (n10 * n11))) + n36)) → ((((((((0 * n16) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n17)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n18) + (0 * n19))) + (n1 + (((0 * n4) + ((Nat.succ 0) * n5)) + ((0 * n6) + (0 * n7))))) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n16) + (0 * n17)) + ((0 * n18) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n19))) + (n0 + ((((Nat.succ 0) * n4) + (0 * n5)) + ((0 * n6) + (0 * n7)))))) ∧ ((((((0 * n18) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n19)) + ((0 * n16) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n17))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n18) + (0 * n19))) + (n3 + ((((0 * n6) + ((Nat.succ 0) * n7)) + ((0 * n4) + (0 * n5))) + ((0 * n6) + (0 * n7))))) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n18) + (0 * n19)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n16) + (0 * n17))) + ((0 * n18) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n19))) + (n2 + (((((Nat.succ 0) * n6) + (0 * n7)) + ((0 * n4) + (0 * n5))) + ((0 * n6) + (0 * n7))))))) ∧ (((((((0 * n20) + ((Nat.succ 0) * n21)) + ((0 * n22) + ((Nat.succ 0) * n23))) + (n1 + (((0 * n4) + (0 * n5)) + (((Nat.succ 0) * n6) + (0 * n7))))) = (((((Nat.succ 0) * n20) + (0 * n21)) + (((Nat.succ 0) * n22) + (0 * n23))) + (n0 + (((0 * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ 0) * n7)))))) ∧ ((((((0 * n22) + ((Nat.succ 0) * n23)) + (((Nat.succ 0) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ 0) * n23))) + (n3 + ((((0 * n6) + (0 * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7))))) = ((((((Nat.succ 0) * n22) + (0 * n23)) + ((0 * n20) + ((Nat.succ 0) * n21))) + (((Nat.succ 0) * n22) + (0 * n23))) + (n2 + ((((0 * n6) + (0 * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7))))))) ∧ (((((((0 * n24) + ((Nat.succ 0) * n25)) + ((0 * n26) + ((Nat.succ 0) * n27))) + (n1 + ((((Nat.succ 0) * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ 0) * n7))))) = (((((Nat.succ 0) * n24) + (0 * n25)) + (((Nat.succ 0) * n26) + (0 * n27))) + (n0 + (((0 * n4) + ((Nat.succ 0) * n5)) + (((Nat.succ 0) * n6) + (0 * n7)))))) ∧ ((((((0 * n26) + ((Nat.succ 0) * n27)) + (((Nat.succ 0) * n24) + (0 * n25))) + ((0 * n26) + ((Nat.succ 0) * n27))) + (n3 + (((((Nat.succ 0) * n6) + (0 * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7))))) = ((((((Nat.succ 0) * n26) + (0 * n27)) + ((0 * n24) + ((Nat.succ 0) * n25))) + (((Nat.succ 0) * n26) + (0 * n27))) + (n2 + ((((0 * n6) + ((Nat.succ 0) * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7))))))) ∧ (((((((0 * n28) + (0 * n29)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n30) + (0 * n31))) + n9) = ((((0 * n28) + (0 * n29)) + ((0 * n30) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n31))) + n8)) ∧ ((((((0 * n30) + (0 * n31)) + ((0 * n28) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n29))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n30) + (0 * n31))) + n11) = (((((0 * n30) + (0 * n31)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n28) + (0 * n29))) + ((0 * n30) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n31))) + n10))) ∧ ((∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, (((((((n28 * n28) + (n29 * n29)) + ((n31 * n30) + (n30 * n31))) + n38) = ((((n29 * n28) + (n28 * n29)) + ((n30 * n30) + (n31 * n31))) + n37)) ∧ ((((((n28 * n30) + (n29 * n31)) + ((n30 * n28) + (n31 * n29))) + ((n31 * n30) + (n30 * n31))) + n40) = (((((n29 * n30) + (n28 * n31)) + ((n31 * n28) + (n30 * n29))) + ((n30 * n30) + (n31 * n31))) + n39))) ∧ ((((((n37 * n28) + (n38 * n29)) + ((n40 * n30) + (n39 * n31))) + n33) = ((((n38 * n28) + (n37 * n29)) + ((n39 * n30) + (n40 * n31))) + n32)) ∧ ((((((n37 * n30) + (n38 * n31)) + ((n39 * n28) + (n40 * n29))) + ((n40 * n30) + (n39 * n31))) + n35) = (((((n38 * n30) + (n37 * n31)) + ((n40 * n28) + (n39 * n29))) + ((n39 * n30) + (n40 * n31))) + n34)))))))) ∧ (((((((n16 * (((n20 * n24) + (n21 * n25)) + ((n23 * n26) + (n22 * n27)))) + (n17 * (((n21 * n24) + (n20 * n25)) + ((n22 * n26) + (n23 * n27))))) + ((n19 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n18 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27)))))) + (((n13 * n32) + (n12 * n33)) + ((n14 * n34) + (n15 * n35)))) = ((((n17 * (((n20 * n24) + (n21 * n25)) + ((n23 * n26) + (n22 * n27)))) + (n16 * (((n21 * n24) + (n20 * n25)) + ((n22 * n26) + (n23 * n27))))) + ((n18 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n19 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27)))))) + (((n12 * n32) + (n13 * n33)) + ((n15 * n34) + (n14 * n35))))) ∧ ((((((n16 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n17 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27))))) + ((n18 * (((n20 * n24) + (n21 * n25)) + ((n23 * n26) + (n22 * n27)))) + (n19 * (((n21 * n24) + (n20 * n25)) + ((n22 * n26) + (n23 * n27)))))) + ((n19 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n18 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27)))))) + ((((n13 * n34) + (n12 * n35)) + ((n15 * n32) + (n14 * n33))) + ((n14 * n34) + (n15 * n35)))) = (((((n17 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n16 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27))))) + ((n19 * (((n20 * n24) + (n21 * n25)) + ((n23 * n26) + (n22 * n27)))) + (n18 * (((n21 * n24) + (n20 * n25)) + ((n22 * n26) + (n23 * n27)))))) + ((n18 * ((((n20 * n26) + (n21 * n27)) + ((n22 * n24) + (n23 * n25))) + ((n23 * n26) + (n22 * n27)))) + (n19 * ((((n21 * n26) + (n20 * n27)) + ((n23 * n24) + (n22 * n25))) + ((n22 * n26) + (n23 * n27)))))) + ((((n12 * n34) + (n13 * n35)) + ((n14 * n32) + (n15 * n33))) + ((n15 * n34) + (n14 * n35)))))) ∧ (((∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, ((((((0 * n37) + ((Nat.succ 0) * n38)) + ((0 * n39) + ((Nat.succ 0) * n40))) + n21) = (((((Nat.succ 0) * n37) + (0 * n38)) + (((Nat.succ 0) * n39) + (0 * n40))) + n20)) ∧ ((((((0 * n39) + ((Nat.succ 0) * n40)) + (((Nat.succ 0) * n37) + (0 * n38))) + ((0 * n39) + ((Nat.succ 0) * n40))) + n23) = ((((((Nat.succ 0) * n39) + (0 * n40)) + ((0 * n37) + ((Nat.succ 0) * n38))) + (((Nat.succ 0) * n39) + (0 * n40))) + n22))))))) → False) ∧ (((∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, ((((((0 * n37) + ((Nat.succ 0) * n38)) + ((0 * n39) + ((Nat.succ 0) * n40))) + n25) = (((((Nat.succ 0) * n37) + (0 * n38)) + (((Nat.succ 0) * n39) + (0 * n40))) + n24)) ∧ ((((((0 * n39) + ((Nat.succ 0) * n40)) + (((Nat.succ 0) * n37) + (0 * n38))) + ((0 * n39) + ((Nat.succ 0) * n40))) + n27) = ((((((Nat.succ 0) * n39) + (0 * n40)) + ((0 * n37) + ((Nat.succ 0) * n38))) + (((Nat.succ 0) * n39) + (0 * n40))) + n26))))))) → False) ∧ ((∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, (∃ n41 : Nat, (∃ n42 : Nat, (∃ n43 : Nat, (∃ n44 : Nat, (((((((n37 * n16) + (n38 * n17)) + ((n40 * n18) + (n39 * n19))) + (((n41 * n20) + (n42 * n21)) + ((n44 * n22) + (n43 * n23)))) + 0) = (((((n38 * n16) + (n37 * n17)) + ((n39 * n18) + (n40 * n19))) + (((n42 * n20) + (n41 * n21)) + ((n43 * n22) + (n44 * n23)))) + (Nat.succ 0))) ∧ (((((((n37 * n18) + (n38 * n19)) + ((n39 * n16) + (n40 * n17))) + ((n40 * n18) + (n39 * n19))) + ((((n41 * n22) + (n42 * n23)) + ((n43 * n20) + (n44 * n21))) + ((n44 * n22) + (n43 * n23)))) + 0) = ((((((n38 * n18) + (n37 * n19)) + ((n40 * n16) + (n39 * n17))) + ((n39 * n18) + (n40 * n19))) + ((((n42 * n22) + (n41 * n23)) + ((n44 * n20) + (n43 * n21))) + ((n43 * n22) + (n44 * n23)))) + 0))))))))))) ∧ ((∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, (∃ n41 : Nat, (∃ n42 : Nat, (∃ n43 : Nat, (∃ n44 : Nat, (((((((n37 * n16) + (n38 * n17)) + ((n40 * n18) + (n39 * n19))) + (((n41 * n24) + (n42 * n25)) + ((n44 * n26) + (n43 * n27)))) + 0) = (((((n38 * n16) + (n37 * n17)) + ((n39 * n18) + (n40 * n19))) + (((n42 * n24) + (n41 * n25)) + ((n43 * n26) + (n44 * n27)))) + (Nat.succ 0))) ∧ (((((((n37 * n18) + (n38 * n19)) + ((n39 * n16) + (n40 * n17))) + ((n40 * n18) + (n39 * n19))) + ((((n41 * n26) + (n42 * n27)) + ((n43 * n24) + (n44 * n25))) + ((n44 * n26) + (n43 * n27)))) + 0) = ((((((n38 * n18) + (n37 * n19)) + ((n40 * n16) + (n39 * n17))) + ((n39 * n18) + (n40 * n19))) + ((((n42 * n26) + (n41 * n27)) + ((n44 * n24) + (n43 * n25))) + ((n43 * n26) + (n44 * n27)))) + 0))))))))))) ∧ ((∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, (∃ n41 : Nat, (∃ n42 : Nat, (∃ n43 : Nat, (∃ n44 : Nat, (((((((n37 * n20) + (n38 * n21)) + ((n40 * n22) + (n39 * n23))) + (((n41 * n24) + (n42 * n25)) + ((n44 * n26) + (n43 * n27)))) + 0) = (((((n38 * n20) + (n37 * n21)) + ((n39 * n22) + (n40 * n23))) + (((n42 * n24) + (n41 * n25)) + ((n43 * n26) + (n44 * n27)))) + (Nat.succ 0))) ∧ (((((((n37 * n22) + (n38 * n23)) + ((n39 * n20) + (n40 * n21))) + ((n40 * n22) + (n39 * n23))) + ((((n41 * n26) + (n42 * n27)) + ((n43 * n24) + (n44 * n25))) + ((n44 * n26) + (n43 * n27)))) + 0) = ((((((n38 * n22) + (n37 * n23)) + ((n40 * n20) + (n39 * n21))) + ((n39 * n22) + (n40 * n23))) + ((((n42 * n26) + (n41 * n27)) + ((n44 * n24) + (n43 * n25))) + ((n43 * n26) + (n44 * n27)))) + 0))))))))))) ∧ (((((n16 + 0) = (n17 + 0)) ∧ ((n18 + 0) = (n19 + 0))) → False) ∧ (((((n20 + 0) = (n21 + 0)) ∧ ((n22 + 0) = (n23 + 0))) → False) ∧ ((((n24 + 0) = (n25 + 0)) ∧ ((n26 + 0) = (n27 + 0))) → False)))))))))))))) → (∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, (∃ n41 : Nat, (∃ n42 : Nat, (∃ n43 : Nat, (∃ n44 : Nat, (∃ n45 : Nat, (∃ n46 : Nat, (∃ n47 : Nat, (∃ n48 : Nat, (∃ n49 : Nat, (∃ n50 : Nat, (∃ n51 : Nat, (∃ n52 : Nat, (∃ n53 : Nat, (∃ n54 : Nat, (∃ n55 : Nat, (∃ n56 : Nat, (∃ n57 : Nat, (∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, (∃ n62 : Nat, (∃ n63 : Nat, (∃ n64 : Nat, (∃ n65 : Nat, (((((((n45 * n45) + (n46 * n46)) + ((n46 * n47) + (n45 * n48))) + ((n47 * n47) + (n48 * n48))) + 0) = (((((n46 * n45) + (n45 * n46)) + ((n45 * n47) + (n46 * n48))) + ((n48 * n47) + (n47 * n48))) + n65)) ∧ ((∃ n66 : Nat, (((Nat.succ n65) + n66) = n36)) ∧ (((((n45 + 0) = (n46 + 0)) ∧ ((n47 + 0) = (n48 + 0))) → False) ∧ (((∃ n66 : Nat, (∃ n67 : Nat, (∃ n68 : Nat, (∃ n69 : Nat, ((((((0 * n66) + ((Nat.succ 0) * n67)) + ((0 * n68) + ((Nat.succ 0) * n69))) + n38) = (((((Nat.succ 0) * n66) + (0 * n67)) + (((Nat.succ 0) * n68) + (0 * n69))) + n37)) ∧ ((((((0 * n68) + ((Nat.succ 0) * n69)) + (((Nat.succ 0) * n66) + (0 * n67))) + ((0 * n68) + ((Nat.succ 0) * n69))) + n40) = ((((((Nat.succ 0) * n68) + (0 * n69)) + ((0 * n66) + ((Nat.succ 0) * n67))) + (((Nat.succ 0) * n68) + (0 * n69))) + n39))))))) → False) ∧ (((∃ n66 : Nat, (∃ n67 : Nat, (∃ n68 : Nat, (∃ n69 : Nat, ((((((0 * n66) + ((Nat.succ 0) * n67)) + ((0 * n68) + ((Nat.succ 0) * n69))) + n42) = (((((Nat.succ 0) * n66) + (0 * n67)) + (((Nat.succ 0) * n68) + (0 * n69))) + n41)) ∧ ((((((0 * n68) + ((Nat.succ 0) * n69)) + (((Nat.succ 0) * n66) + (0 * n67))) + ((0 * n68) + ((Nat.succ 0) * n69))) + n44) = ((((((Nat.succ 0) * n68) + (0 * n69)) + ((0 * n66) + ((Nat.succ 0) * n67))) + (((Nat.succ 0) * n68) + (0 * n69))) + n43))))))) → False) ∧ ((∃ n66 : Nat, (∃ n67 : Nat, (∃ n68 : Nat, (∃ n69 : Nat, ((((((0 * n66) + ((Nat.succ 0) * n67)) + ((0 * n68) + ((Nat.succ 0) * n69))) + n46) = (((((Nat.succ 0) * n66) + (0 * n67)) + (((Nat.succ 0) * n68) + (0 * n69))) + n45)) ∧ ((((((0 * n68) + ((Nat.succ 0) * n69)) + (((Nat.succ 0) * n66) + (0 * n67))) + ((0 * n68) + ((Nat.succ 0) * n69))) + n48) = ((((((Nat.succ 0) * n68) + (0 * n69)) + ((0 * n66) + ((Nat.succ 0) * n67))) + (((Nat.succ 0) * n68) + (0 * n69))) + n47))))))) ∧ ((∃ n66 : Nat, (∃ n67 : Nat, (∃ n68 : Nat, (∃ n69 : Nat, (∃ n70 : Nat, (∃ n71 : Nat, (∃ n72 : Nat, (∃ n73 : Nat, (((((((n66 * n37) + (n67 * n38)) + ((n69 * n39) + (n68 * n40))) + (((n70 * n41) + (n71 * n42)) + ((n73 * n43) + (n72 * n44)))) + 0) = (((((n67 * n37) + (n66 * n38)) + ((n68 * n39) + (n69 * n40))) + (((n71 * n41) + (n70 * n42)) + ((n72 * n43) + (n73 * n44)))) + (Nat.succ 0))) ∧ (((((((n66 * n39) + (n67 * n40)) + ((n68 * n37) + (n69 * n38))) + ((n69 * n39) + (n68 * n40))) + ((((n70 * n43) + (n71 * n44)) + ((n72 * n41) + (n73 * n42))) + ((n73 * n43) + (n72 * n44)))) + 0) = ((((((n67 * n39) + (n66 * n40)) + ((n69 * n37) + (n68 * n38))) + ((n68 * n39) + (n69 * n40))) + ((((n71 * n43) + (n70 * n44)) + ((n73 * n41) + (n72 * n42))) + ((n72 * n43) + (n73 * n44)))) + 0))))))))))) ∧ ((∃ n66 : Nat, (∃ n67 : Nat, (∃ n68 : Nat, (∃ n69 : Nat, ((((((n49 * n66) + (n50 * n67)) + ((n52 * n68) + (n51 * n69))) + 0) = ((((n50 * n66) + (n49 * n67)) + ((n51 * n68) + (n52 * n69))) + (Nat.succ 0))) ∧ ((((((n49 * n68) + (n50 * n69)) + ((n51 * n66) + (n52 * n67))) + ((n52 * n68) + (n51 * n69))) + 0) = (((((n50 * n68) + (n49 * n69)) + ((n52 * n66) + (n51 * n67))) + ((n51 * n68) + (n52 * n69))) + 0))))))) ∧ ((∃ n66 : Nat, (∃ n67 : Nat, (∃ n68 : Nat, (∃ n69 : Nat, (((((((n37 * n37) + (n38 * n38)) + ((n40 * n39) + (n39 * n40))) + n67) = ((((n38 * n37) + (n37 * n38)) + ((n39 * n39) + (n40 * n40))) + n66)) ∧ ((((((n37 * n39) + (n38 * n40)) + ((n39 * n37) + (n40 * n38))) + ((n40 * n39) + (n39 * n40))) + n69) = (((((n38 * n39) + (n37 * n40)) + ((n40 * n37) + (n39 * n38))) + ((n39 * n39) + (n40 * n40))) + n68))) ∧ ((((((n66 * n37) + (n67 * n38)) + ((n69 * n39) + (n68 * n40))) + n54) = ((((n67 * n37) + (n66 * n38)) + ((n68 * n39) + (n69 * n40))) + n53)) ∧ ((((((n66 * n39) + (n67 * n40)) + ((n68 * n37) + (n69 * n38))) + ((n69 * n39) + (n68 * n40))) + n56) = (((((n67 * n39) + (n66 * n40)) + ((n69 * n37) + (n68 * n38))) + ((n68 * n39) + (n69 * n40))) + n55)))))))) ∧ ((∃ n66 : Nat, (∃ n67 : Nat, (∃ n68 : Nat, (∃ n69 : Nat, (((((((n41 * n41) + (n42 * n42)) + ((n44 * n43) + (n43 * n44))) + n67) = ((((n42 * n41) + (n41 * n42)) + ((n43 * n43) + (n44 * n44))) + n66)) ∧ ((((((n41 * n43) + (n42 * n44)) + ((n43 * n41) + (n44 * n42))) + ((n44 * n43) + (n43 * n44))) + n69) = (((((n42 * n43) + (n41 * n44)) + ((n44 * n41) + (n43 * n42))) + ((n43 * n43) + (n44 * n44))) + n68))) ∧ ((((((n66 * n41) + (n67 * n42)) + ((n69 * n43) + (n68 * n44))) + n58) = ((((n67 * n41) + (n66 * n42)) + ((n68 * n43) + (n69 * n44))) + n57)) ∧ ((((((n66 * n43) + (n67 * n44)) + ((n68 * n41) + (n69 * n42))) + ((n69 * n43) + (n68 * n44))) + n60) = (((((n67 * n43) + (n66 * n44)) + ((n69 * n41) + (n68 * n42))) + ((n68 * n43) + (n69 * n44))) + n59)))))))) ∧ ((∃ n66 : Nat, (∃ n67 : Nat, (∃ n68 : Nat, (∃ n69 : Nat, (((((((n45 * n45) + (n46 * n46)) + ((n48 * n47) + (n47 * n48))) + n67) = ((((n46 * n45) + (n45 * n46)) + ((n47 * n47) + (n48 * n48))) + n66)) ∧ ((((((n45 * n47) + (n46 * n48)) + ((n47 * n45) + (n48 * n46))) + ((n48 * n47) + (n47 * n48))) + n69) = (((((n46 * n47) + (n45 * n48)) + ((n48 * n45) + (n47 * n46))) + ((n47 * n47) + (n48 * n48))) + n68))) ∧ ((((((n66 * n45) + (n67 * n46)) + ((n69 * n47) + (n68 * n48))) + n62) = ((((n67 * n45) + (n66 * n46)) + ((n68 * n47) + (n69 * n48))) + n61)) ∧ ((((((n66 * n47) + (n67 * n48)) + ((n68 * n45) + (n69 * n46))) + ((n69 * n47) + (n68 * n48))) + n64) = (((((n67 * n47) + (n66 * n48)) + ((n69 * n45) + (n68 * n46))) + ((n68 * n47) + (n69 * n48))) + n63)))))))) ∧ ((((n53 + n57) + (((n50 * n61) + (n49 * n62)) + ((n51 * n63) + (n52 * n64)))) = ((n54 + n58) + (((n49 * n61) + (n50 * n62)) + ((n52 * n63) + (n51 * n64))))) ∧ (((n55 + n59) + ((((n50 * n63) + (n49 * n64)) + ((n52 * n61) + (n51 * n62))) + ((n51 * n63) + (n52 * n64)))) = ((n56 + n60) + ((((n49 * n63) + (n50 * n64)) + ((n51 * n61) + (n52 * n62))) + ((n52 * n63) + (n51 * n64))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((((((n8 + 0) = (n9 + 0)) ∧ ((n10 + 0) = (n11 + 0))) → False) ∧ (((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n1) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n0)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n3) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n2))))))) → False) ∧ (((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n5) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n4)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n7) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n6))))))) → False) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n9) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n8)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n11) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n10))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, (((((((n29 * n0) + (n30 * n1)) + ((n32 * n2) + (n31 * n3))) + (((n33 * n4) + (n34 * n5)) + ((n36 * n6) + (n35 * n7)))) + 0) = (((((n30 * n0) + (n29 * n1)) + ((n31 * n2) + (n32 * n3))) + (((n34 * n4) + (n33 * n5)) + ((n35 * n6) + (n36 * n7)))) + (Nat.succ 0))) ∧ (((((((n29 * n2) + (n30 * n3)) + ((n31 * n0) + (n32 * n1))) + ((n32 * n2) + (n31 * n3))) + ((((n33 * n6) + (n34 * n7)) + ((n35 * n4) + (n36 * n5))) + ((n36 * n6) + (n35 * n7)))) + 0) = ((((((n30 * n2) + (n29 * n3)) + ((n32 * n0) + (n31 * n1))) + ((n31 * n2) + (n32 * n3))) + ((((n34 * n6) + (n33 * n7)) + ((n36 * n4) + (n35 * n5))) + ((n35 * n6) + (n36 * n7)))) + 0))))))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((n12 * n29) + (n13 * n30)) + ((n15 * n31) + (n14 * n32))) + 0) = ((((n13 * n29) + (n12 * n30)) + ((n14 * n31) + (n15 * n32))) + (Nat.succ 0))) ∧ ((((((n12 * n31) + (n13 * n32)) + ((n14 * n29) + (n15 * n30))) + ((n15 * n31) + (n14 * n32))) + 0) = (((((n13 * n31) + (n12 * n32)) + ((n15 * n29) + (n14 * n30))) + ((n14 * n31) + (n15 * n32))) + 0))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n30) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n29)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n32) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n31))) ∧ ((((((n29 * n0) + (n30 * n1)) + ((n32 * n2) + (n31 * n3))) + n17) = ((((n30 * n0) + (n29 * n1)) + ((n31 * n2) + (n32 * n3))) + n16)) ∧ ((((((n29 * n2) + (n30 * n3)) + ((n31 * n0) + (n32 * n1))) + ((n32 * n2) + (n31 * n3))) + n19) = (((((n30 * n2) + (n29 * n3)) + ((n32 * n0) + (n31 * n1))) + ((n31 * n2) + (n32 * n3))) + n18)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n30) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n29)) ∧ ((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n32) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n31))) ∧ ((((((n29 * n4) + (n30 * n5)) + ((n32 * n6) + (n31 * n7))) + n21) = ((((n30 * n4) + (n29 * n5)) + ((n31 * n6) + (n32 * n7))) + n20)) ∧ ((((((n29 * n6) + (n30 * n7)) + ((n31 * n4) + (n32 * n5))) + ((n32 * n6) + (n31 * n7))) + n23) = (((((n30 * n6) + (n29 * n7)) + ((n32 * n4) + (n31 * n5))) + ((n31 * n6) + (n32 * n7))) + n22)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n30) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n29)) ∧ ((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n32) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n31))) ∧ ((((((n29 * n8) + (n30 * n9)) + ((n32 * n10) + (n31 * n11))) + n25) = ((((n30 * n8) + (n29 * n9)) + ((n31 * n10) + (n32 * n11))) + n24)) ∧ ((((((n29 * n10) + (n30 * n11)) + ((n31 * n8) + (n32 * n9))) + ((n32 * n10) + (n31 * n11))) + n27) = (((((n30 * n10) + (n29 * n11)) + ((n32 * n8) + (n31 * n9))) + ((n31 * n10) + (n32 * n11))) + n26)))))))) ∧ ((((n16 + n20) + (((n13 * n24) + (n12 * n25)) + ((n14 * n26) + (n15 * n27)))) = ((n17 + n21) + (((n12 * n24) + (n13 * n25)) + ((n15 * n26) + (n14 * n27))))) ∧ (((n18 + n22) + ((((n13 * n26) + (n12 * n27)) + ((n15 * n24) + (n14 * n25))) + ((n14 * n26) + (n15 * n27)))) = ((n19 + n23) + ((((n12 * n26) + (n13 * n27)) + ((n14 * n24) + (n15 * n25))) + ((n15 * n26) + (n14 * n27))))))))))))))) → (((((((n8 * n8) + (n9 * n9)) + ((n9 * n10) + (n8 * n11))) + ((n10 * n10) + (n11 * n11))) + 0) = (((((n9 * n8) + (n8 * n9)) + ((n8 * n10) + (n9 * n11))) + ((n11 * n10) + (n10 * n11))) + n28)) → (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, (∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, (∃ n41 : Nat, (∃ n42 : Nat, (∃ n43 : Nat, (∃ n44 : Nat, (∃ n45 : Nat, (∃ n46 : Nat, (∃ n47 : Nat, (∃ n48 : Nat, (∃ n49 : Nat, (∃ n50 : Nat, (∃ n51 : Nat, (∃ n52 : Nat, (∃ n53 : Nat, (∃ n54 : Nat, (∃ n55 : Nat, (∃ n56 : Nat, (∃ n57 : Nat, (((((((n37 * n37) + (n38 * n38)) + ((n38 * n39) + (n37 * n40))) + ((n39 * n39) + (n40 * n40))) + 0) = (((((n38 * n37) + (n37 * n38)) + ((n37 * n39) + (n38 * n40))) + ((n40 * n39) + (n39 * n40))) + n57)) ∧ ((∃ n58 : Nat, (((Nat.succ n57) + n58) = n28)) ∧ (((((n37 + 0) = (n38 + 0)) ∧ ((n39 + 0) = (n40 + 0))) → False) ∧ (((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, ((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n30) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n29)) ∧ ((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n32) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n31))))))) → False) ∧ (((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, ((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n34) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n33)) ∧ ((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n36) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n35))))))) → False) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, ((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n38) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n37)) ∧ ((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n40) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n39))))))) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, (∃ n62 : Nat, (∃ n63 : Nat, (∃ n64 : Nat, (∃ n65 : Nat, (((((((n58 * n29) + (n59 * n30)) + ((n61 * n31) + (n60 * n32))) + (((n62 * n33) + (n63 * n34)) + ((n65 * n35) + (n64 * n36)))) + 0) = (((((n59 * n29) + (n58 * n30)) + ((n60 * n31) + (n61 * n32))) + (((n63 * n33) + (n62 * n34)) + ((n64 * n35) + (n65 * n36)))) + (Nat.succ 0))) ∧ (((((((n58 * n31) + (n59 * n32)) + ((n60 * n29) + (n61 * n30))) + ((n61 * n31) + (n60 * n32))) + ((((n62 * n35) + (n63 * n36)) + ((n64 * n33) + (n65 * n34))) + ((n65 * n35) + (n64 * n36)))) + 0) = ((((((n59 * n31) + (n58 * n32)) + ((n61 * n29) + (n60 * n30))) + ((n60 * n31) + (n61 * n32))) + ((((n63 * n35) + (n62 * n36)) + ((n65 * n33) + (n64 * n34))) + ((n64 * n35) + (n65 * n36)))) + 0))))))))))) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, ((((((n41 * n58) + (n42 * n59)) + ((n44 * n60) + (n43 * n61))) + 0) = ((((n42 * n58) + (n41 * n59)) + ((n43 * n60) + (n44 * n61))) + (Nat.succ 0))) ∧ ((((((n41 * n60) + (n42 * n61)) + ((n43 * n58) + (n44 * n59))) + ((n44 * n60) + (n43 * n61))) + 0) = (((((n42 * n60) + (n41 * n61)) + ((n44 * n58) + (n43 * n59))) + ((n43 * n60) + (n44 * n61))) + 0))))))) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, (((((((n29 * n29) + (n30 * n30)) + ((n32 * n31) + (n31 * n32))) + n59) = ((((n30 * n29) + (n29 * n30)) + ((n31 * n31) + (n32 * n32))) + n58)) ∧ ((((((n29 * n31) + (n30 * n32)) + ((n31 * n29) + (n32 * n30))) + ((n32 * n31) + (n31 * n32))) + n61) = (((((n30 * n31) + (n29 * n32)) + ((n32 * n29) + (n31 * n30))) + ((n31 * n31) + (n32 * n32))) + n60))) ∧ ((((((n58 * n29) + (n59 * n30)) + ((n61 * n31) + (n60 * n32))) + n46) = ((((n59 * n29) + (n58 * n30)) + ((n60 * n31) + (n61 * n32))) + n45)) ∧ ((((((n58 * n31) + (n59 * n32)) + ((n60 * n29) + (n61 * n30))) + ((n61 * n31) + (n60 * n32))) + n48) = (((((n59 * n31) + (n58 * n32)) + ((n61 * n29) + (n60 * n30))) + ((n60 * n31) + (n61 * n32))) + n47)))))))) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, (((((((n33 * n33) + (n34 * n34)) + ((n36 * n35) + (n35 * n36))) + n59) = ((((n34 * n33) + (n33 * n34)) + ((n35 * n35) + (n36 * n36))) + n58)) ∧ ((((((n33 * n35) + (n34 * n36)) + ((n35 * n33) + (n36 * n34))) + ((n36 * n35) + (n35 * n36))) + n61) = (((((n34 * n35) + (n33 * n36)) + ((n36 * n33) + (n35 * n34))) + ((n35 * n35) + (n36 * n36))) + n60))) ∧ ((((((n58 * n33) + (n59 * n34)) + ((n61 * n35) + (n60 * n36))) + n50) = ((((n59 * n33) + (n58 * n34)) + ((n60 * n35) + (n61 * n36))) + n49)) ∧ ((((((n58 * n35) + (n59 * n36)) + ((n60 * n33) + (n61 * n34))) + ((n61 * n35) + (n60 * n36))) + n52) = (((((n59 * n35) + (n58 * n36)) + ((n61 * n33) + (n60 * n34))) + ((n60 * n35) + (n61 * n36))) + n51)))))))) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, (((((((n37 * n37) + (n38 * n38)) + ((n40 * n39) + (n39 * n40))) + n59) = ((((n38 * n37) + (n37 * n38)) + ((n39 * n39) + (n40 * n40))) + n58)) ∧ ((((((n37 * n39) + (n38 * n40)) + ((n39 * n37) + (n40 * n38))) + ((n40 * n39) + (n39 * n40))) + n61) = (((((n38 * n39) + (n37 * n40)) + ((n40 * n37) + (n39 * n38))) + ((n39 * n39) + (n40 * n40))) + n60))) ∧ ((((((n58 * n37) + (n59 * n38)) + ((n61 * n39) + (n60 * n40))) + n54) = ((((n59 * n37) + (n58 * n38)) + ((n60 * n39) + (n61 * n40))) + n53)) ∧ ((((((n58 * n39) + (n59 * n40)) + ((n60 * n37) + (n61 * n38))) + ((n61 * n39) + (n60 * n40))) + n56) = (((((n59 * n39) + (n58 * n40)) + ((n61 * n37) + (n60 * n38))) + ((n60 * n39) + (n61 * n40))) + n55)))))))) ∧ ((((n45 + n49) + (((n42 * n53) + (n41 * n54)) + ((n43 * n55) + (n44 * n56)))) = ((n46 + n50) + (((n41 * n53) + (n42 * n54)) + ((n44 * n55) + (n43 * n56))))) ∧ (((n47 + n51) + ((((n42 * n55) + (n41 * n56)) + ((n44 * n53) + (n43 * n54))) + ((n43 * n55) + (n44 * n56)))) = ((n48 + n52) + ((((n41 * n55) + (n42 * n56)) + ((n43 * n53) + (n44 * n54))) + ((n44 * n55) + (n43 * n56))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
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
