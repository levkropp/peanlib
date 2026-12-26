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
v n6
* 1 1
* 2 1
= 0 3
v n3
v n2
* 5 6
* 0 7
v n5
* 9 9
* 10 9
= 8 11
z
s 13
v n0
+ 14 15
= 16 0
bot
imp 17 18
all 19
imp 20 18
= 16 5
imp 22 18
all 23
imp 24 18
= 16 1
imp 26 18
all 27
imp 28 18
v n1
s 14
s 31
s 32
s 33
s 34
s 35
s 36
s 37
* 38 9
= 30 39
* 32 1
= 15 41
s 30
+ 43 15
= 44 6
imp 45 18
all 46
imp 47 18
imp 42 48
imp 40 49
imp 29 50
imp 25 51
imp 21 52
imp 12 53
imp 4 54
all 55
all 56
all 57
all 58
all 59
all 60
all 61
* 0 0
* 5 5
+ 63 64
* 0 30
+ 7 66
+ 65 67
* 6 6
* 30 30
+ 69 70
+ 68 71
+ 72 13
* 5 0
* 0 5
+ 74 75
* 0 6
* 5 30
+ 77 78
+ 76 79
* 30 6
* 6 30
+ 81 82
+ 80 83
+ 84 15
= 73 85
+ 0 13
+ 5 13
= 87 88
+ 6 13
+ 30 13
= 90 91
imp 92 18
imp 89 93
imp 94 18
imp 95 18
= 16 30
imp 97 18
all 98
imp 99 18
imp 96 100
imp 86 101
all 102
all 103
all 104
all 105
all 106
v n11
* 108 108
v n10
* 110 110
+ 109 111
v n8
v n9
* 113 114
* 114 113
+ 115 116
+ 112 117
+ 118 6
* 110 108
* 108 110
+ 120 121
* 114 114
* 113 113
+ 123 124
+ 122 125
+ 126 5
= 119 127
* 108 114
* 110 113
+ 129 130
* 114 108
* 113 110
+ 132 133
+ 131 134
+ 135 117
+ 136 15
* 110 114
* 108 113
+ 138 139
* 113 108
* 114 110
+ 141 142
+ 140 143
+ 144 125
+ 145 30
= 137 146
imp 147 18
imp 128 148
imp 149 18
* 5 108
* 6 110
+ 151 152
* 15 114
* 30 113
+ 154 155
+ 153 156
+ 157 1
* 6 108
* 5 110
+ 159 160
* 30 114
* 15 113
+ 162 163
+ 161 164
v n7
+ 165 166
= 158 167
* 5 114
* 6 113
+ 169 170
* 30 108
* 15 110
+ 172 173
+ 171 174
+ 175 156
+ 176 0
* 6 114
* 5 113
+ 178 179
* 15 108
* 30 110
+ 181 182
+ 180 183
+ 184 164
+ 185 9
= 177 186
imp 187 18
imp 168 188
imp 189 18
imp 190 18
imp 150 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
+ 166 13
+ 1 13
= 206 207
+ 9 13
= 209 87
imp 210 18
imp 208 211
imp 212 18
imp 213 18
= 88 90
+ 15 13
= 91 216
imp 217 18
imp 215 218
imp 219 18
imp 220 18
imp 214 221
imp 205 222
all 223
all 224
all 225
all 226
all 227
all 228
all 229
all 230
v n40
+ 232 13
v n39
+ 234 13
= 233 235
v n38
+ 237 13
v n37
+ 239 13
= 238 240
imp 241 18
imp 236 242
imp 243 18
imp 244 18
v n12
+ 246 13
+ 108 13
= 247 248
+ 110 13
+ 114 13
= 250 251
imp 252 18
imp 249 253
imp 254 18
imp 255 18
v n28
+ 257 13
v n27
+ 259 13
= 258 260
v n26
+ 262 13
v n25
+ 264 13
= 263 265
imp 266 18
imp 261 267
imp 268 18
imp 269 18
v n24
+ 271 13
v n23
+ 273 13
= 272 274
v n22
+ 276 13
v n21
+ 278 13
= 277 279
imp 280 18
imp 275 281
imp 282 18
imp 283 18
v n36
* 13 285
v n35
* 13 287
+ 286 288
v n34
* 32 290
v n33
* 13 292
+ 291 293
+ 289 294
+ 295 234
* 13 290
* 32 292
+ 297 298
+ 289 299
+ 300 232
= 296 301
+ 297 293
* 32 287
+ 286 304
+ 303 305
+ 306 294
+ 307 239
* 32 285
+ 309 288
+ 303 310
+ 311 299
+ 312 237
= 308 313
imp 314 18
imp 302 315
imp 316 18
* 232 232
* 234 234
+ 318 319
* 239 237
* 237 239
+ 321 322
+ 320 323
+ 324 6
* 234 232
* 232 234
+ 326 327
* 237 237
* 239 239
+ 329 330
+ 328 331
+ 332 5
= 325 333
* 232 237
* 234 239
+ 335 336
* 237 232
* 239 234
+ 338 339
+ 337 340
+ 341 323
+ 342 15
* 234 237
* 232 239
+ 344 345
* 239 232
* 237 234
+ 347 348
+ 346 349
+ 350 331
+ 351 30
= 343 352
imp 353 18
imp 334 354
imp 355 18
* 5 232
* 6 234
+ 357 358
* 15 237
* 30 239
+ 360 361
+ 359 362
v n19
+ 363 364
* 6 232
* 5 234
+ 366 367
* 30 237
* 15 239
+ 369 370
+ 368 371
v n20
+ 372 373
= 365 374
* 5 237
* 6 239
+ 376 377
* 30 232
* 15 234
+ 379 380
+ 378 381
+ 382 362
v n17
+ 383 384
* 6 237
* 5 239
+ 386 387
* 15 232
* 30 234
+ 389 390
+ 388 391
+ 392 371
v n18
+ 393 394
= 385 395
imp 396 18
imp 375 397
imp 398 18
imp 399 18
imp 356 400
imp 401 18
imp 402 18
all 403
imp 404 18
imp 405 18
all 406
imp 407 18
imp 408 18
all 409
imp 410 18
imp 411 18
all 412
imp 413 18
* 271 5
* 273 6
+ 415 416
* 278 30
* 276 15
+ 418 419
+ 417 420
+ 421 13
* 273 5
* 271 6
+ 423 424
* 276 30
* 278 15
+ 426 427
+ 425 428
+ 429 14
= 422 430
* 271 30
* 273 15
+ 432 433
* 276 5
* 278 6
+ 435 436
+ 434 437
+ 438 420
+ 439 13
* 273 30
* 271 15
+ 441 442
* 278 5
* 276 6
+ 444 445
+ 443 446
+ 447 428
+ 448 13
= 440 449
imp 450 18
imp 431 451
imp 452 18
imp 453 18
all 454
imp 455 18
imp 456 18
all 457
imp 458 18
imp 459 18
all 460
imp 461 18
imp 462 18
all 463
imp 464 18
v n32
* 257 271
* 259 273
+ 467 468
* 264 276
* 262 278
+ 470 471
+ 469 472
* 466 473
v n31
* 259 271
* 257 273
+ 476 477
* 262 276
* 264 278
+ 479 480
+ 478 481
* 475 482
+ 474 483
v n29
* 257 276
* 259 278
+ 486 487
* 262 271
* 264 273
+ 489 490
+ 488 491
+ 492 472
* 485 493
v n30
* 259 276
* 257 278
+ 496 497
* 264 271
* 262 273
+ 499 500
+ 498 501
+ 502 481
* 495 503
+ 494 504
+ 484 505
v n16
* 364 507
v n15
* 373 509
+ 508 510
v n14
* 394 512
v n13
* 384 514
+ 513 515
+ 511 516
+ 506 517
* 475 473
* 466 482
+ 519 520
* 495 493
* 485 503
+ 522 523
+ 521 524
* 373 507
* 364 509
+ 526 527
* 384 512
* 394 514
+ 529 530
+ 528 531
+ 525 532
= 518 533
* 466 493
* 475 503
+ 535 536
* 495 473
* 485 482
+ 538 539
+ 537 540
+ 541 505
* 364 512
* 373 514
+ 543 544
* 384 507
* 394 509
+ 546 547
+ 545 548
+ 549 516
+ 542 550
* 475 493
* 466 503
+ 552 553
* 485 473
* 495 482
+ 555 556
+ 554 557
+ 558 524
* 373 512
* 364 514
+ 560 561
* 394 507
* 384 509
+ 563 564
+ 562 565
+ 566 531
+ 559 567
= 551 568
imp 569 18
imp 534 570
imp 571 18
* 507 507
* 509 509
+ 573 574
* 514 512
* 512 514
+ 576 577
+ 575 578
+ 579 6
* 509 507
* 507 509
+ 581 582
* 512 512
* 514 514
+ 584 585
+ 583 586
+ 587 5
= 580 588
* 507 512
* 509 514
+ 590 591
* 512 507
* 514 509
+ 593 594
+ 592 595
+ 596 578
+ 597 15
* 509 512
* 507 514
+ 599 600
* 514 507
* 512 509
+ 602 603
+ 601 604
+ 605 586
+ 606 30
= 598 607
imp 608 18
imp 589 609
imp 610 18
* 5 507
* 6 509
+ 612 613
* 15 512
* 30 514
+ 615 616
+ 614 617
+ 618 108
* 6 507
* 5 509
+ 620 621
* 30 512
* 15 514
+ 623 624
+ 622 625
+ 626 246
= 619 627
* 5 512
* 6 514
+ 629 630
* 30 507
* 15 509
+ 632 633
+ 631 634
+ 635 617
+ 636 114
* 6 512
* 5 514
+ 638 639
* 15 507
* 30 509
+ 641 642
+ 640 643
+ 644 625
+ 645 110
= 637 646
imp 647 18
imp 628 648
imp 649 18
imp 650 18
imp 611 651
imp 652 18
imp 653 18
all 654
imp 655 18
imp 656 18
all 657
imp 658 18
imp 659 18
all 660
imp 661 18
imp 662 18
all 663
imp 664 18
* 113 5
* 166 6
+ 666 667
* 9 30
* 1 15
+ 669 670
+ 668 671
+ 672 13
* 166 5
* 113 6
+ 674 675
* 1 30
* 9 15
+ 677 678
+ 676 679
+ 680 14
= 673 681
* 113 30
* 166 15
+ 683 684
* 1 5
* 9 6
+ 686 687
+ 685 688
+ 689 671
+ 690 13
* 166 30
* 113 15
+ 692 693
* 9 5
* 1 6
+ 695 696
+ 694 697
+ 698 679
+ 699 13
= 691 700
imp 701 18
imp 682 702
imp 703 18
imp 704 18
all 705
imp 706 18
imp 707 18
all 708
imp 709 18
imp 710 18
all 711
imp 712 18
imp 713 18
all 714
imp 715 18
* 113 0
+ 717 674
+ 687 677
+ 718 719
+ 720 475
* 166 0
+ 722 666
+ 696 669
+ 723 724
+ 725 466
= 721 726
+ 675 692
* 1 0
+ 729 695
+ 728 730
+ 731 719
+ 732 485
+ 667 683
* 9 0
+ 735 686
+ 734 736
+ 737 724
+ 738 495
= 733 739
imp 740 18
imp 727 741
imp 742 18
imp 743 18
imp 716 744
imp 745 18
imp 746 18
imp 665 747
imp 748 18
+ 320 346
+ 750 331
+ 751 13
+ 328 337
+ 753 323
+ 754 15
= 752 755
= 75 13
= 82 13
imp 758 18
imp 757 759
imp 760 18
* 13 384
* 14 507
+ 762 763
* 13 509
* 14 512
+ 765 766
+ 764 767
+ 768 5
* 14 384
* 13 507
+ 770 771
* 14 509
* 13 512
+ 773 774
+ 772 775
+ 776 0
= 769 777
+ 767 772
+ 779 767
+ 780 30
+ 775 764
+ 782 775
+ 783 6
= 781 784
imp 785 18
imp 778 786
imp 787 18
= 44 1
imp 789 18
all 790
imp 791 18
imp 96 18
imp 792 793
imp 794 18
imp 795 18
imp 86 796
imp 797 18
imp 798 18
imp 788 799
imp 800 18
imp 801 18
imp 761 802
imp 803 18
imp 804 18
all 805
imp 806 18
imp 807 18
all 808
imp 809 18
imp 810 18
all 811
imp 812 18
imp 813 18
all 814
imp 815 18
imp 816 18
all 817
imp 818 18
imp 756 819
imp 749 820
imp 572 821
imp 465 822
imp 414 823
imp 317 824
imp 284 825
imp 270 826
imp 256 827
imp 245 828
all 829
all 830
all 831
all 832
all 833
all 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
all 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
all 869
imp 870 18
imp 231 871
imp 872 18
imp 873 18
imp 107 874
imp 875 18
imp 876 18
imp 62 877
imp 878 18
= 260 263
= 265 272
imp 881 18
imp 880 882
imp 883 18
imp 884 18
* 13 5
* 14 6
+ 886 887
* 13 30
* 14 15
+ 889 890
+ 888 891
+ 892 495
* 14 5
* 13 6
+ 894 895
* 14 30
* 13 15
+ 897 898
+ 896 899
+ 900 475
= 893 901
+ 891 896
+ 903 891
+ 904 257
+ 899 888
+ 906 899
+ 907 485
= 905 908
imp 909 18
imp 902 910
imp 911 18
imp 912 18
all 913
imp 914 18
imp 915 18
all 916
imp 917 18
imp 918 18
all 919
imp 920 18
imp 921 18
all 922
imp 923 18
+ 892 237
+ 900 234
= 925 926
+ 904 285
+ 907 239
= 928 929
imp 930 18
imp 927 931
imp 932 18
imp 933 18
all 934
imp 935 18
imp 936 18
all 937
imp 938 18
imp 939 18
all 940
imp 941 18
imp 942 18
all 943
imp 944 18
imp 945 18
+ 892 290
+ 900 287
= 947 948
+ 904 466
+ 907 292
= 950 951
imp 952 18
imp 949 953
imp 954 18
imp 955 18
all 956
imp 957 18
imp 958 18
all 959
imp 960 18
imp 961 18
all 962
imp 963 18
imp 964 18
all 965
imp 966 18
imp 967 18
v n43
* 166 969
v n42
* 1 971
+ 970 972
v n41
* 0 974
* 9 232
+ 975 976
+ 973 977
+ 367 386
* 30 285
+ 370 980
+ 979 981
+ 978 982
+ 983 13
* 1 969
* 166 971
+ 985 986
* 9 974
* 0 232
+ 988 989
+ 987 990
+ 358 376
* 15 285
+ 361 993
+ 992 994
+ 991 995
+ 996 14
= 984 997
* 166 974
* 1 232
+ 999 1000
* 9 969
* 0 971
+ 1002 1003
+ 1001 1004
+ 1005 977
* 6 285
+ 387 1007
+ 390 360
+ 1008 1009
+ 1010 981
+ 1006 1011
+ 1012 13
* 1 974
* 166 232
+ 1014 1015
* 0 969
* 9 971
+ 1017 1018
+ 1016 1019
+ 1020 990
* 5 285
+ 377 1022
+ 380 369
+ 1023 1024
+ 1025 994
+ 1021 1026
+ 1027 13
= 1013 1028
imp 1029 18
imp 998 1030
imp 1031 18
imp 1032 18
all 1033
imp 1034 18
imp 1035 18
all 1036
imp 1037 18
imp 1038 18
all 1039
imp 1040 18
imp 1041 18
all 1042
imp 1043 18
imp 1044 18
all 1045
imp 1046 18
imp 1047 18
all 1048
imp 1049 18
imp 1050 18
all 1051
imp 1052 18
imp 1053 18
all 1054
imp 1055 18
* 509 5
* 512 6
+ 1057 1058
* 246 30
* 514 15
+ 1060 1061
+ 1059 1062
+ 1063 13
* 512 5
* 509 6
+ 1065 1066
* 514 30
* 246 15
+ 1068 1069
+ 1067 1070
+ 1071 14
= 1064 1072
* 509 30
* 512 15
+ 1074 1075
* 514 5
* 246 6
+ 1077 1078
+ 1076 1079
+ 1080 1062
+ 1081 13
* 512 30
* 509 15
+ 1083 1084
* 246 5
* 514 6
+ 1086 1087
+ 1085 1088
+ 1089 1070
+ 1090 13
= 1082 1091
imp 1092 18
imp 1073 1093
imp 1094 18
imp 1095 18
all 1096
imp 1097 18
imp 1098 18
all 1099
imp 1100 18
imp 1101 18
all 1102
imp 1103 18
imp 1104 18
all 1105
imp 1106 18
* 108 5
* 110 6
+ 1108 1109
* 114 15
+ 683 1111
+ 1110 1112
+ 1113 13
* 110 5
* 108 6
+ 1115 1116
* 114 30
+ 1118 693
+ 1117 1119
+ 1120 14
= 1114 1121
* 108 30
* 110 15
+ 1123 1124
* 114 5
+ 1126 675
+ 1125 1127
+ 1128 1112
+ 1129 13
* 110 30
* 108 15
+ 1131 1132
* 114 6
+ 666 1134
+ 1133 1135
+ 1136 1119
+ 1137 13
= 1130 1138
imp 1139 18
imp 1122 1140
imp 1141 18
imp 1142 18
all 1143
imp 1144 18
imp 1145 18
all 1146
imp 1147 18
imp 1148 18
all 1149
imp 1150 18
imp 1151 18
all 1152
imp 1153 18
+ 674 696
+ 66 678
+ 1155 1156
+ 1157 13
+ 686 667
* 0 15
+ 669 1160
+ 1159 1161
+ 1162 14
= 1158 1163
+ 692 670
+ 695 77
+ 1165 1166
+ 1167 1156
+ 1168 13
+ 677 684
+ 75 687
+ 1170 1171
+ 1172 1161
+ 1173 13
= 1169 1174
imp 1175 18
imp 1164 1176
imp 1177 18
imp 1178 18
all 1179
imp 1180 18
imp 1181 18
all 1182
imp 1183 18
imp 1184 18
all 1185
imp 1186 18
imp 1187 18
all 1188
imp 1189 18
* 969 969
* 971 971
+ 1191 1192
* 232 974
* 974 232
+ 1194 1195
+ 1193 1196
+ 1197 6
* 971 969
* 969 971
+ 1199 1200
* 974 974
+ 1202 318
+ 1201 1203
+ 1204 5
= 1198 1205
* 969 974
* 971 232
+ 1207 1208
* 974 969
* 232 971
+ 1210 1211
+ 1209 1212
+ 1213 1196
+ 1214 15
* 971 974
* 969 232
+ 1216 1217
* 232 969
* 974 971
+ 1219 1220
+ 1218 1221
+ 1222 1203
+ 1223 30
= 1215 1224
imp 1225 18
imp 1206 1226
imp 1227 18
* 5 969
* 6 971
+ 1229 1230
* 15 974
+ 1232 379
+ 1231 1233
+ 1234 262
* 6 969
* 5 971
+ 1236 1237
* 30 974
+ 1239 389
+ 1238 1240
+ 1241 259
= 1235 1242
* 5 974
+ 1244 366
* 30 969
* 15 971
+ 1246 1247
+ 1245 1248
+ 1249 1233
+ 1250 271
* 6 974
+ 1252 357
* 15 969
* 30 971
+ 1254 1255
+ 1253 1256
+ 1257 1240
+ 1258 264
= 1251 1259
imp 1260 18
imp 1243 1261
imp 1262 18
imp 1263 18
imp 1228 1264
imp 1265 18
imp 1266 18
all 1267
imp 1268 18
imp 1269 18
all 1270
imp 1271 18
imp 1272 18
all 1273
imp 1274 18
imp 1275 18
all 1276
imp 1277 18
+ 319 329
* 285 239
* 239 285
+ 1280 1281
+ 1279 1282
+ 1283 6
+ 348 344
* 285 285
+ 330 1286
+ 1285 1287
+ 1288 5
= 1284 1289
* 237 285
+ 336 1291
* 285 237
+ 339 1293
+ 1292 1294
+ 1295 1282
+ 1296 15
* 234 285
+ 322 1298
* 285 234
+ 1300 321
+ 1299 1301
+ 1302 1287
+ 1303 30
= 1297 1304
imp 1305 18
imp 1290 1306
imp 1307 18
+ 982 276
+ 995 273
= 1309 1310
+ 1011 373
+ 1026 278
= 1312 1313
imp 1314 18
imp 1311 1315
imp 1316 18
imp 1317 18
imp 1308 1318
imp 1319 18
imp 1320 18
all 1321
imp 1322 18
imp 1323 18
all 1324
imp 1325 18
imp 1326 18
all 1327
imp 1328 18
imp 1329 18
all 1330
imp 1331 18
* 287 287
* 290 290
+ 1333 1334
* 466 292
* 292 466
+ 1336 1337
+ 1335 1338
+ 1339 6
* 290 287
* 287 290
+ 1341 1342
* 292 292
* 466 466
+ 1344 1345
+ 1343 1346
+ 1347 5
= 1340 1348
* 287 292
* 290 466
+ 1350 1351
* 292 287
* 466 290
+ 1353 1354
+ 1352 1355
+ 1356 1338
+ 1357 15
* 290 292
* 287 466
+ 1359 1360
* 466 287
* 292 290
+ 1362 1363
+ 1361 1364
+ 1365 1346
+ 1366 30
= 1358 1367
imp 1368 18
imp 1349 1369
imp 1370 18
* 5 287
* 6 290
+ 1372 1373
* 15 292
* 30 466
+ 1375 1376
+ 1374 1377
+ 1378 394
* 6 287
* 5 290
+ 1380 1381
* 30 292
* 15 466
+ 1383 1384
+ 1382 1385
+ 1386 364
= 1379 1387
* 5 292
* 6 466
+ 1389 1390
* 30 287
* 15 290
+ 1392 1393
+ 1391 1394
+ 1395 1377
+ 1396 507
* 6 292
* 5 466
+ 1398 1399
* 15 287
* 30 290
+ 1401 1402
+ 1400 1403
+ 1404 1385
+ 1405 384
= 1397 1406
imp 1407 18
imp 1388 1408
imp 1409 18
imp 1410 18
imp 1371 1411
imp 1412 18
imp 1413 18
all 1414
imp 1415 18
imp 1416 18
all 1417
imp 1418 18
imp 1419 18
all 1420
imp 1421 18
imp 1422 18
all 1423
imp 1424 18
* 13 234
* 14 237
+ 1426 1427
* 13 239
* 14 285
+ 1429 1430
+ 1428 1431
+ 1432 262
* 14 234
* 13 237
+ 1434 1435
* 14 239
+ 1437 286
+ 1436 1438
+ 1439 259
= 1433 1440
+ 1431 1436
+ 1442 1431
+ 1443 271
+ 1438 1428
+ 1445 1438
+ 1446 264
= 1444 1447
imp 1448 18
imp 1441 1449
imp 1450 18
* 13 166
* 13 1
+ 1452 1453
* 13 9
* 14 0
+ 1455 1456
+ 1454 1457
* 1458 364
* 14 9
* 13 0
+ 1460 1461
+ 1454 1462
* 1463 394
+ 1459 1464
+ 1455 1461
* 14 1
+ 1452 1467
+ 1466 1468
+ 1469 1462
* 1470 384
* 14 166
+ 1472 1453
+ 1466 1473
+ 1474 1457
* 1475 507
+ 1471 1476
+ 1465 1477
+ 888 899
* 1479 509
+ 896 891
* 1481 512
+ 1480 1482
+ 899 896
+ 1484 891
* 1485 514
+ 891 888
+ 1487 899
* 1488 246
+ 1486 1489
+ 1483 1490
+ 1478 1491
* 32 273
* 13 276
+ 1493 1494
* 13 278
* 35 373
+ 1496 1497
+ 1495 1498
* 108 1499
* 13 273
* 32 276
+ 1501 1502
* 35 278
* 13 373
+ 1504 1505
+ 1503 1506
* 110 1507
+ 1500 1508
* 32 278
+ 1510 1505
* 35 273
+ 1512 1494
+ 1511 1513
+ 1514 1498
* 113 1515
* 32 373
+ 1496 1517
* 35 276
+ 1501 1519
+ 1518 1520
+ 1521 1506
* 114 1522
+ 1516 1523
+ 1509 1524
+ 1492 1525
* 1463 364
* 1458 394
+ 1527 1528
* 1475 384
* 1470 507
+ 1530 1531
+ 1529 1532
* 1481 509
* 1479 512
+ 1534 1535
* 1488 514
* 1485 246
+ 1537 1538
+ 1536 1539
+ 1533 1540
* 110 1499
* 108 1507
+ 1542 1543
* 114 1515
* 113 1522
+ 1545 1546
+ 1544 1547
+ 1541 1548
= 1526 1549
* 1458 384
* 1463 507
+ 1551 1552
* 1475 364
* 1470 394
+ 1554 1555
+ 1553 1556
+ 1557 1477
* 1479 514
* 1481 246
+ 1559 1560
* 1488 509
* 1485 512
+ 1562 1563
+ 1561 1564
+ 1565 1490
+ 1558 1566
* 108 1515
* 110 1522
+ 1568 1569
* 114 1499
* 113 1507
+ 1571 1572
+ 1570 1573
+ 1574 1524
+ 1567 1575
* 1463 384
* 1458 507
+ 1577 1578
* 1470 364
* 1475 394
+ 1580 1581
+ 1579 1582
+ 1583 1532
* 1481 514
* 1479 246
+ 1585 1586
* 1485 509
* 1488 512
+ 1588 1589
+ 1587 1590
+ 1591 1539
+ 1584 1592
* 110 1515
* 108 1522
+ 1594 1595
* 113 1499
* 114 1507
+ 1597 1598
+ 1596 1599
+ 1600 1547
+ 1593 1601
= 1576 1602
imp 1603 18
imp 1550 1604
imp 1605 18
+ 969 13
+ 971 13
= 1607 1608
+ 974 13
= 1610 233
imp 1611 18
imp 1609 1612
imp 1613 18
imp 1614 18
v n54
+ 892 1616
v n55
+ 900 1618
= 1617 1619
v n52
+ 904 1621
v n53
+ 907 1623
= 1622 1624
imp 1625 18
imp 1620 1626
imp 1627 18
imp 1628 18
all 1629
imp 1630 18
imp 1631 18
all 1632
imp 1633 18
imp 1634 18
all 1635
imp 1636 18
imp 1637 18
all 1638
imp 1639 18
imp 1640 18
+ 892 394
+ 900 364
= 1642 1643
+ 904 507
+ 907 384
= 1645 1646
imp 1647 18
imp 1644 1648
imp 1649 18
imp 1650 18
all 1651
imp 1652 18
imp 1653 18
all 1654
imp 1655 18
imp 1656 18
all 1657
imp 1658 18
imp 1659 18
all 1660
imp 1661 18
imp 1662 18
v n46
+ 892 1664
v n47
+ 900 1666
= 1665 1667
v n44
+ 904 1669
v n45
+ 907 1671
= 1670 1672
imp 1673 18
imp 1668 1674
imp 1675 18
imp 1676 18
all 1677
imp 1678 18
imp 1679 18
all 1680
imp 1681 18
imp 1682 18
all 1683
imp 1684 18
imp 1685 18
all 1686
imp 1687 18
v n59
* 166 1689
v n58
* 1 1691
+ 1690 1692
v n57
* 0 1694
v n56
* 9 1696
+ 1695 1697
+ 1693 1698
* 5 273
* 6 276
+ 1700 1701
* 15 278
* 30 373
+ 1703 1704
+ 1702 1705
+ 1699 1706
+ 1707 13
* 1 1689
* 166 1691
+ 1709 1710
* 9 1694
* 0 1696
+ 1712 1713
+ 1711 1714
* 6 273
* 5 276
+ 1716 1717
* 30 278
* 15 373
+ 1719 1720
+ 1718 1721
+ 1715 1722
+ 1723 14
= 1708 1724
* 166 1694
* 1 1696
+ 1726 1727
* 9 1689
* 0 1691
+ 1729 1730
+ 1728 1731
+ 1732 1698
* 5 278
* 6 373
+ 1734 1735
* 30 273
* 15 276
+ 1737 1738
+ 1736 1739
+ 1740 1705
+ 1733 1741
+ 1742 13
* 1 1694
* 166 1696
+ 1744 1745
* 0 1689
* 9 1691
+ 1747 1748
+ 1746 1749
+ 1750 1714
* 6 278
* 5 373
+ 1752 1753
* 15 273
* 30 276
+ 1755 1756
+ 1754 1757
+ 1758 1721
+ 1751 1759
+ 1760 13
= 1743 1761
imp 1762 18
imp 1725 1763
imp 1764 18
imp 1765 18
all 1766
imp 1767 18
imp 1768 18
all 1769
imp 1770 18
imp 1771 18
all 1772
imp 1773 18
imp 1774 18
all 1775
imp 1776 18
imp 1777 18
all 1778
imp 1779 18
imp 1780 18
all 1781
imp 1782 18
imp 1783 18
all 1784
imp 1785 18
imp 1786 18
all 1787
imp 1788 18
* 1618 1618
* 1616 1616
+ 1790 1791
* 1621 1623
* 1623 1621
+ 1793 1794
+ 1792 1795
+ 1796 6
* 1616 1618
* 1618 1616
+ 1798 1799
* 1623 1623
* 1621 1621
+ 1801 1802
+ 1800 1803
+ 1804 5
= 1797 1805
* 1618 1623
* 1616 1621
+ 1807 1808
* 1623 1618
* 1621 1616
+ 1810 1811
+ 1809 1812
+ 1813 1795
+ 1814 15
* 1616 1623
* 1618 1621
+ 1816 1817
* 1621 1618
* 1623 1616
+ 1819 1820
+ 1818 1821
+ 1822 1803
+ 1823 30
= 1815 1824
imp 1825 18
imp 1806 1826
imp 1827 18
* 5 1618
* 6 1616
+ 1829 1830
* 15 1623
* 30 1621
+ 1832 1833
+ 1831 1834
+ 1835 237
* 6 1618
* 5 1616
+ 1837 1838
* 30 1623
* 15 1621
+ 1840 1841
+ 1839 1842
+ 1843 234
= 1836 1844
* 5 1623
* 6 1621
+ 1846 1847
* 30 1618
* 15 1616
+ 1849 1850
+ 1848 1851
+ 1852 1834
+ 1853 285
* 6 1623
* 5 1621
+ 1855 1856
* 15 1618
* 30 1616
+ 1858 1859
+ 1857 1860
+ 1861 1842
+ 1862 239
= 1854 1863
imp 1864 18
imp 1845 1865
imp 1866 18
imp 1867 18
imp 1828 1868
imp 1869 18
imp 1870 18
all 1871
imp 1872 18
imp 1873 18
all 1874
imp 1875 18
imp 1876 18
all 1877
imp 1878 18
imp 1879 18
all 1880
imp 1881 18
* 364 364
* 394 394
+ 1883 1884
* 507 384
+ 1886 546
+ 1885 1887
+ 1888 6
* 394 364
* 364 394
+ 1890 1891
* 384 384
+ 1893 573
+ 1892 1894
+ 1895 5
= 1889 1896
* 364 384
+ 1898 563
* 384 364
* 507 394
+ 1900 1901
+ 1899 1902
+ 1903 1887
+ 1904 15
* 394 384
+ 1906 508
* 507 364
* 384 394
+ 1908 1909
+ 1907 1910
+ 1911 1894
+ 1912 30
= 1905 1913
imp 1914 18
imp 1897 1915
imp 1916 18
* 5 364
* 6 394
+ 1918 1919
* 15 384
+ 1921 632
+ 1920 1922
+ 1923 110
* 6 364
* 5 394
+ 1925 1926
* 30 384
+ 1928 641
+ 1927 1929
+ 1930 108
= 1924 1931
* 5 384
+ 1933 620
* 30 364
* 15 394
+ 1935 1936
+ 1934 1937
+ 1938 1922
+ 1939 113
* 6 384
+ 1941 612
* 15 364
* 30 394
+ 1943 1944
+ 1942 1945
+ 1946 1929
+ 1947 114
= 1940 1948
imp 1949 18
imp 1932 1950
imp 1951 18
imp 1952 18
imp 1917 1953
imp 1954 18
imp 1955 18
all 1956
imp 1957 18
imp 1958 18
all 1959
imp 1960 18
imp 1961 18
all 1962
imp 1963 18
imp 1964 18
all 1965
imp 1966 18
* 1666 1666
* 1664 1664
+ 1968 1969
* 1669 1671
* 1671 1669
+ 1971 1972
+ 1970 1973
+ 1974 6
* 1664 1666
* 1666 1664
+ 1976 1977
* 1671 1671
* 1669 1669
+ 1979 1980
+ 1978 1981
+ 1982 5
= 1975 1983
* 1666 1671
* 1664 1669
+ 1985 1986
* 1671 1666
* 1669 1664
+ 1988 1989
+ 1987 1990
+ 1991 1973
+ 1992 15
* 1664 1671
* 1666 1669
+ 1994 1995
* 1669 1666
* 1671 1664
+ 1997 1998
+ 1996 1999
+ 2000 1981
+ 2001 30
= 1993 2002
imp 2003 18
imp 1984 2004
imp 2005 18
* 5 1666
* 6 1664
+ 2007 2008
* 15 1671
* 30 1669
+ 2010 2011
+ 2009 2012
+ 2013 1
* 6 1666
* 5 1664
+ 2015 2016
* 30 1671
* 15 1669
+ 2018 2019
+ 2017 2020
+ 2021 166
= 2014 2022
* 5 1671
* 6 1669
+ 2024 2025
* 30 1666
* 15 1664
+ 2027 2028
+ 2026 2029
+ 2030 2012
+ 2031 0
* 6 1671
* 5 1669
+ 2033 2034
* 15 1666
* 30 1664
+ 2036 2037
+ 2035 2038
+ 2039 2020
+ 2040 9
= 2032 2041
imp 2042 18
imp 2023 2043
imp 2044 18
imp 2045 18
imp 2006 2046
imp 2047 18
imp 2048 18
all 2049
imp 2050 18
imp 2051 18
all 2052
imp 2053 18
imp 2054 18
all 2055
imp 2056 18
imp 2057 18
all 2058
imp 2059 18
+ 287 166
+ 2061 1120
+ 290 1
+ 2063 1113
= 2062 2064
+ 292 9
+ 2066 1137
+ 466 0
+ 2068 1129
= 2067 2069
imp 2070 18
imp 2065 2071
imp 2072 18
imp 2073 18
imp 2060 2074
imp 2075 18
imp 2076 18
imp 1967 2077
imp 2078 18
imp 2079 18
imp 1882 2080
imp 2081 18
imp 2082 18
imp 1107 2083
imp 2084 18
imp 2085 18
imp 1789 2086
imp 2087 18
imp 2088 18
imp 1688 2089
imp 2090 18
imp 2091 18
imp 1663 2092
imp 2093 18
imp 2094 18
imp 1641 2095
imp 2096 18
imp 2097 18
imp 1615 2098
imp 2099 18
imp 2100 18
all 2101
imp 2102 18
imp 2103 18
all 2104
imp 2105 18
imp 2106 18
all 2107
imp 2108 18
imp 2109 18
all 2110
imp 2111 18
imp 2112 18
all 2113
imp 2114 18
imp 2115 18
all 2116
imp 2117 18
imp 2118 18
all 2119
imp 2120 18
imp 2121 18
all 2122
imp 2123 18
imp 2124 18
all 2125
imp 2126 18
imp 2127 18
all 2128
imp 2129 18
imp 2130 18
all 2131
imp 2132 18
imp 2133 18
all 2134
imp 2135 18
imp 2136 18
all 2137
imp 2138 18
imp 2139 18
all 2140
imp 2141 18
imp 2142 18
all 2143
imp 2144 18
imp 2145 18
all 2146
imp 2147 18
imp 1606 2148
imp 1451 2149
imp 1425 2150
imp 1332 2151
imp 1278 2152
imp 1190 2153
imp 1154 2154
imp 1107 2155
imp 1056 2156
imp 968 2157
imp 946 2158
imp 924 2159
imp 885 2160
all 2161
all 2162
all 2163
all 2164
all 2165
all 2166
all 2167
all 2168
all 2169
all 2170
all 2171
all 2172
all 2173
all 2174
all 2175
all 2176
all 2177
all 2178
all 2179
all 2180
all 2181
all 2182
all 2183
all 2184
all 2185
all 2186
all 2187
all 2188
all 2189
all 2190
all 2191
all 2192
all 2193
all 2194
all 2195
all 2196
all 2197
all 2198
all 2199
all 2200
* 257 5
* 259 6
+ 2202 2203
* 264 30
* 262 15
+ 2205 2206
+ 2204 2207
+ 2208 13
* 259 5
* 257 6
+ 2210 2211
* 262 30
* 264 15
+ 2213 2214
+ 2212 2215
+ 2216 14
= 2209 2217
* 257 30
* 259 15
+ 2219 2220
* 262 5
* 264 6
+ 2222 2223
+ 2221 2224
+ 2225 2207
+ 2226 13
* 259 30
* 257 15
+ 2228 2229
* 264 5
* 262 6
+ 2231 2232
+ 2230 2233
+ 2234 2215
+ 2235 13
= 2227 2236
imp 2237 18
imp 2218 2238
imp 2239 18
imp 2240 18
all 2241
imp 2242 18
imp 2243 18
all 2244
imp 2245 18
imp 2246 18
all 2247
imp 2248 18
imp 2249 18
all 2250
imp 2251 18
* 257 257
* 259 259
+ 2253 2254
* 259 262
* 257 264
+ 2256 2257
+ 2255 2258
* 262 262
* 264 264
+ 2260 2261
+ 2259 2262
+ 2263 13
* 259 257
* 257 259
+ 2265 2266
* 257 262
* 259 264
+ 2268 2269
+ 2267 2270
* 264 262
* 262 264
+ 2272 2273
+ 2271 2274
+ 2275 15
= 2264 2276
* 38 364
+ 1505 2278
* 38 394
+ 2280 762
+ 2279 2281
* 13 466
* 14 475
+ 2283 2284
* 13 495
* 13 485
+ 2286 2287
+ 2285 2288
+ 287 2289
+ 2282 2290
* 38 373
* 13 364
+ 2292 2293
* 13 394
* 38 384
+ 2295 2296
+ 2294 2297
* 14 466
* 13 475
+ 2299 2300
+ 2301 2288
+ 285 2302
+ 2298 2303
= 2291 2304
+ 2297 2279
+ 2306 2281
* 14 485
+ 2286 2308
+ 2283 2300
+ 2309 2310
+ 2311 2288
+ 292 2312
+ 2307 2313
+ 2281 2294
+ 2315 2297
* 14 495
+ 2317 2287
+ 2318 2310
+ 2319 2288
+ 290 2320
+ 2316 2321
= 2314 2322
imp 2323 18
imp 2305 2324
imp 2325 18
+ 771 773
* 14 514
+ 774 2328
+ 2327 2329
+ 2310 2318
+ 287 2331
+ 2330 2332
+ 763 765
* 13 514
+ 766 2335
+ 2334 2336
+ 2310 2309
+ 285 2338
+ 2337 2339
= 2333 2340
+ 2329 2334
+ 2342 2329
+ 2288 2285
+ 2344 2318
+ 292 2345
+ 2343 2346
+ 2336 2327
+ 2348 2336
+ 2288 2301
+ 2350 2309
+ 290 2351
+ 2349 2352
= 2347 2353
imp 2354 18
imp 2341 2355
imp 2356 18
* 13 246
* 14 108
+ 2358 2359
* 13 110
* 14 114
+ 2361 2362
+ 2360 2363
+ 2301 2309
+ 287 2365
+ 2364 2366
* 14 246
* 13 108
+ 2368 2369
* 14 110
* 13 114
+ 2371 2372
+ 2370 2373
+ 2285 2318
+ 285 2375
+ 2374 2376
= 2367 2377
+ 2363 2370
+ 2379 2363
+ 2318 2301
+ 2381 2309
+ 292 2382
+ 2380 2383
+ 2373 2360
+ 2385 2373
+ 2309 2285
+ 2387 2318
+ 290 2388
+ 2386 2389
= 2384 2390
imp 2391 18
imp 2378 2392
imp 2393 18
* 13 113
+ 2395 1452
+ 41 1455
+ 2396 2397
+ 2398 259
* 32 9
+ 1453 2400
+ 2396 2401
+ 2402 257
= 2399 2403
+ 1453 1455
* 32 166
+ 2395 2406
+ 2405 2407
+ 2408 2397
+ 2409 264
* 32 113
+ 2411 1452
+ 2405 2412
+ 2413 2401
+ 2414 262
= 2410 2415
imp 2416 18
imp 2404 2417
imp 2418 18
* 246 246
+ 2420 109
+ 142 138
+ 2421 2422
+ 2423 6
* 108 246
* 246 108
+ 2425 2426
+ 111 123
+ 2427 2428
+ 2429 5
= 2424 2430
* 246 110
+ 2432 129
* 110 246
+ 2434 132
+ 2433 2435
+ 2436 2422
+ 2437 15
* 246 114
+ 121 2439
* 114 246
+ 2441 120
+ 2440 2442
+ 2443 2428
+ 2444 30
= 2438 2445
imp 2446 18
imp 2431 2447
imp 2448 18
* 5 246
+ 2450 159
+ 173 162
+ 2451 2452
+ 2453 166
* 6 246
+ 2455 151
+ 182 154
+ 2456 2457
+ 2458 113
= 2454 2459
+ 160 178
* 30 246
+ 2462 181
+ 2461 2463
+ 2464 2452
+ 2465 9
+ 152 169
* 15 246
+ 2468 172
+ 2467 2469
+ 2470 2457
+ 2471 1
= 2466 2472
imp 2473 18
imp 2460 2474
imp 2475 18
imp 2476 18
imp 2449 2477
imp 2478 18
imp 2479 18
all 2480
imp 2481 18
imp 2482 18
all 2483
imp 2484 18
imp 2485 18
all 2486
imp 2487 18
imp 2488 18
all 2489
imp 2490 18
* 507 246
* 509 108
+ 2492 2493
* 514 110
* 512 114
+ 2495 2496
+ 2494 2497
* 373 2498
* 509 246
* 507 108
+ 2500 2501
* 512 110
* 514 114
+ 2503 2504
+ 2502 2505
* 364 2506
+ 2499 2507
* 507 110
* 509 114
+ 2509 2510
* 512 246
* 514 108
+ 2512 2513
+ 2511 2514
+ 2515 2497
* 384 2516
* 509 110
* 507 114
+ 2518 2519
* 514 246
* 512 108
+ 2521 2522
+ 2520 2523
+ 2524 2505
* 394 2525
+ 2517 2526
+ 2508 2527
* 273 0
+ 2529 415
+ 445 418
+ 2530 2531
+ 2528 2532
* 364 2498
* 373 2506
+ 2534 2535
* 394 2516
* 384 2525
+ 2537 2538
+ 2536 2539
* 271 0
+ 2541 423
+ 436 426
+ 2542 2543
+ 2540 2544
= 2533 2545
* 373 2516
* 364 2525
+ 2547 2548
* 394 2498
* 384 2506
+ 2550 2551
+ 2549 2552
+ 2553 2527
+ 416 432
* 278 0
+ 2556 435
+ 2555 2557
+ 2558 2531
+ 2554 2559
* 364 2516
* 373 2525
+ 2561 2562
* 384 2498
* 394 2506
+ 2564 2565
+ 2563 2566
+ 2567 2539
+ 424 441
* 276 0
+ 2570 444
+ 2569 2571
+ 2572 2543
+ 2568 2573
= 2560 2574
imp 2575 18
imp 2546 2576
imp 2577 18
+ 892 364
+ 900 373
= 2579 2580
+ 904 384
+ 907 394
= 2582 2583
imp 2584 18
imp 2581 2585
imp 2586 18
imp 2587 18
all 2588
imp 2589 18
imp 2590 18
all 2591
imp 2592 18
imp 2593 18
all 2594
imp 2595 18
imp 2596 18
all 2597
imp 2598 18
imp 2599 18
+ 892 509
+ 900 507
= 2601 2602
+ 904 514
+ 907 512
= 2604 2605
imp 2606 18
imp 2603 2607
imp 2608 18
imp 2609 18
all 2610
imp 2611 18
imp 2612 18
all 2613
imp 2614 18
imp 2615 18
all 2616
imp 2617 18
imp 2618 18
all 2619
imp 2620 18
imp 2621 18
* 166 257
* 1 259
+ 2623 2624
* 0 262
* 9 264
+ 2626 2627
+ 2625 2628
* 5 271
+ 2630 1716
+ 1738 1719
+ 2631 2632
+ 2629 2633
+ 2634 13
* 1 257
* 166 259
+ 2636 2637
* 9 262
* 0 264
+ 2639 2640
+ 2638 2641
* 6 271
+ 2643 1700
+ 1756 1703
+ 2644 2645
+ 2642 2646
+ 2647 14
= 2635 2648
* 166 262
* 1 264
+ 2650 2651
* 9 257
* 0 259
+ 2653 2654
+ 2652 2655
+ 2656 2628
+ 1717 1752
* 30 271
+ 2659 1755
+ 2658 2660
+ 2661 2632
+ 2657 2662
+ 2663 13
* 1 262
* 166 264
+ 2665 2666
* 0 257
* 9 259
+ 2668 2669
+ 2667 2670
+ 2671 2641
+ 1701 1734
* 15 271
+ 2674 1737
+ 2673 2675
+ 2676 2645
+ 2672 2677
+ 2678 13
= 2664 2679
imp 2680 18
imp 2649 2681
imp 2682 18
imp 2683 18
all 2684
imp 2685 18
imp 2686 18
all 2687
imp 2688 18
imp 2689 18
all 2690
imp 2691 18
imp 2692 18
all 2693
imp 2694 18
imp 2695 18
all 2696
imp 2697 18
imp 2698 18
all 2699
imp 2700 18
imp 2701 18
all 2702
imp 2703 18
imp 2704 18
all 2705
imp 2706 18
+ 1753 1925
+ 1936 1928
+ 2708 2709
+ 2629 2710
+ 2711 13
+ 1735 1918
+ 1944 1921
+ 2713 2714
+ 2642 2715
+ 2716 14
= 2712 2717
+ 1926 1941
+ 1704 1943
+ 2719 2720
+ 2721 2709
+ 2657 2722
+ 2723 13
+ 1919 1933
+ 1720 1935
+ 2725 2726
+ 2727 2714
+ 2672 2728
+ 2729 13
= 2724 2730
imp 2731 18
imp 2718 2732
imp 2733 18
imp 2734 18
all 2735
imp 2736 18
imp 2737 18
all 2738
imp 2739 18
imp 2740 18
all 2741
imp 2742 18
imp 2743 18
all 2744
imp 2745 18
imp 2746 18
all 2747
imp 2748 18
imp 2749 18
all 2750
imp 2751 18
imp 2752 18
all 2753
imp 2754 18
imp 2755 18
all 2756
imp 2757 18
* 166 271
* 1 273
+ 2759 2760
* 0 276
* 9 278
+ 2762 2763
+ 2761 2764
+ 2765 2710
+ 2766 13
* 1 271
* 166 273
+ 2768 2769
* 9 276
* 0 278
+ 2771 2772
+ 2770 2773
+ 2774 2715
+ 2775 14
= 2767 2776
* 166 276
* 1 278
+ 2778 2779
* 9 271
* 0 273
+ 2781 2782
+ 2780 2783
+ 2784 2764
+ 2785 2722
+ 2786 13
* 1 276
* 166 278
+ 2788 2789
* 0 271
* 9 273
+ 2791 2792
+ 2790 2793
+ 2794 2773
+ 2795 2728
+ 2796 13
= 2787 2797
imp 2798 18
imp 2777 2799
imp 2800 18
imp 2801 18
all 2802
imp 2803 18
imp 2804 18
all 2805
imp 2806 18
imp 2807 18
all 2808
imp 2809 18
imp 2810 18
all 2811
imp 2812 18
imp 2813 18
all 2814
imp 2815 18
imp 2816 18
all 2817
imp 2818 18
imp 2819 18
all 2820
imp 2821 18
imp 2822 18
all 2823
imp 2824 18
+ 373 13
+ 364 13
= 2826 2827
+ 394 13
+ 384 13
= 2829 2830
imp 2831 18
imp 2828 2832
imp 2833 18
imp 2834 18
+ 507 13
+ 509 13
= 2836 2837
+ 512 13
+ 514 13
= 2839 2840
imp 2841 18
imp 2838 2842
imp 2843 18
imp 2844 18
imp 256 18
imp 2845 2846
imp 2847 18
imp 2848 18
imp 2835 2849
imp 2850 18
imp 2851 18
imp 2825 2852
imp 2853 18
imp 2854 18
imp 2758 2855
imp 2856 18
imp 2857 18
imp 2707 2858
imp 2859 18
imp 2860 18
imp 2622 2861
imp 2862 18
imp 2863 18
imp 2600 2864
imp 2865 18
imp 2866 18
imp 2578 2867
imp 2868 18
imp 2869 18
imp 2491 2870
imp 2871 18
imp 2872 18
imp 2419 2873
imp 2874 18
imp 2875 18
imp 2394 2876
imp 2877 18
imp 2878 18
imp 2357 2879
imp 2880 18
imp 2881 18
imp 2326 2882
imp 2883 18
+ 982 290
+ 995 287
= 2885 2886
+ 1011 466
+ 1026 292
= 2888 2889
imp 2890 18
imp 2887 2891
imp 2892 18
imp 2893 18
imp 1308 2894
imp 2895 18
imp 2896 18
all 2897
imp 2898 18
imp 2899 18
all 2900
imp 2901 18
imp 2902 18
all 2903
imp 2904 18
imp 2905 18
all 2906
imp 2907 18
* 475 5
* 495 6
+ 2909 2910
* 485 15
+ 2219 2912
+ 2911 2913
+ 2914 13
* 495 5
* 475 6
+ 2916 2917
* 485 30
+ 2919 2229
+ 2918 2920
+ 2921 14
= 2915 2922
* 475 30
* 495 15
+ 2924 2925
* 485 5
+ 2927 2211
+ 2926 2928
+ 2929 2913
+ 2930 13
* 495 30
* 475 15
+ 2932 2933
* 485 6
+ 2202 2935
+ 2934 2936
+ 2937 2920
+ 2938 13
= 2931 2939
imp 2940 18
imp 2923 2941
imp 2942 18
imp 2943 18
all 2944
imp 2945 18
imp 2946 18
all 2947
imp 2948 18
imp 2949 18
all 2950
imp 2951 18
imp 2952 18
all 2953
imp 2954 18
* 475 259
* 495 262
+ 2956 2957
* 485 271
+ 2257 2959
+ 2958 2960
+ 2961 1618
* 495 259
* 475 262
+ 2963 2964
* 485 264
+ 2966 467
+ 2965 2967
+ 2968 1696
= 2962 2969
* 475 264
* 495 271
+ 2971 2972
* 485 259
+ 2974 2268
+ 2973 2975
+ 2976 2960
+ 2977 1623
* 495 264
* 475 271
+ 2979 2980
* 485 262
+ 2266 2982
+ 2981 2983
+ 2984 2967
+ 2985 1616
= 2978 2986
imp 2987 18
imp 2970 2988
imp 2989 18
+ 2254 2260
* 271 264
+ 2992 499
+ 2991 2993
+ 2994 6
* 262 259
+ 2996 2256
* 271 271
+ 2261 2998
+ 2997 2999
+ 3000 5
= 2995 3001
+ 2269 489
* 264 259
* 271 262
+ 3004 3005
+ 3003 3006
+ 3007 2993
+ 3008 15
+ 2273 476
* 271 259
+ 3011 2272
+ 3010 3012
+ 3013 2999
+ 3014 30
= 3009 3015
imp 3016 18
imp 3002 3017
imp 3018 18
* 5 259
* 6 262
+ 3020 3021
* 15 264
+ 3023 2659
+ 3022 3024
+ 3025 276
* 6 259
* 5 262
+ 3027 3028
* 30 264
+ 3030 2674
+ 3029 3031
+ 3032 273
= 3026 3033
* 5 264
+ 3035 2643
* 30 259
* 15 262
+ 3037 3038
+ 3036 3039
+ 3040 3024
+ 3041 373
* 6 264
+ 3043 2630
* 15 259
* 30 262
+ 3045 3046
+ 3044 3047
+ 3048 3031
+ 3049 278
= 3042 3050
imp 3051 18
imp 3034 3052
imp 3053 18
imp 3054 18
imp 3019 3055
imp 3056 18
imp 3057 18
all 3058
imp 3059 18
imp 3060 18
all 3061
imp 3062 18
imp 3063 18
all 3064
imp 3065 18
imp 3066 18
all 3067
imp 3068 18
* 364 5
* 394 6
+ 3070 3071
* 507 30
* 384 15
+ 3073 3074
+ 3072 3075
+ 3076 13
* 394 5
* 364 6
+ 3078 3079
* 384 30
* 507 15
+ 3081 3082
+ 3080 3083
+ 3084 14
= 3077 3085
* 364 30
* 394 15
+ 3087 3088
* 384 5
* 507 6
+ 3090 3091
+ 3089 3092
+ 3093 3075
+ 3094 13
* 394 30
* 364 15
+ 3096 3097
* 507 5
* 384 6
+ 3099 3100
+ 3098 3101
+ 3102 3083
+ 3103 13
= 3095 3104
imp 3105 18
imp 3086 3106
imp 3107 18
imp 3108 18
all 3109
imp 3110 18
imp 3111 18
all 3112
imp 3113 18
imp 3114 18
all 3115
imp 3116 18
imp 3117 18
all 3118
imp 3119 18
+ 527 513
* 384 246
+ 600 3122
+ 3121 3123
v n51
+ 3124 3125
+ 547 543
+ 515 2492
+ 3127 3128
+ 3129 1621
= 3126 3130
* 394 246
+ 561 3132
+ 564 590
+ 3133 3134
+ 3135 3123
v n49
+ 3136 3137
* 364 246
+ 530 3139
+ 582 529
+ 3140 3141
+ 3142 3128
v n50
+ 3143 3144
= 3138 3145
imp 3146 18
imp 3131 3147
imp 3148 18
+ 574 584
* 246 514
+ 3151 2521
+ 3150 3152
+ 3153 6
+ 603 599
+ 585 2420
+ 3155 3156
+ 3157 5
= 3154 3158
+ 591 2512
* 246 512
+ 594 3161
+ 3160 3162
+ 3163 3152
+ 3164 15
+ 577 2500
* 246 509
+ 3167 576
+ 3166 3168
+ 3169 3156
+ 3170 30
= 3165 3171
imp 3172 18
imp 3159 3173
imp 3174 18
+ 621 638
+ 624 2462
+ 3176 3177
+ 3178 110
+ 613 629
+ 616 2468
+ 3180 3181
+ 3182 108
= 3179 3183
+ 639 2455
+ 642 615
+ 3185 3186
+ 3187 3177
+ 3188 113
+ 630 2450
+ 633 623
+ 3190 3191
+ 3192 3181
+ 3193 114
= 3189 3194
imp 3195 18
imp 3184 3196
imp 3197 18
imp 3198 18
imp 3175 3199
imp 3200 18
imp 3201 18
all 3202
imp 3203 18
imp 3204 18
all 3205
imp 3206 18
imp 3207 18
all 3208
imp 3209 18
imp 3210 18
all 3211
imp 3212 18
+ 1157 1666
v n48
+ 1162 3215
= 3214 3216
+ 1168 1671
+ 1173 1664
= 3218 3219
imp 3220 18
imp 3217 3221
imp 3222 18
+ 287 13
+ 290 13
= 3224 3225
+ 292 13
+ 466 13
= 3227 3228
imp 3229 18
imp 3226 3230
imp 3231 18
imp 3232 18
+ 892 262
+ 900 259
= 3234 3235
+ 904 271
+ 907 264
= 3237 3238
imp 3239 18
imp 3236 3240
imp 3241 18
imp 3242 18
all 3243
imp 3244 18
imp 3245 18
all 3246
imp 3247 18
imp 3248 18
all 3249
imp 3250 18
imp 3251 18
all 3252
imp 3253 18
imp 3254 18
+ 892 512
+ 900 509
= 3256 3257
+ 904 246
+ 907 514
= 3259 3260
imp 3261 18
imp 3258 3262
imp 3263 18
imp 3264 18
all 3265
imp 3266 18
imp 3267 18
all 3268
imp 3269 18
imp 3270 18
all 3271
imp 3272 18
imp 3273 18
all 3274
imp 3275 18
imp 3276 18
* 166 475
* 1 495
+ 3278 3279
* 0 485
+ 3281 2653
+ 3280 3282
+ 3283 1923
+ 3284 13
* 1 475
* 166 495
+ 3286 3287
* 9 485
+ 3289 2668
+ 3288 3290
+ 3291 1930
+ 3292 14
= 3285 3293
* 166 485
+ 3295 2636
* 9 475
* 0 495
+ 3297 3298
+ 3296 3299
+ 3300 3282
+ 3301 1939
+ 3302 13
* 1 485
+ 3304 2623
* 0 475
* 9 495
+ 3306 3307
+ 3305 3308
+ 3309 3290
+ 3310 1947
+ 3311 13
= 3303 3312
imp 3313 18
imp 3294 3314
imp 3315 18
imp 3316 18
all 3317
imp 3318 18
imp 3319 18
all 3320
imp 3321 18
imp 3322 18
all 3323
imp 3324 18
imp 3325 18
all 3326
imp 3327 18
imp 3328 18
all 3329
imp 3330 18
imp 3331 18
all 3332
imp 3333 18
imp 3334 18
all 3335
imp 3336 18
imp 3337 18
all 3338
imp 3339 18
+ 765 774
+ 2335 2368
+ 3341 3342
* 3343 364
+ 2328 2358
+ 3341 3345
* 3346 394
+ 3344 3347
+ 2335 2358
+ 3349 767
+ 3350 3345
* 3351 384
+ 3349 775
+ 3353 3342
* 3354 507
+ 3352 3355
+ 3348 3356
* 1479 166
* 1481 1
+ 3358 3359
* 1485 9
* 1488 0
+ 3361 3362
+ 3360 3363
+ 3357 3364
* 32 475
+ 3366 2286
* 35 257
+ 2287 3368
+ 3367 3369
* 259 3370
* 32 495
+ 2300 3372
* 35 485
* 13 257
+ 3374 3375
+ 3373 3376
* 262 3377
+ 3371 3378
* 32 485
+ 3380 3375
* 35 475
+ 3382 2286
+ 3381 3383
+ 3384 3369
* 271 3385
* 32 257
+ 2287 3387
* 35 495
+ 2300 3389
+ 3388 3390
+ 3391 3376
* 264 3392
+ 3386 3393
+ 3379 3394
+ 3365 3395
* 3346 364
* 3343 394
+ 3397 3398
* 3354 384
* 3351 507
+ 3400 3401
+ 3399 3402
* 1481 166
* 1479 1
+ 3404 3405
* 1488 9
* 1485 0
+ 3407 3408
+ 3406 3409
+ 3403 3410
* 262 3370
* 259 3377
+ 3412 3413
* 264 3385
* 271 3392
+ 3415 3416
+ 3414 3417
+ 3411 3418
= 3396 3419
* 3343 384
* 3346 507
+ 3421 3422
* 3354 364
* 3351 394
+ 3424 3425
+ 3423 3426
+ 3427 3356
* 1479 9
* 1481 0
+ 3429 3430
* 1488 166
* 1485 1
+ 3432 3433
+ 3431 3434
+ 3435 3363
+ 3428 3436
* 259 3385
* 262 3392
+ 3438 3439
* 264 3370
* 271 3377
+ 3441 3442
+ 3440 3443
+ 3444 3394
+ 3437 3445
* 3346 384
* 3343 507
+ 3447 3448
* 3351 364
* 3354 394
+ 3450 3451
+ 3449 3452
+ 3453 3402
* 1481 9
* 1479 0
+ 3455 3456
* 1485 166
* 1488 1
+ 3458 3459
+ 3457 3460
+ 3461 3409
+ 3454 3462
* 262 3385
* 259 3392
+ 3464 3465
* 271 3370
* 264 3377
+ 3467 3468
+ 3466 3469
+ 3470 3417
+ 3463 3471
= 3446 3472
imp 3473 18
imp 3420 3474
imp 3475 18
imp 3476 18
imp 3340 3477
imp 3478 18
imp 3479 18
imp 3277 3480
imp 3481 18
imp 3482 18
imp 3255 3483
imp 3484 18
imp 3485 18
imp 3233 3486
imp 3487 18
imp 3488 18
imp 3223 3489
imp 3490 18
imp 3491 18
imp 1190 3492
imp 3493 18
imp 3494 18
imp 3213 3495
imp 3496 18
imp 3497 18
imp 3149 3498
imp 3499 18
imp 3500 18
imp 3120 3501
imp 3502 18
imp 3503 18
imp 3069 3504
imp 3505 18
imp 3506 18
imp 2990 3507
imp 3508 18
imp 3509 18
imp 2955 3510
imp 3511 18
imp 3512 18
imp 2908 3513
imp 3514 18
imp 3515 18
all 3516
imp 3517 18
imp 3518 18
all 3519
imp 3520 18
imp 3521 18
all 3522
imp 3523 18
imp 3524 18
all 3525
imp 3526 18
imp 3527 18
all 3528
imp 3529 18
imp 3530 18
all 3531
imp 3532 18
imp 3533 18
all 3534
imp 3535 18
imp 3536 18
all 3537
imp 3538 18
imp 3539 18
all 3540
imp 3541 18
imp 3542 18
all 3543
imp 3544 18
imp 3545 18
all 3546
imp 3547 18
imp 3548 18
all 3549
imp 3550 18
imp 3551 18
all 3552
imp 3553 18
imp 3554 18
all 3555
imp 3556 18
imp 3557 18
all 3558
imp 3559 18
imp 3560 18
all 3561
imp 3562 18
imp 3563 18
all 3564
imp 3565 18
imp 3566 18
all 3567
imp 3568 18
imp 3569 18
all 3570
imp 3571 18
imp 3572 18
all 3573
imp 3574 18
imp 3575 18
all 3576
imp 3577 18
imp 3578 18
all 3579
imp 3580 18
imp 3581 18
all 3582
imp 3583 18
imp 3584 18
all 3585
imp 3586 18
imp 3587 18
all 3588
imp 3589 18
imp 3590 18
all 3591
imp 3592 18
imp 3593 18
all 3594
imp 3595 18
imp 3596 18
all 3597
imp 3598 18
imp 3599 18
all 3600
imp 3601 18
imp 3602 18
all 3603
imp 3604 18
imp 3605 18
all 3606
imp 3607 18
imp 3608 18
all 3609
imp 3610 18
imp 3611 18
all 3612
imp 3613 18
imp 3614 18
all 3615
imp 3616 18
imp 3617 18
all 3618
imp 3619 18
imp 3620 18
all 3621
imp 3622 18
* 373 373
+ 3624 1883
* 373 384
+ 1891 3626
+ 3625 3627
+ 1884 1893
+ 3628 3629
+ 3630 13
* 364 373
* 373 364
+ 3632 3633
* 373 394
+ 3635 1898
+ 3634 3636
+ 1909 1906
+ 3637 3638
+ 3639 15
= 3631 3640
= 44 495
imp 3642 18
all 3643
imp 3644 18
+ 892 475
+ 900 466
= 3646 3647
+ 904 485
+ 907 495
= 3649 3650
imp 3651 18
imp 3648 3652
imp 3653 18
imp 3654 18
all 3655
imp 3656 18
imp 3657 18
all 3658
imp 3659 18
imp 3660 18
all 3661
imp 3662 18
imp 3663 18
all 3664
imp 3665 18
imp 3666 18
+ 892 259
+ 900 257
= 3668 3669
+ 904 264
+ 907 262
= 3671 3672
imp 3673 18
imp 3670 3674
imp 3675 18
imp 3676 18
all 3677
imp 3678 18
imp 3679 18
all 3680
imp 3681 18
imp 3682 18
all 3683
imp 3684 18
imp 3685 18
all 3686
imp 3687 18
imp 3688 18
+ 892 273
+ 900 271
= 3690 3691
+ 904 278
+ 907 276
= 3693 3694
imp 3695 18
imp 3692 3696
imp 3697 18
imp 3698 18
all 3699
imp 3700 18
imp 3701 18
all 3702
imp 3703 18
imp 3704 18
all 3705
imp 3706 18
imp 3707 18
all 3708
imp 3709 18
* 166 285
* 1 287
+ 3711 3712
* 0 290
* 9 292
+ 3714 3715
+ 3713 3716
* 6 475
+ 1399 3718
* 15 495
* 30 485
+ 3720 3721
+ 3719 3722
+ 3717 3723
+ 3724 13
* 1 285
* 166 287
+ 3726 3727
* 9 290
* 0 292
+ 3729 3730
+ 3728 3731
* 5 475
+ 1390 3733
* 30 495
* 15 485
+ 3735 3736
+ 3734 3737
+ 3732 3738
+ 3739 14
= 3725 3740
* 166 290
* 1 292
+ 3742 3743
* 9 285
* 0 287
+ 3745 3746
+ 3744 3747
+ 3748 3716
* 5 495
* 6 485
+ 3750 3751
* 15 475
+ 1376 3753
+ 3752 3754
+ 3755 3722
+ 3749 3756
+ 3757 13
* 1 290
* 166 292
+ 3759 3760
* 0 285
* 9 287
+ 3762 3763
+ 3761 3764
+ 3765 3731
* 6 495
* 5 485
+ 3767 3768
* 30 475
+ 1384 3770
+ 3769 3771
+ 3772 3737
+ 3766 3773
+ 3774 13
= 3758 3775
imp 3776 18
imp 3741 3777
imp 3778 18
imp 3779 18
all 3780
imp 3781 18
imp 3782 18
all 3783
imp 3784 18
imp 3785 18
all 3786
imp 3787 18
imp 3788 18
all 3789
imp 3790 18
imp 3791 18
all 3792
imp 3793 18
imp 3794 18
all 3795
imp 3796 18
imp 3797 18
all 3798
imp 3799 18
imp 3800 18
all 3801
imp 3802 18
* 373 5
+ 3804 3079
+ 3081 3088
+ 3805 3806
+ 3807 13
* 373 6
+ 3070 3809
+ 3096 3074
+ 3810 3811
+ 3812 14
= 3808 3813
* 373 30
+ 3815 3097
+ 3078 3100
+ 3816 3817
+ 3818 3806
+ 3819 13
* 373 15
+ 3087 3821
+ 3090 3071
+ 3822 3823
+ 3824 3811
+ 3825 13
= 3820 3826
imp 3827 18
imp 3814 3828
imp 3829 18
imp 3830 18
all 3831
imp 3832 18
imp 3833 18
all 3834
imp 3835 18
imp 3836 18
all 3837
imp 3838 18
imp 3839 18
all 3840
imp 3841 18
* 475 475
+ 1345 3843
* 485 495
* 495 485
+ 3845 3846
+ 3844 3847
+ 3848 6
* 475 466
* 466 475
+ 3850 3851
* 495 495
* 485 485
+ 3853 3854
+ 3852 3855
+ 3856 5
= 3849 3857
* 466 495
* 475 485
+ 3859 3860
* 495 466
* 485 475
+ 3862 3863
+ 3861 3864
+ 3865 3847
+ 3866 15
* 475 495
* 466 485
+ 3868 3869
* 485 466
* 495 475
+ 3871 3872
+ 3870 3873
+ 3874 3855
+ 3875 30
= 3867 3876
imp 3877 18
imp 3858 3878
imp 3879 18
+ 3723 509
+ 3738 507
= 3881 3882
+ 3756 514
+ 3773 512
= 3884 3885
imp 3886 18
imp 3883 3887
imp 3888 18
imp 3889 18
imp 3880 3890
imp 3891 18
imp 3892 18
all 3893
imp 3894 18
imp 3895 18
all 3896
imp 3897 18
imp 3898 18
all 3899
imp 3900 18
imp 3901 18
all 3902
imp 3903 18
+ 2255 2274
+ 3905 6
+ 2267 2262
+ 3907 5
= 3906 3908
* 262 257
+ 3910 3004
+ 2270 3911
+ 3912 2274
+ 3913 15
* 264 257
+ 3915 2996
+ 2258 3916
+ 3917 2262
+ 3918 30
= 3914 3919
imp 3920 18
imp 3909 3921
imp 3922 18
* 5 257
+ 3924 3027
+ 3038 3030
+ 3925 3926
+ 3927 108
* 6 257
+ 3929 3020
+ 3046 3023
+ 3930 3931
+ 3932 246
= 3928 3933
+ 3028 3043
* 30 257
+ 3936 3045
+ 3935 3937
+ 3938 3926
+ 3939 114
+ 3021 3035
* 15 257
+ 3942 3037
+ 3941 3943
+ 3944 3931
+ 3945 110
= 3940 3946
imp 3947 18
imp 3934 3948
imp 3949 18
imp 3950 18
imp 3923 3951
imp 3952 18
imp 3953 18
all 3954
imp 3955 18
imp 3956 18
all 3957
imp 3958 18
imp 3959 18
all 3960
imp 3961 18
imp 3962 18
all 3963
imp 3964 18
* 273 273
+ 2998 3966
* 278 276
* 276 278
+ 3968 3969
+ 3967 3970
+ 3971 6
* 273 271
* 271 273
+ 3973 3974
* 276 276
* 278 278
+ 3976 3977
+ 3975 3978
+ 3979 5
= 3972 3980
* 271 276
* 273 278
+ 3982 3983
* 276 271
* 278 273
+ 3985 3986
+ 3984 3987
+ 3988 3970
+ 3989 15
* 273 276
* 271 278
+ 3991 3992
* 278 271
* 276 273
+ 3994 3995
+ 3993 3996
+ 3997 3978
+ 3998 30
= 3990 3999
imp 4000 18
imp 3981 4001
imp 4002 18
+ 2633 166
+ 2646 113
= 4004 4005
+ 2662 9
+ 2677 1
= 4007 4008
imp 4009 18
imp 4006 4010
imp 4011 18
imp 4012 18
imp 4003 4013
imp 4014 18
imp 4015 18
all 4016
imp 4017 18
imp 4018 18
all 4019
imp 4020 18
imp 4021 18
all 4022
imp 4023 18
imp 4024 18
all 4025
imp 4026 18
+ 246 113
* 509 0
+ 4029 3099
+ 1058 1068
+ 4030 4031
+ 4028 4032
+ 108 166
* 507 0
+ 4035 1057
+ 1087 1083
+ 4036 4037
+ 4034 4038
= 4033 4039
+ 110 1
+ 1066 3073
* 514 0
+ 4043 1065
+ 4042 4044
+ 4045 4031
+ 4041 4046
+ 114 9
+ 3091 1074
* 512 0
+ 4050 1077
+ 4049 4051
+ 4052 4037
+ 4048 4053
= 4047 4054
imp 4055 18
imp 4040 4056
imp 4057 18
imp 4058 18
imp 4027 4059
imp 4060 18
imp 4061 18
imp 3965 4062
imp 4063 18
imp 4064 18
imp 3904 4065
imp 4066 18
imp 4067 18
imp 3842 4068
imp 4069 18
imp 4070 18
imp 3803 4071
imp 4072 18
imp 4073 18
imp 3710 4074
imp 4075 18
imp 4076 18
imp 3689 4077
imp 4078 18
imp 4079 18
imp 3667 4080
imp 4081 18
imp 4082 18
imp 2835 4083
imp 4084 18
imp 4085 18
imp 3645 4086
imp 4087 18
imp 4088 18
imp 3641 4089
imp 4090 18
imp 4091 18
all 4092
imp 4093 18
imp 4094 18
all 4095
imp 4096 18
imp 4097 18
all 4098
imp 4099 18
imp 4100 18
all 4101
imp 4102 18
imp 4103 18
all 4104
imp 4105 18
imp 4106 18
all 4107
imp 4108 18
imp 4109 18
all 4110
imp 4111 18
imp 4112 18
all 4113
imp 4114 18
imp 4115 18
all 4116
imp 4117 18
imp 4118 18
all 4119
imp 4120 18
imp 4121 18
all 4122
imp 4123 18
imp 4124 18
all 4125
imp 4126 18
imp 4127 18
all 4128
imp 4129 18
imp 4130 18
all 4131
imp 4132 18
imp 4133 18
all 4134
imp 4135 18
imp 4136 18
all 4137
imp 4138 18
imp 4139 18
all 4140
imp 4141 18
imp 4142 18
all 4143
imp 4144 18
imp 4145 18
all 4146
imp 4147 18
imp 4148 18
all 4149
imp 4150 18
imp 4151 18
all 4152
imp 4153 18
imp 4154 18
all 4155
imp 4156 18
imp 4157 18
all 4158
imp 4159 18
imp 4160 18
all 4161
imp 4162 18
imp 4163 18
all 4164
imp 4165 18
imp 4166 18
all 4167
imp 4168 18
imp 4169 18
all 4170
imp 4171 18
imp 4172 18
all 4173
imp 4174 18
imp 4175 18
all 4176
imp 4177 18
imp 3623 4178
imp 2884 4179
imp 2277 4180
imp 2252 4181
imp 270 4182
all 4183
all 4184
all 4185
all 4186
all 4187
all 4188
all 4189
all 4190
all 4191
all 4192
all 4193
all 4194
all 4195
all 4196
all 4197
all 4198
all 4199
all 4200
all 4201
all 4202
all 4203
all 4204
all 4205
all 4206
all 4207
all 4208
all 4209
all 4210
all 4211
all 4212
all 4213
all 4214
all 4215
all 4216
all 4217
all 4218
all 4219
imp 2201 4220
imp 879 4221"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n4
v n6
* 1 1
* 2 1
= 0 3
v n3
v n2
* 5 6
* 0 7
v n5
* 9 9
* 10 9
= 8 11
z
s 13
v n0
+ 14 15
= 16 0
bot
imp 17 18
all 19
imp 20 18
= 16 5
imp 22 18
all 23
imp 24 18
= 16 1
imp 26 18
all 27
imp 28 18
v n1
s 14
s 31
s 32
s 33
s 34
s 35
s 36
s 37
* 38 9
= 30 39
* 32 1
= 15 41
s 30
+ 43 15
= 44 6
imp 45 18
all 46
imp 47 18
imp 42 48
imp 40 49
imp 29 50
imp 25 51
imp 21 52
imp 12 53
imp 4 54
all 55
all 56
all 57
all 58
all 59
all 60
all 61
* 0 0
* 5 5
+ 63 64
* 0 30
+ 7 66
+ 65 67
* 6 6
* 30 30
+ 69 70
+ 68 71
+ 72 13
* 5 0
* 0 5
+ 74 75
* 0 6
* 5 30
+ 77 78
+ 76 79
* 30 6
* 6 30
+ 81 82
+ 80 83
+ 84 15
= 73 85
+ 0 13
+ 5 13
= 87 88
+ 6 13
+ 30 13
= 90 91
imp 92 18
imp 89 93
imp 94 18
imp 95 18
= 16 30
imp 97 18
all 98
imp 99 18
imp 96 100
imp 86 101
all 102
all 103
all 104
all 105
all 106
v n11
* 108 108
v n10
* 110 110
+ 109 111
v n8
v n9
* 113 114
* 114 113
+ 115 116
+ 112 117
+ 118 6
* 110 108
* 108 110
+ 120 121
* 114 114
* 113 113
+ 123 124
+ 122 125
+ 126 5
= 119 127
* 108 114
* 110 113
+ 129 130
* 114 108
* 113 110
+ 132 133
+ 131 134
+ 135 117
+ 136 15
* 110 114
* 108 113
+ 138 139
* 113 108
* 114 110
+ 141 142
+ 140 143
+ 144 125
+ 145 30
= 137 146
imp 147 18
imp 128 148
imp 149 18
* 5 108
* 6 110
+ 151 152
* 15 114
* 30 113
+ 154 155
+ 153 156
+ 157 1
* 6 108
* 5 110
+ 159 160
* 30 114
* 15 113
+ 162 163
+ 161 164
v n7
+ 165 166
= 158 167
* 5 114
* 6 113
+ 169 170
* 30 108
* 15 110
+ 172 173
+ 171 174
+ 175 156
+ 176 0
* 6 114
* 5 113
+ 178 179
* 15 108
* 30 110
+ 181 182
+ 180 183
+ 184 164
+ 185 9
= 177 186
imp 187 18
imp 168 188
imp 189 18
imp 190 18
imp 150 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
+ 166 13
+ 1 13
= 206 207
+ 9 13
= 209 87
imp 210 18
imp 208 211
imp 212 18
imp 213 18
= 88 90
+ 15 13
= 91 216
imp 217 18
imp 215 218
imp 219 18
imp 220 18
imp 214 221
imp 205 222
all 223
all 224
all 225
all 226
all 227
all 228
all 229
all 230
v n40
+ 232 13
v n39
+ 234 13
= 233 235
v n38
+ 237 13
v n37
+ 239 13
= 238 240
imp 241 18
imp 236 242
imp 243 18
imp 244 18
v n12
+ 246 13
+ 108 13
= 247 248
+ 110 13
+ 114 13
= 250 251
imp 252 18
imp 249 253
imp 254 18
imp 255 18
v n28
+ 257 13
v n27
+ 259 13
= 258 260
v n26
+ 262 13
v n25
+ 264 13
= 263 265
imp 266 18
imp 261 267
imp 268 18
imp 269 18
v n24
+ 271 13
v n23
+ 273 13
= 272 274
v n22
+ 276 13
v n21
+ 278 13
= 277 279
imp 280 18
imp 275 281
imp 282 18
imp 283 18
v n36
* 13 285
v n35
* 13 287
+ 286 288
v n34
* 32 290
v n33
* 13 292
+ 291 293
+ 289 294
+ 295 234
* 13 290
* 32 292
+ 297 298
+ 289 299
+ 300 232
= 296 301
+ 297 293
* 32 287
+ 286 304
+ 303 305
+ 306 294
+ 307 239
* 32 285
+ 309 288
+ 303 310
+ 311 299
+ 312 237
= 308 313
imp 314 18
imp 302 315
imp 316 18
* 232 232
* 234 234
+ 318 319
* 239 237
* 237 239
+ 321 322
+ 320 323
+ 324 6
* 234 232
* 232 234
+ 326 327
* 237 237
* 239 239
+ 329 330
+ 328 331
+ 332 5
= 325 333
* 232 237
* 234 239
+ 335 336
* 237 232
* 239 234
+ 338 339
+ 337 340
+ 341 323
+ 342 15
* 234 237
* 232 239
+ 344 345
* 239 232
* 237 234
+ 347 348
+ 346 349
+ 350 331
+ 351 30
= 343 352
imp 353 18
imp 334 354
imp 355 18
* 5 232
* 6 234
+ 357 358
* 15 237
* 30 239
+ 360 361
+ 359 362
v n19
+ 363 364
* 6 232
* 5 234
+ 366 367
* 30 237
* 15 239
+ 369 370
+ 368 371
v n20
+ 372 373
= 365 374
* 5 237
* 6 239
+ 376 377
* 30 232
* 15 234
+ 379 380
+ 378 381
+ 382 362
v n17
+ 383 384
* 6 237
* 5 239
+ 386 387
* 15 232
* 30 234
+ 389 390
+ 388 391
+ 392 371
v n18
+ 393 394
= 385 395
imp 396 18
imp 375 397
imp 398 18
imp 399 18
imp 356 400
imp 401 18
imp 402 18
all 403
imp 404 18
imp 405 18
all 406
imp 407 18
imp 408 18
all 409
imp 410 18
imp 411 18
all 412
imp 413 18
* 271 5
* 273 6
+ 415 416
* 278 30
* 276 15
+ 418 419
+ 417 420
+ 421 13
* 273 5
* 271 6
+ 423 424
* 276 30
* 278 15
+ 426 427
+ 425 428
+ 429 14
= 422 430
* 271 30
* 273 15
+ 432 433
* 276 5
* 278 6
+ 435 436
+ 434 437
+ 438 420
+ 439 13
* 273 30
* 271 15
+ 441 442
* 278 5
* 276 6
+ 444 445
+ 443 446
+ 447 428
+ 448 13
= 440 449
imp 450 18
imp 431 451
imp 452 18
imp 453 18
all 454
imp 455 18
imp 456 18
all 457
imp 458 18
imp 459 18
all 460
imp 461 18
imp 462 18
all 463
imp 464 18
v n32
* 257 271
* 259 273
+ 467 468
* 264 276
* 262 278
+ 470 471
+ 469 472
* 466 473
v n31
* 259 271
* 257 273
+ 476 477
* 262 276
* 264 278
+ 479 480
+ 478 481
* 475 482
+ 474 483
v n29
* 257 276
* 259 278
+ 486 487
* 262 271
* 264 273
+ 489 490
+ 488 491
+ 492 472
* 485 493
v n30
* 259 276
* 257 278
+ 496 497
* 264 271
* 262 273
+ 499 500
+ 498 501
+ 502 481
* 495 503
+ 494 504
+ 484 505
v n16
* 364 507
v n15
* 373 509
+ 508 510
v n14
* 394 512
v n13
* 384 514
+ 513 515
+ 511 516
+ 506 517
* 475 473
* 466 482
+ 519 520
* 495 493
* 485 503
+ 522 523
+ 521 524
* 373 507
* 364 509
+ 526 527
* 384 512
* 394 514
+ 529 530
+ 528 531
+ 525 532
= 518 533
* 466 493
* 475 503
+ 535 536
* 495 473
* 485 482
+ 538 539
+ 537 540
+ 541 505
* 364 512
* 373 514
+ 543 544
* 384 507
* 394 509
+ 546 547
+ 545 548
+ 549 516
+ 542 550
* 475 493
* 466 503
+ 552 553
* 485 473
* 495 482
+ 555 556
+ 554 557
+ 558 524
* 373 512
* 364 514
+ 560 561
* 394 507
* 384 509
+ 563 564
+ 562 565
+ 566 531
+ 559 567
= 551 568
imp 569 18
imp 534 570
imp 571 18
* 507 507
* 509 509
+ 573 574
* 514 512
* 512 514
+ 576 577
+ 575 578
+ 579 6
* 509 507
* 507 509
+ 581 582
* 512 512
* 514 514
+ 584 585
+ 583 586
+ 587 5
= 580 588
* 507 512
* 509 514
+ 590 591
* 512 507
* 514 509
+ 593 594
+ 592 595
+ 596 578
+ 597 15
* 509 512
* 507 514
+ 599 600
* 514 507
* 512 509
+ 602 603
+ 601 604
+ 605 586
+ 606 30
= 598 607
imp 608 18
imp 589 609
imp 610 18
* 5 507
* 6 509
+ 612 613
* 15 512
* 30 514
+ 615 616
+ 614 617
+ 618 108
* 6 507
* 5 509
+ 620 621
* 30 512
* 15 514
+ 623 624
+ 622 625
+ 626 246
= 619 627
* 5 512
* 6 514
+ 629 630
* 30 507
* 15 509
+ 632 633
+ 631 634
+ 635 617
+ 636 114
* 6 512
* 5 514
+ 638 639
* 15 507
* 30 509
+ 641 642
+ 640 643
+ 644 625
+ 645 110
= 637 646
imp 647 18
imp 628 648
imp 649 18
imp 650 18
imp 611 651
imp 652 18
imp 653 18
all 654
imp 655 18
imp 656 18
all 657
imp 658 18
imp 659 18
all 660
imp 661 18
imp 662 18
all 663
imp 664 18
* 113 5
* 166 6
+ 666 667
* 9 30
* 1 15
+ 669 670
+ 668 671
+ 672 13
* 166 5
* 113 6
+ 674 675
* 1 30
* 9 15
+ 677 678
+ 676 679
+ 680 14
= 673 681
* 113 30
* 166 15
+ 683 684
* 1 5
* 9 6
+ 686 687
+ 685 688
+ 689 671
+ 690 13
* 166 30
* 113 15
+ 692 693
* 9 5
* 1 6
+ 695 696
+ 694 697
+ 698 679
+ 699 13
= 691 700
imp 701 18
imp 682 702
imp 703 18
imp 704 18
all 705
imp 706 18
imp 707 18
all 708
imp 709 18
imp 710 18
all 711
imp 712 18
imp 713 18
all 714
imp 715 18
* 113 0
+ 717 674
+ 687 677
+ 718 719
+ 720 475
* 166 0
+ 722 666
+ 696 669
+ 723 724
+ 725 466
= 721 726
+ 675 692
* 1 0
+ 729 695
+ 728 730
+ 731 719
+ 732 485
+ 667 683
* 9 0
+ 735 686
+ 734 736
+ 737 724
+ 738 495
= 733 739
imp 740 18
imp 727 741
imp 742 18
imp 743 18
imp 716 744
imp 745 18
imp 746 18
imp 665 747
imp 748 18
+ 320 346
+ 750 331
+ 751 13
+ 328 337
+ 753 323
+ 754 15
= 752 755
= 75 13
= 82 13
imp 758 18
imp 757 759
imp 760 18
* 13 384
* 14 507
+ 762 763
* 13 509
* 14 512
+ 765 766
+ 764 767
+ 768 5
* 14 384
* 13 507
+ 770 771
* 14 509
* 13 512
+ 773 774
+ 772 775
+ 776 0
= 769 777
+ 767 772
+ 779 767
+ 780 30
+ 775 764
+ 782 775
+ 783 6
= 781 784
imp 785 18
imp 778 786
imp 787 18
= 44 1
imp 789 18
all 790
imp 791 18
imp 96 18
imp 792 793
imp 794 18
imp 795 18
imp 86 796
imp 797 18
imp 798 18
imp 788 799
imp 800 18
imp 801 18
imp 761 802
imp 803 18
imp 804 18
all 805
imp 806 18
imp 807 18
all 808
imp 809 18
imp 810 18
all 811
imp 812 18
imp 813 18
all 814
imp 815 18
imp 816 18
all 817
imp 818 18
imp 756 819
imp 749 820
imp 572 821
imp 465 822
imp 414 823
imp 317 824
imp 284 825
imp 270 826
imp 256 827
imp 245 828
all 829
all 830
all 831
all 832
all 833
all 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
all 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
all 869
imp 870 18
imp 231 871
imp 872 18
imp 873 18
imp 107 874
imp 875 18
imp 876 18
imp 62 877
imp 878 18
imp 879 870
= 260 263
= 265 272
imp 882 18
imp 881 883
imp 884 18
imp 885 18
* 13 5
* 14 6
+ 887 888
* 13 30
* 14 15
+ 890 891
+ 889 892
+ 893 495
* 14 5
* 13 6
+ 895 896
* 14 30
* 13 15
+ 898 899
+ 897 900
+ 901 475
= 894 902
+ 892 897
+ 904 892
+ 905 257
+ 900 889
+ 907 900
+ 908 485
= 906 909
imp 910 18
imp 903 911
imp 912 18
imp 913 18
all 914
imp 915 18
imp 916 18
all 917
imp 918 18
imp 919 18
all 920
imp 921 18
imp 922 18
all 923
imp 924 18
+ 893 237
+ 901 234
= 926 927
+ 905 285
+ 908 239
= 929 930
imp 931 18
imp 928 932
imp 933 18
imp 934 18
all 935
imp 936 18
imp 937 18
all 938
imp 939 18
imp 940 18
all 941
imp 942 18
imp 943 18
all 944
imp 945 18
imp 946 18
+ 893 290
+ 901 287
= 948 949
+ 905 466
+ 908 292
= 951 952
imp 953 18
imp 950 954
imp 955 18
imp 956 18
all 957
imp 958 18
imp 959 18
all 960
imp 961 18
imp 962 18
all 963
imp 964 18
imp 965 18
all 966
imp 967 18
imp 968 18
v n43
* 166 970
v n42
* 1 972
+ 971 973
v n41
* 0 975
* 9 232
+ 976 977
+ 974 978
+ 367 386
* 30 285
+ 370 981
+ 980 982
+ 979 983
+ 984 13
* 1 970
* 166 972
+ 986 987
* 9 975
* 0 232
+ 989 990
+ 988 991
+ 358 376
* 15 285
+ 361 994
+ 993 995
+ 992 996
+ 997 14
= 985 998
* 166 975
* 1 232
+ 1000 1001
* 9 970
* 0 972
+ 1003 1004
+ 1002 1005
+ 1006 978
* 6 285
+ 387 1008
+ 390 360
+ 1009 1010
+ 1011 982
+ 1007 1012
+ 1013 13
* 1 975
* 166 232
+ 1015 1016
* 0 970
* 9 972
+ 1018 1019
+ 1017 1020
+ 1021 991
* 5 285
+ 377 1023
+ 380 369
+ 1024 1025
+ 1026 995
+ 1022 1027
+ 1028 13
= 1014 1029
imp 1030 18
imp 999 1031
imp 1032 18
imp 1033 18
all 1034
imp 1035 18
imp 1036 18
all 1037
imp 1038 18
imp 1039 18
all 1040
imp 1041 18
imp 1042 18
all 1043
imp 1044 18
imp 1045 18
all 1046
imp 1047 18
imp 1048 18
all 1049
imp 1050 18
imp 1051 18
all 1052
imp 1053 18
imp 1054 18
all 1055
imp 1056 18
* 509 5
* 512 6
+ 1058 1059
* 246 30
* 514 15
+ 1061 1062
+ 1060 1063
+ 1064 13
* 512 5
* 509 6
+ 1066 1067
* 514 30
* 246 15
+ 1069 1070
+ 1068 1071
+ 1072 14
= 1065 1073
* 509 30
* 512 15
+ 1075 1076
* 514 5
* 246 6
+ 1078 1079
+ 1077 1080
+ 1081 1063
+ 1082 13
* 512 30
* 509 15
+ 1084 1085
* 246 5
* 514 6
+ 1087 1088
+ 1086 1089
+ 1090 1071
+ 1091 13
= 1083 1092
imp 1093 18
imp 1074 1094
imp 1095 18
imp 1096 18
all 1097
imp 1098 18
imp 1099 18
all 1100
imp 1101 18
imp 1102 18
all 1103
imp 1104 18
imp 1105 18
all 1106
imp 1107 18
* 108 5
* 110 6
+ 1109 1110
* 114 15
+ 683 1112
+ 1111 1113
+ 1114 13
* 110 5
* 108 6
+ 1116 1117
* 114 30
+ 1119 693
+ 1118 1120
+ 1121 14
= 1115 1122
* 108 30
* 110 15
+ 1124 1125
* 114 5
+ 1127 675
+ 1126 1128
+ 1129 1113
+ 1130 13
* 110 30
* 108 15
+ 1132 1133
* 114 6
+ 666 1135
+ 1134 1136
+ 1137 1120
+ 1138 13
= 1131 1139
imp 1140 18
imp 1123 1141
imp 1142 18
imp 1143 18
all 1144
imp 1145 18
imp 1146 18
all 1147
imp 1148 18
imp 1149 18
all 1150
imp 1151 18
imp 1152 18
all 1153
imp 1154 18
+ 674 696
+ 66 678
+ 1156 1157
+ 1158 13
+ 686 667
* 0 15
+ 669 1161
+ 1160 1162
+ 1163 14
= 1159 1164
+ 692 670
+ 695 77
+ 1166 1167
+ 1168 1157
+ 1169 13
+ 677 684
+ 75 687
+ 1171 1172
+ 1173 1162
+ 1174 13
= 1170 1175
imp 1176 18
imp 1165 1177
imp 1178 18
imp 1179 18
all 1180
imp 1181 18
imp 1182 18
all 1183
imp 1184 18
imp 1185 18
all 1186
imp 1187 18
imp 1188 18
all 1189
imp 1190 18
* 970 970
* 972 972
+ 1192 1193
* 232 975
* 975 232
+ 1195 1196
+ 1194 1197
+ 1198 6
* 972 970
* 970 972
+ 1200 1201
* 975 975
+ 1203 318
+ 1202 1204
+ 1205 5
= 1199 1206
* 970 975
* 972 232
+ 1208 1209
* 975 970
* 232 972
+ 1211 1212
+ 1210 1213
+ 1214 1197
+ 1215 15
* 972 975
* 970 232
+ 1217 1218
* 232 970
* 975 972
+ 1220 1221
+ 1219 1222
+ 1223 1204
+ 1224 30
= 1216 1225
imp 1226 18
imp 1207 1227
imp 1228 18
* 5 970
* 6 972
+ 1230 1231
* 15 975
+ 1233 379
+ 1232 1234
+ 1235 262
* 6 970
* 5 972
+ 1237 1238
* 30 975
+ 1240 389
+ 1239 1241
+ 1242 259
= 1236 1243
* 5 975
+ 1245 366
* 30 970
* 15 972
+ 1247 1248
+ 1246 1249
+ 1250 1234
+ 1251 271
* 6 975
+ 1253 357
* 15 970
* 30 972
+ 1255 1256
+ 1254 1257
+ 1258 1241
+ 1259 264
= 1252 1260
imp 1261 18
imp 1244 1262
imp 1263 18
imp 1264 18
imp 1229 1265
imp 1266 18
imp 1267 18
all 1268
imp 1269 18
imp 1270 18
all 1271
imp 1272 18
imp 1273 18
all 1274
imp 1275 18
imp 1276 18
all 1277
imp 1278 18
+ 319 329
* 285 239
* 239 285
+ 1281 1282
+ 1280 1283
+ 1284 6
+ 348 344
* 285 285
+ 330 1287
+ 1286 1288
+ 1289 5
= 1285 1290
* 237 285
+ 336 1292
* 285 237
+ 339 1294
+ 1293 1295
+ 1296 1283
+ 1297 15
* 234 285
+ 322 1299
* 285 234
+ 1301 321
+ 1300 1302
+ 1303 1288
+ 1304 30
= 1298 1305
imp 1306 18
imp 1291 1307
imp 1308 18
+ 983 276
+ 996 273
= 1310 1311
+ 1012 373
+ 1027 278
= 1313 1314
imp 1315 18
imp 1312 1316
imp 1317 18
imp 1318 18
imp 1309 1319
imp 1320 18
imp 1321 18
all 1322
imp 1323 18
imp 1324 18
all 1325
imp 1326 18
imp 1327 18
all 1328
imp 1329 18
imp 1330 18
all 1331
imp 1332 18
* 287 287
* 290 290
+ 1334 1335
* 466 292
* 292 466
+ 1337 1338
+ 1336 1339
+ 1340 6
* 290 287
* 287 290
+ 1342 1343
* 292 292
* 466 466
+ 1345 1346
+ 1344 1347
+ 1348 5
= 1341 1349
* 287 292
* 290 466
+ 1351 1352
* 292 287
* 466 290
+ 1354 1355
+ 1353 1356
+ 1357 1339
+ 1358 15
* 290 292
* 287 466
+ 1360 1361
* 466 287
* 292 290
+ 1363 1364
+ 1362 1365
+ 1366 1347
+ 1367 30
= 1359 1368
imp 1369 18
imp 1350 1370
imp 1371 18
* 5 287
* 6 290
+ 1373 1374
* 15 292
* 30 466
+ 1376 1377
+ 1375 1378
+ 1379 394
* 6 287
* 5 290
+ 1381 1382
* 30 292
* 15 466
+ 1384 1385
+ 1383 1386
+ 1387 364
= 1380 1388
* 5 292
* 6 466
+ 1390 1391
* 30 287
* 15 290
+ 1393 1394
+ 1392 1395
+ 1396 1378
+ 1397 507
* 6 292
* 5 466
+ 1399 1400
* 15 287
* 30 290
+ 1402 1403
+ 1401 1404
+ 1405 1386
+ 1406 384
= 1398 1407
imp 1408 18
imp 1389 1409
imp 1410 18
imp 1411 18
imp 1372 1412
imp 1413 18
imp 1414 18
all 1415
imp 1416 18
imp 1417 18
all 1418
imp 1419 18
imp 1420 18
all 1421
imp 1422 18
imp 1423 18
all 1424
imp 1425 18
* 13 234
* 14 237
+ 1427 1428
* 13 239
* 14 285
+ 1430 1431
+ 1429 1432
+ 1433 262
* 14 234
* 13 237
+ 1435 1436
* 14 239
+ 1438 286
+ 1437 1439
+ 1440 259
= 1434 1441
+ 1432 1437
+ 1443 1432
+ 1444 271
+ 1439 1429
+ 1446 1439
+ 1447 264
= 1445 1448
imp 1449 18
imp 1442 1450
imp 1451 18
* 13 166
* 13 1
+ 1453 1454
* 13 9
* 14 0
+ 1456 1457
+ 1455 1458
* 1459 364
* 14 9
* 13 0
+ 1461 1462
+ 1455 1463
* 1464 394
+ 1460 1465
+ 1456 1462
* 14 1
+ 1453 1468
+ 1467 1469
+ 1470 1463
* 1471 384
* 14 166
+ 1473 1454
+ 1467 1474
+ 1475 1458
* 1476 507
+ 1472 1477
+ 1466 1478
+ 889 900
* 1480 509
+ 897 892
* 1482 512
+ 1481 1483
+ 900 897
+ 1485 892
* 1486 514
+ 892 889
+ 1488 900
* 1489 246
+ 1487 1490
+ 1484 1491
+ 1479 1492
* 32 273
* 13 276
+ 1494 1495
* 13 278
* 35 373
+ 1497 1498
+ 1496 1499
* 108 1500
* 13 273
* 32 276
+ 1502 1503
* 35 278
* 13 373
+ 1505 1506
+ 1504 1507
* 110 1508
+ 1501 1509
* 32 278
+ 1511 1506
* 35 273
+ 1513 1495
+ 1512 1514
+ 1515 1499
* 113 1516
* 32 373
+ 1497 1518
* 35 276
+ 1502 1520
+ 1519 1521
+ 1522 1507
* 114 1523
+ 1517 1524
+ 1510 1525
+ 1493 1526
* 1464 364
* 1459 394
+ 1528 1529
* 1476 384
* 1471 507
+ 1531 1532
+ 1530 1533
* 1482 509
* 1480 512
+ 1535 1536
* 1489 514
* 1486 246
+ 1538 1539
+ 1537 1540
+ 1534 1541
* 110 1500
* 108 1508
+ 1543 1544
* 114 1516
* 113 1523
+ 1546 1547
+ 1545 1548
+ 1542 1549
= 1527 1550
* 1459 384
* 1464 507
+ 1552 1553
* 1476 364
* 1471 394
+ 1555 1556
+ 1554 1557
+ 1558 1478
* 1480 514
* 1482 246
+ 1560 1561
* 1489 509
* 1486 512
+ 1563 1564
+ 1562 1565
+ 1566 1491
+ 1559 1567
* 108 1516
* 110 1523
+ 1569 1570
* 114 1500
* 113 1508
+ 1572 1573
+ 1571 1574
+ 1575 1525
+ 1568 1576
* 1464 384
* 1459 507
+ 1578 1579
* 1471 364
* 1476 394
+ 1581 1582
+ 1580 1583
+ 1584 1533
* 1482 514
* 1480 246
+ 1586 1587
* 1486 509
* 1489 512
+ 1589 1590
+ 1588 1591
+ 1592 1540
+ 1585 1593
* 110 1516
* 108 1523
+ 1595 1596
* 113 1500
* 114 1508
+ 1598 1599
+ 1597 1600
+ 1601 1548
+ 1594 1602
= 1577 1603
imp 1604 18
imp 1551 1605
imp 1606 18
+ 970 13
+ 972 13
= 1608 1609
+ 975 13
= 1611 233
imp 1612 18
imp 1610 1613
imp 1614 18
imp 1615 18
v n54
+ 893 1617
v n55
+ 901 1619
= 1618 1620
v n52
+ 905 1622
v n53
+ 908 1624
= 1623 1625
imp 1626 18
imp 1621 1627
imp 1628 18
imp 1629 18
all 1630
imp 1631 18
imp 1632 18
all 1633
imp 1634 18
imp 1635 18
all 1636
imp 1637 18
imp 1638 18
all 1639
imp 1640 18
imp 1641 18
+ 893 394
+ 901 364
= 1643 1644
+ 905 507
+ 908 384
= 1646 1647
imp 1648 18
imp 1645 1649
imp 1650 18
imp 1651 18
all 1652
imp 1653 18
imp 1654 18
all 1655
imp 1656 18
imp 1657 18
all 1658
imp 1659 18
imp 1660 18
all 1661
imp 1662 18
imp 1663 18
v n46
+ 893 1665
v n47
+ 901 1667
= 1666 1668
v n44
+ 905 1670
v n45
+ 908 1672
= 1671 1673
imp 1674 18
imp 1669 1675
imp 1676 18
imp 1677 18
all 1678
imp 1679 18
imp 1680 18
all 1681
imp 1682 18
imp 1683 18
all 1684
imp 1685 18
imp 1686 18
all 1687
imp 1688 18
v n59
* 166 1690
v n58
* 1 1692
+ 1691 1693
v n57
* 0 1695
v n56
* 9 1697
+ 1696 1698
+ 1694 1699
* 5 273
* 6 276
+ 1701 1702
* 15 278
* 30 373
+ 1704 1705
+ 1703 1706
+ 1700 1707
+ 1708 13
* 1 1690
* 166 1692
+ 1710 1711
* 9 1695
* 0 1697
+ 1713 1714
+ 1712 1715
* 6 273
* 5 276
+ 1717 1718
* 30 278
* 15 373
+ 1720 1721
+ 1719 1722
+ 1716 1723
+ 1724 14
= 1709 1725
* 166 1695
* 1 1697
+ 1727 1728
* 9 1690
* 0 1692
+ 1730 1731
+ 1729 1732
+ 1733 1699
* 5 278
* 6 373
+ 1735 1736
* 30 273
* 15 276
+ 1738 1739
+ 1737 1740
+ 1741 1706
+ 1734 1742
+ 1743 13
* 1 1695
* 166 1697
+ 1745 1746
* 0 1690
* 9 1692
+ 1748 1749
+ 1747 1750
+ 1751 1715
* 6 278
* 5 373
+ 1753 1754
* 15 273
* 30 276
+ 1756 1757
+ 1755 1758
+ 1759 1722
+ 1752 1760
+ 1761 13
= 1744 1762
imp 1763 18
imp 1726 1764
imp 1765 18
imp 1766 18
all 1767
imp 1768 18
imp 1769 18
all 1770
imp 1771 18
imp 1772 18
all 1773
imp 1774 18
imp 1775 18
all 1776
imp 1777 18
imp 1778 18
all 1779
imp 1780 18
imp 1781 18
all 1782
imp 1783 18
imp 1784 18
all 1785
imp 1786 18
imp 1787 18
all 1788
imp 1789 18
* 1619 1619
* 1617 1617
+ 1791 1792
* 1622 1624
* 1624 1622
+ 1794 1795
+ 1793 1796
+ 1797 6
* 1617 1619
* 1619 1617
+ 1799 1800
* 1624 1624
* 1622 1622
+ 1802 1803
+ 1801 1804
+ 1805 5
= 1798 1806
* 1619 1624
* 1617 1622
+ 1808 1809
* 1624 1619
* 1622 1617
+ 1811 1812
+ 1810 1813
+ 1814 1796
+ 1815 15
* 1617 1624
* 1619 1622
+ 1817 1818
* 1622 1619
* 1624 1617
+ 1820 1821
+ 1819 1822
+ 1823 1804
+ 1824 30
= 1816 1825
imp 1826 18
imp 1807 1827
imp 1828 18
* 5 1619
* 6 1617
+ 1830 1831
* 15 1624
* 30 1622
+ 1833 1834
+ 1832 1835
+ 1836 237
* 6 1619
* 5 1617
+ 1838 1839
* 30 1624
* 15 1622
+ 1841 1842
+ 1840 1843
+ 1844 234
= 1837 1845
* 5 1624
* 6 1622
+ 1847 1848
* 30 1619
* 15 1617
+ 1850 1851
+ 1849 1852
+ 1853 1835
+ 1854 285
* 6 1624
* 5 1622
+ 1856 1857
* 15 1619
* 30 1617
+ 1859 1860
+ 1858 1861
+ 1862 1843
+ 1863 239
= 1855 1864
imp 1865 18
imp 1846 1866
imp 1867 18
imp 1868 18
imp 1829 1869
imp 1870 18
imp 1871 18
all 1872
imp 1873 18
imp 1874 18
all 1875
imp 1876 18
imp 1877 18
all 1878
imp 1879 18
imp 1880 18
all 1881
imp 1882 18
* 364 364
* 394 394
+ 1884 1885
* 507 384
+ 1887 546
+ 1886 1888
+ 1889 6
* 394 364
* 364 394
+ 1891 1892
* 384 384
+ 1894 573
+ 1893 1895
+ 1896 5
= 1890 1897
* 364 384
+ 1899 563
* 384 364
* 507 394
+ 1901 1902
+ 1900 1903
+ 1904 1888
+ 1905 15
* 394 384
+ 1907 508
* 507 364
* 384 394
+ 1909 1910
+ 1908 1911
+ 1912 1895
+ 1913 30
= 1906 1914
imp 1915 18
imp 1898 1916
imp 1917 18
* 5 364
* 6 394
+ 1919 1920
* 15 384
+ 1922 632
+ 1921 1923
+ 1924 110
* 6 364
* 5 394
+ 1926 1927
* 30 384
+ 1929 641
+ 1928 1930
+ 1931 108
= 1925 1932
* 5 384
+ 1934 620
* 30 364
* 15 394
+ 1936 1937
+ 1935 1938
+ 1939 1923
+ 1940 113
* 6 384
+ 1942 612
* 15 364
* 30 394
+ 1944 1945
+ 1943 1946
+ 1947 1930
+ 1948 114
= 1941 1949
imp 1950 18
imp 1933 1951
imp 1952 18
imp 1953 18
imp 1918 1954
imp 1955 18
imp 1956 18
all 1957
imp 1958 18
imp 1959 18
all 1960
imp 1961 18
imp 1962 18
all 1963
imp 1964 18
imp 1965 18
all 1966
imp 1967 18
* 1667 1667
* 1665 1665
+ 1969 1970
* 1670 1672
* 1672 1670
+ 1972 1973
+ 1971 1974
+ 1975 6
* 1665 1667
* 1667 1665
+ 1977 1978
* 1672 1672
* 1670 1670
+ 1980 1981
+ 1979 1982
+ 1983 5
= 1976 1984
* 1667 1672
* 1665 1670
+ 1986 1987
* 1672 1667
* 1670 1665
+ 1989 1990
+ 1988 1991
+ 1992 1974
+ 1993 15
* 1665 1672
* 1667 1670
+ 1995 1996
* 1670 1667
* 1672 1665
+ 1998 1999
+ 1997 2000
+ 2001 1982
+ 2002 30
= 1994 2003
imp 2004 18
imp 1985 2005
imp 2006 18
* 5 1667
* 6 1665
+ 2008 2009
* 15 1672
* 30 1670
+ 2011 2012
+ 2010 2013
+ 2014 1
* 6 1667
* 5 1665
+ 2016 2017
* 30 1672
* 15 1670
+ 2019 2020
+ 2018 2021
+ 2022 166
= 2015 2023
* 5 1672
* 6 1670
+ 2025 2026
* 30 1667
* 15 1665
+ 2028 2029
+ 2027 2030
+ 2031 2013
+ 2032 0
* 6 1672
* 5 1670
+ 2034 2035
* 15 1667
* 30 1665
+ 2037 2038
+ 2036 2039
+ 2040 2021
+ 2041 9
= 2033 2042
imp 2043 18
imp 2024 2044
imp 2045 18
imp 2046 18
imp 2007 2047
imp 2048 18
imp 2049 18
all 2050
imp 2051 18
imp 2052 18
all 2053
imp 2054 18
imp 2055 18
all 2056
imp 2057 18
imp 2058 18
all 2059
imp 2060 18
+ 287 166
+ 2062 1121
+ 290 1
+ 2064 1114
= 2063 2065
+ 292 9
+ 2067 1138
+ 466 0
+ 2069 1130
= 2068 2070
imp 2071 18
imp 2066 2072
imp 2073 18
imp 2074 18
imp 2061 2075
imp 2076 18
imp 2077 18
imp 1968 2078
imp 2079 18
imp 2080 18
imp 1883 2081
imp 2082 18
imp 2083 18
imp 1108 2084
imp 2085 18
imp 2086 18
imp 1790 2087
imp 2088 18
imp 2089 18
imp 1689 2090
imp 2091 18
imp 2092 18
imp 1664 2093
imp 2094 18
imp 2095 18
imp 1642 2096
imp 2097 18
imp 2098 18
imp 1616 2099
imp 2100 18
imp 2101 18
all 2102
imp 2103 18
imp 2104 18
all 2105
imp 2106 18
imp 2107 18
all 2108
imp 2109 18
imp 2110 18
all 2111
imp 2112 18
imp 2113 18
all 2114
imp 2115 18
imp 2116 18
all 2117
imp 2118 18
imp 2119 18
all 2120
imp 2121 18
imp 2122 18
all 2123
imp 2124 18
imp 2125 18
all 2126
imp 2127 18
imp 2128 18
all 2129
imp 2130 18
imp 2131 18
all 2132
imp 2133 18
imp 2134 18
all 2135
imp 2136 18
imp 2137 18
all 2138
imp 2139 18
imp 2140 18
all 2141
imp 2142 18
imp 2143 18
all 2144
imp 2145 18
imp 2146 18
all 2147
imp 2148 18
imp 1607 2149
imp 1452 2150
imp 1426 2151
imp 1333 2152
imp 1279 2153
imp 1191 2154
imp 1155 2155
imp 1108 2156
imp 1057 2157
imp 969 2158
imp 947 2159
imp 925 2160
imp 886 2161
all 2162
all 2163
all 2164
all 2165
all 2166
all 2167
all 2168
all 2169
all 2170
all 2171
all 2172
all 2173
all 2174
all 2175
all 2176
all 2177
all 2178
all 2179
all 2180
all 2181
all 2182
all 2183
all 2184
all 2185
all 2186
all 2187
all 2188
all 2189
all 2190
all 2191
all 2192
all 2193
all 2194
all 2195
all 2196
all 2197
all 2198
all 2199
all 2200
all 2201
imp 2202 2202
+ 983 290
+ 996 287
= 2204 2205
+ 1012 466
+ 1027 292
= 2207 2208
imp 2209 18
imp 2206 2210
imp 2211 18
imp 2212 18
imp 1309 2213
imp 2214 18
imp 2215 18
all 2216
imp 2217 18
imp 2218 18
all 2219
imp 2220 18
imp 2221 18
all 2222
imp 2223 18
imp 2224 18
all 2225
imp 2226 18
* 475 5
* 495 6
+ 2228 2229
* 257 30
* 485 15
+ 2231 2232
+ 2230 2233
+ 2234 13
* 495 5
* 475 6
+ 2236 2237
* 485 30
* 257 15
+ 2239 2240
+ 2238 2241
+ 2242 14
= 2235 2243
* 475 30
* 495 15
+ 2245 2246
* 485 5
* 257 6
+ 2248 2249
+ 2247 2250
+ 2251 2233
+ 2252 13
* 495 30
* 475 15
+ 2254 2255
* 257 5
* 485 6
+ 2257 2258
+ 2256 2259
+ 2260 2241
+ 2261 13
= 2253 2262
imp 2263 18
imp 2244 2264
imp 2265 18
imp 2266 18
all 2267
imp 2268 18
imp 2269 18
all 2270
imp 2271 18
imp 2272 18
all 2273
imp 2274 18
imp 2275 18
all 2276
imp 2277 18
* 475 259
* 495 262
+ 2279 2280
* 257 264
* 485 271
+ 2282 2283
+ 2281 2284
+ 2285 1619
* 495 259
* 475 262
+ 2287 2288
* 485 264
+ 2290 467
+ 2289 2291
+ 2292 1697
= 2286 2293
* 475 264
* 495 271
+ 2295 2296
* 485 259
* 257 262
+ 2298 2299
+ 2297 2300
+ 2301 2284
+ 2302 1624
* 495 264
* 475 271
+ 2304 2305
* 257 259
* 485 262
+ 2307 2308
+ 2306 2309
+ 2310 2291
+ 2311 1617
= 2303 2312
imp 2313 18
imp 2294 2314
imp 2315 18
* 259 259
* 262 262
+ 2317 2318
* 271 264
+ 2320 499
+ 2319 2321
+ 2322 6
* 262 259
* 259 262
+ 2324 2325
* 264 264
* 271 271
+ 2327 2328
+ 2326 2329
+ 2330 5
= 2323 2331
* 259 264
+ 2333 489
* 264 259
* 271 262
+ 2335 2336
+ 2334 2337
+ 2338 2321
+ 2339 15
* 262 264
+ 2341 476
* 271 259
* 264 262
+ 2343 2344
+ 2342 2345
+ 2346 2329
+ 2347 30
= 2340 2348
imp 2349 18
imp 2332 2350
imp 2351 18
* 5 259
* 6 262
+ 2353 2354
* 15 264
* 30 271
+ 2356 2357
+ 2355 2358
+ 2359 276
* 6 259
* 5 262
+ 2361 2362
* 30 264
* 15 271
+ 2364 2365
+ 2363 2366
+ 2367 273
= 2360 2368
* 5 264
* 6 271
+ 2370 2371
* 30 259
* 15 262
+ 2373 2374
+ 2372 2375
+ 2376 2358
+ 2377 373
* 6 264
* 5 271
+ 2379 2380
* 15 259
* 30 262
+ 2382 2383
+ 2381 2384
+ 2385 2366
+ 2386 278
= 2378 2387
imp 2388 18
imp 2369 2389
imp 2390 18
imp 2391 18
imp 2352 2392
imp 2393 18
imp 2394 18
all 2395
imp 2396 18
imp 2397 18
all 2398
imp 2399 18
imp 2400 18
all 2401
imp 2402 18
imp 2403 18
all 2404
imp 2405 18
* 364 5
* 394 6
+ 2407 2408
* 507 30
* 384 15
+ 2410 2411
+ 2409 2412
+ 2413 13
* 394 5
* 364 6
+ 2415 2416
* 384 30
* 507 15
+ 2418 2419
+ 2417 2420
+ 2421 14
= 2414 2422
* 364 30
* 394 15
+ 2424 2425
* 384 5
* 507 6
+ 2427 2428
+ 2426 2429
+ 2430 2412
+ 2431 13
* 394 30
* 364 15
+ 2433 2434
* 507 5
* 384 6
+ 2436 2437
+ 2435 2438
+ 2439 2420
+ 2440 13
= 2432 2441
imp 2442 18
imp 2423 2443
imp 2444 18
imp 2445 18
all 2446
imp 2447 18
imp 2448 18
all 2449
imp 2450 18
imp 2451 18
all 2452
imp 2453 18
imp 2454 18
all 2455
imp 2456 18
+ 527 513
* 384 246
+ 600 2459
+ 2458 2460
v n51
+ 2461 2462
+ 547 543
* 507 246
+ 515 2465
+ 2464 2466
+ 2467 1622
= 2463 2468
* 394 246
+ 561 2470
+ 564 590
+ 2471 2472
+ 2473 2460
v n49
+ 2474 2475
* 364 246
+ 530 2477
+ 582 529
+ 2478 2479
+ 2480 2466
v n50
+ 2481 2482
= 2476 2483
imp 2484 18
imp 2469 2485
imp 2486 18
+ 574 584
* 246 514
* 514 246
+ 2489 2490
+ 2488 2491
+ 2492 6
+ 603 599
* 246 246
+ 585 2495
+ 2494 2496
+ 2497 5
= 2493 2498
* 512 246
+ 591 2500
* 246 512
+ 594 2502
+ 2501 2503
+ 2504 2491
+ 2505 15
* 509 246
+ 577 2507
* 246 509
+ 2509 576
+ 2508 2510
+ 2511 2496
+ 2512 30
= 2506 2513
imp 2514 18
imp 2499 2515
imp 2516 18
+ 621 638
* 30 246
+ 624 2519
+ 2518 2520
+ 2521 110
+ 613 629
* 15 246
+ 616 2524
+ 2523 2525
+ 2526 108
= 2522 2527
* 6 246
+ 639 2529
+ 642 615
+ 2530 2531
+ 2532 2520
+ 2533 113
* 5 246
+ 630 2535
+ 633 623
+ 2536 2537
+ 2538 2525
+ 2539 114
= 2534 2540
imp 2541 18
imp 2528 2542
imp 2543 18
imp 2544 18
imp 2517 2545
imp 2546 18
imp 2547 18
all 2548
imp 2549 18
imp 2550 18
all 2551
imp 2552 18
imp 2553 18
all 2554
imp 2555 18
imp 2556 18
all 2557
imp 2558 18
+ 1158 1667
v n48
+ 1163 2561
= 2560 2562
+ 1169 1672
+ 1174 1665
= 2564 2565
imp 2566 18
imp 2563 2567
imp 2568 18
+ 287 13
+ 290 13
= 2570 2571
+ 292 13
+ 466 13
= 2573 2574
imp 2575 18
imp 2572 2576
imp 2577 18
imp 2578 18
+ 893 262
+ 901 259
= 2580 2581
+ 905 271
+ 908 264
= 2583 2584
imp 2585 18
imp 2582 2586
imp 2587 18
imp 2588 18
all 2589
imp 2590 18
imp 2591 18
all 2592
imp 2593 18
imp 2594 18
all 2595
imp 2596 18
imp 2597 18
all 2598
imp 2599 18
imp 2600 18
+ 893 512
+ 901 509
= 2602 2603
+ 905 246
+ 908 514
= 2605 2606
imp 2607 18
imp 2604 2608
imp 2609 18
imp 2610 18
all 2611
imp 2612 18
imp 2613 18
all 2614
imp 2615 18
imp 2616 18
all 2617
imp 2618 18
imp 2619 18
all 2620
imp 2621 18
imp 2622 18
* 166 475
* 1 495
+ 2624 2625
* 0 485
* 9 257
+ 2627 2628
+ 2626 2629
+ 2630 1924
+ 2631 13
* 1 475
* 166 495
+ 2633 2634
* 9 485
* 0 257
+ 2636 2637
+ 2635 2638
+ 2639 1931
+ 2640 14
= 2632 2641
* 166 485
* 1 257
+ 2643 2644
* 9 475
* 0 495
+ 2646 2647
+ 2645 2648
+ 2649 2629
+ 2650 1940
+ 2651 13
* 1 485
* 166 257
+ 2653 2654
* 0 475
* 9 495
+ 2656 2657
+ 2655 2658
+ 2659 2638
+ 2660 1948
+ 2661 13
= 2652 2662
imp 2663 18
imp 2642 2664
imp 2665 18
imp 2666 18
all 2667
imp 2668 18
imp 2669 18
all 2670
imp 2671 18
imp 2672 18
all 2673
imp 2674 18
imp 2675 18
all 2676
imp 2677 18
imp 2678 18
all 2679
imp 2680 18
imp 2681 18
all 2682
imp 2683 18
imp 2684 18
all 2685
imp 2686 18
imp 2687 18
all 2688
imp 2689 18
+ 765 774
* 13 514
* 14 246
+ 2692 2693
+ 2691 2694
* 2695 364
* 14 514
* 13 246
+ 2697 2698
+ 2691 2699
* 2700 394
+ 2696 2701
+ 2692 2698
+ 2703 767
+ 2704 2699
* 2705 384
+ 2703 775
+ 2707 2694
* 2708 507
+ 2706 2709
+ 2702 2710
* 1480 166
* 1482 1
+ 2712 2713
* 1486 9
* 1489 0
+ 2715 2716
+ 2714 2717
+ 2711 2718
* 32 475
* 13 495
+ 2720 2721
* 13 485
* 35 257
+ 2723 2724
+ 2722 2725
* 259 2726
* 13 475
* 32 495
+ 2728 2729
* 35 485
* 13 257
+ 2731 2732
+ 2730 2733
* 262 2734
+ 2727 2735
* 32 485
+ 2737 2732
* 35 475
+ 2739 2721
+ 2738 2740
+ 2741 2725
* 271 2742
* 32 257
+ 2723 2744
* 35 495
+ 2728 2746
+ 2745 2747
+ 2748 2733
* 264 2749
+ 2743 2750
+ 2736 2751
+ 2719 2752
* 2700 364
* 2695 394
+ 2754 2755
* 2708 384
* 2705 507
+ 2757 2758
+ 2756 2759
* 1482 166
* 1480 1
+ 2761 2762
* 1489 9
* 1486 0
+ 2764 2765
+ 2763 2766
+ 2760 2767
* 262 2726
* 259 2734
+ 2769 2770
* 264 2742
* 271 2749
+ 2772 2773
+ 2771 2774
+ 2768 2775
= 2753 2776
* 2695 384
* 2700 507
+ 2778 2779
* 2708 364
* 2705 394
+ 2781 2782
+ 2780 2783
+ 2784 2710
* 1480 9
* 1482 0
+ 2786 2787
* 1489 166
* 1486 1
+ 2789 2790
+ 2788 2791
+ 2792 2717
+ 2785 2793
* 259 2742
* 262 2749
+ 2795 2796
* 264 2726
* 271 2734
+ 2798 2799
+ 2797 2800
+ 2801 2751
+ 2794 2802
* 2700 384
* 2695 507
+ 2804 2805
* 2705 364
* 2708 394
+ 2807 2808
+ 2806 2809
+ 2810 2759
* 1482 9
* 1480 0
+ 2812 2813
* 1486 166
* 1489 1
+ 2815 2816
+ 2814 2817
+ 2818 2766
+ 2811 2819
* 262 2742
* 259 2749
+ 2821 2822
* 271 2726
* 264 2734
+ 2824 2825
+ 2823 2826
+ 2827 2774
+ 2820 2828
= 2803 2829
imp 2830 18
imp 2777 2831
imp 2832 18
imp 2833 18
imp 2690 2834
imp 2835 18
imp 2836 18
imp 2623 2837
imp 2838 18
imp 2839 18
imp 2601 2840
imp 2841 18
imp 2842 18
imp 2579 2843
imp 2844 18
imp 2845 18
imp 2569 2846
imp 2847 18
imp 2848 18
imp 1191 2849
imp 2850 18
imp 2851 18
imp 2559 2852
imp 2853 18
imp 2854 18
imp 2487 2855
imp 2856 18
imp 2857 18
imp 2457 2858
imp 2859 18
imp 2860 18
imp 2406 2861
imp 2862 18
imp 2863 18
imp 2316 2864
imp 2865 18
imp 2866 18
imp 2278 2867
imp 2868 18
imp 2869 18
imp 2227 2870
imp 2871 18
imp 2872 18
all 2873
imp 2874 18
imp 2875 18
all 2876
imp 2877 18
imp 2878 18
all 2879
imp 2880 18
imp 2881 18
all 2882
imp 2883 18
imp 2884 18
all 2885
imp 2886 18
imp 2887 18
all 2888
imp 2889 18
imp 2890 18
all 2891
imp 2892 18
imp 2893 18
all 2894
imp 2895 18
imp 2896 18
all 2897
imp 2898 18
imp 2899 18
all 2900
imp 2901 18
imp 2902 18
all 2903
imp 2904 18
imp 2905 18
all 2906
imp 2907 18
imp 2908 18
all 2909
imp 2910 18
imp 2911 18
all 2912
imp 2913 18
imp 2914 18
all 2915
imp 2916 18
imp 2917 18
all 2918
imp 2919 18
imp 2920 18
all 2921
imp 2922 18
imp 2923 18
all 2924
imp 2925 18
imp 2926 18
all 2927
imp 2928 18
imp 2929 18
all 2930
imp 2931 18
imp 2932 18
all 2933
imp 2934 18
imp 2935 18
all 2936
imp 2937 18
imp 2938 18
all 2939
imp 2940 18
imp 2941 18
all 2942
imp 2943 18
imp 2944 18
all 2945
imp 2946 18
imp 2947 18
all 2948
imp 2949 18
imp 2950 18
all 2951
imp 2952 18
imp 2953 18
all 2954
imp 2955 18
imp 2956 18
all 2957
imp 2958 18
imp 2959 18
all 2960
imp 2961 18
imp 2962 18
all 2963
imp 2964 18
imp 2965 18
all 2966
imp 2967 18
imp 2968 18
all 2969
imp 2970 18
imp 2971 18
all 2972
imp 2973 18
imp 2974 18
all 2975
imp 2976 18
imp 2977 18
all 2978
hyp
* 373 373
+ 2981 1884
* 373 384
+ 1892 2983
+ 2982 2984
+ 1885 1894
+ 2985 2986
+ 2987 13
* 364 373
* 373 364
+ 2989 2990
* 373 394
+ 2992 1899
+ 2991 2993
+ 1910 1907
+ 2994 2995
+ 2996 15
= 2988 2997
= 44 475
imp 2999 18
all 3000
imp 3001 18
+ 373 13
+ 364 13
= 3003 3004
+ 394 13
+ 384 13
= 3006 3007
imp 3008 18
imp 3005 3009
imp 3010 18
imp 3011 18
+ 893 475
+ 901 466
= 3013 3014
+ 905 485
+ 908 495
= 3016 3017
imp 3018 18
imp 3015 3019
imp 3020 18
imp 3021 18
all 3022
imp 3023 18
imp 3024 18
all 3025
imp 3026 18
imp 3027 18
all 3028
imp 3029 18
imp 3030 18
all 3031
imp 3032 18
imp 3033 18
+ 893 259
+ 901 257
= 3035 3036
+ 905 264
+ 908 262
= 3038 3039
imp 3040 18
imp 3037 3041
imp 3042 18
imp 3043 18
all 3044
imp 3045 18
imp 3046 18
all 3047
imp 3048 18
imp 3049 18
all 3050
imp 3051 18
imp 3052 18
all 3053
imp 3054 18
imp 3055 18
+ 893 273
+ 901 271
= 3057 3058
+ 905 278
+ 908 276
= 3060 3061
imp 3062 18
imp 3059 3063
imp 3064 18
imp 3065 18
all 3066
imp 3067 18
imp 3068 18
all 3069
imp 3070 18
imp 3071 18
all 3072
imp 3073 18
imp 3074 18
all 3075
imp 3076 18
* 166 285
* 1 287
+ 3078 3079
* 0 290
* 9 292
+ 3081 3082
+ 3080 3083
* 6 475
+ 1400 3085
* 15 495
* 30 485
+ 3087 3088
+ 3086 3089
+ 3084 3090
+ 3091 13
* 1 285
* 166 287
+ 3093 3094
* 9 290
* 0 292
+ 3096 3097
+ 3095 3098
* 5 475
+ 1391 3100
* 30 495
* 15 485
+ 3102 3103
+ 3101 3104
+ 3099 3105
+ 3106 14
= 3092 3107
* 166 290
* 1 292
+ 3109 3110
* 9 285
* 0 287
+ 3112 3113
+ 3111 3114
+ 3115 3083
* 5 495
* 6 485
+ 3117 3118
* 15 475
+ 1377 3120
+ 3119 3121
+ 3122 3089
+ 3116 3123
+ 3124 13
* 1 290
* 166 292
+ 3126 3127
* 0 285
* 9 287
+ 3129 3130
+ 3128 3131
+ 3132 3098
* 6 495
* 5 485
+ 3134 3135
* 30 475
+ 1385 3137
+ 3136 3138
+ 3139 3104
+ 3133 3140
+ 3141 13
= 3125 3142
imp 3143 18
imp 3108 3144
imp 3145 18
imp 3146 18
all 3147
imp 3148 18
imp 3149 18
all 3150
imp 3151 18
imp 3152 18
all 3153
imp 3154 18
imp 3155 18
all 3156
imp 3157 18
imp 3158 18
all 3159
imp 3160 18
imp 3161 18
all 3162
imp 3163 18
imp 3164 18
all 3165
imp 3166 18
imp 3167 18
all 3168
imp 3169 18
* 373 5
+ 3171 2416
+ 2418 2425
+ 3172 3173
+ 3174 13
* 373 6
+ 2407 3176
+ 2433 2411
+ 3177 3178
+ 3179 14
= 3175 3180
* 373 30
+ 3182 2434
+ 2415 2437
+ 3183 3184
+ 3185 3173
+ 3186 13
* 373 15
+ 2424 3188
+ 2427 2408
+ 3189 3190
+ 3191 3178
+ 3192 13
= 3187 3193
imp 3194 18
imp 3181 3195
imp 3196 18
imp 3197 18
all 3198
imp 3199 18
imp 3200 18
all 3201
imp 3202 18
imp 3203 18
all 3204
imp 3205 18
imp 3206 18
all 3207
imp 3208 18
* 475 475
+ 1346 3210
* 485 495
* 495 485
+ 3212 3213
+ 3211 3214
+ 3215 6
* 475 466
* 466 475
+ 3217 3218
* 495 495
* 485 485
+ 3220 3221
+ 3219 3222
+ 3223 5
= 3216 3224
* 466 495
* 475 485
+ 3226 3227
* 495 466
* 485 475
+ 3229 3230
+ 3228 3231
+ 3232 3214
+ 3233 15
* 475 495
* 466 485
+ 3235 3236
* 485 466
* 495 475
+ 3238 3239
+ 3237 3240
+ 3241 3222
+ 3242 30
= 3234 3243
imp 3244 18
imp 3225 3245
imp 3246 18
+ 3090 509
+ 3105 507
= 3248 3249
+ 3123 514
+ 3140 512
= 3251 3252
imp 3253 18
imp 3250 3254
imp 3255 18
imp 3256 18
imp 3247 3257
imp 3258 18
imp 3259 18
all 3260
imp 3261 18
imp 3262 18
all 3263
imp 3264 18
imp 3265 18
all 3266
imp 3267 18
imp 3268 18
all 3269
imp 3270 18
* 257 257
+ 3272 2317
+ 2344 2341
+ 3273 3274
+ 3275 6
* 259 257
+ 3277 2307
+ 2318 2327
+ 3278 3279
+ 3280 5
= 3276 3281
+ 2299 2333
* 262 257
+ 3284 2335
+ 3283 3285
+ 3286 3274
+ 3287 15
+ 2325 2282
* 264 257
+ 3290 2324
+ 3289 3291
+ 3292 3279
+ 3293 30
= 3288 3294
imp 3295 18
imp 3282 3296
imp 3297 18
* 5 257
+ 3299 2361
+ 2374 2364
+ 3300 3301
+ 3302 108
* 6 257
+ 3304 2353
+ 2383 2356
+ 3305 3306
+ 3307 246
= 3303 3308
+ 2362 2379
* 30 257
+ 3311 2382
+ 3310 3312
+ 3313 3301
+ 3314 114
+ 2354 2370
* 15 257
+ 3317 2373
+ 3316 3318
+ 3319 3306
+ 3320 110
= 3315 3321
imp 3322 18
imp 3309 3323
imp 3324 18
imp 3325 18
imp 3298 3326
imp 3327 18
imp 3328 18
all 3329
imp 3330 18
imp 3331 18
all 3332
imp 3333 18
imp 3334 18
all 3335
imp 3336 18
imp 3337 18
all 3338
imp 3339 18
* 273 273
+ 2328 3341
* 278 276
* 276 278
+ 3343 3344
+ 3342 3345
+ 3346 6
* 273 271
* 271 273
+ 3348 3349
* 276 276
* 278 278
+ 3351 3352
+ 3350 3353
+ 3354 5
= 3347 3355
* 271 276
* 273 278
+ 3357 3358
* 276 271
* 278 273
+ 3360 3361
+ 3359 3362
+ 3363 3345
+ 3364 15
* 273 276
* 271 278
+ 3366 3367
* 278 271
* 276 273
+ 3369 3370
+ 3368 3371
+ 3372 3353
+ 3373 30
= 3365 3374
imp 3375 18
imp 3356 3376
imp 3377 18
+ 2380 1717
+ 1739 1720
+ 3379 3380
+ 3381 166
+ 2371 1701
+ 1757 1704
+ 3383 3384
+ 3385 113
= 3382 3386
+ 1718 1753
+ 2357 1756
+ 3388 3389
+ 3390 3380
+ 3391 9
+ 1702 1735
+ 2365 1738
+ 3393 3394
+ 3395 3384
+ 3396 1
= 3392 3397
imp 3398 18
imp 3387 3399
imp 3400 18
imp 3401 18
imp 3378 3402
imp 3403 18
imp 3404 18
all 3405
imp 3406 18
imp 3407 18
all 3408
imp 3409 18
imp 3410 18
all 3411
imp 3412 18
imp 3413 18
all 3414
imp 3415 18
+ 246 113
* 509 0
+ 3418 2436
+ 1059 1069
+ 3419 3420
+ 3417 3421
+ 108 166
* 507 0
+ 3424 1058
+ 1088 1084
+ 3425 3426
+ 3423 3427
= 3422 3428
+ 110 1
+ 1067 2410
* 514 0
+ 3432 1066
+ 3431 3433
+ 3434 3420
+ 3430 3435
+ 114 9
+ 2428 1075
* 512 0
+ 3439 1078
+ 3438 3440
+ 3441 3426
+ 3437 3442
= 3436 3443
imp 3444 18
imp 3429 3445
imp 3446 18
imp 3447 18
imp 3416 3448
imp 3449 18
imp 3450 18
imp 3340 3451
imp 3452 18
imp 3453 18
imp 3271 3454
imp 3455 18
imp 3456 18
imp 3209 3457
imp 3458 18
imp 3459 18
imp 3170 3460
imp 3461 18
imp 3462 18
imp 3077 3463
imp 3464 18
imp 3465 18
imp 3056 3466
imp 3467 18
imp 3468 18
imp 3034 3469
imp 3470 18
imp 3471 18
imp 3012 3472
imp 3473 18
imp 3474 18
imp 3002 3475
imp 3476 18
imp 3477 18
imp 2998 3478
imp 3479 18
imp 3480 18
all 3481
imp 3482 18
imp 3483 18
all 3484
imp 3485 18
imp 3486 18
all 3487
imp 3488 18
imp 3489 18
all 3490
imp 3491 18
imp 3492 18
all 3493
imp 3494 18
imp 3495 18
all 3496
imp 3497 18
imp 3498 18
all 3499
imp 3500 18
imp 3501 18
all 3502
imp 3503 18
imp 3504 18
all 3505
imp 3506 18
imp 3507 18
all 3508
imp 3509 18
imp 3510 18
all 3511
imp 3512 18
imp 3513 18
all 3514
imp 3515 18
imp 3516 18
all 3517
imp 3518 18
imp 3519 18
all 3520
imp 3521 18
imp 3522 18
all 3523
imp 3524 18
imp 3525 18
all 3526
imp 3527 18
imp 3528 18
all 3529
imp 3530 18
imp 3531 18
all 3532
imp 3533 18
imp 3534 18
all 3535
imp 3536 18
imp 3537 18
all 3538
imp 3539 18
imp 3540 18
all 3541
imp 3542 18
imp 3543 18
all 3544
imp 3545 18
imp 3546 18
all 3547
imp 3548 18
imp 3549 18
all 3550
imp 3551 18
imp 3552 18
all 3553
imp 3554 18
imp 3555 18
all 3556
imp 3557 18
imp 3558 18
all 3559
imp 3560 18
imp 3561 18
all 3562
imp 3563 18
imp 3564 18
all 3565
imp 3566 18
= 44 466
imp 3568 18
all 3569
imp 3570 18
imp 3571 3475
imp 3572 18
imp 3573 18
imp 2998 3574
imp 3575 18
imp 3576 18
all 3577
imp 3578 18
imp 3579 18
all 3580
imp 3581 18
imp 3582 18
all 3583
imp 3584 18
imp 3585 18
all 3586
imp 3587 18
imp 3588 18
all 3589
imp 3590 18
imp 3591 18
all 3592
imp 3593 18
imp 3594 18
all 3595
imp 3596 18
imp 3597 18
all 3598
imp 3599 18
imp 3600 18
all 3601
imp 3602 18
imp 3603 18
all 3604
imp 3605 18
imp 3606 18
all 3607
imp 3608 18
imp 3609 18
all 3610
imp 3611 18
imp 3612 18
all 3613
imp 3614 18
imp 3615 18
all 3616
imp 3617 18
imp 3618 18
all 3619
imp 3620 18
imp 3621 18
all 3622
imp 3623 18
imp 3624 18
all 3625
imp 3626 18
imp 3627 18
all 3628
imp 3629 18
imp 3630 18
all 3631
imp 3632 18
imp 3633 18
all 3634
imp 3635 18
imp 3636 18
all 3637
imp 3638 18
imp 3639 18
all 3640
imp 3641 18
imp 3642 18
all 3643
imp 3644 18
imp 3645 18
all 3646
imp 3647 18
imp 3648 18
all 3649
imp 3650 18
imp 3651 18
all 3652
imp 3653 18
imp 3654 18
all 3655
imp 3656 18
imp 3657 18
all 3658
imp 3659 18
imp 3660 18
all 3661
imp 3662 18
= 44 292
imp 3664 18
all 3665
imp 3666 18
imp 3667 3475
imp 3668 18
imp 3669 18
imp 2998 3670
imp 3671 18
imp 3672 18
all 3673
imp 3674 18
imp 3675 18
all 3676
imp 3677 18
imp 3678 18
all 3679
imp 3680 18
imp 3681 18
all 3682
imp 3683 18
imp 3684 18
all 3685
imp 3686 18
imp 3687 18
all 3688
imp 3689 18
imp 3690 18
all 3691
imp 3692 18
imp 3693 18
all 3694
imp 3695 18
imp 3696 18
all 3697
imp 3698 18
imp 3699 18
all 3700
imp 3701 18
imp 3702 18
all 3703
imp 3704 18
imp 3705 18
all 3706
imp 3707 18
imp 3708 18
all 3709
imp 3710 18
imp 3711 18
all 3712
imp 3713 18
imp 3714 18
all 3715
imp 3716 18
imp 3717 18
all 3718
imp 3719 18
imp 3720 18
all 3721
imp 3722 18
imp 3723 18
all 3724
imp 3725 18
imp 3726 18
all 3727
imp 3728 18
imp 3729 18
all 3730
imp 3731 18
imp 3732 18
all 3733
imp 3734 18
imp 3735 18
all 3736
imp 3737 18
imp 3738 18
all 3739
imp 3740 18
imp 3741 18
all 3742
imp 3743 18
imp 3744 18
all 3745
imp 3746 18
imp 3747 18
all 3748
imp 3749 18
imp 3750 18
all 3751
imp 3752 18
imp 3753 18
all 3754
imp 3755 18
imp 3756 18
all 3757
imp 3758 18
= 44 290
imp 3760 18
all 3761
imp 3762 18
imp 3763 3475
imp 3764 18
imp 3765 18
imp 2998 3766
imp 3767 18
imp 3768 18
all 3769
imp 3770 18
imp 3771 18
all 3772
imp 3773 18
imp 3774 18
all 3775
imp 3776 18
imp 3777 18
all 3778
imp 3779 18
imp 3780 18
all 3781
imp 3782 18
imp 3783 18
all 3784
imp 3785 18
imp 3786 18
all 3787
imp 3788 18
imp 3789 18
all 3790
imp 3791 18
imp 3792 18
all 3793
imp 3794 18
imp 3795 18
all 3796
imp 3797 18
imp 3798 18
all 3799
imp 3800 18
imp 3801 18
all 3802
imp 3803 18
imp 3804 18
all 3805
imp 3806 18
imp 3807 18
all 3808
imp 3809 18
imp 3810 18
all 3811
imp 3812 18
imp 3813 18
all 3814
imp 3815 18
imp 3816 18
all 3817
imp 3818 18
imp 3819 18
all 3820
imp 3821 18
imp 3822 18
all 3823
imp 3824 18
imp 3825 18
all 3826
imp 3827 18
imp 3828 18
all 3829
imp 3830 18
imp 3831 18
all 3832
imp 3833 18
imp 3834 18
all 3835
imp 3836 18
imp 3837 18
all 3838
imp 3839 18
imp 3840 18
all 3841
imp 3842 18
imp 3843 18
all 3844
imp 3845 18
imp 3846 18
all 3847
imp 3848 18
imp 3849 18
all 3850
imp 3851 18
imp 3852 18
all 3853
imp 3854 18
= 44 287
imp 3856 18
all 3857
imp 3858 18
imp 3859 3475
imp 3860 18
imp 3861 18
imp 2998 3862
imp 3863 18
imp 3864 18
all 3865
imp 3866 18
imp 3867 18
all 3868
imp 3869 18
imp 3870 18
all 3871
imp 3872 18
imp 3873 18
all 3874
imp 3875 18
imp 3876 18
all 3877
imp 3878 18
imp 3879 18
all 3880
imp 3881 18
imp 3882 18
all 3883
imp 3884 18
imp 3885 18
all 3886
imp 3887 18
imp 3888 18
all 3889
imp 3890 18
imp 3891 18
all 3892
imp 3893 18
imp 3894 18
all 3895
imp 3896 18
imp 3897 18
all 3898
imp 3899 18
imp 3900 18
all 3901
imp 3902 18
imp 3903 18
all 3904
imp 3905 18
imp 3906 18
all 3907
imp 3908 18
imp 3909 18
all 3910
imp 3911 18
imp 3912 18
all 3913
imp 3914 18
imp 3915 18
all 3916
imp 3917 18
imp 3918 18
all 3919
imp 3920 18
imp 3921 18
all 3922
imp 3923 18
imp 3924 18
all 3925
imp 3926 18
imp 3927 18
all 3928
imp 3929 18
imp 3930 18
all 3931
imp 3932 18
imp 3933 18
all 3934
imp 3935 18
imp 3936 18
all 3937
imp 3938 18
imp 3939 18
all 3940
imp 3941 18
imp 3942 18
all 3943
imp 3944 18
imp 3945 18
all 3946
imp 3947 18
imp 3948 18
all 3949
imp 3950 18
= 44 285
imp 3952 18
all 3953
imp 3954 18
imp 3955 3475
imp 3956 18
imp 3957 18
imp 2998 3958
imp 3959 18
imp 3960 18
all 3961
imp 3962 18
imp 3963 18
all 3964
imp 3965 18
imp 3966 18
all 3967
imp 3968 18
imp 3969 18
all 3970
imp 3971 18
imp 3972 18
all 3973
imp 3974 18
imp 3975 18
all 3976
imp 3977 18
imp 3978 18
all 3979
imp 3980 18
imp 3981 18
all 3982
imp 3983 18
imp 3984 18
all 3985
imp 3986 18
imp 3987 18
all 3988
imp 3989 18
imp 3990 18
all 3991
imp 3992 18
imp 3993 18
all 3994
imp 3995 18
imp 3996 18
all 3997
imp 3998 18
imp 3999 18
all 4000
imp 4001 18
imp 4002 18
all 4003
imp 4004 18
imp 4005 18
all 4006
imp 4007 18
imp 4008 18
all 4009
imp 4010 18
imp 4011 18
all 4012
imp 4013 18
imp 4014 18
all 4015
imp 4016 18
imp 4017 18
all 4018
imp 4019 18
imp 4020 18
all 4021
imp 4022 18
imp 4023 18
all 4024
imp 4025 18
imp 4026 18
all 4027
imp 4028 18
imp 4029 18
all 4030
imp 4031 18
imp 4032 18
all 4033
imp 4034 18
imp 4035 18
all 4036
imp 4037 18
imp 4038 18
all 4039
imp 4040 18
imp 4041 18
all 4042
imp 4043 18
imp 4044 18
all 4045
imp 4046 18
= 44 239
imp 4048 18
all 4049
imp 4050 18
imp 4051 3475
imp 4052 18
imp 4053 18
imp 2998 4054
imp 4055 18
imp 4056 18
all 4057
imp 4058 18
imp 4059 18
all 4060
imp 4061 18
imp 4062 18
all 4063
imp 4064 18
imp 4065 18
all 4066
imp 4067 18
imp 4068 18
all 4069
imp 4070 18
imp 4071 18
all 4072
imp 4073 18
imp 4074 18
all 4075
imp 4076 18
imp 4077 18
all 4078
imp 4079 18
imp 4080 18
all 4081
imp 4082 18
imp 4083 18
all 4084
imp 4085 18
imp 4086 18
all 4087
imp 4088 18
imp 4089 18
all 4090
imp 4091 18
imp 4092 18
all 4093
imp 4094 18
imp 4095 18
all 4096
imp 4097 18
imp 4098 18
all 4099
imp 4100 18
imp 4101 18
all 4102
imp 4103 18
imp 4104 18
all 4105
imp 4106 18
imp 4107 18
all 4108
imp 4109 18
imp 4110 18
all 4111
imp 4112 18
imp 4113 18
all 4114
imp 4115 18
imp 4116 18
all 4117
imp 4118 18
imp 4119 18
all 4120
imp 4121 18
imp 4122 18
all 4123
imp 4124 18
imp 4125 18
all 4126
imp 4127 18
imp 4128 18
all 4129
imp 4130 18
imp 4131 18
all 4132
imp 4133 18
imp 4134 18
all 4135
imp 4136 18
imp 4137 18
all 4138
imp 4139 18
imp 4140 18
all 4141
imp 4142 18
= 44 237
imp 4144 18
all 4145
imp 4146 18
imp 4147 3475
imp 4148 18
imp 4149 18
imp 2998 4150
imp 4151 18
imp 4152 18
all 4153
imp 4154 18
imp 4155 18
all 4156
imp 4157 18
imp 4158 18
all 4159
imp 4160 18
imp 4161 18
all 4162
imp 4163 18
imp 4164 18
all 4165
imp 4166 18
imp 4167 18
all 4168
imp 4169 18
imp 4170 18
all 4171
imp 4172 18
imp 4173 18
all 4174
imp 4175 18
imp 4176 18
all 4177
imp 4178 18
imp 4179 18
all 4180
imp 4181 18
imp 4182 18
all 4183
imp 4184 18
imp 4185 18
all 4186
imp 4187 18
imp 4188 18
all 4189
imp 4190 18
imp 4191 18
all 4192
imp 4193 18
imp 4194 18
all 4195
imp 4196 18
imp 4197 18
all 4198
imp 4199 18
imp 4200 18
all 4201
imp 4202 18
imp 4203 18
all 4204
imp 4205 18
imp 4206 18
all 4207
imp 4208 18
imp 4209 18
all 4210
imp 4211 18
imp 4212 18
all 4213
imp 4214 18
imp 4215 18
all 4216
imp 4217 18
imp 4218 18
all 4219
imp 4220 18
imp 4221 18
all 4222
imp 4223 18
imp 4224 18
all 4225
imp 4226 18
imp 4227 18
all 4228
imp 4229 18
imp 4230 18
all 4231
imp 4232 18
imp 4233 18
all 4234
imp 4235 18
imp 4236 18
all 4237
imp 4238 18
= 44 234
imp 4240 18
all 4241
imp 4242 18
imp 4243 3475
imp 4244 18
imp 4245 18
imp 2998 4246
imp 4247 18
imp 4248 18
all 4249
imp 4250 18
imp 4251 18
all 4252
imp 4253 18
imp 4254 18
all 4255
imp 4256 18
imp 4257 18
all 4258
imp 4259 18
imp 4260 18
all 4261
imp 4262 18
imp 4263 18
all 4264
imp 4265 18
imp 4266 18
all 4267
imp 4268 18
imp 4269 18
all 4270
imp 4271 18
imp 4272 18
all 4273
imp 4274 18
imp 4275 18
all 4276
imp 4277 18
imp 4278 18
all 4279
imp 4280 18
imp 4281 18
all 4282
imp 4283 18
imp 4284 18
all 4285
imp 4286 18
imp 4287 18
all 4288
imp 4289 18
imp 4290 18
all 4291
imp 4292 18
imp 4293 18
all 4294
imp 4295 18
imp 4296 18
all 4297
imp 4298 18
imp 4299 18
all 4300
imp 4301 18
imp 4302 18
all 4303
imp 4304 18
imp 4305 18
all 4306
imp 4307 18
imp 4308 18
all 4309
imp 4310 18
imp 4311 18
all 4312
imp 4313 18
imp 4314 18
all 4315
imp 4316 18
imp 4317 18
all 4318
imp 4319 18
imp 4320 18
all 4321
imp 4322 18
imp 4323 18
all 4324
imp 4325 18
imp 4326 18
all 4327
imp 4328 18
imp 4329 18
all 4330
imp 4331 18
imp 4332 18
all 4333
imp 4334 18
= 44 232
imp 4336 18
all 4337
imp 4338 18
imp 4339 3475
imp 4340 18
imp 4341 18
imp 2998 4342
imp 4343 18
imp 4344 18
all 4345
imp 4346 18
imp 4347 18
all 4348
imp 4349 18
imp 4350 18
all 4351
imp 4352 18
imp 4353 18
all 4354
imp 4355 18
imp 4356 18
all 4357
imp 4358 18
imp 4359 18
all 4360
imp 4361 18
imp 4362 18
all 4363
imp 4364 18
imp 4365 18
all 4366
imp 4367 18
imp 4368 18
all 4369
imp 4370 18
imp 4371 18
all 4372
imp 4373 18
imp 4374 18
all 4375
imp 4376 18
imp 4377 18
all 4378
imp 4379 18
imp 4380 18
all 4381
imp 4382 18
imp 4383 18
all 4384
imp 4385 18
imp 4386 18
all 4387
imp 4388 18
imp 4389 18
all 4390
imp 4391 18
imp 4392 18
all 4393
imp 4394 18
imp 4395 18
all 4396
imp 4397 18
imp 4398 18
all 4399
imp 4400 18
imp 4401 18
all 4402
imp 4403 18
imp 4404 18
all 4405
imp 4406 18
imp 4407 18
all 4408
imp 4409 18
imp 4410 18
all 4411
imp 4412 18
imp 4413 18
all 4414
imp 4415 18
imp 4416 18
all 4417
imp 4418 18
imp 4419 18
all 4420
imp 4421 18
imp 4422 18
all 4423
imp 4424 18
imp 4425 18
all 4426
imp 4427 18
imp 4428 18
all 4429
imp 4430 18
= 44 975
imp 4432 18
all 4433
imp 4434 18
imp 4435 3475
imp 4436 18
imp 4437 18
imp 2998 4438
imp 4439 18
imp 4440 18
all 4441
imp 4442 18
imp 4443 18
all 4444
imp 4445 18
imp 4446 18
all 4447
imp 4448 18
imp 4449 18
all 4450
imp 4451 18
imp 4452 18
all 4453
imp 4454 18
imp 4455 18
all 4456
imp 4457 18
imp 4458 18
all 4459
imp 4460 18
imp 4461 18
all 4462
imp 4463 18
imp 4464 18
all 4465
imp 4466 18
imp 4467 18
all 4468
imp 4469 18
imp 4470 18
all 4471
imp 4472 18
imp 4473 18
all 4474
imp 4475 18
imp 4476 18
all 4477
imp 4478 18
imp 4479 18
all 4480
imp 4481 18
imp 4482 18
all 4483
imp 4484 18
imp 4485 18
all 4486
imp 4487 18
imp 4488 18
all 4489
imp 4490 18
imp 4491 18
all 4492
imp 4493 18
imp 4494 18
all 4495
imp 4496 18
imp 4497 18
all 4498
imp 4499 18
imp 4500 18
all 4501
imp 4502 18
imp 4503 18
all 4504
imp 4505 18
imp 4506 18
all 4507
imp 4508 18
imp 4509 18
all 4510
imp 4511 18
imp 4512 18
all 4513
imp 4514 18
imp 4515 18
all 4516
imp 4517 18
imp 4518 18
all 4519
imp 4520 18
imp 4521 18
all 4522
imp 4523 18
imp 4524 18
all 4525
imp 4526 18
= 44 972
imp 4528 18
all 4529
imp 4530 18
imp 4531 3475
imp 4532 18
imp 4533 18
imp 2998 4534
imp 4535 18
imp 4536 18
all 4537
imp 4538 18
imp 4539 18
all 4540
imp 4541 18
imp 4542 18
all 4543
imp 4544 18
imp 4545 18
all 4546
imp 4547 18
imp 4548 18
all 4549
imp 4550 18
imp 4551 18
all 4552
imp 4553 18
imp 4554 18
all 4555
imp 4556 18
imp 4557 18
all 4558
imp 4559 18
imp 4560 18
all 4561
imp 4562 18
imp 4563 18
all 4564
imp 4565 18
imp 4566 18
all 4567
imp 4568 18
imp 4569 18
all 4570
imp 4571 18
imp 4572 18
all 4573
imp 4574 18
imp 4575 18
all 4576
imp 4577 18
imp 4578 18
all 4579
imp 4580 18
imp 4581 18
all 4582
imp 4583 18
imp 4584 18
all 4585
imp 4586 18
imp 4587 18
all 4588
imp 4589 18
imp 4590 18
all 4591
imp 4592 18
imp 4593 18
all 4594
imp 4595 18
imp 4596 18
all 4597
imp 4598 18
imp 4599 18
all 4600
imp 4601 18
imp 4602 18
all 4603
imp 4604 18
imp 4605 18
all 4606
imp 4607 18
imp 4608 18
all 4609
imp 4610 18
imp 4611 18
all 4612
imp 4613 18
imp 4614 18
all 4615
imp 4616 18
imp 4617 18
all 4618
imp 4619 18
imp 4620 18
all 4621
imp 4622 18
= 44 970
imp 4624 18
all 4625
imp 4626 18
imp 4627 3475
imp 4628 18
imp 4629 18
imp 2998 4630
imp 4631 18
imp 4632 18
all 4633
imp 4634 18
imp 4635 18
all 4636
imp 4637 18
imp 4638 18
all 4639
imp 4640 18
imp 4641 18
all 4642
imp 4643 18
imp 4644 18
all 4645
imp 4646 18
imp 4647 18
all 4648
imp 4649 18
imp 4650 18
all 4651
imp 4652 18
imp 4653 18
all 4654
imp 4655 18
imp 4656 18
all 4657
imp 4658 18
imp 4659 18
all 4660
imp 4661 18
imp 4662 18
all 4663
imp 4664 18
imp 4665 18
all 4666
imp 4667 18
imp 4668 18
all 4669
imp 4670 18
imp 4671 18
all 4672
imp 4673 18
imp 4674 18
all 4675
imp 4676 18
imp 4677 18
all 4678
imp 4679 18
imp 4680 18
all 4681
imp 4682 18
imp 4683 18
all 4684
imp 4685 18
imp 4686 18
all 4687
imp 4688 18
imp 4689 18
all 4690
imp 4691 18
imp 4692 18
all 4693
imp 4694 18
imp 4695 18
all 4696
imp 4697 18
imp 4698 18
all 4699
imp 4700 18
imp 4701 18
all 4702
imp 4703 18
imp 4704 18
all 4705
imp 4706 18
imp 4707 18
all 4708
imp 4709 18
imp 4710 18
all 4711
imp 4712 18
imp 4713 18
all 4714
imp 4715 18
imp 4716 18
all 4717
imp 4718 18
= 44 1670
imp 4720 18
all 4721
imp 4722 18
imp 4723 3475
imp 4724 18
imp 4725 18
imp 2998 4726
imp 4727 18
imp 4728 18
all 4729
imp 4730 18
imp 4731 18
all 4732
imp 4733 18
imp 4734 18
all 4735
imp 4736 18
imp 4737 18
all 4738
imp 4739 18
imp 4740 18
all 4741
imp 4742 18
imp 4743 18
all 4744
imp 4745 18
imp 4746 18
all 4747
imp 4748 18
imp 4749 18
all 4750
imp 4751 18
imp 4752 18
all 4753
imp 4754 18
imp 4755 18
all 4756
imp 4757 18
imp 4758 18
all 4759
imp 4760 18
imp 4761 18
all 4762
imp 4763 18
imp 4764 18
all 4765
imp 4766 18
imp 4767 18
all 4768
imp 4769 18
imp 4770 18
all 4771
imp 4772 18
imp 4773 18
all 4774
imp 4775 18
imp 4776 18
all 4777
imp 4778 18
imp 4779 18
all 4780
imp 4781 18
imp 4782 18
all 4783
imp 4784 18
imp 4785 18
all 4786
imp 4787 18
imp 4788 18
all 4789
imp 4790 18
imp 4791 18
all 4792
imp 4793 18
imp 4794 18
all 4795
imp 4796 18
imp 4797 18
all 4798
imp 4799 18
imp 4800 18
all 4801
imp 4802 18
imp 4803 18
all 4804
imp 4805 18
imp 4806 18
all 4807
imp 4808 18
imp 4809 18
all 4810
imp 4811 18
imp 4812 18
all 4813
imp 4814 18
= 44 1672
imp 4816 18
all 4817
imp 4818 18
imp 4819 3475
imp 4820 18
imp 4821 18
imp 2998 4822
imp 4823 18
imp 4824 18
all 4825
imp 4826 18
imp 4827 18
all 4828
imp 4829 18
imp 4830 18
all 4831
imp 4832 18
imp 4833 18
all 4834
imp 4835 18
imp 4836 18
all 4837
imp 4838 18
imp 4839 18
all 4840
imp 4841 18
imp 4842 18
all 4843
imp 4844 18
imp 4845 18
all 4846
imp 4847 18
imp 4848 18
all 4849
imp 4850 18
imp 4851 18
all 4852
imp 4853 18
imp 4854 18
all 4855
imp 4856 18
imp 4857 18
all 4858
imp 4859 18
imp 4860 18
all 4861
imp 4862 18
imp 4863 18
all 4864
imp 4865 18
imp 4866 18
all 4867
imp 4868 18
imp 4869 18
all 4870
imp 4871 18
imp 4872 18
all 4873
imp 4874 18
imp 4875 18
all 4876
imp 4877 18
imp 4878 18
all 4879
imp 4880 18
imp 4881 18
all 4882
imp 4883 18
imp 4884 18
all 4885
imp 4886 18
imp 4887 18
all 4888
imp 4889 18
imp 4890 18
all 4891
imp 4892 18
imp 4893 18
all 4894
imp 4895 18
imp 4896 18
all 4897
imp 4898 18
imp 4899 18
all 4900
imp 4901 18
imp 4902 18
all 4903
imp 4904 18
imp 4905 18
all 4906
imp 4907 18
imp 4908 18
all 4909
imp 4910 18
= 44 1665
imp 4912 18
all 4913
imp 4914 18
imp 4915 3475
imp 4916 18
imp 4917 18
imp 2998 4918
imp 4919 18
imp 4920 18
all 4921
imp 4922 18
imp 4923 18
all 4924
imp 4925 18
imp 4926 18
all 4927
imp 4928 18
imp 4929 18
all 4930
imp 4931 18
imp 4932 18
all 4933
imp 4934 18
imp 4935 18
all 4936
imp 4937 18
imp 4938 18
all 4939
imp 4940 18
imp 4941 18
all 4942
imp 4943 18
imp 4944 18
all 4945
imp 4946 18
imp 4947 18
all 4948
imp 4949 18
imp 4950 18
all 4951
imp 4952 18
imp 4953 18
all 4954
imp 4955 18
imp 4956 18
all 4957
imp 4958 18
imp 4959 18
all 4960
imp 4961 18
imp 4962 18
all 4963
imp 4964 18
imp 4965 18
all 4966
imp 4967 18
imp 4968 18
all 4969
imp 4970 18
imp 4971 18
all 4972
imp 4973 18
imp 4974 18
all 4975
imp 4976 18
imp 4977 18
all 4978
imp 4979 18
imp 4980 18
all 4981
imp 4982 18
imp 4983 18
all 4984
imp 4985 18
imp 4986 18
all 4987
imp 4988 18
imp 4989 18
all 4990
imp 4991 18
imp 4992 18
all 4993
imp 4994 18
imp 4995 18
all 4996
imp 4997 18
imp 4998 18
all 4999
imp 5000 18
imp 5001 18
all 5002
imp 5003 18
imp 5004 18
all 5005
imp 5006 18
= 44 1667
imp 5008 18
all 5009
imp 5010 18
imp 5011 3475
imp 5012 18
imp 5013 18
imp 2998 5014
imp 5015 18
imp 5016 18
all 5017
imp 5018 18
imp 5019 18
all 5020
imp 5021 18
imp 5022 18
all 5023
imp 5024 18
imp 5025 18
all 5026
imp 5027 18
imp 5028 18
all 5029
imp 5030 18
imp 5031 18
all 5032
imp 5033 18
imp 5034 18
all 5035
imp 5036 18
imp 5037 18
all 5038
imp 5039 18
imp 5040 18
all 5041
imp 5042 18
imp 5043 18
all 5044
imp 5045 18
imp 5046 18
all 5047
imp 5048 18
imp 5049 18
all 5050
imp 5051 18
imp 5052 18
all 5053
imp 5054 18
imp 5055 18
all 5056
imp 5057 18
imp 5058 18
all 5059
imp 5060 18
imp 5061 18
all 5062
imp 5063 18
imp 5064 18
all 5065
imp 5066 18
imp 5067 18
all 5068
imp 5069 18
imp 5070 18
all 5071
imp 5072 18
imp 5073 18
all 5074
imp 5075 18
imp 5076 18
all 5077
imp 5078 18
imp 5079 18
all 5080
imp 5081 18
imp 5082 18
all 5083
imp 5084 18
imp 5085 18
all 5086
imp 5087 18
imp 5088 18
all 5089
imp 5090 18
imp 5091 18
all 5092
imp 5093 18
imp 5094 18
all 5095
imp 5096 18
imp 5097 18
all 5098
imp 5099 18
imp 5100 18
all 5101
imp 5102 18
= 44 2561
imp 5104 18
all 5105
imp 5106 18
imp 5107 3475
imp 5108 18
imp 5109 18
imp 2998 5110
imp 5111 18
imp 5112 18
all 5113
imp 5114 18
imp 5115 18
all 5116
imp 5117 18
imp 5118 18
all 5119
imp 5120 18
imp 5121 18
all 5122
imp 5123 18
imp 5124 18
all 5125
imp 5126 18
imp 5127 18
all 5128
imp 5129 18
imp 5130 18
all 5131
imp 5132 18
imp 5133 18
all 5134
imp 5135 18
imp 5136 18
all 5137
imp 5138 18
imp 5139 18
all 5140
imp 5141 18
imp 5142 18
all 5143
imp 5144 18
imp 5145 18
all 5146
imp 5147 18
imp 5148 18
all 5149
imp 5150 18
imp 5151 18
all 5152
imp 5153 18
imp 5154 18
all 5155
imp 5156 18
imp 5157 18
all 5158
imp 5159 18
imp 5160 18
all 5161
imp 5162 18
imp 5163 18
all 5164
imp 5165 18
imp 5166 18
all 5167
imp 5168 18
imp 5169 18
all 5170
imp 5171 18
imp 5172 18
all 5173
imp 5174 18
imp 5175 18
all 5176
imp 5177 18
imp 5178 18
all 5179
imp 5180 18
imp 5181 18
all 5182
imp 5183 18
imp 5184 18
all 5185
imp 5186 18
imp 5187 18
all 5188
imp 5189 18
imp 5190 18
all 5191
imp 5192 18
imp 5193 18
all 5194
imp 5195 18
imp 5196 18
all 5197
imp 5198 18
= 44 2475
imp 5200 18
all 5201
imp 5202 18
imp 5203 3475
imp 5204 18
imp 5205 18
imp 2998 5206
imp 5207 18
imp 5208 18
all 5209
imp 5210 18
imp 5211 18
all 5212
imp 5213 18
imp 5214 18
all 5215
imp 5216 18
imp 5217 18
all 5218
imp 5219 18
imp 5220 18
all 5221
imp 5222 18
imp 5223 18
all 5224
imp 5225 18
imp 5226 18
all 5227
imp 5228 18
imp 5229 18
all 5230
imp 5231 18
imp 5232 18
all 5233
imp 5234 18
imp 5235 18
all 5236
imp 5237 18
imp 5238 18
all 5239
imp 5240 18
imp 5241 18
all 5242
imp 5243 18
imp 5244 18
all 5245
imp 5246 18
imp 5247 18
all 5248
imp 5249 18
imp 5250 18
all 5251
imp 5252 18
imp 5253 18
all 5254
imp 5255 18
imp 5256 18
all 5257
imp 5258 18
imp 5259 18
all 5260
imp 5261 18
imp 5262 18
all 5263
imp 5264 18
imp 5265 18
all 5266
imp 5267 18
imp 5268 18
all 5269
imp 5270 18
imp 5271 18
all 5272
imp 5273 18
imp 5274 18
all 5275
imp 5276 18
imp 5277 18
all 5278
imp 5279 18
imp 5280 18
all 5281
imp 5282 18
imp 5283 18
all 5284
imp 5285 18
imp 5286 18
all 5287
imp 5288 18
imp 5289 18
all 5290
imp 5291 18
imp 5292 18
all 5293
imp 5294 18
= 44 2482
imp 5296 18
all 5297
imp 5298 18
imp 5299 3475
imp 5300 18
imp 5301 18
imp 2998 5302
imp 5303 18
imp 5304 18
all 5305
imp 5306 18
imp 5307 18
all 5308
imp 5309 18
imp 5310 18
all 5311
imp 5312 18
imp 5313 18
all 5314
imp 5315 18
imp 5316 18
all 5317
imp 5318 18
imp 5319 18
all 5320
imp 5321 18
imp 5322 18
all 5323
imp 5324 18
imp 5325 18
all 5326
imp 5327 18
imp 5328 18
all 5329
imp 5330 18
imp 5331 18
all 5332
imp 5333 18
imp 5334 18
all 5335
imp 5336 18
imp 5337 18
all 5338
imp 5339 18
imp 5340 18
all 5341
imp 5342 18
imp 5343 18
all 5344
imp 5345 18
imp 5346 18
all 5347
imp 5348 18
imp 5349 18
all 5350
imp 5351 18
imp 5352 18
all 5353
imp 5354 18
imp 5355 18
all 5356
imp 5357 18
imp 5358 18
all 5359
imp 5360 18
imp 5361 18
all 5362
imp 5363 18
imp 5364 18
all 5365
imp 5366 18
imp 5367 18
all 5368
imp 5369 18
imp 5370 18
all 5371
imp 5372 18
imp 5373 18
all 5374
imp 5375 18
imp 5376 18
all 5377
imp 5378 18
imp 5379 18
all 5380
imp 5381 18
imp 5382 18
all 5383
imp 5384 18
imp 5385 18
all 5386
imp 5387 18
imp 5388 18
all 5389
imp 5390 18
= 44 2462
imp 5392 18
all 5393
imp 5394 18
imp 5395 3475
imp 5396 18
imp 5397 18
imp 2998 5398
imp 5399 18
imp 5400 18
all 5401
imp 5402 18
imp 5403 18
all 5404
imp 5405 18
imp 5406 18
all 5407
imp 5408 18
imp 5409 18
all 5410
imp 5411 18
imp 5412 18
all 5413
imp 5414 18
imp 5415 18
all 5416
imp 5417 18
imp 5418 18
all 5419
imp 5420 18
imp 5421 18
all 5422
imp 5423 18
imp 5424 18
all 5425
imp 5426 18
imp 5427 18
all 5428
imp 5429 18
imp 5430 18
all 5431
imp 5432 18
imp 5433 18
all 5434
imp 5435 18
imp 5436 18
all 5437
imp 5438 18
imp 5439 18
all 5440
imp 5441 18
imp 5442 18
all 5443
imp 5444 18
imp 5445 18
all 5446
imp 5447 18
imp 5448 18
all 5449
imp 5450 18
imp 5451 18
all 5452
imp 5453 18
imp 5454 18
all 5455
imp 5456 18
imp 5457 18
all 5458
imp 5459 18
imp 5460 18
all 5461
imp 5462 18
imp 5463 18
all 5464
imp 5465 18
imp 5466 18
all 5467
imp 5468 18
imp 5469 18
all 5470
imp 5471 18
imp 5472 18
all 5473
imp 5474 18
imp 5475 18
all 5476
imp 5477 18
imp 5478 18
all 5479
imp 5480 18
imp 5481 18
all 5482
imp 5483 18
imp 5484 18
all 5485
imp 5486 18
= 44 1622
imp 5488 18
all 5489
imp 5490 18
imp 5491 3475
imp 5492 18
imp 5493 18
imp 2998 5494
imp 5495 18
imp 5496 18
all 5497
imp 5498 18
imp 5499 18
all 5500
imp 5501 18
imp 5502 18
all 5503
imp 5504 18
imp 5505 18
all 5506
imp 5507 18
imp 5508 18
all 5509
imp 5510 18
imp 5511 18
all 5512
imp 5513 18
imp 5514 18
all 5515
imp 5516 18
imp 5517 18
all 5518
imp 5519 18
imp 5520 18
all 5521
imp 5522 18
imp 5523 18
all 5524
imp 5525 18
imp 5526 18
all 5527
imp 5528 18
imp 5529 18
all 5530
imp 5531 18
imp 5532 18
all 5533
imp 5534 18
imp 5535 18
all 5536
imp 5537 18
imp 5538 18
all 5539
imp 5540 18
imp 5541 18
all 5542
imp 5543 18
imp 5544 18
all 5545
imp 5546 18
imp 5547 18
all 5548
imp 5549 18
imp 5550 18
all 5551
imp 5552 18
imp 5553 18
all 5554
imp 5555 18
imp 5556 18
all 5557
imp 5558 18
imp 5559 18
all 5560
imp 5561 18
imp 5562 18
all 5563
imp 5564 18
imp 5565 18
all 5566
imp 5567 18
imp 5568 18
all 5569
imp 5570 18
imp 5571 18
all 5572
imp 5573 18
imp 5574 18
all 5575
imp 5576 18
imp 5577 18
all 5578
imp 5579 18
imp 5580 18
all 5581
imp 5582 18
= 44 1624
imp 5584 18
all 5585
imp 5586 18
imp 5587 3475
imp 5588 18
imp 5589 18
imp 2998 5590
imp 5591 18
imp 5592 18
all 5593
imp 5594 18
imp 5595 18
all 5596
imp 5597 18
imp 5598 18
all 5599
imp 5600 18
imp 5601 18
all 5602
imp 5603 18
imp 5604 18
all 5605
imp 5606 18
imp 5607 18
all 5608
imp 5609 18
imp 5610 18
all 5611
imp 5612 18
imp 5613 18
all 5614
imp 5615 18
imp 5616 18
all 5617
imp 5618 18
imp 5619 18
all 5620
imp 5621 18
imp 5622 18
all 5623
imp 5624 18
imp 5625 18
all 5626
imp 5627 18
imp 5628 18
all 5629
imp 5630 18
imp 5631 18
all 5632
imp 5633 18
imp 5634 18
all 5635
imp 5636 18
imp 5637 18
all 5638
imp 5639 18
imp 5640 18
all 5641
imp 5642 18
imp 5643 18
all 5644
imp 5645 18
imp 5646 18
all 5647
imp 5648 18
imp 5649 18
all 5650
imp 5651 18
imp 5652 18
all 5653
imp 5654 18
imp 5655 18
all 5656
imp 5657 18
imp 5658 18
all 5659
imp 5660 18
imp 5661 18
all 5662
imp 5663 18
imp 5664 18
all 5665
imp 5666 18
imp 5667 18
all 5668
imp 5669 18
imp 5670 18
all 5671
imp 5672 18
imp 5673 18
all 5674
imp 5675 18
imp 5676 18
all 5677
imp 5678 18
= 44 1617
imp 5680 18
all 5681
imp 5682 18
imp 5683 3475
imp 5684 18
imp 5685 18
imp 2998 5686
imp 5687 18
imp 5688 18
all 5689
imp 5690 18
imp 5691 18
all 5692
imp 5693 18
imp 5694 18
all 5695
imp 5696 18
imp 5697 18
all 5698
imp 5699 18
imp 5700 18
all 5701
imp 5702 18
imp 5703 18
all 5704
imp 5705 18
imp 5706 18
all 5707
imp 5708 18
imp 5709 18
all 5710
imp 5711 18
imp 5712 18
all 5713
imp 5714 18
imp 5715 18
all 5716
imp 5717 18
imp 5718 18
all 5719
imp 5720 18
imp 5721 18
all 5722
imp 5723 18
imp 5724 18
all 5725
imp 5726 18
imp 5727 18
all 5728
imp 5729 18
imp 5730 18
all 5731
imp 5732 18
imp 5733 18
all 5734
imp 5735 18
imp 5736 18
all 5737
imp 5738 18
imp 5739 18
all 5740
imp 5741 18
imp 5742 18
all 5743
imp 5744 18
imp 5745 18
all 5746
imp 5747 18
imp 5748 18
all 5749
imp 5750 18
imp 5751 18
all 5752
imp 5753 18
imp 5754 18
all 5755
imp 5756 18
imp 5757 18
all 5758
imp 5759 18
imp 5760 18
all 5761
imp 5762 18
imp 5763 18
all 5764
imp 5765 18
imp 5766 18
all 5767
imp 5768 18
imp 5769 18
all 5770
imp 5771 18
imp 5772 18
all 5773
imp 5774 18
= 44 1619
imp 5776 18
all 5777
imp 5778 18
imp 5779 3475
imp 5780 18
imp 5781 18
imp 2998 5782
imp 5783 18
imp 5784 18
all 5785
imp 5786 18
imp 5787 18
all 5788
imp 5789 18
imp 5790 18
all 5791
imp 5792 18
imp 5793 18
all 5794
imp 5795 18
imp 5796 18
all 5797
imp 5798 18
imp 5799 18
all 5800
imp 5801 18
imp 5802 18
all 5803
imp 5804 18
imp 5805 18
all 5806
imp 5807 18
imp 5808 18
all 5809
imp 5810 18
imp 5811 18
all 5812
imp 5813 18
imp 5814 18
all 5815
imp 5816 18
imp 5817 18
all 5818
imp 5819 18
imp 5820 18
all 5821
imp 5822 18
imp 5823 18
all 5824
imp 5825 18
imp 5826 18
all 5827
imp 5828 18
imp 5829 18
all 5830
imp 5831 18
imp 5832 18
all 5833
imp 5834 18
imp 5835 18
all 5836
imp 5837 18
imp 5838 18
all 5839
imp 5840 18
imp 5841 18
all 5842
imp 5843 18
imp 5844 18
all 5845
imp 5846 18
imp 5847 18
all 5848
imp 5849 18
imp 5850 18
all 5851
imp 5852 18
imp 5853 18
all 5854
imp 5855 18
imp 5856 18
all 5857
imp 5858 18
imp 5859 18
all 5860
imp 5861 18
imp 5862 18
all 5863
imp 5864 18
imp 5865 18
all 5866
imp 5867 18
imp 5868 18
all 5869
imp 5870 18
= 44 1697
imp 5872 18
all 5873
imp 5874 18
imp 5875 3475
imp 5876 18
imp 5877 18
imp 2998 5878
imp 5879 18
imp 5880 18
all 5881
imp 5882 18
imp 5883 18
all 5884
imp 5885 18
imp 5886 18
all 5887
imp 5888 18
imp 5889 18
all 5890
imp 5891 18
imp 5892 18
all 5893
imp 5894 18
imp 5895 18
all 5896
imp 5897 18
imp 5898 18
all 5899
imp 5900 18
imp 5901 18
all 5902
imp 5903 18
imp 5904 18
all 5905
imp 5906 18
imp 5907 18
all 5908
imp 5909 18
imp 5910 18
all 5911
imp 5912 18
imp 5913 18
all 5914
imp 5915 18
imp 5916 18
all 5917
imp 5918 18
imp 5919 18
all 5920
imp 5921 18
imp 5922 18
all 5923
imp 5924 18
imp 5925 18
all 5926
imp 5927 18
imp 5928 18
all 5929
imp 5930 18
imp 5931 18
all 5932
imp 5933 18
imp 5934 18
all 5935
imp 5936 18
imp 5937 18
all 5938
imp 5939 18
imp 5940 18
all 5941
imp 5942 18
imp 5943 18
all 5944
imp 5945 18
imp 5946 18
all 5947
imp 5948 18
imp 5949 18
all 5950
imp 5951 18
imp 5952 18
all 5953
imp 5954 18
imp 5955 18
all 5956
imp 5957 18
imp 5958 18
all 5959
imp 5960 18
imp 5961 18
all 5962
imp 5963 18
imp 5964 18
all 5965
imp 5966 18
= 44 1695
imp 5968 18
all 5969
imp 5970 18
imp 5971 3475
imp 5972 18
imp 5973 18
imp 2998 5974
imp 5975 18
imp 5976 18
all 5977
imp 5978 18
imp 5979 18
all 5980
imp 5981 18
imp 5982 18
all 5983
imp 5984 18
imp 5985 18
all 5986
imp 5987 18
imp 5988 18
all 5989
imp 5990 18
imp 5991 18
all 5992
imp 5993 18
imp 5994 18
all 5995
imp 5996 18
imp 5997 18
all 5998
imp 5999 18
imp 6000 18
all 6001
imp 6002 18
imp 6003 18
all 6004
imp 6005 18
imp 6006 18
all 6007
imp 6008 18
imp 6009 18
all 6010
imp 6011 18
imp 6012 18
all 6013
imp 6014 18
imp 6015 18
all 6016
imp 6017 18
imp 6018 18
all 6019
imp 6020 18
imp 6021 18
all 6022
imp 6023 18
imp 6024 18
all 6025
imp 6026 18
imp 6027 18
all 6028
imp 6029 18
imp 6030 18
all 6031
imp 6032 18
imp 6033 18
all 6034
imp 6035 18
imp 6036 18
all 6037
imp 6038 18
imp 6039 18
all 6040
imp 6041 18
imp 6042 18
all 6043
imp 6044 18
imp 6045 18
all 6046
imp 6047 18
imp 6048 18
all 6049
imp 6050 18
imp 6051 18
all 6052
imp 6053 18
imp 6054 18
all 6055
imp 6056 18
imp 6057 18
all 6058
imp 6059 18
imp 6060 18
all 6061
imp 6062 18
= 44 1692
imp 6064 18
all 6065
imp 6066 18
imp 6067 3475
imp 6068 18
imp 6069 18
imp 2998 6070
imp 6071 18
imp 6072 18
all 6073
imp 6074 18
imp 6075 18
all 6076
imp 6077 18
imp 6078 18
all 6079
imp 6080 18
imp 6081 18
all 6082
imp 6083 18
imp 6084 18
all 6085
imp 6086 18
imp 6087 18
all 6088
imp 6089 18
imp 6090 18
all 6091
imp 6092 18
imp 6093 18
all 6094
imp 6095 18
imp 6096 18
all 6097
imp 6098 18
imp 6099 18
all 6100
imp 6101 18
imp 6102 18
all 6103
imp 6104 18
imp 6105 18
all 6106
imp 6107 18
imp 6108 18
all 6109
imp 6110 18
imp 6111 18
all 6112
imp 6113 18
imp 6114 18
all 6115
imp 6116 18
imp 6117 18
all 6118
imp 6119 18
imp 6120 18
all 6121
imp 6122 18
imp 6123 18
all 6124
imp 6125 18
imp 6126 18
all 6127
imp 6128 18
imp 6129 18
all 6130
imp 6131 18
imp 6132 18
all 6133
imp 6134 18
imp 6135 18
all 6136
imp 6137 18
imp 6138 18
all 6139
imp 6140 18
imp 6141 18
all 6142
imp 6143 18
imp 6144 18
all 6145
imp 6146 18
imp 6147 18
all 6148
imp 6149 18
imp 6150 18
all 6151
imp 6152 18
imp 6153 18
all 6154
imp 6155 18
imp 6156 18
all 6157
imp 6158 18
= 44 1690
imp 6160 18
all 6161
imp 6162 18
imp 6163 3475
imp 6164 18
imp 6165 18
imp 2998 6166
imp 6167 18
imp 6168 18
all 6169
imp 6170 18
imp 6171 18
all 6172
imp 6173 18
imp 6174 18
all 6175
imp 6176 18
imp 6177 18
all 6178
imp 6179 18
imp 6180 18
all 6181
imp 6182 18
imp 6183 18
all 6184
imp 6185 18
imp 6186 18
all 6187
imp 6188 18
imp 6189 18
all 6190
imp 6191 18
imp 6192 18
all 6193
imp 6194 18
imp 6195 18
all 6196
imp 6197 18
imp 6198 18
all 6199
imp 6200 18
imp 6201 18
all 6202
imp 6203 18
imp 6204 18
all 6205
imp 6206 18
imp 6207 18
all 6208
imp 6209 18
imp 6210 18
all 6211
imp 6212 18
imp 6213 18
all 6214
imp 6215 18
imp 6216 18
all 6217
imp 6218 18
imp 6219 18
all 6220
imp 6221 18
imp 6222 18
all 6223
imp 6224 18
imp 6225 18
all 6226
imp 6227 18
imp 6228 18
all 6229
imp 6230 18
imp 6231 18
all 6232
imp 6233 18
imp 6234 18
all 6235
imp 6236 18
imp 6237 18
all 6238
imp 6239 18
imp 6240 18
all 6241
imp 6242 18
imp 6243 18
all 6244
imp 6245 18
imp 6246 18
all 6247
imp 6248 18
imp 6249 18
all 6250
imp 6251 18
imp 6252 18
all 6253
imp 6254 18
v n60
= 44 6256
imp 6257 18
all 6258
imp 6259 18
imp 6260 3475
imp 6261 18
imp 6262 18
imp 2998 6263
imp 6264 18
imp 6265 18
all 6266
imp 6267 18
imp 6268 18
all 6269
imp 6270 18
imp 6271 18
all 6272
imp 6273 18
imp 6274 18
all 6275
imp 6276 18
imp 6277 18
all 6278
imp 6279 18
imp 6280 18
all 6281
imp 6282 18
imp 6283 18
all 6284
imp 6285 18
imp 6286 18
all 6287
imp 6288 18
imp 6289 18
all 6290
imp 6291 18
imp 6292 18
all 6293
imp 6294 18
imp 6295 18
all 6296
imp 6297 18
imp 6298 18
all 6299
imp 6300 18
imp 6301 18
all 6302
imp 6303 18
imp 6304 18
all 6305
imp 6306 18
imp 6307 18
all 6308
imp 6309 18
imp 6310 18
all 6311
imp 6312 18
imp 6313 18
all 6314
imp 6315 18
imp 6316 18
all 6317
imp 6318 18
imp 6319 18
all 6320
imp 6321 18
imp 6322 18
all 6323
imp 6324 18
imp 6325 18
all 6326
imp 6327 18
imp 6328 18
all 6329
imp 6330 18
imp 6331 18
all 6332
imp 6333 18
imp 6334 18
all 6335
imp 6336 18
imp 6337 18
all 6338
imp 6339 18
imp 6340 18
all 6341
imp 6342 18
imp 6343 18
all 6344
imp 6345 18
imp 6346 18
all 6347
imp 6348 18
imp 6349 18
all 6350
imp 6351 18
v n61
= 44 6353
imp 6354 18
all 6355
imp 6356 18
imp 6357 3475
imp 6358 18
imp 6359 18
imp 2998 6360
imp 6361 18
imp 6362 18
all 6363
imp 6364 18
imp 6365 18
all 6366
imp 6367 18
imp 6368 18
all 6369
imp 6370 18
imp 6371 18
all 6372
imp 6373 18
imp 6374 18
all 6375
imp 6376 18
imp 6377 18
all 6378
imp 6379 18
imp 6380 18
all 6381
imp 6382 18
imp 6383 18
all 6384
imp 6385 18
imp 6386 18
all 6387
imp 6388 18
imp 6389 18
all 6390
imp 6391 18
imp 6392 18
all 6393
imp 6394 18
imp 6395 18
all 6396
imp 6397 18
imp 6398 18
all 6399
imp 6400 18
imp 6401 18
all 6402
imp 6403 18
imp 6404 18
all 6405
imp 6406 18
imp 6407 18
all 6408
imp 6409 18
imp 6410 18
all 6411
imp 6412 18
imp 6413 18
all 6414
imp 6415 18
imp 6416 18
all 6417
imp 6418 18
imp 6419 18
all 6420
imp 6421 18
imp 6422 18
all 6423
imp 6424 18
imp 6425 18
all 6426
imp 6427 18
imp 6428 18
all 6429
imp 6430 18
imp 6431 18
all 6432
imp 6433 18
imp 6434 18
all 6435
imp 6436 18
imp 6437 18
all 6438
imp 6439 18
imp 6440 18
all 6441
imp 6442 18
imp 6443 18
all 6444
imp 6445 18
imp 6446 18
all 6447
imp 6448 18
v n62
= 44 6450
imp 6451 18
all 6452
imp 6453 18
imp 6454 3475
imp 6455 18
imp 6456 18
imp 2998 6457
imp 6458 18
imp 6459 18
all 6460
imp 6461 18
imp 6462 18
all 6463
imp 6464 18
imp 6465 18
all 6466
imp 6467 18
imp 6468 18
all 6469
imp 6470 18
imp 6471 18
all 6472
imp 6473 18
imp 6474 18
all 6475
imp 6476 18
imp 6477 18
all 6478
imp 6479 18
imp 6480 18
all 6481
imp 6482 18
imp 6483 18
all 6484
imp 6485 18
imp 6486 18
all 6487
imp 6488 18
imp 6489 18
all 6490
imp 6491 18
imp 6492 18
all 6493
imp 6494 18
imp 6495 18
all 6496
imp 6497 18
imp 6498 18
all 6499
imp 6500 18
imp 6501 18
all 6502
imp 6503 18
imp 6504 18
all 6505
imp 6506 18
imp 6507 18
all 6508
imp 6509 18
imp 6510 18
all 6511
imp 6512 18
imp 6513 18
all 6514
imp 6515 18
imp 6516 18
all 6517
imp 6518 18
imp 6519 18
all 6520
imp 6521 18
imp 6522 18
all 6523
imp 6524 18
imp 6525 18
all 6526
imp 6527 18
imp 6528 18
all 6529
imp 6530 18
imp 6531 18
all 6532
imp 6533 18
imp 6534 18
all 6535
imp 6536 18
imp 6537 18
all 6538
imp 6539 18
imp 6540 18
all 6541
imp 6542 18
imp 6543 18
all 6544
imp 6545 18
v n63
= 44 6547
imp 6548 18
all 6549
imp 6550 18
imp 6551 3475
imp 6552 18
imp 6553 18
imp 2998 6554
imp 6555 18
imp 6556 18
all 6557
imp 6558 18
imp 6559 18
all 6560
imp 6561 18
imp 6562 18
all 6563
imp 6564 18
imp 6565 18
all 6566
imp 6567 18
imp 6568 18
all 6569
imp 6570 18
imp 6571 18
all 6572
imp 6573 18
imp 6574 18
all 6575
imp 6576 18
imp 6577 18
all 6578
imp 6579 18
imp 6580 18
all 6581
imp 6582 18
imp 6583 18
all 6584
imp 6585 18
imp 6586 18
all 6587
imp 6588 18
imp 6589 18
all 6590
imp 6591 18
imp 6592 18
all 6593
imp 6594 18
imp 6595 18
all 6596
imp 6597 18
imp 6598 18
all 6599
imp 6600 18
imp 6601 18
all 6602
imp 6603 18
imp 6604 18
all 6605
imp 6606 18
imp 6607 18
all 6608
imp 6609 18
imp 6610 18
all 6611
imp 6612 18
imp 6613 18
all 6614
imp 6615 18
imp 6616 18
all 6617
imp 6618 18
imp 6619 18
all 6620
imp 6621 18
imp 6622 18
all 6623
imp 6624 18
imp 6625 18
all 6626
imp 6627 18
imp 6628 18
all 6629
imp 6630 18
imp 6631 18
all 6632
imp 6633 18
imp 6634 18
all 6635
imp 6636 18
imp 6637 18
all 6638
imp 6639 18
imp 6640 18
all 6641
imp 6642 18
v n64
= 44 6644
imp 6645 18
all 6646
imp 6647 18
imp 6648 3475
imp 6649 18
imp 6650 18
imp 2998 6651
imp 6652 18
imp 6653 18
all 6654
imp 6655 18
imp 6656 18
all 6657
imp 6658 18
imp 6659 18
all 6660
imp 6661 18
imp 6662 18
all 6663
imp 6664 18
imp 6665 18
all 6666
imp 6667 18
imp 6668 18
all 6669
imp 6670 18
imp 6671 18
all 6672
imp 6673 18
imp 6674 18
all 6675
imp 6676 18
imp 6677 18
all 6678
imp 6679 18
imp 6680 18
all 6681
imp 6682 18
imp 6683 18
all 6684
imp 6685 18
imp 6686 18
all 6687
imp 6688 18
imp 6689 18
all 6690
imp 6691 18
imp 6692 18
all 6693
imp 6694 18
imp 6695 18
all 6696
imp 6697 18
imp 6698 18
all 6699
imp 6700 18
imp 6701 18
all 6702
imp 6703 18
imp 6704 18
all 6705
imp 6706 18
imp 6707 18
all 6708
imp 6709 18
imp 6710 18
all 6711
imp 6712 18
imp 6713 18
all 6714
imp 6715 18
imp 6716 18
all 6717
imp 6718 18
imp 6719 18
all 6720
imp 6721 18
imp 6722 18
all 6723
imp 6724 18
imp 6725 18
all 6726
imp 6727 18
imp 6728 18
all 6729
imp 6730 18
imp 6731 18
all 6732
imp 6733 18
imp 6734 18
all 6735
imp 6736 18
imp 6737 18
all 6738
imp 6739 18
v n65
= 44 6741
imp 6742 18
all 6743
imp 6744 18
imp 6745 3475
imp 6746 18
imp 6747 18
imp 2998 6748
imp 6749 18
imp 6750 18
all 6751
imp 6752 18
imp 6753 18
all 6754
imp 6755 18
imp 6756 18
all 6757
imp 6758 18
imp 6759 18
all 6760
imp 6761 18
imp 6762 18
all 6763
imp 6764 18
imp 6765 18
all 6766
imp 6767 18
imp 6768 18
all 6769
imp 6770 18
imp 6771 18
all 6772
imp 6773 18
imp 6774 18
all 6775
imp 6776 18
imp 6777 18
all 6778
imp 6779 18
imp 6780 18
all 6781
imp 6782 18
imp 6783 18
all 6784
imp 6785 18
imp 6786 18
all 6787
imp 6788 18
imp 6789 18
all 6790
imp 6791 18
imp 6792 18
all 6793
imp 6794 18
imp 6795 18
all 6796
imp 6797 18
imp 6798 18
all 6799
imp 6800 18
imp 6801 18
all 6802
imp 6803 18
imp 6804 18
all 6805
imp 6806 18
imp 6807 18
all 6808
imp 6809 18
imp 6810 18
all 6811
imp 6812 18
imp 6813 18
all 6814
imp 6815 18
imp 6816 18
all 6817
imp 6818 18
imp 6819 18
all 6820
imp 6821 18
imp 6822 18
all 6823
imp 6824 18
imp 6825 18
all 6826
imp 6827 18
imp 6828 18
all 6829
imp 6830 18
imp 6831 18
all 6832
imp 6833 18
imp 6834 18
all 6835
imp 6836 18
v n66
= 44 6838
imp 6839 18
all 6840
imp 6841 18
imp 6842 3475
imp 6843 18
imp 6844 18
imp 2998 6845
imp 6846 18
imp 6847 18
all 6848
imp 6849 18
imp 6850 18
all 6851
imp 6852 18
imp 6853 18
all 6854
imp 6855 18
imp 6856 18
all 6857
imp 6858 18
imp 6859 18
all 6860
imp 6861 18
imp 6862 18
all 6863
imp 6864 18
imp 6865 18
all 6866
imp 6867 18
imp 6868 18
all 6869
imp 6870 18
imp 6871 18
all 6872
imp 6873 18
imp 6874 18
all 6875
imp 6876 18
imp 6877 18
all 6878
imp 6879 18
imp 6880 18
all 6881
imp 6882 18
imp 6883 18
all 6884
imp 6885 18
imp 6886 18
all 6887
imp 6888 18
imp 6889 18
all 6890
imp 6891 18
imp 6892 18
all 6893
imp 6894 18
imp 6895 18
all 6896
imp 6897 18
imp 6898 18
all 6899
imp 6900 18
imp 6901 18
all 6902
imp 6903 18
imp 6904 18
all 6905
imp 6906 18
imp 6907 18
all 6908
imp 6909 18
imp 6910 18
all 6911
imp 6912 18
imp 6913 18
all 6914
imp 6915 18
imp 6916 18
all 6917
imp 6918 18
imp 6919 18
all 6920
imp 6921 18
imp 6922 18
all 6923
imp 6924 18
imp 6925 18
all 6926
imp 6927 18
imp 6928 18
all 6929
imp 6930 18
imp 6931 18
all 6932
imp 6933 18
* 13 1697
* 38 1619
+ 6935 6936
* 38 1617
* 13 1624
+ 6938 6939
+ 6937 6940
v n71
v n68
* 13 6943
v n67
* 14 6945
+ 6944 6946
* 13 6838
* 13 6741
+ 6948 6949
+ 6947 6950
+ 6942 6951
+ 6941 6952
* 38 1697
* 13 1619
+ 6954 6955
* 13 1617
* 38 1624
+ 6957 6958
+ 6956 6959
v n72
* 14 6943
* 13 6945
+ 6962 6963
+ 6964 6950
+ 6961 6965
+ 6960 6966
= 6953 6967
+ 6959 6937
+ 6969 6940
v n69
* 14 6741
+ 6948 6972
+ 6944 6963
+ 6973 6974
+ 6975 6950
+ 6971 6976
+ 6970 6977
+ 6940 6956
+ 6979 6959
v n70
* 14 6838
+ 6982 6949
+ 6983 6974
+ 6984 6950
+ 6981 6985
+ 6980 6986
= 6978 6987
imp 6988 18
imp 6968 6989
imp 6990 18
* 13 1622
* 14 2462
+ 6992 6993
* 13 2482
* 14 2475
+ 6995 6996
+ 6994 6997
+ 6974 6983
+ 6942 6999
+ 6998 7000
* 14 1622
* 13 2462
+ 7002 7003
* 14 2482
* 13 2475
+ 7005 7006
+ 7004 7007
+ 6974 6973
+ 6961 7009
+ 7008 7010
= 7001 7011
+ 6997 7004
+ 7013 6997
+ 6950 6947
+ 7015 6983
+ 6971 7016
+ 7014 7017
+ 7007 6994
+ 7019 7007
+ 6950 6964
+ 7021 6973
+ 6981 7022
+ 7020 7023
= 7018 7024
imp 7025 18
imp 7012 7026
imp 7027 18
* 13 2561
* 14 1667
+ 7029 7030
* 13 1665
* 14 1672
+ 7032 7033
+ 7031 7034
+ 6964 6973
+ 6942 7036
+ 7035 7037
* 14 2561
* 13 1667
+ 7039 7040
* 14 1665
* 13 1672
+ 7042 7043
+ 7041 7044
+ 6947 6983
+ 6961 7046
+ 7045 7047
= 7038 7048
+ 7034 7041
+ 7050 7034
+ 6983 6964
+ 7052 6973
+ 6971 7053
+ 7051 7054
+ 7044 7031
+ 7056 7044
+ 6973 6947
+ 7058 6983
+ 6981 7059
+ 7057 7060
= 7055 7061
imp 7062 18
imp 7049 7063
imp 7064 18
* 13 1670
* 13 970
+ 7066 7067
* 32 972
* 13 975
+ 7069 7070
+ 7068 7071
+ 7072 6547
* 13 972
* 32 975
+ 7074 7075
+ 7068 7076
+ 7077 6644
= 7073 7078
+ 7074 7070
* 32 970
+ 7066 7081
+ 7080 7082
+ 7083 7071
+ 7084 6353
* 32 1670
+ 7086 7067
+ 7080 7087
+ 7088 7076
+ 7089 6450
= 7085 7090
imp 7091 18
imp 7079 7092
imp 7093 18
* 2561 2561
+ 7095 1969
+ 1999 1995
+ 7096 7097
+ 7098 6
* 1667 2561
* 2561 1667
+ 7100 7101
+ 1970 1980
+ 7102 7103
+ 7104 5
= 7099 7105
* 2561 1665
+ 7107 1986
* 1665 2561
+ 7109 1989
+ 7108 7110
+ 7111 7097
+ 7112 15
* 2561 1672
+ 1978 7114
* 1672 2561
+ 7116 1977
+ 7115 7117
+ 7118 7103
+ 7119 30
= 7113 7120
imp 7121 18
imp 7106 7122
imp 7123 18
* 5 2561
+ 7125 2016
+ 2029 2019
+ 7126 7127
+ 7128 970
* 6 2561
+ 7130 2008
+ 2038 2011
+ 7131 7132
+ 7133 1670
= 7129 7134
+ 2017 2034
* 30 2561
+ 7137 2037
+ 7136 7138
+ 7139 7127
+ 7140 975
+ 2009 2025
* 15 2561
+ 7143 2028
+ 7142 7144
+ 7145 7132
+ 7146 972
= 7141 7147
imp 7148 18
imp 7135 7149
imp 7150 18
imp 7151 18
imp 7124 7152
imp 7153 18
imp 7154 18
all 7155
imp 7156 18
imp 7157 18
all 7158
imp 7159 18
imp 7160 18
all 7161
imp 7162 18
imp 7163 18
all 7164
imp 7165 18
* 1622 2561
* 2462 1667
+ 7167 7168
* 2475 1665
* 2482 1672
+ 7170 7171
+ 7169 7172
* 1697 7173
* 2462 2561
* 1622 1667
+ 7175 7176
* 2482 1665
* 2475 1672
+ 7178 7179
+ 7177 7180
* 1619 7181
+ 7174 7182
* 1622 1665
* 2462 1672
+ 7184 7185
* 2482 2561
* 2475 1667
+ 7187 7188
+ 7186 7189
+ 7190 7172
* 1624 7191
* 2462 1665
* 1622 1672
+ 7193 7194
* 2475 2561
* 2482 1667
+ 7196 7197
+ 7195 7198
+ 7199 7180
* 1617 7200
+ 7192 7201
+ 7183 7202
* 1690 232
* 6256 234
+ 7204 7205
* 1692 237
* 1695 239
+ 7207 7208
+ 7206 7209
+ 7203 7210
* 1619 7173
* 1697 7181
+ 7212 7213
* 1617 7191
* 1624 7200
+ 7215 7216
+ 7214 7217
* 6256 232
* 1690 234
+ 7219 7220
* 1695 237
* 1692 239
+ 7222 7223
+ 7221 7224
+ 7218 7225
= 7211 7226
* 1697 7191
* 1619 7200
+ 7228 7229
* 1617 7173
* 1624 7181
+ 7231 7232
+ 7230 7233
+ 7234 7202
* 1690 237
* 6256 239
+ 7236 7237
* 1695 232
* 1692 234
+ 7239 7240
+ 7238 7241
+ 7242 7209
+ 7235 7243
* 1619 7191
* 1697 7200
+ 7245 7246
* 1624 7173
* 1617 7181
+ 7248 7249
+ 7247 7250
+ 7251 7217
* 6256 237
* 1690 239
+ 7253 7254
* 1692 232
* 1695 234
+ 7256 7257
+ 7255 7258
+ 7259 7224
+ 7252 7260
= 7244 7261
imp 7262 18
imp 7227 7263
imp 7264 18
+ 893 1619
+ 901 1697
= 7266 7267
+ 905 1624
+ 908 1617
= 7269 7270
imp 7271 18
imp 7268 7272
imp 7273 18
imp 7274 18
all 7275
imp 7276 18
imp 7277 18
all 7278
imp 7279 18
imp 7280 18
all 7281
imp 7282 18
imp 7283 18
all 7284
imp 7285 18
imp 7286 18
+ 893 2462
+ 901 1622
= 7288 7289
+ 905 2475
+ 908 2482
= 7291 7292
imp 7293 18
imp 7290 7294
imp 7295 18
imp 7296 18
all 7297
imp 7298 18
imp 7299 18
all 7300
imp 7301 18
imp 7302 18
all 7303
imp 7304 18
imp 7305 18
all 7306
imp 7307 18
imp 7308 18
* 166 6644
* 1 6547
+ 7310 7311
* 0 6450
* 9 6353
+ 7313 7314
+ 7312 7315
* 5 6256
* 6 1690
+ 7317 7318
* 15 1692
* 30 1695
+ 7320 7321
+ 7319 7322
+ 7316 7323
+ 7324 13
* 1 6644
* 166 6547
+ 7326 7327
* 9 6450
* 0 6353
+ 7329 7330
+ 7328 7331
* 6 6256
* 5 1690
+ 7333 7334
* 30 1692
* 15 1695
+ 7336 7337
+ 7335 7338
+ 7332 7339
+ 7340 14
= 7325 7341
* 166 6450
* 1 6353
+ 7343 7344
* 9 6644
* 0 6547
+ 7346 7347
+ 7345 7348
+ 7349 7315
* 5 1692
* 6 1695
+ 7351 7352
* 30 6256
* 15 1690
+ 7354 7355
+ 7353 7356
+ 7357 7322
+ 7350 7358
+ 7359 13
* 1 6450
* 166 6353
+ 7361 7362
* 0 6644
* 9 6547
+ 7364 7365
+ 7363 7366
+ 7367 7331
* 6 1692
* 5 1695
+ 7369 7370
* 15 6256
* 30 1690
+ 7372 7373
+ 7371 7374
+ 7375 7338
+ 7368 7376
+ 7377 13
= 7360 7378
imp 7379 18
imp 7342 7380
imp 7381 18
imp 7382 18
all 7383
imp 7384 18
imp 7385 18
all 7386
imp 7387 18
imp 7388 18
all 7389
imp 7390 18
imp 7391 18
all 7392
imp 7393 18
imp 7394 18
all 7395
imp 7396 18
imp 7397 18
all 7398
imp 7399 18
imp 7400 18
all 7401
imp 7402 18
imp 7403 18
all 7404
imp 7405 18
* 5 1697
+ 7407 1838
+ 1851 1841
+ 7408 7409
+ 7316 7410
+ 7411 13
* 6 1697
+ 7413 1830
+ 1860 1833
+ 7414 7415
+ 7332 7416
+ 7417 14
= 7412 7418
+ 1839 1856
* 30 1697
+ 7421 1859
+ 7420 7422
+ 7423 7409
+ 7350 7424
+ 7425 13
+ 1831 1847
* 15 1697
+ 7428 1850
+ 7427 7429
+ 7430 7415
+ 7368 7431
+ 7432 13
= 7426 7433
imp 7434 18
imp 7419 7435
imp 7436 18
imp 7437 18
all 7438
imp 7439 18
imp 7440 18
all 7441
imp 7442 18
imp 7443 18
all 7444
imp 7445 18
imp 7446 18
all 7447
imp 7448 18
imp 7449 18
all 7450
imp 7451 18
imp 7452 18
all 7453
imp 7454 18
imp 7455 18
all 7456
imp 7457 18
imp 7458 18
all 7459
imp 7460 18
* 166 6256
+ 7462 1710
+ 1731 1713
+ 7463 7464
+ 7465 7410
+ 7466 13
* 1 6256
+ 7468 1691
+ 1749 1696
+ 7469 7470
+ 7471 7416
+ 7472 14
= 7467 7473
+ 1711 1745
* 9 6256
+ 7476 1748
+ 7475 7477
+ 7478 7464
+ 7479 7424
+ 7480 13
+ 1693 1727
* 0 6256
+ 7483 1730
+ 7482 7484
+ 7485 7470
+ 7486 7431
+ 7487 13
= 7481 7488
imp 7489 18
imp 7474 7490
imp 7491 18
imp 7492 18
all 7493
imp 7494 18
imp 7495 18
all 7496
imp 7497 18
imp 7498 18
all 7499
imp 7500 18
imp 7501 18
all 7502
imp 7503 18
imp 7504 18
all 7505
imp 7506 18
imp 7507 18
all 7508
imp 7509 18
imp 7510 18
all 7511
imp 7512 18
imp 7513 18
all 7514
imp 7515 18
+ 1697 13
+ 1619 13
= 7517 7518
+ 1617 13
+ 1624 13
= 7520 7521
imp 7522 18
imp 7519 7523
imp 7524 18
imp 7525 18
+ 1622 13
+ 2462 13
= 7527 7528
+ 2482 13
+ 2475 13
= 7530 7531
imp 7532 18
imp 7529 7533
imp 7534 18
imp 7535 18
+ 2561 13
+ 1667 13
= 7537 7538
+ 1665 13
+ 1672 13
= 7540 7541
imp 7542 18
imp 7539 7543
imp 7544 18
imp 7545 18
imp 7546 18
imp 7536 7547
imp 7548 18
imp 7549 18
imp 7526 7550
imp 7551 18
imp 7552 18
imp 7516 7553
imp 7554 18
imp 7555 18
imp 7461 7556
imp 7557 18
imp 7558 18
imp 7406 7559
imp 7560 18
imp 7561 18
imp 7309 7562
imp 7563 18
imp 7564 18
imp 7287 7565
imp 7566 18
imp 7567 18
imp 7265 7568
imp 7569 18
imp 7570 18
imp 7166 7571
imp 7572 18
imp 7573 18
imp 7094 7574
imp 7575 18
imp 7576 18
imp 7065 7577
imp 7578 18
imp 7579 18
imp 7028 7580
imp 7581 18
imp 7582 18
imp 6991 7583
imp 7584 18
* 13 232
+ 7586 1435
+ 1436 1438
+ 7587 7588
+ 7589 5
* 14 232
+ 7591 1427
+ 1428 1430
+ 7592 7593
+ 7594 0
= 7590 7595
+ 7588 7592
+ 7597 7588
+ 7598 30
+ 7593 7587
+ 7600 7593
+ 7601 6
= 7599 7602
imp 7603 18
imp 7596 7604
imp 7605 18
imp 4531 793
imp 7607 18
imp 7608 18
imp 86 7609
imp 7610 18
imp 7611 18
imp 7606 7612
imp 7613 18
imp 7614 18
imp 761 7615
imp 7616 18
imp 7617 18
all 7618
imp 7619 18
imp 7620 18
all 7621
imp 7622 18
imp 7623 18
all 7624
imp 7625 18
imp 7626 18
all 7627
imp 7628 18
imp 7629 18
all 7630
* 6644 6644
* 6547 6547
+ 7632 7633
* 6547 6450
* 6644 6353
+ 7635 7636
+ 7634 7637
* 6450 6450
* 6353 6353
+ 7639 7640
+ 7638 7641
+ 7642 13
* 6547 6644
* 6644 6547
+ 7644 7645
* 6644 6450
* 6547 6353
+ 7647 7648
+ 7646 7649
* 6353 6450
* 6450 6353
+ 7651 7652
+ 7650 7653
+ 7654 285
= 7643 7655
imp 2316 18
imp 2278 7657
imp 7658 18
imp 7659 18
imp 2227 7660
imp 7661 18
* 6644 5
* 6547 6
+ 7663 7664
* 6353 30
* 6450 15
+ 7666 7667
+ 7665 7668
+ 7669 13
* 6547 5
* 6644 6
+ 7671 7672
* 6450 30
* 6353 15
+ 7674 7675
+ 7673 7676
+ 7677 14
= 7670 7678
* 6644 30
* 6547 15
+ 7680 7681
* 6450 5
* 6353 6
+ 7683 7684
+ 7682 7685
+ 7686 7668
+ 7687 13
* 6547 30
* 6644 15
+ 7689 7690
* 6353 5
* 6450 6
+ 7692 7693
+ 7691 7694
+ 7695 7676
+ 7696 13
= 7688 7697
imp 7698 18
imp 7679 7699
imp 7700 18
imp 7701 18
all 7702
imp 7703 18
imp 7704 18
all 7705
imp 7706 18
imp 7707 18
all 7708
imp 7709 18
imp 7710 18
all 7711
imp 7712 18
+ 6644 13
+ 6547 13
= 7714 7715
+ 6450 13
+ 6353 13
= 7717 7718
imp 7719 18
imp 7716 7720
imp 7721 18
imp 7722 18
+ 6741 13
= 7724 7714
= 7715 7717
imp 7726 18
imp 7725 7727
imp 7728 18
imp 7729 18
+ 285 13
= 7731 2570
= 2571 2573
imp 7733 18
imp 7732 7734
imp 7735 18
imp 7736 18
= 7521 7527
= 7528 7530
imp 7739 18
imp 7738 7740
imp 7741 18
imp 7742 18
= 7531 7537
= 7538 7540
imp 7745 18
imp 7744 7746
imp 7747 18
imp 7748 18
+ 7043 7066
+ 7081 7074
+ 7750 7751
+ 7752 6644
+ 7067 7069
+ 7750 7754
+ 7755 6741
= 7753 7756
+ 7067 7074
+ 7043 7086
+ 7758 7759
+ 7760 7751
+ 7761 6450
* 32 1672
+ 7763 7066
+ 7758 7764
+ 7765 7754
+ 7766 6547
= 7762 7767
imp 7768 18
imp 7757 7769
imp 7770 18
* 2475 2475
+ 7772 7095
+ 7773 1979
+ 7774 6
* 2561 2475
+ 7776 7196
+ 7777 1971
+ 7778 5
= 7775 7779
+ 7188 7107
* 1667 2475
+ 7782 7109
+ 7781 7783
+ 7784 1979
+ 7785 15
+ 7101 7170
* 1665 2475
+ 7788 7100
+ 7787 7789
+ 7790 1971
+ 7791 30
= 7786 7792
imp 7793 18
imp 7780 7794
imp 7795 18
* 5 2475
+ 7797 7130
+ 7798 2039
+ 7799 1670
* 6 2475
+ 7801 7125
+ 7802 2030
+ 7803 1672
= 7800 7804
* 30 2475
+ 7806 7143
+ 2010 7807
+ 7808 2039
+ 7809 972
* 15 2475
+ 7811 7137
+ 2018 7812
+ 7813 2030
+ 7814 970
= 7810 7815
imp 7816 18
imp 7805 7817
imp 7818 18
imp 7819 18
imp 7796 7820
imp 7821 18
imp 7822 18
all 7823
imp 7824 18
imp 7825 18
all 7826
imp 7827 18
imp 7828 18
all 7829
imp 7830 18
imp 7831 18
all 7832
imp 7833 18
* 6741 5
+ 7835 7672
+ 7674 7681
+ 7836 7837
+ 7838 13
* 6741 6
+ 7663 7840
+ 7689 7667
+ 7841 7842
+ 7843 14
= 7839 7844
* 6741 30
+ 7846 7690
+ 7671 7693
+ 7847 7848
+ 7849 7837
+ 7850 13
* 6741 15
+ 7680 7852
+ 7683 7664
+ 7853 7854
+ 7855 7842
+ 7856 13
= 7851 7857
imp 7858 18
imp 7845 7859
imp 7860 18
imp 7861 18
all 7862
imp 7863 18
imp 7864 18
all 7865
imp 7866 18
imp 7867 18
all 7868
imp 7869 18
imp 7870 18
all 7871
imp 7872 18
* 1624 2475
+ 7874 7167
+ 7197 7193
+ 7875 7876
* 1695 7877
* 1622 2475
* 1624 2561
+ 7879 7880
+ 7168 7178
+ 7881 7882
* 1697 7883
+ 7878 7884
* 1624 1667
+ 7886 7184
* 2462 2475
+ 7888 7187
+ 7887 7889
+ 7890 7876
* 1617 7891
* 1624 1665
+ 7176 7893
* 2482 2475
+ 7895 7175
+ 7894 7896
+ 7897 7882
* 1619 7898
+ 7892 7899
+ 7885 7900
* 6256 975
* 6353 232
+ 7902 7903
+ 7220 7207
+ 7904 7905
+ 7901 7906
* 1697 7877
* 1695 7883
+ 7908 7909
* 1619 7891
* 1617 7898
+ 7911 7912
+ 7910 7913
* 6353 975
+ 7915 7219
+ 7240 7236
+ 7916 7917
+ 7914 7918
= 7907 7919
* 1695 7891
* 1697 7898
+ 7921 7922
* 1619 7877
* 1617 7883
+ 7924 7925
+ 7923 7926
+ 7927 7900
* 6353 237
+ 7205 7929
* 1692 975
+ 7931 7204
+ 7930 7932
+ 7933 7905
+ 7928 7934
* 1697 7891
* 1695 7898
+ 7936 7937
* 1617 7877
* 1619 7883
+ 7939 7940
+ 7938 7941
+ 7942 7913
* 6353 234
+ 7944 7253
* 1690 975
+ 7946 7256
+ 7945 7947
+ 7948 7917
+ 7943 7949
= 7935 7950
imp 7951 18
imp 7920 7952
imp 7953 18
+ 363 287
+ 372 285
= 7955 7956
+ 383 292
+ 393 290
= 7958 7959
imp 7960 18
imp 7957 7961
imp 7962 18
imp 7963 18
imp 356 7964
imp 7965 18
imp 7966 18
all 7967
imp 7968 18
imp 7969 18
all 7970
imp 7971 18
imp 7972 18
all 7973
imp 7974 18
imp 7975 18
all 7976
imp 7977 18
* 466 5
+ 7979 2237
+ 2239 2246
+ 7980 7981
+ 7982 13
* 466 6
+ 2228 7984
+ 2254 2232
+ 7985 7986
+ 7987 14
= 7983 7988
* 466 30
+ 7990 2255
+ 2236 2258
+ 7991 7992
+ 7993 7981
+ 7994 13
* 466 15
+ 2245 7996
+ 2248 2229
+ 7997 7998
+ 7999 7986
+ 8000 13
= 7995 8001
imp 8002 18
imp 7989 8003
imp 8004 18
imp 8005 18
all 8006
imp 8007 18
imp 8008 18
all 8009
imp 8010 18
imp 8011 18
all 8012
imp 8013 18
imp 8014 18
all 8015
imp 8016 18
* 466 257
+ 8018 2279
+ 2308 2304
+ 8019 8020
+ 8021 1697
* 475 257
* 466 259
+ 8023 8024
+ 2280 2290
+ 8025 8026
+ 8027 1695
= 8022 8028
* 466 262
+ 8030 2295
* 495 257
+ 8032 2298
+ 8031 8033
+ 8034 8020
+ 8035 1617
* 466 264
+ 2288 8037
* 485 257
+ 8039 2287
+ 8038 8040
+ 8041 8026
+ 8042 1619
= 8036 8043
imp 8044 18
imp 8029 8045
imp 8046 18
imp 8047 18
imp 8017 8048
imp 8049 18
imp 8050 18
imp 7978 8051
imp 8052 18
* 6741 6741
+ 8054 7632
* 6741 6450
+ 7645 8056
+ 8055 8057
+ 7633 7639
+ 8058 8059
+ 8060 13
* 6644 6741
* 6741 6644
+ 8062 8063
* 6741 6547
+ 8065 7647
+ 8064 8066
* 6450 6547
+ 8068 7635
+ 8067 8069
+ 8070 15
= 8061 8071
+ 7070 7591
+ 8073 1429
+ 8074 5
* 14 975
+ 8076 7586
+ 8077 1437
+ 8078 0
= 8075 8079
+ 1429 8077
+ 8081 1429
+ 8082 30
+ 1437 8073
+ 8084 1437
+ 8085 6
= 8083 8086
imp 8087 18
imp 8080 8088
imp 8089 18
imp 8090 799
imp 8091 18
imp 8092 18
imp 761 8093
imp 8094 18
imp 8095 18
all 8096
imp 8097 18
imp 8098 18
all 8099
imp 8100 18
imp 8101 18
all 8102
imp 8103 18
imp 8104 18
all 8105
imp 8106 18
imp 8107 18
all 8108
imp 8109 18
imp 8072 8110
imp 8053 8111
imp 7954 8112
imp 7873 8113
imp 7834 8114
imp 7771 8115
imp 7749 8116
imp 7743 8117
imp 7737 8118
imp 7730 8119
+ 6838 13
= 8121 7724
imp 7716 18
imp 8122 8123
imp 8124 18
imp 8125 18
= 240 7731
imp 2572 18
imp 8127 8128
imp 8129 18
imp 8130 18
imp 7529 18
imp 7522 8132
imp 8133 18
imp 8134 18
imp 7539 18
imp 7532 8136
imp 8137 18
imp 8138 18
+ 7032 7043
+ 8140 7087
+ 8141 6741
+ 8140 7082
+ 8143 6838
= 8142 8144
+ 7032 7763
+ 7068 8146
+ 8147 7087
+ 8148 6547
* 32 1665
+ 8150 7043
+ 7068 8151
+ 8152 7082
+ 8153 6644
= 8149 8154
imp 8155 18
imp 8145 8156
imp 8157 18
* 2482 2482
+ 8159 7772
+ 8160 7102
+ 8161 6
* 2475 2482
+ 8163 7895
+ 8164 7096
+ 8165 5
= 8162 8166
* 2561 2482
+ 8168 7782
+ 7189 8169
+ 8170 7102
+ 8171 15
* 1667 2482
+ 8173 7776
+ 7198 8174
+ 8175 7096
+ 8176 30
= 8172 8177
imp 8178 18
imp 8167 8179
imp 8180 18
* 5 2482
+ 8182 7801
+ 8183 7144
+ 8184 1672
* 6 2482
+ 8186 7797
+ 8187 7138
+ 8188 1665
= 8185 8189
* 30 2482
+ 8191 7811
+ 7126 8192
+ 8193 7144
+ 8194 970
* 15 2482
+ 8196 7806
+ 7131 8197
+ 8198 7138
+ 8199 1670
= 8195 8200
imp 8201 18
imp 8190 8202
imp 8203 18
imp 8204 18
imp 8181 8205
imp 8206 18
imp 8207 18
all 8208
imp 8209 18
imp 8210 18
all 8211
imp 8212 18
imp 8213 18
all 8214
imp 8215 18
imp 8216 18
all 8217
imp 8218 18
* 6838 5
+ 8220 7840
+ 8221 7691
+ 8222 13
* 6838 6
+ 7835 8224
+ 8225 7682
+ 8226 14
= 8223 8227
* 6838 30
+ 8229 7852
+ 8230 7665
+ 8231 7691
+ 8232 13
* 6838 15
+ 7846 8234
+ 8235 7673
+ 8236 7682
+ 8237 13
= 8233 8238
imp 8239 18
imp 8228 8240
imp 8241 18
imp 8242 18
all 8243
imp 8244 18
imp 8245 18
all 8246
imp 8247 18
imp 8248 18
all 8249
imp 8250 18
imp 8251 18
all 8252
imp 8253 18
* 1617 2482
+ 8255 7874
+ 8256 7177
* 1692 8257
* 1624 2482
* 1617 2475
+ 8259 8260
+ 8261 7169
* 1695 8262
+ 8258 8263
* 1617 2561
+ 8265 7886
* 1622 2482
+ 8267 7888
+ 8266 8268
+ 8269 7177
* 1619 8270
* 1617 1667
+ 7880 8272
* 2462 2482
+ 8274 7879
+ 8273 8275
+ 8276 7169
* 1697 8277
+ 8271 8278
+ 8264 8279
* 6353 972
* 6450 975
+ 8281 8282
+ 8283 7221
+ 8280 8284
* 1695 8257
* 1692 8262
+ 8286 8287
* 1697 8270
* 1619 8277
+ 8289 8290
+ 8288 8291
* 6450 972
+ 8293 7915
+ 8294 7206
+ 8292 8295
= 8285 8296
* 1692 8270
* 1695 8277
+ 8298 8299
* 1697 8257
* 1619 8262
+ 8301 8302
+ 8300 8303
+ 8304 8279
* 6450 234
+ 7903 8306
* 1690 972
+ 8308 7902
+ 8307 8309
+ 8310 7221
+ 8305 8311
* 1695 8270
* 1692 8277
+ 8313 8314
* 1619 8257
* 1697 8262
+ 8316 8317
+ 8315 8318
+ 8319 8291
* 6450 232
+ 8321 7944
* 6256 972
+ 8323 7946
+ 8322 8324
+ 8325 7206
+ 8320 8326
= 8312 8327
imp 8328 18
imp 8297 8329
imp 8330 18
+ 1204 1286
+ 8332 6
+ 1197 1280
+ 8334 5
= 8333 8335
* 975 234
+ 8337 335
* 234 975
+ 8339 338
+ 8338 8340
+ 8341 1286
+ 8342 15
* 975 237
+ 327 8344
* 237 975
+ 8346 326
+ 8345 8347
+ 8348 1280
+ 8349 30
= 8343 8350
imp 8351 18
imp 8336 8352
imp 8353 18
+ 1246 1025
+ 8355 285
+ 1254 1010
+ 8357 239
= 8356 8358
+ 980 1241
+ 8360 1025
+ 8361 290
+ 993 1234
+ 8363 1010
+ 8364 287
= 8362 8365
imp 8366 18
imp 8359 8367
imp 8368 18
imp 8369 18
imp 8354 8370
imp 8371 18
imp 8372 18
all 8373
imp 8374 18
imp 8375 18
all 8376
imp 8377 18
imp 8378 18
all 8379
imp 8380 18
imp 8381 18
all 8382
imp 8383 18
* 292 5
+ 8385 7984
+ 669 2255
+ 8386 8387
+ 8388 13
* 292 6
+ 7979 8390
+ 2245 678
+ 8391 8392
+ 8393 14
= 8389 8394
* 292 30
+ 8396 7996
+ 2228 687
+ 8397 8398
+ 8399 8387
+ 8400 13
* 292 15
+ 7990 8402
+ 695 2237
+ 8403 8404
+ 8405 8392
+ 8406 13
= 8401 8407
imp 8408 18
imp 8395 8409
imp 8410 18
imp 8411 18
all 8412
imp 8413 18
imp 8414 18
all 8415
imp 8416 18
imp 8417 18
all 8418
imp 8419 18
imp 8420 18
all 8421
imp 8422 18
* 292 485
+ 8424 8018
+ 2287 2245
+ 8425 8426
+ 8427 1695
* 292 257
+ 3236 8429
+ 2279 2254
+ 8430 8431
+ 8432 1692
= 8428 8433
* 292 259
+ 8435 7990
+ 3227 8032
+ 8436 8437
+ 8438 8426
+ 8439 1619
+ 8024 8396
+ 3213 8023
+ 8441 8442
+ 8443 8431
+ 8444 1697
= 8440 8445
imp 8446 18
imp 8434 8447
imp 8448 18
imp 8449 18
imp 8423 8450
imp 8451 18
imp 8452 18
imp 8384 8453
imp 8454 18
* 6838 6838
+ 8456 8054
* 6838 6547
+ 8063 8458
+ 8457 8459
+ 8460 7634
+ 8461 13
* 6741 6838
* 6838 6741
+ 8463 8464
* 6838 6644
+ 8466 8065
+ 8465 8467
+ 8468 7646
+ 8469 15
= 8462 8470
+ 7074 8076
+ 8472 7587
+ 8473 5
* 14 972
+ 8475 7070
+ 8476 7592
+ 8477 0
= 8474 8478
+ 7587 8476
+ 8480 7587
+ 8481 30
+ 7592 8472
+ 8483 7592
+ 8484 6
= 8482 8485
imp 8486 18
imp 8479 8487
imp 8488 18
imp 8489 799
imp 8490 18
imp 8491 18
imp 761 8492
imp 8493 18
imp 8494 18
all 8495
imp 8496 18
imp 8497 18
all 8498
imp 8499 18
imp 8500 18
all 8501
imp 8502 18
imp 8503 18
all 8504
imp 8505 18
imp 8506 18
all 8507
imp 8508 18
imp 8471 8509
imp 8455 8510
imp 8331 8511
imp 8254 8512
imp 8219 8513
imp 8158 8514
imp 8139 8515
imp 8135 8516
imp 8131 8517
imp 8126 8518
all 8519
+ 6945 13
= 8521 8121
imp 7725 18
imp 8522 8523
imp 8524 18
imp 8525 18
imp 7732 18
imp 241 8527
imp 8528 18
imp 8529 18
= 7518 7520
imp 7738 18
imp 8531 8532
imp 8533 18
imp 8534 18
imp 7744 18
imp 7739 8536
imp 8537 18
imp 8538 18
+ 7040 7032
+ 8540 7764
+ 8541 6838
+ 8540 7759
+ 8543 6945
= 8542 8544
+ 7040 8150
+ 7750 8546
+ 8547 7764
+ 8548 6644
* 32 1667
+ 8550 7032
+ 7750 8551
+ 8552 7759
+ 8553 6741
= 8549 8554
imp 8555 18
imp 8545 8556
imp 8557 18
* 2462 2462
+ 8559 8159
+ 8560 7777
+ 8561 6
* 2482 2462
+ 8563 8274
+ 8564 7773
+ 8565 5
= 8562 8566
* 2475 2462
+ 8568 8168
+ 7889 8569
+ 8570 7777
+ 8571 15
* 2561 2462
+ 8573 8163
+ 7896 8574
+ 8575 7773
+ 8576 30
= 8572 8577
imp 8578 18
imp 8567 8579
imp 8580 18
* 5 2462
+ 8582 8186
+ 8583 7812
+ 8584 1665
* 6 2462
+ 8586 8182
+ 8587 7807
+ 8588 1667
= 8585 8589
* 30 2462
+ 8591 8196
+ 7798 8592
+ 8593 7812
+ 8594 1670
* 15 2462
+ 8596 8191
+ 7802 8597
+ 8598 7807
+ 8599 1672
= 8595 8600
imp 8601 18
imp 8590 8602
imp 8603 18
imp 8604 18
imp 8581 8605
imp 8606 18
imp 8607 18
all 8608
imp 8609 18
imp 8610 18
all 8611
imp 8612 18
imp 8613 18
all 8614
imp 8615 18
imp 8616 18
all 8617
imp 8618 18
* 6945 5
+ 8620 8224
+ 8621 7853
+ 8622 13
* 6945 6
+ 8220 8624
+ 8625 7847
+ 8626 14
= 8623 8627
* 6945 30
+ 8629 8234
+ 8630 7836
+ 8631 7853
+ 8632 13
* 6945 15
+ 8229 8634
+ 8635 7841
+ 8636 7847
+ 8637 13
= 8633 8638
imp 8639 18
imp 8628 8640
imp 8641 18
imp 8642 18
all 8643
imp 8644 18
imp 8645 18
all 8646
imp 8647 18
imp 8648 18
all 8649
imp 8650 18
imp 8651 18
all 8652
imp 8653 18
* 1619 2462
+ 8655 8255
+ 8656 7881
* 1690 8657
* 1617 2462
* 1619 2482
+ 8659 8660
+ 8661 7875
* 1692 8662
+ 8658 8663
* 1619 2475
+ 8665 8265
* 1624 2462
+ 8667 8267
+ 8666 8668
+ 8669 7881
* 1697 8670
* 1619 2561
+ 8260 8672
* 1622 2462
+ 8674 8259
+ 8673 8675
+ 8676 7875
* 1695 8677
+ 8671 8678
+ 8664 8679
* 6450 970
* 6547 972
+ 8681 8682
+ 8683 7916
+ 8680 8684
* 1692 8657
* 1690 8662
+ 8686 8687
* 1695 8670
* 1697 8677
+ 8689 8690
+ 8688 8691
* 6547 970
+ 8693 8293
+ 8694 7904
+ 8692 8695
= 8685 8696
* 1690 8670
* 1692 8677
+ 8698 8699
* 1695 8657
* 1697 8662
+ 8701 8702
+ 8700 8703
+ 8704 8679
* 6547 232
+ 8282 8706
* 6256 970
+ 8708 8281
+ 8707 8709
+ 8710 7916
+ 8705 8711
* 1692 8670
* 1690 8677
+ 8713 8714
* 1697 8657
* 1695 8662
+ 8716 8717
+ 8715 8718
+ 8719 8691
* 6547 975
+ 8721 8321
* 6353 970
+ 8723 8323
+ 8722 8724
+ 8725 7904
+ 8720 8726
= 8712 8727
imp 8728 18
imp 8697 8729
imp 8730 18
+ 1193 1203
+ 8732 328
+ 8733 6
+ 1221 1217
+ 8735 320
+ 8736 5
= 8734 8737
+ 1209 8337
+ 1212 8339
+ 8739 8740
+ 8741 328
+ 8742 15
* 972 234
+ 1196 8744
* 234 972
+ 8746 1195
+ 8745 8747
+ 8748 320
+ 8749 30
= 8743 8750
imp 8751 18
imp 8738 8752
imp 8753 18
+ 1238 1253
+ 8755 391
+ 8756 239
+ 1231 1245
+ 8758 381
+ 8759 237
= 8757 8760
+ 1256 1233
+ 359 8762
+ 8763 391
+ 8764 287
+ 1248 1240
+ 368 8766
+ 8767 381
+ 8768 285
= 8765 8769
imp 8770 18
imp 8761 8771
imp 8772 18
imp 8773 18
imp 8754 8774
imp 8775 18
imp 8776 18
all 8777
imp 8778 18
imp 8779 18
all 8780
imp 8781 18
imp 8782 18
all 8783
imp 8784 18
imp 8785 18
all 8786
imp 8787 18
* 290 5
+ 8789 8390
+ 8790 671
+ 8791 13
* 290 6
+ 8385 8793
+ 8794 679
+ 8795 14
= 8792 8796
* 290 30
+ 8798 8402
+ 8799 688
+ 8800 671
+ 8801 13
* 290 15
+ 8396 8803
+ 8804 697
+ 8805 679
+ 8806 13
= 8802 8807
imp 8808 18
imp 8797 8809
imp 8810 18
imp 8811 18
all 8812
imp 8813 18
imp 8814 18
all 8815
imp 8816 18
imp 8817 18
all 8818
imp 8819 18
imp 8820 18
all 8821
imp 8822 18
* 290 495
+ 8824 8424
+ 2237 7990
+ 8825 8826
+ 8827 1692
* 292 495
* 290 485
+ 8829 8830
+ 7984 2245
+ 8831 8832
+ 8833 1690
= 8828 8834
+ 8793 8396
+ 8836 3228
+ 8837 8826
+ 8838 1697
+ 8390 8798
+ 8840 3237
+ 8841 8832
+ 8842 1695
= 8839 8843
imp 8844 18
imp 8835 8845
imp 8846 18
imp 8847 18
imp 8823 8848
imp 8849 18
imp 8850 18
imp 8788 8851
imp 8852 18
* 6945 6945
+ 8854 8456
* 6945 6644
+ 8464 8856
+ 8855 8857
+ 8858 8055
+ 8859 13
* 6838 6945
* 6945 6838
+ 8861 8862
* 6945 6741
+ 8864 8466
+ 8863 8865
+ 8866 8064
+ 8867 15
= 8860 8868
+ 7067 8475
+ 8870 8073
+ 8871 5
* 14 970
+ 8873 7074
+ 8874 8077
+ 8875 0
= 8872 8876
+ 8073 8874
+ 8878 8073
+ 8879 30
+ 8077 8870
+ 8881 8077
+ 8882 6
= 8880 8883
imp 8884 18
imp 8877 8885
imp 8886 18
imp 8887 799
imp 8888 18
imp 8889 18
imp 761 8890
imp 8891 18
imp 8892 18
all 8893
imp 8894 18
imp 8895 18
all 8896
imp 8897 18
imp 8898 18
all 8899
imp 8900 18
imp 8901 18
all 8902
imp 8903 18
imp 8904 18
all 8905
imp 8906 18
imp 8869 8907
imp 8853 8908
imp 8731 8909
imp 8654 8910
imp 8619 8911
imp 8558 8912
imp 8539 8913
imp 8535 8914
imp 8530 8915
imp 8526 8916
all 8917
all 8918
+ 6943 13
= 8920 8521
imp 8122 18
imp 8921 8922
imp 8923 18
imp 8924 18
= 235 238
imp 8127 18
imp 8926 8927
imp 8928 18
imp 8929 18
+ 7029 7040
+ 8931 8151
+ 8932 6945
+ 8931 8146
+ 8934 6943
= 8933 8935
+ 7029 8550
+ 8140 8937
+ 8938 8151
+ 8939 6741
* 32 2561
+ 8941 7040
+ 8140 8942
+ 8943 8146
+ 8944 6838
= 8940 8945
imp 8946 18
imp 8936 8947
imp 8948 18
+ 1803 8559
+ 8950 8164
+ 8951 6
* 2462 1622
+ 8953 8674
+ 8954 8160
+ 8955 5
= 8952 8956
* 2482 1622
+ 8958 8568
+ 8268 8959
+ 8960 8164
+ 8961 15
* 2475 1622
+ 8963 8563
+ 8275 8964
+ 8965 8160
+ 8966 30
= 8962 8967
imp 8968 18
imp 8957 8969
imp 8970 18
+ 1857 8586
+ 8972 8197
+ 8973 1667
+ 1848 8582
+ 8975 8192
+ 8976 2561
= 8974 8977
+ 1834 8596
+ 8183 8979
+ 8980 8197
+ 8981 1672
+ 1842 8591
+ 8187 8983
+ 8984 8192
+ 8985 1665
= 8982 8986
imp 8987 18
imp 8978 8988
imp 8989 18
imp 8990 18
imp 8971 8991
imp 8992 18
imp 8993 18
all 8994
imp 8995 18
imp 8996 18
all 8997
imp 8998 18
imp 8999 18
all 9000
imp 9001 18
imp 9002 18
all 9003
imp 9004 18
* 6943 5
+ 9006 8624
+ 9007 8235
+ 9008 13
* 6943 6
+ 8620 9010
+ 9011 8230
+ 9012 14
= 9009 9013
* 6943 30
+ 9015 8634
+ 9016 8221
+ 9017 8235
+ 9018 13
* 6943 15
+ 8629 9020
+ 9021 8225
+ 9022 8230
+ 9023 13
= 9019 9024
imp 9025 18
imp 9014 9026
imp 9027 18
imp 9028 18
all 9029
imp 9030 18
imp 9031 18
all 9032
imp 9033 18
imp 9034 18
all 9035
imp 9036 18
imp 9037 18
all 9038
imp 9039 18
* 1697 1622
+ 9041 8655
+ 9042 8261
* 6256 9043
* 1697 2462
+ 1818 9045
+ 9046 8256
* 1690 9047
+ 9044 9048
* 1697 2482
+ 9050 8665
+ 1809 8667
+ 9051 9052
+ 9053 8261
* 1695 9054
* 1697 2475
+ 8660 9056
+ 1795 8659
+ 9057 9058
+ 9059 8256
* 1692 9060
+ 9055 9061
+ 9049 9062
* 6547 1670
* 6644 970
+ 9064 9065
+ 9066 8294
+ 9063 9067
* 1690 9043
* 6256 9047
+ 9069 9070
* 1692 9054
* 1695 9060
+ 9072 9073
+ 9071 9074
* 6644 1670
+ 9076 8693
+ 9077 8283
+ 9075 9078
= 9068 9079
* 6256 9054
* 1690 9060
+ 9081 9082
* 1692 9043
* 1695 9047
+ 9084 9085
+ 9083 9086
+ 9087 9062
* 6644 975
+ 8682 9089
* 6353 1670
+ 9091 8681
+ 9090 9092
+ 9093 8294
+ 9088 9094
* 1690 9054
* 6256 9060
+ 9096 9097
* 1695 9043
* 1692 9047
+ 9099 9100
+ 9098 9101
+ 9102 9074
* 6644 972
+ 9104 8721
* 6450 1670
+ 9106 8723
+ 9105 9107
+ 9108 8283
+ 9103 9109
= 9095 9110
imp 9111 18
imp 9080 9112
imp 9113 18
+ 1235 237
+ 1242 234
= 9115 9116
+ 1251 285
+ 1259 239
= 9118 9119
imp 9120 18
imp 9117 9121
imp 9122 18
imp 9123 18
imp 1229 9124
imp 9125 18
imp 9126 18
all 9127
imp 9128 18
imp 9129 18
all 9130
imp 9131 18
imp 9132 18
all 9133
imp 9134 18
imp 9135 18
all 9136
imp 9137 18
* 287 5
+ 9139 667
+ 9140 671
+ 9141 13
* 287 6
+ 674 9143
+ 9144 679
+ 9145 14
= 9142 9146
* 287 30
+ 9148 684
+ 9149 688
+ 9150 671
+ 9151 13
* 287 15
+ 692 9153
+ 9154 697
+ 9155 679
+ 9156 13
= 9152 9157
imp 9158 18
imp 9147 9159
imp 9160 18
imp 9161 18
all 9162
imp 9163 18
imp 9164 18
all 9165
imp 9166 18
imp 9167 18
all 9168
imp 9169 18
imp 9170 18
all 9171
imp 9172 18
* 287 475
+ 9174 8789
+ 7984 8396
+ 9175 9176
+ 9177 1690
* 290 475
+ 9179 9139
+ 8390 7990
+ 9180 9181
+ 9182 6256
= 9178 9183
+ 9143 8798
* 292 475
+ 9186 7979
+ 9185 9187
+ 9188 9176
+ 9189 1695
+ 8793 9148
+ 3218 8385
+ 9191 9192
+ 9193 9181
+ 9194 1692
= 9190 9195
imp 9196 18
imp 9184 9197
imp 9198 18
imp 9199 18
imp 9173 9200
imp 9201 18
imp 9202 18
imp 9138 9203
imp 9204 18
* 6943 6943
+ 9206 8854
* 6943 6741
+ 8862 9208
+ 9207 9209
+ 9210 8457
+ 9211 13
* 6945 6943
* 6943 6945
+ 9213 9214
* 6943 6838
+ 9216 8864
+ 9215 9217
+ 9218 8465
+ 9219 15
= 9212 9220
+ 7066 8873
+ 9222 8472
+ 9223 5
* 14 1670
+ 9225 7067
+ 9226 8476
+ 9227 0
= 9224 9228
+ 8472 9226
+ 9230 8472
+ 9231 30
+ 8476 9222
+ 9233 8476
+ 9234 6
= 9232 9235
imp 9236 18
imp 9229 9237
imp 9238 18
imp 9239 799
imp 9240 18
imp 9241 18
imp 761 9242
imp 9243 18
imp 9244 18
all 9245
imp 9246 18
imp 9247 18
all 9248
imp 9249 18
imp 9250 18
all 9251
imp 9252 18
imp 9253 18
all 9254
imp 9255 18
imp 9256 18
all 9257
imp 9258 18
imp 9221 9259
imp 9205 9260
imp 9114 9261
imp 9040 9262
imp 9005 9263
imp 8949 9264
imp 7536 9265
imp 7526 9266
imp 8930 9267
imp 8925 9268
all 9269
all 9270
all 9271
+ 6971 13
= 9273 8920
imp 8522 18
imp 9274 9275
imp 9276 18
imp 9277 18
+ 1695 13
= 9279 7517
imp 8531 18
imp 9280 9281
imp 9282 18
imp 9283 18
+ 7006 7029
+ 9285 8551
+ 9286 6943
+ 9285 8546
+ 9288 6971
= 9287 9289
+ 7006 8941
+ 8540 9291
+ 9292 8551
+ 9293 6838
* 32 2475
+ 9295 7029
+ 8540 9296
+ 9297 8546
+ 9298 6945
= 9294 9299
imp 9300 18
imp 9290 9301
imp 9302 18
+ 1804 8564
+ 9304 6
+ 1796 8560
+ 9306 5
= 9305 9307
* 2462 1624
+ 9309 8958
+ 8668 9310
+ 9311 8564
+ 9312 15
* 2482 1624
+ 9314 8953
+ 8675 9315
+ 9316 8560
+ 9317 30
= 9313 9318
imp 9319 18
imp 9308 9320
imp 9321 18
+ 1849 8597
+ 9323 2561
+ 1858 8592
+ 9325 2475
= 9324 9326
+ 8583 1843
+ 9328 8597
+ 9329 1665
+ 8587 1835
+ 9331 8592
+ 9332 1667
= 9330 9333
imp 9334 18
imp 9327 9335
imp 9336 18
imp 9337 18
imp 9322 9338
imp 9339 18
imp 9340 18
all 9341
imp 9342 18
imp 9343 18
all 9344
imp 9345 18
imp 9346 18
all 9347
imp 9348 18
imp 9349 18
all 9350
imp 9351 18
* 6971 5
+ 9353 9010
+ 9354 8635
+ 9355 13
* 6971 6
+ 9006 9357
+ 9358 8630
+ 9359 14
= 9356 9360
* 6971 30
+ 9362 9020
+ 9363 8621
+ 9364 8635
+ 9365 13
* 6971 15
+ 9015 9367
+ 9368 8625
+ 9369 8630
+ 9370 13
= 9366 9371
imp 9372 18
imp 9361 9373
imp 9374 18
imp 9375 18
all 9376
imp 9377 18
imp 9378 18
all 9379
imp 9380 18
imp 9381 18
all 9382
imp 9383 18
imp 9384 18
all 9385
imp 9386 18
* 1695 1624
+ 9388 9041
+ 9389 8661
* 6353 9390
* 1697 1624
* 1695 1622
+ 9392 9393
+ 9394 8656
* 6256 9395
+ 9391 9396
* 1695 2462
+ 9398 9050
+ 9399 1810
+ 9400 8661
* 1692 9401
* 1695 2482
+ 9045 9403
+ 9404 1819
+ 9405 8656
* 1690 9406
+ 9402 9407
+ 9397 9408
* 6644 1672
* 6741 1670
+ 9410 9411
+ 9412 8694
+ 9409 9413
* 6256 9390
* 6353 9395
+ 9415 9416
* 1690 9401
* 1692 9406
+ 9418 9419
+ 9417 9420
* 6741 1672
+ 9422 9076
+ 9423 8683
+ 9421 9424
= 9414 9425
* 6353 9401
* 6256 9406
+ 9427 9428
* 1690 9390
* 1692 9395
+ 9430 9431
+ 9429 9432
+ 9433 9408
* 6741 972
+ 9065 9435
* 6450 1672
+ 9437 9064
+ 9436 9438
+ 9439 8694
+ 9434 9440
* 6256 9401
* 6353 9406
+ 9442 9443
* 1692 9390
* 1690 9395
+ 9445 9446
+ 9444 9447
+ 9448 9420
* 6741 970
+ 9450 9104
* 6547 1672
+ 9452 9106
+ 9451 9453
+ 9454 8683
+ 9449 9455
= 9441 9456
imp 9457 18
imp 9426 9458
imp 9459 18
+ 1981 1192
+ 9461 8735
+ 9462 6
* 970 1670
* 1670 970
+ 9464 9465
+ 9466 8732
+ 9467 5
= 9463 9468
* 1670 972
+ 9470 1208
* 972 1670
+ 9472 1211
+ 9471 9473
+ 9474 8735
+ 9475 15
* 1670 975
+ 1201 9477
* 975 1670
+ 9479 1200
+ 9478 9480
+ 9481 8732
+ 9482 30
= 9476 9483
imp 9484 18
imp 9469 9485
imp 9486 18
+ 2035 1237
+ 9488 8766
+ 9489 234
+ 2026 1230
+ 9491 8762
+ 9492 232
= 9490 9493
+ 2012 1255
+ 8755 9495
+ 9496 8766
+ 9497 239
+ 2020 1247
+ 8758 9499
+ 9500 8762
+ 9501 237
= 9498 9502
imp 9503 18
imp 9494 9504
imp 9505 18
imp 9506 18
imp 9487 9507
imp 9508 18
imp 9509 18
all 9510
imp 9511 18
imp 9512 18
all 9513
imp 9514 18
imp 9515 18
all 9516
imp 9517 18
imp 9518 18
all 9519
imp 9520 18
* 285 0
+ 9522 9139
+ 9523 8840
+ 9524 6256
* 287 0
* 285 5
+ 9526 9527
+ 9528 8836
+ 9529 6353
= 9525 9530
* 285 6
+ 9532 9148
* 290 0
+ 9534 8385
+ 9533 9535
+ 9536 8840
+ 9537 1692
* 285 30
+ 9143 9539
* 292 0
+ 9541 8789
+ 9540 9542
+ 9543 8836
+ 9544 1690
= 9538 9545
imp 9546 18
imp 9531 9547
imp 9548 18
imp 9549 18
imp 716 9550
imp 9551 18
imp 9552 18
imp 9521 9553
imp 9554 18
* 6971 6971
+ 9556 9206
* 6971 6838
+ 9214 9558
+ 9557 9559
+ 9560 8855
+ 9561 13
* 6943 6971
* 6971 6943
+ 9563 9564
* 6971 6945
+ 9566 9216
+ 9565 9567
+ 9568 8863
+ 9569 15
= 9562 9570
+ 7043 9225
+ 9572 8870
+ 9573 5
+ 7033 7066
+ 9575 8874
+ 9576 0
= 9574 9577
+ 8870 9575
+ 9579 8870
+ 9580 30
+ 8874 9572
+ 9582 8874
+ 9583 6
= 9581 9584
imp 9585 18
imp 9578 9586
imp 9587 18
imp 9588 799
imp 9589 18
imp 9590 18
imp 761 9591
imp 9592 18
imp 9593 18
all 9594
imp 9595 18
imp 9596 18
all 9597
imp 9598 18
imp 9599 18
all 9600
imp 9601 18
imp 9602 18
all 9603
imp 9604 18
imp 9605 18
all 9606
imp 9607 18
imp 9571 9608
imp 9555 9609
imp 9460 9610
imp 9387 9611
imp 9352 9612
imp 9303 9613
imp 7743 9614
imp 9284 9615
imp 245 9616
imp 9278 9617
all 9618
all 9619
all 9620
all 9621
+ 6981 13
= 9623 9273
imp 8921 18
imp 9624 9625
imp 9626 18
imp 9627 18
imp 8926 18
imp 1612 9629
imp 9630 18
imp 9631 18
+ 1692 13
= 9633 9279
imp 7519 18
imp 9634 9635
imp 9636 18
imp 9637 18
+ 6995 7006
+ 9639 8942
+ 9640 6971
+ 9639 8937
+ 9642 6981
= 9641 9643
+ 6995 9295
+ 8931 9645
+ 9646 8942
+ 9647 6945
* 32 2482
+ 9649 7006
+ 8931 9650
+ 9651 8937
+ 9652 6943
= 9648 9653
imp 9654 18
imp 9644 9655
imp 9656 18
+ 1792 1802
+ 9658 8954
+ 9659 6
+ 1821 1817
+ 9661 8950
+ 9662 5
= 9660 9663
+ 1812 9309
+ 9052 9665
+ 9666 8954
+ 9667 15
* 2462 1617
+ 9669 1794
+ 9058 9670
+ 9671 8950
+ 9672 30
= 9668 9673
imp 9674 18
imp 9664 9675
imp 9676 18
+ 7420 8983
+ 9678 2475
+ 7427 8979
+ 9680 2482
= 9679 9681
+ 8972 7415
+ 9683 8983
+ 9684 1667
+ 8975 7409
+ 9686 8979
+ 9687 2561
= 9685 9688
imp 9689 18
imp 9682 9690
imp 9691 18
imp 9692 18
imp 9677 9693
imp 9694 18
imp 9695 18
all 9696
imp 9697 18
imp 9698 18
all 9699
imp 9700 18
imp 9701 18
all 9702
imp 9703 18
imp 9704 18
all 9705
imp 9706 18
* 6981 5
+ 9708 9357
+ 9709 9021
+ 9710 13
* 6981 6
+ 9353 9712
+ 9713 9016
+ 9714 14
= 9711 9715
* 6981 30
+ 9717 9367
+ 9718 9007
+ 9719 9021
+ 9720 13
* 6981 15
+ 9362 9722
+ 9723 9011
+ 9724 9016
+ 9725 13
= 9721 9726
imp 9727 18
imp 9716 9728
imp 9729 18
imp 9730 18
all 9731
imp 9732 18
imp 9733 18
all 9734
imp 9735 18
imp 9736 18
all 9737
imp 9738 18
imp 9739 18
all 9740
imp 9741 18
* 1692 1617
+ 9743 9388
+ 9744 9046
* 6450 9745
* 1695 1617
* 1692 1624
+ 9747 9748
+ 9749 9042
* 6353 9750
+ 9746 9751
* 1692 1622
+ 9753 9398
* 1697 1617
+ 9755 1808
+ 9754 9756
+ 9757 9046
* 1690 9758
* 1692 2462
+ 9393 9760
+ 1800 9392
+ 9761 9762
+ 9763 9042
* 6256 9764
+ 9759 9765
+ 9752 9766
* 6741 1665
* 6838 1672
+ 9768 9769
+ 9770 9077
+ 9767 9771
* 6353 9745
* 6450 9750
+ 9773 9774
* 6256 9758
* 1690 9764
+ 9776 9777
+ 9775 9778
* 6838 1665
+ 9780 9422
+ 9781 9066
+ 9779 9782
= 9772 9783
* 6450 9758
* 6353 9764
+ 9785 9786
* 6256 9745
* 1690 9750
+ 9788 9789
+ 9787 9790
+ 9791 9766
* 6838 970
+ 9411 9793
* 6547 1665
+ 9795 9410
+ 9794 9796
+ 9797 9077
+ 9792 9798
* 6353 9758
* 6450 9764
+ 9800 9801
* 1690 9745
* 6256 9750
+ 9803 9804
+ 9802 9805
+ 9806 9778
* 6838 1670
+ 9808 9450
* 6644 1665
+ 9810 9452
+ 9809 9811
+ 9812 9066
+ 9807 9813
= 9799 9814
imp 9815 18
imp 9784 9816
imp 9817 18
+ 1982 1202
+ 9819 6
+ 1974 1194
+ 9821 5
= 9820 9822
* 1672 970
+ 9824 9470
* 970 1672
+ 9826 9472
+ 9825 9827
+ 9828 1202
+ 9829 15
* 1672 972
+ 9465 9831
* 972 1672
+ 9833 9464
+ 9832 9834
+ 9835 1194
+ 9836 30
= 9830 9837
imp 9838 18
imp 9823 9839
imp 9840 18
+ 2027 1257
+ 9842 232
+ 2036 1249
+ 9844 975
= 9843 9845
+ 1232 2021
+ 9847 1257
+ 9848 114
+ 1239 2013
+ 9850 1249
+ 9851 234
= 9849 9852
imp 9853 18
imp 9846 9854
imp 9855 18
imp 9856 18
imp 9841 9857
imp 9858 18
imp 9859 18
all 9860
imp 9861 18
imp 9862 18
all 9863
imp 9864 18
imp 9865 18
all 9866
imp 9867 18
imp 9868 18
all 9869
imp 9870 18
* 239 0
+ 9872 9527
+ 687 9148
+ 9873 9874
+ 9875 6353
* 239 5
+ 9522 9877
+ 9143 669
+ 9878 9879
+ 9880 6450
= 9876 9881
* 239 6
+ 9883 9539
+ 9526 695
+ 9884 9885
+ 9886 9874
+ 9887 1690
* 239 30
+ 9532 9889
+ 735 9139
+ 9890 9891
+ 9892 9879
+ 9893 6256
= 9888 9894
imp 9895 18
imp 9882 9896
imp 9897 18
imp 9898 18
imp 716 9899
imp 9900 18
imp 9901 18
imp 9871 9902
imp 9903 18
* 6981 6981
+ 9905 9556
* 6981 6945
+ 9564 9907
+ 9906 9908
+ 9909 9207
+ 9910 13
* 6971 6981
* 6981 6971
+ 9912 9913
* 6981 6943
+ 9915 9566
+ 9914 9916
+ 9917 9215
+ 9918 15
= 9911 9919
+ 7034 9222
+ 9921 5
+ 7044 9226
+ 9923 0
= 9922 9924
+ 9222 7044
+ 9926 9222
+ 9927 30
+ 9226 7034
+ 9929 9226
+ 9930 6
= 9928 9931
imp 9932 18
imp 9925 9933
imp 9934 18
imp 9935 799
imp 9936 18
imp 9937 18
imp 761 9938
imp 9939 18
imp 9940 18
all 9941
imp 9942 18
imp 9943 18
all 9944
imp 9945 18
imp 9946 18
all 9947
imp 9948 18
imp 9949 18
all 9950
imp 9951 18
imp 9952 18
all 9953
imp 9954 18
imp 9920 9955
imp 9904 9956
imp 9818 9957
imp 9742 9958
imp 9707 9959
imp 9657 9960
imp 8135 9961
imp 9638 9962
imp 9632 9963
imp 9628 9964
all 9965
all 9966
all 9967
all 9968
all 9969
+ 6942 13
= 9971 9623
imp 9274 18
imp 9972 9973
imp 9974 18
imp 9975 18
= 1609 1611
imp 236 18
imp 9977 9978
imp 9979 18
imp 9980 18
+ 1690 13
= 9982 9633
imp 9280 18
imp 9983 9984
imp 9985 18
imp 9986 18
+ 7003 6995
+ 9988 9296
+ 9989 6981
+ 9988 9291
+ 9991 6942
= 9990 9992
+ 7003 9649
+ 9285 9994
+ 9995 9296
+ 9996 6943
* 32 2462
+ 9998 6995
+ 9285 9999
+ 10000 9291
+ 10001 6971
= 9997 10002
imp 10003 18
imp 9993 10004
imp 10005 18
+ 1836 2482
+ 1844 2462
= 10007 10008
+ 1854 2561
+ 1863 2475
= 10010 10011
imp 10012 18
imp 10009 10013
imp 10014 18
imp 10015 18
imp 1829 10016
imp 10017 18
imp 10018 18
all 10019
imp 10020 18
imp 10021 18
all 10022
imp 10023 18
imp 10024 18
all 10025
imp 10026 18
imp 10027 18
all 10028
imp 10029 18
* 6942 5
+ 10031 9712
+ 10032 9368
+ 10033 13
* 6942 6
+ 9708 10035
+ 10036 9363
+ 10037 14
= 10034 10038
* 6942 30
+ 10040 9722
+ 10041 9354
+ 10042 9368
+ 10043 13
* 6942 15
+ 9717 10045
+ 10046 9358
+ 10047 9363
+ 10048 13
= 10044 10049
imp 10050 18
imp 10039 10051
imp 10052 18
imp 10053 18
all 10054
imp 10055 18
imp 10056 18
all 10057
imp 10058 18
imp 10059 18
all 10060
imp 10061 18
imp 10062 18
all 10063
imp 10064 18
* 1690 1619
+ 10066 9743
+ 10067 9394
* 6547 10068
* 1692 1619
* 1690 1617
+ 10070 10071
+ 10072 9389
* 6450 10073
+ 10069 10074
* 1690 1624
+ 10076 9753
* 1695 1619
+ 10078 9755
+ 10077 10079
+ 10080 9394
* 6256 10081
* 1690 1622
+ 9748 10083
* 1697 1619
+ 10085 9747
+ 10084 10086
+ 10087 9389
* 6353 10088
+ 10082 10089
+ 10075 10090
* 6838 1667
* 6945 1665
+ 10092 10093
+ 10094 9423
+ 10091 10095
* 6450 10068
* 6547 10073
+ 10097 10098
* 6353 10081
* 6256 10088
+ 10100 10101
+ 10099 10102
* 6945 1667
+ 10104 9780
+ 10105 9412
+ 10103 10106
= 10096 10107
* 6547 10081
* 6450 10088
+ 10109 10110
* 6353 10068
* 6256 10073
+ 10112 10113
+ 10111 10114
+ 10115 10090
* 6945 1670
+ 9769 10117
* 6644 1667
+ 10119 9768
+ 10118 10120
+ 10121 9423
+ 10116 10122
* 6450 10081
* 6547 10088
+ 10124 10125
* 6256 10068
* 6353 10073
+ 10127 10128
+ 10126 10129
+ 10130 10102
* 6945 1672
+ 10132 9808
* 6741 1667
+ 10134 9810
+ 10133 10135
+ 10136 9412
+ 10131 10137
= 10123 10138
imp 10139 18
imp 10108 10140
imp 10141 18
+ 7103 9466
+ 10143 6
+ 7097 9461
+ 10145 5
= 10144 10146
+ 1987 9824
+ 1990 9826
+ 10148 10149
+ 10150 9466
+ 10151 15
* 1665 970
+ 1973 10153
* 970 1665
+ 10155 1972
+ 10154 10156
+ 10157 9461
+ 10158 30
= 10152 10159
imp 10160 18
imp 10147 10161
imp 10162 18
+ 7136 9499
+ 10164 975
+ 7142 9495
+ 10166 972
= 10165 10167
+ 9488 7132
+ 10169 9499
+ 10170 114
+ 9491 7127
+ 10172 9495
+ 10173 110
= 10171 10174
imp 10175 18
imp 10168 10176
imp 10177 18
imp 10178 18
imp 10163 10179
imp 10180 18
imp 10181 18
all 10182
imp 10183 18
imp 10184 18
all 10185
imp 10186 18
imp 10187 18
all 10188
imp 10189 18
imp 10190 18
all 10191
imp 10192 18
* 237 0
+ 10194 9877
+ 10195 719
+ 10196 6450
* 237 5
+ 9872 10198
+ 10199 724
+ 10200 6547
= 10197 10201
* 237 6
+ 10203 9889
+ 10204 730
+ 10205 719
+ 10206 6256
* 237 30
+ 9883 10208
+ 10209 736
+ 10210 724
+ 10211 6353
= 10207 10212
imp 10213 18
imp 10202 10214
imp 10215 18
imp 10216 18
imp 716 10217
imp 10218 18
imp 10219 18
imp 10193 10220
imp 10221 18
* 6942 6942
+ 10223 9905
* 6942 6943
+ 9913 10225
+ 10224 10226
+ 10227 9557
+ 10228 13
* 6981 6942
* 6942 6981
+ 10230 10231
* 6942 6971
+ 10233 9915
+ 10232 10234
+ 10235 9565
+ 10236 15
= 10229 10237
+ 7040 7042
+ 10239 9572
+ 10240 5
+ 7030 7032
+ 10242 9575
+ 10243 0
= 10241 10244
+ 9572 10242
+ 10246 9572
+ 10247 30
+ 9575 10239
+ 10249 9575
+ 10250 6
= 10248 10251
imp 10252 18
imp 10245 10253
imp 10254 18
imp 10255 799
imp 10256 18
imp 10257 18
imp 761 10258
imp 10259 18
imp 10260 18
all 10261
imp 10262 18
imp 10263 18
all 10264
imp 10265 18
imp 10266 18
all 10267
imp 10268 18
imp 10269 18
all 10270
imp 10271 18
imp 10272 18
all 10273
imp 10274 18
imp 10238 10275
imp 10222 10276
imp 10142 10277
imp 10065 10278
imp 10030 10279
imp 10006 10280
imp 8535 10281
imp 9987 10282
imp 9981 10283
imp 9976 10284
all 10285
all 10286
all 10287
all 10288
all 10289
all 10290
+ 6961 13
= 10292 9971
imp 9624 18
imp 10293 10294
imp 10295 18
imp 10296 18
+ 6256 13
= 10298 9982
imp 9634 18
imp 10299 10300
imp 10301 18
imp 10302 18
+ 6992 7003
+ 10304 9650
+ 10305 6942
+ 10304 9645
+ 10307 6961
= 10306 10308
+ 6992 9998
+ 9639 10310
+ 10311 9650
+ 10312 6971
* 32 1622
+ 10314 7003
+ 9639 10315
+ 10316 9645
+ 10317 6981
= 10313 10318
imp 10319 18
imp 10309 10320
imp 10321 18
* 1697 1697
+ 10323 1791
+ 10324 9661
+ 10325 6
* 1619 1697
+ 10327 10085
+ 10328 9658
+ 10329 5
= 10326 10330
* 1617 1697
+ 10332 1811
+ 9756 10333
+ 10334 9661
+ 10335 15
* 1624 1697
+ 10337 1799
+ 9762 10338
+ 10339 9658
+ 10340 30
= 10336 10341
imp 10342 18
imp 10331 10343
imp 10344 18
+ 7410 2462
+ 7416 1622
= 10346 10347
+ 7424 2475
+ 7431 2482
= 10349 10350
imp 10351 18
imp 10348 10352
imp 10353 18
imp 10354 18
imp 10345 10355
imp 10356 18
imp 10357 18
all 10358
imp 10359 18
imp 10360 18
all 10361
imp 10362 18
imp 10363 18
all 10364
imp 10365 18
imp 10366 18
all 10367
imp 10368 18
* 6961 5
+ 10370 10035
+ 10371 9723
+ 10372 13
* 6961 6
+ 10031 10374
+ 10375 9718
+ 10376 14
= 10373 10377
* 6961 30
+ 10379 10045
+ 10380 9709
+ 10381 9723
+ 10382 13
* 6961 15
+ 10040 10384
+ 10385 9713
+ 10386 9718
+ 10387 13
= 10383 10388
imp 10389 18
imp 10378 10390
imp 10391 18
imp 10392 18
all 10393
imp 10394 18
imp 10395 18
all 10396
imp 10397 18
imp 10398 18
all 10399
imp 10400 18
imp 10401 18
all 10402
imp 10403 18
* 6256 1697
+ 10405 10066
+ 10406 9749
* 6644 10407
* 1690 1697
* 6256 1619
+ 10409 10410
+ 10411 9744
* 6547 10412
+ 10408 10413
* 6256 1617
+ 10415 10076
* 1692 1697
+ 10417 10078
+ 10416 10418
+ 10419 9749
* 6353 10420
* 6256 1624
+ 10071 10422
* 1695 1697
+ 10424 10070
+ 10423 10425
+ 10426 9744
* 6450 10427
+ 10421 10428
+ 10414 10429
* 6945 2561
* 6943 1667
+ 10431 10432
+ 10433 9781
+ 10430 10434
* 6547 10407
* 6644 10412
+ 10436 10437
* 6450 10420
* 6353 10427
+ 10439 10440
+ 10438 10441
* 6943 2561
+ 10443 10104
+ 10444 9770
+ 10442 10445
= 10435 10446
* 6644 10420
* 6547 10427
+ 10448 10449
* 6450 10407
* 6353 10412
+ 10451 10452
+ 10450 10453
+ 10454 10429
* 6943 1672
+ 10093 10456
* 6741 2561
+ 10458 10092
+ 10457 10459
+ 10460 9781
+ 10455 10461
* 6547 10420
* 6644 10427
+ 10463 10464
* 6353 10407
* 6450 10412
+ 10466 10467
+ 10465 10468
+ 10469 10441
* 6943 1665
+ 10471 10132
* 6838 2561
+ 10473 10134
+ 10472 10474
+ 10475 9770
+ 10470 10476
= 10462 10477
imp 10478 18
imp 10447 10479
imp 10480 18
+ 2014 108
+ 2022 970
= 10482 10483
+ 2032 114
+ 2041 110
= 10485 10486
imp 10487 18
imp 10484 10488
imp 10489 18
imp 10490 18
imp 2007 10491
imp 10492 18
imp 10493 18
all 10494
imp 10495 18
imp 10496 18
all 10497
imp 10498 18
imp 10499 18
all 10500
imp 10501 18
imp 10502 18
all 10503
imp 10504 18
* 234 0
+ 10506 674
+ 10507 719
+ 10508 6547
* 234 5
+ 722 10510
+ 10511 724
+ 10512 6644
= 10509 10513
* 234 6
+ 10515 692
+ 10516 730
+ 10517 719
+ 10518 6353
* 234 30
+ 667 10520
+ 10521 736
+ 10522 724
+ 10523 6450
= 10519 10524
imp 10525 18
imp 10514 10526
imp 10527 18
imp 10528 18
imp 716 10529
imp 10530 18
imp 10531 18
imp 10505 10532
imp 10533 18
* 6961 6961
+ 10535 10223
* 6961 6971
+ 10231 10537
+ 10536 10538
+ 10539 9906
+ 10540 13
* 6942 6961
* 6961 6942
+ 10542 10543
* 6961 6981
+ 10545 10233
+ 10544 10546
+ 10547 9914
+ 10548 15
= 10541 10549
+ 7035 5
+ 7045 0
= 10551 10552
+ 7051 30
+ 7057 6
= 10554 10555
imp 10556 18
imp 10553 10557
imp 10558 18
imp 10559 799
imp 10560 18
imp 10561 18
imp 761 10562
imp 10563 18
imp 10564 18
all 10565
imp 10566 18
imp 10567 18
all 10568
imp 10569 18
imp 10570 18
all 10571
imp 10572 18
imp 10573 18
all 10574
imp 10575 18
imp 10576 18
all 10577
imp 10578 18
imp 10550 10579
imp 10534 10580
imp 10481 10581
imp 10404 10582
imp 10369 10583
imp 10322 10584
imp 7526 10585
imp 10303 10586
imp 1616 10587
imp 10297 10588
all 10589
all 10590
all 10591
all 10592
all 10593
all 10594
all 10595
v n73
+ 10597 13
= 10598 10292
imp 9972 18
imp 10599 10600
imp 10601 18
imp 10602 18
+ 1670 13
= 10604 1608
imp 9977 18
imp 10605 10606
imp 10607 18
imp 10608 18
= 7718 10298
imp 9983 18
imp 10610 10611
imp 10612 18
imp 10613 18
+ 6939 6992
+ 10615 9999
+ 10616 6961
+ 10615 9994
+ 10618 10597
= 10617 10619
+ 6939 10314
+ 9988 10621
+ 10622 9999
+ 10623 6981
* 32 1624
+ 10625 6992
+ 9988 10626
+ 10627 9994
+ 10628 6942
= 10624 10629
imp 10630 18
imp 10620 10631
imp 10632 18
* 1695 1695
+ 10634 10323
+ 10635 1801
+ 10636 6
* 1697 1695
+ 10638 10424
+ 10639 1793
+ 10640 5
= 10637 10641
* 1619 1695
+ 10643 10332
+ 10079 10644
+ 10645 1801
+ 10646 15
* 1617 1695
+ 10648 10327
+ 10086 10649
+ 10650 1793
+ 10651 30
= 10647 10652
imp 10653 18
imp 10642 10654
imp 10655 18
+ 7370 7413
+ 10657 1861
+ 10658 1622
+ 7352 7407
+ 10660 1852
+ 10661 1624
= 10659 10662
+ 7321 7428
+ 1832 10664
+ 10665 1861
+ 10666 2482
+ 7337 7421
+ 1840 10668
+ 10669 1852
+ 10670 2462
= 10667 10671
imp 10672 18
imp 10663 10673
imp 10674 18
imp 10675 18
imp 10656 10676
imp 10677 18
imp 10678 18
all 10679
imp 10680 18
imp 10681 18
all 10682
imp 10683 18
imp 10684 18
all 10685
imp 10686 18
imp 10687 18
all 10688
imp 10689 18
* 10597 5
+ 10691 10374
+ 10692 10046
+ 10693 13
* 10597 6
+ 10370 10695
+ 10696 10041
+ 10697 14
= 10694 10698
* 10597 30
+ 10700 10384
+ 10701 10032
+ 10702 10046
+ 10703 13
* 10597 15
+ 10379 10705
+ 10706 10036
+ 10707 10041
+ 10708 13
= 10704 10709
imp 10710 18
imp 10699 10711
imp 10712 18
imp 10713 18
all 10714
imp 10715 18
imp 10716 18
all 10717
imp 10718 18
imp 10719 18
all 10720
imp 10721 18
imp 10722 18
all 10723
imp 10724 18
* 6353 1695
+ 10726 10405
+ 10727 10072
* 6741 10728
* 6256 1695
* 6353 1697
+ 10730 10731
+ 10732 10067
* 6644 10733
+ 10729 10734
* 6353 1619
+ 10736 10415
* 1690 1695
+ 10738 10417
+ 10737 10739
+ 10740 10072
* 6450 10741
* 6353 1617
+ 10410 10743
* 1692 1695
+ 10745 10409
+ 10744 10746
+ 10747 10067
* 6547 10748
+ 10742 10749
+ 10735 10750
* 6943 2475
* 6971 2561
+ 10752 10753
+ 10754 10105
+ 10751 10755
* 6644 10728
* 6741 10733
+ 10757 10758
* 6547 10741
* 6450 10748
+ 10760 10761
+ 10759 10762
* 6971 2475
+ 10764 10443
+ 10765 10094
+ 10763 10766
= 10756 10767
* 6741 10741
* 6644 10748
+ 10769 10770
* 6547 10728
* 6450 10733
+ 10772 10773
+ 10771 10774
+ 10775 10750
* 6971 1665
+ 10432 10777
* 6838 2475
+ 10779 10431
+ 10778 10780
+ 10781 10105
+ 10776 10782
* 6644 10741
* 6741 10748
+ 10784 10785
* 6450 10728
* 6547 10733
+ 10787 10788
+ 10786 10789
+ 10790 10762
* 6971 1667
+ 10792 10471
* 6945 2475
+ 10794 10473
+ 10793 10795
+ 10796 10094
+ 10791 10797
= 10783 10798
imp 10799 18
imp 10768 10800
imp 10801 18
+ 7128 108
+ 7133 246
= 10803 10804
+ 7140 114
+ 7146 110
= 10806 10807
imp 10808 18
imp 10805 10809
imp 10810 18
imp 10811 18
imp 7124 10812
imp 10813 18
imp 10814 18
all 10815
imp 10816 18
imp 10817 18
all 10818
imp 10819 18
imp 10820 18
all 10821
imp 10822 18
imp 10823 18
all 10824
imp 10825 18
+ 720 6644
+ 725 6741
= 10827 10828
+ 732 6450
+ 738 6547
= 10830 10831
imp 10832 18
imp 10829 10833
imp 10834 18
imp 10835 18
imp 716 10836
imp 10837 18
imp 10838 18
imp 10826 10839
imp 10840 18
* 10597 10597
+ 10842 10535
* 10597 6981
+ 10543 10844
+ 10843 10845
+ 10846 10224
+ 10847 13
* 6961 10597
* 10597 6961
+ 10849 10850
* 10597 6942
+ 10852 10545
+ 10851 10853
+ 10854 10232
+ 10855 15
= 10848 10856
+ 7006 7039
+ 10858 10239
+ 10859 5
+ 6996 7029
+ 10861 10242
+ 10862 0
= 10860 10863
+ 10239 10861
+ 10865 10239
+ 10866 30
+ 10242 10858
+ 10868 10242
+ 10869 6
= 10867 10870
imp 10871 18
imp 10864 10872
imp 10873 18
imp 10874 799
imp 10875 18
imp 10876 18
imp 761 10877
imp 10878 18
imp 10879 18
all 10880
imp 10881 18
imp 10882 18
all 10883
imp 10884 18
imp 10885 18
all 10886
imp 10887 18
imp 10888 18
all 10889
imp 10890 18
imp 10891 18
all 10892
imp 10893 18
imp 10857 10894
imp 10841 10895
imp 10802 10896
imp 10725 10897
imp 10690 10898
imp 10633 10899
imp 9284 10900
imp 10614 10901
imp 10609 10902
imp 10603 10903
all 10904
all 10905
all 10906
all 10907
all 10908
all 10909
all 10910
all 10911
v n74
+ 10913 13
= 10914 10598
imp 10293 18
imp 10915 10916
imp 10917 18
imp 10918 18
= 7541 10604
= 1608 251
imp 10921 18
imp 10920 10922
imp 10923 18
imp 10924 18
imp 10299 18
imp 7719 10926
imp 10927 18
imp 10928 18
+ 6957 6939
+ 10930 10315
+ 10931 10597
+ 10930 10310
+ 10933 10913
= 10932 10934
+ 6957 10625
+ 10304 10936
+ 10937 10315
+ 10938 6942
* 32 1617
+ 10940 6939
+ 10304 10941
+ 10942 10310
+ 10943 6961
= 10939 10944
imp 10945 18
imp 10935 10946
imp 10947 18
* 1692 1692
+ 10949 10634
+ 10950 10328
+ 10951 6
* 1695 1692
+ 10953 10745
+ 10954 10324
+ 10955 5
= 10952 10956
* 1697 1692
+ 10958 10643
+ 10418 10959
+ 10960 10328
+ 10961 15
* 1619 1692
+ 10963 10638
+ 10425 10964
+ 10965 10324
+ 10966 30
= 10962 10967
imp 10968 18
imp 10957 10969
imp 10970 18
+ 7353 7429
+ 10972 1624
+ 7371 7422
+ 10974 1617
= 10973 10975
+ 7408 7338
+ 10977 7429
+ 10978 2462
+ 7414 7322
+ 10980 7422
+ 10981 1622
= 10979 10982
imp 10983 18
imp 10976 10984
imp 10985 18
imp 10986 18
imp 10971 10987
imp 10988 18
imp 10989 18
all 10990
imp 10991 18
imp 10992 18
all 10993
imp 10994 18
imp 10995 18
all 10996
imp 10997 18
imp 10998 18
all 10999
imp 11000 18
* 10913 5
+ 11002 10695
+ 11003 10385
+ 11004 13
* 10913 6
+ 10691 11006
+ 11007 10380
+ 11008 14
= 11005 11009
* 10913 30
+ 11011 10705
+ 11012 10371
+ 11013 10385
+ 11014 13
* 10913 15
+ 10700 11016
+ 11017 10375
+ 11018 10380
+ 11019 13
= 11015 11020
imp 11021 18
imp 11010 11022
imp 11023 18
imp 11024 18
all 11025
imp 11026 18
imp 11027 18
all 11028
imp 11029 18
imp 11030 18
all 11031
imp 11032 18
imp 11033 18
all 11034
imp 11035 18
* 6450 1692
+ 11037 10726
+ 11038 10411
* 6838 11039
* 6353 1692
* 6450 1695
+ 11041 11042
+ 11043 10406
* 6741 11044
+ 11040 11045
* 6450 1697
+ 11047 10736
* 6256 1692
+ 11049 10738
+ 11048 11050
+ 11051 10411
* 6547 11052
* 6450 1619
+ 10731 11054
* 1690 1692
+ 11056 10730
+ 11055 11057
+ 11058 10406
* 6644 11059
+ 11053 11060
+ 11046 11061
* 6971 2482
* 6981 2475
+ 11063 11064
+ 11065 10444
+ 11062 11066
* 6741 11039
* 6838 11044
+ 11068 11069
* 6644 11052
* 6547 11059
+ 11071 11072
+ 11070 11073
* 6981 2482
+ 11075 10764
+ 11076 10433
+ 11074 11077
= 11067 11078
* 6838 11052
* 6741 11059
+ 11080 11081
* 6644 11039
* 6547 11044
+ 11083 11084
+ 11082 11085
+ 11086 11061
* 6981 1667
+ 10753 11088
* 6945 2482
+ 11090 10752
+ 11089 11091
+ 11092 10444
+ 11087 11093
* 6741 11052
* 6838 11059
+ 11095 11096
* 6547 11039
* 6644 11044
+ 11098 11099
+ 11097 11100
+ 11101 11073
* 6981 2561
+ 11103 10792
* 6943 2482
+ 11105 10794
+ 11104 11106
+ 11107 10433
+ 11102 11108
= 11094 11109
imp 11110 18
imp 11079 11111
imp 11112 18
* 514 1667
* 1667 514
+ 11114 11115
+ 7773 11116
+ 11117 6
+ 1969 585
+ 7777 11119
+ 11120 5
= 11118 11121
* 2561 514
+ 7188 11123
* 514 2561
+ 7782 11125
+ 11124 11126
+ 11127 11116
+ 11128 15
* 2475 514
+ 7101 11130
* 514 2475
+ 11132 7100
+ 11131 11133
+ 11134 11119
+ 11135 30
= 11129 11136
imp 11137 18
imp 11122 11138
imp 11139 18
+ 2037 616
+ 7798 11141
+ 11142 108
+ 2028 624
+ 7802 11144
+ 11145 246
= 11143 11146
+ 2008 630
+ 11148 7807
+ 11149 11141
+ 11150 114
+ 2016 639
+ 11152 7812
+ 11153 11144
+ 11154 110
= 11151 11155
imp 11156 18
imp 11147 11157
imp 11158 18
imp 11159 18
imp 11140 11160
imp 11161 18
imp 11162 18
all 11163
imp 11164 18
imp 11165 18
all 11166
imp 11167 18
imp 11168 18
all 11169
imp 11170 18
imp 11171 18
all 11172
imp 11173 18
+ 720 6741
+ 725 6838
= 11175 11176
+ 732 6547
+ 738 6644
= 11178 11179
imp 11180 18
imp 11177 11181
imp 11182 18
imp 11183 18
imp 716 11184
imp 11185 18
imp 11186 18
imp 11174 11187
imp 11188 18
* 10913 10913
+ 11190 10842
* 10913 6942
+ 10850 11192
+ 11191 11193
+ 11194 10536
+ 11195 13
* 10597 10913
* 10913 10597
+ 11197 11198
* 10913 6961
+ 11200 10852
+ 11199 11201
+ 11202 10544
+ 11203 15
= 11196 11204
+ 7029 766
+ 6997 11206
+ 11207 5
+ 7039 774
+ 7007 11209
+ 11210 0
= 11208 11211
+ 11206 7007
+ 11213 11206
+ 11214 30
+ 11209 6997
+ 11216 11209
+ 11217 6
= 11215 11218
imp 11219 18
imp 11212 11220
imp 11221 18
imp 11222 799
imp 11223 18
imp 11224 18
imp 761 11225
imp 11226 18
imp 11227 18
all 11228
imp 11229 18
imp 11230 18
all 11231
imp 11232 18
imp 11233 18
all 11234
imp 11235 18
imp 11236 18
all 11237
imp 11238 18
imp 11239 18
all 11240
imp 11241 18
imp 11205 11242
imp 11189 11243
imp 11113 11244
imp 11036 11245
imp 11001 11246
imp 10948 11247
imp 9638 11248
imp 10929 11249
imp 10925 11250
imp 10919 11251
all 11252
all 11253
all 11254
all 11255
all 11256
all 11257
all 11258
all 11259
all 11260
v n75
+ 11262 13
= 11263 10914
imp 10599 18
imp 11264 11265
imp 11266 18
imp 11267 18
imp 7542 253
imp 11269 18
imp 11270 18
imp 10610 18
imp 7726 11272
imp 11273 18
imp 11274 18
+ 6955 6957
+ 11276 10626
+ 11277 10913
+ 11276 10621
+ 11279 11262
= 11278 11280
+ 6955 10940
+ 10615 11282
+ 11283 10626
+ 11284 6961
* 32 1619
+ 11286 6957
+ 10615 11287
+ 11288 10621
+ 11289 10597
= 11285 11290
imp 11291 18
imp 11281 11292
imp 11293 18
* 1690 1690
+ 11295 10949
+ 11296 10639
+ 11297 6
* 1692 1690
+ 11299 11056
+ 11300 10635
+ 11301 5
= 11298 11302
* 1695 1690
+ 11304 10958
+ 10739 11305
+ 11306 10639
+ 11307 15
* 1697 1690
+ 11309 10953
+ 10746 11310
+ 11311 10635
+ 11312 30
= 11308 11313
imp 11314 18
imp 11303 11315
imp 11316 18
+ 7334 7369
+ 11318 10668
+ 11319 1617
+ 7318 7351
+ 11321 10664
+ 11322 1619
= 11320 11323
+ 7373 7320
+ 10657 11325
+ 11326 10668
+ 11327 1622
+ 7355 7336
+ 10660 11329
+ 11330 10664
+ 11331 1624
= 11328 11332
imp 11333 18
imp 11324 11334
imp 11335 18
imp 11336 18
imp 11317 11337
imp 11338 18
imp 11339 18
all 11340
imp 11341 18
imp 11342 18
all 11343
imp 11344 18
imp 11345 18
all 11346
imp 11347 18
imp 11348 18
all 11349
imp 11350 18
* 11262 5
+ 11352 11006
+ 11353 10706
+ 11354 13
* 11262 6
+ 11002 11356
+ 11357 10701
+ 11358 14
= 11355 11359
* 11262 30
+ 11361 11016
+ 11362 10692
+ 11363 10706
+ 11364 13
* 11262 15
+ 11011 11366
+ 11367 10696
+ 11368 10701
+ 11369 13
= 11365 11370
imp 11371 18
imp 11360 11372
imp 11373 18
imp 11374 18
all 11375
imp 11376 18
imp 11377 18
all 11378
imp 11379 18
imp 11380 18
all 11381
imp 11382 18
imp 11383 18
all 11384
imp 11385 18
* 6547 1690
+ 11387 11037
+ 11388 10732
* 6945 11389
* 6450 1690
* 6547 1692
+ 11391 11392
+ 11393 10727
* 6838 11394
+ 11390 11395
* 6547 1695
+ 11397 11047
* 6353 1690
+ 11399 11049
+ 11398 11400
+ 11401 10732
* 6644 11402
* 6547 1697
+ 11042 11404
* 6256 1690
+ 11406 11041
+ 11405 11407
+ 11408 10727
* 6741 11409
+ 11403 11410
+ 11396 11411
* 6981 2462
* 6942 2482
+ 11413 11414
+ 11415 10765
+ 11412 11416
* 6838 11389
* 6945 11394
+ 11418 11419
* 6741 11402
* 6644 11409
+ 11421 11422
+ 11420 11423
* 6942 2462
+ 11425 11075
+ 11426 10754
+ 11424 11427
= 11417 11428
* 6945 11402
* 6838 11409
+ 11430 11431
* 6741 11389
* 6644 11394
+ 11433 11434
+ 11432 11435
+ 11436 11411
* 6942 2561
+ 11064 11438
* 6943 2462
+ 11440 11063
+ 11439 11441
+ 11442 10765
+ 11437 11443
* 6838 11402
* 6945 11409
+ 11445 11446
* 6644 11389
* 6741 11394
+ 11448 11449
+ 11447 11450
+ 11451 11423
* 6942 2475
+ 11453 11103
* 6971 2462
+ 11455 11105
+ 11454 11456
+ 11457 10754
+ 11452 11458
= 11444 11459
imp 11460 18
imp 11429 11461
imp 11462 18
+ 8160 578
+ 11464 6
+ 8164 586
+ 11466 5
= 11465 11467
* 2482 512
+ 11469 11130
* 512 2482
+ 11471 11132
+ 11470 11472
+ 11473 578
+ 11474 15
* 2475 512
* 2482 514
+ 11476 11477
* 514 2482
* 512 2475
+ 11479 11480
+ 11478 11481
+ 11482 586
+ 11483 30
= 11475 11484
imp 11485 18
imp 11468 11486
imp 11487 18
+ 8183 617
+ 11489 108
+ 8187 625
+ 11491 246
= 11490 11492
+ 631 8192
+ 11494 617
+ 11495 114
+ 640 8197
+ 11497 625
+ 11498 110
= 11496 11499
imp 11500 18
imp 11493 11501
imp 11502 18
imp 11503 18
imp 11488 11504
imp 11505 18
imp 11506 18
all 11507
imp 11508 18
imp 11509 18
all 11510
imp 11511 18
imp 11512 18
all 11513
imp 11514 18
imp 11515 18
all 11516
imp 11517 18
+ 720 6838
+ 725 6945
= 11519 11520
+ 732 6644
+ 738 6741
= 11522 11523
imp 11524 18
imp 11521 11525
imp 11526 18
imp 11527 18
imp 716 11528
imp 11529 18
imp 11530 18
imp 11518 11531
imp 11532 18
* 11262 11262
+ 11534 11190
* 11262 6961
+ 11198 11536
+ 11535 11537
+ 11538 10843
+ 11539 13
* 10913 11262
* 11262 10913
+ 11541 11542
* 11262 10597
+ 11544 11200
+ 11543 11545
+ 11546 10851
+ 11547 15
= 11540 11548
+ 7003 7005
+ 11550 767
+ 11551 5
+ 6993 6995
+ 11553 775
+ 11554 0
= 11552 11555
+ 767 11553
+ 11557 767
+ 11558 30
+ 775 11550
+ 11560 775
+ 11561 6
= 11559 11562
imp 11563 18
imp 11556 11564
imp 11565 18
imp 11566 799
imp 11567 18
imp 11568 18
imp 761 11569
imp 11570 18
imp 11571 18
all 11572
imp 11573 18
imp 11574 18
all 11575
imp 11576 18
imp 11577 18
all 11578
imp 11579 18
imp 11580 18
all 11581
imp 11582 18
imp 11583 18
all 11584
imp 11585 18
imp 11549 11586
imp 11533 11587
imp 11463 11588
imp 11386 11589
imp 11351 11590
imp 11294 11591
imp 9987 11592
imp 11275 11593
imp 11271 11594
imp 11268 11595
all 11596
all 11597
all 11598
all 11599
all 11600
all 11601
all 11602
all 11603
all 11604
all 11605
v n76
+ 11607 13
= 11608 11263
imp 10915 18
imp 11609 11610
imp 11611 18
imp 11612 18
= 7538 248
imp 11614 253
imp 11615 18
imp 11616 18
+ 6935 6955
+ 11618 10941
+ 11619 11262
+ 11618 10936
+ 11621 11607
= 11620 11622
+ 6935 11286
+ 10930 11624
+ 11625 10941
+ 11626 10597
* 32 1697
+ 11628 6955
+ 10930 11629
+ 11630 10936
+ 11631 10913
= 11627 11632
imp 11633 18
imp 11623 11634
imp 11635 18
* 6256 6256
+ 11637 11295
+ 11638 10954
+ 11639 6
* 1690 6256
+ 11641 11406
+ 11642 10950
+ 11643 5
= 11640 11644
* 1692 6256
+ 11646 11304
+ 11050 11647
+ 11648 10954
+ 11649 15
* 1695 6256
+ 11651 11299
+ 11057 11652
+ 11653 10950
+ 11654 30
= 11650 11655
imp 11656 18
imp 11645 11657
imp 11658 18
+ 7323 1619
+ 7339 1697
= 11660 11661
+ 7358 1624
+ 7376 1617
= 11663 11664
imp 11665 18
imp 11662 11666
imp 11667 18
imp 11668 18
imp 11659 11669
imp 11670 18
imp 11671 18
all 11672
imp 11673 18
imp 11674 18
all 11675
imp 11676 18
imp 11677 18
all 11678
imp 11679 18
imp 11680 18
all 11681
imp 11682 18
* 11607 5
+ 11684 11356
+ 11685 11017
+ 11686 13
* 11607 6
+ 11352 11688
+ 11689 11012
+ 11690 14
= 11687 11691
* 11607 30
+ 11693 11366
+ 11694 11003
+ 11695 11017
+ 11696 13
* 11607 15
+ 11361 11698
+ 11699 11007
+ 11700 11012
+ 11701 13
= 11697 11702
imp 11703 18
imp 11692 11704
imp 11705 18
imp 11706 18
all 11707
imp 11708 18
imp 11709 18
all 11710
imp 11711 18
imp 11712 18
all 11713
imp 11714 18
imp 11715 18
all 11716
imp 11717 18
* 6644 6256
+ 11719 11387
+ 11720 11043
* 6943 11721
* 6547 6256
* 6644 1690
+ 11723 11724
+ 11725 11038
* 6945 11726
+ 11722 11727
* 6644 1692
+ 11729 11397
* 6450 6256
+ 11731 11399
+ 11730 11732
+ 11733 11043
* 6741 11734
* 6644 1695
+ 11392 11736
* 6353 6256
+ 11738 11391
+ 11737 11739
+ 11740 11038
* 6838 11741
+ 11735 11742
+ 11728 11743
* 6942 1622
* 6961 2462
+ 11745 11746
+ 11747 11076
+ 11744 11748
* 6945 11721
* 6943 11726
+ 11750 11751
* 6838 11734
* 6741 11741
+ 11753 11754
+ 11752 11755
* 6961 1622
+ 11757 11425
+ 11758 11065
+ 11756 11759
= 11749 11760
* 6943 11734
* 6945 11741
+ 11762 11763
* 6838 11721
* 6741 11726
+ 11765 11766
+ 11764 11767
+ 11768 11743
* 6961 2475
+ 11414 11770
* 6971 1622
+ 11772 11413
+ 11771 11773
+ 11774 11076
+ 11769 11775
* 6945 11734
* 6943 11741
+ 11777 11778
* 6741 11721
* 6838 11726
+ 11780 11781
+ 11779 11782
+ 11783 11755
* 6961 2482
+ 11785 11453
* 6981 1622
+ 11787 11455
+ 11786 11788
+ 11789 11065
+ 11784 11790
= 11776 11791
imp 11792 18
imp 11761 11793
imp 11794 18
+ 8559 574
+ 11796 578
+ 11797 6
* 509 2462
* 2462 509
+ 11799 11800
+ 11801 586
+ 11802 5
= 11798 11803
* 2462 512
+ 11805 591
* 512 2462
+ 11807 594
+ 11806 11808
+ 11809 578
+ 11810 15
* 2462 514
+ 599 11812
* 514 2462
+ 11814 603
+ 11813 11815
+ 11816 586
+ 11817 30
= 11811 11818
imp 11819 18
imp 11804 11820
imp 11821 18
+ 8582 613
+ 11823 617
+ 11824 108
+ 8586 621
+ 11826 625
+ 11827 246
= 11825 11828
+ 8591 633
+ 631 11830
+ 11831 617
+ 11832 114
+ 8596 642
+ 640 11834
+ 11835 625
+ 11836 110
= 11833 11837
imp 11838 18
imp 11829 11839
imp 11840 18
imp 11841 18
imp 11822 11842
imp 11843 18
imp 11844 18
all 11845
imp 11846 18
imp 11847 18
all 11848
imp 11849 18
imp 11850 18
all 11851
imp 11852 18
imp 11853 18
all 11854
imp 11855 18
+ 720 6945
+ 725 6943
= 11857 11858
+ 732 6741
+ 738 6838
= 11860 11861
imp 11862 18
imp 11859 11863
imp 11864 18
imp 11865 18
imp 716 11866
imp 11867 18
imp 11868 18
imp 11856 11869
imp 11870 18
* 11607 11607
+ 11872 11534
* 11607 10597
+ 11542 11874
+ 11873 11875
+ 11876 11191
+ 11877 13
* 11262 11607
* 11607 11262
+ 11879 11880
* 11607 10913
+ 11882 11544
+ 11881 11883
+ 11884 11199
+ 11885 15
= 11878 11886
+ 6992 763
+ 11888 767
+ 11889 5
+ 7002 771
+ 11891 775
+ 11892 0
= 11890 11893
+ 767 11891
+ 11895 767
+ 11896 30
+ 775 11888
+ 11898 775
+ 11899 6
= 11897 11900
imp 11901 18
imp 11894 11902
imp 11903 18
imp 11904 799
imp 11905 18
imp 11906 18
imp 761 11907
imp 11908 18
imp 11909 18
all 11910
imp 11911 18
imp 11912 18
all 11913
imp 11914 18
imp 11915 18
all 11916
imp 11917 18
imp 11918 18
all 11919
imp 11920 18
imp 11921 18
all 11922
imp 11923 18
imp 11887 11924
imp 11871 11925
imp 11795 11926
imp 11718 11927
imp 11683 11928
imp 11636 11929
imp 10303 11930
imp 7723 11931
imp 11617 11932
imp 11613 11933
all 11934
all 11935
all 11936
all 11937
all 11938
all 11939
all 11940
all 11941
all 11942
all 11943
all 11944
v n77
+ 11946 13
= 11947 11608
imp 11264 18
imp 11948 11949
imp 11950 18
imp 11951 18
* 13 1695
+ 11953 6935
+ 11954 11287
+ 11955 11607
+ 11954 11282
+ 11957 11946
= 11956 11958
+ 11953 11628
+ 11276 11960
+ 11961 11287
+ 11962 10913
* 32 1695
+ 11964 6935
+ 11276 11965
+ 11966 11282
+ 11967 11262
= 11963 11968
imp 11969 18
imp 11959 11970
imp 11971 18
+ 7640 11637
+ 11973 11300
+ 11974 6
* 6256 6353
+ 11976 11738
+ 11977 11296
+ 11978 5
= 11975 11979
* 1690 6353
+ 11981 11646
+ 11400 11982
+ 11983 11300
+ 11984 15
* 1692 6353
+ 11986 11641
+ 11407 11987
+ 11988 11296
+ 11989 30
= 11985 11990
imp 11991 18
imp 11980 11992
imp 11993 18
* 5 6353
+ 11995 7333
+ 11996 11329
+ 11997 1697
* 6 6353
+ 11999 7317
+ 12000 11325
+ 12001 1695
= 11998 12002
* 30 6353
+ 12004 7372
+ 11318 12005
+ 12006 11329
+ 12007 1617
* 15 6353
+ 12009 7354
+ 11321 12010
+ 12011 11325
+ 12012 1619
= 12008 12013
imp 12014 18
imp 12003 12015
imp 12016 18
imp 12017 18
imp 11994 12018
imp 12019 18
imp 12020 18
all 12021
imp 12022 18
imp 12023 18
all 12024
imp 12025 18
imp 12026 18
all 12027
imp 12028 18
imp 12029 18
all 12030
imp 12031 18
* 11946 5
+ 12033 11688
+ 12034 11367
+ 12035 13
* 11946 6
+ 11684 12037
+ 12038 11362
+ 12039 14
= 12036 12040
* 11946 30
+ 12042 11698
+ 12043 11353
+ 12044 11367
+ 12045 13
* 11946 15
+ 11693 12047
+ 12048 11357
+ 12049 11362
+ 12050 13
= 12046 12051
imp 12052 18
imp 12041 12053
imp 12054 18
imp 12055 18
all 12056
imp 12057 18
imp 12058 18
all 12059
imp 12060 18
imp 12061 18
all 12062
imp 12063 18
imp 12064 18
all 12065
imp 12066 18
* 6741 6353
+ 12068 11719
+ 12069 11393
* 6971 12070
* 6741 6256
+ 7636 12072
+ 12073 11388
* 6943 12074
+ 12071 12075
* 6741 1690
+ 12077 11729
+ 7648 11731
+ 12078 12079
+ 12080 11393
* 6838 12081
* 6741 1692
+ 11724 12083
+ 7652 11723
+ 12084 12085
+ 12086 11388
* 6945 12087
+ 12082 12088
+ 12076 12089
* 6961 1624
* 10597 1622
+ 12091 12092
+ 12093 11426
+ 12090 12094
* 6943 12070
* 6971 12074
+ 12096 12097
* 6945 12081
* 6838 12087
+ 12099 12100
+ 12098 12101
* 10597 1624
+ 12103 11757
+ 12104 11415
+ 12102 12105
= 12095 12106
* 6971 12081
* 6943 12087
+ 12108 12109
* 6945 12070
* 6838 12074
+ 12111 12112
+ 12110 12113
+ 12114 12089
* 10597 2482
+ 11746 12116
* 6981 1624
+ 12118 11745
+ 12117 12119
+ 12120 11426
+ 12115 12121
* 6943 12081
* 6971 12087
+ 12123 12124
* 6838 12070
* 6945 12074
+ 12126 12127
+ 12125 12128
+ 12129 12101
* 10597 2462
+ 12131 11785
* 6942 1624
+ 12133 11787
+ 12132 12134
+ 12135 11415
+ 12130 12136
= 12122 12137
imp 12138 18
imp 12107 12139
imp 12140 18
+ 720 6943
+ 725 6971
= 12142 12143
+ 732 6838
+ 738 6945
= 12145 12146
imp 12147 18
imp 12144 12148
imp 12149 18
imp 12150 18
imp 716 12151
imp 12152 18
imp 12153 18
imp 665 12154
imp 12155 18
* 11946 11946
+ 12157 11872
* 11946 10913
+ 11880 12159
+ 12158 12160
+ 12161 11535
+ 12162 13
* 11607 11946
* 11946 11607
+ 12164 12165
* 11946 11262
+ 12167 11882
+ 12166 12168
+ 12169 11543
+ 12170 15
= 12163 12171
imp 12172 819
imp 12156 12173
imp 12141 12174
imp 12067 12175
imp 12032 12176
imp 11972 12177
imp 10614 12178
imp 7730 12179
imp 256 12180
imp 11952 12181
all 12182
all 12183
all 12184
all 12185
all 12186
all 12187
all 12188
all 12189
all 12190
all 12191
all 12192
all 12193
v n78
+ 12195 13
= 12196 11947
imp 11609 18
imp 12197 12198
imp 12199 18
imp 12200 18
* 13 1692
+ 12202 11953
+ 12203 11629
+ 12204 11946
+ 12203 11624
+ 12206 12195
= 12205 12207
+ 12202 11964
+ 11618 12209
+ 12210 11629
+ 12211 11262
* 32 1692
+ 12213 11953
+ 11618 12214
+ 12215 11624
+ 12216 11607
= 12212 12217
imp 12218 18
imp 12208 12219
imp 12220 18
+ 7641 11642
+ 12222 6
+ 7653 11638
+ 12224 5
= 12223 12225
* 6256 6450
+ 12227 11981
+ 11732 12228
+ 12229 11642
+ 12230 15
* 1690 6450
+ 12232 11976
+ 11739 12233
+ 12234 11638
+ 12235 30
= 12231 12236
imp 12237 18
imp 12226 12238
imp 12239 18
* 5 6450
+ 12241 11999
+ 12242 7374
+ 12243 1695
* 6 6450
+ 12245 11995
+ 12246 7356
+ 12247 1692
= 12244 12248
* 30 6450
+ 12250 12009
+ 7319 12251
+ 12252 7374
+ 12253 384
* 15 6450
+ 12255 12004
+ 7335 12256
+ 12257 7356
+ 12258 1697
= 12254 12259
imp 12260 18
imp 12249 12261
imp 12262 18
imp 12263 18
imp 12240 12264
imp 12265 18
imp 12266 18
all 12267
imp 12268 18
imp 12269 18
all 12270
imp 12271 18
imp 12272 18
all 12273
imp 12274 18
imp 12275 18
all 12276
imp 12277 18
* 12195 5
+ 12279 12037
+ 12280 11699
+ 12281 13
* 12195 6
+ 12033 12283
+ 12284 11694
+ 12285 14
= 12282 12286
* 12195 30
+ 12288 12047
+ 12289 11685
+ 12290 11699
+ 12291 13
* 12195 15
+ 12042 12293
+ 12294 11689
+ 12295 11694
+ 12296 13
= 12292 12297
imp 12298 18
imp 12287 12299
imp 12300 18
imp 12301 18
all 12302
imp 12303 18
imp 12304 18
all 12305
imp 12306 18
imp 12307 18
all 12308
imp 12309 18
imp 12310 18
all 12311
imp 12312 18
* 6838 6450
+ 12314 12068
+ 12315 11725
* 6981 12316
* 6838 6353
+ 8056 12318
+ 12319 11720
* 6971 12320
+ 12317 12321
* 6838 6256
+ 12323 12077
+ 12324 7649
+ 12325 11725
* 6945 12326
* 6838 1690
+ 12072 12328
+ 12329 7637
+ 12330 11720
* 6943 12331
+ 12327 12332
+ 12322 12333
* 10597 1617
* 10913 1624
+ 12335 12336
* 6942 514
+ 11757 12338
+ 12337 12339
+ 12334 12340
* 6971 12316
* 6981 12320
+ 12342 12343
* 6943 12326
* 6945 12331
+ 12345 12346
+ 12344 12347
* 10913 1617
+ 12349 12103
* 6961 514
+ 11745 12351
+ 12350 12352
+ 12348 12353
= 12341 12354
* 6981 12326
* 6971 12331
+ 12356 12357
* 6943 12316
* 6945 12320
+ 12359 12360
+ 12358 12361
+ 12362 12333
* 10913 514
+ 12092 12364
* 6942 1617
+ 12366 12091
+ 12365 12367
+ 12368 12339
+ 12363 12369
* 6971 12326
* 6981 12331
+ 12371 12372
* 6945 12316
* 6943 12320
+ 12374 12375
+ 12373 12376
+ 12377 12347
* 10913 1622
* 10597 514
+ 12379 12380
* 6961 1617
+ 12382 12133
+ 12381 12383
+ 12384 12352
+ 12378 12385
= 12370 12386
imp 12387 18
imp 12355 12388
imp 12389 18
+ 720 6971
+ 725 6981
= 12391 12392
+ 732 6945
+ 738 6943
= 12394 12395
imp 12396 18
imp 12393 12397
imp 12398 18
imp 12399 18
imp 716 12400
imp 12401 18
imp 12402 18
imp 665 12403
imp 12404 18
* 12195 12195
+ 12406 12157
* 12195 11262
+ 12165 12408
+ 12407 12409
+ 12410 11873
+ 12411 13
* 11946 12195
* 12195 11946
+ 12413 12414
* 12195 11607
+ 12416 12167
+ 12415 12417
+ 12418 11881
+ 12419 15
= 12412 12420
imp 12421 819
imp 12405 12422
imp 12390 12423
imp 12313 12424
imp 12278 12425
imp 12221 12426
imp 10929 12427
imp 8126 12428
imp 256 12429
imp 12201 12430
all 12431
all 12432
all 12433
all 12434
all 12435
all 12436
all 12437
all 12438
all 12439
all 12440
all 12441
all 12442
all 12443
v n79
+ 12445 13
= 12446 12196
imp 11948 18
imp 12447 12448
imp 12449 18
imp 12450 18
* 13 1690
+ 12452 12202
+ 12453 11965
+ 12454 12195
+ 12453 11960
+ 12456 12445
= 12455 12457
+ 12452 12213
+ 11954 12459
+ 12460 11965
+ 12461 11607
* 32 1690
+ 12463 12202
+ 11954 12464
+ 12465 11960
+ 12466 11946
= 12462 12467
imp 12468 18
imp 12458 12469
imp 12470 18
+ 8059 11977
+ 12472 6
+ 8069 11973
+ 12474 5
= 12473 12475
* 6353 6547
+ 12477 12227
+ 12079 12478
+ 12479 11977
+ 12480 15
* 6256 6547
+ 12482 7651
+ 12085 12483
+ 12484 11973
+ 12485 30
= 12481 12486
imp 12487 18
imp 12476 12488
imp 12489 18
* 5 6547
+ 12491 12245
+ 12492 12010
+ 12493 1692
* 6 6547
+ 12495 12241
+ 12496 12005
+ 12497 1690
= 12494 12498
* 30 6547
+ 12500 12255
+ 11996 12501
+ 12502 12010
+ 12503 384
* 15 6547
+ 12505 12250
+ 12000 12506
+ 12507 12005
+ 12508 394
= 12504 12509
imp 12510 18
imp 12499 12511
imp 12512 18
imp 12513 18
imp 12490 12514
imp 12515 18
imp 12516 18
all 12517
imp 12518 18
imp 12519 18
all 12520
imp 12521 18
imp 12522 18
all 12523
imp 12524 18
imp 12525 18
all 12526
imp 12527 18
* 12445 5
+ 12529 12283
+ 12530 12048
+ 12531 13
* 12445 6
+ 12279 12533
+ 12534 12043
+ 12535 14
= 12532 12536
* 12445 30
+ 12538 12293
+ 12539 12034
+ 12540 12048
+ 12541 13
* 12445 15
+ 12288 12543
+ 12544 12038
+ 12545 12043
+ 12546 13
= 12542 12547
imp 12548 18
imp 12537 12549
imp 12550 18
imp 12551 18
all 12552
imp 12553 18
imp 12554 18
all 12555
imp 12556 18
imp 12557 18
all 12558
imp 12559 18
imp 12560 18
all 12561
imp 12562 18
* 6945 6547
+ 12564 12314
+ 12565 12073
* 6942 12566
* 6945 6450
+ 8458 12568
+ 12569 12069
* 6981 12570
+ 12567 12571
* 6945 6353
+ 12573 12323
+ 12574 8066
+ 12575 12073
* 6943 12576
* 6945 6256
+ 12318 12578
+ 12579 8057
+ 12580 12069
* 6971 12581
+ 12577 12582
+ 12572 12583
* 10913 1619
* 11262 1617
+ 12585 12586
* 10597 512
+ 12588 12351
+ 12587 12589
+ 12584 12590
* 6981 12566
* 6942 12570
+ 12592 12593
* 6971 12576
* 6943 12581
+ 12595 12596
+ 12594 12597
* 11262 1619
+ 12599 12349
* 6961 512
+ 12601 12380
+ 12600 12602
+ 12598 12603
= 12591 12604
* 6942 12576
* 6981 12581
+ 12606 12607
* 6971 12566
* 6943 12570
+ 12609 12610
+ 12608 12611
+ 12612 12583
* 10913 512
* 11262 514
+ 12614 12615
* 6961 1619
+ 12617 12335
+ 12616 12618
+ 12619 12589
+ 12613 12620
* 6981 12576
* 6942 12581
+ 12622 12623
* 6943 12566
* 6971 12570
+ 12625 12626
+ 12624 12627
+ 12628 12597
* 11262 512
+ 12630 12364
* 10597 1619
+ 12632 12382
+ 12631 12633
+ 12634 12602
+ 12629 12635
= 12621 12636
imp 12637 18
imp 12605 12638
imp 12639 18
+ 720 6981
+ 725 6942
= 12641 12642
+ 732 6943
+ 738 6971
= 12644 12645
imp 12646 18
imp 12643 12647
imp 12648 18
imp 12649 18
imp 716 12650
imp 12651 18
imp 12652 18
imp 665 12653
imp 12654 18
* 12445 12445
+ 12656 12406
* 12445 11607
+ 12414 12658
+ 12657 12659
+ 12660 12158
+ 12661 13
* 12195 12445
* 12445 12195
+ 12663 12664
* 12445 11946
+ 12666 12416
+ 12665 12667
+ 12668 12166
+ 12669 15
= 12662 12670
imp 12671 819
imp 12655 12672
imp 12640 12673
imp 12563 12674
imp 12528 12675
imp 12471 12676
imp 11275 12677
imp 8526 12678
imp 256 12679
imp 12451 12680
all 12681
all 12682
all 12683
all 12684
all 12685
all 12686
all 12687
all 12688
all 12689
all 12690
all 12691
all 12692
all 12693
all 12694
v n80
+ 12696 13
= 12697 12446
imp 12197 18
imp 12698 12699
imp 12700 18
imp 12701 18
* 13 6256
+ 12703 12452
+ 12704 12214
+ 12705 12445
+ 12704 12209
+ 12707 12696
= 12706 12708
+ 12703 12463
+ 12203 12710
+ 12711 12214
+ 12712 11946
* 32 6256
+ 12714 12452
+ 12203 12715
+ 12716 12209
+ 12717 12195
= 12713 12718
imp 12719 18
imp 12709 12720
imp 12721 18
+ 7634 7653
+ 12723 6
+ 7646 7641
+ 12725 5
= 12724 12726
* 6450 6644
+ 12728 12477
+ 7649 12729
+ 12730 7653
+ 12731 15
* 6353 6644
+ 12733 8068
+ 7637 12734
+ 12735 7641
+ 12736 30
= 12732 12737
imp 12738 18
imp 12727 12739
imp 12740 18
* 5 6644
+ 12742 12495
+ 12743 12256
+ 12744 364
* 6 6644
+ 12746 12491
+ 12747 12251
+ 12748 6256
= 12745 12749
* 30 6644
+ 12751 12505
+ 12242 12752
+ 12753 12256
+ 12754 384
* 15 6644
+ 12756 12500
+ 12246 12757
+ 12758 12251
+ 12759 394
= 12755 12760
imp 12761 18
imp 12750 12762
imp 12763 18
imp 12764 18
imp 12741 12765
imp 12766 18
imp 12767 18
all 12768
imp 12769 18
imp 12770 18
all 12771
imp 12772 18
imp 12773 18
all 12774
imp 12775 18
imp 12776 18
all 12777
imp 12778 18
* 12696 5
+ 12780 12533
+ 12781 12294
+ 12782 13
* 12696 6
+ 12529 12784
+ 12785 12289
+ 12786 14
= 12783 12787
* 12696 30
+ 12789 12543
+ 12790 12280
+ 12791 12294
+ 12792 13
* 12696 15
+ 12538 12794
+ 12795 12284
+ 12796 12289
+ 12797 13
= 12793 12798
imp 12799 18
imp 12788 12800
imp 12801 18
imp 12802 18
all 12803
imp 12804 18
imp 12805 18
all 12806
imp 12807 18
imp 12808 18
all 12809
imp 12810 18
imp 12811 18
all 12812
imp 12813 18
* 6943 6644
+ 12815 12564
+ 12816 12319
* 6961 12817
* 6943 6547
+ 8856 12819
+ 12820 12315
* 6942 12821
+ 12818 12822
* 6943 6450
+ 12824 12573
+ 12825 8467
+ 12826 12319
* 6971 12827
* 6943 6353
+ 12568 12829
+ 12830 8459
+ 12831 12315
* 6981 12832
+ 12828 12833
+ 12823 12834
* 11262 1697
* 11607 509
+ 12836 12837
+ 12614 12380
+ 12838 12839
+ 12835 12840
* 6942 12817
* 6961 12821
+ 12842 12843
* 6981 12827
* 6971 12832
+ 12845 12846
+ 12844 12847
* 11607 1697
* 11262 509
+ 12849 12850
+ 12588 12364
+ 12851 12852
+ 12848 12853
= 12841 12854
* 6961 12827
* 6942 12832
+ 12856 12857
* 6981 12817
* 6971 12821
+ 12859 12860
+ 12858 12861
+ 12862 12834
* 11607 514
+ 12630 12864
* 10597 1697
* 10913 509
+ 12866 12867
+ 12865 12868
+ 12869 12839
+ 12863 12870
* 6942 12827
* 6961 12832
+ 12872 12873
* 6971 12817
* 6981 12821
+ 12875 12876
+ 12874 12877
+ 12878 12847
* 11607 512
+ 12880 12615
* 10913 1697
* 10597 509
+ 12882 12883
+ 12881 12884
+ 12885 12852
+ 12879 12886
= 12871 12887
imp 12888 18
imp 12855 12889
imp 12890 18
+ 720 6942
+ 725 6961
= 12892 12893
+ 732 6971
+ 738 6981
= 12895 12896
imp 12897 18
imp 12894 12898
imp 12899 18
imp 12900 18
imp 716 12901
imp 12902 18
imp 12903 18
imp 665 12904
imp 12905 18
* 12696 12696
+ 12907 12656
* 12696 11946
+ 12664 12909
+ 12908 12910
+ 12911 12407
+ 12912 13
* 12445 12696
* 12696 12445
+ 12914 12915
* 12696 12195
+ 12917 12666
+ 12916 12918
+ 12919 12415
+ 12920 15
= 12913 12921
imp 12922 819
imp 12906 12923
imp 12891 12924
imp 12814 12925
imp 12779 12926
imp 12722 12927
imp 7723 12928
imp 8925 12929
imp 256 12930
imp 12702 12931
all 12932
all 12933
all 12934
all 12935
all 12936
all 12937
all 12938
all 12939
all 12940
all 12941
all 12942
all 12943
all 12944
all 12945
all 12946
v n81
+ 12948 13
= 12949 12697
imp 12447 18
imp 12950 12951
imp 12952 18
imp 12953 18
* 13 6353
+ 12955 12703
+ 12956 12464
+ 12957 12696
+ 12956 12459
+ 12959 12948
= 12958 12960
+ 12955 12714
+ 12453 12962
+ 12963 12464
+ 12964 12195
* 32 6353
+ 12966 12703
+ 12453 12967
+ 12968 12459
+ 12969 12445
= 12965 12970
imp 12971 18
imp 12961 12972
imp 12973 18
+ 8055 8069
+ 12975 6
+ 8064 8059
+ 12977 5
= 12976 12978
* 6547 6741
+ 12980 12728
+ 8066 12981
+ 12982 8069
+ 12983 15
* 6450 6741
+ 12985 7644
+ 8057 12986
+ 12987 8059
+ 12988 30
= 12984 12989
imp 12990 18
imp 12979 12991
imp 12992 18
* 5 6741
+ 12994 12746
+ 12995 12506
+ 12996 364
* 6 6741
+ 12998 12742
+ 12999 12501
+ 13000 373
= 12997 13001
* 30 6741
+ 13003 12756
+ 12492 13004
+ 13005 12506
+ 13006 384
* 15 6741
+ 13008 12751
+ 12496 13009
+ 13010 12501
+ 13011 394
= 13007 13012
imp 13013 18
imp 13002 13014
imp 13015 18
imp 13016 18
imp 12993 13017
imp 13018 18
imp 13019 18
all 13020
imp 13021 18
imp 13022 18
all 13023
imp 13024 18
imp 13025 18
all 13026
imp 13027 18
imp 13028 18
all 13029
imp 13030 18
* 12948 5
+ 13032 12784
+ 13033 12544
+ 13034 13
* 12948 6
+ 12780 13036
+ 13037 12539
+ 13038 14
= 13035 13039
* 12948 30
+ 13041 12794
+ 13042 12530
+ 13043 12544
+ 13044 13
* 12948 15
+ 12789 13046
+ 13047 12534
+ 13048 12539
+ 13049 13
= 13045 13050
imp 13051 18
imp 13040 13052
imp 13053 18
imp 13054 18
all 13055
imp 13056 18
imp 13057 18
all 13058
imp 13059 18
imp 13060 18
all 13061
imp 13062 18
imp 13063 18
all 13064
imp 13065 18
* 6971 6741
+ 13067 12815
+ 13068 12569
* 10597 13069
* 6971 6644
+ 9208 13071
+ 13072 12565
* 6961 13073
+ 13070 13074
* 6971 6547
+ 13076 12824
+ 13077 8865
+ 13078 12569
* 6981 13079
* 6971 6450
+ 12819 13081
+ 13082 8857
+ 13083 12565
* 6942 13084
+ 13080 13085
+ 13075 13086
* 11607 507
* 11946 509
+ 13088 13089
+ 13090 12631
+ 13087 13091
* 6961 13069
* 10597 13073
+ 13093 13094
* 6942 13079
* 6981 13084
+ 13096 13097
+ 13095 13098
* 11946 507
+ 13100 12837
+ 13101 12616
+ 13099 13102
= 13092 13103
* 10597 13079
* 6961 13084
+ 13105 13106
* 6942 13069
* 6981 13073
+ 13108 13109
+ 13107 13110
+ 13111 13086
* 11946 514
+ 12880 13113
* 10913 507
+ 13115 12850
+ 13114 13116
+ 13117 12631
+ 13112 13118
* 6961 13079
* 10597 13084
+ 13120 13121
* 6981 13069
* 6942 13073
+ 13123 13124
+ 13122 13125
+ 13126 13098
* 11946 512
+ 13128 12864
* 11262 507
+ 13130 12867
+ 13129 13131
+ 13132 12616
+ 13127 13133
= 13119 13134
imp 13135 18
imp 13104 13136
imp 13137 18
+ 720 6961
+ 725 10597
= 13139 13140
+ 732 6981
+ 738 6942
= 13142 13143
imp 13144 18
imp 13141 13145
imp 13146 18
imp 13147 18
imp 716 13148
imp 13149 18
imp 13150 18
imp 665 13151
imp 13152 18
* 12948 12948
+ 13154 12907
* 12948 12195
+ 12915 13156
+ 13155 13157
+ 13158 12657
+ 13159 13
* 12696 12948
* 12948 12696
+ 13161 13162
* 12948 12445
+ 13164 12917
+ 13163 13165
+ 13166 12665
+ 13167 15
= 13160 13168
imp 13169 819
imp 13153 13170
imp 13138 13171
imp 13066 13172
imp 13031 13173
imp 12974 13174
imp 7730 13175
imp 9278 13176
imp 256 13177
imp 12954 13178
all 13179
all 13180
all 13181
all 13182
all 13183
all 13184
all 13185
all 13186
all 13187
all 13188
all 13189
all 13190
all 13191
all 13192
all 13193
all 13194
v n82
+ 13196 13
= 13197 12949
imp 12698 18
imp 13198 13199
imp 13200 18
imp 13201 18
* 13 6450
+ 13203 12955
+ 13204 12715
+ 13205 12948
+ 13204 12710
+ 13207 13196
= 13206 13208
+ 13203 12966
+ 12704 13210
+ 13211 12715
+ 13212 12445
* 32 6450
+ 13214 12955
+ 12704 13215
+ 13216 12710
+ 13217 12696
= 13213 13218
imp 13219 18
imp 13209 13220
imp 13221 18
+ 8457 7646
+ 13223 6
+ 8465 7634
+ 13225 5
= 13224 13226
* 6644 6838
+ 13228 12980
+ 8467 13229
+ 13230 7646
+ 13231 15
* 6547 6838
+ 13233 8062
+ 8459 13234
+ 13235 7634
+ 13236 30
= 13232 13237
imp 13238 18
imp 13227 13239
imp 13240 18
* 5 6838
+ 13242 12998
+ 13243 12757
+ 13244 364
* 6 6838
+ 13246 12994
+ 13247 12752
+ 13248 373
= 13245 13249
* 30 6838
+ 13251 13008
+ 12743 13252
+ 13253 12757
+ 13254 384
* 15 6838
+ 13256 13003
+ 12747 13257
+ 13258 12752
+ 13259 394
= 13255 13260
imp 13261 18
imp 13250 13262
imp 13263 18
imp 13264 18
imp 13241 13265
imp 13266 18
imp 13267 18
all 13268
imp 13269 18
imp 13270 18
all 13271
imp 13272 18
imp 13273 18
all 13274
imp 13275 18
imp 13276 18
all 13277
imp 13278 18
* 13196 5
+ 13280 13036
+ 418 12794
+ 13281 13282
+ 13283 13
* 13196 6
+ 13032 13285
+ 12789 427
+ 13286 13287
+ 13288 14
= 13284 13289
* 13196 30
+ 13291 13046
+ 12780 436
+ 13292 13293
+ 13294 13282
+ 13295 13
* 13196 15
+ 13041 13297
+ 444 12784
+ 13298 13299
+ 13300 13287
+ 13301 13
= 13296 13302
imp 13303 18
imp 13290 13304
imp 13305 18
imp 13306 18
all 13307
imp 13308 18
imp 13309 18
all 13310
imp 13311 18
imp 13312 18
all 13313
imp 13314 18
imp 13315 18
all 13316
imp 13317 18
* 6981 6838
+ 13319 13067
+ 13320 12820
* 10913 13321
* 6981 6741
+ 9558 13323
+ 13324 12816
* 10597 13325
+ 13322 13326
* 6981 6644
+ 13328 13076
+ 13329 9217
+ 13330 12820
* 6942 13331
* 6981 6547
+ 13071 13333
+ 13334 9209
+ 13335 12816
* 6961 13336
+ 13332 13337
+ 13327 13338
* 12195 509
+ 13100 13340
+ 12880 515
+ 13341 13342
+ 13339 13343
* 10597 13321
* 10913 13325
+ 13345 13346
* 6961 13331
* 6942 13336
+ 13348 13349
+ 13347 13350
* 12195 507
+ 13352 13089
+ 529 12864
+ 13353 13354
+ 13351 13355
= 13344 13356
* 10913 13331
* 10597 13336
+ 13358 13359
* 6961 13321
* 6942 13325
+ 13361 13362
+ 13360 13363
+ 13364 13338
* 12195 514
+ 13128 13366
+ 546 12837
+ 13367 13368
+ 13369 13342
+ 13365 13370
* 10597 13331
* 10913 13336
+ 13372 13373
* 6942 13321
* 6961 13325
+ 13375 13376
+ 13374 13377
+ 13378 13350
* 12195 512
+ 13380 13113
+ 13088 564
+ 13381 13382
+ 13383 13354
+ 13379 13384
= 13371 13385
imp 13386 18
imp 13357 13387
imp 13388 18
+ 720 10597
+ 725 10913
= 13390 13391
+ 732 6942
+ 738 6961
= 13393 13394
imp 13395 18
imp 13392 13396
imp 13397 18
imp 13398 18
imp 716 13399
imp 13400 18
imp 13401 18
imp 665 13402
imp 13403 18
* 13196 13196
+ 13405 13154
* 13196 12445
+ 13162 13407
+ 13406 13408
+ 13409 12908
+ 13410 13
* 12948 13196
* 13196 12948
+ 13412 13413
* 13196 12696
+ 13415 13164
+ 13414 13416
+ 13417 12916
+ 13418 15
= 13411 13419
imp 13420 819
imp 13404 13421
imp 13389 13422
imp 13318 13423
imp 13279 13424
imp 13222 13425
imp 8126 13426
imp 9628 13427
imp 256 13428
imp 13202 13429
all 13430
all 13431
all 13432
all 13433
all 13434
all 13435
all 13436
all 13437
all 13438
all 13439
all 13440
all 13441
all 13442
all 13443
all 13444
all 13445
all 13446
v n83
+ 13448 13
= 13449 13197
imp 12950 18
imp 13450 13451
imp 13452 18
imp 13453 18
* 13 6547
+ 13455 13203
+ 13456 12967
+ 13457 13196
+ 13456 12962
+ 13459 13448
= 13458 13460
+ 13455 13214
+ 12956 13462
+ 13463 12967
+ 13464 12696
* 32 6547
+ 13466 13203
+ 12956 13467
+ 13468 12962
+ 13469 12948
= 13465 13470
imp 13471 18
imp 13461 13472
imp 13473 18
+ 8855 8064
+ 13475 6
+ 8863 8055
+ 13477 5
= 13476 13478
* 6741 6945
+ 13480 13228
+ 8865 13481
+ 13482 8064
+ 13483 15
* 6644 6945
+ 13485 8463
+ 8857 13486
+ 13487 8055
+ 13488 30
= 13484 13489
imp 13490 18
imp 13479 13491
imp 13492 18
* 5 6945
+ 13494 13246
+ 13495 13009
+ 13496 364
* 6 6945
+ 13498 13242
+ 13499 13004
+ 13500 373
= 13497 13501
* 30 6945
+ 13503 13256
+ 12995 13504
+ 13505 13009
+ 13506 384
* 15 6945
+ 13508 13251
+ 12999 13509
+ 13510 13004
+ 13511 394
= 13507 13512
imp 13513 18
imp 13502 13514
imp 13515 18
imp 13516 18
imp 13493 13517
imp 13518 18
imp 13519 18
all 13520
imp 13521 18
imp 13522 18
all 13523
imp 13524 18
imp 13525 18
all 13526
imp 13527 18
imp 13528 18
all 13529
imp 13530 18
* 13448 5
+ 13532 13285
+ 13533 420
+ 13534 13
* 13448 6
+ 13280 13536
+ 13537 428
+ 13538 14
= 13535 13539
* 13448 30
+ 13541 13297
+ 13542 437
+ 13543 420
+ 13544 13
* 13448 15
+ 13291 13546
+ 13547 446
+ 13548 428
+ 13549 13
= 13545 13550
imp 13551 18
imp 13540 13552
imp 13553 18
imp 13554 18
all 13555
imp 13556 18
imp 13557 18
all 13558
imp 13559 18
imp 13560 18
all 13561
imp 13562 18
imp 13563 18
all 13564
imp 13565 18
* 6942 6945
+ 13567 13319
+ 13568 13072
* 11262 13569
* 6942 6838
+ 9907 13571
+ 13572 13068
* 10913 13573
+ 13570 13574
* 6942 6741
+ 13576 13328
+ 13577 9567
+ 13578 13072
* 6961 13579
* 6942 6644
+ 13323 13581
+ 13582 9559
+ 13583 13068
* 10597 13584
+ 13580 13585
+ 13575 13586
* 12445 509
+ 13352 13588
+ 13589 516
+ 13587 13590
* 10913 13569
* 11262 13573
+ 13592 13593
* 10597 13579
* 6961 13584
+ 13595 13596
+ 13594 13597
* 12445 507
+ 13599 13340
+ 13600 531
+ 13598 13601
= 13591 13602
* 11262 13579
* 10913 13584
+ 13604 13605
* 10597 13569
* 6961 13573
+ 13607 13608
+ 13606 13609
+ 13610 13586
* 12445 514
+ 13380 13612
+ 13613 548
+ 13614 516
+ 13611 13615
* 10913 13579
* 11262 13584
+ 13617 13618
* 6961 13569
* 10597 13573
+ 13620 13621
+ 13619 13622
+ 13623 13597
* 12445 512
+ 13625 13366
+ 13626 565
+ 13627 531
+ 13624 13628
= 13616 13629
imp 13630 18
imp 13603 13631
imp 13632 18
+ 720 10913
+ 725 11262
= 13634 13635
+ 732 6961
+ 738 10597
= 13637 13638
imp 13639 18
imp 13636 13640
imp 13641 18
imp 13642 18
imp 716 13643
imp 13644 18
imp 13645 18
imp 665 13646
imp 13647 18
* 13448 13448
+ 13649 13405
* 13448 12696
+ 13413 13651
+ 13650 13652
+ 13653 13155
+ 13654 13
* 13196 13448
* 13448 13196
+ 13656 13657
* 13448 12948
+ 13659 13415
+ 13658 13660
+ 13661 13163
+ 13662 15
= 13655 13663
imp 13664 819
imp 13648 13665
imp 13633 13666
imp 13566 13667
imp 13531 13668
imp 13474 13669
imp 8526 13670
imp 9976 13671
imp 256 13672
imp 13454 13673
all 13674
all 13675
all 13676
all 13677
all 13678
all 13679
all 13680
all 13681
all 13682
all 13683
all 13684
all 13685
all 13686
all 13687
all 13688
all 13689
all 13690
all 13691
v n84
+ 13693 13
= 13694 13449
imp 13198 18
imp 13695 13696
imp 13697 18
imp 13698 18
* 13 6644
+ 13700 13455
+ 13701 13215
+ 13702 13448
+ 13701 13210
+ 13704 13693
= 13703 13705
+ 13700 13466
+ 13204 13707
+ 13708 13215
+ 13709 12948
* 32 6644
+ 13711 13455
+ 13204 13712
+ 13713 13210
+ 13714 13196
= 13710 13715
imp 13716 18
imp 13706 13717
imp 13718 18
+ 9207 8465
+ 13720 6
+ 9215 8457
+ 13722 5
= 13721 13723
* 6838 6943
+ 13725 13480
+ 9217 13726
+ 13727 8465
+ 13728 15
* 6741 6943
+ 13730 8861
+ 9209 13731
+ 13732 8457
+ 13733 30
= 13729 13734
imp 13735 18
imp 13724 13736
imp 13737 18
* 5 6943
+ 13739 13498
+ 13740 13257
+ 13741 364
* 6 6943
+ 13743 13494
+ 13744 13252
+ 13745 373
= 13742 13746
* 30 6943
+ 13748 13508
+ 13243 13749
+ 13750 13257
+ 13751 384
* 15 6943
+ 13753 13503
+ 13247 13754
+ 13755 13252
+ 13756 394
= 13752 13757
imp 13758 18
imp 13747 13759
imp 13760 18
imp 13761 18
imp 13738 13762
imp 13763 18
imp 13764 18
all 13765
imp 13766 18
imp 13767 18
all 13768
imp 13769 18
imp 13770 18
all 13771
imp 13772 18
imp 13773 18
all 13774
imp 13775 18
* 13693 5
+ 13777 416
+ 13778 420
+ 13779 13
* 13693 6
+ 423 13781
+ 13782 428
+ 13783 14
= 13780 13784
* 13693 30
+ 13786 433
+ 13787 437
+ 13788 420
+ 13789 13
* 13693 15
+ 441 13791
+ 13792 446
+ 13793 428
+ 13794 13
= 13790 13795
imp 13796 18
imp 13785 13797
imp 13798 18
imp 13799 18
all 13800
imp 13801 18
imp 13802 18
all 13803
imp 13804 18
imp 13805 18
all 13806
imp 13807 18
imp 13808 18
all 13809
imp 13810 18
* 6961 6943
+ 13812 13567
+ 13813 13324
* 11607 13814
* 6961 6945
+ 10225 13816
+ 13817 13320
* 11262 13818
+ 13815 13819
* 6961 6838
+ 13821 13576
+ 13822 9916
+ 13823 13324
* 10597 13824
* 6961 6741
+ 13571 13826
+ 13827 9908
+ 13828 13320
* 10913 13829
+ 13825 13830
+ 13820 13831
* 12696 509
+ 508 13833
+ 13834 516
+ 13832 13835
* 11262 13814
* 11607 13818
+ 13837 13838
* 10913 13824
* 10597 13829
+ 13840 13841
+ 13839 13842
* 12696 507
+ 13844 527
+ 13845 531
+ 13843 13846
= 13836 13847
* 11607 13824
* 11262 13829
+ 13849 13850
* 10913 13814
* 10597 13818
+ 13852 13853
+ 13851 13854
+ 13855 13831
* 12696 514
+ 543 13857
+ 13858 548
+ 13859 516
+ 13856 13860
* 11262 13824
* 11607 13829
+ 13862 13863
* 10597 13814
* 10913 13818
+ 13865 13866
+ 13864 13867
+ 13868 13842
* 12696 512
+ 13870 561
+ 13871 565
+ 13872 531
+ 13869 13873
= 13861 13874
imp 13875 18
imp 13848 13876
imp 13877 18
+ 720 11262
+ 725 11607
= 13879 13880
+ 732 10597
+ 738 10913
= 13882 13883
imp 13884 18
imp 13881 13885
imp 13886 18
imp 13887 18
imp 716 13888
imp 13889 18
imp 13890 18
imp 665 13891
imp 13892 18
* 13693 13693
+ 13894 13649
* 13693 12948
+ 13657 13896
+ 13895 13897
+ 13898 13406
+ 13899 13
* 13448 13693
* 13693 13448
+ 13901 13902
* 13693 13196
+ 13904 13659
+ 13903 13905
+ 13906 13414
+ 13907 15
= 13900 13908
imp 13909 819
imp 13893 13910
imp 13878 13911
imp 13811 13912
imp 13776 13913
imp 13719 13914
imp 8925 13915
imp 10297 13916
imp 256 13917
imp 13699 13918
all 13919
all 13920
all 13921
all 13922
all 13923
all 13924
all 13925
all 13926
all 13927
all 13928
all 13929
all 13930
all 13931
all 13932
all 13933
all 13934
all 13935
all 13936
all 13937
v n85
+ 13939 13
= 13940 13694
imp 13450 18
imp 13941 13942
imp 13943 18
imp 13944 18
+ 6949 13700
+ 13946 13467
+ 13947 13693
+ 13946 13462
+ 13949 13939
= 13948 13950
+ 6949 13711
+ 13456 13952
+ 13953 13467
+ 13954 13196
* 32 6741
+ 13956 13700
+ 13456 13957
+ 13958 13462
+ 13959 13448
= 13955 13960
imp 13961 18
imp 13951 13962
imp 13963 18
+ 9557 8863
+ 13965 6
+ 9565 8855
+ 13967 5
= 13966 13968
* 6945 6971
+ 13970 13725
+ 9567 13971
+ 13972 8863
+ 13973 15
* 6838 6971
+ 13975 9213
+ 9559 13976
+ 13977 8855
+ 13978 30
= 13974 13979
imp 13980 18
imp 13969 13981
imp 13982 18
* 5 6971
+ 13984 13743
+ 13985 13509
+ 13986 364
* 6 6971
+ 13988 13739
+ 13989 13504
+ 13990 373
= 13987 13991
* 30 6971
+ 13993 13753
+ 13495 13994
+ 13995 13509
+ 13996 384
* 15 6971
+ 13998 13748
+ 13499 13999
+ 14000 13504
+ 14001 394
= 13997 14002
imp 14003 18
imp 13992 14004
imp 14005 18
imp 14006 18
imp 13983 14007
imp 14008 18
imp 14009 18
all 14010
imp 14011 18
imp 14012 18
all 14013
imp 14014 18
imp 14015 18
all 14016
imp 14017 18
imp 14018 18
all 14019
imp 14020 18
* 10597 6971
+ 14022 13812
+ 14023 13572
* 11946 14024
* 10597 6943
+ 10537 14026
+ 14027 13568
* 11607 14028
+ 14025 14029
* 10597 6945
+ 14031 13821
+ 14032 10234
+ 14033 13572
* 10913 14034
* 10597 6838
+ 13816 14036
+ 14037 10226
+ 14038 13568
* 11262 14039
+ 14035 14040
+ 14030 14041
+ 14042 517
* 11607 14024
* 11946 14028
+ 14044 14045
* 11262 14034
* 10913 14039
+ 14047 14048
+ 14046 14049
+ 14050 532
= 14043 14051
* 11946 14034
* 11607 14039
+ 14053 14054
* 11262 14024
* 10913 14028
+ 14056 14057
+ 14055 14058
+ 14059 14041
+ 14060 550
* 11607 14034
* 11946 14039
+ 14062 14063
* 10913 14024
* 11262 14028
+ 14065 14066
+ 14064 14067
+ 14068 14049
+ 14069 567
= 14061 14070
imp 14071 18
imp 14052 14072
imp 14073 18
+ 720 11607
+ 725 11946
= 14075 14076
+ 732 10913
+ 738 11262
= 14078 14079
imp 14080 18
imp 14077 14081
imp 14082 18
imp 14083 18
imp 716 14084
imp 14085 18
imp 14086 18
imp 665 14087
imp 14088 18
* 13939 13939
+ 14090 13894
* 13939 13196
+ 13902 14092
+ 14091 14093
+ 14094 13650
+ 14095 13
* 13693 13939
* 13939 13693
+ 14097 14098
* 13939 13448
+ 14100 13904
+ 14099 14101
+ 14102 13658
+ 14103 15
= 14096 14104
imp 14105 819
imp 14089 14106
imp 14074 14107
imp 465 14108
imp 14021 14109
imp 13964 14110
imp 9278 14111
imp 10603 14112
imp 256 14113
imp 13945 14114
all 14115
all 14116
all 14117
all 14118
all 14119
all 14120
all 14121
all 14122
all 14123
all 14124
all 14125
all 14126
all 14127
all 14128
all 14129
all 14130
all 14131
all 14132
all 14133
all 14134
v n86
+ 14136 13
= 14137 13940
imp 13695 18
imp 14138 14139
imp 14140 18
imp 14141 18
= 8920 279
imp 14143 18
imp 9624 14144
imp 14145 18
imp 14146 18
+ 6950 13712
+ 14148 13939
+ 6950 13707
+ 14150 14136
= 14149 14151
+ 6948 13956
+ 13701 14153
+ 14154 13712
+ 14155 13448
* 32 6838
+ 14157 6949
+ 13701 14158
+ 14159 13707
+ 14160 13693
= 14156 14161
imp 14162 18
imp 14152 14163
imp 14164 18
+ 9906 9215
+ 14166 6
+ 9914 9207
+ 14168 5
= 14167 14169
* 6943 6981
+ 14171 13970
+ 9916 14172
+ 14173 9215
+ 14174 15
* 6945 6981
+ 14176 9563
+ 9908 14177
+ 14178 9207
+ 14179 30
= 14175 14180
imp 14181 18
imp 14170 14182
imp 14183 18
* 5 6981
+ 14185 13988
+ 14186 13754
+ 14187 364
* 6 6981
+ 14189 13984
+ 14190 13749
+ 14191 373
= 14188 14192
* 30 6981
+ 14194 13998
+ 13740 14195
+ 14196 13754
+ 14197 384
* 15 6981
+ 14199 13993
+ 13744 14200
+ 14201 13749
+ 14202 394
= 14198 14203
imp 14204 18
imp 14193 14205
imp 14206 18
imp 14207 18
imp 14184 14208
imp 14209 18
imp 14210 18
all 14211
imp 14212 18
imp 14213 18
all 14214
imp 14215 18
imp 14216 18
all 14217
imp 14218 18
imp 14219 18
all 14220
imp 14221 18
* 10913 6981
+ 14223 14022
* 6961 278
+ 10225 14225
+ 14224 14226
* 12195 14227
* 10913 6971
+ 10844 14229
* 6942 278
+ 13812 14231
+ 14230 14232
* 11946 14233
+ 14228 14234
* 10913 6943
* 10597 278
+ 14236 14237
+ 14238 10546
+ 14239 14226
* 11262 14240
* 10913 278
+ 14026 14242
+ 14243 10538
+ 14244 14232
* 11607 14245
+ 14241 14246
+ 14235 14247
+ 14248 517
* 11946 14227
* 12195 14233
+ 14250 14251
* 11607 14240
* 11262 14245
+ 14253 14254
+ 14252 14255
+ 14256 532
= 14249 14257
* 12195 14240
* 11946 14245
+ 14259 14260
* 11607 14227
* 11262 14233
+ 14262 14263
+ 14261 14264
+ 14265 14247
+ 14266 550
* 11946 14240
* 12195 14245
+ 14268 14269
* 11262 14227
* 11607 14233
+ 14271 14272
+ 14270 14273
+ 14274 14255
+ 14275 567
= 14267 14276
imp 14277 18
imp 14258 14278
imp 14279 18
+ 720 11946
+ 725 12195
= 14281 14282
+ 732 11262
+ 738 11607
= 14284 14285
imp 14286 18
imp 14283 14287
imp 14288 18
imp 14289 18
imp 716 14290
imp 14291 18
imp 14292 18
imp 665 14293
imp 14294 18
* 14136 14136
+ 14296 14090
* 14136 13448
+ 14098 14298
+ 14297 14299
+ 14300 13895
+ 14301 13
* 13939 14136
* 14136 13939
+ 14303 14304
* 14136 13693
+ 14306 14100
+ 14305 14307
+ 14308 13903
+ 14309 15
= 14302 14310
imp 14311 819
imp 14295 14312
imp 14280 14313
imp 465 14314
imp 14222 14315
imp 14165 14316
imp 14147 14317
imp 10919 14318
imp 256 14319
imp 14142 14320
all 14321
all 14322
all 14323
all 14324
all 14325
all 14326
all 14327
all 14328
all 14329
all 14330
all 14331
all 14332
all 14333
all 14334
all 14335
all 14336
all 14337
all 14338
all 14339
all 14340
all 14341
v n87
+ 14343 13
= 14344 14137
imp 13941 18
imp 14345 14346
imp 14347 18
imp 14348 18
imp 9972 281
imp 14350 18
imp 14351 18
+ 6963 6948
+ 14353 13957
+ 14354 14136
+ 14353 13952
+ 14356 14343
= 14355 14357
+ 6963 14157
+ 13946 14359
+ 14360 13957
+ 14361 13693
* 32 6945
+ 14363 6948
+ 13946 14364
+ 14365 13952
+ 14366 13939
= 14362 14367
imp 14368 18
imp 14358 14369
imp 14370 18
+ 10224 9565
+ 14372 6
+ 10232 9557
+ 14374 5
= 14373 14375
* 6971 6942
+ 14377 14171
+ 10234 14378
+ 14379 9565
+ 14380 15
* 6943 6942
+ 14382 9912
+ 10226 14383
+ 14384 9557
+ 14385 30
= 14381 14386
imp 14387 18
imp 14376 14388
imp 14389 18
* 5 6942
+ 14391 14189
+ 14392 13999
+ 14393 364
* 6 6942
+ 14395 14185
+ 14396 13994
+ 14397 373
= 14394 14398
* 30 6942
+ 14400 14199
+ 13985 14401
+ 14402 13999
+ 14403 384
* 15 6942
+ 14405 14194
+ 13989 14406
+ 14407 13994
+ 14408 394
= 14404 14409
imp 14410 18
imp 14399 14411
imp 14412 18
imp 14413 18
imp 14390 14414
imp 14415 18
imp 14416 18
all 14417
imp 14418 18
imp 14419 18
all 14420
imp 14421 18
imp 14422 18
all 14423
imp 14424 18
imp 14425 18
all 14426
imp 14427 18
* 11262 6942
+ 14429 14223
* 6961 276
+ 14431 14237
+ 14430 14432
* 12445 14433
* 11262 6981
+ 11192 14435
* 10597 276
+ 14437 14225
+ 14436 14438
* 12195 14439
+ 14434 14440
* 11262 276
+ 14442 14242
+ 14443 10853
+ 14444 14432
* 11607 14445
* 10913 276
* 11262 278
+ 14447 14448
+ 14449 10845
+ 14450 14438
* 11946 14451
+ 14446 14452
+ 14441 14453
+ 14454 517
* 12195 14433
* 12445 14439
+ 14456 14457
* 11946 14445
* 11607 14451
+ 14459 14460
+ 14458 14461
+ 14462 532
= 14455 14463
* 12445 14445
* 12195 14451
+ 14465 14466
* 11946 14433
* 11607 14439
+ 14468 14469
+ 14467 14470
+ 14471 14453
+ 14472 550
* 12195 14445
* 12445 14451
+ 14474 14475
* 11607 14433
* 11946 14439
+ 14477 14478
+ 14476 14479
+ 14480 14461
+ 14481 567
= 14473 14482
imp 14483 18
imp 14464 14484
imp 14485 18
+ 720 12195
+ 725 12445
= 14487 14488
+ 732 11607
+ 738 11946
= 14490 14491
imp 14492 18
imp 14489 14493
imp 14494 18
imp 14495 18
imp 716 14496
imp 14497 18
imp 14498 18
imp 665 14499
imp 14500 18
* 14343 14343
+ 14502 14296
* 14343 13693
+ 14304 14504
+ 14503 14505
+ 14506 14091
+ 14507 13
* 14136 14343
* 14343 14136
+ 14509 14510
* 14343 13939
+ 14512 14306
+ 14511 14513
+ 14514 14099
+ 14515 15
= 14508 14516
imp 14517 819
imp 14501 14518
imp 14486 14519
imp 465 14520
imp 14428 14521
imp 14371 14522
imp 14352 14523
imp 11268 14524
imp 256 14525
imp 14349 14526
all 14527
all 14528
all 14529
all 14530
all 14531
all 14532
all 14533
all 14534
all 14535
all 14536
all 14537
all 14538
all 14539
all 14540
all 14541
all 14542
all 14543
all 14544
all 14545
all 14546
all 14547
all 14548
v n88
+ 14550 13
= 14551 14344
imp 14138 18
imp 14552 14553
imp 14554 18
imp 14555 18
= 10292 274
imp 14557 281
imp 14558 18
imp 14559 18
+ 6974 14158
+ 14561 14343
+ 6974 14153
+ 14563 14550
= 14562 14564
+ 6944 14363
+ 6950 14566
+ 14567 14158
+ 14568 13939
* 32 6943
+ 14570 6963
+ 6950 14571
+ 14572 14153
+ 14573 14136
= 14569 14574
imp 14575 18
imp 14565 14576
imp 14577 18
+ 10536 9914
+ 14579 6
+ 10544 9906
+ 14581 5
= 14580 14582
* 6981 6961
+ 14584 14377
+ 10546 14585
+ 14586 9914
+ 14587 15
* 6971 6961
+ 14589 10230
+ 10538 14590
+ 14591 9906
+ 14592 30
= 14588 14593
imp 14594 18
imp 14583 14595
imp 14596 18
* 5 6961
+ 14598 14395
+ 14599 14200
+ 14600 364
* 6 6961
+ 14602 14391
+ 14603 14195
+ 14604 373
= 14601 14605
* 30 6961
+ 14607 14405
+ 14186 14608
+ 14609 14200
+ 14610 384
* 15 6961
+ 14612 14400
+ 14190 14613
+ 14614 14195
+ 14615 394
= 14611 14616
imp 14617 18
imp 14606 14618
imp 14619 18
imp 14620 18
imp 14597 14621
imp 14622 18
imp 14623 18
all 14624
imp 14625 18
imp 14626 18
all 14627
imp 14628 18
imp 14629 18
all 14630
imp 14631 18
imp 14632 18
all 14633
imp 14634 18
* 11607 6961
* 11262 273
+ 14636 14637
+ 14437 14242
+ 14638 14639
* 12696 14640
* 11607 273
+ 11536 14642
+ 14447 14237
+ 14643 14644
* 12445 14645
+ 14641 14646
* 11607 276
+ 14648 14448
* 10597 273
+ 11200 14650
+ 14649 14651
+ 14652 14639
* 11946 14653
* 11607 278
+ 14442 14655
* 10913 273
+ 10850 14657
+ 14656 14658
+ 14659 14644
* 12195 14660
+ 14654 14661
+ 14647 14662
+ 14663 517
* 12445 14640
* 12696 14645
+ 14665 14666
* 12195 14653
* 11946 14660
+ 14668 14669
+ 14667 14670
+ 14671 532
= 14664 14672
* 12696 14653
* 12445 14660
+ 14674 14675
* 12195 14640
* 11946 14645
+ 14677 14678
+ 14676 14679
+ 14680 14662
+ 14681 550
* 12445 14653
* 12696 14660
+ 14683 14684
* 11946 14640
* 12195 14645
+ 14686 14687
+ 14685 14688
+ 14689 14670
+ 14690 567
= 14682 14691
imp 14692 18
imp 14673 14693
imp 14694 18
+ 720 12445
+ 725 12696
= 14696 14697
+ 732 11946
+ 738 12195
= 14699 14700
imp 14701 18
imp 14698 14702
imp 14703 18
imp 14704 18
imp 716 14705
imp 14706 18
imp 14707 18
imp 665 14708
imp 14709 18
* 14550 14550
+ 14711 14502
* 14550 13939
+ 14510 14713
+ 14712 14714
+ 14715 14297
+ 14716 13
* 14343 14550
* 14550 14343
+ 14718 14719
* 14550 14136
+ 14721 14512
+ 14720 14722
+ 14723 14305
+ 14724 15
= 14717 14725
imp 14726 819
imp 14710 14727
imp 14695 14728
imp 465 14729
imp 14635 14730
imp 14578 14731
imp 14560 14732
imp 11613 14733
imp 256 14734
imp 14556 14735
all 14736
all 14737
all 14738
all 14739
all 14740
all 14741
all 14742
all 14743
all 14744
all 14745
all 14746
all 14747
all 14748
all 14749
all 14750
all 14751
all 14752
all 14753
all 14754
all 14755
all 14756
all 14757
all 14758
v n89
+ 14760 13
= 14761 14551
imp 14345 18
imp 14762 14763
imp 14764 18
imp 14765 18
* 13 6971
+ 14767 6944
+ 14768 14364
+ 14769 14550
+ 14768 14359
+ 14771 14760
= 14770 14772
+ 14767 14570
+ 14353 14774
+ 14775 14364
+ 14776 14136
* 32 6971
+ 14778 6944
+ 14353 14779
+ 14780 14359
+ 14781 14343
= 14777 14782
imp 14783 18
imp 14773 14784
imp 14785 18
+ 10843 10232
+ 14787 6
+ 10851 10224
+ 14789 5
= 14788 14790
* 6942 10597
+ 14792 14584
+ 10853 14793
+ 14794 10232
+ 14795 15
* 6981 10597
+ 14797 10542
+ 10845 14798
+ 14799 10224
+ 14800 30
= 14796 14801
imp 14802 18
imp 14791 14803
imp 14804 18
* 5 10597
+ 14806 14602
+ 14807 14406
+ 14808 364
* 6 10597
+ 14810 14598
+ 14811 14401
+ 14812 373
= 14809 14813
* 30 10597
+ 14815 14612
+ 14392 14816
+ 14817 14406
+ 14818 384
* 15 10597
+ 14820 14607
+ 14396 14821
+ 14822 14401
+ 14823 394
= 14819 14824
imp 14825 18
imp 14814 14826
imp 14827 18
imp 14828 18
imp 14805 14829
imp 14830 18
imp 14831 18
all 14832
imp 14833 18
imp 14834 18
all 14835
imp 14836 18
imp 14837 18
all 14838
imp 14839 18
imp 14840 18
all 14841
imp 14842 18
* 11946 271
+ 14844 14642
+ 14845 14449
* 12948 14846
* 11607 271
* 11946 273
+ 14848 14849
+ 14850 14443
* 12696 14851
+ 14847 14852
* 11946 276
+ 14854 14655
* 11262 271
+ 14856 14657
+ 14855 14857
+ 14858 14449
* 12195 14859
* 11946 278
+ 14648 14861
* 10913 271
+ 14863 14637
+ 14862 14864
+ 14865 14443
* 12445 14866
+ 14860 14867
+ 14853 14868
+ 14869 517
* 12696 14846
* 12948 14851
+ 14871 14872
* 12445 14859
* 12195 14866
+ 14874 14875
+ 14873 14876
+ 14877 532
= 14870 14878
* 12948 14859
* 12696 14866
+ 14880 14881
* 12445 14846
* 12195 14851
+ 14883 14884
+ 14882 14885
+ 14886 14868
+ 14887 550
* 12696 14859
* 12948 14866
+ 14889 14890
* 12195 14846
* 12445 14851
+ 14892 14893
+ 14891 14894
+ 14895 14876
+ 14896 567
= 14888 14897
imp 14898 18
imp 14879 14899
imp 14900 18
+ 720 12696
+ 725 12948
= 14902 14903
+ 732 12195
+ 738 12445
= 14905 14906
imp 14907 18
imp 14904 14908
imp 14909 18
imp 14910 18
imp 716 14911
imp 14912 18
imp 14913 18
imp 665 14914
imp 14915 18
* 14760 14760
+ 14917 14711
* 14760 14136
+ 14719 14919
+ 14918 14920
+ 14921 14503
+ 14922 13
* 14550 14760
* 14760 14550
+ 14924 14925
* 14760 14343
+ 14927 14721
+ 14926 14928
+ 14929 14511
+ 14930 15
= 14923 14931
imp 14932 819
imp 14916 14933
imp 14901 14934
imp 465 14935
imp 14843 14936
imp 14786 14937
imp 284 14938
imp 11952 14939
imp 256 14940
imp 14766 14941
all 14942
all 14943
all 14944
all 14945
all 14946
all 14947
all 14948
all 14949
all 14950
all 14951
all 14952
all 14953
all 14954
all 14955
all 14956
all 14957
all 14958
all 14959
all 14960
all 14961
all 14962
all 14963
all 14964
all 14965
v n90
+ 14967 13
= 14968 14761
imp 14552 18
imp 14969 14970
imp 14971 18
imp 14972 18
= 11608 265
imp 14974 18
imp 12197 14975
imp 14976 18
imp 14977 18
* 13 6981
+ 14979 14767
+ 14980 14571
+ 14981 14760
+ 14980 14566
+ 14983 14967
= 14982 14984
+ 14979 14778
+ 6974 14986
+ 14987 14571
+ 14988 14343
* 32 6981
+ 14990 14767
+ 6974 14991
+ 14992 14566
+ 14993 14550
= 14989 14994
imp 14995 18
imp 14985 14996
imp 14997 18
+ 11191 10544
+ 14999 6
+ 11199 10536
+ 15001 5
= 15000 15002
* 6961 10913
+ 15004 14792
+ 11201 15005
+ 15006 10544
+ 15007 15
* 6942 10913
+ 15009 10849
+ 11193 15010
+ 15011 10536
+ 15012 30
= 15008 15013
imp 15014 18
imp 15003 15015
imp 15016 18
* 5 10913
+ 15018 14810
+ 15019 14613
+ 15020 364
* 6 10913
+ 15022 14806
+ 15023 14608
+ 15024 373
= 15021 15025
* 30 10913
+ 15027 14820
+ 14599 15028
+ 15029 14613
+ 15030 384
* 15 10913
+ 15032 14815
+ 14603 15033
+ 15034 14608
+ 15035 394
= 15031 15036
imp 15037 18
imp 15026 15038
imp 15039 18
imp 15040 18
imp 15017 15041
imp 15042 18
imp 15043 18
all 15044
imp 15045 18
imp 15046 18
all 15047
imp 15048 18
imp 15049 18
all 15050
imp 15051 18
imp 15052 18
all 15053
imp 15054 18
* 12195 271
+ 15056 14849
+ 470 14655
+ 15057 15058
* 13196 15059
* 12195 273
+ 14844 15061
+ 14648 480
+ 15062 15063
* 12948 15064
+ 15060 15065
* 12195 276
+ 15067 14861
+ 14848 490
+ 15068 15069
+ 15070 15058
* 12445 15071
* 12195 278
+ 14854 15073
+ 499 14642
+ 15074 15075
+ 15076 15063
* 12696 15077
+ 15072 15078
+ 15066 15079
+ 15080 517
* 12948 15059
* 13196 15064
+ 15082 15083
* 12696 15071
* 12445 15077
+ 15085 15086
+ 15084 15087
+ 15088 532
= 15081 15089
* 13196 15071
* 12948 15077
+ 15091 15092
* 12696 15059
* 12445 15064
+ 15094 15095
+ 15093 15096
+ 15097 15079
+ 15098 550
* 12948 15071
* 13196 15077
+ 15100 15101
* 12445 15059
* 12696 15064
+ 15103 15104
+ 15102 15105
+ 15106 15087
+ 15107 567
= 15099 15108
imp 15109 18
imp 15090 15110
imp 15111 18
+ 720 12948
+ 725 13196
= 15113 15114
+ 732 12445
+ 738 12696
= 15116 15117
imp 15118 18
imp 15115 15119
imp 15120 18
imp 15121 18
imp 716 15122
imp 15123 18
imp 15124 18
imp 665 15125
imp 15126 18
* 14967 14967
+ 15128 14917
* 14967 14343
+ 14925 15130
+ 15129 15131
+ 15132 14712
+ 15133 13
* 14760 14967
* 14967 14760
+ 15135 15136
* 14967 14550
+ 15138 14927
+ 15137 15139
+ 15140 14720
+ 15141 15
= 15134 15142
imp 15143 819
imp 15127 15144
imp 15112 15145
imp 465 15146
imp 15055 15147
imp 14998 15148
imp 284 15149
imp 14978 15150
imp 256 15151
imp 14973 15152
all 15153
all 15154
all 15155
all 15156
all 15157
all 15158
all 15159
all 15160
all 15161
all 15162
all 15163
all 15164
all 15165
all 15166
all 15167
all 15168
all 15169
all 15170
all 15171
all 15172
all 15173
all 15174
all 15175
all 15176
all 15177
v n91
+ 15179 13
= 15180 14968
imp 14762 18
imp 15181 15182
imp 15183 18
imp 15184 18
imp 12447 267
imp 15186 18
imp 15187 18
* 13 6942
+ 15189 14979
+ 15190 14779
+ 15191 14967
+ 15190 14774
+ 15193 15179
= 15192 15194
+ 15189 14990
+ 14768 15196
+ 15197 14779
+ 15198 14550
* 32 6942
+ 15200 14979
+ 14768 15201
+ 15202 14774
+ 15203 14760
= 15199 15204
imp 15205 18
imp 15195 15206
imp 15207 18
+ 11535 10851
+ 15209 6
+ 11543 10843
+ 15211 5
= 15210 15212
* 10597 11262
+ 15214 15004
+ 11545 15215
+ 15216 10851
+ 15217 15
* 6961 11262
+ 15219 11197
+ 11537 15220
+ 15221 10843
+ 15222 30
= 15218 15223
imp 15224 18
imp 15213 15225
imp 15226 18
* 5 11262
+ 15228 15022
+ 15229 14821
+ 15230 364
* 6 11262
+ 15232 15018
+ 15233 14816
+ 15234 373
= 15231 15235
* 30 11262
+ 15237 15032
+ 14807 15238
+ 15239 14821
+ 15240 384
* 15 11262
+ 15242 15027
+ 14811 15243
+ 15244 14816
+ 15245 394
= 15241 15246
imp 15247 18
imp 15236 15248
imp 15249 18
imp 15250 18
imp 15227 15251
imp 15252 18
imp 15253 18
all 15254
imp 15255 18
imp 15256 18
all 15257
imp 15258 18
imp 15259 18
all 15260
imp 15261 18
imp 15262 18
all 15263
imp 15264 18
* 12445 271
+ 15266 15061
+ 15267 472
* 13448 15268
* 12445 273
+ 15056 15270
+ 15271 481
* 13196 15272
+ 15269 15273
* 12445 276
+ 15275 15073
+ 15276 491
+ 15277 472
* 12696 15278
* 12445 278
+ 15067 15280
+ 15281 501
+ 15282 481
* 12948 15283
+ 15279 15284
+ 15274 15285
+ 15286 517
* 13196 15268
* 13448 15272
+ 15288 15289
* 12948 15278
* 12696 15283
+ 15291 15292
+ 15290 15293
+ 15294 532
= 15287 15295
* 13448 15278
* 13196 15283
+ 15297 15298
* 12948 15268
* 12696 15272
+ 15300 15301
+ 15299 15302
+ 15303 15285
+ 15304 550
* 13196 15278
* 13448 15283
+ 15306 15307
* 12696 15268
* 12948 15272
+ 15309 15310
+ 15308 15311
+ 15312 15293
+ 15313 567
= 15305 15314
imp 15315 18
imp 15296 15316
imp 15317 18
+ 720 13196
+ 725 13448
= 15319 15320
+ 732 12696
+ 738 12948
= 15322 15323
imp 15324 18
imp 15321 15325
imp 15326 18
imp 15327 18
imp 716 15328
imp 15329 18
imp 15330 18
imp 665 15331
imp 15332 18
* 15179 15179
+ 15334 15128
* 15179 14550
+ 15136 15336
+ 15335 15337
+ 15338 14918
+ 15339 13
* 14967 15179
* 15179 14967
+ 15341 15342
* 15179 14760
+ 15344 15138
+ 15343 15345
+ 15346 14926
+ 15347 15
= 15340 15348
imp 15349 819
imp 15333 15350
imp 15318 15351
imp 465 15352
imp 15265 15353
imp 15208 15354
imp 284 15355
imp 15188 15356
imp 256 15357
imp 15185 15358
all 15359
all 15360
all 15361
all 15362
all 15363
all 15364
all 15365
all 15366
all 15367
all 15368
all 15369
all 15370
all 15371
all 15372
all 15373
all 15374
all 15375
all 15376
all 15377
all 15378
all 15379
all 15380
all 15381
all 15382
all 15383
all 15384
v n92
+ 15386 13
= 15387 15180
imp 14969 18
imp 15388 15389
imp 15390 18
imp 15391 18
= 12697 260
imp 15393 267
imp 15394 18
imp 15395 18
* 13 6961
+ 15397 15189
+ 15398 14991
+ 15399 15179
+ 15398 14986
+ 15401 15386
= 15400 15402
+ 15397 15200
+ 14980 15404
+ 15405 14991
+ 15406 14760
* 32 6961
+ 15408 15189
+ 14980 15409
+ 15410 14986
+ 15411 14967
= 15407 15412
imp 15413 18
imp 15403 15414
imp 15415 18
+ 11873 11199
+ 15417 6
+ 11881 11191
+ 15419 5
= 15418 15420
* 10913 11607
+ 15422 15214
+ 11883 15423
+ 15424 11199
+ 15425 15
* 10597 11607
+ 15427 11541
+ 11875 15428
+ 15429 11191
+ 15430 30
= 15426 15431
imp 15432 18
imp 15421 15433
imp 15434 18
* 5 11607
+ 15436 15232
+ 15437 15033
+ 15438 364
* 6 11607
+ 15440 15228
+ 15441 15028
+ 15442 373
= 15439 15443
* 30 11607
+ 15445 15242
+ 15019 15446
+ 15447 15033
+ 15448 384
* 15 11607
+ 15450 15237
+ 15023 15451
+ 15452 15028
+ 15453 394
= 15449 15454
imp 15455 18
imp 15444 15456
imp 15457 18
imp 15458 18
imp 15435 15459
imp 15460 18
imp 15461 18
all 15462
imp 15463 18
imp 15464 18
all 15465
imp 15466 18
imp 15467 18
all 15468
imp 15469 18
imp 15470 18
all 15471
imp 15472 18
* 12696 271
+ 15474 468
+ 15475 472
* 13693 15476
* 12696 273
+ 476 15478
+ 15479 481
* 13448 15480
+ 15477 15481
* 12696 276
+ 15483 487
+ 15484 491
+ 15485 472
* 12948 15486
* 12696 278
+ 496 15488
+ 15489 501
+ 15490 481
* 13196 15491
+ 15487 15492
+ 15482 15493
+ 15494 517
* 13448 15476
* 13693 15480
+ 15496 15497
* 13196 15486
* 12948 15491
+ 15499 15500
+ 15498 15501
+ 15502 532
= 15495 15503
* 13693 15486
* 13448 15491
+ 15505 15506
* 13196 15476
* 12948 15480
+ 15508 15509
+ 15507 15510
+ 15511 15493
+ 15512 550
* 13448 15486
* 13693 15491
+ 15514 15515
* 12948 15476
* 13196 15480
+ 15517 15518
+ 15516 15519
+ 15520 15501
+ 15521 567
= 15513 15522
imp 15523 18
imp 15504 15524
imp 15525 18
+ 720 13448
+ 725 13693
= 15527 15528
+ 732 12948
+ 738 13196
= 15530 15531
imp 15532 18
imp 15529 15533
imp 15534 18
imp 15535 18
imp 716 15536
imp 15537 18
imp 15538 18
imp 665 15539
imp 15540 18
* 15386 15386
+ 15542 15334
* 15386 14760
+ 15342 15544
+ 15543 15545
+ 15546 15129
+ 15547 13
* 15179 15386
* 15386 15179
+ 15549 15550
* 15386 14967
+ 15552 15344
+ 15551 15553
+ 15554 15137
+ 15555 15
= 15548 15556
imp 15557 819
imp 15541 15558
imp 15526 15559
imp 465 15560
imp 15473 15561
imp 15416 15562
imp 284 15563
imp 15396 15564
imp 256 15565
imp 15392 15566
all 15567
all 15568
all 15569
all 15570
all 15571
all 15572
all 15573
all 15574
all 15575
all 15576
all 15577
all 15578
all 15579
all 15580
all 15581
all 15582
all 15583
all 15584
all 15585
all 15586
all 15587
all 15588
all 15589
all 15590
all 15591
all 15592
all 15593
v n93
+ 15595 13
= 15596 15387
imp 15181 18
imp 15597 15598
imp 15599 18
imp 15600 18
* 13 10597
+ 15602 15397
+ 15603 15201
+ 15604 15386
+ 15603 15196
+ 15606 15595
= 15605 15607
+ 15602 15408
+ 15190 15609
+ 15610 15201
+ 15611 14967
* 32 10597
+ 15613 15397
+ 15190 15614
+ 15615 15196
+ 15616 15179
= 15612 15617
imp 15618 18
imp 15608 15619
imp 15620 18
+ 12158 11543
+ 15622 6
+ 12166 11535
+ 15624 5
= 15623 15625
* 11262 11946
+ 15627 15422
+ 12168 15628
+ 15629 11543
+ 15630 15
* 10913 11946
+ 15632 11879
+ 12160 15633
+ 15634 11535
+ 15635 30
= 15631 15636
imp 15637 18
imp 15626 15638
imp 15639 18
* 5 11946
+ 15641 15440
+ 15642 15243
+ 15643 364
* 6 11946
+ 15645 15436
+ 15646 15238
+ 15647 373
= 15644 15648
* 30 11946
+ 15650 15450
+ 15229 15651
+ 15652 15243
+ 15653 384
* 15 11946
+ 15655 15445
+ 15233 15656
+ 15657 15238
+ 15658 394
= 15654 15659
imp 15660 18
imp 15649 15661
imp 15662 18
imp 15663 18
imp 15640 15664
imp 15665 18
imp 15666 18
all 15667
imp 15668 18
imp 15669 18
all 15670
imp 15671 18
imp 15672 18
all 15673
imp 15674 18
imp 15675 18
all 15676
imp 15677 18
* 13939 473
* 13693 482
+ 15679 15680
* 13196 493
* 13448 503
+ 15682 15683
+ 15681 15684
+ 15685 517
* 13693 473
* 13939 482
+ 15687 15688
* 13448 493
* 13196 503
+ 15690 15691
+ 15689 15692
+ 15693 532
= 15686 15694
* 13939 493
* 13693 503
+ 15696 15697
* 13448 473
* 13196 482
+ 15699 15700
+ 15698 15701
+ 15702 15684
+ 15703 550
* 13693 493
* 13939 503
+ 15705 15706
* 13196 473
* 13448 482
+ 15708 15709
+ 15707 15710
+ 15711 15692
+ 15712 567
= 15704 15713
imp 15714 18
imp 15695 15715
imp 15716 18
+ 720 13693
+ 725 13939
= 15718 15719
+ 732 13196
+ 738 13448
= 15721 15722
imp 15723 18
imp 15720 15724
imp 15725 18
imp 15726 18
imp 716 15727
imp 15728 18
imp 15729 18
imp 665 15730
imp 15731 18
* 15595 15595
+ 15733 15542
* 15595 14967
+ 15550 15735
+ 15734 15736
+ 15737 15335
+ 15738 13
* 15386 15595
* 15595 15386
+ 15740 15741
* 15595 15179
+ 15743 15552
+ 15742 15744
+ 15745 15343
+ 15746 15
= 15739 15747
imp 15748 819
imp 15732 15749
imp 15717 15750
imp 465 15751
imp 15678 15752
imp 15621 15753
imp 284 15754
imp 270 15755
imp 256 15756
imp 15601 15757
all 15758
all 15759
all 15760
all 15761
all 15762
all 15763
all 15764
all 15765
all 15766
all 15767
all 15768
all 15769
all 15770
all 15771
all 15772
all 15773
all 15774
all 15775
all 15776
all 15777
all 15778
all 15779
all 15780
all 15781
all 15782
all 15783
all 15784
all 15785
v n94
+ 15787 13
= 15788 15596
imp 15388 18
imp 15789 15790
imp 15791 18
imp 15792 18
* 13 10913
+ 15794 15602
+ 15795 15409
+ 15796 15595
+ 15795 15404
+ 15798 15787
= 15797 15799
+ 15794 15613
+ 15398 15801
+ 15802 15409
+ 15803 15179
* 32 10913
+ 15805 15602
+ 15398 15806
+ 15807 15404
+ 15808 15386
= 15804 15809
imp 15810 18
imp 15800 15811
imp 15812 18
+ 12407 11881
+ 15814 6
+ 12415 11873
+ 15816 5
= 15815 15817
* 11607 12195
+ 15819 15627
+ 12417 15820
+ 15821 11881
+ 15822 15
* 11262 12195
+ 15824 12164
+ 12409 15825
+ 15826 11873
+ 15827 30
= 15823 15828
imp 15829 18
imp 15818 15830
imp 15831 18
* 5 12195
+ 15833 15645
+ 15834 15451
+ 15835 364
* 6 12195
+ 15837 15641
+ 15838 15446
+ 15839 373
= 15836 15840
* 30 12195
+ 15842 15655
+ 15437 15843
+ 15844 15451
+ 15845 384
* 15 12195
+ 15847 15650
+ 15441 15848
+ 15849 15446
+ 15850 394
= 15846 15851
imp 15852 18
imp 15841 15853
imp 15854 18
imp 15855 18
imp 15832 15856
imp 15857 18
imp 15858 18
all 15859
imp 15860 18
imp 15861 18
all 15862
imp 15863 18
imp 15864 18
all 15865
imp 15866 18
imp 15867 18
all 15868
imp 15869 18
* 14136 473
+ 15871 15688
+ 494 15697
+ 15872 15873
+ 15874 517
* 14136 482
+ 15679 15876
+ 15705 523
+ 15877 15878
+ 15879 532
= 15875 15880
* 14136 493
+ 15882 15706
+ 15687 539
+ 15883 15884
+ 15885 15873
+ 15886 550
* 14136 503
+ 15696 15888
+ 555 15680
+ 15889 15890
+ 15891 15878
+ 15892 567
= 15887 15893
imp 15894 18
imp 15881 15895
imp 15896 18
+ 720 13939
+ 725 14136
= 15898 15899
+ 738 13693
= 733 15901
imp 15902 18
imp 15900 15903
imp 15904 18
imp 15905 18
imp 716 15906
imp 15907 18
imp 15908 18
imp 665 15909
imp 15910 18
* 15787 15787
+ 15912 15733
* 15787 15179
+ 15741 15914
+ 15913 15915
+ 15916 15543
+ 15917 13
* 15595 15787
* 15787 15595
+ 15919 15920
* 15787 15386
+ 15922 15743
+ 15921 15923
+ 15924 15551
+ 15925 15
= 15918 15926
imp 15927 819
imp 15911 15928
imp 15897 15929
imp 465 15930
imp 15870 15931
imp 15813 15932
imp 284 15933
imp 270 15934
imp 256 15935
imp 15793 15936
all 15937
all 15938
all 15939
all 15940
all 15941
all 15942
all 15943
all 15944
all 15945
all 15946
all 15947
all 15948
all 15949
all 15950
all 15951
all 15952
all 15953
all 15954
all 15955
all 15956
all 15957
all 15958
all 15959
all 15960
all 15961
all 15962
all 15963
all 15964
all 15965
v n95
+ 15967 13
= 15968 15788
imp 15597 18
imp 15969 15970
imp 15971 18
imp 15972 18
* 13 11262
+ 15974 15794
+ 15975 15614
+ 15976 15787
+ 15975 15609
+ 15978 15967
= 15977 15979
+ 15974 15805
+ 15603 15981
+ 15982 15614
+ 15983 15386
* 32 11262
+ 15985 15794
+ 15603 15986
+ 15987 15609
+ 15988 15595
= 15984 15989
imp 15990 18
imp 15980 15991
imp 15992 18
+ 12657 12166
+ 15994 6
+ 12665 12158
+ 15996 5
= 15995 15997
* 11946 12445
+ 15999 15819
+ 12667 16000
+ 16001 12166
+ 16002 15
* 11607 12445
+ 16004 12413
+ 12659 16005
+ 16006 12158
+ 16007 30
= 16003 16008
imp 16009 18
imp 15998 16010
imp 16011 18
* 5 12445
+ 16013 15837
+ 16014 15656
+ 16015 364
* 6 12445
+ 16017 15833
+ 16018 15651
+ 16019 373
= 16016 16020
* 30 12445
+ 16022 15847
+ 15642 16023
+ 16024 15656
+ 16025 384
* 15 12445
+ 16027 15842
+ 15646 16028
+ 16029 15651
+ 16030 394
= 16026 16031
imp 16032 18
imp 16021 16033
imp 16034 18
imp 16035 18
imp 16012 16036
imp 16037 18
imp 16038 18
all 16039
imp 16040 18
imp 16041 18
all 16042
imp 16043 18
imp 16044 18
all 16045
imp 16046 18
imp 16047 18
all 16048
imp 16049 18
* 14343 473
+ 16051 15876
+ 16052 505
+ 16053 517
* 14343 482
+ 15871 16055
+ 16056 524
+ 16057 532
= 16054 16058
* 14343 493
+ 16060 15888
+ 16061 540
+ 16062 505
+ 16063 550
* 14343 503
+ 15882 16065
+ 16066 557
+ 16067 524
+ 16068 567
= 16064 16069
imp 16070 18
imp 16059 16071
imp 16072 18
+ 720 14136
+ 725 14343
= 16074 16075
imp 16076 741
imp 16077 18
imp 16078 18
imp 716 16079
imp 16080 18
imp 16081 18
imp 665 16082
imp 16083 18
* 15967 15967
+ 16085 15912
* 15967 15386
+ 15920 16087
+ 16086 16088
+ 16089 15734
+ 16090 13
* 15787 15967
* 15967 15787
+ 16092 16093
* 15967 15595
+ 16095 15922
+ 16094 16096
+ 16097 15742
+ 16098 15
= 16091 16099
imp 16100 819
imp 16084 16101
imp 16073 16102
imp 465 16103
imp 16050 16104
imp 15993 16105
imp 284 16106
imp 270 16107
imp 256 16108
imp 15973 16109
all 16110
all 16111
all 16112
all 16113
all 16114
all 16115
all 16116
all 16117
all 16118
all 16119
all 16120
all 16121
all 16122
all 16123
all 16124
all 16125
all 16126
all 16127
all 16128
all 16129
all 16130
all 16131
all 16132
all 16133
all 16134
all 16135
all 16136
all 16137
all 16138
all 16139
v n96
+ 16141 13
= 16142 15968
imp 15789 18
imp 16143 16144
imp 16145 18
imp 16146 18
* 13 11607
+ 16148 15974
+ 16149 15806
+ 16150 15967
+ 16149 15801
+ 16152 16141
= 16151 16153
+ 16148 15985
+ 15795 16155
+ 16156 15806
+ 16157 15595
* 32 11607
+ 16159 15974
+ 15795 16160
+ 16161 15801
+ 16162 15787
= 16158 16163
imp 16164 18
imp 16154 16165
imp 16166 18
+ 12908 12415
+ 16168 6
+ 12916 12407
+ 16170 5
= 16169 16171
* 12195 12696
+ 16173 15999
+ 12918 16174
+ 16175 12415
+ 16176 15
* 11946 12696
+ 16178 12663
+ 12910 16179
+ 16180 12407
+ 16181 30
= 16177 16182
imp 16183 18
imp 16172 16184
imp 16185 18
* 5 12696
+ 16187 16017
+ 16188 15848
+ 16189 364
* 6 12696
+ 16191 16013
+ 16192 15843
+ 16193 373
= 16190 16194
* 30 12696
+ 16196 16027
+ 15834 16197
+ 16198 15848
+ 16199 384
* 15 12696
+ 16201 16022
+ 15838 16202
+ 16203 15843
+ 16204 394
= 16200 16205
imp 16206 18
imp 16195 16207
imp 16208 18
imp 16209 18
imp 16186 16210
imp 16211 18
imp 16212 18
all 16213
imp 16214 18
imp 16215 18
all 16216
imp 16217 18
imp 16218 18
all 16219
imp 16220 18
imp 16221 18
all 16222
imp 16223 18
* 14550 473
+ 16225 483
+ 16226 505
+ 16227 517
* 14550 482
+ 519 16229
+ 16230 524
+ 16231 532
= 16228 16232
* 14550 493
+ 16234 536
+ 16235 540
+ 16236 505
+ 16237 550
* 14550 503
+ 552 16239
+ 16240 557
+ 16241 524
+ 16242 567
= 16238 16243
imp 16244 18
imp 16233 16245
imp 16246 18
+ 725 14550
= 721 16248
imp 16249 741
imp 16250 18
imp 16251 18
imp 716 16252
imp 16253 18
imp 16254 18
imp 665 16255
imp 16256 18
* 16141 16141
+ 16258 16085
* 16141 15595
+ 16093 16260
+ 16259 16261
+ 16262 15913
+ 16263 13
* 15967 16141
* 16141 15967
+ 16265 16266
* 16141 15787
+ 16268 16095
+ 16267 16269
+ 16270 15921
+ 16271 15
= 16264 16272
imp 16273 819
imp 16257 16274
imp 16247 16275
imp 465 16276
imp 16224 16277
imp 16167 16278
imp 284 16279
imp 270 16280
imp 256 16281
imp 16147 16282
all 16283
all 16284
all 16285
all 16286
all 16287
all 16288
all 16289
all 16290
all 16291
all 16292
all 16293
all 16294
all 16295
all 16296
all 16297
all 16298
all 16299
all 16300
all 16301
all 16302
all 16303
all 16304
all 16305
all 16306
all 16307
all 16308
all 16309
all 16310
all 16311
all 16312
all 16313
v n97
+ 16315 13
= 16316 16142
imp 15969 18
imp 16317 16318
imp 16319 18
imp 16320 18
* 13 11946
+ 16322 16148
+ 16323 15986
+ 16324 16141
+ 16323 15981
+ 16326 16315
= 16325 16327
+ 16322 16159
+ 15975 16329
+ 16330 15986
+ 16331 15787
* 32 11946
+ 16333 16148
+ 15975 16334
+ 16335 15981
+ 16336 15967
= 16332 16337
imp 16338 18
imp 16328 16339
imp 16340 18
+ 13155 12665
+ 16342 6
+ 13163 12657
+ 16344 5
= 16343 16345
* 12445 12948
+ 16347 16173
+ 13165 16348
+ 16349 12665
+ 16350 15
* 12195 12948
+ 16352 12914
+ 13157 16353
+ 16354 12657
+ 16355 30
= 16351 16356
imp 16357 18
imp 16346 16358
imp 16359 18
* 5 12948
+ 16361 16191
+ 16362 16028
+ 16363 364
* 6 12948
+ 16365 16187
+ 16366 16023
+ 16367 373
= 16364 16368
* 30 12948
+ 16370 16201
+ 16014 16371
+ 16372 16028
+ 16373 384
* 15 12948
+ 16375 16196
+ 16018 16376
+ 16377 16023
+ 16378 394
= 16374 16379
imp 16380 18
imp 16369 16381
imp 16382 18
imp 16383 18
imp 16360 16384
imp 16385 18
imp 16386 18
all 16387
imp 16388 18
imp 16389 18
all 16390
imp 16391 18
imp 16392 18
all 16393
imp 16394 18
imp 16395 18
all 16396
imp 16397 18
* 16315 16315
+ 16399 16258
* 16315 15787
+ 16266 16401
+ 16400 16402
+ 16403 16086
+ 16404 13
* 16141 16315
* 16315 16141
+ 16406 16407
* 16315 15967
+ 16409 16268
+ 16408 16410
+ 16411 16094
+ 16412 15
= 16405 16413
imp 16414 819
imp 749 16415
imp 572 16416
imp 465 16417
imp 16398 16418
imp 16341 16419
imp 284 16420
imp 270 16421
imp 256 16422
imp 16321 16423
all 16424
all 16425
all 16426
all 16427
all 16428
all 16429
all 16430
all 16431
all 16432
all 16433
all 16434
all 16435
all 16436
all 16437
all 16438
all 16439
all 16440
all 16441
all 16442
all 16443
all 16444
all 16445
all 16446
all 16447
all 16448
all 16449
all 16450
all 16451
all 16452
all 16453
all 16454
all 16455
v n98
+ 16457 13
= 16458 16316
imp 16143 18
imp 16459 16460
imp 16461 18
imp 16462 18
* 13 12195
+ 16464 16322
+ 16159 293
+ 16465 16466
+ 16467 16315
+ 16148 298
+ 16465 16469
+ 16470 16457
= 16468 16471
+ 16148 293
+ 16464 16333
+ 16473 16474
+ 16475 16466
+ 16476 15967
* 32 12195
+ 16478 16322
+ 16473 16479
+ 16480 16469
+ 16481 16141
= 16477 16482
imp 16483 18
imp 16472 16484
imp 16485 18
* 239 12696
* 12696 239
+ 16487 16488
+ 13406 16489
+ 16490 6
+ 12907 330
+ 13414 16492
+ 16493 5
= 16491 16494
* 12948 239
+ 13415 16496
* 12696 13196
* 239 12948
+ 16498 16499
+ 16497 16500
+ 16501 16489
+ 16502 15
* 13196 239
+ 13162 16504
* 239 13196
+ 16506 13161
+ 16505 16507
+ 16508 16492
+ 16509 30
= 16503 16510
imp 16511 18
imp 16495 16512
imp 16513 18
* 5 13196
+ 16515 16365
+ 16201 361
+ 16516 16517
+ 16518 364
* 6 13196
+ 16520 16361
+ 16196 370
+ 16521 16522
+ 16523 373
= 16519 16524
+ 16187 377
* 30 13196
+ 16527 16375
+ 16526 16528
+ 16529 16517
+ 16530 384
+ 16191 387
* 15 13196
+ 16533 16370
+ 16532 16534
+ 16535 16522
+ 16536 394
= 16531 16537
imp 16538 18
imp 16525 16539
imp 16540 18
imp 16541 18
imp 16514 16542
imp 16543 18
imp 16544 18
all 16545
imp 16546 18
imp 16547 18
all 16548
imp 16549 18
imp 16550 18
all 16551
imp 16552 18
imp 16553 18
all 16554
imp 16555 18
* 16457 16457
+ 16557 16399
* 16457 15967
+ 16407 16559
+ 16558 16560
+ 16561 16259
+ 16562 13
* 16315 16457
* 16457 16315
+ 16564 16565
* 16457 16141
+ 16567 16409
+ 16566 16568
+ 16569 16267
+ 16570 15
= 16563 16571
imp 16572 819
imp 749 16573
imp 572 16574
imp 465 16575
imp 16556 16576
imp 16486 16577
imp 284 16578
imp 270 16579
imp 256 16580
imp 16463 16581
all 16582
all 16583
all 16584
all 16585
all 16586
all 16587
all 16588
all 16589
all 16590
all 16591
all 16592
all 16593
all 16594
all 16595
all 16596
all 16597
all 16598
all 16599
all 16600
all 16601
all 16602
all 16603
all 16604
all 16605
all 16606
all 16607
all 16608
all 16609
all 16610
all 16611
all 16612
all 16613
all 16614
v n99
+ 16616 13
= 16617 16458
imp 16317 18
imp 16618 16619
imp 16620 18
imp 16621 18
* 13 12445
+ 16623 16464
+ 16624 294
+ 16625 16457
+ 16624 299
+ 16627 16616
= 16626 16628
+ 16623 16478
+ 303 16630
+ 16631 294
+ 16632 16141
* 32 12445
+ 16634 16464
+ 303 16635
+ 16636 299
+ 16637 16315
= 16633 16638
imp 16639 18
imp 16629 16640
imp 16641 18
+ 13650 323
+ 16643 6
+ 13658 331
+ 16645 5
= 16644 16646
* 13448 237
+ 16648 16504
* 237 13448
+ 16650 16506
+ 16649 16651
+ 16652 323
+ 16653 15
* 13196 237
* 13448 239
+ 16655 16656
* 239 13448
* 237 13196
+ 16658 16659
+ 16657 16660
+ 16661 331
+ 16662 30
= 16654 16663
imp 16664 18
imp 16647 16665
imp 16666 18
* 5 13448
+ 16668 16520
+ 16669 362
+ 16670 364
* 6 13448
+ 16672 16515
+ 16673 371
+ 16674 373
= 16671 16675
* 30 13448
+ 16677 16533
+ 378 16678
+ 16679 362
+ 16680 384
* 15 13448
+ 16682 16527
+ 388 16683
+ 16684 371
+ 16685 394
= 16681 16686
imp 16687 18
imp 16676 16688
imp 16689 18
imp 16690 18
imp 16667 16691
imp 16692 18
imp 16693 18
all 16694
imp 16695 18
imp 16696 18
all 16697
imp 16698 18
imp 16699 18
all 16700
imp 16701 18
imp 16702 18
all 16703
imp 16704 18
* 16616 16616
+ 16706 16557
* 16616 16141
+ 16565 16708
+ 16707 16709
+ 16710 16400
+ 16711 13
* 16457 16616
* 16616 16457
+ 16713 16714
* 16616 16315
+ 16716 16567
+ 16715 16717
+ 16718 16408
+ 16719 15
= 16712 16720
imp 16721 819
imp 749 16722
imp 572 16723
imp 465 16724
imp 16705 16725
imp 16642 16726
imp 284 16727
imp 270 16728
imp 256 16729
imp 16622 16730
all 16731
all 16732
all 16733
all 16734
all 16735
all 16736
all 16737
all 16738
all 16739
all 16740
all 16741
all 16742
all 16743
all 16744
all 16745
all 16746
all 16747
all 16748
all 16749
all 16750
all 16751
all 16752
all 16753
all 16754
all 16755
all 16756
all 16757
all 16758
all 16759
all 16760
all 16761
all 16762
all 16763
all 16764
v n100
+ 16766 13
= 16767 16617
imp 16459 18
imp 16768 16769
imp 16770 18
imp 16771 18
* 13 12696
+ 16773 288
+ 16774 294
+ 16775 16616
+ 16774 299
+ 16777 16766
= 16776 16778
+ 16773 304
+ 303 16780
+ 16781 294
+ 16782 16315
* 32 12696
+ 16784 288
+ 303 16785
+ 16786 299
+ 16787 16457
= 16783 16788
imp 16789 18
imp 16779 16790
imp 16791 18
+ 13894 319
+ 16793 323
+ 16794 6
* 234 13693
* 13693 234
+ 16796 16797
+ 16798 331
+ 16799 5
= 16795 16800
* 13693 237
+ 16802 336
* 237 13693
+ 16804 339
+ 16803 16805
+ 16806 323
+ 16807 15
* 13693 239
+ 344 16809
* 239 13693
+ 16811 348
+ 16810 16812
+ 16813 331
+ 16814 30
= 16808 16815
imp 16816 18
imp 16801 16817
imp 16818 18
* 5 13693
+ 16820 358
+ 16821 362
+ 16822 364
* 6 13693
+ 16824 367
+ 16825 371
+ 16826 373
= 16823 16827
* 30 13693
+ 16829 380
+ 378 16830
+ 16831 362
+ 16832 384
* 15 13693
+ 16834 390
+ 388 16835
+ 16836 371
+ 16837 394
= 16833 16838
imp 16839 18
imp 16828 16840
imp 16841 18
imp 16842 18
imp 16819 16843
imp 16844 18
imp 16845 18
all 16846
imp 16847 18
imp 16848 18
all 16849
imp 16850 18
imp 16851 18
all 16852
imp 16853 18
imp 16854 18
all 16855
imp 16856 18
* 16766 16766
+ 16858 16706
* 16766 16315
+ 16714 16860
+ 16859 16861
+ 16862 16558
+ 16863 13
* 16616 16766
* 16766 16616
+ 16865 16866
* 16766 16457
+ 16868 16716
+ 16867 16869
+ 16870 16566
+ 16871 15
= 16864 16872
imp 16873 819
imp 749 16874
imp 572 16875
imp 465 16876
imp 16857 16877
imp 16792 16878
imp 284 16879
imp 270 16880
imp 256 16881
imp 16772 16882
all 16883
all 16884
all 16885
all 16886
all 16887
all 16888
all 16889
all 16890
all 16891
all 16892
all 16893
all 16894
all 16895
all 16896
all 16897
all 16898
all 16899
all 16900
all 16901
all 16902
all 16903
all 16904
all 16905
all 16906
all 16907
all 16908
all 16909
all 16910
all 16911
all 16912
all 16913
all 16914
all 16915
all 16916
all 16917
v n101
+ 16919 13
= 16920 16767
imp 16618 18
imp 16921 16922
imp 16923 18
imp 16924 18
+ 295 16766
+ 300 16919
= 16926 16927
+ 307 16457
+ 312 16616
= 16929 16930
imp 16931 18
imp 16928 16932
imp 16933 18
* 16919 16919
+ 16935 16858
* 16919 16457
+ 16866 16937
+ 16936 16938
+ 16939 16707
+ 16940 13
* 16766 16919
* 16919 16766
+ 16942 16943
* 16919 16616
+ 16945 16868
+ 16944 16946
+ 16947 16715
+ 16948 15
= 16941 16949
imp 16950 819
imp 749 16951
imp 572 16952
imp 465 16953
imp 414 16954
imp 16934 16955
imp 284 16956
imp 270 16957
imp 256 16958
imp 16925 16959
all 16960
all 16961
all 16962
all 16963
all 16964
all 16965
all 16966
all 16967
all 16968
all 16969
all 16970
all 16971
all 16972
all 16973
all 16974
all 16975
all 16976
all 16977
all 16978
all 16979
all 16980
all 16981
all 16982
all 16983
all 16984
all 16985
all 16986
all 16987
all 16988
all 16989
all 16990
all 16991
all 16992
all 16993
all 16994
all 16995
v n102
+ 16997 13
= 16998 16920
= 16767 240
imp 17000 18
imp 16999 17001
imp 17002 18
imp 17003 18
+ 295 16919
+ 300 16997
= 17005 17006
+ 312 16766
= 308 17008
imp 17009 18
imp 17007 17010
imp 17011 18
* 16997 16997
+ 17013 16935
* 16997 239
+ 16943 17015
+ 17014 17016
+ 16858 330
+ 17017 17018
+ 17019 13
* 16919 16997
* 16997 16919
+ 17021 17022
* 16997 16766
* 16919 239
+ 17024 17025
+ 17023 17026
* 239 16766
* 16766 239
+ 17028 17029
+ 17027 17030
+ 17031 15
= 17020 17032
imp 17033 819
imp 749 17034
imp 572 17035
imp 465 17036
imp 414 17037
imp 17012 17038
imp 284 17039
imp 270 17040
imp 256 17041
imp 17004 17042
all 17043
all 17044
all 17045
all 17046
all 17047
all 17048
all 17049
all 17050
all 17051
all 17052
all 17053
all 17054
all 17055
all 17056
all 17057
all 17058
all 17059
all 17060
all 17061
all 17062
all 17063
all 17064
all 17065
all 17066
all 17067
all 17068
all 17069
all 17070
all 17071
all 17072
all 17073
all 17074
all 17075
all 17076
all 17077
all 17078
all 17079
v n103
+ 17081 13
= 17082 16998
imp 17083 242
imp 17084 18
imp 17085 18
+ 295 16997
+ 300 17081
= 17087 17088
imp 17089 315
imp 17090 18
* 17081 17081
+ 17092 17013
* 16997 237
* 17081 239
+ 17094 17095
+ 17093 17096
+ 17097 331
+ 17098 13
* 16997 17081
* 17081 16997
+ 17100 17101
* 17081 237
+ 17103 17015
+ 17102 17104
+ 17105 323
+ 17106 15
= 17099 17107
imp 17108 819
imp 749 17109
imp 572 17110
imp 465 17111
imp 414 17112
imp 17091 17113
imp 284 17114
imp 270 17115
imp 256 17116
imp 17086 17117
all 17118
all 17119
all 17120
all 17121
all 17122
all 17123
all 17124
all 17125
all 17126
all 17127
all 17128
all 17129
all 17130
all 17131
all 17132
all 17133
all 17134
all 17135
all 17136
all 17137
all 17138
all 17139
all 17140
all 17141
all 17142
all 17143
all 17144
all 17145
all 17146
all 17147
all 17148
all 17149
all 17150
all 17151
all 17152
all 17153
all 17154
all 17155
v n104
+ 17157 13
= 17158 235
imp 17159 242
imp 17160 18
imp 17161 18
+ 300 17157
= 296 17163
imp 17164 315
imp 17165 18
* 17157 17157
+ 17167 319
* 17157 239
+ 344 17169
+ 17168 17170
+ 17171 331
+ 17172 13
* 234 17157
* 17157 234
+ 17174 17175
* 17157 237
+ 17177 336
+ 17176 17178
+ 17179 323
+ 17180 15
= 17173 17181
imp 17182 819
imp 749 17183
imp 572 17184
imp 465 17185
imp 414 17186
imp 17166 17187
imp 284 17188
imp 270 17189
imp 256 17190
imp 17162 17191
all 17192
all 17193
all 17194
all 17195
all 17196
all 17197
all 17198
all 17199
all 17200
all 17201
all 17202
all 17203
all 17204
all 17205
all 17206
all 17207
all 17208
all 17209
all 17210
all 17211
all 17212
all 17213
all 17214
all 17215
all 17216
all 17217
all 17218
all 17219
all 17220
all 17221
all 17222
all 17223
all 17224
all 17225
all 17226
all 17227
all 17228
all 17229
all 17230
mp 879 2980 2980
spec 869 6644 17232
spec 17231 6547 17233
spec 17156 6450 17234
spec 17080 6353 17235
spec 16996 1670 17236
spec 16918 970 17237
spec 16765 972 17238
spec 16615 975 17239
spec 16456 1697 17240
spec 16314 1619 17241
spec 16140 1617 17242
spec 15966 1624 17243
spec 15786 1622 17244
spec 15594 2462 17245
spec 15385 2482 17246
spec 15178 2475 17247
spec 14966 2561 17248
spec 14759 1667 17249
spec 14549 1665 17250
spec 14342 1672 17251
spec 14135 6256 17252
spec 13938 1690 17253
spec 13692 1692 17254
spec 13447 1695 17255
spec 13195 232 17256
spec 12947 234 17257
spec 12695 237 17258
spec 12444 239 17259
spec 12194 287 17260
spec 11945 290 17261
spec 11606 292 17262
spec 11261 466 17263
spec 10912 475 17264
spec 10596 495 17265
spec 10291 485 17266
spec 9970 257 17267
spec 9622 259 17268
spec 9272 262 17269
spec 8919 264 17270
spec 8520 271 17271
spec 8120 285 17272
mp 7723 17273 2980
mp 2579 17274 2980
mp 7536 17275 2980
mp 7546 17276 2980
mp 7094 17277 2980
mp 7166 17278 2980
mp 7713 17279 2980
mp 7265 17280 2980
mp 2227 2980 2980
mp 2278 2980 2980
mp 2316 17283 2980
intro 17284
mp 7659 17282 17285
intro 17286
mp 7662 17281 17287
mp 7656 17288 2980
= 44 6945
imp 17290 18
all 17291
imp 17292 18
imp 17293 3475
imp 17294 18
imp 17295 18
imp 2998 17296
imp 17297 18
imp 17298 18
all 17299
imp 17300 18
imp 17301 18
all 17302
imp 17303 18
imp 17304 18
all 17305
imp 17306 18
imp 17307 18
all 17308
imp 17309 18
imp 17310 18
all 17311
imp 17312 18
imp 17313 18
all 17314
imp 17315 18
imp 17316 18
all 17317
imp 17318 18
imp 17319 18
all 17320
imp 17321 18
imp 17322 18
all 17323
imp 17324 18
imp 17325 18
all 17326
imp 17327 18
imp 17328 18
all 17329
imp 17330 18
imp 17331 18
all 17332
imp 17333 18
imp 17334 18
all 17335
imp 17336 18
imp 17337 18
all 17338
imp 17339 18
imp 17340 18
all 17341
imp 17342 18
imp 17343 18
all 17344
imp 17345 18
imp 17346 18
all 17347
imp 17348 18
imp 17349 18
all 17350
imp 17351 18
imp 17352 18
all 17353
imp 17354 18
imp 17355 18
all 17356
imp 17357 18
imp 17358 18
all 17359
imp 17360 18
imp 17361 18
all 17362
imp 17363 18
imp 17364 18
all 17365
imp 17366 18
imp 17367 18
all 17368
imp 17369 18
imp 17370 18
all 17371
imp 17372 18
imp 17373 18
all 17374
imp 17375 18
imp 17376 18
all 17377
imp 17378 18
imp 17379 18
all 17380
imp 17381 18
imp 17382 18
all 17383
imp 17384 18
= 44 6943
imp 17386 18
all 17387
imp 17388 18
imp 17389 3475
imp 17390 18
imp 17391 18
imp 2998 17392
imp 17393 18
imp 17394 18
all 17395
imp 17396 18
imp 17397 18
all 17398
imp 17399 18
imp 17400 18
all 17401
imp 17402 18
imp 17403 18
all 17404
imp 17405 18
imp 17406 18
all 17407
imp 17408 18
imp 17409 18
all 17410
imp 17411 18
imp 17412 18
all 17413
imp 17414 18
imp 17415 18
all 17416
imp 17417 18
imp 17418 18
all 17419
imp 17420 18
imp 17421 18
all 17422
imp 17423 18
imp 17424 18
all 17425
imp 17426 18
imp 17427 18
all 17428
imp 17429 18
imp 17430 18
all 17431
imp 17432 18
imp 17433 18
all 17434
imp 17435 18
imp 17436 18
all 17437
imp 17438 18
imp 17439 18
all 17440
imp 17441 18
imp 17442 18
all 17443
imp 17444 18
imp 17445 18
all 17446
imp 17447 18
imp 17448 18
all 17449
imp 17450 18
imp 17451 18
all 17452
imp 17453 18
imp 17454 18
all 17455
imp 17456 18
imp 17457 18
all 17458
imp 17459 18
imp 17460 18
all 17461
imp 17462 18
imp 17463 18
all 17464
imp 17465 18
imp 17466 18
all 17467
imp 17468 18
imp 17469 18
all 17470
imp 17471 18
imp 17472 18
all 17473
imp 17474 18
imp 17475 18
all 17476
imp 17477 18
imp 17478 18
all 17479
imp 17480 18
= 44 6971
imp 17482 18
all 17483
imp 17484 18
imp 17485 3475
imp 17486 18
imp 17487 18
imp 2998 17488
imp 17489 18
imp 17490 18
all 17491
imp 17492 18
imp 17493 18
all 17494
imp 17495 18
imp 17496 18
all 17497
imp 17498 18
imp 17499 18
all 17500
imp 17501 18
imp 17502 18
all 17503
imp 17504 18
imp 17505 18
all 17506
imp 17507 18
imp 17508 18
all 17509
imp 17510 18
imp 17511 18
all 17512
imp 17513 18
imp 17514 18
all 17515
imp 17516 18
imp 17517 18
all 17518
imp 17519 18
imp 17520 18
all 17521
imp 17522 18
imp 17523 18
all 17524
imp 17525 18
imp 17526 18
all 17527
imp 17528 18
imp 17529 18
all 17530
imp 17531 18
imp 17532 18
all 17533
imp 17534 18
imp 17535 18
all 17536
imp 17537 18
imp 17538 18
all 17539
imp 17540 18
imp 17541 18
all 17542
imp 17543 18
imp 17544 18
all 17545
imp 17546 18
imp 17547 18
all 17548
imp 17549 18
imp 17550 18
all 17551
imp 17552 18
imp 17553 18
all 17554
imp 17555 18
imp 17556 18
all 17557
imp 17558 18
imp 17559 18
all 17560
imp 17561 18
imp 17562 18
all 17563
imp 17564 18
imp 17565 18
all 17566
imp 17567 18
imp 17568 18
all 17569
imp 17570 18
imp 17571 18
all 17572
imp 17573 18
imp 17574 18
all 17575
imp 17576 18
= 44 6981
imp 17578 18
all 17579
imp 17580 18
imp 17581 3475
imp 17582 18
imp 17583 18
imp 2998 17584
imp 17585 18
imp 17586 18
all 17587
imp 17588 18
imp 17589 18
all 17590
imp 17591 18
imp 17592 18
all 17593
imp 17594 18
imp 17595 18
all 17596
imp 17597 18
imp 17598 18
all 17599
imp 17600 18
imp 17601 18
all 17602
imp 17603 18
imp 17604 18
all 17605
imp 17606 18
imp 17607 18
all 17608
imp 17609 18
imp 17610 18
all 17611
imp 17612 18
imp 17613 18
all 17614
imp 17615 18
imp 17616 18
all 17617
imp 17618 18
imp 17619 18
all 17620
imp 17621 18
imp 17622 18
all 17623
imp 17624 18
imp 17625 18
all 17626
imp 17627 18
imp 17628 18
all 17629
imp 17630 18
imp 17631 18
all 17632
imp 17633 18
imp 17634 18
all 17635
imp 17636 18
imp 17637 18
all 17638
imp 17639 18
imp 17640 18
all 17641
imp 17642 18
imp 17643 18
all 17644
imp 17645 18
imp 17646 18
all 17647
imp 17648 18
imp 17649 18
all 17650
imp 17651 18
imp 17652 18
all 17653
imp 17654 18
imp 17655 18
all 17656
imp 17657 18
imp 17658 18
all 17659
imp 17660 18
imp 17661 18
all 17662
imp 17663 18
imp 17664 18
all 17665
imp 17666 18
imp 17667 18
all 17668
imp 17669 18
imp 17670 18
all 17671
imp 17672 18
= 44 6942
imp 17674 18
all 17675
imp 17676 18
imp 17677 3475
imp 17678 18
imp 17679 18
imp 2998 17680
imp 17681 18
imp 17682 18
all 17683
imp 17684 18
imp 17685 18
all 17686
imp 17687 18
imp 17688 18
all 17689
imp 17690 18
imp 17691 18
all 17692
imp 17693 18
imp 17694 18
all 17695
imp 17696 18
imp 17697 18
all 17698
imp 17699 18
imp 17700 18
all 17701
imp 17702 18
imp 17703 18
all 17704
imp 17705 18
imp 17706 18
all 17707
imp 17708 18
imp 17709 18
all 17710
imp 17711 18
imp 17712 18
all 17713
imp 17714 18
imp 17715 18
all 17716
imp 17717 18
imp 17718 18
all 17719
imp 17720 18
imp 17721 18
all 17722
imp 17723 18
imp 17724 18
all 17725
imp 17726 18
imp 17727 18
all 17728
imp 17729 18
imp 17730 18
all 17731
imp 17732 18
imp 17733 18
all 17734
imp 17735 18
imp 17736 18
all 17737
imp 17738 18
imp 17739 18
all 17740
imp 17741 18
imp 17742 18
all 17743
imp 17744 18
imp 17745 18
all 17746
imp 17747 18
imp 17748 18
all 17749
imp 17750 18
imp 17751 18
all 17752
imp 17753 18
imp 17754 18
all 17755
imp 17756 18
imp 17757 18
all 17758
imp 17759 18
imp 17760 18
all 17761
imp 17762 18
imp 17763 18
all 17764
imp 17765 18
imp 17766 18
all 17767
imp 17768 18
+ 893 166
+ 901 113
= 17770 17771
+ 905 9
+ 908 1
= 17773 17774
imp 17775 18
imp 17772 17776
imp 17777 18
imp 17778 18
all 17779
imp 17780 18
imp 17781 18
all 17782
imp 17783 18
imp 17784 18
all 17785
imp 17786 18
imp 17787 18
all 17788
imp 17789 18
+ 893 1667
+ 901 2561
= 17791 17792
+ 905 1672
+ 908 1665
= 17794 17795
imp 17796 18
imp 17793 17797
imp 17798 18
imp 17799 18
all 17800
imp 17801 18
imp 17802 18
all 17803
imp 17804 18
imp 17805 18
all 17806
imp 17807 18
imp 17808 18
all 17809
imp 17810 18
imp 17811 18
* 166 1622
* 1 2462
+ 17813 17814
* 0 2482
* 9 2475
+ 17816 17817
+ 17815 17818
+ 17819 1707
+ 17820 13
* 1 1622
* 166 2462
+ 17822 17823
* 9 2482
* 0 2475
+ 17825 17826
+ 17824 17827
+ 17828 1723
+ 17829 14
= 17821 17830
* 166 2482
* 1 2475
+ 17832 17833
* 9 1622
* 0 2462
+ 17835 17836
+ 17834 17837
+ 17838 17818
+ 17839 1742
+ 17840 13
* 1 2482
* 166 2475
+ 17842 17843
* 0 1622
* 9 2462
+ 17845 17846
+ 17844 17847
+ 17848 17827
+ 17849 1760
+ 17850 13
= 17841 17851
imp 17852 18
imp 17831 17853
imp 17854 18
imp 17855 18
all 17856
imp 17857 18
imp 17858 18
all 17859
imp 17860 18
imp 17861 18
all 17862
imp 17863 18
imp 17864 18
all 17865
imp 17866 18
imp 17867 18
all 17868
imp 17869 18
imp 17870 18
all 17871
imp 17872 18
imp 17873 18
all 17874
imp 17875 18
imp 17876 18
all 17877
imp 17878 18
+ 3381 1
+ 3385 166
= 17880 17881
+ 3391 0
+ 3396 9
= 17883 17884
imp 17885 18
imp 17882 17886
imp 17887 18
imp 17888 18
imp 3378 17889
imp 17890 18
imp 17891 18
all 17892
imp 17893 18
imp 17894 18
all 17895
imp 17896 18
imp 17897 18
all 17898
imp 17899 18
imp 17900 18
all 17901
imp 17902 18
+ 232 166
+ 17904 1121
+ 234 1
+ 17906 1114
= 17905 17907
+ 237 9
+ 17909 1138
+ 239 0
+ 17911 1130
= 17910 17912
imp 17913 18
imp 17908 17914
imp 17915 18
imp 17916 18
imp 17903 17917
imp 17918 18
imp 17919 18
imp 1968 17920
imp 17921 18
imp 17922 18
imp 7166 17923
imp 17924 18
imp 17925 18
imp 1108 17926
imp 17927 18
imp 17928 18
imp 17879 17929
imp 17930 18
imp 17931 18
imp 3077 17932
imp 17933 18
imp 17934 18
imp 1664 17935
imp 17936 18
imp 17937 18
imp 17812 17938
imp 17939 18
imp 17940 18
imp 3012 17941
imp 17942 18
imp 17943 18
all 17944
imp 17945 18
imp 17946 18
all 17947
imp 17948 18
imp 17949 18
all 17950
imp 17951 18
imp 17952 18
all 17953
imp 17954 18
imp 17955 18
all 17956
imp 17957 18
imp 17958 18
all 17959
imp 17960 18
imp 17961 18
all 17962
imp 17963 18
imp 17964 18
all 17965
imp 17966 18
imp 17967 18
all 17968
imp 17969 18
imp 17970 18
all 17971
imp 17972 18
imp 17973 18
all 17974
imp 17975 18
imp 17976 18
all 17977
imp 17978 18
imp 17979 18
all 17980
imp 17981 18
imp 17982 18
all 17983
imp 17984 18
imp 17985 18
all 17986
imp 17987 18
imp 17988 18
all 17989
* 13 364
+ 1506 17991
* 13 394
+ 17993 770
+ 17992 17994
* 17995 271
* 14 394
+ 17997 762
+ 17992 17998
* 17999 273
+ 17996 18000
+ 17993 762
* 14 364
+ 1506 18003
+ 18002 18004
+ 18005 17998
* 18006 276
* 14 373
+ 18008 17991
+ 18002 18009
+ 18010 17994
* 18011 278
+ 18007 18012
+ 18001 18013
* 13 113
+ 18015 1473
+ 1468 1456
+ 18016 18017
* 18018 246
* 14 113
+ 18020 1453
+ 1454 1461
+ 18021 18022
* 18023 108
+ 18019 18024
+ 18017 18021
+ 18026 18022
* 18027 110
+ 18022 18016
+ 18029 18017
* 18030 114
+ 18028 18031
+ 18025 18032
+ 18014 18033
* 35 292
+ 297 18035
+ 310 18036
* 466 18037
* 35 290
+ 18039 293
+ 305 18040
* 475 18041
+ 18038 18042
* 35 285
+ 18044 288
+ 294 18045
+ 18046 18036
* 485 18047
* 35 287
+ 286 18049
+ 299 18050
+ 18051 18040
* 495 18052
+ 18048 18053
+ 18043 18054
+ 18034 18055
* 17999 271
* 17995 273
+ 18057 18058
* 18011 276
* 18006 278
+ 18060 18061
+ 18059 18062
* 18023 246
* 18018 108
+ 18064 18065
* 18030 110
* 18027 114
+ 18067 18068
+ 18066 18069
+ 18063 18070
* 475 18037
* 466 18041
+ 18072 18073
* 495 18047
* 485 18052
+ 18075 18076
+ 18074 18077
+ 18071 18078
= 18056 18079
* 17995 276
* 17999 278
+ 18081 18082
* 18011 271
* 18006 273
+ 18084 18085
+ 18083 18086
+ 18087 18013
* 18018 110
* 18023 114
+ 18089 18090
* 18030 246
* 18027 108
+ 18092 18093
+ 18091 18094
+ 18095 18032
+ 18088 18096
* 466 18047
* 475 18052
+ 18098 18099
* 495 18037
* 485 18041
+ 18101 18102
+ 18100 18103
+ 18104 18054
+ 18097 18105
* 17999 276
* 17995 278
+ 18107 18108
* 18006 271
* 18011 273
+ 18110 18111
+ 18109 18112
+ 18113 18062
* 18023 110
* 18018 114
+ 18115 18116
* 18027 246
* 18030 108
+ 18118 18119
+ 18117 18120
+ 18121 18069
+ 18114 18122
* 475 18047
* 466 18052
+ 18124 18125
* 485 18037
* 495 18041
+ 18127 18128
+ 18126 18129
+ 18130 18077
+ 18123 18131
= 18106 18132
imp 18133 18
imp 18080 18134
imp 18135 18
+ 2982 2995
+ 18137 6
+ 2991 2986
+ 18139 5
= 18138 18140
* 394 373
+ 18142 1901
+ 2993 18143
+ 18144 2995
+ 18145 15
* 384 373
+ 18147 1891
+ 2984 18148
+ 18149 2986
+ 18150 30
= 18146 18151
imp 18152 18
imp 18141 18153
imp 18154 18
+ 1754 1926
+ 1937 1929
+ 18156 18157
+ 18158 509
+ 1736 1919
+ 1945 1922
+ 18160 18161
+ 18162 507
= 18159 18163
+ 1927 1942
+ 1705 1944
+ 18165 18166
+ 18167 18157
+ 18168 514
+ 1920 1934
+ 1721 1936
+ 18170 18171
+ 18172 18161
+ 18173 512
= 18169 18174
imp 18175 18
imp 18164 18176
imp 18177 18
imp 18178 18
imp 18155 18179
imp 18180 18
imp 18181 18
all 18182
imp 18183 18
imp 18184 18
all 18185
imp 18186 18
imp 18187 18
all 18188
imp 18189 18
imp 18190 18
all 18191
imp 18192 18
+ 3090 259
+ 3105 257
= 18194 18195
+ 3123 264
+ 3140 262
= 18197 18198
imp 18199 18
imp 18196 18200
imp 18201 18
imp 18202 18
imp 3247 18203
imp 18204 18
imp 18205 18
all 18206
imp 18207 18
imp 18208 18
all 18209
imp 18210 18
imp 18211 18
all 18212
imp 18213 18
imp 18214 18
all 18215
imp 18216 18
+ 1087 1117
+ 1119 1125
+ 18218 18219
+ 18220 13
+ 1109 1079
+ 1132 1112
+ 18222 18223
+ 18224 14
= 18221 18225
+ 1061 1133
+ 1116 1135
+ 18227 18228
+ 18229 18219
+ 18230 13
+ 1124 1070
+ 1127 1110
+ 18232 18233
+ 18234 18223
+ 18235 13
= 18231 18236
imp 18237 18
imp 18226 18238
imp 18239 18
imp 18240 18
all 18241
imp 18242 18
imp 18243 18
all 18244
imp 18245 18
imp 18246 18
all 18247
imp 18248 18
imp 18249 18
all 18250
imp 18251 18
+ 9527 9143
+ 18253 8804
+ 18254 13
+ 9139 9532
+ 18256 8799
+ 18257 14
= 18255 18258
+ 9539 9153
+ 18260 8790
+ 18261 8804
+ 18262 13
* 285 15
+ 9148 18264
+ 18265 8794
+ 18266 8799
+ 18267 13
= 18263 18268
imp 18269 18
imp 18259 18270
imp 18271 18
imp 18272 18
all 18273
imp 18274 18
imp 18275 18
all 18276
imp 18277 18
imp 18278 18
all 18279
imp 18280 18
imp 18281 18
all 18282
imp 18283 18
+ 3084 3381
+ 18285 13
+ 3099 3385
+ 18287 14
= 18286 18288
+ 3116 3391
+ 18290 13
+ 3133 3396
+ 18292 13
= 18291 18293
imp 18294 18
imp 18289 18295
imp 18296 18
imp 18297 18
all 18298
imp 18299 18
imp 18300 18
all 18301
imp 18302 18
imp 18303 18
all 18304
imp 18305 18
imp 18306 18
all 18307
imp 18308 18
imp 18309 18
all 18310
imp 18311 18
imp 18312 18
all 18313
imp 18314 18
imp 18315 18
all 18316
imp 18317 18
imp 18318 18
all 18319
imp 18320 18
+ 893 364
+ 901 373
= 18322 18323
+ 905 384
+ 908 394
= 18325 18326
imp 18327 18
imp 18324 18328
imp 18329 18
imp 18330 18
all 18331
imp 18332 18
imp 18333 18
all 18334
imp 18335 18
imp 18336 18
all 18337
imp 18338 18
imp 18339 18
all 18340
imp 18341 18
imp 18342 18
imp 215 18
imp 210 18344
imp 18345 18
imp 18346 18
+ 893 113
+ 901 114
= 18348 18349
+ 905 1
+ 908 166
= 18351 18352
imp 18353 18
imp 18350 18354
imp 18355 18
imp 18356 18
all 18357
imp 18358 18
imp 18359 18
all 18360
imp 18361 18
imp 18362 18
all 18363
imp 18364 18
imp 18365 18
all 18366
imp 18367 18
+ 893 466
+ 901 292
= 18369 18370
+ 905 495
+ 908 475
= 18372 18373
imp 18374 18
imp 18371 18375
imp 18376 18
imp 18377 18
all 18378
imp 18379 18
imp 18380 18
all 18381
imp 18382 18
imp 18383 18
all 18384
imp 18385 18
imp 18386 18
all 18387
imp 18388 18
imp 18389 18
+ 893 373
+ 901 278
= 18391 18392
+ 905 394
+ 908 364
= 18394 18395
imp 18396 18
imp 18393 18397
imp 18398 18
imp 18399 18
all 18400
imp 18401 18
imp 18402 18
all 18403
imp 18404 18
imp 18405 18
all 18406
imp 18407 18
imp 18408 18
all 18409
imp 18410 18
imp 18411 18
* 166 239
+ 18413 3093
+ 3113 3096
+ 18414 18415
+ 2372 1758
+ 18416 18417
+ 18418 13
* 1 239
+ 18420 3078
+ 3130 3081
+ 18421 18422
+ 2381 1740
+ 18423 18424
+ 18425 14
= 18419 18426
+ 3094 3126
* 9 239
+ 18429 3129
+ 18428 18430
+ 18431 18415
+ 1703 2366
+ 18433 1758
+ 18432 18434
+ 18435 13
+ 3079 3109
* 0 239
+ 18438 3112
+ 18437 18439
+ 18440 18422
+ 1719 2358
+ 18442 1740
+ 18441 18443
+ 18444 13
= 18436 18445
imp 18446 18
imp 18427 18447
imp 18448 18
imp 18449 18
all 18450
imp 18451 18
imp 18452 18
all 18453
imp 18454 18
imp 18455 18
all 18456
imp 18457 18
imp 18458 18
all 18459
imp 18460 18
imp 18461 18
all 18462
imp 18463 18
imp 18464 18
all 18465
imp 18466 18
imp 18467 18
all 18468
imp 18469 18
imp 18470 18
all 18471
imp 18472 18
+ 9877 9532
+ 8798 9153
+ 18474 18475
+ 18476 13
+ 9527 9883
+ 9148 8803
+ 18478 18479
+ 18480 14
= 18477 18481
+ 9889 18264
+ 9139 8793
+ 18483 18484
+ 18485 18475
+ 18486 13
* 239 15
+ 9539 18488
+ 8789 9143
+ 18489 18490
+ 18491 18479
+ 18492 13
= 18487 18493
imp 18494 18
imp 18482 18495
imp 18496 18
imp 18497 18
all 18498
imp 18499 18
imp 18500 18
all 18501
imp 18502 18
imp 18503 18
all 18504
imp 18505 18
imp 18506 18
all 18507
imp 18508 18
* 264 5
+ 18510 424
+ 426 433
+ 18511 18512
+ 18513 13
* 264 6
+ 415 18515
+ 441 419
+ 18516 18517
+ 18518 14
= 18514 18519
* 264 30
+ 18521 442
+ 423 445
+ 18522 18523
+ 18524 18512
+ 18525 13
* 264 15
+ 432 18527
+ 435 416
+ 18528 18529
+ 18530 18517
+ 18531 13
= 18526 18532
imp 18533 18
imp 18520 18534
imp 18535 18
imp 18536 18
all 18537
imp 18538 18
imp 18539 18
all 18540
imp 18541 18
imp 18542 18
all 18543
imp 18544 18
imp 18545 18
all 18546
imp 18547 18
+ 66 1133
+ 1080 18549
+ 18550 13
+ 1124 1161
+ 1089 18552
+ 18553 14
= 18551 18554
+ 1109 77
+ 1071 18556
+ 18557 18549
+ 18558 13
+ 75 1117
+ 1063 18560
+ 18561 18552
+ 18562 13
= 18559 18563
imp 18564 18
imp 18555 18565
imp 18566 18
imp 18567 18
all 18568
imp 18569 18
imp 18570 18
all 18571
imp 18572 18
imp 18573 18
all 18574
imp 18575 18
imp 18576 18
all 18577
imp 18578 18
+ 9848 237
= 18580 9852
imp 18581 18
imp 9846 18582
imp 18583 18
imp 18584 18
imp 9841 18585
imp 18586 18
imp 18587 18
all 18588
imp 18589 18
imp 18590 18
all 18591
imp 18592 18
imp 18593 18
all 18594
imp 18595 18
imp 18596 18
all 18597
imp 18598 18
+ 3239 3235
+ 1347 18600
+ 18601 6
+ 3210 3220
+ 1339 18603
+ 18604 5
= 18602 18605
+ 9186 3226
* 475 292
+ 18608 3229
+ 18607 18609
+ 18610 18600
+ 18611 15
+ 3218 8829
* 495 292
+ 18614 3217
+ 18613 18615
+ 18616 18603
+ 18617 30
= 18612 18618
imp 18619 18
imp 18606 18620
imp 18621 18
+ 3120 3102
+ 1392 18623
+ 18624 257
+ 3137 3087
+ 1401 18626
+ 18627 485
= 18625 18628
+ 3100 3134
+ 18630 1386
+ 18631 18623
+ 18632 262
+ 3085 3117
+ 18634 1378
+ 18635 18626
+ 18636 259
= 18633 18637
imp 18638 18
imp 18629 18639
imp 18640 18
imp 18641 18
imp 18622 18642
imp 18643 18
imp 18644 18
all 18645
imp 18646 18
imp 18647 18
all 18648
imp 18649 18
imp 18650 18
all 18651
imp 18652 18
imp 18653 18
all 18654
imp 18655 18
+ 3352 2981
+ 18657 1893
+ 18658 6
* 373 278
* 278 373
+ 18660 18661
+ 18662 1886
+ 18663 5
= 18659 18664
* 278 364
+ 18666 2992
* 364 278
+ 18668 18142
+ 18667 18669
+ 18670 1893
+ 18671 15
* 278 394
+ 2990 18673
* 394 278
+ 18675 2989
+ 18674 18676
+ 18677 1886
+ 18678 30
= 18672 18679
imp 18680 18
imp 18665 18681
imp 18682 18
+ 1737 1946
+ 18684 507
+ 1755 1938
+ 18686 384
= 18685 18687
+ 1921 1722
+ 18689 1946
+ 18690 512
+ 1928 1706
+ 18692 1938
+ 18693 509
= 18691 18694
imp 18695 18
imp 18688 18696
imp 18697 18
imp 18698 18
imp 18683 18699
imp 18700 18
imp 18701 18
all 18702
imp 18703 18
imp 18704 18
all 18705
imp 18706 18
imp 18707 18
all 18708
imp 18709 18
imp 18710 18
all 18711
imp 18712 18
+ 8074 0
+ 8078 9
= 18714 18715
+ 8082 6
+ 8085 5
= 18717 18718
imp 18719 18
imp 18716 18720
imp 18721 18
+ 1497 1506
+ 17991 17997
+ 18723 18724
* 18725 264
+ 18003 17993
+ 18723 18727
* 18728 271
+ 18726 18729
+ 17991 17993
+ 1497 18008
+ 18731 18732
+ 18733 18727
* 18734 273
* 14 278
+ 18736 1506
+ 18731 18737
+ 18738 18724
* 18739 276
+ 18735 18740
+ 18730 18741
* 13 114
+ 18743 18020
+ 1473 899
+ 18744 18745
* 18746 514
* 14 114
+ 18748 18015
+ 1453 891
+ 18749 18750
* 18751 246
+ 18747 18752
+ 18745 18749
+ 18754 18750
* 18755 108
+ 18750 18744
+ 18757 18745
* 18758 110
+ 18756 18759
+ 18753 18760
+ 18742 18761
* 32 239
+ 18763 286
+ 288 18039
+ 18764 18765
* 292 18766
+ 1430 309
+ 18049 297
+ 18768 18769
* 466 18770
+ 18767 18771
+ 304 297
* 35 239
+ 18774 286
+ 18773 18775
+ 18776 18765
* 495 18777
+ 288 291
+ 1430 18044
+ 18779 18780
+ 18781 18769
* 475 18782
+ 18778 18783
+ 18772 18784
+ 18762 18785
* 18728 264
* 18725 271
+ 18787 18788
* 18739 273
* 18734 276
+ 18790 18791
+ 18789 18792
* 18751 514
* 18746 246
+ 18794 18795
* 18758 108
* 18755 110
+ 18797 18798
+ 18796 18799
+ 18793 18800
* 466 18766
* 292 18770
+ 18802 18803
* 475 18777
* 495 18782
+ 18805 18806
+ 18804 18807
+ 18801 18808
= 18786 18809
* 18725 273
* 18728 276
+ 18811 18812
* 18739 264
* 18734 271
+ 18814 18815
+ 18813 18816
+ 18817 18741
* 18746 108
* 18751 110
+ 18819 18820
* 18758 514
* 18755 246
+ 18822 18823
+ 18821 18824
+ 18825 18760
+ 18818 18826
* 292 18777
* 466 18782
+ 18828 18829
* 475 18766
* 495 18770
+ 18831 18832
+ 18830 18833
+ 18834 18784
+ 18827 18835
* 18728 273
* 18725 276
+ 18837 18838
* 18734 264
* 18739 271
+ 18840 18841
+ 18839 18842
+ 18843 18792
* 18751 108
* 18746 110
+ 18845 18846
* 18755 514
* 18758 246
+ 18848 18849
+ 18847 18850
+ 18851 18799
+ 18844 18852
* 466 18777
* 292 18782
+ 18854 18855
* 495 18766
* 475 18770
+ 18857 18858
+ 18856 18859
+ 18860 18807
+ 18853 18861
= 18836 18862
imp 18863 18
imp 18810 18864
imp 18865 18
= 279 3003
= 3004 3006
imp 18868 18
imp 18867 18869
imp 18870 18
imp 18871 18
+ 893 2561
+ 901 2475
= 18873 18874
+ 905 1665
+ 908 1667
= 18876 18877
imp 18878 18
imp 18875 18879
imp 18880 18
imp 18881 18
all 18882
imp 18883 18
imp 18884 18
all 18885
imp 18886 18
imp 18887 18
all 18888
imp 18889 18
imp 18890 18
all 18891
imp 18892 18
imp 18893 18
+ 893 271
+ 901 264
= 18895 18896
+ 905 276
+ 908 273
= 18898 18899
imp 18900 18
imp 18897 18901
imp 18902 18
imp 18903 18
all 18904
imp 18905 18
imp 18906 18
all 18907
imp 18908 18
imp 18909 18
all 18910
imp 18911 18
imp 18912 18
all 18913
imp 18914 18
* 166 1624
+ 18916 17822
+ 17836 17825
+ 18917 18918
+ 18919 1707
+ 18920 13
* 1 1624
+ 18922 17813
+ 17846 17816
+ 18923 18924
+ 18925 1723
+ 18926 14
= 18921 18927
+ 17823 17842
* 9 1624
+ 18930 17845
+ 18929 18931
+ 18932 18918
+ 18933 1742
+ 18934 13
+ 17814 17832
* 0 1624
+ 18937 17835
+ 18936 18938
+ 18939 18924
+ 18940 1760
+ 18941 13
= 18935 18942
imp 18943 18
imp 18928 18944
imp 18945 18
imp 18946 18
all 18947
imp 18948 18
imp 18949 18
all 18950
imp 18951 18
imp 18952 18
all 18953
imp 18954 18
imp 18955 18
all 18956
imp 18957 18
imp 18958 18
all 18959
imp 18960 18
imp 18961 18
all 18962
imp 18963 18
imp 18964 18
all 18965
imp 18966 18
imp 18967 18
all 18968
imp 18969 18
+ 3370 3366
+ 2329 18971
+ 18972 6
+ 3341 3351
+ 2321 18974
+ 18975 5
= 18973 18976
+ 490 3357
* 273 264
+ 18979 3360
+ 18978 18980
+ 18981 18971
+ 18982 15
+ 3349 470
* 276 264
+ 18985 3348
+ 18984 18986
+ 18987 18974
+ 18988 30
= 18983 18989
imp 18990 18
imp 18977 18991
imp 18992 18
+ 18417 1
+ 18424 166
= 18994 18995
+ 18434 0
+ 18443 9
= 18997 18998
imp 18999 18
imp 18996 19000
imp 19001 18
imp 19002 18
imp 18993 19003
imp 19004 18
imp 19005 18
all 19006
imp 19007 18
imp 19008 18
all 19009
imp 19010 18
imp 19011 18
all 19012
imp 19013 18
imp 19014 18
all 19015
imp 19016 18
+ 975 166
+ 19018 1121
+ 232 1
+ 19020 1114
= 19019 19021
+ 234 9
+ 19023 1138
+ 237 0
+ 19025 1130
= 19024 19026
imp 19027 18
imp 19022 19028
imp 19029 18
imp 19030 18
imp 19017 19031
imp 19032 18
imp 19033 18
imp 1968 19034
imp 19035 18
imp 19036 18
imp 7834 19037
imp 19038 18
imp 19039 18
imp 1108 19040
imp 19041 18
imp 19042 18
imp 18970 19043
imp 19044 18
imp 19045 18
imp 18915 19046
imp 19047 18
imp 19048 18
imp 1664 19049
imp 19050 18
imp 19051 18
imp 18894 19052
imp 19053 18
imp 19054 18
imp 18872 19055
imp 19056 18
imp 19057 18
all 19058
imp 19059 18
imp 19060 18
all 19061
imp 19062 18
imp 19063 18
all 19064
imp 19065 18
imp 19066 18
all 19067
imp 19068 18
imp 19069 18
all 19070
imp 19071 18
imp 19072 18
all 19073
imp 19074 18
imp 19075 18
all 19076
imp 19077 18
imp 19078 18
all 19079
imp 19080 18
imp 19081 18
all 19082
imp 19083 18
imp 19084 18
all 19085
imp 19086 18
imp 19087 18
all 19088
imp 19089 18
imp 19090 18
all 19091
imp 19092 18
imp 19093 18
all 19094
imp 19095 18
imp 19096 18
all 19097
imp 19098 18
imp 19099 18
all 19100
imp 19101 18
imp 19102 18
all 19103
imp 19104 18
imp 18866 19105
imp 18722 19106
imp 18713 19107
imp 18656 19108
imp 18599 19109
imp 18579 19110
imp 18548 19111
imp 18509 19112
imp 18473 19113
imp 18412 19114
imp 18390 19115
imp 18368 19116
imp 18347 19117
= 207 209
imp 89 18
imp 19119 19120
imp 19121 18
imp 19122 18
+ 893 114
+ 901 110
= 19124 19125
+ 905 166
+ 908 113
= 19127 19128
imp 19129 18
imp 19126 19130
imp 19131 18
imp 19132 18
all 19133
imp 19134 18
imp 19135 18
all 19136
imp 19137 18
imp 19138 18
all 19139
imp 19140 18
imp 19141 18
all 19142
imp 19143 18
+ 893 292
+ 901 290
= 19145 19146
+ 905 475
+ 908 466
= 19148 19149
imp 19150 18
imp 19147 19151
imp 19152 18
imp 19153 18
all 19154
imp 19155 18
imp 19156 18
all 19157
imp 19158 18
imp 19159 18
all 19160
imp 19161 18
imp 19162 18
all 19163
imp 19164 18
imp 19165 18
+ 893 278
+ 901 276
= 19167 19168
+ 905 364
+ 908 373
= 19170 19171
imp 19172 18
imp 19169 19173
imp 19174 18
imp 19175 18
all 19176
imp 19177 18
imp 19178 18
all 19179
imp 19180 18
imp 19181 18
all 19182
imp 19183 18
imp 19184 18
all 19185
imp 19186 18
imp 19187 18
* 166 237
+ 19189 18420
+ 19190 3131
+ 3310 3394
+ 19191 19192
+ 19193 13
* 1 237
+ 19195 18413
+ 19196 3114
+ 3316 3389
+ 19197 19198
+ 19199 14
= 19194 19200
* 9 237
+ 19202 18438
+ 3080 19203
+ 19204 3131
+ 3379 3306
+ 19206 3394
+ 19205 19207
+ 19208 13
* 0 237
+ 19210 18429
+ 3095 19211
+ 19212 3114
+ 3383 3301
+ 19214 3389
+ 19213 19215
+ 19216 13
= 19209 19217
imp 19218 18
imp 19201 19219
imp 19220 18
imp 19221 18
all 19222
imp 19223 18
imp 19224 18
all 19225
imp 19226 18
imp 19227 18
all 19228
imp 19229 18
imp 19230 18
all 19231
imp 19232 18
imp 19233 18
all 19234
imp 19235 18
imp 19236 18
all 19237
imp 19238 18
imp 19239 18
all 19240
imp 19241 18
imp 19242 18
all 19243
imp 19244 18
+ 10198 9883
+ 19246 18265
+ 19247 13
+ 9877 10203
+ 19249 18260
+ 19250 14
= 19248 19251
+ 10208 18488
+ 19253 18253
+ 19254 18265
+ 19255 13
* 237 15
+ 9889 19257
+ 19258 18256
+ 19259 18260
+ 19260 13
= 19256 19261
imp 19262 18
imp 19252 19263
imp 19264 18
imp 19265 18
all 19266
imp 19267 18
imp 19268 18
all 19269
imp 19270 18
imp 19271 18
all 19272
imp 19273 18
imp 19274 18
all 19275
imp 19276 18
* 262 5
+ 19278 18515
+ 19279 443
+ 19280 13
* 262 6
+ 18510 19282
+ 19283 434
+ 19284 14
= 19281 19285
* 262 30
+ 19287 18527
+ 19288 417
+ 19289 443
+ 19290 13
* 262 15
+ 18521 19292
+ 19293 425
+ 19294 434
+ 19295 13
= 19291 19296
imp 19297 18
imp 19286 19298
imp 19299 18
imp 19300 18
all 19301
imp 19302 18
imp 19303 18
all 19304
imp 19305 18
imp 19306 18
all 19307
imp 19308 18
imp 19309 18
all 19310
imp 19311 18
+ 1066 1088
+ 19313 1157
+ 19314 13
+ 1078 1059
+ 19316 1162
+ 19317 14
= 19315 19318
+ 1084 1062
+ 19320 1167
+ 19321 1157
+ 19322 13
+ 1069 1076
+ 19324 1172
+ 19325 1162
+ 19326 13
= 19323 19327
imp 19328 18
imp 19319 19329
imp 19330 18
imp 19331 18
all 19332
imp 19333 18
imp 19334 18
all 19335
imp 19336 18
imp 19337 18
all 19338
imp 19339 18
imp 19340 18
all 19341
imp 19342 18
+ 10170 234
+ 10173 232
= 19344 19345
imp 19346 18
imp 10168 19347
imp 19348 18
imp 19349 18
imp 10163 19350
imp 19351 18
imp 19352 18
all 19353
imp 19354 18
imp 19355 18
all 19356
imp 19357 18
imp 19358 18
all 19359
imp 19360 18
imp 19361 18
all 19362
imp 19363 18
+ 1335 1345
+ 19365 3219
+ 19366 6
+ 1364 1360
+ 19368 3211
+ 19369 5
= 19367 19370
+ 1352 9186
+ 1355 18608
+ 19372 19373
+ 19374 3219
+ 19375 15
+ 1338 9179
* 475 290
+ 19378 1337
+ 19377 19379
+ 19380 3211
+ 19381 30
= 19376 19382
imp 19383 18
imp 19371 19384
imp 19385 18
+ 1382 1399
+ 19387 3138
+ 19388 485
+ 1374 1390
+ 19390 3121
+ 19391 495
= 19389 19392
+ 1403 1376
+ 3086 19394
+ 19395 3138
+ 19396 259
+ 1394 1384
+ 3101 19398
+ 19399 3121
+ 19400 257
= 19397 19401
imp 19402 18
imp 19393 19403
imp 19404 18
imp 19405 18
imp 19386 19406
imp 19407 18
imp 19408 18
all 19409
imp 19410 18
imp 19411 18
all 19412
imp 19413 18
imp 19414 18
all 19415
imp 19416 18
imp 19417 18
all 19418
imp 19419 18
+ 3353 2991
+ 19421 6
+ 3345 2982
+ 19423 5
= 19422 19424
* 276 373
+ 19426 18666
* 373 276
+ 19428 18668
+ 19427 19429
+ 19430 2991
+ 19431 15
* 276 364
+ 18661 19433
* 364 276
+ 19435 18660
+ 19434 19436
+ 19437 2982
+ 19438 30
= 19432 19439
imp 19440 18
imp 19425 19441
imp 19442 18
+ 3388 18171
+ 19444 384
+ 3393 18166
+ 19446 394
= 19445 19447
+ 18156 3384
+ 19449 18171
+ 19450 509
+ 18160 3380
+ 19452 18166
+ 19453 507
= 19451 19454
imp 19455 18
imp 19448 19456
imp 19457 18
imp 19458 18
imp 19443 19459
imp 19460 18
imp 19461 18
all 19462
imp 19463 18
imp 19464 18
all 19465
imp 19466 18
imp 19467 18
all 19468
imp 19469 18
imp 19470 18
all 19471
imp 19472 18
+ 8473 9
+ 8477 1
= 19474 19475
+ 8481 5
+ 8484 0
= 19477 19478
imp 19479 18
imp 19476 19480
imp 19481 18
+ 1495 1497
+ 19483 18004
* 19484 262
+ 19483 18009
* 19486 264
+ 19485 19487
+ 1495 18736
+ 17992 19489
+ 19490 18009
* 19491 271
* 14 276
+ 19493 1497
+ 17992 19494
+ 19495 18004
* 19496 273
+ 19492 19497
+ 19488 19498
* 13 110
+ 19500 18748
+ 19501 900
* 19502 512
* 14 110
+ 19504 18743
+ 19505 892
* 19506 514
+ 19503 19507
+ 900 19505
+ 19509 892
* 19510 246
+ 892 19501
+ 19512 900
* 19513 108
+ 19511 19514
+ 19508 19515
+ 19499 19516
* 32 237
+ 19518 1430
+ 19519 18050
* 290 19520
+ 1436 18763
+ 19522 18045
* 292 19523
+ 19521 19524
* 35 237
+ 19526 1430
+ 310 19527
+ 19528 18050
* 475 19529
+ 1436 18774
+ 305 19531
+ 19532 18045
* 466 19533
+ 19530 19534
+ 19525 19535
+ 19517 19536
* 19486 262
* 19484 264
+ 19538 19539
* 19496 271
* 19491 273
+ 19541 19542
+ 19540 19543
* 19506 512
* 19502 514
+ 19545 19546
* 19513 246
* 19510 108
+ 19548 19549
+ 19547 19550
+ 19544 19551
* 292 19520
* 290 19523
+ 19553 19554
* 466 19529
* 475 19533
+ 19556 19557
+ 19555 19558
+ 19552 19559
= 19537 19560
* 19484 271
* 19486 273
+ 19562 19563
* 19496 262
* 19491 264
+ 19565 19566
+ 19564 19567
+ 19568 19498
* 19502 246
* 19506 108
+ 19570 19571
* 19513 512
* 19510 514
+ 19573 19574
+ 19572 19575
+ 19576 19515
+ 19569 19577
* 290 19529
* 292 19533
+ 19579 19580
* 466 19520
* 475 19523
+ 19582 19583
+ 19581 19584
+ 19585 19535
+ 19578 19586
* 19486 271
* 19484 273
+ 19588 19589
* 19491 262
* 19496 264
+ 19591 19592
+ 19590 19593
+ 19594 19543
* 19506 246
* 19502 108
+ 19596 19597
* 19510 512
* 19513 514
+ 19599 19600
+ 19598 19601
+ 19602 19550
+ 19595 19603
* 292 19529
* 290 19533
+ 19605 19606
* 475 19520
* 466 19523
+ 19608 19609
+ 19607 19610
+ 19611 19558
+ 19604 19612
= 19587 19613
imp 19614 18
imp 19561 19615
imp 19616 18
imp 3005 18
imp 280 19618
imp 19619 18
imp 19620 18
+ 893 2475
+ 901 2482
= 19622 19623
+ 905 1667
+ 908 2561
= 19625 19626
imp 19627 18
imp 19624 19628
imp 19629 18
imp 19630 18
all 19631
imp 19632 18
imp 19633 18
all 19634
imp 19635 18
imp 19636 18
all 19637
imp 19638 18
imp 19639 18
all 19640
imp 19641 18
imp 19642 18
+ 893 264
+ 901 262
= 19644 19645
+ 905 273
+ 908 271
= 19647 19648
imp 19649 18
imp 19646 19650
imp 19651 18
imp 19652 18
all 19653
imp 19654 18
imp 19655 18
all 19656
imp 19657 18
imp 19658 18
all 19659
imp 19660 18
imp 19661 18
all 19662
imp 19663 18
* 166 1617
+ 19665 18922
+ 19666 17847
+ 19667 1707
+ 19668 13
* 1 1617
+ 19670 18916
+ 19671 17837
+ 19672 1723
+ 19673 14
= 19669 19674
* 9 1617
+ 19676 18937
+ 17815 19677
+ 19678 17847
+ 19679 1742
+ 19680 13
* 0 1617
+ 19682 18930
+ 17824 19683
+ 19684 17837
+ 19685 1760
+ 19686 13
= 19681 19687
imp 19688 18
imp 19675 19689
imp 19690 18
imp 19691 18
all 19692
imp 19693 18
imp 19694 18
all 19695
imp 19696 18
imp 19697 18
all 19698
imp 19699 18
imp 19700 18
all 19701
imp 19702 18
imp 19703 18
all 19704
imp 19705 18
imp 19706 18
all 19707
imp 19708 18
imp 19709 18
all 19710
imp 19711 18
imp 19712 18
all 19713
imp 19714 18
+ 3279 3350
+ 19716 6
+ 3274 3342
+ 19718 5
= 19717 19719
+ 2336 18979
+ 491 19721
+ 19722 3350
+ 19723 15
* 273 262
+ 19725 2320
+ 501 19726
+ 19727 3342
+ 19728 30
= 19724 19729
imp 19730 18
imp 19720 19731
imp 19732 18
+ 19192 1
+ 19198 166
= 19734 19735
+ 19207 0
+ 19215 9
= 19737 19738
imp 19739 18
imp 19736 19740
imp 19741 18
imp 19742 18
imp 19733 19743
imp 19744 18
imp 19745 18
all 19746
imp 19747 18
imp 19748 18
all 19749
imp 19750 18
imp 19751 18
all 19752
imp 19753 18
imp 19754 18
all 19755
imp 19756 18
+ 972 166
+ 19758 1121
+ 975 1
+ 19760 1114
= 19759 19761
+ 232 9
+ 19763 1138
+ 234 0
+ 19765 1130
= 19764 19766
imp 19767 18
imp 19762 19768
imp 19769 18
imp 19770 18
imp 19757 19771
imp 19772 18
imp 19773 18
imp 1968 19774
imp 19775 18
imp 19776 18
imp 8219 19777
imp 19778 18
imp 19779 18
imp 1108 19780
imp 19781 18
imp 19782 18
imp 19715 19783
imp 19784 18
imp 19785 18
imp 19664 19786
imp 19787 18
imp 19788 18
imp 1664 19789
imp 19790 18
imp 19791 18
imp 19643 19792
imp 19793 18
imp 19794 18
imp 19621 19795
imp 19796 18
imp 19797 18
all 19798
imp 19799 18
imp 19800 18
all 19801
imp 19802 18
imp 19803 18
all 19804
imp 19805 18
imp 19806 18
all 19807
imp 19808 18
imp 19809 18
all 19810
imp 19811 18
imp 19812 18
all 19813
imp 19814 18
imp 19815 18
all 19816
imp 19817 18
imp 19818 18
all 19819
imp 19820 18
imp 19821 18
all 19822
imp 19823 18
imp 19824 18
all 19825
imp 19826 18
imp 19827 18
all 19828
imp 19829 18
imp 19830 18
all 19831
imp 19832 18
imp 19833 18
all 19834
imp 19835 18
imp 19836 18
all 19837
imp 19838 18
imp 19839 18
all 19840
imp 19841 18
imp 19842 18
all 19843
imp 19844 18
imp 19617 19845
imp 19482 19846
imp 19473 19847
imp 19420 19848
imp 19364 19849
imp 19343 19850
imp 19312 19851
imp 19277 19852
imp 19245 19853
imp 19188 19854
imp 19166 19855
imp 19144 19856
imp 19123 19857
all 19858
+ 893 110
+ 901 108
= 19860 19861
+ 905 113
+ 908 114
= 19863 19864
imp 19865 18
imp 19862 19866
imp 19867 18
imp 19868 18
all 19869
imp 19870 18
imp 19871 18
all 19872
imp 19873 18
imp 19874 18
all 19875
imp 19876 18
imp 19877 18
all 19878
imp 19879 18
+ 893 276
+ 901 273
= 19881 19882
+ 905 373
+ 908 278
= 19884 19885
imp 19886 18
imp 19883 19887
imp 19888 18
imp 19889 18
all 19890
imp 19891 18
imp 19892 18
all 19893
imp 19894 18
imp 19895 18
all 19896
imp 19897 18
imp 19898 18
all 19899
imp 19900 18
imp 19901 18
* 166 234
+ 19903 19195
+ 19904 18439
+ 19905 2359
+ 19906 13
* 1 234
+ 19908 19189
+ 19909 18430
+ 19910 2367
+ 19911 14
= 19907 19912
* 9 234
+ 19914 19210
+ 18414 19915
+ 19916 18439
+ 19917 2377
+ 19918 13
* 0 234
+ 19920 19202
+ 18421 19921
+ 19922 18430
+ 19923 2386
+ 19924 13
= 19919 19925
imp 19926 18
imp 19913 19927
imp 19928 18
imp 19929 18
all 19930
imp 19931 18
imp 19932 18
all 19933
imp 19934 18
imp 19935 18
all 19936
imp 19937 18
imp 19938 18
all 19939
imp 19940 18
imp 19941 18
all 19942
imp 19943 18
imp 19944 18
all 19945
imp 19946 18
imp 19947 18
all 19948
imp 19949 18
imp 19950 18
all 19951
imp 19952 18
+ 10510 10203
+ 19954 18489
+ 19955 13
+ 10198 10515
+ 19957 18483
+ 19958 14
= 19956 19959
+ 10520 19257
+ 19961 18474
+ 19962 18489
+ 19963 13
* 234 15
+ 10208 19965
+ 19966 18478
+ 19967 18483
+ 19968 13
= 19964 19969
imp 19970 18
imp 19960 19971
imp 19972 18
imp 19973 18
all 19974
imp 19975 18
imp 19976 18
all 19977
imp 19978 18
imp 19979 18
all 19980
imp 19981 18
imp 19982 18
all 19983
imp 19984 18
* 259 5
+ 19986 19282
+ 19987 18528
+ 19988 13
* 259 6
+ 19278 19990
+ 19991 18522
+ 19992 14
= 19989 19993
* 259 30
+ 19995 19292
+ 19996 18511
+ 19997 18528
+ 19998 13
* 259 15
+ 19287 20000
+ 20001 18516
+ 20002 18522
+ 20003 13
= 19999 20004
imp 20005 18
imp 19994 20006
imp 20007 18
imp 20008 18
all 20009
imp 20010 18
imp 20011 18
all 20012
imp 20013 18
imp 20014 18
all 20015
imp 20016 18
imp 20017 18
all 20018
imp 20019 18
+ 1058 696
+ 20021 1157
+ 20022 13
+ 686 1067
+ 20024 1162
+ 20025 14
= 20023 20026
+ 1075 670
+ 20028 1167
+ 20029 1157
+ 20030 13
+ 677 1085
+ 20032 1172
+ 20033 1162
+ 20034 13
= 20031 20035
imp 20036 18
imp 20027 20037
imp 20038 18
imp 20039 18
all 20040
imp 20041 18
imp 20042 18
all 20043
imp 20044 18
imp 20045 18
all 20046
imp 20047 18
imp 20048 18
all 20049
imp 20050 18
+ 2014 972
= 20052 10483
+ 2032 232
+ 2041 975
= 20054 20055
imp 20056 18
imp 20053 20057
imp 20058 18
imp 20059 18
imp 2007 20060
imp 20061 18
imp 20062 18
all 20063
imp 20064 18
imp 20065 18
all 20066
imp 20067 18
imp 20068 18
all 20069
imp 20070 18
imp 20071 18
all 20072
imp 20073 18
+ 1379 495
+ 1387 475
= 20075 20076
+ 1397 257
+ 1406 485
= 20078 20079
imp 20080 18
imp 20077 20081
imp 20082 18
imp 20083 18
imp 1372 20084
imp 20085 18
imp 20086 18
all 20087
imp 20088 18
imp 20089 18
all 20090
imp 20091 18
imp 20092 18
all 20093
imp 20094 18
imp 20095 18
all 20096
imp 20097 18
+ 18974 18662
+ 20099 6
+ 18971 18657
+ 20101 5
= 20100 20102
+ 3358 19426
+ 3361 19428
+ 20104 20105
+ 20106 18662
+ 20107 15
* 273 373
+ 3344 20109
* 373 273
+ 20111 3343
+ 20110 20112
+ 20113 18657
+ 20114 30
= 20108 20115
imp 20116 18
imp 20103 20117
imp 20118 18
+ 1707 394
+ 1723 364
= 20120 20121
+ 1742 507
+ 1760 384
= 20123 20124
imp 20125 18
imp 20122 20126
imp 20127 18
imp 20128 18
imp 20119 20129
imp 20130 18
imp 20131 18
all 20132
imp 20133 18
imp 20134 18
all 20135
imp 20136 18
imp 20137 18
all 20138
imp 20139 18
imp 20140 18
all 20141
imp 20142 18
+ 8871 1
+ 8875 166
= 20144 20145
+ 8879 0
+ 8882 9
= 20147 20148
imp 20149 18
imp 20146 20150
imp 20151 18
+ 1502 1495
+ 20153 18732
* 20154 259
+ 20153 18737
* 20156 262
+ 20155 20157
+ 1502 19493
+ 18723 20159
+ 20160 18737
* 20161 264
* 14 273
+ 20163 1495
+ 18723 20164
+ 20165 18732
* 20166 271
+ 20162 20167
+ 20158 20168
* 13 108
+ 20170 888
+ 20171 900
* 20172 509
* 14 108
+ 20174 896
+ 20175 892
* 20176 512
+ 20173 20177
+ 900 20175
+ 20179 892
* 20180 514
+ 892 20171
+ 20182 900
* 20183 246
+ 20181 20184
+ 20178 20185
+ 20169 20186
* 32 234
+ 20188 1436
+ 20189 18780
* 287 20190
+ 1427 19518
+ 20192 18775
* 290 20193
+ 20191 20194
* 35 234
+ 20196 1436
+ 18764 20197
+ 20198 18780
* 466 20199
+ 1427 19526
+ 18768 20201
+ 20202 18775
* 292 20203
+ 20200 20204
+ 20195 20205
+ 20187 20206
* 20156 259
* 20154 262
+ 20208 20209
* 20166 264
* 20161 271
+ 20211 20212
+ 20210 20213
* 20176 509
* 20172 512
+ 20215 20216
* 20183 514
* 20180 246
+ 20218 20219
+ 20217 20220
+ 20214 20221
* 290 20190
* 287 20193
+ 20223 20224
* 292 20199
* 466 20203
+ 20226 20227
+ 20225 20228
+ 20222 20229
= 20207 20230
* 20154 264
* 20156 271
+ 20232 20233
* 20166 259
* 20161 262
+ 20235 20236
+ 20234 20237
+ 20238 20168
* 20172 514
* 20176 246
+ 20240 20241
* 20183 509
* 20180 512
+ 20243 20244
+ 20242 20245
+ 20246 20185
+ 20239 20247
* 287 20199
* 290 20203
+ 20249 20250
* 292 20190
* 466 20193
+ 20252 20253
+ 20251 20254
+ 20255 20205
+ 20248 20256
* 20156 264
* 20154 271
+ 20258 20259
* 20161 259
* 20166 262
+ 20261 20262
+ 20260 20263
+ 20264 20213
* 20176 514
* 20172 246
+ 20266 20267
* 20180 509
* 20183 512
+ 20269 20270
+ 20268 20271
+ 20272 20220
+ 20265 20273
* 290 20199
* 287 20203
+ 20275 20276
* 466 20190
* 292 20193
+ 20278 20279
+ 20277 20280
+ 20281 20228
+ 20274 20282
= 20257 20283
imp 20284 18
imp 20231 20285
imp 20286 18
= 274 277
imp 18867 18
imp 20288 20289
imp 20290 18
imp 20291 18
+ 893 2482
+ 901 2462
= 20293 20294
+ 905 2561
+ 908 2475
= 20296 20297
imp 20298 18
imp 20295 20299
imp 20300 18
imp 20301 18
all 20302
imp 20303 18
imp 20304 18
all 20305
imp 20306 18
imp 20307 18
all 20308
imp 20309 18
imp 20310 18
all 20311
imp 20312 18
imp 20313 18
* 166 1619
+ 20315 19670
+ 20316 18938
+ 20317 1707
+ 20318 13
* 1 1619
+ 20320 19665
+ 20321 18931
+ 20322 1723
+ 20323 14
= 20319 20324
* 9 1619
+ 20326 19682
+ 18917 20327
+ 20328 18938
+ 20329 1742
+ 20330 13
* 0 1619
+ 20332 19676
+ 18923 20333
+ 20334 18931
+ 20335 1760
+ 20336 13
= 20331 20337
imp 20338 18
imp 20325 20339
imp 20340 18
imp 20341 18
all 20342
imp 20343 18
imp 20344 18
all 20345
imp 20346 18
imp 20347 18
all 20348
imp 20349 18
imp 20350 18
all 20351
imp 20352 18
imp 20353 18
all 20354
imp 20355 18
imp 20356 18
all 20357
imp 20358 18
imp 20359 18
all 20360
imp 20361 18
imp 20362 18
all 20363
imp 20364 18
+ 2359 1
+ 2367 166
= 20366 20367
+ 2377 0
+ 2386 9
= 20369 20370
imp 20371 18
imp 20368 20372
imp 20373 18
imp 20374 18
imp 2352 20375
imp 20376 18
imp 20377 18
all 20378
imp 20379 18
imp 20380 18
all 20381
imp 20382 18
imp 20383 18
all 20384
imp 20385 18
imp 20386 18
all 20387
imp 20388 18
+ 970 166
+ 20390 1121
+ 972 1
+ 20392 1114
= 20391 20393
+ 975 9
+ 20395 1138
+ 232 0
+ 20397 1130
= 20396 20398
imp 20399 18
imp 20394 20400
imp 20401 18
imp 20402 18
imp 20389 20403
imp 20404 18
imp 20405 18
imp 1968 20406
imp 20407 18
imp 20408 18
imp 8619 20409
imp 20410 18
imp 20411 18
imp 1108 20412
imp 20413 18
imp 20414 18
imp 20365 20415
imp 20416 18
imp 20417 18
imp 2600 20418
imp 20419 18
imp 20420 18
imp 1664 20421
imp 20422 18
imp 20423 18
imp 20314 20424
imp 20425 18
imp 20426 18
imp 20292 20427
imp 20428 18
imp 20429 18
all 20430
imp 20431 18
imp 20432 18
all 20433
imp 20434 18
imp 20435 18
all 20436
imp 20437 18
imp 20438 18
all 20439
imp 20440 18
imp 20441 18
all 20442
imp 20443 18
imp 20444 18
all 20445
imp 20446 18
imp 20447 18
all 20448
imp 20449 18
imp 20450 18
all 20451
imp 20452 18
imp 20453 18
all 20454
imp 20455 18
imp 20456 18
all 20457
imp 20458 18
imp 20459 18
all 20460
imp 20461 18
imp 20462 18
all 20463
imp 20464 18
imp 20465 18
all 20466
imp 20467 18
imp 20468 18
all 20469
imp 20470 18
imp 20471 18
all 20472
imp 20473 18
imp 20474 18
all 20475
imp 20476 18
imp 20287 20477
imp 20152 20478
imp 20143 20479
imp 20098 20480
imp 20074 20481
imp 20051 20482
imp 20020 20483
imp 19985 20484
imp 19953 20485
imp 19902 20486
imp 969 20487
imp 19880 20488
imp 214 20489
all 20490
all 20491
+ 113 13
= 20493 206
imp 19119 18
imp 20494 20495
imp 20496 18
imp 20497 18
+ 893 108
+ 901 246
= 20499 20500
+ 905 114
+ 908 110
= 20502 20503
imp 20504 18
imp 20501 20505
imp 20506 18
imp 20507 18
all 20508
imp 20509 18
imp 20510 18
all 20511
imp 20512 18
imp 20513 18
all 20514
imp 20515 18
imp 20516 18
all 20517
imp 20518 18
+ 893 287
+ 901 285
= 20520 20521
+ 905 292
+ 908 290
= 20523 20524
imp 20525 18
imp 20522 20526
imp 20527 18
imp 20528 18
all 20529
imp 20530 18
imp 20531 18
all 20532
imp 20533 18
imp 20534 18
all 20535
imp 20536 18
imp 20537 18
all 20538
imp 20539 18
imp 20540 18
imp 3077 18
+ 1016 19908
+ 20543 19211
+ 20544 3302
+ 20545 13
+ 1001 19903
+ 20547 19203
+ 20548 3307
+ 20549 14
= 20546 20550
+ 977 19920
+ 19190 20552
+ 20553 19211
+ 20554 3314
+ 20555 13
+ 990 19914
+ 19196 20557
+ 20558 19203
+ 20559 3320
+ 20560 13
= 20556 20561
imp 20562 18
imp 20551 20563
imp 20564 18
imp 20565 18
all 20566
imp 20567 18
imp 20568 18
all 20569
imp 20570 18
imp 20571 18
all 20572
imp 20573 18
imp 20574 18
all 20575
imp 20576 18
imp 20577 18
all 20578
imp 20579 18
imp 20580 18
all 20581
imp 20582 18
imp 20583 18
all 20584
imp 20585 18
imp 20586 18
all 20587
imp 20588 18
* 232 5
+ 20590 10515
+ 20591 19258
+ 20592 13
* 232 6
+ 10510 20594
+ 20595 19253
+ 20596 14
= 20593 20597
* 232 30
+ 20599 19965
+ 20600 19246
+ 20601 19258
+ 20602 13
* 232 15
+ 10520 20604
+ 20605 19249
+ 20606 19253
+ 20607 13
= 20603 20608
imp 20609 18
imp 20598 20610
imp 20611 18
imp 20612 18
all 20613
imp 20614 18
imp 20615 18
all 20616
imp 20617 18
imp 20618 18
all 20619
imp 20620 18
imp 20621 18
all 20622
imp 20623 18
+ 2257 19990
+ 20625 19293
+ 20626 13
+ 19986 2249
+ 20628 19288
+ 20629 14
= 20627 20630
+ 2231 20000
+ 20632 19279
+ 20633 19293
+ 20634 13
+ 19995 2240
+ 20636 19283
+ 20637 19288
+ 20638 13
= 20635 20639
imp 20640 18
imp 20631 20641
imp 20642 18
imp 20643 18
all 20644
imp 20645 18
imp 20646 18
all 20647
imp 20648 18
imp 20649 18
all 20650
imp 20651 18
imp 20652 18
all 20653
imp 20654 18
+ 1287 1334
+ 20656 19368
+ 20657 6
* 287 285
* 285 287
+ 20659 20660
+ 20661 19365
+ 20662 5
= 20658 20663
* 285 290
+ 20665 1351
* 290 285
+ 20667 1354
+ 20666 20668
+ 20669 19368
+ 20670 15
* 285 292
+ 1343 20672
* 292 285
+ 20674 1342
+ 20673 20675
+ 20676 19365
+ 20677 30
= 20671 20678
imp 20679 18
imp 20664 20680
imp 20681 18
+ 1023 1381
+ 20683 19398
+ 20684 475
+ 1008 1373
+ 20686 19394
+ 20687 466
= 20685 20688
+ 981 1402
+ 19387 20690
+ 20691 19398
+ 20692 485
+ 994 1393
+ 19390 20694
+ 20695 19394
+ 20696 495
= 20693 20697
imp 20698 18
imp 20689 20699
imp 20700 18
imp 20701 18
imp 20682 20702
imp 20703 18
imp 20704 18
all 20705
imp 20706 18
imp 20707 18
all 20708
imp 20709 18
imp 20710 18
all 20711
imp 20712 18
imp 20713 18
all 20714
imp 20715 18
+ 3381 364
+ 3385 373
= 20717 20718
+ 3391 384
+ 3396 394
= 20720 20721
imp 20722 18
imp 20719 20723
imp 20724 18
imp 20725 18
imp 3378 20726
imp 20727 18
imp 20728 18
all 20729
imp 20730 18
imp 20731 18
all 20732
imp 20733 18
imp 20734 18
all 20735
imp 20736 18
imp 20737 18
all 20738
imp 20739 18
+ 9223 166
+ 9227 113
= 20741 20742
+ 9231 9
+ 9234 1
= 20744 20745
imp 20746 18
imp 20743 20747
imp 20748 18
* 13 271
+ 20750 1502
+ 20751 19489
* 20752 257
+ 20751 19494
* 20754 259
+ 20753 20755
+ 20750 20163
+ 19483 20757
+ 20758 19494
* 20759 262
* 14 271
+ 20761 1502
+ 19483 20762
+ 20763 19489
* 20764 264
+ 20760 20765
+ 20756 20766
* 1480 507
+ 20768 1535
+ 1564 1538
+ 20769 20770
+ 20767 20771
* 32 232
+ 20773 1427
+ 20774 19531
* 285 20775
+ 7586 20188
+ 20777 19527
* 287 20778
+ 20776 20779
* 35 232
+ 20781 1427
+ 19519 20782
+ 20783 19531
* 292 20784
+ 7586 20196
+ 19522 20786
+ 20787 19527
* 290 20788
+ 20785 20789
+ 20780 20790
+ 20772 20791
* 20754 257
* 20752 259
+ 20793 20794
* 20764 262
* 20759 264
+ 20796 20797
+ 20795 20798
* 1482 507
+ 20800 1481
+ 1590 1487
+ 20801 20802
+ 20799 20803
* 287 20775
* 285 20778
+ 20805 20806
* 290 20784
* 292 20788
+ 20808 20809
+ 20807 20810
+ 20804 20811
= 20792 20812
* 20752 262
* 20754 264
+ 20814 20815
* 20764 257
* 20759 259
+ 20817 20818
+ 20816 20819
+ 20820 20766
+ 1536 1586
* 1489 507
+ 20823 1589
+ 20822 20824
+ 20825 20770
+ 20821 20826
* 285 20784
* 287 20788
+ 20828 20829
* 290 20775
* 292 20778
+ 20831 20832
+ 20830 20833
+ 20834 20790
+ 20827 20835
* 20754 262
* 20752 264
+ 20837 20838
* 20759 257
* 20764 259
+ 20840 20841
+ 20839 20842
+ 20843 20798
+ 1483 1560
* 1486 507
+ 20846 1563
+ 20845 20847
+ 20848 20802
+ 20844 20849
* 287 20784
* 285 20788
+ 20851 20852
* 292 20775
* 290 20778
+ 20854 20855
+ 20853 20856
+ 20857 20810
+ 20850 20858
= 20836 20859
imp 20860 18
imp 20813 20861
imp 20862 18
+ 1746 20320
+ 20864 19683
+ 20865 1707
+ 20866 13
+ 1728 20315
+ 20868 19677
+ 20869 1723
+ 20870 14
= 20867 20871
+ 1698 20332
+ 19666 20873
+ 20874 19683
+ 20875 1742
+ 20876 13
+ 1714 20326
+ 19671 20878
+ 20879 19677
+ 20880 1760
+ 20881 13
= 20877 20882
imp 20883 18
imp 20872 20884
imp 20885 18
imp 20886 18
all 20887
imp 20888 18
imp 20889 18
all 20890
imp 20891 18
imp 20892 18
all 20893
imp 20894 18
imp 20895 18
all 20896
imp 20897 18
imp 20898 18
all 20899
imp 20900 18
imp 20901 18
all 20902
imp 20903 18
imp 20904 18
all 20905
imp 20906 18
imp 20907 18
all 20908
imp 20909 18
+ 3302 1
+ 3307 166
= 20911 20912
+ 3314 0
+ 3320 9
= 20914 20915
imp 20916 18
imp 20913 20917
imp 20918 18
imp 20919 18
imp 3298 20920
imp 20921 18
imp 20922 18
all 20923
imp 20924 18
imp 20925 18
all 20926
imp 20927 18
imp 20928 18
all 20929
imp 20930 18
imp 20931 18
all 20932
imp 20933 18
+ 1670 166
+ 20935 1121
+ 970 1
+ 20937 1114
= 20936 20938
+ 972 9
+ 20940 1138
+ 975 0
+ 20942 1130
= 20941 20943
imp 20944 18
imp 20939 20945
imp 20946 18
imp 20947 18
imp 20934 20948
imp 20949 18
imp 20950 18
imp 1968 20951
imp 20952 18
imp 20953 18
imp 9005 20954
imp 20955 18
imp 20956 18
imp 1108 20957
imp 20958 18
imp 20959 18
imp 20910 20960
imp 20961 18
imp 20962 18
imp 3055 20963
imp 20964 18
imp 20965 18
imp 1664 20966
imp 20967 18
imp 20968 18
imp 7309 20969
imp 20970 18
imp 20971 18
imp 284 20972
imp 20973 18
imp 20974 18
all 20975
imp 20976 18
imp 20977 18
all 20978
imp 20979 18
imp 20980 18
all 20981
imp 20982 18
imp 20983 18
all 20984
imp 20985 18
imp 20986 18
all 20987
imp 20988 18
imp 20989 18
all 20990
imp 20991 18
imp 20992 18
all 20993
imp 20994 18
imp 20995 18
all 20996
imp 20997 18
imp 20998 18
all 20999
imp 21000 18
imp 21001 18
all 21002
imp 21003 18
imp 21004 18
all 21005
imp 21006 18
imp 21007 18
all 21008
imp 21009 18
imp 21010 18
all 21011
imp 21012 18
imp 21013 18
all 21014
imp 21015 18
imp 21016 18
all 21017
imp 21018 18
imp 21019 18
all 21020
imp 21021 18
imp 20863 21022
imp 20749 21023
imp 20740 21024
imp 20716 21025
imp 7166 21026
imp 1191 21027
imp 20655 21028
imp 20624 21029
imp 20589 21030
imp 20542 21031
imp 20541 21032
imp 20519 21033
imp 20498 21034
all 21035
all 21036
all 21037
= 251 20493
imp 208 18
imp 21039 21040
imp 21041 18
imp 21042 18
+ 893 246
+ 901 514
= 21044 21045
+ 905 110
+ 908 108
= 21047 21048
imp 21049 18
imp 21046 21050
imp 21051 18
imp 21052 18
all 21053
imp 21054 18
imp 21055 18
all 21056
imp 21057 18
imp 21058 18
all 21059
imp 21060 18
imp 21061 18
all 21062
imp 21063 18
+ 893 285
+ 901 239
= 21065 21066
+ 905 290
+ 908 287
= 21068 21069
imp 21070 18
imp 21067 21071
imp 21072 18
imp 21073 18
all 21074
imp 21075 18
imp 21076 18
all 21077
imp 21078 18
imp 21079 18
all 21080
imp 21081 18
imp 21082 18
all 21083
imp 21084 18
imp 21085 18
imp 18915 18
+ 1002 19921
+ 3135 3304
+ 21089 2384
+ 21088 21090
+ 21091 13
+ 1017 19915
+ 3118 3299
+ 21094 2375
+ 21093 21095
+ 21096 14
= 21092 21097
+ 19904 991
+ 21099 19921
+ 3088 3317
+ 2355 21101
+ 21102 2384
+ 21100 21103
+ 21104 13
+ 19909 978
+ 21106 19915
+ 3103 3311
+ 2363 21108
+ 21109 2375
+ 21107 21110
+ 21111 13
= 21105 21112
imp 21113 18
imp 21098 21114
imp 21115 18
imp 21116 18
all 21117
imp 21118 18
imp 21119 18
all 21120
imp 21121 18
imp 21122 18
all 21123
imp 21124 18
imp 21125 18
all 21126
imp 21127 18
imp 21128 18
all 21129
imp 21130 18
imp 21131 18
all 21132
imp 21133 18
imp 21134 18
all 21135
imp 21136 18
imp 21137 18
all 21138
imp 21139 18
* 975 5
+ 21141 20594
+ 21142 19966
+ 21143 13
* 975 6
+ 20590 21145
+ 21146 19961
+ 21147 14
= 21144 21148
* 975 30
+ 21150 20604
+ 21151 19954
+ 21152 19966
+ 21153 13
* 975 15
+ 20599 21155
+ 21156 19957
+ 21157 19961
+ 21158 13
= 21154 21159
imp 21160 18
imp 21149 21161
imp 21162 18
imp 21163 18
all 21164
imp 21165 18
imp 21166 18
all 21167
imp 21168 18
imp 21169 18
all 21170
imp 21171 18
imp 21172 18
all 21173
imp 21174 18
+ 683 20000
+ 2250 21176
+ 21177 13
+ 19995 693
+ 2259 21179
+ 21180 14
= 21178 21181
+ 19986 675
+ 2241 21183
+ 21184 21176
+ 21185 13
+ 666 19990
+ 2233 21187
+ 21188 21179
+ 21189 13
= 21186 21190
imp 21191 18
imp 21182 21192
imp 21193 18
imp 21194 18
all 21195
imp 21196 18
imp 21197 18
all 21198
imp 21199 18
imp 21200 18
all 21201
imp 21202 18
imp 21203 18
all 21204
imp 21205 18
+ 1288 1344
+ 21207 6
+ 1283 1336
+ 21209 5
= 21208 21210
* 239 287
+ 21212 20665
* 287 239
+ 21214 20667
+ 21213 21215
+ 21216 1344
+ 21217 15
* 239 290
+ 20660 21219
* 290 239
+ 21221 20659
+ 21220 21222
+ 21223 1336
+ 21224 30
= 21218 21225
imp 21226 18
imp 21211 21227
imp 21228 18
+ 1009 1404
+ 21230 466
+ 1024 1395
+ 21232 292
= 21231 21233
+ 1375 995
+ 21235 1404
+ 21236 495
+ 1383 982
+ 21238 1395
+ 21239 475
= 21237 21240
imp 21241 18
imp 21234 21242
imp 21243 18
imp 21244 18
imp 21229 21245
imp 21246 18
imp 21247 18
all 21248
imp 21249 18
imp 21250 18
all 21251
imp 21252 18
imp 21253 18
all 21254
imp 21255 18
imp 21256 18
all 21257
imp 21258 18
+ 18417 373
+ 18424 278
= 21260 21261
+ 18434 394
+ 18443 364
= 21263 21264
imp 21265 18
imp 21262 21266
imp 21267 18
imp 21268 18
imp 18993 21269
imp 21270 18
imp 21271 18
all 21272
imp 21273 18
imp 21274 18
all 21275
imp 21276 18
imp 21277 18
all 21278
imp 21279 18
imp 21280 18
all 21281
imp 21282 18
+ 9573 113
+ 9576 114
= 21284 21285
+ 9580 1
+ 9583 166
= 21287 21288
imp 21289 18
imp 21286 21290
imp 21291 18
* 13 264
+ 21293 20750
+ 1502 1457
+ 21294 21295
* 21296 485
+ 20163 1462
+ 21294 21298
* 21299 257
+ 21297 21300
+ 1502 1462
+ 21293 20761
+ 21302 21303
+ 21304 21298
* 21305 259
* 14 264
+ 21307 20750
+ 21302 21308
+ 21309 21295
* 21310 262
+ 21306 21311
+ 21301 21312
* 1480 384
+ 21314 20800
+ 21315 1591
+ 21313 21316
+ 7075 7586
+ 21318 20201
* 239 21319
+ 7070 20773
+ 21321 20197
* 285 21322
+ 21320 21323
* 35 975
+ 21325 7586
+ 20189 21326
+ 21327 20201
* 290 21328
+ 7070 20781
+ 20192 21330
+ 21331 20197
* 287 21332
+ 21329 21333
+ 21324 21334
+ 21317 21335
* 21299 485
* 21296 257
+ 21337 21338
* 21310 259
* 21305 262
+ 21340 21341
+ 21339 21342
* 1482 384
+ 21344 20768
+ 21345 1565
+ 21343 21346
* 285 21319
* 239 21322
+ 21348 21349
* 287 21328
* 290 21332
+ 21351 21352
+ 21350 21353
+ 21347 21354
= 21336 21355
* 21296 259
* 21299 262
+ 21357 21358
* 21310 485
* 21305 257
+ 21360 21361
+ 21359 21362
+ 21363 21312
* 1489 384
+ 21365 20846
+ 1484 21366
+ 21367 1591
+ 21364 21368
* 239 21328
* 285 21332
+ 21370 21371
* 287 21319
* 290 21322
+ 21373 21374
+ 21372 21375
+ 21376 21334
+ 21369 21377
* 21299 259
* 21296 262
+ 21379 21380
* 21305 485
* 21310 257
+ 21382 21383
+ 21381 21384
+ 21385 21342
* 1486 384
+ 21387 20823
+ 1537 21388
+ 21389 1565
+ 21386 21390
* 285 21328
* 239 21332
+ 21392 21393
* 290 21319
* 287 21322
+ 21395 21396
+ 21394 21397
+ 21398 21353
+ 21391 21399
= 21378 21400
imp 21401 18
imp 21356 21402
imp 21403 18
imp 20288 18
imp 882 21405
imp 21406 18
imp 21407 18
+ 893 1622
+ 901 1624
= 21409 21410
+ 905 2482
+ 908 2462
= 21412 21413
imp 21414 18
imp 21411 21415
imp 21416 18
imp 21417 18
all 21418
imp 21419 18
imp 21420 18
all 21421
imp 21422 18
imp 21423 18
all 21424
imp 21425 18
imp 21426 18
all 21427
imp 21428 18
imp 21429 18
+ 893 257
+ 901 485
= 21431 21432
+ 905 262
+ 908 259
= 21434 21435
imp 21436 18
imp 21433 21437
imp 21438 18
imp 21439 18
all 21440
imp 21441 18
imp 21442 18
all 21443
imp 21444 18
imp 21445 18
all 21446
imp 21447 18
imp 21448 18
all 21449
imp 21450 18
+ 1729 20333
+ 21452 1707
+ 21453 13
+ 1747 20327
+ 21455 1723
+ 21456 14
= 21454 21457
+ 20316 1715
+ 21459 20333
+ 21460 1742
+ 21461 13
+ 20321 1699
+ 21463 20327
+ 21464 1760
+ 21465 13
= 21462 21466
imp 21467 18
imp 21458 21468
imp 21469 18
imp 21470 18
all 21471
imp 21472 18
imp 21473 18
all 21474
imp 21475 18
imp 21476 18
all 21477
imp 21478 18
imp 21479 18
all 21480
imp 21481 18
imp 21482 18
all 21483
imp 21484 18
imp 21485 18
all 21486
imp 21487 18
imp 21488 18
all 21489
imp 21490 18
imp 21491 18
all 21492
imp 21493 18
+ 3221 3272
+ 21495 2326
+ 21496 6
* 257 485
+ 21498 8039
+ 21499 2319
+ 21500 5
= 21497 21501
* 259 485
+ 21503 3284
+ 2300 21504
+ 21505 2326
+ 21506 15
* 262 485
+ 21508 3277
+ 2309 21509
+ 21510 2319
+ 21511 30
= 21507 21512
imp 21513 18
imp 21502 21514
imp 21515 18
+ 21090 1
+ 21095 166
= 21517 21518
+ 21103 0
+ 21110 9
= 21520 21521
imp 21522 18
imp 21519 21523
imp 21524 18
imp 21525 18
imp 21516 21526
imp 21527 18
imp 21528 18
all 21529
imp 21530 18
imp 21531 18
all 21532
imp 21533 18
imp 21534 18
all 21535
imp 21536 18
imp 21537 18
all 21538
imp 21539 18
+ 1672 166
+ 21541 1121
+ 1670 1
+ 21543 1114
= 21542 21544
+ 970 9
+ 21546 1138
+ 972 0
+ 21548 1130
= 21547 21549
imp 21550 18
imp 21545 21551
imp 21552 18
imp 21553 18
imp 21540 21554
imp 21555 18
imp 21556 18
imp 1968 21557
imp 21558 18
imp 21559 18
imp 9352 21560
imp 21561 18
imp 21562 18
imp 1108 21563
imp 21564 18
imp 21565 18
imp 21494 21566
imp 21567 18
imp 21568 18
imp 21451 21569
imp 21570 18
imp 21571 18
imp 1664 21572
imp 21573 18
imp 21574 18
imp 21430 21575
imp 21576 18
imp 21577 18
imp 21408 21578
imp 21579 18
imp 21580 18
all 21581
imp 21582 18
imp 21583 18
all 21584
imp 21585 18
imp 21586 18
all 21587
imp 21588 18
imp 21589 18
all 21590
imp 21591 18
imp 21592 18
all 21593
imp 21594 18
imp 21595 18
all 21596
imp 21597 18
imp 21598 18
all 21599
imp 21600 18
imp 21601 18
all 21602
imp 21603 18
imp 21604 18
all 21605
imp 21606 18
imp 21607 18
all 21608
imp 21609 18
imp 21610 18
all 21611
imp 21612 18
imp 21613 18
all 21614
imp 21615 18
imp 21616 18
all 21617
imp 21618 18
imp 21619 18
all 21620
imp 21621 18
imp 21622 18
all 21623
imp 21624 18
imp 21625 18
all 21626
imp 21627 18
imp 21404 21628
imp 21292 21629
imp 21283 21630
imp 21259 21631
imp 7834 21632
imp 1191 21633
imp 21206 21634
imp 21175 21635
imp 21140 21636
imp 21087 21637
imp 21086 21638
imp 21064 21639
imp 21043 21640
all 21641
all 21642
all 21643
all 21644
imp 20494 18
imp 252 21646
imp 21647 18
imp 21648 18
+ 893 514
+ 901 512
= 21650 21651
+ 905 108
+ 908 246
= 21653 21654
imp 21655 18
imp 21652 21656
imp 21657 18
imp 21658 18
all 21659
imp 21660 18
imp 21661 18
all 21662
imp 21663 18
imp 21664 18
all 21665
imp 21666 18
imp 21667 18
all 21668
imp 21669 18
+ 893 239
+ 901 237
= 21671 21672
+ 905 287
+ 908 285
= 21674 21675
imp 21676 18
imp 21673 21677
imp 21678 18
imp 21679 18
all 21680
imp 21681 18
imp 21682 18
all 21683
imp 21684 18
imp 21685 18
all 21686
imp 21687 18
imp 21688 18
all 21689
imp 21690 18
imp 21691 18
imp 19664 18
+ 987 1015
+ 21694 20557
+ 3119 3318
+ 21695 21696
+ 21697 13
+ 973 1000
+ 21699 20552
+ 3136 3312
+ 21700 21701
+ 21702 14
= 21698 21703
+ 1019 976
+ 20543 21705
+ 21706 20557
+ 3300 3104
+ 21708 3318
+ 21707 21709
+ 21710 13
+ 1004 989
+ 20547 21712
+ 21713 20552
+ 3305 3089
+ 21715 3312
+ 21714 21716
+ 21717 13
= 21711 21718
imp 21719 18
imp 21704 21720
imp 21721 18
imp 21722 18
all 21723
imp 21724 18
imp 21725 18
all 21726
imp 21727 18
imp 21728 18
all 21729
imp 21730 18
imp 21731 18
all 21732
imp 21733 18
imp 21734 18
all 21735
imp 21736 18
imp 21737 18
all 21738
imp 21739 18
imp 21740 18
all 21741
imp 21742 18
imp 21743 18
all 21744
imp 21745 18
* 972 5
+ 21747 21145
+ 21748 20605
+ 21749 13
* 972 6
+ 21141 21751
+ 21752 20600
+ 21753 14
= 21750 21754
* 972 30
+ 21756 21155
+ 21757 20591
+ 21758 20605
+ 21759 13
* 972 15
+ 21150 21761
+ 21762 20595
+ 21763 20600
+ 21764 13
= 21760 21765
imp 21766 18
imp 21755 21767
imp 21768 18
imp 21769 18
all 21770
imp 21771 18
imp 21772 18
all 21773
imp 21774 18
imp 21775 18
all 21776
imp 21777 18
imp 21778 18
all 21779
imp 21780 18
+ 7992 1113
+ 21782 13
+ 7998 1120
+ 21784 14
= 21783 21785
+ 7986 1128
+ 21787 1113
+ 21788 13
+ 7981 1136
+ 21790 1120
+ 21791 13
= 21789 21792
imp 21793 18
imp 21786 21794
imp 21795 18
imp 21796 18
all 21797
imp 21798 18
imp 21799 18
all 21800
imp 21801 18
imp 21802 18
all 21803
imp 21804 18
imp 21805 18
all 21806
imp 21807 18
+ 331 20661
+ 21809 6
+ 323 20656
+ 21811 5
= 21810 21812
+ 1292 21212
+ 1294 21214
+ 21814 21815
+ 21816 20661
+ 21817 15
* 237 287
+ 1282 21819
* 287 237
+ 21821 1281
+ 21820 21822
+ 21823 20656
+ 21824 30
= 21818 21825
imp 21826 18
imp 21813 21827
imp 21828 18
+ 378 20694
+ 21830 292
+ 388 20690
+ 21832 290
= 21831 21833
+ 20683 371
+ 21835 20694
+ 21836 475
+ 20686 362
+ 21838 20690
+ 21839 466
= 21837 21840
imp 21841 18
imp 21834 21842
imp 21843 18
imp 21844 18
imp 21829 21845
imp 21846 18
imp 21847 18
all 21848
imp 21849 18
imp 21850 18
all 21851
imp 21852 18
imp 21853 18
all 21854
imp 21855 18
imp 21856 18
all 21857
imp 21858 18
+ 19192 278
+ 19198 276
= 21860 21861
+ 19207 364
+ 19215 373
= 21863 21864
imp 21865 18
imp 21862 21866
imp 21867 18
imp 21868 18
imp 19733 21869
imp 21870 18
imp 21871 18
all 21872
imp 21873 18
imp 21874 18
all 21875
imp 21876 18
imp 21877 18
all 21878
imp 21879 18
imp 21880 18
all 21881
imp 21882 18
+ 9921 114
+ 9923 110
= 21884 21885
+ 9927 166
+ 9930 113
= 21887 21888
imp 21889 18
imp 21886 21890
imp 21891 18
* 13 262
+ 21893 21293
+ 21894 1458
* 21895 495
+ 21894 1463
* 21897 485
+ 21896 21898
+ 21893 21307
+ 1467 21900
+ 21901 1463
* 21902 257
* 14 262
+ 21904 21293
+ 1467 21905
+ 21906 1458
* 21907 259
+ 21903 21908
+ 21899 21909
* 1480 394
+ 21911 21344
+ 21912 20847
+ 21910 21913
+ 7071 20786
* 237 21915
+ 7076 20782
* 239 21917
+ 21916 21918
* 35 972
+ 21920 7070
+ 20774 21921
+ 21922 20786
* 287 21923
+ 7074 21325
+ 20777 21925
+ 21926 20782
* 285 21927
+ 21924 21928
+ 21919 21929
+ 21914 21930
* 21897 495
* 21895 485
+ 21932 21933
* 21907 257
* 21902 259
+ 21935 21936
+ 21934 21937
* 1482 394
+ 21939 21314
+ 21940 20824
+ 21938 21941
* 239 21915
* 237 21917
+ 21943 21944
* 285 21923
* 287 21927
+ 21946 21947
+ 21945 21948
+ 21942 21949
= 21931 21950
* 21895 257
* 21897 259
+ 21952 21953
* 21907 495
* 21902 485
+ 21955 21956
+ 21954 21957
+ 21958 21909
* 1489 394
+ 21960 21387
+ 20769 21961
+ 21962 20847
+ 21959 21963
* 237 21923
* 239 21927
+ 21965 21966
* 285 21915
* 287 21917
+ 21968 21969
+ 21967 21970
+ 21971 21929
+ 21964 21972
* 21897 257
* 21895 259
+ 21974 21975
* 21902 495
* 21907 485
+ 21977 21978
+ 21976 21979
+ 21980 21937
* 1486 394
+ 21982 21365
+ 20801 21983
+ 21984 20824
+ 21981 21985
* 239 21923
* 237 21927
+ 21987 21988
* 287 21915
* 285 21917
+ 21990 21991
+ 21989 21992
+ 21993 21948
+ 21986 21994
= 21973 21995
imp 21996 18
imp 21951 21997
imp 21998 18
imp 275 18
imp 266 22000
imp 22001 18
imp 22002 18
+ 893 1624
+ 901 1617
= 22004 22005
+ 905 2462
+ 908 1622
= 22007 22008
imp 22009 18
imp 22006 22010
imp 22011 18
imp 22012 18
all 22013
imp 22014 18
imp 22015 18
all 22016
imp 22017 18
imp 22018 18
all 22019
imp 22020 18
imp 22021 18
all 22022
imp 22023 18
imp 22024 18
+ 893 485
+ 901 495
= 22026 22027
+ 905 259
+ 908 257
= 22029 22030
imp 22031 18
imp 22028 22032
imp 22033 18
imp 22034 18
all 22035
imp 22036 18
imp 22037 18
all 22038
imp 22039 18
imp 22040 18
all 22041
imp 22042 18
imp 22043 18
all 22044
imp 22045 18
+ 7475 20878
+ 22047 1707
+ 22048 13
+ 7482 20873
+ 22050 1723
+ 22051 14
= 22049 22052
+ 20864 7470
+ 22054 20878
+ 22055 1742
+ 22056 13
+ 20868 7464
+ 22058 20873
+ 22059 1760
+ 22060 13
= 22057 22061
imp 22062 18
imp 22053 22063
imp 22064 18
imp 22065 18
all 22066
imp 22067 18
imp 22068 18
all 22069
imp 22070 18
imp 22071 18
all 22072
imp 22073 18
imp 22074 18
all 22075
imp 22076 18
imp 22077 18
all 22078
imp 22079 18
imp 22080 18
all 22081
imp 22082 18
imp 22083 18
all 22084
imp 22085 18
imp 22086 18
all 22087
imp 22088 18
+ 3222 3278
+ 22090 6
+ 3214 3273
+ 22092 5
= 22091 22093
* 257 495
+ 22095 21503
+ 8033 22096
+ 22097 3278
+ 22098 15
* 259 495
+ 22100 21498
+ 8040 22101
+ 22102 3273
+ 22103 30
= 22099 22104
imp 22105 18
imp 22094 22106
imp 22107 18
+ 21696 1
+ 21701 166
= 22109 22110
+ 21709 0
+ 21716 9
= 22112 22113
imp 22114 18
imp 22111 22115
imp 22116 18
imp 22117 18
imp 22108 22118
imp 22119 18
imp 22120 18
all 22121
imp 22122 18
imp 22123 18
all 22124
imp 22125 18
imp 22126 18
all 22127
imp 22128 18
imp 22129 18
all 22130
imp 22131 18
+ 1665 166
+ 22133 1121
+ 1672 1
+ 22135 1114
= 22134 22136
+ 1670 9
+ 22138 1138
+ 970 0
+ 22140 1130
= 22139 22141
imp 22142 18
imp 22137 22143
imp 22144 18
imp 22145 18
imp 22132 22146
imp 22147 18
imp 22148 18
imp 1968 22149
imp 22150 18
imp 22151 18
imp 9707 22152
imp 22153 18
imp 22154 18
imp 1108 22155
imp 22156 18
imp 22157 18
imp 22089 22158
imp 22159 18
imp 22160 18
imp 22046 22161
imp 22162 18
imp 22163 18
imp 1664 22164
imp 22165 18
imp 22166 18
imp 22025 22167
imp 22168 18
imp 22169 18
imp 22003 22170
imp 22171 18
imp 22172 18
all 22173
imp 22174 18
imp 22175 18
all 22176
imp 22177 18
imp 22178 18
all 22179
imp 22180 18
imp 22181 18
all 22182
imp 22183 18
imp 22184 18
all 22185
imp 22186 18
imp 22187 18
all 22188
imp 22189 18
imp 22190 18
all 22191
imp 22192 18
imp 22193 18
all 22194
imp 22195 18
imp 22196 18
all 22197
imp 22198 18
imp 22199 18
all 22200
imp 22201 18
imp 22202 18
all 22203
imp 22204 18
imp 22205 18
all 22206
imp 22207 18
imp 22208 18
all 22209
imp 22210 18
imp 22211 18
all 22212
imp 22213 18
imp 22214 18
all 22215
imp 22216 18
imp 22217 18
all 22218
imp 22219 18
imp 21999 22220
imp 21892 22221
imp 21883 22222
imp 21859 22223
imp 8219 22224
imp 1191 22225
imp 21808 22226
imp 21781 22227
imp 21746 22228
imp 21693 22229
imp 21692 22230
imp 21670 22231
imp 21649 22232
all 22233
all 22234
all 22235
all 22236
all 22237
= 248 250
imp 21039 18
imp 22239 22240
imp 22241 18
imp 22242 18
+ 18630 21108
+ 979 22244
+ 22245 13
+ 18634 21101
+ 992 22247
+ 22248 14
= 22246 22249
+ 21089 18626
+ 22251 21108
+ 1007 22252
+ 22253 13
+ 21094 18623
+ 22255 21101
+ 1022 22256
+ 22257 13
= 22254 22258
imp 22259 18
imp 22250 22260
imp 22261 18
imp 22262 18
all 22263
imp 22264 18
imp 22265 18
all 22266
imp 22267 18
imp 22268 18
all 22269
imp 22270 18
imp 22271 18
all 22272
imp 22273 18
imp 22274 18
all 22275
imp 22276 18
imp 22277 18
all 22278
imp 22279 18
imp 22280 18
all 22281
imp 22282 18
imp 22283 18
all 22284
imp 22285 18
* 970 5
+ 22287 21751
+ 22288 21156
+ 22289 13
* 970 6
+ 21747 22291
+ 22292 21151
+ 22293 14
= 22290 22294
* 970 30
+ 22296 21761
+ 22297 21142
+ 22298 21156
+ 22299 13
* 970 15
+ 21756 22301
+ 22302 21146
+ 22303 21151
+ 22304 13
= 22300 22305
imp 22306 18
imp 22295 22307
imp 22308 18
imp 22309 18
all 22310
imp 22311 18
imp 22312 18
all 22313
imp 22314 18
imp 22315 18
all 22316
imp 22317 18
imp 22318 18
all 22319
imp 22320 18
+ 2228 1110
+ 22322 1113
+ 22323 13
+ 1116 2237
+ 22325 1120
+ 22326 14
= 22324 22327
+ 2245 1125
+ 22329 1128
+ 22330 1113
+ 22331 13
+ 1132 2255
+ 22333 1136
+ 22334 1120
+ 22335 13
= 22332 22336
imp 22337 18
imp 22328 22338
imp 22339 18
imp 22340 18
all 22341
imp 22342 18
imp 22343 18
all 22344
imp 22345 18
imp 22346 18
all 22347
imp 22348 18
imp 22349 18
all 22350
imp 22351 18
+ 10240 110
+ 10243 108
= 22353 22354
+ 10247 113
+ 10250 114
= 22356 22357
imp 22358 18
imp 22355 22359
imp 22360 18
* 13 259
+ 22362 1454
+ 22363 1458
* 22364 475
+ 22363 1463
* 22366 495
+ 22365 22367
+ 22362 1468
+ 1467 22369
+ 22370 1463
* 22371 485
* 14 259
+ 22373 1454
+ 1467 22374
+ 22375 1458
* 22376 257
+ 22372 22377
+ 22368 22378
* 1480 364
+ 22380 21939
+ 22381 21388
+ 22379 22382
+ 7751 21330
* 234 22384
+ 7754 21326
* 237 22386
+ 22385 22387
* 35 970
+ 22389 7074
+ 21318 22390
+ 22391 21330
* 285 22392
+ 7067 21920
+ 21321 22394
+ 22395 21326
* 239 22396
+ 22393 22397
+ 22388 22398
+ 22383 22399
* 22366 475
* 22364 495
+ 22401 22402
* 22376 485
* 22371 257
+ 22404 22405
+ 22403 22406
* 1482 364
+ 22408 21911
+ 22409 21366
+ 22407 22410
* 237 22384
* 234 22386
+ 22412 22413
* 239 22392
* 285 22396
+ 22415 22416
+ 22414 22417
+ 22411 22418
= 22400 22419
* 22364 485
* 22366 257
+ 22421 22422
* 22376 475
* 22371 495
+ 22424 22425
+ 22423 22426
+ 22427 22378
* 1489 364
+ 22429 21982
+ 21315 22430
+ 22431 21388
+ 22428 22432
* 234 22392
* 237 22396
+ 22434 22435
* 239 22384
* 285 22386
+ 22437 22438
+ 22436 22439
+ 22440 22398
+ 22433 22441
* 22366 485
* 22364 257
+ 22443 22444
* 22371 475
* 22376 495
+ 22446 22447
+ 22445 22448
+ 22449 22406
* 1486 364
+ 22451 21960
+ 21345 22452
+ 22453 21366
+ 22450 22454
* 237 22392
* 234 22396
+ 22456 22457
* 285 22384
* 239 22386
+ 22459 22460
+ 22458 22461
+ 22462 22417
+ 22455 22463
= 22442 22464
imp 22465 18
imp 22420 22466
imp 22467 18
+ 18603 21499
+ 22469 6
+ 18600 21495
+ 22471 5
= 22470 22472
+ 3230 22095
+ 8437 22474
+ 22475 21499
+ 22476 15
* 257 475
+ 22478 3212
+ 8442 22479
+ 22480 21495
+ 22481 30
= 22477 22482
imp 22483 18
imp 22473 22484
imp 22485 18
+ 22244 1
+ 22247 166
= 22487 22488
+ 22252 0
+ 22256 9
= 22490 22491
imp 22492 18
imp 22489 22493
imp 22494 18
imp 22495 18
imp 22486 22496
imp 22497 18
imp 22498 18
all 22499
imp 22500 18
imp 22501 18
all 22502
imp 22503 18
imp 22504 18
all 22505
imp 22506 18
imp 22507 18
all 22508
imp 22509 18
+ 1667 166
+ 22511 1121
+ 1665 1
+ 22513 1114
= 22512 22514
+ 1672 9
+ 22516 1138
+ 1670 0
+ 22518 1130
= 22517 22519
imp 22520 18
imp 22515 22521
imp 22522 18
imp 22523 18
imp 22510 22524
imp 22525 18
imp 22526 18
imp 1968 22527
imp 22528 18
imp 22529 18
imp 10030 22530
imp 22531 18
imp 22532 18
imp 1108 22533
imp 22534 18
imp 22535 18
imp 1790 22536
imp 22537 18
imp 22538 18
imp 925 22539
imp 22540 18
imp 22541 18
imp 1664 22542
imp 22543 18
imp 22544 18
imp 1642 22545
imp 22546 18
imp 22547 18
imp 886 22548
imp 22549 18
imp 22550 18
all 22551
imp 22552 18
imp 22553 18
all 22554
imp 22555 18
imp 22556 18
all 22557
imp 22558 18
imp 22559 18
all 22560
imp 22561 18
imp 22562 18
all 22563
imp 22564 18
imp 22565 18
all 22566
imp 22567 18
imp 22568 18
all 22569
imp 22570 18
imp 22571 18
all 22572
imp 22573 18
imp 22574 18
all 22575
imp 22576 18
imp 22577 18
all 22578
imp 22579 18
imp 22580 18
all 22581
imp 22582 18
imp 22583 18
all 22584
imp 22585 18
imp 22586 18
all 22587
imp 22588 18
imp 22589 18
all 22590
imp 22591 18
imp 22592 18
all 22593
imp 22594 18
imp 22595 18
all 22596
imp 22597 18
imp 22468 22598
imp 22361 22599
imp 2406 22600
imp 2227 22601
imp 8619 22602
imp 1191 22603
imp 22352 22604
imp 22321 22605
imp 22286 22606
imp 2601 22607
imp 947 22608
imp 2622 22609
imp 22243 22610
all 22611
all 22612
all 22613
all 22614
all 22615
all 22616
+ 893 509
+ 901 507
= 22618 22619
+ 905 514
+ 908 512
= 22621 22622
imp 22623 18
imp 22620 22624
imp 22625 18
imp 22626 18
all 22627
imp 22628 18
imp 22629 18
all 22630
imp 22631 18
imp 22632 18
all 22633
imp 22634 18
imp 22635 18
all 22636
imp 22637 18
+ 893 234
+ 901 232
= 22639 22640
+ 905 239
+ 908 237
= 22642 22643
imp 22644 18
imp 22641 22645
imp 22646 18
imp 22647 18
all 22648
imp 22649 18
imp 22650 18
all 22651
imp 22652 18
imp 22653 18
all 22654
imp 22655 18
imp 22656 18
all 22657
imp 22658 18
imp 22659 18
* 166 1670
+ 22661 986
+ 22662 21712
+ 22663 3090
+ 22664 13
* 1 1670
+ 22666 971
+ 22667 21705
+ 22668 3105
+ 22669 14
= 22665 22670
* 9 1670
+ 22672 1018
+ 21694 22673
+ 22674 21712
+ 22675 3123
+ 22676 13
* 0 1670
+ 22678 1003
+ 21699 22679
+ 22680 21705
+ 22681 3140
+ 22682 13
= 22677 22683
imp 22684 18
imp 22671 22685
imp 22686 18
imp 22687 18
all 22688
imp 22689 18
imp 22690 18
all 22691
imp 22692 18
imp 22693 18
all 22694
imp 22695 18
imp 22696 18
all 22697
imp 22698 18
imp 22699 18
all 22700
imp 22701 18
imp 22702 18
all 22703
imp 22704 18
imp 22705 18
all 22706
imp 22707 18
imp 22708 18
all 22709
imp 22710 18
* 1670 5
+ 22712 22291
+ 22713 21762
+ 22714 13
* 1670 6
+ 22287 22716
+ 22717 21757
+ 22718 14
= 22715 22719
* 1670 30
+ 22721 22301
+ 22722 21748
+ 22723 21762
+ 22724 13
* 1670 15
+ 22296 22726
+ 22727 21752
+ 22728 21757
+ 22729 13
= 22725 22730
imp 22731 18
imp 22720 22732
imp 22733 18
imp 22734 18
all 22735
imp 22736 18
imp 22737 18
all 22738
imp 22739 18
imp 22740 18
all 22741
imp 22742 18
imp 22743 18
all 22744
imp 22745 18
+ 3302 273
+ 3307 271
= 22747 22748
+ 3314 278
+ 3320 276
= 22750 22751
imp 22752 18
imp 22749 22753
imp 22754 18
imp 22755 18
imp 3298 22756
imp 22757 18
imp 22758 18
all 22759
imp 22760 18
imp 22761 18
all 22762
imp 22763 18
imp 22764 18
all 22765
imp 22766 18
imp 22767 18
all 22768
imp 22769 18
+ 7035 108
+ 7045 246
= 22771 22772
+ 7051 114
+ 7057 110
= 22774 22775
imp 22776 18
imp 22773 22777
imp 22778 18
* 1459 466
* 1464 475
+ 22780 22781
* 1471 495
* 1476 485
+ 22783 22784
+ 22782 22785
* 1480 373
+ 22787 22408
+ 22788 21983
+ 22786 22789
+ 7087 21925
* 232 22791
+ 7082 21921
* 234 22793
+ 22792 22794
* 35 1670
+ 22796 7067
+ 7071 22797
+ 22798 21925
* 239 22799
+ 7066 22389
+ 7076 22801
+ 22802 21921
* 237 22803
+ 22800 22804
+ 22795 22805
+ 22790 22806
* 1464 466
* 1459 475
+ 22808 22809
* 1476 495
* 1471 485
+ 22811 22812
+ 22810 22813
* 1482 373
+ 22815 22380
+ 22816 21961
+ 22814 22817
* 234 22791
* 232 22793
+ 22819 22820
* 237 22799
* 239 22803
+ 22822 22823
+ 22821 22824
+ 22818 22825
= 22807 22826
* 1459 495
* 1464 485
+ 22828 22829
* 1476 466
* 1471 475
+ 22831 22832
+ 22830 22833
+ 22834 22785
* 1489 373
+ 22836 22451
+ 21912 22837
+ 22838 21983
+ 22835 22839
* 232 22799
* 234 22803
+ 22841 22842
* 237 22791
* 239 22793
+ 22844 22845
+ 22843 22846
+ 22847 22805
+ 22840 22848
* 1464 495
* 1459 485
+ 22850 22851
* 1471 466
* 1476 475
+ 22853 22854
+ 22852 22855
+ 22856 22813
* 1486 373
+ 22858 22429
+ 21940 22859
+ 22860 21961
+ 22857 22861
* 234 22799
* 232 22803
+ 22863 22864
* 239 22791
* 237 22793
+ 22866 22867
+ 22865 22868
+ 22869 22824
+ 22862 22870
= 22849 22871
imp 22872 18
imp 22827 22873
imp 22874 18
+ 7465 1707
+ 22876 13
+ 7471 1723
+ 22878 14
= 22877 22879
+ 7479 1742
+ 22881 13
+ 7486 1760
+ 22883 13
= 22882 22884
imp 22885 18
imp 22880 22886
imp 22887 18
imp 22888 18
all 22889
imp 22890 18
imp 22891 18
all 22892
imp 22893 18
imp 22894 18
all 22895
imp 22896 18
imp 22897 18
all 22898
imp 22899 18
imp 22900 18
all 22901
imp 22902 18
imp 22903 18
all 22904
imp 22905 18
imp 22906 18
all 22907
imp 22908 18
imp 22909 18
all 22910
imp 22911 18
+ 3090 1
+ 3105 166
= 22913 22914
+ 3123 0
+ 3140 9
= 22916 22917
imp 22918 18
imp 22915 22919
imp 22920 18
imp 22921 18
imp 3247 22922
imp 22923 18
imp 22924 18
all 22925
imp 22926 18
imp 22927 18
all 22928
imp 22929 18
imp 22930 18
all 22931
imp 22932 18
imp 22933 18
all 22934
imp 22935 18
+ 2561 166
+ 22937 1121
+ 1667 1
+ 22939 1114
= 22938 22940
+ 1665 9
+ 22942 1138
+ 1672 0
+ 22944 1130
= 22943 22945
imp 22946 18
imp 22941 22947
imp 22948 18
imp 22949 18
imp 22936 22950
imp 22951 18
imp 22952 18
imp 1968 22953
imp 22954 18
imp 22955 18
imp 10369 22956
imp 22957 18
imp 22958 18
imp 1108 22959
imp 22960 18
imp 22961 18
imp 22912 22962
imp 22963 18
imp 22964 18
imp 3033 22965
imp 22966 18
imp 22967 18
imp 1664 22968
imp 22969 18
imp 22970 18
imp 7287 22971
imp 22972 18
imp 22973 18
imp 270 22974
imp 22975 18
imp 22976 18
all 22977
imp 22978 18
imp 22979 18
all 22980
imp 22981 18
imp 22982 18
all 22983
imp 22984 18
imp 22985 18
all 22986
imp 22987 18
imp 22988 18
all 22989
imp 22990 18
imp 22991 18
all 22992
imp 22993 18
imp 22994 18
all 22995
imp 22996 18
imp 22997 18
all 22998
imp 22999 18
imp 23000 18
all 23001
imp 23002 18
imp 23003 18
all 23004
imp 23005 18
imp 23006 18
all 23007
imp 23008 18
imp 23009 18
all 23010
imp 23011 18
imp 23012 18
all 23013
imp 23014 18
imp 23015 18
all 23016
imp 23017 18
imp 23018 18
all 23019
imp 23020 18
imp 23021 18
all 23022
imp 23023 18
imp 22875 23024
imp 22779 23025
imp 22770 23026
imp 7978 23027
imp 9005 23028
imp 1191 23029
imp 1155 23030
imp 22746 23031
imp 22711 23032
imp 3056 23033
imp 22660 23034
imp 22638 23035
imp 256 23036
all 23037
all 23038
all 23039
all 23040
all 23041
all 23042
all 23043
+ 514 13
= 23045 247
imp 22239 18
imp 23046 23047
imp 23048 18
imp 23049 18
+ 893 507
+ 901 384
= 23051 23052
+ 905 512
+ 908 509
= 23054 23055
imp 23056 18
imp 23053 23057
imp 23058 18
imp 23059 18
all 23060
imp 23061 18
imp 23062 18
all 23063
imp 23064 18
imp 23065 18
all 23066
imp 23067 18
imp 23068 18
all 23069
imp 23070 18
+ 893 232
+ 901 975
= 23072 23073
+ 905 237
+ 908 234
= 23075 23076
imp 23077 18
imp 23074 23078
imp 23079 18
imp 23080 18
all 23081
imp 23082 18
imp 23083 18
all 23084
imp 23085 18
imp 23086 18
all 23087
imp 23088 18
imp 23089 18
all 23090
imp 23091 18
imp 23092 18
imp 21451 18
* 166 1672
+ 23095 22666
+ 23096 1020
+ 23097 18624
+ 23098 13
* 1 1672
+ 23100 22661
+ 23101 1005
+ 23102 18627
+ 23103 14
= 23099 23104
* 9 1672
+ 23106 22678
+ 974 23107
+ 23108 1020
+ 23109 18632
+ 23110 13
* 0 1672
+ 23112 22672
+ 988 23113
+ 23114 1005
+ 23115 18636
+ 23116 13
= 23111 23117
imp 23118 18
imp 23105 23119
imp 23120 18
imp 23121 18
all 23122
imp 23123 18
imp 23124 18
all 23125
imp 23126 18
imp 23127 18
all 23128
imp 23129 18
imp 23130 18
all 23131
imp 23132 18
imp 23133 18
all 23134
imp 23135 18
imp 23136 18
all 23137
imp 23138 18
imp 23139 18
all 23140
imp 23141 18
imp 23142 18
all 23143
imp 23144 18
* 1672 5
+ 23146 22716
+ 1061 22301
+ 23147 23148
+ 23149 13
* 1672 6
+ 22712 23151
+ 22296 1070
+ 23152 23153
+ 23154 14
= 23150 23155
* 1672 30
+ 23157 22726
+ 22287 1079
+ 23158 23159
+ 23160 23148
+ 23161 13
* 1672 15
+ 22721 23163
+ 1087 22291
+ 23164 23165
+ 23166 23153
+ 23167 13
= 23162 23168
imp 23169 18
imp 23156 23170
imp 23171 18
imp 23172 18
all 23173
imp 23174 18
imp 23175 18
all 23176
imp 23177 18
imp 23178 18
all 23179
imp 23180 18
imp 23181 18
all 23182
imp 23183 18
+ 21090 271
+ 21095 264
= 23185 23186
+ 21103 276
+ 21110 273
= 23188 23189
imp 23190 18
imp 23187 23191
imp 23192 18
imp 23193 18
imp 21516 23194
imp 23195 18
imp 23196 18
all 23197
imp 23198 18
imp 23199 18
all 23200
imp 23201 18
imp 23202 18
all 23203
imp 23204 18
imp 23205 18
all 23206
imp 23207 18
+ 10859 246
+ 10862 514
= 23209 23210
+ 10866 110
+ 10869 108
= 23212 23213
imp 23214 18
imp 23211 23215
imp 23216 18
* 1459 292
+ 23218 22808
+ 22832 22811
+ 23219 23220
* 1480 278
+ 23222 22815
+ 23223 22452
+ 23221 23224
+ 7764 22394
* 975 23226
+ 7759 22390
* 232 23228
+ 23227 23229
* 35 1672
+ 23231 7066
+ 7751 23232
+ 23233 22394
* 113 23234
+ 7043 22796
+ 7754 23236
+ 23237 22390
* 234 23238
+ 23235 23239
+ 23230 23240
+ 23225 23241
* 1464 292
+ 23243 22780
+ 22854 22783
+ 23244 23245
* 1482 278
+ 23247 22787
+ 23248 22430
+ 23246 23249
* 232 23226
* 975 23228
+ 23251 23252
* 234 23234
* 113 23238
+ 23254 23255
+ 23253 23256
+ 23250 23257
= 23242 23258
+ 22809 22850
* 1476 292
+ 23261 22853
+ 23260 23262
+ 23263 23220
* 1489 278
+ 23265 22858
+ 22381 23266
+ 23267 22452
+ 23264 23268
* 975 23234
* 232 23238
+ 23270 23271
* 234 23226
* 113 23228
+ 23273 23274
+ 23272 23275
+ 23276 23240
+ 23269 23277
+ 22781 22828
* 1471 292
+ 23280 22831
+ 23279 23281
+ 23282 23245
* 1486 278
+ 23284 22836
+ 22409 23285
+ 23286 22430
+ 23283 23287
* 232 23234
* 975 23238
+ 23289 23290
* 113 23226
* 234 23228
+ 23292 23293
+ 23291 23294
+ 23295 23256
+ 23288 23296
= 23278 23297
imp 23298 18
imp 23259 23299
imp 23300 18
+ 485 13
= 23302 258
imp 881 18
imp 23303 23304
imp 23305 18
imp 23306 18
+ 893 1697
+ 901 1695
= 23308 23309
+ 905 1617
+ 908 1619
= 23311 23312
imp 23313 18
imp 23310 23314
imp 23315 18
imp 23316 18
all 23317
imp 23318 18
imp 23319 18
all 23320
imp 23321 18
imp 23322 18
all 23323
imp 23324 18
imp 23325 18
all 23326
imp 23327 18
imp 23328 18
+ 7362 7468
+ 23330 1750
+ 23331 1707
+ 23332 13
+ 7344 7462
+ 23334 1732
+ 23335 1723
+ 23336 14
= 23333 23337
+ 7314 7483
+ 1694 23339
+ 23340 1750
+ 23341 1742
+ 23342 13
+ 7330 7476
+ 1712 23344
+ 23345 1732
+ 23346 1760
+ 23347 13
= 23343 23348
imp 23349 18
imp 23338 23350
imp 23351 18
imp 23352 18
all 23353
imp 23354 18
imp 23355 18
all 23356
imp 23357 18
imp 23358 18
all 23359
imp 23360 18
imp 23361 18
all 23362
imp 23363 18
imp 23364 18
all 23365
imp 23366 18
imp 23367 18
all 23368
imp 23369 18
imp 23370 18
all 23371
imp 23372 18
imp 23373 18
all 23374
imp 23375 18
+ 18624 1
+ 18627 166
= 23377 23378
+ 18632 0
+ 18636 9
= 23380 23381
imp 23382 18
imp 23379 23383
imp 23384 18
imp 23385 18
imp 18622 23386
imp 23387 18
imp 23388 18
all 23389
imp 23390 18
imp 23391 18
all 23392
imp 23393 18
imp 23394 18
all 23395
imp 23396 18
imp 23397 18
all 23398
imp 23399 18
+ 2475 166
+ 23401 1121
+ 2561 1
+ 23403 1114
= 23402 23404
+ 1667 9
+ 23406 1138
+ 1665 0
+ 23408 1130
= 23407 23409
imp 23410 18
imp 23405 23411
imp 23412 18
imp 23413 18
imp 23400 23414
imp 23415 18
imp 23416 18
imp 1968 23417
imp 23418 18
imp 23419 18
imp 10690 23420
imp 23421 18
imp 23422 18
imp 1108 23423
imp 23424 18
imp 23425 18
imp 23376 23426
imp 23427 18
imp 23428 18
imp 18389 23429
imp 23430 18
imp 23431 18
imp 1664 23432
imp 23433 18
imp 23434 18
imp 23329 23435
imp 23436 18
imp 23437 18
imp 23307 23438
imp 23439 18
imp 23440 18
all 23441
imp 23442 18
imp 23443 18
all 23444
imp 23445 18
imp 23446 18
all 23447
imp 23448 18
imp 23449 18
all 23450
imp 23451 18
imp 23452 18
all 23453
imp 23454 18
imp 23455 18
all 23456
imp 23457 18
imp 23458 18
all 23459
imp 23460 18
imp 23461 18
all 23462
imp 23463 18
imp 23464 18
all 23465
imp 23466 18
imp 23467 18
all 23468
imp 23469 18
imp 23470 18
all 23471
imp 23472 18
imp 23473 18
all 23474
imp 23475 18
imp 23476 18
all 23477
imp 23478 18
imp 23479 18
all 23480
imp 23481 18
imp 23482 18
all 23483
imp 23484 18
imp 23485 18
all 23486
imp 23487 18
imp 23301 23488
imp 23217 23489
imp 23208 23490
imp 8384 23491
imp 9352 23492
imp 1191 23493
imp 1155 23494
imp 23184 23495
imp 23145 23496
imp 23094 23497
imp 23093 23498
imp 23071 23499
imp 23050 23500
all 23501
all 23502
all 23503
all 23504
all 23505
all 23506
all 23507
all 23508
+ 512 13
= 23510 23045
imp 249 18
imp 23511 23512
imp 23513 18
imp 23514 18
+ 893 384
+ 901 394
= 23516 23517
+ 905 509
+ 908 507
= 23519 23520
imp 23521 18
imp 23518 23522
imp 23523 18
imp 23524 18
all 23525
imp 23526 18
imp 23527 18
all 23528
imp 23529 18
imp 23530 18
all 23531
imp 23532 18
imp 23533 18
all 23534
imp 23535 18
+ 893 975
+ 901 972
= 23537 23538
+ 905 234
+ 908 232
= 23540 23541
imp 23542 18
imp 23539 23543
imp 23544 18
imp 23545 18
all 23546
imp 23547 18
imp 23548 18
all 23549
imp 23550 18
imp 23551 18
all 23552
imp 23553 18
imp 23554 18
all 23555
imp 23556 18
imp 23557 18
imp 22046 18
* 166 1665
+ 23560 23100
+ 23561 22679
+ 23562 19388
+ 23563 13
* 1 1665
+ 23565 23095
+ 23566 22673
+ 23567 19391
+ 23568 14
= 23564 23569
* 9 1665
+ 23571 23112
+ 22662 23572
+ 23573 22679
+ 23574 19396
+ 23575 13
* 0 1665
+ 23577 23106
+ 22667 23578
+ 23579 22673
+ 23580 19400
+ 23581 13
= 23576 23582
imp 23583 18
imp 23570 23584
imp 23585 18
imp 23586 18
all 23587
imp 23588 18
imp 23589 18
all 23590
imp 23591 18
imp 23592 18
all 23593
imp 23594 18
imp 23595 18
all 23596
imp 23597 18
imp 23598 18
all 23599
imp 23600 18
imp 23601 18
all 23602
imp 23603 18
imp 23604 18
all 23605
imp 23606 18
imp 23607 18
all 23608
imp 23609 18
* 1665 5
+ 23611 23151
+ 23612 1063
+ 23613 13
* 1665 6
+ 23146 23615
+ 23616 1071
+ 23617 14
= 23614 23618
* 1665 30
+ 23620 23163
+ 23621 1080
+ 23622 1063
+ 23623 13
* 1665 15
+ 23157 23625
+ 23626 1089
+ 23627 1071
+ 23628 13
= 23624 23629
imp 23630 18
imp 23619 23631
imp 23632 18
imp 23633 18
all 23634
imp 23635 18
imp 23636 18
all 23637
imp 23638 18
imp 23639 18
all 23640
imp 23641 18
imp 23642 18
all 23643
imp 23644 18
+ 21696 264
+ 21701 262
= 23646 23647
+ 21709 273
+ 21716 271
= 23649 23650
imp 23651 18
imp 23648 23652
imp 23653 18
imp 23654 18
imp 22108 23655
imp 23656 18
imp 23657 18
all 23658
imp 23659 18
imp 23660 18
all 23661
imp 23662 18
imp 23663 18
all 23664
imp 23665 18
imp 23666 18
all 23667
imp 23668 18
+ 6997 7031
+ 23670 514
+ 7007 7041
+ 23672 512
= 23671 23673
+ 7031 7007
+ 23675 7031
+ 23676 108
+ 7041 6997
+ 23678 7041
+ 23679 246
= 23677 23680
imp 23681 18
imp 23674 23682
imp 23683 18
* 1459 290
+ 23685 23243
+ 23686 22855
* 1480 276
+ 23688 23247
+ 23689 22859
+ 23687 23690
+ 8151 22801
* 972 23692
+ 8146 22797
* 975 23694
+ 23693 23695
* 35 1665
+ 23697 7043
+ 7087 23698
+ 23699 22801
* 113 23700
+ 7032 23231
+ 7082 23702
+ 23703 22797
* 114 23704
+ 23701 23705
+ 23696 23706
+ 23691 23707
* 1464 290
+ 23709 23218
+ 23710 22833
* 1482 276
+ 23712 23222
+ 23713 22837
+ 23711 23714
* 975 23692
* 972 23694
+ 23716 23717
* 114 23700
* 113 23704
+ 23719 23720
+ 23718 23721
+ 23715 23722
= 23708 23723
* 1476 290
+ 23725 23280
+ 22782 23726
+ 23727 22855
* 1489 276
+ 23729 23284
+ 22788 23730
+ 23731 22859
+ 23728 23732
* 972 23700
* 975 23704
+ 23734 23735
* 114 23692
* 113 23694
+ 23737 23738
+ 23736 23739
+ 23740 23706
+ 23733 23741
* 1471 290
+ 23743 23261
+ 22810 23744
+ 23745 22833
* 1486 276
+ 23747 23265
+ 22816 23748
+ 23749 22837
+ 23746 23750
* 975 23700
* 972 23704
+ 23752 23753
* 113 23692
* 114 23694
+ 23755 23756
+ 23754 23757
+ 23758 23721
+ 23751 23759
= 23742 23760
imp 23761 18
imp 23724 23762
imp 23763 18
+ 495 13
= 23765 23302
imp 261 18
imp 23766 23767
imp 23768 18
imp 23769 18
+ 893 1695
+ 901 1692
= 23771 23772
+ 905 1619
+ 908 1697
= 23774 23775
imp 23776 18
imp 23773 23777
imp 23778 18
imp 23779 18
all 23780
imp 23781 18
imp 23782 18
all 23783
imp 23784 18
imp 23785 18
all 23786
imp 23787 18
imp 23788 18
all 23789
imp 23790 18
imp 23791 18
+ 7345 7484
+ 23793 1707
+ 23794 13
+ 7363 7477
+ 23796 1723
+ 23797 14
= 23795 23798
+ 7463 7331
+ 23800 7484
+ 23801 1742
+ 23802 13
+ 7469 7315
+ 23804 7477
+ 23805 1760
+ 23806 13
= 23803 23807
imp 23808 18
imp 23799 23809
imp 23810 18
imp 23811 18
all 23812
imp 23813 18
imp 23814 18
all 23815
imp 23816 18
imp 23817 18
all 23818
imp 23819 18
imp 23820 18
all 23821
imp 23822 18
imp 23823 18
all 23824
imp 23825 18
imp 23826 18
all 23827
imp 23828 18
imp 23829 18
all 23830
imp 23831 18
imp 23832 18
all 23833
imp 23834 18
+ 19388 1
+ 19391 166
= 23836 23837
+ 19396 0
+ 19400 9
= 23839 23840
imp 23841 18
imp 23838 23842
imp 23843 18
imp 23844 18
imp 19386 23845
imp 23846 18
imp 23847 18
all 23848
imp 23849 18
imp 23850 18
all 23851
imp 23852 18
imp 23853 18
all 23854
imp 23855 18
imp 23856 18
all 23857
imp 23858 18
+ 2482 166
+ 23860 1121
+ 2475 1
+ 23862 1114
= 23861 23863
+ 2561 9
+ 23865 1138
+ 1667 0
+ 23867 1130
= 23866 23868
imp 23869 18
imp 23864 23870
imp 23871 18
imp 23872 18
imp 23859 23873
imp 23874 18
imp 23875 18
imp 1968 23876
imp 23877 18
imp 23878 18
imp 11001 23879
imp 23880 18
imp 23881 18
imp 1108 23882
imp 23883 18
imp 23884 18
imp 23835 23885
imp 23886 18
imp 23887 18
imp 19165 23888
imp 23889 18
imp 23890 18
imp 1664 23891
imp 23892 18
imp 23893 18
imp 23792 23894
imp 23895 18
imp 23896 18
imp 23770 23897
imp 23898 18
imp 23899 18
all 23900
imp 23901 18
imp 23902 18
all 23903
imp 23904 18
imp 23905 18
all 23906
imp 23907 18
imp 23908 18
all 23909
imp 23910 18
imp 23911 18
all 23912
imp 23913 18
imp 23914 18
all 23915
imp 23916 18
imp 23917 18
all 23918
imp 23919 18
imp 23920 18
all 23921
imp 23922 18
imp 23923 18
all 23924
imp 23925 18
imp 23926 18
all 23927
imp 23928 18
imp 23929 18
all 23930
imp 23931 18
imp 23932 18
all 23933
imp 23934 18
imp 23935 18
all 23936
imp 23937 18
imp 23938 18
all 23939
imp 23940 18
imp 23941 18
all 23942
imp 23943 18
imp 23944 18
all 23945
imp 23946 18
imp 23764 23947
imp 23684 23948
imp 23669 23949
imp 8788 23950
imp 9707 23951
imp 1191 23952
imp 1155 23953
imp 23645 23954
imp 23610 23955
imp 23559 23956
imp 23558 23957
imp 23536 23958
imp 23515 23959
all 23960
all 23961
all 23962
all 23963
all 23964
all 23965
all 23966
all 23967
all 23968
+ 509 13
= 23970 23510
imp 23046 18
imp 23971 23972
imp 23973 18
imp 23974 18
+ 893 972
+ 901 970
= 23976 23977
+ 905 232
+ 908 975
= 23979 23980
imp 23981 18
imp 23978 23982
imp 23983 18
imp 23984 18
all 23985
imp 23986 18
imp 23987 18
all 23988
imp 23989 18
imp 23990 18
all 23991
imp 23992 18
imp 23993 18
all 23994
imp 23995 18
imp 23996 18
imp 925 18
* 166 1667
+ 23999 23565
+ 24000 23113
+ 24001 1379
+ 24002 13
* 1 1667
+ 24004 23560
+ 24005 23107
+ 24006 1387
+ 24007 14
= 24003 24008
* 9 1667
+ 24010 23577
+ 23096 24011
+ 24012 23113
+ 24013 1397
+ 24014 13
* 0 1667
+ 24016 23571
+ 23101 24017
+ 24018 23107
+ 24019 1406
+ 24020 13
= 24015 24021
imp 24022 18
imp 24009 24023
imp 24024 18
imp 24025 18
all 24026
imp 24027 18
imp 24028 18
all 24029
imp 24030 18
imp 24031 18
all 24032
imp 24033 18
imp 24034 18
all 24035
imp 24036 18
imp 24037 18
all 24038
imp 24039 18
imp 24040 18
all 24041
imp 24042 18
imp 24043 18
all 24044
imp 24045 18
imp 24046 18
all 24047
imp 24048 18
* 1667 5
+ 24050 1059
+ 24051 1063
+ 24052 13
* 1667 6
+ 1066 24054
+ 24055 1071
+ 24056 14
= 24053 24057
* 1667 30
+ 24059 1076
+ 24060 1080
+ 24061 1063
+ 24062 13
* 1667 15
+ 1084 24064
+ 24065 1089
+ 24066 1071
+ 24067 13
= 24063 24068
imp 24069 18
imp 24058 24070
imp 24071 18
imp 24072 18
all 24073
imp 24074 18
imp 24075 18
all 24076
imp 24077 18
imp 24078 18
all 24079
imp 24080 18
imp 24081 18
all 24082
imp 24083 18
+ 22244 262
+ 22247 259
= 24085 24086
+ 22252 271
+ 22256 264
= 24088 24089
imp 24090 18
imp 24087 24091
imp 24092 18
imp 24093 18
imp 22486 24094
imp 24095 18
imp 24096 18
all 24097
imp 24098 18
imp 24099 18
all 24100
imp 24101 18
imp 24102 18
all 24103
imp 24104 18
imp 24105 18
all 24106
imp 24107 18
+ 11550 10858
+ 24109 512
+ 11553 10861
+ 24111 509
= 24110 24112
+ 10858 11553
+ 24114 10858
+ 24115 246
+ 10861 11550
+ 24117 10861
+ 24118 514
= 24116 24119
imp 24120 18
imp 24113 24121
imp 24122 18
* 1459 287
+ 24124 23709
+ 24125 23281
* 1480 273
+ 24127 23712
+ 24128 23285
+ 24126 24129
+ 8551 23236
* 970 24131
+ 8546 23232
* 110 24133
+ 24132 24134
* 35 1667
+ 24136 7032
+ 7764 24137
+ 24138 23236
* 113 24139
+ 7040 23697
+ 7759 24141
+ 24142 23232
* 114 24143
+ 24140 24144
+ 24135 24145
+ 24130 24146
* 1464 287
+ 24148 23685
+ 24149 23262
* 1482 273
+ 24151 23688
+ 24152 23266
+ 24150 24153
* 110 24131
* 970 24133
+ 24155 24156
* 114 24139
* 113 24143
+ 24158 24159
+ 24157 24160
+ 24154 24161
= 24147 24162
* 1476 287
+ 24164 23743
+ 23219 24165
+ 24166 23281
* 1489 273
+ 24168 23747
+ 23223 24169
+ 24170 23285
+ 24167 24171
* 970 24139
* 110 24143
+ 24173 24174
* 114 24131
* 113 24133
+ 24176 24177
+ 24175 24178
+ 24179 24145
+ 24172 24180
* 1471 287
+ 24182 23725
+ 23244 24183
+ 24184 23262
* 1486 273
+ 24186 23729
+ 23248 24187
+ 24188 23266
+ 24185 24189
* 110 24139
* 970 24143
+ 24191 24192
* 113 24131
* 114 24133
+ 24194 24195
+ 24193 24196
+ 24197 24160
+ 24190 24198
= 24181 24199
imp 24200 18
imp 24163 24201
imp 24202 18
+ 475 13
= 24204 23765
imp 23303 18
imp 24205 24206
imp 24207 18
imp 24208 18
+ 893 1692
+ 901 1690
= 24210 24211
+ 905 1697
+ 908 1695
= 24213 24214
imp 24215 18
imp 24212 24216
imp 24217 18
imp 24218 18
all 24219
imp 24220 18
imp 24221 18
all 24222
imp 24223 18
imp 24224 18
all 24225
imp 24226 18
imp 24227 18
all 24228
imp 24229 18
imp 24230 18
+ 7327 7361
+ 24232 23344
+ 24233 1707
+ 24234 13
+ 7311 7343
+ 24236 23339
+ 24237 1723
+ 24238 14
= 24235 24239
+ 7365 7313
+ 23330 24241
+ 24242 23344
+ 24243 1742
+ 24244 13
+ 7347 7329
+ 23334 24246
+ 24247 23339
+ 24248 1760
+ 24249 13
= 24245 24250
imp 24251 18
imp 24240 24252
imp 24253 18
imp 24254 18
all 24255
imp 24256 18
imp 24257 18
all 24258
imp 24259 18
imp 24260 18
all 24261
imp 24262 18
imp 24263 18
all 24264
imp 24265 18
imp 24266 18
all 24267
imp 24268 18
imp 24269 18
all 24270
imp 24271 18
imp 24272 18
all 24273
imp 24274 18
imp 24275 18
all 24276
imp 24277 18
+ 1379 1
+ 1387 166
= 24279 24280
+ 1397 0
+ 1406 9
= 24282 24283
imp 24284 18
imp 24281 24285
imp 24286 18
imp 24287 18
imp 1372 24288
imp 24289 18
imp 24290 18
all 24291
imp 24292 18
imp 24293 18
all 24294
imp 24295 18
imp 24296 18
all 24297
imp 24298 18
imp 24299 18
all 24300
imp 24301 18
+ 2462 166
+ 24303 1121
+ 2482 1
+ 24305 1114
= 24304 24306
+ 2475 9
+ 24308 1138
+ 2561 0
+ 24310 1130
= 24309 24311
imp 24312 18
imp 24307 24313
imp 24314 18
imp 24315 18
imp 24302 24316
imp 24317 18
imp 24318 18
imp 1968 24319
imp 24320 18
imp 24321 18
imp 11351 24322
imp 24323 18
imp 24324 18
imp 1108 24325
imp 24326 18
imp 24327 18
imp 24278 24328
imp 24329 18
imp 24330 18
imp 968 24331
imp 24332 18
imp 24333 18
imp 1664 24334
imp 24335 18
imp 24336 18
imp 24231 24337
imp 24338 18
imp 24339 18
imp 24209 24340
imp 24341 18
imp 24342 18
all 24343
imp 24344 18
imp 24345 18
all 24346
imp 24347 18
imp 24348 18
all 24349
imp 24350 18
imp 24351 18
all 24352
imp 24353 18
imp 24354 18
all 24355
imp 24356 18
imp 24357 18
all 24358
imp 24359 18
imp 24360 18
all 24361
imp 24362 18
imp 24363 18
all 24364
imp 24365 18
imp 24366 18
all 24367
imp 24368 18
imp 24369 18
all 24370
imp 24371 18
imp 24372 18
all 24373
imp 24374 18
imp 24375 18
all 24376
imp 24377 18
imp 24378 18
all 24379
imp 24380 18
imp 24381 18
all 24382
imp 24383 18
imp 24384 18
all 24385
imp 24386 18
imp 24387 18
all 24388
imp 24389 18
imp 24203 24390
imp 24123 24391
imp 24108 24392
imp 9138 24393
imp 10030 24394
imp 1191 24395
imp 1155 24396
imp 24084 24397
imp 24049 24398
imp 23998 24399
imp 23997 24400
imp 1663 24401
imp 23975 24402
all 24403
all 24404
all 24405
all 24406
all 24407
all 24408
all 24409
all 24410
all 24411
all 24412
+ 507 13
= 24414 23970
imp 23511 18
imp 24415 24416
imp 24417 18
imp 24418 18
+ 893 970
+ 901 1670
= 24420 24421
+ 905 975
+ 908 972
= 24423 24424
imp 24425 18
imp 24422 24426
imp 24427 18
imp 24428 18
all 24429
imp 24430 18
imp 24431 18
all 24432
imp 24433 18
imp 24434 18
all 24435
imp 24436 18
imp 24437 18
all 24438
imp 24439 18
imp 24440 18
* 166 2561
+ 24442 24004
+ 24443 23578
+ 24444 20684
+ 24445 13
* 1 2561
+ 24447 23999
+ 24448 23572
+ 24449 20687
+ 24450 14
= 24446 24451
* 9 2561
+ 24453 24016
+ 23561 24454
+ 24455 23578
+ 24456 20692
+ 24457 13
* 0 2561
+ 24459 24010
+ 23566 24460
+ 24461 23572
+ 24462 20696
+ 24463 13
= 24458 24464
imp 24465 18
imp 24452 24466
imp 24467 18
imp 24468 18
all 24469
imp 24470 18
imp 24471 18
all 24472
imp 24473 18
imp 24474 18
all 24475
imp 24476 18
imp 24477 18
all 24478
imp 24479 18
imp 24480 18
all 24481
imp 24482 18
imp 24483 18
all 24484
imp 24485 18
imp 24486 18
all 24487
imp 24488 18
imp 24489 18
all 24490
imp 24491 18
+ 6998 509
+ 7008 507
= 24493 24494
+ 7014 514
+ 7020 512
= 24496 24497
imp 24498 18
imp 24495 24499
imp 24500 18
* 1459 285
+ 24502 24148
+ 24503 23744
* 1480 271
+ 24505 24151
+ 24506 23748
+ 24504 24507
+ 8942 23702
* 108 24509
+ 8937 23698
* 110 24511
+ 24510 24512
* 35 2561
+ 24514 7040
+ 8151 24515
+ 24516 23702
* 113 24517
+ 7029 24136
+ 8146 24519
+ 24520 23698
* 114 24521
+ 24518 24522
+ 24513 24523
+ 24508 24524
* 1464 285
+ 24526 24124
+ 24527 23726
* 1482 271
+ 24529 24127
+ 24530 23730
+ 24528 24531
* 110 24509
* 108 24511
+ 24533 24534
* 114 24517
* 113 24521
+ 24536 24537
+ 24535 24538
+ 24532 24539
= 24525 24540
* 1476 285
+ 24542 24182
+ 23686 24543
+ 24544 23744
* 1489 271
+ 24546 24186
+ 23689 24547
+ 24548 23748
+ 24545 24549
* 108 24517
* 110 24521
+ 24551 24552
* 114 24509
* 113 24511
+ 24554 24555
+ 24553 24556
+ 24557 24523
+ 24550 24558
* 1471 285
+ 24560 24164
+ 23710 24561
+ 24562 23726
* 1486 271
+ 24564 24168
+ 23713 24565
+ 24566 23730
+ 24563 24567
* 110 24517
* 108 24521
+ 24569 24570
* 113 24509
* 114 24511
+ 24572 24573
+ 24571 24574
+ 24575 24538
+ 24568 24576
= 24559 24577
imp 24578 18
imp 24541 24579
imp 24580 18
= 2574 24204
imp 23766 18
imp 24582 24583
imp 24584 18
imp 24585 18
+ 893 1690
+ 901 6256
= 24587 24588
+ 905 1695
+ 908 1692
= 24590 24591
imp 24592 18
imp 24589 24593
imp 24594 18
imp 24595 18
all 24596
imp 24597 18
imp 24598 18
all 24599
imp 24600 18
imp 24601 18
all 24602
imp 24603 18
imp 24604 18
all 24605
imp 24606 18
imp 24607 18
+ 7316 1707
+ 24609 13
+ 7332 1723
+ 24611 14
= 24610 24612
+ 7350 1742
+ 24614 13
+ 7368 1760
+ 24616 13
= 24615 24617
imp 24618 18
imp 24613 24619
imp 24620 18
imp 24621 18
all 24622
imp 24623 18
imp 24624 18
all 24625
imp 24626 18
imp 24627 18
all 24628
imp 24629 18
imp 24630 18
all 24631
imp 24632 18
imp 24633 18
all 24634
imp 24635 18
imp 24636 18
all 24637
imp 24638 18
imp 24639 18
all 24640
imp 24641 18
imp 24642 18
all 24643
imp 24644 18
+ 20684 1
+ 20687 166
= 24646 24647
+ 20692 0
+ 20696 9
= 24649 24650
imp 24651 18
imp 24648 24652
imp 24653 18
imp 24654 18
imp 20682 24655
imp 24656 18
imp 24657 18
all 24658
imp 24659 18
imp 24660 18
all 24661
imp 24662 18
imp 24663 18
all 24664
imp 24665 18
imp 24666 18
all 24667
imp 24668 18
+ 1622 166
+ 24670 1121
+ 2462 1
+ 24672 1114
= 24671 24673
+ 2482 9
+ 24675 1138
+ 2475 0
+ 24677 1130
= 24676 24678
imp 24679 18
imp 24674 24680
imp 24681 18
imp 24682 18
imp 24669 24683
imp 24684 18
imp 24685 18
imp 1968 24686
imp 24687 18
imp 24688 18
imp 11683 24689
imp 24690 18
imp 24691 18
imp 1108 24692
imp 24693 18
imp 24694 18
imp 24645 24695
imp 24696 18
imp 24697 18
imp 20540 24698
imp 24699 18
imp 24700 18
imp 1664 24701
imp 24702 18
imp 24703 18
imp 24608 24704
imp 24705 18
imp 24706 18
imp 24586 24707
imp 24708 18
imp 24709 18
all 24710
imp 24711 18
imp 24712 18
all 24713
imp 24714 18
imp 24715 18
all 24716
imp 24717 18
imp 24718 18
all 24719
imp 24720 18
imp 24721 18
all 24722
imp 24723 18
imp 24724 18
all 24725
imp 24726 18
imp 24727 18
all 24728
imp 24729 18
imp 24730 18
all 24731
imp 24732 18
imp 24733 18
all 24734
imp 24735 18
imp 24736 18
all 24737
imp 24738 18
imp 24739 18
all 24740
imp 24741 18
imp 24742 18
all 24743
imp 24744 18
imp 24745 18
all 24746
imp 24747 18
imp 24748 18
all 24749
imp 24750 18
imp 24751 18
all 24752
imp 24753 18
imp 24754 18
all 24755
imp 24756 18
imp 24581 24757
imp 24501 24758
imp 18217 24759
imp 9521 24760
imp 10369 24761
imp 1191 24762
imp 1155 24763
imp 1108 24764
imp 24492 24765
imp 3034 24766
imp 24441 24767
imp 18342 24768
imp 24419 24769
all 24770
all 24771
all 24772
all 24773
all 24774
all 24775
all 24776
all 24777
all 24778
all 24779
all 24780
= 3007 24414
imp 23971 18
imp 24782 24783
imp 24784 18
imp 24785 18
+ 893 1670
+ 901 1672
= 24787 24788
+ 905 972
+ 908 970
= 24790 24791
imp 24792 18
imp 24789 24793
imp 24794 18
imp 24795 18
all 24796
imp 24797 18
imp 24798 18
all 24799
imp 24800 18
imp 24801 18
all 24802
imp 24803 18
imp 24804 18
all 24805
imp 24806 18
imp 24807 18
+ 17843 24447
+ 24809 24017
+ 24810 21230
+ 24811 13
+ 17833 24442
+ 24813 24011
+ 24814 21232
+ 24815 14
= 24812 24816
+ 17817 24459
+ 24000 24818
+ 24819 24017
+ 24820 21236
+ 24821 13
+ 17826 24453
+ 24005 24823
+ 24824 24011
+ 24825 21239
+ 24826 13
= 24822 24827
imp 24828 18
imp 24817 24829
imp 24830 18
imp 24831 18
all 24832
imp 24833 18
imp 24834 18
all 24835
imp 24836 18
imp 24837 18
all 24838
imp 24839 18
imp 24840 18
all 24841
imp 24842 18
imp 24843 18
all 24844
imp 24845 18
imp 24846 18
all 24847
imp 24848 18
imp 24849 18
all 24850
imp 24851 18
imp 24852 18
all 24853
imp 24854 18
+ 18632 507
= 24856 18637
imp 24857 18
imp 18629 24858
imp 24859 18
imp 24860 18
imp 18622 24861
imp 24862 18
imp 24863 18
all 24864
imp 24865 18
imp 24866 18
all 24867
imp 24868 18
imp 24869 18
all 24870
imp 24871 18
imp 24872 18
all 24873
imp 24874 18
+ 6939 7002
+ 24876 11550
+ 24877 507
* 14 1624
+ 24879 6992
+ 24880 11553
+ 24881 384
= 24878 24882
+ 11550 24880
+ 24884 11550
+ 24885 512
+ 11553 24876
+ 24887 11553
+ 24888 509
= 24886 24889
imp 24890 18
imp 24883 24891
imp 24892 18
* 1459 239
+ 24894 24526
+ 24895 24183
* 1480 264
+ 24897 24529
+ 24186 1490
+ 24898 24899
+ 24896 24900
+ 9296 24141
* 108 24902
+ 9291 24137
* 110 24904
+ 24903 24905
* 35 2475
+ 24907 7029
+ 8551 24908
+ 24909 24141
* 113 24910
+ 7006 24514
+ 8546 24912
+ 24913 24137
* 114 24914
+ 24911 24915
+ 24906 24916
+ 24901 24917
* 1464 239
+ 24919 24502
+ 24920 24165
* 1482 264
+ 24922 24505
+ 24168 1539
+ 24923 24924
+ 24921 24925
* 110 24902
* 108 24904
+ 24927 24928
* 114 24910
* 113 24914
+ 24930 24931
+ 24929 24932
+ 24926 24933
= 24918 24934
* 1476 239
+ 24936 24560
+ 24125 24937
+ 24938 24183
+ 24127 1561
* 1489 264
+ 24941 24564
+ 24940 24942
+ 24943 24899
+ 24939 24944
* 108 24910
* 110 24914
+ 24946 24947
* 114 24902
* 113 24904
+ 24949 24950
+ 24948 24951
+ 24952 24916
+ 24945 24953
* 1471 239
+ 24955 24542
+ 24149 24956
+ 24957 24165
+ 24151 1587
* 1486 264
+ 24960 24546
+ 24959 24961
+ 24962 24924
+ 24958 24963
* 110 24910
* 108 24914
+ 24965 24966
* 113 24902
* 114 24904
+ 24968 24969
+ 24967 24970
+ 24971 24932
+ 24964 24972
= 24954 24973
imp 24974 18
imp 24935 24975
imp 24976 18
imp 24205 18
imp 2575 24978
imp 24979 18
imp 24980 18
+ 893 6256
+ 901 6353
= 24982 24983
+ 905 1692
+ 908 1690
= 24985 24986
imp 24987 18
imp 24984 24988
imp 24989 18
imp 24990 18
all 24991
imp 24992 18
imp 24993 18
all 24994
imp 24995 18
imp 24996 18
all 24997
imp 24998 18
imp 24999 18
all 25000
imp 25001 18
imp 25002 18
* 166 6741
+ 25004 7326
+ 25005 24246
+ 25006 1707
+ 25007 13
* 1 6741
+ 25009 7310
+ 25010 24241
+ 25011 1723
+ 25012 14
= 25008 25013
* 9 6741
+ 25015 7364
+ 24232 25016
+ 25017 24246
+ 25018 1742
+ 25019 13
* 0 6741
+ 25021 7346
+ 24236 25022
+ 25023 24241
+ 25024 1760
+ 25025 13
= 25020 25026
imp 25027 18
imp 25014 25028
imp 25029 18
imp 25030 18
all 25031
imp 25032 18
imp 25033 18
all 25034
imp 25035 18
imp 25036 18
all 25037
imp 25038 18
imp 25039 18
all 25040
imp 25041 18
imp 25042 18
all 25043
imp 25044 18
imp 25045 18
all 25046
imp 25047 18
imp 25048 18
all 25049
imp 25050 18
imp 25051 18
all 25052
imp 25053 18
+ 21230 1
+ 21232 166
= 25055 25056
+ 21236 0
+ 21239 9
= 25058 25059
imp 25060 18
imp 25057 25061
imp 25062 18
imp 25063 18
imp 21229 25064
imp 25065 18
imp 25066 18
all 25067
imp 25068 18
imp 25069 18
all 25070
imp 25071 18
imp 25072 18
all 25073
imp 25074 18
imp 25075 18
all 25076
imp 25077 18
+ 1624 166
+ 25079 1121
+ 1622 1
+ 25081 1114
= 25080 25082
+ 2462 9
+ 25084 1138
+ 2482 0
+ 25086 1130
= 25085 25087
imp 25088 18
imp 25083 25089
imp 25090 18
imp 25091 18
imp 25078 25092
imp 25093 18
imp 25094 18
imp 1968 25095
imp 25096 18
imp 25097 18
imp 12032 25098
imp 25099 18
imp 25100 18
imp 1108 25101
imp 25102 18
imp 25103 18
imp 25054 25104
imp 25105 18
imp 25106 18
imp 21085 25107
imp 25108 18
imp 25109 18
imp 1664 25110
imp 25111 18
imp 25112 18
imp 25003 25113
imp 25114 18
imp 25115 18
imp 24981 25116
imp 25117 18
imp 25118 18
all 25119
imp 25120 18
imp 25121 18
all 25122
imp 25123 18
imp 25124 18
all 25125
imp 25126 18
imp 25127 18
all 25128
imp 25129 18
imp 25130 18
all 25131
imp 25132 18
imp 25133 18
all 25134
imp 25135 18
imp 25136 18
all 25137
imp 25138 18
imp 25139 18
all 25140
imp 25141 18
imp 25142 18
all 25143
imp 25144 18
imp 25145 18
all 25146
imp 25147 18
imp 25148 18
all 25149
imp 25150 18
imp 25151 18
all 25152
imp 25153 18
imp 25154 18
all 25155
imp 25156 18
imp 25157 18
all 25158
imp 25159 18
imp 25160 18
all 25161
imp 25162 18
imp 25163 18
all 25164
imp 25165 18
imp 24977 25166
imp 24893 25167
imp 24875 25168
imp 18599 25169
imp 10690 25170
imp 1191 25171
imp 1155 25172
imp 1108 25173
imp 24855 25174
imp 18390 25175
imp 24808 25176
imp 18411 25177
imp 24786 25178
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
imp 24415 18
imp 3008 25192
imp 25193 18
imp 25194 18
+ 893 1672
+ 901 1665
= 25196 25197
+ 905 970
+ 908 1670
= 25199 25200
imp 25201 18
imp 25198 25202
imp 25203 18
imp 25204 18
all 25205
imp 25206 18
imp 25207 18
all 25208
imp 25209 18
imp 25210 18
all 25211
imp 25212 18
imp 25213 18
all 25214
imp 25215 18
imp 25216 18
+ 17834 24460
+ 25218 21830
+ 25219 13
+ 17844 24454
+ 25221 21832
+ 25222 14
= 25220 25223
+ 24443 17827
+ 25225 24460
+ 25226 21836
+ 25227 13
+ 24448 17818
+ 25229 24454
+ 25230 21839
+ 25231 13
= 25228 25232
imp 25233 18
imp 25224 25234
imp 25235 18
imp 25236 18
all 25237
imp 25238 18
imp 25239 18
all 25240
imp 25241 18
imp 25242 18
all 25243
imp 25244 18
imp 25245 18
all 25246
imp 25247 18
imp 25248 18
all 25249
imp 25250 18
imp 25251 18
all 25252
imp 25253 18
imp 25254 18
all 25255
imp 25256 18
imp 25257 18
all 25258
imp 25259 18
+ 19396 507
+ 19400 384
= 25261 25262
imp 25263 18
imp 19393 25264
imp 25265 18
imp 25266 18
imp 19386 25267
imp 25268 18
imp 25269 18
all 25270
imp 25271 18
imp 25272 18
all 25273
imp 25274 18
imp 25275 18
all 25276
imp 25277 18
imp 25278 18
all 25279
imp 25280 18
+ 6957 24879
+ 25282 6994
+ 25283 384
* 14 1617
+ 25285 6939
+ 25286 7004
+ 25287 394
= 25284 25288
+ 6994 25286
+ 25290 6994
+ 25291 509
+ 7004 25282
+ 25293 7004
+ 25294 507
= 25292 25295
imp 25296 18
imp 25289 25297
imp 25298 18
* 1459 237
+ 25300 24919
+ 25301 24561
* 1480 262
+ 25303 24922
+ 25304 1491
+ 25302 25305
+ 9650 24519
* 108 25307
+ 9645 24515
* 110 25309
+ 25308 25310
* 35 2482
+ 25312 7006
+ 8942 25313
+ 25314 24519
* 113 25315
+ 6995 24907
+ 8937 25317
+ 25318 24515
* 114 25319
+ 25316 25320
+ 25311 25321
+ 25306 25322
* 1464 237
+ 25324 24894
+ 25325 24543
* 1482 262
+ 25327 24897
+ 25328 1540
+ 25326 25329
* 110 25307
* 108 25309
+ 25331 25332
* 114 25315
* 113 25319
+ 25334 25335
+ 25333 25336
+ 25330 25337
= 25323 25338
* 1476 237
+ 25340 24955
+ 24503 25341
+ 25342 24561
* 1489 262
+ 25344 24960
+ 1562 25345
+ 25346 1491
+ 25343 25347
* 108 25315
* 110 25319
+ 25349 25350
* 114 25307
* 113 25309
+ 25352 25353
+ 25351 25354
+ 25355 25321
+ 25348 25356
* 1471 237
+ 25358 24936
+ 24527 25359
+ 25360 24543
* 1486 262
+ 25362 24941
+ 1588 25363
+ 25364 1540
+ 25361 25365
* 110 25315
* 108 25319
+ 25367 25368
* 113 25307
* 114 25309
+ 25370 25371
+ 25369 25372
+ 25373 25336
+ 25366 25374
= 25357 25375
imp 25376 18
imp 25339 25377
imp 25378 18
imp 24582 18
imp 7733 25380
imp 25381 18
imp 25382 18
+ 893 6353
+ 901 6450
= 25384 25385
+ 905 1690
+ 908 6256
= 25387 25388
imp 25389 18
imp 25386 25390
imp 25391 18
imp 25392 18
all 25393
imp 25394 18
imp 25395 18
all 25396
imp 25397 18
imp 25398 18
all 25399
imp 25400 18
imp 25401 18
all 25402
imp 25403 18
imp 25404 18
* 166 6838
+ 25406 25009
+ 25407 7366
+ 25408 1707
+ 25409 13
* 1 6838
+ 25411 25004
+ 25412 7348
+ 25413 1723
+ 25414 14
= 25410 25415
* 9 6838
+ 25417 25021
+ 7312 25418
+ 25419 7366
+ 25420 1742
+ 25421 13
* 0 6838
+ 25423 25015
+ 7328 25424
+ 25425 7348
+ 25426 1760
+ 25427 13
= 25422 25428
imp 25429 18
imp 25416 25430
imp 25431 18
imp 25432 18
all 25433
imp 25434 18
imp 25435 18
all 25436
imp 25437 18
imp 25438 18
all 25439
imp 25440 18
imp 25441 18
all 25442
imp 25443 18
imp 25444 18
all 25445
imp 25446 18
imp 25447 18
all 25448
imp 25449 18
imp 25450 18
all 25451
imp 25452 18
imp 25453 18
all 25454
imp 25455 18
+ 12253 1619
= 25457 12259
imp 25458 18
imp 12249 25459
imp 25460 18
imp 25461 18
imp 12240 25462
imp 25463 18
imp 25464 18
all 25465
imp 25466 18
imp 25467 18
all 25468
imp 25469 18
imp 25470 18
all 25471
imp 25472 18
imp 25473 18
all 25474
imp 25475 18
+ 21830 1
+ 21832 166
= 25477 25478
+ 21836 0
+ 21839 9
= 25480 25481
imp 25482 18
imp 25479 25483
imp 25484 18
imp 25485 18
imp 21829 25486
imp 25487 18
imp 25488 18
all 25489
imp 25490 18
imp 25491 18
all 25492
imp 25493 18
imp 25494 18
all 25495
imp 25496 18
imp 25497 18
all 25498
imp 25499 18
+ 1617 166
+ 25501 1121
+ 1624 1
+ 25503 1114
= 25502 25504
+ 1622 9
+ 25506 1138
+ 2462 0
+ 25508 1130
= 25507 25509
imp 25510 18
imp 25505 25511
imp 25512 18
imp 25513 18
imp 25500 25514
imp 25515 18
imp 25516 18
imp 1968 25517
imp 25518 18
imp 25519 18
imp 25476 25520
imp 25521 18
imp 25522 18
imp 1108 25523
imp 25524 18
imp 25525 18
imp 25456 25526
imp 25527 18
imp 25528 18
imp 21691 25529
imp 25530 18
imp 25531 18
imp 1664 25532
imp 25533 18
imp 25534 18
imp 25405 25535
imp 25536 18
imp 25537 18
imp 25383 25538
imp 25539 18
imp 25540 18
all 25541
imp 25542 18
imp 25543 18
all 25544
imp 25545 18
imp 25546 18
all 25547
imp 25548 18
imp 25549 18
all 25550
imp 25551 18
imp 25552 18
all 25553
imp 25554 18
imp 25555 18
all 25556
imp 25557 18
imp 25558 18
all 25559
imp 25560 18
imp 25561 18
all 25562
imp 25563 18
imp 25564 18
all 25565
imp 25566 18
imp 25567 18
all 25568
imp 25569 18
imp 25570 18
all 25571
imp 25572 18
imp 25573 18
all 25574
imp 25575 18
imp 25576 18
all 25577
imp 25578 18
imp 25579 18
all 25580
imp 25581 18
imp 25582 18
all 25583
imp 25584 18
imp 25585 18
all 25586
imp 25587 18
imp 25379 25588
imp 25299 25589
imp 25281 25590
imp 19364 25591
imp 11001 25592
imp 1191 25593
imp 1155 25594
imp 1108 25595
imp 25260 25596
imp 19166 25597
imp 25217 25598
imp 19187 25599
imp 25195 25600
all 25601
all 25602
all 25603
all 25604
all 25605
all 25606
all 25607
all 25608
all 25609
all 25610
all 25611
all 25612
all 25613
imp 24782 18
imp 18868 25615
imp 25616 18
imp 25617 18
imp 1689 18
+ 18929 24823
+ 25620 983
+ 25621 13
+ 18936 24818
+ 25623 996
+ 25624 14
= 25622 25625
+ 24809 18924
+ 25627 24823
+ 25628 1012
+ 25629 13
+ 24813 18918
+ 25631 24818
+ 25632 1027
+ 25633 13
= 25630 25634
imp 25635 18
imp 25626 25636
imp 25637 18
imp 25638 18
all 25639
imp 25640 18
imp 25641 18
all 25642
imp 25643 18
imp 25644 18
all 25645
imp 25646 18
imp 25647 18
all 25648
imp 25649 18
imp 25650 18
all 25651
imp 25652 18
imp 25653 18
all 25654
imp 25655 18
imp 25656 18
all 25657
imp 25658 18
imp 25659 18
all 25660
imp 25661 18
= 1380 20076
imp 25663 1409
imp 25664 18
imp 25665 18
imp 1372 25666
imp 25667 18
imp 25668 18
all 25669
imp 25670 18
imp 25671 18
all 25672
imp 25673 18
imp 25674 18
all 25675
imp 25676 18
imp 25677 18
all 25678
imp 25679 18
+ 6955 25285
+ 25681 24876
+ 25682 394
* 14 1619
+ 25684 6957
+ 25685 24880
+ 25686 364
= 25683 25687
+ 24876 25685
+ 25689 24876
+ 25690 507
+ 24880 25681
+ 25692 24880
+ 25693 384
= 25691 25694
imp 25695 18
imp 25688 25696
imp 25697 18
* 1459 234
+ 25699 25324
+ 25700 24956
* 1480 259
+ 25702 1483
+ 25703 1491
+ 25701 25704
+ 9999 24912
* 108 25706
+ 9994 24908
* 110 25708
+ 25707 25709
* 35 2462
+ 25711 6995
+ 9296 25712
+ 25713 24912
* 113 25714
+ 7003 25312
+ 9291 25716
+ 25717 24908
* 114 25718
+ 25715 25719
+ 25710 25720
+ 25705 25721
* 1464 234
+ 25723 25300
+ 25724 24937
* 1482 259
+ 25726 1536
+ 25727 1540
+ 25725 25728
* 110 25706
* 108 25708
+ 25730 25731
* 114 25714
* 113 25718
+ 25733 25734
+ 25732 25735
+ 25729 25736
= 25722 25737
* 1476 234
+ 25739 25358
+ 24895 25740
+ 25741 24956
* 1489 259
+ 25743 1564
+ 1562 25744
+ 25745 1491
+ 25742 25746
* 108 25714
* 110 25718
+ 25748 25749
* 114 25706
* 113 25708
+ 25751 25752
+ 25750 25753
+ 25754 25720
+ 25747 25755
* 1471 234
+ 25757 25340
+ 24920 25758
+ 25759 24937
* 1486 259
+ 25761 1590
+ 1588 25762
+ 25763 1540
+ 25760 25764
* 110 25714
* 108 25718
+ 25766 25767
* 113 25706
* 114 25708
+ 25769 25770
+ 25768 25771
+ 25772 25735
+ 25765 25773
= 25756 25774
imp 25775 18
imp 25738 25776
imp 25777 18
+ 893 6450
+ 901 6547
= 25779 25780
+ 905 6256
+ 908 6353
= 25782 25783
imp 25784 18
imp 25781 25785
imp 25786 18
imp 25787 18
all 25788
imp 25789 18
imp 25790 18
all 25791
imp 25792 18
imp 25793 18
all 25794
imp 25795 18
imp 25796 18
all 25797
imp 25798 18
imp 25799 18
* 166 6945
+ 25801 25411
+ 25802 25022
+ 25803 1707
+ 25804 13
* 1 6945
+ 25806 25406
+ 25807 25016
+ 25808 1723
+ 25809 14
= 25805 25810
* 9 6945
+ 25812 25423
+ 25005 25813
+ 25814 25022
+ 25815 1742
+ 25816 13
* 0 6945
+ 25818 25417
+ 25010 25819
+ 25820 25016
+ 25821 1760
+ 25822 13
= 25817 25823
imp 25824 18
imp 25811 25825
imp 25826 18
imp 25827 18
all 25828
imp 25829 18
imp 25830 18
all 25831
imp 25832 18
imp 25833 18
all 25834
imp 25835 18
imp 25836 18
all 25837
imp 25838 18
imp 25839 18
all 25840
imp 25841 18
imp 25842 18
all 25843
imp 25844 18
imp 25845 18
all 25846
imp 25847 18
imp 25848 18
all 25849
imp 25850 18
+ 12503 1697
+ 12508 1695
= 25852 25853
imp 25854 18
imp 12499 25855
imp 25856 18
imp 25857 18
imp 12490 25858
imp 25859 18
imp 25860 18
all 25861
imp 25862 18
imp 25863 18
all 25864
imp 25865 18
imp 25866 18
all 25867
imp 25868 18
imp 25869 18
all 25870
imp 25871 18
+ 983 1
+ 996 166
= 25873 25874
+ 1012 0
+ 1027 9
= 25876 25877
imp 25878 18
imp 25875 25879
imp 25880 18
imp 25881 18
imp 1309 25882
imp 25883 18
imp 25884 18
all 25885
imp 25886 18
imp 25887 18
all 25888
imp 25889 18
imp 25890 18
all 25891
imp 25892 18
imp 25893 18
all 25894
imp 25895 18
+ 1619 166
+ 25897 1121
+ 1617 1
+ 25899 1114
= 25898 25900
+ 1624 9
+ 25902 1138
+ 1622 0
+ 25904 1130
= 25903 25905
imp 25906 18
imp 25901 25907
imp 25908 18
imp 25909 18
imp 25896 25910
imp 25911 18
imp 25912 18
imp 1968 25913
imp 25914 18
imp 25915 18
imp 25872 25916
imp 25917 18
imp 25918 18
imp 1108 25919
imp 25920 18
imp 25921 18
imp 25851 25922
imp 25923 18
imp 25924 18
imp 946 25925
imp 25926 18
imp 25927 18
imp 1664 25928
imp 25929 18
imp 25930 18
imp 25800 25931
imp 25932 18
imp 25933 18
imp 2579 25934
imp 25935 18
imp 25936 18
all 25937
imp 25938 18
imp 25939 18
all 25940
imp 25941 18
imp 25942 18
all 25943
imp 25944 18
imp 25945 18
all 25946
imp 25947 18
imp 25948 18
all 25949
imp 25950 18
imp 25951 18
all 25952
imp 25953 18
imp 25954 18
all 25955
imp 25956 18
imp 25957 18
all 25958
imp 25959 18
imp 25960 18
all 25961
imp 25962 18
imp 25963 18
all 25964
imp 25965 18
imp 25966 18
all 25967
imp 25968 18
imp 25969 18
all 25970
imp 25971 18
imp 25972 18
all 25973
imp 25974 18
imp 25975 18
all 25976
imp 25977 18
imp 25978 18
all 25979
imp 25980 18
imp 25981 18
all 25982
imp 25983 18
imp 25778 25984
imp 25698 25985
imp 25680 25986
imp 20074 25987
imp 11351 25988
imp 1191 25989
imp 1155 25990
imp 1108 25991
imp 25662 25992
imp 969 25993
imp 25619 25994
imp 19901 25995
imp 25618 25996
all 25997
all 25998
all 25999
all 26000
all 26001
all 26002
all 26003
all 26004
all 26005
all 26006
all 26007
all 26008
all 26009
all 26010
+ 17819 363
+ 26012 13
+ 17828 372
+ 26014 14
= 26013 26015
+ 17839 383
+ 26017 13
+ 17849 393
+ 26019 13
= 26018 26020
imp 26021 18
imp 26016 26022
imp 26023 18
imp 26024 18
all 26025
imp 26026 18
imp 26027 18
all 26028
imp 26029 18
imp 26030 18
all 26031
imp 26032 18
imp 26033 18
all 26034
imp 26035 18
imp 26036 18
all 26037
imp 26038 18
imp 26039 18
all 26040
imp 26041 18
imp 26042 18
all 26043
imp 26044 18
imp 26045 18
all 26046
imp 26047 18
+ 20684 394
+ 20687 364
= 26049 26050
+ 20692 507
+ 20696 384
= 26052 26053
imp 26054 18
imp 26051 26055
imp 26056 18
imp 26057 18
imp 20682 26058
imp 26059 18
imp 26060 18
all 26061
imp 26062 18
imp 26063 18
all 26064
imp 26065 18
imp 26066 18
all 26067
imp 26068 18
imp 26069 18
all 26070
imp 26071 18
+ 6935 25684
+ 26073 25282
+ 26074 364
* 14 1697
+ 26076 6955
+ 26077 25286
+ 26078 373
= 26075 26079
+ 25282 26077
+ 26081 25282
+ 26082 384
+ 25286 26073
+ 26084 25286
+ 26085 394
= 26083 26086
imp 26087 18
imp 26080 26088
imp 26089 18
* 1459 232
+ 26091 25723
+ 26092 25359
+ 26093 1492
+ 10315 25317
* 108 26095
+ 10310 25313
* 110 26097
+ 26096 26098
* 35 1622
+ 26100 7003
+ 9650 26101
+ 26102 25317
* 113 26103
+ 6992 25711
+ 9645 26105
+ 26106 25313
* 114 26107
+ 26104 26108
+ 26099 26109
+ 26094 26110
* 1464 232
+ 26112 25699
+ 26113 25341
+ 26114 1541
* 110 26095
* 108 26097
+ 26116 26117
* 114 26103
* 113 26107
+ 26119 26120
+ 26118 26121
+ 26115 26122
= 26111 26123
* 1476 232
+ 26125 25757
+ 25301 26126
+ 26127 25359
+ 26128 1567
* 108 26103
* 110 26107
+ 26130 26131
* 114 26095
* 113 26097
+ 26133 26134
+ 26132 26135
+ 26136 26109
+ 26129 26137
* 1471 232
+ 26139 25739
+ 25325 26140
+ 26141 25341
+ 26142 1593
* 110 26103
* 108 26107
+ 26144 26145
* 113 26095
* 114 26097
+ 26147 26148
+ 26146 26149
+ 26150 26121
+ 26143 26151
= 26138 26152
imp 26153 18
imp 26124 26154
imp 26155 18
+ 893 6547
+ 901 6644
= 26157 26158
+ 905 6353
+ 908 6450
= 26160 26161
imp 26162 18
imp 26159 26163
imp 26164 18
imp 26165 18
all 26166
imp 26167 18
imp 26168 18
all 26169
imp 26170 18
imp 26171 18
all 26172
imp 26173 18
imp 26174 18
all 26175
imp 26176 18
imp 26177 18
* 166 6943
+ 26179 25806
+ 26180 25424
+ 26181 1707
+ 26182 13
* 1 6943
+ 26184 25801
+ 26185 25418
+ 26186 1723
+ 26187 14
= 26183 26188
* 9 6943
+ 26190 25818
+ 25407 26191
+ 26192 25424
+ 26193 1742
+ 26194 13
* 0 6943
+ 26196 25812
+ 25412 26197
+ 26198 25418
+ 26199 1760
+ 26200 13
= 26195 26201
imp 26202 18
imp 26189 26203
imp 26204 18
imp 26205 18
all 26206
imp 26207 18
imp 26208 18
all 26209
imp 26210 18
imp 26211 18
all 26212
imp 26213 18
imp 26214 18
all 26215
imp 26216 18
imp 26217 18
all 26218
imp 26219 18
imp 26220 18
all 26221
imp 26222 18
imp 26223 18
all 26224
imp 26225 18
imp 26226 18
all 26227
imp 26228 18
+ 12744 1690
= 26230 12749
+ 12754 1695
+ 12759 1692
= 26232 26233
imp 26234 18
imp 26231 26235
imp 26236 18
imp 26237 18
imp 12741 26238
imp 26239 18
imp 26240 18
all 26241
imp 26242 18
imp 26243 18
all 26244
imp 26245 18
imp 26246 18
all 26247
imp 26248 18
imp 26249 18
all 26250
imp 26251 18
+ 363 1
+ 372 166
= 26253 26254
+ 383 0
+ 393 9
= 26256 26257
imp 26258 18
imp 26255 26259
imp 26260 18
imp 26261 18
imp 356 26262
imp 26263 18
imp 26264 18
all 26265
imp 26266 18
imp 26267 18
all 26268
imp 26269 18
imp 26270 18
all 26271
imp 26272 18
imp 26273 18
all 26274
imp 26275 18
+ 1697 166
+ 26277 1121
+ 1619 1
+ 26279 1114
= 26278 26280
+ 1617 9
+ 26282 1138
+ 1624 0
+ 26284 1130
= 26283 26285
imp 26286 18
imp 26281 26287
imp 26288 18
imp 26289 18
imp 26276 26290
imp 26291 18
imp 26292 18
imp 1968 26293
imp 26294 18
imp 26295 18
imp 26252 26296
imp 26297 18
imp 26298 18
imp 1108 26299
imp 26300 18
imp 26301 18
imp 26229 26302
imp 26303 18
imp 26304 18
imp 22659 26305
imp 26306 18
imp 26307 18
imp 1664 26308
imp 26309 18
imp 26310 18
imp 26178 26311
imp 26312 18
imp 26313 18
imp 7737 26314
imp 26315 18
imp 26316 18
all 26317
imp 26318 18
imp 26319 18
all 26320
imp 26321 18
imp 26322 18
all 26323
imp 26324 18
imp 26325 18
all 26326
imp 26327 18
imp 26328 18
all 26329
imp 26330 18
imp 26331 18
all 26332
imp 26333 18
imp 26334 18
all 26335
imp 26336 18
imp 26337 18
all 26338
imp 26339 18
imp 26340 18
all 26341
imp 26342 18
imp 26343 18
all 26344
imp 26345 18
imp 26346 18
all 26347
imp 26348 18
imp 26349 18
all 26350
imp 26351 18
imp 26352 18
all 26353
imp 26354 18
imp 26355 18
all 26356
imp 26357 18
imp 26358 18
all 26359
imp 26360 18
imp 26361 18
all 26362
imp 26363 18
imp 26156 26364
imp 26090 26365
imp 26072 26366
imp 7166 26367
imp 11683 26368
imp 1191 26369
imp 1155 26370
imp 1108 26371
imp 26048 26372
imp 20541 26373
imp 17812 26374
imp 3077 26375
imp 3012 26376
all 26377
all 26378
all 26379
all 26380
all 26381
all 26382
all 26383
all 26384
all 26385
all 26386
all 26387
all 26388
all 26389
all 26390
all 26391
+ 18919 8355
+ 26393 13
+ 18925 8357
+ 26395 14
= 26394 26396
+ 18933 8361
+ 26398 13
+ 18940 8364
+ 26400 13
= 26399 26401
imp 26402 18
imp 26397 26403
imp 26404 18
imp 26405 18
all 26406
imp 26407 18
imp 26408 18
all 26409
imp 26410 18
imp 26411 18
all 26412
imp 26413 18
imp 26414 18
all 26415
imp 26416 18
imp 26417 18
all 26418
imp 26419 18
imp 26420 18
all 26421
imp 26422 18
imp 26423 18
all 26424
imp 26425 18
imp 26426 18
all 26427
imp 26428 18
+ 7809 373
= 26430 7815
imp 26431 18
imp 7805 26432
imp 26433 18
imp 26434 18
imp 7796 26435
imp 26436 18
imp 26437 18
all 26438
imp 26439 18
imp 26440 18
all 26441
imp 26442 18
imp 26443 18
all 26444
imp 26445 18
imp 26446 18
all 26447
imp 26448 18
+ 21230 394
+ 21232 364
= 26450 26451
+ 21236 507
+ 21239 384
= 26453 26454
imp 26455 18
imp 26452 26456
imp 26457 18
imp 26458 18
imp 21229 26459
imp 26460 18
imp 26461 18
all 26462
imp 26463 18
imp 26464 18
all 26465
imp 26466 18
imp 26467 18
all 26468
imp 26469 18
imp 26470 18
all 26471
imp 26472 18
+ 11953 26076
+ 26474 25681
+ 26475 373
* 14 1695
+ 26477 6935
+ 26478 25685
+ 26479 278
= 26476 26480
+ 25681 26478
+ 26482 25681
+ 26483 394
+ 25685 26474
+ 26485 25685
+ 26486 364
= 26484 26487
imp 26488 18
imp 26481 26489
imp 26490 18
* 1459 975
+ 26492 26112
+ 25757 1477
+ 26493 26494
+ 26495 1492
+ 10626 25716
* 108 26497
+ 10621 25712
* 110 26499
+ 26498 26500
* 35 1624
+ 26502 6992
+ 9999 26503
+ 26504 25716
* 113 26505
+ 6939 26100
+ 9994 26507
+ 26508 25712
* 114 26509
+ 26506 26510
+ 26501 26511
+ 26496 26512
* 1464 975
+ 26514 26091
+ 25739 1532
+ 26515 26516
+ 26517 1541
* 110 26497
* 108 26499
+ 26519 26520
* 114 26505
* 113 26509
+ 26522 26523
+ 26521 26524
+ 26518 26525
= 26513 26526
+ 25699 1553
* 1476 975
+ 26529 26139
+ 26528 26530
+ 26531 26494
+ 26532 1567
* 108 26505
* 110 26509
+ 26534 26535
* 114 26497
* 113 26499
+ 26537 26538
+ 26536 26539
+ 26540 26511
+ 26533 26541
+ 25723 1579
* 1471 975
+ 26544 26125
+ 26543 26545
+ 26546 26516
+ 26547 1593
* 110 26505
* 108 26509
+ 26549 26550
* 113 26497
* 114 26499
+ 26552 26553
+ 26551 26554
+ 26555 26524
+ 26548 26556
= 26542 26557
imp 26558 18
imp 26527 26559
imp 26560 18
+ 893 6644
+ 901 6741
= 26562 26563
+ 905 6450
+ 908 6547
= 26565 26566
imp 26567 18
imp 26564 26568
imp 26569 18
imp 26570 18
all 26571
imp 26572 18
imp 26573 18
all 26574
imp 26575 18
imp 26576 18
all 26577
imp 26578 18
imp 26579 18
all 26580
imp 26581 18
imp 26582 18
* 166 6971
+ 26584 26184
+ 26585 25819
+ 26586 1707
+ 26587 13
* 1 6971
+ 26589 26179
+ 26590 25813
+ 26591 1723
+ 26592 14
= 26588 26593
* 9 6971
+ 26595 26196
+ 25802 26596
+ 26597 25819
+ 26598 1742
+ 26599 13
* 0 6971
+ 26601 26190
+ 25807 26602
+ 26603 25813
+ 26604 1760
+ 26605 13
= 26600 26606
imp 26607 18
imp 26594 26608
imp 26609 18
imp 26610 18
all 26611
imp 26612 18
imp 26613 18
all 26614
imp 26615 18
imp 26616 18
all 26617
imp 26618 18
imp 26619 18
all 26620
imp 26621 18
imp 26622 18
all 26623
imp 26624 18
imp 26625 18
all 26626
imp 26627 18
imp 26628 18
all 26629
imp 26630 18
imp 26631 18
all 26632
imp 26633 18
+ 12996 6256
+ 13000 6353
= 26635 26636
+ 13006 285
+ 13011 1690
= 26638 26639
imp 26640 18
imp 26637 26641
imp 26642 18
imp 26643 18
imp 12993 26644
imp 26645 18
imp 26646 18
all 26647
imp 26648 18
imp 26649 18
all 26650
imp 26651 18
imp 26652 18
all 26653
imp 26654 18
imp 26655 18
all 26656
imp 26657 18
+ 8355 1
+ 8357 166
= 26659 26660
+ 8361 0
+ 8364 9
= 26662 26663
imp 26664 18
imp 26661 26665
imp 26666 18
imp 26667 18
imp 8354 26668
imp 26669 18
imp 26670 18
all 26671
imp 26672 18
imp 26673 18
all 26674
imp 26675 18
imp 26676 18
all 26677
imp 26678 18
imp 26679 18
all 26680
imp 26681 18
+ 1695 166
+ 26683 1121
+ 1697 1
+ 26685 1114
= 26684 26686
+ 1619 9
+ 26688 1138
= 26689 2070
imp 26690 18
imp 26687 26691
imp 26692 18
imp 26693 18
imp 26682 26694
imp 26695 18
imp 26696 18
imp 1968 26697
imp 26698 18
imp 26699 18
imp 26658 26700
imp 26701 18
imp 26702 18
imp 1108 26703
imp 26704 18
imp 26705 18
imp 26634 26706
imp 26707 18
imp 26708 18
imp 23092 26709
imp 26710 18
imp 26711 18
imp 1664 26712
imp 26713 18
imp 26714 18
imp 26583 26715
imp 26716 18
imp 26717 18
imp 8131 26718
imp 26719 18
imp 26720 18
all 26721
imp 26722 18
imp 26723 18
all 26724
imp 26725 18
imp 26726 18
all 26727
imp 26728 18
imp 26729 18
all 26730
imp 26731 18
imp 26732 18
all 26733
imp 26734 18
imp 26735 18
all 26736
imp 26737 18
imp 26738 18
all 26739
imp 26740 18
imp 26741 18
all 26742
imp 26743 18
imp 26744 18
all 26745
imp 26746 18
imp 26747 18
all 26748
imp 26749 18
imp 26750 18
all 26751
imp 26752 18
imp 26753 18
all 26754
imp 26755 18
imp 26756 18
all 26757
imp 26758 18
imp 26759 18
all 26760
imp 26761 18
imp 26762 18
all 26763
imp 26764 18
imp 26765 18
all 26766
imp 26767 18
imp 26561 26768
imp 26491 26769
imp 26473 26770
imp 26449 26771
imp 12032 26772
imp 1191 26773
imp 1155 26774
imp 1108 26775
imp 26429 26776
imp 21086 26777
imp 18894 26778
imp 18915 26779
imp 18872 26780
all 26781
all 26782
all 26783
all 26784
all 26785
all 26786
all 26787
all 26788
all 26789
all 26790
all 26791
all 26792
all 26793
all 26794
all 26795
all 26796
+ 19667 8756
+ 26798 13
+ 19672 8759
+ 26800 14
= 26799 26801
+ 19679 8764
+ 26803 13
+ 19685 8768
+ 26805 13
= 26804 26806
imp 26807 18
imp 26802 26808
imp 26809 18
imp 26810 18
all 26811
imp 26812 18
imp 26813 18
all 26814
imp 26815 18
imp 26816 18
all 26817
imp 26818 18
imp 26819 18
all 26820
imp 26821 18
imp 26822 18
all 26823
imp 26824 18
imp 26825 18
all 26826
imp 26827 18
imp 26828 18
all 26829
imp 26830 18
imp 26831 18
all 26832
imp 26833 18
+ 8194 373
+ 8199 278
= 26835 26836
imp 26837 18
imp 8190 26838
imp 26839 18
imp 26840 18
imp 8181 26841
imp 26842 18
imp 26843 18
all 26844
imp 26845 18
imp 26846 18
all 26847
imp 26848 18
imp 26849 18
all 26850
imp 26851 18
imp 26852 18
all 26853
imp 26854 18
+ 21830 394
+ 21832 364
= 26856 26857
+ 21836 507
+ 21839 384
= 26859 26860
imp 26861 18
imp 26858 26862
imp 26863 18
imp 26864 18
imp 21829 26865
imp 26866 18
imp 26867 18
all 26868
imp 26869 18
imp 26870 18
all 26871
imp 26872 18
imp 26873 18
all 26874
imp 26875 18
imp 26876 18
all 26877
imp 26878 18
+ 12202 26477
+ 26880 26073
+ 26881 278
* 14 1692
+ 26883 11953
+ 26884 26077
+ 26885 276
= 26882 26886
+ 26073 26884
+ 26888 26073
+ 26889 364
+ 26077 26880
+ 26891 26077
+ 26892 373
= 26890 26893
imp 26894 18
imp 26887 26895
imp 26896 18
* 1459 972
+ 26898 26514
+ 26899 1478
+ 26900 1492
+ 10941 26105
* 108 26902
+ 10936 26101
* 110 26904
+ 26903 26905
* 35 1617
+ 26907 6939
+ 10315 26908
+ 26909 26105
* 113 26910
+ 6957 26502
+ 10310 26912
+ 26913 26101
* 114 26914
+ 26911 26915
+ 26906 26916
+ 26901 26917
* 1464 972
+ 26919 26492
+ 26920 1533
+ 26921 1541
* 110 26902
* 108 26904
+ 26923 26924
* 114 26910
* 113 26914
+ 26926 26927
+ 26925 26928
+ 26922 26929
= 26918 26930
* 1476 972
+ 26932 26544
+ 1554 26933
+ 26934 1478
+ 26935 1567
* 108 26910
* 110 26914
+ 26937 26938
* 114 26902
* 113 26904
+ 26940 26941
+ 26939 26942
+ 26943 26916
+ 26936 26944
* 1471 972
+ 26946 26529
+ 1580 26947
+ 26948 1533
+ 26949 1593
* 110 26910
* 108 26914
+ 26951 26952
* 113 26902
* 114 26904
+ 26954 26955
+ 26953 26956
+ 26957 26928
+ 26950 26958
= 26945 26959
imp 26960 18
imp 26931 26961
imp 26962 18
+ 893 6741
+ 901 6838
= 26964 26965
+ 905 6547
+ 908 6644
= 26967 26968
imp 26969 18
imp 26966 26970
imp 26971 18
imp 26972 18
all 26973
imp 26974 18
imp 26975 18
all 26976
imp 26977 18
imp 26978 18
all 26979
imp 26980 18
imp 26981 18
all 26982
imp 26983 18
imp 26984 18
* 166 6981
+ 26986 26589
+ 26987 26197
+ 26988 1707
+ 26989 13
* 1 6981
+ 26991 26584
+ 26992 26191
+ 26993 1723
+ 26994 14
= 26990 26995
* 9 6981
+ 26997 26601
+ 26180 26998
+ 26999 26197
+ 27000 1742
+ 27001 13
* 0 6981
+ 27003 26595
+ 26185 27004
+ 27005 26191
+ 27006 1760
+ 27007 13
= 27002 27008
imp 27009 18
imp 26996 27010
imp 27011 18
imp 27012 18
all 27013
imp 27014 18
imp 27015 18
all 27016
imp 27017 18
imp 27018 18
all 27019
imp 27020 18
imp 27021 18
all 27022
imp 27023 18
imp 27024 18
all 27025
imp 27026 18
imp 27027 18
all 27028
imp 27029 18
imp 27030 18
all 27031
imp 27032 18
imp 27033 18
all 27034
imp 27035 18
+ 13244 6353
+ 13248 6450
= 27037 27038
+ 13254 285
+ 13259 239
= 27040 27041
imp 27042 18
imp 27039 27043
imp 27044 18
imp 27045 18
imp 13241 27046
imp 27047 18
imp 27048 18
all 27049
imp 27050 18
imp 27051 18
all 27052
imp 27053 18
imp 27054 18
all 27055
imp 27056 18
imp 27057 18
all 27058
imp 27059 18
+ 8756 1
+ 8759 166
= 27061 27062
+ 8764 0
+ 8768 9
= 27064 27065
imp 27066 18
imp 27063 27067
imp 27068 18
imp 27069 18
imp 8754 27070
imp 27071 18
imp 27072 18
all 27073
imp 27074 18
imp 27075 18
all 27076
imp 27077 18
imp 27078 18
all 27079
imp 27080 18
imp 27081 18
all 27082
imp 27083 18
+ 1692 166
+ 27085 1121
+ 1695 1
+ 27087 1114
= 27086 27088
imp 27089 2072
imp 27090 18
imp 27091 18
imp 27084 27092
imp 27093 18
imp 27094 18
imp 1968 27095
imp 27096 18
imp 27097 18
imp 27060 27098
imp 27099 18
imp 27100 18
imp 1108 27101
imp 27102 18
imp 27103 18
imp 27036 27104
imp 27105 18
imp 27106 18
imp 23557 27107
imp 27108 18
imp 27109 18
imp 1664 27110
imp 27111 18
imp 27112 18
imp 26985 27113
imp 27114 18
imp 27115 18
imp 8530 27116
imp 27117 18
imp 27118 18
all 27119
imp 27120 18
imp 27121 18
all 27122
imp 27123 18
imp 27124 18
all 27125
imp 27126 18
imp 27127 18
all 27128
imp 27129 18
imp 27130 18
all 27131
imp 27132 18
imp 27133 18
all 27134
imp 27135 18
imp 27136 18
all 27137
imp 27138 18
imp 27139 18
all 27140
imp 27141 18
imp 27142 18
all 27143
imp 27144 18
imp 27145 18
all 27146
imp 27147 18
imp 27148 18
all 27149
imp 27150 18
imp 27151 18
all 27152
imp 27153 18
imp 27154 18
all 27155
imp 27156 18
imp 27157 18
all 27158
imp 27159 18
imp 27160 18
all 27161
imp 27162 18
imp 27163 18
all 27164
imp 27165 18
imp 26963 27166
imp 26897 27167
imp 26879 27168
imp 26855 27169
imp 25476 27170
imp 1191 27171
imp 1155 27172
imp 1108 27173
imp 26834 27174
imp 21692 27175
imp 19643 27176
imp 19664 27177
imp 19621 27178
all 27179
all 27180
all 27181
all 27182
all 27183
all 27184
all 27185
all 27186
all 27187
all 27188
all 27189
all 27190
all 27191
all 27192
all 27193
all 27194
all 27195
+ 20317 1235
+ 27197 13
+ 20322 1242
+ 27199 14
= 27198 27200
+ 20329 1251
+ 27202 13
+ 20335 1259
+ 27204 13
= 27203 27205
imp 27206 18
imp 27201 27207
imp 27208 18
imp 27209 18
all 27210
imp 27211 18
imp 27212 18
all 27213
imp 27214 18
imp 27215 18
all 27216
imp 27217 18
imp 27218 18
all 27219
imp 27220 18
imp 27221 18
all 27222
imp 27223 18
imp 27224 18
all 27225
imp 27226 18
imp 27227 18
all 27228
imp 27229 18
imp 27230 18
all 27231
imp 27232 18
+ 8584 276
= 27234 8589
+ 8594 373
+ 8599 278
= 27236 27237
imp 27238 18
imp 27235 27239
imp 27240 18
imp 27241 18
imp 8581 27242
imp 27243 18
imp 27244 18
all 27245
imp 27246 18
imp 27247 18
all 27248
imp 27249 18
imp 27250 18
all 27251
imp 27252 18
imp 27253 18
all 27254
imp 27255 18
+ 983 394
+ 996 364
= 27257 27258
+ 1012 507
+ 1027 384
= 27260 27261
imp 27262 18
imp 27259 27263
imp 27264 18
imp 27265 18
imp 1309 27266
imp 27267 18
imp 27268 18
all 27269
imp 27270 18
imp 27271 18
all 27272
imp 27273 18
imp 27274 18
all 27275
imp 27276 18
imp 27277 18
all 27278
imp 27279 18
+ 12452 26883
+ 27281 26474
+ 27282 276
* 14 1690
+ 27284 12202
+ 27285 26478
+ 27286 273
= 27283 27287
+ 26474 27285
+ 27289 26474
+ 27290 373
+ 26478 27281
+ 27292 26478
+ 27293 278
= 27291 27294
imp 27295 18
imp 27288 27296
imp 27297 18
* 1459 970
+ 27299 1465
+ 27300 1478
+ 27301 1492
+ 11287 26507
* 108 27303
+ 11282 26503
* 110 27305
+ 27304 27306
* 35 1619
+ 27308 6957
+ 10626 27309
+ 27310 26507
* 113 27311
+ 6955 26907
+ 10621 27313
+ 27314 26503
* 114 27315
+ 27312 27316
+ 27307 27317
+ 27302 27318
* 1464 970
+ 27320 1529
+ 27321 1533
+ 27322 1541
* 110 27303
* 108 27305
+ 27324 27325
* 114 27311
* 113 27315
+ 27327 27328
+ 27326 27329
+ 27323 27330
= 27319 27331
* 1476 970
+ 27333 1556
+ 1554 27334
+ 27335 1478
+ 27336 1567
* 108 27311
* 110 27315
+ 27338 27339
* 114 27303
* 113 27305
+ 27341 27342
+ 27340 27343
+ 27344 27317
+ 27337 27345
* 1471 970
+ 27347 1582
+ 1580 27348
+ 27349 1533
+ 27350 1593
* 110 27311
* 108 27315
+ 27352 27353
* 113 27303
* 114 27305
+ 27355 27356
+ 27354 27357
+ 27358 27329
+ 27351 27359
= 27346 27360
imp 27361 18
imp 27332 27362
imp 27363 18
+ 893 6838
+ 901 6945
= 27365 27366
+ 905 6644
+ 908 6741
= 27368 27369
imp 27370 18
imp 27367 27371
imp 27372 18
imp 27373 18
all 27374
imp 27375 18
imp 27376 18
all 27377
imp 27378 18
imp 27379 18
all 27380
imp 27381 18
imp 27382 18
all 27383
imp 27384 18
imp 27385 18
* 166 6942
+ 27387 26991
+ 27388 26602
+ 27389 1707
+ 27390 13
* 1 6942
+ 27392 26986
+ 27393 26596
+ 27394 1723
+ 27395 14
= 27391 27396
* 9 6942
+ 27398 27003
+ 26585 27399
+ 27400 26602
+ 27401 1742
+ 27402 13
* 0 6942
+ 27404 26997
+ 26590 27405
+ 27406 26596
+ 27407 1760
+ 27408 13
= 27403 27409
imp 27410 18
imp 27397 27411
imp 27412 18
imp 27413 18
all 27414
imp 27415 18
imp 27416 18
all 27417
imp 27418 18
imp 27419 18
all 27420
imp 27421 18
imp 27422 18
all 27423
imp 27424 18
imp 27425 18
all 27426
imp 27427 18
imp 27428 18
all 27429
imp 27430 18
imp 27431 18
all 27432
imp 27433 18
imp 27434 18
all 27435
imp 27436 18
+ 13496 237
+ 13500 6547
= 27438 27439
+ 13506 285
+ 13511 239
= 27441 27442
imp 27443 18
imp 27440 27444
imp 27445 18
imp 27446 18
imp 13493 27447
imp 27448 18
imp 27449 18
all 27450
imp 27451 18
imp 27452 18
all 27453
imp 27454 18
imp 27455 18
all 27456
imp 27457 18
imp 27458 18
all 27459
imp 27460 18
+ 1235 1
+ 1242 166
= 27462 27463
+ 1251 0
+ 1259 9
= 27465 27466
imp 27467 18
imp 27464 27468
imp 27469 18
imp 27470 18
imp 1229 27471
imp 27472 18
imp 27473 18
all 27474
imp 27475 18
imp 27476 18
all 27477
imp 27478 18
imp 27479 18
all 27480
imp 27481 18
imp 27482 18
all 27483
imp 27484 18
+ 1690 166
+ 27486 1121
= 27487 2065
imp 27488 2072
imp 27489 18
imp 27490 18
imp 27485 27491
imp 27492 18
imp 27493 18
imp 1968 27494
imp 27495 18
imp 27496 18
imp 27461 27497
imp 27498 18
imp 27499 18
imp 1108 27500
imp 27501 18
imp 27502 18
imp 27437 27503
imp 27504 18
imp 27505 18
imp 23996 27506
imp 27507 18
imp 27508 18
imp 1664 27509
imp 27510 18
imp 27511 18
imp 27386 27512
imp 27513 18
imp 27514 18
imp 8930 27515
imp 27516 18
imp 27517 18
all 27518
imp 27519 18
imp 27520 18
all 27521
imp 27522 18
imp 27523 18
all 27524
imp 27525 18
imp 27526 18
all 27527
imp 27528 18
imp 27529 18
all 27530
imp 27531 18
imp 27532 18
all 27533
imp 27534 18
imp 27535 18
all 27536
imp 27537 18
imp 27538 18
all 27539
imp 27540 18
imp 27541 18
all 27542
imp 27543 18
imp 27544 18
all 27545
imp 27546 18
imp 27547 18
all 27548
imp 27549 18
imp 27550 18
all 27551
imp 27552 18
imp 27553 18
all 27554
imp 27555 18
imp 27556 18
all 27557
imp 27558 18
imp 27559 18
all 27560
imp 27561 18
imp 27562 18
all 27563
imp 27564 18
imp 27364 27565
imp 27298 27566
imp 27280 27567
imp 27256 27568
imp 25872 27569
imp 1191 27570
imp 1155 27571
imp 1108 27572
imp 27233 27573
imp 947 27574
imp 20314 27575
imp 2600 27576
imp 20292 27577
all 27578
all 27579
all 27580
all 27581
all 27582
all 27583
all 27584
all 27585
all 27586
all 27587
all 27588
all 27589
all 27590
all 27591
all 27592
all 27593
all 27594
all 27595
+ 20865 9489
+ 27597 13
+ 20869 9492
+ 27599 14
= 27598 27600
+ 20875 9497
+ 27602 13
+ 20880 9501
+ 27604 13
= 27603 27605
imp 27606 18
imp 27601 27607
imp 27608 18
imp 27609 18
all 27610
imp 27611 18
imp 27612 18
all 27613
imp 27614 18
imp 27615 18
all 27616
imp 27617 18
imp 27618 18
all 27619
imp 27620 18
imp 27621 18
all 27622
imp 27623 18
imp 27624 18
all 27625
imp 27626 18
imp 27627 18
all 27628
imp 27629 18
imp 27630 18
all 27631
imp 27632 18
+ 8973 276
+ 8976 273
= 27634 27635
+ 8981 373
+ 8985 278
= 27637 27638
imp 27639 18
imp 27636 27640
imp 27641 18
imp 27642 18
imp 8971 27643
imp 27644 18
imp 27645 18
all 27646
imp 27647 18
imp 27648 18
all 27649
imp 27650 18
imp 27651 18
all 27652
imp 27653 18
imp 27654 18
all 27655
imp 27656 18
+ 363 394
+ 372 364
= 27658 27659
+ 383 507
+ 393 384
= 27661 27662
imp 27663 18
imp 27660 27664
imp 27665 18
imp 27666 18
imp 356 27667
imp 27668 18
imp 27669 18
all 27670
imp 27671 18
imp 27672 18
all 27673
imp 27674 18
imp 27675 18
all 27676
imp 27677 18
imp 27678 18
all 27679
imp 27680 18
+ 12703 27284
+ 27682 26880
+ 27683 273
* 14 6256
+ 27685 12452
+ 27686 26884
+ 27687 271
= 27684 27688
+ 26880 27686
+ 27690 26880
+ 27691 278
+ 26884 27682
+ 27693 26884
+ 27694 276
= 27692 27695
imp 27696 18
imp 27689 27697
imp 27698 18
+ 11629 26912
* 108 27700
+ 11624 26908
* 110 27702
+ 27701 27703
* 35 1697
+ 27705 6955
+ 10941 27706
+ 27707 26912
* 113 27708
+ 6935 27308
+ 10936 27710
+ 27711 26908
* 114 27712
+ 27709 27713
+ 27704 27714
+ 1493 27715
* 110 27700
* 108 27702
+ 27717 27718
* 114 27708
* 113 27712
+ 27720 27721
+ 27719 27722
+ 1542 27723
= 27716 27724
* 108 27708
* 110 27712
+ 27726 27727
* 114 27700
* 113 27702
+ 27729 27730
+ 27728 27731
+ 27732 27714
+ 1568 27733
* 110 27708
* 108 27712
+ 27735 27736
* 113 27700
* 114 27702
+ 27738 27739
+ 27737 27740
+ 27741 27722
+ 1594 27742
= 27734 27743
imp 27744 18
imp 27725 27745
imp 27746 18
+ 893 6945
+ 901 6943
= 27748 27749
+ 905 6741
+ 908 6838
= 27751 27752
imp 27753 18
imp 27750 27754
imp 27755 18
imp 27756 18
all 27757
imp 27758 18
imp 27759 18
all 27760
imp 27761 18
imp 27762 18
all 27763
imp 27764 18
imp 27765 18
all 27766
imp 27767 18
imp 27768 18
* 166 6961
+ 27770 27392
+ 27771 27004
+ 27772 1707
+ 27773 13
* 1 6961
+ 27775 27387
+ 27776 26998
+ 27777 1723
+ 27778 14
= 27774 27779
* 9 6961
+ 27781 27404
+ 26987 27782
+ 27783 27004
+ 27784 1742
+ 27785 13
* 0 6961
+ 27787 27398
+ 26992 27788
+ 27789 26998
+ 27790 1760
+ 27791 13
= 27786 27792
imp 27793 18
imp 27780 27794
imp 27795 18
imp 27796 18
all 27797
imp 27798 18
imp 27799 18
all 27800
imp 27801 18
imp 27802 18
all 27803
imp 27804 18
imp 27805 18
all 27806
imp 27807 18
imp 27808 18
all 27809
imp 27810 18
imp 27811 18
all 27812
imp 27813 18
imp 27814 18
all 27815
imp 27816 18
imp 27817 18
all 27818
imp 27819 18
+ 13741 237
+ 13745 234
= 27821 27822
+ 13751 285
+ 13756 239
= 27824 27825
imp 27826 18
imp 27823 27827
imp 27828 18
imp 27829 18
imp 13738 27830
imp 27831 18
imp 27832 18
all 27833
imp 27834 18
imp 27835 18
all 27836
imp 27837 18
imp 27838 18
all 27839
imp 27840 18
imp 27841 18
all 27842
imp 27843 18
+ 9489 1
+ 9492 166
= 27845 27846
+ 9497 0
+ 9501 9
= 27848 27849
imp 27850 18
imp 27847 27851
imp 27852 18
imp 27853 18
imp 9487 27854
imp 27855 18
imp 27856 18
all 27857
imp 27858 18
imp 27859 18
all 27860
imp 27861 18
imp 27862 18
all 27863
imp 27864 18
imp 27865 18
all 27866
imp 27867 18
imp 27868 2075
imp 27869 18
imp 27870 18
imp 1968 27871
imp 27872 18
imp 27873 18
imp 27844 27874
imp 27875 18
imp 27876 18
imp 1108 27877
imp 27878 18
imp 27879 18
imp 27820 27880
imp 27881 18
imp 27882 18
imp 24440 27883
imp 27884 18
imp 27885 18
imp 1664 27886
imp 27887 18
imp 27888 18
imp 27769 27889
imp 27890 18
imp 27891 18
imp 245 27892
imp 27893 18
imp 27894 18
all 27895
imp 27896 18
imp 27897 18
all 27898
imp 27899 18
imp 27900 18
all 27901
imp 27902 18
imp 27903 18
all 27904
imp 27905 18
imp 27906 18
all 27907
imp 27908 18
imp 27909 18
all 27910
imp 27911 18
imp 27912 18
all 27913
imp 27914 18
imp 27915 18
all 27916
imp 27917 18
imp 27918 18
all 27919
imp 27920 18
imp 27921 18
all 27922
imp 27923 18
imp 27924 18
all 27925
imp 27926 18
imp 27927 18
all 27928
imp 27929 18
imp 27930 18
all 27931
imp 27932 18
imp 27933 18
all 27934
imp 27935 18
imp 27936 18
all 27937
imp 27938 18
imp 27939 18
all 27940
imp 27941 18
imp 27747 27942
imp 27699 27943
imp 27681 27944
imp 27657 27945
imp 26252 27946
imp 1191 27947
imp 1155 27948
imp 1108 27949
imp 27633 27950
imp 22660 27951
imp 7309 27952
imp 3055 27953
imp 284 27954
all 27955
all 27956
all 27957
all 27958
all 27959
all 27960
all 27961
all 27962
all 27963
all 27964
all 27965
all 27966
all 27967
all 27968
all 27969
all 27970
all 27971
all 27972
all 27973
+ 21452 9842
+ 27975 13
+ 21455 9844
+ 27977 14
= 27976 27978
+ 21460 9848
+ 27980 13
+ 21464 9851
+ 27982 13
= 27981 27983
imp 27984 18
imp 27979 27985
imp 27986 18
imp 27987 18
all 27988
imp 27989 18
imp 27990 18
all 27991
imp 27992 18
imp 27993 18
all 27994
imp 27995 18
imp 27996 18
all 27997
imp 27998 18
imp 27999 18
all 28000
imp 28001 18
imp 28002 18
all 28003
imp 28004 18
imp 28005 18
all 28006
imp 28007 18
imp 28008 18
all 28009
imp 28010 18
+ 13006 271
= 28012 26639
imp 28013 18
imp 26637 28014
imp 28015 18
imp 28016 18
imp 12993 28017
imp 28018 18
imp 28019 18
all 28020
imp 28021 18
imp 28022 18
all 28023
imp 28024 18
imp 28025 18
all 28026
imp 28027 18
imp 28028 18
all 28029
imp 28030 18
+ 9323 276
+ 9325 273
= 28032 28033
+ 9329 373
+ 9332 278
= 28035 28036
imp 28037 18
imp 28034 28038
imp 28039 18
imp 28040 18
imp 9322 28041
imp 28042 18
imp 28043 18
all 28044
imp 28045 18
imp 28046 18
all 28047
imp 28048 18
imp 28049 18
all 28050
imp 28051 18
imp 28052 18
all 28053
imp 28054 18
+ 8355 394
+ 8357 364
= 28056 28057
+ 8361 507
+ 8364 384
= 28059 28060
imp 28061 18
imp 28058 28062
imp 28063 18
imp 28064 18
imp 8354 28065
imp 28066 18
imp 28067 18
all 28068
imp 28069 18
imp 28070 18
all 28071
imp 28072 18
imp 28073 18
all 28074
imp 28075 18
imp 28076 18
all 28077
imp 28078 18
+ 12955 27685
+ 28080 27281
+ 28081 271
* 14 6353
+ 28083 12703
+ 28084 27285
+ 28085 264
= 28082 28086
+ 27281 28084
+ 28088 27281
+ 28089 276
+ 27285 28080
+ 28091 27285
+ 28092 273
= 28090 28093
imp 28094 18
imp 28087 28095
imp 28096 18
+ 6955 1498
+ 11965 28098
* 108 28099
+ 27308 1506
+ 11960 28101
* 110 28102
+ 28100 28103
+ 11286 1506
* 35 1695
+ 28106 6935
+ 28105 28107
+ 28108 28098
* 113 28109
+ 6955 1518
+ 11953 27705
+ 28111 28112
+ 28113 28101
* 114 28114
+ 28110 28115
+ 28104 28116
+ 1493 28117
* 110 28099
* 108 28102
+ 28119 28120
* 114 28109
* 113 28114
+ 28122 28123
+ 28121 28124
+ 1542 28125
= 28118 28126
* 108 28109
* 110 28114
+ 28128 28129
* 114 28099
* 113 28102
+ 28131 28132
+ 28130 28133
+ 28134 28116
+ 1568 28135
* 110 28109
* 108 28114
+ 28137 28138
* 113 28099
* 114 28102
+ 28140 28141
+ 28139 28142
+ 28143 28124
+ 1594 28144
= 28136 28145
imp 28146 18
imp 28127 28147
imp 28148 18
+ 893 6943
+ 901 6971
= 28150 28151
+ 905 6838
+ 908 6945
= 28153 28154
imp 28155 18
imp 28152 28156
imp 28157 18
imp 28158 18
all 28159
imp 28160 18
imp 28161 18
all 28162
imp 28163 18
imp 28164 18
all 28165
imp 28166 18
imp 28167 18
all 28168
imp 28169 18
imp 28170 18
* 166 10597
+ 28172 27775
+ 28173 27405
+ 28174 1707
+ 28175 13
* 1 10597
+ 28177 27770
+ 28178 27399
+ 28179 1723
+ 28180 14
= 28176 28181
* 9 10597
+ 28183 27787
+ 27388 28184
+ 28185 27405
+ 28186 1742
+ 28187 13
* 0 10597
+ 28189 27781
+ 27393 28190
+ 28191 27399
+ 28192 1760
+ 28193 13
= 28188 28194
imp 28195 18
imp 28182 28196
imp 28197 18
imp 28198 18
all 28199
imp 28200 18
imp 28201 18
all 28202
imp 28203 18
imp 28204 18
all 28205
imp 28206 18
imp 28207 18
all 28208
imp 28209 18
imp 28210 18
all 28211
imp 28212 18
imp 28213 18
all 28214
imp 28215 18
imp 28216 18
all 28217
imp 28218 18
imp 28219 18
all 28220
imp 28221 18
+ 13986 237
+ 13990 234
= 28223 28224
+ 13996 285
+ 14001 239
= 28226 28227
imp 28228 18
imp 28225 28229
imp 28230 18
imp 28231 18
imp 13983 28232
imp 28233 18
imp 28234 18
all 28235
imp 28236 18
imp 28237 18
all 28238
imp 28239 18
imp 28240 18
all 28241
imp 28242 18
imp 28243 18
all 28244
imp 28245 18
+ 9842 1
+ 9844 166
= 28247 28248
+ 9848 0
+ 9851 9
= 28250 28251
imp 28252 18
imp 28249 28253
imp 28254 18
imp 28255 18
imp 9841 28256
imp 28257 18
imp 28258 18
all 28259
imp 28260 18
imp 28261 18
all 28262
imp 28263 18
imp 28264 18
all 28265
imp 28266 18
imp 28267 18
all 28268
imp 28269 18
imp 28270 2075
imp 28271 18
imp 28272 18
imp 1968 28273
imp 28274 18
imp 28275 18
imp 28246 28276
imp 28277 18
imp 28278 18
imp 1108 28279
imp 28280 18
imp 28281 18
imp 28222 28282
imp 28283 18
imp 28284 18
imp 24807 28285
imp 28286 18
imp 28287 18
imp 1664 28288
imp 28289 18
imp 28290 18
imp 28171 28291
imp 28292 18
imp 28293 18
imp 9632 28294
imp 28295 18
imp 28296 18
all 28297
imp 28298 18
imp 28299 18
all 28300
imp 28301 18
imp 28302 18
all 28303
imp 28304 18
imp 28305 18
all 28306
imp 28307 18
imp 28308 18
all 28309
imp 28310 18
imp 28311 18
all 28312
imp 28313 18
imp 28314 18
all 28315
imp 28316 18
imp 28317 18
all 28318
imp 28319 18
imp 28320 18
all 28321
imp 28322 18
imp 28323 18
all 28324
imp 28325 18
imp 28326 18
all 28327
imp 28328 18
imp 28329 18
all 28330
imp 28331 18
imp 28332 18
all 28333
imp 28334 18
imp 28335 18
all 28336
imp 28337 18
imp 28338 18
all 28339
imp 28340 18
imp 28341 18
all 28342
imp 28343 18
imp 28149 28344
imp 28097 28345
imp 28079 28346
imp 28055 28347
imp 28031 28348
imp 1191 28349
imp 1155 28350
imp 1108 28351
imp 28011 28352
imp 23093 28353
imp 21430 28354
imp 21451 28355
imp 21408 28356
all 28357
all 28358
all 28359
all 28360
all 28361
all 28362
all 28363
all 28364
all 28365
all 28366
all 28367
all 28368
all 28369
all 28370
all 28371
all 28372
all 28373
all 28374
all 28375
all 28376
+ 22047 10164
+ 28378 13
+ 22050 10166
+ 28380 14
= 28379 28381
+ 22055 10170
+ 28383 13
+ 22059 10173
+ 28385 13
= 28384 28386
imp 28387 18
imp 28382 28388
imp 28389 18
imp 28390 18
all 28391
imp 28392 18
imp 28393 18
all 28394
imp 28395 18
imp 28396 18
all 28397
imp 28398 18
imp 28399 18
all 28400
imp 28401 18
imp 28402 18
all 28403
imp 28404 18
imp 28405 18
all 28406
imp 28407 18
imp 28408 18
all 28409
imp 28410 18
imp 28411 18
all 28412
imp 28413 18
+ 13254 271
+ 13259 264
= 28415 28416
imp 28417 18
imp 27039 28418
imp 28419 18
imp 28420 18
imp 13241 28421
imp 28422 18
imp 28423 18
all 28424
imp 28425 18
imp 28426 18
all 28427
imp 28428 18
imp 28429 18
all 28430
imp 28431 18
imp 28432 18
all 28433
imp 28434 18
+ 9678 276
+ 9680 273
= 28436 28437
+ 9684 373
+ 9687 278
= 28439 28440
imp 28441 18
imp 28438 28442
imp 28443 18
imp 28444 18
imp 9677 28445
imp 28446 18
imp 28447 18
all 28448
imp 28449 18
imp 28450 18
all 28451
imp 28452 18
imp 28453 18
all 28454
imp 28455 18
imp 28456 18
all 28457
imp 28458 18
+ 8756 394
+ 8759 364
= 28460 28461
+ 8764 507
+ 8768 384
= 28463 28464
imp 28465 18
imp 28462 28466
imp 28467 18
imp 28468 18
imp 8754 28469
imp 28470 18
imp 28471 18
all 28472
imp 28473 18
imp 28474 18
all 28475
imp 28476 18
imp 28477 18
all 28478
imp 28479 18
imp 28480 18
all 28481
imp 28482 18
+ 13203 28083
+ 28484 27682
+ 28485 264
* 14 6450
+ 28487 12955
+ 28488 27686
+ 28489 262
= 28486 28490
+ 27682 28488
+ 28492 27682
+ 28493 273
+ 27686 28484
+ 28495 27686
+ 28496 271
= 28494 28497
imp 28498 18
imp 28491 28499
imp 28500 18
+ 12214 1499
* 108 28502
+ 12209 1507
* 110 28504
+ 28503 28505
* 35 1692
+ 28507 11953
+ 1512 28508
+ 28509 1499
* 113 28510
+ 12202 28106
+ 1519 28512
+ 28513 1507
* 114 28514
+ 28511 28515
+ 28506 28516
+ 1493 28517
* 110 28502
* 108 28504
+ 28519 28520
* 114 28510
* 113 28514
+ 28522 28523
+ 28521 28524
+ 1542 28525
= 28518 28526
* 108 28510
* 110 28514
+ 28528 28529
* 114 28502
* 113 28504
+ 28531 28532
+ 28530 28533
+ 28534 28516
+ 1568 28535
* 110 28510
* 108 28514
+ 28537 28538
* 113 28502
* 114 28504
+ 28540 28541
+ 28539 28542
+ 28543 28524
+ 1594 28544
= 28536 28545
imp 28546 18
imp 28527 28547
imp 28548 18
+ 893 6971
+ 901 6981
= 28550 28551
+ 905 6945
+ 908 6943
= 28553 28554
imp 28555 18
imp 28552 28556
imp 28557 18
imp 28558 18
all 28559
imp 28560 18
imp 28561 18
all 28562
imp 28563 18
imp 28564 18
all 28565
imp 28566 18
imp 28567 18
all 28568
imp 28569 18
imp 28570 18
* 166 10913
+ 28572 28177
+ 28573 27788
+ 28574 1707
+ 28575 13
* 1 10913
+ 28577 28172
+ 28578 27782
+ 28579 1723
+ 28580 14
= 28576 28581
* 9 10913
+ 28583 28189
+ 27771 28584
+ 28585 27788
+ 28586 1742
+ 28587 13
* 0 10913
+ 28589 28183
+ 27776 28590
+ 28591 27782
+ 28592 1760
+ 28593 13
= 28588 28594
imp 28595 18
imp 28582 28596
imp 28597 18
imp 28598 18
all 28599
imp 28600 18
imp 28601 18
all 28602
imp 28603 18
imp 28604 18
all 28605
imp 28606 18
imp 28607 18
all 28608
imp 28609 18
imp 28610 18
all 28611
imp 28612 18
imp 28613 18
all 28614
imp 28615 18
imp 28616 18
all 28617
imp 28618 18
imp 28619 18
all 28620
imp 28621 18
+ 14187 237
+ 14191 234
= 28623 28624
+ 14197 285
+ 14202 239
= 28626 28627
imp 28628 18
imp 28625 28629
imp 28630 18
imp 28631 18
imp 14184 28632
imp 28633 18
imp 28634 18
all 28635
imp 28636 18
imp 28637 18
all 28638
imp 28639 18
imp 28640 18
all 28641
imp 28642 18
imp 28643 18
all 28644
imp 28645 18
+ 10164 1
+ 10166 166
= 28647 28648
+ 10170 0
+ 10173 9
= 28650 28651
imp 28652 18
imp 28649 28653
imp 28654 18
imp 28655 18
imp 10163 28656
imp 28657 18
imp 28658 18
all 28659
imp 28660 18
imp 28661 18
all 28662
imp 28663 18
imp 28664 18
all 28665
imp 28666 18
imp 28667 18
all 28668
imp 28669 18
imp 28670 2075
imp 28671 18
imp 28672 18
imp 1968 28673
imp 28674 18
imp 28675 18
imp 28646 28676
imp 28677 18
imp 28678 18
imp 1108 28679
imp 28680 18
imp 28681 18
imp 28622 28682
imp 28683 18
imp 28684 18
imp 25216 28685
imp 28686 18
imp 28687 18
imp 1664 28688
imp 28689 18
imp 28690 18
imp 28571 28691
imp 28692 18
imp 28693 18
imp 9981 28694
imp 28695 18
imp 28696 18
all 28697
imp 28698 18
imp 28699 18
all 28700
imp 28701 18
imp 28702 18
all 28703
imp 28704 18
imp 28705 18
all 28706
imp 28707 18
imp 28708 18
all 28709
imp 28710 18
imp 28711 18
all 28712
imp 28713 18
imp 28714 18
all 28715
imp 28716 18
imp 28717 18
all 28718
imp 28719 18
imp 28720 18
all 28721
imp 28722 18
imp 28723 18
all 28724
imp 28725 18
imp 28726 18
all 28727
imp 28728 18
imp 28729 18
all 28730
imp 28731 18
imp 28732 18
all 28733
imp 28734 18
imp 28735 18
all 28736
imp 28737 18
imp 28738 18
all 28739
imp 28740 18
imp 28741 18
all 28742
imp 28743 18
imp 28549 28744
imp 28501 28745
imp 28483 28746
imp 28459 28747
imp 28435 28748
imp 1191 28749
imp 1155 28750
imp 1108 28751
imp 28414 28752
imp 23558 28753
imp 22025 28754
imp 22046 28755
imp 22003 28756
all 28757
all 28758
all 28759
all 28760
all 28761
all 28762
all 28763
all 28764
all 28765
all 28766
all 28767
all 28768
all 28769
all 28770
all 28771
all 28772
all 28773
all 28774
all 28775
all 28776
all 28777
+ 1700 2014
+ 28779 13
+ 1716 2022
+ 28781 14
= 28780 28782
+ 1734 2032
+ 28784 13
+ 1752 2041
+ 28786 13
= 28785 28787
imp 28788 18
imp 28783 28789
imp 28790 18
imp 28791 18
all 28792
imp 28793 18
imp 28794 18
all 28795
imp 28796 18
imp 28797 18
all 28798
imp 28799 18
imp 28800 18
all 28801
imp 28802 18
imp 28803 18
all 28804
imp 28805 18
imp 28806 18
all 28807
imp 28808 18
imp 28809 18
all 28810
imp 28811 18
imp 28812 18
all 28813
imp 28814 18
+ 13496 262
= 28816 27439
+ 13506 271
+ 13511 264
= 28818 28819
imp 28820 18
imp 28817 28821
imp 28822 18
imp 28823 18
imp 13493 28824
imp 28825 18
imp 28826 18
all 28827
imp 28828 18
imp 28829 18
all 28830
imp 28831 18
imp 28832 18
all 28833
imp 28834 18
imp 28835 18
all 28836
imp 28837 18
+ 1836 276
+ 1844 273
= 28839 28840
+ 1854 373
+ 1863 278
= 28842 28843
imp 28844 18
imp 28841 28845
imp 28846 18
imp 28847 18
imp 1829 28848
imp 28849 18
imp 28850 18
all 28851
imp 28852 18
imp 28853 18
all 28854
imp 28855 18
imp 28856 18
all 28857
imp 28858 18
imp 28859 18
all 28860
imp 28861 18
+ 1235 394
+ 1242 364
= 28863 28864
+ 1251 507
+ 1259 384
= 28866 28867
imp 28868 18
imp 28865 28869
imp 28870 18
imp 28871 18
imp 1229 28872
imp 28873 18
imp 28874 18
all 28875
imp 28876 18
imp 28877 18
all 28878
imp 28879 18
imp 28880 18
all 28881
imp 28882 18
imp 28883 18
all 28884
imp 28885 18
+ 13455 28487
+ 28887 28080
+ 28888 262
* 14 6547
+ 28890 13203
+ 28891 28084
+ 28892 259
= 28889 28893
+ 28080 28891
+ 28895 28080
+ 28896 271
+ 28084 28887
+ 28898 28084
+ 28899 264
= 28897 28900
imp 28901 18
imp 28894 28902
imp 28903 18
+ 12463 1495
+ 28905 1499
* 108 28906
+ 12452 1503
+ 28908 1507
* 110 28909
+ 28907 28910
* 35 1690
+ 28912 1495
+ 1512 28913
+ 28914 1499
* 113 28915
+ 12452 1520
+ 1519 28917
+ 28918 1507
* 114 28919
+ 28916 28920
+ 28911 28921
+ 1493 28922
* 110 28906
* 108 28909
+ 28924 28925
* 114 28915
* 113 28919
+ 28927 28928
+ 28926 28929
+ 1542 28930
= 28923 28931
* 108 28915
* 110 28919
+ 28933 28934
* 114 28906
* 113 28909
+ 28936 28937
+ 28935 28938
+ 28939 28921
+ 1568 28940
* 110 28915
* 108 28919
+ 28942 28943
* 113 28906
* 114 28909
+ 28945 28946
+ 28944 28947
+ 28948 28929
+ 1594 28949
= 28941 28950
imp 28951 18
imp 28932 28952
imp 28953 18
+ 893 6981
+ 901 6942
= 28955 28956
+ 905 6943
+ 908 6971
= 28958 28959
imp 28960 18
imp 28957 28961
imp 28962 18
imp 28963 18
all 28964
imp 28965 18
imp 28966 18
all 28967
imp 28968 18
imp 28969 18
all 28970
imp 28971 18
imp 28972 18
all 28973
imp 28974 18
imp 28975 18
* 166 11262
+ 28977 28577
+ 28978 28190
+ 28979 1707
+ 28980 13
* 1 11262
+ 28982 28572
+ 28983 28184
+ 28984 1723
+ 28985 14
= 28981 28986
* 9 11262
+ 28988 28589
+ 28173 28989
+ 28990 28190
+ 28991 1742
+ 28992 13
* 0 11262
+ 28994 28583
+ 28178 28995
+ 28996 28184
+ 28997 1760
+ 28998 13
= 28993 28999
imp 29000 18
imp 28987 29001
imp 29002 18
imp 29003 18
all 29004
imp 29005 18
imp 29006 18
all 29007
imp 29008 18
imp 29009 18
all 29010
imp 29011 18
imp 29012 18
all 29013
imp 29014 18
imp 29015 18
all 29016
imp 29017 18
imp 29018 18
all 29019
imp 29020 18
imp 29021 18
all 29022
imp 29023 18
imp 29024 18
all 29025
imp 29026 18
+ 14393 237
+ 14397 234
= 29028 29029
+ 14403 285
+ 14408 239
= 29031 29032
imp 29033 18
imp 29030 29034
imp 29035 18
imp 29036 18
imp 14390 29037
imp 29038 18
imp 29039 18
all 29040
imp 29041 18
imp 29042 18
all 29043
imp 29044 18
imp 29045 18
all 29046
imp 29047 18
imp 29048 18
all 29049
imp 29050 18
imp 29051 2081
imp 29052 18
imp 29053 18
imp 1108 29054
imp 29055 18
imp 29056 18
imp 29027 29057
imp 29058 18
imp 29059 18
imp 1689 29060
imp 29061 18
imp 29062 18
imp 1664 29063
imp 29064 18
imp 29065 18
imp 28976 29066
imp 29067 18
imp 29068 18
imp 1616 29069
imp 29070 18
imp 29071 18
all 29072
imp 29073 18
imp 29074 18
all 29075
imp 29076 18
imp 29077 18
all 29078
imp 29079 18
imp 29080 18
all 29081
imp 29082 18
imp 29083 18
all 29084
imp 29085 18
imp 29086 18
all 29087
imp 29088 18
imp 29089 18
all 29090
imp 29091 18
imp 29092 18
all 29093
imp 29094 18
imp 29095 18
all 29096
imp 29097 18
imp 29098 18
all 29099
imp 29100 18
imp 29101 18
all 29102
imp 29103 18
imp 29104 18
all 29105
imp 29106 18
imp 29107 18
all 29108
imp 29109 18
imp 29110 18
all 29111
imp 29112 18
imp 29113 18
all 29114
imp 29115 18
imp 29116 18
all 29117
imp 29118 18
imp 28954 29119
imp 28904 29120
imp 28886 29121
imp 28862 29122
imp 28838 29123
imp 1191 29124
imp 1155 29125
imp 1108 29126
imp 28815 29127
imp 23997 29128
imp 1642 29129
imp 925 29130
imp 886 29131
all 29132
all 29133
all 29134
all 29135
all 29136
all 29137
all 29138
all 29139
all 29140
all 29141
all 29142
all 29143
all 29144
all 29145
all 29146
all 29147
all 29148
all 29149
all 29150
all 29151
all 29152
all 29153
+ 7465 7128
+ 29155 13
+ 7471 7133
+ 29157 14
= 29156 29158
+ 7479 7140
+ 29160 13
+ 7486 7146
+ 29162 13
= 29161 29163
imp 29164 18
imp 29159 29165
imp 29166 18
imp 29167 18
all 29168
imp 29169 18
imp 29170 18
all 29171
imp 29172 18
imp 29173 18
all 29174
imp 29175 18
imp 29176 18
all 29177
imp 29178 18
imp 29179 18
all 29180
imp 29181 18
imp 29182 18
all 29183
imp 29184 18
imp 29185 18
all 29186
imp 29187 18
imp 29188 18
all 29189
imp 29190 18
+ 13741 262
+ 13745 259
= 29192 29193
+ 13751 271
+ 13756 264
= 29195 29196
imp 29197 18
imp 29194 29198
imp 29199 18
imp 29200 18
imp 13738 29201
imp 29202 18
imp 29203 18
all 29204
imp 29205 18
imp 29206 18
all 29207
imp 29208 18
imp 29209 18
all 29210
imp 29211 18
imp 29212 18
all 29213
imp 29214 18
+ 7410 276
+ 7416 273
= 29216 29217
+ 7424 373
+ 7431 278
= 29219 29220
imp 29221 18
imp 29218 29222
imp 29223 18
imp 29224 18
imp 10345 29225
imp 29226 18
imp 29227 18
all 29228
imp 29229 18
imp 29230 18
all 29231
imp 29232 18
imp 29233 18
all 29234
imp 29235 18
imp 29236 18
all 29237
imp 29238 18
+ 9489 394
+ 9492 364
= 29240 29241
+ 9497 507
+ 9501 384
= 29243 29244
imp 29245 18
imp 29242 29246
imp 29247 18
imp 29248 18
imp 9487 29249
imp 29250 18
imp 29251 18
all 29252
imp 29253 18
imp 29254 18
all 29255
imp 29256 18
imp 29257 18
all 29258
imp 29259 18
imp 29260 18
all 29261
imp 29262 18
+ 13700 28890
+ 29264 28484
+ 29265 259
* 14 6644
+ 29267 13455
+ 29268 28488
+ 29269 257
= 29266 29270
+ 28484 29268
+ 29272 28484
+ 29273 264
+ 28488 29264
+ 29275 28488
+ 29276 262
= 29274 29277
imp 29278 18
imp 29271 29279
imp 29280 18
+ 893 6942
+ 901 6961
= 29282 29283
+ 905 6971
+ 908 6981
= 29285 29286
imp 29287 18
imp 29284 29288
imp 29289 18
imp 29290 18
all 29291
imp 29292 18
imp 29293 18
all 29294
imp 29295 18
imp 29296 18
all 29297
imp 29298 18
imp 29299 18
all 29300
imp 29301 18
imp 29302 18
* 166 11607
+ 29304 28982
+ 29305 28590
+ 29306 1707
+ 29307 13
* 1 11607
+ 29309 28977
+ 29310 28584
+ 29311 1723
+ 29312 14
= 29308 29313
* 9 11607
+ 29315 28994
+ 28573 29316
+ 29317 28590
+ 29318 1742
+ 29319 13
* 0 11607
+ 29321 28988
+ 28578 29322
+ 29323 28584
+ 29324 1760
+ 29325 13
= 29320 29326
imp 29327 18
imp 29314 29328
imp 29329 18
imp 29330 18
all 29331
imp 29332 18
imp 29333 18
all 29334
imp 29335 18
imp 29336 18
all 29337
imp 29338 18
imp 29339 18
all 29340
imp 29341 18
imp 29342 18
all 29343
imp 29344 18
imp 29345 18
all 29346
imp 29347 18
imp 29348 18
all 29349
imp 29350 18
imp 29351 18
all 29352
imp 29353 18
+ 14600 237
+ 14604 234
= 29355 29356
+ 14610 285
+ 14615 239
= 29358 29359
imp 29360 18
imp 29357 29361
imp 29362 18
imp 29363 18
imp 14597 29364
imp 29365 18
imp 29366 18
all 29367
imp 29368 18
imp 29369 18
all 29370
imp 29371 18
imp 29372 18
all 29373
imp 29374 18
imp 29375 18
all 29376
imp 29377 18
+ 7128 1
+ 7133 166
= 29379 29380
+ 7140 0
+ 7146 9
= 29382 29383
imp 29384 18
imp 29381 29385
imp 29386 18
imp 29387 18
imp 7124 29388
imp 29389 18
imp 29390 18
all 29391
imp 29392 18
imp 29393 18
all 29394
imp 29395 18
imp 29396 18
all 29397
imp 29398 18
imp 29399 18
all 29400
imp 29401 18
imp 29402 2075
imp 29403 18
imp 29404 18
imp 1968 29405
imp 29406 18
imp 29407 18
imp 29378 29408
imp 29409 18
imp 29410 18
imp 1108 29411
imp 29412 18
imp 29413 18
imp 29354 29414
imp 29415 18
imp 29416 18
imp 17811 29417
imp 29418 18
imp 29419 18
imp 1664 29420
imp 29421 18
imp 29422 18
imp 29303 29423
imp 29424 18
imp 29425 18
imp 10609 29426
imp 29427 18
imp 29428 18
all 29429
imp 29430 18
imp 29431 18
all 29432
imp 29433 18
imp 29434 18
all 29435
imp 29436 18
imp 29437 18
all 29438
imp 29439 18
imp 29440 18
all 29441
imp 29442 18
imp 29443 18
all 29444
imp 29445 18
imp 29446 18
all 29447
imp 29448 18
imp 29449 18
all 29450
imp 29451 18
imp 29452 18
all 29453
imp 29454 18
imp 29455 18
all 29456
imp 29457 18
imp 29458 18
all 29459
imp 29460 18
imp 29461 18
all 29462
imp 29463 18
imp 29464 18
all 29465
imp 29466 18
imp 29467 18
all 29468
imp 29469 18
imp 29470 18
all 29471
imp 29472 18
imp 29473 18
all 29474
imp 29475 18
imp 1607 29476
imp 29281 29477
imp 29263 29478
imp 29239 29479
imp 29215 29480
imp 1191 29481
imp 1155 29482
imp 1108 29483
imp 29191 29484
imp 24441 29485
imp 7287 29486
imp 3033 29487
imp 270 29488
all 29489
all 29490
all 29491
all 29492
all 29493
all 29494
all 29495
all 29496
all 29497
all 29498
all 29499
all 29500
all 29501
all 29502
all 29503
all 29504
all 29505
all 29506
all 29507
all 29508
all 29509
all 29510
all 29511
= 260 272
imp 29513 18
imp 23303 29514
imp 29515 18
imp 29516 18
= 906 18373
imp 29518 18
imp 18371 29519
imp 29520 18
imp 29521 18
all 29522
imp 29523 18
imp 29524 18
all 29525
imp 29526 18
imp 29527 18
all 29528
imp 29529 18
imp 29530 18
all 29531
imp 29532 18
+ 23331 7799
+ 29534 13
+ 23335 7803
+ 29536 14
= 29535 29537
+ 23341 7809
+ 29539 13
+ 23346 7814
+ 29541 13
= 29540 29542
imp 29543 18
imp 29538 29544
imp 29545 18
imp 29546 18
all 29547
imp 29548 18
imp 29549 18
all 29550
imp 29551 18
imp 29552 18
all 29553
imp 29554 18
imp 29555 18
all 29556
imp 29557 18
imp 29558 18
all 29559
imp 29560 18
imp 29561 18
all 29562
imp 29563 18
imp 29564 18
all 29565
imp 29566 18
imp 29567 18
all 29568
imp 29569 18
+ 13986 262
+ 13990 259
= 29571 29572
+ 13996 271
+ 14001 264
= 29574 29575
imp 29576 18
imp 29573 29577
imp 29578 18
imp 29579 18
imp 13983 29580
imp 29581 18
imp 29582 18
all 29583
imp 29584 18
imp 29585 18
all 29586
imp 29587 18
imp 29588 18
all 29589
imp 29590 18
imp 29591 18
all 29592
imp 29593 18
+ 10658 276
+ 10661 273
= 29595 29596
+ 10666 373
+ 10670 278
= 29598 29599
imp 29600 18
imp 29597 29601
imp 29602 18
imp 29603 18
imp 10656 29604
imp 29605 18
imp 29606 18
all 29607
imp 29608 18
imp 29609 18
all 29610
imp 29611 18
imp 29612 18
all 29613
imp 29614 18
imp 29615 18
all 29616
imp 29617 18
+ 9842 394
+ 9844 364
= 29619 29620
+ 9848 507
+ 9851 384
= 29622 29623
imp 29624 18
imp 29621 29625
imp 29626 18
imp 29627 18
imp 9841 29628
imp 29629 18
imp 29630 18
all 29631
imp 29632 18
imp 29633 18
all 29634
imp 29635 18
imp 29636 18
all 29637
imp 29638 18
imp 29639 18
all 29640
imp 29641 18
+ 6949 29267
+ 29643 28887
+ 29644 257
+ 6972 13700
+ 29646 28891
+ 29647 485
= 29645 29648
+ 28887 29646
+ 29650 28887
+ 29651 271
+ 28891 29643
+ 29653 28891
+ 29654 259
= 29652 29655
imp 29656 18
imp 29649 29657
imp 29658 18
= 1608 233
imp 29660 18
imp 10920 29661
imp 29662 18
imp 29663 18
+ 893 6961
+ 901 10597
= 29665 29666
+ 905 6981
+ 908 6942
= 29668 29669
imp 29670 18
imp 29667 29671
imp 29672 18
imp 29673 18
all 29674
imp 29675 18
imp 29676 18
all 29677
imp 29678 18
imp 29679 18
all 29680
imp 29681 18
imp 29682 18
all 29683
imp 29684 18
imp 29685 18
= 1671 18877
imp 29687 18
imp 18875 29688
imp 29689 18
imp 29690 18
all 29691
imp 29692 18
imp 29693 18
all 29694
imp 29695 18
imp 29696 18
all 29697
imp 29698 18
imp 29699 18
all 29700
imp 29701 18
* 166 11946
+ 29703 29309
+ 29704 28995
+ 29705 1707
+ 29706 13
* 1 11946
+ 29708 29304
+ 29709 28989
+ 29710 1723
+ 29711 14
= 29707 29712
* 9 11946
+ 29714 29321
+ 28978 29715
+ 29716 28995
+ 29717 1742
+ 29718 13
* 0 11946
+ 29720 29315
+ 28983 29721
+ 29722 28989
+ 29723 1760
+ 29724 13
= 29719 29725
imp 29726 18
imp 29713 29727
imp 29728 18
imp 29729 18
all 29730
imp 29731 18
imp 29732 18
all 29733
imp 29734 18
imp 29735 18
all 29736
imp 29737 18
imp 29738 18
all 29739
imp 29740 18
imp 29741 18
all 29742
imp 29743 18
imp 29744 18
all 29745
imp 29746 18
imp 29747 18
all 29748
imp 29749 18
imp 29750 18
all 29751
imp 29752 18
+ 14808 237
+ 14812 234
= 29754 29755
+ 14818 285
+ 14823 239
= 29757 29758
imp 29759 18
imp 29756 29760
imp 29761 18
imp 29762 18
imp 14805 29763
imp 29764 18
imp 29765 18
all 29766
imp 29767 18
imp 29768 18
all 29769
imp 29770 18
imp 29771 18
all 29772
imp 29773 18
imp 29774 18
all 29775
imp 29776 18
+ 1998 1996
+ 7773 29778
+ 29779 6
+ 1969 1981
+ 7777 29781
+ 29782 5
= 29780 29783
* 2561 1670
+ 7188 29785
* 1670 2561
+ 7782 29787
+ 29786 29788
+ 29789 29778
+ 29790 15
* 2475 1670
+ 7101 29792
* 1670 2475
+ 29794 7100
+ 29793 29795
+ 29796 29781
+ 29797 30
= 29791 29798
imp 29799 18
imp 29784 29800
imp 29801 18
+ 2037 2012
+ 7798 29803
+ 29804 1
+ 2028 2020
+ 7802 29806
+ 29807 166
= 29805 29808
+ 2008 2026
+ 29810 7807
+ 29811 29803
+ 29812 0
+ 2016 2035
+ 29814 7812
+ 29815 29806
+ 29816 9
= 29813 29817
imp 29818 18
imp 29809 29819
imp 29820 18
imp 29821 18
imp 29802 29822
imp 29823 18
imp 29824 18
all 29825
imp 29826 18
imp 29827 18
all 29828
imp 29829 18
imp 29830 18
all 29831
imp 29832 18
imp 29833 18
all 29834
imp 29835 18
imp 29836 2075
imp 29837 18
imp 29838 18
imp 1968 29839
imp 29840 18
imp 29841 18
imp 29777 29842
imp 29843 18
imp 29844 18
imp 1108 29845
imp 29846 18
imp 29847 18
imp 29753 29848
imp 29849 18
imp 29850 18
imp 29702 29851
imp 29852 18
imp 29853 18
imp 1664 29854
imp 29855 18
imp 29856 18
imp 29686 29857
imp 29858 18
imp 29859 18
imp 29664 29860
imp 29861 18
imp 29862 18
all 29863
imp 29864 18
imp 29865 18
all 29866
imp 29867 18
imp 29868 18
all 29869
imp 29870 18
imp 29871 18
all 29872
imp 29873 18
imp 29874 18
all 29875
imp 29876 18
imp 29877 18
all 29878
imp 29879 18
imp 29880 18
all 29881
imp 29882 18
imp 29883 18
all 29884
imp 29885 18
imp 29886 18
all 29887
imp 29888 18
imp 29889 18
all 29890
imp 29891 18
imp 29892 18
all 29893
imp 29894 18
imp 29895 18
all 29896
imp 29897 18
imp 29898 18
all 29899
imp 29900 18
imp 29901 18
all 29902
imp 29903 18
imp 29904 18
all 29905
imp 29906 18
imp 29907 18
all 29908
imp 29909 18
imp 1607 29910
imp 29659 29911
imp 29642 29912
imp 29618 29913
imp 29594 29914
imp 1191 29915
imp 1155 29916
imp 1108 29917
imp 29570 29918
imp 24808 29919
imp 23329 29920
imp 29533 29921
imp 29517 29922
all 29923
all 29924
all 29925
all 29926
all 29927
all 29928
all 29929
all 29930
all 29931
all 29932
all 29933
all 29934
all 29935
all 29936
all 29937
all 29938
all 29939
all 29940
all 29941
all 29942
all 29943
all 29944
all 29945
all 29946
imp 23766 883
imp 29948 18
imp 29949 18
imp 19147 911
imp 29951 18
imp 29952 18
all 29953
imp 29954 18
imp 29955 18
all 29956
imp 29957 18
imp 29958 18
all 29959
imp 29960 18
imp 29961 18
all 29962
imp 29963 18
+ 23793 8184
+ 29965 13
+ 23796 8188
+ 29967 14
= 29966 29968
+ 23801 8194
+ 29970 13
+ 23805 8199
+ 29972 13
= 29971 29973
imp 29974 18
imp 29969 29975
imp 29976 18
imp 29977 18
all 29978
imp 29979 18
imp 29980 18
all 29981
imp 29982 18
imp 29983 18
all 29984
imp 29985 18
imp 29986 18
all 29987
imp 29988 18
imp 29989 18
all 29990
imp 29991 18
imp 29992 18
all 29993
imp 29994 18
imp 29995 18
all 29996
imp 29997 18
imp 29998 18
all 29999
imp 30000 18
+ 14187 262
+ 14191 259
= 30002 30003
+ 14197 271
+ 14202 264
= 30005 30006
imp 30007 18
imp 30004 30008
imp 30009 18
imp 30010 18
imp 14184 30011
imp 30012 18
imp 30013 18
all 30014
imp 30015 18
imp 30016 18
all 30017
imp 30018 18
imp 30019 18
all 30020
imp 30021 18
imp 30022 18
all 30023
imp 30024 18
+ 10972 276
+ 10974 273
= 30026 30027
+ 10978 373
+ 10981 278
= 30029 30030
imp 30031 18
imp 30028 30032
imp 30033 18
imp 30034 18
imp 10971 30035
imp 30036 18
imp 30037 18
all 30038
imp 30039 18
imp 30040 18
all 30041
imp 30042 18
imp 30043 18
all 30044
imp 30045 18
imp 30046 18
all 30047
imp 30048 18
+ 10164 394
+ 10166 364
= 30050 30051
+ 10170 507
+ 10173 384
= 30053 30054
imp 30055 18
imp 30052 30056
imp 30057 18
imp 30058 18
imp 10163 30059
imp 30060 18
imp 30061 18
all 30062
imp 30063 18
imp 30064 18
all 30065
imp 30066 18
imp 30067 18
all 30068
imp 30069 18
imp 30070 18
all 30071
imp 30072 18
+ 6973 29264
+ 30074 485
+ 6983 29268
+ 30076 495
= 30075 30077
+ 29264 6983
+ 30079 29264
+ 30080 271
+ 29268 6973
+ 30082 29268
+ 30083 264
= 30081 30084
imp 30085 18
imp 30078 30086
imp 30087 18
imp 7542 1613
imp 30089 18
imp 30090 18
+ 893 10597
+ 901 10913
= 30092 30093
+ 905 6942
+ 908 6961
= 30095 30096
imp 30097 18
imp 30094 30098
imp 30099 18
imp 30100 18
all 30101
imp 30102 18
imp 30103 18
all 30104
imp 30105 18
imp 30106 18
all 30107
imp 30108 18
imp 30109 18
all 30110
imp 30111 18
imp 30112 18
imp 19624 1675
imp 30114 18
imp 30115 18
all 30116
imp 30117 18
imp 30118 18
all 30119
imp 30120 18
imp 30121 18
all 30122
imp 30123 18
imp 30124 18
all 30125
imp 30126 18
* 166 12195
+ 30128 29708
+ 30129 29322
+ 30130 1707
+ 30131 13
* 1 12195
+ 30133 29703
+ 30134 29316
+ 30135 1723
+ 30136 14
= 30132 30137
* 9 12195
+ 30139 29720
+ 29305 30140
+ 30141 29322
+ 30142 1742
+ 30143 13
* 0 12195
+ 30145 29714
+ 29310 30146
+ 30147 29316
+ 30148 1760
+ 30149 13
= 30144 30150
imp 30151 18
imp 30138 30152
imp 30153 18
imp 30154 18
all 30155
imp 30156 18
imp 30157 18
all 30158
imp 30159 18
imp 30160 18
all 30161
imp 30162 18
imp 30163 18
all 30164
imp 30165 18
imp 30166 18
all 30167
imp 30168 18
imp 30169 18
all 30170
imp 30171 18
imp 30172 18
all 30173
imp 30174 18
imp 30175 18
all 30176
imp 30177 18
+ 15020 237
+ 15024 234
= 30179 30180
+ 15030 285
+ 15035 239
= 30182 30183
imp 30184 18
imp 30181 30185
imp 30186 18
imp 30187 18
imp 15017 30188
imp 30189 18
imp 30190 18
all 30191
imp 30192 18
imp 30193 18
all 30194
imp 30195 18
imp 30196 18
all 30197
imp 30198 18
imp 30199 18
all 30200
imp 30201 18
+ 8160 1974
+ 30203 6
+ 8164 1982
+ 30205 5
= 30204 30206
+ 7171 29792
* 1672 2482
+ 30209 29794
+ 30208 30210
+ 30211 1974
+ 30212 15
* 2482 1670
+ 7179 30214
* 1670 2482
* 1672 2475
+ 30216 30217
+ 30215 30218
+ 30219 1982
+ 30220 30
= 30213 30221
imp 30222 18
imp 30207 30223
imp 30224 18
+ 8183 2013
+ 30226 1
+ 8187 2021
+ 30228 166
= 30227 30229
+ 2027 8192
+ 30231 2013
+ 30232 0
+ 2036 8197
+ 30234 2021
+ 30235 9
= 30233 30236
imp 30237 18
imp 30230 30238
imp 30239 18
imp 30240 18
imp 30225 30241
imp 30242 18
imp 30243 18
all 30244
imp 30245 18
imp 30246 18
all 30247
imp 30248 18
imp 30249 18
all 30250
imp 30251 18
imp 30252 18
all 30253
imp 30254 18
imp 30255 2075
imp 30256 18
imp 30257 18
imp 1968 30258
imp 30259 18
imp 30260 18
imp 30202 30261
imp 30262 18
imp 30263 18
imp 1108 30264
imp 30265 18
imp 30266 18
imp 30178 30267
imp 30268 18
imp 30269 18
imp 30127 30270
imp 30271 18
imp 30272 18
imp 1664 30273
imp 30274 18
imp 30275 18
imp 30113 30276
imp 30277 18
imp 30278 18
imp 30091 30279
imp 30280 18
imp 30281 18
all 30282
imp 30283 18
imp 30284 18
all 30285
imp 30286 18
imp 30287 18
all 30288
imp 30289 18
imp 30290 18
all 30291
imp 30292 18
imp 30293 18
all 30294
imp 30295 18
imp 30296 18
all 30297
imp 30298 18
imp 30299 18
all 30300
imp 30301 18
imp 30302 18
all 30303
imp 30304 18
imp 30305 18
all 30306
imp 30307 18
imp 30308 18
all 30309
imp 30310 18
imp 30311 18
all 30312
imp 30313 18
imp 30314 18
all 30315
imp 30316 18
imp 30317 18
all 30318
imp 30319 18
imp 30320 18
all 30321
imp 30322 18
imp 30323 18
all 30324
imp 30325 18
imp 30326 18
all 30327
imp 30328 18
imp 1607 30329
imp 30088 30330
imp 30073 30331
imp 30049 30332
imp 30025 30333
imp 1191 30334
imp 1155 30335
imp 1108 30336
imp 30001 30337
imp 25217 30338
imp 23792 30339
imp 29964 30340
imp 29950 30341
all 30342
all 30343
all 30344
all 30345
all 30346
all 30347
all 30348
all 30349
all 30350
all 30351
all 30352
all 30353
all 30354
all 30355
all 30356
all 30357
all 30358
all 30359
all 30360
all 30361
all 30362
all 30363
all 30364
all 30365
all 30366
= 24204 263
imp 30368 883
imp 30369 18
imp 30370 18
= 894 949
imp 30372 911
imp 30373 18
imp 30374 18
all 30375
imp 30376 18
imp 30377 18
all 30378
imp 30379 18
imp 30380 18
all 30381
imp 30382 18
imp 30383 18
all 30384
imp 30385 18
+ 24233 8584
+ 30387 13
+ 24237 8588
+ 30389 14
= 30388 30390
+ 24243 8594
+ 30392 13
+ 24248 8599
+ 30394 13
= 30393 30395
imp 30396 18
imp 30391 30397
imp 30398 18
imp 30399 18
all 30400
imp 30401 18
imp 30402 18
all 30403
imp 30404 18
imp 30405 18
all 30406
imp 30407 18
imp 30408 18
all 30409
imp 30410 18
imp 30411 18
all 30412
imp 30413 18
imp 30414 18
all 30415
imp 30416 18
imp 30417 18
all 30418
imp 30419 18
imp 30420 18
all 30421
imp 30422 18
+ 14393 262
+ 14397 259
= 30424 30425
+ 14403 271
+ 14408 264
= 30427 30428
imp 30429 18
imp 30426 30430
imp 30431 18
imp 30432 18
imp 14390 30433
imp 30434 18
imp 30435 18
all 30436
imp 30437 18
imp 30438 18
all 30439
imp 30440 18
imp 30441 18
all 30442
imp 30443 18
imp 30444 18
all 30445
imp 30446 18
+ 11319 276
+ 11322 273
= 30448 30449
+ 11327 373
+ 11331 278
= 30451 30452
imp 30453 18
imp 30450 30454
imp 30455 18
imp 30456 18
imp 11317 30457
imp 30458 18
imp 30459 18
all 30460
imp 30461 18
imp 30462 18
all 30463
imp 30464 18
imp 30465 18
all 30466
imp 30467 18
imp 30468 18
all 30469
imp 30470 18
+ 2014 394
+ 2022 364
= 30472 30473
+ 2032 507
+ 2041 384
= 30475 30476
imp 30477 18
imp 30474 30478
imp 30479 18
imp 30480 18
imp 2007 30481
imp 30482 18
imp 30483 18
all 30484
imp 30485 18
imp 30486 18
all 30487
imp 30488 18
imp 30489 18
all 30490
imp 30491 18
imp 30492 18
all 30493
imp 30494 18
+ 6963 6982
+ 30496 29643
+ 30497 262
+ 6946 6948
+ 30499 29646
+ 30500 475
= 30498 30501
+ 29643 30499
+ 30503 29643
+ 30504 271
+ 29646 30496
+ 30506 29646
+ 30507 264
= 30505 30508
imp 30509 18
imp 30502 30510
imp 30511 18
= 7538 1609
imp 30513 1613
imp 30514 18
imp 30515 18
+ 893 10913
+ 901 11262
= 30517 30518
+ 905 6961
+ 908 10597
= 30520 30521
imp 30522 18
imp 30519 30523
imp 30524 18
imp 30525 18
all 30526
imp 30527 18
imp 30528 18
all 30529
imp 30530 18
imp 30531 18
all 30532
imp 30533 18
imp 30534 18
all 30535
imp 30536 18
imp 30537 18
= 1666 20294
imp 30539 1675
imp 30540 18
imp 30541 18
all 30542
imp 30543 18
imp 30544 18
all 30545
imp 30546 18
imp 30547 18
all 30548
imp 30549 18
imp 30550 18
all 30551
imp 30552 18
* 166 12445
+ 30554 30133
+ 30555 29721
+ 30556 1707
+ 30557 13
* 1 12445
+ 30559 30128
+ 30560 29715
+ 30561 1723
+ 30562 14
= 30558 30563
* 9 12445
+ 30565 30145
+ 29704 30566
+ 30567 29721
+ 30568 1742
+ 30569 13
* 0 12445
+ 30571 30139
+ 29709 30572
+ 30573 29715
+ 30574 1760
+ 30575 13
= 30570 30576
imp 30577 18
imp 30564 30578
imp 30579 18
imp 30580 18
all 30581
imp 30582 18
imp 30583 18
all 30584
imp 30585 18
imp 30586 18
all 30587
imp 30588 18
imp 30589 18
all 30590
imp 30591 18
imp 30592 18
all 30593
imp 30594 18
imp 30595 18
all 30596
imp 30597 18
imp 30598 18
all 30599
imp 30600 18
imp 30601 18
all 30602
imp 30603 18
+ 15230 237
+ 15234 234
= 30605 30606
+ 15240 285
+ 15245 239
= 30608 30609
imp 30610 18
imp 30607 30611
imp 30612 18
imp 30613 18
imp 15227 30614
imp 30615 18
imp 30616 18
all 30617
imp 30618 18
imp 30619 18
all 30620
imp 30621 18
imp 30622 18
all 30623
imp 30624 18
imp 30625 18
all 30626
imp 30627 18
+ 8559 1970
+ 30629 1974
+ 30630 6
* 1665 2462
+ 30632 7193
+ 30633 1982
+ 30634 5
= 30631 30635
+ 7185 1987
* 1672 2462
+ 30638 1990
+ 30637 30639
+ 30640 1974
+ 30641 15
* 2462 1670
+ 1995 30643
* 1670 2462
+ 30645 1999
+ 30644 30646
+ 30647 1982
+ 30648 30
= 30642 30649
imp 30650 18
imp 30636 30651
imp 30652 18
+ 8582 2009
+ 30654 2013
+ 30655 1
+ 8586 2017
+ 30657 2021
+ 30658 166
= 30656 30659
+ 8591 2029
+ 2027 30661
+ 30662 2013
+ 30663 0
+ 8596 2038
+ 2036 30665
+ 30666 2021
+ 30667 9
= 30664 30668
imp 30669 18
imp 30660 30670
imp 30671 18
imp 30672 18
imp 30653 30673
imp 30674 18
imp 30675 18
all 30676
imp 30677 18
imp 30678 18
all 30679
imp 30680 18
imp 30681 18
all 30682
imp 30683 18
imp 30684 18
all 30685
imp 30686 18
imp 30687 2075
imp 30688 18
imp 30689 18
imp 1968 30690
imp 30691 18
imp 30692 18
imp 30628 30693
imp 30694 18
imp 30695 18
imp 1108 30696
imp 30697 18
imp 30698 18
imp 30604 30699
imp 30700 18
imp 30701 18
imp 30553 30702
imp 30703 18
imp 30704 18
imp 1664 30705
imp 30706 18
imp 30707 18
imp 30538 30708
imp 30709 18
imp 30710 18
imp 30516 30711
imp 30712 18
imp 30713 18
all 30714
imp 30715 18
imp 30716 18
all 30717
imp 30718 18
imp 30719 18
all 30720
imp 30721 18
imp 30722 18
all 30723
imp 30724 18
imp 30725 18
all 30726
imp 30727 18
imp 30728 18
all 30729
imp 30730 18
imp 30731 18
all 30732
imp 30733 18
imp 30734 18
all 30735
imp 30736 18
imp 30737 18
all 30738
imp 30739 18
imp 30740 18
all 30741
imp 30742 18
imp 30743 18
all 30744
imp 30745 18
imp 30746 18
all 30747
imp 30748 18
imp 30749 18
all 30750
imp 30751 18
imp 30752 18
all 30753
imp 30754 18
imp 30755 18
all 30756
imp 30757 18
imp 30758 18
all 30759
imp 30760 18
imp 1607 30761
imp 30512 30762
imp 30495 30763
imp 30471 30764
imp 30447 30765
imp 1191 30766
imp 1155 30767
imp 1108 30768
imp 30423 30769
imp 25619 30770
imp 24231 30771
imp 30386 30772
imp 30371 30773
all 30774
all 30775
all 30776
all 30777
all 30778
all 30779
all 30780
all 30781
all 30782
all 30783
all 30784
all 30785
all 30786
all 30787
all 30788
all 30789
all 30790
all 30791
all 30792
all 30793
all 30794
all 30795
all 30796
all 30797
all 30798
all 30799
+ 7316 8973
+ 30801 13
+ 7332 8976
+ 30803 14
= 30802 30804
+ 7350 8981
+ 30806 13
+ 7368 8985
+ 30808 13
= 30807 30809
imp 30810 18
imp 30805 30811
imp 30812 18
imp 30813 18
all 30814
imp 30815 18
imp 30816 18
all 30817
imp 30818 18
imp 30819 18
all 30820
imp 30821 18
imp 30822 18
all 30823
imp 30824 18
imp 30825 18
all 30826
imp 30827 18
imp 30828 18
all 30829
imp 30830 18
imp 30831 18
all 30832
imp 30833 18
imp 30834 18
all 30835
imp 30836 18
+ 14600 262
+ 14604 259
= 30838 30839
+ 14610 271
+ 14615 264
= 30841 30842
imp 30843 18
imp 30840 30844
imp 30845 18
imp 30846 18
imp 14597 30847
imp 30848 18
imp 30849 18
all 30850
imp 30851 18
imp 30852 18
all 30853
imp 30854 18
imp 30855 18
all 30856
imp 30857 18
imp 30858 18
all 30859
imp 30860 18
+ 7323 276
+ 7339 273
= 30862 30863
+ 7358 373
+ 7376 278
= 30865 30866
imp 30867 18
imp 30864 30868
imp 30869 18
imp 30870 18
imp 11659 30871
imp 30872 18
imp 30873 18
all 30874
imp 30875 18
imp 30876 18
all 30877
imp 30878 18
imp 30879 18
all 30880
imp 30881 18
imp 30882 18
all 30883
imp 30884 18
+ 7128 394
+ 7133 364
= 30886 30887
+ 7140 507
+ 7146 384
= 30889 30890
imp 30891 18
imp 30888 30892
imp 30893 18
imp 30894 18
imp 7124 30895
imp 30896 18
imp 30897 18
all 30898
imp 30899 18
imp 30900 18
all 30901
imp 30902 18
imp 30903 18
all 30904
imp 30905 18
imp 30906 18
all 30907
imp 30908 18
+ 6947 6973
+ 30910 262
+ 6964 6983
+ 30912 259
= 30911 30913
+ 6973 6964
+ 30915 6973
+ 30916 271
+ 6983 6947
+ 30918 6983
+ 30919 264
= 30917 30920
imp 30921 18
imp 30914 30922
imp 30923 18
+ 893 11262
+ 901 11607
= 30925 30926
+ 905 10597
+ 908 10913
= 30928 30929
imp 30930 18
imp 30927 30931
imp 30932 18
imp 30933 18
all 30934
imp 30935 18
imp 30936 18
all 30937
imp 30938 18
imp 30939 18
all 30940
imp 30941 18
imp 30942 18
all 30943
imp 30944 18
imp 30945 18
* 166 12696
+ 30947 30559
+ 30948 30146
+ 30949 1707
+ 30950 13
* 1 12696
+ 30952 30554
+ 30953 30140
+ 30954 1723
+ 30955 14
= 30951 30956
* 9 12696
+ 30958 30571
+ 30129 30959
+ 30960 30146
+ 30961 1742
+ 30962 13
* 0 12696
+ 30964 30565
+ 30134 30965
+ 30966 30140
+ 30967 1760
+ 30968 13
= 30963 30969
imp 30970 18
imp 30957 30971
imp 30972 18
imp 30973 18
all 30974
imp 30975 18
imp 30976 18
all 30977
imp 30978 18
imp 30979 18
all 30980
imp 30981 18
imp 30982 18
all 30983
imp 30984 18
imp 30985 18
all 30986
imp 30987 18
imp 30988 18
all 30989
imp 30990 18
imp 30991 18
all 30992
imp 30993 18
imp 30994 18
all 30995
imp 30996 18
+ 15438 237
+ 15442 234
= 30998 30999
+ 15448 285
+ 15453 239
= 31001 31002
imp 31003 18
imp 31000 31004
imp 31005 18
imp 31006 18
imp 15435 31007
imp 31008 18
imp 31009 18
all 31010
imp 31011 18
imp 31012 18
all 31013
imp 31014 18
imp 31015 18
all 31016
imp 31017 18
imp 31018 18
all 31019
imp 31020 18
imp 31021 2081
imp 31022 18
imp 31023 18
imp 1108 31024
imp 31025 18
imp 31026 18
imp 30997 31027
imp 31028 18
imp 31029 18
imp 1689 31030
imp 31031 18
imp 31032 18
imp 1664 31033
imp 31034 18
imp 31035 18
imp 30946 31036
imp 31037 18
imp 31038 18
imp 1616 31039
imp 31040 18
imp 31041 18
all 31042
imp 31043 18
imp 31044 18
all 31045
imp 31046 18
imp 31047 18
all 31048
imp 31049 18
imp 31050 18
all 31051
imp 31052 18
imp 31053 18
all 31054
imp 31055 18
imp 31056 18
all 31057
imp 31058 18
imp 31059 18
all 31060
imp 31061 18
imp 31062 18
all 31063
imp 31064 18
imp 31065 18
all 31066
imp 31067 18
imp 31068 18
all 31069
imp 31070 18
imp 31071 18
all 31072
imp 31073 18
imp 31074 18
all 31075
imp 31076 18
imp 31077 18
all 31078
imp 31079 18
imp 31080 18
all 31081
imp 31082 18
imp 31083 18
all 31084
imp 31085 18
imp 31086 18
all 31087
imp 31088 18
imp 1607 31089
imp 30924 31090
imp 30909 31091
imp 30885 31092
imp 30861 31093
imp 1191 31094
imp 1155 31095
imp 1108 31096
imp 30837 31097
imp 17812 31098
imp 24608 31099
imp 925 31100
imp 886 31101
all 31102
all 31103
all 31104
all 31105
all 31106
all 31107
all 31108
all 31109
all 31110
all 31111
all 31112
all 31113
all 31114
all 31115
all 31116
all 31117
all 31118
all 31119
all 31120
all 31121
all 31122
all 31123
all 31124
all 31125
all 31126
all 31127
all 31128
= 951 18877
imp 31130 18
imp 18875 31131
imp 31132 18
imp 31133 18
all 31134
imp 31135 18
imp 31136 18
all 31137
imp 31138 18
imp 31139 18
all 31140
imp 31141 18
imp 31142 18
all 31143
imp 31144 18
imp 31145 18
+ 8596 981
+ 1849 31147
+ 25006 31148
+ 31149 13
+ 8591 994
+ 1858 31151
+ 25011 31152
+ 31153 14
= 31150 31154
+ 8582 1008
+ 31156 1843
+ 31157 31147
+ 25018 31158
+ 31159 13
+ 8586 1023
+ 31161 1835
+ 31162 31151
+ 25024 31163
+ 31164 13
= 31160 31165
imp 31166 18
imp 31155 31167
imp 31168 18
imp 31169 18
all 31170
imp 31171 18
imp 31172 18
all 31173
imp 31174 18
imp 31175 18
all 31176
imp 31177 18
imp 31178 18
all 31179
imp 31180 18
imp 31181 18
all 31182
imp 31183 18
imp 31184 18
all 31185
imp 31186 18
imp 31187 18
all 31188
imp 31189 18
imp 31190 18
all 31191
imp 31192 18
+ 14808 262
+ 14812 259
= 31194 31195
+ 14818 271
+ 14823 264
= 31197 31198
imp 31199 18
imp 31196 31200
imp 31201 18
imp 31202 18
imp 14805 31203
imp 31204 18
imp 31205 18
all 31206
imp 31207 18
imp 31208 18
all 31209
imp 31210 18
imp 31211 18
all 31212
imp 31213 18
imp 31214 18
all 31215
imp 31216 18
+ 11997 276
+ 12001 273
= 31218 31219
+ 12007 373
+ 12012 278
= 31221 31222
imp 31223 18
imp 31220 31224
imp 31225 18
imp 31226 18
imp 11994 31227
imp 31228 18
imp 31229 18
all 31230
imp 31231 18
imp 31232 18
all 31233
imp 31234 18
imp 31235 18
all 31236
imp 31237 18
imp 31238 18
all 31239
imp 31240 18
* 466 1667
* 1667 466
+ 31242 31243
+ 7773 31244
+ 31245 6
+ 1969 1346
+ 7777 31247
+ 31248 5
= 31246 31249
* 2561 466
+ 7188 31251
* 466 2561
+ 7782 31253
+ 31252 31254
+ 31255 31244
+ 31256 15
* 2475 466
+ 7101 31258
* 466 2475
+ 31260 7100
+ 31259 31261
+ 31262 31247
+ 31263 30
= 31257 31264
imp 31265 18
imp 31250 31266
imp 31267 18
+ 2037 1377
+ 7798 31269
+ 31270 394
+ 2028 1385
+ 7802 31272
+ 31273 364
= 31271 31274
+ 2008 1391
+ 31276 7807
+ 31277 31269
+ 31278 507
+ 2016 1400
+ 31280 7812
+ 31281 31272
+ 31282 384
= 31279 31283
imp 31284 18
imp 31275 31285
imp 31286 18
imp 31287 18
imp 31268 31288
imp 31289 18
imp 31290 18
all 31291
imp 31292 18
imp 31293 18
all 31294
imp 31295 18
imp 31296 18
all 31297
imp 31298 18
imp 31299 18
all 31300
imp 31301 18
+ 14767 6962
+ 31303 30496
+ 31304 262
* 14 6971
+ 31306 6944
+ 31307 30499
+ 31308 259
= 31305 31309
+ 30496 31307
+ 31311 30496
+ 31312 271
+ 30499 31303
+ 31314 30499
+ 31315 264
= 31313 31316
imp 31317 18
imp 31310 31318
imp 31319 18
+ 893 11607
+ 901 11946
= 31321 31322
+ 905 10913
+ 908 11262
= 31324 31325
imp 31326 18
imp 31323 31327
imp 31328 18
imp 31329 18
all 31330
imp 31331 18
imp 31332 18
all 31333
imp 31334 18
imp 31335 18
all 31336
imp 31337 18
imp 31338 18
all 31339
imp 31340 18
imp 31341 18
* 166 12948
+ 31343 30952
+ 31344 30572
+ 31345 1707
+ 31346 13
* 1 12948
+ 31348 30947
+ 31349 30566
+ 31350 1723
+ 31351 14
= 31347 31352
* 9 12948
+ 31354 30964
+ 30555 31355
+ 31356 30572
+ 31357 1742
+ 31358 13
* 0 12948
+ 31360 30958
+ 30560 31361
+ 31362 30566
+ 31363 1760
+ 31364 13
= 31359 31365
imp 31366 18
imp 31353 31367
imp 31368 18
imp 31369 18
all 31370
imp 31371 18
imp 31372 18
all 31373
imp 31374 18
imp 31375 18
all 31376
imp 31377 18
imp 31378 18
all 31379
imp 31380 18
imp 31381 18
all 31382
imp 31383 18
imp 31384 18
all 31385
imp 31386 18
imp 31387 18
all 31388
imp 31389 18
imp 31390 18
all 31391
imp 31392 18
+ 15643 237
+ 15647 234
= 31394 31395
+ 15653 285
+ 15658 239
= 31397 31398
imp 31399 18
imp 31396 31400
imp 31401 18
imp 31402 18
imp 15640 31403
imp 31404 18
imp 31405 18
all 31406
imp 31407 18
imp 31408 18
all 31409
imp 31410 18
imp 31411 18
all 31412
imp 31413 18
imp 31414 18
all 31415
imp 31416 18
imp 31417 2081
imp 31418 18
imp 31419 18
imp 1108 31420
imp 31421 18
imp 31422 18
imp 31393 31423
imp 31424 18
imp 31425 18
imp 1689 31426
imp 31427 18
imp 31428 18
imp 1664 31429
imp 31430 18
imp 31431 18
imp 31342 31432
imp 31433 18
imp 31434 18
imp 1616 31435
imp 31436 18
imp 31437 18
all 31438
imp 31439 18
imp 31440 18
all 31441
imp 31442 18
imp 31443 18
all 31444
imp 31445 18
imp 31446 18
all 31447
imp 31448 18
imp 31449 18
all 31450
imp 31451 18
imp 31452 18
all 31453
imp 31454 18
imp 31455 18
all 31456
imp 31457 18
imp 31458 18
all 31459
imp 31460 18
imp 31461 18
all 31462
imp 31463 18
imp 31464 18
all 31465
imp 31466 18
imp 31467 18
all 31468
imp 31469 18
imp 31470 18
all 31471
imp 31472 18
imp 31473 18
all 31474
imp 31475 18
imp 31476 18
all 31477
imp 31478 18
imp 31479 18
all 31480
imp 31481 18
imp 31482 18
all 31483
imp 31484 18
imp 1607 31485
imp 31320 31486
imp 31302 31487
imp 31241 31488
imp 31217 31489
imp 1191 31490
imp 1155 31491
imp 1108 31492
imp 31193 31493
imp 31146 31494
imp 25003 31495
imp 925 31496
imp 886 31497
all 31498
all 31499
all 31500
all 31501
all 31502
all 31503
all 31504
all 31505
all 31506
all 31507
all 31508
all 31509
all 31510
all 31511
all 31512
all 31513
all 31514
all 31515
all 31516
all 31517
all 31518
all 31519
all 31520
all 31521
all 31522
all 31523
all 31524
all 31525
imp 19624 954
imp 31527 18
imp 31528 18
all 31529
imp 31530 18
imp 31531 18
all 31532
imp 31533 18
imp 31534 18
all 31535
imp 31536 18
imp 31537 18
all 31538
imp 31539 18
imp 31540 18
+ 7420 982
+ 25408 31542
+ 31543 13
+ 7427 995
+ 25413 31545
+ 31546 14
= 31544 31547
+ 1009 7415
+ 31549 982
+ 25420 31550
+ 31551 13
+ 1024 7409
+ 31553 995
+ 25426 31554
+ 31555 13
= 31552 31556
imp 31557 18
imp 31548 31558
imp 31559 18
imp 31560 18
all 31561
imp 31562 18
imp 31563 18
all 31564
imp 31565 18
imp 31566 18
all 31567
imp 31568 18
imp 31569 18
all 31570
imp 31571 18
imp 31572 18
all 31573
imp 31574 18
imp 31575 18
all 31576
imp 31577 18
imp 31578 18
all 31579
imp 31580 18
imp 31581 18
all 31582
imp 31583 18
+ 15020 262
+ 15024 259
= 31585 31586
+ 15030 271
+ 15035 264
= 31588 31589
imp 31590 18
imp 31587 31591
imp 31592 18
imp 31593 18
imp 15017 31594
imp 31595 18
imp 31596 18
all 31597
imp 31598 18
imp 31599 18
all 31600
imp 31601 18
imp 31602 18
all 31603
imp 31604 18
imp 31605 18
all 31606
imp 31607 18
+ 12243 276
+ 12247 273
= 31609 31610
+ 12253 373
+ 12258 278
= 31612 31613
imp 31614 18
imp 31611 31615
imp 31616 18
imp 31617 18
imp 12240 31618
imp 31619 18
imp 31620 18
all 31621
imp 31622 18
imp 31623 18
all 31624
imp 31625 18
imp 31626 18
all 31627
imp 31628 18
imp 31629 18
all 31630
imp 31631 18
+ 8160 1339
+ 31633 6
+ 8164 1347
+ 31635 5
= 31634 31636
* 2482 292
+ 31638 31258
* 292 2482
+ 31640 31260
+ 31639 31641
+ 31642 1339
+ 31643 15
* 2475 292
* 2482 466
+ 31645 31646
* 466 2482
* 292 2475
+ 31648 31649
+ 31647 31650
+ 31651 1347
+ 31652 30
= 31644 31653
imp 31654 18
imp 31637 31655
imp 31656 18
+ 8183 1378
+ 31658 394
+ 8187 1386
+ 31660 364
= 31659 31661
+ 1392 8192
+ 31663 1378
+ 31664 507
+ 1401 8197
+ 31666 1386
+ 31667 384
= 31665 31668
imp 31669 18
imp 31662 31670
imp 31671 18
imp 31672 18
imp 31657 31673
imp 31674 18
imp 31675 18
all 31676
imp 31677 18
imp 31678 18
all 31679
imp 31680 18
imp 31681 18
all 31682
imp 31683 18
imp 31684 18
all 31685
imp 31686 18
+ 14979 31306
+ 31688 6947
+ 31689 262
* 14 6981
+ 31691 14767
+ 31692 6964
+ 31693 259
= 31690 31694
+ 6947 31692
+ 31696 6947
+ 31697 271
+ 6964 31688
+ 31699 6964
+ 31700 264
= 31698 31701
imp 31702 18
imp 31695 31703
imp 31704 18
+ 893 11946
+ 901 12195
= 31706 31707
+ 905 11262
+ 908 11607
= 31709 31710
imp 31711 18
imp 31708 31712
imp 31713 18
imp 31714 18
all 31715
imp 31716 18
imp 31717 18
all 31718
imp 31719 18
imp 31720 18
all 31721
imp 31722 18
imp 31723 18
all 31724
imp 31725 18
imp 31726 18
* 166 13196
+ 31728 31348
+ 31729 30965
+ 31730 1707
+ 31731 13
* 1 13196
+ 31733 31343
+ 31734 30959
+ 31735 1723
+ 31736 14
= 31732 31737
* 9 13196
+ 31739 31360
+ 30948 31740
+ 31741 30965
+ 31742 1742
+ 31743 13
* 0 13196
+ 31745 31354
+ 30953 31746
+ 31747 30959
+ 31748 1760
+ 31749 13
= 31744 31750
imp 31751 18
imp 31738 31752
imp 31753 18
imp 31754 18
all 31755
imp 31756 18
imp 31757 18
all 31758
imp 31759 18
imp 31760 18
all 31761
imp 31762 18
imp 31763 18
all 31764
imp 31765 18
imp 31766 18
all 31767
imp 31768 18
imp 31769 18
all 31770
imp 31771 18
imp 31772 18
all 31773
imp 31774 18
imp 31775 18
all 31776
imp 31777 18
+ 15835 237
+ 15839 234
= 31779 31780
+ 15845 285
+ 15850 239
= 31782 31783
imp 31784 18
imp 31781 31785
imp 31786 18
imp 31787 18
imp 15832 31788
imp 31789 18
imp 31790 18
all 31791
imp 31792 18
imp 31793 18
all 31794
imp 31795 18
imp 31796 18
all 31797
imp 31798 18
imp 31799 18
all 31800
imp 31801 18
imp 31802 2081
imp 31803 18
imp 31804 18
imp 1108 31805
imp 31806 18
imp 31807 18
imp 31778 31808
imp 31809 18
imp 31810 18
imp 1689 31811
imp 31812 18
imp 31813 18
imp 1664 31814
imp 31815 18
imp 31816 18
imp 31727 31817
imp 31818 18
imp 31819 18
imp 1616 31820
imp 31821 18
imp 31822 18
all 31823
imp 31824 18
imp 31825 18
all 31826
imp 31827 18
imp 31828 18
all 31829
imp 31830 18
imp 31831 18
all 31832
imp 31833 18
imp 31834 18
all 31835
imp 31836 18
imp 31837 18
all 31838
imp 31839 18
imp 31840 18
all 31841
imp 31842 18
imp 31843 18
all 31844
imp 31845 18
imp 31846 18
all 31847
imp 31848 18
imp 31849 18
all 31850
imp 31851 18
imp 31852 18
all 31853
imp 31854 18
imp 31855 18
all 31856
imp 31857 18
imp 31858 18
all 31859
imp 31860 18
imp 31861 18
all 31862
imp 31863 18
imp 31864 18
all 31865
imp 31866 18
imp 31867 18
all 31868
imp 31869 18
imp 1607 31870
imp 31705 31871
imp 31687 31872
imp 31632 31873
imp 31608 31874
imp 1191 31875
imp 1155 31876
imp 1108 31877
imp 31584 31878
imp 31541 31879
imp 25405 31880
imp 925 31881
imp 886 31882
all 31883
all 31884
all 31885
all 31886
all 31887
all 31888
all 31889
all 31890
all 31891
all 31892
all 31893
all 31894
all 31895
all 31896
all 31897
all 31898
all 31899
all 31900
all 31901
all 31902
all 31903
all 31904
all 31905
all 31906
all 31907
all 31908
all 31909
all 31910
all 31911
= 948 20294
imp 31913 954
imp 31914 18
imp 31915 18
all 31916
imp 31917 18
imp 31918 18
all 31919
imp 31920 18
imp 31921 18
all 31922
imp 31923 18
imp 31924 18
all 31925
imp 31926 18
imp 31927 18
+ 1830 386
+ 31929 982
+ 25803 31930
+ 31931 13
+ 1838 376
+ 31933 995
+ 25808 31934
+ 31935 14
= 31932 31936
+ 1850 360
+ 1009 31938
+ 31939 982
+ 25815 31940
+ 31941 13
+ 1859 369
+ 1024 31943
+ 31944 995
+ 25821 31945
+ 31946 13
= 31942 31947
imp 31948 18
imp 31937 31949
imp 31950 18
imp 31951 18
all 31952
imp 31953 18
imp 31954 18
all 31955
imp 31956 18
imp 31957 18
all 31958
imp 31959 18
imp 31960 18
all 31961
imp 31962 18
imp 31963 18
all 31964
imp 31965 18
imp 31966 18
all 31967
imp 31968 18
imp 31969 18
all 31970
imp 31971 18
imp 31972 18
all 31973
imp 31974 18
+ 15230 262
+ 15234 259
= 31976 31977
+ 15240 271
+ 15245 264
= 31979 31980
imp 31981 18
imp 31978 31982
imp 31983 18
imp 31984 18
imp 15227 31985
imp 31986 18
imp 31987 18
all 31988
imp 31989 18
imp 31990 18
all 31991
imp 31992 18
imp 31993 18
all 31994
imp 31995 18
imp 31996 18
all 31997
imp 31998 18
+ 12493 276
+ 12497 273
= 32000 32001
+ 12503 373
+ 12508 278
= 32003 32004
imp 32005 18
imp 32002 32006
imp 32007 18
imp 32008 18
imp 12490 32009
imp 32010 18
imp 32011 18
all 32012
imp 32013 18
imp 32014 18
all 32015
imp 32016 18
imp 32017 18
all 32018
imp 32019 18
imp 32020 18
all 32021
imp 32022 18
+ 8559 1335
+ 32024 1339
+ 32025 6
* 290 2462
* 2462 290
+ 32027 32028
+ 32029 1347
+ 32030 5
= 32026 32031
* 2462 292
+ 32033 1352
* 292 2462
+ 32035 1355
+ 32034 32036
+ 32037 1339
+ 32038 15
* 2462 466
+ 1360 32040
* 466 2462
+ 32042 1364
+ 32041 32043
+ 32044 1347
+ 32045 30
= 32039 32046
imp 32047 18
imp 32032 32048
imp 32049 18
+ 8582 1374
+ 32051 1378
+ 32052 394
+ 8586 1382
+ 32054 1386
+ 32055 364
= 32053 32056
+ 8591 1394
+ 1392 32058
+ 32059 1378
+ 32060 507
+ 8596 1403
+ 1401 32062
+ 32063 1386
+ 32064 384
= 32061 32065
imp 32066 18
imp 32057 32067
imp 32068 18
imp 32069 18
imp 32050 32070
imp 32071 18
imp 32072 18
all 32073
imp 32074 18
imp 32075 18
all 32076
imp 32077 18
imp 32078 18
all 32079
imp 32080 18
imp 32081 18
all 32082
imp 32083 18
+ 15189 31691
+ 32085 31303
+ 32086 262
* 14 6942
+ 32088 14979
+ 32089 31307
+ 32090 259
= 32087 32091
+ 31303 32089
+ 32093 31303
+ 32094 271
+ 31307 32085
+ 32096 31307
+ 32097 264
= 32095 32098
imp 32099 18
imp 32092 32100
imp 32101 18
+ 893 12195
+ 901 12445
= 32103 32104
+ 905 11607
+ 908 11946
= 32106 32107
imp 32108 18
imp 32105 32109
imp 32110 18
imp 32111 18
all 32112
imp 32113 18
imp 32114 18
all 32115
imp 32116 18
imp 32117 18
all 32118
imp 32119 18
imp 32120 18
all 32121
imp 32122 18
imp 32123 18
* 166 13448
+ 32125 31733
+ 32126 31361
+ 32127 1707
+ 32128 13
* 1 13448
+ 32130 31728
+ 32131 31355
+ 32132 1723
+ 32133 14
= 32129 32134
* 9 13448
+ 32136 31745
+ 31344 32137
+ 32138 31361
+ 32139 1742
+ 32140 13
* 0 13448
+ 32142 31739
+ 31349 32143
+ 32144 31355
+ 32145 1760
+ 32146 13
= 32141 32147
imp 32148 18
imp 32135 32149
imp 32150 18
imp 32151 18
all 32152
imp 32153 18
imp 32154 18
all 32155
imp 32156 18
imp 32157 18
all 32158
imp 32159 18
imp 32160 18
all 32161
imp 32162 18
imp 32163 18
all 32164
imp 32165 18
imp 32166 18
all 32167
imp 32168 18
imp 32169 18
all 32170
imp 32171 18
imp 32172 18
all 32173
imp 32174 18
+ 16015 237
+ 16019 234
= 32176 32177
+ 16025 285
+ 16030 239
= 32179 32180
imp 32181 18
imp 32178 32182
imp 32183 18
imp 32184 18
imp 16012 32185
imp 32186 18
imp 32187 18
all 32188
imp 32189 18
imp 32190 18
all 32191
imp 32192 18
imp 32193 18
all 32194
imp 32195 18
imp 32196 18
all 32197
imp 32198 18
imp 32199 2081
imp 32200 18
imp 32201 18
imp 1108 32202
imp 32203 18
imp 32204 18
imp 32175 32205
imp 32206 18
imp 32207 18
imp 1689 32208
imp 32209 18
imp 32210 18
imp 1664 32211
imp 32212 18
imp 32213 18
imp 32124 32214
imp 32215 18
imp 32216 18
imp 1616 32217
imp 32218 18
imp 32219 18
all 32220
imp 32221 18
imp 32222 18
all 32223
imp 32224 18
imp 32225 18
all 32226
imp 32227 18
imp 32228 18
all 32229
imp 32230 18
imp 32231 18
all 32232
imp 32233 18
imp 32234 18
all 32235
imp 32236 18
imp 32237 18
all 32238
imp 32239 18
imp 32240 18
all 32241
imp 32242 18
imp 32243 18
all 32244
imp 32245 18
imp 32246 18
all 32247
imp 32248 18
imp 32249 18
all 32250
imp 32251 18
imp 32252 18
all 32253
imp 32254 18
imp 32255 18
all 32256
imp 32257 18
imp 32258 18
all 32259
imp 32260 18
imp 32261 18
all 32262
imp 32263 18
imp 32264 18
all 32265
imp 32266 18
imp 1607 32267
imp 32102 32268
imp 32084 32269
imp 32023 32270
imp 31999 32271
imp 1191 32272
imp 1155 32273
imp 1108 32274
imp 31975 32275
imp 31928 32276
imp 25800 32277
imp 925 32278
imp 886 32279
all 32280
all 32281
all 32282
all 32283
all 32284
all 32285
all 32286
all 32287
all 32288
all 32289
all 32290
all 32291
all 32292
all 32293
all 32294
all 32295
all 32296
all 32297
all 32298
all 32299
all 32300
all 32301
all 32302
all 32303
all 32304
all 32305
all 32306
all 32307
all 32308
all 32309
+ 26181 983
+ 32311 13
+ 26186 996
+ 32313 14
= 32312 32314
+ 26193 1012
+ 32316 13
+ 26199 1027
+ 32318 13
= 32317 32319
imp 32320 18
imp 32315 32321
imp 32322 18
imp 32323 18
all 32324
imp 32325 18
imp 32326 18
all 32327
imp 32328 18
imp 32329 18
all 32330
imp 32331 18
imp 32332 18
all 32333
imp 32334 18
imp 32335 18
all 32336
imp 32337 18
imp 32338 18
all 32339
imp 32340 18
imp 32341 18
all 32342
imp 32343 18
imp 32344 18
all 32345
imp 32346 18
+ 15438 262
+ 15442 259
= 32348 32349
+ 15448 271
+ 15453 264
= 32351 32352
imp 32353 18
imp 32350 32354
imp 32355 18
imp 32356 18
imp 15435 32357
imp 32358 18
imp 32359 18
all 32360
imp 32361 18
imp 32362 18
all 32363
imp 32364 18
imp 32365 18
all 32366
imp 32367 18
imp 32368 18
all 32369
imp 32370 18
+ 12744 276
+ 12748 273
= 32372 32373
+ 12754 373
+ 12759 278
= 32375 32376
imp 32377 18
imp 32374 32378
imp 32379 18
imp 32380 18
imp 12741 32381
imp 32382 18
imp 32383 18
all 32384
imp 32385 18
imp 32386 18
all 32387
imp 32388 18
imp 32389 18
all 32390
imp 32391 18
imp 32392 18
all 32393
imp 32394 18
+ 15397 32088
+ 32396 31688
+ 32397 262
* 14 6961
+ 32399 15189
+ 32400 31692
+ 32401 259
= 32398 32402
+ 31688 32400
+ 32404 31688
+ 32405 271
+ 31692 32396
+ 32407 31692
+ 32408 264
= 32406 32409
imp 32410 18
imp 32403 32411
imp 32412 18
+ 893 12445
+ 901 12696
= 32414 32415
+ 905 11946
+ 908 12195
= 32417 32418
imp 32419 18
imp 32416 32420
imp 32421 18
imp 32422 18
all 32423
imp 32424 18
imp 32425 18
all 32426
imp 32427 18
imp 32428 18
all 32429
imp 32430 18
imp 32431 18
all 32432
imp 32433 18
imp 32434 18
* 166 13693
+ 32436 32130
+ 32437 31746
+ 32438 1707
+ 32439 13
* 1 13693
+ 32441 32125
+ 32442 31740
+ 32443 1723
+ 32444 14
= 32440 32445
* 9 13693
+ 32447 32142
+ 31729 32448
+ 32449 31746
+ 32450 1742
+ 32451 13
* 0 13693
+ 32453 32136
+ 31734 32454
+ 32455 31740
+ 32456 1760
+ 32457 13
= 32452 32458
imp 32459 18
imp 32446 32460
imp 32461 18
imp 32462 18
all 32463
imp 32464 18
imp 32465 18
all 32466
imp 32467 18
imp 32468 18
all 32469
imp 32470 18
imp 32471 18
all 32472
imp 32473 18
imp 32474 18
all 32475
imp 32476 18
imp 32477 18
all 32478
imp 32479 18
imp 32480 18
all 32481
imp 32482 18
imp 32483 18
all 32484
imp 32485 18
+ 16189 237
+ 16193 234
= 32487 32488
+ 16199 285
+ 16204 239
= 32490 32491
imp 32492 18
imp 32489 32493
imp 32494 18
imp 32495 18
imp 16186 32496
imp 32497 18
imp 32498 18
all 32499
imp 32500 18
imp 32501 18
all 32502
imp 32503 18
imp 32504 18
all 32505
imp 32506 18
imp 32507 18
all 32508
imp 32509 18
imp 32510 2081
imp 32511 18
imp 32512 18
imp 1108 32513
imp 32514 18
imp 32515 18
imp 32486 32516
imp 32517 18
imp 32518 18
imp 1689 32519
imp 32520 18
imp 32521 18
imp 1664 32522
imp 32523 18
imp 32524 18
imp 32435 32525
imp 32526 18
imp 32527 18
imp 1616 32528
imp 32529 18
imp 32530 18
all 32531
imp 32532 18
imp 32533 18
all 32534
imp 32535 18
imp 32536 18
all 32537
imp 32538 18
imp 32539 18
all 32540
imp 32541 18
imp 32542 18
all 32543
imp 32544 18
imp 32545 18
all 32546
imp 32547 18
imp 32548 18
all 32549
imp 32550 18
imp 32551 18
all 32552
imp 32553 18
imp 32554 18
all 32555
imp 32556 18
imp 32557 18
all 32558
imp 32559 18
imp 32560 18
all 32561
imp 32562 18
imp 32563 18
all 32564
imp 32565 18
imp 32566 18
all 32567
imp 32568 18
imp 32569 18
all 32570
imp 32571 18
imp 32572 18
all 32573
imp 32574 18
imp 32575 18
all 32576
imp 32577 18
imp 1607 32578
imp 32413 32579
imp 1426 32580
imp 32395 32581
imp 32371 32582
imp 1191 32583
imp 1155 32584
imp 1108 32585
imp 32347 32586
imp 969 32587
imp 26178 32588
imp 925 32589
imp 886 32590
all 32591
all 32592
all 32593
all 32594
all 32595
all 32596
all 32597
all 32598
all 32599
all 32600
all 32601
all 32602
all 32603
all 32604
all 32605
all 32606
all 32607
all 32608
all 32609
all 32610
all 32611
all 32612
all 32613
all 32614
all 32615
all 32616
all 32617
all 32618
all 32619
all 32620
all 32621
= 929 26566
imp 32623 18
imp 26564 32624
imp 32625 18
imp 32626 18
all 32627
imp 32628 18
imp 32629 18
all 32630
imp 32631 18
imp 32632 18
all 32633
imp 32634 18
imp 32635 18
all 32636
imp 32637 18
imp 32638 18
+ 25818 977
+ 26585 32640
+ 32641 983
+ 32642 13
+ 25812 990
+ 26590 32644
+ 32645 996
+ 32646 14
= 32643 32647
+ 25801 1001
+ 32649 26596
+ 32650 32640
+ 32651 1012
+ 32652 13
+ 25806 1016
+ 32654 26602
+ 32655 32644
+ 32656 1027
+ 32657 13
= 32653 32658
imp 32659 18
imp 32648 32660
imp 32661 18
imp 32662 18
all 32663
imp 32664 18
imp 32665 18
all 32666
imp 32667 18
imp 32668 18
all 32669
imp 32670 18
imp 32671 18
all 32672
imp 32673 18
imp 32674 18
all 32675
imp 32676 18
imp 32677 18
all 32678
imp 32679 18
imp 32680 18
all 32681
imp 32682 18
imp 32683 18
all 32684
imp 32685 18
+ 15643 262
+ 15647 259
= 32687 32688
+ 15653 271
+ 15658 264
= 32690 32691
imp 32692 18
imp 32689 32693
imp 32694 18
imp 32695 18
imp 15640 32696
imp 32697 18
imp 32698 18
all 32699
imp 32700 18
imp 32701 18
all 32702
imp 32703 18
imp 32704 18
all 32705
imp 32706 18
imp 32707 18
all 32708
imp 32709 18
* 285 6547
* 6547 285
+ 32711 32712
+ 8055 32713
+ 32714 6
+ 7633 1287
+ 8064 32716
+ 32717 5
= 32715 32718
* 6644 285
+ 8065 32720
* 285 6644
+ 12980 32722
+ 32721 32723
+ 32724 32713
+ 32725 15
* 6741 285
+ 7645 32727
* 285 6741
+ 32729 7644
+ 32728 32730
+ 32731 32716
+ 32732 30
= 32726 32733
imp 32734 18
imp 32719 32735
imp 32736 18
+ 12505 981
+ 12995 32738
+ 32739 276
+ 12500 994
+ 12999 32741
+ 32742 273
= 32740 32743
+ 12491 1008
+ 32745 13004
+ 32746 32738
+ 32747 373
+ 12495 1023
+ 32749 13009
+ 32750 32741
+ 32751 278
= 32748 32752
imp 32753 18
imp 32744 32754
imp 32755 18
imp 32756 18
imp 32737 32757
imp 32758 18
imp 32759 18
all 32760
imp 32761 18
imp 32762 18
all 32763
imp 32764 18
imp 32765 18
all 32766
imp 32767 18
imp 32768 18
all 32769
imp 32770 18
+ 15602 32399
+ 32772 32085
+ 32773 262
* 14 10597
+ 32775 15397
+ 32776 32089
+ 32777 259
= 32774 32778
+ 32085 32776
+ 32780 32085
+ 32781 271
+ 32089 32772
+ 32783 32089
+ 32784 264
= 32782 32785
imp 32786 18
imp 32779 32787
imp 32788 18
+ 893 12696
+ 901 12948
= 32790 32791
+ 908 12445
= 1623 32793
imp 32794 18
imp 32792 32795
imp 32796 18
imp 32797 18
all 32798
imp 32799 18
imp 32800 18
all 32801
imp 32802 18
imp 32803 18
all 32804
imp 32805 18
imp 32806 18
all 32807
imp 32808 18
imp 32809 18
* 166 13939
+ 32811 32441
+ 32142 1698
+ 32812 32813
+ 32814 1707
+ 32815 13
* 1 13939
+ 32817 32436
+ 32136 1714
+ 32818 32819
+ 32820 1723
+ 32821 14
= 32816 32822
+ 32125 1728
* 9 13939
+ 32825 32453
+ 32824 32826
+ 32827 32813
+ 32828 1742
+ 32829 13
+ 32130 1746
* 0 13939
+ 32832 32447
+ 32831 32833
+ 32834 32819
+ 32835 1760
+ 32836 13
= 32830 32837
imp 32838 18
imp 32823 32839
imp 32840 18
imp 32841 18
all 32842
imp 32843 18
imp 32844 18
all 32845
imp 32846 18
imp 32847 18
all 32848
imp 32849 18
imp 32850 18
all 32851
imp 32852 18
imp 32853 18
all 32854
imp 32855 18
imp 32856 18
all 32857
imp 32858 18
imp 32859 18
all 32860
imp 32861 18
imp 32862 18
all 32863
imp 32864 18
* 1622 12445
* 12445 1622
+ 32866 32867
+ 13155 32868
+ 32869 6
+ 12656 1803
+ 13163 32871
+ 32872 5
= 32870 32873
* 12696 1622
+ 13164 32875
* 1622 12696
+ 16347 32877
+ 32876 32878
+ 32879 32868
+ 32880 15
* 12948 1622
+ 12915 32882
* 1622 12948
+ 32884 12914
+ 32883 32885
+ 32886 32871
+ 32887 30
= 32881 32888
imp 32889 18
imp 32874 32890
imp 32891 18
+ 16027 1834
+ 16362 32893
+ 32894 237
+ 16022 1842
+ 16366 32896
+ 32897 234
= 32895 32898
+ 16013 1848
+ 32900 16371
+ 32901 32893
+ 32902 285
+ 16017 1857
+ 32904 16376
+ 32905 32896
+ 32906 239
= 32903 32907
imp 32908 18
imp 32899 32909
imp 32910 18
imp 32911 18
imp 32892 32912
imp 32913 18
imp 32914 18
all 32915
imp 32916 18
imp 32917 18
all 32918
imp 32919 18
imp 32920 18
all 32921
imp 32922 18
imp 32923 18
all 32924
imp 32925 18
imp 32926 2081
imp 32927 18
imp 32928 18
imp 1108 32929
imp 32930 18
imp 32931 18
imp 32865 32932
imp 32933 18
imp 32934 18
imp 1689 32935
imp 32936 18
imp 32937 18
imp 1664 32938
imp 32939 18
imp 32940 18
imp 32810 32941
imp 32942 18
imp 32943 18
imp 1616 32944
imp 32945 18
imp 32946 18
all 32947
imp 32948 18
imp 32949 18
all 32950
imp 32951 18
imp 32952 18
all 32953
imp 32954 18
imp 32955 18
all 32956
imp 32957 18
imp 32958 18
all 32959
imp 32960 18
imp 32961 18
all 32962
imp 32963 18
imp 32964 18
all 32965
imp 32966 18
imp 32967 18
all 32968
imp 32969 18
imp 32970 18
all 32971
imp 32972 18
imp 32973 18
all 32974
imp 32975 18
imp 32976 18
all 32977
imp 32978 18
imp 32979 18
all 32980
imp 32981 18
imp 32982 18
all 32983
imp 32984 18
imp 32985 18
all 32986
imp 32987 18
imp 32988 18
all 32989
imp 32990 18
imp 32991 18
all 32992
imp 32993 18
imp 1607 32994
imp 32789 32995
imp 1426 32996
imp 32771 32997
imp 32710 32998
imp 1191 32999
imp 1155 33000
imp 1108 33001
imp 32686 33002
imp 969 33003
imp 32639 33004
imp 925 33005
imp 886 33006
all 33007
all 33008
all 33009
all 33010
all 33011
all 33012
all 33013
all 33014
all 33015
all 33016
all 33017
all 33018
all 33019
all 33020
all 33021
all 33022
all 33023
all 33024
all 33025
all 33026
all 33027
all 33028
all 33029
all 33030
all 33031
all 33032
all 33033
all 33034
all 33035
all 33036
all 33037
all 33038
imp 26966 932
imp 33040 18
imp 33041 18
all 33042
imp 33043 18
imp 33044 18
all 33045
imp 33046 18
imp 33047 18
all 33048
imp 33049 18
imp 33050 18
all 33051
imp 33052 18
imp 33053 18
+ 26987 978
+ 33055 983
+ 33056 13
+ 26992 991
+ 33058 996
+ 33059 14
= 33057 33060
+ 1002 26998
+ 33062 978
+ 33063 1012
+ 33064 13
+ 1017 27004
+ 33066 991
+ 33067 1027
+ 33068 13
= 33065 33069
imp 33070 18
imp 33061 33071
imp 33072 18
imp 33073 18
all 33074
imp 33075 18
imp 33076 18
all 33077
imp 33078 18
imp 33079 18
all 33080
imp 33081 18
imp 33082 18
all 33083
imp 33084 18
imp 33085 18
all 33086
imp 33087 18
imp 33088 18
all 33089
imp 33090 18
imp 33091 18
all 33092
imp 33093 18
imp 33094 18
all 33095
imp 33096 18
+ 15835 262
+ 15839 259
= 33098 33099
+ 15845 271
+ 15850 264
= 33101 33102
imp 33103 18
imp 33100 33104
imp 33105 18
imp 33106 18
imp 15832 33107
imp 33108 18
imp 33109 18
all 33110
imp 33111 18
imp 33112 18
all 33113
imp 33114 18
imp 33115 18
all 33116
imp 33117 18
imp 33118 18
all 33119
imp 33120 18
+ 8457 1283
+ 33122 6
+ 8465 1288
+ 33124 5
= 33123 33125
* 6838 239
+ 33127 32727
* 239 6838
+ 33129 32729
+ 33128 33130
+ 33131 1283
+ 33132 15
* 6741 239
* 6838 285
+ 33134 33135
* 285 6838
* 239 6741
+ 33137 33138
+ 33136 33139
+ 33140 1288
+ 33141 30
= 33133 33142
imp 33143 18
imp 33126 33144
imp 33145 18
+ 13243 982
+ 33147 276
+ 13247 995
+ 33149 273
= 33148 33150
+ 1009 13252
+ 33152 982
+ 33153 373
+ 1024 13257
+ 33155 995
+ 33156 278
= 33154 33157
imp 33158 18
imp 33151 33159
imp 33160 18
imp 33161 18
imp 33146 33162
imp 33163 18
imp 33164 18
all 33165
imp 33166 18
imp 33167 18
all 33168
imp 33169 18
imp 33170 18
all 33171
imp 33172 18
imp 33173 18
all 33174
imp 33175 18
+ 15794 32775
+ 33177 32396
+ 33178 262
* 14 10913
+ 33180 15602
+ 33181 32400
+ 33182 259
= 33179 33183
+ 32396 33181
+ 33185 32396
+ 33186 271
+ 32400 33177
+ 33188 32400
+ 33189 264
= 33187 33190
imp 33191 18
imp 33184 33192
imp 33193 18
+ 893 12948
+ 901 13196
= 33195 33196
imp 33197 1627
imp 33198 18
imp 33199 18
all 33200
imp 33201 18
imp 33202 18
all 33203
imp 33204 18
imp 33205 18
all 33206
imp 33207 18
imp 33208 18
all 33209
imp 33210 18
imp 33211 18
* 166 14136
+ 33213 32817
+ 33214 1699
+ 33215 1707
+ 33216 13
* 1 14136
+ 33218 32811
+ 33219 1715
+ 33220 1723
+ 33221 14
= 33217 33222
* 9 14136
+ 33224 32832
+ 1729 33225
+ 33226 1699
+ 33227 1742
+ 33228 13
* 0 14136
+ 33230 32825
+ 1747 33231
+ 33232 1715
+ 33233 1760
+ 33234 13
= 33229 33235
imp 33236 18
imp 33223 33237
imp 33238 18
imp 33239 18
all 33240
imp 33241 18
imp 33242 18
all 33243
imp 33244 18
imp 33245 18
all 33246
imp 33247 18
imp 33248 18
all 33249
imp 33250 18
imp 33251 18
all 33252
imp 33253 18
imp 33254 18
all 33255
imp 33256 18
imp 33257 18
all 33258
imp 33259 18
imp 33260 18
all 33261
imp 33262 18
+ 13406 1796
+ 33264 6
+ 13414 1804
+ 33266 5
= 33265 33267
* 13196 1624
+ 33269 32882
* 1624 13196
+ 33271 32884
+ 33270 33272
+ 33273 1796
+ 33274 15
* 12948 1624
* 13196 1622
+ 33276 33277
* 1622 13196
* 1624 12948
+ 33279 33280
+ 33278 33281
+ 33282 1804
+ 33283 30
= 33275 33284
imp 33285 18
imp 33268 33286
imp 33287 18
+ 16516 1835
+ 33289 237
+ 16521 1843
+ 33291 234
= 33290 33292
+ 1849 16528
+ 33294 1835
+ 33295 285
+ 1858 16534
+ 33297 1843
+ 33298 239
= 33296 33299
imp 33300 18
imp 33293 33301
imp 33302 18
imp 33303 18
imp 33288 33304
imp 33305 18
imp 33306 18
all 33307
imp 33308 18
imp 33309 18
all 33310
imp 33311 18
imp 33312 18
all 33313
imp 33314 18
imp 33315 18
all 33316
imp 33317 18
imp 33318 2081
imp 33319 18
imp 33320 18
imp 1108 33321
imp 33322 18
imp 33323 18
imp 33263 33324
imp 33325 18
imp 33326 18
imp 1689 33327
imp 33328 18
imp 33329 18
imp 1664 33330
imp 33331 18
imp 33332 18
imp 33212 33333
imp 33334 18
imp 33335 18
imp 1616 33336
imp 33337 18
imp 33338 18
all 33339
imp 33340 18
imp 33341 18
all 33342
imp 33343 18
imp 33344 18
all 33345
imp 33346 18
imp 33347 18
all 33348
imp 33349 18
imp 33350 18
all 33351
imp 33352 18
imp 33353 18
all 33354
imp 33355 18
imp 33356 18
all 33357
imp 33358 18
imp 33359 18
all 33360
imp 33361 18
imp 33362 18
all 33363
imp 33364 18
imp 33365 18
all 33366
imp 33367 18
imp 33368 18
all 33369
imp 33370 18
imp 33371 18
all 33372
imp 33373 18
imp 33374 18
all 33375
imp 33376 18
imp 33377 18
all 33378
imp 33379 18
imp 33380 18
all 33381
imp 33382 18
imp 33383 18
all 33384
imp 33385 18
imp 1607 33386
imp 33194 33387
imp 1426 33388
imp 33176 33389
imp 33121 33390
imp 1191 33391
imp 1155 33392
imp 1108 33393
imp 33097 33394
imp 969 33395
imp 33054 33396
imp 925 33397
imp 886 33398
all 33399
all 33400
all 33401
all 33402
all 33403
all 33404
all 33405
all 33406
all 33407
all 33408
all 33409
all 33410
all 33411
all 33412
all 33413
all 33414
all 33415
all 33416
all 33417
all 33418
all 33419
all 33420
all 33421
all 33422
all 33423
all 33424
all 33425
all 33426
all 33427
all 33428
all 33429
all 33430
all 33431
= 926 27366
imp 33433 932
imp 33434 18
imp 33435 18
all 33436
imp 33437 18
imp 33438 18
all 33439
imp 33440 18
imp 33441 18
all 33442
imp 33443 18
imp 33444 18
all 33445
imp 33446 18
imp 33447 18
+ 27387 973
+ 33449 978
+ 33450 983
+ 33451 13
+ 27392 987
+ 33453 991
+ 33454 996
+ 33455 14
= 33452 33456
+ 27398 1004
+ 1002 33458
+ 33459 978
+ 33460 1012
+ 33461 13
+ 27404 1019
+ 1017 33463
+ 33464 991
+ 33465 1027
+ 33466 13
= 33462 33467
imp 33468 18
imp 33457 33469
imp 33470 18
imp 33471 18
all 33472
imp 33473 18
imp 33474 18
all 33475
imp 33476 18
imp 33477 18
all 33478
imp 33479 18
imp 33480 18
all 33481
imp 33482 18
imp 33483 18
all 33484
imp 33485 18
imp 33486 18
all 33487
imp 33488 18
imp 33489 18
all 33490
imp 33491 18
imp 33492 18
all 33493
imp 33494 18
+ 16015 262
+ 16019 259
= 33496 33497
+ 16025 271
+ 16030 264
= 33499 33500
imp 33501 18
imp 33498 33502
imp 33503 18
imp 33504 18
imp 16012 33505
imp 33506 18
imp 33507 18
all 33508
imp 33509 18
imp 33510 18
all 33511
imp 33512 18
imp 33513 18
all 33514
imp 33515 18
imp 33516 18
all 33517
imp 33518 18
+ 8854 329
+ 33520 1283
+ 33521 6
* 237 6945
* 6945 237
+ 33523 33524
+ 33525 1288
+ 33526 5
= 33522 33527
* 6945 239
+ 33529 1292
* 239 6945
+ 33531 1294
+ 33530 33532
+ 33533 1283
+ 33534 15
* 6945 285
+ 322 33536
* 285 6945
+ 33538 321
+ 33537 33539
+ 33540 1288
+ 33541 30
= 33535 33542
imp 33543 18
imp 33528 33544
imp 33545 18
+ 13494 386
+ 33547 982
+ 33548 276
+ 13498 376
+ 33550 995
+ 33551 273
= 33549 33552
+ 13503 360
+ 1009 33554
+ 33555 982
+ 33556 373
+ 13508 369
+ 1024 33558
+ 33559 995
+ 33560 278
= 33557 33561
imp 33562 18
imp 33553 33563
imp 33564 18
imp 33565 18
imp 33546 33566
imp 33567 18
imp 33568 18
all 33569
imp 33570 18
imp 33571 18
all 33572
imp 33573 18
imp 33574 18
all 33575
imp 33576 18
imp 33577 18
all 33578
imp 33579 18
+ 15974 33180
+ 33581 32772
+ 33582 262
* 14 11262
+ 33584 15794
+ 33585 32776
+ 33586 259
= 33583 33587
+ 32772 33585
+ 33589 32772
+ 33590 271
+ 32776 33581
+ 33592 32776
+ 33593 264
= 33591 33594
imp 33595 18
imp 33588 33596
imp 33597 18
+ 901 13448
= 1618 33599
imp 33600 1627
imp 33601 18
imp 33602 18
all 33603
imp 33604 18
imp 33605 18
all 33606
imp 33607 18
imp 33608 18
all 33609
imp 33610 18
imp 33611 18
all 33612
imp 33613 18
imp 33614 18
* 166 14343
+ 33616 1693
+ 33617 1699
+ 33618 1707
+ 33619 13
* 1 14343
+ 33621 1711
+ 33622 1715
+ 33623 1723
+ 33624 14
= 33620 33625
* 9 14343
+ 33627 1731
+ 1729 33628
+ 33629 1699
+ 33630 1742
+ 33631 13
* 0 14343
+ 33633 1749
+ 1747 33634
+ 33635 1715
+ 33636 1760
+ 33637 13
= 33632 33638
imp 33639 18
imp 33626 33640
imp 33641 18
imp 33642 18
all 33643
imp 33644 18
imp 33645 18
all 33646
imp 33647 18
imp 33648 18
all 33649
imp 33650 18
imp 33651 18
all 33652
imp 33653 18
imp 33654 18
all 33655
imp 33656 18
imp 33657 18
all 33658
imp 33659 18
imp 33660 18
all 33661
imp 33662 18
imp 33663 18
all 33664
imp 33665 18
+ 13649 1792
+ 33667 1796
+ 33668 6
* 1617 13448
* 13448 1617
+ 33670 33671
+ 33672 1804
+ 33673 5
= 33669 33674
* 13448 1624
+ 33676 1809
* 1624 13448
+ 33678 1812
+ 33677 33679
+ 33680 1796
+ 33681 15
* 13448 1622
+ 1817 33683
* 1622 13448
+ 33685 1821
+ 33684 33686
+ 33687 1804
+ 33688 30
= 33682 33689
imp 33690 18
imp 33675 33691
imp 33692 18
+ 16668 1831
+ 33694 1835
+ 33695 237
+ 16672 1839
+ 33697 1843
+ 33698 234
= 33696 33699
+ 16677 1851
+ 1849 33701
+ 33702 1835
+ 33703 285
+ 16682 1860
+ 1858 33705
+ 33706 1843
+ 33707 239
= 33704 33708
imp 33709 18
imp 33700 33710
imp 33711 18
imp 33712 18
imp 33693 33713
imp 33714 18
imp 33715 18
all 33716
imp 33717 18
imp 33718 18
all 33719
imp 33720 18
imp 33721 18
all 33722
imp 33723 18
imp 33724 18
all 33725
imp 33726 18
imp 33727 2081
imp 33728 18
imp 33729 18
imp 1108 33730
imp 33731 18
imp 33732 18
imp 33666 33733
imp 33734 18
imp 33735 18
imp 1689 33736
imp 33737 18
imp 33738 18
imp 1664 33739
imp 33740 18
imp 33741 18
imp 33615 33742
imp 33743 18
imp 33744 18
imp 1616 33745
imp 33746 18
imp 33747 18
all 33748
imp 33749 18
imp 33750 18
all 33751
imp 33752 18
imp 33753 18
all 33754
imp 33755 18
imp 33756 18
all 33757
imp 33758 18
imp 33759 18
all 33760
imp 33761 18
imp 33762 18
all 33763
imp 33764 18
imp 33765 18
all 33766
imp 33767 18
imp 33768 18
all 33769
imp 33770 18
imp 33771 18
all 33772
imp 33773 18
imp 33774 18
all 33775
imp 33776 18
imp 33777 18
all 33778
imp 33779 18
imp 33780 18
all 33781
imp 33782 18
imp 33783 18
all 33784
imp 33785 18
imp 33786 18
all 33787
imp 33788 18
imp 33789 18
all 33790
imp 33791 18
imp 33792 18
all 33793
imp 33794 18
imp 1607 33795
imp 33598 33796
imp 1426 33797
imp 33580 33798
imp 33519 33799
imp 1191 33800
imp 1155 33801
imp 1108 33802
imp 33495 33803
imp 969 33804
imp 33448 33805
imp 925 33806
imp 886 33807
all 33808
all 33809
all 33810
all 33811
all 33812
all 33813
all 33814
all 33815
all 33816
all 33817
all 33818
all 33819
all 33820
all 33821
all 33822
all 33823
all 33824
all 33825
all 33826
all 33827
all 33828
all 33829
all 33830
all 33831
all 33832
all 33833
all 33834
all 33835
all 33836
all 33837
all 33838
all 33839
all 33840
all 33841
+ 16189 262
+ 16193 259
= 33843 33844
+ 16199 271
+ 16204 264
= 33846 33847
imp 33848 18
imp 33845 33849
imp 33850 18
imp 33851 18
imp 16186 33852
imp 33853 18
imp 33854 18
all 33855
imp 33856 18
imp 33857 18
all 33858
imp 33859 18
imp 33860 18
all 33861
imp 33862 18
imp 33863 18
all 33864
imp 33865 18
+ 16148 33584
+ 33867 33177
+ 33868 262
* 14 11607
+ 33870 15974
+ 33871 33181
+ 33872 259
= 33869 33873
+ 33177 33871
+ 33875 33177
+ 33876 271
+ 33181 33867
+ 33878 33181
+ 33879 264
= 33877 33880
imp 33881 18
imp 33874 33882
imp 33883 18
imp 33884 2150
imp 1426 33885
imp 1333 33886
imp 33866 33887
imp 1191 33888
imp 1155 33889
imp 1108 33890
imp 1057 33891
imp 969 33892
imp 947 33893
imp 925 33894
imp 886 33895
all 33896
all 33897
all 33898
all 33899
all 33900
all 33901
all 33902
all 33903
all 33904
all 33905
all 33906
all 33907
all 33908
all 33909
all 33910
all 33911
all 33912
all 33913
all 33914
all 33915
all 33916
all 33917
all 33918
all 33919
all 33920
all 33921
all 33922
all 33923
all 33924
all 33925
all 33926
all 33927
all 33928
all 33929
all 33930
* 232 12445
* 12445 232
+ 33932 33933
+ 13155 33934
+ 33935 6
+ 12656 318
+ 13163 33937
+ 33938 5
= 33936 33939
* 12696 232
+ 13164 33941
* 232 12696
+ 16347 33943
+ 33942 33944
+ 33945 33934
+ 33946 15
* 12948 232
+ 12915 33948
* 232 12948
+ 33950 12914
+ 33949 33951
+ 33952 33937
+ 33953 30
= 33947 33954
imp 33955 18
imp 33940 33956
imp 33957 18
+ 16027 379
+ 16362 33959
+ 33960 262
+ 16022 389
+ 16366 33962
+ 33963 259
= 33961 33964
+ 16013 366
+ 33966 16371
+ 33967 33959
+ 33968 271
+ 16017 357
+ 33970 16376
+ 33971 33962
+ 33972 264
= 33969 33973
imp 33974 18
imp 33965 33975
imp 33976 18
imp 33977 18
imp 33958 33978
imp 33979 18
imp 33980 18
all 33981
imp 33982 18
imp 33983 18
all 33984
imp 33985 18
imp 33986 18
all 33987
imp 33988 18
imp 33989 18
all 33990
imp 33991 18
+ 16322 33870
+ 15974 1431
+ 33993 33994
+ 33995 262
* 14 11946
+ 33997 16148
+ 33584 286
+ 33998 33999
+ 34000 259
= 33996 34001
+ 33994 33998
+ 34003 33994
+ 34004 271
+ 33999 33993
+ 34006 33999
+ 34007 264
= 34005 34008
imp 34009 18
imp 34002 34010
imp 34011 18
imp 34012 2150
imp 1426 34013
imp 1333 34014
imp 33992 34015
imp 1191 34016
imp 1155 34017
imp 1108 34018
imp 1057 34019
imp 969 34020
imp 947 34021
imp 925 34022
imp 886 34023
all 34024
all 34025
all 34026
all 34027
all 34028
all 34029
all 34030
all 34031
all 34032
all 34033
all 34034
all 34035
all 34036
all 34037
all 34038
all 34039
all 34040
all 34041
all 34042
all 34043
all 34044
all 34045
all 34046
all 34047
all 34048
all 34049
all 34050
all 34051
all 34052
all 34053
all 34054
all 34055
all 34056
all 34057
all 34058
all 34059
+ 13406 1197
+ 34061 6
+ 13414 1204
+ 34063 5
= 34062 34064
* 13196 975
+ 34066 33948
* 975 13196
+ 34068 33950
+ 34067 34069
+ 34070 1197
+ 34071 15
* 12948 975
* 13196 232
+ 34073 34074
* 232 13196
* 975 12948
+ 34076 34077
+ 34075 34078
+ 34079 1204
+ 34080 30
= 34072 34081
imp 34082 18
imp 34065 34083
imp 34084 18
+ 16516 1234
+ 34086 262
+ 16521 1241
+ 34088 259
= 34087 34089
+ 1246 16528
+ 34091 1234
+ 34092 271
+ 1254 16534
+ 34094 1241
+ 34095 264
= 34093 34096
imp 34097 18
imp 34090 34098
imp 34099 18
imp 34100 18
imp 34085 34101
imp 34102 18
imp 34103 18
all 34104
imp 34105 18
imp 34106 18
all 34107
imp 34108 18
imp 34109 18
all 34110
imp 34111 18
imp 34112 18
all 34113
imp 34114 18
+ 16464 33997
+ 34116 1432
+ 34117 262
* 14 12195
+ 34119 16322
+ 34120 1439
+ 34121 259
= 34118 34122
+ 1432 34120
+ 34124 1432
+ 34125 271
+ 1439 34116
+ 34127 1439
+ 34128 264
= 34126 34129
imp 34130 18
imp 34123 34131
imp 34132 18
imp 34133 2150
imp 1426 34134
imp 1333 34135
imp 34115 34136
imp 1191 34137
imp 1155 34138
imp 1108 34139
imp 1057 34140
imp 969 34141
imp 947 34142
imp 925 34143
imp 886 34144
all 34145
all 34146
all 34147
all 34148
all 34149
all 34150
all 34151
all 34152
all 34153
all 34154
all 34155
all 34156
all 34157
all 34158
all 34159
all 34160
all 34161
all 34162
all 34163
all 34164
all 34165
all 34166
all 34167
all 34168
all 34169
all 34170
all 34171
all 34172
all 34173
all 34174
all 34175
all 34176
all 34177
all 34178
all 34179
all 34180
all 34181
+ 13649 1193
+ 34183 1197
+ 34184 6
* 972 13448
* 13448 972
+ 34186 34187
+ 34188 1204
+ 34189 5
= 34185 34190
* 13448 975
+ 34192 1209
* 975 13448
+ 34194 1212
+ 34193 34195
+ 34196 1197
+ 34197 15
* 13448 232
+ 1217 34199
* 232 13448
+ 34201 1221
+ 34200 34202
+ 34203 1204
+ 34204 30
= 34198 34205
imp 34206 18
imp 34191 34207
imp 34208 18
+ 16668 1231
+ 34210 1234
+ 34211 262
+ 16672 1238
+ 34213 1241
+ 34214 259
= 34212 34215
+ 16677 1248
+ 1246 34217
+ 34218 1234
+ 34219 271
+ 16682 1256
+ 1254 34221
+ 34222 1241
+ 34223 264
= 34220 34224
imp 34225 18
imp 34216 34226
imp 34227 18
imp 34228 18
imp 34209 34229
imp 34230 18
imp 34231 18
all 34232
imp 34233 18
imp 34234 18
all 34235
imp 34236 18
imp 34237 18
all 34238
imp 34239 18
imp 34240 18
all 34241
imp 34242 18
+ 16623 1428
+ 34244 1432
+ 34245 262
* 14 12445
+ 34247 1436
+ 34248 1439
+ 34249 259
= 34246 34250
+ 1432 34248
+ 34252 1432
+ 34253 271
+ 1439 34244
+ 34255 1439
+ 34256 264
= 34254 34257
imp 34258 18
imp 34251 34259
imp 34260 18
imp 34261 2150
imp 1426 34262
imp 1333 34263
imp 34243 34264
imp 1191 34265
imp 1155 34266
imp 1108 34267
imp 1057 34268
imp 969 34269
imp 947 34270
imp 925 34271
imp 886 34272
all 34273
all 34274
all 34275
all 34276
all 34277
all 34278
all 34279
all 34280
all 34281
all 34282
all 34283
all 34284
all 34285
all 34286
all 34287
all 34288
all 34289
all 34290
all 34291
all 34292
all 34293
all 34294
all 34295
all 34296
all 34297
all 34298
all 34299
all 34300
all 34301
all 34302
all 34303
all 34304
all 34305
all 34306
all 34307
all 34308
all 34309
all 34310
mp 2202 2980 2980
spec 2201 232 34312
spec 34311 234 34313
spec 34182 237 34314
spec 34060 239 34315
spec 33931 257 34316
spec 33842 259 34317
spec 33432 262 34318
spec 33039 264 34319
spec 32622 507 34320
spec 32310 509 34321
spec 31912 512 34322
spec 31526 514 34323
spec 31129 0 34324
spec 30800 5 34325
spec 30367 6 34326
spec 29947 30 34327
spec 29512 285 34328
spec 29154 287 34329
spec 28778 290 34330
spec 28377 292 34331
spec 27974 271 34332
spec 27596 273 34333
spec 27196 276 34334
spec 26797 278 34335
spec 26392 246 34336
spec 26011 108 34337
spec 25614 110 34338
spec 25191 114 34339
spec 24781 466 34340
spec 24413 475 34341
spec 23969 495 34342
spec 23509 485 34343
spec 23044 373 34344
spec 22617 364 34345
spec 22238 394 34346
spec 21645 384 34347
spec 21038 113 34348
spec 20492 166 34349
spec 19859 1 34350
spec 19118 9 34351
mp 96 34352 2980
mp 17790 34353 2980
mp 3034 34354 2980
mp 18343 34355 2980
mp 18321 34356 2980
mp 18284 34357 2980
mp 465 34358 2980
mp 18252 34359 2980
mp 9521 34360 2980
mp 18217 34361 2980
mp 18193 34362 2980
mp 7606 34363 2980
mp 18136 34364 2980
= 44 6961
imp 34366 18
all 34367
imp 34368 18
imp 34369 3475
imp 34370 18
imp 34371 18
imp 2998 34372
imp 34373 18
imp 34374 18
all 34375
imp 34376 18
imp 34377 18
all 34378
imp 34379 18
imp 34380 18
all 34381
imp 34382 18
imp 34383 18
all 34384
imp 34385 18
imp 34386 18
all 34387
imp 34388 18
imp 34389 18
all 34390
imp 34391 18
imp 34392 18
all 34393
imp 34394 18
imp 34395 18
all 34396
imp 34397 18
imp 34398 18
all 34399
imp 34400 18
imp 34401 18
all 34402
imp 34403 18
imp 34404 18
all 34405
imp 34406 18
imp 34407 18
all 34408
imp 34409 18
imp 34410 18
all 34411
imp 34412 18
imp 34413 18
all 34414
imp 34415 18
imp 34416 18
all 34417
imp 34418 18
imp 34419 18
all 34420
imp 34421 18
imp 34422 18
all 34423
imp 34424 18
imp 34425 18
all 34426
imp 34427 18
imp 34428 18
all 34429
imp 34430 18
imp 34431 18
all 34432
imp 34433 18
imp 34434 18
all 34435
imp 34436 18
imp 34437 18
all 34438
imp 34439 18
imp 34440 18
all 34441
imp 34442 18
imp 34443 18
all 34444
imp 34445 18
imp 34446 18
all 34447
imp 34448 18
imp 34449 18
all 34450
imp 34451 18
imp 34452 18
all 34453
imp 34454 18
imp 34455 18
all 34456
imp 34457 18
imp 34458 18
all 34459
imp 34460 18
= 44 10597
imp 34462 18
all 34463
imp 34464 18
imp 34465 3475
imp 34466 18
imp 34467 18
imp 2998 34468
imp 34469 18
imp 34470 18
all 34471
imp 34472 18
imp 34473 18
all 34474
imp 34475 18
imp 34476 18
all 34477
imp 34478 18
imp 34479 18
all 34480
imp 34481 18
imp 34482 18
all 34483
imp 34484 18
imp 34485 18
all 34486
imp 34487 18
imp 34488 18
all 34489
imp 34490 18
imp 34491 18
all 34492
imp 34493 18
imp 34494 18
all 34495
imp 34496 18
imp 34497 18
all 34498
imp 34499 18
imp 34500 18
all 34501
imp 34502 18
imp 34503 18
all 34504
imp 34505 18
imp 34506 18
all 34507
imp 34508 18
imp 34509 18
all 34510
imp 34511 18
imp 34512 18
all 34513
imp 34514 18
imp 34515 18
all 34516
imp 34517 18
imp 34518 18
all 34519
imp 34520 18
imp 34521 18
all 34522
imp 34523 18
imp 34524 18
all 34525
imp 34526 18
imp 34527 18
all 34528
imp 34529 18
imp 34530 18
all 34531
imp 34532 18
imp 34533 18
all 34534
imp 34535 18
imp 34536 18
all 34537
imp 34538 18
imp 34539 18
all 34540
imp 34541 18
imp 34542 18
all 34543
imp 34544 18
imp 34545 18
all 34546
imp 34547 18
imp 34548 18
all 34549
imp 34550 18
imp 34551 18
all 34552
imp 34553 18
imp 34554 18
all 34555
imp 34556 18
= 44 10913
imp 34558 18
all 34559
imp 34560 18
imp 34561 3475
imp 34562 18
imp 34563 18
imp 2998 34564
imp 34565 18
imp 34566 18
all 34567
imp 34568 18
imp 34569 18
all 34570
imp 34571 18
imp 34572 18
all 34573
imp 34574 18
imp 34575 18
all 34576
imp 34577 18
imp 34578 18
all 34579
imp 34580 18
imp 34581 18
all 34582
imp 34583 18
imp 34584 18
all 34585
imp 34586 18
imp 34587 18
all 34588
imp 34589 18
imp 34590 18
all 34591
imp 34592 18
imp 34593 18
all 34594
imp 34595 18
imp 34596 18
all 34597
imp 34598 18
imp 34599 18
all 34600
imp 34601 18
imp 34602 18
all 34603
imp 34604 18
imp 34605 18
all 34606
imp 34607 18
imp 34608 18
all 34609
imp 34610 18
imp 34611 18
all 34612
imp 34613 18
imp 34614 18
all 34615
imp 34616 18
imp 34617 18
all 34618
imp 34619 18
imp 34620 18
all 34621
imp 34622 18
imp 34623 18
all 34624
imp 34625 18
imp 34626 18
all 34627
imp 34628 18
imp 34629 18
all 34630
imp 34631 18
imp 34632 18
all 34633
imp 34634 18
imp 34635 18
all 34636
imp 34637 18
imp 34638 18
all 34639
imp 34640 18
imp 34641 18
all 34642
imp 34643 18
imp 34644 18
all 34645
imp 34646 18
imp 34647 18
all 34648
imp 34649 18
imp 34650 18
all 34651
imp 34652 18
= 44 11262
imp 34654 18
all 34655
imp 34656 18
imp 34657 3475
imp 34658 18
imp 34659 18
imp 2998 34660
imp 34661 18
imp 34662 18
all 34663
imp 34664 18
imp 34665 18
all 34666
imp 34667 18
imp 34668 18
all 34669
imp 34670 18
imp 34671 18
all 34672
imp 34673 18
imp 34674 18
all 34675
imp 34676 18
imp 34677 18
all 34678
imp 34679 18
imp 34680 18
all 34681
imp 34682 18
imp 34683 18
all 34684
imp 34685 18
imp 34686 18
all 34687
imp 34688 18
imp 34689 18
all 34690
imp 34691 18
imp 34692 18
all 34693
imp 34694 18
imp 34695 18
all 34696
imp 34697 18
imp 34698 18
all 34699
imp 34700 18
imp 34701 18
all 34702
imp 34703 18
imp 34704 18
all 34705
imp 34706 18
imp 34707 18
all 34708
imp 34709 18
imp 34710 18
all 34711
imp 34712 18
imp 34713 18
all 34714
imp 34715 18
imp 34716 18
all 34717
imp 34718 18
imp 34719 18
all 34720
imp 34721 18
imp 34722 18
all 34723
imp 34724 18
imp 34725 18
all 34726
imp 34727 18
imp 34728 18
all 34729
imp 34730 18
imp 34731 18
all 34732
imp 34733 18
imp 34734 18
all 34735
imp 34736 18
imp 34737 18
all 34738
imp 34739 18
imp 34740 18
all 34741
imp 34742 18
imp 34743 18
all 34744
imp 34745 18
imp 34746 18
all 34747
imp 34748 18
= 44 11607
imp 34750 18
all 34751
imp 34752 18
imp 34753 3475
imp 34754 18
imp 34755 18
imp 2998 34756
imp 34757 18
imp 34758 18
all 34759
imp 34760 18
imp 34761 18
all 34762
imp 34763 18
imp 34764 18
all 34765
imp 34766 18
imp 34767 18
all 34768
imp 34769 18
imp 34770 18
all 34771
imp 34772 18
imp 34773 18
all 34774
imp 34775 18
imp 34776 18
all 34777
imp 34778 18
imp 34779 18
all 34780
imp 34781 18
imp 34782 18
all 34783
imp 34784 18
imp 34785 18
all 34786
imp 34787 18
imp 34788 18
all 34789
imp 34790 18
imp 34791 18
all 34792
imp 34793 18
imp 34794 18
all 34795
imp 34796 18
imp 34797 18
all 34798
imp 34799 18
imp 34800 18
all 34801
imp 34802 18
imp 34803 18
all 34804
imp 34805 18
imp 34806 18
all 34807
imp 34808 18
imp 34809 18
all 34810
imp 34811 18
imp 34812 18
all 34813
imp 34814 18
imp 34815 18
all 34816
imp 34817 18
imp 34818 18
all 34819
imp 34820 18
imp 34821 18
all 34822
imp 34823 18
imp 34824 18
all 34825
imp 34826 18
imp 34827 18
all 34828
imp 34829 18
imp 34830 18
all 34831
imp 34832 18
imp 34833 18
all 34834
imp 34835 18
imp 34836 18
all 34837
imp 34838 18
imp 34839 18
all 34840
imp 34841 18
imp 34842 18
all 34843
imp 34844 18
= 44 11946
imp 34846 18
all 34847
imp 34848 18
imp 34849 3475
imp 34850 18
imp 34851 18
imp 2998 34852
imp 34853 18
imp 34854 18
all 34855
imp 34856 18
imp 34857 18
all 34858
imp 34859 18
imp 34860 18
all 34861
imp 34862 18
imp 34863 18
all 34864
imp 34865 18
imp 34866 18
all 34867
imp 34868 18
imp 34869 18
all 34870
imp 34871 18
imp 34872 18
all 34873
imp 34874 18
imp 34875 18
all 34876
imp 34877 18
imp 34878 18
all 34879
imp 34880 18
imp 34881 18
all 34882
imp 34883 18
imp 34884 18
all 34885
imp 34886 18
imp 34887 18
all 34888
imp 34889 18
imp 34890 18
all 34891
imp 34892 18
imp 34893 18
all 34894
imp 34895 18
imp 34896 18
all 34897
imp 34898 18
imp 34899 18
all 34900
imp 34901 18
imp 34902 18
all 34903
imp 34904 18
imp 34905 18
all 34906
imp 34907 18
imp 34908 18
all 34909
imp 34910 18
imp 34911 18
all 34912
imp 34913 18
imp 34914 18
all 34915
imp 34916 18
imp 34917 18
all 34918
imp 34919 18
imp 34920 18
all 34921
imp 34922 18
imp 34923 18
all 34924
imp 34925 18
imp 34926 18
all 34927
imp 34928 18
imp 34929 18
all 34930
imp 34931 18
imp 34932 18
all 34933
imp 34934 18
imp 34935 18
all 34936
imp 34937 18
imp 34938 18
all 34939
imp 34940 18
= 44 12195
imp 34942 18
all 34943
imp 34944 18
imp 34945 3475
imp 34946 18
imp 34947 18
imp 2998 34948
imp 34949 18
imp 34950 18
all 34951
imp 34952 18
imp 34953 18
all 34954
imp 34955 18
imp 34956 18
all 34957
imp 34958 18
imp 34959 18
all 34960
imp 34961 18
imp 34962 18
all 34963
imp 34964 18
imp 34965 18
all 34966
imp 34967 18
imp 34968 18
all 34969
imp 34970 18
imp 34971 18
all 34972
imp 34973 18
imp 34974 18
all 34975
imp 34976 18
imp 34977 18
all 34978
imp 34979 18
imp 34980 18
all 34981
imp 34982 18
imp 34983 18
all 34984
imp 34985 18
imp 34986 18
all 34987
imp 34988 18
imp 34989 18
all 34990
imp 34991 18
imp 34992 18
all 34993
imp 34994 18
imp 34995 18
all 34996
imp 34997 18
imp 34998 18
all 34999
imp 35000 18
imp 35001 18
all 35002
imp 35003 18
imp 35004 18
all 35005
imp 35006 18
imp 35007 18
all 35008
imp 35009 18
imp 35010 18
all 35011
imp 35012 18
imp 35013 18
all 35014
imp 35015 18
imp 35016 18
all 35017
imp 35018 18
imp 35019 18
all 35020
imp 35021 18
imp 35022 18
all 35023
imp 35024 18
imp 35025 18
all 35026
imp 35027 18
imp 35028 18
all 35029
imp 35030 18
imp 35031 18
all 35032
imp 35033 18
imp 35034 18
all 35035
imp 35036 18
= 44 12445
imp 35038 18
all 35039
imp 35040 18
imp 35041 3475
imp 35042 18
imp 35043 18
imp 2998 35044
imp 35045 18
imp 35046 18
all 35047
imp 35048 18
imp 35049 18
all 35050
imp 35051 18
imp 35052 18
all 35053
imp 35054 18
imp 35055 18
all 35056
imp 35057 18
imp 35058 18
all 35059
imp 35060 18
imp 35061 18
all 35062
imp 35063 18
imp 35064 18
all 35065
imp 35066 18
imp 35067 18
all 35068
imp 35069 18
imp 35070 18
all 35071
imp 35072 18
imp 35073 18
all 35074
imp 35075 18
imp 35076 18
all 35077
imp 35078 18
imp 35079 18
all 35080
imp 35081 18
imp 35082 18
all 35083
imp 35084 18
imp 35085 18
all 35086
imp 35087 18
imp 35088 18
all 35089
imp 35090 18
imp 35091 18
all 35092
imp 35093 18
imp 35094 18
all 35095
imp 35096 18
imp 35097 18
all 35098
imp 35099 18
imp 35100 18
all 35101
imp 35102 18
imp 35103 18
all 35104
imp 35105 18
imp 35106 18
all 35107
imp 35108 18
imp 35109 18
all 35110
imp 35111 18
imp 35112 18
all 35113
imp 35114 18
imp 35115 18
all 35116
imp 35117 18
imp 35118 18
all 35119
imp 35120 18
imp 35121 18
all 35122
imp 35123 18
imp 35124 18
all 35125
imp 35126 18
imp 35127 18
all 35128
imp 35129 18
imp 35130 18
all 35131
imp 35132 18
= 44 12696
imp 35134 18
all 35135
imp 35136 18
imp 35137 3475
imp 35138 18
imp 35139 18
imp 2998 35140
imp 35141 18
imp 35142 18
all 35143
imp 35144 18
imp 35145 18
all 35146
imp 35147 18
imp 35148 18
all 35149
imp 35150 18
imp 35151 18
all 35152
imp 35153 18
imp 35154 18
all 35155
imp 35156 18
imp 35157 18
all 35158
imp 35159 18
imp 35160 18
all 35161
imp 35162 18
imp 35163 18
all 35164
imp 35165 18
imp 35166 18
all 35167
imp 35168 18
imp 35169 18
all 35170
imp 35171 18
imp 35172 18
all 35173
imp 35174 18
imp 35175 18
all 35176
imp 35177 18
imp 35178 18
all 35179
imp 35180 18
imp 35181 18
all 35182
imp 35183 18
imp 35184 18
all 35185
imp 35186 18
imp 35187 18
all 35188
imp 35189 18
imp 35190 18
all 35191
imp 35192 18
imp 35193 18
all 35194
imp 35195 18
imp 35196 18
all 35197
imp 35198 18
imp 35199 18
all 35200
imp 35201 18
imp 35202 18
all 35203
imp 35204 18
imp 35205 18
all 35206
imp 35207 18
imp 35208 18
all 35209
imp 35210 18
imp 35211 18
all 35212
imp 35213 18
imp 35214 18
all 35215
imp 35216 18
imp 35217 18
all 35218
imp 35219 18
imp 35220 18
all 35221
imp 35222 18
imp 35223 18
all 35224
imp 35225 18
imp 35226 18
all 35227
imp 35228 18
= 44 12948
imp 35230 18
all 35231
imp 35232 18
imp 35233 3475
imp 35234 18
imp 35235 18
imp 2998 35236
imp 35237 18
imp 35238 18
all 35239
imp 35240 18
imp 35241 18
all 35242
imp 35243 18
imp 35244 18
all 35245
imp 35246 18
imp 35247 18
all 35248
imp 35249 18
imp 35250 18
all 35251
imp 35252 18
imp 35253 18
all 35254
imp 35255 18
imp 35256 18
all 35257
imp 35258 18
imp 35259 18
all 35260
imp 35261 18
imp 35262 18
all 35263
imp 35264 18
imp 35265 18
all 35266
imp 35267 18
imp 35268 18
all 35269
imp 35270 18
imp 35271 18
all 35272
imp 35273 18
imp 35274 18
all 35275
imp 35276 18
imp 35277 18
all 35278
imp 35279 18
imp 35280 18
all 35281
imp 35282 18
imp 35283 18
all 35284
imp 35285 18
imp 35286 18
all 35287
imp 35288 18
imp 35289 18
all 35290
imp 35291 18
imp 35292 18
all 35293
imp 35294 18
imp 35295 18
all 35296
imp 35297 18
imp 35298 18
all 35299
imp 35300 18
imp 35301 18
all 35302
imp 35303 18
imp 35304 18
all 35305
imp 35306 18
imp 35307 18
all 35308
imp 35309 18
imp 35310 18
all 35311
imp 35312 18
imp 35313 18
all 35314
imp 35315 18
imp 35316 18
all 35317
imp 35318 18
imp 35319 18
all 35320
imp 35321 18
imp 35322 18
all 35323
imp 35324 18
= 44 13196
imp 35326 18
all 35327
imp 35328 18
imp 35329 3475
imp 35330 18
imp 35331 18
imp 2998 35332
imp 35333 18
imp 35334 18
all 35335
imp 35336 18
imp 35337 18
all 35338
imp 35339 18
imp 35340 18
all 35341
imp 35342 18
imp 35343 18
all 35344
imp 35345 18
imp 35346 18
all 35347
imp 35348 18
imp 35349 18
all 35350
imp 35351 18
imp 35352 18
all 35353
imp 35354 18
imp 35355 18
all 35356
imp 35357 18
imp 35358 18
all 35359
imp 35360 18
imp 35361 18
all 35362
imp 35363 18
imp 35364 18
all 35365
imp 35366 18
imp 35367 18
all 35368
imp 35369 18
imp 35370 18
all 35371
imp 35372 18
imp 35373 18
all 35374
imp 35375 18
imp 35376 18
all 35377
imp 35378 18
imp 35379 18
all 35380
imp 35381 18
imp 35382 18
all 35383
imp 35384 18
imp 35385 18
all 35386
imp 35387 18
imp 35388 18
all 35389
imp 35390 18
imp 35391 18
all 35392
imp 35393 18
imp 35394 18
all 35395
imp 35396 18
imp 35397 18
all 35398
imp 35399 18
imp 35400 18
all 35401
imp 35402 18
imp 35403 18
all 35404
imp 35405 18
imp 35406 18
all 35407
imp 35408 18
imp 35409 18
all 35410
imp 35411 18
imp 35412 18
all 35413
imp 35414 18
imp 35415 18
all 35416
imp 35417 18
imp 35418 18
all 35419
imp 35420 18
= 44 13448
imp 35422 18
all 35423
imp 35424 18
imp 35425 3475
imp 35426 18
imp 35427 18
imp 2998 35428
imp 35429 18
imp 35430 18
all 35431
imp 35432 18
imp 35433 18
all 35434
imp 35435 18
imp 35436 18
all 35437
imp 35438 18
imp 35439 18
all 35440
imp 35441 18
imp 35442 18
all 35443
imp 35444 18
imp 35445 18
all 35446
imp 35447 18
imp 35448 18
all 35449
imp 35450 18
imp 35451 18
all 35452
imp 35453 18
imp 35454 18
all 35455
imp 35456 18
imp 35457 18
all 35458
imp 35459 18
imp 35460 18
all 35461
imp 35462 18
imp 35463 18
all 35464
imp 35465 18
imp 35466 18
all 35467
imp 35468 18
imp 35469 18
all 35470
imp 35471 18
imp 35472 18
all 35473
imp 35474 18
imp 35475 18
all 35476
imp 35477 18
imp 35478 18
all 35479
imp 35480 18
imp 35481 18
all 35482
imp 35483 18
imp 35484 18
all 35485
imp 35486 18
imp 35487 18
all 35488
imp 35489 18
imp 35490 18
all 35491
imp 35492 18
imp 35493 18
all 35494
imp 35495 18
imp 35496 18
all 35497
imp 35498 18
imp 35499 18
all 35500
imp 35501 18
imp 35502 18
all 35503
imp 35504 18
imp 35505 18
all 35506
imp 35507 18
imp 35508 18
all 35509
imp 35510 18
imp 35511 18
all 35512
imp 35513 18
imp 35514 18
all 35515
imp 35516 18
= 44 13693
imp 35518 18
all 35519
imp 35520 18
imp 35521 3475
imp 35522 18
imp 35523 18
imp 2998 35524
imp 35525 18
imp 35526 18
all 35527
imp 35528 18
imp 35529 18
all 35530
imp 35531 18
imp 35532 18
all 35533
imp 35534 18
imp 35535 18
all 35536
imp 35537 18
imp 35538 18
all 35539
imp 35540 18
imp 35541 18
all 35542
imp 35543 18
imp 35544 18
all 35545
imp 35546 18
imp 35547 18
all 35548
imp 35549 18
imp 35550 18
all 35551
imp 35552 18
imp 35553 18
all 35554
imp 35555 18
imp 35556 18
all 35557
imp 35558 18
imp 35559 18
all 35560
imp 35561 18
imp 35562 18
all 35563
imp 35564 18
imp 35565 18
all 35566
imp 35567 18
imp 35568 18
all 35569
imp 35570 18
imp 35571 18
all 35572
imp 35573 18
imp 35574 18
all 35575
imp 35576 18
imp 35577 18
all 35578
imp 35579 18
imp 35580 18
all 35581
imp 35582 18
imp 35583 18
all 35584
imp 35585 18
imp 35586 18
all 35587
imp 35588 18
imp 35589 18
all 35590
imp 35591 18
imp 35592 18
all 35593
imp 35594 18
imp 35595 18
all 35596
imp 35597 18
imp 35598 18
all 35599
imp 35600 18
imp 35601 18
all 35602
imp 35603 18
imp 35604 18
all 35605
imp 35606 18
imp 35607 18
all 35608
imp 35609 18
imp 35610 18
all 35611
imp 35612 18
= 44 13939
imp 35614 18
all 35615
imp 35616 18
imp 35617 3475
imp 35618 18
imp 35619 18
imp 2998 35620
imp 35621 18
imp 35622 18
all 35623
imp 35624 18
imp 35625 18
all 35626
imp 35627 18
imp 35628 18
all 35629
imp 35630 18
imp 35631 18
all 35632
imp 35633 18
imp 35634 18
all 35635
imp 35636 18
imp 35637 18
all 35638
imp 35639 18
imp 35640 18
all 35641
imp 35642 18
imp 35643 18
all 35644
imp 35645 18
imp 35646 18
all 35647
imp 35648 18
imp 35649 18
all 35650
imp 35651 18
imp 35652 18
all 35653
imp 35654 18
imp 35655 18
all 35656
imp 35657 18
imp 35658 18
all 35659
imp 35660 18
imp 35661 18
all 35662
imp 35663 18
imp 35664 18
all 35665
imp 35666 18
imp 35667 18
all 35668
imp 35669 18
imp 35670 18
all 35671
imp 35672 18
imp 35673 18
all 35674
imp 35675 18
imp 35676 18
all 35677
imp 35678 18
imp 35679 18
all 35680
imp 35681 18
imp 35682 18
all 35683
imp 35684 18
imp 35685 18
all 35686
imp 35687 18
imp 35688 18
all 35689
imp 35690 18
imp 35691 18
all 35692
imp 35693 18
imp 35694 18
all 35695
imp 35696 18
imp 35697 18
all 35698
imp 35699 18
imp 35700 18
all 35701
imp 35702 18
imp 35703 18
all 35704
imp 35705 18
imp 35706 18
all 35707
imp 35708 18
= 44 14136
imp 35710 18
all 35711
imp 35712 18
imp 35713 3475
imp 35714 18
imp 35715 18
imp 2998 35716
imp 35717 18
imp 35718 18
all 35719
imp 35720 18
imp 35721 18
all 35722
imp 35723 18
imp 35724 18
all 35725
imp 35726 18
imp 35727 18
all 35728
imp 35729 18
imp 35730 18
all 35731
imp 35732 18
imp 35733 18
all 35734
imp 35735 18
imp 35736 18
all 35737
imp 35738 18
imp 35739 18
all 35740
imp 35741 18
imp 35742 18
all 35743
imp 35744 18
imp 35745 18
all 35746
imp 35747 18
imp 35748 18
all 35749
imp 35750 18
imp 35751 18
all 35752
imp 35753 18
imp 35754 18
all 35755
imp 35756 18
imp 35757 18
all 35758
imp 35759 18
imp 35760 18
all 35761
imp 35762 18
imp 35763 18
all 35764
imp 35765 18
imp 35766 18
all 35767
imp 35768 18
imp 35769 18
all 35770
imp 35771 18
imp 35772 18
all 35773
imp 35774 18
imp 35775 18
all 35776
imp 35777 18
imp 35778 18
all 35779
imp 35780 18
imp 35781 18
all 35782
imp 35783 18
imp 35784 18
all 35785
imp 35786 18
imp 35787 18
all 35788
imp 35789 18
imp 35790 18
all 35791
imp 35792 18
imp 35793 18
all 35794
imp 35795 18
imp 35796 18
all 35797
imp 35798 18
imp 35799 18
all 35800
imp 35801 18
imp 35802 18
all 35803
imp 35804 18
= 44 14343
imp 35806 18
all 35807
imp 35808 18
imp 35809 3475
imp 35810 18
imp 35811 18
imp 2998 35812
imp 35813 18
imp 35814 18
all 35815
imp 35816 18
imp 35817 18
all 35818
imp 35819 18
imp 35820 18
all 35821
imp 35822 18
imp 35823 18
all 35824
imp 35825 18
imp 35826 18
all 35827
imp 35828 18
imp 35829 18
all 35830
imp 35831 18
imp 35832 18
all 35833
imp 35834 18
imp 35835 18
all 35836
imp 35837 18
imp 35838 18
all 35839
imp 35840 18
imp 35841 18
all 35842
imp 35843 18
imp 35844 18
all 35845
imp 35846 18
imp 35847 18
all 35848
imp 35849 18
imp 35850 18
all 35851
imp 35852 18
imp 35853 18
all 35854
imp 35855 18
imp 35856 18
all 35857
imp 35858 18
imp 35859 18
all 35860
imp 35861 18
imp 35862 18
all 35863
imp 35864 18
imp 35865 18
all 35866
imp 35867 18
imp 35868 18
all 35869
imp 35870 18
imp 35871 18
all 35872
imp 35873 18
imp 35874 18
all 35875
imp 35876 18
imp 35877 18
all 35878
imp 35879 18
imp 35880 18
all 35881
imp 35882 18
imp 35883 18
all 35884
imp 35885 18
imp 35886 18
all 35887
imp 35888 18
imp 35889 18
all 35890
imp 35891 18
imp 35892 18
all 35893
imp 35894 18
imp 35895 18
all 35896
imp 35897 18
imp 35898 18
all 35899
imp 35900 18
= 3013 30926
imp 35902 3019
imp 35903 18
imp 35904 18
all 35905
imp 35906 18
imp 35907 18
all 35908
imp 35909 18
imp 35910 18
all 35911
imp 35912 18
imp 35913 18
all 35914
imp 35915 18
imp 35916 18
+ 30947 3079
+ 35918 3083
+ 35919 3090
+ 35920 13
+ 30952 3094
+ 35922 3098
+ 35923 3105
+ 35924 14
= 35921 35925
+ 30958 3113
+ 3111 35927
+ 35928 3083
+ 35929 3123
+ 35930 13
+ 30964 3130
+ 3128 35932
+ 35933 3098
+ 35934 3140
+ 35935 13
= 35931 35936
imp 35937 18
imp 35926 35938
imp 35939 18
imp 35940 18
all 35941
imp 35942 18
imp 35943 18
all 35944
imp 35945 18
imp 35946 18
all 35947
imp 35948 18
imp 35949 18
all 35950
imp 35951 18
imp 35952 18
all 35953
imp 35954 18
imp 35955 18
all 35956
imp 35957 18
imp 35958 18
all 35959
imp 35960 18
imp 35961 18
all 35962
imp 35963 18
+ 11872 3210
+ 35965 3214
+ 35966 6
* 475 11607
* 11607 475
+ 35968 35969
+ 35970 3222
+ 35971 5
= 35967 35972
* 11607 495
+ 35974 3227
* 495 11607
+ 35976 3230
+ 35975 35977
+ 35978 3214
+ 35979 15
* 11607 485
+ 3235 35981
* 485 11607
+ 35983 3239
+ 35982 35984
+ 35985 3222
+ 35986 30
= 35980 35987
imp 35988 18
imp 35973 35989
imp 35990 18
+ 15436 3085
+ 35992 3089
+ 35993 509
+ 15440 3100
+ 35995 3104
+ 35996 507
= 35994 35997
+ 15445 3120
+ 3119 35999
+ 36000 3089
+ 36001 514
+ 15450 3137
+ 3136 36003
+ 36004 3104
+ 36005 512
= 36002 36006
imp 36007 18
imp 35998 36008
imp 36009 18
imp 36010 18
imp 35991 36011
imp 36012 18
imp 36013 18
all 36014
imp 36015 18
imp 36016 18
all 36017
imp 36018 18
imp 36019 18
all 36020
imp 36021 18
imp 36022 18
all 36023
imp 36024 18
imp 36025 3454
imp 36026 18
imp 36027 18
imp 3209 36028
imp 36029 18
imp 36030 18
imp 35964 36031
imp 36032 18
imp 36033 18
imp 3077 36034
imp 36035 18
imp 36036 18
imp 3056 36037
imp 36038 18
imp 36039 18
imp 35917 36040
imp 36041 18
imp 36042 18
imp 3012 36043
imp 36044 18
imp 36045 18
imp 35713 36046
imp 36047 18
imp 36048 18
imp 2998 36049
imp 36050 18
imp 36051 18
all 36052
imp 36053 18
imp 36054 18
all 36055
imp 36056 18
imp 36057 18
all 36058
imp 36059 18
imp 36060 18
all 36061
imp 36062 18
imp 36063 18
all 36064
imp 36065 18
imp 36066 18
all 36067
imp 36068 18
imp 36069 18
all 36070
imp 36071 18
imp 36072 18
all 36073
imp 36074 18
imp 36075 18
all 36076
imp 36077 18
imp 36078 18
all 36079
imp 36080 18
imp 36081 18
all 36082
imp 36083 18
imp 36084 18
all 36085
imp 36086 18
imp 36087 18
all 36088
imp 36089 18
imp 36090 18
all 36091
imp 36092 18
imp 36093 18
all 36094
imp 36095 18
imp 36096 18
all 36097
imp 36098 18
imp 36099 18
all 36100
imp 36101 18
imp 36102 18
all 36103
imp 36104 18
imp 36105 18
all 36106
imp 36107 18
imp 36108 18
all 36109
imp 36110 18
imp 36111 18
all 36112
imp 36113 18
imp 36114 18
all 36115
imp 36116 18
imp 36117 18
all 36118
imp 36119 18
imp 36120 18
all 36121
imp 36122 18
imp 36123 18
all 36124
imp 36125 18
imp 36126 18
all 36127
imp 36128 18
imp 36129 18
all 36130
imp 36131 18
imp 36132 18
all 36133
imp 36134 18
spec 35899 1670 2980
imp 30519 3019
imp 36137 18
imp 36138 18
all 36139
imp 36140 18
imp 36141 18
all 36142
imp 36143 18
imp 36144 18
all 36145
imp 36146 18
imp 36147 18
all 36148
imp 36149 18
imp 36150 18
+ 30555 3083
+ 36152 3090
+ 36153 13
+ 30560 3098
+ 36155 3105
+ 36156 14
= 36154 36157
+ 3111 30566
+ 36159 3083
+ 36160 3123
+ 36161 13
+ 3128 30572
+ 36163 3098
+ 36164 3140
+ 36165 13
= 36162 36166
imp 36167 18
imp 36158 36168
imp 36169 18
imp 36170 18
all 36171
imp 36172 18
imp 36173 18
all 36174
imp 36175 18
imp 36176 18
all 36177
imp 36178 18
imp 36179 18
all 36180
imp 36181 18
imp 36182 18
all 36183
imp 36184 18
imp 36185 18
all 36186
imp 36187 18
imp 36188 18
all 36189
imp 36190 18
imp 36191 18
all 36192
imp 36193 18
+ 11535 3214
+ 36195 6
+ 11543 3222
+ 36197 5
= 36196 36198
* 11262 495
* 10913 485
+ 36200 36201
* 495 11262
* 485 10913
+ 36203 36204
+ 36202 36205
+ 36206 3214
+ 36207 15
* 10913 495
* 11262 485
+ 36209 36210
* 485 11262
* 495 10913
+ 36212 36213
+ 36211 36214
+ 36215 3222
+ 36216 30
= 36208 36217
imp 36218 18
imp 36199 36219
imp 36220 18
+ 15229 3089
+ 36222 509
+ 15233 3104
+ 36224 507
= 36223 36225
+ 3119 15238
+ 36227 3089
+ 36228 514
+ 3136 15243
+ 36230 3104
+ 36231 512
= 36229 36232
imp 36233 18
imp 36226 36234
imp 36235 18
imp 36236 18
imp 36221 36237
imp 36238 18
imp 36239 18
all 36240
imp 36241 18
imp 36242 18
all 36243
imp 36244 18
imp 36245 18
all 36246
imp 36247 18
imp 36248 18
all 36249
imp 36250 18
imp 36251 3454
imp 36252 18
imp 36253 18
imp 3209 36254
imp 36255 18
imp 36256 18
imp 36194 36257
imp 36258 18
imp 36259 18
imp 3077 36260
imp 36261 18
imp 36262 18
imp 3056 36263
imp 36264 18
imp 36265 18
imp 36151 36266
imp 36267 18
imp 36268 18
imp 3012 36269
imp 36270 18
imp 36271 18
imp 35617 36272
imp 36273 18
imp 36274 18
imp 2998 36275
imp 36276 18
imp 36277 18
all 36278
imp 36279 18
imp 36280 18
all 36281
imp 36282 18
imp 36283 18
all 36284
imp 36285 18
imp 36286 18
all 36287
imp 36288 18
imp 36289 18
all 36290
imp 36291 18
imp 36292 18
all 36293
imp 36294 18
imp 36295 18
all 36296
imp 36297 18
imp 36298 18
all 36299
imp 36300 18
imp 36301 18
all 36302
imp 36303 18
imp 36304 18
all 36305
imp 36306 18
imp 36307 18
all 36308
imp 36309 18
imp 36310 18
all 36311
imp 36312 18
imp 36313 18
all 36314
imp 36315 18
imp 36316 18
all 36317
imp 36318 18
imp 36319 18
all 36320
imp 36321 18
imp 36322 18
all 36323
imp 36324 18
imp 36325 18
all 36326
imp 36327 18
imp 36328 18
all 36329
imp 36330 18
imp 36331 18
all 36332
imp 36333 18
imp 36334 18
all 36335
imp 36336 18
imp 36337 18
all 36338
imp 36339 18
imp 36340 18
all 36341
imp 36342 18
imp 36343 18
all 36344
imp 36345 18
imp 36346 18
all 36347
imp 36348 18
imp 36349 18
all 36350
imp 36351 18
imp 36352 18
all 36353
imp 36354 18
imp 36355 18
all 36356
imp 36357 18
spec 36133 970 2980
= 3016 30096
imp 36360 18
imp 30094 36361
imp 36362 18
imp 36363 18
all 36364
imp 36365 18
imp 36366 18
all 36367
imp 36368 18
imp 36369 18
all 36370
imp 36371 18
imp 36372 18
all 36373
imp 36374 18
imp 36375 18
+ 29321 3082
+ 30129 36377
+ 36378 3090
+ 36379 13
+ 29315 3097
+ 30134 36381
+ 36382 3105
+ 36383 14
= 36380 36384
+ 29304 3110
+ 36386 30140
+ 36387 36377
+ 36388 3123
+ 36389 13
+ 29309 3127
+ 36391 30146
+ 36392 36381
+ 36393 3140
+ 36394 13
= 36390 36395
imp 36396 18
imp 36385 36397
imp 36398 18
imp 36399 18
all 36400
imp 36401 18
imp 36402 18
all 36403
imp 36404 18
imp 36405 18
all 36406
imp 36407 18
imp 36408 18
all 36409
imp 36410 18
imp 36411 18
all 36412
imp 36413 18
imp 36414 18
all 36415
imp 36416 18
imp 36417 18
all 36418
imp 36419 18
imp 36420 18
all 36421
imp 36422 18
* 485 6961
* 6961 485
+ 36424 36425
+ 11191 36426
+ 36427 6
+ 10535 3221
+ 11199 36429
+ 36430 5
= 36428 36431
* 10597 485
+ 11200 36433
* 485 10597
+ 15004 36435
+ 36434 36436
+ 36437 36426
+ 36438 15
+ 10850 36201
+ 36204 10849
+ 36440 36441
+ 36442 36429
+ 36443 30
= 36439 36444
imp 36445 18
imp 36432 36446
imp 36447 18
+ 14612 3088
+ 15019 36449
+ 36450 509
+ 14607 3103
+ 15023 36452
+ 36453 507
= 36451 36454
+ 14598 3118
+ 36456 15028
+ 36457 36449
+ 36458 514
+ 14602 3135
+ 36460 15033
+ 36461 36452
+ 36462 512
= 36459 36463
imp 36464 18
imp 36455 36465
imp 36466 18
imp 36467 18
imp 36448 36468
imp 36469 18
imp 36470 18
all 36471
imp 36472 18
imp 36473 18
all 36474
imp 36475 18
imp 36476 18
all 36477
imp 36478 18
imp 36479 18
all 36480
imp 36481 18
imp 36482 3454
imp 36483 18
imp 36484 18
imp 3209 36485
imp 36486 18
imp 36487 18
imp 36423 36488
imp 36489 18
imp 36490 18
imp 3077 36491
imp 36492 18
imp 36493 18
imp 3056 36494
imp 36495 18
imp 36496 18
imp 36376 36497
imp 36498 18
imp 36499 18
imp 3012 36500
imp 36501 18
imp 36502 18
imp 35521 36503
imp 36504 18
imp 36505 18
imp 2998 36506
imp 36507 18
imp 36508 18
all 36509
imp 36510 18
imp 36511 18
all 36512
imp 36513 18
imp 36514 18
all 36515
imp 36516 18
imp 36517 18
all 36518
imp 36519 18
imp 36520 18
all 36521
imp 36522 18
imp 36523 18
all 36524
imp 36525 18
imp 36526 18
all 36527
imp 36528 18
imp 36529 18
all 36530
imp 36531 18
imp 36532 18
all 36533
imp 36534 18
imp 36535 18
all 36536
imp 36537 18
imp 36538 18
all 36539
imp 36540 18
imp 36541 18
all 36542
imp 36543 18
imp 36544 18
all 36545
imp 36546 18
imp 36547 18
all 36548
imp 36549 18
imp 36550 18
all 36551
imp 36552 18
imp 36553 18
all 36554
imp 36555 18
imp 36556 18
all 36557
imp 36558 18
imp 36559 18
all 36560
imp 36561 18
imp 36562 18
all 36563
imp 36564 18
imp 36565 18
all 36566
imp 36567 18
imp 36568 18
all 36569
imp 36570 18
imp 36571 18
all 36572
imp 36573 18
imp 36574 18
all 36575
imp 36576 18
imp 36577 18
all 36578
imp 36579 18
imp 36580 18
all 36581
imp 36582 18
imp 36583 18
all 36584
imp 36585 18
spec 36356 972 2980
+ 29705 3090
+ 36588 13
+ 29710 3105
+ 36590 14
= 36589 36591
+ 29717 3123
+ 36593 13
+ 29723 3140
+ 36595 13
= 36594 36596
imp 36597 18
imp 36592 36598
imp 36599 18
imp 36600 18
all 36601
imp 36602 18
imp 36603 18
all 36604
imp 36605 18
imp 36606 18
all 36607
imp 36608 18
imp 36609 18
all 36610
imp 36611 18
imp 36612 18
all 36613
imp 36614 18
imp 36615 18
all 36616
imp 36617 18
imp 36618 18
all 36619
imp 36620 18
imp 36621 18
all 36622
imp 36623 18
+ 14808 509
+ 14812 507
= 36625 36626
+ 14818 514
+ 14823 512
= 36628 36629
imp 36630 18
imp 36627 36631
imp 36632 18
imp 36633 18
imp 14805 36634
imp 36635 18
imp 36636 18
all 36637
imp 36638 18
imp 36639 18
all 36640
imp 36641 18
imp 36642 18
all 36643
imp 36644 18
imp 36645 18
all 36646
imp 36647 18
imp 36648 3454
imp 36649 18
imp 36650 18
imp 3209 36651
imp 36652 18
imp 36653 18
imp 36624 36654
imp 36655 18
imp 36656 18
imp 3077 36657
imp 36658 18
imp 36659 18
imp 3056 36660
imp 36661 18
imp 36662 18
imp 29686 36663
imp 36664 18
imp 36665 18
imp 3012 36666
imp 36667 18
imp 36668 18
imp 35425 36669
imp 36670 18
imp 36671 18
imp 2998 36672
imp 36673 18
imp 36674 18
all 36675
imp 36676 18
imp 36677 18
all 36678
imp 36679 18
imp 36680 18
all 36681
imp 36682 18
imp 36683 18
all 36684
imp 36685 18
imp 36686 18
all 36687
imp 36688 18
imp 36689 18
all 36690
imp 36691 18
imp 36692 18
all 36693
imp 36694 18
imp 36695 18
all 36696
imp 36697 18
imp 36698 18
all 36699
imp 36700 18
imp 36701 18
all 36702
imp 36703 18
imp 36704 18
all 36705
imp 36706 18
imp 36707 18
all 36708
imp 36709 18
imp 36710 18
all 36711
imp 36712 18
imp 36713 18
all 36714
imp 36715 18
imp 36716 18
all 36717
imp 36718 18
imp 36719 18
all 36720
imp 36721 18
imp 36722 18
all 36723
imp 36724 18
imp 36725 18
all 36726
imp 36727 18
imp 36728 18
all 36729
imp 36730 18
imp 36731 18
all 36732
imp 36733 18
imp 36734 18
all 36735
imp 36736 18
imp 36737 18
all 36738
imp 36739 18
imp 36740 18
all 36741
imp 36742 18
imp 36743 18
all 36744
imp 36745 18
imp 36746 18
all 36747
imp 36748 18
spec 36584 975 2980
= 3035 23977
imp 36751 3041
imp 36752 18
imp 36753 18
all 36754
imp 36755 18
imp 36756 18
all 36757
imp 36758 18
imp 36759 18
all 36760
imp 36761 18
imp 36762 18
all 36763
imp 36764 18
imp 36765 18
+ 2008 3085
+ 36767 3089
+ 29306 36768
+ 36769 13
+ 2016 3100
+ 36771 3104
+ 29311 36772
+ 36773 14
= 36770 36774
+ 2028 3120
+ 3119 36776
+ 36777 3089
+ 29318 36778
+ 36779 13
+ 2037 3137
+ 3136 36781
+ 36782 3104
+ 29324 36783
+ 36784 13
= 36780 36785
imp 36786 18
imp 36775 36787
imp 36788 18
imp 36789 18
all 36790
imp 36791 18
imp 36792 18
all 36793
imp 36794 18
imp 36795 18
all 36796
imp 36797 18
imp 36798 18
all 36799
imp 36800 18
imp 36801 18
all 36802
imp 36803 18
imp 36804 18
all 36805
imp 36806 18
imp 36807 18
all 36808
imp 36809 18
imp 36810 18
all 36811
imp 36812 18
+ 14600 509
+ 14604 507
= 36814 36815
+ 14610 514
+ 14615 512
= 36817 36818
imp 36819 18
imp 36816 36820
imp 36821 18
imp 36822 18
imp 14597 36823
imp 36824 18
imp 36825 18
all 36826
imp 36827 18
imp 36828 18
all 36829
imp 36830 18
imp 36831 18
all 36832
imp 36833 18
imp 36834 18
all 36835
imp 36836 18
+ 1192 2317
+ 36838 3274
+ 36839 6
* 259 970
* 970 259
+ 36841 36842
+ 36843 3279
+ 36844 5
= 36840 36845
* 970 262
+ 36847 2333
* 262 970
+ 36849 2335
+ 36848 36850
+ 36851 3274
+ 36852 15
* 970 264
+ 2325 36854
* 264 970
+ 36856 2324
+ 36855 36857
+ 36858 3279
+ 36859 30
= 36853 36860
imp 36861 18
imp 36846 36862
imp 36863 18
+ 1230 2361
+ 36865 3301
+ 36866 108
+ 1237 2353
+ 36868 3306
+ 36869 246
= 36867 36870
+ 1247 2382
+ 3310 36872
+ 36873 3301
+ 36874 114
+ 1255 2373
+ 3316 36876
+ 36877 3306
+ 36878 110
= 36875 36879
imp 36880 18
imp 36871 36881
imp 36882 18
imp 36883 18
imp 36864 36884
imp 36885 18
imp 36886 18
all 36887
imp 36888 18
imp 36889 18
all 36890
imp 36891 18
imp 36892 18
all 36893
imp 36894 18
imp 36895 18
all 36896
imp 36897 18
imp 36898 3451
imp 36899 18
imp 36900 18
imp 36837 36901
imp 36902 18
imp 36903 18
imp 3209 36904
imp 36905 18
imp 36906 18
imp 36813 36907
imp 36908 18
imp 36909 18
imp 3077 36910
imp 36911 18
imp 36912 18
imp 36766 36913
imp 36914 18
imp 36915 18
imp 29303 36916
imp 36917 18
imp 36918 18
imp 3012 36919
imp 36920 18
imp 36921 18
imp 35329 36922
imp 36923 18
imp 36924 18
imp 2998 36925
imp 36926 18
imp 36927 18
all 36928
imp 36929 18
imp 36930 18
all 36931
imp 36932 18
imp 36933 18
all 36934
imp 36935 18
imp 36936 18
all 36937
imp 36938 18
imp 36939 18
all 36940
imp 36941 18
imp 36942 18
all 36943
imp 36944 18
imp 36945 18
all 36946
imp 36947 18
imp 36948 18
all 36949
imp 36950 18
imp 36951 18
all 36952
imp 36953 18
imp 36954 18
all 36955
imp 36956 18
imp 36957 18
all 36958
imp 36959 18
imp 36960 18
all 36961
imp 36962 18
imp 36963 18
all 36964
imp 36965 18
imp 36966 18
all 36967
imp 36968 18
imp 36969 18
all 36970
imp 36971 18
imp 36972 18
all 36973
imp 36974 18
imp 36975 18
all 36976
imp 36977 18
imp 36978 18
all 36979
imp 36980 18
imp 36981 18
all 36982
imp 36983 18
imp 36984 18
all 36985
imp 36986 18
imp 36987 18
all 36988
imp 36989 18
imp 36990 18
all 36991
imp 36992 18
imp 36993 18
all 36994
imp 36995 18
imp 36996 18
all 36997
imp 36998 18
spec 36747 509 2980
imp 23539 3041
imp 37001 18
imp 37002 18
all 37003
imp 37004 18
imp 37005 18
all 37006
imp 37007 18
imp 37008 18
all 37009
imp 37010 18
imp 37011 18
all 37012
imp 37013 18
imp 37014 18
+ 7136 3089
+ 28979 37016
+ 37017 13
+ 7142 3104
+ 28984 37019
+ 37020 14
= 37018 37021
+ 3119 7132
+ 37023 3089
+ 28991 37024
+ 37025 13
+ 3136 7127
+ 37027 3104
+ 28997 37028
+ 37029 13
= 37026 37030
imp 37031 18
imp 37022 37032
imp 37033 18
imp 37034 18
all 37035
imp 37036 18
imp 37037 18
all 37038
imp 37039 18
imp 37040 18
all 37041
imp 37042 18
imp 37043 18
all 37044
imp 37045 18
imp 37046 18
all 37047
imp 37048 18
imp 37049 18
all 37050
imp 37051 18
imp 37052 18
all 37053
imp 37054 18
imp 37055 18
all 37056
imp 37057 18
+ 14393 509
+ 14397 507
= 37059 37060
+ 14403 514
+ 14408 512
= 37062 37063
imp 37064 18
imp 37061 37065
imp 37066 18
imp 37067 18
imp 14390 37068
imp 37069 18
imp 37070 18
all 37071
imp 37072 18
imp 37073 18
all 37074
imp 37075 18
imp 37076 18
all 37077
imp 37078 18
imp 37079 18
all 37080
imp 37081 18
+ 8732 3274
+ 37083 6
+ 8735 3279
+ 37085 5
= 37084 37086
* 972 262
* 975 264
+ 37088 37089
* 262 972
* 264 975
+ 37091 37092
+ 37090 37093
+ 37094 3274
+ 37095 15
* 975 262
* 972 264
+ 37097 37098
* 264 972
* 262 975
+ 37100 37101
+ 37099 37102
+ 37103 3279
+ 37104 30
= 37096 37105
imp 37106 18
imp 37087 37107
imp 37108 18
+ 8755 3301
+ 37110 108
+ 8758 3306
+ 37112 246
= 37111 37113
+ 3310 8762
+ 37115 3301
+ 37116 114
+ 3316 8766
+ 37118 3306
+ 37119 110
= 37117 37120
imp 37121 18
imp 37114 37122
imp 37123 18
imp 37124 18
imp 37109 37125
imp 37126 18
imp 37127 18
all 37128
imp 37129 18
imp 37130 18
all 37131
imp 37132 18
imp 37133 18
all 37134
imp 37135 18
imp 37136 18
all 37137
imp 37138 18
imp 37139 3451
imp 37140 18
imp 37141 18
imp 37082 37142
imp 37143 18
imp 37144 18
imp 3209 37145
imp 37146 18
imp 37147 18
imp 37058 37148
imp 37149 18
imp 37150 18
imp 3077 37151
imp 37152 18
imp 37153 18
imp 37015 37154
imp 37155 18
imp 37156 18
imp 28976 37157
imp 37158 18
imp 37159 18
imp 3012 37160
imp 37161 18
imp 37162 18
imp 35233 37163
imp 37164 18
imp 37165 18
imp 2998 37166
imp 37167 18
imp 37168 18
all 37169
imp 37170 18
imp 37171 18
all 37172
imp 37173 18
imp 37174 18
all 37175
imp 37176 18
imp 37177 18
all 37178
imp 37179 18
imp 37180 18
all 37181
imp 37182 18
imp 37183 18
all 37184
imp 37185 18
imp 37186 18
all 37187
imp 37188 18
imp 37189 18
all 37190
imp 37191 18
imp 37192 18
all 37193
imp 37194 18
imp 37195 18
all 37196
imp 37197 18
imp 37198 18
all 37199
imp 37200 18
imp 37201 18
all 37202
imp 37203 18
imp 37204 18
all 37205
imp 37206 18
imp 37207 18
all 37208
imp 37209 18
imp 37210 18
all 37211
imp 37212 18
imp 37213 18
all 37214
imp 37215 18
imp 37216 18
all 37217
imp 37218 18
imp 37219 18
all 37220
imp 37221 18
imp 37222 18
all 37223
imp 37224 18
imp 37225 18
all 37226
imp 37227 18
imp 37228 18
all 37229
imp 37230 18
imp 37231 18
all 37232
imp 37233 18
imp 37234 18
all 37235
imp 37236 18
spec 36997 512 2980
= 3038 23076
imp 37239 18
imp 23074 37240
imp 37241 18
imp 37242 18
all 37243
imp 37244 18
imp 37245 18
all 37246
imp 37247 18
imp 37248 18
all 37249
imp 37250 18
imp 37251 18
all 37252
imp 37253 18
imp 37254 18
+ 1255 3088
+ 2027 37256
+ 28574 37257
+ 37258 13
+ 1247 3103
+ 2036 37260
+ 28579 37261
+ 37262 14
= 37259 37263
+ 1230 3118
+ 37265 2021
+ 37266 37256
+ 28586 37267
+ 37268 13
+ 1237 3135
+ 37270 2013
+ 37271 37260
+ 28592 37272
+ 37273 13
= 37269 37274
imp 37275 18
imp 37264 37276
imp 37277 18
imp 37278 18
all 37279
imp 37280 18
imp 37281 18
all 37282
imp 37283 18
imp 37284 18
all 37285
imp 37286 18
imp 37287 18
all 37288
imp 37289 18
imp 37290 18
all 37291
imp 37292 18
imp 37293 18
all 37294
imp 37295 18
imp 37296 18
all 37297
imp 37298 18
imp 37299 18
all 37300
imp 37301 18
+ 14187 509
+ 14191 507
= 37303 37304
+ 14197 514
+ 14202 512
= 37306 37307
imp 37308 18
imp 37305 37309
imp 37310 18
imp 37311 18
imp 14184 37312
imp 37313 18
imp 37314 18
all 37315
imp 37316 18
imp 37317 18
all 37318
imp 37319 18
imp 37320 18
all 37321
imp 37322 18
imp 37323 18
all 37324
imp 37325 18
* 264 234
* 234 264
+ 37327 37328
+ 1204 37329
+ 37330 6
+ 319 2327
+ 1197 37332
+ 37333 5
= 37331 37334
* 232 264
+ 8337 37336
* 264 232
+ 8339 37338
+ 37337 37339
+ 37340 37329
+ 37341 15
+ 327 37089
+ 37092 326
+ 37343 37344
+ 37345 37332
+ 37346 30
= 37342 37347
imp 37348 18
imp 37335 37349
imp 37350 18
+ 380 2364
+ 1246 37352
+ 37353 108
+ 390 2356
+ 1254 37355
+ 37356 246
= 37354 37357
+ 367 2379
+ 37359 1241
+ 37360 37352
+ 37361 114
+ 358 2370
+ 37363 1234
+ 37364 37355
+ 37365 110
= 37362 37366
imp 37367 18
imp 37358 37368
imp 37369 18
imp 37370 18
imp 37351 37371
imp 37372 18
imp 37373 18
all 37374
imp 37375 18
imp 37376 18
all 37377
imp 37378 18
imp 37379 18
all 37380
imp 37381 18
imp 37382 18
all 37383
imp 37384 18
imp 37385 3451
imp 37386 18
imp 37387 18
imp 37326 37388
imp 37389 18
imp 37390 18
imp 3209 37391
imp 37392 18
imp 37393 18
imp 37302 37394
imp 37395 18
imp 37396 18
imp 3077 37397
imp 37398 18
imp 37399 18
imp 37255 37400
imp 37401 18
imp 37402 18
imp 28571 37403
imp 37404 18
imp 37405 18
imp 3012 37406
imp 37407 18
imp 37408 18
imp 35137 37409
imp 37410 18
imp 37411 18
imp 2998 37412
imp 37413 18
imp 37414 18
all 37415
imp 37416 18
imp 37417 18
all 37418
imp 37419 18
imp 37420 18
all 37421
imp 37422 18
imp 37423 18
all 37424
imp 37425 18
imp 37426 18
all 37427
imp 37428 18
imp 37429 18
all 37430
imp 37431 18
imp 37432 18
all 37433
imp 37434 18
imp 37435 18
all 37436
imp 37437 18
imp 37438 18
all 37439
imp 37440 18
imp 37441 18
all 37442
imp 37443 18
imp 37444 18
all 37445
imp 37446 18
imp 37447 18
all 37448
imp 37449 18
imp 37450 18
all 37451
imp 37452 18
imp 37453 18
all 37454
imp 37455 18
imp 37456 18
all 37457
imp 37458 18
imp 37459 18
all 37460
imp 37461 18
imp 37462 18
all 37463
imp 37464 18
imp 37465 18
all 37466
imp 37467 18
imp 37468 18
all 37469
imp 37470 18
imp 37471 18
all 37472
imp 37473 18
imp 37474 18
all 37475
imp 37476 18
imp 37477 18
all 37478
imp 37479 18
spec 37235 514 2980
+ 28174 9489
+ 37482 13
+ 28179 9492
+ 37484 14
= 37483 37485
+ 28186 9497
+ 37487 13
+ 28192 9501
+ 37489 13
= 37488 37490
imp 37491 18
imp 37486 37492
imp 37493 18
imp 37494 18
all 37495
imp 37496 18
imp 37497 18
all 37498
imp 37499 18
imp 37500 18
all 37501
imp 37502 18
imp 37503 18
all 37504
imp 37505 18
imp 37506 18
all 37507
imp 37508 18
imp 37509 18
all 37510
imp 37511 18
imp 37512 18
all 37513
imp 37514 18
imp 37515 18
all 37516
imp 37517 18
+ 13986 509
+ 13990 507
= 37519 37520
+ 13996 514
+ 14001 512
= 37522 37523
imp 37524 18
imp 37521 37525
imp 37526 18
imp 37527 18
imp 13983 37528
imp 37529 18
imp 37530 18
all 37531
imp 37532 18
imp 37533 18
all 37534
imp 37535 18
imp 37536 18
all 37537
imp 37538 18
imp 37539 18
all 37540
imp 37541 18
+ 363 108
+ 372 246
= 37543 37544
+ 383 114
+ 393 110
= 37546 37547
imp 37548 18
imp 37545 37549
imp 37550 18
imp 37551 18
imp 356 37552
imp 37553 18
imp 37554 18
all 37555
imp 37556 18
imp 37557 18
all 37558
imp 37559 18
imp 37560 18
all 37561
imp 37562 18
imp 37563 18
all 37564
imp 37565 18
imp 37566 3451
imp 37567 18
imp 37568 18
imp 37542 37569
imp 37570 18
imp 37571 18
imp 3209 37572
imp 37573 18
imp 37574 18
imp 37518 37575
imp 37576 18
imp 37577 18
imp 3077 37578
imp 37579 18
imp 37580 18
imp 22660 37581
imp 37582 18
imp 37583 18
imp 28171 37584
imp 37585 18
imp 37586 18
imp 3012 37587
imp 37588 18
imp 37589 18
imp 35041 37590
imp 37591 18
imp 37592 18
imp 2998 37593
imp 37594 18
imp 37595 18
all 37596
imp 37597 18
imp 37598 18
all 37599
imp 37600 18
imp 37601 18
all 37602
imp 37603 18
imp 37604 18
all 37605
imp 37606 18
imp 37607 18
all 37608
imp 37609 18
imp 37610 18
all 37611
imp 37612 18
imp 37613 18
all 37614
imp 37615 18
imp 37616 18
all 37617
imp 37618 18
imp 37619 18
all 37620
imp 37621 18
imp 37622 18
all 37623
imp 37624 18
imp 37625 18
all 37626
imp 37627 18
imp 37628 18
all 37629
imp 37630 18
imp 37631 18
all 37632
imp 37633 18
imp 37634 18
all 37635
imp 37636 18
imp 37637 18
all 37638
imp 37639 18
imp 37640 18
all 37641
imp 37642 18
imp 37643 18
all 37644
imp 37645 18
imp 37646 18
all 37647
imp 37648 18
imp 37649 18
all 37650
imp 37651 18
imp 37652 18
all 37653
imp 37654 18
imp 37655 18
all 37656
imp 37657 18
spec 37478 246 2980
+ 318 1884
* 232 384
+ 1892 37661
+ 37660 37662
+ 37663 2986
+ 37664 13
* 364 232
* 232 364
+ 37666 37667
* 232 394
+ 37669 1899
+ 37668 37670
+ 37671 2995
+ 37672 15
= 37665 37673
= 233 3004
imp 37675 3009
imp 37676 18
imp 37677 18
= 3057 24421
imp 37679 3063
imp 37680 18
imp 37681 18
all 37682
imp 37683 18
imp 37684 18
all 37685
imp 37686 18
imp 37687 18
all 37688
imp 37689 18
imp 37690 18
all 37691
imp 37692 18
+ 27772 1235
+ 37694 13
+ 27777 1242
+ 37696 14
= 37695 37697
+ 27784 1251
+ 37699 13
+ 27790 1259
+ 37701 13
= 37700 37702
imp 37703 18
imp 37698 37704
imp 37705 18
imp 37706 18
all 37707
imp 37708 18
imp 37709 18
all 37710
imp 37711 18
imp 37712 18
all 37713
imp 37714 18
imp 37715 18
all 37716
imp 37717 18
imp 37718 18
all 37719
imp 37720 18
imp 37721 18
all 37722
imp 37723 18
imp 37724 18
all 37725
imp 37726 18
imp 37727 18
all 37728
imp 37729 18
+ 13741 509
+ 13745 507
= 37731 37732
+ 13751 514
+ 13756 512
= 37734 37735
imp 37736 18
imp 37733 37737
imp 37738 18
imp 37739 18
imp 13738 37740
imp 37741 18
imp 37742 18
all 37743
imp 37744 18
imp 37745 18
all 37746
imp 37747 18
imp 37748 18
all 37749
imp 37750 18
imp 37751 18
all 37752
imp 37753 18
+ 983 108
+ 996 246
= 37755 37756
+ 1012 114
+ 1027 110
= 37758 37759
imp 37760 18
imp 37757 37761
imp 37762 18
imp 37763 18
imp 1309 37764
imp 37765 18
imp 37766 18
all 37767
imp 37768 18
imp 37769 18
all 37770
imp 37771 18
imp 37772 18
all 37773
imp 37774 18
imp 37775 18
all 37776
imp 37777 18
+ 1981 3341
+ 37779 3345
+ 37780 6
* 273 1670
* 1670 273
+ 37782 37783
+ 37784 3353
+ 37785 5
= 37781 37786
* 1670 276
+ 37788 3358
* 276 1670
+ 37790 3361
+ 37789 37791
+ 37792 3345
+ 37793 15
* 1670 278
+ 3366 37795
* 278 1670
+ 37797 3370
+ 37796 37798
+ 37799 3353
+ 37800 30
= 37794 37801
imp 37802 18
imp 37787 37803
imp 37804 18
+ 2035 1717
+ 37806 3380
+ 37807 166
+ 2026 1701
+ 37809 3384
+ 37810 113
= 37808 37811
+ 2012 1756
+ 3388 37813
+ 37814 3380
+ 37815 9
+ 2020 1738
+ 3393 37817
+ 37818 3384
+ 37819 1
= 37816 37820
imp 37821 18
imp 37812 37822
imp 37823 18
imp 37824 18
imp 37805 37825
imp 37826 18
imp 37827 18
all 37828
imp 37829 18
imp 37830 18
all 37831
imp 37832 18
imp 37833 18
all 37834
imp 37835 18
imp 37836 18
all 37837
imp 37838 18
imp 37839 3448
imp 37840 18
imp 37841 18
imp 37778 37842
imp 37843 18
imp 37844 18
imp 37754 37845
imp 37846 18
imp 37847 18
imp 3209 37848
imp 37849 18
imp 37850 18
imp 37730 37851
imp 37852 18
imp 37853 18
imp 37693 37854
imp 37855 18
imp 37856 18
imp 947 37857
imp 37858 18
imp 37859 18
imp 27769 37860
imp 37861 18
imp 37862 18
imp 37678 37863
imp 37864 18
imp 37865 18
imp 34945 37866
imp 37867 18
imp 37868 18
imp 37674 37869
imp 37870 18
imp 37871 18
all 37872
imp 37873 18
imp 37874 18
all 37875
imp 37876 18
imp 37877 18
all 37878
imp 37879 18
imp 37880 18
all 37881
imp 37882 18
imp 37883 18
all 37884
imp 37885 18
imp 37886 18
all 37887
imp 37888 18
imp 37889 18
all 37890
imp 37891 18
imp 37892 18
all 37893
imp 37894 18
imp 37895 18
all 37896
imp 37897 18
imp 37898 18
all 37899
imp 37900 18
imp 37901 18
all 37902
imp 37903 18
imp 37904 18
all 37905
imp 37906 18
imp 37907 18
all 37908
imp 37909 18
imp 37910 18
all 37911
imp 37912 18
imp 37913 18
all 37914
imp 37915 18
imp 37916 18
all 37917
imp 37918 18
imp 37919 18
all 37920
imp 37921 18
imp 37922 18
all 37923
imp 37924 18
imp 37925 18
all 37926
imp 37927 18
imp 37928 18
all 37929
imp 37930 18
spec 37656 373 2980
* 237 394
* 234 384
+ 37933 37934
+ 1280 37935
+ 37936 2986
+ 37937 13
* 234 394
* 237 384
+ 37939 37940
+ 1286 37941
+ 37942 2995
+ 37943 15
= 37938 37944
imp 8926 3009
imp 37946 18
imp 37947 18
imp 23978 3063
imp 37949 18
imp 37950 18
all 37951
imp 37952 18
imp 37953 18
all 37954
imp 37955 18
imp 37956 18
all 37957
imp 37958 18
imp 37959 18
all 37960
imp 37961 18
+ 27389 8756
+ 37963 13
+ 27394 8759
+ 37965 14
= 37964 37966
+ 27401 8764
+ 37968 13
+ 27407 8768
+ 37970 13
= 37969 37971
imp 37972 18
imp 37967 37973
imp 37974 18
imp 37975 18
all 37976
imp 37977 18
imp 37978 18
all 37979
imp 37980 18
imp 37981 18
all 37982
imp 37983 18
imp 37984 18
all 37985
imp 37986 18
imp 37987 18
all 37988
imp 37989 18
imp 37990 18
all 37991
imp 37992 18
imp 37993 18
all 37994
imp 37995 18
imp 37996 18
all 37997
imp 37998 18
+ 13496 509
+ 13500 507
= 38000 38001
+ 13506 514
+ 13511 512
= 38003 38004
imp 38005 18
imp 38002 38006
imp 38007 18
imp 38008 18
imp 13493 38009
imp 38010 18
imp 38011 18
all 38012
imp 38013 18
imp 38014 18
all 38015
imp 38016 18
imp 38017 18
all 38018
imp 38019 18
imp 38020 18
all 38021
imp 38022 18
+ 21830 108
+ 21832 246
= 38024 38025
+ 21836 114
+ 21839 110
= 38027 38028
imp 38029 18
imp 38026 38030
imp 38031 18
imp 38032 18
imp 21829 38033
imp 38034 18
imp 38035 18
all 38036
imp 38037 18
imp 38038 18
all 38039
imp 38040 18
imp 38041 18
all 38042
imp 38043 18
imp 38044 18
all 38045
imp 38046 18
+ 1194 3345
+ 38048 6
+ 1202 3353
+ 38050 5
= 38049 38051
* 970 276
* 972 278
+ 38053 38054
* 276 970
* 278 972
+ 38056 38057
+ 38055 38058
+ 38059 3345
+ 38060 15
* 972 276
* 970 278
+ 38062 38063
* 278 970
* 276 972
+ 38065 38066
+ 38064 38067
+ 38068 3353
+ 38069 30
= 38061 38070
imp 38071 18
imp 38052 38072
imp 38073 18
+ 1232 3380
+ 38075 166
+ 1239 3384
+ 38077 113
= 38076 38078
+ 3388 1249
+ 38080 3380
+ 38081 9
+ 3393 1257
+ 38083 3384
+ 38084 1
= 38082 38085
imp 38086 18
imp 38079 38087
imp 38088 18
imp 38089 18
imp 38074 38090
imp 38091 18
imp 38092 18
all 38093
imp 38094 18
imp 38095 18
all 38096
imp 38097 18
imp 38098 18
all 38099
imp 38100 18
imp 38101 18
all 38102
imp 38103 18
imp 38104 3448
imp 38105 18
imp 38106 18
imp 38047 38107
imp 38108 18
imp 38109 18
imp 38023 38110
imp 38111 18
imp 38112 18
imp 3209 38113
imp 38114 18
imp 38115 18
imp 37999 38116
imp 38117 18
imp 38118 18
imp 37962 38119
imp 38120 18
imp 38121 18
imp 21692 38122
imp 38123 18
imp 38124 18
imp 27386 38125
imp 38126 18
imp 38127 18
imp 37948 38128
imp 38129 18
imp 38130 18
imp 34849 38131
imp 38132 18
imp 38133 18
imp 37945 38134
imp 38135 18
imp 38136 18
all 38137
imp 38138 18
imp 38139 18
all 38140
imp 38141 18
imp 38142 18
all 38143
imp 38144 18
imp 38145 18
all 38146
imp 38147 18
imp 38148 18
all 38149
imp 38150 18
imp 38151 18
all 38152
imp 38153 18
imp 38154 18
all 38155
imp 38156 18
imp 38157 18
all 38158
imp 38159 18
imp 38160 18
all 38161
imp 38162 18
imp 38163 18
all 38164
imp 38165 18
imp 38166 18
all 38167
imp 38168 18
imp 38169 18
all 38170
imp 38171 18
imp 38172 18
all 38173
imp 38174 18
imp 38175 18
all 38176
imp 38177 18
imp 38178 18
all 38179
imp 38180 18
imp 38181 18
all 38182
imp 38183 18
imp 38184 18
all 38185
imp 38186 18
imp 38187 18
all 38188
imp 38189 18
imp 38190 18
all 38191
imp 38192 18
spec 37929 364 2980
+ 1282 37940
+ 331 38195
+ 1287 1894
+ 38196 38197
+ 38198 13
* 239 384
+ 1292 38200
+ 323 38201
* 384 285
* 285 384
+ 38203 38204
+ 38202 38205
+ 38206 15
= 38199 38207
= 7731 3007
imp 38209 18
imp 241 38210
imp 38211 18
imp 38212 18
= 3060 23541
imp 38214 18
imp 23539 38215
imp 38216 18
imp 38217 18
all 38218
imp 38219 18
imp 38220 18
all 38221
imp 38222 18
imp 38223 18
all 38224
imp 38225 18
imp 38226 18
all 38227
imp 38228 18
+ 26988 8355
+ 38230 13
+ 26993 8357
+ 38232 14
= 38231 38233
+ 27000 8361
+ 38235 13
+ 27006 8364
+ 38237 13
= 38236 38238
imp 38239 18
imp 38234 38240
imp 38241 18
imp 38242 18
all 38243
imp 38244 18
imp 38245 18
all 38246
imp 38247 18
imp 38248 18
all 38249
imp 38250 18
imp 38251 18
all 38252
imp 38253 18
imp 38254 18
all 38255
imp 38256 18
imp 38257 18
all 38258
imp 38259 18
imp 38260 18
all 38261
imp 38262 18
imp 38263 18
all 38264
imp 38265 18
+ 13244 509
+ 13248 507
= 38267 38268
+ 13254 514
+ 13259 512
= 38270 38271
imp 38272 18
imp 38269 38273
imp 38274 18
imp 38275 18
imp 13241 38276
imp 38277 18
imp 38278 18
all 38279
imp 38280 18
imp 38281 18
all 38282
imp 38283 18
imp 38284 18
all 38285
imp 38286 18
imp 38287 18
all 38288
imp 38289 18
+ 21230 108
+ 21232 246
= 38291 38292
+ 21236 114
+ 21239 110
= 38294 38295
imp 38296 18
imp 38293 38297
imp 38298 18
imp 38299 18
imp 21229 38300
imp 38301 18
imp 38302 18
all 38303
imp 38304 18
imp 38305 18
all 38306
imp 38307 18
imp 38308 18
all 38309
imp 38310 18
imp 38311 18
all 38312
imp 38313 18
* 278 232
* 232 278
+ 38315 38316
+ 8732 38317
+ 38318 6
+ 318 3352
+ 8735 38320
+ 38321 5
= 38319 38322
* 975 278
+ 1209 38324
* 278 975
+ 1212 38326
+ 38325 38327
+ 38328 38317
+ 38329 15
+ 1196 38054
+ 38057 1195
+ 38331 38332
+ 38333 38320
+ 38334 30
= 38330 38335
imp 38336 18
imp 38323 38337
imp 38338 18
+ 389 1720
+ 8755 38340
+ 38341 166
+ 379 1704
+ 8758 38343
+ 38344 113
= 38342 38345
+ 357 1753
+ 38347 8762
+ 38348 38340
+ 38349 9
+ 366 1735
+ 38351 8766
+ 38352 38343
+ 38353 1
= 38350 38354
imp 38355 18
imp 38346 38356
imp 38357 18
imp 38358 18
imp 38339 38359
imp 38360 18
imp 38361 18
all 38362
imp 38363 18
imp 38364 18
all 38365
imp 38366 18
imp 38367 18
all 38368
imp 38369 18
imp 38370 18
all 38371
imp 38372 18
imp 38373 3448
imp 38374 18
imp 38375 18
imp 38314 38376
imp 38377 18
imp 38378 18
imp 38290 38379
imp 38380 18
imp 38381 18
imp 3209 38382
imp 38383 18
imp 38384 18
imp 38266 38385
imp 38386 18
imp 38387 18
imp 38229 38388
imp 38389 18
imp 38390 18
imp 21086 38391
imp 38392 18
imp 38393 18
imp 26985 38394
imp 38395 18
imp 38396 18
imp 38213 38397
imp 38398 18
imp 38399 18
imp 34753 38400
imp 38401 18
imp 38402 18
imp 38208 38403
imp 38404 18
imp 38405 18
all 38406
imp 38407 18
imp 38408 18
all 38409
imp 38410 18
imp 38411 18
all 38412
imp 38413 18
imp 38414 18
all 38415
imp 38416 18
imp 38417 18
all 38418
imp 38419 18
imp 38420 18
all 38421
imp 38422 18
imp 38423 18
all 38424
imp 38425 18
imp 38426 18
all 38427
imp 38428 18
imp 38429 18
all 38430
imp 38431 18
imp 38432 18
all 38433
imp 38434 18
imp 38435 18
all 38436
imp 38437 18
imp 38438 18
all 38439
imp 38440 18
imp 38441 18
all 38442
imp 38443 18
imp 38444 18
all 38445
imp 38446 18
imp 38447 18
all 38448
imp 38449 18
imp 38450 18
all 38451
imp 38452 18
imp 38453 18
all 38454
imp 38455 18
imp 38456 18
all 38457
imp 38458 18
spec 38191 394 2980
+ 1288 21220
+ 38461 1336
+ 38462 13
+ 1283 21213
+ 38464 1344
+ 38465 15
= 38463 38466
+ 26586 363
+ 38468 13
+ 26591 372
+ 38470 14
= 38469 38471
+ 26598 383
+ 38473 13
+ 26604 393
+ 38475 13
= 38474 38476
imp 38477 18
imp 38472 38478
imp 38479 18
imp 38480 18
all 38481
imp 38482 18
imp 38483 18
all 38484
imp 38485 18
imp 38486 18
all 38487
imp 38488 18
imp 38489 18
all 38490
imp 38491 18
imp 38492 18
all 38493
imp 38494 18
imp 38495 18
all 38496
imp 38497 18
imp 38498 18
all 38499
imp 38500 18
imp 38501 18
all 38502
imp 38503 18
+ 12996 509
+ 13000 507
= 38505 38506
+ 13006 514
+ 13011 512
= 38508 38509
imp 38510 18
imp 38507 38511
imp 38512 18
imp 38513 18
imp 12993 38514
imp 38515 18
imp 38516 18
all 38517
imp 38518 18
imp 38519 18
all 38520
imp 38521 18
imp 38522 18
all 38523
imp 38524 18
imp 38525 18
all 38526
imp 38527 18
+ 20684 108
+ 20687 246
= 38529 38530
+ 20692 114
+ 20696 110
= 38532 38533
imp 38534 18
imp 38531 38535
imp 38536 18
imp 38537 18
imp 20682 38538
imp 38539 18
imp 38540 18
all 38541
imp 38542 18
imp 38543 18
all 38544
imp 38545 18
imp 38546 18
all 38547
imp 38548 18
imp 38549 18
all 38550
imp 38551 18
+ 8355 166
+ 8357 113
= 38553 38554
+ 8361 9
+ 8364 1
= 38556 38557
imp 38558 18
imp 38555 38559
imp 38560 18
imp 38561 18
imp 8354 38562
imp 38563 18
imp 38564 18
all 38565
imp 38566 18
imp 38567 18
all 38568
imp 38569 18
imp 38570 18
all 38571
imp 38572 18
imp 38573 18
all 38574
imp 38575 18
imp 38576 3448
imp 38577 18
imp 38578 18
imp 38552 38579
imp 38580 18
imp 38581 18
imp 38528 38582
imp 38583 18
imp 38584 18
imp 3209 38585
imp 38586 18
imp 38587 18
imp 38504 38588
imp 38589 18
imp 38590 18
imp 23092 38591
imp 38592 18
imp 38593 18
imp 20541 38594
imp 38595 18
imp 38596 18
imp 26583 38597
imp 38598 18
imp 38599 18
imp 8131 38600
imp 38601 18
imp 38602 18
imp 34657 38603
imp 38604 18
imp 38605 18
imp 38467 38606
imp 38607 18
imp 38608 18
all 38609
imp 38610 18
imp 38611 18
all 38612
imp 38613 18
imp 38614 18
all 38615
imp 38616 18
imp 38617 18
all 38618
imp 38619 18
imp 38620 18
all 38621
imp 38622 18
imp 38623 18
all 38624
imp 38625 18
imp 38626 18
all 38627
imp 38628 18
imp 38629 18
all 38630
imp 38631 18
imp 38632 18
all 38633
imp 38634 18
imp 38635 18
all 38636
imp 38637 18
imp 38638 18
all 38639
imp 38640 18
imp 38641 18
all 38642
imp 38643 18
imp 38644 18
all 38645
imp 38646 18
imp 38647 18
all 38648
imp 38649 18
imp 38650 18
all 38651
imp 38652 18
imp 38653 18
all 38654
imp 38655 18
imp 38656 18
all 38657
imp 38658 18
spec 38457 384 2980
+ 20656 20673
+ 38661 19365
+ 38662 13
+ 20661 20666
+ 38664 19368
+ 38665 15
= 38663 38666
+ 2228 2416
+ 38668 3173
+ 38669 13
+ 2407 2237
+ 38671 3178
+ 38672 14
= 38670 38673
+ 2245 2434
+ 38675 3184
+ 38676 3173
+ 38677 13
+ 2424 2255
+ 38679 3190
+ 38680 3178
+ 38681 13
= 38678 38682
imp 38683 18
imp 38674 38684
imp 38685 18
imp 38686 18
all 38687
imp 38688 18
imp 38689 18
all 38690
imp 38691 18
imp 38692 18
all 38693
imp 38694 18
imp 38695 18
all 38696
imp 38697 18
+ 12744 509
+ 12748 507
= 38699 38700
+ 12754 514
+ 12759 512
= 38702 38703
imp 38704 18
imp 38701 38705
imp 38706 18
imp 38707 18
imp 12741 38708
imp 38709 18
imp 38710 18
all 38711
imp 38712 18
imp 38713 18
all 38714
imp 38715 18
imp 38716 18
all 38717
imp 38718 18
imp 38719 18
all 38720
imp 38721 18
+ 1379 108
+ 1387 246
= 38723 38724
+ 1397 114
+ 1406 110
= 38726 38727
imp 38728 18
imp 38725 38729
imp 38730 18
imp 38731 18
imp 1372 38732
imp 38733 18
imp 38734 18
all 38735
imp 38736 18
imp 38737 18
all 38738
imp 38739 18
imp 38740 18
all 38741
imp 38742 18
imp 38743 18
all 38744
imp 38745 18
+ 363 166
+ 372 113
= 38747 38748
+ 383 9
+ 393 1
= 38750 38751
imp 38752 18
imp 38749 38753
imp 38754 18
imp 38755 18
imp 356 38756
imp 38757 18
imp 38758 18
all 38759
imp 38760 18
imp 38761 18
all 38762
imp 38763 18
imp 38764 18
all 38765
imp 38766 18
imp 38767 18
all 38768
imp 38769 18
+ 3418 19986
+ 38771 3420
+ 3417 38772
* 259 0
+ 38774 1058
+ 38775 3426
+ 3423 38776
= 38773 38777
+ 1067 19995
+ 38779 3433
+ 38780 3420
+ 3430 38781
+ 19990 1075
+ 38783 3440
+ 38784 3426
+ 3437 38785
= 38782 38786
imp 38787 18
imp 38778 38788
imp 38789 18
imp 38790 18
imp 38770 38791
imp 38792 18
imp 38793 18
imp 38746 38794
imp 38795 18
imp 38796 18
imp 38722 38797
imp 38798 18
imp 38799 18
imp 38698 38800
imp 38801 18
imp 38802 18
imp 32347 38803
imp 38804 18
imp 38805 18
imp 22659 38806
imp 38807 18
imp 38808 18
imp 969 38809
imp 38810 18
imp 38811 18
imp 26178 38812
imp 38813 18
imp 38814 18
imp 7737 38815
imp 38816 18
imp 38817 18
imp 34561 38818
imp 38819 18
imp 38820 18
imp 38667 38821
imp 38822 18
imp 38823 18
all 38824
imp 38825 18
imp 38826 18
all 38827
imp 38828 18
imp 38829 18
all 38830
imp 38831 18
imp 38832 18
all 38833
imp 38834 18
imp 38835 18
all 38836
imp 38837 18
imp 38838 18
all 38839
imp 38840 18
imp 38841 18
all 38842
imp 38843 18
imp 38844 18
all 38845
imp 38846 18
imp 38847 18
all 38848
imp 38849 18
imp 38850 18
all 38851
imp 38852 18
imp 38853 18
all 38854
imp 38855 18
imp 38856 18
all 38857
imp 38858 18
imp 38859 18
all 38860
imp 38861 18
imp 38862 18
all 38863
imp 38864 18
imp 38865 18
all 38866
imp 38867 18
imp 38868 18
all 38869
imp 38870 18
spec 38657 108 2980
+ 1336 1362
+ 38873 1347
+ 38874 13
+ 1344 1353
+ 38876 1339
+ 38877 15
= 38875 38878
+ 25803 21830
+ 38880 13
+ 25808 21832
+ 38882 14
= 38881 38883
+ 25815 21836
+ 38885 13
+ 25821 21839
+ 38887 13
= 38886 38888
imp 38889 18
imp 38884 38890
imp 38891 18
imp 38892 18
all 38893
imp 38894 18
imp 38895 18
all 38896
imp 38897 18
imp 38898 18
all 38899
imp 38900 18
imp 38901 18
all 38902
imp 38903 18
imp 38904 18
all 38905
imp 38906 18
imp 38907 18
all 38908
imp 38909 18
imp 38910 18
all 38911
imp 38912 18
imp 38913 18
all 38914
imp 38915 18
+ 7992 3173
+ 38917 13
+ 7998 3178
+ 38919 14
= 38918 38920
+ 7986 3184
+ 38922 3173
+ 38923 13
+ 7981 3190
+ 38925 3178
+ 38926 13
= 38924 38927
imp 38928 18
imp 38921 38929
imp 38930 18
imp 38931 18
all 38932
imp 38933 18
imp 38934 18
all 38935
imp 38936 18
imp 38937 18
all 38938
imp 38939 18
imp 38940 18
all 38941
imp 38942 18
+ 12493 509
+ 12497 507
= 38944 38945
+ 12503 514
+ 12508 512
= 38947 38948
imp 38949 18
imp 38946 38950
imp 38951 18
imp 38952 18
imp 12490 38953
imp 38954 18
imp 38955 18
all 38956
imp 38957 18
imp 38958 18
all 38959
imp 38960 18
imp 38961 18
all 38962
imp 38963 18
imp 38964 18
all 38965
imp 38966 18
+ 19388 108
+ 19391 246
= 38968 38969
+ 19396 114
+ 19400 110
= 38971 38972
imp 38973 18
imp 38970 38974
imp 38975 18
imp 38976 18
imp 19386 38977
imp 38978 18
imp 38979 18
all 38980
imp 38981 18
imp 38982 18
all 38983
imp 38984 18
imp 38985 18
all 38986
imp 38987 18
imp 38988 18
all 38989
imp 38990 18
+ 983 166
+ 996 113
= 38992 38993
+ 1012 9
+ 1027 1
= 38995 38996
imp 38997 18
imp 38994 38998
imp 38999 18
imp 39000 18
imp 1309 39001
imp 39002 18
imp 39003 18
all 39004
imp 39005 18
imp 39006 18
all 39007
imp 39008 18
imp 39009 18
all 39010
imp 39011 18
imp 39012 18
all 39013
imp 39014 18
* 264 0
+ 39016 19278
+ 39017 3420
+ 3417 39018
* 262 0
+ 39020 18510
+ 39021 3426
+ 3423 39022
= 39019 39023
+ 18515 19287
+ 39025 3433
+ 39026 3420
+ 3430 39027
+ 19282 18521
+ 39029 3440
+ 39030 3426
+ 3437 39031
= 39028 39032
imp 39033 18
imp 39024 39034
imp 39035 18
imp 39036 18
imp 39015 39037
imp 39038 18
imp 39039 18
imp 38991 39040
imp 39041 18
imp 39042 18
imp 38967 39043
imp 39044 18
imp 39045 18
imp 38943 39046
imp 39047 18
imp 39048 18
imp 38916 39049
imp 39050 18
imp 39051 18
imp 946 39052
imp 39053 18
imp 39054 18
imp 19166 39055
imp 39056 18
imp 39057 18
imp 25800 39058
imp 39059 18
imp 39060 18
imp 2579 39061
imp 39062 18
imp 39063 18
imp 34465 39064
imp 39065 18
imp 39066 18
imp 38879 39067
imp 39068 18
imp 39069 18
all 39070
imp 39071 18
imp 39072 18
all 39073
imp 39074 18
imp 39075 18
all 39076
imp 39077 18
imp 39078 18
all 39079
imp 39080 18
imp 39081 18
all 39082
imp 39083 18
imp 39084 18
all 39085
imp 39086 18
imp 39087 18
all 39088
imp 39089 18
imp 39090 18
all 39091
imp 39092 18
imp 39093 18
all 39094
imp 39095 18
imp 39096 18
all 39097
imp 39098 18
imp 39099 18
all 39100
imp 39101 18
imp 39102 18
all 39103
imp 39104 18
imp 39105 18
all 39106
imp 39107 18
imp 39108 18
all 39109
imp 39110 18
imp 39111 18
all 39112
imp 39113 18
spec 38869 110 2980
+ 19365 19377
+ 39116 3211
+ 39117 13
+ 19368 19372
+ 39119 3219
+ 39120 15
= 39118 39121
+ 25408 21230
+ 39123 13
+ 25413 21232
+ 39125 14
= 39124 39126
+ 25420 21236
+ 39128 13
+ 25426 21239
+ 39130 13
= 39129 39131
imp 39132 18
imp 39127 39133
imp 39134 18
imp 39135 18
all 39136
imp 39137 18
imp 39138 18
all 39139
imp 39140 18
imp 39141 18
all 39142
imp 39143 18
imp 39144 18
all 39145
imp 39146 18
imp 39147 18
all 39148
imp 39149 18
imp 39150 18
all 39151
imp 39152 18
imp 39153 18
all 39154
imp 39155 18
imp 39156 18
all 39157
imp 39158 18
+ 2418 20000
+ 2250 39160
+ 39161 13
+ 19995 2411
+ 2259 39163
+ 39164 14
= 39162 39165
+ 19986 2437
+ 2241 39167
+ 39168 39160
+ 39169 13
+ 2427 19990
+ 2233 39171
+ 39172 39163
+ 39173 13
= 39170 39174
imp 39175 18
imp 39166 39176
imp 39177 18
imp 39178 18
all 39179
imp 39180 18
imp 39181 18
all 39182
imp 39183 18
imp 39184 18
all 39185
imp 39186 18
imp 39187 18
all 39188
imp 39189 18
+ 12243 509
+ 12247 507
= 39191 39192
+ 12253 514
+ 12258 512
= 39194 39195
imp 39196 18
imp 39193 39197
imp 39198 18
imp 39199 18
imp 12240 39200
imp 39201 18
imp 39202 18
all 39203
imp 39204 18
imp 39205 18
all 39206
imp 39207 18
imp 39208 18
all 39209
imp 39210 18
imp 39211 18
all 39212
imp 39213 18
+ 18624 108
+ 18627 246
= 39215 39216
+ 18632 114
+ 18636 110
= 39218 39219
imp 39220 18
imp 39217 39221
imp 39222 18
imp 39223 18
imp 18622 39224
imp 39225 18
imp 39226 18
all 39227
imp 39228 18
imp 39229 18
all 39230
imp 39231 18
imp 39232 18
all 39233
imp 39234 18
imp 39235 18
all 39236
imp 39237 18
+ 21830 166
+ 21832 113
= 39239 39240
+ 21836 9
+ 21839 1
= 39242 39243
imp 39244 18
imp 39241 39245
imp 39246 18
imp 39247 18
imp 21829 39248
imp 39249 18
imp 39250 18
all 39251
imp 39252 18
imp 39253 18
all 39254
imp 39255 18
imp 39256 18
all 39257
imp 39258 18
imp 39259 18
all 39260
imp 39261 18
* 271 0
+ 39263 18510
+ 416 1069
+ 39264 39265
+ 3417 39266
+ 39016 415
+ 1088 441
+ 39268 39269
+ 3423 39270
= 39267 39271
+ 424 18521
+ 3432 423
+ 39273 39274
+ 39275 39265
+ 3430 39276
+ 18515 432
* 273 0
+ 39279 1078
+ 39278 39280
+ 39281 39269
+ 3437 39282
= 39277 39283
imp 39284 18
imp 39272 39285
imp 39286 18
imp 39287 18
imp 39262 39288
imp 39289 18
imp 39290 18
imp 39238 39291
imp 39292 18
imp 39293 18
imp 39214 39294
imp 39295 18
imp 39296 18
imp 39190 39297
imp 39298 18
imp 39299 18
imp 39159 39300
imp 39301 18
imp 39302 18
imp 21691 39303
imp 39304 18
imp 39305 18
imp 18390 39306
imp 39307 18
imp 39308 18
imp 25405 39309
imp 39310 18
imp 39311 18
imp 25383 39312
imp 39313 18
imp 39314 18
imp 34369 39315
imp 39316 18
imp 39317 18
imp 39122 39318
imp 39319 18
imp 39320 18
all 39321
imp 39322 18
imp 39323 18
all 39324
imp 39325 18
imp 39326 18
all 39327
imp 39328 18
imp 39329 18
all 39330
imp 39331 18
imp 39332 18
all 39333
imp 39334 18
imp 39335 18
all 39336
imp 39337 18
imp 39338 18
all 39339
imp 39340 18
imp 39341 18
all 39342
imp 39343 18
imp 39344 18
all 39345
imp 39346 18
imp 39347 18
all 39348
imp 39349 18
imp 39350 18
all 39351
imp 39352 18
imp 39353 18
all 39354
imp 39355 18
imp 39356 18
all 39357
imp 39358 18
imp 39359 18
all 39360
imp 39361 18
spec 39112 114 2980
+ 1347 18613
+ 39364 18603
+ 39365 13
+ 1339 18607
+ 39367 18600
+ 39368 15
= 39366 39369
+ 25006 20684
+ 39371 13
+ 25011 20687
+ 39373 14
= 39372 39374
+ 25018 20692
+ 39376 13
+ 25024 20696
+ 39378 13
= 39377 39379
imp 39380 18
imp 39375 39381
imp 39382 18
imp 39383 18
all 39384
imp 39385 18
imp 39386 18
all 39387
imp 39388 18
imp 39389 18
all 39390
imp 39391 18
imp 39392 18
all 39393
imp 39394 18
imp 39395 18
all 39396
imp 39397 18
imp 39398 18
all 39399
imp 39400 18
imp 39401 18
all 39402
imp 39403 18
imp 39404 18
all 39405
imp 39406 18
+ 11997 509
+ 12001 507
= 39408 39409
+ 12007 514
+ 12012 512
= 39411 39412
imp 39413 18
imp 39410 39414
imp 39415 18
imp 39416 18
imp 11994 39417
imp 39418 18
imp 39419 18
all 39420
imp 39421 18
imp 39422 18
all 39423
imp 39424 18
imp 39425 18
all 39426
imp 39427 18
imp 39428 18
all 39429
imp 39430 18
+ 3090 108
+ 3105 246
= 39432 39433
+ 3123 114
+ 3140 110
= 39435 39436
imp 39437 18
imp 39434 39438
imp 39439 18
imp 39440 18
imp 3247 39441
imp 39442 18
imp 39443 18
all 39444
imp 39445 18
imp 39446 18
all 39447
imp 39448 18
imp 39449 18
all 39450
imp 39451 18
imp 39452 18
all 39453
imp 39454 18
+ 21230 166
+ 21232 113
= 39456 39457
+ 21236 9
+ 21239 1
= 39459 39460
imp 39461 18
imp 39458 39462
imp 39463 18
imp 39464 18
imp 21229 39465
imp 39466 18
imp 39467 18
all 39468
imp 39469 18
imp 39470 18
all 39471
imp 39472 18
imp 39473 18
all 39474
imp 39475 18
imp 39476 18
all 39477
imp 39478 18
+ 39279 415
+ 445 418
+ 39480 39481
+ 3417 39482
+ 39263 423
+ 436 426
+ 39484 39485
+ 3423 39486
= 39483 39487
+ 416 432
* 278 0
+ 39490 435
+ 39489 39491
+ 39492 39481
+ 3430 39493
+ 424 441
* 276 0
+ 39496 444
+ 39495 39497
+ 39498 39485
+ 3437 39499
= 39494 39500
imp 39501 18
imp 39488 39502
imp 39503 18
imp 39504 18
imp 39479 39505
imp 39506 18
imp 39507 18
imp 39455 39508
imp 39509 18
imp 39510 18
imp 39431 39511
imp 39512 18
imp 39513 18
imp 20655 39514
imp 39515 18
imp 39516 18
imp 39407 39517
imp 39518 18
imp 39519 18
imp 21085 39520
imp 39521 18
imp 39522 18
imp 3034 39523
imp 39524 18
imp 39525 18
imp 25003 39526
imp 39527 18
imp 39528 18
imp 24981 39529
imp 39530 18
imp 39531 18
imp 17677 39532
imp 39533 18
imp 39534 18
imp 39370 39535
imp 39536 18
imp 39537 18
all 39538
imp 39539 18
imp 39540 18
all 39541
imp 39542 18
imp 39543 18
all 39544
imp 39545 18
imp 39546 18
all 39547
imp 39548 18
imp 39549 18
all 39550
imp 39551 18
imp 39552 18
all 39553
imp 39554 18
imp 39555 18
all 39556
imp 39557 18
imp 39558 18
all 39559
imp 39560 18
imp 39561 18
all 39562
imp 39563 18
imp 39564 18
all 39565
imp 39566 18
imp 39567 18
all 39568
imp 39569 18
imp 39570 18
all 39571
imp 39572 18
imp 39573 18
all 39574
imp 39575 18
spec 39360 113 2980
+ 3211 3237
+ 39578 3222
+ 39579 13
+ 3219 3228
+ 39581 3214
+ 39582 15
= 39580 39583
+ 7316 1379
+ 39585 13
+ 7332 1387
+ 39587 14
= 39586 39588
+ 7350 1397
+ 39590 13
+ 7368 1406
+ 39592 13
= 39591 39593
imp 39594 18
imp 39589 39595
imp 39596 18
imp 39597 18
all 39598
imp 39599 18
imp 39600 18
all 39601
imp 39602 18
imp 39603 18
all 39604
imp 39605 18
imp 39606 18
all 39607
imp 39608 18
imp 39609 18
all 39610
imp 39611 18
imp 39612 18
all 39613
imp 39614 18
imp 39615 18
all 39616
imp 39617 18
imp 39618 18
all 39619
imp 39620 18
+ 7323 509
= 39622 11661
+ 7358 514
+ 7376 512
= 39624 39625
imp 39626 18
imp 39623 39627
imp 39628 18
imp 39629 18
imp 11659 39630
imp 39631 18
imp 39632 18
all 39633
imp 39634 18
imp 39635 18
all 39636
imp 39637 18
imp 39638 18
all 39639
imp 39640 18
imp 39641 18
all 39642
imp 39643 18
+ 22244 108
+ 22247 246
= 39645 39646
+ 22252 114
+ 22256 110
= 39648 39649
imp 39650 18
imp 39647 39651
imp 39652 18
imp 39653 18
imp 22486 39654
imp 39655 18
imp 39656 18
all 39657
imp 39658 18
imp 39659 18
all 39660
imp 39661 18
imp 39662 18
all 39663
imp 39664 18
imp 39665 18
all 39666
imp 39667 18
+ 20684 166
+ 20687 113
= 39669 39670
+ 20692 9
+ 20696 1
= 39672 39673
imp 39674 18
imp 39671 39675
imp 39676 18
imp 39677 18
imp 20682 39678
imp 39679 18
imp 39680 18
all 39681
imp 39682 18
imp 39683 18
all 39684
imp 39685 18
imp 39686 18
all 39687
imp 39688 18
imp 39689 18
all 39690
imp 39691 18
+ 1622 113
+ 39496 423
+ 436 3182
+ 39694 39695
+ 39693 39696
+ 39279 435
+ 3176 418
+ 39698 39699
+ 3423 39700
= 39697 39701
+ 445 441
* 373 0
+ 39704 444
+ 39703 39705
+ 39706 39695
+ 3430 39707
+ 416 426
+ 39490 3171
+ 39709 39710
+ 39711 39699
+ 3437 39712
= 39708 39713
imp 39714 18
imp 39702 39715
imp 39716 18
imp 39717 18
imp 39692 39718
imp 39719 18
imp 39720 18
imp 39668 39721
imp 39722 18
imp 39723 18
imp 39644 39724
imp 39725 18
imp 39726 18
imp 20020 39727
imp 39728 18
imp 39729 18
imp 39621 39730
imp 39731 18
imp 39732 18
imp 20540 39733
imp 39734 18
imp 39735 18
imp 23998 39736
imp 39737 18
imp 39738 18
imp 24608 39739
imp 39740 18
imp 39741 18
imp 24586 39742
imp 39743 18
imp 39744 18
imp 17581 39745
imp 39746 18
imp 39747 18
imp 39584 39748
imp 39749 18
imp 39750 18
all 39751
imp 39752 18
imp 39753 18
all 39754
imp 39755 18
imp 39756 18
all 39757
imp 39758 18
imp 39759 18
all 39760
imp 39761 18
imp 39762 18
all 39763
imp 39764 18
imp 39765 18
all 39766
imp 39767 18
imp 39768 18
all 39769
imp 39770 18
imp 39771 18
all 39772
imp 39773 18
imp 39774 18
all 39775
imp 39776 18
imp 39777 18
all 39778
imp 39779 18
imp 39780 18
all 39781
imp 39782 18
imp 39783 18
all 39784
imp 39785 18
spec 39574 232 2980
+ 18603 8442
+ 39788 21495
+ 39789 13
+ 18600 8437
+ 39791 21499
+ 39792 15
= 39790 39793
+ 24233 19388
+ 39795 13
+ 24237 19391
+ 39797 14
= 39796 39798
+ 24243 19396
+ 39800 13
+ 24248 19400
+ 39802 13
= 39801 39803
imp 39804 18
imp 39799 39805
imp 39806 18
imp 39807 18
all 39808
imp 39809 18
imp 39810 18
all 39811
imp 39812 18
imp 39813 18
all 39814
imp 39815 18
imp 39816 18
all 39817
imp 39818 18
imp 39819 18
all 39820
imp 39821 18
imp 39822 18
all 39823
imp 39824 18
imp 39825 18
all 39826
imp 39827 18
imp 39828 18
all 39829
imp 39830 18
+ 11327 514
+ 11331 512
= 39832 39833
imp 39834 18
imp 11324 39835
imp 39836 18
imp 39837 18
imp 11317 39838
imp 39839 18
imp 39840 18
all 39841
imp 39842 18
imp 39843 18
all 39844
imp 39845 18
imp 39846 18
all 39847
imp 39848 18
imp 39849 18
all 39850
imp 39851 18
+ 21696 108
+ 21701 246
= 39853 39854
+ 21709 114
+ 21716 110
= 39856 39857
imp 39858 18
imp 39855 39859
imp 39860 18
imp 39861 18
imp 22108 39862
imp 39863 18
imp 39864 18
all 39865
imp 39866 18
imp 39867 18
all 39868
imp 39869 18
imp 39870 18
all 39871
imp 39872 18
imp 39873 18
all 39874
imp 39875 18
+ 1379 166
+ 1387 113
= 39877 39878
+ 1397 9
+ 1406 1
= 39880 39881
imp 39882 18
imp 39879 39883
imp 39884 18
imp 39885 18
imp 1372 39886
imp 39887 18
imp 39888 18
all 39889
imp 39890 18
imp 39891 18
all 39892
imp 39893 18
imp 39894 18
all 39895
imp 39896 18
imp 39897 18
all 39898
imp 39899 18
+ 2462 113
+ 3176 2424
+ 39491 39902
+ 39901 39903
+ 2416 3182
+ 39497 39905
+ 23860 39906
= 39904 39907
* 364 0
+ 39909 3171
+ 39485 39910
+ 39911 39902
+ 3430 39912
+ 39704 2407
+ 39481 39914
+ 39915 39905
+ 3437 39916
= 39913 39917
imp 39918 18
imp 39908 39919
imp 39920 18
imp 39921 18
imp 39900 39922
imp 39923 18
imp 39924 18
imp 39876 39925
imp 39926 18
imp 39927 18
imp 39852 39928
imp 39929 18
imp 39930 18
imp 19312 39931
imp 39932 18
imp 39933 18
imp 39831 39934
imp 39935 18
imp 39936 18
imp 968 39937
imp 39938 18
imp 39939 18
imp 23559 39940
imp 39941 18
imp 39942 18
imp 24231 39943
imp 39944 18
imp 39945 18
imp 24209 39946
imp 39947 18
imp 39948 18
imp 17485 39949
imp 39950 18
imp 39951 18
imp 39794 39952
imp 39953 18
imp 39954 18
all 39955
imp 39956 18
imp 39957 18
all 39958
imp 39959 18
imp 39960 18
all 39961
imp 39962 18
imp 39963 18
all 39964
imp 39965 18
imp 39966 18
all 39967
imp 39968 18
imp 39969 18
all 39970
imp 39971 18
imp 39972 18
all 39973
imp 39974 18
imp 39975 18
all 39976
imp 39977 18
imp 39978 18
all 39979
imp 39980 18
imp 39981 18
all 39982
imp 39983 18
imp 39984 18
all 39985
imp 39986 18
spec 39784 234 2980
+ 3222 8040
+ 39989 3273
+ 39990 13
+ 3214 8033
+ 39992 3278
+ 39993 15
= 39991 39994
+ 23793 18624
+ 39996 13
+ 23796 18627
+ 39998 14
= 39997 39999
+ 23801 18632
+ 40001 13
+ 23805 18636
+ 40003 13
= 40002 40004
imp 40005 18
imp 40000 40006
imp 40007 18
imp 40008 18
all 40009
imp 40010 18
imp 40011 18
all 40012
imp 40013 18
imp 40014 18
all 40015
imp 40016 18
imp 40017 18
all 40018
imp 40019 18
imp 40020 18
all 40021
imp 40022 18
imp 40023 18
all 40024
imp 40025 18
imp 40026 18
all 40027
imp 40028 18
imp 40029 18
all 40030
imp 40031 18
+ 10978 514
= 40033 10982
imp 40034 18
imp 10976 40035
imp 40036 18
imp 40037 18
imp 10971 40038
imp 40039 18
imp 40040 18
all 40041
imp 40042 18
imp 40043 18
all 40044
imp 40045 18
imp 40046 18
all 40047
imp 40048 18
imp 40049 18
all 40050
imp 40051 18
+ 21090 108
+ 21095 246
= 40053 40054
+ 21103 114
+ 21110 110
= 40056 40057
imp 40058 18
imp 40055 40059
imp 40060 18
imp 40061 18
imp 21516 40062
imp 40063 18
imp 40064 18
all 40065
imp 40066 18
imp 40067 18
all 40068
imp 40069 18
imp 40070 18
all 40071
imp 40072 18
imp 40073 18
all 40074
imp 40075 18
+ 19388 166
+ 19391 113
= 40077 40078
+ 19396 9
+ 19400 1
= 40080 40081
imp 40082 18
imp 40079 40083
imp 40084 18
imp 40085 18
imp 19386 40086
imp 40087 18
imp 40088 18
all 40089
imp 40090 18
imp 40091 18
all 40092
imp 40093 18
imp 40094 18
all 40095
imp 40096 18
imp 40097 18
all 40098
imp 40099 18
+ 2482 113
+ 2416 2433
+ 39705 40102
+ 40101 40103
+ 2408 2424
+ 39710 40105
+ 23401 40106
= 40104 40107
* 394 0
+ 40109 2407
+ 39699 40110
+ 40111 40102
+ 23403 40112
+ 39909 2415
+ 39695 40114
+ 40115 40105
+ 3437 40116
= 40113 40117
imp 40118 18
imp 40108 40119
imp 40120 18
imp 40121 18
imp 40100 40122
imp 40123 18
imp 40124 18
imp 40076 40125
imp 40126 18
imp 40127 18
imp 40052 40128
imp 40129 18
imp 40130 18
imp 18548 40131
imp 40132 18
imp 40133 18
imp 40032 40134
imp 40135 18
imp 40136 18
imp 19165 40137
imp 40138 18
imp 40139 18
imp 23094 40140
imp 40141 18
imp 40142 18
imp 23792 40143
imp 40144 18
imp 40145 18
imp 23770 40146
imp 40147 18
imp 40148 18
imp 17389 40149
imp 40150 18
imp 40151 18
imp 39995 40152
imp 40153 18
imp 40154 18
all 40155
imp 40156 18
imp 40157 18
all 40158
imp 40159 18
imp 40160 18
all 40161
imp 40162 18
imp 40163 18
all 40164
imp 40165 18
imp 40166 18
all 40167
imp 40168 18
imp 40169 18
all 40170
imp 40171 18
imp 40172 18
all 40173
imp 40174 18
imp 40175 18
all 40176
imp 40177 18
imp 40178 18
all 40179
imp 40180 18
imp 40181 18
all 40182
imp 40183 18
spec 39985 237 2980
+ 21495 2309
+ 40186 2319
+ 40187 13
+ 21499 2300
+ 40189 2326
+ 40190 15
= 40188 40191
+ 23331 3090
+ 40193 13
+ 23335 3105
+ 40195 14
= 40194 40196
+ 23341 3123
+ 40198 13
+ 23346 3140
+ 40200 13
= 40199 40201
imp 40202 18
imp 40197 40203
imp 40204 18
imp 40205 18
all 40206
imp 40207 18
imp 40208 18
all 40209
imp 40210 18
imp 40211 18
all 40212
imp 40213 18
imp 40214 18
all 40215
imp 40216 18
imp 40217 18
all 40218
imp 40219 18
imp 40220 18
all 40221
imp 40222 18
imp 40223 18
all 40224
imp 40225 18
imp 40226 18
all 40227
imp 40228 18
+ 18624 166
+ 18627 113
= 40230 40231
+ 18632 9
+ 18636 1
= 40233 40234
imp 40235 18
imp 40232 40236
imp 40237 18
imp 40238 18
imp 18622 40239
imp 40240 18
imp 40241 18
all 40242
imp 40243 18
imp 40244 18
all 40245
imp 40246 18
imp 40247 18
all 40248
imp 40249 18
imp 40250 18
all 40251
imp 40252 18
+ 2475 113
+ 2408 2418
+ 39910 40255
+ 40254 40256
+ 2437 2433
+ 39914 40258
+ 22937 40259
= 40257 40260
* 384 0
+ 40262 2415
+ 39905 40263
+ 40264 40255
+ 22939 40265
+ 40109 2427
+ 39902 40267
+ 40268 40258
+ 22942 40269
= 40266 40270
imp 40271 18
imp 40261 40272
imp 40273 18
imp 40274 18
imp 40253 40275
imp 40276 18
imp 40277 18
imp 3340 40278
imp 40279 18
imp 40280 18
imp 10690 40281
imp 40282 18
imp 40283 18
imp 465 40284
imp 40285 18
imp 40286 18
imp 40229 40287
imp 40288 18
imp 40289 18
imp 18389 40290
imp 40291 18
imp 40292 18
imp 3056 40293
imp 40294 18
imp 40295 18
imp 23329 40296
imp 40297 18
imp 40298 18
imp 23307 40299
imp 40300 18
imp 40301 18
imp 17293 40302
imp 40303 18
imp 40304 18
imp 40192 40305
imp 40306 18
imp 40307 18
all 40308
imp 40309 18
imp 40310 18
all 40311
imp 40312 18
imp 40313 18
all 40314
imp 40315 18
imp 40316 18
all 40317
imp 40318 18
imp 40319 18
all 40320
imp 40321 18
imp 40322 18
all 40323
imp 40324 18
imp 40325 18
all 40326
imp 40327 18
imp 40328 18
all 40329
imp 40330 18
imp 40331 18
all 40332
imp 40333 18
spec 40182 239 2980
+ 3273 3289
+ 40336 3279
+ 40337 13
+ 3278 3283
+ 40339 3274
+ 40340 15
= 40338 40341
+ 7465 22244
+ 40343 13
+ 7471 22247
+ 40345 14
= 40344 40346
+ 7479 22252
+ 40348 13
+ 7486 22256
+ 40350 13
= 40349 40351
imp 40352 18
imp 40347 40353
imp 40354 18
imp 40355 18
all 40356
imp 40357 18
imp 40358 18
all 40359
imp 40360 18
imp 40361 18
all 40362
imp 40363 18
imp 40364 18
all 40365
imp 40366 18
imp 40367 18
all 40368
imp 40369 18
imp 40370 18
all 40371
imp 40372 18
imp 40373 18
all 40374
imp 40375 18
imp 40376 18
all 40377
imp 40378 18
+ 3182 427
+ 18523 40380
+ 40381 13
+ 418 3188
+ 18529 40383
+ 40384 14
= 40382 40385
+ 444 3176
+ 18517 40387
+ 40388 40380
+ 40389 13
+ 3171 436
+ 18512 40391
+ 40392 40383
+ 40393 13
= 40390 40394
imp 40395 18
imp 40386 40396
imp 40397 18
imp 40398 18
all 40399
imp 40400 18
imp 40401 18
all 40402
imp 40403 18
imp 40404 18
all 40405
imp 40406 18
imp 40407 18
all 40408
imp 40409 18
+ 2359 108
+ 2367 364
= 40411 40412
+ 2377 114
+ 2386 110
= 40414 40415
imp 40416 18
imp 40413 40417
imp 40418 18
imp 40419 18
imp 2352 40420
imp 40421 18
imp 40422 18
all 40423
imp 40424 18
imp 40425 18
all 40426
imp 40427 18
imp 40428 18
all 40429
imp 40430 18
imp 40431 18
all 40432
imp 40433 18
+ 3090 166
+ 3105 113
= 40435 40436
+ 3123 9
+ 3140 1
= 40438 40439
imp 40440 18
imp 40437 40441
imp 40442 18
imp 40443 18
imp 3247 40444
imp 40445 18
imp 40446 18
all 40447
imp 40448 18
imp 40449 18
all 40450
imp 40451 18
imp 40452 18
all 40453
imp 40454 18
imp 40455 18
all 40456
imp 40457 18
+ 2561 509
+ 2437 2410
+ 40110 40460
+ 40459 40461
+ 2428 2418
+ 40114 40463
+ 22511 40464
= 40462 40465
+ 3424 2427
+ 40105 40467
+ 40468 40460
+ 22513 40469
+ 40262 2436
+ 40102 40471
+ 40472 40463
+ 22516 40473
= 40470 40474
imp 40475 18
imp 40466 40476
imp 40477 18
imp 40478 18
imp 40458 40479
imp 40480 18
imp 40481 18
imp 40434 40482
imp 40483 18
imp 40484 18
imp 10369 40485
imp 40486 18
imp 40487 18
imp 40410 40488
imp 40489 18
imp 40490 18
imp 40379 40491
imp 40492 18
imp 40493 18
imp 3033 40494
imp 40495 18
imp 40496 18
imp 2601 40497
imp 40498 18
imp 40499 18
imp 7287 40500
imp 40501 18
imp 40502 18
imp 270 40503
imp 40504 18
imp 40505 18
imp 6842 40506
imp 40507 18
imp 40508 18
imp 40342 40509
imp 40510 18
imp 40511 18
all 40512
imp 40513 18
imp 40514 18
all 40515
imp 40516 18
imp 40517 18
all 40518
imp 40519 18
imp 40520 18
all 40521
imp 40522 18
imp 40523 18
all 40524
imp 40525 18
imp 40526 18
all 40527
imp 40528 18
imp 40529 18
all 40530
imp 40531 18
imp 40532 18
all 40533
imp 40534 18
spec 40332 166 2980
+ 2319 2342
+ 40537 2329
+ 40538 13
+ 2326 2334
+ 40540 2321
+ 40541 15
= 40539 40542
+ 1700 21696
+ 40544 13
+ 1716 21701
+ 40546 14
= 40545 40547
+ 1734 21709
+ 40549 13
+ 1752 21716
+ 40551 13
= 40550 40552
imp 40553 18
imp 40548 40554
imp 40555 18
imp 40556 18
all 40557
imp 40558 18
imp 40559 18
all 40560
imp 40561 18
imp 40562 18
all 40563
imp 40564 18
imp 40565 18
all 40566
imp 40567 18
imp 40568 18
all 40569
imp 40570 18
imp 40571 18
all 40572
imp 40573 18
imp 40574 18
all 40575
imp 40576 18
imp 40577 18
all 40578
imp 40579 18
+ 437 3189
+ 40581 13
+ 446 3183
+ 40583 14
= 40582 40584
+ 428 3172
+ 40586 3189
+ 40587 13
+ 420 3177
+ 40589 3183
+ 40590 13
= 40588 40591
imp 40592 18
imp 40585 40593
imp 40594 18
imp 40595 18
all 40596
imp 40597 18
imp 40598 18
all 40599
imp 40600 18
imp 40601 18
all 40602
imp 40603 18
imp 40604 18
all 40605
imp 40606 18
+ 19192 384
+ 19198 394
= 40608 40609
+ 19207 114
+ 19215 110
= 40611 40612
imp 40613 18
imp 40610 40614
imp 40615 18
imp 40616 18
imp 19733 40617
imp 40618 18
imp 40619 18
all 40620
imp 40621 18
imp 40622 18
all 40623
imp 40624 18
imp 40625 18
all 40626
imp 40627 18
imp 40628 18
all 40629
imp 40630 18
+ 22244 166
+ 22247 113
= 40632 40633
+ 22252 9
+ 22256 1
= 40635 40636
imp 40637 18
imp 40634 40638
imp 40639 18
imp 40640 18
imp 22486 40641
imp 40642 18
imp 40643 18
all 40644
imp 40645 18
imp 40646 18
all 40647
imp 40648 18
imp 40649 18
all 40650
imp 40651 18
imp 40652 18
all 40653
imp 40654 18
+ 1667 512
+ 40263 3438
+ 40656 40657
+ 1665 514
+ 40267 3431
+ 40659 40660
= 40658 40661
+ 40258 3419
+ 40663 3438
+ 22135 40664
+ 40255 3425
+ 40666 3431
+ 22138 40667
= 40665 40668
imp 40669 18
imp 40662 40670
imp 40671 18
imp 40672 18
imp 40655 40673
imp 40674 18
imp 40675 18
imp 40631 40676
imp 40677 18
imp 40678 18
imp 10030 40679
imp 40680 18
imp 40681 18
imp 40607 40682
imp 40683 18
imp 40684 18
imp 40580 40685
imp 40686 18
imp 40687 18
imp 925 40688
imp 40689 18
imp 40690 18
imp 21693 40691
imp 40692 18
imp 40693 18
imp 1642 40694
imp 40695 18
imp 40696 18
imp 886 40697
imp 40698 18
imp 40699 18
imp 6745 40700
imp 40701 18
imp 40702 18
imp 40543 40703
imp 40704 18
imp 40705 18
all 40706
imp 40707 18
imp 40708 18
all 40709
imp 40710 18
imp 40711 18
all 40712
imp 40713 18
imp 40714 18
all 40715
imp 40716 18
imp 40717 18
all 40718
imp 40719 18
imp 40720 18
all 40721
imp 40722 18
imp 40723 18
all 40724
imp 40725 18
spec 40533 1 2980
+ 3279 501
+ 40728 3342
+ 40729 13
+ 3274 491
+ 40731 3350
+ 40732 15
= 40730 40733
+ 22047 21090
+ 40735 13
+ 22050 21095
+ 40737 14
= 40736 40738
+ 22055 21103
+ 40740 13
+ 22059 21110
+ 40742 13
= 40741 40743
imp 40744 18
imp 40739 40745
imp 40746 18
imp 40747 18
all 40748
imp 40749 18
imp 40750 18
all 40751
imp 40752 18
imp 40753 18
all 40754
imp 40755 18
imp 40756 18
all 40757
imp 40758 18
imp 40759 18
all 40760
imp 40761 18
imp 40762 18
all 40763
imp 40764 18
imp 40765 18
all 40766
imp 40767 18
imp 40768 18
all 40769
imp 40770 18
+ 40387 2435
+ 40772 13
+ 40391 2426
+ 40774 14
= 40773 40775
+ 40383 2409
+ 40777 2435
+ 40778 13
+ 40380 2417
+ 40780 2426
+ 40781 13
= 40779 40782
imp 40783 18
imp 40776 40784
imp 40785 18
imp 40786 18
all 40787
imp 40788 18
imp 40789 18
all 40790
imp 40791 18
imp 40792 18
all 40793
imp 40794 18
imp 40795 18
all 40796
imp 40797 18
+ 18417 507
+ 18424 384
= 40799 40800
+ 18434 114
+ 18443 509
= 40802 40803
imp 40804 18
imp 40801 40805
imp 40806 18
imp 40807 18
imp 18993 40808
imp 40809 18
imp 40810 18
all 40811
imp 40812 18
imp 40813 18
all 40814
imp 40815 18
imp 40816 18
all 40817
imp 40818 18
imp 40819 18
all 40820
imp 40821 18
+ 21696 166
+ 21701 113
= 40823 40824
+ 21709 9
+ 21716 1
= 40826 40827
imp 40828 18
imp 40825 40829
imp 40830 18
imp 40831 18
imp 22108 40832
imp 40833 18
imp 40834 18
all 40835
imp 40836 18
imp 40837 18
all 40838
imp 40839 18
imp 40840 18
all 40841
imp 40842 18
imp 40843 18
all 40844
imp 40845 18
+ 1067 1084
+ 40467 40847
+ 40659 40848
+ 1672 246
+ 1059 1075
+ 40471 40851
+ 40850 40852
= 40849 40853
+ 1670 108
+ 3439 1058
+ 40463 40856
+ 40857 40847
+ 40855 40858
+ 3418 1066
+ 40460 40860
+ 40861 40851
+ 21546 40862
= 40859 40863
imp 40864 18
imp 40854 40865
imp 40866 18
imp 40867 18
imp 40846 40868
imp 40869 18
imp 40870 18
imp 40822 40871
imp 40872 18
imp 40873 18
imp 9707 40874
imp 40875 18
imp 40876 18
imp 40798 40877
imp 40878 18
imp 40879 18
imp 40771 40880
imp 40881 18
imp 40882 18
imp 22046 40883
imp 40884 18
imp 40885 18
imp 21087 40886
imp 40887 18
imp 40888 18
imp 22025 40889
imp 40890 18
imp 40891 18
imp 22003 40892
imp 40893 18
imp 40894 18
imp 6648 40895
imp 40896 18
imp 40897 18
imp 40734 40898
imp 40899 18
imp 40900 18
all 40901
imp 40902 18
imp 40903 18
all 40904
imp 40905 18
imp 40906 18
all 40907
imp 40908 18
imp 40909 18
all 40910
imp 40911 18
imp 40912 18
all 40913
imp 40914 18
imp 40915 18
all 40916
imp 40917 18
spec 40724 9 2980
+ 2329 18984
+ 40920 18974
+ 40921 13
+ 2321 18978
+ 40923 18971
+ 40924 15
= 40922 40925
+ 21452 3302
+ 40927 13
+ 21455 3307
+ 40929 14
= 40928 40930
+ 21460 3314
+ 40932 13
+ 21464 3320
+ 40934 13
= 40933 40935
imp 40936 18
imp 40931 40937
imp 40938 18
imp 40939 18
all 40940
imp 40941 18
imp 40942 18
all 40943
imp 40944 18
imp 40945 18
all 40946
imp 40947 18
imp 40948 18
all 40949
imp 40950 18
imp 40951 18
all 40952
imp 40953 18
imp 40954 18
all 40955
imp 40956 18
imp 40957 18
all 40958
imp 40959 18
imp 40960 18
all 40961
imp 40962 18
+ 3381 509
+ 3385 507
= 40964 40965
+ 3391 514
+ 3396 512
= 40967 40968
imp 40969 18
imp 40966 40970
imp 40971 18
imp 40972 18
imp 3378 40973
imp 40974 18
imp 40975 18
all 40976
imp 40977 18
imp 40978 18
all 40979
imp 40980 18
imp 40981 18
all 40982
imp 40983 18
imp 40984 18
all 40985
imp 40986 18
+ 21090 166
+ 21095 113
= 40988 40989
+ 21103 9
+ 21110 1
= 40991 40992
imp 40993 18
imp 40990 40994
imp 40995 18
imp 40996 18
imp 21516 40997
imp 40998 18
imp 40999 18
all 41000
imp 41001 18
imp 41002 18
all 41003
imp 41004 18
imp 41005 18
all 41006
imp 41007 18
imp 41008 18
all 41009
imp 41010 18
+ 40850 3421
+ 40855 3427
= 41012 41013
+ 970 110
+ 41015 3435
+ 972 114
+ 41017 3442
= 41016 41018
imp 41019 18
imp 41014 41020
imp 41021 18
imp 41022 18
imp 41011 41023
imp 41024 18
imp 41025 18
imp 40987 41026
imp 41027 18
imp 41028 18
imp 9352 41029
imp 41030 18
imp 41031 18
imp 3209 41032
imp 41033 18
imp 41034 18
imp 40963 41035
imp 41036 18
imp 41037 18
imp 21451 41038
imp 41039 18
imp 41040 18
imp 20542 41041
imp 41042 18
imp 41043 18
imp 21430 41044
imp 41045 18
imp 41046 18
imp 21408 41047
imp 41048 18
imp 41049 18
imp 6551 41050
imp 41051 18
imp 41052 18
imp 40926 41053
imp 41054 18
imp 41055 18
all 41056
imp 41057 18
imp 41058 18
all 41059
imp 41060 18
imp 41061 18
all 41062
imp 41063 18
imp 41064 18
all 41065
imp 41066 18
imp 41067 18
all 41068
imp 41069 18
spec 40916 0 2980
+ 3342 3368
+ 41072 3353
+ 41073 13
+ 3350 3359
+ 41075 3345
+ 41076 15
= 41074 41077
+ 20865 2359
+ 41079 13
+ 20869 2367
+ 41081 14
= 41080 41082
+ 20875 2377
+ 41084 13
+ 20880 2386
+ 41086 13
= 41085 41087
imp 41088 18
imp 41083 41089
imp 41090 18
imp 41091 18
all 41092
imp 41093 18
imp 41094 18
all 41095
imp 41096 18
imp 41097 18
all 41098
imp 41099 18
imp 41100 18
all 41101
imp 41102 18
imp 41103 18
all 41104
imp 41105 18
imp 41106 18
all 41107
imp 41108 18
imp 41109 18
all 41110
imp 41111 18
imp 41112 18
all 41113
imp 41114 18
+ 1707 512
+ 1723 509
= 41116 41117
+ 1742 246
+ 1760 514
= 41119 41120
imp 41121 18
imp 41118 41122
imp 41123 18
imp 41124 18
imp 20119 41125
imp 41126 18
imp 41127 18
all 41128
imp 41129 18
imp 41130 18
all 41131
imp 41132 18
imp 41133 18
all 41134
imp 41135 18
imp 41136 18
all 41137
imp 41138 18
+ 3302 166
+ 3307 108
= 41140 41141
+ 3314 9
+ 3320 1
= 41143 41144
imp 41145 18
imp 41142 41146
imp 41147 18
imp 41148 18
imp 3298 41149
imp 41150 18
imp 41151 18
all 41152
imp 41153 18
imp 41154 18
all 41155
imp 41156 18
imp 41157 18
all 41158
imp 41159 18
imp 41160 18
all 41161
imp 41162 18
* 512 166
+ 41164 1058
+ 1088 1061
+ 41165 41166
+ 40855 41167
* 509 166
+ 41169 1066
+ 1079 1069
+ 41170 41171
+ 41015 41172
= 41168 41173
* 246 166
+ 41175 1078
+ 40851 41176
+ 41177 41166
+ 41017 41178
+ 975 113
* 514 166
+ 41181 1087
+ 40847 41182
+ 41183 41171
+ 41180 41184
= 41179 41185
imp 41186 18
imp 41174 41187
imp 41188 18
imp 41189 18
imp 41163 41190
imp 41191 18
imp 41192 18
imp 41139 41193
imp 41194 18
imp 41195 18
imp 9005 41196
imp 41197 18
imp 41198 18
imp 2457 41199
imp 41200 18
imp 41201 18
imp 41115 41202
imp 41203 18
imp 41204 18
imp 3055 41205
imp 41206 18
imp 41207 18
imp 19902 41208
imp 41209 18
imp 41210 18
imp 7309 41211
imp 41212 18
imp 41213 18
imp 284 41214
imp 41215 18
imp 41216 18
imp 6454 41217
imp 41218 18
imp 41219 18
imp 41078 41220
imp 41221 18
imp 41222 18
all 41223
imp 41224 18
imp 41225 18
all 41226
imp 41227 18
imp 41228 18
all 41229
imp 41230 18
imp 41231 18
all 41232
imp 41233 18
spec 41068 5 2980
+ 18974 20110
+ 41236 18657
+ 41237 13
+ 18971 20104
+ 41239 18662
+ 41240 15
= 41238 41241
+ 20317 19192
+ 41243 13
+ 20322 19198
+ 41245 14
= 41244 41246
+ 20329 19207
+ 41248 13
+ 20335 19215
+ 41250 13
= 41249 41251
imp 41252 18
imp 41247 41253
imp 41254 18
imp 41255 18
all 41256
imp 41257 18
imp 41258 18
all 41259
imp 41260 18
imp 41261 18
all 41262
imp 41263 18
imp 41264 18
all 41265
imp 41266 18
imp 41267 18
all 41268
imp 41269 18
imp 41270 18
all 41271
imp 41272 18
imp 41273 18
all 41274
imp 41275 18
imp 41276 18
all 41277
imp 41278 18
+ 1075 2419
+ 3184 41280
+ 41281 13
+ 2410 1085
+ 3190 41283
+ 41284 14
= 41282 41285
+ 2436 1067
+ 3178 41287
+ 41288 41280
+ 41289 13
+ 1058 2428
+ 3173 41291
+ 41292 41283
+ 41293 13
= 41290 41294
imp 41295 18
imp 41286 41296
imp 41297 18
imp 41298 18
all 41299
imp 41300 18
imp 41301 18
all 41302
imp 41303 18
imp 41304 18
all 41305
imp 41306 18
imp 41307 18
all 41308
imp 41309 18
+ 19444 514
+ 19446 512
= 41311 41312
+ 19450 108
+ 19453 246
= 41314 41315
imp 41316 18
imp 41313 41317
imp 41318 18
imp 41319 18
imp 19443 41320
imp 41321 18
imp 41322 18
all 41323
imp 41324 18
imp 41325 18
all 41326
imp 41327 18
imp 41328 18
all 41329
imp 41330 18
imp 41331 18
all 41332
imp 41333 18
+ 2359 114
+ 2367 110
= 41335 41336
+ 2377 9
+ 2386 1
= 41338 41339
imp 41340 18
imp 41337 41341
imp 41342 18
imp 41343 18
imp 2352 41344
imp 41345 18
imp 41346 18
all 41347
imp 41348 18
imp 41349 18
all 41350
imp 41351 18
imp 41352 18
all 41353
imp 41354 18
imp 41355 18
all 41356
imp 41357 18
* 514 1
* 512 9
+ 41359 41360
+ 1079 1124
+ 41361 41362
+ 41015 41363
* 512 1
* 514 9
+ 41365 41366
+ 1117 1061
+ 41367 41368
+ 41017 41369
= 41364 41370
* 108 1
* 246 9
+ 41372 41373
+ 3426 41374
+ 41375 41362
+ 41180 41376
* 246 1
* 108 9
+ 41378 41379
+ 3420 41380
+ 41381 41368
+ 17904 41382
= 41377 41383
imp 41384 18
imp 41371 41385
imp 41386 18
imp 41387 18
imp 41358 41388
imp 41389 18
imp 41390 18
imp 41334 41391
imp 41392 18
imp 41393 18
imp 8619 41394
imp 41395 18
imp 41396 18
imp 41310 41397
imp 41398 18
imp 41399 18
imp 41279 41400
imp 41401 18
imp 41402 18
imp 2600 41403
imp 41404 18
imp 41405 18
imp 19188 41406
imp 41407 18
imp 41408 18
imp 20314 41409
imp 41410 18
imp 41411 18
imp 20292 41412
imp 41413 18
imp 41414 18
imp 6357 41415
imp 41416 18
imp 41417 18
imp 41242 41418
imp 41419 18
imp 41420 18
all 41421
imp 41422 18
imp 41423 18
all 41424
imp 41425 18
imp 41426 18
all 41427
imp 41428 18
spec 41232 6 2980
+ 3353 19434
+ 41431 2982
+ 41432 13
+ 3345 19427
+ 41434 2991
+ 41435 15
= 41433 41436
+ 19667 18417
+ 41438 13
+ 19672 18424
+ 41440 14
= 41439 41441
+ 19679 18434
+ 41443 13
+ 19685 18443
+ 41445 13
= 41444 41446
imp 41447 18
imp 41442 41448
imp 41449 18
imp 41450 18
all 41451
imp 41452 18
imp 41453 18
all 41454
imp 41455 18
imp 41456 18
all 41457
imp 41458 18
imp 41459 18
all 41460
imp 41461 18
imp 41462 18
all 41463
imp 41464 18
imp 41465 18
all 41466
imp 41467 18
imp 41468 18
all 41469
imp 41470 18
imp 41471 18
all 41472
imp 41473 18
+ 2429 1086
+ 41475 13
+ 2438 1077
+ 41477 14
= 41476 41478
+ 2420 1060
+ 41480 1086
+ 41481 13
+ 2412 1068
+ 41483 1077
+ 41484 13
= 41482 41485
imp 41486 18
imp 41479 41487
imp 41488 18
imp 41489 18
all 41490
imp 41491 18
imp 41492 18
all 41493
imp 41494 18
imp 41495 18
all 41496
imp 41497 18
imp 41498 18
all 41499
imp 41500 18
+ 18684 246
+ 18686 514
= 41502 41503
+ 18690 110
+ 18693 108
= 41505 41506
imp 41507 18
imp 41504 41508
imp 41509 18
imp 41510 18
imp 18683 41511
imp 41512 18
imp 41513 18
all 41514
imp 41515 18
imp 41516 18
all 41517
imp 41518 18
imp 41519 18
all 41520
imp 41521 18
imp 41522 18
all 41523
imp 41524 18
+ 19192 113
+ 19198 114
= 41526 41527
+ 19207 9
+ 19215 166
= 41529 41530
imp 41531 18
imp 41528 41532
imp 41533 18
imp 41534 18
imp 19733 41535
imp 41536 18
imp 41537 18
all 41538
imp 41539 18
imp 41540 18
all 41541
imp 41542 18
imp 41543 18
all 41544
imp 41545 18
imp 41546 18
all 41547
imp 41548 18
+ 41373 3432
+ 1109 1132
+ 41550 41551
+ 41017 41552
* 246 0
+ 41366 41554
+ 1116 1124
+ 41555 41556
+ 41180 41557
= 41553 41558
+ 1087 1069
* 110 9
* 108 0
+ 41561 41562
+ 41560 41563
+ 41564 41551
+ 17904 41565
+ 1078 1061
* 110 0
+ 41379 41568
+ 41567 41569
+ 41570 41556
+ 17906 41571
= 41566 41572
imp 41573 18
imp 41559 41574
imp 41575 18
imp 41576 18
imp 41549 41577
imp 41578 18
imp 41579 18
imp 41525 41580
imp 41581 18
imp 41582 18
imp 8219 41583
imp 41584 18
imp 41585 18
imp 41501 41586
imp 41587 18
imp 41588 18
imp 41474 41589
imp 41590 18
imp 41591 18
imp 19664 41592
imp 41593 18
imp 41594 18
imp 18412 41595
imp 41596 18
imp 41597 18
imp 19643 41598
imp 41599 18
imp 41600 18
imp 19621 41601
imp 41602 18
imp 41603 18
imp 6260 41604
imp 41605 18
imp 41606 18
imp 41437 41607
imp 41608 18
imp 41609 18
all 41610
imp 41611 18
imp 41612 18
all 41613
imp 41614 18
spec 41427 30 2980
+ 18657 18674
+ 41617 1886
+ 41618 13
+ 18662 18667
+ 41620 1893
+ 41621 15
= 41619 41622
+ 18919 3381
+ 41624 13
+ 18925 3385
+ 41626 14
= 41625 41627
+ 18933 3391
+ 41629 13
+ 18940 3396
+ 41631 13
= 41630 41632
imp 41633 18
imp 41628 41634
imp 41635 18
imp 41636 18
all 41637
imp 41638 18
imp 41639 18
all 41640
imp 41641 18
imp 41642 18
all 41643
imp 41644 18
imp 41645 18
all 41646
imp 41647 18
imp 41648 18
all 41649
imp 41650 18
imp 41651 18
all 41652
imp 41653 18
imp 41654 18
all 41655
imp 41656 18
imp 41657 18
all 41658
imp 41659 18
+ 41287 19324
+ 41661 13
+ 41291 19320
+ 41663 14
= 41662 41664
+ 41283 19313
+ 41666 19324
+ 41667 13
+ 41280 19316
+ 41669 19320
+ 41670 13
= 41668 41671
imp 41672 18
imp 41665 41673
imp 41674 18
imp 41675 18
all 41676
imp 41677 18
imp 41678 18
all 41679
imp 41680 18
imp 41681 18
all 41682
imp 41683 18
imp 41684 18
all 41685
imp 41686 18
+ 18158 108
+ 18162 246
= 41688 41689
+ 18168 114
+ 18173 110
= 41691 41692
imp 41693 18
imp 41690 41694
imp 41695 18
imp 41696 18
imp 18155 41697
imp 41698 18
imp 41699 18
all 41700
imp 41701 18
imp 41702 18
all 41703
imp 41704 18
imp 41705 18
all 41706
imp 41707 18
imp 41708 18
all 41709
imp 41710 18
+ 18417 166
+ 18424 113
= 41712 41713
+ 18434 9
+ 18443 1
= 41715 41716
imp 41717 18
imp 41714 41718
imp 41719 18
imp 41720 18
imp 18993 41721
imp 41722 18
imp 41723 18
all 41724
imp 41725 18
imp 41726 18
all 41727
imp 41728 18
imp 41729 18
all 41730
imp 41731 18
imp 41732 18
all 41733
imp 41734 18
+ 41562 1087
+ 1110 1119
+ 41736 41737
+ 41180 41738
+ 41554 1109
+ 1135 1132
+ 41740 41741
+ 17904 41742
= 41739 41743
* 114 0
+ 41745 1116
+ 41368 41746
+ 41747 41737
+ 17906 41748
+ 41568 1127
+ 41362 41750
+ 41751 41741
+ 17909 41752
= 41749 41753
imp 41754 18
imp 41744 41755
imp 41756 18
imp 41757 18
imp 41735 41758
imp 41759 18
imp 41760 18
imp 41711 41761
imp 41762 18
imp 41763 18
imp 7834 41764
imp 41765 18
imp 41766 18
imp 41687 41767
imp 41768 18
imp 41769 18
imp 41660 41770
imp 41771 18
imp 41772 18
imp 18915 41773
imp 41774 18
imp 41775 18
imp 18343 41776
imp 41777 18
imp 41778 18
imp 18894 41779
imp 41780 18
imp 41781 18
imp 18872 41782
imp 41783 18
imp 41784 18
imp 6163 41785
imp 41786 18
imp 41787 18
imp 41623 41788
imp 41789 18
imp 41790 18
all 41791
imp 41792 18
spec 41613 15 2980
+ 2996 507
= 2988 41795
s 384
+ 41797 15
= 41798 1692
imp 41799 18
all 41800
imp 41801 18
imp 41802 17944
imp 41803 18
imp 41804 18
imp 41796 41805
imp 41806 18
spec 41791 507 2980
mp 41796 2980 2980
mp 41802 2980 2980
mp 17943 41810 2980
intro 41811
mp 41804 41809 41812
intro 41813
mp 41807 41808 41814
intro 41815
mp 41793 41794 41816
intro 41817
mp 41615 41616 41818
intro 41819
mp 41429 41430 41820
intro 41821
mp 41234 41235 41822
intro 41823
mp 41070 41071 41824
intro 41825
mp 40918 40919 41826
intro 41827
mp 40726 40727 41828
intro 41829
mp 40535 40536 41830
intro 41831
mp 40334 40335 41832
intro 41833
mp 40184 40185 41834
intro 41835
mp 39987 39988 41836
intro 41837
mp 39786 39787 41838
intro 41839
mp 39576 39577 41840
intro 41841
mp 39362 39363 41842
intro 41843
mp 39114 39115 41844
intro 41845
mp 38871 38872 41846
intro 41847
mp 38659 38660 41848
intro 41849
mp 38459 38460 41850
intro 41851
mp 38193 38194 41852
intro 41853
mp 37931 37932 41854
intro 41855
mp 37658 37659 41856
intro 41857
mp 37480 37481 41858
intro 41859
mp 37237 37238 41860
intro 41861
mp 36999 37000 41862
intro 41863
mp 36749 36750 41864
intro 41865
mp 36586 36587 41866
intro 41867
mp 36358 36359 41868
intro 41869
mp 36135 36136 41870
intro 41871
mp 35901 2980 41872
intro 41873
gen 41874
mp 17945 2980 41875
intro 41876
dne 41877
mp 35805 2980 41878
intro 41879
gen 41880
mp 17948 2980 41881
intro 41882
dne 41883
mp 35709 2980 41884
intro 41885
gen 41886
mp 17951 2980 41887
intro 41888
dne 41889
mp 35613 2980 41890
intro 41891
gen 41892
mp 17954 2980 41893
intro 41894
dne 41895
mp 35517 2980 41896
intro 41897
gen 41898
mp 17957 2980 41899
intro 41900
dne 41901
mp 35421 2980 41902
intro 41903
gen 41904
mp 17960 2980 41905
intro 41906
dne 41907
mp 35325 2980 41908
intro 41909
gen 41910
mp 17963 2980 41911
intro 41912
dne 41913
mp 35229 2980 41914
intro 41915
gen 41916
mp 17966 2980 41917
intro 41918
dne 41919
mp 35133 2980 41920
intro 41921
gen 41922
mp 17969 2980 41923
intro 41924
dne 41925
mp 35037 2980 41926
intro 41927
gen 41928
mp 17972 2980 41929
intro 41930
dne 41931
mp 34941 2980 41932
intro 41933
gen 41934
mp 17975 2980 41935
intro 41936
dne 41937
mp 34845 2980 41938
intro 41939
gen 41940
mp 17978 2980 41941
intro 41942
dne 41943
mp 34749 2980 41944
intro 41945
gen 41946
mp 17981 2980 41947
intro 41948
dne 41949
mp 34653 2980 41950
intro 41951
gen 41952
mp 17984 2980 41953
intro 41954
dne 41955
mp 34557 2980 41956
intro 41957
gen 41958
mp 17987 2980 41959
intro 41960
dne 41961
mp 34461 2980 41962
intro 41963
gen 41964
mp 17990 34365 41965
intro 41966
dne 41967
intro 41968
+ 7067 888
+ 41970 892
+ 41971 1
+ 8873 896
+ 41973 900
+ 41974 166
= 41972 41975
+ 892 41973
+ 41977 892
+ 41978 0
+ 900 41970
+ 41980 900
+ 41981 9
= 41979 41982
imp 41983 18
imp 41976 41984
imp 41985 18
imp 41986 18
all 41987
imp 41988 18
imp 41989 18
all 41990
imp 41991 18
imp 41992 18
all 41993
imp 41994 18
spec 17788 232 2980
+ 8472 892
+ 41997 9
+ 8476 900
+ 41999 1
= 41998 42000
+ 892 8476
+ 42002 892
+ 42003 5
+ 900 8472
+ 42005 900
+ 42006 0
= 42004 42007
imp 42008 18
imp 42001 42009
imp 42010 18
imp 42011 18
all 42012
imp 42013 18
imp 42014 18
all 42015
imp 42016 18
spec 41993 234 2980
+ 1427 891
+ 8073 42019
+ 42020 0
+ 1435 899
+ 8077 42022
+ 42023 9
= 42021 42024
+ 42019 8077
+ 42026 42019
+ 42027 6
+ 42022 8073
+ 42029 42022
+ 42030 5
= 42028 42031
imp 42032 18
imp 42025 42033
imp 42034 18
imp 42035 18
all 42036
imp 42037 18
spec 42015 237 2980
spec 42036 239 2980
mp 7606 42040 2980
intro 42041
mp 42038 42039 42042
intro 42043
mp 42017 42018 42044
intro 42045
mp 41995 41996 42046
intro 42047
mp 17790 41969 42048
intro 42049
mp 96 2980 2980
intro 42051
intro 42052
mp 7607 2980 42053
intro 42054
dne 42055
mp 96 42050 42056
intro 42057
mp 4531 2980 2980
intro 42059
intro 42060
mp 7607 2980 42061
intro 42062
dne 42063
mp 4531 42058 42064
intro 42065
mp 7608 2980 2980
intro 42067
intro 42068
mp 7610 2980 42069
intro 42070
dne 42071
mp 7608 42066 42072
intro 42073
mp 86 2980 2980
intro 42075
intro 42076
mp 7610 2980 42077
intro 42078
dne 42079
mp 86 42074 42080
intro 42081
mp 7611 2980 2980
intro 42083
intro 42084
mp 7613 2980 42085
intro 42086
dne 42087
mp 7611 42082 42088
intro 42089
mp 7606 2980 2980
intro 42091
intro 42092
mp 7613 2980 42093
intro 42094
dne 42095
mp 7606 42090 42096
intro 42097
mp 7614 2980 2980
intro 42099
intro 42100
mp 7616 2980 42101
intro 42102
dne 42103
mp 7614 42098 42104
intro 42105
mp 761 2980 2980
intro 42107
intro 42108
mp 7616 2980 42109
intro 42110
dne 42111
mp 761 42106 42112
intro 42113
mp 7617 42114 2980
mp 17769 2980 42115
intro 42116
gen 42117
mp 7619 2980 42118
intro 42119
dne 42120
mp 17673 2980 42121
intro 42122
gen 42123
mp 7622 2980 42124
intro 42125
dne 42126
mp 17577 2980 42127
intro 42128
gen 42129
mp 7625 2980 42130
intro 42131
dne 42132
mp 17481 2980 42133
intro 42134
gen 42135
mp 7628 2980 42136
intro 42137
dne 42138
mp 17385 2980 42139
intro 42140
gen 42141
mp 7631 17289 42142
intro 42143
dne 42144
intro 42145
mp 2833 2980 2980
intro 42147
intro 42148
mp 2835 2980 42149
intro 42150
dne 42151
mp 2833 42146 42152
intro 42153
mp 2690 2980 2980
intro 42155
intro 42156
mp 2835 2980 42157
intro 42158
dne 42159
mp 2690 42154 42160
intro 42161
mp 2836 2980 2980
intro 42163
intro 42164
mp 2838 2980 42165
intro 42166
dne 42167
mp 2836 42162 42168
intro 42169
mp 2623 2980 2980
intro 42171
intro 42172
mp 2838 2980 42173
intro 42174
dne 42175
mp 2623 42170 42176
intro 42177
mp 2839 2980 2980
intro 42179
intro 42180
mp 2841 2980 42181
intro 42182
dne 42183
mp 2839 42178 42184
intro 42185
mp 2601 2980 2980
intro 42187
intro 42188
mp 2841 2980 42189
intro 42190
dne 42191
mp 2601 42186 42192
intro 42193
mp 2842 2980 2980
intro 42195
intro 42196
mp 2844 2980 42197
intro 42198
dne 42199
mp 2842 42194 42200
intro 42201
mp 2579 2980 2980
intro 42203
intro 42204
mp 2844 2980 42205
intro 42206
dne 42207
mp 2579 42202 42208
intro 42209
mp 2845 2980 2980
intro 42211
intro 42212
mp 2847 2980 42213
intro 42214
dne 42215
mp 2845 42210 42216
intro 42217
mp 2569 2980 2980
intro 42219
intro 42220
mp 2847 2980 42221
intro 42222
dne 42223
mp 2569 42218 42224
intro 42225
mp 2848 2980 2980
intro 42227
intro 42228
mp 2850 2980 42229
intro 42230
dne 42231
mp 2848 42226 42232
intro 42233
mp 1191 2980 2980
intro 42235
intro 42236
mp 2850 2980 42237
intro 42238
dne 42239
mp 1191 42234 42240
intro 42241
mp 2851 2980 2980
intro 42243
intro 42244
mp 2853 2980 42245
intro 42246
dne 42247
mp 2851 42242 42248
intro 42249
mp 2559 2980 2980
intro 42251
intro 42252
mp 2853 2980 42253
intro 42254
dne 42255
mp 2559 42250 42256
intro 42257
mp 2854 2980 2980
intro 42259
intro 42260
mp 2856 2980 42261
intro 42262
dne 42263
mp 2854 42258 42264
intro 42265
mp 2487 2980 2980
intro 42267
intro 42268
mp 2856 2980 42269
intro 42270
dne 42271
mp 2487 42266 42272
intro 42273
mp 2857 2980 2980
intro 42275
intro 42276
mp 2859 2980 42277
intro 42278
dne 42279
mp 2857 42274 42280
intro 42281
mp 2457 2980 2980
intro 42283
intro 42284
mp 2859 2980 42285
intro 42286
dne 42287
mp 2457 42282 42288
intro 42289
mp 2860 2980 2980
intro 42291
intro 42292
mp 2862 2980 42293
intro 42294
dne 42295
mp 2860 42290 42296
intro 42297
mp 2406 2980 2980
intro 42299
intro 42300
mp 2862 2980 42301
intro 42302
dne 42303
mp 2406 42298 42304
intro 42305
mp 2863 2980 2980
intro 42307
intro 42308
mp 2865 2980 42309
intro 42310
dne 42311
mp 2863 42306 42312
intro 42313
mp 2316 2980 2980
intro 42315
intro 42316
mp 2865 2980 42317
intro 42318
dne 42319
mp 2316 42314 42320
intro 42321
mp 2866 2980 2980
intro 42323
intro 42324
mp 2868 2980 42325
intro 42326
dne 42327
mp 2866 42322 42328
intro 42329
intro 17283
intro 42331
mp 2868 2980 42332
intro 42333
dne 42334
mp 2278 42330 42335
intro 42336
mp 2869 2980 2980
intro 42338
intro 42339
mp 2871 2980 42340
intro 42341
dne 42342
mp 2869 42337 42343
intro 42344
intro 17282
intro 42346
mp 2871 2980 42347
intro 42348
dne 42349
mp 2227 42345 42350
intro 42351
mp 2872 42352 2980
intro 42353
mp 7546 2980 2980
intro 42355
intro 42356
mp 7548 2980 42357
intro 42358
dne 42359
mp 7546 42354 42360
intro 42361
mp 7536 2980 2980
intro 42363
intro 42364
mp 7548 2980 42365
intro 42366
dne 42367
mp 7536 42362 42368
intro 42369
mp 7549 2980 2980
intro 42371
intro 42372
mp 7551 2980 42373
intro 42374
dne 42375
mp 7549 42370 42376
intro 42377
mp 7526 2980 2980
intro 42379
intro 42380
mp 7551 2980 42381
intro 42382
dne 42383
mp 7526 42378 42384
intro 42385
mp 7552 2980 2980
intro 42387
intro 42388
mp 7554 2980 42389
intro 42390
dne 42391
mp 7552 42386 42392
intro 42393
mp 7516 2980 2980
intro 42395
intro 42396
mp 7554 2980 42397
intro 42398
dne 42399
mp 7516 42394 42400
intro 42401
mp 7555 2980 2980
intro 42403
intro 42404
mp 7557 2980 42405
intro 42406
dne 42407
mp 7555 42402 42408
intro 42409
mp 7461 2980 2980
intro 42411
intro 42412
mp 7557 2980 42413
intro 42414
dne 42415
mp 7461 42410 42416
intro 42417
mp 7558 2980 2980
intro 42419
intro 42420
mp 7560 2980 42421
intro 42422
dne 42423
mp 7558 42418 42424
intro 42425
mp 7406 2980 2980
intro 42427
intro 42428
mp 7560 2980 42429
intro 42430
dne 42431
mp 7406 42426 42432
intro 42433
mp 7561 2980 2980
intro 42435
intro 42436
mp 7563 2980 42437
intro 42438
dne 42439
mp 7561 42434 42440
intro 42441
mp 7309 2980 2980
intro 42443
intro 42444
mp 7563 2980 42445
intro 42446
dne 42447
mp 7309 42442 42448
intro 42449
mp 7564 2980 2980
intro 42451
intro 42452
mp 7566 2980 42453
intro 42454
dne 42455
mp 7564 42450 42456
intro 42457
mp 7287 2980 2980
intro 42459
intro 42460
mp 7566 2980 42461
intro 42462
dne 42463
mp 7287 42458 42464
intro 42465
mp 7567 2980 2980
intro 42467
intro 42468
mp 7569 2980 42469
intro 42470
dne 42471
mp 7567 42466 42472
intro 42473
mp 7265 2980 2980
intro 42475
intro 42476
mp 7569 2980 42477
intro 42478
dne 42479
mp 7265 42474 42480
intro 42481
mp 7570 2980 2980
intro 42483
intro 42484
mp 7572 2980 42485
intro 42486
dne 42487
mp 7570 42482 42488
intro 42489
mp 7166 2980 2980
intro 42491
intro 42492
mp 7572 2980 42493
intro 42494
dne 42495
mp 7166 42490 42496
intro 42497
mp 7573 2980 2980
intro 42499
intro 42500
mp 7575 2980 42501
intro 42502
dne 42503
mp 7573 42498 42504
intro 42505
mp 7094 2980 2980
intro 42507
intro 42508
mp 7575 2980 42509
intro 42510
dne 42511
mp 7094 42506 42512
intro 42513
mp 7576 2980 2980
intro 42515
intro 42516
mp 7578 2980 42517
intro 42518
dne 42519
mp 7576 42514 42520
intro 42521
mp 7065 2980 2980
intro 42523
intro 42524
mp 7578 2980 42525
intro 42526
dne 42527
mp 7065 42522 42528
intro 42529
mp 7579 2980 2980
intro 42531
intro 42532
mp 7581 2980 42533
intro 42534
dne 42535
mp 7579 42530 42536
intro 42537
mp 7028 2980 2980
intro 42539
intro 42540
mp 7581 2980 42541
intro 42542
dne 42543
mp 7028 42538 42544
intro 42545
mp 7582 2980 2980
intro 42547
intro 42548
mp 7584 2980 42549
intro 42550
dne 42551
mp 7582 42546 42552
intro 42553
mp 6991 2980 2980
intro 42555
intro 42556
mp 7584 2980 42557
intro 42558
dne 42559
mp 6991 42554 42560
intro 42561
mp 7585 42562 2980
mp 6934 2980 42563
intro 42564
gen 42565
mp 2874 2980 42566
intro 42567
dne 42568
mp 6837 2980 42569
intro 42570
gen 42571
mp 2877 2980 42572
intro 42573
dne 42574
mp 6740 2980 42575
intro 42576
gen 42577
mp 2880 2980 42578
intro 42579
dne 42580
mp 6643 2980 42581
intro 42582
gen 42583
mp 2883 2980 42584
intro 42585
dne 42586
mp 6546 2980 42587
intro 42588
gen 42589
mp 2886 2980 42590
intro 42591
dne 42592
mp 6449 2980 42593
intro 42594
gen 42595
mp 2889 2980 42596
intro 42597
dne 42598
mp 6352 2980 42599
intro 42600
gen 42601
mp 2892 2980 42602
intro 42603
dne 42604
mp 6255 2980 42605
intro 42606
gen 42607
mp 2895 2980 42608
intro 42609
dne 42610
mp 6159 2980 42611
intro 42612
gen 42613
mp 2898 2980 42614
intro 42615
dne 42616
mp 6063 2980 42617
intro 42618
gen 42619
mp 2901 2980 42620
intro 42621
dne 42622
mp 5967 2980 42623
intro 42624
gen 42625
mp 2904 2980 42626
intro 42627
dne 42628
mp 5871 2980 42629
intro 42630
gen 42631
mp 2907 2980 42632
intro 42633
dne 42634
mp 5775 2980 42635
intro 42636
gen 42637
mp 2910 2980 42638
intro 42639
dne 42640
mp 5679 2980 42641
intro 42642
gen 42643
mp 2913 2980 42644
intro 42645
dne 42646
mp 5583 2980 42647
intro 42648
gen 42649
mp 2916 2980 42650
intro 42651
dne 42652
mp 5487 2980 42653
intro 42654
gen 42655
mp 2919 2980 42656
intro 42657
dne 42658
mp 5391 2980 42659
intro 42660
gen 42661
mp 2922 2980 42662
intro 42663
dne 42664
mp 5295 2980 42665
intro 42666
gen 42667
mp 2925 2980 42668
intro 42669
dne 42670
mp 5199 2980 42671
intro 42672
gen 42673
mp 2928 2980 42674
intro 42675
dne 42676
mp 5103 2980 42677
intro 42678
gen 42679
mp 2931 2980 42680
intro 42681
dne 42682
mp 5007 2980 42683
intro 42684
gen 42685
mp 2934 2980 42686
intro 42687
dne 42688
mp 4911 2980 42689
intro 42690
gen 42691
mp 2937 2980 42692
intro 42693
dne 42694
mp 4815 2980 42695
intro 42696
gen 42697
mp 2940 2980 42698
intro 42699
dne 42700
mp 4719 2980 42701
intro 42702
gen 42703
mp 2943 2980 42704
intro 42705
dne 42706
mp 4623 2980 42707
intro 42708
gen 42709
mp 2946 2980 42710
intro 42711
dne 42712
mp 4527 2980 42713
intro 42714
gen 42715
mp 2949 2980 42716
intro 42717
dne 42718
mp 4431 2980 42719
intro 42720
gen 42721
mp 2952 2980 42722
intro 42723
dne 42724
mp 4335 2980 42725
intro 42726
gen 42727
mp 2955 2980 42728
intro 42729
dne 42730
mp 4239 2980 42731
intro 42732
gen 42733
mp 2958 2980 42734
intro 42735
dne 42736
mp 4143 2980 42737
intro 42738
gen 42739
mp 2961 2980 42740
intro 42741
dne 42742
mp 4047 2980 42743
intro 42744
gen 42745
mp 2964 2980 42746
intro 42747
dne 42748
mp 3951 2980 42749
intro 42750
gen 42751
mp 2967 2980 42752
intro 42753
dne 42754
mp 3855 2980 42755
intro 42756
gen 42757
mp 2970 2980 42758
intro 42759
dne 42760
mp 3759 2980 42761
intro 42762
gen 42763
mp 2973 2980 42764
intro 42765
dne 42766
mp 3663 2980 42767
intro 42768
gen 42769
mp 2976 2980 42770
intro 42771
dne 42772
mp 3567 2980 42773
intro 42774
gen 42775
mp 2979 2980 42776
intro 42777
dne 42778
intro 42779
intro 42780
intro 42781
intro 42782
intro 42783
gen 42784
gen 42785
gen 42786
gen 42787
gen 42788
gen 42789
gen 42790
gen 42791
gen 42792
gen 42793
gen 42794
gen 42795
gen 42796
gen 42797
gen 42798
gen 42799
gen 42800
gen 42801
gen 42802
gen 42803
gen 42804
gen 42805
gen 42806
gen 42807
gen 42808
gen 42809
gen 42810
gen 42811
gen 42812
gen 42813
gen 42814
gen 42815
gen 42816
gen 42817
gen 42818
gen 42819
gen 42820
intro 42821
intro 42822
intro 42823
intro 2980
mp 2203 42824 42825
intro 42826
mp 876 2980 2980
intro 42828
intro 42829
mp 878 2980 42830
intro 42831
dne 42832
mp 873 2980 2980
intro 42834
intro 42835
mp 875 42833 42836
intro 42837
dne 42838
mp 870 2980 2980
intro 42840
intro 42841
mp 872 42839 42842
intro 42843
dne 42844
intro 42845
mp 880 42827 42846"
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
