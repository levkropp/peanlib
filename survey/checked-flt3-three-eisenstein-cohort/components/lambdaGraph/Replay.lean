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
  peanis_table% "v n11
z
+ 0 1
v n10
+ 3 1
= 2 4
v n9
+ 6 1
v n8
+ 8 1
= 7 9
bot
imp 10 11
imp 5 12
imp 13 11
imp 14 11
v n7
* 0 16
v n6
* 3 18
+ 17 19
v n5
* 8 21
v n4
* 6 23
+ 22 24
+ 20 25
v n3
* 3 27
v n2
* 0 29
+ 28 30
v n1
* 6 32
v n0
* 8 34
+ 33 35
+ 31 36
+ 26 37
* 3 16
* 0 18
+ 39 40
* 6 21
* 8 23
+ 42 43
+ 41 44
* 0 27
* 3 29
+ 46 47
* 8 32
* 6 34
+ 49 50
+ 48 51
+ 45 52
= 38 53
* 0 21
* 3 23
+ 55 56
* 6 16
* 8 18
+ 58 59
+ 57 60
+ 61 25
* 3 32
* 0 34
+ 63 64
* 8 27
* 6 29
+ 66 67
+ 65 68
+ 69 36
+ 62 70
* 3 21
* 0 23
+ 72 73
* 8 16
* 6 18
+ 75 76
+ 74 77
+ 78 44
* 0 32
* 3 34
+ 80 81
* 6 27
* 8 29
+ 83 84
+ 82 85
+ 86 51
+ 79 87
= 71 88
imp 89 11
imp 54 90
imp 91 11
+ 16 29
+ 18 27
= 93 94
+ 21 34
+ 23 32
= 96 97
imp 98 11
imp 95 99
imp 100 11
imp 92 101
imp 15 102
all 103
all 104
all 105
all 106
all 107
all 108
all 109
all 110
all 111
all 112
all 113
all 114
+ 16 1
+ 18 1
= 116 117
+ 21 1
+ 23 1
= 119 120
imp 121 11
imp 118 122
imp 123 11
imp 124 11
+ 27 1
+ 29 1
= 126 127
+ 32 1
+ 34 1
= 129 130
imp 131 11
imp 128 132
imp 133 11
imp 134 11
* 16 27
* 18 29
+ 136 137
* 23 32
* 21 34
+ 139 140
+ 138 141
+ 142 1
* 18 27
* 16 29
+ 144 145
* 21 32
* 23 34
+ 147 148
+ 146 149
+ 150 1
= 143 151
* 16 32
* 18 34
+ 153 154
* 21 27
* 23 29
+ 156 157
+ 155 158
+ 159 141
+ 160 1
* 18 32
* 16 34
+ 162 163
* 23 27
* 21 29
+ 165 166
+ 164 167
+ 168 149
+ 169 1
= 161 170
imp 171 11
imp 152 172
imp 173 11
imp 174 11
imp 135 175
imp 125 176
all 177
all 178
all 179
all 180
all 181
all 182
all 183
all 184
s 1
+ 150 186
= 143 187
imp 188 172
imp 189 11
imp 190 11
all 191
imp 192 11
imp 193 11
all 194
imp 195 11
imp 196 11
all 197
imp 198 11
imp 199 11
all 200
imp 201 11
imp 202 135
all 203
all 204
all 205
all 206
+ 29 186
= 126 208
imp 209 132
imp 210 11
imp 211 11
+ 27 186
= 213 127
imp 214 132
imp 215 11
imp 216 11
+ 34 186
= 129 218
imp 219 11
imp 128 220
imp 221 11
imp 222 11
+ 32 186
= 224 130
imp 225 11
imp 128 226
imp 227 11
imp 228 11
imp 209 220
imp 230 11
imp 231 11
imp 214 226
imp 233 11
imp 232 234
imp 229 235
imp 223 236
imp 217 237
imp 212 238
imp 202 239
all 240
all 241
all 242
all 243
imp 244 11
imp 207 245
imp 246 11
imp 247 11
imp 185 248
imp 249 11
imp 250 11
imp 115 251
imp 252 11
* 27 29
= 254 1
* 32 34
= 256 1
imp 257 11
imp 255 258
imp 259 11
* 0 0
* 3 3
+ 261 262
* 8 6
* 6 8
+ 264 265
+ 263 266
+ 267 29
* 3 0
* 0 3
+ 269 270
* 6 6
* 8 8
+ 272 273
+ 271 274
+ 275 27
= 268 276
* 0 6
* 3 8
+ 278 279
* 6 0
* 8 3
+ 281 282
+ 280 283
+ 284 266
+ 285 34
* 3 6
* 0 8
+ 287 288
* 8 0
* 6 3
+ 290 291
+ 289 292
+ 293 274
+ 294 32
= 286 295
imp 296 11
imp 277 297
imp 298 11
* 27 0
* 29 3
+ 300 301
* 34 6
* 32 8
+ 303 304
+ 302 305
+ 306 18
* 29 0
* 27 3
+ 308 309
* 32 6
* 34 8
+ 311 312
+ 310 313
+ 314 16
= 307 315
* 27 6
* 29 8
+ 317 318
* 32 0
* 34 3
+ 320 321
+ 319 322
+ 323 305
+ 324 23
* 29 6
* 27 8
+ 326 327
* 34 0
* 32 3
+ 329 330
+ 328 331
+ 332 313
+ 333 21
= 325 334
imp 335 11
imp 316 336
imp 337 11
imp 338 11
imp 299 339
imp 340 11
imp 341 11
all 342
imp 343 11
imp 344 11
all 345
imp 346 11
imp 347 11
all 348
imp 349 11
imp 350 11
all 351
imp 352 11
imp 353 11
imp 260 354
imp 355 11
imp 356 11
all 357
imp 358 11
imp 359 11
all 360
imp 361 11
imp 362 11
all 363
imp 364 11
imp 365 11
all 366
imp 367 11
all 368
all 369
all 370
all 371
v n15
* 373 373
v n14
* 375 375
+ 374 376
v n12
v n13
* 378 379
* 379 378
+ 380 381
+ 377 382
+ 383 29
* 375 373
* 373 375
+ 385 386
* 379 379
* 378 378
+ 388 389
+ 387 390
+ 391 27
= 384 392
* 373 379
* 375 378
+ 394 395
* 379 373
* 378 375
+ 397 398
+ 396 399
+ 400 382
+ 401 34
* 375 379
* 373 378
+ 403 404
* 378 373
* 379 375
+ 406 407
+ 405 408
+ 409 390
+ 410 32
= 402 411
imp 412 11
imp 393 413
imp 414 11
* 27 373
* 29 375
+ 416 417
* 34 379
* 32 378
+ 419 420
+ 418 421
+ 422 3
* 29 373
* 27 375
+ 424 425
* 32 379
* 34 378
+ 427 428
+ 426 429
+ 430 0
= 423 431
* 27 379
* 29 378
+ 433 434
* 32 373
* 34 375
+ 436 437
+ 435 438
+ 439 421
+ 440 8
* 29 379
* 27 378
+ 442 443
* 34 373
* 32 375
+ 445 446
+ 444 447
+ 448 429
+ 449 6
= 441 450
imp 451 11
imp 432 452
imp 453 11
imp 454 11
imp 415 455
imp 456 11
imp 457 11
all 458
imp 459 11
imp 460 11
all 461
imp 462 11
imp 463 11
all 464
imp 465 11
imp 466 11
all 467
imp 468 11
+ 422 18
+ 430 16
= 470 471
+ 440 23
+ 449 21
= 473 474
imp 475 11
imp 472 476
imp 477 11
imp 478 11
imp 415 479
imp 480 11
imp 481 11
all 482
imp 483 11
imp 484 11
all 485
imp 486 11
imp 487 11
all 488
imp 489 11
imp 490 11
all 491
imp 492 11
imp 493 101
imp 469 494
all 495
all 496
all 497
all 498
all 499
all 500
all 501
all 502
all 503
all 504
all 505
all 506
+ 0 18
+ 3 16
= 508 509
+ 6 23
+ 8 21
= 511 512
imp 513 11
imp 510 514
imp 515 11
imp 516 353
imp 493 517
all 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
all 526
all 527
all 528
all 529
v n23
v n19
* 531 532
v n22
v n18
* 534 535
+ 533 536
v n20
v n17
* 538 539
v n21
v n16
* 541 542
+ 540 543
+ 537 544
+ 545 375
* 534 532
* 531 535
+ 547 548
* 541 539
* 538 542
+ 550 551
+ 549 552
+ 553 373
= 546 554
* 531 539
* 534 542
+ 556 557
* 541 532
* 538 535
+ 559 560
+ 558 561
+ 562 544
+ 563 378
* 534 539
* 531 542
+ 565 566
* 538 532
* 541 535
+ 568 569
+ 567 570
+ 571 552
+ 572 379
= 564 573
imp 574 11
imp 555 575
imp 576 11
v n27
* 578 578
v n26
* 580 580
+ 579 581
v n24
v n25
* 583 584
* 584 583
+ 585 586
+ 582 587
+ 588 29
* 580 578
* 578 580
+ 590 591
* 584 584
* 583 583
+ 593 594
+ 592 595
+ 596 27
= 589 597
* 578 584
* 580 583
+ 599 600
* 584 578
* 583 580
+ 602 603
+ 601 604
+ 605 587
+ 606 34
* 580 584
* 578 583
+ 608 609
* 583 578
* 584 580
+ 611 612
+ 610 613
+ 614 595
+ 615 32
= 607 616
imp 617 11
imp 598 618
imp 619 11
* 27 578
* 29 580
+ 621 622
* 34 584
* 32 583
+ 624 625
+ 623 626
+ 627 375
* 29 578
* 27 580
+ 629 630
* 32 584
* 34 583
+ 632 633
+ 631 634
+ 635 373
= 628 636
* 27 584
* 29 583
+ 638 639
* 32 578
* 34 580
+ 641 642
+ 640 643
+ 644 626
+ 645 378
* 29 584
* 27 583
+ 647 648
* 34 578
* 32 580
+ 650 651
+ 649 652
+ 653 634
+ 654 379
= 646 655
imp 656 11
imp 637 657
imp 658 11
imp 659 11
imp 620 660
imp 661 11
imp 662 11
all 663
imp 664 11
imp 665 11
all 666
imp 667 11
imp 668 11
all 669
imp 670 11
imp 671 11
all 672
imp 673 11
* 531 531
* 534 534
+ 675 676
* 538 541
* 541 538
+ 678 679
+ 677 680
+ 681 29
* 534 531
* 531 534
+ 683 684
* 541 541
* 538 538
+ 686 687
+ 685 688
+ 689 27
= 682 690
* 531 541
* 534 538
+ 692 693
* 541 531
* 538 534
+ 695 696
+ 694 697
+ 698 680
+ 699 34
* 534 541
* 531 538
+ 701 702
* 538 531
* 541 534
+ 704 705
+ 703 706
+ 707 688
+ 708 32
= 700 709
imp 710 11
imp 691 711
imp 712 11
* 27 531
* 29 534
+ 714 715
* 34 541
* 32 538
+ 717 718
+ 716 719
+ 720 3
* 29 531
* 27 534
+ 722 723
* 32 541
* 34 538
+ 725 726
+ 724 727
+ 728 0
= 721 729
* 27 541
* 29 538
+ 731 732
* 32 531
* 34 534
+ 734 735
+ 733 736
+ 737 719
+ 738 8
* 29 541
* 27 538
+ 740 741
* 34 531
* 32 534
+ 743 744
+ 742 745
+ 746 727
+ 747 6
= 739 748
imp 749 11
imp 730 750
imp 751 11
imp 752 11
imp 713 753
imp 754 11
imp 755 11
all 756
imp 757 11
imp 758 11
all 759
imp 760 11
imp 761 11
all 762
imp 763 11
imp 764 11
all 765
imp 766 11
+ 26 29
+ 45 27
= 768 769
+ 62 34
+ 79 32
= 771 772
imp 773 11
imp 770 774
imp 775 11
* 532 532
* 535 535
+ 777 778
* 542 539
* 539 542
+ 780 781
+ 779 782
+ 783 29
* 535 532
* 532 535
+ 785 786
* 539 539
* 542 542
+ 788 789
+ 787 790
+ 791 27
= 784 792
* 532 539
* 535 542
+ 794 795
* 539 532
* 542 535
+ 797 798
+ 796 799
+ 800 782
+ 801 34
* 535 539
* 532 542
+ 803 804
* 542 532
* 539 535
+ 806 807
+ 805 808
+ 809 790
+ 810 32
= 802 811
imp 812 11
imp 793 813
imp 814 11
* 27 532
* 29 535
+ 816 817
* 34 539
* 32 542
+ 819 820
+ 818 821
+ 822 18
* 29 532
* 27 535
+ 824 825
* 32 539
* 34 542
+ 827 828
+ 826 829
+ 830 16
= 823 831
* 27 539
* 29 542
+ 833 834
* 32 532
* 34 535
+ 836 837
+ 835 838
+ 839 821
+ 840 23
* 29 539
* 27 542
+ 842 843
* 34 532
* 32 535
+ 845 846
+ 844 847
+ 848 829
+ 849 21
= 841 850
imp 851 11
imp 832 852
imp 853 11
imp 854 11
imp 815 855
imp 856 11
imp 857 11
all 858
imp 859 11
imp 860 11
all 861
imp 862 11
imp 863 11
all 864
imp 865 11
imp 866 11
all 867
imp 868 11
imp 776 869
imp 767 870
imp 674 871
imp 577 872
all 873
all 874
all 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
all 884
all 885
all 886
all 887
all 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
all 896
imp 869 776
imp 767 898
imp 674 899
imp 577 900
all 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
all 913
all 914
all 915
all 916
all 917
all 918
all 919
all 920
all 921
all 922
all 923
all 924
+ 578 1
+ 580 1
= 926 927
+ 584 1
+ 583 1
= 929 930
imp 931 11
imp 928 932
imp 933 11
imp 934 11
* 578 531
* 580 534
+ 936 937
* 583 541
* 584 538
+ 939 940
+ 938 941
v n38
+ 942 943
* 580 531
* 578 534
+ 945 946
* 584 541
* 583 538
+ 948 949
+ 947 950
v n39
+ 951 952
= 944 953
* 578 541
* 580 538
+ 955 956
* 584 531
* 583 534
+ 958 959
+ 957 960
+ 961 941
v n36
+ 962 963
* 580 541
* 578 538
+ 965 966
* 583 531
* 584 534
+ 968 969
+ 967 970
+ 971 950
v n37
+ 972 973
= 964 974
imp 975 11
imp 954 976
imp 977 11
* 578 532
* 580 535
+ 979 980
* 583 539
* 584 542
+ 982 983
+ 981 984
v n30
+ 985 986
* 580 532
* 578 535
+ 988 989
* 584 539
* 583 542
+ 991 992
+ 990 993
v n31
+ 994 995
= 987 996
* 578 539
* 580 542
+ 998 999
* 584 532
* 583 535
+ 1001 1002
+ 1000 1003
+ 1004 984
v n28
+ 1005 1006
* 580 539
* 578 542
+ 1008 1009
* 583 532
* 584 535
+ 1011 1012
+ 1010 1013
+ 1014 993
v n29
+ 1015 1016
= 1007 1017
imp 1018 11
imp 997 1019
imp 1020 11
+ 588 375
+ 596 373
= 1022 1023
+ 606 378
+ 615 379
= 1025 1026
imp 1027 11
imp 1024 1028
imp 1029 11
* 373 578
* 375 580
+ 1031 1032
* 378 584
* 379 583
+ 1034 1035
+ 1033 1036
+ 1037 3
* 375 578
* 373 580
+ 1039 1040
* 379 584
* 378 583
+ 1042 1043
+ 1041 1044
+ 1045 0
= 1038 1046
* 373 584
* 375 583
+ 1048 1049
* 379 578
* 378 580
+ 1051 1052
+ 1050 1053
+ 1054 1036
+ 1055 8
* 375 584
* 373 583
+ 1057 1058
* 378 578
* 379 580
+ 1060 1061
+ 1059 1062
+ 1063 1044
+ 1064 6
= 1056 1065
imp 1066 11
imp 1047 1067
imp 1068 11
v n35
* 1070 1070
v n34
* 1072 1072
+ 1071 1073
v n32
v n33
* 1075 1076
* 1076 1075
+ 1077 1078
+ 1074 1079
+ 1080 29
* 1072 1070
* 1070 1072
+ 1082 1083
* 1076 1076
* 1075 1075
+ 1085 1086
+ 1084 1087
+ 1088 27
= 1081 1089
* 1070 1076
* 1072 1075
+ 1091 1092
* 1076 1070
* 1075 1072
+ 1094 1095
+ 1093 1096
+ 1097 1079
+ 1098 34
* 1072 1076
* 1070 1075
+ 1100 1101
* 1075 1070
* 1076 1072
+ 1103 1104
+ 1102 1105
+ 1106 1087
+ 1107 32
= 1099 1108
imp 1109 11
imp 1090 1110
imp 1111 11
* 27 1070
* 29 1072
+ 1113 1114
* 34 1076
* 32 1075
+ 1116 1117
+ 1115 1118
+ 1119 18
* 29 1070
* 27 1072
+ 1121 1122
* 32 1076
* 34 1075
+ 1124 1125
+ 1123 1126
+ 1127 16
= 1120 1128
* 27 1076
* 29 1075
+ 1130 1131
* 32 1070
* 34 1072
+ 1133 1134
+ 1132 1135
+ 1136 1118
+ 1137 23
* 29 1076
* 27 1075
+ 1139 1140
* 34 1070
* 32 1072
+ 1142 1143
+ 1141 1144
+ 1145 1126
+ 1146 21
= 1138 1147
imp 1148 11
imp 1129 1149
imp 1150 11
imp 1151 11
imp 1112 1152
imp 1153 11
imp 1154 11
all 1155
imp 1156 11
imp 1157 11
all 1158
imp 1159 11
imp 1160 11
all 1161
imp 1162 11
imp 1163 11
all 1164
imp 1165 11
* 952 1070
* 943 1072
+ 1167 1168
* 963 1076
* 973 1075
+ 1170 1171
+ 1169 1172
+ 1173 29
* 943 1070
* 952 1072
+ 1175 1176
* 973 1076
* 963 1075
+ 1178 1179
+ 1177 1180
+ 1181 27
= 1174 1182
* 952 1076
* 943 1075
+ 1184 1185
* 973 1070
* 963 1072
+ 1187 1188
+ 1186 1189
+ 1190 1172
+ 1191 34
* 943 1076
* 952 1075
+ 1193 1194
* 963 1070
* 973 1072
+ 1196 1197
+ 1195 1198
+ 1199 1180
+ 1200 32
= 1192 1201
imp 1202 11
imp 1183 1203
imp 1204 11
* 373 16
* 375 18
+ 1206 1207
* 378 21
* 379 23
+ 1209 1210
+ 1208 1211
* 534 1070
* 531 1072
+ 1213 1214
* 541 1076
* 538 1075
+ 1216 1217
+ 1215 1218
+ 1212 1219
* 375 16
* 373 18
+ 1221 1222
* 379 21
* 378 23
+ 1224 1225
+ 1223 1226
* 531 1070
* 534 1072
+ 1228 1229
* 538 1076
* 541 1075
+ 1231 1232
+ 1230 1233
+ 1227 1234
= 1220 1235
* 373 21
* 375 23
+ 1237 1238
* 379 16
* 378 18
+ 1240 1241
+ 1239 1242
+ 1243 1211
* 534 1076
* 531 1075
+ 1245 1246
* 538 1070
* 541 1072
+ 1248 1249
+ 1247 1250
+ 1251 1218
+ 1244 1252
* 375 21
* 373 23
+ 1254 1255
* 378 16
* 379 18
+ 1257 1258
+ 1256 1259
+ 1260 1226
* 531 1076
* 534 1075
+ 1262 1263
* 541 1070
* 538 1072
+ 1265 1266
+ 1264 1267
+ 1268 1233
+ 1261 1269
= 1253 1270
imp 1271 11
imp 1236 1272
imp 1273 11
imp 1205 1274
imp 1166 1275
imp 767 1276
imp 1069 1277
imp 1030 1278
imp 1021 1279
imp 978 1280
imp 935 1281
all 1282
all 1283
all 1284
all 1285
all 1286
all 1287
all 1288
all 1289
all 1290
all 1291
all 1292
all 1293
all 1294
all 1295
all 1296
all 1297
all 1298
all 1299
all 1300
all 1301
all 1302
all 1303
all 1304
all 1305
all 1306
all 1307
all 1308
all 1309
all 1310
all 1311
all 1312
all 1313
all 1314
all 1315
all 1316
all 1317
all 1318
all 1319
all 1320
all 1321
imp 1322 11
imp 925 1323
imp 1324 11
imp 1325 11
imp 897 1326
imp 1327 11
imp 1328 11
imp 530 1329
imp 1330 11
imp 1331 11
imp 507 1332
imp 1333 11
imp 1334 11
imp 372 1335
imp 1336 11
s 186
s 1338
* 1339 32
+ 29 1340
* 1339 34
+ 1 1342
= 1341 1343
imp 1344 11
all 1345
imp 1346 11
imp 1347 11
all 1348
imp 1349 11
imp 1350 11
+ 186 1342
= 1341 1352
imp 1353 11
all 1354
imp 1355 11
imp 1356 11
all 1357
imp 1358 11
imp 1359 11
+ 1338 1342
= 1341 1361
imp 1362 11
all 1363
imp 1364 11
imp 1365 11
all 1366
imp 1367 11
imp 1360 1368
imp 1351 1369
all 1370
+ 27 1340
+ 127 1342
= 1372 1373
imp 1374 11
all 1375
imp 1376 11
imp 1377 11
all 1378
imp 1379 11
imp 1380 11
+ 208 1342
= 1372 1382
imp 1383 11
all 1384
imp 1385 11
imp 1386 11
all 1387
imp 1388 11
imp 1389 11
+ 29 1338
+ 1391 1342
= 1372 1392
imp 1393 11
all 1394
imp 1395 11
imp 1396 11
all 1397
imp 1398 11
imp 1390 1399
imp 1381 1400
all 1401
all 1402
+ 0 6
+ 1404 1340
+ 3 8
+ 1406 27
+ 1407 1342
= 1405 1408
imp 1409 11
all 1410
imp 1411 11
imp 1412 11
all 1413
imp 1414 11
+ 16 21
+ 1416 1340
+ 18 23
+ 1418 29
+ 1419 1342
= 1417 1420
imp 1421 11
all 1422
imp 1423 11
imp 1424 11
all 1425
imp 1426 11
+ 26 62
+ 1428 1340
+ 45 79
+ 1430 254
+ 1431 1342
= 1429 1432
imp 1433 11
all 1434
imp 1435 11
imp 1436 11
all 1437
imp 1438 11
imp 1427 1439
imp 1415 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
all 1449
all 1450
+ 44 146
* 16 21
* 18 23
+ 1453 1454
+ 85 1455
+ 1456 146
+ 1452 1457
+ 1458 1340
+ 25 138
* 18 21
* 16 23
+ 1461 1462
+ 68 1463
+ 1464 138
+ 1460 1465
+ 1466 1
+ 1467 1342
= 1459 1468
imp 1469 11
all 1470
imp 1471 11
imp 1472 11
all 1473
imp 1474 11
+ 6 16
+ 1476 1340
+ 8 18
+ 1478 1
+ 1479 1342
= 1477 1480
imp 1481 11
all 1482
imp 1483 11
imp 1484 11
all 1485
imp 1486 11
imp 1487 11
+ 21 27
+ 1489 1340
+ 23 29
+ 1491 1
+ 1492 1342
= 1490 1493
imp 1494 11
all 1495
imp 1496 11
imp 1497 11
all 1498
imp 1499 11
imp 1488 1500
imp 1475 1501
all 1502
all 1503
all 1504
all 1505
all 1506
all 1507
all 1508
all 1509
* 1 27
* 186 29
+ 1511 1512
* 1 32
* 186 34
+ 1514 1515
+ 1513 1516
+ 1517 45
* 186 27
* 1 29
+ 1519 1520
* 186 32
* 1 34
+ 1522 1523
+ 1521 1524
+ 1525 26
= 1518 1526
+ 1516 1521
+ 1528 1516
+ 1529 79
+ 1524 1513
+ 1531 1524
+ 1532 62
= 1530 1533
imp 1534 11
imp 1527 1535
imp 1536 11
imp 1537 11
all 1538
imp 1539 11
imp 1540 11
all 1541
imp 1542 11
imp 1543 11
all 1544
imp 1545 11
imp 1546 11
all 1547
imp 1548 11
+ 1517 3
+ 1525 0
= 1550 1551
+ 1529 8
+ 1532 6
= 1553 1554
imp 1555 11
imp 1552 1556
imp 1557 11
imp 1558 11
all 1559
imp 1560 11
imp 1561 11
all 1562
imp 1563 11
imp 1564 11
all 1565
imp 1566 11
imp 1567 11
all 1568
imp 1569 11
imp 1570 11
+ 1517 18
+ 1525 16
= 1572 1573
+ 1529 23
+ 1532 21
= 1575 1576
imp 1577 11
imp 1574 1578
imp 1579 11
imp 1580 11
all 1581
imp 1582 11
imp 1583 11
all 1584
imp 1585 11
imp 1586 11
all 1587
imp 1588 11
imp 1589 11
all 1590
imp 1591 11
imp 1571 1592
imp 1549 1593
all 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
imp 1602 11
imp 1510 1603
imp 1604 11
imp 1605 11
imp 1451 1606
imp 1607 11
imp 1608 11
imp 1403 1609
imp 1610 11
imp 1611 11
imp 1371 1612
imp 1613 11
* 1 1
* 186 186
+ 1615 1616
* 1 186
* 186 1
+ 1618 1619
+ 1617 1620
+ 1621 29
+ 1619 1618
+ 1616 1615
+ 1623 1624
+ 1625 27
= 1622 1626
+ 1620 1623
+ 1628 1620
+ 1629 34
+ 1624 1617
+ 1631 1624
+ 1632 32
= 1630 1633
imp 1634 11
imp 1627 1635
imp 1636 11
* 27 1
* 29 186
+ 1638 1639
* 34 186
* 32 1
+ 1641 1642
+ 1640 1643
+ 1644 1
* 29 1
* 27 186
+ 1646 1647
* 32 186
* 34 1
+ 1649 1650
+ 1648 1651
+ 1652 1339
= 1645 1653
+ 1647 1646
+ 1642 1641
+ 1655 1656
+ 1657 1643
+ 1658 1
+ 1639 1638
+ 1650 1649
+ 1660 1661
+ 1662 1651
s 1339
s 1664
s 1665
+ 1663 1666
= 1659 1667
imp 1668 11
imp 1654 1669
imp 1670 11
imp 1671 11
imp 1637 1672
imp 1673 11
imp 1674 11
all 1675
imp 1676 11
imp 1677 11
all 1678
imp 1679 11
imp 1680 11
all 1681
imp 1682 11
imp 1683 11
all 1684
imp 1685 11
+ 1615 1615
* 1339 1
* 1 1339
+ 1688 1689
+ 1687 1690
+ 1691 29
* 1339 1339
+ 1615 1693
+ 1687 1694
+ 1695 27
= 1692 1696
+ 1615 1689
+ 1615 1688
+ 1698 1699
+ 1700 1690
+ 1701 34
+ 1688 1615
+ 1698 1703
+ 1704 1694
+ 1705 32
= 1702 1706
imp 1707 11
imp 1697 1708
imp 1709 11
+ 1638 1646
* 32 1339
+ 1650 1712
+ 1711 1713
s 1666
s 1715
s 1716
s 1717
s 1718
s 1719
s 1720
s 1721
s 1722
s 1723
s 1724
s 1725
s 1726
s 1727
s 1728
s 1729
s 1730
s 1731
s 1732
s 1733
s 1734
+ 1714 1735
+ 1646 1638
* 34 1339
+ 1642 1738
+ 1737 1739
+ 1740 1
= 1736 1741
* 29 1339
+ 1638 1743
+ 1642 1650
+ 1744 1745
+ 1746 1713
+ 1747 1
* 27 1339
+ 1646 1749
+ 1650 1642
+ 1750 1751
+ 1752 1739
+ 1753 1
= 1748 1754
imp 1755 11
imp 1742 1756
imp 1757 11
imp 1758 11
imp 1710 1759
imp 1760 11
imp 1761 11
all 1762
imp 1763 11
imp 1764 11
all 1765
imp 1766 11
imp 1767 11
all 1768
imp 1769 11
imp 1770 11
all 1771
imp 1772 11
imp 353 1570
imp 1592 1774
all 1775
all 1776
all 1777
all 1778
all 1779
all 1780
all 1781
all 1782
* 1717 29
+ 1511 1784
* 1717 32
+ 1786 1523
+ 1785 1787
+ 1788 18
* 1717 27
+ 1790 1520
* 1717 34
+ 1514 1792
+ 1791 1793
+ 1794 16
= 1789 1795
+ 1793 1785
+ 1797 1787
+ 1798 23
+ 1787 1791
+ 1800 1793
+ 1801 21
= 1799 1802
imp 1803 11
imp 1796 1804
imp 1805 11
imp 1806 11
all 1807
imp 1808 11
imp 1809 11
all 1810
imp 1811 11
imp 1812 11
all 1813
imp 1814 11
imp 1815 11
all 1816
imp 1817 11
+ 1511 1520
+ 1340 1523
+ 1819 1820
+ 1821 3
+ 1514 1342
+ 1819 1823
+ 1824 0
= 1822 1825
+ 1514 1523
* 1339 29
+ 1511 1828
+ 1827 1829
+ 1830 1820
+ 1831 8
* 1339 27
+ 1833 1520
+ 1827 1834
+ 1835 1823
+ 1836 6
= 1832 1837
imp 1838 11
imp 1826 1839
imp 1840 11
imp 1841 11
all 1842
imp 1843 11
imp 1844 11
all 1845
imp 1846 11
imp 1847 11
all 1848
imp 1849 11
imp 1850 11
all 1851
imp 1852 11
imp 1818 1853
imp 353 1854
imp 1570 1855
all 1856
all 1857
all 1858
all 1859
all 1860
all 1861
all 1862
all 1863
imp 1864 11
imp 1783 1865
imp 1866 11
imp 1867 11
imp 1773 1868
imp 1869 11
imp 1870 11
imp 1686 1871
imp 1872 11
imp 1614 1873
imp 1337 1874
imp 253 1875"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 5 1
= 25 5
bot
imp 86 87
all 88
imp 89 87
imp 85 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 87
all 97
imp 98 87
= 95 5
imp 100 87
all 101
imp 102 87
imp 90 103
imp 99 104
all 105
all 106
all 107
= 7 5
imp 109 87
all 110
imp 111 87
imp 112 87
all 113
s 17
+ 115 1
= 116 5
imp 117 87
all 118
imp 119 87
imp 85 87
imp 120 121
all 122
all 123
* 0 0
* 51 51
+ 125 126
* 0 51
* 51 0
+ 128 129
+ 127 130
+ 131 0
+ 129 128
+ 126 125
+ 133 134
+ 135 0
= 132 136
+ 130 133
+ 138 130
s 51
s 140
+ 139 141
+ 134 127
+ 143 134
+ 144 0
= 142 145
imp 146 87
imp 137 147
imp 148 87
+ 131 17
+ 135 94
= 150 151
+ 139 1
+ 144 5
= 153 154
imp 155 87
imp 152 156
imp 157 87
* 94 0
* 17 51
+ 159 160
* 1 51
* 5 0
+ 162 163
+ 161 164
+ 165 0
* 17 0
* 94 51
+ 167 168
* 5 51
* 1 0
+ 170 171
+ 169 172
+ 173 141
= 166 174
+ 168 167
+ 163 162
+ 176 177
+ 178 164
+ 179 0
+ 160 159
+ 171 170
+ 181 182
+ 183 172
s 141
s 185
s 186
+ 184 187
= 180 188
imp 189 87
imp 175 190
imp 191 87
imp 192 87
imp 158 193
imp 194 87
imp 195 87
all 196
imp 197 87
imp 198 87
all 199
imp 200 87
imp 201 87
all 202
imp 203 87
imp 204 87
all 205
imp 206 87
+ 125 125
* 141 0
* 0 141
+ 209 210
+ 208 211
s 187
s 213
s 214
+ 212 215
* 141 141
+ 125 217
+ 208 218
+ 219 0
= 216 220
+ 125 210
+ 125 209
+ 222 223
+ 224 211
+ 225 215
+ 209 125
+ 222 227
+ 228 218
+ 229 0
= 226 230
imp 231 87
imp 221 232
imp 233 87
+ 212 17
+ 219 94
= 235 236
+ 225 1
+ 229 5
= 238 239
imp 240 87
imp 237 241
imp 242 87
+ 159 167
* 5 141
+ 171 245
+ 244 246
s 215
s 248
s 249
s 250
s 251
s 252
s 253
s 254
s 255
s 256
s 257
s 258
s 259
s 260
s 261
s 262
s 263
s 264
+ 247 265
+ 167 159
* 1 141
+ 163 268
+ 267 269
+ 270 0
= 266 271
* 17 141
+ 159 273
+ 163 171
+ 274 275
+ 276 246
+ 277 0
* 94 141
+ 167 279
+ 171 163
+ 280 281
+ 282 269
+ 283 0
= 278 284
imp 285 87
imp 272 286
imp 287 87
imp 288 87
imp 243 289
imp 290 87
imp 291 87
all 292
imp 293 87
imp 294 87
all 295
imp 296 87
imp 297 87
all 298
imp 299 87
imp 300 87
all 301
imp 302 87
* 141 5
+ 17 304
* 141 1
+ 0 306
= 305 307
imp 308 87
all 309
imp 310 87
imp 311 87
all 312
imp 313 87
imp 314 87
+ 51 306
= 305 316
imp 317 87
all 318
imp 319 87
imp 320 87
all 321
imp 322 87
imp 323 87
+ 140 306
= 305 325
imp 326 87
all 327
imp 328 87
imp 329 87
all 330
imp 331 87
imp 324 332
imp 315 333
all 334
+ 94 304
+ 17 0
+ 337 306
= 336 338
imp 339 87
all 340
imp 341 87
imp 342 87
all 343
imp 344 87
imp 345 87
+ 17 51
+ 347 306
= 336 348
imp 349 87
all 350
imp 351 87
imp 352 87
all 353
imp 354 87
imp 355 87
+ 17 140
+ 357 306
= 336 358
imp 359 87
all 360
imp 361 87
imp 362 87
all 363
imp 364 87
imp 356 365
imp 346 366
all 367
all 368
v n11
v n9
+ 370 371
+ 372 304
v n10
v n8
+ 374 375
+ 376 94
+ 377 306
= 373 378
imp 379 87
all 380
imp 381 87
imp 382 87
all 383
imp 384 87
v n7
v n5
+ 386 387
+ 388 304
v n6
v n4
+ 390 391
+ 392 17
+ 393 306
= 389 394
imp 395 87
all 396
imp 397 87
imp 398 87
all 399
imp 400 87
* 370 386
* 374 390
+ 402 403
* 375 387
* 371 391
+ 405 406
+ 404 407
* 370 387
* 374 391
+ 409 410
* 371 386
* 375 390
+ 412 413
+ 411 414
+ 415 407
+ 408 416
+ 417 304
* 374 386
* 370 390
+ 419 420
* 371 387
* 375 391
+ 422 423
+ 421 424
* 374 387
* 370 391
+ 426 427
* 375 386
* 371 390
+ 429 430
+ 428 431
+ 432 424
+ 425 433
* 94 17
+ 434 435
+ 436 306
= 418 437
imp 438 87
all 439
imp 440 87
imp 441 87
all 442
imp 443 87
imp 401 444
imp 385 445
all 446
all 447
all 448
all 449
all 450
all 451
all 452
all 453
all 454
all 455
* 390 94
* 386 17
+ 457 458
+ 424 459
* 371 94
* 375 17
+ 461 462
* 386 387
* 390 391
+ 464 465
+ 463 466
+ 467 459
+ 460 468
+ 469 304
* 386 94
* 390 17
+ 471 472
+ 407 473
* 375 94
* 371 17
+ 475 476
* 390 387
* 386 391
+ 478 479
+ 477 480
+ 481 473
+ 474 482
+ 483 0
+ 484 306
= 470 485
imp 486 87
all 487
imp 488 87
imp 489 87
all 490
imp 491 87
+ 371 386
+ 493 304
+ 375 390
+ 495 0
+ 496 306
= 494 497
imp 498 87
all 499
imp 500 87
imp 501 87
all 502
imp 503 87
imp 504 87
+ 387 94
+ 506 304
+ 391 17
+ 508 0
+ 509 306
= 507 510
imp 511 87
all 512
imp 513 87
imp 514 87
all 515
imp 516 87
imp 505 517
imp 492 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
all 526
* 0 94
* 51 17
+ 528 529
* 0 5
+ 531 52
+ 530 532
+ 533 425
* 51 94
* 0 17
+ 535 536
* 51 5
+ 538 48
+ 537 539
+ 540 408
= 534 541
+ 532 537
+ 543 532
+ 544 433
+ 539 530
+ 546 539
+ 547 416
= 545 548
imp 549 87
imp 542 550
imp 551 87
imp 552 87
all 553
imp 554 87
imp 555 87
all 556
imp 557 87
imp 558 87
all 559
imp 560 87
imp 561 87
all 562
imp 563 87
+ 533 374
+ 540 370
= 565 566
+ 544 375
+ 547 371
= 568 569
imp 570 87
imp 567 571
imp 572 87
imp 573 87
all 574
imp 575 87
imp 576 87
all 577
imp 578 87
imp 579 87
all 580
imp 581 87
imp 582 87
all 583
imp 584 87
imp 585 87
+ 533 390
+ 540 386
= 587 588
+ 544 391
+ 547 387
= 590 591
imp 592 87
imp 589 593
imp 594 87
imp 595 87
all 596
imp 597 87
imp 598 87
all 599
imp 600 87
imp 601 87
all 602
imp 603 87
imp 604 87
all 605
imp 606 87
imp 586 607
imp 564 608
all 609
all 610
all 611
all 612
all 613
all 614
all 615
all 616
imp 617 87
imp 527 618
imp 619 87
imp 620 87
imp 456 621
imp 622 87
imp 623 87
imp 369 624
imp 625 87
imp 626 87
imp 335 627
imp 628 87
imp 629 617
+ 387 17
+ 391 94
= 631 632
= 95 18
+ 387 1
+ 391 5
= 635 636
imp 634 637
imp 633 638
all 639
all 640
all 641
all 642
all 643
all 644
+ 370 390
+ 374 386
= 646 647
+ 371 391
+ 375 387
= 649 650
imp 651 87
imp 648 652
imp 653 87
+ 386 17
+ 390 94
= 655 656
imp 637 87
imp 657 658
imp 659 87
+ 370 17
+ 374 94
= 661 662
+ 371 1
+ 375 5
= 664 665
imp 666 87
imp 663 667
imp 668 87
imp 660 669
imp 654 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
all 678
all 679
all 680
all 681
all 682
v n15
* 684 94
v n14
* 686 17
+ 685 687
v n12
* 689 5
v n13
* 691 1
+ 690 692
+ 688 693
+ 694 374
* 686 94
* 684 17
+ 696 697
* 691 5
* 689 1
+ 699 700
+ 698 701
+ 702 370
= 695 703
* 684 5
* 686 1
+ 705 706
* 691 94
* 689 17
+ 708 709
+ 707 710
+ 711 693
+ 712 375
* 686 5
* 684 1
+ 714 715
* 689 94
* 691 17
+ 717 718
+ 716 719
+ 720 701
+ 721 371
= 713 722
imp 723 87
imp 704 724
imp 725 87
imp 726 87
all 727
imp 728 87
imp 729 87
all 730
imp 731 87
imp 732 87
all 733
imp 734 87
imp 735 87
all 736
imp 737 87
+ 694 390
+ 702 386
= 739 740
+ 712 391
+ 721 387
= 742 743
imp 744 87
imp 741 745
imp 746 87
imp 747 87
all 748
imp 749 87
imp 750 87
all 751
imp 752 87
imp 753 87
all 754
imp 755 87
imp 756 87
all 757
imp 758 87
imp 660 759
imp 738 760
all 761
all 762
all 763
all 764
all 765
all 766
all 767
all 768
all 769
all 770
all 771
all 772
+ 5 17
+ 1 94
= 774 775
imp 634 776
all 777
all 778
all 779
all 780
+ 94 390
+ 17 386
= 782 783
+ 5 391
+ 1 387
= 785 786
imp 787 87
imp 784 788
imp 789 87
imp 660 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
* 370 370
* 374 374
+ 800 801
* 375 371
* 371 375
+ 803 804
+ 802 805
+ 806 17
* 374 370
* 370 374
+ 808 809
* 371 371
* 375 375
+ 811 812
+ 810 813
+ 814 94
= 807 815
* 370 371
* 374 375
+ 817 818
* 371 370
* 375 374
+ 820 821
+ 819 822
+ 823 805
+ 824 1
* 374 371
* 370 375
+ 826 827
* 375 370
* 371 374
+ 829 830
+ 828 831
+ 832 813
+ 833 5
= 825 834
imp 835 87
imp 816 836
imp 837 87
* 94 370
* 17 374
+ 839 840
* 1 371
* 5 375
+ 842 843
+ 841 844
+ 845 390
* 17 370
* 94 374
+ 847 848
* 5 371
* 1 375
+ 850 851
+ 849 852
+ 853 386
= 846 854
* 94 371
* 17 375
+ 856 857
* 5 370
* 1 374
+ 859 860
+ 858 861
+ 862 844
+ 863 391
* 17 371
* 94 375
+ 865 866
* 1 370
* 5 374
+ 868 869
+ 867 870
+ 871 852
+ 872 387
= 864 873
imp 874 87
imp 855 875
imp 876 87
imp 877 87
imp 838 878
imp 879 87
imp 880 87
all 881
imp 882 87
imp 883 87
all 884
imp 885 87
imp 886 87
all 887
imp 888 87
imp 889 87
all 890
imp 891 87
imp 892 585
imp 607 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
imp 629 902
= 435 0
= 56 0
imp 905 87
imp 904 906
imp 907 87
imp 892 87
imp 908 909
imp 910 87
imp 911 87
all 912
imp 913 87
imp 914 87
all 915
imp 916 87
imp 917 87
all 918
imp 919 87
imp 920 87
all 921
imp 922 87
all 923
all 924
all 925
all 926
* 684 684
* 686 686
+ 928 929
* 689 691
* 691 689
+ 931 932
+ 930 933
+ 934 17
* 686 684
* 684 686
+ 936 937
* 691 691
* 689 689
+ 939 940
+ 938 941
+ 942 94
= 935 943
* 684 691
* 686 689
+ 945 946
* 691 684
* 689 686
+ 948 949
+ 947 950
+ 951 933
+ 952 1
* 686 691
* 684 689
+ 954 955
* 689 684
* 691 686
+ 957 958
+ 956 959
+ 960 941
+ 961 5
= 953 962
imp 963 87
imp 944 964
imp 965 87
* 94 684
* 17 686
+ 967 968
* 1 691
* 5 689
+ 970 971
+ 969 972
+ 973 374
* 17 684
* 94 686
+ 975 976
* 5 691
* 1 689
+ 978 979
+ 977 980
+ 981 370
= 974 982
* 94 691
* 17 689
+ 984 985
* 5 684
* 1 686
+ 987 988
+ 986 989
+ 990 972
+ 991 375
* 17 691
* 94 689
+ 993 994
* 1 684
* 5 686
+ 996 997
+ 995 998
+ 999 980
+ 1000 371
= 992 1001
imp 1002 87
imp 983 1003
imp 1004 87
imp 1005 87
imp 966 1006
imp 1007 87
imp 1008 87
all 1009
imp 1010 87
imp 1011 87
all 1012
imp 1013 87
imp 1014 87
all 1015
imp 1016 87
imp 1017 87
all 1018
imp 1019 87
+ 973 390
+ 981 386
= 1021 1022
+ 991 391
+ 1000 387
= 1024 1025
imp 1026 87
imp 1023 1027
imp 1028 87
imp 1029 87
imp 966 1030
imp 1031 87
imp 1032 87
all 1033
imp 1034 87
imp 1035 87
all 1036
imp 1037 87
imp 1038 87
all 1039
imp 1040 87
imp 1041 87
all 1042
imp 1043 87
imp 1044 660
imp 1020 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
imp 654 892
imp 1044 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
v n23
v n19
* 1073 1074
v n22
v n18
* 1076 1077
+ 1075 1078
v n20
v n17
* 1080 1081
v n21
v n16
* 1083 1084
+ 1082 1085
+ 1079 1086
+ 1087 686
* 1076 1074
* 1073 1077
+ 1089 1090
* 1083 1081
* 1080 1084
+ 1092 1093
+ 1091 1094
+ 1095 684
= 1088 1096
* 1073 1081
* 1076 1084
+ 1098 1099
* 1083 1074
* 1080 1077
+ 1101 1102
+ 1100 1103
+ 1104 1086
+ 1105 689
* 1076 1081
* 1073 1084
+ 1107 1108
* 1080 1074
* 1083 1077
+ 1110 1111
+ 1109 1112
+ 1113 1094
+ 1114 691
= 1106 1115
imp 1116 87
imp 1097 1117
imp 1118 87
v n27
* 1120 1120
v n26
* 1122 1122
+ 1121 1123
v n24
v n25
* 1125 1126
* 1126 1125
+ 1127 1128
+ 1124 1129
+ 1130 17
* 1122 1120
* 1120 1122
+ 1132 1133
* 1126 1126
* 1125 1125
+ 1135 1136
+ 1134 1137
+ 1138 94
= 1131 1139
* 1120 1126
* 1122 1125
+ 1141 1142
* 1126 1120
* 1125 1122
+ 1144 1145
+ 1143 1146
+ 1147 1129
+ 1148 1
* 1122 1126
* 1120 1125
+ 1150 1151
* 1125 1120
* 1126 1122
+ 1153 1154
+ 1152 1155
+ 1156 1137
+ 1157 5
= 1149 1158
imp 1159 87
imp 1140 1160
imp 1161 87
* 94 1120
* 17 1122
+ 1163 1164
* 1 1126
* 5 1125
+ 1166 1167
+ 1165 1168
+ 1169 686
* 17 1120
* 94 1122
+ 1171 1172
* 5 1126
* 1 1125
+ 1174 1175
+ 1173 1176
+ 1177 684
= 1170 1178
* 94 1126
* 17 1125
+ 1180 1181
* 5 1120
* 1 1122
+ 1183 1184
+ 1182 1185
+ 1186 1168
+ 1187 689
* 17 1126
* 94 1125
+ 1189 1190
* 1 1120
* 5 1122
+ 1192 1193
+ 1191 1194
+ 1195 1176
+ 1196 691
= 1188 1197
imp 1198 87
imp 1179 1199
imp 1200 87
imp 1201 87
imp 1162 1202
imp 1203 87
imp 1204 87
all 1205
imp 1206 87
imp 1207 87
all 1208
imp 1209 87
imp 1210 87
all 1211
imp 1212 87
imp 1213 87
all 1214
imp 1215 87
* 1073 1073
* 1076 1076
+ 1217 1218
* 1080 1083
* 1083 1080
+ 1220 1221
+ 1219 1222
+ 1223 17
* 1076 1073
* 1073 1076
+ 1225 1226
* 1083 1083
* 1080 1080
+ 1228 1229
+ 1227 1230
+ 1231 94
= 1224 1232
* 1073 1083
* 1076 1080
+ 1234 1235
* 1083 1073
* 1080 1076
+ 1237 1238
+ 1236 1239
+ 1240 1222
+ 1241 1
* 1076 1083
* 1073 1080
+ 1243 1244
* 1080 1073
* 1083 1076
+ 1246 1247
+ 1245 1248
+ 1249 1230
+ 1250 5
= 1242 1251
imp 1252 87
imp 1233 1253
imp 1254 87
* 94 1073
* 17 1076
+ 1256 1257
* 1 1083
* 5 1080
+ 1259 1260
+ 1258 1261
+ 1262 374
* 17 1073
* 94 1076
+ 1264 1265
* 5 1083
* 1 1080
+ 1267 1268
+ 1266 1269
+ 1270 370
= 1263 1271
* 94 1083
* 17 1080
+ 1273 1274
* 5 1073
* 1 1076
+ 1276 1277
+ 1275 1278
+ 1279 1261
+ 1280 375
* 17 1083
* 94 1080
+ 1282 1283
* 1 1073
* 5 1076
+ 1285 1286
+ 1284 1287
+ 1288 1269
+ 1289 371
= 1281 1290
imp 1291 87
imp 1272 1292
imp 1293 87
imp 1294 87
imp 1255 1295
imp 1296 87
imp 1297 87
all 1298
imp 1299 87
imp 1300 87
all 1301
imp 1302 87
imp 1303 87
all 1304
imp 1305 87
imp 1306 87
all 1307
imp 1308 87
+ 408 17
+ 425 94
= 1310 1311
+ 416 1
+ 433 5
= 1313 1314
imp 1315 87
imp 1312 1316
imp 1317 87
* 1074 1074
* 1077 1077
+ 1319 1320
* 1084 1081
* 1081 1084
+ 1322 1323
+ 1321 1324
+ 1325 17
* 1077 1074
* 1074 1077
+ 1327 1328
* 1081 1081
* 1084 1084
+ 1330 1331
+ 1329 1332
+ 1333 94
= 1326 1334
* 1074 1081
* 1077 1084
+ 1336 1337
* 1081 1074
* 1084 1077
+ 1339 1340
+ 1338 1341
+ 1342 1324
+ 1343 1
* 1077 1081
* 1074 1084
+ 1345 1346
* 1084 1074
* 1081 1077
+ 1348 1349
+ 1347 1350
+ 1351 1332
+ 1352 5
= 1344 1353
imp 1354 87
imp 1335 1355
imp 1356 87
* 94 1074
* 17 1077
+ 1358 1359
* 1 1081
* 5 1084
+ 1361 1362
+ 1360 1363
+ 1364 390
* 17 1074
* 94 1077
+ 1366 1367
* 5 1081
* 1 1084
+ 1369 1370
+ 1368 1371
+ 1372 386
= 1365 1373
* 94 1081
* 17 1084
+ 1375 1376
* 5 1074
* 1 1077
+ 1378 1379
+ 1377 1380
+ 1381 1363
+ 1382 391
* 17 1081
* 94 1084
+ 1384 1385
* 1 1074
* 5 1077
+ 1387 1388
+ 1386 1389
+ 1390 1371
+ 1391 387
= 1383 1392
imp 1393 87
imp 1374 1394
imp 1395 87
imp 1396 87
imp 1357 1397
imp 1398 87
imp 1399 87
all 1400
imp 1401 87
imp 1402 87
all 1403
imp 1404 87
imp 1405 87
all 1406
imp 1407 87
imp 1408 87
all 1409
imp 1410 87
imp 1318 1411
imp 1309 1412
imp 1216 1413
imp 1119 1414
all 1415
all 1416
all 1417
all 1418
all 1419
all 1420
all 1421
all 1422
all 1423
all 1424
all 1425
all 1426
all 1427
all 1428
all 1429
all 1430
all 1431
all 1432
all 1433
all 1434
all 1435
all 1436
all 1437
all 1438
imp 1411 1318
imp 1309 1440
imp 1216 1441
imp 1119 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
all 1454
all 1455
all 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
all 1465
all 1466
+ 1120 0
+ 1122 0
= 1468 1469
+ 1126 0
+ 1125 0
= 1471 1472
imp 1473 87
imp 1470 1474
imp 1475 87
imp 1476 87
* 1120 1073
* 1122 1076
+ 1478 1479
* 1125 1083
* 1126 1080
+ 1481 1482
+ 1480 1483
v n38
+ 1484 1485
* 1122 1073
* 1120 1076
+ 1487 1488
* 1126 1083
* 1125 1080
+ 1490 1491
+ 1489 1492
v n39
+ 1493 1494
= 1486 1495
* 1120 1083
* 1122 1080
+ 1497 1498
* 1126 1073
* 1125 1076
+ 1500 1501
+ 1499 1502
+ 1503 1483
v n36
+ 1504 1505
* 1122 1083
* 1120 1080
+ 1507 1508
* 1125 1073
* 1126 1076
+ 1510 1511
+ 1509 1512
+ 1513 1492
v n37
+ 1514 1515
= 1506 1516
imp 1517 87
imp 1496 1518
imp 1519 87
* 1120 1074
* 1122 1077
+ 1521 1522
* 1125 1081
* 1126 1084
+ 1524 1525
+ 1523 1526
v n30
+ 1527 1528
* 1122 1074
* 1120 1077
+ 1530 1531
* 1126 1081
* 1125 1084
+ 1533 1534
+ 1532 1535
v n31
+ 1536 1537
= 1529 1538
* 1120 1081
* 1122 1084
+ 1540 1541
* 1126 1074
* 1125 1077
+ 1543 1544
+ 1542 1545
+ 1546 1526
v n28
+ 1547 1548
* 1122 1081
* 1120 1084
+ 1550 1551
* 1125 1074
* 1126 1077
+ 1553 1554
+ 1552 1555
+ 1556 1535
v n29
+ 1557 1558
= 1549 1559
imp 1560 87
imp 1539 1561
imp 1562 87
+ 1130 686
+ 1138 684
= 1564 1565
+ 1148 689
+ 1157 691
= 1567 1568
imp 1569 87
imp 1566 1570
imp 1571 87
* 684 1120
* 686 1122
+ 1573 1574
* 689 1126
* 691 1125
+ 1576 1577
+ 1575 1578
+ 1579 374
* 686 1120
* 684 1122
+ 1581 1582
* 691 1126
* 689 1125
+ 1584 1585
+ 1583 1586
+ 1587 370
= 1580 1588
* 684 1126
* 686 1125
+ 1590 1591
* 691 1120
* 689 1122
+ 1593 1594
+ 1592 1595
+ 1596 1578
+ 1597 375
* 686 1126
* 684 1125
+ 1599 1600
* 689 1120
* 691 1122
+ 1602 1603
+ 1601 1604
+ 1605 1586
+ 1606 371
= 1598 1607
imp 1608 87
imp 1589 1609
imp 1610 87
v n35
* 1612 1612
v n34
* 1614 1614
+ 1613 1615
v n32
v n33
* 1617 1618
* 1618 1617
+ 1619 1620
+ 1616 1621
+ 1622 17
* 1614 1612
* 1612 1614
+ 1624 1625
* 1618 1618
* 1617 1617
+ 1627 1628
+ 1626 1629
+ 1630 94
= 1623 1631
* 1612 1618
* 1614 1617
+ 1633 1634
* 1618 1612
* 1617 1614
+ 1636 1637
+ 1635 1638
+ 1639 1621
+ 1640 1
* 1614 1618
* 1612 1617
+ 1642 1643
* 1617 1612
* 1618 1614
+ 1645 1646
+ 1644 1647
+ 1648 1629
+ 1649 5
= 1641 1650
imp 1651 87
imp 1632 1652
imp 1653 87
* 94 1612
* 17 1614
+ 1655 1656
* 1 1618
* 5 1617
+ 1658 1659
+ 1657 1660
+ 1661 390
* 17 1612
* 94 1614
+ 1663 1664
* 5 1618
* 1 1617
+ 1666 1667
+ 1665 1668
+ 1669 386
= 1662 1670
* 94 1618
* 17 1617
+ 1672 1673
* 5 1612
* 1 1614
+ 1675 1676
+ 1674 1677
+ 1678 1660
+ 1679 391
* 17 1618
* 94 1617
+ 1681 1682
* 1 1612
* 5 1614
+ 1684 1685
+ 1683 1686
+ 1687 1668
+ 1688 387
= 1680 1689
imp 1690 87
imp 1671 1691
imp 1692 87
imp 1693 87
imp 1654 1694
imp 1695 87
imp 1696 87
all 1697
imp 1698 87
imp 1699 87
all 1700
imp 1701 87
imp 1702 87
all 1703
imp 1704 87
imp 1705 87
all 1706
imp 1707 87
* 1494 1612
* 1485 1614
+ 1709 1710
* 1505 1618
* 1515 1617
+ 1712 1713
+ 1711 1714
+ 1715 17
* 1485 1612
* 1494 1614
+ 1717 1718
* 1515 1618
* 1505 1617
+ 1720 1721
+ 1719 1722
+ 1723 94
= 1716 1724
* 1494 1618
* 1485 1617
+ 1726 1727
* 1515 1612
* 1505 1614
+ 1729 1730
+ 1728 1731
+ 1732 1714
+ 1733 1
* 1485 1618
* 1494 1617
+ 1735 1736
* 1505 1612
* 1515 1614
+ 1738 1739
+ 1737 1740
+ 1741 1722
+ 1742 5
= 1734 1743
imp 1744 87
imp 1725 1745
imp 1746 87
* 684 386
* 686 390
+ 1748 1749
* 689 387
* 691 391
+ 1751 1752
+ 1750 1753
* 1076 1612
* 1073 1614
+ 1755 1756
* 1083 1618
* 1080 1617
+ 1758 1759
+ 1757 1760
+ 1754 1761
* 686 386
* 684 390
+ 1763 1764
* 691 387
* 689 391
+ 1766 1767
+ 1765 1768
* 1073 1612
* 1076 1614
+ 1770 1771
* 1080 1618
* 1083 1617
+ 1773 1774
+ 1772 1775
+ 1769 1776
= 1762 1777
* 684 387
* 686 391
+ 1779 1780
* 691 386
* 689 390
+ 1782 1783
+ 1781 1784
+ 1785 1753
* 1076 1618
* 1073 1617
+ 1787 1788
* 1080 1612
* 1083 1614
+ 1790 1791
+ 1789 1792
+ 1793 1760
+ 1786 1794
* 686 387
* 684 391
+ 1796 1797
* 689 386
* 691 390
+ 1799 1800
+ 1798 1801
+ 1802 1768
* 1073 1618
* 1076 1617
+ 1804 1805
* 1083 1612
* 1080 1614
+ 1807 1808
+ 1806 1809
+ 1810 1775
+ 1803 1811
= 1795 1812
imp 1813 87
imp 1778 1814
imp 1815 87
imp 1747 1816
imp 1708 1817
imp 1309 1818
imp 1611 1819
imp 1572 1820
imp 1563 1821
imp 1520 1822
imp 1477 1823
all 1824
all 1825
all 1826
all 1827
all 1828
all 1829
all 1830
all 1831
all 1832
all 1833
all 1834
all 1835
all 1836
all 1837
all 1838
all 1839
all 1840
all 1841
all 1842
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
all 1850
all 1851
all 1852
all 1853
all 1854
all 1855
all 1856
all 1857
all 1858
all 1859
all 1860
all 1861
all 1862
all 1863
imp 1864 87
imp 1467 1865
imp 1866 87
imp 1867 87
imp 1439 1868
imp 1869 87
imp 1870 87
imp 1072 1871
imp 1872 87
imp 1873 87
imp 1058 1874
imp 1875 87
imp 1876 87
imp 927 1877
imp 1878 87
imp 1879 927
+ 370 0
+ 374 0
= 1881 1882
+ 371 0
+ 375 0
= 1884 1885
imp 1886 87
imp 1883 1887
imp 1888 87
imp 1889 87
* 374 94
* 370 17
+ 1891 1892
* 371 5
* 375 1
+ 1894 1895
+ 1893 1896
+ 408 1897
* 370 94
* 374 17
+ 1899 1900
* 375 5
* 371 1
+ 1902 1903
+ 1901 1904
+ 425 1905
= 1898 1906
* 374 5
* 370 1
+ 1908 1909
+ 1910 477
+ 1911 1896
+ 416 1912
* 370 5
* 374 1
+ 1914 1915
+ 1916 463
+ 1917 1904
+ 433 1918
= 1913 1919
imp 1920 87
imp 1907 1921
imp 1922 87
imp 1923 660
imp 1890 1924
all 1925
all 1926
all 1927
all 1928
all 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
all 1936
+ 386 0
+ 390 0
= 1938 1939
+ 387 0
+ 391 0
= 1941 1942
imp 1943 87
imp 1940 1944
imp 1945 87
imp 1946 87
+ 94 0
= 1948 337
+ 5 0
+ 1 0
= 1950 1951
imp 1952 87
imp 1949 1953
imp 1954 87
imp 1955 87
* 391 5
* 387 1
+ 1957 1958
+ 473 1959
+ 1960 0
* 387 5
* 391 1
+ 1962 1963
+ 459 1964
+ 1965 0
= 1961 1966
* 386 5
* 390 1
+ 1968 1969
* 387 94
* 391 17
+ 1971 1972
+ 1970 1973
+ 1974 1959
+ 1975 0
* 390 5
* 386 1
+ 1977 1978
* 391 94
* 387 17
+ 1980 1981
+ 1979 1982
+ 1983 1964
+ 1984 0
= 1976 1985
imp 1986 87
imp 1967 1987
imp 1988 87
imp 1989 87
imp 1956 1990
imp 1947 1991
all 1992
all 1993
all 1994
all 1995
all 1996
all 1997
all 1998
all 1999
+ 1965 51
= 1961 2001
imp 2002 1987
imp 2003 87
imp 2004 87
all 2005
imp 2006 87
imp 2007 87
all 2008
imp 2009 87
imp 2010 87
all 2011
imp 2012 87
imp 2013 87
all 2014
imp 2015 87
imp 2016 1956
all 2017
all 2018
all 2019
all 2020
= 1948 347
imp 2022 1953
imp 2023 87
imp 2024 87
+ 94 51
= 2026 337
imp 2027 1953
imp 2028 87
imp 2029 87
+ 1 51
= 1950 2031
imp 2032 87
imp 1949 2033
imp 2034 87
imp 2035 87
+ 5 51
= 2037 1951
imp 2038 87
imp 1949 2039
imp 2040 87
imp 2041 87
imp 2022 2033
imp 2043 87
imp 2044 87
imp 2027 2039
imp 2046 87
imp 2045 2047
imp 2042 2048
imp 2036 2049
imp 2030 2050
imp 2025 2051
imp 2016 2052
all 2053
all 2054
all 2055
all 2056
imp 2057 87
imp 2021 2058
imp 2059 87
imp 2060 87
imp 2000 2061
imp 2062 87
imp 2063 87
imp 1937 2064
imp 2065 87
imp 2066 1937
+ 141 0
+ 0 0
= 2068 2069
+ 187 0
= 2071 2069
imp 2072 87
imp 2070 2073
imp 2074 87
imp 2075 87
imp 1879 1467
+ 386 391
+ 390 387
= 2078 2079
+ 386 94
+ 391 1
+ 2081 2082
+ 390 17
+ 387 5
+ 2084 2085
= 2083 2086
imp 634 2087
imp 2080 2088
all 2089
all 2090
all 2091
all 2092
all 2093
all 2094
all 2095
all 2096
* 94 1
+ 66 2098
+ 1964 2099
* 94 5
+ 2101 67
+ 1959 2102
= 2100 2103
imp 633 2104
all 2105
all 2106
all 2107
all 2108
all 2109
all 2110
= 1960 1965
imp 634 2112
imp 2080 2113
all 2114
all 2115
all 2116
all 2117
all 2118
all 2119
all 2120
all 2121
= 18 95
imp 634 2123
all 2124
all 2125
all 2126
all 2127
+ 684 374
+ 686 370
= 2129 2130
+ 691 375
+ 689 371
= 2132 2133
imp 2134 87
imp 2131 2135
imp 2136 87
+ 1754 1897
+ 1769 1905
= 2138 2139
+ 1786 1912
+ 1803 1918
= 2141 2142
imp 2143 87
imp 2140 2144
imp 2145 87
imp 660 2146
imp 2137 2147
all 2148
all 2149
all 2150
all 2151
all 2152
all 2153
all 2154
all 2155
all 2156
all 2157
all 2158
all 2159
all 2160
all 2161
all 2162
all 2163
+ 209 128
* 187 0
+ 128 2166
+ 2165 2167
+ 2168 215
* 141 51
+ 125 2170
* 187 51
+ 2172 125
+ 2171 2173
+ 2174 0
= 2169 2175
+ 2170 125
+ 2166 128
+ 2177 2178
+ 2179 2167
+ 2180 215
+ 128 209
+ 125 2172
+ 2182 2183
+ 2184 2173
+ 2185 0
= 2181 2186
imp 2187 87
imp 2176 2188
imp 2189 87
+ 94 17
+ 17 94
= 2191 2192
imp 14 87
imp 2193 2194
imp 2195 87
all 2196
all 2197
all 2198
all 2199
* 631 5
* 632 1
+ 2201 2202
+ 2203 2103
* 632 5
* 631 1
+ 2205 2206
+ 2207 2100
= 2204 2208
all 2209
all 2210
all 2211
all 2212
all 2213
all 2214
+ 388 17
* 2216 5
+ 392 94
* 2218 1
+ 2217 2219
+ 1979 1959
+ 2221 2102
+ 2220 2222
* 2218 5
* 2216 1
+ 2224 2225
+ 1970 1964
+ 2227 2099
+ 2226 2228
= 2223 2229
all 2230
all 2231
all 2232
all 2233
all 2234
all 2235
all 2236
all 2237
+ 691 374
+ 493 391
+ 2239 2240
+ 25 370
+ 2241 2242
+ 689 375
+ 2244 390
+ 506 5
+ 2245 2246
+ 2243 2247
+ 689 370
+ 495 387
+ 2249 2250
+ 94 5
+ 2252 374
+ 2251 2253
+ 691 371
+ 2255 386
+ 508 1
+ 2256 2257
+ 2254 2258
= 2248 2259
all 2260
all 2261
all 2262
all 2263
all 2264
all 2265
all 2266
all 2267
all 2268
all 2269
all 2270
all 2271
all 2272
all 2273
+ 691 370
+ 2275 17
+ 371 390
+ 2276 2277
+ 1 391
+ 2279 386
+ 2278 2280
+ 689 374
+ 2282 375
+ 2283 2246
+ 2281 2284
+ 2282 94
+ 375 386
+ 2286 2287
+ 5 387
+ 2289 390
+ 2288 2290
+ 2275 371
+ 2292 2257
+ 2291 2293
= 2285 2294
all 2295
all 2296
all 2297
all 2298
all 2299
all 2300
all 2301
all 2302
all 2303
all 2304
all 2305
all 2306
all 2307
all 2308
+ 506 1
* 386 2310
+ 508 5
* 390 2312
+ 2311 2313
+ 480 459
+ 2315 1970
+ 2314 2316
* 390 2310
* 386 2312
+ 2318 2319
+ 466 473
+ 2321 1979
+ 2320 2322
= 2317 2323
all 2324
all 2325
all 2326
all 2327
all 2328
all 2329
all 2330
all 2331
* 1973 5
* 1982 1
+ 2333 2334
* 391 2102
* 387 2099
+ 2336 2337
+ 2335 2338
* 1982 5
* 1973 1
+ 2340 2341
* 387 2102
* 391 2099
+ 2343 2344
+ 2342 2345
= 2339 2346
all 2347
all 2348
all 2349
all 2350
all 2351
all 2352
* 387 95
* 391 18
+ 2354 2355
+ 1982 1964
+ 2356 2357
* 391 95
* 387 18
+ 2359 2360
+ 1973 1959
+ 2361 2362
= 2358 2363
all 2364
all 2365
all 2366
all 2367
all 2368
all 2369
* 408 94
* 425 17
+ 2371 2372
* 433 5
* 416 1
+ 2374 2375
+ 2373 2376
* 374 1960
* 370 1965
+ 2378 2379
* 371 1975
* 375 1984
+ 2381 2382
+ 2380 2383
+ 2377 2384
* 425 94
* 408 17
+ 2386 2387
* 416 5
* 433 1
+ 2389 2390
+ 2388 2391
* 370 1960
* 374 1965
+ 2393 2394
* 375 1975
* 371 1984
+ 2396 2397
+ 2395 2398
+ 2392 2399
= 2385 2400
* 408 5
* 425 1
+ 2402 2403
* 416 94
* 433 17
+ 2405 2406
+ 2404 2407
+ 2408 2376
* 374 1975
* 370 1984
+ 2410 2411
* 375 1960
* 371 1965
+ 2413 2414
+ 2412 2415
+ 2416 2383
+ 2409 2417
* 425 5
* 408 1
+ 2419 2420
* 433 94
* 416 17
+ 2422 2423
+ 2421 2424
+ 2425 2391
* 370 1975
* 374 1984
+ 2427 2428
* 371 1960
* 375 1965
+ 2430 2431
+ 2429 2432
+ 2433 2398
+ 2426 2434
= 2418 2435
imp 2436 87
imp 2401 2437
imp 2438 87
all 2439
all 2440
all 2441
all 2442
all 2443
all 2444
all 2445
all 2446
all 2447
all 2448
all 2449
all 2450
* 215 17
+ 528 2452
* 215 5
+ 2454 48
+ 2453 2455
+ 2456 390
* 215 94
+ 2458 536
* 215 1
+ 531 2460
+ 2459 2461
+ 2462 386
= 2457 2463
+ 2461 2453
+ 2465 2455
+ 2466 391
+ 2455 2459
+ 2468 2461
+ 2469 387
= 2467 2470
imp 2471 87
imp 2464 2472
imp 2473 87
imp 2474 87
all 2475
imp 2476 87
imp 2477 87
all 2478
imp 2479 87
imp 2480 87
all 2481
imp 2482 87
imp 2483 87
all 2484
imp 2485 87
+ 528 536
+ 304 48
+ 2487 2488
+ 2489 374
+ 531 306
+ 2487 2491
+ 2492 370
= 2490 2493
+ 531 48
* 141 17
+ 528 2496
+ 2495 2497
+ 2498 2488
+ 2499 375
* 141 94
+ 2501 536
+ 2495 2502
+ 2503 2491
+ 2504 371
= 2500 2505
imp 2506 87
imp 2494 2507
imp 2508 87
imp 2509 87
all 2510
imp 2511 87
imp 2512 87
all 2513
imp 2514 87
imp 2515 87
all 2516
imp 2517 87
imp 2518 87
all 2519
imp 2520 87
imp 2486 2521
imp 892 2522
imp 585 2523
all 2524
all 2525
all 2526
all 2527
all 2528
all 2529
all 2530
all 2531
imp 629 2532
imp 1879 2533
imp 2066 2534
imp 2532 87
imp 902 2536
imp 2537 87
imp 2538 87
imp 303 2539
imp 2540 87
hyp
mp 207 2542 2542
mp 303 2542 2542
mp 629 2542 2542
mp 902 2542 2545
mp 2066 2542 2542
mp 1879 2547 2542
mp 629 2548 2542
mp 2532 2546 2549
intro 2550
mp 2538 2544 2551
intro 2552
mp 2541 2543 2553
intro 2554
intro 2555
intro 2556
intro 2557
intro 2558
+ 2489 370
+ 2492 689
= 2560 2561
+ 2499 371
+ 2504 374
= 2563 2564
imp 2565 87
imp 2562 2566
imp 2567 87
imp 2568 87
all 2569
imp 2570 87
imp 2571 87
all 2572
imp 2573 87
imp 2574 87
all 2575
imp 2576 87
imp 2577 87
all 2578
imp 2579 87
+ 2489 689
+ 2492 691
= 2581 2582
+ 2499 374
+ 2504 370
= 2584 2585
imp 2586 87
imp 2583 2587
imp 2588 87
imp 2589 87
all 2590
imp 2591 87
imp 2592 87
all 2593
imp 2594 87
imp 2595 87
all 2596
imp 2597 87
imp 2598 87
all 2599
imp 2600 87
+ 2489 691
+ 2492 686
= 2602 2603
+ 2499 370
+ 2504 689
= 2605 2606
imp 2607 87
imp 2604 2608
imp 2609 87
imp 2610 87
all 2611
imp 2612 87
imp 2613 87
all 2614
imp 2615 87
imp 2616 87
all 2617
imp 2618 87
imp 2619 87
all 2620
imp 2621 87
+ 2489 686
+ 2492 684
= 2623 2624
+ 2499 689
+ 2504 691
= 2626 2627
imp 2628 87
imp 2625 2629
imp 2630 87
imp 2631 87
all 2632
imp 2633 87
imp 2634 87
all 2635
imp 2636 87
imp 2637 87
all 2638
imp 2639 87
imp 2640 87
all 2641
imp 2642 87
+ 2456 374
+ 2462 370
= 2644 2645
+ 2466 375
+ 2469 371
= 2647 2648
imp 2649 87
imp 2646 2650
imp 2651 87
imp 2652 87
all 2653
imp 2654 87
imp 2655 87
all 2656
imp 2657 87
imp 2658 87
all 2659
imp 2660 87
imp 2661 87
all 2662
+ 2489 684
+ 2492 1084
= 2664 2665
+ 2499 691
+ 2504 686
= 2667 2668
imp 2669 87
imp 2666 2670
imp 2671 87
imp 2672 87
all 2673
imp 2674 87
imp 2675 87
all 2676
imp 2677 87
imp 2678 87
all 2679
imp 2680 87
imp 2681 87
all 2682
imp 2683 87
+ 2489 1084
+ 2492 1081
= 2685 2686
+ 2499 686
+ 2504 684
= 2688 2689
imp 2690 87
imp 2687 2691
imp 2692 87
imp 2693 87
all 2694
imp 2695 87
imp 2696 87
all 2697
imp 2698 87
imp 2699 87
all 2700
imp 2701 87
imp 2702 87
all 2703
imp 2704 87
+ 2489 1081
+ 2492 1077
= 2706 2707
+ 2499 684
+ 2504 1084
= 2709 2710
imp 2711 87
imp 2708 2712
imp 2713 87
imp 2714 87
all 2715
imp 2716 87
imp 2717 87
all 2718
imp 2719 87
imp 2720 87
all 2721
imp 2722 87
imp 2723 87
all 2724
imp 2725 87
+ 2489 1077
+ 2492 1074
= 2727 2728
+ 2499 1084
+ 2504 1081
= 2730 2731
imp 2732 87
imp 2729 2733
imp 2734 87
imp 2735 87
all 2736
imp 2737 87
imp 2738 87
all 2739
imp 2740 87
imp 2741 87
all 2742
imp 2743 87
imp 2744 87
all 2745
imp 2746 87
imp 1044 87
imp 908 2748
imp 2749 87
imp 2750 87
all 2751
imp 2752 87
imp 2753 87
all 2754
imp 2755 87
imp 2756 87
all 2757
imp 2758 87
imp 2759 87
all 2760
+ 1331 928
* 375 686
* 686 375
+ 2763 2764
+ 2762 2765
+ 2766 17
* 684 1084
* 1084 684
+ 2768 2769
+ 929 812
+ 2770 2771
+ 2772 94
= 2767 2773
* 1084 686
* 684 375
+ 2775 2776
* 686 1084
* 375 684
+ 2778 2779
+ 2777 2780
+ 2781 2765
+ 2782 1
* 1084 375
+ 937 2784
* 375 1084
+ 2786 936
+ 2785 2787
+ 2788 2771
+ 2789 5
= 2783 2790
imp 2791 87
imp 2774 2792
imp 2793 87
+ 1385 975
+ 988 843
+ 2795 2796
+ 2797 390
+ 1376 967
+ 997 851
+ 2799 2800
+ 2801 386
= 2798 2802
+ 976 857
+ 1362 996
+ 2804 2805
+ 2806 2796
+ 2807 391
+ 968 866
+ 1370 987
+ 2809 2810
+ 2811 2800
+ 2812 387
= 2808 2813
imp 2814 87
imp 2803 2815
imp 2816 87
imp 2817 87
imp 2794 2818
imp 2819 87
imp 2820 87
all 2821
imp 2822 87
imp 2823 87
all 2824
imp 2825 87
imp 2826 87
all 2827
imp 2828 87
imp 2829 87
all 2830
imp 2831 87
imp 2832 87
imp 908 2833
imp 2834 87
imp 2835 87
all 2836
imp 2837 87
imp 2838 87
all 2839
imp 2840 87
imp 2841 87
all 2842
imp 2843 87
imp 2844 87
all 2845
imp 2846 87
+ 1332 805
+ 2848 17
+ 1324 813
+ 2850 94
= 2849 2851
* 1081 371
+ 2853 2784
* 371 1081
+ 2855 2786
+ 2854 2856
+ 2857 805
+ 2858 1
* 1084 371
* 1081 375
+ 2860 2861
* 375 1081
* 371 1084
+ 2863 2864
+ 2862 2865
+ 2866 813
+ 2867 5
= 2859 2868
imp 2869 87
imp 2852 2870
imp 2871 87
+ 1377 844
+ 2873 390
+ 1386 852
+ 2875 386
= 2874 2876
+ 858 1371
+ 2878 844
+ 2879 391
+ 867 1363
+ 2881 852
+ 2882 387
= 2880 2883
imp 2884 87
imp 2877 2885
imp 2886 87
imp 2887 87
imp 2872 2888
imp 2889 87
imp 2890 87
all 2891
imp 2892 87
imp 2893 87
all 2894
imp 2895 87
imp 2896 87
all 2897
imp 2898 87
imp 2899 87
all 2900
imp 2901 87
imp 2902 87
imp 908 2903
imp 2904 87
imp 2905 87
all 2906
imp 2907 87
imp 2908 87
all 2909
imp 2910 87
imp 2911 87
all 2912
imp 2913 87
imp 2914 87
all 2915
imp 2916 87
all 2917
+ 1320 801
+ 2919 805
+ 2920 17
* 374 1077
* 1077 374
+ 2922 2923
+ 2924 813
+ 2925 94
= 2921 2926
* 1077 371
+ 2928 818
* 371 1077
+ 2930 821
+ 2929 2931
+ 2932 805
+ 2933 1
* 1077 375
+ 826 2935
* 375 1077
+ 2937 830
+ 2936 2938
+ 2939 813
+ 2940 5
= 2934 2941
imp 2942 87
imp 2927 2943
imp 2944 87
+ 1367 840
+ 2946 844
+ 2947 390
+ 1359 848
+ 2949 852
+ 2950 386
= 2948 2951
+ 1388 860
+ 858 2953
+ 2954 844
+ 2955 391
+ 1379 869
+ 867 2957
+ 2958 852
+ 2959 387
= 2956 2960
imp 2961 87
imp 2952 2962
imp 2963 87
imp 2964 87
imp 2945 2965
imp 2966 87
imp 2967 87
all 2968
imp 2969 87
imp 2970 87
all 2971
imp 2972 87
imp 2973 87
all 2974
imp 2975 87
imp 2976 87
all 2977
imp 2978 87
imp 2979 87
imp 908 2980
imp 2981 87
imp 2982 87
all 2983
imp 2984 87
imp 2985 87
all 2986
imp 2987 87
imp 2988 87
all 2989
imp 2990 87
imp 2991 87
all 2992
imp 2993 87
all 2994
all 2995
mp 1879 2542 2542
spec 926 386 2997
spec 2996 390 2998
spec 2918 387 2999
spec 2847 391 3000
+ 2489 1074
+ 2492 1080
= 3002 3003
+ 2499 1081
+ 2504 1077
= 3005 3006
imp 3007 87
imp 3004 3008
imp 3009 87
imp 3010 87
all 3011
imp 3012 87
imp 3013 87
all 3014
imp 3015 87
imp 3016 87
all 3017
imp 3018 87
imp 3019 87
all 3020
imp 3021 87
+ 2489 1080
+ 2492 1083
= 3023 3024
+ 2499 1077
+ 2504 1074
= 3026 3027
imp 3028 87
imp 3025 3029
imp 3030 87
imp 3031 87
all 3032
imp 3033 87
imp 3034 87
all 3035
imp 3036 87
imp 3037 87
all 3038
imp 3039 87
imp 3040 87
all 3041
imp 3042 87
+ 2489 1083
+ 2492 1076
= 3044 3045
+ 2499 1074
+ 2504 1080
= 3047 3048
imp 3049 87
imp 3046 3050
imp 3051 87
imp 3052 87
all 3053
imp 3054 87
imp 3055 87
all 3056
imp 3057 87
imp 3058 87
all 3059
imp 3060 87
imp 3061 87
all 3062
imp 3063 87
+ 2489 1076
+ 2492 1073
= 3065 3066
+ 2499 1080
+ 2504 1083
= 3068 3069
imp 3070 87
imp 3067 3071
imp 3072 87
imp 3073 87
all 3074
imp 3075 87
imp 3076 87
all 3077
imp 3078 87
imp 3079 87
all 3080
imp 3081 87
imp 3082 87
all 3083
imp 3084 87
+ 533 686
+ 540 684
= 3086 3087
+ 544 689
+ 547 691
= 3089 3090
imp 3091 87
imp 3088 3092
imp 3093 87
imp 3094 87
all 3095
imp 3096 87
imp 3097 87
all 3098
imp 3099 87
imp 3100 87
all 3101
imp 3102 87
imp 3103 87
all 3104
imp 3105 87
+ 2489 1073
+ 2492 1125
= 3107 3108
+ 2499 1083
+ 2504 1076
= 3110 3111
imp 3112 87
imp 3109 3113
imp 3114 87
imp 3115 87
all 3116
imp 3117 87
imp 3118 87
all 3119
imp 3120 87
imp 3121 87
all 3122
imp 3123 87
imp 3124 87
all 3125
imp 3126 87
+ 2489 1125
+ 2492 1126
= 3128 3129
+ 2499 1076
+ 2504 1073
= 3131 3132
imp 3133 87
imp 3130 3134
imp 3135 87
imp 3136 87
all 3137
imp 3138 87
imp 3139 87
all 3140
imp 3141 87
imp 3142 87
all 3143
imp 3144 87
imp 3145 87
all 3146
imp 3147 87
+ 2489 1126
+ 2492 1122
= 3149 3150
+ 2499 1073
+ 2504 1125
= 3152 3153
imp 3154 87
imp 3151 3155
imp 3156 87
imp 3157 87
all 3158
imp 3159 87
imp 3160 87
all 3161
imp 3162 87
imp 3163 87
all 3164
imp 3165 87
imp 3166 87
all 3167
imp 3168 87
+ 2489 1122
+ 2492 1120
= 3170 3171
+ 2499 1125
+ 2504 1126
= 3173 3174
imp 3175 87
imp 3172 3176
imp 3177 87
imp 3178 87
all 3179
imp 3180 87
imp 3181 87
all 3182
imp 3183 87
imp 3184 87
all 3185
imp 3186 87
imp 3187 87
all 3188
imp 3189 87
* 0 390
+ 3191 536
+ 3192 2488
+ 3193 1126
+ 3192 2491
+ 3195 1122
= 3194 3196
+ 3191 2496
+ 2495 3198
+ 3199 2488
+ 3200 1073
* 141 390
+ 3202 536
+ 2495 3203
+ 3204 2491
+ 3205 1125
= 3201 3206
imp 3207 87
imp 3197 3208
imp 3209 87
imp 3210 87
all 3211
imp 3212 87
imp 3213 87
all 3214
imp 3215 87
imp 3216 87
all 3217
imp 3218 87
spec 3188 94 2542
* 0 387
* 0 391
+ 3221 3222
+ 3223 2488
+ 3224 1125
+ 3223 2491
+ 3226 1126
= 3225 3227
* 141 391
+ 3221 3229
+ 2495 3230
+ 3231 2488
+ 3232 1076
* 141 387
+ 3234 3222
+ 2495 3235
+ 3236 2491
+ 3237 1073
= 3233 3238
imp 3239 87
imp 3228 3240
imp 3241 87
imp 3242 87
all 3243
imp 3244 87
imp 3245 87
all 3246
imp 3247 87
spec 3217 17 2542
+ 3222 528
+ 2496 48
+ 3250 3251
+ 3252 1073
+ 536 306
+ 3250 3254
+ 3255 1125
= 3253 3256
+ 536 48
+ 3222 2501
+ 3258 3259
+ 3260 3251
+ 3261 1083
+ 3229 528
+ 3258 3263
+ 3264 3254
+ 3265 1076
= 3262 3266
imp 3267 87
imp 3257 3268
imp 3269 87
imp 3270 87
all 3271
imp 3272 87
spec 3246 5 2542
spec 3271 1 2542
* 131 94
* 135 17
+ 3276 3277
* 144 5
* 139 1
+ 3279 3280
+ 3278 3281
+ 3282 1076
* 135 94
* 131 17
+ 3284 3285
* 139 5
* 144 1
+ 3287 3288
+ 3286 3289
+ 3290 1073
= 3283 3291
* 131 5
* 135 1
+ 3293 3294
* 139 94
* 144 17
+ 3296 3297
+ 3295 3298
+ 3299 3281
+ 3300 1080
* 135 5
* 131 1
+ 3302 3303
* 144 94
* 139 17
+ 3305 3306
+ 3304 3307
+ 3308 3289
+ 3309 1083
= 3301 3310
imp 3311 87
imp 3292 3312
imp 3313 87
+ 2489 3290
+ 2492 3282
= 3315 3316
+ 2499 3309
+ 2504 3300
= 3318 3319
imp 3320 87
imp 3317 3321
imp 3322 87
+ 2496 531
+ 3250 3324
* 135 391
+ 3326 3276
+ 3306 3279
+ 3327 3328
+ 3325 3329
+ 536 304
+ 3250 3331
* 131 391
+ 3333 3284
+ 3297 3287
+ 3334 3335
+ 3332 3336
= 3330 3337
+ 536 531
+ 3339 3259
+ 3340 3324
+ 3277 3293
* 144 391
+ 3343 3296
+ 3342 3344
+ 3345 3328
+ 3341 3346
+ 3339 3263
+ 3348 3331
+ 3285 3302
* 139 391
+ 3351 3305
+ 3350 3352
+ 3353 3335
+ 3349 3354
= 3347 3355
imp 3356 87
imp 3338 3357
imp 3358 87
+ 3336 1073
+ 3329 1125
= 3360 3361
+ 3354 1
+ 3346 1076
= 3363 3364
imp 3365 87
imp 3362 3366
imp 3367 87
+ 3325 1073
+ 3332 1125
= 3369 3370
+ 3341 1
+ 3349 1076
= 3372 3373
imp 3374 87
imp 3371 3375
imp 3376 87
imp 3368 3377
imp 3359 3378
+ 3223 2502
* 135 387
+ 3381 3333
+ 3382 3298
+ 3380 3383
+ 3223 2497
* 131 387
+ 3386 3326
+ 3387 3307
+ 3385 3388
= 3384 3389
+ 2487 3230
+ 3391 2502
* 144 387
+ 3393 3351
+ 3286 3394
+ 3395 3298
+ 3392 3396
+ 2487 3235
+ 3398 2497
* 139 387
+ 3400 3343
+ 3278 3401
+ 3402 3307
+ 3399 3403
= 3397 3404
imp 3405 87
imp 3390 3406
imp 3407 87
+ 3388 1125
+ 3383 1126
= 3409 3410
+ 3403 1
+ 3396 5
= 3412 3413
imp 3414 87
imp 3411 3415
imp 3416 87
+ 3380 1125
+ 3385 1126
= 3418 3419
+ 3392 1
+ 3399 5
= 3421 3422
imp 3423 87
imp 3420 3424
imp 3425 87
imp 3417 3426
imp 3408 3427
all 3428
+ 3191 3221
+ 3430 3263
* 135 390
+ 3432 3386
+ 3433 3352
+ 3431 3434
+ 3430 3259
* 131 390
+ 3437 3381
+ 3438 3344
+ 3436 3439
= 3435 3440
+ 3191 3234
+ 3250 3442
+ 3443 3263
* 144 390
+ 3445 3400
+ 3327 3446
+ 3447 3352
+ 3444 3448
+ 3202 3221
+ 3250 3450
+ 3451 3259
* 139 390
+ 3453 3393
+ 3334 3454
+ 3455 3344
+ 3452 3456
= 3449 3457
imp 3458 87
imp 3441 3459
imp 3460 87
+ 3439 17
+ 3434 1122
= 3462 3463
+ 3456 1
+ 3448 5
= 3465 3466
imp 3467 87
imp 3464 3468
imp 3469 87
+ 3431 17
+ 3436 1122
= 3471 3472
+ 3444 1
+ 3452 5
= 3474 3475
imp 3476 87
imp 3473 3477
imp 3478 87
imp 3470 3479
imp 3461 3480
all 3481
all 3482
* 0 386
+ 3484 3191
+ 3485 3235
* 135 386
+ 3487 3437
+ 3488 3401
+ 3486 3489
+ 3485 3230
* 131 386
+ 3492 3432
+ 3493 3394
+ 3491 3494
= 3490 3495
+ 3484 3202
+ 3223 3497
+ 3498 3235
* 144 386
+ 3500 3453
+ 3382 3501
+ 3502 3401
+ 3499 3503
* 141 386
+ 3505 3191
+ 3223 3506
+ 3507 3230
* 139 386
+ 3509 3445
+ 3387 3510
+ 3511 3394
+ 3508 3512
= 3504 3513
imp 3514 87
imp 3496 3515
imp 3516 87
+ 3494 17
+ 3489 94
= 3518 3519
+ 3512 1
+ 3503 5
= 3521 3522
imp 3523 87
imp 3520 3524
imp 3525 87
+ 3486 17
+ 3491 94
= 3527 3528
+ 3499 1
+ 3508 5
= 3530 3531
imp 3532 87
imp 3529 3533
imp 3534 87
imp 3526 3535
imp 3517 3536
all 3537
all 3538
all 3539
* 0 375
+ 3541 3484
+ 3542 3450
* 135 375
+ 3544 3492
+ 3545 3454
+ 3543 3546
+ 3542 3442
* 131 375
+ 3549 3487
+ 3550 3446
+ 3548 3551
= 3547 3552
+ 3541 3505
+ 3430 3554
+ 3555 3450
+ 3556 391
* 141 375
+ 3558 3484
+ 3430 3559
+ 3560 3442
* 139 375
+ 3562 3500
+ 3438 3563
+ 3564 3446
+ 3561 3565
= 3557 3566
imp 3567 87
imp 3553 3568
imp 3569 87
+ 3551 17
+ 3546 94
= 3571 3572
+ 3565 1
= 3574 636
imp 3575 87
imp 3573 3576
imp 3577 87
+ 3543 17
+ 3548 94
= 3579 3580
+ 3556 1
+ 3561 5
= 3582 3583
imp 3584 87
imp 3581 3585
imp 3586 87
imp 3578 3587
imp 3570 3588
all 3589
all 3590
all 3591
all 3592
* 0 371
+ 3594 3541
+ 3595 3506
* 135 371
+ 3597 3549
+ 3598 3510
+ 3596 3599
+ 3595 3497
* 131 371
+ 3602 3544
+ 3603 3501
+ 3601 3604
= 3600 3605
+ 3594 3558
+ 3485 3607
+ 3608 3506
+ 3609 391
* 141 371
+ 3611 3541
+ 3485 3612
+ 3613 3497
+ 3614 387
= 3610 3615
imp 3616 87
imp 3606 3617
imp 3618 87
+ 3604 17
+ 3599 94
= 3620 3621
imp 3622 658
imp 3623 87
+ 3596 17
+ 3601 94
= 3625 3626
+ 3609 1
+ 3614 5
= 3628 3629
imp 3630 87
imp 3627 3631
imp 3632 87
imp 3624 3633
imp 3619 3634
all 3635
all 3636
all 3637
all 3638
all 3639
* 0 374
+ 3641 3594
+ 3642 3559
+ 3643 390
+ 3642 3554
* 131 374
+ 3646 3597
* 144 375
+ 3648 3509
+ 3647 3649
+ 3645 3650
= 3644 3651
+ 3641 3611
+ 3542 3653
+ 3654 3559
+ 3655 391
* 141 374
+ 3657 3594
+ 3542 3658
+ 3659 3554
+ 3660 387
= 3656 3661
imp 3662 87
imp 3652 3663
imp 3664 87
+ 3650 17
= 3666 656
imp 3667 658
imp 3668 87
+ 3643 17
+ 3645 94
= 3670 3671
+ 3655 1
+ 3660 5
= 3673 3674
imp 3675 87
imp 3672 3676
imp 3677 87
imp 3669 3678
imp 3665 3679
all 3680
all 3681
all 3682
all 3683
all 3684
all 3685
* 0 370
+ 3687 3641
+ 3688 3612
+ 3689 390
+ 3688 3607
+ 3691 386
= 3690 3692
+ 3687 3657
+ 3595 3694
+ 3695 3612
+ 3696 391
* 141 370
+ 3698 3641
+ 3595 3699
+ 3700 3607
+ 3701 387
= 3697 3702
imp 3703 87
imp 3693 3704
imp 3705 87
+ 3689 17
+ 3691 94
= 3707 3708
+ 3696 1
+ 3701 5
= 3710 3711
imp 3712 87
imp 3709 3713
imp 3714 87
imp 660 3715
imp 3706 3716
all 3717
all 3718
all 3719
all 3720
all 3721
all 3722
all 3723
* 0 689
+ 3725 3687
+ 3726 3658
+ 3727 390
+ 3726 3653
+ 3729 386
= 3728 3730
+ 3725 3698
+ 3642 3732
+ 3733 3658
+ 3734 391
= 3735 650
imp 3736 87
imp 3731 3737
imp 3738 87
+ 3727 17
+ 3729 94
= 3740 3741
+ 3734 1
= 3743 665
imp 3744 87
imp 3742 3745
imp 3746 87
imp 660 3747
imp 3739 3748
all 3749
all 3750
all 3751
all 3752
all 3753
all 3754
all 3755
all 3756
* 0 691
+ 3758 3725
+ 3759 3699
+ 3760 390
+ 3759 3694
+ 3762 386
= 3761 3763
imp 3764 652
imp 3765 87
+ 3760 17
+ 3762 94
= 3767 3768
imp 3769 667
imp 3770 87
imp 660 3771
imp 3766 3772
all 3773
all 3774
all 3775
all 3776
all 3777
all 3778
all 3779
all 3780
all 3781
* 0 686
+ 3783 3758
* 141 689
+ 3785 3687
+ 3784 3786
+ 3787 390
= 3788 647
imp 3789 652
imp 3790 87
+ 3787 17
= 3792 662
imp 3793 667
imp 3794 87
imp 660 3795
imp 3791 3796
all 3797
all 3798
all 3799
all 3800
all 3801
all 3802
all 3803
all 3804
all 3805
all 3806
spec 682 2489 2542
spec 3807 2492 3808
spec 3782 2499 3809
spec 3757 2504 3810
spec 3724 3282 3811
spec 3686 3290 3812
spec 3640 3300 3813
spec 3593 3309 3814
spec 3540 1073 3815
spec 3483 1076 3816
spec 3429 1083 3817
spec 3379 1080 3818
+ 0 135
+ 0 131
= 3820 3821
+ 0 144
+ 141 139
= 3823 3824
imp 3825 87
imp 3822 3826
imp 3827 87
+ 94 391
= 632 3829
= 25 774
imp 3831 87
imp 3830 3832
imp 3833 87
+ 3306 3288
+ 3327 3835
+ 3325 3836
+ 3297 3280
+ 3334 3838
+ 3332 3839
= 3837 3840
+ 3277 3303
+ 3842 3344
+ 3843 3835
+ 3341 3844
+ 3285 3294
+ 3846 3352
+ 3847 3838
+ 3349 3848
= 3845 3849
imp 3850 87
imp 3841 3851
imp 3852 87
imp 3834 3853
imp 3828 3854
+ 387 391
+ 391 387
= 3856 3857
imp 634 87
imp 3858 3859
imp 3860 87
+ 3382 3289
+ 3380 3862
+ 3387 3281
+ 3385 3864
= 3863 3865
+ 3304 3394
+ 3867 3289
+ 3392 3868
+ 3295 3401
+ 3870 3281
+ 3399 3871
= 3869 3872
imp 3873 87
imp 3866 3874
imp 3875 87
imp 3861 3876
imp 3828 3877
all 3878
+ 387 390
= 2084 3880
= 2082 2252
imp 3882 87
imp 3881 3883
imp 3884 87
+ 3432 3285
+ 3886 3289
+ 3431 3887
+ 3437 3277
+ 3889 3281
+ 3436 3890
= 3888 3891
+ 3445 3306
+ 3304 3893
+ 3894 3289
+ 3444 3895
+ 3453 3297
+ 3295 3897
+ 3898 3281
+ 3452 3899
= 3896 3900
imp 3901 87
imp 3892 3902
imp 3903 87
imp 3885 3904
imp 3828 3905
all 3906
all 3907
+ 3486 3290
+ 3491 3282
= 3909 3910
+ 3499 3309
+ 3508 3300
= 3912 3913
imp 3914 87
imp 3911 3915
imp 3916 87
imp 660 3917
imp 3828 3918
all 3919
all 3920
all 3921
+ 375 17
= 3923 2081
+ 390 1
= 3925 636
imp 3926 87
imp 3924 3927
imp 3928 87
+ 3202 3222
+ 3542 3930
+ 3931 3290
+ 3191 3229
+ 3542 3933
+ 3934 3282
= 3932 3935
+ 3191 3222
+ 3937 3554
+ 3938 3930
+ 3939 3309
+ 3937 3559
+ 3941 3933
+ 3942 3300
= 3940 3943
imp 3944 87
imp 3936 3945
imp 3946 87
imp 3929 3947
imp 3828 3948
all 3949
all 3950
all 3951
all 3952
+ 371 17
+ 375 94
= 3954 3955
imp 3956 658
imp 3957 87
+ 3595 3235
+ 3959 3290
+ 3595 3230
+ 3961 3282
= 3960 3962
+ 3223 3607
+ 3964 3235
+ 3965 3309
+ 3223 3612
+ 3967 3230
+ 3968 3300
= 3966 3969
imp 3970 87
imp 3963 3971
imp 3972 87
imp 3958 3973
imp 3828 3974
all 3975
all 3976
all 3977
all 3978
all 3979
+ 374 17
= 3981 656
imp 3982 658
imp 3983 87
+ 3641 3191
+ 3985 3235
+ 3986 3290
+ 3985 3230
+ 3988 3282
= 3987 3989
+ 3641 3202
+ 3223 3991
+ 3992 3235
+ 3993 3309
+ 3657 3191
+ 3223 3995
+ 3996 3230
+ 3997 3300
= 3994 3998
imp 3999 87
imp 3990 4000
imp 4001 87
imp 3984 4002
imp 3828 4003
all 4004
all 4005
all 4006
all 4007
all 4008
all 4009
all 3922
all 4011
all 4012
all 4013
+ 0 375
= 4015 3824
imp 4016 87
imp 3822 4017
imp 4018 87
+ 3287 1895
+ 3286 4020
+ 3486 4021
+ 1902 3280
+ 3278 4023
+ 3491 4024
= 4022 4025
+ 475 3306
+ 3304 4027
+ 4028 4020
+ 3499 4029
+ 3296 462
+ 3295 4031
+ 4032 4023
+ 3508 4033
= 4030 4034
imp 4035 87
imp 4026 4036
imp 4037 87
imp 660 4038
imp 4019 4039
all 4040
all 4041
all 4042
all 4043
all 4044
all 4045
all 4046
all 4047
+ 141 371
= 4015 4049
imp 4050 87
imp 3822 4051
imp 4052 87
+ 3286 1896
+ 3486 4054
+ 3278 1904
+ 3491 4056
= 4055 4057
+ 3304 477
+ 4059 1896
+ 3499 4060
+ 3295 463
+ 4062 1904
+ 3508 4063
= 4061 4064
imp 4065 87
imp 4058 4066
imp 4067 87
imp 660 4068
imp 4053 4069
all 4070
all 4071
all 4072
all 4073
all 4074
all 4075
all 4076
all 4077
all 4078
+ 0 374
= 4080 3821
imp 4081 4051
imp 4082 87
+ 1891 3285
+ 4084 1896
+ 3486 4085
+ 3276 1900
+ 4087 1904
+ 3491 4088
= 4086 4089
+ 1908 3303
+ 4091 477
+ 4092 1896
+ 3499 4093
+ 3293 1915
+ 4095 463
+ 4096 1904
+ 3508 4097
= 4094 4098
imp 4099 87
imp 4090 4100
imp 4101 87
imp 660 4102
imp 4083 4103
all 4104
all 4105
all 4106
all 4107
all 4108
all 4109
all 4110
all 4111
all 4112
all 4113
+ 0 370
= 4080 4115
imp 4116 4051
imp 4117 87
+ 3486 1897
+ 3491 1905
= 4119 4120
+ 3499 1912
+ 3508 1918
= 4122 4123
imp 4124 87
imp 4121 4125
imp 4126 87
imp 660 4127
imp 4118 4128
all 4129
all 4130
all 4131
all 4132
all 4133
all 4134
all 4135
all 4136
all 4137
all 4138
all 4139
= 4015 2133
imp 4141 87
imp 4116 4142
imp 4143 87
+ 1751 3222
+ 3485 4145
+ 4146 1897
+ 3221 1767
+ 3485 4148
+ 4149 1905
= 4147 4150
+ 3484 1783
+ 3223 4152
+ 4153 4145
+ 4154 1912
+ 1799 3191
+ 3223 4156
+ 4157 4148
+ 4158 1918
= 4155 4159
imp 4160 87
imp 4151 4161
imp 4162 87
imp 660 4163
imp 4144 4164
all 4165
all 4166
all 4167
all 4168
all 4169
all 4170
all 4171
all 4172
all 4173
all 4174
all 4175
all 4176
imp 4116 2135
imp 4178 87
+ 3485 1753
+ 4180 1897
+ 3485 1768
+ 4182 1905
= 4181 4183
+ 3223 1784
+ 4185 1753
+ 4186 1912
+ 3223 1801
+ 4188 1768
+ 4189 1918
= 4187 4190
imp 4191 87
imp 4184 4192
imp 4193 87
imp 660 4194
imp 4179 4195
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
= 4080 2130
imp 4210 2135
imp 4211 87
+ 3484 1749
+ 4213 1753
+ 4214 1897
+ 1763 3191
+ 4216 1768
+ 4217 1905
= 4215 4218
+ 3221 1780
+ 4220 1784
+ 4221 1753
+ 4222 1912
+ 1796 3222
+ 4224 1801
+ 4225 1768
+ 4226 1918
= 4223 4227
imp 4228 87
imp 4219 4229
imp 4230 87
imp 660 4231
imp 4212 4232
all 4233
all 4234
all 4235
all 4236
all 4237
all 4238
all 4239
all 4240
all 4241
all 4242
all 4243
all 4244
all 4245
all 4246
spec 2163 0 2542
spec 4247 0 4248
spec 4209 0 4249
spec 4177 141 4250
spec 4140 131 4251
spec 4114 135 4252
spec 4079 139 4253
spec 4048 144 4254
spec 4014 94 4255
spec 4010 17 4256
spec 3980 5 4257
spec 3953 1 4258
spec 3922 94 4259
spec 3908 17 4260
spec 3879 5 4261
spec 3855 1 4262
= 153 145
imp 4264 87
imp 137 4265
imp 4266 87
+ 1 139
= 3823 4268
imp 4269 87
imp 3822 4270
imp 4271 87
imp 4267 4272
imp 137 156
imp 4274 87
+ 5 144
= 4276 4268
imp 4277 87
imp 3822 4278
imp 4279 87
imp 4275 4280
all 4281
= 150 136
imp 4283 156
imp 4284 87
+ 17 131
= 3820 4286
imp 4287 4278
imp 4288 87
imp 4285 4289
all 4290
all 4291
+ 94 135
= 4293 4286
imp 4294 4278
imp 4295 87
imp 158 4296
all 4297
all 4298
all 4299
= 153 636
imp 4301 87
imp 152 4302
imp 4303 87
= 785 4268
imp 4305 87
imp 4294 4306
imp 4307 87
imp 4304 4308
all 4309
all 4310
all 4311
all 4312
imp 152 658
imp 4314 87
imp 4294 788
imp 4316 87
imp 4315 4317
all 4318
all 4319
all 4320
all 4321
all 4322
= 150 656
imp 4324 658
imp 4325 87
= 782 4286
imp 4327 788
imp 4328 87
imp 4326 4329
all 4330
all 4331
all 4332
all 4333
all 4334
all 4335
spec 798 131 2542
spec 4336 135 4337
spec 4323 139 4338
spec 4313 144 4339
spec 4300 0 4340
spec 4292 0 4341
spec 4282 0 4342
spec 4273 141 4343
mp 149 4344 2542
mp 3828 4263 4345
= 25 42
imp 4347 87
imp 3830 4348
imp 4349 87
imp 3858 2194
imp 4351 87
all 4352
+ 17 390
= 2084 4354
imp 4355 2194
imp 4356 87
all 4357
all 4358
spec 2199 94 2542
spec 4359 17 4360
spec 4353 5 4361
spec 4350 1 4362
mp 2196 4346 4363
mp 3323 3819 4364
* 0 533
* 51 540
+ 4366 4367
* 0 544
* 51 547
+ 4369 4370
+ 4368 4371
+ 4372 1076
* 51 533
* 0 540
+ 4374 4375
* 51 544
* 0 547
+ 4377 4378
+ 4376 4379
+ 4380 1073
= 4373 4381
+ 4371 4376
+ 4383 4371
+ 4384 1080
+ 4379 4368
+ 4386 4379
+ 4387 1083
= 4385 4388
imp 4389 87
imp 4382 4390
imp 4391 87
+ 3282 4380
+ 3290 4372
= 4393 4394
+ 3300 4387
+ 3309 4384
= 4396 4397
imp 4398 87
imp 4395 4399
imp 4400 87
+ 3222 535
+ 536 538
+ 4402 4403
* 51 4404
* 51 391
+ 4406 528
+ 529 531
+ 4407 4408
* 0 4409
+ 4405 4410
+ 4403 4407
+ 4412 4403
* 51 4413
+ 4408 4402
+ 4415 4408
* 0 4416
+ 4414 4417
+ 4411 4418
+ 3336 4419
* 0 4404
* 51 4409
+ 4421 4422
* 0 4413
* 51 4416
+ 4424 4425
+ 4423 4426
+ 3329 4427
= 4420 4428
+ 4418 4423
+ 4430 4418
+ 3354 4431
+ 4426 4411
+ 4433 4426
+ 3346 4434
= 4432 4435
imp 4436 87
imp 4429 4437
imp 4438 87
+ 4427 1073
+ 4419 1125
= 4440 4441
+ 4434 1
+ 4431 1076
= 4443 4444
imp 4445 87
imp 4442 4446
imp 4447 87
imp 4448 3368
imp 4439 4449
+ 3221 4406
+ 4451 530
* 51 4452
* 51 387
+ 4454 3222
+ 4455 537
* 0 4456
+ 4453 4457
+ 530 4455
+ 4459 530
* 51 4460
+ 537 4451
+ 4462 537
* 0 4463
+ 4461 4464
+ 4458 4465
+ 3388 4466
* 0 4452
* 51 4456
+ 4468 4469
* 0 4460
* 51 4463
+ 4471 4472
+ 4470 4473
+ 3383 4474
= 4467 4475
+ 4465 4470
+ 4477 4465
+ 3403 4478
+ 4473 4458
+ 4480 4473
+ 3396 4481
= 4479 4482
imp 4483 87
imp 4476 4484
imp 4485 87
+ 4474 1125
+ 4466 1126
= 4487 4488
+ 4481 1
+ 4478 5
= 4490 4491
imp 4492 87
imp 4489 4493
imp 4494 87
imp 4495 3417
imp 4486 4496
all 4497
+ 3191 4454
+ 4499 4402
* 51 4500
* 51 390
+ 4502 3221
+ 4503 4407
* 0 4504
+ 4501 4505
+ 4402 4503
+ 4507 4402
* 51 4508
+ 4407 4499
+ 4510 4407
* 0 4511
+ 4509 4512
+ 4506 4513
+ 3439 4514
* 0 4500
* 51 4504
+ 4516 4517
* 0 4508
* 51 4511
+ 4519 4520
+ 4518 4521
+ 3434 4522
= 4515 4523
+ 4513 4518
+ 4525 4513
+ 3456 4526
+ 4521 4506
+ 4528 4521
+ 3448 4529
= 4527 4530
imp 4531 87
imp 4524 4532
imp 4533 87
+ 4522 17
+ 4514 1122
= 4535 4536
+ 4529 1
+ 4526 5
= 4538 4539
imp 4540 87
imp 4537 4541
imp 4542 87
imp 4543 3470
imp 4534 4544
all 4545
all 4546
+ 3484 4502
+ 4548 4451
* 51 4549
* 51 386
+ 4551 3191
+ 4552 4455
* 0 4553
+ 4550 4554
+ 4451 4552
+ 4556 4451
* 51 4557
+ 4455 4548
+ 4559 4455
* 0 4560
+ 4558 4561
+ 4555 4562
+ 3494 4563
* 0 4549
* 51 4553
+ 4565 4566
* 0 4557
* 51 4560
+ 4568 4569
+ 4567 4570
+ 3489 4571
= 4564 4572
+ 4562 4567
+ 4574 4562
+ 3512 4575
+ 4570 4555
+ 4577 4570
+ 3503 4578
= 4576 4579
imp 4580 87
imp 4573 4581
imp 4582 87
+ 4571 17
+ 4563 94
= 4584 4585
+ 4578 1
+ 4575 5
= 4587 4588
imp 4589 87
imp 4586 4590
imp 4591 87
imp 4592 3526
imp 4583 4593
all 4594
all 4595
all 4596
+ 3541 4551
+ 4598 4499
* 51 4599
* 51 375
+ 4601 3484
+ 4602 4503
* 0 4603
+ 4600 4604
+ 4499 4602
+ 4606 4499
* 51 4607
+ 4503 4598
+ 4609 4503
* 0 4610
+ 4608 4611
+ 4605 4612
+ 3551 4613
* 0 4599
* 51 4603
+ 4615 4616
* 0 4607
* 51 4610
+ 4618 4619
+ 4617 4620
+ 3546 4621
= 4614 4622
+ 3565 391
+ 3433 3649
+ 4625 3454
+ 4620 4605
+ 4627 4620
+ 4626 4628
= 4624 4629
imp 4630 87
imp 4623 4631
imp 4632 87
+ 4621 17
+ 4613 94
= 4634 4635
+ 4628 1
= 4637 636
imp 4638 87
imp 4636 4639
imp 4640 87
+ 4626 5
= 3574 4642
imp 4643 87
imp 3573 4644
imp 4645 87
imp 4641 4646
imp 4633 4647
all 4648
all 4649
all 4650
all 4651
+ 3594 4601
+ 4653 4548
* 51 4654
* 51 371
+ 4656 3541
+ 4657 4552
* 0 4658
+ 4655 4659
+ 4548 4657
+ 4661 4548
* 51 4662
+ 4552 4653
+ 4664 4552
* 0 4665
+ 4663 4666
+ 4660 4667
+ 3604 4668
* 0 4654
* 51 4658
+ 4670 4671
* 0 4662
* 51 4665
+ 4673 4674
+ 4672 4675
+ 3599 4676
= 4669 4677
* 139 371
+ 4679 3648
+ 3493 4680
+ 4681 3501
+ 4682 391
* 144 371
+ 4684 3562
+ 3488 4685
+ 4686 3510
+ 4687 387
= 4683 4688
imp 4689 87
imp 4678 4690
imp 4691 87
+ 4676 17
+ 4668 94
= 4693 4694
imp 4695 658
imp 4696 87
+ 4682 1
+ 4687 5
= 4698 4699
imp 4700 87
imp 3622 4701
imp 4702 87
imp 4697 4703
imp 4692 4704
all 4705
all 4706
all 4707
all 4708
all 4709
+ 3650 390
* 135 374
+ 4712 3602
+ 4713 3563
+ 3641 4656
+ 4715 4598
* 0 4716
* 51 374
+ 4718 3594
+ 4719 4602
* 51 4720
+ 4717 4721
+ 4598 4719
+ 4723 4598
* 0 4724
+ 4602 4715
+ 4726 4602
* 51 4727
+ 4725 4728
+ 4722 4729
+ 4714 4730
= 4711 4731
* 139 374
+ 4733 4684
+ 3550 4734
+ 4735 3649
+ 4736 391
* 144 374
+ 4738 4679
+ 3545 4739
+ 4740 3563
+ 4741 387
= 4737 4742
imp 4743 87
imp 4732 4744
imp 4745 87
+ 4730 17
= 4747 656
imp 4748 658
imp 4749 87
+ 4714 94
= 3666 4751
+ 4736 1
+ 4741 5
= 4753 4754
imp 4755 87
imp 4752 4756
imp 4757 87
imp 4750 4758
imp 4746 4759
all 4760
all 4761
all 4762
all 4763
all 4764
all 4765
* 131 370
+ 4767 4712
+ 4768 4685
+ 4769 390
* 135 370
+ 4771 3646
+ 4772 4680
+ 4773 386
= 4770 4774
* 139 370
+ 4776 4738
+ 3603 4777
+ 4778 4685
+ 4779 391
* 144 370
+ 4781 4733
+ 3598 4782
+ 4783 4680
+ 4784 387
= 4780 4785
imp 4786 87
imp 4775 4787
imp 4788 87
+ 4769 17
+ 4773 94
= 4790 4791
+ 4779 1
+ 4784 5
= 4793 4794
imp 4795 87
imp 4792 4796
imp 4797 87
imp 660 4798
imp 4789 4799
all 4800
all 4801
all 4802
all 4803
all 4804
all 4805
all 4806
* 131 689
+ 4808 4771
+ 4809 4739
+ 4810 390
* 135 689
+ 4812 4767
+ 4813 4734
+ 4814 386
= 4811 4815
* 139 689
+ 4817 4781
+ 3647 4818
+ 4819 4739
+ 4820 391
= 4821 650
imp 4822 87
imp 4816 4823
imp 4824 87
+ 4810 17
+ 4814 94
= 4826 4827
+ 4820 1
= 4829 665
imp 4830 87
imp 4828 4831
imp 4832 87
imp 660 4833
imp 4825 4834
all 4835
all 4836
all 4837
all 4838
all 4839
all 4840
all 4841
all 4842
* 131 691
+ 4844 4812
+ 4845 4782
+ 4846 390
* 135 691
+ 4848 4808
+ 4849 4777
+ 4850 386
= 4847 4851
imp 4852 652
imp 4853 87
+ 4846 17
+ 4850 94
= 4855 4856
imp 4857 667
imp 4858 87
imp 660 4859
imp 4854 4860
all 4861
all 4862
all 4863
all 4864
all 4865
all 4866
all 4867
all 4868
all 4869
* 131 686
+ 4871 4848
* 144 689
+ 4873 4776
+ 4872 4874
+ 4875 390
= 4876 647
imp 4877 652
imp 4878 87
+ 4875 17
= 4880 662
imp 4881 667
imp 4882 87
imp 660 4883
imp 4879 4884
all 4885
all 4886
all 4887
all 4888
all 4889
all 4890
all 4891
all 4892
all 4893
all 4894
spec 682 3282 2542
spec 4895 3290 4896
spec 4870 3300 4897
spec 4843 3309 4898
spec 4807 4372 4899
spec 4766 4380 4900
spec 4710 4384 4901
spec 4652 4387 4902
spec 4597 1073 4903
spec 4547 1076 4904
spec 4498 1083 4905
spec 4450 1080 4906
+ 536 52
+ 4402 4908
* 51 4909
+ 529 48
+ 4407 4911
* 0 4912
+ 4910 4913
+ 4908 4407
+ 4915 4908
* 51 4916
+ 4911 4402
+ 4918 4911
* 0 4919
+ 4917 4920
+ 4914 4921
+ 3839 4922
* 0 4909
* 51 4912
+ 4924 4925
* 0 4916
* 51 4919
+ 4927 4928
+ 4926 4929
+ 3836 4930
= 4923 4931
+ 4921 4926
+ 4933 4921
+ 3848 4934
+ 4929 4914
+ 4936 4929
+ 3844 4937
= 4935 4938
imp 4939 87
imp 4932 4940
imp 4941 87
+ 4451 532
* 51 4943
+ 4455 539
* 0 4945
+ 4944 4946
+ 532 4455
+ 4948 532
* 51 4949
+ 539 4451
+ 4951 539
* 0 4952
+ 4950 4953
+ 4947 4954
+ 3864 4955
* 0 4943
* 51 4945
+ 4957 4958
* 0 4949
* 51 4952
+ 4960 4961
+ 4959 4962
+ 3862 4963
= 4956 4964
+ 4954 4959
+ 4966 4954
+ 3871 4967
+ 4962 4947
+ 4969 4962
+ 3868 4970
= 4968 4971
imp 4972 87
imp 4965 4973
imp 4974 87
all 4975
+ 3191 529
+ 4977 532
* 51 4978
+ 4502 536
+ 4980 539
* 0 4981
+ 4979 4982
+ 532 4980
+ 4984 532
* 51 4985
+ 539 4977
+ 4987 539
* 0 4988
+ 4986 4989
+ 4983 4990
+ 3890 4991
* 0 4978
* 51 4981
+ 4993 4994
* 0 4985
* 51 4988
+ 4996 4997
+ 4995 4998
+ 3887 4999
= 4992 5000
+ 4990 4995
+ 5002 4990
+ 3899 5003
+ 4998 4983
+ 5005 4998
+ 3895 5006
= 5004 5007
imp 5008 87
imp 5001 5009
imp 5010 87
all 5011
all 5012
all 4401
all 5014
all 5015
+ 128 4406
+ 127 5017
* 5018 94
+ 126 3222
+ 133 5020
* 5021 17
+ 5019 5022
+ 5020 127
+ 5024 5020
* 5025 5
+ 5017 133
+ 5027 5017
* 5028 1
+ 5026 5029
+ 5023 5030
+ 1957 52
+ 530 5032
* 51 5033
+ 538 1963
+ 537 5035
* 0 5036
+ 5034 5037
+ 535 1972
+ 532 5039
+ 5040 5032
* 51 5041
+ 1980 529
+ 539 5043
+ 5044 5035
* 0 5045
+ 5042 5046
+ 5038 5047
+ 5031 5048
* 5021 94
* 5018 17
+ 5050 5051
* 5028 5
* 5025 1
+ 5053 5054
+ 5052 5055
* 0 5033
* 51 5036
+ 5057 5058
* 0 5041
* 51 5045
+ 5060 5061
+ 5059 5062
+ 5056 5063
= 5049 5064
* 5018 5
* 5021 1
+ 5066 5067
* 5028 94
* 5025 17
+ 5069 5070
+ 5068 5071
+ 5072 5030
+ 5047 5059
+ 5074 5047
+ 5073 5075
* 5021 5
* 5018 1
+ 5077 5078
* 5025 94
* 5028 17
+ 5080 5081
+ 5079 5082
+ 5083 5055
+ 5062 5038
+ 5085 5062
+ 5084 5086
= 5076 5087
imp 5088 87
imp 5065 5089
imp 5090 87
all 5091
all 5092
all 5093
all 5094
+ 127 4451
* 5096 94
+ 133 4455
* 5098 17
+ 5097 5099
+ 4455 127
+ 5101 4455
* 5102 5
+ 4451 133
+ 5104 4451
* 5105 1
+ 5103 5106
+ 5100 5107
+ 530 1959
* 51 5109
+ 537 1964
* 0 5111
+ 5110 5112
+ 532 1973
+ 5114 1959
* 51 5115
+ 539 1982
+ 5117 1964
* 0 5118
+ 5116 5119
+ 5113 5120
+ 5108 5121
* 5098 94
* 5096 17
+ 5123 5124
* 5105 5
* 5102 1
+ 5126 5127
+ 5125 5128
* 0 5109
* 51 5111
+ 5130 5131
* 0 5115
* 51 5118
+ 5133 5134
+ 5132 5135
+ 5129 5136
= 5122 5137
* 5096 5
* 5098 1
+ 5139 5140
* 5105 94
* 5102 17
+ 5142 5143
+ 5141 5144
+ 5145 5107
+ 5120 5132
+ 5147 5120
+ 5146 5148
* 5098 5
* 5096 1
+ 5150 5151
* 5102 94
* 5105 17
+ 5153 5154
+ 5152 5155
+ 5156 5128
+ 5135 5113
+ 5158 5135
+ 5157 5159
= 5149 5160
imp 5161 87
imp 5138 5162
imp 5163 87
all 5164
all 5165
all 5166
all 5167
all 5168
+ 125 4502
+ 5170 4451
* 5171 94
+ 129 3191
+ 5173 4455
* 5174 17
+ 5172 5175
+ 4455 5170
+ 5177 4455
* 5178 5
+ 4451 5173
+ 5180 4451
* 5181 1
+ 5179 5182
+ 5176 5183
+ 528 472
+ 5185 1959
* 51 5186
+ 457 536
+ 5188 1964
* 0 5189
+ 5187 5190
+ 531 1969
+ 5192 1973
+ 5193 1959
* 51 5194
+ 1977 48
+ 5196 1982
+ 5197 1964
* 0 5198
+ 5195 5199
+ 5191 5200
+ 5184 5201
* 5174 94
* 5171 17
+ 5203 5204
* 5181 5
* 5178 1
+ 5206 5207
+ 5205 5208
* 0 5186
* 51 5189
+ 5210 5211
* 0 5194
* 51 5198
+ 5213 5214
+ 5212 5215
+ 5209 5216
= 5202 5217
* 5171 5
* 5174 1
+ 5219 5220
* 5181 94
* 5178 17
+ 5222 5223
+ 5221 5224
+ 5225 5183
+ 5200 5212
+ 5227 5200
+ 5226 5228
* 5174 5
* 5171 1
+ 5230 5231
* 5178 94
* 5181 17
+ 5233 5234
+ 5232 5235
+ 5236 5208
+ 5215 5191
+ 5238 5215
+ 5237 5239
= 5229 5240
imp 5241 87
imp 5218 5242
imp 5243 87
all 5244
all 5245
all 5246
all 5247
all 5248
all 5249
* 4549 94
* 4553 17
+ 5251 5252
* 4560 5
* 4557 1
+ 5254 5255
+ 5253 5256
* 51 1960
* 0 1965
+ 5258 5259
* 51 1975
* 0 1984
+ 5261 5262
+ 5260 5263
+ 5257 5264
* 4553 94
* 4549 17
+ 5266 5267
* 4557 5
* 4560 1
+ 5269 5270
+ 5268 5271
* 0 1960
* 51 1965
+ 5273 5274
* 0 1975
* 51 1984
+ 5276 5277
+ 5275 5278
+ 5272 5279
= 5265 5280
* 4549 5
* 4553 1
+ 5282 5283
* 4557 94
* 4560 17
+ 5285 5286
+ 5284 5287
+ 5288 5256
+ 5263 5275
+ 5290 5263
+ 5289 5291
* 4553 5
* 4549 1
+ 5293 5294
* 4560 94
* 4557 17
+ 5296 5297
+ 5295 5298
+ 5299 5271
+ 5278 5260
+ 5301 5278
+ 5300 5302
= 5292 5303
imp 5304 87
imp 5281 5305
imp 5306 87
all 5307
all 5308
all 5309
all 5310
all 5311
all 5312
all 5313
+ 405 4406
+ 4548 5315
* 5316 94
+ 4454 423
+ 4552 5318
* 5319 17
+ 5317 5320
+ 429 4502
+ 4455 5322
+ 5323 5318
* 5324 5
+ 4551 413
+ 4451 5326
+ 5327 5315
* 5328 1
+ 5325 5329
+ 5321 5330
+ 5261 2382
+ 5260 5332
+ 5331 5333
* 5319 94
* 5316 17
+ 5335 5336
* 5328 5
* 5324 1
+ 5338 5339
+ 5337 5340
+ 2396 5277
+ 5275 5342
+ 5341 5343
= 5334 5344
* 5316 5
* 5319 1
+ 5346 5347
* 5328 94
* 5324 17
+ 5349 5350
+ 5348 5351
+ 5352 5330
+ 2413 5274
+ 5263 5354
+ 5355 5332
+ 5353 5356
* 5319 5
* 5316 1
+ 5358 5359
* 5324 94
* 5328 17
+ 5361 5362
+ 5360 5363
+ 5364 5340
+ 5258 2431
+ 5278 5366
+ 5367 5342
+ 5365 5368
= 5357 5369
imp 5370 87
imp 5345 5371
imp 5372 87
all 5373
all 5374
all 5375
all 5376
all 5377
all 5378
all 5379
all 5380
+ 4548 407
* 5382 94
+ 4552 424
* 5384 17
+ 5383 5385
+ 4455 431
+ 5387 424
* 5388 5
+ 4451 414
+ 5390 407
* 5391 1
+ 5389 5392
+ 5386 5393
+ 5260 2383
+ 5394 5395
* 5384 94
* 5382 17
+ 5397 5398
* 5391 5
* 5388 1
+ 5400 5401
+ 5399 5402
+ 5275 2398
+ 5403 5404
= 5396 5405
* 5382 5
* 5384 1
+ 5407 5408
* 5391 94
* 5388 17
+ 5410 5411
+ 5409 5412
+ 5413 5393
+ 5263 2415
+ 5415 2383
+ 5414 5416
* 5384 5
* 5382 1
+ 5418 5419
* 5388 94
* 5391 17
+ 5421 5422
+ 5420 5423
+ 5424 5402
+ 5278 2432
+ 5426 2398
+ 5425 5427
= 5417 5428
imp 5429 87
imp 5406 5430
imp 5431 87
all 5432
all 5433
all 5434
all 5435
all 5436
all 5437
all 5438
all 5439
all 5440
+ 3484 403
+ 5442 407
* 5443 94
+ 419 3191
+ 5445 424
* 5446 17
+ 5444 5447
+ 426 3222
+ 5449 431
+ 5450 424
* 5451 5
+ 3221 410
+ 5453 414
+ 5454 407
* 5455 1
+ 5452 5456
+ 5448 5457
+ 2378 5259
+ 5459 2383
+ 5458 5460
* 5446 94
* 5443 17
+ 5462 5463
* 5455 5
* 5451 1
+ 5465 5466
+ 5464 5467
+ 5273 2394
+ 5469 2398
+ 5468 5470
= 5461 5471
* 5443 5
* 5446 1
+ 5473 5474
* 5455 94
* 5451 17
+ 5476 5477
+ 5475 5478
+ 5479 5457
+ 2410 5262
+ 5481 2415
+ 5482 2383
+ 5480 5483
* 5446 5
* 5443 1
+ 5485 5486
* 5451 94
* 5455 17
+ 5488 5489
+ 5487 5490
+ 5491 5467
+ 5276 2428
+ 5493 2432
+ 5494 2398
+ 5492 5495
= 5484 5496
imp 5497 87
imp 5472 5498
imp 5499 87
all 5500
all 5501
all 5502
all 5503
all 5504
all 5505
all 5506
all 5507
all 5508
all 5509
spec 2450 0 2542
spec 5510 51 5511
spec 5441 51 5512
spec 5381 0 5513
spec 5314 0 5514
spec 5250 51 5515
spec 5169 51 5516
spec 5095 0 5517
spec 5016 94 5518
spec 5013 17 5519
spec 4976 5 5520
spec 4942 1 5521
mp 4401 4907 5522
* 0 684
* 51 686
+ 5524 5525
* 51 689
+ 3758 5527
+ 5526 5528
+ 5529 1076
* 51 684
+ 5531 3783
* 51 691
+ 5533 3725
+ 5532 5534
+ 5535 1073
= 5530 5536
+ 5528 5532
+ 5538 5528
+ 5539 1080
+ 5534 5526
+ 5541 5534
+ 5542 1083
= 5540 5543
imp 5544 87
imp 5537 5545
imp 5546 87
+ 4372 5535
+ 4380 5529
= 5548 5549
+ 4384 5542
+ 4387 5539
= 5551 5552
imp 5553 87
imp 5550 5554
imp 5555 87
* 51 1084
+ 5557 5524
+ 5525 3758
+ 5558 5559
+ 4427 5560
* 0 1084
+ 5562 5531
+ 3783 5533
+ 5563 5564
+ 4419 5565
= 5561 5566
+ 5559 5563
+ 5568 5559
+ 4434 5569
+ 5564 5558
+ 5571 5564
+ 4431 5572
= 5570 5573
imp 5574 87
imp 5567 5575
imp 5576 87
+ 5565 1073
+ 5560 1125
= 5578 5579
+ 5572 1
+ 5569 1076
= 5581 5582
imp 5583 87
imp 5580 5584
imp 5585 87
imp 5586 4448
imp 5577 5587
* 51 1081
+ 5589 5562
+ 5590 5532
+ 4474 5591
* 0 1081
+ 5593 5557
+ 5594 5526
+ 4466 5595
= 5592 5596
+ 5532 5594
+ 5598 5532
+ 4481 5599
+ 5526 5590
+ 5601 5526
+ 4478 5602
= 5600 5603
imp 5604 87
imp 5597 5605
imp 5606 87
+ 5595 1125
+ 5591 1126
= 5608 5609
+ 5602 1
+ 5599 5
= 5611 5612
imp 5613 87
imp 5610 5614
imp 5615 87
imp 5616 4495
imp 5607 5617
all 5618
* 51 1077
+ 5620 5593
+ 5621 5558
+ 4522 5622
* 0 1077
+ 5624 5589
+ 5625 5563
+ 4514 5626
= 5623 5627
+ 5558 5625
+ 5629 5558
+ 4529 5630
+ 5563 5621
+ 5632 5563
+ 4526 5633
= 5631 5634
imp 5635 87
imp 5628 5636
imp 5637 87
+ 5626 17
+ 5622 1122
= 5639 5640
+ 5633 1
+ 5630 5
= 5642 5643
imp 5644 87
imp 5641 5645
imp 5646 87
imp 5647 4543
imp 5638 5648
all 5649
all 5650
* 51 1074
+ 5652 5624
+ 5653 5590
+ 4571 5654
* 0 1074
+ 5656 5620
+ 5657 5594
+ 4563 5658
= 5655 5659
+ 5590 5657
+ 5661 5590
+ 4578 5662
+ 5594 5653
+ 5664 5594
+ 4575 5665
= 5663 5666
imp 5667 87
imp 5660 5668
imp 5669 87
+ 5658 17
+ 5654 94
= 5671 5672
+ 5665 1
+ 5662 5
= 5674 5675
imp 5676 87
imp 5673 5677
imp 5678 87
imp 5679 4592
imp 5670 5680
all 5681
all 5682
all 5683
* 51 1080
+ 5685 5656
+ 5686 5621
+ 4621 5687
* 0 1080
+ 5689 5652
+ 5690 5625
+ 4613 5691
= 5688 5692
+ 4628 391
+ 4612 4617
+ 5695 4612
+ 5625 5686
+ 5697 5625
+ 5696 5698
= 5694 5699
imp 5700 87
imp 5693 5701
imp 5702 87
+ 5691 17
+ 5687 94
= 5704 5705
+ 5698 1
= 5707 636
imp 5708 87
imp 5706 5709
imp 5710 87
+ 5696 5
= 4637 5712
imp 5713 87
imp 4636 5714
imp 5715 87
imp 5711 5716
imp 5703 5717
all 5718
all 5719
all 5720
all 5721
* 51 1083
+ 5723 5689
+ 5724 5653
+ 4676 5725
* 0 1083
+ 5727 5685
+ 5728 5657
+ 4668 5729
= 5726 5730
+ 4675 4660
+ 5732 4675
+ 5733 391
+ 4667 4672
+ 5735 4667
+ 5736 387
= 5734 5737
imp 5738 87
imp 5731 5739
imp 5740 87
+ 5729 17
+ 5725 94
= 5742 5743
imp 5744 658
imp 5745 87
+ 5733 1
+ 5736 5
= 5747 5748
imp 5749 87
imp 4695 5750
imp 5751 87
imp 5746 5752
imp 5741 5753
all 5754
all 5755
all 5756
all 5757
all 5758
+ 4730 390
* 51 4716
* 0 4720
+ 5761 5762
* 51 4724
* 0 4727
+ 5764 5765
+ 5763 5766
* 0 1076
+ 5768 5723
+ 5769 5690
+ 5767 5770
= 5760 5771
+ 4729 5763
+ 5773 4729
+ 5774 391
+ 5766 4722
+ 5776 5766
+ 5777 387
= 5775 5778
imp 5779 87
imp 5772 5780
imp 5781 87
+ 5770 17
= 5783 656
imp 5784 658
imp 5785 87
+ 5767 94
= 4747 5787
+ 5774 1
+ 5777 5
= 5789 5790
imp 5791 87
imp 5788 5792
imp 5793 87
imp 5786 5794
imp 5782 5795
all 5796
all 5797
all 5798
all 5799
all 5800
all 5801
+ 3687 4718
+ 5803 4653
* 0 5804
* 51 370
+ 5806 3641
+ 5807 4657
* 51 5808
+ 5805 5809
+ 4653 5807
+ 5811 4653
* 0 5812
+ 4657 5803
+ 5814 4657
* 51 5815
+ 5813 5816
+ 5810 5817
+ 5818 390
* 51 5804
* 0 5808
+ 5820 5821
* 51 5812
* 0 5815
+ 5823 5824
+ 5822 5825
+ 5826 386
= 5819 5827
+ 5817 5822
+ 5829 5817
+ 5830 391
+ 5825 5810
+ 5832 5825
+ 5833 387
= 5831 5834
imp 5835 87
imp 5828 5836
imp 5837 87
+ 5818 17
+ 5826 94
= 5839 5840
+ 5830 1
+ 5833 5
= 5842 5843
imp 5844 87
imp 5841 5845
imp 5846 87
imp 660 5847
imp 5838 5848
all 5849
all 5850
all 5851
all 5852
all 5853
all 5854
all 5855
+ 3725 5806
+ 5857 4715
* 0 5858
+ 5527 3687
+ 5860 4719
* 51 5861
+ 5859 5862
+ 4715 5860
+ 5864 4715
* 0 5865
+ 4719 5857
+ 5867 4719
* 51 5868
+ 5866 5869
+ 5863 5870
+ 5871 390
* 51 5858
* 0 5861
+ 5873 5874
* 51 5865
* 0 5868
+ 5876 5877
+ 5875 5878
+ 5879 386
= 5872 5880
+ 5870 5875
+ 5882 5870
+ 5883 391
= 5884 650
imp 5885 87
imp 5881 5886
imp 5887 87
+ 5871 17
+ 5879 94
= 5889 5890
+ 5883 1
= 5892 665
imp 5893 87
imp 5891 5894
imp 5895 87
imp 660 5896
imp 5888 5897
all 5898
all 5899
all 5900
all 5901
all 5902
all 5903
all 5904
all 5905
+ 5528 5803
* 0 5907
+ 5534 5807
* 51 5909
+ 5908 5910
+ 5803 5534
+ 5912 5803
* 0 5913
+ 5807 5528
+ 5915 5807
* 51 5916
+ 5914 5917
+ 5911 5918
+ 5919 390
* 51 5907
* 0 5909
+ 5921 5922
* 51 5913
* 0 5916
+ 5924 5925
+ 5923 5926
+ 5927 386
= 5920 5928
imp 5929 652
imp 5930 87
+ 5919 17
+ 5927 94
= 5932 5933
imp 5934 667
imp 5935 87
imp 660 5936
imp 5931 5937
all 5938
all 5939
all 5940
all 5941
all 5942
all 5943
all 5944
all 5945
all 5946
+ 5564 5857
* 0 5948
+ 5559 5860
* 51 5950
+ 5949 5951
+ 5857 5559
+ 5953 5857
* 0 5954
+ 5860 5564
+ 5956 5860
* 51 5957
+ 5955 5958
+ 5952 5959
+ 5960 390
= 5961 647
imp 5962 652
imp 5963 87
+ 5960 17
= 5965 662
imp 5966 667
imp 5967 87
imp 660 5968
imp 5964 5969
all 5970
all 5971
all 5972
all 5973
all 5974
all 5975
all 5976
all 5977
all 5978
all 5979
spec 682 4372 2542
spec 5980 4380 5981
spec 5947 4384 5982
spec 5906 4387 5983
spec 5856 5529 5984
spec 5802 5535 5985
spec 5759 5539 5986
spec 5722 5542 5987
spec 5684 1073 5988
spec 5651 1076 5989
spec 5619 1083 5990
spec 5588 1080 5991
+ 0 51
+ 51 0
= 5993 5994
= 5994 5993
imp 5996 87
imp 5995 5997
imp 5998 87
+ 4404 684
+ 4409 1084
= 6000 6001
+ 4413 1
+ 4416 686
= 6003 6004
imp 6005 87
imp 6002 6006
imp 6007 87
+ 5525 48
+ 5558 6009
+ 4427 6010
+ 3783 52
+ 5563 6012
+ 4419 6013
= 6011 6014
+ 6009 5563
+ 6016 6009
+ 4434 6017
+ 6012 5558
+ 6019 6012
+ 4431 6020
= 6018 6021
imp 6022 87
imp 6015 6023
imp 6024 87
imp 6008 6025
imp 5999 6026
+ 4452 1084
+ 4456 1081
= 6028 6029
+ 4460 1
+ 4463 5
= 6031 6032
imp 6033 87
imp 6030 6034
imp 6035 87
+ 5590 539
+ 4474 6037
+ 5594 532
+ 4466 6039
= 6038 6040
+ 539 5594
+ 6042 539
+ 4481 6043
+ 532 5590
+ 6045 532
+ 4478 6046
= 6044 6047
imp 6048 87
imp 6041 6049
imp 6050 87
imp 6036 6051
imp 5999 6052
all 6053
+ 4500 17
+ 4504 1077
= 6055 6056
+ 4508 1
+ 4511 5
= 6058 6059
imp 6060 87
imp 6057 6061
imp 6062 87
+ 5620 536
+ 6064 539
+ 4522 6065
+ 5624 529
+ 6067 532
+ 4514 6068
= 6066 6069
+ 539 6067
+ 6071 539
+ 4529 6072
+ 532 6064
+ 6074 532
+ 4526 6075
= 6073 6076
imp 6077 87
imp 6070 6078
imp 6079 87
imp 6063 6080
imp 5999 6081
all 6082
all 6083
+ 4549 17
+ 4553 94
= 6085 6086
+ 4557 1
+ 4560 5
= 6088 6089
imp 6090 87
imp 6087 6091
imp 6092 87
+ 4571 540
+ 4563 533
= 6094 6095
+ 4578 547
+ 4575 544
= 6097 6098
imp 6099 87
imp 6096 6100
imp 6101 87
imp 6093 6102
imp 5999 6103
all 6104
all 6105
all 6106
+ 4599 17
+ 4603 94
= 6108 6109
+ 4607 1
= 6111 636
imp 6112 87
imp 6110 6113
imp 6114 87
+ 4618 4406
+ 4617 6116
+ 6117 540
+ 4608 3222
+ 4605 6119
+ 6120 533
= 6118 6121
+ 6116 4605
+ 6123 6116
+ 6124 547
+ 6119 4617
+ 6126 6119
+ 6127 544
= 6125 6128
imp 6129 87
imp 6122 6130
imp 6131 87
imp 6115 6132
imp 5999 6133
all 6134
all 6135
all 6136
all 6137
+ 4654 17
+ 4658 94
= 6139 6140
imp 6141 658
imp 6142 87
+ 4672 4451
+ 6144 540
+ 4660 4455
+ 6146 533
= 6145 6147
+ 4451 4660
+ 6149 4451
+ 6150 547
+ 4455 4672
+ 6152 4455
+ 6153 544
= 6151 6154
imp 6155 87
imp 6148 6156
imp 6157 87
imp 6143 6158
imp 5999 6159
all 6160
all 6161
all 6162
all 6163
all 6164
+ 4716 17
= 6166 656
imp 6167 658
imp 6168 87
+ 4717 4502
+ 6170 4451
+ 6171 540
+ 5761 3191
+ 6173 4455
+ 6174 533
= 6172 6175
+ 4451 6173
+ 6177 4451
+ 6178 547
+ 4455 6170
+ 6180 4455
+ 6181 544
= 6179 6182
imp 6183 87
imp 6176 6184
imp 6185 87
imp 6169 6186
imp 5999 6187
all 6188
all 6189
all 6190
all 6191
all 6192
all 6193
+ 4549 540
+ 4553 533
= 6195 6196
+ 4557 547
+ 4560 544
= 6198 6199
imp 6200 87
imp 6197 6201
imp 6202 87
imp 660 6203
imp 5999 6204
all 6205
all 6206
all 6207
all 6208
all 6209
all 6210
all 6211
+ 51 375
= 6213 5993
imp 6214 87
imp 5995 6215
imp 6216 87
+ 538 1895
+ 537 6218
+ 4549 6219
+ 1902 52
+ 530 6221
+ 4553 6222
= 6220 6223
+ 475 529
+ 539 6225
+ 6226 6218
+ 4557 6227
+ 535 462
+ 532 6229
+ 6230 6221
+ 4560 6231
= 6228 6232
imp 6233 87
imp 6224 6234
imp 6235 87
imp 660 6236
imp 6217 6237
all 6238
all 6239
all 6240
all 6241
all 6242
all 6243
all 6244
all 6245
+ 0 371
= 6213 6247
imp 6248 87
imp 5995 6249
imp 6250 87
+ 537 1896
+ 4549 6252
+ 530 1904
+ 4553 6254
= 6253 6255
+ 539 477
+ 6257 1896
+ 4557 6258
+ 532 463
+ 6260 1904
+ 4560 6261
= 6259 6262
imp 6263 87
imp 6256 6264
imp 6265 87
imp 660 6266
imp 6251 6267
all 6268
all 6269
all 6270
all 6271
all 6272
all 6273
all 6274
all 6275
all 6276
= 4080 5994
imp 6278 6249
imp 6279 87
+ 1891 536
+ 6281 1896
+ 4549 6282
+ 528 1900
+ 6284 1904
+ 4553 6285
= 6283 6286
+ 1908 48
+ 6288 477
+ 6289 1896
+ 4557 6290
+ 531 1915
+ 6292 463
+ 6293 1904
+ 4560 6294
= 6291 6295
imp 6296 87
imp 6287 6297
imp 6298 87
imp 660 6299
imp 6280 6300
all 6301
all 6302
all 6303
all 6304
all 6305
all 6306
all 6307
all 6308
all 6309
all 6310
+ 51 370
= 4080 6312
imp 6313 6249
imp 6314 87
+ 4549 1897
+ 4553 1905
= 6316 6317
+ 4557 1912
+ 4560 1918
= 6319 6320
imp 6321 87
imp 6318 6322
imp 6323 87
imp 660 6324
imp 6315 6325
all 6326
all 6327
all 6328
all 6329
all 6330
all 6331
all 6332
all 6333
all 6334
all 6335
all 6336
= 6213 2133
imp 6338 87
imp 6313 6339
imp 6340 87
+ 1751 4406
+ 4548 6342
+ 6343 1897
+ 4454 1767
+ 4552 6345
+ 6346 1905
= 6344 6347
+ 4551 1783
+ 4451 6349
+ 6350 6342
+ 6351 1912
+ 1799 4502
+ 4455 6353
+ 6354 6345
+ 6355 1918
= 6352 6356
imp 6357 87
imp 6348 6358
imp 6359 87
imp 660 6360
imp 6341 6361
all 6362
all 6363
all 6364
all 6365
all 6366
all 6367
all 6368
all 6369
all 6370
all 6371
all 6372
all 6373
imp 6313 2135
imp 6375 87
+ 4548 1753
+ 6377 1897
+ 4552 1768
+ 6379 1905
= 6378 6380
+ 4451 1784
+ 6382 1753
+ 6383 1912
+ 4455 1801
+ 6385 1768
+ 6386 1918
= 6384 6387
imp 6388 87
imp 6381 6389
imp 6390 87
imp 660 6391
imp 6376 6392
all 6393
all 6394
all 6395
all 6396
all 6397
all 6398
all 6399
all 6400
all 6401
all 6402
all 6403
all 6404
all 6405
spec 4247 51 4248
spec 6406 51 6407
spec 6374 0 6408
spec 6337 0 6409
spec 6311 51 6410
spec 6277 51 6411
spec 6246 0 6412
spec 6212 533 6413
spec 6194 540 6414
spec 6165 544 6415
spec 6138 547 6416
spec 6107 684 6417
spec 6084 686 6418
spec 6054 691 6419
spec 6027 689 6420
+ 51 1
= 6422 2031
imp 6423 87
imp 5995 6424
imp 6425 87
imp 5995 2194
imp 6427 87
all 6428
+ 0 17
= 6430 337
imp 6431 2194
imp 6432 87
all 6433
all 6434
spec 2199 0 2542
spec 6435 51 6436
spec 6429 51 6437
spec 6426 0 6438
mp 5999 6421 6439
mp 3094 6440 2542
mp 5556 5992 6441
mp 5547 6442 2542
mp 4392 5523 6443
mp 3314 4365 6444
mp 3073 3275 6445
intro 6446
mp 3273 3274 6447
intro 6448
mp 3248 3249 6449
intro 6450
mp 3219 3220 6451
intro 6452
mp 3190 2542 6453
intro 6454
gen 6455
mp 3096 2542 6456
intro 6457
dne 6458
mp 3169 2542 6459
intro 6460
gen 6461
mp 3099 2542 6462
intro 6463
dne 6464
mp 3148 2542 6465
intro 6466
gen 6467
mp 3102 2542 6468
intro 6469
dne 6470
mp 3127 2542 6471
intro 6472
gen 6473
mp 3105 2542 6474
intro 6475
dne 6476
intro 6477
+ 533 386
+ 540 375
= 6479 6480
+ 547 390
= 590 6482
imp 6483 87
imp 6481 6484
imp 6485 87
imp 6486 87
all 6487
imp 6488 87
imp 6489 87
all 6490
imp 6491 87
imp 6492 87
all 6493
imp 6494 87
imp 6495 87
all 6496
imp 6497 87
+ 958 954
+ 2762 6499
+ 6500 17
+ 929 939
+ 2770 6502
+ 6503 94
= 6501 6504
+ 2775 945
+ 2778 948
+ 6506 6507
+ 6508 6499
+ 6509 1
* 1084 691
+ 937 6511
* 691 1084
+ 6513 936
+ 6512 6514
+ 6515 6502
+ 6516 5
= 6510 6517
imp 6518 87
imp 6505 6519
imp 6520 87
+ 988 978
+ 2795 6522
+ 6523 386
+ 997 970
+ 2799 6525
+ 6526 375
= 6524 6527
+ 976 993
+ 6529 2805
+ 6530 6522
+ 6531 391
+ 968 984
+ 6533 2810
+ 6534 6525
+ 6535 390
= 6532 6536
imp 6537 87
imp 6528 6538
imp 6539 87
imp 6540 87
imp 6521 6541
imp 6542 87
imp 6543 87
all 6544
imp 6545 87
imp 6546 87
all 6547
imp 6548 87
imp 6549 87
all 6550
imp 6551 87
imp 6552 87
all 6553
imp 6554 87
+ 533 684
+ 540 1084
= 6556 6557
+ 544 691
+ 547 686
= 6559 6560
imp 6561 87
imp 6558 6562
imp 6563 87
imp 6564 87
all 6565
imp 6566 87
imp 6567 87
all 6568
imp 6569 87
imp 6570 87
all 6571
imp 6572 87
imp 6573 87
all 6574
imp 6575 87
imp 6555 6576
imp 6498 6577
+ 533 375
+ 540 371
= 6579 6580
imp 6581 593
imp 6582 87
imp 6583 87
all 6584
imp 6585 87
imp 6586 87
all 6587
imp 6588 87
imp 6589 87
all 6590
imp 6591 87
imp 6592 87
all 6593
imp 6594 87
+ 1332 938
+ 6596 17
+ 1324 930
+ 6598 94
= 6597 6599
* 1081 684
+ 6601 2775
* 684 1081
+ 6603 2778
+ 6602 6604
+ 6605 938
+ 6606 1
* 1081 686
+ 2769 6608
* 686 1081
+ 6610 2768
+ 6609 6611
+ 6612 930
+ 6613 5
= 6607 6614
imp 6615 87
imp 6600 6616
imp 6617 87
+ 1377 998
+ 6619 375
+ 1386 989
+ 6621 371
= 6620 6622
+ 969 1371
+ 6624 998
+ 6625 391
+ 977 1363
+ 6627 989
+ 6628 387
= 6626 6629
imp 6630 87
imp 6623 6631
imp 6632 87
imp 6633 87
imp 6618 6634
imp 6635 87
imp 6636 87
all 6637
imp 6638 87
imp 6639 87
all 6640
imp 6641 87
imp 6642 87
all 6643
imp 6644 87
imp 6645 87
all 6646
imp 6647 87
+ 533 1084
+ 540 1081
= 6649 6650
+ 544 686
+ 547 684
= 6652 6653
imp 6654 87
imp 6651 6655
imp 6656 87
imp 6657 87
all 6658
imp 6659 87
imp 6660 87
all 6661
imp 6662 87
imp 6663 87
all 6664
imp 6665 87
imp 6666 87
all 6667
imp 6668 87
imp 6648 6669
imp 6595 6670
all 6671
+ 540 374
= 587 6673
imp 6674 593
imp 6675 87
imp 6676 87
all 6677
imp 6678 87
imp 6679 87
all 6680
imp 6681 87
imp 6682 87
all 6683
imp 6684 87
imp 6685 87
all 6686
imp 6687 87
+ 1320 1330
+ 6689 2770
+ 6690 17
+ 1349 1345
+ 6692 2762
+ 6693 94
= 6691 6694
+ 1337 6601
+ 1340 6603
+ 6696 6697
+ 6698 2770
+ 6699 1
* 1077 684
+ 1323 6701
* 684 1077
+ 6703 1322
+ 6702 6704
+ 6705 2762
+ 6706 5
= 6700 6707
imp 6708 87
imp 6695 6709
imp 6710 87
+ 1367 1384
+ 6712 2810
+ 6713 390
+ 1359 1375
+ 6715 2805
+ 6716 374
= 6714 6717
+ 1388 1361
+ 2795 6719
+ 6720 2810
+ 6721 391
+ 1379 1369
+ 2799 6723
+ 6724 2805
+ 6725 387
= 6722 6726
imp 6727 87
imp 6718 6728
imp 6729 87
imp 6730 87
imp 6711 6731
imp 6732 87
imp 6733 87
all 6734
imp 6735 87
imp 6736 87
all 6737
imp 6738 87
imp 6739 87
all 6740
imp 6741 87
imp 6742 87
all 6743
imp 6744 87
+ 533 1081
+ 540 1077
= 6746 6747
+ 544 684
+ 547 1084
= 6749 6750
imp 6751 87
imp 6748 6752
imp 6753 87
imp 6754 87
all 6755
imp 6756 87
imp 6757 87
all 6758
imp 6759 87
imp 6760 87
all 6761
imp 6762 87
imp 6763 87
all 6764
imp 6765 87
imp 6745 6766
imp 6688 6767
all 6768
all 6769
+ 533 1077
+ 540 1074
= 6771 6772
+ 544 1084
+ 547 1081
= 6774 6775
imp 6776 87
imp 6773 6777
imp 6778 87
imp 6779 87
all 6780
imp 6781 87
imp 6782 87
all 6783
imp 6784 87
imp 6785 87
all 6786
imp 6787 87
imp 6788 87
all 6789
imp 6790 87
imp 1411 6791
imp 607 6792
all 6793
all 6794
all 6795
+ 1229 1319
+ 2937 2935
+ 6797 6798
+ 6799 17
* 1074 1080
+ 6801 1110
+ 1320 812
+ 6802 6803
+ 6804 94
= 6800 6805
* 1074 375
+ 1102 6807
* 1077 1080
* 375 1074
+ 6809 6810
+ 6808 6811
+ 6812 6798
+ 6813 1
* 1080 375
+ 1328 6815
* 375 1080
+ 6817 1327
+ 6816 6818
+ 6819 6803
+ 6820 5
= 6814 6821
imp 6822 87
imp 6806 6823
imp 6824 87
+ 1283 1366
+ 1379 843
+ 6826 6827
+ 6828 390
+ 1274 1358
+ 1388 851
+ 6830 6831
+ 6832 386
= 6829 6833
+ 1367 857
+ 1260 1387
+ 6835 6836
+ 6837 6827
+ 6838 391
+ 1359 866
+ 1268 1378
+ 6840 6841
+ 6842 6831
+ 6843 387
= 6839 6844
imp 6845 87
imp 6834 6846
imp 6847 87
imp 6848 87
imp 6825 6849
imp 6850 87
imp 6851 87
all 6852
imp 6853 87
imp 6854 87
all 6855
imp 6856 87
imp 6857 87
all 6858
imp 6859 87
imp 6860 87
all 6861
imp 6862 87
+ 533 1074
+ 540 1080
= 6864 6865
+ 547 1077
= 568 6867
imp 6868 87
imp 6866 6869
imp 6870 87
imp 6871 87
all 6872
imp 6873 87
imp 6874 87
all 6875
imp 6876 87
imp 6877 87
all 6878
imp 6879 87
imp 6880 87
all 6881
imp 6882 87
imp 6863 6883
imp 607 6884
all 6885
all 6886
all 6887
all 6888
+ 1230 805
+ 6890 17
+ 1222 813
+ 6892 94
= 6891 6893
* 1083 371
+ 6895 6815
* 371 1083
+ 6897 6817
+ 6896 6898
+ 6899 805
+ 6900 1
* 1080 371
* 1083 375
+ 6902 6903
* 375 1083
* 371 1080
+ 6905 6906
+ 6904 6907
+ 6908 813
+ 6909 5
= 6901 6910
imp 6911 87
imp 6894 6912
imp 6913 87
+ 1275 844
+ 6915 390
+ 1284 852
+ 6917 386
= 6916 6918
+ 858 1269
+ 6920 844
+ 6921 391
+ 867 1261
+ 6923 852
+ 6924 387
= 6922 6925
imp 6926 87
imp 6919 6927
imp 6928 87
imp 6929 87
imp 6914 6930
imp 6931 87
imp 6932 87
all 6933
imp 6934 87
imp 6935 87
all 6936
imp 6937 87
imp 6938 87
all 6939
imp 6940 87
imp 6941 87
all 6942
imp 6943 87
+ 533 1080
+ 540 1083
= 6945 6946
imp 6947 571
imp 6948 87
imp 6949 87
all 6950
imp 6951 87
imp 6952 87
all 6953
imp 6954 87
imp 6955 87
all 6956
imp 6957 87
imp 6958 87
all 6959
imp 6960 87
imp 6944 6961
imp 607 6962
all 6963
all 6964
all 6965
all 6966
all 6967
+ 1218 801
+ 6969 805
+ 6970 17
* 374 1076
* 1076 374
+ 6972 6973
+ 6974 813
+ 6975 94
= 6971 6976
* 1076 371
+ 6978 818
* 371 1076
+ 6980 821
+ 6979 6981
+ 6982 805
+ 6983 1
* 1076 375
+ 826 6985
* 375 1076
+ 6987 830
+ 6986 6988
+ 6989 813
+ 6990 5
= 6984 6991
imp 6992 87
imp 6977 6993
imp 6994 87
+ 1265 840
+ 6996 844
+ 6997 390
+ 1257 848
+ 6999 852
+ 7000 386
= 6998 7001
+ 1286 860
+ 858 7003
+ 7004 844
+ 7005 391
+ 1277 869
+ 867 7007
+ 7008 852
+ 7009 387
= 7006 7010
imp 7011 87
imp 7002 7012
imp 7013 87
imp 7014 87
imp 6995 7015
imp 7016 87
imp 7017 87
all 7018
imp 7019 87
imp 7020 87
all 7021
imp 7022 87
imp 7023 87
all 7024
imp 7025 87
imp 7026 87
all 7027
imp 7028 87
+ 540 1076
= 565 7030
imp 7031 571
imp 7032 87
imp 7033 87
all 7034
imp 7035 87
imp 7036 87
all 7037
imp 7038 87
imp 7039 87
all 7040
imp 7041 87
imp 7042 87
all 7043
imp 7044 87
imp 7029 7045
imp 607 7046
all 7047
all 7048
all 7049
all 7050
all 7051
all 7052
spec 901 370 2545
spec 7053 374 7054
spec 6968 371 7055
spec 6889 375 7056
spec 6796 94 7057
spec 6770 17 7058
spec 6672 5 7059
spec 6578 1 7060
mp 607 7061 2542
mp 1044 7062 2542
mp 3106 6478 7063
intro 7064
+ 3641 529
+ 7066 532
+ 7067 387
+ 4718 536
+ 7069 539
+ 7070 390
= 7068 7071
+ 532 7069
+ 7073 532
+ 7074 94
+ 539 7066
+ 7076 539
+ 7077 391
= 7075 7078
imp 7079 87
imp 7072 7080
imp 7081 87
imp 7082 87
all 7083
imp 7084 87
imp 7085 87
all 7086
imp 7087 87
imp 7088 87
all 7089
imp 7090 87
spec 605 386 2542
+ 4653 532
+ 7093 391
+ 4657 539
+ 7095 387
= 7094 7096
+ 532 4657
+ 7098 532
+ 7099 17
+ 539 4653
+ 7101 539
+ 7102 94
= 7100 7103
imp 7104 87
imp 7097 7105
imp 7106 87
imp 7107 87
all 7108
imp 7109 87
imp 7110 87
all 7111
imp 7112 87
spec 7089 390 2542
+ 3191 52
+ 4598 7115
+ 7116 94
+ 4502 48
+ 4602 7118
+ 7119 391
= 7117 7120
+ 7115 4602
+ 7122 7115
+ 7123 5
+ 7118 4598
+ 7125 7118
+ 7126 17
= 7124 7127
imp 7128 87
imp 7121 7129
imp 7130 87
imp 7131 87
all 7132
imp 7133 87
spec 7111 387 2542
spec 7132 391 2542
* 141 4549
+ 7137 4554
* 187 4560
+ 4568 7139
+ 7138 7140
* 187 5
+ 7142 48
+ 2497 7143
+ 7141 7144
* 141 4553
+ 4565 7146
* 187 4557
+ 7148 4561
+ 7147 7149
* 187 1
+ 531 7151
+ 2502 7152
+ 7150 7153
= 7145 7154
* 141 4557
+ 7156 4561
* 187 4549
+ 7158 4554
+ 7157 7159
+ 7160 7140
* 187 17
+ 528 7162
+ 2491 7163
+ 7164 7143
+ 7161 7165
* 141 4560
+ 4568 7167
* 187 4553
+ 4565 7169
+ 7168 7170
+ 7171 7149
* 187 94
+ 7173 536
+ 2488 7174
+ 7175 7152
+ 7172 7176
= 7166 7177
imp 7178 87
imp 7155 7179
imp 7180 87
* 141 4599
+ 7182 4604
* 187 4610
+ 4618 7184
+ 7183 7185
+ 7162 48
+ 3259 7187
+ 7186 7188
* 141 4603
+ 4615 7190
* 187 4607
+ 7192 4611
+ 7191 7193
+ 536 7151
+ 3263 7195
+ 7194 7196
= 7189 7197
* 141 4607
+ 7199 4611
* 187 4599
+ 7201 4604
+ 7200 7202
+ 7203 7185
+ 3222 7173
+ 3254 7205
+ 7206 7187
+ 7204 7207
* 141 4610
+ 4618 7209
* 187 4603
+ 4615 7211
+ 7210 7212
+ 7213 7193
* 187 391
+ 7215 528
+ 3251 7216
+ 7217 7195
+ 7214 7218
= 7208 7219
imp 7220 87
imp 7198 7221
imp 7222 87
+ 4599 94
+ 4603 391
= 7224 7225
+ 4610 17
= 6111 7227
imp 7228 87
imp 7226 7229
imp 7230 87
imp 7223 7231
imp 2076 7232
* 141 4654
+ 7234 4659
* 187 4665
+ 4673 7236
+ 7235 7237
+ 3230 7143
+ 7238 7239
* 141 4658
+ 4670 7241
* 187 4662
+ 7243 4666
+ 7242 7244
+ 3235 7152
+ 7245 7246
= 7240 7247
* 141 4662
+ 7249 4666
* 187 4654
+ 7251 4659
+ 7250 7252
+ 7253 7237
+ 3221 7215
+ 2491 7255
+ 7256 7143
+ 7254 7257
* 141 4665
+ 4673 7259
* 187 4658
+ 4670 7261
+ 7260 7262
+ 7263 7244
* 187 387
+ 7265 3222
+ 2488 7266
+ 7267 7152
+ 7264 7268
= 7258 7269
imp 7270 87
imp 7248 7271
imp 7272 87
+ 4654 391
+ 4658 387
= 7274 7275
+ 4662 1
+ 4665 5
= 7277 7278
imp 7279 87
imp 7276 7280
imp 7281 87
imp 7273 7282
imp 2076 7283
all 7284
* 141 4716
+ 7286 5762
* 187 4727
+ 4725 7288
+ 7287 7289
+ 3198 7143
+ 7290 7291
* 141 4720
+ 4717 7293
* 187 4724
+ 7295 5765
+ 7294 7296
+ 3203 7152
+ 7297 7298
= 7292 7299
* 141 4724
+ 7301 5765
* 187 4716
+ 7303 5762
+ 7302 7304
+ 7305 7289
+ 3191 7162
+ 2491 7307
+ 7308 7143
+ 7306 7309
* 141 4727
+ 4725 7311
* 187 4720
+ 4717 7313
+ 7312 7314
+ 7315 7296
* 187 390
+ 7317 536
+ 2488 7318
+ 7319 7152
+ 7316 7320
= 7310 7321
imp 7322 87
imp 7300 7323
imp 7324 87
+ 4720 390
= 6166 7326
+ 4724 1
+ 4727 5
= 7328 7329
imp 7330 87
imp 7327 7331
imp 7332 87
imp 7325 7333
imp 2076 7334
all 7335
all 7336
* 141 5804
+ 7338 5821
* 187 5815
+ 5813 7340
+ 7339 7341
+ 7342 7144
* 141 5808
+ 5805 7344
* 187 5812
+ 7346 5824
+ 7345 7347
+ 7348 7153
= 7343 7349
* 141 5812
+ 7351 5824
* 187 5804
+ 7353 5821
+ 7352 7354
+ 7355 7341
+ 7356 7165
* 141 5815
+ 5813 7358
* 187 5808
+ 5805 7360
+ 7359 7361
+ 7362 7347
+ 7363 7176
= 7357 7364
imp 7365 87
imp 7350 7366
imp 7367 87
+ 5804 17
+ 5808 94
= 7369 7370
+ 5812 1
+ 5815 5
= 7372 7373
imp 7374 87
imp 7371 7375
imp 7376 87
imp 7368 7377
imp 2076 7378
all 7379
all 7380
all 7381
* 141 5858
+ 7383 5874
+ 5866 7215
+ 7384 7385
+ 7386 7144
* 141 5861
+ 5859 7388
* 187 5865
+ 7390 3222
+ 7389 7391
+ 7392 7153
= 7387 7393
* 141 5865
+ 7395 3222
* 187 5858
+ 7397 5874
+ 7396 7398
+ 7399 7385
+ 7400 7165
+ 5866 3229
* 187 5861
+ 5859 7403
+ 7402 7404
+ 7405 7391
+ 7406 7176
= 7401 7407
imp 7408 87
imp 7394 7409
imp 7410 87
+ 5858 17
+ 5861 94
= 7412 7413
+ 5865 1
= 7415 636
imp 7416 87
imp 7414 7417
imp 7418 87
imp 7411 7419
imp 2076 7420
all 7421
all 7422
all 7423
all 7424
* 141 5907
+ 7426 5922
+ 7427 7255
+ 7428 7144
* 141 5909
+ 5908 7430
+ 7431 7266
+ 7432 7153
= 7429 7433
* 187 5907
+ 7435 5922
+ 3235 7436
+ 7437 7255
+ 7438 7165
* 187 5909
+ 5908 7440
+ 3230 7441
+ 7442 7266
+ 7443 7176
= 7439 7444
imp 7445 87
imp 7434 7446
imp 7447 87
+ 5907 17
+ 5909 94
= 7449 7450
imp 7451 658
imp 7452 87
imp 7448 7453
imp 2076 7454
all 7455
all 7456
all 7457
all 7458
all 7459
* 141 5948
+ 7461 3191
+ 7462 7255
+ 7463 7144
+ 5949 3202
+ 7465 7266
+ 7466 7153
= 7464 7467
* 187 5948
+ 7469 3191
+ 3235 7470
+ 7471 7255
+ 7472 7165
+ 5949 7317
+ 3230 7474
+ 7475 7266
+ 7476 7176
= 7473 7477
imp 7478 87
imp 7468 7479
imp 7480 87
+ 5948 17
= 7482 656
imp 7483 658
imp 7484 87
imp 7481 7485
imp 2076 7486
all 7487
all 7488
all 7489
all 7490
all 7491
all 7492
+ 3506 7255
+ 7494 7144
+ 3497 7266
+ 7496 7153
= 7495 7497
* 187 386
+ 7499 3191
+ 3235 7500
+ 7501 7255
+ 7502 7165
+ 3484 7317
+ 3230 7504
+ 7505 7266
+ 7506 7176
= 7503 7507
imp 7508 87
imp 7498 7509
imp 7510 87
imp 7511 660
imp 2076 7512
all 7513
all 7514
all 7515
all 7516
all 7517
all 7518
all 7519
= 2071 1885
imp 7521 87
imp 2070 7522
imp 7523 87
imp 7524 87
+ 405 7215
+ 3506 7526
+ 7142 1895
+ 2497 7528
+ 7527 7529
+ 7265 423
+ 3497 7531
+ 1902 7151
+ 2502 7533
+ 7532 7534
= 7530 7535
+ 7499 413
+ 3235 7537
+ 7538 7526
+ 475 7162
+ 2491 7540
+ 7541 7528
+ 7539 7542
+ 429 7317
+ 3230 7544
+ 7545 7531
+ 7173 462
+ 2488 7547
+ 7548 7533
+ 7546 7549
= 7543 7550
imp 7551 87
imp 7536 7552
imp 7553 87
imp 7554 660
imp 7525 7555
all 7556
all 7557
all 7558
all 7559
all 7560
all 7561
all 7562
all 7563
imp 2070 1887
imp 7565 87
imp 7566 87
+ 3506 407
+ 2497 1896
+ 7568 7569
+ 3497 424
+ 2502 1904
+ 7571 7572
= 7570 7573
+ 3235 414
+ 7575 407
+ 2491 477
+ 7577 1896
+ 7576 7578
+ 3230 431
+ 7580 424
+ 2488 463
+ 7582 1904
+ 7581 7583
= 7579 7584
imp 7585 87
imp 7574 7586
imp 7587 87
imp 7588 660
imp 7567 7589
all 7590
all 7591
all 7592
all 7593
all 7594
all 7595
all 7596
all 7597
all 7598
= 2068 1882
imp 7600 1887
imp 7601 87
imp 7602 87
+ 3505 403
+ 7604 407
+ 1891 2496
+ 7606 1896
+ 7605 7607
+ 419 3202
+ 7609 424
+ 2501 1900
+ 7611 1904
+ 7610 7612
= 7608 7613
+ 3234 410
+ 7615 414
+ 7616 407
+ 1908 306
+ 7618 477
+ 7619 1896
+ 7617 7620
+ 426 3229
+ 7622 431
+ 7623 424
+ 304 1915
+ 7625 463
+ 7626 1904
+ 7624 7627
= 7621 7628
imp 7629 87
imp 7614 7630
imp 7631 87
imp 7632 660
imp 7603 7633
all 7634
all 7635
all 7636
all 7637
all 7638
all 7639
all 7640
all 7641
all 7642
all 7643
spec 1936 141 2547
spec 7644 0 7645
spec 7599 187 7646
spec 7564 0 7647
spec 7520 4549 7648
spec 7493 4553 7649
spec 7460 4557 7650
spec 7425 4560 7651
spec 7382 94 7652
spec 7337 17 7653
spec 7285 5 7654
spec 7233 1 7655
mp 2076 7656 2542
+ 7153 7150
+ 7144 7141
= 7658 7659
+ 7176 7172
+ 7165 7161
= 7661 7662
imp 7663 87
imp 7660 7664
imp 7665 87
+ 536 7142
+ 3263 7667
+ 7668 7194
+ 7162 531
+ 3259 7670
+ 7671 7186
= 7669 7672
+ 3324 7216
+ 7674 7667
+ 7675 1
+ 3331 7205
+ 7677 7670
+ 7678 7204
= 7676 7679
imp 7680 87
imp 7673 7681
imp 7682 87
+ 7186 7671
+ 7194 7668
= 7684 7685
+ 7204 7678
+ 1 7675
= 7687 7688
imp 7689 87
imp 7686 7690
imp 7691 87
imp 7683 7692
+ 3235 7163
+ 7694 7245
+ 3230 7174
+ 7696 7238
= 7695 7697
+ 2502 7266
+ 7699 7163
+ 7700 1
+ 2497 7255
+ 7702 7174
+ 7703 5
= 7701 7704
imp 7705 87
imp 7698 7706
imp 7707 87
+ 7238 7696
+ 7245 7694
= 7709 7710
+ 5 7703
+ 1 7700
= 7712 7713
imp 7714 87
imp 7711 7715
imp 7716 87
imp 7708 7717
all 7718
+ 3450 7205
+ 7720 17
+ 3442 7216
+ 7722 7290
= 7721 7723
+ 7317 3221
+ 3263 7725
+ 7726 7205
+ 7727 1
+ 3191 7265
+ 3259 7729
+ 7730 7216
+ 7731 5
= 7728 7732
imp 7733 87
imp 7724 7734
imp 7735 87
+ 7290 7722
+ 17 7720
= 7737 7738
+ 5 7731
+ 1 7727
= 7740 7741
imp 7742 87
imp 7739 7743
imp 7744 87
imp 7736 7745
all 7746
all 7747
+ 7494 17
+ 7496 94
= 7749 7750
+ 7502 1
+ 7506 5
= 7752 7753
imp 7754 87
imp 7751 7755
imp 7756 87
+ 94 7496
+ 17 7494
= 7758 7759
+ 5 7506
+ 1 7502
= 7761 7762
imp 7763 87
imp 7760 7764
imp 7765 87
imp 7757 7766
all 7767
all 7768
all 7769
+ 3559 7729
+ 7771 17
+ 3554 7725
+ 7773 94
= 7772 7774
* 187 375
+ 7776 3484
+ 3450 7777
+ 7778 7729
+ 7779 1
= 7780 636
imp 7781 87
imp 7775 7782
imp 7783 87
+ 94 7773
+ 17 7771
= 7785 7786
+ 1 7779
= 785 7788
imp 7789 87
imp 7787 7790
imp 7791 87
imp 7784 7792
all 7793
all 7794
all 7795
all 7796
+ 3612 7504
+ 7798 17
+ 3607 7500
+ 7800 94
= 7799 7801
imp 7802 658
imp 7803 87
+ 94 7800
+ 17 7798
= 7805 7806
imp 7807 788
imp 7808 87
imp 7804 7809
all 7810
all 7811
all 7812
all 7813
all 7814
+ 3541 7499
+ 3658 7816
+ 7817 17
= 7818 656
imp 7819 658
imp 7820 87
+ 17 7817
= 782 7822
imp 7823 788
imp 7824 87
imp 7821 7825
all 7826
all 7827
all 7828
all 7829
all 7830
all 7831
spec 798 7153 2542
spec 7832 7144 7833
spec 7815 7176 7834
spec 7797 7165 7835
spec 7770 7141 7836
spec 7748 7150 7837
spec 7719 7161 7838
spec 7693 7172 7839
+ 684 7150
+ 686 7141
= 7841 7842
+ 691 7172
+ 689 7161
= 7844 7845
imp 7846 87
imp 7843 7847
imp 7848 87
+ 7153 686
+ 7144 684
= 7850 7851
+ 7176 689
+ 7165 691
= 7853 7854
imp 7855 87
imp 7852 7856
imp 7857 87
+ 7668 684
+ 7671 1084
= 7859 7860
+ 7675 691
+ 7678 686
= 7862 7863
imp 7864 87
imp 7861 7865
imp 7866 87
+ 1084 7194
+ 684 7186
= 7868 7869
+ 686 1
+ 691 7204
= 7871 7872
imp 7873 87
imp 7870 7874
imp 7875 87
imp 7876 7683
imp 7867 7877
+ 7694 1084
+ 7696 1081
= 7879 7880
+ 7700 686
+ 7703 684
= 7882 7883
imp 7884 87
imp 7881 7885
imp 7886 87
+ 1081 7245
+ 1084 7238
= 7888 7889
+ 684 1
+ 686 5
= 7891 7892
imp 7893 87
imp 7890 7894
imp 7895 87
imp 7896 7708
imp 7887 7897
all 7898
+ 7720 1081
+ 7722 1077
= 7900 7901
+ 7727 684
+ 7731 1084
= 7903 7904
imp 7905 87
imp 7902 7906
imp 7907 87
+ 1077 17
+ 1081 7290
= 7909 7910
+ 1084 1
+ 684 5
= 7912 7913
imp 7914 87
imp 7911 7915
imp 7916 87
imp 7917 7736
imp 7908 7918
all 7919
all 7920
+ 7494 1077
+ 7496 1074
= 7922 7923
+ 7502 1084
+ 7506 1081
= 7925 7926
imp 7927 87
imp 7924 7928
imp 7929 87
+ 1074 17
+ 1077 94
= 7931 7932
+ 1081 1
+ 1084 5
= 7934 7935
imp 7936 87
imp 7933 7937
imp 7938 87
imp 7939 7757
imp 7930 7940
all 7941
all 7942
all 7943
+ 7771 1074
+ 7773 1080
= 7945 7946
+ 7779 391
+ 3442 7816
+ 7949 7725
+ 7950 1077
= 7948 7951
imp 7952 87
imp 7947 7953
imp 7954 87
+ 1080 17
+ 1074 94
= 7956 7957
+ 1077 1
= 7959 636
imp 7960 87
imp 7958 7961
imp 7962 87
+ 7950 5
= 7780 7964
imp 7965 87
imp 7775 7966
imp 7967 87
imp 7963 7968
imp 7955 7969
all 7970
all 7971
all 7972
all 7973
+ 7798 1080
+ 7800 1083
= 7975 7976
* 187 371
+ 7978 3541
+ 3506 7979
+ 7980 7504
+ 7981 391
+ 3594 7776
+ 3497 7983
+ 7984 7500
+ 7985 387
= 7982 7986
imp 7987 87
imp 7977 7988
imp 7989 87
+ 1083 17
+ 1080 94
= 7991 7992
imp 7993 658
imp 7994 87
+ 7981 1
+ 7985 5
= 7996 7997
imp 7998 87
imp 7802 7999
imp 8000 87
imp 7995 8001
imp 7990 8002
all 8003
all 8004
all 8005
all 8006
all 8007
+ 7817 390
+ 3653 7777
+ 8010 1076
= 8009 8011
* 187 374
+ 8013 3594
+ 3559 8014
+ 8015 7816
+ 8016 391
+ 3641 7978
+ 3554 8018
+ 8019 7777
+ 8020 387
= 8017 8021
imp 8022 87
imp 8012 8023
imp 8024 87
+ 1076 17
= 8026 656
imp 8027 658
imp 8028 87
+ 8010 94
= 7818 8030
+ 8016 1
+ 8020 5
= 8032 8033
imp 8034 87
imp 8031 8035
imp 8036 87
imp 8029 8037
imp 8025 8038
all 8039
all 8040
all 8041
all 8042
all 8043
all 8044
+ 3699 7983
+ 8046 390
+ 3694 7979
+ 8048 386
= 8047 8049
* 187 370
+ 8051 3641
+ 3612 8052
+ 8053 7983
+ 8054 391
+ 3687 8013
+ 3607 8056
+ 8057 7979
+ 8058 387
= 8055 8059
imp 8060 87
imp 8050 8061
imp 8062 87
+ 8046 17
+ 8048 94
= 8064 8065
+ 8054 1
+ 8058 5
= 8067 8068
imp 8069 87
imp 8066 8070
imp 8071 87
imp 660 8072
imp 8063 8073
all 8074
all 8075
all 8076
all 8077
all 8078
all 8079
all 8080
+ 3786 8018
+ 8082 390
+ 3732 8014
+ 8084 386
= 8083 8085
* 187 689
+ 8087 3687
+ 3658 8088
+ 8089 8018
+ 8090 391
= 8091 650
imp 8092 87
imp 8086 8093
imp 8094 87
+ 8082 17
+ 8084 94
= 8096 8097
+ 8090 1
= 8099 665
imp 8100 87
imp 8098 8101
imp 8102 87
imp 660 8103
imp 8095 8104
all 8105
all 8106
all 8107
all 8108
all 8109
all 8110
all 8111
all 8112
* 141 691
+ 8114 3725
+ 8115 8056
+ 8116 390
+ 3758 3785
+ 8118 8052
+ 8119 386
= 8117 8120
imp 8121 652
imp 8122 87
+ 8116 17
+ 8119 94
= 8124 8125
imp 8126 667
imp 8127 87
imp 660 8128
imp 8123 8129
all 8130
all 8131
all 8132
all 8133
all 8134
all 8135
all 8136
all 8137
all 8138
* 141 686
+ 8140 3758
+ 3725 8051
+ 8141 8142
+ 8143 390
= 8144 647
imp 8145 652
imp 8146 87
+ 8143 17
= 8148 662
imp 8149 667
imp 8150 87
imp 660 8151
imp 8147 8152
all 8153
all 8154
all 8155
all 8156
all 8157
all 8158
all 8159
all 8160
all 8161
all 8162
spec 682 7153 2542
spec 8163 7144 8164
spec 8139 7176 8165
spec 8113 7165 8166
spec 8081 684 8167
spec 8045 686 8168
spec 8008 691 8169
spec 7974 689 8170
spec 7944 7141 8171
spec 7921 7150 8172
spec 7899 7161 8173
spec 7878 7172 8174
+ 1262 1077
+ 1270 1074
= 8176 8177
+ 1280 1084
+ 1289 1081
= 8179 8180
imp 8181 87
imp 8178 8182
imp 8183 87
imp 8184 87
imp 1255 8185
imp 8186 87
imp 8187 87
all 8188
imp 8189 87
imp 8190 87
all 8191
imp 8192 87
imp 8193 87
all 8194
imp 8195 87
imp 8196 87
all 8197
imp 8198 87
+ 5804 1077
+ 5808 1074
= 8200 8201
+ 5812 1084
+ 5815 1081
= 8203 8204
imp 8205 87
imp 8202 8206
imp 8207 87
+ 5858 1074
+ 5861 1080
= 8209 8210
+ 5865 1081
+ 5868 1077
= 8212 8213
imp 8214 87
imp 8211 8215
imp 8216 87
+ 6531 387
= 8218 6536
imp 8219 87
imp 6528 8220
imp 8221 87
imp 8222 87
imp 6521 8223
imp 8224 87
imp 8225 87
all 8226
imp 8227 87
imp 8228 87
all 8229
imp 8230 87
imp 8231 87
all 8232
imp 8233 87
imp 8234 87
all 8235
imp 8236 87
+ 1136 1217
+ 1247 1243
+ 8238 8239
+ 8240 17
* 1073 1125
+ 8242 1510
+ 1218 1228
+ 8243 8244
+ 8245 94
= 8241 8246
+ 1501 1234
* 1076 1125
+ 8249 1237
+ 8248 8250
+ 8251 8239
+ 8252 1
+ 1226 1481
* 1083 1125
+ 8255 1225
+ 8254 8256
+ 8257 8244
+ 8258 5
= 8253 8259
imp 8260 87
imp 8247 8261
imp 8262 87
+ 1190 1264
+ 1277 1267
+ 8264 8265
+ 8266 1074
+ 1181 1256
+ 1286 1259
+ 8268 8269
+ 8270 1080
= 8267 8271
+ 1265 1282
+ 1167 1285
+ 8273 8274
+ 8275 8265
+ 8276 391
+ 1257 1273
+ 1175 1276
+ 8278 8279
+ 8280 8269
+ 8281 1077
= 8277 8282
imp 8283 87
imp 8272 8284
imp 8285 87
imp 8286 87
imp 8263 8287
imp 8288 87
imp 8289 87
all 8290
imp 8291 87
imp 8292 87
all 8293
imp 8294 87
imp 8295 87
all 8296
imp 8297 87
imp 8298 87
all 8299
imp 8300 87
= 7676 7863
imp 8302 87
imp 7861 8303
imp 8304 87
imp 8301 8305
imp 8237 8306
imp 207 8307
imp 8217 8308
+ 5907 1080
+ 5909 1083
= 8310 8311
+ 5913 1077
+ 5916 1074
= 8313 8314
imp 8315 87
imp 8312 8316
imp 8317 87
+ 6625 390
+ 6628 386
= 8319 8320
imp 8321 87
imp 6623 8322
imp 8323 87
imp 8324 87
imp 6618 8325
imp 8326 87
imp 8327 87
all 8328
imp 8329 87
imp 8330 87
all 8331
imp 8332 87
imp 8333 87
all 8334
imp 8335 87
imp 8336 87
all 8337
imp 8338 87
+ 1137 1227
+ 8340 17
+ 1129 1219
+ 8342 94
= 8341 8343
* 1073 1126
+ 8345 8249
+ 1502 8346
+ 8347 1227
+ 8348 1
* 1076 1126
+ 8350 8242
+ 1512 8351
+ 8352 1219
+ 8353 5
= 8349 8354
imp 8355 87
imp 8344 8356
imp 8357 87
+ 1182 1287
+ 8359 1080
+ 1191 1278
+ 8361 1083
= 8360 8362
+ 1258 1176
+ 8364 1287
+ 8365 391
+ 1266 1168
+ 8367 1278
+ 8368 387
= 8366 8369
imp 8370 87
imp 8363 8371
imp 8372 87
imp 8373 87
imp 8358 8374
imp 8375 87
imp 8376 87
all 8377
imp 8378 87
imp 8379 87
all 8380
imp 8381 87
imp 8382 87
all 8383
imp 8384 87
imp 8385 87
all 8386
imp 8387 87
imp 7881 7706
imp 8389 87
imp 8388 8390
imp 8339 8391
imp 207 8392
imp 8318 8393
all 8394
+ 5948 1083
+ 5950 1076
= 8396 8397
+ 5954 1074
+ 5957 1080
= 8399 8400
imp 8401 87
imp 8398 8402
imp 8403 87
+ 6713 371
= 8405 6717
+ 6721 386
+ 6725 375
= 8407 8408
imp 8409 87
imp 8406 8410
imp 8411 87
imp 8412 87
imp 6711 8413
imp 8414 87
imp 8415 87
all 8416
imp 8417 87
imp 8418 87
all 8419
imp 8420 87
imp 8421 87
all 8422
imp 8423 87
imp 8424 87
all 8425
imp 8426 87
+ 1123 1135
+ 8428 8243
+ 8429 17
+ 1154 1150
+ 8431 8238
+ 8432 94
= 8430 8433
+ 1142 1500
+ 1145 8345
+ 8435 8436
+ 8437 8243
+ 8438 1
+ 1128 1487
* 1073 1122
+ 8441 1127
+ 8440 8442
+ 8443 8238
+ 8444 5
= 8439 8445
imp 8446 87
imp 8434 8447
imp 8448 87
+ 1172 1189
+ 8450 8279
+ 8451 390
+ 1164 1180
+ 8453 8274
+ 8454 1076
= 8452 8455
+ 1193 1166
+ 8264 8457
+ 8458 8279
+ 8459 391
+ 1184 1174
+ 8268 8461
+ 8462 8274
+ 8463 387
= 8460 8464
imp 8465 87
imp 8456 8466
imp 8467 87
imp 8468 87
imp 8449 8469
imp 8470 87
imp 8471 87
all 8472
imp 8473 87
imp 8474 87
all 8475
imp 8476 87
imp 8477 87
all 8478
imp 8479 87
imp 8480 87
all 8481
imp 8482 87
= 7721 7901
imp 8484 7734
imp 8485 87
imp 8483 8486
imp 8427 8487
imp 207 8488
imp 8404 8489
all 8490
all 8491
+ 1364 374
+ 1372 370
= 8493 8494
+ 1382 375
+ 1391 371
= 8496 8497
imp 8498 87
imp 8495 8499
imp 8500 87
imp 8501 87
imp 1357 8502
imp 8503 87
imp 8504 87
all 8505
imp 8506 87
imp 8507 87
all 8508
imp 8509 87
imp 8510 87
all 8511
imp 8512 87
imp 8513 87
all 8514
imp 8515 87
+ 1169 390
+ 1177 386
= 8517 8518
+ 1187 391
+ 1196 387
= 8520 8521
imp 8522 87
imp 8519 8523
imp 8524 87
imp 8525 87
imp 1162 8526
imp 8527 87
imp 8528 87
all 8529
imp 8530 87
imp 8531 87
all 8532
imp 8533 87
imp 8534 87
all 8535
imp 8536 87
imp 8537 87
all 8538
imp 8539 87
imp 8540 7757
imp 8516 8541
imp 207 8542
imp 5547 8543
all 8544
all 8545
all 8546
+ 5572 1083
= 8548 5582
imp 8549 87
imp 5580 8550
imp 8551 87
+ 6797 6692
+ 8553 17
+ 6802 6689
+ 8555 94
= 8554 8556
+ 1102 1336
+ 6809 1339
+ 8558 8559
+ 8560 6692
+ 8561 1
+ 1328 1082
* 1081 1080
+ 8564 1327
+ 8563 8565
+ 8566 6689
+ 8567 5
= 8562 8568
imp 8569 87
imp 8557 8570
imp 8571 87
+ 6826 6723
+ 8573 370
+ 6830 6719
+ 8575 689
= 8574 8576
+ 6712 6836
+ 8578 6723
+ 8579 375
+ 6715 6841
+ 8581 6719
+ 8582 374
= 8580 8583
imp 8584 87
imp 8577 8585
imp 8586 87
imp 8587 87
imp 8572 8588
imp 8589 87
imp 8590 87
all 8591
imp 8592 87
imp 8593 87
all 8594
imp 8595 87
imp 8596 87
all 8597
imp 8598 87
imp 8599 87
all 8600
imp 8601 87
* 1548 1548
+ 8603 1121
+ 8604 8431
+ 8605 17
* 1120 1548
* 1548 1120
+ 8607 8608
+ 8609 8428
+ 8610 94
= 8606 8611
* 1548 1122
+ 8613 1141
* 1122 1548
+ 8615 1144
+ 8614 8616
+ 8617 8431
+ 8618 1
* 1548 1126
+ 1133 8620
* 1126 1548
+ 8622 1132
+ 8621 8623
+ 8624 8428
+ 8625 5
= 8619 8626
imp 8627 87
imp 8612 8628
imp 8629 87
* 94 1548
+ 8631 1171
+ 8632 8461
+ 8633 390
* 17 1548
+ 8635 1163
+ 8636 8457
+ 8637 386
= 8634 8638
* 5 1548
+ 8640 1192
+ 8450 8641
+ 8642 8461
+ 8643 391
* 1 1548
+ 8645 1183
+ 8453 8646
+ 8647 8457
+ 8648 387
= 8644 8649
imp 8650 87
imp 8639 8651
imp 8652 87
imp 8653 87
imp 8630 8654
imp 8655 87
imp 8656 87
all 8657
imp 8658 87
imp 8659 87
all 8660
imp 8661 87
imp 8662 87
all 8663
imp 8664 87
imp 8665 87
all 8666
imp 8667 87
+ 3191 7215
+ 3559 8669
+ 8670 17
+ 7317 3222
+ 3554 8672
+ 8673 94
= 8671 8674
+ 3930 7777
+ 8676 8669
+ 8677 1
+ 3933 7816
+ 8679 8672
+ 8680 5
= 8678 8681
imp 8682 87
imp 8675 8683
imp 8684 87
imp 8668 8685
imp 8602 8686
imp 207 8687
imp 8552 8688
all 8689
all 8690
all 8691
all 8692
+ 5602 1076
+ 5599 1073
= 8694 8695
imp 8696 87
imp 5610 8697
imp 8698 87
+ 1230 1329
+ 8700 17
+ 1222 1321
+ 8702 94
= 8701 8703
* 1074 1083
+ 8705 6809
+ 1103 8706
+ 8707 1329
+ 8708 1
* 1077 1083
+ 8710 6801
+ 1112 8711
+ 8712 1321
+ 8713 5
= 8709 8714
imp 8715 87
imp 8704 8716
imp 8717 87
+ 1275 1389
+ 8719 689
+ 1284 1380
+ 8721 691
= 8720 8722
+ 1360 1269
+ 8724 1389
+ 8725 375
+ 1368 1261
+ 8727 1380
+ 8728 371
= 8726 8729
imp 8730 87
imp 8723 8731
imp 8732 87
imp 8733 87
imp 8718 8734
imp 8735 87
imp 8736 87
all 8737
imp 8738 87
imp 8739 87
all 8740
imp 8741 87
imp 8742 87
all 8743
imp 8744 87
imp 8745 87
all 8746
imp 8747 87
* 1558 1558
+ 8749 8603
+ 8750 1134
+ 8751 17
* 1548 1558
* 1558 1548
+ 8753 8754
+ 8755 1124
+ 8756 94
= 8752 8757
* 1558 1120
+ 8759 8613
* 1120 1558
+ 8761 8615
+ 8760 8762
+ 8763 1134
+ 8764 1
* 1558 1122
+ 8608 8766
* 1122 1558
+ 8768 8607
+ 8767 8769
+ 8770 1124
+ 8771 5
= 8765 8772
imp 8773 87
imp 8758 8774
imp 8775 87
* 94 1558
+ 8777 8635
+ 8778 1194
+ 8779 390
* 17 1558
+ 8781 8631
+ 8782 1185
+ 8783 386
= 8780 8784
* 5 1558
+ 8786 8645
+ 1165 8787
+ 8788 1194
+ 8789 391
* 1 1558
+ 8791 8640
+ 1173 8792
+ 8793 1185
+ 8794 387
= 8790 8795
imp 8796 87
imp 8785 8797
imp 8798 87
imp 8799 87
imp 8776 8800
imp 8801 87
imp 8802 87
all 8803
imp 8804 87
imp 8805 87
all 8806
imp 8807 87
imp 8808 87
all 8809
imp 8810 87
imp 8811 87
all 8812
imp 8813 87
+ 3612 7255
+ 8815 17
+ 3607 7266
+ 8817 94
= 8816 8818
+ 3235 7979
+ 8820 7255
+ 8821 1
+ 3230 7983
+ 8823 7266
+ 8824 5
= 8822 8825
imp 8826 87
imp 8819 8827
imp 8828 87
imp 8814 8829
imp 8748 8830
imp 207 8831
imp 8699 8832
all 8833
all 8834
all 8835
all 8836
all 8837
+ 5626 1126
= 8839 5640
+ 5633 1073
+ 5630 1125
= 8841 8842
imp 8843 87
imp 8840 8844
imp 8845 87
+ 8244 6802
+ 8847 17
+ 8239 6797
+ 8849 94
= 8848 8850
+ 1235 1101
+ 1238 8705
+ 8852 8853
+ 8854 6802
+ 8855 1
+ 1221 1089
* 1074 1076
+ 8858 1220
+ 8857 8859
+ 8860 6797
+ 8861 5
= 8856 8862
imp 8863 87
imp 8851 8864
imp 8865 87
+ 8273 6841
+ 8867 374
+ 8278 6836
+ 8869 686
= 8868 8870
+ 6826 8269
+ 8872 6841
+ 8873 375
+ 6830 8265
+ 8875 6836
+ 8876 371
= 8874 8877
imp 8878 87
imp 8871 8879
imp 8880 87
imp 8881 87
imp 8866 8882
imp 8883 87
imp 8884 87
all 8885
imp 8886 87
imp 8887 87
all 8888
imp 8889 87
imp 8890 87
all 8891
imp 8892 87
imp 8893 87
all 8894
imp 8895 87
* 1528 1528
+ 8897 8749
+ 8898 8609
+ 8899 17
* 1558 1528
* 1528 1558
+ 8901 8902
+ 8903 8604
+ 8904 94
= 8900 8905
* 1528 1548
+ 8907 8759
* 1548 1528
+ 8909 8761
+ 8908 8910
+ 8911 8609
+ 8912 1
* 1528 1120
+ 8754 8914
* 1120 1528
+ 8916 8753
+ 8915 8917
+ 8918 8604
+ 8919 5
= 8913 8920
imp 8921 87
imp 8906 8922
imp 8923 87
* 94 1528
+ 8925 8781
+ 8926 8646
+ 8927 390
* 17 1528
+ 8929 8777
+ 8930 8641
+ 8931 386
= 8928 8932
* 5 1528
+ 8934 8791
+ 8632 8935
+ 8936 8646
+ 8937 391
* 1 1528
+ 8939 8786
+ 8636 8940
+ 8941 8641
+ 8942 387
= 8938 8943
imp 8944 87
imp 8933 8945
imp 8946 87
imp 8947 87
imp 8924 8948
imp 8949 87
imp 8950 87
all 8951
imp 8952 87
imp 8953 87
all 8954
imp 8955 87
imp 8956 87
all 8957
imp 8958 87
imp 8959 87
all 8960
imp 8961 87
+ 3995 7255
+ 8963 17
+ 3991 7266
+ 8965 94
= 8964 8966
+ 8013 3191
+ 3235 8968
+ 8969 7255
+ 8970 1
+ 3641 7317
+ 3230 8972
+ 8973 7266
+ 8974 5
= 8971 8975
imp 8976 87
imp 8967 8977
imp 8978 87
imp 8962 8979
imp 8896 8980
imp 207 8981
imp 8846 8982
all 8983
all 8984
all 8985
all 8986
all 8987
all 8988
+ 5658 1122
+ 5654 1120
= 8990 8991
+ 5665 1125
+ 5662 1126
= 8993 8994
imp 8995 87
imp 8992 8996
imp 8997 87
* 1537 1537
+ 8999 8897
+ 9000 8755
+ 9001 17
* 1528 1537
* 1537 1528
+ 9003 9004
+ 9005 8750
+ 9006 94
= 9002 9007
* 1537 1558
+ 9009 8907
* 1558 1537
+ 9011 8909
+ 9010 9012
+ 9013 8755
+ 9014 1
* 1537 1548
+ 8902 9016
* 1548 1537
+ 9018 8901
+ 9017 9019
+ 9020 8750
+ 9021 5
= 9015 9022
imp 9023 87
imp 9008 9024
imp 9025 87
* 94 1537
+ 9027 8929
+ 9028 8792
+ 9029 390
* 17 1537
+ 9031 8925
+ 9032 8787
+ 9033 386
= 9030 9034
* 5 1537
+ 9036 8939
+ 8778 9037
+ 9038 8792
+ 9039 391
* 1 1537
+ 9041 8934
+ 8782 9042
+ 9043 8787
+ 9044 387
= 9040 9045
imp 9046 87
imp 9035 9047
imp 9048 87
imp 9049 87
imp 9026 9050
imp 9051 87
imp 9052 87
all 9053
imp 9054 87
imp 9055 87
all 9056
imp 9057 87
imp 9058 87
all 9059
imp 9060 87
imp 9061 87
all 9062
imp 9063 87
imp 9064 7757
imp 1309 9065
imp 207 9066
imp 8998 9067
all 9068
all 9069
all 9070
all 9071
all 9072
all 9073
all 9074
+ 5691 1120
+ 5687 1548
= 9076 9077
+ 5698 1126
+ 5621 5690
+ 9080 5621
+ 9081 1122
= 9079 9082
imp 9083 87
imp 9078 9084
imp 9085 87
+ 179 689
= 9087 188
imp 9088 87
imp 175 9089
imp 9090 87
imp 9091 87
imp 158 9092
imp 9093 87
imp 9094 87
all 9095
imp 9096 87
imp 9097 87
all 9098
imp 9099 87
imp 9100 87
all 9101
imp 9102 87
imp 9103 87
all 9104
imp 9105 87
+ 8266 374
+ 8270 370
= 9107 9108
+ 8276 375
+ 8281 371
= 9110 9111
imp 9112 87
imp 9109 9113
imp 9114 87
imp 9115 87
imp 8263 9116
imp 9117 87
imp 9118 87
all 9119
imp 9120 87
imp 9121 87
all 9122
imp 9123 87
imp 9124 87
all 9125
imp 9126 87
imp 9127 87
all 9128
imp 9129 87
+ 1628 8999
+ 9131 8903
+ 9132 17
* 1537 1617
* 1617 1537
+ 9134 9135
+ 9136 8898
+ 9137 94
= 9133 9138
* 1617 1528
+ 9140 9009
* 1528 1617
+ 9142 9011
+ 9141 9143
+ 9144 8903
+ 9145 1
* 1617 1558
+ 9004 9147
* 1558 1617
+ 9149 9003
+ 9148 9150
+ 9151 8898
+ 9152 5
= 9146 9153
imp 9154 87
imp 9139 9155
imp 9156 87
+ 1682 9031
+ 9158 8940
+ 9159 390
+ 1673 9027
+ 9161 8935
+ 9162 386
= 9160 9163
+ 1659 9041
+ 8926 9165
+ 9166 8940
+ 9167 391
+ 1667 9036
+ 8930 9169
+ 9170 8935
+ 9171 387
= 9168 9172
imp 9173 87
imp 9164 9174
imp 9175 87
imp 9176 87
imp 9157 9177
imp 9178 87
imp 9179 87
all 9180
imp 9181 87
imp 9182 87
all 9183
imp 9184 87
imp 9185 87
all 9186
imp 9187 87
imp 9188 87
all 9189
imp 9190 87
+ 7527 17
+ 7532 94
= 9192 9193
+ 7539 1
+ 7546 5
= 9195 9196
imp 9197 87
imp 9194 9198
imp 9199 87
imp 9191 9200
imp 9130 9201
imp 9106 9202
imp 9086 9203
all 9204
all 9205
all 9206
all 9207
all 9208
all 9209
all 9210
all 9211
+ 5729 1548
+ 5725 1558
= 9213 9214
+ 5657 5724
+ 9216 5657
+ 9217 1122
+ 5653 5728
+ 9219 5653
+ 9220 1120
= 9218 9221
imp 9222 87
imp 9215 9223
imp 9224 87
+ 184 691
= 9087 9226
imp 9227 87
imp 175 9228
imp 9229 87
imp 9230 87
imp 158 9231
imp 9232 87
imp 9233 87
all 9234
imp 9235 87
imp 9236 87
all 9237
imp 9238 87
imp 9239 87
all 9240
imp 9241 87
imp 9242 87
all 9243
imp 9244 87
+ 8359 374
+ 8361 370
= 9246 9247
+ 8365 375
+ 8368 371
= 9249 9250
imp 9251 87
imp 9248 9252
imp 9253 87
imp 9254 87
imp 8358 9255
imp 9256 87
imp 9257 87
all 9258
imp 9259 87
imp 9260 87
all 9261
imp 9262 87
imp 9263 87
all 9264
imp 9265 87
imp 9266 87
all 9267
imp 9268 87
+ 1629 9005
+ 9270 17
+ 1621 9000
+ 9272 94
= 9271 9273
* 1618 1537
+ 9275 9140
* 1537 1618
+ 9277 9142
+ 9276 9278
+ 9279 9005
+ 9280 1
* 1618 1528
+ 9135 9282
* 1528 1618
+ 9284 9134
+ 9283 9285
+ 9286 9000
+ 9287 5
= 9281 9288
imp 9289 87
imp 9274 9290
imp 9291 87
+ 1674 9042
+ 9293 390
+ 1683 9037
+ 9295 386
= 9294 9296
+ 9028 1668
+ 9298 9042
+ 9299 391
+ 9032 1660
+ 9301 9037
+ 9302 387
= 9300 9303
imp 9304 87
imp 9297 9305
imp 9306 87
imp 9307 87
imp 9292 9308
imp 9309 87
imp 9310 87
all 9311
imp 9312 87
imp 9313 87
all 9314
imp 9315 87
imp 9316 87
all 9317
imp 9318 87
imp 9319 87
all 9320
imp 9321 87
+ 7568 17
+ 7571 94
= 9323 9324
+ 7576 1
+ 7581 5
= 9326 9327
imp 9328 87
imp 9325 9329
imp 9330 87
imp 9322 9331
imp 9269 9332
imp 9245 9333
imp 9225 9334
all 9335
all 9336
all 9337
all 9338
all 9339
all 9340
all 9341
all 9342
all 9343
+ 5770 1558
* 51 1076
+ 9346 5727
+ 9347 5686
+ 9348 1528
= 9345 9349
+ 5690 9347
+ 9351 5690
+ 9352 1120
+ 5686 5769
+ 9354 5686
+ 9355 1548
= 9353 9356
imp 9357 87
imp 9350 9358
imp 9359 87
+ 165 686
= 9361 174
imp 9362 9228
imp 9363 87
imp 9364 87
imp 158 9365
imp 9366 87
imp 9367 87
all 9368
imp 9369 87
imp 9370 87
all 9371
imp 9372 87
imp 9373 87
all 9374
imp 9375 87
imp 9376 87
all 9377
imp 9378 87
+ 8451 374
+ 8454 370
= 9380 9381
+ 8459 375
+ 8463 371
= 9383 9384
imp 9385 87
imp 9382 9386
imp 9387 87
imp 9388 87
imp 8449 9389
imp 9390 87
imp 9391 87
all 9392
imp 9393 87
imp 9394 87
all 9395
imp 9396 87
imp 9397 87
all 9398
imp 9399 87
imp 9400 87
all 9401
imp 9402 87
+ 1615 1627
+ 9404 9136
+ 9405 17
+ 1646 1642
+ 9407 9131
+ 9408 94
= 9406 9409
+ 1634 9275
+ 1637 9277
+ 9411 9412
+ 9413 9136
+ 9414 1
* 1614 1537
+ 1620 9416
* 1537 1614
+ 9418 1619
+ 9417 9419
+ 9420 9131
+ 9421 5
= 9415 9422
imp 9423 87
imp 9410 9424
imp 9425 87
+ 1664 1681
+ 9427 9169
+ 9428 390
+ 1656 1672
+ 9430 9165
+ 9431 386
= 9429 9432
+ 1685 1658
+ 9158 9434
+ 9435 9169
+ 9436 391
+ 1676 1666
+ 9161 9438
+ 9439 9165
+ 9440 387
= 9437 9441
imp 9442 87
imp 9433 9443
imp 9444 87
imp 9445 87
imp 9426 9446
imp 9447 87
imp 9448 87
all 9449
imp 9450 87
imp 9451 87
all 9452
imp 9453 87
imp 9454 87
all 9455
imp 9456 87
imp 9457 87
all 9458
imp 9459 87
+ 7605 17
+ 7610 94
= 9461 9462
+ 7617 1
+ 7624 5
= 9464 9465
imp 9466 87
imp 9463 9467
imp 9468 87
imp 9460 9469
imp 9403 9470
imp 9379 9471
imp 9360 9472
all 9473
all 9474
all 9475
all 9476
all 9477
all 9478
all 9479
all 9480
all 9481
all 9482
* 0 1073
+ 9484 9346
+ 9485 5728
+ 9486 1528
* 51 1073
+ 9488 5768
+ 9489 5724
+ 9490 1537
= 9487 9491
+ 5728 9489
+ 9493 5728
+ 9494 1548
+ 5724 9485
+ 9496 5724
+ 9497 1558
= 9495 9498
imp 9499 87
imp 9492 9500
imp 9501 87
+ 173 684
= 9361 9503
imp 9504 9228
imp 9505 87
imp 9506 87
imp 158 9507
imp 9508 87
imp 9509 87
all 9510
imp 9511 87
imp 9512 87
all 9513
imp 9514 87
imp 9515 87
all 9516
imp 9517 87
imp 9518 87
all 9519
imp 9520 87
+ 1169 374
+ 1177 370
= 9522 9523
+ 1187 375
+ 1196 371
= 9525 9526
imp 9527 87
imp 9524 9528
imp 9529 87
imp 9530 87
imp 1162 9531
imp 9532 87
imp 9533 87
all 9534
imp 9535 87
imp 9536 87
all 9537
imp 9538 87
imp 9539 87
all 9540
imp 9541 87
imp 9542 87
all 9543
imp 9544 87
imp 1708 1318
imp 9545 9546
imp 9521 9547
imp 9502 9548
all 9549
all 9550
all 9551
all 9552
all 9553
all 9554
all 9555
all 9556
all 9557
all 9558
all 9559
* 0 1125
+ 9561 9488
+ 9562 5769
+ 9563 1537
* 51 1125
+ 9565 9484
+ 9566 9347
+ 9567 1617
= 9564 9568
+ 5769 9566
+ 9570 5769
+ 9571 689
+ 9347 9562
+ 9573 9347
+ 9574 1528
= 9572 9575
imp 9576 87
imp 9569 9577
imp 9578 87
+ 8633 374
+ 8637 370
= 9580 9581
+ 8643 375
+ 8648 371
= 9583 9584
imp 9585 87
imp 9582 9586
imp 9587 87
imp 9588 87
imp 8630 9589
imp 9590 87
imp 9591 87
all 9592
imp 9593 87
imp 9594 87
all 9595
imp 9596 87
imp 9597 87
all 9598
imp 9599 87
imp 9600 87
all 9601
imp 9602 87
* 1505 1505
+ 9604 1613
* 1084 1614
* 1614 1084
+ 9606 9607
+ 9605 9608
+ 9609 17
* 1612 1505
+ 9611 1738
+ 1615 1331
+ 9612 9613
+ 9614 94
= 9610 9615
* 1612 1084
+ 1730 9617
* 1614 1505
* 1084 1612
+ 9619 9620
+ 9618 9621
+ 9622 9608
+ 9623 1
* 1505 1084
+ 1625 9625
* 1084 1505
+ 9627 1624
+ 9626 9628
+ 9629 9613
+ 9630 5
= 9624 9631
imp 9632 87
imp 9616 9633
imp 9634 87
* 94 1505
+ 9636 1663
+ 1676 1362
+ 9637 9638
+ 9639 390
* 17 1505
+ 9641 1655
+ 1685 1370
+ 9642 9643
+ 9644 386
= 9640 9645
+ 1664 1376
* 5 1505
+ 9648 1684
+ 9647 9649
+ 9650 9638
+ 9651 391
+ 1656 1385
* 1 1505
+ 9654 1675
+ 9653 9655
+ 9656 9643
+ 9657 387
= 9652 9658
imp 9659 87
imp 9646 9660
imp 9661 87
imp 9662 87
imp 9635 9663
imp 9664 87
imp 9665 87
all 9666
imp 9667 87
imp 9668 87
all 9669
imp 9670 87
imp 9671 87
all 9672
imp 9673 87
imp 9674 87
all 9675
imp 9676 87
imp 9677 1318
imp 9603 9678
imp 9521 9679
imp 9579 9680
all 9681
all 9682
all 9683
all 9684
all 9685
all 9686
all 9687
all 9688
all 9689
all 9690
all 9691
all 9692
* 0 1126
+ 9694 9565
+ 9695 9485
+ 9696 1617
* 51 1126
+ 9698 9561
+ 9699 9489
+ 9700 1618
= 9697 9701
+ 9485 9699
+ 9703 9485
+ 9704 689
+ 9489 9695
+ 9706 9489
+ 9707 691
= 9705 9708
imp 9709 87
imp 9702 9710
imp 9711 87
+ 8779 374
+ 8783 370
= 9713 9714
+ 8789 375
+ 8794 371
= 9716 9717
imp 9718 87
imp 9715 9719
imp 9720 87
imp 9721 87
imp 8776 9722
imp 9723 87
imp 9724 87
all 9725
imp 9726 87
imp 9727 87
all 9728
imp 9729 87
imp 9730 87
all 9731
imp 9732 87
imp 9733 87
all 9734
imp 9735 87
* 1515 1515
+ 9737 9604
+ 9738 1324
+ 9739 17
* 1505 1515
* 1515 1505
+ 9741 9742
+ 9743 1332
+ 9744 94
= 9740 9745
* 1515 1081
+ 9747 9625
* 1081 1515
+ 9749 9627
+ 9748 9750
+ 9751 1324
+ 9752 1
* 1505 1081
* 1515 1084
+ 9754 9755
* 1084 1515
* 1081 1505
+ 9757 9758
+ 9756 9759
+ 9760 1332
+ 9761 5
= 9753 9762
imp 9763 87
imp 9746 9764
imp 9765 87
* 94 1515
+ 9767 9641
+ 9768 1363
+ 9769 390
* 17 1515
+ 9771 9636
+ 9772 1371
+ 9773 386
= 9770 9774
* 5 1515
+ 9776 9654
+ 1377 9777
+ 9778 1363
+ 9779 391
* 1 1515
+ 9781 9648
+ 1386 9782
+ 9783 1371
+ 9784 387
= 9780 9785
imp 9786 87
imp 9775 9787
imp 9788 87
imp 9789 87
imp 9766 9790
imp 9791 87
imp 9792 87
all 9793
imp 9794 87
imp 9795 87
all 9796
imp 9797 87
imp 9798 87
all 9799
imp 9800 87
imp 9801 87
all 9802
imp 9803 87
imp 9804 1318
imp 9736 9805
imp 9521 9806
imp 9712 9807
all 9808
all 9809
all 9810
all 9811
all 9812
all 9813
all 9814
all 9815
all 9816
all 9817
all 9818
all 9819
all 9820
* 0 1122
+ 9822 9698
+ 9823 9562
+ 9824 686
* 51 1122
+ 9826 9694
+ 9827 9566
+ 9828 1614
= 9825 9829
+ 9562 9827
+ 9831 9562
+ 9832 689
+ 9566 9823
+ 9834 9566
+ 9835 691
= 9833 9836
imp 9837 87
imp 9830 9838
imp 9839 87
+ 8927 374
+ 8931 370
= 9841 9842
+ 8937 375
+ 8942 371
= 9844 9845
imp 9846 87
imp 9843 9847
imp 9848 87
imp 9849 87
imp 8924 9850
imp 9851 87
imp 9852 87
all 9853
imp 9854 87
imp 9855 87
all 9856
imp 9857 87
imp 9858 87
all 9859
imp 9860 87
imp 9861 87
all 9862
imp 9863 87
* 1485 1485
+ 9865 1320
+ 9866 1324
+ 9867 17
* 1077 1485
* 1485 1077
+ 9869 9870
+ 9871 1332
+ 9872 94
= 9868 9873
* 1485 1081
+ 9875 1337
* 1081 1485
+ 9877 1340
+ 9876 9878
+ 9879 1324
+ 9880 1
* 1485 1084
+ 1345 9882
* 1084 1485
+ 9884 1349
+ 9883 9885
+ 9886 1332
+ 9887 5
= 9881 9888
imp 9889 87
imp 9874 9890
imp 9891 87
* 94 1485
+ 9893 1359
+ 9894 1363
+ 9895 390
* 17 1485
+ 9897 1367
+ 9898 1371
+ 9899 386
= 9896 9900
* 5 1485
+ 9902 1379
+ 1377 9903
+ 9904 1363
+ 9905 391
* 1 1485
+ 9907 1388
+ 1386 9908
+ 9909 1371
+ 9910 387
= 9906 9911
imp 9912 87
imp 9901 9913
imp 9914 87
imp 9915 87
imp 9892 9916
imp 9917 87
imp 9918 87
all 9919
imp 9920 87
imp 9921 87
all 9922
imp 9923 87
imp 9924 87
all 9925
imp 9926 87
imp 9927 87
all 9928
imp 9929 87
imp 9930 1318
imp 9864 9931
imp 9521 9932
imp 9840 9933
all 9934
all 9935
all 9936
all 9937
all 9938
all 9939
all 9940
all 9941
all 9942
all 9943
all 9944
all 9945
all 9946
all 9947
* 0 1120
+ 9949 9826
+ 9950 9695
+ 9951 686
* 51 1120
+ 9953 9822
+ 9954 9699
+ 9955 684
= 9952 9956
+ 9695 9954
+ 9958 9695
+ 9959 689
+ 9699 9950
+ 9961 9699
+ 9962 691
= 9960 9963
imp 9964 87
imp 9957 9965
imp 9966 87
+ 9029 374
+ 9033 370
= 9968 9969
+ 9039 375
+ 9044 371
= 9971 9972
imp 9973 87
imp 9970 9974
imp 9975 87
imp 9976 87
imp 9026 9977
imp 9978 87
imp 9979 87
all 9980
imp 9981 87
imp 9982 87
all 9983
imp 9984 87
imp 9985 87
all 9986
imp 9987 87
imp 9988 87
all 9989
imp 9990 87
imp 9991 1440
imp 9521 9992
imp 9967 9993
all 9994
all 9995
all 9996
all 9997
all 9998
all 9999
all 10000
all 10001
all 10002
all 10003
all 10004
all 10005
all 10006
all 10007
all 10008
* 0 1548
+ 10010 9953
+ 9822 5557
+ 10011 10012
+ 10013 686
* 51 1548
+ 10015 9949
+ 9826 5562
+ 10016 10017
+ 10018 684
= 10014 10019
+ 10012 10016
+ 10021 10012
+ 10022 689
+ 10017 10011
+ 10024 10017
+ 10025 691
= 10023 10026
imp 10027 87
imp 10020 10028
imp 10029 87
* 1080 1528
* 1528 1080
+ 10031 10032
+ 9131 10033
+ 10034 17
+ 8897 1229
+ 9136 10036
+ 10037 94
= 10035 10038
* 1537 1080
+ 9140 10040
* 1080 1537
+ 9142 10042
+ 10041 10043
+ 10044 10033
+ 10045 1
* 1617 1080
+ 9004 10047
+ 1759 9003
+ 10048 10049
+ 10050 10036
+ 10051 5
= 10046 10052
imp 10053 87
imp 10039 10054
imp 10055 87
+ 8939 1260
+ 9158 10057
+ 10058 374
+ 8934 1268
+ 9161 10060
+ 10061 370
= 10059 10062
+ 8925 1274
+ 10064 9165
+ 10065 10057
+ 10066 375
+ 8929 1283
+ 10068 9169
+ 10069 10060
+ 10070 371
= 10067 10071
imp 10072 87
imp 10063 10073
imp 10074 87
imp 10075 87
imp 10056 10076
imp 10077 87
imp 10078 87
all 10079
imp 10080 87
imp 10081 87
all 10082
imp 10083 87
imp 10084 87
all 10085
imp 10086 87
imp 10087 87
all 10088
imp 10089 87
imp 10090 1440
imp 9521 10091
imp 10030 10092
all 10093
all 10094
all 10095
all 10096
all 10097
all 10098
all 10099
all 10100
all 10101
all 10102
all 10103
all 10104
all 10105
all 10106
all 10107
all 10108
* 0 1558
+ 10110 10015
+ 10111 5594
+ 10112 686
* 51 1558
+ 10114 10010
+ 10115 5590
+ 10116 684
= 10113 10117
+ 5594 10115
+ 10119 5594
+ 10120 689
+ 5590 10111
+ 10122 5590
+ 10123 691
= 10121 10124
imp 10125 87
imp 10118 10126
imp 10127 87
+ 1629 1222
+ 10129 17
+ 1621 1230
+ 10131 94
= 10130 10132
* 1618 1083
+ 10134 10047
+ 10135 1760
+ 10136 1222
+ 10137 1
* 1617 1083
* 1618 1080
+ 10139 10140
+ 10141 1775
+ 10142 1230
+ 10143 5
= 10138 10144
imp 10145 87
imp 10133 10146
imp 10147 87
+ 1674 1261
+ 10149 374
+ 1683 1269
+ 10151 370
= 10150 10152
+ 1275 1668
+ 10154 1261
+ 10155 375
+ 1284 1660
+ 10157 1269
+ 10158 371
= 10156 10159
imp 10160 87
imp 10153 10161
imp 10162 87
imp 10163 87
imp 10148 10164
imp 10165 87
imp 10166 87
all 10167
imp 10168 87
imp 10169 87
all 10170
imp 10171 87
imp 10172 87
all 10173
imp 10174 87
imp 10175 87
all 10176
imp 10177 87
imp 10178 1440
imp 9521 10179
imp 10128 10180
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
all 10192
all 10193
all 10194
all 10195
all 10196
all 10197
* 0 1528
+ 10199 5620
+ 10200 5594
+ 10201 686
* 51 1528
+ 10203 5624
+ 10204 5590
+ 10205 684
= 10202 10206
+ 5594 10204
+ 10208 5594
+ 10209 689
+ 5590 10200
+ 10211 5590
+ 10212 691
= 10210 10213
imp 10214 87
imp 10207 10215
imp 10216 87
+ 1615 1218
+ 10218 1222
+ 10219 17
* 1614 1076
+ 1771 10221
+ 10222 1230
+ 10223 94
= 10220 10224
* 1614 1083
+ 10226 1235
+ 1791 1238
+ 10227 10228
+ 10229 1222
+ 10230 1
* 1614 1080
+ 1243 10232
+ 1808 1247
+ 10233 10234
+ 10235 1230
+ 10236 5
= 10231 10237
imp 10238 87
imp 10225 10239
imp 10240 87
+ 1664 1257
+ 10242 1261
+ 10243 374
+ 1656 1265
+ 10245 1269
+ 10246 370
= 10244 10247
+ 1685 1277
+ 1275 10249
+ 10250 1261
+ 10251 375
+ 1676 1286
+ 1284 10253
+ 10254 1269
+ 10255 371
= 10252 10256
imp 10257 87
imp 10248 10258
imp 10259 87
imp 10260 87
imp 10241 10261
imp 10262 87
imp 10263 87
all 10264
imp 10265 87
imp 10266 87
all 10267
imp 10268 87
imp 10269 87
all 10270
imp 10271 87
imp 10272 87
all 10273
imp 10274 87
imp 10275 1440
imp 9521 10276
imp 10217 10277
all 10278
all 10279
all 10280
all 10281
all 10282
all 10283
all 10284
all 10285
all 10286
all 10287
all 10288
all 10289
all 10290
all 10291
all 10292
all 10293
all 10294
all 10295
+ 5658 686
+ 5654 684
= 10297 10298
+ 5665 689
+ 5662 691
= 10300 10301
imp 10302 87
imp 10299 10303
imp 10304 87
imp 9521 1441
imp 10305 10306
all 10307
all 10308
all 10309
all 10310
all 10311
all 10312
all 10313
all 10314
all 10315
all 10316
all 10317
all 10318
all 10319
all 10320
all 10321
all 10322
all 10323
all 10324
all 10325
+ 1082 5557
+ 5657 10327
+ 10328 686
+ 5589 1093
+ 5653 10330
+ 10331 684
= 10329 10332
+ 5652 1102
+ 5594 10334
+ 10335 10327
+ 10336 689
+ 1110 5620
+ 5590 10338
+ 10339 10330
+ 10340 691
= 10337 10341
imp 10342 87
imp 10333 10343
imp 10344 87
* 1125 51
+ 10346 9565
+ 127 10347
+ 10348 17
+ 126 1136
+ 133 10350
+ 10351 94
= 10349 10352
+ 128 9565
+ 129 10346
+ 10354 10355
+ 10356 10347
+ 10357 1
+ 126 9561
* 1125 0
+ 10360 126
+ 10359 10361
+ 10362 10350
+ 10363 5
= 10358 10364
imp 10365 87
imp 10353 10366
imp 10367 87
+ 162 1167
+ 161 10369
+ 10370 686
+ 170 1175
+ 169 10372
+ 10373 684
= 10371 10374
+ 168 1181
+ 10376 177
+ 10377 10369
+ 10378 689
+ 160 1190
+ 10380 182
+ 10381 10372
+ 10382 691
= 10379 10383
imp 10384 87
imp 10375 10385
imp 10386 87
imp 10387 87
imp 10368 10388
imp 10389 87
imp 10390 87
all 10391
imp 10392 87
imp 10393 87
all 10394
imp 10395 87
imp 10396 87
all 10397
imp 10398 87
imp 10399 87
all 10400
imp 10401 87
imp 10402 1441
imp 10345 10403
all 10404
all 10405
all 10406
all 10407
all 10408
all 10409
all 10410
all 10411
all 10412
all 10413
all 10414
all 10415
all 10416
all 10417
all 10418
all 10419
all 10420
all 10421
all 10422
all 10423
+ 5657 1086
+ 10425 686
+ 5653 1094
+ 10427 684
= 10426 10428
+ 5594 1103
+ 10430 1086
+ 10431 689
+ 5590 1112
+ 10433 1094
+ 10434 691
= 10432 10435
imp 10436 87
imp 10429 10437
imp 10438 87
+ 127 1129
+ 10440 17
+ 133 1137
+ 10442 94
= 10441 10443
* 1126 0
+ 10445 10346
+ 9695 10446
+ 10447 1129
+ 10448 1
* 1126 51
+ 10360 10450
+ 9699 10451
+ 10452 1137
+ 10453 5
= 10449 10454
imp 10455 87
imp 10444 10456
imp 10457 87
+ 161 1168
+ 10459 686
+ 169 1176
+ 10461 684
= 10460 10462
+ 1182 177
+ 10464 1168
+ 10465 689
+ 1191 182
+ 10467 1176
+ 10468 691
= 10466 10469
imp 10470 87
imp 10463 10471
imp 10472 87
imp 10473 87
imp 10458 10474
imp 10475 87
imp 10476 87
all 10477
imp 10478 87
imp 10479 87
all 10480
imp 10481 87
imp 10482 87
all 10483
imp 10484 87
imp 10485 87
all 10486
imp 10487 87
imp 10488 1441
imp 10439 10489
all 10490
all 10491
all 10492
all 10493
all 10494
all 10495
all 10496
all 10497
all 10498
all 10499
all 10500
all 10501
all 10502
all 10503
all 10504
all 10505
all 10506
all 10507
all 10508
all 10509
all 10510
+ 5656 1078
+ 10512 1086
+ 10513 686
+ 1089 5624
+ 10515 1094
+ 10516 684
= 10514 10517
+ 5593 1099
+ 10519 1103
+ 10520 1086
+ 10521 689
+ 1107 5562
+ 10523 1112
+ 10524 1094
+ 10525 691
= 10522 10526
imp 10527 87
imp 10518 10528
imp 10529 87
+ 125 1123
+ 10531 1129
+ 10532 17
* 1122 0
+ 10534 9822
+ 10535 1137
+ 10536 94
= 10533 10537
+ 9694 1142
+ 10445 1145
+ 10539 10540
+ 10541 1129
+ 10542 1
+ 1150 9561
+ 10360 1154
+ 10544 10545
+ 10546 1137
+ 10547 5
= 10543 10548
imp 10549 87
imp 10538 10550
imp 10551 87
+ 159 1164
+ 10553 1168
+ 10554 686
+ 167 1172
+ 10556 1176
+ 10557 684
= 10555 10558
+ 163 1184
+ 1182 10560
+ 10561 1168
+ 10562 689
+ 171 1193
+ 1191 10564
+ 10565 1176
+ 10566 691
= 10563 10567
imp 10568 87
imp 10559 10569
imp 10570 87
imp 10571 87
imp 10552 10572
imp 10573 87
imp 10574 87
all 10575
imp 10576 87
imp 10577 87
all 10578
imp 10579 87
imp 10580 87
all 10581
imp 10582 87
imp 10583 87
all 10584
imp 10585 87
imp 10586 1441
imp 10530 10587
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
all 10601
all 10602
all 10603
all 10604
all 10605
all 10606
all 10607
all 10608
all 10609
spec 1466 0 2997
spec 10610 51 10611
spec 10511 51 10612
spec 10424 0 10613
spec 10326 370 10614
spec 10296 374 10615
spec 10198 371 10616
spec 10109 375 10617
spec 10009 1074 10618
spec 9948 1077 10619
spec 9821 1081 10620
spec 9693 1084 10621
spec 9560 141 10622
spec 9483 0 10623
spec 9344 187 10624
spec 9212 0 10625
spec 9075 94 10626
spec 8989 17 10627
spec 8838 5 10628
spec 8693 1 10629
spec 8547 684 10630
spec 8492 686 10631
spec 8395 691 10632
spec 8309 689 10633
mp 8208 10634 2542
mp 207 10635 2542
mp 1044 10636 2542
mp 8199 10637 2542
mp 7858 8175 10638
* 215 390
+ 3484 10640
* 215 387
+ 10642 3222
+ 10641 10643
+ 10644 7150
* 215 386
+ 10646 3191
* 215 391
+ 3221 10648
+ 10647 10649
+ 10650 7141
= 10645 10651
+ 10649 10641
+ 10653 10643
+ 10654 7172
+ 10643 10647
+ 10656 10649
+ 10657 7161
= 10655 10658
imp 10659 87
imp 10652 10660
imp 10661 87
+ 684 10650
+ 686 10644
= 10663 10664
+ 691 10657
+ 689 10654
= 10666 10667
imp 10668 87
imp 10665 10669
imp 10670 87
* 215 375
+ 10672 3484
+ 3191 10642
+ 10673 10674
+ 1084 10675
+ 3541 10646
+ 10640 3221
+ 10677 10678
+ 684 10679
= 10676 10680
+ 10678 10673
+ 10682 10674
+ 686 10683
+ 10674 10677
+ 10685 10678
+ 691 10686
= 10684 10687
imp 10688 87
imp 10681 10689
imp 10690 87
+ 10679 7194
+ 10675 7186
= 10692 10693
+ 10686 1
+ 10683 7204
= 10695 10696
imp 10697 87
imp 10694 10698
imp 10699 87
imp 10700 7876
imp 10691 10701
* 215 371
+ 10703 3541
+ 10704 10641
+ 1081 10705
+ 3594 10672
+ 10707 10647
+ 1084 10708
= 10706 10709
+ 10647 10704
+ 10711 10641
+ 684 10712
+ 10641 10707
+ 10714 10647
+ 686 10715
= 10713 10716
imp 10717 87
imp 10710 10718
imp 10719 87
+ 10708 7245
+ 10705 7238
= 10721 10722
+ 10715 1
+ 10712 5
= 10724 10725
imp 10726 87
imp 10723 10727
imp 10728 87
imp 10729 7896
imp 10720 10730
all 10731
* 215 374
+ 10733 3594
+ 10734 10677
+ 1077 10735
+ 3641 10703
+ 10737 10673
+ 1081 10738
= 10736 10739
+ 10673 10734
+ 10741 10677
+ 1084 10742
+ 10677 10737
+ 10744 10673
+ 684 10745
= 10743 10746
imp 10747 87
imp 10740 10748
imp 10749 87
+ 10738 17
+ 10735 7290
= 10751 10752
+ 10745 1
+ 10742 5
= 10754 10755
imp 10756 87
imp 10753 10757
imp 10758 87
imp 10759 7917
imp 10750 10760
all 10761
all 10762
* 215 370
+ 10764 3641
+ 10765 10707
+ 1074 10766
+ 3687 10733
+ 10768 10704
+ 1077 10769
= 10767 10770
+ 10704 10765
+ 10772 10707
+ 1081 10773
+ 10707 10768
+ 10775 10704
+ 1084 10776
= 10774 10777
imp 10778 87
imp 10771 10779
imp 10780 87
+ 10769 17
+ 10766 94
= 10782 10783
+ 10776 1
+ 10773 5
= 10785 10786
imp 10787 87
imp 10784 10788
imp 10789 87
imp 10790 7939
imp 10781 10791
all 10792
all 10793
all 10794
* 215 689
+ 10796 3687
+ 10797 10737
+ 1080 10798
+ 3725 10764
+ 10800 10734
+ 1074 10801
= 10799 10802
+ 1077 391
+ 10737 10800
+ 10805 10734
+ 1081 10806
= 10804 10807
imp 10808 87
imp 10803 10809
imp 10810 87
+ 10801 17
+ 10798 94
= 10812 10813
+ 10806 1
= 10815 636
imp 10816 87
imp 10814 10817
imp 10818 87
+ 1081 5
= 7959 10820
imp 10821 87
imp 7958 10822
imp 10823 87
imp 10819 10824
imp 10811 10825
all 10826
all 10827
all 10828
all 10829
* 215 691
+ 10831 3725
+ 10832 10768
+ 1083 10833
+ 3758 10796
+ 10835 10765
+ 1080 10836
= 10834 10837
+ 1074 391
+ 1077 387
= 10839 10840
imp 10841 87
imp 10838 10842
imp 10843 87
+ 10836 17
+ 10833 94
= 10845 10846
imp 10847 658
imp 10848 87
+ 1074 1
+ 1077 5
= 10850 10851
imp 10852 87
imp 7993 10853
imp 10854 87
imp 10849 10855
imp 10844 10856
all 10857
all 10858
all 10859
all 10860
all 10861
+ 1076 390
+ 3783 10831
+ 10864 10797
+ 1083 10865
= 10863 10866
+ 1080 391
+ 1074 387
= 10868 10869
imp 10870 87
imp 10867 10871
imp 10872 87
+ 10865 17
= 10874 656
imp 10875 658
imp 10876 87
+ 1083 94
= 8026 10878
+ 1080 1
+ 1074 5
= 10880 10881
imp 10882 87
imp 10879 10883
imp 10884 87
imp 10877 10885
imp 10873 10886
all 10887
all 10888
all 10889
all 10890
all 10891
all 10892
+ 1073 390
+ 1076 386
= 10894 10895
+ 1083 391
+ 1080 387
= 10897 10898
imp 10899 87
imp 10896 10900
imp 10901 87
+ 1073 17
+ 1076 94
= 10903 10904
+ 1083 1
+ 1080 5
= 10906 10907
imp 10908 87
imp 10905 10909
imp 10910 87
imp 660 10911
imp 10902 10912
all 10913
all 10914
all 10915
all 10916
all 10917
all 10918
all 10919
+ 1125 390
+ 1073 386
= 10921 10922
+ 1076 391
= 10924 650
imp 10925 87
imp 10923 10926
imp 10927 87
+ 1125 17
+ 1073 94
= 10929 10930
+ 1076 1
= 10932 665
imp 10933 87
imp 10931 10934
imp 10935 87
imp 660 10936
imp 10928 10937
all 10938
all 10939
all 10940
all 10941
all 10942
all 10943
all 10944
all 10945
+ 1126 390
+ 1125 386
= 10947 10948
imp 10949 652
imp 10950 87
+ 1126 17
+ 1125 94
= 10952 10953
imp 10954 667
imp 10955 87
imp 660 10956
imp 10951 10957
all 10958
all 10959
all 10960
all 10961
all 10962
all 10963
all 10964
all 10965
all 10966
+ 1122 390
= 10968 647
imp 10969 652
imp 10970 87
+ 1122 17
= 10972 662
imp 10973 667
imp 10974 87
imp 660 10975
imp 10971 10976
all 10977
all 10978
all 10979
all 10980
all 10981
all 10982
all 10983
all 10984
all 10985
all 10986
spec 682 684 2542
spec 10987 686 10988
spec 10967 691 10989
spec 10946 689 10990
spec 10920 10644 10991
spec 10893 10650 10992
spec 10862 10654 10993
spec 10830 10657 10994
spec 10795 7141 10995
spec 10763 7150 10996
spec 10732 7161 10997
spec 10702 7172 10998
+ 10644 686
+ 10650 684
= 11000 11001
+ 10654 689
+ 10657 691
= 11003 11004
imp 11005 87
imp 11002 11006
imp 11007 87
+ 10679 684
+ 10675 1084
= 11009 11010
+ 10683 686
= 10695 11012
imp 11013 87
imp 11011 11014
imp 11015 87
+ 1 10686
= 10684 11017
imp 11018 87
imp 10681 11019
imp 11020 87
imp 11016 11021
+ 10708 1084
+ 10705 1081
= 11023 11024
imp 11025 10727
imp 11026 87
+ 5 10712
+ 1 10715
= 11028 11029
imp 11030 87
imp 10710 11031
imp 11032 87
imp 11027 11033
all 11034
+ 10735 1077
= 10751 11036
imp 11037 10757
imp 11038 87
+ 17 10738
= 10736 11040
+ 5 10742
+ 1 10745
= 11042 11043
imp 11044 87
imp 11041 11045
imp 11046 87
imp 11039 11047
all 11048
all 11049
+ 94 10766
+ 17 10769
= 11051 11052
+ 5 10773
+ 1 10776
= 11054 11055
imp 11056 87
imp 11053 11057
imp 11058 87
imp 10790 11059
all 11060
all 11061
all 11062
+ 94 10798
+ 17 10801
= 11064 11065
+ 1 10806
= 785 11067
imp 11068 87
imp 11066 11069
imp 11070 87
imp 10819 11071
all 11072
all 11073
all 11074
all 11075
+ 94 10833
+ 17 10836
= 11077 11078
imp 11079 788
imp 11080 87
imp 10849 11081
all 11082
all 11083
all 11084
all 11085
all 11086
+ 17 10865
= 782 11088
imp 11089 788
imp 11090 87
imp 10877 11091
all 11092
all 11093
all 11094
all 11095
all 11096
all 11097
spec 798 10644 2542
spec 11098 10650 11099
spec 11087 10654 11100
spec 11076 10657 11101
spec 11063 684 11102
spec 11050 686 11103
spec 11035 691 11104
spec 11022 689 11105
mp 11008 11106 2542
mp 10671 10999 11107
* 2168 386
* 2174 390
+ 11109 11110
* 2185 387
* 2180 391
+ 11112 11113
+ 11111 11114
+ 11115 7150
* 2174 386
* 2168 390
+ 11117 11118
* 2180 387
* 2185 391
+ 11120 11121
+ 11119 11122
+ 11123 7141
= 11116 11124
* 2168 387
* 2174 391
+ 11126 11127
* 2180 386
* 2185 390
+ 11129 11130
+ 11128 11131
+ 11132 11114
+ 11133 7172
* 2174 387
* 2168 391
+ 11135 11136
* 2185 386
* 2180 390
+ 11138 11139
+ 11137 11140
+ 11141 11122
+ 11142 7161
= 11134 11143
imp 11144 87
imp 11125 11145
imp 11146 87
+ 10644 11123
+ 10650 11115
= 11148 11149
+ 10654 11142
+ 10657 11133
= 11151 11152
imp 11153 87
imp 11150 11154
imp 11155 87
* 2174 375
+ 11157 11109
+ 11139 11112
+ 11158 11159
+ 10679 11160
* 2168 375
+ 11162 11117
+ 11130 11120
+ 11163 11164
+ 10675 11165
= 11161 11166
+ 11110 11126
* 2185 375
+ 11169 11129
+ 11168 11170
+ 11171 11159
+ 10686 11172
+ 11118 11135
* 2180 375
+ 11175 11138
+ 11174 11176
+ 11177 11164
+ 10683 11178
= 11173 11179
imp 11180 87
imp 11167 11181
imp 11182 87
+ 11165 7194
+ 11160 7186
= 11184 11185
+ 11178 1
+ 11172 7204
= 11187 11188
imp 11189 87
imp 11186 11190
imp 11191 87
imp 11192 10700
imp 11183 11193
* 2174 371
+ 11195 11162
+ 11196 11131
+ 10708 11197
* 2168 371
+ 11199 11157
+ 11200 11140
+ 10705 11201
= 11198 11202
* 2185 371
+ 11204 11175
+ 11119 11205
+ 11206 11131
+ 10715 11207
* 2180 371
+ 11209 11169
+ 11111 11210
+ 11211 11140
+ 10712 11212
= 11208 11213
imp 11214 87
imp 11203 11215
imp 11216 87
+ 11201 7245
+ 11197 7238
= 11218 11219
+ 11212 1
+ 11207 5
= 11221 11222
imp 11223 87
imp 11220 11224
imp 11225 87
imp 11226 10729
imp 11217 11227
all 11228
* 2174 374
+ 11230 11199
+ 11231 11176
+ 10738 11232
* 2168 374
+ 11234 11195
+ 11235 11170
+ 10735 11236
= 11233 11237
* 2185 374
+ 11239 11209
+ 11158 11240
+ 11241 11176
+ 10745 11242
* 2180 374
+ 11244 11204
+ 11163 11245
+ 11246 11170
+ 10742 11247
= 11243 11248
imp 11249 87
imp 11238 11250
imp 11251 87
+ 11236 17
+ 11232 7290
= 11253 11254
+ 11247 1
+ 11242 5
= 11256 11257
imp 11258 87
imp 11255 11259
imp 11260 87
imp 11261 10759
imp 11252 11262
all 11263
all 11264
* 2174 370
+ 11266 11234
+ 11267 11210
+ 10769 11268
* 2168 370
+ 11270 11230
+ 11271 11205
+ 10766 11272
= 11269 11273
* 2185 370
+ 11275 11244
+ 11196 11276
+ 11277 11210
+ 10776 11278
* 2180 370
+ 11280 11239
+ 11200 11281
+ 11282 11205
+ 10773 11283
= 11279 11284
imp 11285 87
imp 11274 11286
imp 11287 87
+ 11272 17
+ 11268 94
= 11289 11290
+ 11283 1
+ 11278 5
= 11292 11293
imp 11294 87
imp 11291 11295
imp 11296 87
imp 11297 10790
imp 11288 11298
all 11299
all 11300
all 11301
* 2174 689
+ 11303 11270
+ 11304 11245
+ 10801 11305
* 2168 689
+ 11307 11266
+ 11308 11240
+ 10798 11309
= 11306 11310
+ 10806 391
+ 10734 10797
+ 11313 10737
* 2180 689
+ 11315 11275
+ 11235 11316
+ 11317 11240
+ 11314 11318
= 11312 11319
imp 11320 87
imp 11311 11321
imp 11322 87
+ 11309 17
+ 11305 94
= 11324 11325
+ 11318 1
= 11327 636
imp 11328 87
imp 11326 11329
imp 11330 87
+ 11314 5
= 10815 11332
imp 11333 87
imp 10814 11334
imp 11335 87
imp 11331 11336
imp 11323 11337
all 11338
all 11339
all 11340
all 11341
* 2174 691
+ 11343 11307
+ 11344 11281
+ 10836 11345
* 2168 691
+ 11347 11303
+ 11348 11276
+ 10833 11349
= 11346 11350
+ 10768 10835
+ 11352 10765
+ 11353 391
+ 10765 10832
+ 11355 10768
+ 11356 387
= 11354 11357
imp 11358 87
imp 11351 11359
imp 11360 87
+ 11349 17
+ 11345 94
= 11362 11363
imp 11364 658
imp 11365 87
+ 11353 1
+ 11356 5
= 11367 11368
imp 11369 87
imp 10847 11370
imp 11371 87
imp 11366 11372
imp 11361 11373
all 11374
all 11375
all 11376
all 11377
all 11378
+ 10865 390
* 215 686
+ 11381 3758
+ 11382 10800
* 2168 686
+ 11384 11343
* 2185 689
+ 11386 11280
+ 11385 11387
+ 11383 11388
= 11380 11389
+ 10800 10864
+ 11391 10797
+ 11392 391
+ 10797 11382
+ 11394 10800
+ 11395 387
= 11393 11396
imp 11397 87
imp 11390 11398
imp 11399 87
+ 11388 17
= 11401 656
imp 11402 658
imp 11403 87
+ 11383 94
= 10874 11405
+ 11392 1
+ 11395 5
= 11407 11408
imp 11409 87
imp 11406 11410
imp 11411 87
imp 11404 11412
imp 11400 11413
all 11414
all 11415
all 11416
all 11417
all 11418
all 11419
+ 5524 11381
+ 11421 10832
+ 11422 390
* 215 684
+ 11424 3783
+ 11425 10835
+ 11426 386
= 11423 11427
+ 10835 11421
+ 11429 10832
+ 11430 391
+ 10832 11425
+ 11432 10835
+ 11433 387
= 11431 11434
imp 11435 87
imp 11428 11436
imp 11437 87
+ 11422 17
+ 11426 94
= 11439 11440
+ 11430 1
+ 11433 5
= 11442 11443
imp 11444 87
imp 11441 11445
imp 11446 87
imp 660 11447
imp 11438 11448
all 11449
all 11450
all 11451
all 11452
all 11453
all 11454
all 11455
+ 5562 11424
+ 11457 11382
+ 11458 390
* 215 1084
+ 11460 5524
+ 11461 10864
+ 11462 386
= 11459 11463
+ 10864 11457
+ 11465 11382
+ 11466 391
= 11467 650
imp 11468 87
imp 11464 11469
imp 11470 87
+ 11458 17
+ 11462 94
= 11472 11473
+ 11466 1
= 11475 665
imp 11476 87
imp 11474 11477
imp 11478 87
imp 660 11479
imp 11471 11480
all 11481
all 11482
all 11483
all 11484
all 11485
all 11486
all 11487
all 11488
+ 5593 11460
+ 11490 11425
+ 11491 390
* 215 1081
+ 11493 5562
+ 11494 11421
+ 11495 386
= 11492 11496
imp 11497 652
imp 11498 87
+ 11491 17
+ 11495 94
= 11500 11501
imp 11502 667
imp 11503 87
imp 660 11504
imp 11499 11505
all 11506
all 11507
all 11508
all 11509
all 11510
all 11511
all 11512
all 11513
all 11514
+ 5624 11493
+ 11516 11461
+ 11517 390
= 11518 647
imp 11519 652
imp 11520 87
+ 11517 17
= 11522 662
imp 11523 667
imp 11524 87
imp 660 11525
imp 11521 11526
all 11527
all 11528
all 11529
all 11530
all 11531
all 11532
all 11533
all 11534
all 11535
all 11536
spec 682 10644 2542
spec 11537 10650 11538
spec 11515 10654 11539
spec 11489 10657 11540
spec 11456 11115 11541
spec 11420 11123 11542
spec 11379 11133 11543
spec 11342 11142 11544
spec 11302 7141 11545
spec 11265 7150 11546
spec 11229 7161 11547
spec 11194 7172 11548
+ 386 390
+ 390 386
= 11550 11551
imp 3858 87
imp 11552 11553
imp 11554 87
+ 0 2174
+ 215 2168
= 11556 11557
+ 0 2185
+ 215 2180
= 11559 11560
imp 11561 87
imp 11558 11562
imp 11563 87
+ 386 375
= 2287 11565
= 3925 3880
imp 11567 87
imp 11566 11568
imp 11569 87
* 2185 1
+ 11139 11571
+ 11158 11572
+ 10679 11573
* 2180 1
+ 11130 11575
+ 11163 11576
+ 10675 11577
= 11574 11578
* 2168 1
+ 11110 11580
+ 11581 11170
+ 11582 11572
+ 10686 11583
* 2174 1
+ 11118 11585
+ 11586 11176
+ 11587 11576
+ 10683 11588
= 11584 11589
imp 11590 87
imp 11579 11591
imp 11592 87
imp 11570 11593
imp 11564 11594
+ 371 375
+ 375 371
= 11596 11597
+ 386 1
+ 390 5
= 11599 11600
imp 11601 87
imp 11598 11602
imp 11603 87
* 2180 5
+ 11605 11571
+ 11196 11606
+ 10708 11607
* 2185 5
+ 11609 11575
+ 11200 11610
+ 10705 11611
= 11608 11612
* 2174 5
+ 11614 11580
+ 11615 11205
+ 11616 11606
+ 10715 11617
* 2168 5
+ 11619 11585
+ 11620 11210
+ 11621 11610
+ 10712 11622
= 11618 11623
imp 11624 87
imp 11613 11625
imp 11626 87
imp 11604 11627
imp 11564 11628
all 11629
+ 371 374
= 3981 11631
+ 375 1
+ 386 5
= 11633 11634
imp 11635 87
imp 11632 11636
imp 11637 87
* 2168 17
+ 11230 11639
+ 11640 11606
+ 10738 11641
* 2174 17
+ 11234 11643
+ 11644 11610
+ 10735 11645
= 11642 11646
* 2180 17
+ 11239 11648
+ 11615 11649
+ 11650 11606
+ 10745 11651
* 2185 17
+ 11244 11653
+ 11620 11654
+ 11655 11610
+ 10742 11656
= 11652 11657
imp 11658 87
imp 11647 11659
imp 11660 87
imp 11638 11661
imp 11564 11662
all 11663
all 11664
* 2174 94
+ 11666 11639
+ 11667 11606
+ 10769 11668
* 2168 94
+ 11670 11643
+ 11671 11610
+ 10766 11672
= 11669 11673
* 2185 94
+ 11675 11648
+ 11615 11676
+ 11677 11606
+ 10776 11678
* 2180 94
+ 11680 11653
+ 11620 11681
+ 11682 11610
+ 10773 11683
= 11679 11684
imp 11685 87
imp 11674 11686
imp 11687 87
imp 669 11688
imp 11564 11689
all 11690
all 11691
all 11692
+ 689 17
+ 370 94
= 11694 11695
+ 374 1
= 11697 636
imp 11698 87
imp 11696 11699
imp 11700 87
+ 10733 3222
+ 10800 11702
+ 11703 11668
+ 3641 10648
+ 10797 11705
+ 11706 11672
= 11704 11707
+ 11705 10800
+ 11709 11702
+ 11710 11678
+ 11702 10797
+ 11712 11705
+ 11713 11683
= 11711 11714
imp 11715 87
imp 11708 11716
imp 11717 87
imp 11701 11718
imp 11564 11719
all 11720
all 11721
all 11722
all 11723
+ 691 17
+ 689 94
= 11725 11726
imp 11727 658
imp 11728 87
+ 10835 10643
+ 11730 11668
+ 10832 10649
+ 11732 11672
= 11731 11733
+ 10649 10835
+ 11735 10643
+ 11736 11678
+ 10643 10832
+ 11738 10649
+ 11739 11683
= 11737 11740
imp 11741 87
imp 11734 11742
imp 11743 87
imp 11729 11744
imp 11564 11745
all 11746
all 11747
all 11748
all 11749
all 11750
+ 686 17
= 11752 656
imp 11753 658
imp 11754 87
+ 3783 10640
+ 11756 10643
+ 11757 11668
+ 11381 3191
+ 11759 10649
+ 11760 11672
= 11758 11761
+ 10649 11756
+ 11763 10643
+ 11764 11678
+ 10643 11759
+ 11766 10649
+ 11767 11683
= 11765 11768
imp 11769 87
imp 11762 11770
imp 11771 87
imp 11755 11772
imp 11564 11773
all 11774
all 11775
all 11776
all 11777
all 11778
all 11779
+ 10644 11668
+ 10650 11672
= 11781 11782
+ 10654 11678
+ 10657 11683
= 11784 11785
imp 11786 87
imp 11783 11787
imp 11788 87
imp 660 11789
imp 11564 11790
all 11791
all 11792
all 11793
all 11794
all 11795
all 11796
all 11797
= 4015 11560
imp 11799 87
imp 11558 11800
imp 11801 87
+ 11605 1895
+ 11667 11803
+ 10644 11804
+ 1902 11575
+ 11671 11806
+ 10650 11807
= 11805 11808
+ 475 11648
+ 11615 11810
+ 11811 11803
+ 10654 11812
+ 11680 462
+ 11620 11814
+ 11815 11806
+ 10657 11816
= 11813 11817
imp 11818 87
imp 11809 11819
imp 11820 87
imp 660 11821
imp 11802 11822
all 11823
all 11824
all 11825
all 11826
all 11827
all 11828
all 11829
all 11830
+ 215 371
= 4015 11832
imp 11833 87
imp 11558 11834
imp 11835 87
+ 11667 1896
+ 10644 11837
+ 11671 1904
+ 10650 11839
= 11838 11840
+ 11615 477
+ 11842 1896
+ 10654 11843
+ 11620 463
+ 11845 1904
+ 10657 11846
= 11844 11847
imp 11848 87
imp 11841 11849
imp 11850 87
imp 660 11851
imp 11836 11852
all 11853
all 11854
all 11855
all 11856
all 11857
all 11858
all 11859
all 11860
all 11861
= 4080 11557
imp 11863 11834
imp 11864 87
+ 1891 11639
+ 11866 1896
+ 10644 11867
+ 11670 1900
+ 11869 1904
+ 10650 11870
= 11868 11871
+ 1908 11580
+ 11873 477
+ 11874 1896
+ 10654 11875
+ 11619 1915
+ 11877 463
+ 11878 1904
+ 10657 11879
= 11876 11880
imp 11881 87
imp 11872 11882
imp 11883 87
imp 660 11884
imp 11865 11885
all 11886
all 11887
all 11888
all 11889
all 11890
all 11891
all 11892
all 11893
all 11894
all 11895
+ 215 370
= 4080 11897
imp 11898 11834
imp 11899 87
+ 10644 1897
+ 10650 1905
= 11901 11902
+ 10654 1912
+ 10657 1918
= 11904 11905
imp 11906 87
imp 11903 11907
imp 11908 87
imp 660 11909
imp 11900 11910
all 11911
all 11912
all 11913
all 11914
all 11915
all 11916
all 11917
all 11918
all 11919
all 11920
all 11921
imp 11898 4142
imp 11923 87
+ 10641 4145
+ 11925 1897
+ 10647 4148
+ 11927 1905
= 11926 11928
+ 10649 4152
+ 11930 4145
+ 11931 1912
+ 10643 4156
+ 11933 4148
+ 11934 1918
= 11932 11935
imp 11936 87
imp 11929 11937
imp 11938 87
imp 660 11939
imp 11924 11940
all 11941
all 11942
all 11943
all 11944
all 11945
all 11946
all 11947
all 11948
all 11949
all 11950
all 11951
all 11952
imp 11898 2135
imp 11954 87
+ 10641 1753
+ 11956 1897
+ 10647 1768
+ 11958 1905
= 11957 11959
+ 10649 1784
+ 11961 1753
+ 11962 1912
+ 10643 1801
+ 11964 1768
+ 11965 1918
= 11963 11966
imp 11967 87
imp 11960 11968
imp 11969 87
imp 660 11970
imp 11955 11971
all 11972
all 11973
all 11974
all 11975
all 11976
all 11977
all 11978
all 11979
all 11980
all 11981
all 11982
all 11983
all 11984
spec 4247 215 4248
spec 11985 0 11986
spec 11953 215 11987
spec 11922 2168 11988
spec 11896 2174 11989
spec 11862 2180 11990
spec 11831 2185 11991
spec 11798 386 11992
spec 11780 390 11993
spec 11751 387 11994
spec 11724 391 11995
spec 11693 386 11996
spec 11665 390 11997
spec 11630 387 11998
spec 11595 391 11999
+ 2180 1
= 12001 2186
imp 12002 87
imp 2176 12003
imp 12004 87
+ 1 2180
= 11559 12006
imp 12007 87
imp 11558 12008
imp 12009 87
imp 12005 12010
+ 2185 5
= 12001 12012
imp 12013 87
imp 2176 12014
imp 12015 87
+ 5 2185
= 12017 12006
imp 12018 87
imp 11558 12019
imp 12020 87
imp 12016 12021
all 12022
+ 2168 17
= 12024 2175
imp 12025 12014
imp 12026 87
+ 17 2168
= 11556 12028
imp 12029 12019
imp 12030 87
imp 12027 12031
all 12032
all 12033
+ 2174 94
= 12024 12035
imp 12036 12014
imp 12037 87
+ 94 2174
= 12039 12028
imp 12040 12019
imp 12041 87
imp 12038 12042
all 12043
all 12044
all 12045
= 12001 636
imp 12047 87
imp 12036 12048
imp 12049 87
= 785 12006
imp 12051 87
imp 12040 12052
imp 12053 87
imp 12050 12054
all 12055
all 12056
all 12057
all 12058
imp 12036 658
imp 12060 87
imp 12040 788
imp 12062 87
imp 12061 12063
all 12064
all 12065
all 12066
all 12067
all 12068
= 12024 656
imp 12070 658
imp 12071 87
= 782 12028
imp 12073 788
imp 12074 87
imp 12072 12075
all 12076
all 12077
all 12078
all 12079
all 12080
all 12081
spec 798 2168 2542
spec 12082 2174 12083
spec 12069 2180 12084
spec 12059 2185 12085
spec 12046 0 12086
spec 12034 215 12087
spec 12023 0 12088
spec 12011 215 12089
mp 2190 12090 2542
mp 11564 12000 12091
+ 1 390
= 3925 12093
imp 12094 87
imp 11566 12095
imp 12096 87
imp 11598 2194
imp 12098 87
all 12099
+ 17 374
= 3981 12101
imp 12102 2194
imp 12103 87
all 12104
all 12105
spec 2199 386 2542
spec 12106 390 12107
spec 12100 387 12108
spec 12097 391 12109
mp 11555 12092 12110
mp 11156 11549 12111
* 0 7116
* 141 7119
+ 12113 12114
* 187 7123
* 0 7126
+ 12116 12117
+ 12115 12118
+ 11577 12119
* 141 7116
* 0 7119
+ 12121 12122
* 0 7123
* 187 7126
+ 12124 12125
+ 12123 12126
+ 11573 12127
= 12120 12128
* 141 7126
+ 12124 12130
* 187 7119
+ 12113 12132
+ 12131 12133
+ 12134 12118
+ 11588 12135
* 141 7123
+ 12137 12117
* 187 7116
+ 12139 12122
+ 12138 12140
+ 12141 12126
+ 11583 12142
= 12136 12143
imp 12144 87
imp 12129 12145
imp 12146 87
* 0 7093
* 141 7095
+ 12148 12149
* 187 7099
* 0 7102
+ 12151 12152
+ 12150 12153
+ 11611 12154
* 141 7093
* 0 7095
+ 12156 12157
* 0 7099
* 187 7102
+ 12159 12160
+ 12158 12161
+ 11607 12162
= 12155 12163
* 141 7102
+ 12159 12165
* 187 7095
+ 12148 12167
+ 12166 12168
+ 12169 12153
+ 11622 12170
* 141 7099
+ 12172 12152
* 187 7093
+ 12174 12157
+ 12173 12175
+ 12176 12161
+ 11617 12177
= 12171 12178
imp 12179 87
imp 12164 12180
imp 12181 87
all 12182
* 0 7067
* 141 7070
+ 12184 12185
* 187 7074
* 0 7077
+ 12187 12188
+ 12186 12189
+ 11645 12190
* 141 7067
* 0 7070
+ 12192 12193
* 0 7074
* 187 7077
+ 12195 12196
+ 12194 12197
+ 11641 12198
= 12191 12199
* 141 7077
+ 12195 12201
* 187 7070
+ 12184 12203
+ 12202 12204
+ 12205 12189
+ 11656 12206
* 141 7074
+ 12208 12188
* 187 7067
+ 12210 12193
+ 12209 12211
+ 12212 12197
+ 11651 12213
= 12207 12214
imp 12215 87
imp 12200 12216
imp 12217 87
all 12218
all 12219
* 141 540
+ 4366 12221
* 187 544
+ 12223 4378
+ 12222 12224
+ 11672 12225
* 141 533
+ 12227 4375
* 187 547
+ 4369 12229
+ 12228 12230
+ 11668 12231
= 12226 12232
* 141 547
+ 4369 12234
* 187 540
+ 4366 12236
+ 12235 12237
+ 12238 12224
+ 11683 12239
* 141 544
+ 12241 4378
* 187 533
+ 12243 4375
+ 12242 12244
+ 12245 12230
+ 11678 12246
= 12240 12247
imp 12248 87
imp 12233 12249
imp 12250 87
all 12251
all 12252
all 12253
+ 128 7215
+ 2165 12255
* 12256 94
+ 2172 3222
+ 2171 12258
* 12259 17
+ 12257 12260
+ 128 3229
+ 12262 2183
+ 12263 12258
* 12264 5
+ 2170 3222
+ 12266 2178
+ 12267 12255
* 12268 1
+ 12265 12269
+ 12261 12270
* 141 5036
+ 5057 12272
* 187 5041
+ 12274 5046
+ 12273 12275
+ 12271 12276
* 12259 94
* 12256 17
+ 12278 12279
* 12268 5
* 12264 1
+ 12281 12282
+ 12280 12283
* 141 5033
+ 12285 5037
* 187 5045
+ 5060 12287
+ 12286 12288
+ 12284 12289
= 12277 12290
* 12256 5
* 12259 1
+ 12292 12293
* 12268 94
* 12264 17
+ 12295 12296
+ 12294 12297
+ 12298 12270
* 141 5045
+ 5060 12300
* 187 5036
+ 5057 12302
+ 12301 12303
+ 12304 12275
+ 12299 12305
* 12259 5
* 12256 1
+ 12307 12308
* 12264 94
* 12268 17
+ 12310 12311
+ 12309 12312
+ 12313 12283
* 141 5041
+ 12315 5046
* 187 5033
+ 12317 5037
+ 12316 12318
+ 12319 12288
+ 12314 12320
= 12306 12321
imp 12322 87
imp 12291 12323
imp 12324 87
all 12325
all 12326
all 12327
all 12328
+ 2165 7255
* 12330 94
+ 2171 7266
* 12332 17
+ 12331 12333
+ 3230 2183
+ 12335 7266
* 12336 5
+ 3235 2178
+ 12338 7255
* 12339 1
+ 12337 12340
+ 12334 12341
* 141 5111
+ 5130 12343
* 187 5115
+ 12345 5119
+ 12344 12346
+ 12342 12347
* 12332 94
* 12330 17
+ 12349 12350
* 12339 5
* 12336 1
+ 12352 12353
+ 12351 12354
* 141 5109
+ 12356 5112
* 187 5118
+ 5133 12358
+ 12357 12359
+ 12355 12360
= 12348 12361
* 12330 5
* 12332 1
+ 12363 12364
* 12339 94
* 12336 17
+ 12366 12367
+ 12365 12368
+ 12369 12341
* 141 5118
+ 5133 12371
* 187 5111
+ 5130 12373
+ 12372 12374
+ 12375 12346
+ 12370 12376
* 12332 5
* 12330 1
+ 12378 12379
* 12336 94
* 12339 17
+ 12381 12382
+ 12380 12383
+ 12384 12354
* 141 5115
+ 12386 5119
* 187 5109
+ 12388 5112
+ 12387 12389
+ 12390 12359
+ 12385 12391
= 12377 12392
imp 12393 87
imp 12362 12394
imp 12395 87
all 12396
all 12397
all 12398
all 12399
all 12400
+ 209 3191
+ 12402 7255
* 12403 94
+ 125 3202
+ 12405 7266
* 12406 17
+ 12404 12407
+ 125 7317
+ 3230 12409
+ 12410 7266
* 12411 5
+ 2166 3191
+ 3235 12413
+ 12414 7255
* 12415 1
+ 12412 12416
+ 12408 12417
* 141 5189
+ 5210 12419
* 187 5194
+ 12421 5199
+ 12420 12422
+ 12418 12423
* 12406 94
* 12403 17
+ 12425 12426
* 12415 5
* 12411 1
+ 12428 12429
+ 12427 12430
* 141 5186
+ 12432 5190
* 187 5198
+ 5213 12434
+ 12433 12435
+ 12431 12436
= 12424 12437
* 12403 5
* 12406 1
+ 12439 12440
* 12415 94
* 12411 17
+ 12442 12443
+ 12441 12444
+ 12445 12417
* 141 5198
+ 5213 12447
* 187 5189
+ 5210 12449
+ 12448 12450
+ 12451 12422
+ 12446 12452
* 12406 5
* 12403 1
+ 12454 12455
* 12411 94
* 12415 17
+ 12457 12458
+ 12456 12459
+ 12460 12430
* 141 5194
+ 12462 5199
* 187 5186
+ 12464 5190
+ 12463 12465
+ 12466 12435
+ 12461 12467
= 12453 12468
imp 12469 87
imp 12438 12470
imp 12471 87
all 12472
all 12473
all 12474
all 12475
all 12476
all 12477
* 7494 94
* 7496 17
+ 12479 12480
* 7506 5
* 7502 1
+ 12482 12483
+ 12481 12484
* 141 1965
+ 5273 12486
* 187 1975
+ 12488 5262
+ 12487 12489
+ 12485 12490
* 7496 94
* 7494 17
+ 12492 12493
* 7502 5
* 7506 1
+ 12495 12496
+ 12494 12497
* 141 1960
+ 12499 5259
* 187 1984
+ 5276 12501
+ 12500 12502
+ 12498 12503
= 12491 12504
* 7494 5
* 7496 1
+ 12506 12507
* 7502 94
* 7506 17
+ 12509 12510
+ 12508 12511
+ 12512 12484
* 141 1984
+ 5276 12514
* 187 1965
+ 5273 12516
+ 12515 12517
+ 12518 12489
+ 12513 12519
* 7496 5
* 7494 1
+ 12521 12522
* 7506 94
* 7502 17
+ 12524 12525
+ 12523 12526
+ 12527 12497
* 141 1975
+ 12529 5262
* 187 1960
+ 12531 5259
+ 12530 12532
+ 12533 12502
+ 12528 12534
= 12520 12535
imp 12536 87
imp 12505 12537
imp 12538 87
all 12539
all 12540
all 12541
all 12542
all 12543
all 12544
all 12545
* 7527 94
* 7532 17
+ 12547 12548
* 7546 5
* 7539 1
+ 12550 12551
+ 12549 12552
+ 12488 2382
+ 12487 12554
+ 12553 12555
* 7532 94
* 7527 17
+ 12557 12558
* 7539 5
* 7546 1
+ 12560 12561
+ 12559 12562
+ 2396 12501
+ 12500 12564
+ 12563 12565
= 12556 12566
* 7527 5
* 7532 1
+ 12568 12569
* 7539 94
* 7546 17
+ 12571 12572
+ 12570 12573
+ 12574 12552
+ 2413 12516
+ 12515 12576
+ 12577 12554
+ 12575 12578
* 7532 5
* 7527 1
+ 12580 12581
* 7546 94
* 7539 17
+ 12583 12584
+ 12582 12585
+ 12586 12562
+ 12531 2431
+ 12530 12588
+ 12589 12564
+ 12587 12590
= 12579 12591
imp 12592 87
imp 12567 12593
imp 12594 87
all 12595
all 12596
all 12597
all 12598
all 12599
all 12600
all 12601
all 12602
* 7568 94
* 7571 17
+ 12604 12605
* 7581 5
* 7576 1
+ 12607 12608
+ 12606 12609
+ 12487 2383
+ 12610 12611
* 7571 94
* 7568 17
+ 12613 12614
* 7576 5
* 7581 1
+ 12616 12617
+ 12615 12618
+ 12500 2398
+ 12619 12620
= 12612 12621
* 7568 5
* 7571 1
+ 12623 12624
* 7576 94
* 7581 17
+ 12626 12627
+ 12625 12628
+ 12629 12609
+ 12515 2415
+ 12631 2383
+ 12630 12632
* 7571 5
* 7568 1
+ 12634 12635
* 7581 94
* 7576 17
+ 12637 12638
+ 12636 12639
+ 12640 12618
+ 12530 2432
+ 12642 2398
+ 12641 12643
= 12633 12644
imp 12645 87
imp 12622 12646
imp 12647 87
all 12648
all 12649
all 12650
all 12651
all 12652
all 12653
all 12654
all 12655
all 12656
* 7605 94
* 7610 17
+ 12658 12659
* 7624 5
* 7617 1
+ 12661 12662
+ 12660 12663
+ 2378 12486
+ 12665 2383
+ 12664 12666
* 7610 94
* 7605 17
+ 12668 12669
* 7617 5
* 7624 1
+ 12671 12672
+ 12670 12673
+ 12499 2394
+ 12675 2398
+ 12674 12676
= 12667 12677
* 7605 5
* 7610 1
+ 12679 12680
* 7617 94
* 7624 17
+ 12682 12683
+ 12681 12684
+ 12685 12663
+ 2410 12514
+ 12687 2415
+ 12688 2383
+ 12686 12689
* 7610 5
* 7605 1
+ 12691 12692
* 7624 94
* 7617 17
+ 12694 12695
+ 12693 12696
+ 12697 12673
+ 12529 2428
+ 12699 2432
+ 12700 2398
+ 12698 12701
= 12690 12702
imp 12703 87
imp 12678 12704
imp 12705 87
all 12706
all 12707
all 12708
all 12709
all 12710
all 12711
all 12712
all 12713
all 12714
all 12715
spec 2450 141 2542
spec 12716 0 12717
spec 12657 187 12718
spec 12603 0 12719
spec 12546 0 12720
spec 12478 51 12721
spec 12401 51 12722
spec 12329 0 12723
spec 12254 386 12724
spec 12220 390 12725
spec 12183 387 12726
spec 12147 391 12727
mp 11147 12112 12728
mp 10662 11108 12729
mp 7849 10639 12730
mp 7666 7840 12731
mp 7181 7657 12732
mp 6093 7136 12733
intro 12734
mp 7134 7135 12735
intro 12736
mp 7113 7114 12737
intro 12738
mp 7091 7092 12739
intro 12740
mp 607 7065 12741
intro 12742
mp 1044 2542 2542
intro 12744
intro 12745
mp 2749 2542 12746
intro 12747
dne 12748
mp 1044 12743 12749
intro 12750
mp 908 2542 2542
intro 12752
intro 12753
mp 2749 2542 12754
intro 12755
dne 12756
mp 908 12751 12757
intro 12758
mp 2750 12759 2542
mp 3085 2542 12760
intro 12761
gen 12762
mp 2752 2542 12763
intro 12764
dne 12765
mp 3064 2542 12766
intro 12767
gen 12768
mp 2755 2542 12769
intro 12770
dne 12771
mp 3043 2542 12772
intro 12773
gen 12774
mp 2758 2542 12775
intro 12776
dne 12777
mp 3022 2542 12778
intro 12779
gen 12780
mp 2761 3001 12781
intro 12782
dne 12783
mp 2747 2542 12784
intro 12785
gen 12786
mp 2654 2542 12787
intro 12788
dne 12789
mp 2726 2542 12790
intro 12791
gen 12792
mp 2657 2542 12793
intro 12794
dne 12795
mp 2705 2542 12796
intro 12797
gen 12798
mp 2660 2542 12799
intro 12800
dne 12801
mp 2684 2542 12802
intro 12803
gen 12804
mp 2663 2542 12805
intro 12806
dne 12807
mp 2643 2542 12808
intro 12809
gen 12810
mp 575 2542 12811
intro 12812
dne 12813
mp 2622 2542 12814
intro 12815
gen 12816
mp 578 2542 12817
intro 12818
dne 12819
mp 2601 2542 12820
intro 12821
gen 12822
mp 581 2542 12823
intro 12824
dne 12825
mp 2580 2542 12826
intro 12827
gen 12828
mp 584 2542 12829
intro 12830
dne 12831
intro 12832
intro 12833
intro 12834
gen 12835
gen 12836
gen 12837
gen 12838
gen 12839
gen 12840
gen 12841
gen 12842
intro 12843
intro 12844
intro 12845
mp 2535 2559 12846
intro 12847
* 689 375
+ 12849 402
+ 430 426
+ 12850 12851
* 12852 391
+ 827 1799
+ 403 422
+ 12854 12855
* 12856 94
+ 12853 12857
+ 420 1751
+ 804 419
+ 12859 12860
+ 12861 12855
* 12862 17
+ 1783 409
+ 818 412
+ 12864 12865
+ 12866 12851
* 12867 5
+ 12863 12868
+ 12858 12869
+ 423 471
+ 1981 1977
+ 12871 12872
* 370 12873
+ 479 475
+ 472 1962
+ 12875 12876
* 689 12877
+ 12874 12878
+ 462 1968
+ 465 1971
+ 12880 12881
+ 12882 12872
* 374 12883
+ 458 1902
* 387 391
+ 12886 457
+ 12885 12887
+ 12888 12876
* 371 12889
+ 12884 12890
+ 12879 12891
+ 12870 12892
= 12893 1
* 391 375
* 1 12895
* 391 371
* 1 12897
* 391 374
* 1 12899
* 391 370
* 1 12901
* 387 375
* 1 12903
* 387 371
* 1 12905
* 387 374
* 1 12907
* 387 370
* 1 12909
* 390 375
* 1 12911
* 390 371
* 1 12913
* 386 375
* 1 12915
* 386 371
* 1 12917
* 5 12895
* 5 12897
* 5 12899
* 5 12901
* 5 12903
* 5 12905
* 5 12907
* 5 12909
* 5 12911
* 5 12913
* 5 12915
* 5 12917
* 17 12895
* 17 12897
* 17 12903
* 17 12905
* 390 374
* 17 12935
* 390 370
* 17 12937
* 386 374
* 17 12939
* 386 370
* 17 12941
* 94 12895
* 94 12897
* 94 12903
* 94 12905
* 94 12935
* 94 12937
* 94 12939
* 94 12941
+ 12949 12950
+ 12948 12951
+ 12947 12952
+ 12946 12953
+ 12945 12954
+ 12944 12955
+ 12943 12956
+ 12942 12957
+ 12940 12958
+ 12938 12959
+ 12936 12960
+ 12934 12961
+ 12933 12962
+ 12932 12963
+ 12931 12964
+ 12930 12965
+ 12929 12966
+ 12928 12967
+ 12927 12968
+ 12926 12969
+ 12925 12970
+ 12924 12971
+ 12923 12972
+ 12922 12973
+ 12921 12974
+ 12920 12975
+ 12919 12976
+ 12918 12977
+ 12916 12978
+ 12914 12979
+ 12912 12980
+ 12910 12981
+ 12908 12982
+ 12906 12983
+ 12904 12984
+ 12902 12985
+ 12900 12986
+ 12898 12987
+ 12896 12988
* 12856 391
* 12852 94
+ 12990 12991
* 12867 17
* 12862 5
+ 12993 12994
+ 12992 12995
* 689 12873
* 370 12877
+ 12997 12998
* 371 12883
* 374 12889
+ 13000 13001
+ 12999 13002
+ 12996 13003
= 1 13004
= 13004 1
+ 12948 12949
+ 12946 13007
+ 12943 13008
+ 12942 13009
+ 12936 13010
+ 12933 13011
+ 12932 13012
+ 12930 13013
+ 12927 13014
+ 12926 13015
+ 12923 13016
+ 12921 13017
+ 12920 13018
+ 12916 13019
+ 12914 13020
+ 12908 13021
+ 12906 13022
+ 12902 13023
+ 12896 13024
+ 12947 12950
+ 12945 13026
+ 12944 13027
+ 12940 13028
+ 12938 13029
+ 12934 13030
+ 12931 13031
+ 12929 13032
+ 12928 13033
+ 12925 13034
+ 12924 13035
+ 12922 13036
+ 12919 13037
+ 12918 13038
+ 12912 13039
+ 12910 13040
+ 12904 13041
+ 12900 13042
+ 12898 13043
+ 13025 13044
* 387 689
* 5 13046
* 5 12935
* 5 12937
* 5 12939
* 5 803
* 17 12907
* 17 12909
* 17 12913
* 390 689
* 17 13055
* 17 12917
* 17 821
* 94 12907
* 94 12913
* 375 689
* 94 13061
* 391 12905
* 391 12935
* 386 689
* 391 13065
* 391 829
+ 13066 13067
+ 13064 13068
+ 13063 13069
+ 13062 13070
+ 12950 13071
+ 13060 13072
+ 13059 13073
+ 13058 13074
+ 13057 13075
+ 13056 13076
+ 13054 13077
+ 13053 13078
+ 13052 13079
+ 13051 13080
+ 13050 13081
+ 13049 13082
+ 13048 13083
+ 13047 13084
+ 12924 13085
* 5 13055
* 5 821
* 17 13046
* 17 803
* 94 13065
* 94 829
* 391 12907
* 391 12913
* 391 12941
* 391 13061
+ 13095 13096
+ 13094 13097
+ 13093 13098
+ 13092 13099
+ 13091 13100
+ 12947 13101
+ 12946 13102
+ 13090 13103
+ 12940 13104
+ 12938 13105
+ 12936 13106
+ 13089 13107
+ 12934 13108
+ 13088 13109
+ 12930 13110
+ 13087 13111
+ 12928 13112
+ 12926 13113
+ 12925 13114
+ 13086 13115
= 13116 1
+ 13024 13044
+ 12896 13118
+ 13085 13115
+ 12924 13120
+ 12924 1
= 13121 13122
= 13120 1
+ 12900 12985
+ 12898 13125
+ 12902 13126
+ 13067 13096
+ 13066 13128
+ 13095 13129
+ 13064 13130
+ 13094 13131
+ 13093 13132
+ 13063 13133
+ 13062 13134
+ 13092 13135
+ 13091 13136
+ 12950 13137
+ 12947 13138
+ 13060 13139
+ 13059 13140
+ 12946 13141
+ 13058 13142
+ 13090 13143
+ 12940 13144
+ 13057 13145
+ 13056 13146
+ 12938 13147
+ 12936 13148
+ 13054 13149
+ 13089 13150
+ 13053 13151
+ 13052 13152
+ 12934 13153
+ 13088 13154
+ 13051 13155
+ 13050 13156
+ 12930 13157
+ 13087 13158
+ 13049 13159
+ 13048 13160
+ 12928 13161
+ 12926 13162
+ 12925 13163
+ 13047 13164
= 13165 1
+ 12902 13125
+ 12898 13167
+ 13047 13163
+ 12925 13169
+ 12925 1
= 13170 13171
+ 12926 1
+ 13047 13173
+ 13047 1
+ 12926 13175
= 13174 13176
* 390 691
* 17 13178
+ 13179 8
+ 13179 1
+ 5 13181
= 13180 13182
all 13183
spec 34 12902 2542
spec 13184 12900 13185
spec 13177 12985 13186
refl 13168
law 13188
subst 13172 13167 12987 13187 13189
+ 13047 13171
+ 12925 13175
= 13191 13192
spec 13184 12898 13185
spec 13193 13125 13194
subst 13166 13168 12988 13190 13195
+ 13023 13044
+ 12902 13197
+ 13084 13115
+ 13047 13199
= 13200 13175
= 13199 1
+ 12904 12983
+ 12900 13203
+ 12898 13204
+ 12906 13205
+ 12928 13160
+ 12926 13207
+ 12925 13208
+ 13048 13209
= 13210 1
+ 12906 13204
+ 12898 13212
+ 13048 13208
+ 12925 13214
= 13215 13171
= 13214 1
+ 12906 13203
+ 12900 13218
+ 13048 13207
+ 12926 13220
= 13221 13173
+ 12928 1
+ 13048 13223
+ 13048 1
+ 12928 13225
= 13224 13226
+ 12942 8
+ 12942 1
+ 5 13229
= 13228 13230
all 13231
spec 34 12906 2542
spec 13232 12904 13233
spec 13227 12983 13234
refl 13219
law 13236
subst 13222 13218 12985 13235 13237
+ 13048 13173
+ 12926 13225
= 13239 13240
spec 13232 12900 13233
spec 13241 13203 13242
subst 13217 13219 13125 13238 13243
refl 13213
law 13245
subst 13216 13212 13125 13244 13246
+ 13048 13171
+ 12925 13225
= 13248 13249
spec 13232 12898 13233
spec 13250 13204 13251
subst 13211 13213 13126 13247 13252
+ 13022 13044
+ 12906 13254
+ 13083 13115
+ 13048 13256
= 13257 13225
= 13256 1
+ 12904 12982
+ 12900 13260
+ 12898 13261
+ 12908 13262
+ 12928 13159
+ 12926 13264
+ 12925 13265
+ 13049 13266
= 13267 1
+ 12908 13261
+ 12898 13269
+ 13049 13265
+ 12925 13271
= 13272 13171
= 13271 1
+ 12908 13260
+ 12900 13275
+ 13049 13264
+ 12926 13277
= 13278 13173
+ 13049 13223
+ 13049 1
+ 12928 13281
= 13280 13282
* 17 13065
+ 13284 8
+ 13284 1
+ 5 13286
= 13285 13287
all 13288
spec 34 12908 2542
spec 13289 12904 13290
spec 13283 12982 13291
refl 13276
law 13293
subst 13279 13275 13203 13292 13294
+ 13049 13173
+ 12926 13281
= 13296 13297
spec 13289 12900 13290
spec 13298 13260 13299
subst 13274 13276 13204 13295 13300
refl 13270
law 13302
subst 13273 13269 13204 13301 13303
+ 13049 13171
+ 12925 13281
= 13305 13306
spec 13289 12898 13290
spec 13307 13261 13308
subst 13268 13270 13205 13304 13309
+ 13021 13044
+ 12908 13311
+ 13082 13115
+ 13049 13313
= 13314 13281
= 13313 1
+ 12912 12979
+ 12910 13317
+ 12904 13318
+ 12900 13319
+ 12898 13320
+ 12914 13321
+ 12930 13156
+ 13087 13323
+ 12928 13324
+ 12926 13325
+ 12925 13326
+ 13050 13327
= 13328 1
+ 12914 13320
+ 12898 13330
+ 13050 13326
+ 12925 13332
= 13333 13171
= 13332 1
+ 12914 13319
+ 12900 13336
+ 13050 13325
+ 12926 13338
= 13339 13173
= 13338 1
+ 12914 13318
+ 12904 13342
+ 13050 13324
+ 12928 13344
= 13345 13223
= 13344 1
+ 12914 13317
+ 12910 13348
+ 13050 13323
+ 13087 13350
+ 13087 1
= 13351 13352
+ 12930 1
+ 13050 13354
+ 13050 1
+ 12930 13356
= 13355 13357
* 17 829
+ 13359 8
+ 13359 1
+ 5 13361
= 13360 13362
all 13363
spec 34 12914 2542
spec 13364 12912 13365
spec 13358 12979 13366
refl 13349
law 13368
subst 13353 13348 12981 13367 13369
+ 13050 13352
+ 13087 13356
= 13371 13372
spec 13364 12910 13365
spec 13373 13317 13374
subst 13347 13349 12982 13370 13375
refl 13343
law 13377
subst 13346 13342 12982 13376 13378
+ 13050 13223
+ 12928 13356
= 13380 13381
spec 13364 12904 13365
spec 13382 13318 13383
subst 13341 13343 13260 13379 13384
refl 13337
law 13386
subst 13340 13336 13260 13385 13387
+ 13050 13173
+ 12926 13356
= 13389 13390
spec 13364 12900 13365
spec 13391 13319 13392
subst 13335 13337 13261 13388 13393
refl 13331
law 13395
subst 13334 13330 13261 13394 13396
+ 13050 13171
+ 12925 13356
= 13398 13399
spec 13364 12898 13365
spec 13400 13320 13401
subst 13329 13331 13262 13397 13402
+ 13020 13044
+ 12914 13404
+ 13081 13115
+ 13050 13406
= 13407 13356
= 13406 1
+ 12912 12978
+ 12910 13410
+ 12904 13411
+ 12900 13412
+ 12898 13413
+ 12916 13414
+ 12930 13155
+ 13087 13416
+ 12928 13417
+ 12926 13418
+ 12925 13419
+ 13051 13420
= 13421 1
+ 12916 13413
+ 12898 13423
+ 13051 13419
+ 12925 13425
= 13426 13171
= 13425 1
+ 12916 13412
+ 12900 13429
+ 13051 13418
+ 12926 13431
= 13432 13173
= 13431 1
+ 12916 13411
+ 12904 13435
+ 13051 13417
+ 12928 13437
= 13438 13223
= 13437 1
+ 12916 13410
+ 12910 13441
+ 13051 13416
+ 13087 13443
= 13444 13352
+ 13051 13354
+ 13051 1
+ 12930 13447
= 13446 13448
* 17 830
+ 13450 8
+ 13450 1
+ 5 13452
= 13451 13453
all 13454
spec 34 12916 2542
spec 13455 12912 13456
spec 13449 12978 13457
refl 13442
law 13459
subst 13445 13441 13317 13458 13460
+ 13051 13352
+ 13087 13447
= 13462 13463
spec 13455 12910 13456
spec 13464 13410 13465
subst 13440 13442 13318 13461 13466
refl 13436
law 13468
subst 13439 13435 13318 13467 13469
+ 13051 13223
+ 12928 13447
= 13471 13472
spec 13455 12904 13456
spec 13473 13411 13474
subst 13434 13436 13319 13470 13475
refl 13430
law 13477
subst 13433 13429 13319 13476 13478
+ 13051 13173
+ 12926 13447
= 13480 13481
spec 13455 12900 13456
spec 13482 13412 13483
subst 13428 13430 13320 13479 13484
refl 13424
law 13486
subst 13427 13423 13320 13485 13487
+ 13051 13171
+ 12925 13447
= 13489 13490
spec 13455 12898 13456
spec 13491 13413 13492
subst 13422 13424 13321 13488 13493
+ 13019 13044
+ 12916 13495
+ 13080 13115
+ 13051 13497
= 13498 13447
= 13497 1
+ 12919 12975
+ 12918 13501
+ 12912 13502
+ 12910 13503
+ 12904 13504
+ 12900 13505
+ 12898 13506
+ 12920 13507
+ 12934 13152
+ 13088 13509
+ 12930 13510
+ 13087 13511
+ 12928 13512
+ 12926 13513
+ 12925 13514
+ 13052 13515
= 13516 1
+ 12920 13506
+ 12898 13518
+ 13052 13514
+ 12925 13520
= 13521 13171
= 13520 1
+ 12920 13505
+ 12900 13524
+ 13052 13513
+ 12926 13526
= 13527 13173
= 13526 1
+ 12920 13504
+ 12904 13530
+ 13052 13512
+ 12928 13532
= 13533 13223
= 13532 1
+ 12920 13503
+ 12910 13536
+ 13052 13511
+ 13087 13538
= 13539 13352
= 13538 1
+ 12920 13502
+ 12912 13542
+ 13052 13510
+ 12930 13544
= 13545 13354
= 13544 1
+ 12920 13501
+ 12918 13548
+ 13052 13509
+ 13088 13550
+ 13088 1
= 13551 13552
+ 12934 1
+ 13052 13554
+ 13052 1
+ 12934 13556
= 13555 13557
+ 12948 8
+ 12948 1
+ 5 13560
= 13559 13561
all 13562
spec 34 12920 2542
spec 13563 12919 13564
spec 13558 12975 13565
refl 13549
law 13567
subst 13553 13548 12977 13566 13568
+ 13052 13552
+ 13088 13556
= 13570 13571
spec 13563 12918 13564
spec 13572 13501 13573
subst 13547 13549 12978 13569 13574
refl 13543
law 13576
subst 13546 13542 12978 13575 13577
+ 13052 13354
+ 12930 13556
= 13579 13580
spec 13563 12912 13564
spec 13581 13502 13582
subst 13541 13543 13410 13578 13583
refl 13537
law 13585
subst 13540 13536 13410 13584 13586
+ 13052 13352
+ 13087 13556
= 13588 13589
spec 13563 12910 13564
spec 13590 13503 13591
subst 13535 13537 13411 13587 13592
refl 13531
law 13594
subst 13534 13530 13411 13593 13595
+ 13052 13223
+ 12928 13556
= 13597 13598
spec 13563 12904 13564
spec 13599 13504 13600
subst 13529 13531 13412 13596 13601
refl 13525
law 13603
subst 13528 13524 13412 13602 13604
+ 13052 13173
+ 12926 13556
= 13606 13607
spec 13563 12900 13564
spec 13608 13505 13609
subst 13523 13525 13413 13605 13610
refl 13519
law 13612
subst 13522 13518 13413 13611 13613
+ 13052 13171
+ 12925 13556
= 13615 13616
spec 13563 12898 13564
spec 13617 13506 13618
subst 13517 13519 13414 13614 13619
+ 13018 13044
+ 12920 13621
+ 13079 13115
+ 13052 13623
= 13624 13556
= 13623 1
+ 12919 12974
+ 12918 13627
+ 12912 13628
+ 12910 13629
+ 12904 13630
+ 12900 13631
+ 12898 13632
+ 12921 13633
+ 12934 13151
+ 13088 13635
+ 12930 13636
+ 13087 13637
+ 12928 13638
+ 12926 13639
+ 12925 13640
+ 13053 13641
= 13642 1
+ 12921 13632
+ 12898 13644
+ 13053 13640
+ 12925 13646
= 13647 13171
= 13646 1
+ 12921 13631
+ 12900 13650
+ 13053 13639
+ 12926 13652
= 13653 13173
= 13652 1
+ 12921 13630
+ 12904 13656
+ 13053 13638
+ 12928 13658
= 13659 13223
= 13658 1
+ 12921 13629
+ 12910 13662
+ 13053 13637
+ 13087 13664
= 13665 13352
= 13664 1
+ 12921 13628
+ 12912 13668
+ 13053 13636
+ 12930 13670
= 13671 13354
= 13670 1
+ 12921 13627
+ 12918 13674
+ 13053 13635
+ 13088 13676
= 13677 13552
+ 13053 13554
+ 13053 1
+ 12934 13680
= 13679 13681
* 94 13055
+ 13683 8
+ 13683 1
+ 5 13685
= 13684 13686
all 13687
spec 34 12921 2542
spec 13688 12919 13689
spec 13682 12974 13690
refl 13675
law 13692
subst 13678 13674 13501 13691 13693
+ 13053 13552
+ 13088 13680
= 13695 13696
spec 13688 12918 13689
spec 13697 13627 13698
subst 13673 13675 13502 13694 13699
refl 13669
law 13701
subst 13672 13668 13502 13700 13702
+ 13053 13354
+ 12930 13680
= 13704 13705
spec 13688 12912 13689
spec 13706 13628 13707
subst 13667 13669 13503 13703 13708
refl 13663
law 13710
subst 13666 13662 13503 13709 13711
+ 13053 13352
+ 13087 13680
= 13713 13714
spec 13688 12910 13689
spec 13715 13629 13716
subst 13661 13663 13504 13712 13717
refl 13657
law 13719
subst 13660 13656 13504 13718 13720
+ 13053 13223
+ 12928 13680
= 13722 13723
spec 13688 12904 13689
spec 13724 13630 13725
subst 13655 13657 13505 13721 13726
refl 13651
law 13728
subst 13654 13650 13505 13727 13729
+ 13053 13173
+ 12926 13680
= 13731 13732
spec 13688 12900 13689
spec 13733 13631 13734
subst 13649 13651 13506 13730 13735
refl 13645
law 13737
subst 13648 13644 13506 13736 13738
+ 13053 13171
+ 12925 13680
= 13740 13741
spec 13688 12898 13689
spec 13742 13632 13743
subst 13643 13645 13507 13739 13744
+ 13017 13044
+ 12921 13746
+ 13078 13115
+ 13053 13748
= 13749 13680
= 13748 1
+ 12922 12972
+ 12919 13752
+ 12918 13753
+ 12912 13754
+ 12910 13755
+ 12904 13756
+ 12900 13757
+ 12898 13758
+ 12923 13759
+ 13089 13149
+ 12934 13761
+ 13088 13762
+ 12930 13763
+ 13087 13764
+ 12928 13765
+ 12926 13766
+ 12925 13767
+ 13054 13768
= 13769 1
+ 12923 13758
+ 12898 13771
+ 13054 13767
+ 12925 13773
= 13774 13171
= 13773 1
+ 12923 13757
+ 12900 13777
+ 13054 13766
+ 12926 13779
= 13780 13173
= 13779 1
+ 12923 13756
+ 12904 13783
+ 13054 13765
+ 12928 13785
= 13786 13223
= 13785 1
+ 12923 13755
+ 12910 13789
+ 13054 13764
+ 13087 13791
= 13792 13352
= 13791 1
+ 12923 13754
+ 12912 13795
+ 13054 13763
+ 12930 13797
= 13798 13354
= 13797 1
+ 12923 13753
+ 12918 13801
+ 13054 13762
+ 13088 13803
= 13804 13552
= 13803 1
+ 12923 13752
+ 12919 13807
+ 13054 13761
+ 12934 13809
= 13810 13554
+ 13089 1
+ 13054 13812
+ 13054 1
+ 13089 13814
= 13813 13815
+ 12949 8
+ 12949 1
+ 5 13818
= 13817 13819
all 13820
spec 34 12923 2542
spec 13821 12922 13822
spec 13816 12972 13823
refl 13808
law 13825
subst 13811 13807 12974 13824 13826
+ 13054 13554
+ 12934 13814
= 13828 13829
spec 13821 12919 13822
spec 13830 13752 13831
subst 13806 13808 13627 13827 13832
refl 13802
law 13834
subst 13805 13801 13627 13833 13835
+ 13054 13552
+ 13088 13814
= 13837 13838
spec 13821 12918 13822
spec 13839 13753 13840
subst 13800 13802 13628 13836 13841
refl 13796
law 13843
subst 13799 13795 13628 13842 13844
+ 13054 13354
+ 12930 13814
= 13846 13847
spec 13821 12912 13822
spec 13848 13754 13849
subst 13794 13796 13629 13845 13850
refl 13790
law 13852
subst 13793 13789 13629 13851 13853
+ 13054 13352
+ 13087 13814
= 13855 13856
spec 13821 12910 13822
spec 13857 13755 13858
subst 13788 13790 13630 13854 13859
refl 13784
law 13861
subst 13787 13783 13630 13860 13862
+ 13054 13223
+ 12928 13814
= 13864 13865
spec 13821 12904 13822
spec 13866 13756 13867
subst 13782 13784 13631 13863 13868
refl 13778
law 13870
subst 13781 13777 13631 13869 13871
+ 13054 13173
+ 12926 13814
= 13873 13874
spec 13821 12900 13822
spec 13875 13757 13876
subst 13776 13778 13632 13872 13877
refl 13772
law 13879
subst 13775 13771 13632 13878 13880
+ 13054 13171
+ 12925 13814
= 13882 13883
spec 13821 12898 13822
spec 13884 13758 13885
subst 13770 13772 13633 13881 13886
+ 13016 13044
+ 12923 13888
+ 13077 13115
+ 13054 13890
= 13891 13814
= 13890 1
+ 12925 12969
+ 12924 13894
+ 12922 13895
+ 12919 13896
+ 12918 13897
+ 12912 13898
+ 12910 13899
+ 12904 13900
+ 12900 13901
+ 12898 13902
+ 12926 13903
+ 12938 13146
+ 12936 13905
+ 13089 13906
+ 12934 13907
+ 13088 13908
+ 12930 13909
+ 13087 13910
+ 12928 13911
+ 12926 13912
+ 12925 13913
+ 13056 13914
= 13915 1
+ 12926 13902
+ 12898 13917
+ 13056 13913
+ 12925 13919
= 13920 13171
= 13919 1
+ 12926 13901
+ 12900 13923
+ 13056 13912
+ 12926 13925
= 13926 13173
= 13925 1
+ 12926 13900
+ 12904 13929
+ 13056 13911
+ 12928 13931
= 13932 13223
= 13931 1
+ 12926 13899
+ 12910 13935
+ 13056 13910
+ 13087 13937
= 13938 13352
= 13937 1
+ 12926 13898
+ 12912 13941
+ 13056 13909
+ 12930 13943
= 13944 13354
= 13943 1
+ 12926 13897
+ 12918 13947
+ 13056 13908
+ 13088 13949
= 13950 13552
= 13949 1
+ 12926 13896
+ 12919 13953
+ 13056 13907
+ 12934 13955
= 13956 13554
= 13955 1
+ 12926 13895
+ 12922 13959
+ 13056 13906
+ 13089 13961
= 13962 13812
= 13961 1
+ 12926 13894
+ 12924 13965
+ 13056 13905
+ 12936 13967
+ 12936 1
= 13968 13969
+ 12938 1
+ 13056 13971
+ 13056 1
+ 12938 13973
= 13972 13974
* 386 691
* 94 13976
+ 13977 8
+ 13977 1
+ 5 13979
= 13978 13980
all 13981
spec 34 12926 2542
spec 13982 12925 13983
spec 13975 12969 13984
refl 13966
law 13986
subst 13970 13965 12971 13985 13987
+ 13056 13969
+ 12936 13973
= 13989 13990
spec 13982 12924 13983
spec 13991 13894 13992
subst 13964 13966 12972 13988 13993
refl 13960
law 13995
subst 13963 13959 12972 13994 13996
+ 13056 13812
+ 13089 13973
= 13998 13999
spec 13982 12922 13983
spec 14000 13895 14001
subst 13958 13960 13752 13997 14002
refl 13954
law 14004
subst 13957 13953 13752 14003 14005
+ 13056 13554
+ 12934 13973
= 14007 14008
spec 13982 12919 13983
spec 14009 13896 14010
subst 13952 13954 13753 14006 14011
refl 13948
law 14013
subst 13951 13947 13753 14012 14014
+ 13056 13552
+ 13088 13973
= 14016 14017
spec 13982 12918 13983
spec 14018 13897 14019
subst 13946 13948 13754 14015 14020
refl 13942
law 14022
subst 13945 13941 13754 14021 14023
+ 13056 13354
+ 12930 13973
= 14025 14026
spec 13982 12912 13983
spec 14027 13898 14028
subst 13940 13942 13755 14024 14029
refl 13936
law 14031
subst 13939 13935 13755 14030 14032
+ 13056 13352
+ 13087 13973
= 14034 14035
spec 13982 12910 13983
spec 14036 13899 14037
subst 13934 13936 13756 14033 14038
refl 13930
law 14040
subst 13933 13929 13756 14039 14041
+ 13056 13223
+ 12928 13973
= 14043 14044
spec 13982 12904 13983
spec 14045 13900 14046
subst 13928 13930 13757 14042 14047
refl 13924
law 14049
subst 13927 13923 13757 14048 14050
+ 13056 13173
+ 12926 13973
= 14052 14053
spec 13982 12900 13983
spec 14054 13901 14055
subst 13922 13924 13758 14051 14056
refl 13918
law 14058
subst 13921 13917 13758 14057 14059
+ 13056 13171
+ 12925 13973
= 14061 14062
spec 13982 12898 13983
spec 14063 13902 14064
subst 13916 13918 13759 14060 14065
+ 13015 13044
+ 12926 14067
+ 13076 13115
+ 13056 14069
= 14070 13973
= 14069 1
+ 12925 12968
+ 12924 14073
+ 12922 14074
+ 12919 14075
+ 12918 14076
+ 12912 14077
+ 12910 14078
+ 12904 14079
+ 12900 14080
+ 12898 14081
+ 12927 14082
+ 12938 13145
+ 12936 14084
+ 13089 14085
+ 12934 14086
+ 13088 14087
+ 12930 14088
+ 13087 14089
+ 12928 14090
+ 12926 14091
+ 12925 14092
+ 13057 14093
= 14094 1
+ 12927 14081
+ 12898 14096
+ 13057 14092
+ 12925 14098
= 14099 13171
= 14098 1
+ 12927 14080
+ 12900 14102
+ 13057 14091
+ 12926 14104
= 14105 13173
= 14104 1
+ 12927 14079
+ 12904 14108
+ 13057 14090
+ 12928 14110
= 14111 13223
= 14110 1
+ 12927 14078
+ 12910 14114
+ 13057 14089
+ 13087 14116
= 14117 13352
= 14116 1
+ 12927 14077
+ 12912 14120
+ 13057 14088
+ 12930 14122
= 14123 13354
= 14122 1
+ 12927 14076
+ 12918 14126
+ 13057 14087
+ 13088 14128
= 14129 13552
= 14128 1
+ 12927 14075
+ 12919 14132
+ 13057 14086
+ 12934 14134
= 14135 13554
= 14134 1
+ 12927 14074
+ 12922 14138
+ 13057 14085
+ 13089 14140
= 14141 13812
= 14140 1
+ 12927 14073
+ 12924 14144
+ 13057 14084
+ 12936 14146
= 14147 13969
+ 13057 13971
+ 13057 1
+ 12938 14150
= 14149 14151
* 94 821
+ 14153 8
+ 14153 1
+ 5 14155
= 14154 14156
all 14157
spec 34 12927 2542
spec 14158 12925 14159
spec 14152 12968 14160
refl 14145
law 14162
subst 14148 14144 13894 14161 14163
+ 13057 13969
+ 12936 14150
= 14165 14166
spec 14158 12924 14159
spec 14167 14073 14168
subst 14143 14145 13895 14164 14169
refl 14139
law 14171
subst 14142 14138 13895 14170 14172
+ 13057 13812
+ 13089 14150
= 14174 14175
spec 14158 12922 14159
spec 14176 14074 14177
subst 14137 14139 13896 14173 14178
refl 14133
law 14180
subst 14136 14132 13896 14179 14181
+ 13057 13554
+ 12934 14150
= 14183 14184
spec 14158 12919 14159
spec 14185 14075 14186
subst 14131 14133 13897 14182 14187
refl 14127
law 14189
subst 14130 14126 13897 14188 14190
+ 13057 13552
+ 13088 14150
= 14192 14193
spec 14158 12918 14159
spec 14194 14076 14195
subst 14125 14127 13898 14191 14196
refl 14121
law 14198
subst 14124 14120 13898 14197 14199
+ 13057 13354
+ 12930 14150
= 14201 14202
spec 14158 12912 14159
spec 14203 14077 14204
subst 14119 14121 13899 14200 14205
refl 14115
law 14207
subst 14118 14114 13899 14206 14208
+ 13057 13352
+ 13087 14150
= 14210 14211
spec 14158 12910 14159
spec 14212 14078 14213
subst 14113 14115 13900 14209 14214
refl 14109
law 14216
subst 14112 14108 13900 14215 14217
+ 13057 13223
+ 12928 14150
= 14219 14220
spec 14158 12904 14159
spec 14221 14079 14222
subst 14107 14109 13901 14218 14223
refl 14103
law 14225
subst 14106 14102 13901 14224 14226
+ 13057 13173
+ 12926 14150
= 14228 14229
spec 14158 12900 14159
spec 14230 14080 14231
subst 14101 14103 13902 14227 14232
refl 14097
law 14234
subst 14100 14096 13902 14233 14235
+ 13057 13171
+ 12925 14150
= 14237 14238
spec 14158 12898 14159
spec 14239 14081 14240
subst 14095 14097 13903 14236 14241
+ 13014 13044
+ 12927 14243
+ 13075 13115
+ 13057 14245
= 14246 14150
= 14245 1
+ 12929 12965
+ 12928 14249
+ 12925 14250
+ 12924 14251
+ 12922 14252
+ 12919 14253
+ 12918 14254
+ 12912 14255
+ 12910 14256
+ 12904 14257
+ 12900 14258
+ 12898 14259
+ 12930 14260
+ 13090 13142
+ 12940 14262
+ 12938 14263
+ 12936 14264
+ 13089 14265
+ 12934 14266
+ 13088 14267
+ 12930 14268
+ 13087 14269
+ 12928 14270
+ 12926 14271
+ 12925 14272
+ 13058 14273
= 14274 1
+ 12930 14259
+ 12898 14276
+ 13058 14272
+ 12925 14278
= 14279 13171
= 14278 1
+ 12930 14258
+ 12900 14282
+ 13058 14271
+ 12926 14284
= 14285 13173
= 14284 1
+ 12930 14257
+ 12904 14288
+ 13058 14270
+ 12928 14290
= 14291 13223
= 14290 1
+ 12930 14256
+ 12910 14294
+ 13058 14269
+ 13087 14296
= 14297 13352
= 14296 1
+ 12930 14255
+ 12912 14300
+ 13058 14268
+ 12930 14302
= 14303 13354
= 14302 1
+ 12930 14254
+ 12918 14306
+ 13058 14267
+ 13088 14308
= 14309 13552
= 14308 1
+ 12930 14253
+ 12919 14312
+ 13058 14266
+ 12934 14314
= 14315 13554
= 14314 1
+ 12930 14252
+ 12922 14318
+ 13058 14265
+ 13089 14320
= 14321 13812
= 14320 1
+ 12930 14251
+ 12924 14324
+ 13058 14264
+ 12936 14326
= 14327 13969
= 14326 1
+ 12930 14250
+ 12925 14330
+ 13058 14263
+ 12938 14332
= 14333 13971
= 14332 1
+ 12930 14249
+ 12928 14336
+ 13058 14262
+ 12940 14338
+ 12940 1
= 14339 14340
+ 13090 1
+ 13058 14342
+ 13058 1
+ 13090 14344
= 14343 14345
* 94 820
+ 14347 8
+ 14347 1
+ 5 14349
= 14348 14350
all 14351
spec 34 12930 2542
spec 14352 12929 14353
spec 14346 12965 14354
refl 14337
law 14356
subst 14341 14336 12967 14355 14357
+ 13058 14340
+ 12940 14344
= 14359 14360
spec 14352 12928 14353
spec 14361 14249 14362
subst 14335 14337 12968 14358 14363
refl 14331
law 14365
subst 14334 14330 12968 14364 14366
+ 13058 13971
+ 12938 14344
= 14368 14369
spec 14352 12925 14353
spec 14370 14250 14371
subst 14329 14331 14073 14367 14372
refl 14325
law 14374
subst 14328 14324 14073 14373 14375
+ 13058 13969
+ 12936 14344
= 14377 14378
spec 14352 12924 14353
spec 14379 14251 14380
subst 14323 14325 14074 14376 14381
refl 14319
law 14383
subst 14322 14318 14074 14382 14384
+ 13058 13812
+ 13089 14344
= 14386 14387
spec 14352 12922 14353
spec 14388 14252 14389
subst 14317 14319 14075 14385 14390
refl 14313
law 14392
subst 14316 14312 14075 14391 14393
+ 13058 13554
+ 12934 14344
= 14395 14396
spec 14352 12919 14353
spec 14397 14253 14398
subst 14311 14313 14076 14394 14399
refl 14307
law 14401
subst 14310 14306 14076 14400 14402
+ 13058 13552
+ 13088 14344
= 14404 14405
spec 14352 12918 14353
spec 14406 14254 14407
subst 14305 14307 14077 14403 14408
refl 14301
law 14410
subst 14304 14300 14077 14409 14411
+ 13058 13354
+ 12930 14344
= 14413 14414
spec 14352 12912 14353
spec 14415 14255 14416
subst 14299 14301 14078 14412 14417
refl 14295
law 14419
subst 14298 14294 14078 14418 14420
+ 13058 13352
+ 13087 14344
= 14422 14423
spec 14352 12910 14353
spec 14424 14256 14425
subst 14293 14295 14079 14421 14426
refl 14289
law 14428
subst 14292 14288 14079 14427 14429
+ 13058 13223
+ 12928 14344
= 14431 14432
spec 14352 12904 14353
spec 14433 14257 14434
subst 14287 14289 14080 14430 14435
refl 14283
law 14437
subst 14286 14282 14080 14436 14438
+ 13058 13173
+ 12926 14344
= 14440 14441
spec 14352 12900 14353
spec 14442 14258 14443
subst 14281 14283 14081 14439 14444
refl 14277
law 14446
subst 14280 14276 14081 14445 14447
+ 13058 13171
+ 12925 14344
= 14449 14450
spec 14352 12898 14353
spec 14451 14259 14452
subst 14275 14277 14082 14448 14453
+ 13013 13044
+ 12930 14455
+ 13074 13115
+ 13058 14457
= 14458 14344
= 14457 1
+ 12931 12963
+ 12929 14461
+ 12928 14462
+ 12925 14463
+ 12924 14464
+ 12922 14465
+ 12919 14466
+ 12918 14467
+ 12912 14468
+ 12910 14469
+ 12904 14470
+ 12900 14471
+ 12898 14472
+ 12932 14473
+ 12946 13140
+ 13090 14475
+ 12940 14476
+ 12938 14477
+ 12936 14478
+ 13089 14479
+ 12934 14480
+ 13088 14481
+ 12930 14482
+ 13087 14483
+ 12928 14484
+ 12926 14485
+ 12925 14486
+ 13059 14487
= 14488 1
+ 12932 14472
+ 12898 14490
+ 13059 14486
+ 12925 14492
= 14493 13171
= 14492 1
+ 12932 14471
+ 12900 14496
+ 13059 14485
+ 12926 14498
= 14499 13173
= 14498 1
+ 12932 14470
+ 12904 14502
+ 13059 14484
+ 12928 14504
= 14505 13223
= 14504 1
+ 12932 14469
+ 12910 14508
+ 13059 14483
+ 13087 14510
= 14511 13352
= 14510 1
+ 12932 14468
+ 12912 14514
+ 13059 14482
+ 12930 14516
= 14517 13354
= 14516 1
+ 12932 14467
+ 12918 14520
+ 13059 14481
+ 13088 14522
= 14523 13552
= 14522 1
+ 12932 14466
+ 12919 14526
+ 13059 14480
+ 12934 14528
= 14529 13554
= 14528 1
+ 12932 14465
+ 12922 14532
+ 13059 14479
+ 13089 14534
= 14535 13812
= 14534 1
+ 12932 14464
+ 12924 14538
+ 13059 14478
+ 12936 14540
= 14541 13969
= 14540 1
+ 12932 14463
+ 12925 14544
+ 13059 14477
+ 12938 14546
= 14547 13971
= 14546 1
+ 12932 14462
+ 12928 14550
+ 13059 14476
+ 12940 14552
= 14553 14340
= 14552 1
+ 12932 14461
+ 12929 14556
+ 13059 14475
+ 13090 14558
= 14559 14342
+ 12946 1
+ 13059 14561
+ 13059 1
+ 12946 14563
= 14562 14564
* 391 12937
+ 14566 8
+ 14566 1
+ 5 14568
= 14567 14569
all 14570
spec 34 12932 2542
spec 14571 12931 14572
spec 14565 12963 14573
refl 14557
law 14575
subst 14560 14556 12965 14574 14576
+ 13059 14342
+ 13090 14563
= 14578 14579
spec 14571 12929 14572
spec 14580 14461 14581
subst 14555 14557 14249 14577 14582
refl 14551
law 14584
subst 14554 14550 14249 14583 14585
+ 13059 14340
+ 12940 14563
= 14587 14588
spec 14571 12928 14572
spec 14589 14462 14590
subst 14549 14551 14250 14586 14591
refl 14545
law 14593
subst 14548 14544 14250 14592 14594
+ 13059 13971
+ 12938 14563
= 14596 14597
spec 14571 12925 14572
spec 14598 14463 14599
subst 14543 14545 14251 14595 14600
refl 14539
law 14602
subst 14542 14538 14251 14601 14603
+ 13059 13969
+ 12936 14563
= 14605 14606
spec 14571 12924 14572
spec 14607 14464 14608
subst 14537 14539 14252 14604 14609
refl 14533
law 14611
subst 14536 14532 14252 14610 14612
+ 13059 13812
+ 13089 14563
= 14614 14615
spec 14571 12922 14572
spec 14616 14465 14617
subst 14531 14533 14253 14613 14618
refl 14527
law 14620
subst 14530 14526 14253 14619 14621
+ 13059 13554
+ 12934 14563
= 14623 14624
spec 14571 12919 14572
spec 14625 14466 14626
subst 14525 14527 14254 14622 14627
refl 14521
law 14629
subst 14524 14520 14254 14628 14630
+ 13059 13552
+ 13088 14563
= 14632 14633
spec 14571 12918 14572
spec 14634 14467 14635
subst 14519 14521 14255 14631 14636
refl 14515
law 14638
subst 14518 14514 14255 14637 14639
+ 13059 13354
+ 12930 14563
= 14641 14642
spec 14571 12912 14572
spec 14643 14468 14644
subst 14513 14515 14256 14640 14645
refl 14509
law 14647
subst 14512 14508 14256 14646 14648
+ 13059 13352
+ 13087 14563
= 14650 14651
spec 14571 12910 14572
spec 14652 14469 14653
subst 14507 14509 14257 14649 14654
refl 14503
law 14656
subst 14506 14502 14257 14655 14657
+ 13059 13223
+ 12928 14563
= 14659 14660
spec 14571 12904 14572
spec 14661 14470 14662
subst 14501 14503 14258 14658 14663
refl 14497
law 14665
subst 14500 14496 14258 14664 14666
+ 13059 13173
+ 12926 14563
= 14668 14669
spec 14571 12900 14572
spec 14670 14471 14671
subst 14495 14497 14259 14667 14672
refl 14491
law 14674
subst 14494 14490 14259 14673 14675
+ 13059 13171
+ 12925 14563
= 14677 14678
spec 14571 12898 14572
spec 14679 14472 14680
subst 14489 14491 14260 14676 14681
+ 13012 13044
+ 12932 14683
+ 13073 13115
+ 13059 14685
= 14686 14563
= 14685 1
+ 12931 12962
+ 12929 14689
+ 12928 14690
+ 12925 14691
+ 12924 14692
+ 12922 14693
+ 12919 14694
+ 12918 14695
+ 12912 14696
+ 12910 14697
+ 12904 14698
+ 12900 14699
+ 12898 14700
+ 12933 14701
+ 12946 13139
+ 13090 14703
+ 12940 14704
+ 12938 14705
+ 12936 14706
+ 13089 14707
+ 12934 14708
+ 13088 14709
+ 12930 14710
+ 13087 14711
+ 12928 14712
+ 12926 14713
+ 12925 14714
+ 13060 14715
= 14716 1
+ 12933 14700
+ 12898 14718
+ 13060 14714
+ 12925 14720
= 14721 13171
= 14720 1
+ 12933 14699
+ 12900 14724
+ 13060 14713
+ 12926 14726
= 14727 13173
= 14726 1
+ 12933 14698
+ 12904 14730
+ 13060 14712
+ 12928 14732
= 14733 13223
= 14732 1
+ 12933 14697
+ 12910 14736
+ 13060 14711
+ 13087 14738
= 14739 13352
= 14738 1
+ 12933 14696
+ 12912 14742
+ 13060 14710
+ 12930 14744
= 14745 13354
= 14744 1
+ 12933 14695
+ 12918 14748
+ 13060 14709
+ 13088 14750
= 14751 13552
= 14750 1
+ 12933 14694
+ 12919 14754
+ 13060 14708
+ 12934 14756
= 14757 13554
= 14756 1
+ 12933 14693
+ 12922 14760
+ 13060 14707
+ 13089 14762
= 14763 13812
= 14762 1
+ 12933 14692
+ 12924 14766
+ 13060 14706
+ 12936 14768
= 14769 13969
= 14768 1
+ 12933 14691
+ 12925 14772
+ 13060 14705
+ 12938 14774
= 14775 13971
= 14774 1
+ 12933 14690
+ 12928 14778
+ 13060 14704
+ 12940 14780
= 14781 14340
= 14780 1
+ 12933 14689
+ 12929 14784
+ 13060 14703
+ 13090 14786
= 14787 14342
+ 13060 14561
+ 13060 1
+ 12946 14790
= 14789 14791
* 391 12939
+ 14793 8
+ 14793 1
+ 5 14795
= 14794 14796
all 14797
spec 34 12933 2542
spec 14798 12931 14799
spec 14792 12962 14800
refl 14785
law 14802
subst 14788 14784 14461 14801 14803
+ 13060 14342
+ 13090 14790
= 14805 14806
spec 14798 12929 14799
spec 14807 14689 14808
subst 14783 14785 14462 14804 14809
refl 14779
law 14811
subst 14782 14778 14462 14810 14812
+ 13060 14340
+ 12940 14790
= 14814 14815
spec 14798 12928 14799
spec 14816 14690 14817
subst 14777 14779 14463 14813 14818
refl 14773
law 14820
subst 14776 14772 14463 14819 14821
+ 13060 13971
+ 12938 14790
= 14823 14824
spec 14798 12925 14799
spec 14825 14691 14826
subst 14771 14773 14464 14822 14827
refl 14767
law 14829
subst 14770 14766 14464 14828 14830
+ 13060 13969
+ 12936 14790
= 14832 14833
spec 14798 12924 14799
spec 14834 14692 14835
subst 14765 14767 14465 14831 14836
refl 14761
law 14838
subst 14764 14760 14465 14837 14839
+ 13060 13812
+ 13089 14790
= 14841 14842
spec 14798 12922 14799
spec 14843 14693 14844
subst 14759 14761 14466 14840 14845
refl 14755
law 14847
subst 14758 14754 14466 14846 14848
+ 13060 13554
+ 12934 14790
= 14850 14851
spec 14798 12919 14799
spec 14852 14694 14853
subst 14753 14755 14467 14849 14854
refl 14749
law 14856
subst 14752 14748 14467 14855 14857
+ 13060 13552
+ 13088 14790
= 14859 14860
spec 14798 12918 14799
spec 14861 14695 14862
subst 14747 14749 14468 14858 14863
refl 14743
law 14865
subst 14746 14742 14468 14864 14866
+ 13060 13354
+ 12930 14790
= 14868 14869
spec 14798 12912 14799
spec 14870 14696 14871
subst 14741 14743 14469 14867 14872
refl 14737
law 14874
subst 14740 14736 14469 14873 14875
+ 13060 13352
+ 13087 14790
= 14877 14878
spec 14798 12910 14799
spec 14879 14697 14880
subst 14735 14737 14470 14876 14881
refl 14731
law 14883
subst 14734 14730 14470 14882 14884
+ 13060 13223
+ 12928 14790
= 14886 14887
spec 14798 12904 14799
spec 14888 14698 14889
subst 14729 14731 14471 14885 14890
refl 14725
law 14892
subst 14728 14724 14471 14891 14893
+ 13060 13173
+ 12926 14790
= 14895 14896
spec 14798 12900 14799
spec 14897 14699 14898
subst 14723 14725 14472 14894 14899
refl 14719
law 14901
subst 14722 14718 14472 14900 14902
+ 13060 13171
+ 12925 14790
= 14904 14905
spec 14798 12898 14799
spec 14906 14700 14907
subst 14717 14719 14473 14903 14908
+ 13011 13044
+ 12933 14910
+ 13072 13115
+ 13060 14912
= 14913 14790
= 14912 1
+ 12934 12960
+ 12931 14916
+ 12929 14917
+ 12928 14918
+ 12925 14919
+ 12924 14920
+ 12922 14921
+ 12919 14922
+ 12918 14923
+ 12912 14924
+ 12910 14925
+ 12904 14926
+ 12900 14927
+ 12898 14928
+ 12936 14929
+ 12947 13137
+ 12946 14931
+ 13090 14932
+ 12940 14933
+ 12938 14934
+ 12936 14935
+ 13089 14936
+ 12934 14937
+ 13088 14938
+ 12930 14939
+ 13087 14940
+ 12928 14941
+ 12926 14942
+ 12925 14943
+ 12950 14944
= 14945 1
+ 12936 14928
+ 12898 14947
+ 12950 14943
+ 12925 14949
= 14950 13171
= 14949 1
+ 12936 14927
+ 12900 14953
+ 12950 14942
+ 12926 14955
= 14956 13173
= 14955 1
+ 12936 14926
+ 12904 14959
+ 12950 14941
+ 12928 14961
= 14962 13223
= 14961 1
+ 12936 14925
+ 12910 14965
+ 12950 14940
+ 13087 14967
= 14968 13352
= 14967 1
+ 12936 14924
+ 12912 14971
+ 12950 14939
+ 12930 14973
= 14974 13354
= 14973 1
+ 12936 14923
+ 12918 14977
+ 12950 14938
+ 13088 14979
= 14980 13552
= 14979 1
+ 12936 14922
+ 12919 14983
+ 12950 14937
+ 12934 14985
= 14986 13554
= 14985 1
+ 12936 14921
+ 12922 14989
+ 12950 14936
+ 13089 14991
= 14992 13812
= 14991 1
+ 12936 14920
+ 12924 14995
+ 12950 14935
+ 12936 14997
= 14998 13969
= 14997 1
+ 12936 14919
+ 12925 15001
+ 12950 14934
+ 12938 15003
= 15004 13971
= 15003 1
+ 12936 14918
+ 12928 15007
+ 12950 14933
+ 12940 15009
= 15010 14340
= 15009 1
+ 12936 14917
+ 12929 15013
+ 12950 14932
+ 13090 15015
= 15016 14342
= 15015 1
+ 12936 14916
+ 12931 15019
+ 12950 14931
+ 12946 15021
= 15022 14561
+ 12947 1
+ 12950 15024
+ 12950 1
+ 12947 15026
= 15025 15027
+ 13096 8
+ 13096 1
+ 5 15030
= 15029 15031
all 15032
spec 34 12936 2542
spec 15033 12934 15034
spec 15028 12960 15035
refl 15020
law 15037
subst 15023 15019 12962 15036 15038
+ 12950 14561
+ 12946 15026
= 15040 15041
spec 15033 12931 15034
spec 15042 14916 15043
subst 15018 15020 14689 15039 15044
refl 15014
law 15046
subst 15017 15013 14689 15045 15047
+ 12950 14342
+ 13090 15026
= 15049 15050
spec 15033 12929 15034
spec 15051 14917 15052
subst 15012 15014 14690 15048 15053
refl 15008
law 15055
subst 15011 15007 14690 15054 15056
+ 12950 14340
+ 12940 15026
= 15058 15059
spec 15033 12928 15034
spec 15060 14918 15061
subst 15006 15008 14691 15057 15062
refl 15002
law 15064
subst 15005 15001 14691 15063 15065
+ 12950 13971
+ 12938 15026
= 15067 15068
spec 15033 12925 15034
spec 15069 14919 15070
subst 15000 15002 14692 15066 15071
refl 14996
law 15073
subst 14999 14995 14692 15072 15074
+ 12950 13969
+ 12936 15026
= 15076 15077
spec 15033 12924 15034
spec 15078 14920 15079
subst 14994 14996 14693 15075 15080
refl 14990
law 15082
subst 14993 14989 14693 15081 15083
+ 12950 13812
+ 13089 15026
= 15085 15086
spec 15033 12922 15034
spec 15087 14921 15088
subst 14988 14990 14694 15084 15089
refl 14984
law 15091
subst 14987 14983 14694 15090 15092
+ 12950 13554
+ 12934 15026
= 15094 15095
spec 15033 12919 15034
spec 15096 14922 15097
subst 14982 14984 14695 15093 15098
refl 14978
law 15100
subst 14981 14977 14695 15099 15101
+ 12950 13552
+ 13088 15026
= 15103 15104
spec 15033 12918 15034
spec 15105 14923 15106
subst 14976 14978 14696 15102 15107
refl 14972
law 15109
subst 14975 14971 14696 15108 15110
+ 12950 13354
+ 12930 15026
= 15112 15113
spec 15033 12912 15034
spec 15114 14924 15115
subst 14970 14972 14697 15111 15116
refl 14966
law 15118
subst 14969 14965 14697 15117 15119
+ 12950 13352
+ 13087 15026
= 15121 15122
spec 15033 12910 15034
spec 15123 14925 15124
subst 14964 14966 14698 15120 15125
refl 14960
law 15127
subst 14963 14959 14698 15126 15128
+ 12950 13223
+ 12928 15026
= 15130 15131
spec 15033 12904 15034
spec 15132 14926 15133
subst 14958 14960 14699 15129 15134
refl 14954
law 15136
subst 14957 14953 14699 15135 15137
+ 12950 13173
+ 12926 15026
= 15139 15140
spec 15033 12900 15034
spec 15141 14927 15142
subst 14952 14954 14700 15138 15143
refl 14948
law 15145
subst 14951 14947 14700 15144 15146
+ 12950 13171
+ 12925 15026
= 15148 15149
spec 15033 12898 15034
spec 15150 14928 15151
subst 14946 14948 14701 15147 15152
+ 13010 13044
+ 12936 15154
+ 13071 13115
+ 12950 15156
= 15157 15026
= 15156 1
+ 12940 12957
+ 12938 15160
+ 12934 15161
+ 12931 15162
+ 12929 15163
+ 12928 15164
+ 12925 15165
+ 12924 15166
+ 12922 15167
+ 12919 15168
+ 12918 15169
+ 12912 15170
+ 12910 15171
+ 12904 15172
+ 12900 15173
+ 12898 15174
+ 12942 15175
+ 13092 13134
+ 13091 15177
+ 12947 15178
+ 12946 15179
+ 13090 15180
+ 12940 15181
+ 12938 15182
+ 12936 15183
+ 13089 15184
+ 12934 15185
+ 13088 15186
+ 12930 15187
+ 13087 15188
+ 12928 15189
+ 12926 15190
+ 12925 15191
+ 13062 15192
= 15193 1
+ 12942 15174
+ 12898 15195
+ 13062 15191
+ 12925 15197
= 15198 13171
= 15197 1
+ 12942 15173
+ 12900 15201
+ 13062 15190
+ 12926 15203
= 15204 13173
= 15203 1
+ 12942 15172
+ 12904 15207
+ 13062 15189
+ 12928 15209
= 15210 13223
= 15209 1
+ 12942 15171
+ 12910 15213
+ 13062 15188
+ 13087 15215
= 15216 13352
= 15215 1
+ 12942 15170
+ 12912 15219
+ 13062 15187
+ 12930 15221
= 15222 13354
= 15221 1
+ 12942 15169
+ 12918 15225
+ 13062 15186
+ 13088 15227
= 15228 13552
= 15227 1
+ 12942 15168
+ 12919 15231
+ 13062 15185
+ 12934 15233
= 15234 13554
= 15233 1
+ 12942 15167
+ 12922 15237
+ 13062 15184
+ 13089 15239
= 15240 13812
= 15239 1
+ 12942 15166
+ 12924 15243
+ 13062 15183
+ 12936 15245
= 15246 13969
= 15245 1
+ 12942 15165
+ 12925 15249
+ 13062 15182
+ 12938 15251
= 15252 13971
= 15251 1
+ 12942 15164
+ 12928 15255
+ 13062 15181
+ 12940 15257
= 15258 14340
= 15257 1
+ 12942 15163
+ 12929 15261
+ 13062 15180
+ 13090 15263
= 15264 14342
= 15263 1
+ 12942 15162
+ 12931 15267
+ 13062 15179
+ 12946 15269
= 15270 14561
= 15269 1
+ 12942 15161
+ 12934 15273
+ 13062 15178
+ 12947 15275
= 15276 15024
= 15275 1
+ 12942 15160
+ 12938 15279
+ 13062 15177
+ 13091 15281
+ 13091 1
= 15282 15283
+ 13092 1
+ 13062 15285
+ 13062 1
+ 13092 15287
= 15286 15288
* 371 691
* 391 15290
+ 15291 8
+ 15291 1
+ 5 15293
= 15292 15294
all 15295
spec 34 12942 2542
spec 15296 12940 15297
spec 15289 12957 15298
refl 15280
law 15300
subst 15284 15279 12959 15299 15301
+ 13062 15283
+ 13091 15287
= 15303 15304
spec 15296 12938 15297
spec 15305 15160 15306
subst 15278 15280 12960 15302 15307
refl 15274
law 15309
subst 15277 15273 12960 15308 15310
+ 13062 15024
+ 12947 15287
= 15312 15313
spec 15296 12934 15297
spec 15314 15161 15315
subst 15272 15274 14916 15311 15316
refl 15268
law 15318
subst 15271 15267 14916 15317 15319
+ 13062 14561
+ 12946 15287
= 15321 15322
spec 15296 12931 15297
spec 15323 15162 15324
subst 15266 15268 14917 15320 15325
refl 15262
law 15327
subst 15265 15261 14917 15326 15328
+ 13062 14342
+ 13090 15287
= 15330 15331
spec 15296 12929 15297
spec 15332 15163 15333
subst 15260 15262 14918 15329 15334
refl 15256
law 15336
subst 15259 15255 14918 15335 15337
+ 13062 14340
+ 12940 15287
= 15339 15340
spec 15296 12928 15297
spec 15341 15164 15342
subst 15254 15256 14919 15338 15343
refl 15250
law 15345
subst 15253 15249 14919 15344 15346
+ 13062 13971
+ 12938 15287
= 15348 15349
spec 15296 12925 15297
spec 15350 15165 15351
subst 15248 15250 14920 15347 15352
refl 15244
law 15354
subst 15247 15243 14920 15353 15355
+ 13062 13969
+ 12936 15287
= 15357 15358
spec 15296 12924 15297
spec 15359 15166 15360
subst 15242 15244 14921 15356 15361
refl 15238
law 15363
subst 15241 15237 14921 15362 15364
+ 13062 13812
+ 13089 15287
= 15366 15367
spec 15296 12922 15297
spec 15368 15167 15369
subst 15236 15238 14922 15365 15370
refl 15232
law 15372
subst 15235 15231 14922 15371 15373
+ 13062 13554
+ 12934 15287
= 15375 15376
spec 15296 12919 15297
spec 15377 15168 15378
subst 15230 15232 14923 15374 15379
refl 15226
law 15381
subst 15229 15225 14923 15380 15382
+ 13062 13552
+ 13088 15287
= 15384 15385
spec 15296 12918 15297
spec 15386 15169 15387
subst 15224 15226 14924 15383 15388
refl 15220
law 15390
subst 15223 15219 14924 15389 15391
+ 13062 13354
+ 12930 15287
= 15393 15394
spec 15296 12912 15297
spec 15395 15170 15396
subst 15218 15220 14925 15392 15397
refl 15214
law 15399
subst 15217 15213 14925 15398 15400
+ 13062 13352
+ 13087 15287
= 15402 15403
spec 15296 12910 15297
spec 15404 15171 15405
subst 15212 15214 14926 15401 15406
refl 15208
law 15408
subst 15211 15207 14926 15407 15409
+ 13062 13223
+ 12928 15287
= 15411 15412
spec 15296 12904 15297
spec 15413 15172 15414
subst 15206 15208 14927 15410 15415
refl 15202
law 15417
subst 15205 15201 14927 15416 15418
+ 13062 13173
+ 12926 15287
= 15420 15421
spec 15296 12900 15297
spec 15422 15173 15423
subst 15200 15202 14928 15419 15424
refl 15196
law 15426
subst 15199 15195 14928 15425 15427
+ 13062 13171
+ 12925 15287
= 15429 15430
spec 15296 12898 15297
spec 15431 15174 15432
subst 15194 15196 14929 15428 15433
+ 13009 13044
+ 12942 15435
+ 13070 13115
+ 13062 15437
= 15438 15287
= 15437 1
+ 12940 12956
+ 12938 15441
+ 12934 15442
+ 12931 15443
+ 12929 15444
+ 12928 15445
+ 12925 15446
+ 12924 15447
+ 12922 15448
+ 12919 15449
+ 12918 15450
+ 12912 15451
+ 12910 15452
+ 12904 15453
+ 12900 15454
+ 12898 15455
+ 12943 15456
+ 13092 13133
+ 13091 15458
+ 12947 15459
+ 12946 15460
+ 13090 15461
+ 12940 15462
+ 12938 15463
+ 12936 15464
+ 13089 15465
+ 12934 15466
+ 13088 15467
+ 12930 15468
+ 13087 15469
+ 12928 15470
+ 12926 15471
+ 12925 15472
+ 13063 15473
= 15474 1
+ 12943 15455
+ 12898 15476
+ 13063 15472
+ 12925 15478
= 15479 13171
= 15478 1
+ 12943 15454
+ 12900 15482
+ 13063 15471
+ 12926 15484
= 15485 13173
= 15484 1
+ 12943 15453
+ 12904 15488
+ 13063 15470
+ 12928 15490
= 15491 13223
= 15490 1
+ 12943 15452
+ 12910 15494
+ 13063 15469
+ 13087 15496
= 15497 13352
= 15496 1
+ 12943 15451
+ 12912 15500
+ 13063 15468
+ 12930 15502
= 15503 13354
= 15502 1
+ 12943 15450
+ 12918 15506
+ 13063 15467
+ 13088 15508
= 15509 13552
= 15508 1
+ 12943 15449
+ 12919 15512
+ 13063 15466
+ 12934 15514
= 15515 13554
= 15514 1
+ 12943 15448
+ 12922 15518
+ 13063 15465
+ 13089 15520
= 15521 13812
= 15520 1
+ 12943 15447
+ 12924 15524
+ 13063 15464
+ 12936 15526
= 15527 13969
= 15526 1
+ 12943 15446
+ 12925 15530
+ 13063 15463
+ 12938 15532
= 15533 13971
= 15532 1
+ 12943 15445
+ 12928 15536
+ 13063 15462
+ 12940 15538
= 15539 14340
= 15538 1
+ 12943 15444
+ 12929 15542
+ 13063 15461
+ 13090 15544
= 15545 14342
= 15544 1
+ 12943 15443
+ 12931 15548
+ 13063 15460
+ 12946 15550
= 15551 14561
= 15550 1
+ 12943 15442
+ 12934 15554
+ 13063 15459
+ 12947 15556
= 15557 15024
= 15556 1
+ 12943 15441
+ 12938 15560
+ 13063 15458
+ 13091 15562
= 15563 15283
+ 13063 15285
+ 13063 1
+ 13092 15566
= 15565 15567
* 387 12935
+ 15569 8
+ 15569 1
+ 5 15571
= 15570 15572
all 15573
spec 34 12943 2542
spec 15574 12940 15575
spec 15568 12956 15576
refl 15561
law 15578
subst 15564 15560 15160 15577 15579
+ 13063 15283
+ 13091 15566
= 15581 15582
spec 15574 12938 15575
spec 15583 15441 15584
subst 15559 15561 15161 15580 15585
refl 15555
law 15587
subst 15558 15554 15161 15586 15588
+ 13063 15024
+ 12947 15566
= 15590 15591
spec 15574 12934 15575
spec 15592 15442 15593
subst 15553 15555 15162 15589 15594
refl 15549
law 15596
subst 15552 15548 15162 15595 15597
+ 13063 14561
+ 12946 15566
= 15599 15600
spec 15574 12931 15575
spec 15601 15443 15602
subst 15547 15549 15163 15598 15603
refl 15543
law 15605
subst 15546 15542 15163 15604 15606
+ 13063 14342
+ 13090 15566
= 15608 15609
spec 15574 12929 15575
spec 15610 15444 15611
subst 15541 15543 15164 15607 15612
refl 15537
law 15614
subst 15540 15536 15164 15613 15615
+ 13063 14340
+ 12940 15566
= 15617 15618
spec 15574 12928 15575
spec 15619 15445 15620
subst 15535 15537 15165 15616 15621
refl 15531
law 15623
subst 15534 15530 15165 15622 15624
+ 13063 13971
+ 12938 15566
= 15626 15627
spec 15574 12925 15575
spec 15628 15446 15629
subst 15529 15531 15166 15625 15630
refl 15525
law 15632
subst 15528 15524 15166 15631 15633
+ 13063 13969
+ 12936 15566
= 15635 15636
spec 15574 12924 15575
spec 15637 15447 15638
subst 15523 15525 15167 15634 15639
refl 15519
law 15641
subst 15522 15518 15167 15640 15642
+ 13063 13812
+ 13089 15566
= 15644 15645
spec 15574 12922 15575
spec 15646 15448 15647
subst 15517 15519 15168 15643 15648
refl 15513
law 15650
subst 15516 15512 15168 15649 15651
+ 13063 13554
+ 12934 15566
= 15653 15654
spec 15574 12919 15575
spec 15655 15449 15656
subst 15511 15513 15169 15652 15657
refl 15507
law 15659
subst 15510 15506 15169 15658 15660
+ 13063 13552
+ 13088 15566
= 15662 15663
spec 15574 12918 15575
spec 15664 15450 15665
subst 15505 15507 15170 15661 15666
refl 15501
law 15668
subst 15504 15500 15170 15667 15669
+ 13063 13354
+ 12930 15566
= 15671 15672
spec 15574 12912 15575
spec 15673 15451 15674
subst 15499 15501 15171 15670 15675
refl 15495
law 15677
subst 15498 15494 15171 15676 15678
+ 13063 13352
+ 13087 15566
= 15680 15681
spec 15574 12910 15575
spec 15682 15452 15683
subst 15493 15495 15172 15679 15684
refl 15489
law 15686
subst 15492 15488 15172 15685 15687
+ 13063 13223
+ 12928 15566
= 15689 15690
spec 15574 12904 15575
spec 15691 15453 15692
subst 15487 15489 15173 15688 15693
refl 15483
law 15695
subst 15486 15482 15173 15694 15696
+ 13063 13173
+ 12926 15566
= 15698 15699
spec 15574 12900 15575
spec 15700 15454 15701
subst 15481 15483 15174 15697 15702
refl 15477
law 15704
subst 15480 15476 15174 15703 15705
+ 13063 13171
+ 12925 15566
= 15707 15708
spec 15574 12898 15575
spec 15709 15455 15710
subst 15475 15477 15175 15706 15711
+ 13008 13044
+ 12943 15713
+ 13069 13115
+ 13063 15715
= 15716 15566
= 15715 1
+ 12945 12953
+ 12944 15719
+ 12940 15720
+ 12938 15721
+ 12934 15722
+ 12931 15723
+ 12929 15724
+ 12928 15725
+ 12925 15726
+ 12924 15727
+ 12922 15728
+ 12919 15729
+ 12918 15730
+ 12912 15731
+ 12910 15732
+ 12904 15733
+ 12900 15734
+ 12898 15735
+ 12946 15736
+ 13094 13130
+ 13093 15738
+ 13092 15739
+ 13091 15740
+ 12947 15741
+ 12946 15742
+ 13090 15743
+ 12940 15744
+ 12938 15745
+ 12936 15746
+ 13089 15747
+ 12934 15748
+ 13088 15749
+ 12930 15750
+ 13087 15751
+ 12928 15752
+ 12926 15753
+ 12925 15754
+ 13064 15755
= 15756 1
+ 12946 15735
+ 12898 15758
+ 13064 15754
+ 12925 15760
= 15761 13171
= 15760 1
+ 12946 15734
+ 12900 15764
+ 13064 15753
+ 12926 15766
= 15767 13173
= 15766 1
+ 12946 15733
+ 12904 15770
+ 13064 15752
+ 12928 15772
= 15773 13223
= 15772 1
+ 12946 15732
+ 12910 15776
+ 13064 15751
+ 13087 15778
= 15779 13352
= 15778 1
+ 12946 15731
+ 12912 15782
+ 13064 15750
+ 12930 15784
= 15785 13354
= 15784 1
+ 12946 15730
+ 12918 15788
+ 13064 15749
+ 13088 15790
= 15791 13552
= 15790 1
+ 12946 15729
+ 12919 15794
+ 13064 15748
+ 12934 15796
= 15797 13554
= 15796 1
+ 12946 15728
+ 12922 15800
+ 13064 15747
+ 13089 15802
= 15803 13812
= 15802 1
+ 12946 15727
+ 12924 15806
+ 13064 15746
+ 12936 15808
= 15809 13969
= 15808 1
+ 12946 15726
+ 12925 15812
+ 13064 15745
+ 12938 15814
= 15815 13971
= 15814 1
+ 12946 15725
+ 12928 15818
+ 13064 15744
+ 12940 15820
= 15821 14340
= 15820 1
+ 12946 15724
+ 12929 15824
+ 13064 15743
+ 13090 15826
= 15827 14342
= 15826 1
+ 12946 15723
+ 12931 15830
+ 13064 15742
+ 12946 15832
= 15833 14561
= 15832 1
+ 12946 15722
+ 12934 15836
+ 13064 15741
+ 12947 15838
= 15839 15024
= 15838 1
+ 12946 15721
+ 12938 15842
+ 13064 15740
+ 13091 15844
= 15845 15283
= 15844 1
+ 12946 15720
+ 12940 15848
+ 13064 15739
+ 13092 15850
= 15851 15285
= 15850 1
+ 12946 15719
+ 12944 15854
+ 13064 15738
+ 13093 15856
+ 13093 1
= 15857 15858
+ 13094 1
+ 13064 15860
+ 13064 1
+ 13094 15862
= 15861 15863
* 387 12941
+ 15865 8
+ 15865 1
+ 5 15867
= 15866 15868
all 15869
spec 34 12946 2542
spec 15870 12945 15871
spec 15864 12953 15872
refl 15855
law 15874
subst 15859 15854 12955 15873 15875
+ 13064 15858
+ 13093 15862
= 15877 15878
spec 15870 12944 15871
spec 15879 15719 15880
subst 15853 15855 12956 15876 15881
refl 15849
law 15883
subst 15852 15848 12956 15882 15884
+ 13064 15285
+ 13092 15862
= 15886 15887
spec 15870 12940 15871
spec 15888 15720 15889
subst 15847 15849 15441 15885 15890
refl 15843
law 15892
subst 15846 15842 15441 15891 15893
+ 13064 15283
+ 13091 15862
= 15895 15896
spec 15870 12938 15871
spec 15897 15721 15898
subst 15841 15843 15442 15894 15899
refl 15837
law 15901
subst 15840 15836 15442 15900 15902
+ 13064 15024
+ 12947 15862
= 15904 15905
spec 15870 12934 15871
spec 15906 15722 15907
subst 15835 15837 15443 15903 15908
refl 15831
law 15910
subst 15834 15830 15443 15909 15911
+ 13064 14561
+ 12946 15862
= 15913 15914
spec 15870 12931 15871
spec 15915 15723 15916
subst 15829 15831 15444 15912 15917
refl 15825
law 15919
subst 15828 15824 15444 15918 15920
+ 13064 14342
+ 13090 15862
= 15922 15923
spec 15870 12929 15871
spec 15924 15724 15925
subst 15823 15825 15445 15921 15926
refl 15819
law 15928
subst 15822 15818 15445 15927 15929
+ 13064 14340
+ 12940 15862
= 15931 15932
spec 15870 12928 15871
spec 15933 15725 15934
subst 15817 15819 15446 15930 15935
refl 15813
law 15937
subst 15816 15812 15446 15936 15938
+ 13064 13971
+ 12938 15862
= 15940 15941
spec 15870 12925 15871
spec 15942 15726 15943
subst 15811 15813 15447 15939 15944
refl 15807
law 15946
subst 15810 15806 15447 15945 15947
+ 13064 13969
+ 12936 15862
= 15949 15950
spec 15870 12924 15871
spec 15951 15727 15952
subst 15805 15807 15448 15948 15953
refl 15801
law 15955
subst 15804 15800 15448 15954 15956
+ 13064 13812
+ 13089 15862
= 15958 15959
spec 15870 12922 15871
spec 15960 15728 15961
subst 15799 15801 15449 15957 15962
refl 15795
law 15964
subst 15798 15794 15449 15963 15965
+ 13064 13554
+ 12934 15862
= 15967 15968
spec 15870 12919 15871
spec 15969 15729 15970
subst 15793 15795 15450 15966 15971
refl 15789
law 15973
subst 15792 15788 15450 15972 15974
+ 13064 13552
+ 13088 15862
= 15976 15977
spec 15870 12918 15871
spec 15978 15730 15979
subst 15787 15789 15451 15975 15980
refl 15783
law 15982
subst 15786 15782 15451 15981 15983
+ 13064 13354
+ 12930 15862
= 15985 15986
spec 15870 12912 15871
spec 15987 15731 15988
subst 15781 15783 15452 15984 15989
refl 15777
law 15991
subst 15780 15776 15452 15990 15992
+ 13064 13352
+ 13087 15862
= 15994 15995
spec 15870 12910 15871
spec 15996 15732 15997
subst 15775 15777 15453 15993 15998
refl 15771
law 16000
subst 15774 15770 15453 15999 16001
+ 13064 13223
+ 12928 15862
= 16003 16004
spec 15870 12904 15871
spec 16005 15733 16006
subst 15769 15771 15454 16002 16007
refl 15765
law 16009
subst 15768 15764 15454 16008 16010
+ 13064 13173
+ 12926 15862
= 16012 16013
spec 15870 12900 15871
spec 16014 15734 16015
subst 15763 15765 15455 16011 16016
refl 15759
law 16018
subst 15762 15758 15455 16017 16019
+ 13064 13171
+ 12925 15862
= 16021 16022
spec 15870 12898 15871
spec 16023 15735 16024
subst 15757 15759 15456 16020 16025
+ 13007 13044
+ 12946 16027
+ 13068 13115
+ 13064 16029
= 16030 15862
= 16029 1
+ 12947 12951
+ 12945 16033
+ 12944 16034
+ 12940 16035
+ 12938 16036
+ 12934 16037
+ 12931 16038
+ 12929 16039
+ 12928 16040
+ 12925 16041
+ 12924 16042
+ 12922 16043
+ 12919 16044
+ 12918 16045
+ 12912 16046
+ 12910 16047
+ 12904 16048
+ 12900 16049
+ 12898 16050
+ 12948 16051
+ 13095 13128
+ 13094 16053
+ 13093 16054
+ 13092 16055
+ 13091 16056
+ 12947 16057
+ 12946 16058
+ 13090 16059
+ 12940 16060
+ 12938 16061
+ 12936 16062
+ 13089 16063
+ 12934 16064
+ 13088 16065
+ 12930 16066
+ 13087 16067
+ 12928 16068
+ 12926 16069
+ 12925 16070
+ 13066 16071
= 16072 1
+ 12948 16050
+ 12898 16074
+ 13066 16070
+ 12925 16076
= 16077 13171
= 16076 1
+ 12948 16049
+ 12900 16080
+ 13066 16069
+ 12926 16082
= 16083 13173
= 16082 1
+ 12948 16048
+ 12904 16086
+ 13066 16068
+ 12928 16088
= 16089 13223
= 16088 1
+ 12948 16047
+ 12910 16092
+ 13066 16067
+ 13087 16094
= 16095 13352
= 16094 1
+ 12948 16046
+ 12912 16098
+ 13066 16066
+ 12930 16100
= 16101 13354
= 16100 1
+ 12948 16045
+ 12918 16104
+ 13066 16065
+ 13088 16106
= 16107 13552
= 16106 1
+ 12948 16044
+ 12919 16110
+ 13066 16064
+ 12934 16112
= 16113 13554
= 16112 1
+ 12948 16043
+ 12922 16116
+ 13066 16063
+ 13089 16118
= 16119 13812
= 16118 1
+ 12948 16042
+ 12924 16122
+ 13066 16062
+ 12936 16124
= 16125 13969
= 16124 1
+ 12948 16041
+ 12925 16128
+ 13066 16061
+ 12938 16130
= 16131 13971
= 16130 1
+ 12948 16040
+ 12928 16134
+ 13066 16060
+ 12940 16136
= 16137 14340
= 16136 1
+ 12948 16039
+ 12929 16140
+ 13066 16059
+ 13090 16142
= 16143 14342
= 16142 1
+ 12948 16038
+ 12931 16146
+ 13066 16058
+ 12946 16148
= 16149 14561
= 16148 1
+ 12948 16037
+ 12934 16152
+ 13066 16057
+ 12947 16154
= 16155 15024
= 16154 1
+ 12948 16036
+ 12938 16158
+ 13066 16056
+ 13091 16160
= 16161 15283
= 16160 1
+ 12948 16035
+ 12940 16164
+ 13066 16055
+ 13092 16166
= 16167 15285
= 16166 1
+ 12948 16034
+ 12944 16170
+ 13066 16054
+ 13093 16172
= 16173 15858
= 16172 1
+ 12948 16033
+ 12945 16176
+ 13066 16053
+ 13094 16178
= 16179 15860
+ 13095 1
+ 13066 16181
+ 13066 1
+ 13095 16183
= 16182 16184
* 375 691
* 387 16186
+ 16187 8
+ 16187 1
+ 5 16189
= 16188 16190
all 16191
spec 34 12948 2542
spec 16192 12947 16193
spec 16185 12951 16194
refl 16177
law 16196
subst 16180 16176 12953 16195 16197
+ 13066 15860
+ 13094 16183
= 16199 16200
spec 16192 12945 16193
spec 16201 16033 16202
subst 16175 16177 15719 16198 16203
refl 16171
law 16205
subst 16174 16170 15719 16204 16206
+ 13066 15858
+ 13093 16183
= 16208 16209
spec 16192 12944 16193
spec 16210 16034 16211
subst 16169 16171 15720 16207 16212
refl 16165
law 16214
subst 16168 16164 15720 16213 16215
+ 13066 15285
+ 13092 16183
= 16217 16218
spec 16192 12940 16193
spec 16219 16035 16220
subst 16163 16165 15721 16216 16221
refl 16159
law 16223
subst 16162 16158 15721 16222 16224
+ 13066 15283
+ 13091 16183
= 16226 16227
spec 16192 12938 16193
spec 16228 16036 16229
subst 16157 16159 15722 16225 16230
refl 16153
law 16232
subst 16156 16152 15722 16231 16233
+ 13066 15024
+ 12947 16183
= 16235 16236
spec 16192 12934 16193
spec 16237 16037 16238
subst 16151 16153 15723 16234 16239
refl 16147
law 16241
subst 16150 16146 15723 16240 16242
+ 13066 14561
+ 12946 16183
= 16244 16245
spec 16192 12931 16193
spec 16246 16038 16247
subst 16145 16147 15724 16243 16248
refl 16141
law 16250
subst 16144 16140 15724 16249 16251
+ 13066 14342
+ 13090 16183
= 16253 16254
spec 16192 12929 16193
spec 16255 16039 16256
subst 16139 16141 15725 16252 16257
refl 16135
law 16259
subst 16138 16134 15725 16258 16260
+ 13066 14340
+ 12940 16183
= 16262 16263
spec 16192 12928 16193
spec 16264 16040 16265
subst 16133 16135 15726 16261 16266
refl 16129
law 16268
subst 16132 16128 15726 16267 16269
+ 13066 13971
+ 12938 16183
= 16271 16272
spec 16192 12925 16193
spec 16273 16041 16274
subst 16127 16129 15727 16270 16275
refl 16123
law 16277
subst 16126 16122 15727 16276 16278
+ 13066 13969
+ 12936 16183
= 16280 16281
spec 16192 12924 16193
spec 16282 16042 16283
subst 16121 16123 15728 16279 16284
refl 16117
law 16286
subst 16120 16116 15728 16285 16287
+ 13066 13812
+ 13089 16183
= 16289 16290
spec 16192 12922 16193
spec 16291 16043 16292
subst 16115 16117 15729 16288 16293
refl 16111
law 16295
subst 16114 16110 15729 16294 16296
+ 13066 13554
+ 12934 16183
= 16298 16299
spec 16192 12919 16193
spec 16300 16044 16301
subst 16109 16111 15730 16297 16302
refl 16105
law 16304
subst 16108 16104 15730 16303 16305
+ 13066 13552
+ 13088 16183
= 16307 16308
spec 16192 12918 16193
spec 16309 16045 16310
subst 16103 16105 15731 16306 16311
refl 16099
law 16313
subst 16102 16098 15731 16312 16314
+ 13066 13354
+ 12930 16183
= 16316 16317
spec 16192 12912 16193
spec 16318 16046 16319
subst 16097 16099 15732 16315 16320
refl 16093
law 16322
subst 16096 16092 15732 16321 16323
+ 13066 13352
+ 13087 16183
= 16325 16326
spec 16192 12910 16193
spec 16327 16047 16328
subst 16091 16093 15733 16324 16329
refl 16087
law 16331
subst 16090 16086 15733 16330 16332
+ 13066 13223
+ 12928 16183
= 16334 16335
spec 16192 12904 16193
spec 16336 16048 16337
subst 16085 16087 15734 16333 16338
refl 16081
law 16340
subst 16084 16080 15734 16339 16341
+ 13066 13173
+ 12926 16183
= 16343 16344
spec 16192 12900 16193
spec 16345 16049 16346
subst 16079 16081 15735 16342 16347
refl 16075
law 16349
subst 16078 16074 15735 16348 16350
+ 13066 13171
+ 12925 16183
= 16352 16353
spec 16192 12898 16193
spec 16354 16050 16355
subst 16073 16075 15736 16351 16356
+ 12949 13044
+ 12948 16358
+ 13067 13115
+ 13066 16360
= 16361 16183
= 16360 1
+ 12949 13043
+ 12898 16364
+ 13067 13114
+ 12925 16366
= 16367 13171
= 16366 1
+ 12949 13042
+ 12900 16370
+ 13067 13113
+ 12926 16372
= 16373 13173
= 16372 1
+ 12949 13041
+ 12904 16376
+ 13067 13112
+ 12928 16378
= 16379 13223
= 16378 1
+ 12949 13040
+ 12910 16382
+ 13067 13111
+ 13087 16384
= 16385 13352
= 16384 1
+ 12949 13039
+ 12912 16388
+ 13067 13110
+ 12930 16390
= 16391 13354
= 16390 1
+ 12949 13038
+ 12918 16394
+ 13067 13109
+ 13088 16396
= 16397 13552
= 16396 1
+ 12949 13037
+ 12919 16400
+ 13067 13108
+ 12934 16402
= 16403 13554
= 16402 1
+ 12949 13036
+ 12922 16406
+ 13067 13107
+ 13089 16408
= 16409 13812
= 16408 1
+ 12949 13035
+ 12924 16412
+ 13067 13106
+ 12936 16414
= 16415 13969
= 16414 1
+ 12949 13034
+ 12925 16418
+ 13067 13105
+ 12938 16420
= 16421 13971
= 16420 1
+ 12949 13033
+ 12928 16424
+ 13067 13104
+ 12940 16426
= 16427 14340
= 16426 1
+ 12949 13032
+ 12929 16430
+ 13067 13103
+ 13090 16432
= 16433 14342
= 16432 1
+ 12949 13031
+ 12931 16436
+ 13067 13102
+ 12946 16438
= 16439 14561
= 16438 1
+ 12949 13030
+ 12934 16442
+ 13067 13101
+ 12947 16444
= 16445 15024
= 16444 1
+ 12949 13029
+ 12938 16448
+ 13067 13100
+ 13091 16450
= 16451 15283
= 16450 1
+ 12949 13028
+ 12940 16454
+ 13067 13099
+ 13092 16456
= 16457 15285
= 16456 1
+ 12949 13027
+ 12944 16460
+ 13067 13098
+ 13093 16462
= 16463 15858
= 16462 1
+ 12949 13026
+ 12945 16466
+ 13067 13097
+ 13094 16468
= 16469 15860
+ 13067 16181
+ 13067 1
+ 13095 16472
= 16471 16473
* 371 689
* 387 16475
+ 16476 8
+ 16476 1
+ 5 16478
= 16477 16479
all 16480
spec 34 12949 2542
spec 16481 12947 16482
spec 16474 12950 16483
refl 16467
law 16485
subst 16470 16466 16033 16484 16486
+ 13067 15860
+ 13094 16472
= 16488 16489
spec 16481 12945 16482
spec 16490 13026 16491
subst 16465 16467 16034 16487 16492
refl 16461
law 16494
subst 16464 16460 16034 16493 16495
+ 13067 15858
+ 13093 16472
= 16497 16498
spec 16481 12944 16482
spec 16499 13027 16500
subst 16459 16461 16035 16496 16501
refl 16455
law 16503
subst 16458 16454 16035 16502 16504
+ 13067 15285
+ 13092 16472
= 16506 16507
spec 16481 12940 16482
spec 16508 13028 16509
subst 16453 16455 16036 16505 16510
refl 16449
law 16512
subst 16452 16448 16036 16511 16513
+ 13067 15283
+ 13091 16472
= 16515 16516
spec 16481 12938 16482
spec 16517 13029 16518
subst 16447 16449 16037 16514 16519
refl 16443
law 16521
subst 16446 16442 16037 16520 16522
+ 13067 15024
+ 12947 16472
= 16524 16525
spec 16481 12934 16482
spec 16526 13030 16527
subst 16441 16443 16038 16523 16528
refl 16437
law 16530
subst 16440 16436 16038 16529 16531
+ 13067 14561
+ 12946 16472
= 16533 16534
spec 16481 12931 16482
spec 16535 13031 16536
subst 16435 16437 16039 16532 16537
refl 16431
law 16539
subst 16434 16430 16039 16538 16540
+ 13067 14342
+ 13090 16472
= 16542 16543
spec 16481 12929 16482
spec 16544 13032 16545
subst 16429 16431 16040 16541 16546
refl 16425
law 16548
subst 16428 16424 16040 16547 16549
+ 13067 14340
+ 12940 16472
= 16551 16552
spec 16481 12928 16482
spec 16553 13033 16554
subst 16423 16425 16041 16550 16555
refl 16419
law 16557
subst 16422 16418 16041 16556 16558
+ 13067 13971
+ 12938 16472
= 16560 16561
spec 16481 12925 16482
spec 16562 13034 16563
subst 16417 16419 16042 16559 16564
refl 16413
law 16566
subst 16416 16412 16042 16565 16567
+ 13067 13969
+ 12936 16472
= 16569 16570
spec 16481 12924 16482
spec 16571 13035 16572
subst 16411 16413 16043 16568 16573
refl 16407
law 16575
subst 16410 16406 16043 16574 16576
+ 13067 13812
+ 13089 16472
= 16578 16579
spec 16481 12922 16482
spec 16580 13036 16581
subst 16405 16407 16044 16577 16582
refl 16401
law 16584
subst 16404 16400 16044 16583 16585
+ 13067 13554
+ 12934 16472
= 16587 16588
spec 16481 12919 16482
spec 16589 13037 16590
subst 16399 16401 16045 16586 16591
refl 16395
law 16593
subst 16398 16394 16045 16592 16594
+ 13067 13552
+ 13088 16472
= 16596 16597
spec 16481 12918 16482
spec 16598 13038 16599
subst 16393 16395 16046 16595 16600
refl 16389
law 16602
subst 16392 16388 16046 16601 16603
+ 13067 13354
+ 12930 16472
= 16605 16606
spec 16481 12912 16482
spec 16607 13039 16608
subst 16387 16389 16047 16604 16609
refl 16383
law 16611
subst 16386 16382 16047 16610 16612
+ 13067 13352
+ 13087 16472
= 16614 16615
spec 16481 12910 16482
spec 16616 13040 16617
subst 16381 16383 16048 16613 16618
refl 16377
law 16620
subst 16380 16376 16048 16619 16621
+ 13067 13223
+ 12928 16472
= 16623 16624
spec 16481 12904 16482
spec 16625 13041 16626
subst 16375 16377 16049 16622 16627
refl 16371
law 16629
subst 16374 16370 16049 16628 16630
+ 13067 13173
+ 12926 16472
= 16632 16633
spec 16481 12900 16482
spec 16634 13042 16635
subst 16369 16371 16050 16631 16636
refl 16365
law 16638
subst 16368 16364 16050 16637 16639
+ 13067 13171
+ 12925 16472
= 16641 16642
spec 16481 12898 16482
spec 16643 13043 16644
subst 16363 16365 16051 16640 16645
refl 16359
law 16647
subst 16362 16358 16051 16646 16648
+ 13068 1
+ 13066 16472
= 16650 16651
+ 16187 5
+ 16653 1
= 16654 16188
all 16655
spec 23 12948 2542
spec 16656 12949 16657
spec 16652 13044 16658
subst 16032 16359 16052 16649 16659
subst 16032 16052 15736 16357 16660
refl 16028
law 16662
subst 16031 16027 15736 16661 16663
+ 13069 1
+ 13064 16650
= 16665 16666
+ 15865 5
+ 16668 1
= 16669 15866
all 16670
spec 23 12946 2542
spec 16671 13007 16672
spec 16667 13044 16673
subst 15718 16028 15737 16664 16674
subst 15718 15737 15456 16026 16675
refl 15714
law 16677
subst 15717 15713 15456 16676 16678
+ 13070 1
+ 13063 16665
= 16680 16681
+ 15569 5
+ 16683 1
= 16684 15570
all 16685
spec 23 12943 2542
spec 16686 13008 16687
spec 16682 13044 16688
subst 15440 15714 15457 16679 16689
subst 15440 15457 15175 15712 16690
refl 15436
law 16692
subst 15439 15435 15175 16691 16693
+ 13071 1
+ 13062 16680
= 16695 16696
+ 15291 5
+ 16698 1
= 16699 15292
all 16700
spec 23 12942 2542
spec 16701 13009 16702
spec 16697 13044 16703
subst 15159 15436 15176 16694 16704
subst 15159 15176 14929 15434 16705
refl 15155
law 16707
subst 15158 15154 14929 16706 16708
+ 13072 1
+ 12950 16695
= 16710 16711
+ 13096 5
+ 16713 1
= 16714 15029
all 16715
spec 23 12936 2542
spec 16716 13010 16717
spec 16712 13044 16718
subst 14915 15155 14930 16709 16719
subst 14915 14930 14701 15153 16720
refl 14911
law 16722
subst 14914 14910 14701 16721 16723
+ 13073 1
+ 13060 16710
= 16725 16726
+ 14793 5
+ 16728 1
= 16729 14794
all 16730
spec 23 12933 2542
spec 16731 13011 16732
spec 16727 13044 16733
subst 14688 14911 14702 16724 16734
subst 14688 14702 14473 14909 16735
refl 14684
law 16737
subst 14687 14683 14473 16736 16738
+ 13074 1
+ 13059 16725
= 16740 16741
+ 14566 5
+ 16743 1
= 16744 14567
all 16745
spec 23 12932 2542
spec 16746 13012 16747
spec 16742 13044 16748
subst 14460 14684 14474 16739 16749
subst 14460 14474 14260 14682 16750
refl 14456
law 16752
subst 14459 14455 14260 16751 16753
+ 13075 1
+ 13058 16740
= 16755 16756
+ 14347 5
+ 16758 1
= 16759 14348
all 16760
spec 23 12930 2542
spec 16761 13013 16762
spec 16757 13044 16763
subst 14248 14456 14261 16754 16764
subst 14248 14261 14082 14454 16765
refl 14244
law 16767
subst 14247 14243 14082 16766 16768
+ 13076 1
+ 13057 16755
= 16770 16771
+ 14153 5
+ 16773 1
= 16774 14154
all 16775
spec 23 12927 2542
spec 16776 13014 16777
spec 16772 13044 16778
subst 14072 14244 14083 16769 16779
subst 14072 14083 13903 14242 16780
refl 14068
law 16782
subst 14071 14067 13903 16781 16783
+ 13077 1
+ 13056 16770
= 16785 16786
+ 13977 5
+ 16788 1
= 16789 13978
all 16790
spec 23 12926 2542
spec 16791 13015 16792
spec 16787 13044 16793
subst 13893 14068 13904 16784 16794
subst 13893 13904 13759 14066 16795
refl 13889
law 16797
subst 13892 13888 13759 16796 16798
+ 13078 1
+ 13054 16785
= 16800 16801
+ 12949 5
+ 16803 1
= 16804 13817
all 16805
spec 23 12923 2542
spec 16806 13016 16807
spec 16802 13044 16808
subst 13751 13889 13760 16799 16809
subst 13751 13760 13633 13887 16810
refl 13747
law 16812
subst 13750 13746 13633 16811 16813
+ 13079 1
+ 13053 16800
= 16815 16816
+ 13683 5
+ 16818 1
= 16819 13684
all 16820
spec 23 12921 2542
spec 16821 13017 16822
spec 16817 13044 16823
subst 13626 13747 13634 16814 16824
subst 13626 13634 13507 13745 16825
refl 13622
law 16827
subst 13625 13621 13507 16826 16828
+ 13080 1
+ 13052 16815
= 16830 16831
+ 12948 5
+ 16833 1
= 16834 13559
all 16835
spec 23 12920 2542
spec 16836 13018 16837
spec 16832 13044 16838
subst 13500 13622 13508 16829 16839
subst 13500 13508 13414 13620 16840
refl 13496
law 16842
subst 13499 13495 13414 16841 16843
+ 13081 1
+ 13051 16830
= 16845 16846
+ 13450 5
+ 16848 1
= 16849 13451
all 16850
spec 23 12916 2542
spec 16851 13019 16852
spec 16847 13044 16853
subst 13409 13496 13415 16844 16854
subst 13409 13415 13321 13494 16855
refl 13405
law 16857
subst 13408 13404 13321 16856 16858
+ 13082 1
+ 13050 16845
= 16860 16861
+ 13359 5
+ 16863 1
= 16864 13360
all 16865
spec 23 12914 2542
spec 16866 13020 16867
spec 16862 13044 16868
subst 13316 13405 13322 16859 16869
subst 13316 13322 13262 13403 16870
refl 13312
law 16872
subst 13315 13311 13262 16871 16873
+ 13083 1
+ 13049 16860
= 16875 16876
+ 13284 5
+ 16878 1
= 16879 13285
all 16880
spec 23 12908 2542
spec 16881 13021 16882
spec 16877 13044 16883
subst 13259 13312 13263 16874 16884
subst 13259 13263 13205 13310 16885
refl 13255
law 16887
subst 13258 13254 13205 16886 16888
+ 13084 1
+ 13048 16875
= 16890 16891
+ 12942 5
+ 16893 1
= 16894 13228
all 16895
spec 23 12906 2542
spec 16896 13022 16897
spec 16892 13044 16898
subst 13202 13255 13206 16889 16899
subst 13202 13206 13126 13253 16900
refl 13198
law 16902
subst 13201 13197 13126 16901 16903
+ 13085 1
+ 13047 16890
= 16905 16906
+ 13179 5
+ 16908 1
= 16909 13180
all 16910
spec 23 12902 2542
spec 16911 13023 16912
spec 16907 13044 16913
subst 13124 13198 13127 16904 16914
subst 13124 13127 12988 13196 16915
refl 13119
law 16917
subst 13123 13118 12988 16916 16918
+ 13086 1
+ 12924 16905
= 16920 16921
+ 12936 5
+ 16923 1
+ 12936 8
= 16924 16925
all 16926
spec 23 12896 2542
spec 16927 13024 16928
spec 16922 13044 16929
subst 13117 13119 12989 16919 16930
+ 13025 2399
+ 13086 13003
= 16933 16920
= 13003 1
+ 12940 13026
+ 12938 16936
+ 12925 16937
+ 12922 16938
+ 12910 16939
+ 12900 16940
+ 12944 12945
+ 12934 16942
+ 12931 16943
+ 12929 16944
+ 12928 16945
+ 12924 16946
+ 12919 16947
+ 12918 16948
+ 12912 16949
+ 12904 16950
+ 12898 16951
+ 16941 16952
+ 13092 13097
+ 13091 16954
+ 12938 16955
+ 13089 16956
+ 13087 16957
+ 12926 16958
+ 13093 13094
+ 12947 16960
+ 12946 16961
+ 13090 16962
+ 12940 16963
+ 12936 16964
+ 12934 16965
+ 13088 16966
+ 12930 16967
+ 12928 16968
+ 12925 16969
+ 16959 16970
= 16971 1
+ 12898 13042
+ 12900 16973
+ 12926 13171
+ 12925 13173
= 16975 16976
+ 13056 8
+ 5 13973
= 16978 16979
all 16980
spec 34 12900 2542
spec 16981 12898 16982
spec 16977 13042 16983
+ 16940 16952
+ 12900 16985
+ 16958 16970
+ 12926 16987
= 16988 13173
= 16987 1
+ 12904 13040
+ 12898 16991
+ 12910 16992
+ 12928 13111
+ 12925 16994
+ 13087 16995
= 16996 1
+ 12910 16991
+ 12898 16998
+ 13087 16994
+ 12925 17000
= 17001 13171
+ 13087 13223
+ 12928 13352
= 17003 17004
* 17 13976
+ 17006 8
+ 17006 1
+ 5 17008
= 17007 17009
all 17010
spec 34 12910 2542
spec 17011 12904 17012
spec 17005 13040 17013
refl 16999
law 17015
subst 17002 16998 13042 17014 17016
+ 13087 13171
+ 12925 13352
= 17018 17019
spec 17011 12898 17012
spec 17020 16991 17021
subst 16997 16999 16973 17017 17022
+ 16939 16952
+ 12910 17024
+ 16957 16970
+ 13087 17026
= 17027 13352
= 17026 1
+ 12919 13036
+ 12918 17030
+ 12912 17031
+ 12904 17032
+ 12898 17033
+ 12922 17034
+ 12934 13107
+ 13088 17036
+ 12930 17037
+ 12928 17038
+ 12925 17039
+ 13089 17040
= 17041 1
+ 12922 17033
+ 12898 17043
+ 13089 17039
+ 12925 17045
= 17046 13171
= 17045 1
+ 12922 17032
+ 12904 17049
+ 13089 17038
+ 12928 17051
= 17052 13223
= 17051 1
+ 12922 17031
+ 12912 17055
+ 13089 17037
+ 12930 17057
= 17058 13354
= 17057 1
+ 12922 17030
+ 12918 17061
+ 13089 17036
+ 13088 17063
= 17064 13552
+ 13089 13554
+ 12934 13812
= 17066 17067
* 94 13178
+ 17069 8
+ 17069 1
+ 5 17071
= 17070 17072
all 17073
spec 34 12922 2542
spec 17074 12919 17075
spec 17068 13036 17076
refl 17062
law 17078
subst 17065 17061 13038 17077 17079
+ 13089 13552
+ 13088 13812
= 17081 17082
spec 17074 12918 17075
spec 17083 17030 17084
subst 17060 17062 13039 17080 17085
refl 17056
law 17087
subst 17059 17055 13039 17086 17088
+ 13089 13354
+ 12930 13812
= 17090 17091
spec 17074 12912 17075
spec 17092 17031 17093
subst 17054 17056 13040 17089 17094
refl 17050
law 17096
subst 17053 17049 13040 17095 17097
+ 13089 13223
+ 12928 13812
= 17099 17100
spec 17074 12904 17075
spec 17101 17032 17102
subst 17048 17050 16991 17098 17103
refl 17044
law 17105
subst 17047 17043 16991 17104 17106
+ 13089 13171
+ 12925 13812
= 17108 17109
spec 17074 12898 17075
spec 17110 17033 17111
subst 17042 17044 16992 17107 17112
+ 16938 16952
+ 12922 17114
+ 16956 16970
+ 13089 17116
= 17117 13812
= 17116 1
+ 12924 13034
+ 12919 17120
+ 12918 17121
+ 12912 17122
+ 12904 17123
+ 12898 17124
+ 12925 17125
+ 12936 13105
+ 12934 17127
+ 13088 17128
+ 12930 17129
+ 12928 17130
+ 12925 17131
+ 12938 17132
= 17133 1
+ 12925 17124
+ 12898 17135
+ 12938 17131
+ 12925 17137
= 17138 13171
= 17137 1
+ 12925 17123
+ 12904 17141
+ 12938 17130
+ 12928 17143
= 17144 13223
= 17143 1
+ 12925 17122
+ 12912 17147
+ 12938 17129
+ 12930 17149
= 17150 13354
= 17149 1
+ 12925 17121
+ 12918 17153
+ 12938 17128
+ 13088 17155
= 17156 13552
= 17155 1
+ 12925 17120
+ 12919 17159
+ 12938 17127
+ 12934 17161
= 17162 13554
+ 12938 13969
+ 12936 13971
= 17164 17165
+ 13091 8
+ 5 15283
= 17167 17168
all 17169
spec 34 12925 2542
spec 17170 12924 17171
spec 17166 13034 17172
refl 17160
law 17174
subst 17163 17159 13036 17173 17175
+ 12938 13554
+ 12934 13971
= 17177 17178
spec 17170 12919 17171
spec 17179 17120 17180
subst 17158 17160 17030 17176 17181
refl 17154
law 17183
subst 17157 17153 17030 17182 17184
+ 12938 13552
+ 13088 13971
= 17186 17187
spec 17170 12918 17171
spec 17188 17121 17189
subst 17152 17154 17031 17185 17190
refl 17148
law 17192
subst 17151 17147 17031 17191 17193
+ 12938 13354
+ 12930 13971
= 17195 17196
spec 17170 12912 17171
spec 17197 17122 17198
subst 17146 17148 17032 17194 17199
refl 17142
law 17201
subst 17145 17141 17032 17200 17202
+ 12938 13223
+ 12928 13971
= 17204 17205
spec 17170 12904 17171
spec 17206 17123 17207
subst 17140 17142 17033 17203 17208
refl 17136
law 17210
subst 17139 17135 17033 17209 17211
+ 12938 13171
+ 12925 13971
= 17213 17214
spec 17170 12898 17171
spec 17215 17124 17216
subst 17134 17136 17034 17212 17217
+ 16937 16952
+ 12925 17219
+ 16955 16970
+ 12938 17221
= 17222 13971
= 17221 1
+ 12934 13029
+ 12931 17225
+ 12929 17226
+ 12928 17227
+ 12924 17228
+ 12919 17229
+ 12918 17230
+ 12912 17231
+ 12904 17232
+ 12898 17233
+ 12938 17234
+ 12947 13100
+ 12946 17236
+ 13090 17237
+ 12940 17238
+ 12936 17239
+ 12934 17240
+ 13088 17241
+ 12930 17242
+ 12928 17243
+ 12925 17244
+ 13091 17245
= 17246 1
+ 12938 17233
+ 12898 17248
+ 13091 17244
+ 12925 17250
= 17251 13171
= 17250 1
+ 12938 17232
+ 12904 17254
+ 13091 17243
+ 12928 17256
= 17257 13223
= 17256 1
+ 12938 17231
+ 12912 17260
+ 13091 17242
+ 12930 17262
= 17263 13354
= 17262 1
+ 12938 17230
+ 12918 17266
+ 13091 17241
+ 13088 17268
= 17269 13552
= 17268 1
+ 12938 17229
+ 12919 17272
+ 13091 17240
+ 12934 17274
= 17275 13554
= 17274 1
+ 12938 17228
+ 12924 17278
+ 13091 17239
+ 12936 17280
= 17281 13969
= 17280 1
+ 12938 17227
+ 12928 17284
+ 13091 17238
+ 12940 17286
= 17287 14340
= 17286 1
+ 12938 17226
+ 12929 17290
+ 13091 17237
+ 13090 17292
= 17293 14342
= 17292 1
+ 12938 17225
+ 12931 17296
+ 13091 17236
+ 12946 17298
= 17299 14561
+ 13091 15024
+ 12947 15283
= 17301 17302
* 391 16186
+ 17304 8
+ 17304 1
+ 5 17306
= 17305 17307
all 17308
spec 34 12938 2542
spec 17309 12934 17310
spec 17303 13029 17311
refl 17297
law 17313
subst 17300 17296 13031 17312 17314
+ 13091 14561
+ 12946 15283
= 17316 17317
spec 17309 12931 17310
spec 17318 17225 17319
subst 17295 17297 13032 17315 17320
refl 17291
law 17322
subst 17294 17290 13032 17321 17323
+ 13091 14342
+ 13090 15283
= 17325 17326
spec 17309 12929 17310
spec 17327 17226 17328
subst 17289 17291 13033 17324 17329
refl 17285
law 17331
subst 17288 17284 13033 17330 17332
+ 13091 14340
+ 12940 15283
= 17334 17335
spec 17309 12928 17310
spec 17336 17227 17337
subst 17283 17285 13034 17333 17338
refl 17279
law 17340
subst 17282 17278 13034 17339 17341
+ 13091 13969
+ 12936 15283
= 17343 17344
spec 17309 12924 17310
spec 17345 17228 17346
subst 17277 17279 17120 17342 17347
refl 17273
law 17349
subst 17276 17272 17120 17348 17350
+ 13091 13554
+ 12934 15283
= 17352 17353
spec 17309 12919 17310
spec 17354 17229 17355
subst 17271 17273 17121 17351 17356
refl 17267
law 17358
subst 17270 17266 17121 17357 17359
+ 13091 13552
+ 13088 15283
= 17361 17362
spec 17309 12918 17310
spec 17363 17230 17364
subst 17265 17267 17122 17360 17365
refl 17261
law 17367
subst 17264 17260 17122 17366 17368
+ 13091 13354
+ 12930 15283
= 17370 17371
spec 17309 12912 17310
spec 17372 17231 17373
subst 17259 17261 17123 17369 17374
refl 17255
law 17376
subst 17258 17254 17123 17375 17377
+ 13091 13223
+ 12928 15283
= 17379 17380
spec 17309 12904 17310
spec 17381 17232 17382
subst 17253 17255 17124 17378 17383
refl 17249
law 17385
subst 17252 17248 17124 17384 17386
+ 13091 13171
+ 12925 15283
= 17388 17389
spec 17309 12898 17310
spec 17390 17233 17391
subst 17247 17249 17125 17387 17392
+ 16936 16952
+ 12938 17394
+ 16954 16970
+ 13091 17396
= 17397 15283
= 17396 1
+ 12934 13028
+ 12931 17400
+ 12929 17401
+ 12928 17402
+ 12924 17403
+ 12919 17404
+ 12918 17405
+ 12912 17406
+ 12904 17407
+ 12898 17408
+ 12940 17409
+ 12947 13099
+ 12946 17411
+ 13090 17412
+ 12940 17413
+ 12936 17414
+ 12934 17415
+ 13088 17416
+ 12930 17417
+ 12928 17418
+ 12925 17419
+ 13092 17420
= 17421 1
+ 12940 17408
+ 12898 17423
+ 13092 17419
+ 12925 17425
= 17426 13171
= 17425 1
+ 12940 17407
+ 12904 17429
+ 13092 17418
+ 12928 17431
= 17432 13223
= 17431 1
+ 12940 17406
+ 12912 17435
+ 13092 17417
+ 12930 17437
= 17438 13354
= 17437 1
+ 12940 17405
+ 12918 17441
+ 13092 17416
+ 13088 17443
= 17444 13552
= 17443 1
+ 12940 17404
+ 12919 17447
+ 13092 17415
+ 12934 17449
= 17450 13554
= 17449 1
+ 12940 17403
+ 12924 17453
+ 13092 17414
+ 12936 17455
= 17456 13969
= 17455 1
+ 12940 17402
+ 12928 17459
+ 13092 17413
+ 12940 17461
= 17462 14340
= 17461 1
+ 12940 17401
+ 12929 17465
+ 13092 17412
+ 13090 17467
= 17468 14342
= 17467 1
+ 12940 17400
+ 12931 17471
+ 13092 17411
+ 12946 17473
= 17474 14561
+ 13092 15024
+ 12947 15285
= 17476 17477
* 391 16475
+ 17479 8
+ 17479 1
+ 5 17481
= 17480 17482
all 17483
spec 34 12940 2542
spec 17484 12934 17485
spec 17478 13028 17486
refl 17472
law 17488
subst 17475 17471 17225 17487 17489
+ 13092 14561
+ 12946 15285
= 17491 17492
spec 17484 12931 17485
spec 17493 17400 17494
subst 17470 17472 17226 17490 17495
refl 17466
law 17497
subst 17469 17465 17226 17496 17498
+ 13092 14342
+ 13090 15285
= 17500 17501
spec 17484 12929 17485
spec 17502 17401 17503
subst 17464 17466 17227 17499 17504
refl 17460
law 17506
subst 17463 17459 17227 17505 17507
+ 13092 14340
+ 12940 15285
= 17509 17510
spec 17484 12928 17485
spec 17511 17402 17512
subst 17458 17460 17228 17508 17513
refl 17454
law 17515
subst 17457 17453 17228 17514 17516
+ 13092 13969
+ 12936 15285
= 17518 17519
spec 17484 12924 17485
spec 17520 17403 17521
subst 17452 17454 17229 17517 17522
refl 17448
law 17524
subst 17451 17447 17229 17523 17525
+ 13092 13554
+ 12934 15285
= 17527 17528
spec 17484 12919 17485
spec 17529 17404 17530
subst 17446 17448 17230 17526 17531
refl 17442
law 17533
subst 17445 17441 17230 17532 17534
+ 13092 13552
+ 13088 15285
= 17536 17537
spec 17484 12918 17485
spec 17538 17405 17539
subst 17440 17442 17231 17535 17540
refl 17436
law 17542
subst 17439 17435 17231 17541 17543
+ 13092 13354
+ 12930 15285
= 17545 17546
spec 17484 12912 17485
spec 17547 17406 17548
subst 17434 17436 17232 17544 17549
refl 17430
law 17551
subst 17433 17429 17232 17550 17552
+ 13092 13223
+ 12928 15285
= 17554 17555
spec 17484 12904 17485
spec 17556 17407 17557
subst 17428 17430 17233 17553 17558
refl 17424
law 17560
subst 17427 17423 17233 17559 17561
+ 13092 13171
+ 12925 15285
= 17563 17564
spec 17484 12898 17485
spec 17565 17408 17566
subst 17422 17424 17234 17562 17567
+ 13026 16952
+ 12940 17569
+ 13097 16970
+ 13092 17571
= 17572 15285
= 17571 1
+ 12945 12950
+ 12944 17575
+ 12934 17576
+ 12931 17577
+ 12929 17578
+ 12928 17579
+ 12924 17580
+ 12919 17581
+ 12918 17582
+ 12912 17583
+ 12904 17584
+ 12898 17585
+ 12947 17586
+ 13094 13096
+ 13093 17588
+ 12947 17589
+ 12946 17590
+ 13090 17591
+ 12940 17592
+ 12936 17593
+ 12934 17594
+ 13088 17595
+ 12930 17596
+ 12928 17597
+ 12925 17598
+ 13095 17599
= 17600 1
+ 12947 17585
+ 12898 17602
+ 13095 17598
+ 12925 17604
= 17605 13171
= 17604 1
+ 12947 17584
+ 12904 17608
+ 13095 17597
+ 12928 17610
= 17611 13223
= 17610 1
+ 12947 17583
+ 12912 17614
+ 13095 17596
+ 12930 17616
= 17617 13354
= 17616 1
+ 12947 17582
+ 12918 17620
+ 13095 17595
+ 13088 17622
= 17623 13552
= 17622 1
+ 12947 17581
+ 12919 17626
+ 13095 17594
+ 12934 17628
= 17629 13554
= 17628 1
+ 12947 17580
+ 12924 17632
+ 13095 17593
+ 12936 17634
= 17635 13969
= 17634 1
+ 12947 17579
+ 12928 17638
+ 13095 17592
+ 12940 17640
= 17641 14340
= 17640 1
+ 12947 17578
+ 12929 17644
+ 13095 17591
+ 13090 17646
= 17647 14342
= 17646 1
+ 12947 17577
+ 12931 17650
+ 13095 17590
+ 12946 17652
= 17653 14561
= 17652 1
+ 12947 17576
+ 12934 17656
+ 13095 17589
+ 12947 17658
= 17659 15024
= 17658 1
+ 12947 17575
+ 12944 17662
+ 13095 17588
+ 13093 17664
= 17665 15858
+ 13095 15860
+ 13094 16181
= 17667 17668
* 387 13061
+ 17670 8
+ 17670 1
+ 5 17672
= 17671 17673
all 17674
spec 34 12947 2542
spec 17675 12945 17676
spec 17669 12950 17677
refl 17663
law 17679
subst 17666 17662 13027 17678 17680
+ 13095 15858
+ 13093 16181
= 17682 17683
spec 17675 12944 17676
spec 17684 17575 17685
subst 17661 17663 13028 17681 17686
refl 17657
law 17688
subst 17660 17656 13028 17687 17689
+ 13095 15024
+ 12947 16181
= 17691 17692
spec 17675 12934 17676
spec 17693 17576 17694
subst 17655 17657 17400 17690 17695
refl 17651
law 17697
subst 17654 17650 17400 17696 17698
+ 13095 14561
+ 12946 16181
= 17700 17701
spec 17675 12931 17676
spec 17702 17577 17703
subst 17649 17651 17401 17699 17704
refl 17645
law 17706
subst 17648 17644 17401 17705 17707
+ 13095 14342
+ 13090 16181
= 17709 17710
spec 17675 12929 17676
spec 17711 17578 17712
subst 17643 17645 17402 17708 17713
refl 17639
law 17715
subst 17642 17638 17402 17714 17716
+ 13095 14340
+ 12940 16181
= 17718 17719
spec 17675 12928 17676
spec 17720 17579 17721
subst 17637 17639 17403 17717 17722
refl 17633
law 17724
subst 17636 17632 17403 17723 17725
+ 13095 13969
+ 12936 16181
= 17727 17728
spec 17675 12924 17676
spec 17729 17580 17730
subst 17631 17633 17404 17726 17731
refl 17627
law 17733
subst 17630 17626 17404 17732 17734
+ 13095 13554
+ 12934 16181
= 17736 17737
spec 17675 12919 17676
spec 17738 17581 17739
subst 17625 17627 17405 17735 17740
refl 17621
law 17742
subst 17624 17620 17405 17741 17743
+ 13095 13552
+ 13088 16181
= 17745 17746
spec 17675 12918 17676
spec 17747 17582 17748
subst 17619 17621 17406 17744 17749
refl 17615
law 17751
subst 17618 17614 17406 17750 17752
+ 13095 13354
+ 12930 16181
= 17754 17755
spec 17675 12912 17676
spec 17756 17583 17757
subst 17613 17615 17407 17753 17758
refl 17609
law 17760
subst 17612 17608 17407 17759 17761
+ 13095 13223
+ 12928 16181
= 17763 17764
spec 17675 12904 17676
spec 17765 17584 17766
subst 17607 17609 17408 17762 17767
refl 17603
law 17769
subst 17606 17602 17408 17768 17770
+ 13095 13171
+ 12925 16181
= 17772 17773
spec 17675 12898 17676
spec 17774 17585 17775
subst 17601 17603 17409 17771 17776
+ 12950 16952
+ 12947 17778
+ 13096 16970
+ 13095 17780
= 17781 16181
= 17780 1
+ 12950 16951
+ 12898 17784
+ 13096 16969
+ 12925 17786
= 17787 13171
= 17786 1
+ 12950 16950
+ 12904 17790
+ 13096 16968
+ 12928 17792
= 17793 13223
= 17792 1
+ 12950 16949
+ 12912 17796
+ 13096 16967
+ 12930 17798
= 17799 13354
= 17798 1
+ 12950 16948
+ 12918 17802
+ 13096 16966
+ 13088 17804
= 17805 13552
= 17804 1
+ 12950 16947
+ 12919 17808
+ 13096 16965
+ 12934 17810
= 17811 13554
= 17810 1
+ 12950 16946
+ 12924 17814
+ 13096 16964
+ 12936 17816
= 17817 13969
= 17816 1
+ 12950 16945
+ 12928 17820
+ 13096 16963
+ 12940 17822
= 17823 14340
= 17822 1
+ 12950 16944
+ 12929 17826
+ 13096 16962
+ 13090 17828
= 17829 14342
= 17828 1
+ 12950 16943
+ 12931 17832
+ 13096 16961
+ 12946 17834
= 17835 14561
= 17834 1
+ 12950 16942
+ 12934 17838
+ 13096 16960
+ 12947 17840
= 17841 15024
= 17840 1
+ 12950 12945
+ 12944 17844
+ 13096 13094
+ 13093 17846
= 17847 15858
+ 1 13096
= 15030 17849
spec 15 12950 2542
spec 17850 12945 17851
refl 17845
law 17853
subst 17848 17844 17575 17852 17854
+ 13096 15858
+ 13093 15030
= 17856 17857
* 387 15290
+ 17859 8
+ 17859 1
+ 5 17861
= 17860 17862
all 17863
spec 34 12950 2542
spec 17864 12944 17865
spec 17858 12945 17866
subst 17843 17845 17576 17855 17867
refl 17839
law 17869
subst 17842 17838 17576 17868 17870
+ 13096 15024
+ 12947 15030
= 17872 17873
spec 17864 12934 17865
spec 17874 16942 17875
subst 17837 17839 17577 17871 17876
refl 17833
law 17878
subst 17836 17832 17577 17877 17879
+ 13096 14561
+ 12946 15030
= 17881 17882
spec 17864 12931 17865
spec 17883 16943 17884
subst 17831 17833 17578 17880 17885
refl 17827
law 17887
subst 17830 17826 17578 17886 17888
+ 13096 14342
+ 13090 15030
= 17890 17891
spec 17864 12929 17865
spec 17892 16944 17893
subst 17825 17827 17579 17889 17894
refl 17821
law 17896
subst 17824 17820 17579 17895 17897
+ 13096 14340
+ 12940 15030
= 17899 17900
spec 17864 12928 17865
spec 17901 16945 17902
subst 17819 17821 17580 17898 17903
refl 17815
law 17905
subst 17818 17814 17580 17904 17906
+ 13096 13969
+ 12936 15030
= 17908 17909
spec 17864 12924 17865
spec 17910 16946 17911
subst 17813 17815 17581 17907 17912
refl 17809
law 17914
subst 17812 17808 17581 17913 17915
+ 13096 13554
+ 12934 15030
= 17917 17918
spec 17864 12919 17865
spec 17919 16947 17920
subst 17807 17809 17582 17916 17921
refl 17803
law 17923
subst 17806 17802 17582 17922 17924
+ 13096 13552
+ 13088 15030
= 17926 17927
spec 17864 12918 17865
spec 17928 16948 17929
subst 17801 17803 17583 17925 17930
refl 17797
law 17932
subst 17800 17796 17583 17931 17933
+ 13096 13354
+ 12930 15030
= 17935 17936
spec 17864 12912 17865
spec 17937 16949 17938
subst 17795 17797 17584 17934 17939
refl 17791
law 17941
subst 17794 17790 17584 17940 17942
+ 13096 13223
+ 12928 15030
= 17944 17945
spec 17864 12904 17865
spec 17946 16950 17947
subst 17789 17791 17585 17943 17948
refl 17785
law 17950
subst 17788 17784 17585 17949 17951
+ 13096 13171
+ 12925 15030
= 17953 17954
spec 17864 12898 17865
spec 17955 16951 17956
subst 17783 17785 17586 17952 17957
refl 17779
law 17959
subst 17782 17778 17586 17958 17960
+ 13097 1
+ 13095 15030
= 17962 17963
+ 17670 5
+ 17965 1
= 17966 17671
all 17967
spec 23 12947 2542
spec 17968 12950 17969
spec 17964 16952 17970
subst 17574 17779 17587 17961 17971
subst 17574 17587 17409 17777 17972
refl 17570
law 17974
subst 17573 17569 17409 17973 17975
+ 16954 1
+ 13092 17962
= 17977 17978
+ 17479 5
+ 17980 1
= 17981 17480
all 17982
spec 23 12940 2542
spec 17983 13026 17984
spec 17979 16952 17985
subst 17399 17570 17410 17976 17986
subst 17399 17410 17234 17568 17987
refl 17395
law 17989
subst 17398 17394 17234 17988 17990
+ 16955 1
+ 13091 17977
= 17992 17993
+ 17304 5
+ 17995 1
= 17996 17305
all 17997
spec 23 12938 2542
spec 17998 16936 17999
spec 17994 16952 18000
subst 17224 17395 17235 17991 18001
subst 17224 17235 17125 17393 18002
refl 17220
law 18004
subst 17223 17219 17125 18003 18005
+ 16956 1
+ 12938 17992
= 18007 18008
+ 13091 5
+ 18010 1
= 18011 17167
all 18012
spec 23 12925 2542
spec 18013 16937 18014
spec 18009 16952 18015
subst 17119 17220 17126 18006 18016
subst 17119 17126 17034 17218 18017
refl 17115
law 18019
subst 17118 17114 17034 18018 18020
+ 16957 1
+ 13089 18007
= 18022 18023
+ 17069 5
+ 18025 1
= 18026 17070
all 18027
spec 23 12922 2542
spec 18028 16938 18029
spec 18024 16952 18030
subst 17029 17115 17035 18021 18031
subst 17029 17035 16992 17113 18032
refl 17025
law 18034
subst 17028 17024 16992 18033 18035
+ 16958 1
+ 13087 18022
= 18037 18038
+ 17006 5
+ 18040 1
= 18041 17007
all 18042
spec 23 12910 2542
spec 18043 16939 18044
spec 18039 16952 18045
subst 16990 17025 16993 18036 18046
subst 16990 16993 16973 17023 18047
refl 16986
law 18049
subst 16989 16985 16973 18048 18050
+ 16959 1
+ 12926 18037
= 18052 18053
+ 13056 5
+ 18055 1
= 18056 16978
all 18057
spec 23 12900 2542
spec 18058 16940 18059
spec 18054 16952 18060
subst 16972 16986 16974 18051 18061
subst 16972 16974 13044 16984 18062
+ 16941 2398
+ 16959 13002
= 18065 18052
= 13002 1
+ 12931 12945
+ 12929 18068
+ 12919 18069
+ 12912 18070
+ 12904 18071
+ 12934 12944
+ 12928 18073
+ 12924 18074
+ 12918 18075
+ 12898 18076
+ 18072 18077
+ 12946 13094
+ 13090 18079
+ 12934 18080
+ 12930 18081
+ 12928 18082
+ 12947 13093
+ 12940 18084
+ 12936 18085
+ 13088 18086
+ 12925 18087
+ 18083 18088
= 18089 1
+ 12898 16950
+ 12904 18091
+ 12928 13171
+ 12925 13223
= 18093 18094
+ 12940 8
+ 5 14340
= 18096 18097
all 18098
spec 34 12904 2542
spec 18099 12898 18100
spec 18095 16950 18101
+ 18071 18077
+ 12904 18103
+ 18082 18088
+ 12928 18105
= 18106 13223
= 18105 1
+ 12898 16949
+ 12912 18109
+ 12930 13171
+ 12925 13354
= 18111 18112
+ 13058 8
+ 5 14344
= 18114 18115
all 18116
spec 34 12912 2542
spec 18117 12898 18118
spec 18113 16949 18119
+ 18070 18077
+ 12912 18121
+ 18081 18088
+ 12930 18123
= 18124 13354
= 18123 1
+ 12918 16947
+ 12898 18127
+ 12919 18128
+ 13088 16965
+ 12925 18130
+ 12934 18131
= 18132 1
+ 12919 18127
+ 12898 18134
+ 12934 18130
+ 12925 18136
= 18137 13171
+ 12934 13552
+ 13088 13554
= 18139 18140
+ 12947 8
+ 5 15024
= 18142 18143
all 18144
spec 34 12919 2542
spec 18145 12918 18146
spec 18141 16947 18147
refl 18135
law 18149
subst 18138 18134 16949 18148 18150
+ 12934 13171
+ 12925 13554
= 18152 18153
spec 18145 12898 18146
spec 18154 18127 18155
subst 18133 18135 18109 18151 18156
+ 18069 18077
+ 12919 18158
+ 18080 18088
+ 12934 18160
= 18161 13554
= 18160 1
+ 12928 16944
+ 12924 18164
+ 12918 18165
+ 12898 18166
+ 12929 18167
+ 12940 16962
+ 12936 18169
+ 13088 18170
+ 12925 18171
+ 13090 18172
= 18173 1
+ 12929 18166
+ 12898 18175
+ 13090 18171
+ 12925 18177
= 18178 13171
= 18177 1
+ 12929 18165
+ 12918 18181
+ 13090 18170
+ 13088 18183
= 18184 13552
= 18183 1
+ 12929 18164
+ 12924 18187
+ 13090 18169
+ 12936 18189
= 18190 13969
+ 13090 14340
+ 12940 14342
= 18192 18193
* 94 830
+ 18195 8
+ 18195 1
+ 5 18197
= 18196 18198
all 18199
spec 34 12929 2542
spec 18200 12928 18201
spec 18194 16944 18202
refl 18188
law 18204
subst 18191 18187 16946 18203 18205
+ 13090 13969
+ 12936 14342
= 18207 18208
spec 18200 12924 18201
spec 18209 18164 18210
subst 18186 18188 16947 18206 18211
refl 18182
law 18213
subst 18185 18181 16947 18212 18214
+ 13090 13552
+ 13088 14342
= 18216 18217
spec 18200 12918 18201
spec 18218 18165 18219
subst 18180 18182 18127 18215 18220
refl 18176
law 18222
subst 18179 18175 18127 18221 18223
+ 13090 13171
+ 12925 14342
= 18225 18226
spec 18200 12898 18201
spec 18227 18166 18228
subst 18174 18176 18128 18224 18229
+ 18068 18077
+ 12929 18231
+ 18079 18088
+ 13090 18233
= 18234 14342
= 18233 1
+ 12928 16943
+ 12924 18237
+ 12918 18238
+ 12898 18239
+ 12931 18240
+ 12940 16961
+ 12936 18242
+ 13088 18243
+ 12925 18244
+ 12946 18245
= 18246 1
+ 12931 18239
+ 12898 18248
+ 12946 18244
+ 12925 18250
= 18251 13171
= 18250 1
+ 12931 18238
+ 12918 18254
+ 12946 18243
+ 13088 18256
= 18257 13552
= 18256 1
+ 12931 18237
+ 12924 18260
+ 12946 18242
+ 12936 18262
= 18263 13969
+ 12946 14340
+ 12940 14561
= 18265 18266
+ 13064 8
+ 5 15862
= 18268 18269
all 18270
spec 34 12931 2542
spec 18271 12928 18272
spec 18267 16943 18273
refl 18261
law 18275
subst 18264 18260 18164 18274 18276
+ 12946 13969
+ 12936 14561
= 18278 18279
spec 18271 12924 18272
spec 18280 18237 18281
subst 18259 18261 18165 18277 18282
refl 18255
law 18284
subst 18258 18254 18165 18283 18285
+ 12946 13552
+ 13088 14561
= 18287 18288
spec 18271 12918 18272
spec 18289 18238 18290
subst 18253 18255 18166 18286 18291
refl 18249
law 18293
subst 18252 18248 18166 18292 18294
+ 12946 13171
+ 12925 14561
= 18296 18297
spec 18271 12898 18272
spec 18298 18239 18299
subst 18247 18249 18167 18295 18300
+ 12945 18077
+ 12931 18302
+ 13094 18088
+ 12946 18304
= 18305 14561
= 18304 1
+ 12945 18076
+ 12898 18308
+ 13094 18087
+ 12925 18310
= 18311 13171
= 18310 1
+ 12945 18075
+ 12918 18314
+ 13094 18086
+ 13088 18316
= 18317 13552
= 18316 1
+ 12945 18074
+ 12924 18320
+ 13094 18085
+ 12936 18322
= 18323 13969
= 18322 1
+ 12945 18073
+ 12928 18326
+ 13094 18084
+ 12940 18328
= 18329 14340
= 18328 1
+ 12945 12944
+ 12934 18332
+ 13094 13093
+ 12947 18334
= 18335 15024
+ 1 13094
= 15860 18337
spec 15 12945 2542
spec 18338 12944 18339
refl 18333
law 18341
subst 18336 18332 16942 18340 18342
+ 13094 15024
+ 12947 15860
= 18344 18345
* 387 12939
+ 18347 8
+ 18347 1
+ 5 18349
= 18348 18350
all 18351
spec 34 12945 2542
spec 18352 12934 18353
spec 18346 12944 18354
subst 18331 18333 16943 18343 18355
refl 18327
law 18357
subst 18330 18326 16943 18356 18358
+ 13094 14340
+ 12940 15860
= 18360 18361
spec 18352 12928 18353
spec 18362 18073 18363
subst 18325 18327 18237 18359 18364
refl 18321
law 18366
subst 18324 18320 18237 18365 18367
+ 13094 13969
+ 12936 15860
= 18369 18370
spec 18352 12924 18353
spec 18371 18074 18372
subst 18319 18321 18238 18368 18373
refl 18315
law 18375
subst 18318 18314 18238 18374 18376
+ 13094 13552
+ 13088 15860
= 18378 18379
spec 18352 12918 18353
spec 18380 18075 18381
subst 18313 18315 18239 18377 18382
refl 18309
law 18384
subst 18312 18308 18239 18383 18385
+ 13094 13171
+ 12925 15860
= 18387 18388
spec 18352 12898 18353
spec 18389 18076 18390
subst 18307 18309 18240 18386 18391
refl 18303
law 18393
subst 18306 18302 18240 18392 18394
+ 18079 1
+ 12946 15860
= 18396 18397
+ 13064 5
+ 18399 1
= 18400 18268
all 18401
spec 23 12931 2542
spec 18402 12945 18403
spec 18398 18077 18404
subst 18236 18303 18241 18395 18405
subst 18236 18241 18167 18301 18406
refl 18232
law 18408
subst 18235 18231 18167 18407 18409
+ 18080 1
+ 13090 18396
= 18411 18412
+ 18195 5
+ 18414 1
= 18415 18196
all 18416
spec 23 12929 2542
spec 18417 18068 18418
spec 18413 18077 18419
subst 18163 18232 18168 18410 18420
subst 18163 18168 18128 18230 18421
refl 18159
law 18423
subst 18162 18158 18128 18422 18424
+ 18081 1
+ 12934 18411
= 18426 18427
+ 12947 5
+ 18429 1
= 18430 18142
all 18431
spec 23 12919 2542
spec 18432 18069 18433
spec 18428 18077 18434
subst 18126 18159 18129 18425 18435
subst 18126 18129 18109 18157 18436
refl 18122
law 18438
subst 18125 18121 18109 18437 18439
+ 18082 1
+ 12930 18426
= 18441 18442
+ 13058 5
+ 18444 1
= 18445 18114
all 18446
spec 23 12912 2542
spec 18447 18070 18448
spec 18443 18077 18449
subst 18108 18122 18110 18440 18450
subst 18108 18110 18091 18120 18451
refl 18104
law 18453
subst 18107 18103 18091 18452 18454
+ 18083 1
+ 12928 18441
= 18456 18457
+ 12940 5
+ 18459 1
= 18460 18096
all 18461
spec 23 12904 2542
spec 18462 18071 18463
spec 18458 18077 18464
subst 18090 18104 18092 18455 18465
subst 18090 18092 16952 18102 18466
+ 18072 2397
+ 18083 13001
= 18469 18456
= 13001 1
* 1 391
* 1 386
* 5 387
* 5 390
* 17 387
* 94 391
+ 18476 18477
+ 18475 18478
+ 18474 18479
+ 18473 18480
+ 18472 18481
* 371 18482
* 17 390
* 17 386
* 94 390
* 391 387
+ 18486 18487
+ 18485 18488
+ 18484 18489
+ 843 18490
+ 18474 18491
* 374 18492
= 18493 1
* 371 18472
* 371 18481
+ 18495 18496
* 374 18474
* 374 18491
+ 18498 18499
= 18500 1
+ 12898 18496
+ 12925 18499
= 18503 13171
= 18499 1
* 371 18473
* 371 18480
+ 18506 18507
* 374 843
* 374 18490
+ 18509 18510
= 18511 1
+ 12918 18507
+ 13088 18510
= 18514 13552
= 18510 1
* 371 18474
* 371 18479
+ 18517 18518
* 374 18484
* 374 18489
+ 18520 18521
= 18522 1
+ 12924 18518
+ 12936 18521
= 18525 13969
= 18521 1
* 371 18475
* 371 18478
+ 18528 18529
* 374 18485
* 374 18488
+ 18531 18532
= 18533 1
+ 12928 18529
+ 12940 18532
= 18536 14340
= 18532 1
* 371 18476
* 371 18477
+ 18539 18540
* 374 18486
* 374 18487
+ 18542 18543
= 18544 1
+ 12934 18540
+ 12947 18543
= 18547 15024
= 18543 1
* 94 406
* 391 426
= 18551 1963
= 1915 860
spec 63 371 2542
spec 18553 391 18554
refl 18550
law 18556
subst 18552 406 12897 18555 18557
* 856 391
* 12899 1
* 391 1915
= 18560 18561
* 1962 1
* 387 56
= 18563 18564
all 18565
spec 83 94 2542
spec 18566 371 18567
spec 18562 391 18568
* 461 391
* 410 387
* 1 387
= 18571 18572
spec 18553 94 18554
refl 18570
law 18575
subst 18573 461 856 18574 18576
= 1 18571
* 410 1
* 374 1963
= 18579 18580
* 1914 1
* 370 56
= 18582 18583
all 18584
spec 83 371 2542
spec 18585 94 18586
spec 18581 391 18587
subst 18578 18570 18540 18588 18576
subst 18549 18570 18559 18577 18589
subst 18549 18559 18550 18569 18590
subst 18549 18550 12944 18558 18591
refl 18546
law 18593
subst 18548 18540 12944 18592 18594
+ 1 18543
= 18544 18596
= 18542 1
* 17 422
* 94 403
= 18600 2098
spec 18553 387 18554
refl 18599
law 18603
subst 18601 422 12905 18602 18604
* 865 387
* 848 1
* 94 1915
= 18607 18608
* 1957 1
* 391 56
= 18610 18611
all 18612
spec 83 17 2542
spec 18613 371 18614
spec 18609 387 18615
* 476 387
* 1891 390
* 1 390
= 18618 18619
spec 18553 17 18554
refl 18617
law 18622
subst 18620 476 865 18621 18623
= 1 18618
* 1891 1
* 374 2098
= 18626 18627
spec 18585 17 18586
spec 18628 387 18629
subst 18625 18617 18539 18630 18623
subst 18598 18617 18606 18624 18631
subst 18598 18606 18599 18616 18632
subst 18598 18599 12934 18605 18633
refl 18541
law 18635
subst 18597 18539 12934 18634 18636
subst 18545 18546 18073 18595 18637
+ 18486 1
* 374 18639
+ 18542 1915
= 18640 18641
* 370 8
+ 1914 1909
= 18643 18644
all 18645
spec 71 371 2542
spec 18646 18476 18647
spec 18642 18477 18648
subst 18538 18541 18073 18638 18649
refl 18535
law 18651
subst 18537 18529 18073 18650 18652
+ 1 18532
= 18533 18654
= 18531 1
* 5 430
* 17 419
= 18658 67
spec 18553 390 18554
refl 18657
law 18661
subst 18659 430 12913 18660 18662
* 850 390
* 840 1
* 17 1915
= 18665 18666
* 2101 1
* 94 56
= 18668 18669
all 18670
spec 83 5 2542
spec 18671 371 18672
spec 18667 390 18673
* 1894 390
* 1900 386
= 18676 18473
spec 18553 5 18554
refl 18675
law 18679
subst 18677 1894 850 18678 18680
= 1 18676
* 1900 1
* 374 67
= 18683 18684
spec 18585 5 18586
spec 18685 390 18686
subst 18682 18675 18528 18687 18680
subst 18656 18675 18664 18681 18688
subst 18656 18664 18657 18674 18689
subst 18656 18657 12928 18663 18690
refl 18530
law 18692
subst 18655 18528 12928 18691 18693
subst 18534 18535 18074 18653 18694
+ 18485 1
* 374 18696
+ 18531 1915
= 18697 18698
spec 18646 18475 18647
spec 18699 18478 18700
subst 18527 18530 18074 18695 18701
refl 18524
law 18703
subst 18526 18518 18074 18702 18704
+ 1 18521
= 18522 18706
= 18520 1
* 5 422
* 17 403
= 18710 67
refl 18709
law 18712
subst 18711 422 12905 18602 18713
* 850 387
spec 18667 387 18673
* 1894 387
* 1900 390
= 18718 18619
refl 18717
law 18720
subst 18719 1894 850 18678 18721
= 1 18718
spec 18685 387 18686
subst 18723 18717 18517 18724 18721
subst 18708 18717 18715 18722 18725
subst 18708 18715 18709 18716 18726
subst 18708 18709 12924 18714 18727
refl 18519
law 18729
subst 18707 18517 12924 18728 18730
subst 18523 18524 18075 18705 18731
+ 18484 1
* 374 18733
+ 18520 1915
= 18734 18735
spec 18646 18474 18647
spec 18736 18479 18737
subst 18516 18519 18075 18732 18738
refl 18513
law 18740
subst 18515 18507 18075 18739 18741
+ 1 18510
= 18511 18743
= 18509 1
* 1 412
* 5 818
= 18747 56
spec 18553 386 18554
refl 18746
law 18750
subst 18748 412 12917 18749 18751
* 842 386
* 869 1
* 5 1915
= 18754 18755
spec 83 1 2542
spec 82 371 18757
spec 18756 386 18758
* 1903 386
* 1908 375
= 18761 851
spec 18553 1 18554
refl 18760
law 18764
subst 18762 1903 842 18763 18765
= 1 18761
* 1908 1
* 374 56
= 18768 18769
spec 18585 1 18586
spec 18770 386 18771
subst 18767 18760 18506 18772 18765
subst 18745 18760 18753 18766 18773
subst 18745 18753 18746 18759 18774
subst 18745 18746 12918 18752 18775
refl 18508
law 18777
subst 18744 18506 12918 18776 18778
subst 18512 18513 18076 18742 18779
+ 843 1
* 374 18781
+ 18509 1915
= 18782 18783
spec 18646 18473 18647
spec 18784 18480 18785
subst 18505 18508 18076 18780 18786
refl 18502
law 18788
subst 18504 18496 18076 18787 18789
+ 1 18499
= 18500 18791
= 18498 1
* 1 406
* 5 426
= 18795 56
refl 18794
law 18797
subst 18796 406 12897 18555 18798
* 842 391
spec 18756 391 18758
* 1903 391
* 1908 387
= 18803 18572
refl 18802
law 18805
subst 18804 1903 842 18763 18806
= 1 18803
spec 18770 391 18771
subst 18808 18802 18495 18809 18806
subst 18793 18802 18800 18807 18810
subst 18793 18800 18794 18801 18811
subst 18793 18794 12898 18799 18812
refl 18497
law 18814
subst 18792 18495 12898 18813 18815
subst 18501 18502 18077 18790 18816
+ 18474 1
* 374 18818
+ 18498 1915
= 18819 18820
spec 18646 18472 18647
spec 18821 18481 18822
subst 18494 18497 18077 18817 18823
= 13001 1915
= 12889 1
+ 18473 18479
+ 18472 18474
+ 18827 18828
+ 843 18489
+ 18474 18484
+ 18830 18831
= 18832 1
+ 18472 18480
+ 18473 18834
+ 843 18818
+ 18474 18781
= 18836 18837
+ 865 8
+ 865 1
+ 5 18840
= 18839 18841
all 18842
spec 34 18473 2542
spec 18843 18472 18844
spec 18838 18480 18845
+ 18479 18828
+ 18473 18847
+ 18489 18831
+ 843 18849
= 18850 18781
= 18849 1
+ 18474 18478
+ 18472 18853
+ 18475 18854
+ 18484 18488
+ 18474 18856
+ 18485 18857
= 18858 1
+ 18475 18853
+ 18472 18860
+ 18485 18856
+ 18474 18862
= 18863 18818
+ 18485 18733
+ 18484 18696
= 18865 18866
+ 866 8
+ 866 1
+ 5 18869
= 18868 18870
all 18871
spec 34 18475 2542
spec 18872 18474 18873
spec 18867 18478 18874
refl 18861
law 18876
subst 18864 18860 18480 18875 18877
+ 18485 18818
+ 18474 18696
= 18879 18880
spec 18872 18472 18873
spec 18881 18853 18882
subst 18859 18861 18834 18878 18883
+ 18478 18828
+ 18475 18885
+ 18488 18831
+ 18485 18887
= 18888 18696
= 18887 1
+ 18474 18477
+ 18472 18891
+ 18476 18892
+ 18484 18487
+ 18474 18894
+ 18486 18895
= 18896 1
+ 18476 18891
+ 18472 18898
+ 18486 18894
+ 18474 18900
= 18901 18818
+ 18486 18733
+ 18484 18639
= 18903 18904
* 391 386
+ 18906 8
+ 18906 1
+ 5 18908
= 18907 18909
all 18910
spec 34 18476 2542
spec 18911 18474 18912
spec 18905 18477 18913
refl 18899
law 18915
subst 18902 18898 18853 18914 18916
+ 18486 18818
+ 18474 18639
= 18918 18919
spec 18911 18472 18912
spec 18920 18891 18921
subst 18897 18899 18854 18917 18922
+ 18477 18828
+ 18476 18924
+ 18487 18831
+ 18486 18926
= 18927 18639
= 18926 1
+ 18477 18474
+ 18472 18930
+ 18487 18484
+ 18474 18932
= 18933 18818
+ 18487 1
+ 1 18487
= 18935 18936
spec 15 18477 2542
spec 18937 18474 18938
refl 18931
law 18940
subst 18934 18930 18891 18939 18941
+ 18487 18818
+ 18474 18935
= 18943 18944
* 387 390
+ 18946 8
+ 18946 1
+ 5 18948
= 18947 18949
all 18950
spec 34 18477 2542
spec 18951 18472 18952
spec 18945 18474 18953
subst 18929 18931 18892 18942 18954
refl 18925
law 18956
subst 18928 18924 18892 18955 18957
+ 18488 1
+ 18486 18935
= 18959 18960
+ 18906 5
+ 18962 1
= 18963 18907
all 18964
spec 23 18476 2542
spec 18965 18477 18966
spec 18961 18828 18967
subst 18890 18925 18893 18958 18968
subst 18890 18893 18854 18923 18969
refl 18886
law 18971
subst 18889 18885 18854 18970 18972
+ 18489 1
+ 18485 18959
= 18974 18975
+ 866 5
+ 18977 1
= 18978 18868
all 18979
spec 23 18475 2542
spec 18980 18478 18981
spec 18976 18828 18982
subst 18852 18886 18855 18973 18983
subst 18852 18855 18834 18884 18984
refl 18848
law 18986
subst 18851 18847 18834 18985 18987
+ 18830 1
+ 843 18974
= 18989 18990
+ 865 5
+ 18992 1
= 18993 18839
all 18994
spec 23 18473 2542
spec 18995 18479 18996
spec 18991 18828 18997
subst 18833 18848 18835 18988 18998
subst 18833 18835 18482 18846 18999
+ 18827 1964
+ 18830 12876
= 19002 18989
= 12876 1
+ 18474 18472
+ 1 18484
= 18733 19006
spec 15 18474 2542
spec 19007 18472 19008
+ 18474 1963
+ 18484 1962
= 19011 18733
= 1958 18572
spec 63 391 2542
spec 19013 1 19014
refl 19010
law 19016
subst 19012 1963 18472 19015 19017
+ 1 1962
= 12876 19019
= 1969 18619
spec 63 387 2542
spec 19021 5 19022
refl 1964
law 19024
subst 19020 1962 18474 19023 19025
subst 19004 19010 19005 19018 19026
subst 19004 19005 18828 19009 19027
refl 19001
law 19029
subst 19003 1964 18828 19028 19030
+ 1 12876
= 12889 19032
= 12888 1
+ 18473 18475
+ 19035 18478
+ 843 18485
+ 19037 1
+ 843 18696
= 19038 19039
spec 18995 18475 18996
spec 19040 18478 19041
+ 19035 1982
+ 19037 12887
= 19044 19038
= 12887 1
+ 18477 18476
spec 18937 18476 18938
+ 18477 1981
+ 18487 457
= 19050 18935
spec 19021 17 19022
refl 19049
law 19053
subst 19051 1981 18476 19052 19054
+ 1 457
= 12887 19056
spec 19013 94 19014
refl 1982
law 19059
subst 19057 1980 18477 19058 19060
subst 19046 19049 19047 19055 19061
subst 19046 19047 18478 19048 19062
refl 19043
law 19064
subst 19045 1982 18478 19063 19065
+ 1 12887
= 12888 19067
= 12885 1
+ 18475 18473
+ 1 18485
= 18696 19071
spec 15 18475 2542
spec 19072 18473 19073
+ 18475 1978
+ 18485 1902
= 19076 18696
= 1895 851
spec 63 386 2542
spec 19078 1 19079
refl 19075
law 19081
subst 19077 1978 18473 19080 19082
+ 1 1902
= 12885 19084
= 1978 18473
spec 63 390 2542
spec 19086 5 19087
refl 1979
law 19089
subst 19085 1977 18475 19088 19090
subst 19069 19075 19070 19083 19091
subst 19069 19070 19035 19074 19092
refl 1983
law 19094
subst 19068 1979 19035 19093 19095
subst 19034 19043 19036 19066 19096
subst 19034 19036 18827 19042 19097
refl 1984
law 19099
subst 19033 1983 18827 19098 19100
subst 18826 19001 18829 19031 19101
subst 18826 18829 18482 19000 19102
refl 2397
law 19104
subst 18825 1984 18482 19103 19105
subst 18471 18483 18077 18824 19106
refl 18468
law 19108
subst 18470 2397 18077 19107 19109
+ 1 13001
= 13002 19111
= 13000 1
* 5 391
* 5 386
* 17 391
* 94 387
+ 19116 19117
+ 19115 19118
+ 19114 19119
+ 18619 19120
+ 18572 19121
* 375 19122
* 391 390
+ 19117 19124
+ 857 19125
+ 18476 19126
+ 19115 19127
+ 18475 19128
* 371 19129
= 19130 1
* 375 18572
* 375 19121
+ 19132 19133
* 371 19128
+ 18528 19135
= 19136 1
+ 12904 19133
+ 12928 19135
= 19139 13223
= 19135 1
* 375 18619
* 375 19120
+ 19142 19143
* 371 19115
* 371 19127
+ 19145 19146
= 19147 1
+ 12912 19143
+ 12930 19146
= 19150 13354
= 19146 1
* 375 19114
* 375 19119
+ 19153 19154
* 371 19126
+ 18539 19156
= 19157 1
+ 12919 19154
+ 12934 19156
= 19160 13554
= 19156 1
* 375 19115
* 375 19118
+ 19163 19164
* 371 857
* 371 19125
+ 19166 19167
= 19168 1
+ 12929 19164
+ 13090 19167
= 19171 14342
= 19167 1
* 375 19116
* 375 19117
+ 19174 19175
* 371 19117
* 371 19124
+ 19177 19178
= 19179 1
+ 12931 19175
+ 12946 19178
= 19182 14561
= 19178 1
* 94 405
* 391 430
= 19186 1963
= 1903 842
spec 63 375 2542
spec 19188 387 19189
refl 19185
law 19191
subst 19187 405 12903 19190 19192
* 866 387
* 12897 1
* 391 1903
= 19195 19196
spec 18566 375 18567
spec 19197 387 19198
* 475 387
* 406 390
= 19201 18619
spec 19188 94 19189
refl 19200
law 19204
subst 19202 475 866 19203 19205
= 1 19201
* 406 1
* 371 1963
= 19208 19209
all 18770
spec 83 375 2542
spec 19211 94 19212
spec 19210 387 19213
subst 19207 19200 19175 19214 19205
subst 19184 19200 19194 19206 19215
subst 19184 19194 19185 19199 19216
subst 19184 19185 12945 19193 19217
refl 19181
law 19219
subst 19183 19175 12945 19218 19220
+ 1 19178
= 19179 19222
= 19177 1
* 17 423
* 94 422
= 19226 2098
spec 19188 391 19189
refl 19225
law 19229
subst 19227 423 12895 19228 19230
* 857 391
* 856 1
* 94 1903
= 19233 19234
spec 18613 375 18614
spec 19235 391 19236
* 462 391
* 461 387
= 19239 18572
spec 19188 17 19189
refl 19238
law 19242
subst 19240 462 857 19241 19243
= 1 19239
* 461 1
* 371 2098
= 19246 19247
spec 19211 17 19212
spec 19248 391 19249
subst 19245 19238 19174 19250 19243
subst 19224 19238 19232 19244 19251
subst 19224 19232 19225 19237 19252
subst 19224 19225 12931 19231 19253
refl 19176
law 19255
subst 19223 19174 12931 19254 19256
subst 19180 19181 18068 19221 19257
+ 19117 1
* 371 19259
+ 19177 1903
= 19260 19261
* 374 8
+ 1908 1915
= 19263 19264
all 19265
spec 71 375 2542
spec 19266 19116 19267
spec 19262 19117 19268
subst 19173 19176 18068 19258 19269
refl 19170
law 19271
subst 19172 19164 18068 19270 19272
+ 1 19167
= 19168 19274
= 19166 1
* 5 429
* 17 804
= 19278 67
spec 19188 386 19189
refl 19277
law 19281
subst 19279 429 12915 19280 19282
* 843 386
* 865 1
* 17 1903
= 19285 19286
spec 18671 375 18672
spec 19287 386 19288
* 1902 386
* 476 375
= 19291 851
spec 19188 5 19189
refl 19290
law 19294
subst 19292 1902 843 19293 19295
= 1 19291
* 476 1
* 371 67
= 19298 19299
spec 19211 5 19212
spec 19300 386 19301
subst 19297 19290 19163 19302 19295
subst 19276 19290 19284 19296 19303
subst 19276 19284 19277 19289 19304
subst 19276 19277 12929 19283 19305
refl 19165
law 19307
subst 19275 19163 12929 19306 19308
subst 19169 19170 18069 19273 19309
+ 857 1
* 371 19311
+ 19166 1903
= 19312 19313
spec 19266 19115 19267
spec 19314 19118 19315
subst 19162 19165 18069 19310 19316
refl 19159
law 19318
subst 19161 19154 18069 19317 19319
+ 1 19156
= 19157 19321
= 18539 1
* 5 423
= 18599 67
refl 19324
law 19326
subst 19325 423 12895 19228 19327
* 843 391
spec 19287 391 19288
* 1902 391
= 18617 18572
refl 19331
law 19333
subst 19332 1902 843 19293 19334
= 1 18617
spec 19300 391 19301
subst 19336 19331 19153 19337 19334
subst 19323 19331 19329 19335 19338
subst 19323 19329 19324 19330 19339
subst 19323 19324 12919 19328 19340
refl 19155
law 19342
subst 19322 19153 12919 19341 19343
subst 19158 19159 18070 19320 19344
+ 18476 1
* 371 19346
+ 18539 1903
= 19347 19348
spec 19266 19114 19267
spec 19349 19119 19350
subst 19152 19155 18070 19345 19351
refl 19149
law 19353
subst 19151 19143 18070 19352 19354
+ 1 19146
= 19147 19356
= 19145 1
* 1 413
* 5 412
= 19360 56
spec 19188 390 19189
refl 19359
law 19363
subst 19361 413 12911 19362 19364
* 851 390
* 850 1
* 5 1903
= 19367 19368
spec 82 375 18757
spec 19369 390 19370
* 1895 390
* 1894 386
= 19373 18473
spec 19188 1 19189
refl 19372
law 19376
subst 19374 1895 851 19375 19377
= 1 19373
* 1894 1
* 371 56
= 19380 19381
spec 19211 1 19212
spec 19382 390 19383
subst 19379 19372 19142 19384 19377
subst 19358 19372 19366 19378 19385
subst 19358 19366 19359 19371 19386
subst 19358 19359 12912 19365 19387
refl 19144
law 19389
subst 19357 19142 12912 19388 19390
subst 19148 19149 18071 19355 19391
+ 19115 1
* 371 19393
+ 19145 1903
= 19394 19395
spec 19266 18619 19267
spec 19396 19120 19397
subst 19141 19144 18071 19392 19398
refl 19138
law 19400
subst 19140 19133 18071 19399 19401
+ 1 19135
= 19136 19403
= 18528 1
* 1 405
= 18657 56
refl 19406
law 19408
subst 19407 405 12903 19190 19409
* 851 387
spec 19369 387 19370
* 1895 387
= 18675 18619
refl 19413
law 19415
subst 19414 1895 851 19375 19416
= 1 18675
spec 19382 387 19383
subst 19418 19413 19132 19419 19416
subst 19405 19413 19411 19417 19420
subst 19405 19411 19406 19412 19421
subst 19405 19406 12904 19410 19422
refl 19134
law 19424
subst 19404 19132 12904 19423 19425
subst 19137 19138 18072 19402 19426
+ 18475 1
* 371 19428
+ 18528 1903
= 19429 19430
spec 19266 18572 19267
spec 19431 19121 19432
subst 19131 19134 18072 19427 19433
= 13000 1903
= 12883 1
+ 18619 19119
+ 18572 19114
+ 19437 19438
+ 19115 19126
+ 18475 18476
+ 19440 19441
= 19442 1
+ 18572 19120
+ 18619 19444
+ 19115 19428
+ 18475 19393
= 19446 19447
+ 857 8
+ 5 19311
= 19449 19450
all 19451
spec 34 18619 2542
spec 19452 18572 19453
spec 19448 19120 19454
+ 19119 19438
+ 18619 19456
+ 19126 19441
+ 19115 19458
= 19459 19393
= 19458 1
+ 19114 19118
+ 18572 19462
+ 19115 19463
+ 18476 19125
+ 18475 19465
+ 857 19466
= 19467 1
+ 19115 19462
+ 18572 19469
+ 857 19465
+ 18475 19471
= 19472 19428
+ 857 19346
+ 18476 19311
= 19474 19475
+ 856 8
+ 856 1
+ 5 19478
= 19477 19479
all 19480
spec 34 19115 2542
spec 19481 19114 19482
spec 19476 19118 19483
refl 19470
law 19485
subst 19473 19469 19120 19484 19486
+ 857 19428
+ 18475 19311
= 19488 19489
spec 19481 18572 19482
spec 19490 19462 19491
subst 19468 19470 19444 19487 19492
+ 19118 19438
+ 19115 19494
+ 19125 19441
+ 857 19496
= 19497 19311
= 19496 1
+ 19114 19117
+ 18572 19500
+ 19116 19501
+ 18476 19124
+ 18475 19503
+ 19117 19504
= 19505 1
+ 19116 19500
+ 18572 19507
+ 19117 19503
+ 18475 19509
= 19510 19428
+ 19117 19346
+ 18476 19259
= 19512 19513
+ 19124 8
+ 19124 1
+ 5 19516
= 19515 19517
all 19518
spec 34 19116 2542
spec 19519 19114 19520
spec 19514 19117 19521
refl 19508
law 19523
subst 19511 19507 19462 19522 19524
+ 19117 19428
+ 18475 19259
= 19526 19527
spec 19519 18572 19520
spec 19528 19500 19529
subst 19506 19508 19463 19525 19530
+ 19117 19438
+ 19116 19532
+ 19124 19441
+ 19117 19534
= 19535 19259
= 19534 1
+ 19117 19114
+ 18572 19538
+ 19124 18476
+ 18475 19540
= 19541 19428
+ 1 19124
= 19516 19543
spec 15 19117 2542
spec 19544 19114 19545
refl 19539
law 19547
subst 19542 19538 19500 19546 19548
+ 19124 19428
+ 18475 19516
= 19550 19551
* 387 386
+ 19553 8
+ 19553 1
+ 5 19555
= 19554 19556
all 19557
spec 34 19117 2542
spec 19558 18572 19559
spec 19552 19114 19560
subst 19537 19539 19501 19549 19561
refl 19533
law 19563
subst 19536 19532 19501 19562 19564
+ 19125 1
+ 19117 19516
= 19566 19567
+ 19124 5
+ 19569 1
= 19570 19515
all 19571
spec 23 19116 2542
spec 19572 19117 19573
spec 19568 19438 19574
subst 19499 19533 19502 19565 19575
subst 19499 19502 19463 19531 19576
refl 19495
law 19578
subst 19498 19494 19463 19577 19579
+ 19126 1
+ 857 19566
= 19581 19582
+ 856 5
+ 19584 1
= 19585 19477
all 19586
spec 23 19115 2542
spec 19587 19118 19588
spec 19583 19438 19589
subst 19461 19495 19464 19580 19590
subst 19461 19464 19444 19493 19591
refl 19457
law 19593
subst 19460 19456 19444 19592 19594
+ 19440 1
+ 19115 19581
= 19596 19597
+ 857 5
+ 19599 1
= 19600 19449
all 19601
spec 23 18619 2542
spec 19602 19119 19603
spec 19598 19438 19604
subst 19443 19457 19445 19595 19605
subst 19443 19445 19122 19455 19606
+ 19437 1959
+ 19440 12872
= 19609 19596
= 12872 1
+ 19114 18572
+ 1 18476
= 19346 19613
spec 15 19114 2542
spec 19614 18572 19615
+ 19114 1958
+ 18476 1977
= 19618 19346
spec 19021 1 19022
refl 19617
law 19621
subst 19619 1958 18572 19620 19622
+ 1 1977
= 12872 19624
spec 19013 5 19014
refl 1959
law 19627
subst 19625 1957 19114 19626 19628
subst 19611 19617 19612 19623 19629
subst 19611 19612 19438 19616 19630
refl 19608
law 19632
subst 19610 1959 19438 19631 19633
+ 1 12872
= 12883 19635
= 12882 1
+ 18619 19115
+ 19638 19118
+ 19115 857
+ 19640 1
+ 19115 19311
= 19641 19642
spec 19602 19115 19603
spec 19643 19118 19644
+ 19638 1973
+ 19640 12881
= 19647 19641
= 12881 1
+ 19117 19116
spec 19544 19116 19545
+ 19117 1972
+ 19124 1971
= 19653 19516
spec 19013 17 19014
refl 19652
law 19656
subst 19654 1972 19116 19655 19657
+ 1 1971
= 12881 19659
spec 19021 94 19022
refl 1973
law 19662
subst 19660 1971 19117 19661 19663
subst 19649 19652 19650 19658 19664
subst 19649 19650 19118 19651 19665
refl 19646
law 19667
subst 19648 1973 19118 19666 19668
+ 1 12881
= 12882 19670
= 12880 1
+ 19115 18619
+ 1 857
= 19311 19674
spec 15 19115 2542
spec 19675 18619 19676
+ 19115 1969
+ 857 1968
= 19679 19311
spec 19086 1 19087
refl 19678
law 19682
subst 19680 1969 18619 19681 19683
+ 1 1968
= 12880 19685
spec 19078 5 19079
refl 1970
law 19688
subst 19686 1968 19115 19687 19689
subst 19672 19678 19673 19684 19690
subst 19672 19673 19638 19677 19691
refl 1974
law 19693
subst 19671 1970 19638 19692 19694
subst 19637 19646 19639 19669 19695
subst 19637 19639 19437 19645 19696
refl 1975
law 19698
subst 19636 1974 19437 19697 19699
subst 19436 19608 19439 19634 19700
subst 19436 19439 19122 19607 19701
refl 2396
law 19703
subst 19435 1975 19122 19702 19704
subst 19113 19123 18072 19434 19705
refl 2398
law 19707
subst 19112 2396 18072 19706 19708
subst 18067 18468 18078 19110 19709
subst 18067 18078 16952 18467 19710
refl 18064
law 19712
subst 18066 2398 16952 19711 19713
+ 1 13002
= 13003 19715
= 12999 1
+ 12938 12950
+ 12922 19718
+ 12910 19719
+ 12940 12947
+ 12925 19721
+ 12900 19722
+ 19720 19723
+ 13091 13096
+ 13089 19725
+ 13087 19726
+ 13092 13095
+ 12938 19728
+ 12926 19729
+ 19727 19730
= 19731 1
+ 12900 16939
+ 12910 19733
+ 13087 13173
+ 12926 13352
= 19735 19736
spec 17011 12900 17012
spec 19737 16939 19738
+ 19719 19723
+ 12910 19740
+ 19726 19730
+ 13087 19742
= 19743 13352
= 19742 1
+ 12900 16938
+ 12922 19746
+ 13089 13173
+ 12926 13812
= 19748 19749
spec 17074 12900 17075
spec 19750 16938 19751
+ 19718 19723
+ 12922 19753
+ 19725 19730
+ 13089 19755
= 19756 13812
= 19755 1
+ 12925 16936
+ 12900 19759
+ 12938 19760
+ 12938 16954
+ 12926 19762
+ 13091 19763
= 19764 1
+ 12938 19759
+ 12900 19766
+ 13091 19762
+ 12926 19768
= 19769 13173
+ 13091 13971
+ 12938 15283
= 19771 19772
spec 17309 12925 17310
spec 19773 16936 19774
refl 19767
law 19776
subst 19770 19766 16938 19775 19777
+ 13091 13173
+ 12926 15283
= 19779 19780
spec 17309 12900 17310
spec 19781 19759 19782
subst 19765 19767 19746 19778 19783
+ 12950 19723
+ 12938 19785
+ 13096 19730
+ 13091 19787
= 19788 15283
= 19787 1
+ 12950 19722
+ 12900 19791
+ 13096 19729
+ 12926 19793
= 19794 13173
= 19793 1
+ 12950 19721
+ 12925 19797
+ 13096 19728
+ 12938 19799
= 19800 13971
= 19799 1
+ 12950 12947
+ 12940 19803
+ 13096 13095
+ 13092 19805
= 19806 15285
spec 17850 12947 17851
refl 19804
law 19809
subst 19807 19803 13026 19808 19810
+ 13096 15285
+ 13092 15030
= 19812 19813
spec 17864 12940 17865
spec 19814 12947 19815
subst 19802 19804 16936 19811 19816
refl 19798
law 19818
subst 19801 19797 16936 19817 19819
+ 13096 13971
+ 12938 15030
= 19821 19822
spec 17864 12925 17865
spec 19823 19721 19824
subst 19796 19798 19759 19820 19825
refl 19792
law 19827
subst 19795 19791 19759 19826 19828
+ 13096 13173
+ 12926 15030
= 19830 19831
spec 17864 12900 17865
spec 19832 19722 19833
subst 19790 19792 19760 19829 19834
refl 19786
law 19836
subst 19789 19785 19760 19835 19837
+ 19725 1
+ 13091 15030
= 19839 19840
spec 17998 12950 17999
spec 19841 19723 19842
subst 19758 19786 19761 19838 19843
subst 19758 19761 19746 19784 19844
refl 19754
law 19846
subst 19757 19753 19746 19845 19847
+ 19726 1
+ 13089 19839
= 19849 19850
spec 18028 19718 18029
spec 19851 19723 19852
subst 19745 19754 19747 19848 19853
subst 19745 19747 19733 19752 19854
refl 19741
law 19856
subst 19744 19740 19733 19855 19857
+ 19727 1
+ 13087 19849
= 19859 19860
spec 18043 19719 18044
spec 19861 19723 19862
subst 19732 19741 19734 19858 19863
subst 19732 19734 16941 19739 19864
+ 19720 2394
+ 19727 12998
= 19867 19859
= 12998 1
+ 18485 18486
+ 18474 19870
+ 18472 19871
* 374 19872
+ 866 18906
+ 18484 19874
+ 18474 19875
* 370 19876
= 19877 1
* 374 18472
* 374 19871
+ 19879 19880
* 370 18474
* 370 19875
+ 19882 19883
= 19884 1
+ 12900 19880
+ 12926 19883
= 19887 13173
= 19883 1
* 374 19870
+ 18498 19890
* 370 18484
* 370 19874
+ 19892 19893
= 19894 1
+ 12925 19890
+ 12938 19893
= 19897 13971
= 19893 1
+ 18531 18542
* 370 866
* 370 18906
+ 19901 19902
= 19903 1
+ 12940 18542
+ 13092 19902
= 19906 15285
= 19902 1
* 391 402
= 19909 1963
= 1909 868
spec 63 374 2542
spec 19911 390 19912
refl 18600
law 19914
subst 19910 403 12935 19913 19915
* 848 390
* 12901 1
* 391 1909
= 19918 19919
spec 18566 374 18567
spec 19920 390 19921
* 427 386
= 19923 18473
spec 19911 94 19912
refl 18618
law 19926
subst 19924 1891 848 19925 19927
= 1 19923
* 427 1
* 370 1963
= 19930 19931
* 690 1
* 689 56
= 19933 19934
all 19935
spec 83 374 2542
spec 19936 94 19937
spec 19932 390 19938
subst 19929 18618 18542 19939 19927
subst 19908 18618 19917 19928 19940
subst 19908 19917 18600 19922 19941
subst 19908 18600 12947 19916 19942
refl 19905
law 19944
subst 19907 18542 12947 19943 19945
+ 1 19902
= 19903 19947
= 19901 1
* 94 827
= 19950 2098
spec 19911 386 19912
refl 18658
law 19953
subst 19951 419 12939 19952 19954
* 840 386
* 839 1
* 94 1909
= 19957 19958
spec 18613 374 18614
spec 19959 386 19960
* 1899 375
= 19962 851
spec 19911 17 19912
refl 18676
law 19965
subst 19963 1900 840 19964 19966
= 1 19962
* 1899 1
* 370 2098
= 19969 19970
spec 19936 17 19937
spec 19971 386 19972
subst 19968 18676 18531 19973 19966
subst 19949 18676 19956 19967 19974
subst 19949 19956 18658 19961 19975
subst 19949 18658 12940 19955 19976
refl 19900
law 19978
subst 19948 18531 12940 19977 19979
subst 19904 19905 19721 19946 19980
* 370 18869
+ 19901 1909
= 19982 19983
* 689 8
+ 690 700
= 19985 19986
all 19987
spec 71 374 2542
spec 19988 18485 19989
spec 19984 18486 19990
subst 19899 19900 19721 19981 19991
refl 19896
law 19993
subst 19898 19890 19721 19992 19994
+ 1 19893
= 19894 19996
= 19892 1
* 17 420
= 19999 67
spec 19911 387 19912
refl 18795
law 20002
subst 20000 426 12907 20001 20003
* 869 387
* 847 1
* 17 1909
= 20006 20007
spec 18671 374 18672
spec 20008 387 20009
* 1892 390
= 20011 18619
spec 19911 5 19912
refl 18803
law 20014
subst 20012 1908 869 20013 20015
= 1 20011
* 1892 1
* 370 67
= 20018 20019
spec 19936 5 19937
spec 20020 387 20021
subst 20017 18803 18498 20022 20015
subst 19998 18803 20005 20016 20023
subst 19998 20005 18795 20010 20024
subst 19998 18795 12925 20004 20025
refl 19891
law 20027
subst 19997 18498 12925 20026 20028
subst 19895 19896 19722 19995 20029
* 370 18733
+ 19892 1909
= 20031 20032
spec 19988 18474 19989
spec 20033 19870 20034
subst 19889 19891 19722 20030 20035
refl 19886
law 20037
subst 19888 19880 19722 20036 20038
+ 1 19883
= 19884 20040
= 19882 1
* 1 410
* 5 409
= 20044 56
spec 19911 391 19912
refl 20043
law 20047
subst 20045 410 12899 20046 20048
* 860 391
* 859 1
* 5 1909
= 20051 20052
spec 82 374 18757
spec 20053 391 20054
* 1915 391
* 1914 387
= 20057 18572
spec 19911 1 19912
refl 20056
law 20060
subst 20058 1915 860 20059 20061
= 1 20057
spec 19936 1 19937
spec 18584 391 20064
subst 20063 20056 19879 20065 20061
subst 20042 20056 20050 20062 20066
subst 20042 20050 20043 20055 20067
subst 20042 20043 12900 20049 20068
refl 19881
law 20070
subst 20041 19879 12900 20069 20071
subst 19885 19886 19723 20039 20072
* 370 18818
+ 19882 1909
= 20074 20075
spec 19988 18472 19989
spec 20076 19871 20077
subst 19878 19881 19723 20073 20078
= 12998 1909
= 12877 1
+ 19870 18828
+ 19874 18831
= 20083 1
+ 18474 18486
+ 18472 20085
+ 18485 20086
+ 18484 18906
+ 18474 20088
+ 866 20089
= 20090 1
+ 18485 20085
+ 18472 20092
+ 866 20088
+ 18474 20094
= 20095 18818
+ 866 18733
+ 18484 18869
= 20097 20098
+ 12897 8
+ 12897 1
+ 5 20101
= 20100 20102
all 20103
spec 34 18485 2542
spec 20104 18474 20105
spec 20099 18486 20106
refl 20093
law 20108
subst 20096 20092 19871 20107 20109
+ 866 18818
+ 18474 18869
= 20111 20112
spec 20104 18472 20105
spec 20113 20085 20114
subst 20091 20093 19872 20110 20115
+ 18486 18828
+ 18485 20117
+ 18906 18831
+ 866 20119
= 20120 18869
= 20119 1
+ 18486 18474
+ 18472 20123
+ 18906 18484
+ 18474 20125
= 20126 18818
+ 1 18906
= 18908 20128
spec 15 18486 2542
spec 20129 18474 20130
refl 20124
law 20132
subst 20127 20123 20085 20131 20133
+ 18906 18818
+ 18474 18908
= 20135 20136
+ 12903 8
+ 12903 1
+ 5 20139
= 20138 20140
all 20141
spec 34 18486 2542
spec 20142 18472 20143
spec 20137 18474 20144
subst 20122 20124 20086 20134 20145
refl 20118
law 20147
subst 20121 20117 20086 20146 20148
+ 19874 1
+ 866 18908
= 20150 20151
+ 12897 5
+ 20153 1
= 20154 20100
all 20155
spec 23 18485 2542
spec 20156 18486 20157
spec 20152 18828 20158
subst 20084 20118 20087 20149 20159
subst 20084 20087 19872 20116 20160
+ 19870 1964
+ 19874 12876
= 20163 20150
refl 20162
law 20165
subst 20164 1964 18828 19028 20166
= 12877 19032
= 12875 1
+ 18486 18485
spec 20129 18485 20130
+ 18486 458
+ 18906 475
= 20173 18908
spec 19078 17 19079
refl 20172
law 20176
subst 20174 458 18485 20175 20177
+ 1 475
= 12875 20179
spec 19086 94 19087
refl 459
law 20182
subst 20180 457 18486 20181 20183
subst 20169 20172 20170 20178 20184
subst 20169 20170 19870 20171 20185
refl 1965
law 20187
subst 20168 459 19870 20186 20188
subst 20081 20162 20082 20167 20189
subst 20081 20082 19872 20161 20190
refl 2394
law 20192
subst 20080 1965 19872 20191 20193
subst 19869 19873 19723 20079 20194
refl 19866
law 20196
subst 19868 2394 19723 20195 20197
+ 1 12998
= 12999 20199
= 12997 1
* 94 386
+ 18484 20202
+ 19114 20203
+ 18572 20204
* 370 20205
+ 20202 12895
+ 18476 20207
+ 18475 20208
* 689 20209
= 20210 1
* 370 18572
* 370 20204
+ 20212 20213
* 689 18475
* 689 20208
+ 20215 20216
= 20217 1
+ 12910 20213
+ 13087 20216
= 20220 13352
= 20216 1
* 370 19114
* 370 20203
+ 20223 20224
* 689 18476
* 689 20207
+ 20226 20227
= 20228 1
+ 12922 20224
+ 13089 20227
= 20231 13812
= 20227 1
* 370 20202
+ 19892 20234
* 689 20202
* 689 12895
+ 20236 20237
= 20238 1
+ 12938 20234
+ 13091 20237
= 20241 15283
= 20237 1
* 94 402
* 391 12849
= 20245 1963
= 700 979
spec 63 370 2542
spec 20247 386 20248
refl 20244
law 20250
subst 20246 402 12941 20249 20251
* 839 386
* 391 689
* 20254 1
* 391 700
= 20255 20256
spec 18566 370 18567
spec 20257 386 20258
* 1899 386
* 1767 375
= 20261 851
spec 20247 94 20248
refl 20260
law 20264
subst 20262 1899 839 20263 20265
= 1 20261
* 1767 1
* 689 1963
= 20268 20269
* 699 1
* 691 56
= 20271 20272
all 20273
spec 83 370 2542
spec 20274 94 20275
spec 20270 386 20276
subst 20267 20260 20234 20277 20265
subst 20243 20260 20253 20266 20278
subst 20243 20253 20244 20259 20279
subst 20243 20244 12950 20252 20280
refl 20240
law 20282
subst 20242 20234 12950 20281 20283
+ 1 20237
= 20238 20285
= 20236 1
* 94 1799
= 20288 2098
spec 20247 390 20248
refl 19999
law 20291
subst 20289 420 12937 20290 20292
* 847 390
* 994 1
* 94 700
= 20295 20296
spec 18613 370 18614
spec 20297 390 20298
* 717 386
= 20300 18473
spec 20247 17 20248
refl 20011
law 20303
subst 20301 1892 847 20302 20304
= 1 20300
* 717 1
* 689 2098
= 20307 20308
spec 20274 17 20275
spec 20309 390 20310
subst 20306 20011 19892 20311 20304
subst 20287 20011 20294 20305 20312
subst 20287 20294 19999 20299 20313
subst 20287 19999 12938 20293 20314
refl 20235
law 20316
subst 20286 19892 12938 20315 20317
subst 20239 20240 19718 20284 20318
+ 20202 1
* 689 20320
+ 20236 700
= 20321 20322
* 691 8
+ 699 692
= 20324 20325
all 20326
spec 71 370 2542
spec 20327 18484 20328
spec 20323 20202 20329
subst 20233 20235 19718 20319 20330
refl 20230
law 20332
subst 20232 20224 19718 20331 20333
+ 1 20227
= 20228 20335
= 20226 1
* 5 427
* 17 1751
= 20339 67
spec 20247 391 20248
refl 20338
law 20342
subst 20340 427 12901 20341 20343
* 859 391
* 985 1
* 17 700
= 20346 20347
spec 18671 370 18672
spec 20348 391 20349
* 1914 391
* 709 387
= 20352 18572
spec 20247 5 20248
refl 20351
law 20355
subst 20353 1914 859 20354 20356
= 1 20352
* 709 1
* 689 67
= 20359 20360
spec 20274 5 20275
spec 20361 391 20362
subst 20358 20351 20223 20363 20356
subst 20337 20351 20345 20357 20364
subst 20337 20345 20338 20350 20365
subst 20337 20338 12922 20344 20366
refl 20225
law 20368
subst 20336 20223 12922 20367 20369
subst 20229 20230 19719 20334 20370
* 689 19346
+ 20226 700
= 20372 20373
spec 20327 19114 20328
spec 20374 20203 20375
subst 20222 20225 19719 20371 20376
refl 20219
law 20378
subst 20221 20213 19719 20377 20379
+ 1 20216
= 20217 20381
= 20215 1
* 1 409
* 5 1783
= 20385 56
spec 20247 387 20248
refl 20384
law 20388
subst 20386 409 12909 20387 20389
* 868 387
* 971 1
* 5 700
= 20392 20393
spec 82 370 18757
spec 20394 387 20395
* 1909 387
* 690 390
= 20398 18619
spec 20247 1 20248
refl 20397
law 20401
subst 20399 1909 868 20400 20402
= 1 20398
spec 20274 1 20275
spec 19935 387 20405
subst 20404 20397 20212 20406 20402
subst 20383 20397 20391 20403 20407
subst 20383 20391 20384 20396 20408
subst 20383 20384 12910 20390 20409
refl 20214
law 20411
subst 20382 20212 12910 20410 20412
subst 20218 20219 19720 20380 20413
* 689 19428
+ 20215 700
= 20415 20416
spec 20327 18572 20328
spec 20417 20204 20418
subst 20211 20214 19720 20414 20419
= 12997 700
= 12873 1
+ 20203 19438
+ 20207 19441
= 20424 1
+ 19114 20202
+ 18572 20426
+ 18484 20427
+ 18476 12895
+ 18475 20429
+ 20202 20430
= 20431 1
+ 18484 20426
+ 18572 20433
+ 20202 20429
+ 18475 20435
= 20436 19428
+ 20202 19346
+ 18476 20320
= 20438 20439
+ 12895 8
+ 12895 1
+ 5 20442
= 20441 20443
all 20444
spec 34 18484 2542
spec 20445 19114 20446
spec 20440 20202 20447
refl 20434
law 20449
subst 20437 20433 20204 20448 20450
+ 20202 19428
+ 18475 20320
= 20452 20453
spec 20445 18572 20446
spec 20454 20426 20455
subst 20432 20434 20205 20451 20456
+ 20202 19438
+ 18484 20458
+ 12895 19441
+ 20202 20460
= 20461 20320
= 20460 1
+ 20202 19114
+ 18572 20464
+ 12895 18476
+ 18475 20466
= 20467 19428
+ 1 12895
= 20442 20469
spec 15 20202 2542
spec 20470 19114 20471
refl 20465
law 20473
subst 20468 20464 20426 20472 20474
+ 12895 19428
+ 18475 20442
= 20476 20477
+ 12905 8
+ 12905 1
+ 5 20480
= 20479 20481
all 20482
spec 34 20202 2542
spec 20483 18572 20484
spec 20478 19114 20485
subst 20463 20465 20427 20475 20486
refl 20459
law 20488
subst 20462 20458 20427 20487 20489
+ 20207 1
+ 20202 20442
= 20491 20492
+ 12895 5
+ 20494 1
= 20495 20441
all 20496
spec 23 18484 2542
spec 20497 20202 20498
spec 20493 19438 20499
subst 20425 20459 20428 20490 20500
subst 20425 20428 20205 20457 20501
+ 20203 1959
+ 20207 12872
= 20504 20491
refl 20503
law 20506
subst 20505 1959 19438 19631 20507
= 12873 19635
= 12871 1
+ 20202 18484
spec 20470 18484 20471
+ 20202 472
+ 12895 471
= 20514 20442
spec 19086 17 19087
refl 20513
law 20517
subst 20515 472 18484 20516 20518
+ 1 471
= 12871 20520
spec 19078 94 19079
refl 473
law 20523
subst 20521 471 20202 20522 20524
subst 20510 20513 20511 20519 20525
subst 20510 20511 20203 20512 20526
refl 1960
law 20528
subst 20509 473 20203 20527 20529
subst 20422 20503 20423 20508 20530
subst 20422 20423 20205 20502 20531
refl 2393
law 20533
subst 20421 1960 20205 20532 20534
subst 20201 20206 19720 20420 20535
refl 2395
law 20537
subst 20200 2393 19720 20536 20538
subst 19717 19866 19724 20198 20539
subst 19717 19724 16941 19865 20540
refl 2399
law 20542
subst 19716 2395 16941 20541 20543
subst 16935 18064 16953 19714 20544
subst 16935 16953 13044 18063 20545
refl 16932
law 20547
subst 16934 2399 13044 20546 20548
+ 1 13003
= 13004 20550
= 12996 1
+ 12927 12930
+ 12926 20553
+ 12923 20554
+ 12921 20555
+ 12920 20556
+ 12916 20557
+ 12914 20558
+ 12908 20559
+ 12906 20560
+ 12902 20561
+ 12896 20562
+ 13013 20563
+ 13057 13058
+ 13056 20565
+ 13054 20566
+ 13053 20567
+ 13052 20568
+ 13051 20569
+ 13050 20570
+ 13049 20571
+ 13048 20572
+ 13047 20573
+ 12924 20574
+ 13074 20575
= 20576 1
+ 12930 13012
+ 12927 20578
+ 12926 20579
+ 12923 20580
+ 12921 20581
+ 12920 20582
+ 12916 20583
+ 12914 20584
+ 12908 20585
+ 12906 20586
+ 12902 20587
+ 12896 20588
+ 12932 20589
+ 13058 13073
+ 13057 20591
+ 13056 20592
+ 13054 20593
+ 13053 20594
+ 13052 20595
+ 13051 20596
+ 13050 20597
+ 13049 20598
+ 13048 20599
+ 13047 20600
+ 12924 20601
+ 13059 20602
= 20603 1
+ 12932 20588
+ 12896 20605
+ 13059 20601
+ 12924 20607
= 20608 13122
= 20607 1
+ 12932 20587
+ 12902 20611
+ 13059 20600
+ 13047 20613
= 20614 13175
= 20613 1
+ 12932 20586
+ 12906 20617
+ 13059 20599
+ 13048 20619
= 20620 13225
= 20619 1
+ 12932 20585
+ 12908 20623
+ 13059 20598
+ 13049 20625
= 20626 13281
= 20625 1
+ 12932 20584
+ 12914 20629
+ 13059 20597
+ 13050 20631
= 20632 13356
= 20631 1
+ 12932 20583
+ 12916 20635
+ 13059 20596
+ 13051 20637
= 20638 13447
= 20637 1
+ 12932 20582
+ 12920 20641
+ 13059 20595
+ 13052 20643
= 20644 13556
= 20643 1
+ 12932 20581
+ 12921 20647
+ 13059 20594
+ 13053 20649
= 20650 13680
= 20649 1
+ 12932 20580
+ 12923 20653
+ 13059 20593
+ 13054 20655
= 20656 13814
= 20655 1
+ 12932 20579
+ 12926 20659
+ 13059 20592
+ 13056 20661
= 20662 13973
= 20661 1
+ 12932 20578
+ 12927 20665
+ 13059 20591
+ 13057 20667
= 20668 14150
+ 13059 14344
+ 13058 14563
= 20670 20671
spec 14571 12930 14572
spec 20672 13012 20673
refl 20666
law 20675
subst 20669 20665 13014 20674 20676
+ 13059 14150
+ 13057 14563
= 20678 20679
spec 14571 12927 14572
spec 20680 20578 20681
subst 20664 20666 13015 20677 20682
refl 20660
law 20684
subst 20663 20659 13015 20683 20685
+ 13059 13973
+ 13056 14563
= 20687 20688
spec 14571 12926 14572
spec 20689 20579 20690
subst 20658 20660 13016 20686 20691
refl 20654
law 20693
subst 20657 20653 13016 20692 20694
+ 13059 13814
+ 13054 14563
= 20696 20697
spec 14571 12923 14572
spec 20698 20580 20699
subst 20652 20654 13017 20695 20700
refl 20648
law 20702
subst 20651 20647 13017 20701 20703
+ 13059 13680
+ 13053 14563
= 20705 20706
spec 14571 12921 14572
spec 20707 20581 20708
subst 20646 20648 13018 20704 20709
refl 20642
law 20711
subst 20645 20641 13018 20710 20712
+ 13059 13556
+ 13052 14563
= 20714 20715
spec 14571 12920 14572
spec 20716 20582 20717
subst 20640 20642 13019 20713 20718
refl 20636
law 20720
subst 20639 20635 13019 20719 20721
+ 13059 13447
+ 13051 14563
= 20723 20724
spec 14571 12916 14572
spec 20725 20583 20726
subst 20634 20636 13020 20722 20727
refl 20630
law 20729
subst 20633 20629 13020 20728 20730
+ 13059 13356
+ 13050 14563
= 20732 20733
spec 14571 12914 14572
spec 20734 20584 20735
subst 20628 20630 13021 20731 20736
refl 20624
law 20738
subst 20627 20623 13021 20737 20739
+ 13059 13281
+ 13049 14563
= 20741 20742
spec 14571 12908 14572
spec 20743 20585 20744
subst 20622 20624 13022 20740 20745
refl 20618
law 20747
subst 20621 20617 13022 20746 20748
+ 13059 13225
+ 13048 14563
= 20750 20751
spec 14571 12906 14572
spec 20752 20586 20753
subst 20616 20618 13023 20749 20754
refl 20612
law 20756
subst 20615 20611 13023 20755 20757
+ 13059 13175
+ 13047 14563
= 20759 20760
spec 14571 12902 14572
spec 20761 20587 20762
subst 20610 20612 13024 20758 20763
refl 20606
law 20765
subst 20609 20605 13024 20764 20766
+ 13059 13122
+ 12924 14563
= 20768 20769
spec 14571 12896 14572
spec 20770 20588 20771
subst 20604 20606 13025 20767 20772
+ 13012 20563
+ 12932 20774
+ 13073 20575
+ 13059 20776
= 20777 14563
= 20776 1
+ 12930 13011
+ 12927 20780
+ 12926 20781
+ 12923 20782
+ 12921 20783
+ 12920 20784
+ 12916 20785
+ 12914 20786
+ 12908 20787
+ 12906 20788
+ 12902 20789
+ 12896 20790
+ 12933 20791
+ 13058 13072
+ 13057 20793
+ 13056 20794
+ 13054 20795
+ 13053 20796
+ 13052 20797
+ 13051 20798
+ 13050 20799
+ 13049 20800
+ 13048 20801
+ 13047 20802
+ 12924 20803
+ 13060 20804
= 20805 1
+ 12933 20790
+ 12896 20807
+ 13060 20803
+ 12924 20809
= 20810 13122
= 20809 1
+ 12933 20789
+ 12902 20813
+ 13060 20802
+ 13047 20815
= 20816 13175
= 20815 1
+ 12933 20788
+ 12906 20819
+ 13060 20801
+ 13048 20821
= 20822 13225
= 20821 1
+ 12933 20787
+ 12908 20825
+ 13060 20800
+ 13049 20827
= 20828 13281
= 20827 1
+ 12933 20786
+ 12914 20831
+ 13060 20799
+ 13050 20833
= 20834 13356
= 20833 1
+ 12933 20785
+ 12916 20837
+ 13060 20798
+ 13051 20839
= 20840 13447
= 20839 1
+ 12933 20784
+ 12920 20843
+ 13060 20797
+ 13052 20845
= 20846 13556
= 20845 1
+ 12933 20783
+ 12921 20849
+ 13060 20796
+ 13053 20851
= 20852 13680
= 20851 1
+ 12933 20782
+ 12923 20855
+ 13060 20795
+ 13054 20857
= 20858 13814
= 20857 1
+ 12933 20781
+ 12926 20861
+ 13060 20794
+ 13056 20863
= 20864 13973
= 20863 1
+ 12933 20780
+ 12927 20867
+ 13060 20793
+ 13057 20869
= 20870 14150
+ 13060 14344
+ 13058 14790
= 20872 20873
spec 14798 12930 14799
spec 20874 13011 20875
refl 20868
law 20877
subst 20871 20867 20578 20876 20878
+ 13060 14150
+ 13057 14790
= 20880 20881
spec 14798 12927 14799
spec 20882 20780 20883
subst 20866 20868 20579 20879 20884
refl 20862
law 20886
subst 20865 20861 20579 20885 20887
+ 13060 13973
+ 13056 14790
= 20889 20890
spec 14798 12926 14799
spec 20891 20781 20892
subst 20860 20862 20580 20888 20893
refl 20856
law 20895
subst 20859 20855 20580 20894 20896
+ 13060 13814
+ 13054 14790
= 20898 20899
spec 14798 12923 14799
spec 20900 20782 20901
subst 20854 20856 20581 20897 20902
refl 20850
law 20904
subst 20853 20849 20581 20903 20905
+ 13060 13680
+ 13053 14790
= 20907 20908
spec 14798 12921 14799
spec 20909 20783 20910
subst 20848 20850 20582 20906 20911
refl 20844
law 20913
subst 20847 20843 20582 20912 20914
+ 13060 13556
+ 13052 14790
= 20916 20917
spec 14798 12920 14799
spec 20918 20784 20919
subst 20842 20844 20583 20915 20920
refl 20838
law 20922
subst 20841 20837 20583 20921 20923
+ 13060 13447
+ 13051 14790
= 20925 20926
spec 14798 12916 14799
spec 20927 20785 20928
subst 20836 20838 20584 20924 20929
refl 20832
law 20931
subst 20835 20831 20584 20930 20932
+ 13060 13356
+ 13050 14790
= 20934 20935
spec 14798 12914 14799
spec 20936 20786 20937
subst 20830 20832 20585 20933 20938
refl 20826
law 20940
subst 20829 20825 20585 20939 20941
+ 13060 13281
+ 13049 14790
= 20943 20944
spec 14798 12908 14799
spec 20945 20787 20946
subst 20824 20826 20586 20942 20947
refl 20820
law 20949
subst 20823 20819 20586 20948 20950
+ 13060 13225
+ 13048 14790
= 20952 20953
spec 14798 12906 14799
spec 20954 20788 20955
subst 20818 20820 20587 20951 20956
refl 20814
law 20958
subst 20817 20813 20587 20957 20959
+ 13060 13175
+ 13047 14790
= 20961 20962
spec 14798 12902 14799
spec 20963 20789 20964
subst 20812 20814 20588 20960 20965
refl 20808
law 20967
subst 20811 20807 20588 20966 20968
+ 13060 13122
+ 12924 14790
= 20970 20971
spec 14798 12896 14799
spec 20972 20790 20973
subst 20806 20808 20589 20969 20974
+ 13011 20563
+ 12933 20976
+ 13072 20575
+ 13060 20978
= 20979 14790
= 20978 1
+ 12930 13010
+ 12927 20982
+ 12926 20983
+ 12923 20984
+ 12921 20985
+ 12920 20986
+ 12916 20987
+ 12914 20988
+ 12908 20989
+ 12906 20990
+ 12902 20991
+ 12896 20992
+ 12936 20993
+ 13058 13071
+ 13057 20995
+ 13056 20996
+ 13054 20997
+ 13053 20998
+ 13052 20999
+ 13051 21000
+ 13050 21001
+ 13049 21002
+ 13048 21003
+ 13047 21004
+ 12924 21005
+ 12950 21006
= 21007 1
+ 12936 20992
+ 12896 21009
+ 12950 21005
+ 12924 21011
= 21012 13122
= 21011 1
+ 12936 20991
+ 12902 21015
+ 12950 21004
+ 13047 21017
= 21018 13175
= 21017 1
+ 12936 20990
+ 12906 21021
+ 12950 21003
+ 13048 21023
= 21024 13225
= 21023 1
+ 12936 20989
+ 12908 21027
+ 12950 21002
+ 13049 21029
= 21030 13281
= 21029 1
+ 12936 20988
+ 12914 21033
+ 12950 21001
+ 13050 21035
= 21036 13356
= 21035 1
+ 12936 20987
+ 12916 21039
+ 12950 21000
+ 13051 21041
= 21042 13447
= 21041 1
+ 12936 20986
+ 12920 21045
+ 12950 20999
+ 13052 21047
= 21048 13556
= 21047 1
+ 12936 20985
+ 12921 21051
+ 12950 20998
+ 13053 21053
= 21054 13680
= 21053 1
+ 12936 20984
+ 12923 21057
+ 12950 20997
+ 13054 21059
= 21060 13814
= 21059 1
+ 12936 20983
+ 12926 21063
+ 12950 20996
+ 13056 21065
= 21066 13973
= 21065 1
+ 12936 20982
+ 12927 21069
+ 12950 20995
+ 13057 21071
= 21072 14150
+ 12950 14344
+ 13058 15026
= 21074 21075
spec 15033 12930 15034
spec 21076 13010 21077
refl 21070
law 21079
subst 21073 21069 20780 21078 21080
+ 12950 14150
+ 13057 15026
= 21082 21083
spec 15033 12927 15034
spec 21084 20982 21085
subst 21068 21070 20781 21081 21086
refl 21064
law 21088
subst 21067 21063 20781 21087 21089
+ 12950 13973
+ 13056 15026
= 21091 21092
spec 15033 12926 15034
spec 21093 20983 21094
subst 21062 21064 20782 21090 21095
refl 21058
law 21097
subst 21061 21057 20782 21096 21098
+ 12950 13814
+ 13054 15026
= 21100 21101
spec 15033 12923 15034
spec 21102 20984 21103
subst 21056 21058 20783 21099 21104
refl 21052
law 21106
subst 21055 21051 20783 21105 21107
+ 12950 13680
+ 13053 15026
= 21109 21110
spec 15033 12921 15034
spec 21111 20985 21112
subst 21050 21052 20784 21108 21113
refl 21046
law 21115
subst 21049 21045 20784 21114 21116
+ 12950 13556
+ 13052 15026
= 21118 21119
spec 15033 12920 15034
spec 21120 20986 21121
subst 21044 21046 20785 21117 21122
refl 21040
law 21124
subst 21043 21039 20785 21123 21125
+ 12950 13447
+ 13051 15026
= 21127 21128
spec 15033 12916 15034
spec 21129 20987 21130
subst 21038 21040 20786 21126 21131
refl 21034
law 21133
subst 21037 21033 20786 21132 21134
+ 12950 13356
+ 13050 15026
= 21136 21137
spec 15033 12914 15034
spec 21138 20988 21139
subst 21032 21034 20787 21135 21140
refl 21028
law 21142
subst 21031 21027 20787 21141 21143
+ 12950 13281
+ 13049 15026
= 21145 21146
spec 15033 12908 15034
spec 21147 20989 21148
subst 21026 21028 20788 21144 21149
refl 21022
law 21151
subst 21025 21021 20788 21150 21152
+ 12950 13225
+ 13048 15026
= 21154 21155
spec 15033 12906 15034
spec 21156 20990 21157
subst 21020 21022 20789 21153 21158
refl 21016
law 21160
subst 21019 21015 20789 21159 21161
+ 12950 13175
+ 13047 15026
= 21163 21164
spec 15033 12902 15034
spec 21165 20991 21166
subst 21014 21016 20790 21162 21167
refl 21010
law 21169
subst 21013 21009 20790 21168 21170
+ 12950 13122
+ 12924 15026
= 21172 21173
spec 15033 12896 15034
spec 21174 20992 21175
subst 21008 21010 20791 21171 21176
+ 13010 20563
+ 12936 21178
+ 13071 20575
+ 12950 21180
= 21181 15026
= 21180 1
+ 12930 13009
+ 12927 21184
+ 12926 21185
+ 12923 21186
+ 12921 21187
+ 12920 21188
+ 12916 21189
+ 12914 21190
+ 12908 21191
+ 12906 21192
+ 12902 21193
+ 12896 21194
+ 12942 21195
+ 13058 13070
+ 13057 21197
+ 13056 21198
+ 13054 21199
+ 13053 21200
+ 13052 21201
+ 13051 21202
+ 13050 21203
+ 13049 21204
+ 13048 21205
+ 13047 21206
+ 12924 21207
+ 13062 21208
= 21209 1
+ 12942 21194
+ 12896 21211
+ 13062 21207
+ 12924 21213
= 21214 13122
= 21213 1
+ 12942 21193
+ 12902 21217
+ 13062 21206
+ 13047 21219
= 21220 13175
= 21219 1
+ 12942 21192
+ 12906 21223
+ 13062 21205
+ 13048 21225
= 21226 13225
= 21225 1
+ 12942 21191
+ 12908 21229
+ 13062 21204
+ 13049 21231
= 21232 13281
= 21231 1
+ 12942 21190
+ 12914 21235
+ 13062 21203
+ 13050 21237
= 21238 13356
= 21237 1
+ 12942 21189
+ 12916 21241
+ 13062 21202
+ 13051 21243
= 21244 13447
= 21243 1
+ 12942 21188
+ 12920 21247
+ 13062 21201
+ 13052 21249
= 21250 13556
= 21249 1
+ 12942 21187
+ 12921 21253
+ 13062 21200
+ 13053 21255
= 21256 13680
= 21255 1
+ 12942 21186
+ 12923 21259
+ 13062 21199
+ 13054 21261
= 21262 13814
= 21261 1
+ 12942 21185
+ 12926 21265
+ 13062 21198
+ 13056 21267
= 21268 13973
= 21267 1
+ 12942 21184
+ 12927 21271
+ 13062 21197
+ 13057 21273
= 21274 14150
+ 13062 14344
+ 13058 15287
= 21276 21277
spec 15296 12930 15297
spec 21278 13009 21279
refl 21272
law 21281
subst 21275 21271 20982 21280 21282
+ 13062 14150
+ 13057 15287
= 21284 21285
spec 15296 12927 15297
spec 21286 21184 21287
subst 21270 21272 20983 21283 21288
refl 21266
law 21290
subst 21269 21265 20983 21289 21291
+ 13062 13973
+ 13056 15287
= 21293 21294
spec 15296 12926 15297
spec 21295 21185 21296
subst 21264 21266 20984 21292 21297
refl 21260
law 21299
subst 21263 21259 20984 21298 21300
+ 13062 13814
+ 13054 15287
= 21302 21303
spec 15296 12923 15297
spec 21304 21186 21305
subst 21258 21260 20985 21301 21306
refl 21254
law 21308
subst 21257 21253 20985 21307 21309
+ 13062 13680
+ 13053 15287
= 21311 21312
spec 15296 12921 15297
spec 21313 21187 21314
subst 21252 21254 20986 21310 21315
refl 21248
law 21317
subst 21251 21247 20986 21316 21318
+ 13062 13556
+ 13052 15287
= 21320 21321
spec 15296 12920 15297
spec 21322 21188 21323
subst 21246 21248 20987 21319 21324
refl 21242
law 21326
subst 21245 21241 20987 21325 21327
+ 13062 13447
+ 13051 15287
= 21329 21330
spec 15296 12916 15297
spec 21331 21189 21332
subst 21240 21242 20988 21328 21333
refl 21236
law 21335
subst 21239 21235 20988 21334 21336
+ 13062 13356
+ 13050 15287
= 21338 21339
spec 15296 12914 15297
spec 21340 21190 21341
subst 21234 21236 20989 21337 21342
refl 21230
law 21344
subst 21233 21229 20989 21343 21345
+ 13062 13281
+ 13049 15287
= 21347 21348
spec 15296 12908 15297
spec 21349 21191 21350
subst 21228 21230 20990 21346 21351
refl 21224
law 21353
subst 21227 21223 20990 21352 21354
+ 13062 13225
+ 13048 15287
= 21356 21357
spec 15296 12906 15297
spec 21358 21192 21359
subst 21222 21224 20991 21355 21360
refl 21218
law 21362
subst 21221 21217 20991 21361 21363
+ 13062 13175
+ 13047 15287
= 21365 21366
spec 15296 12902 15297
spec 21367 21193 21368
subst 21216 21218 20992 21364 21369
refl 21212
law 21371
subst 21215 21211 20992 21370 21372
+ 13062 13122
+ 12924 15287
= 21374 21375
spec 15296 12896 15297
spec 21376 21194 21377
subst 21210 21212 20993 21373 21378
+ 13009 20563
+ 12942 21380
+ 13070 20575
+ 13062 21382
= 21383 15287
= 21382 1
+ 12930 13008
+ 12927 21386
+ 12926 21387
+ 12923 21388
+ 12921 21389
+ 12920 21390
+ 12916 21391
+ 12914 21392
+ 12908 21393
+ 12906 21394
+ 12902 21395
+ 12896 21396
+ 12943 21397
+ 13058 13069
+ 13057 21399
+ 13056 21400
+ 13054 21401
+ 13053 21402
+ 13052 21403
+ 13051 21404
+ 13050 21405
+ 13049 21406
+ 13048 21407
+ 13047 21408
+ 12924 21409
+ 13063 21410
= 21411 1
+ 12943 21396
+ 12896 21413
+ 13063 21409
+ 12924 21415
= 21416 13122
= 21415 1
+ 12943 21395
+ 12902 21419
+ 13063 21408
+ 13047 21421
= 21422 13175
= 21421 1
+ 12943 21394
+ 12906 21425
+ 13063 21407
+ 13048 21427
= 21428 13225
= 21427 1
+ 12943 21393
+ 12908 21431
+ 13063 21406
+ 13049 21433
= 21434 13281
= 21433 1
+ 12943 21392
+ 12914 21437
+ 13063 21405
+ 13050 21439
= 21440 13356
= 21439 1
+ 12943 21391
+ 12916 21443
+ 13063 21404
+ 13051 21445
= 21446 13447
= 21445 1
+ 12943 21390
+ 12920 21449
+ 13063 21403
+ 13052 21451
= 21452 13556
= 21451 1
+ 12943 21389
+ 12921 21455
+ 13063 21402
+ 13053 21457
= 21458 13680
= 21457 1
+ 12943 21388
+ 12923 21461
+ 13063 21401
+ 13054 21463
= 21464 13814
= 21463 1
+ 12943 21387
+ 12926 21467
+ 13063 21400
+ 13056 21469
= 21470 13973
= 21469 1
+ 12943 21386
+ 12927 21473
+ 13063 21399
+ 13057 21475
= 21476 14150
+ 13063 14344
+ 13058 15566
= 21478 21479
spec 15574 12930 15575
spec 21480 13008 21481
refl 21474
law 21483
subst 21477 21473 21184 21482 21484
+ 13063 14150
+ 13057 15566
= 21486 21487
spec 15574 12927 15575
spec 21488 21386 21489
subst 21472 21474 21185 21485 21490
refl 21468
law 21492
subst 21471 21467 21185 21491 21493
+ 13063 13973
+ 13056 15566
= 21495 21496
spec 15574 12926 15575
spec 21497 21387 21498
subst 21466 21468 21186 21494 21499
refl 21462
law 21501
subst 21465 21461 21186 21500 21502
+ 13063 13814
+ 13054 15566
= 21504 21505
spec 15574 12923 15575
spec 21506 21388 21507
subst 21460 21462 21187 21503 21508
refl 21456
law 21510
subst 21459 21455 21187 21509 21511
+ 13063 13680
+ 13053 15566
= 21513 21514
spec 15574 12921 15575
spec 21515 21389 21516
subst 21454 21456 21188 21512 21517
refl 21450
law 21519
subst 21453 21449 21188 21518 21520
+ 13063 13556
+ 13052 15566
= 21522 21523
spec 15574 12920 15575
spec 21524 21390 21525
subst 21448 21450 21189 21521 21526
refl 21444
law 21528
subst 21447 21443 21189 21527 21529
+ 13063 13447
+ 13051 15566
= 21531 21532
spec 15574 12916 15575
spec 21533 21391 21534
subst 21442 21444 21190 21530 21535
refl 21438
law 21537
subst 21441 21437 21190 21536 21538
+ 13063 13356
+ 13050 15566
= 21540 21541
spec 15574 12914 15575
spec 21542 21392 21543
subst 21436 21438 21191 21539 21544
refl 21432
law 21546
subst 21435 21431 21191 21545 21547
+ 13063 13281
+ 13049 15566
= 21549 21550
spec 15574 12908 15575
spec 21551 21393 21552
subst 21430 21432 21192 21548 21553
refl 21426
law 21555
subst 21429 21425 21192 21554 21556
+ 13063 13225
+ 13048 15566
= 21558 21559
spec 15574 12906 15575
spec 21560 21394 21561
subst 21424 21426 21193 21557 21562
refl 21420
law 21564
subst 21423 21419 21193 21563 21565
+ 13063 13175
+ 13047 15566
= 21567 21568
spec 15574 12902 15575
spec 21569 21395 21570
subst 21418 21420 21194 21566 21571
refl 21414
law 21573
subst 21417 21413 21194 21572 21574
+ 13063 13122
+ 12924 15566
= 21576 21577
spec 15574 12896 15575
spec 21578 21396 21579
subst 21412 21414 21195 21575 21580
+ 13008 20563
+ 12943 21582
+ 13069 20575
+ 13063 21584
= 21585 15566
= 21584 1
+ 12930 13007
+ 12927 21588
+ 12926 21589
+ 12923 21590
+ 12921 21591
+ 12920 21592
+ 12916 21593
+ 12914 21594
+ 12908 21595
+ 12906 21596
+ 12902 21597
+ 12896 21598
+ 12946 21599
+ 13058 13068
+ 13057 21601
+ 13056 21602
+ 13054 21603
+ 13053 21604
+ 13052 21605
+ 13051 21606
+ 13050 21607
+ 13049 21608
+ 13048 21609
+ 13047 21610
+ 12924 21611
+ 13064 21612
= 21613 1
+ 12946 21598
+ 12896 21615
+ 13064 21611
+ 12924 21617
= 21618 13122
= 21617 1
+ 12946 21597
+ 12902 21621
+ 13064 21610
+ 13047 21623
= 21624 13175
= 21623 1
+ 12946 21596
+ 12906 21627
+ 13064 21609
+ 13048 21629
= 21630 13225
= 21629 1
+ 12946 21595
+ 12908 21633
+ 13064 21608
+ 13049 21635
= 21636 13281
= 21635 1
+ 12946 21594
+ 12914 21639
+ 13064 21607
+ 13050 21641
= 21642 13356
= 21641 1
+ 12946 21593
+ 12916 21645
+ 13064 21606
+ 13051 21647
= 21648 13447
= 21647 1
+ 12946 21592
+ 12920 21651
+ 13064 21605
+ 13052 21653
= 21654 13556
= 21653 1
+ 12946 21591
+ 12921 21657
+ 13064 21604
+ 13053 21659
= 21660 13680
= 21659 1
+ 12946 21590
+ 12923 21663
+ 13064 21603
+ 13054 21665
= 21666 13814
= 21665 1
+ 12946 21589
+ 12926 21669
+ 13064 21602
+ 13056 21671
= 21672 13973
= 21671 1
+ 12946 21588
+ 12927 21675
+ 13064 21601
+ 13057 21677
= 21678 14150
+ 13064 14344
+ 13058 15862
= 21680 21681
spec 15870 12930 15871
spec 21682 13007 21683
refl 21676
law 21685
subst 21679 21675 21386 21684 21686
+ 13064 14150
+ 13057 15862
= 21688 21689
spec 15870 12927 15871
spec 21690 21588 21691
subst 21674 21676 21387 21687 21692
refl 21670
law 21694
subst 21673 21669 21387 21693 21695
+ 13064 13973
+ 13056 15862
= 21697 21698
spec 15870 12926 15871
spec 21699 21589 21700
subst 21668 21670 21388 21696 21701
refl 21664
law 21703
subst 21667 21663 21388 21702 21704
+ 13064 13814
+ 13054 15862
= 21706 21707
spec 15870 12923 15871
spec 21708 21590 21709
subst 21662 21664 21389 21705 21710
refl 21658
law 21712
subst 21661 21657 21389 21711 21713
+ 13064 13680
+ 13053 15862
= 21715 21716
spec 15870 12921 15871
spec 21717 21591 21718
subst 21656 21658 21390 21714 21719
refl 21652
law 21721
subst 21655 21651 21390 21720 21722
+ 13064 13556
+ 13052 15862
= 21724 21725
spec 15870 12920 15871
spec 21726 21592 21727
subst 21650 21652 21391 21723 21728
refl 21646
law 21730
subst 21649 21645 21391 21729 21731
+ 13064 13447
+ 13051 15862
= 21733 21734
spec 15870 12916 15871
spec 21735 21593 21736
subst 21644 21646 21392 21732 21737
refl 21640
law 21739
subst 21643 21639 21392 21738 21740
+ 13064 13356
+ 13050 15862
= 21742 21743
spec 15870 12914 15871
spec 21744 21594 21745
subst 21638 21640 21393 21741 21746
refl 21634
law 21748
subst 21637 21633 21393 21747 21749
+ 13064 13281
+ 13049 15862
= 21751 21752
spec 15870 12908 15871
spec 21753 21595 21754
subst 21632 21634 21394 21750 21755
refl 21628
law 21757
subst 21631 21627 21394 21756 21758
+ 13064 13225
+ 13048 15862
= 21760 21761
spec 15870 12906 15871
spec 21762 21596 21763
subst 21626 21628 21395 21759 21764
refl 21622
law 21766
subst 21625 21621 21395 21765 21767
+ 13064 13175
+ 13047 15862
= 21769 21770
spec 15870 12902 15871
spec 21771 21597 21772
subst 21620 21622 21396 21768 21773
refl 21616
law 21775
subst 21619 21615 21396 21774 21776
+ 13064 13122
+ 12924 15862
= 21778 21779
spec 15870 12896 15871
spec 21780 21598 21781
subst 21614 21616 21397 21777 21782
+ 13007 20563
+ 12946 21784
+ 13068 20575
+ 13064 21786
= 21787 15862
= 21786 1
+ 12930 12949
+ 12927 21790
+ 12926 21791
+ 12923 21792
+ 12921 21793
+ 12920 21794
+ 12916 21795
+ 12914 21796
+ 12908 21797
+ 12906 21798
+ 12902 21799
+ 12896 21800
+ 12948 21801
+ 13058 13067
+ 13057 21803
+ 13056 21804
+ 13054 21805
+ 13053 21806
+ 13052 21807
+ 13051 21808
+ 13050 21809
+ 13049 21810
+ 13048 21811
+ 13047 21812
+ 12924 21813
+ 13066 21814
= 21815 1
+ 12948 21800
+ 12896 21817
+ 13066 21813
+ 12924 21819
= 21820 13122
= 21819 1
+ 12948 21799
+ 12902 21823
+ 13066 21812
+ 13047 21825
= 21826 13175
= 21825 1
+ 12948 21798
+ 12906 21829
+ 13066 21811
+ 13048 21831
= 21832 13225
= 21831 1
+ 12948 21797
+ 12908 21835
+ 13066 21810
+ 13049 21837
= 21838 13281
= 21837 1
+ 12948 21796
+ 12914 21841
+ 13066 21809
+ 13050 21843
= 21844 13356
= 21843 1
+ 12948 21795
+ 12916 21847
+ 13066 21808
+ 13051 21849
= 21850 13447
= 21849 1
+ 12948 21794
+ 12920 21853
+ 13066 21807
+ 13052 21855
= 21856 13556
= 21855 1
+ 12948 21793
+ 12921 21859
+ 13066 21806
+ 13053 21861
= 21862 13680
= 21861 1
+ 12948 21792
+ 12923 21865
+ 13066 21805
+ 13054 21867
= 21868 13814
= 21867 1
+ 12948 21791
+ 12926 21871
+ 13066 21804
+ 13056 21873
= 21874 13973
= 21873 1
+ 12948 21790
+ 12927 21877
+ 13066 21803
+ 13057 21879
= 21880 14150
+ 13066 14344
+ 13058 16183
= 21882 21883
spec 16192 12930 16193
spec 21884 12949 21885
refl 21878
law 21887
subst 21881 21877 21588 21886 21888
+ 13066 14150
+ 13057 16183
= 21890 21891
spec 16192 12927 16193
spec 21892 21790 21893
subst 21876 21878 21589 21889 21894
refl 21872
law 21896
subst 21875 21871 21589 21895 21897
+ 13066 13973
+ 13056 16183
= 21899 21900
spec 16192 12926 16193
spec 21901 21791 21902
subst 21870 21872 21590 21898 21903
refl 21866
law 21905
subst 21869 21865 21590 21904 21906
+ 13066 13814
+ 13054 16183
= 21908 21909
spec 16192 12923 16193
spec 21910 21792 21911
subst 21864 21866 21591 21907 21912
refl 21860
law 21914
subst 21863 21859 21591 21913 21915
+ 13066 13680
+ 13053 16183
= 21917 21918
spec 16192 12921 16193
spec 21919 21793 21920
subst 21858 21860 21592 21916 21921
refl 21854
law 21923
subst 21857 21853 21592 21922 21924
+ 13066 13556
+ 13052 16183
= 21926 21927
spec 16192 12920 16193
spec 21928 21794 21929
subst 21852 21854 21593 21925 21930
refl 21848
law 21932
subst 21851 21847 21593 21931 21933
+ 13066 13447
+ 13051 16183
= 21935 21936
spec 16192 12916 16193
spec 21937 21795 21938
subst 21846 21848 21594 21934 21939
refl 21842
law 21941
subst 21845 21841 21594 21940 21942
+ 13066 13356
+ 13050 16183
= 21944 21945
spec 16192 12914 16193
spec 21946 21796 21947
subst 21840 21842 21595 21943 21948
refl 21836
law 21950
subst 21839 21835 21595 21949 21951
+ 13066 13281
+ 13049 16183
= 21953 21954
spec 16192 12908 16193
spec 21955 21797 21956
subst 21834 21836 21596 21952 21957
refl 21830
law 21959
subst 21833 21829 21596 21958 21960
+ 13066 13225
+ 13048 16183
= 21962 21963
spec 16192 12906 16193
spec 21964 21798 21965
subst 21828 21830 21597 21961 21966
refl 21824
law 21968
subst 21827 21823 21597 21967 21969
+ 13066 13175
+ 13047 16183
= 21971 21972
spec 16192 12902 16193
spec 21973 21799 21974
subst 21822 21824 21598 21970 21975
refl 21818
law 21977
subst 21821 21817 21598 21976 21978
+ 13066 13122
+ 12924 16183
= 21980 21981
spec 16192 12896 16193
spec 21982 21800 21983
subst 21816 21818 21599 21979 21984
+ 12949 20563
+ 12948 21986
+ 13067 20575
+ 13066 21988
= 21989 16183
= 21988 1
+ 12949 20562
+ 12896 21992
+ 13067 20574
+ 12924 21994
= 21995 13122
= 21994 1
+ 12949 20561
+ 12902 21998
+ 13067 20573
+ 13047 22000
= 22001 13175
= 22000 1
+ 12949 20560
+ 12906 22004
+ 13067 20572
+ 13048 22006
= 22007 13225
= 22006 1
+ 12949 20559
+ 12908 22010
+ 13067 20571
+ 13049 22012
= 22013 13281
= 22012 1
+ 12949 20558
+ 12914 22016
+ 13067 20570
+ 13050 22018
= 22019 13356
= 22018 1
+ 12949 20557
+ 12916 22022
+ 13067 20569
+ 13051 22024
= 22025 13447
= 22024 1
+ 12949 20556
+ 12920 22028
+ 13067 20568
+ 13052 22030
= 22031 13556
= 22030 1
+ 12949 20555
+ 12921 22034
+ 13067 20567
+ 13053 22036
= 22037 13680
= 22036 1
+ 12949 20554
+ 12923 22040
+ 13067 20566
+ 13054 22042
= 22043 13814
= 22042 1
+ 12949 20553
+ 12926 22046
+ 13067 20565
+ 13056 22048
= 22049 13973
= 22048 1
+ 12949 12930
+ 12927 22052
+ 13067 13058
+ 13057 22054
= 22055 14150
+ 1 13067
= 16472 22057
spec 15 12949 2542
spec 22058 12930 22059
refl 22053
law 22061
subst 22056 22052 21790 22060 22062
+ 13067 14150
+ 13057 16472
= 22064 22065
spec 16481 12927 16482
spec 22066 12930 22067
subst 22051 22053 21791 22063 22068
refl 22047
law 22070
subst 22050 22046 21791 22069 22071
+ 13067 13973
+ 13056 16472
= 22073 22074
spec 16481 12926 16482
spec 22075 20553 22076
subst 22045 22047 21792 22072 22077
refl 22041
law 22079
subst 22044 22040 21792 22078 22080
+ 13067 13814
+ 13054 16472
= 22082 22083
spec 16481 12923 16482
spec 22084 20554 22085
subst 22039 22041 21793 22081 22086
refl 22035
law 22088
subst 22038 22034 21793 22087 22089
+ 13067 13680
+ 13053 16472
= 22091 22092
spec 16481 12921 16482
spec 22093 20555 22094
subst 22033 22035 21794 22090 22095
refl 22029
law 22097
subst 22032 22028 21794 22096 22098
+ 13067 13556
+ 13052 16472
= 22100 22101
spec 16481 12920 16482
spec 22102 20556 22103
subst 22027 22029 21795 22099 22104
refl 22023
law 22106
subst 22026 22022 21795 22105 22107
+ 13067 13447
+ 13051 16472
= 22109 22110
spec 16481 12916 16482
spec 22111 20557 22112
subst 22021 22023 21796 22108 22113
refl 22017
law 22115
subst 22020 22016 21796 22114 22116
+ 13067 13356
+ 13050 16472
= 22118 22119
spec 16481 12914 16482
spec 22120 20558 22121
subst 22015 22017 21797 22117 22122
refl 22011
law 22124
subst 22014 22010 21797 22123 22125
+ 13067 13281
+ 13049 16472
= 22127 22128
spec 16481 12908 16482
spec 22129 20559 22130
subst 22009 22011 21798 22126 22131
refl 22005
law 22133
subst 22008 22004 21798 22132 22134
+ 13067 13225
+ 13048 16472
= 22136 22137
spec 16481 12906 16482
spec 22138 20560 22139
subst 22003 22005 21799 22135 22140
refl 21999
law 22142
subst 22002 21998 21799 22141 22143
+ 13067 13175
+ 13047 16472
= 22145 22146
spec 16481 12902 16482
spec 22147 20561 22148
subst 21997 21999 21800 22144 22149
refl 21993
law 22151
subst 21996 21992 21800 22150 22152
+ 13067 13122
+ 12924 16472
= 22154 22155
spec 16481 12896 16482
spec 22156 20562 22157
subst 21991 21993 21801 22153 22158
refl 21987
law 22160
subst 21990 21986 21801 22159 22161
spec 16652 20563 16658
subst 21789 21987 21802 22162 22163
subst 21789 21802 21599 21985 22164
refl 21785
law 22166
subst 21788 21784 21599 22165 22167
spec 16667 20563 16673
subst 21587 21785 21600 22168 22169
subst 21587 21600 21397 21783 22170
refl 21583
law 22172
subst 21586 21582 21397 22171 22173
spec 16682 20563 16688
subst 21385 21583 21398 22174 22175
subst 21385 21398 21195 21581 22176
refl 21381
law 22178
subst 21384 21380 21195 22177 22179
spec 16697 20563 16703
subst 21183 21381 21196 22180 22181
subst 21183 21196 20993 21379 22182
refl 21179
law 22184
subst 21182 21178 20993 22183 22185
spec 16712 20563 16718
subst 20981 21179 20994 22186 22187
subst 20981 20994 20791 21177 22188
refl 20977
law 22190
subst 20980 20976 20791 22189 22191
spec 16727 20563 16733
subst 20779 20977 20792 22192 22193
subst 20779 20792 20589 20975 22194
refl 20775
law 22196
subst 20778 20774 20589 22195 22197
spec 16742 20563 16748
subst 20577 20775 20590 22198 22199
subst 20577 20590 13025 20773 22200
+ 13013 2391
+ 13074 12995
= 22203 16740
= 12995 1
+ 12914 12916
+ 12908 22206
+ 12906 22207
+ 12902 22208
+ 12896 22209
+ 20557 22210
+ 13050 13051
+ 13049 22212
+ 13048 22213
+ 13047 22214
+ 12924 22215
+ 20569 22216
= 22217 1
+ 12916 20556
+ 12914 22219
+ 12908 22220
+ 12906 22221
+ 12902 22222
+ 12896 22223
+ 12920 22224
+ 13051 20568
+ 13050 22226
+ 13049 22227
+ 13048 22228
+ 13047 22229
+ 12924 22230
+ 13052 22231
= 22232 1
+ 12920 22223
+ 12896 22234
+ 13052 22230
+ 12924 22236
= 22237 13122
= 22236 1
+ 12920 22222
+ 12902 22240
+ 13052 22229
+ 13047 22242
= 22243 13175
= 22242 1
+ 12920 22221
+ 12906 22246
+ 13052 22228
+ 13048 22248
= 22249 13225
= 22248 1
+ 12920 22220
+ 12908 22252
+ 13052 22227
+ 13049 22254
= 22255 13281
= 22254 1
+ 12920 22219
+ 12914 22258
+ 13052 22226
+ 13050 22260
= 22261 13356
+ 13052 13447
+ 13051 13556
= 22263 22264
spec 13563 12916 13564
spec 22265 20556 22266
refl 22259
law 22268
subst 22262 22258 20558 22267 22269
+ 13052 13356
+ 13050 13556
= 22271 22272
spec 13563 12914 13564
spec 22273 22219 22274
subst 22257 22259 20559 22270 22275
refl 22253
law 22277
subst 22256 22252 20559 22276 22278
+ 13052 13281
+ 13049 13556
= 22280 22281
spec 13563 12908 13564
spec 22282 22220 22283
subst 22251 22253 20560 22279 22284
refl 22247
law 22286
subst 22250 22246 20560 22285 22287
+ 13052 13225
+ 13048 13556
= 22289 22290
spec 13563 12906 13564
spec 22291 22221 22292
subst 22245 22247 20561 22288 22293
refl 22241
law 22295
subst 22244 22240 20561 22294 22296
+ 13052 13175
+ 13047 13556
= 22298 22299
spec 13563 12902 13564
spec 22300 22222 22301
subst 22239 22241 20562 22297 22302
refl 22235
law 22304
subst 22238 22234 20562 22303 22305
+ 13052 13122
+ 12924 13556
= 22307 22308
spec 13563 12896 13564
spec 22309 22223 22310
subst 22233 22235 20563 22306 22311
+ 20556 22210
+ 12920 22313
+ 20568 22216
+ 13052 22315
= 22316 13556
= 22315 1
+ 12916 20555
+ 12914 22319
+ 12908 22320
+ 12906 22321
+ 12902 22322
+ 12896 22323
+ 12921 22324
+ 13051 20567
+ 13050 22326
+ 13049 22327
+ 13048 22328
+ 13047 22329
+ 12924 22330
+ 13053 22331
= 22332 1
+ 12921 22323
+ 12896 22334
+ 13053 22330
+ 12924 22336
= 22337 13122
= 22336 1
+ 12921 22322
+ 12902 22340
+ 13053 22329
+ 13047 22342
= 22343 13175
= 22342 1
+ 12921 22321
+ 12906 22346
+ 13053 22328
+ 13048 22348
= 22349 13225
= 22348 1
+ 12921 22320
+ 12908 22352
+ 13053 22327
+ 13049 22354
= 22355 13281
= 22354 1
+ 12921 22319
+ 12914 22358
+ 13053 22326
+ 13050 22360
= 22361 13356
+ 13053 13447
+ 13051 13680
= 22363 22364
spec 13688 12916 13689
spec 22365 20555 22366
refl 22359
law 22368
subst 22362 22358 22219 22367 22369
+ 13053 13356
+ 13050 13680
= 22371 22372
spec 13688 12914 13689
spec 22373 22319 22374
subst 22357 22359 22220 22370 22375
refl 22353
law 22377
subst 22356 22352 22220 22376 22378
+ 13053 13281
+ 13049 13680
= 22380 22381
spec 13688 12908 13689
spec 22382 22320 22383
subst 22351 22353 22221 22379 22384
refl 22347
law 22386
subst 22350 22346 22221 22385 22387
+ 13053 13225
+ 13048 13680
= 22389 22390
spec 13688 12906 13689
spec 22391 22321 22392
subst 22345 22347 22222 22388 22393
refl 22341
law 22395
subst 22344 22340 22222 22394 22396
+ 13053 13175
+ 13047 13680
= 22398 22399
spec 13688 12902 13689
spec 22400 22322 22401
subst 22339 22341 22223 22397 22402
refl 22335
law 22404
subst 22338 22334 22223 22403 22405
+ 13053 13122
+ 12924 13680
= 22407 22408
spec 13688 12896 13689
spec 22409 22323 22410
subst 22333 22335 22224 22406 22411
+ 20555 22210
+ 12921 22413
+ 20567 22216
+ 13053 22415
= 22416 13680
= 22415 1
+ 12916 20554
+ 12914 22419
+ 12908 22420
+ 12906 22421
+ 12902 22422
+ 12896 22423
+ 12923 22424
+ 13051 20566
+ 13050 22426
+ 13049 22427
+ 13048 22428
+ 13047 22429
+ 12924 22430
+ 13054 22431
= 22432 1
+ 12923 22423
+ 12896 22434
+ 13054 22430
+ 12924 22436
= 22437 13122
= 22436 1
+ 12923 22422
+ 12902 22440
+ 13054 22429
+ 13047 22442
= 22443 13175
= 22442 1
+ 12923 22421
+ 12906 22446
+ 13054 22428
+ 13048 22448
= 22449 13225
= 22448 1
+ 12923 22420
+ 12908 22452
+ 13054 22427
+ 13049 22454
= 22455 13281
= 22454 1
+ 12923 22419
+ 12914 22458
+ 13054 22426
+ 13050 22460
= 22461 13356
+ 13054 13447
+ 13051 13814
= 22463 22464
spec 13821 12916 13822
spec 22465 20554 22466
refl 22459
law 22468
subst 22462 22458 22319 22467 22469
+ 13054 13356
+ 13050 13814
= 22471 22472
spec 13821 12914 13822
spec 22473 22419 22474
subst 22457 22459 22320 22470 22475
refl 22453
law 22477
subst 22456 22452 22320 22476 22478
+ 13054 13281
+ 13049 13814
= 22480 22481
spec 13821 12908 13822
spec 22482 22420 22483
subst 22451 22453 22321 22479 22484
refl 22447
law 22486
subst 22450 22446 22321 22485 22487
+ 13054 13225
+ 13048 13814
= 22489 22490
spec 13821 12906 13822
spec 22491 22421 22492
subst 22445 22447 22322 22488 22493
refl 22441
law 22495
subst 22444 22440 22322 22494 22496
+ 13054 13175
+ 13047 13814
= 22498 22499
spec 13821 12902 13822
spec 22500 22422 22501
subst 22439 22441 22323 22497 22502
refl 22435
law 22504
subst 22438 22434 22323 22503 22505
+ 13054 13122
+ 12924 13814
= 22507 22508
spec 13821 12896 13822
spec 22509 22423 22510
subst 22433 22435 22324 22506 22511
+ 20554 22210
+ 12923 22513
+ 20566 22216
+ 13054 22515
= 22516 13814
= 22515 1
+ 12916 20553
+ 12914 22519
+ 12908 22520
+ 12906 22521
+ 12902 22522
+ 12896 22523
+ 12926 22524
+ 13051 20565
+ 13050 22526
+ 13049 22527
+ 13048 22528
+ 13047 22529
+ 12924 22530
+ 13056 22531
= 22532 1
+ 12926 22523
+ 12896 22534
+ 13056 22530
+ 12924 22536
= 22537 13122
= 22536 1
+ 12926 22522
+ 12902 22540
+ 13056 22529
+ 13047 22542
= 22543 13175
= 22542 1
+ 12926 22521
+ 12906 22546
+ 13056 22528
+ 13048 22548
= 22549 13225
= 22548 1
+ 12926 22520
+ 12908 22552
+ 13056 22527
+ 13049 22554
= 22555 13281
= 22554 1
+ 12926 22519
+ 12914 22558
+ 13056 22526
+ 13050 22560
= 22561 13356
+ 13056 13447
+ 13051 13973
= 22563 22564
spec 13982 12916 13983
spec 22565 20553 22566
refl 22559
law 22568
subst 22562 22558 22419 22567 22569
+ 13056 13356
+ 13050 13973
= 22571 22572
spec 13982 12914 13983
spec 22573 22519 22574
subst 22557 22559 22420 22570 22575
refl 22553
law 22577
subst 22556 22552 22420 22576 22578
+ 13056 13281
+ 13049 13973
= 22580 22581
spec 13982 12908 13983
spec 22582 22520 22583
subst 22551 22553 22421 22579 22584
refl 22547
law 22586
subst 22550 22546 22421 22585 22587
+ 13056 13225
+ 13048 13973
= 22589 22590
spec 13982 12906 13983
spec 22591 22521 22592
subst 22545 22547 22422 22588 22593
refl 22541
law 22595
subst 22544 22540 22422 22594 22596
+ 13056 13175
+ 13047 13973
= 22598 22599
spec 13982 12902 13983
spec 22600 22522 22601
subst 22539 22541 22423 22597 22602
refl 22535
law 22604
subst 22538 22534 22423 22603 22605
+ 13056 13122
+ 12924 13973
= 22607 22608
spec 13982 12896 13983
spec 22609 22523 22610
subst 22533 22535 22424 22606 22611
+ 20553 22210
+ 12926 22613
+ 20565 22216
+ 13056 22615
= 22616 13973
= 22615 1
+ 12916 12930
+ 12914 22619
+ 12908 22620
+ 12906 22621
+ 12902 22622
+ 12896 22623
+ 12927 22624
+ 13051 13058
+ 13050 22626
+ 13049 22627
+ 13048 22628
+ 13047 22629
+ 12924 22630
+ 13057 22631
= 22632 1
+ 12927 22623
+ 12896 22634
+ 13057 22630
+ 12924 22636
= 22637 13122
= 22636 1
+ 12927 22622
+ 12902 22640
+ 13057 22629
+ 13047 22642
= 22643 13175
= 22642 1
+ 12927 22621
+ 12906 22646
+ 13057 22628
+ 13048 22648
= 22649 13225
= 22648 1
+ 12927 22620
+ 12908 22652
+ 13057 22627
+ 13049 22654
= 22655 13281
= 22654 1
+ 12927 22619
+ 12914 22658
+ 13057 22626
+ 13050 22660
= 22661 13356
+ 13057 13447
+ 13051 14150
= 22663 22664
spec 14158 12916 14159
spec 22665 12930 22666
refl 22659
law 22668
subst 22662 22658 22519 22667 22669
+ 13057 13356
+ 13050 14150
= 22671 22672
spec 14158 12914 14159
spec 22673 22619 22674
subst 22657 22659 22520 22670 22675
refl 22653
law 22677
subst 22656 22652 22520 22676 22678
+ 13057 13281
+ 13049 14150
= 22680 22681
spec 14158 12908 14159
spec 22682 22620 22683
subst 22651 22653 22521 22679 22684
refl 22647
law 22686
subst 22650 22646 22521 22685 22687
+ 13057 13225
+ 13048 14150
= 22689 22690
spec 14158 12906 14159
spec 22691 22621 22692
subst 22645 22647 22522 22688 22693
refl 22641
law 22695
subst 22644 22640 22522 22694 22696
+ 13057 13175
+ 13047 14150
= 22698 22699
spec 14158 12902 14159
spec 22700 22622 22701
subst 22639 22641 22523 22697 22702
refl 22635
law 22704
subst 22638 22634 22523 22703 22705
+ 13057 13122
+ 12924 14150
= 22707 22708
spec 14158 12896 14159
spec 22709 22623 22710
subst 22633 22635 22524 22706 22711
+ 12930 22210
+ 12927 22713
+ 13058 22216
+ 13057 22715
= 22716 14150
= 22715 1
+ 12930 22209
+ 12896 22719
+ 13058 22215
+ 12924 22721
= 22722 13122
= 22721 1
+ 12930 22208
+ 12902 22725
+ 13058 22214
+ 13047 22727
= 22728 13175
= 22727 1
+ 12930 22207
+ 12906 22731
+ 13058 22213
+ 13048 22733
= 22734 13225
= 22733 1
+ 12930 22206
+ 12908 22737
+ 13058 22212
+ 13049 22739
= 22740 13281
= 22739 1
+ 12930 12916
+ 12914 22743
+ 13058 13051
+ 13050 22745
= 22746 13356
+ 1 13058
= 14344 22748
spec 15 12930 2542
spec 22749 12916 22750
refl 22744
law 22752
subst 22747 22743 22619 22751 22753
+ 13058 13356
+ 13050 14344
= 22755 22756
spec 14352 12914 14353
spec 22757 12916 22758
subst 22742 22744 22620 22754 22759
refl 22738
law 22761
subst 22741 22737 22620 22760 22762
+ 13058 13281
+ 13049 14344
= 22764 22765
spec 14352 12908 14353
spec 22766 22206 22767
subst 22736 22738 22621 22763 22768
refl 22732
law 22770
subst 22735 22731 22621 22769 22771
+ 13058 13225
+ 13048 14344
= 22773 22774
spec 14352 12906 14353
spec 22775 22207 22776
subst 22730 22732 22622 22772 22777
refl 22726
law 22779
subst 22729 22725 22622 22778 22780
+ 13058 13175
+ 13047 14344
= 22782 22783
spec 14352 12902 14353
spec 22784 22208 22785
subst 22724 22726 22623 22781 22786
refl 22720
law 22788
subst 22723 22719 22623 22787 22789
+ 13058 13122
+ 12924 14344
= 22791 22792
spec 14352 12896 14353
spec 22793 22209 22794
subst 22718 22720 22624 22790 22795
refl 22714
law 22797
subst 22717 22713 22624 22796 22798
+ 20565 1
+ 13057 14344
= 22800 22801
spec 16776 12930 16777
spec 22802 22210 22803
subst 22618 22714 22625 22799 22804
subst 22618 22625 22524 22712 22805
refl 22614
law 22807
subst 22617 22613 22524 22806 22808
+ 20566 1
+ 13056 22800
= 22810 22811
spec 16791 20553 16792
spec 22812 22210 22813
subst 22518 22614 22525 22809 22814
subst 22518 22525 22424 22612 22815
refl 22514
law 22817
subst 22517 22513 22424 22816 22818
+ 20567 1
+ 13054 22810
= 22820 22821
spec 16806 20554 16807
spec 22822 22210 22823
subst 22418 22514 22425 22819 22824
subst 22418 22425 22324 22512 22825
refl 22414
law 22827
subst 22417 22413 22324 22826 22828
+ 20568 1
+ 13053 22820
= 22830 22831
spec 16821 20555 16822
spec 22832 22210 22833
subst 22318 22414 22325 22829 22834
subst 22318 22325 22224 22412 22835
refl 22314
law 22837
subst 22317 22313 22224 22836 22838
+ 20569 1
+ 13052 22830
= 22840 22841
spec 16836 20556 16837
spec 22842 22210 22843
subst 22218 22314 22225 22839 22844
subst 22218 22225 20563 22312 22845
+ 20557 2390
+ 20569 12994
= 22848 22840
= 12994 1
+ 12913 12915
+ 12907 22851
+ 12905 22852
+ 12901 22853
+ 12895 22854
* 22855 1
+ 12939 803
+ 12937 22857
+ 12935 22858
+ 13046 22859
+ 12905 22860
* 22861 5
= 22862 1
* 12895 1
* 22854 1
+ 22864 22865
* 12905 5
* 22860 5
+ 22867 22868
= 22869 1
+ 12896 22865
+ 12924 22868
= 22872 13122
= 22868 1
* 22853 1
+ 19918 22875
* 13046 5
* 22859 5
+ 22877 22878
= 22879 1
+ 12902 22875
+ 13047 22878
= 22882 13175
= 22878 1
* 12905 1
* 22852 1
+ 22885 22886
* 12935 5
* 22858 5
+ 22888 22889
= 22890 1
+ 12906 22886
+ 13048 22889
= 22893 13225
= 22889 1
* 12907 1
* 22851 1
+ 22896 22897
* 12937 5
* 22857 5
+ 22899 22900
= 22901 1
+ 12908 22897
+ 13049 22900
= 22904 13281
= 22900 1
* 12913 1
* 12915 1
+ 22907 22908
* 12939 5
* 803 5
+ 22910 22911
= 22912 1
+ 12914 22908
+ 13050 22911
= 22915 13356
= 22911 1
* 386 851
* 375 850
= 22919 1
* 18473 375
* 843 1
* 5 1895
= 22922 22923
spec 82 386 18757
spec 22924 375 22925
* 1978 375
* 1902 371
= 22928 842
refl 22927
law 22930
subst 22929 1978 18473 19080 22931
= 1 22928
* 1902 1
* 375 56
= 22934 22935
all 19382
spec 83 386 2542
spec 22937 1 22938
spec 22936 375 22939
subst 22933 22927 22918 22940 22931
subst 22920 22927 22921 22932 22941
subst 22920 22921 12916 22926 22942
* 386 1895
* 375 1894
= 22945 1895
refl 22944
law 22947
subst 22946 1895 851 19375 22948
* 803 1
* 375 1903
= 22950 22951
spec 22937 375 22938
spec 22952 1 22953
subst 22917 22944 22918 22949 22954
subst 22917 22918 12916 22943 22955
refl 22914
law 22957
subst 22916 22908 12916 22956 22958
+ 1 22911
= 22912 22960
= 22910 1
* 390 842
* 386 869
= 22964 1
* 18619 371
* 19115 1
* 5 1978
= 22967 22968
spec 82 390 18757
spec 22969 371 22970
* 1969 371
* 1968 374
= 22973 860
refl 22972
law 22975
subst 22974 1969 18619 19681 22976
= 1 22973
* 1968 1
* 386 56
= 22979 22980
all 22936
spec 83 390 2542
spec 22982 1 22983
spec 22981 371 22984
subst 22978 22972 22963 22985 22976
subst 22965 22972 22966 22977 22986
subst 22965 22966 12914 22971 22987
* 390 1903
* 386 1908
= 22990 1978
refl 22989
law 22992
subst 22991 1903 842 18763 22993
* 12939 1
* 386 1915
= 22995 22996
spec 22982 371 22983
spec 22997 1 22998
subst 22962 22989 22963 22994 22999
subst 22962 22963 12914 22988 23000
refl 22909
law 23002
subst 22961 22907 12914 23001 23003
subst 22913 22914 22206 22959 23004
* 22857 1
+ 22995 22950
= 23006 23007
+ 829 5
* 23009 1
* 829 1
+ 23011 56
= 23010 23012
all 23013
spec 77 12913 2542
spec 23014 12915 23015
spec 23008 1 23016
subst 22906 22909 22206 23005 23017
refl 22903
law 23019
subst 22905 22897 22206 23018 23020
+ 1 22900
= 22901 23022
= 22899 1
* 387 860
* 390 859
= 23026 1
* 18572 374
* 18475 1
* 5 1969
= 23029 23030
spec 82 387 18757
spec 23031 374 23032
* 1958 374
* 1977 370
= 23035 868
refl 23034
law 23037
subst 23036 1958 18572 19620 23038
= 1 23035
* 1977 1
* 390 56
= 23041 23042
all 22981
spec 83 387 2542
spec 23044 1 23045
spec 23043 374 23046
subst 23040 23034 23025 23047 23038
subst 23027 23034 23028 23039 23048
subst 23027 23028 12908 23033 23049
* 387 1915
* 390 1914
= 23052 1969
refl 23051
law 23054
subst 23053 1915 860 20059 23055
* 12937 1
* 390 1909
= 23057 23058
spec 23044 374 23045
spec 23059 1 23060
subst 23024 23051 23025 23056 23061
subst 23024 23025 12908 23050 23062
refl 22898
law 23064
subst 23023 22896 12908 23063 23065
subst 22902 22903 22207 23021 23066
* 22858 1
+ 23057 23006
= 23068 23069
+ 13065 5
* 23071 1
* 13065 1
+ 23073 56
= 23072 23074
all 23075
spec 77 12907 2542
spec 23076 22851 23077
spec 23070 1 23078
subst 22895 22898 22207 23067 23079
refl 22892
law 23081
subst 22894 22886 22207 23080 23082
+ 1 22889
= 22890 23084
= 22888 1
* 387 842
* 390 869
= 23088 1
* 18572 371
spec 23031 371 23032
* 1958 371
* 1977 374
= 23093 860
refl 23092
law 23095
subst 23094 1958 18572 19620 23096
= 1 23093
spec 23043 371 23046
subst 23098 23092 23087 23099 23096
subst 23089 23092 23090 23097 23100
subst 23089 23090 12906 23091 23101
* 387 1903
* 390 1908
= 23104 1969
refl 23103
law 23106
subst 23105 1903 842 18763 23107
* 12935 1
* 390 1915
= 23109 23110
spec 23044 371 23045
spec 23111 1 23112
subst 23086 23103 23087 23108 23113
subst 23086 23087 12906 23102 23114
refl 22887
law 23116
subst 23085 22885 12906 23115 23117
subst 22891 22892 22208 23083 23118
* 22859 1
+ 23109 23068
= 23120 23121
+ 12941 5
* 23123 1
* 12941 1
+ 23125 56
= 23124 23126
all 23127
spec 77 12905 2542
spec 23128 22852 23129
spec 23122 1 23130
subst 22884 22887 22208 23119 23131
refl 22881
law 23133
subst 22883 22875 22208 23132 23134
+ 1 22878
= 22879 23136
= 22877 1
* 391 868
* 387 971
= 23140 1
* 18472 370
* 18474 1
* 5 1958
= 23143 23144
spec 82 391 18757
spec 23145 370 23146
* 1963 370
* 1962 689
= 23149 979
refl 23148
law 23151
subst 23150 1963 18472 19015 23152
= 1 23149
all 23043
spec 83 391 2542
spec 23155 1 23156
spec 18565 370 23157
subst 23154 23148 23139 23158 23152
subst 23141 23148 23142 23153 23159
subst 23141 23142 12902 23147 23160
* 387 690
= 23162 1958
refl 19919
law 23164
subst 23163 1909 868 20400 23165
* 13046 1
* 387 700
= 23167 23168
spec 23155 370 23156
spec 23169 1 23170
subst 23138 19919 23139 23166 23171
subst 23138 23139 12902 23161 23172
refl 22876
law 23174
subst 23137 19918 12902 23173 23175
subst 22880 22881 22209 23135 23176
* 22860 1
+ 23167 23120
= 23178 23179
+ 13178 5
* 23181 1
* 13178 1
+ 23183 56
= 23182 23184
all 23185
spec 77 12901 2542
spec 23186 22853 23187
spec 23180 1 23188
subst 22874 22876 22209 23177 23189
refl 22871
law 23191
subst 22873 22865 22209 23190 23192
+ 1 22868
= 22869 23194
= 22867 1
* 391 851
* 387 850
= 23198 1
* 18472 375
spec 23145 375 23146
* 1963 375
* 1962 371
= 23203 842
refl 23202
law 23205
subst 23204 1963 18472 19015 23206
= 1 23203
spec 18565 375 23157
subst 23208 23202 23197 23209 23206
subst 23199 23202 23200 23207 23210
subst 23199 23200 12896 23201 23211
* 391 1895
* 387 1894
= 23214 1958
refl 23213
law 23216
subst 23215 1895 851 19375 23217
= 22885 23103
spec 23155 375 23156
spec 23219 1 23220
subst 23196 23213 23197 23218 23221
subst 23196 23197 12896 23212 23222
refl 22866
law 23224
subst 23195 22864 12896 23223 23225
subst 22870 22871 22210 23193 23226
* 22861 1
+ 22885 23178
= 23228 23229
+ 12935 5
* 23231 1
+ 23109 56
= 23232 23233
all 23234
spec 77 12895 2542
spec 23235 22854 23236
spec 23230 1 23237
subst 22863 22866 22210 23227 23238
= 12994 61
= 12862 1
+ 12901 22852
+ 12895 12905
+ 23242 23243
+ 13046 22858
+ 12905 12935
+ 23245 23246
= 23247 1
+ 12895 22853
+ 12901 23249
+ 13046 20480
+ 13046 1
+ 12905 23252
= 23251 23253
+ 13178 8
+ 13178 1
+ 5 23256
= 23255 23257
all 23258
spec 34 12901 2542
spec 23259 12895 23260
spec 23254 22853 23261
+ 22852 23243
+ 12901 23263
+ 22858 23246
+ 13046 23265
= 23266 23252
= 23265 1
+ 12905 22851
+ 12895 23269
+ 12907 23270
+ 12935 22857
+ 12905 23272
+ 12937 23273
= 23274 1
+ 12907 23269
+ 12895 23276
+ 12937 23272
+ 12905 23278
= 23279 20480
+ 12935 1
+ 12937 23281
+ 12937 1
+ 12935 23283
= 23282 23284
+ 13065 8
+ 13065 1
+ 5 23287
= 23286 23288
all 23289
spec 34 12907 2542
spec 23290 12905 23291
spec 23285 22851 23292
refl 23277
law 23294
subst 23280 23276 22853 23293 23295
+ 12937 20480
+ 12905 23283
= 23297 23298
spec 23290 12895 23291
spec 23299 23269 23300
subst 23275 23277 23249 23296 23301
+ 22851 23243
+ 12907 23303
+ 22857 23246
+ 12937 23305
= 23306 23283
= 23305 1
+ 12905 12915
+ 12895 23309
+ 12913 23310
+ 12935 803
+ 12905 23312
+ 12939 23313
= 23314 1
+ 12913 23309
+ 12895 23316
+ 12939 23312
+ 12905 23318
= 23319 20480
+ 12939 23281
+ 12939 1
+ 12935 23322
= 23321 23323
+ 829 8
+ 829 1
+ 5 23326
= 23325 23327
all 23328
spec 34 12913 2542
spec 23329 12905 23330
spec 23324 12915 23331
refl 23317
law 23333
subst 23320 23316 23269 23332 23334
+ 12939 20480
+ 12905 23322
= 23336 23337
spec 23329 12895 23330
spec 23338 23309 23339
subst 23315 23317 23270 23335 23340
+ 12915 23243
+ 12913 23342
+ 803 23246
+ 12939 23344
= 23345 23322
= 23344 1
+ 12915 12905
+ 12895 23348
+ 803 12935
+ 12905 23350
= 23351 20480
+ 803 1
+ 1 803
= 23353 23354
spec 15 12915 2542
spec 23355 12905 23356
refl 23349
law 23358
subst 23352 23348 23309 23357 23359
+ 803 20480
+ 12905 23353
= 23361 23362
+ 830 8
+ 830 1
+ 5 23365
= 23364 23366
all 23367
spec 34 12915 2542
spec 23368 12895 23369
spec 23363 12905 23370
subst 23347 23349 23310 23360 23371
refl 23343
law 23373
subst 23346 23342 23310 23372 23374
+ 22857 1
+ 12939 23353
= 23376 23377
+ 23009 1
= 23379 23325
all 23380
spec 23 12913 2542
spec 23381 12915 23382
spec 23378 23243 23383
subst 23308 23343 23311 23375 23384
subst 23308 23311 23270 23341 23385
refl 23304
law 23387
subst 23307 23303 23270 23386 23388
+ 22858 1
+ 12937 23376
= 23390 23391
+ 23071 1
= 23393 23286
all 23394
spec 23 12907 2542
spec 23395 22851 23396
spec 23392 23243 23397
subst 23268 23304 23271 23389 23398
subst 23268 23271 23249 23302 23399
refl 23264
law 23401
subst 23267 23263 23249 23400 23402
+ 23245 1
+ 13046 23390
= 23404 23405
+ 23181 1
= 23407 23255
all 23408
spec 23 12901 2542
spec 23409 22852 23410
spec 23406 23243 23411
subst 23248 23264 23250 23403 23412
subst 23248 23250 22855 23262 23413
+ 23242 424
+ 23245 12855
= 23416 23404
= 12855 1
+ 12905 12895
+ 1 12935
= 23281 23420
spec 15 12905 2542
spec 23421 12895 23422
+ 12905 423
+ 12935 422
= 23425 23281
refl 23424
law 23427
subst 23426 423 12895 19228 23428
+ 1 422
= 12855 23430
refl 424
law 23432
subst 23431 422 12905 18602 23433
subst 23418 23424 23419 23429 23434
subst 23418 23419 23243 23423 23435
refl 23415
law 23437
subst 23417 424 23243 23436 23438
+ 1 12855
= 12862 23440
= 12861 1
+ 12901 12907
+ 23443 22851
+ 13046 12937
+ 23445 1
+ 13046 23283
= 23446 23447
spec 23409 12907 23410
spec 23448 22851 23449
+ 23443 431
+ 23445 12860
= 23452 23446
= 12860 1
+ 12915 12913
spec 23355 12913 23356
+ 12915 430
+ 803 419
= 23458 23353
refl 23457
law 23460
subst 23459 430 12913 18660 23461
+ 1 419
= 12860 23463
refl 431
law 23465
subst 23464 429 12915 19280 23466
subst 23454 23457 23455 23462 23467
subst 23454 23455 22851 23456 23468
refl 23451
law 23470
subst 23453 431 22851 23469 23471
+ 1 12860
= 12861 23473
= 12859 1
+ 12907 12901
+ 1 12937
= 23283 23477
spec 15 12907 2542
spec 23478 12901 23479
+ 12907 427
+ 12937 1751
= 23482 23283
refl 23481
law 23484
subst 23483 427 12901 20341 23485
+ 1 1751
= 12859 23487
refl 428
law 23489
subst 23488 426 12907 20001 23490
subst 23475 23481 23476 23486 23491
subst 23475 23476 23443 23480 23492
refl 432
law 23494
subst 23474 428 23443 23493 23495
subst 23442 23451 23444 23472 23496
subst 23442 23444 23242 23450 23497
refl 433
law 23499
subst 23441 432 23242 23498 23500
subst 23241 23415 23244 23439 23501
subst 23241 23244 22855 23414 23502
refl 2390
law 23504
subst 23240 433 22855 23503 23505
subst 22850 22856 22210 23239 23506
refl 22847
law 23508
subst 22849 2390 22210 23507 23509
+ 1 12994
= 12995 23511
= 12993 1
+ 12911 12917
+ 12909 23514
+ 12903 23515
+ 12899 23516
+ 12897 23517
* 23518 5
+ 12917 821
+ 13055 23520
+ 12913 23521
+ 12909 23522
+ 12907 23523
* 23524 17
= 23525 1
* 12897 5
* 23517 5
+ 23527 23528
* 12907 17
* 23523 17
+ 23530 23531
= 23532 1
+ 12920 23528
+ 13052 23531
= 23535 13556
= 23531 1
* 12899 5
* 23516 5
+ 23538 23539
* 12909 17
* 23522 17
+ 23541 23542
= 23543 1
+ 12921 23539
+ 13053 23542
= 23546 13680
= 23542 1
* 12903 5
* 23515 5
+ 23549 23550
* 12913 17
* 23521 17
+ 23552 23553
= 23554 1
+ 12923 23550
+ 13054 23553
= 23557 13814
= 23553 1
* 12909 5
* 23514 5
+ 23560 23561
* 13055 17
* 23520 17
+ 23563 23564
= 23565 1
+ 12926 23561
+ 13056 23564
= 23568 13973
= 23564 1
* 12911 5
* 12917 5
+ 23571 23572
* 12917 17
* 821 17
+ 23574 23575
= 23576 1
+ 12927 23572
+ 13057 23575
= 23579 14150
= 23575 1
* 386 850
* 375 840
= 23583 1
* 19115 371
* 857 1
* 17 1895
= 23586 23587
spec 18671 386 18672
spec 23588 371 23589
* 1968 371
* 462 374
= 23592 860
refl 23591
law 23594
subst 23593 1968 19115 19687 23595
= 1 23592
* 462 1
* 375 67
= 23598 23599
spec 22937 5 22938
spec 23600 371 23601
subst 23597 23591 23582 23602 23595
subst 23584 23591 23585 23596 23603
subst 23584 23585 12930 23590 23604
* 386 1894
* 375 1900
= 23607 1895
refl 23606
law 23609
subst 23608 1894 850 18678 23610
* 821 1
* 375 1915
= 23612 23613
spec 22937 371 22938
spec 23614 5 23615
subst 23581 23606 23582 23611 23616
subst 23581 23582 12930 23605 23617
refl 23578
law 23619
subst 23580 23572 12930 23618 23620
+ 1 23575
= 23576 23622
= 23574 1
* 390 843
* 386 865
= 23626 1
* 18475 375
* 18485 1
* 17 1978
= 23629 23630
spec 18671 390 18672
spec 23631 375 23632
* 1977 375
* 458 371
= 23635 842
refl 23634
law 23637
subst 23636 1977 18475 19088 23638
= 1 23635
* 458 1
* 386 67
= 23641 23642
spec 22982 5 22983
spec 23643 375 23644
subst 23640 23634 23625 23645 23638
subst 23627 23634 23628 23639 23646
subst 23627 23628 12927 23633 23647
* 390 1902
* 386 476
= 23650 1978
refl 23649
law 23652
subst 23651 1902 843 19293 23653
* 12917 1
* 386 1903
= 23655 23656
spec 22982 375 22983
spec 23657 5 23658
subst 23624 23649 23625 23654 23659
subst 23624 23625 12927 23648 23660
refl 23573
law 23662
subst 23623 23571 12927 23661 23663
subst 23577 23578 20553 23621 23664
* 23520 1
+ 23655 23612
= 23666 23667
+ 821 5
* 23669 1
+ 23612 56
= 23670 23671
all 23672
spec 77 12911 2542
spec 23673 12917 23674
spec 23668 5 23675
subst 23570 23573 20553 23665 23676
refl 23567
law 23678
subst 23569 23561 20553 23677 23679
+ 1 23564
= 23565 23681
= 23563 1
* 387 859
* 390 985
= 23685 1
* 18474 370
* 18484 1
* 17 1969
= 23688 23689
spec 18671 387 18672
spec 23690 370 23691
* 1962 370
* 472 689
= 23694 979
refl 23693
law 23696
subst 23695 1962 18474 19023 23697
= 1 23694
* 472 1
* 390 67
= 23700 23701
spec 23044 5 23045
spec 23702 370 23703
subst 23699 23693 23684 23704 23697
subst 23686 23693 23687 23698 23705
subst 23686 23687 12926 23692 23706
* 387 1914
* 390 709
= 23709 1969
refl 23708
law 23711
subst 23710 1914 859 20354 23712
* 13055 1
* 390 700
= 23714 23715
spec 23044 370 23045
spec 23716 5 23717
subst 23683 23708 23684 23713 23718
subst 23683 23684 12926 23707 23719
refl 23562
law 23721
subst 23682 23560 12926 23720 23722
subst 23566 23567 20554 23680 23723
* 23521 1
+ 23714 23666
= 23725 23726
+ 13976 5
* 23728 1
* 13976 1
+ 23730 56
= 23729 23731
all 23732
spec 77 12909 2542
spec 23733 23514 23734
spec 23727 5 23735
subst 23559 23562 20554 23724 23736
refl 23556
law 23738
subst 23558 23550 20554 23737 23739
+ 1 23553
= 23554 23741
= 23552 1
* 387 843
* 390 865
= 23745 1
* 18474 375
spec 23690 375 23691
* 1962 375
* 472 371
= 23750 842
refl 23749
law 23752
subst 23751 1962 18474 19023 23753
= 1 23750
spec 23702 375 23703
subst 23755 23749 23744 23756 23753
subst 23746 23749 23747 23754 23757
subst 23746 23747 12923 23748 23758
* 387 1902
* 390 476
= 23761 1969
refl 23760
law 23763
subst 23762 1902 843 19293 23764
= 22907 22989
spec 23044 375 23045
spec 23766 5 23767
subst 23743 23760 23744 23765 23768
subst 23743 23744 12923 23759 23769
refl 23551
law 23771
subst 23742 23549 12923 23770 23772
subst 23555 23556 20555 23740 23773
* 23522 1
+ 22907 23725
= 23775 23776
+ 12939 5
* 23778 1
+ 22995 56
= 23779 23780
all 23781
spec 77 12903 2542
spec 23782 23515 23783
spec 23777 5 23784
subst 23548 23551 20555 23774 23785
refl 23545
law 23787
subst 23547 23539 20555 23786 23788
+ 1 23542
= 23543 23790
= 23541 1
* 391 869
* 387 847
= 23794 1
* 19114 374
* 18476 1
* 17 1958
= 23797 23798
spec 18671 391 18672
spec 23799 374 23800
* 1957 374
* 1981 370
= 23803 868
refl 23802
law 23805
subst 23804 1957 19114 19626 23806
= 1 23803
* 1981 1
* 387 67
= 23809 23810
spec 23155 5 23156
spec 23811 374 23812
subst 23808 23802 23793 23813 23806
subst 23795 23802 23796 23807 23814
subst 23795 23796 12921 23801 23815
* 391 1908
* 387 1892
= 23818 1958
refl 23817
law 23820
subst 23819 1908 869 20013 23821
* 12909 1
* 387 1909
= 23823 23824
spec 23155 374 23156
spec 23825 5 23826
subst 23792 23817 23793 23822 23827
subst 23792 23793 12921 23816 23828
refl 23540
law 23830
subst 23791 23538 12921 23829 23831
subst 23544 23545 20556 23789 23832
* 23523 1
+ 23823 23775
= 23834 23835
+ 13055 5
* 23837 1
+ 23714 56
= 23838 23839
all 23840
spec 77 12899 2542
spec 23841 23516 23842
spec 23836 5 23843
subst 23537 23540 20556 23833 23844
refl 23534
law 23846
subst 23536 23528 20556 23845 23847
+ 1 23531
= 23532 23849
= 23530 1
* 391 850
* 387 840
= 23853 1
* 19114 371
spec 23799 371 23800
* 1957 371
* 1981 374
= 23858 860
refl 23857
law 23860
subst 23859 1957 19114 19626 23861
= 1 23858
spec 23811 371 23812
subst 23863 23857 23852 23864 23861
subst 23854 23857 23855 23862 23865
subst 23854 23855 12920 23856 23866
* 391 1894
* 387 1900
= 23869 1958
refl 23868
law 23871
subst 23870 1894 850 18678 23872
= 22896 23051
spec 23155 371 23156
spec 23874 5 23875
subst 23851 23868 23852 23873 23876
subst 23851 23852 12920 23867 23877
refl 23529
law 23879
subst 23850 23527 12920 23878 23880
subst 23533 23534 20557 23848 23881
* 23524 1
+ 22896 23834
= 23883 23884
+ 12937 5
* 23886 1
+ 23057 56
= 23887 23888
all 23889
spec 77 12897 2542
spec 23890 23517 23891
spec 23885 5 23892
subst 23526 23529 20557 23882 23893
* 1 17
= 12993 23895
= 12867 1
+ 12899 23515
+ 12897 12903
+ 23898 23899
+ 12909 23521
+ 12907 12913
+ 23901 23902
= 23903 1
+ 12897 23516
+ 12899 23905
+ 12907 1
+ 12909 23907
+ 12909 1
+ 12907 23909
= 23908 23910
+ 13055 8
+ 13055 1
+ 5 23913
= 23912 23914
all 23915
spec 34 12899 2542
spec 23916 12897 23917
spec 23911 23516 23918
+ 23515 23899
+ 12899 23920
+ 23521 23902
+ 12909 23922
= 23923 23909
= 23922 1
+ 12903 23514
+ 12897 23926
+ 12909 23927
+ 12913 23520
+ 12907 23929
+ 13055 23930
= 23931 1
+ 12909 23926
+ 12897 23933
+ 13055 23929
+ 12907 23935
= 23936 23907
+ 12913 1
+ 13055 23938
+ 12913 23913
= 23939 23940
+ 13976 8
+ 13976 1
+ 5 23943
= 23942 23944
all 23945
spec 34 12909 2542
spec 23946 12903 23947
spec 23941 23514 23948
refl 23934
law 23950
subst 23937 23933 23516 23949 23951
+ 13055 23907
+ 12907 23913
= 23953 23954
spec 23946 12897 23947
spec 23955 23926 23956
subst 23932 23934 23905 23952 23957
+ 23514 23899
+ 12909 23959
+ 23520 23902
+ 13055 23961
= 23962 23913
= 23961 1
+ 12903 12917
+ 12897 23965
+ 12911 23966
+ 12913 821
+ 12907 23968
+ 12917 23969
= 23970 1
+ 12911 23965
+ 12897 23972
+ 12917 23968
+ 12907 23974
= 23975 23907
+ 12917 23938
+ 12917 1
+ 12913 23978
= 23977 23979
+ 821 8
+ 821 1
+ 5 23982
= 23981 23983
all 23984
spec 34 12911 2542
spec 23985 12903 23986
spec 23980 12917 23987
refl 23973
law 23989
subst 23976 23972 23926 23988 23990
+ 12917 23907
+ 12907 23978
= 23992 23993
spec 23985 12897 23986
spec 23994 23965 23995
subst 23971 23973 23927 23991 23996
+ 12917 23899
+ 12911 23998
+ 821 23902
+ 12917 24000
= 24001 23978
= 24000 1
+ 12917 12903
+ 12897 24004
+ 821 12913
+ 12907 24006
= 24007 23907
+ 1 821
= 23982 24009
spec 15 12917 2542
spec 24010 12903 24011
refl 24005
law 24013
subst 24008 24004 23965 24012 24014
+ 821 23907
+ 12907 23982
= 24016 24017
+ 820 8
+ 820 1
+ 5 24020
= 24019 24021
all 24022
spec 34 12917 2542
spec 24023 12897 24024
spec 24018 12903 24025
subst 24003 24005 23966 24015 24026
refl 23999
law 24028
subst 24002 23998 23966 24027 24029
+ 23520 1
+ 12917 23982
= 24031 24032
+ 23669 1
= 24034 23981
all 24035
spec 23 12911 2542
spec 24036 12917 24037
spec 24033 23899 24038
subst 23964 23999 23967 24030 24039
subst 23964 23967 23927 23997 24040
refl 23960
law 24042
subst 23963 23959 23927 24041 24043
+ 23521 1
+ 13055 24031
= 24045 24046
+ 23728 1
= 24048 23942
all 24049
spec 23 12909 2542
spec 24050 23514 24051
spec 24047 23899 24052
subst 23925 23960 23928 24044 24053
subst 23925 23928 23905 23958 24054
refl 23921
law 24056
subst 23924 23920 23905 24055 24057
+ 23901 1
+ 12909 24045
= 24059 24060
+ 23837 1
= 24062 23912
all 24063
spec 23 12899 2542
spec 24064 23515 24065
spec 24061 23899 24066
subst 23904 23921 23906 24058 24067
subst 23904 23906 23518 23919 24068
+ 23898 407
+ 23901 12851
= 24071 24059
= 12851 1
+ 12903 12897
+ 1 12913
= 23938 24075
spec 15 12903 2542
spec 24076 12897 24077
+ 12903 406
+ 12913 426
= 24080 23938
refl 24079
law 24082
subst 24081 406 12897 18555 24083
+ 1 426
= 12851 24085
refl 407
law 24087
subst 24086 405 12903 19190 24088
subst 24073 24079 24074 24084 24089
subst 24073 24074 23899 24078 24090
refl 24070
law 24092
subst 24072 407 23899 24091 24093
+ 1 12851
= 12867 24095
= 12866 1
+ 12899 12909
+ 24098 23514
+ 12909 13055
+ 24100 1
+ 12909 23913
= 24101 24102
spec 24064 12909 24065
spec 24103 23514 24104
+ 24098 414
+ 24100 12865
= 24107 24101
= 12865 1
+ 12917 12911
spec 24010 12911 24011
+ 12917 413
+ 821 412
= 24113 23982
refl 24112
law 24115
subst 24114 413 12911 19362 24116
+ 1 412
= 12865 24118
refl 414
law 24120
subst 24119 412 12917 18749 24121
subst 24109 24112 24110 24117 24122
subst 24109 24110 23514 24111 24123
refl 24106
law 24125
subst 24108 414 23514 24124 24126
+ 1 12865
= 12866 24128
= 12864 1
+ 12909 12899
+ 1 13055
= 23913 24132
spec 15 12909 2542
spec 24133 12899 24134
+ 12909 410
+ 13055 409
= 24137 23913
refl 24136
law 24139
subst 24138 410 12899 20046 24140
+ 1 409
= 12864 24142
refl 411
law 24144
subst 24143 409 12909 20387 24145
subst 24130 24136 24131 24141 24146
subst 24130 24131 24098 24135 24147
refl 415
law 24149
subst 24129 411 24098 24148 24150
subst 24097 24106 24099 24127 24151
subst 24097 24099 23898 24105 24152
refl 416
law 24154
subst 24096 415 23898 24153 24155
subst 23897 24070 23900 24094 24156
subst 23897 23900 23518 24069 24157
refl 2389
law 24159
subst 23896 416 23518 24158 24160
subst 23513 23519 20557 23894 24161
refl 2391
law 24163
subst 23512 2389 20557 24162 24164
subst 22205 22847 22211 23510 24165
subst 22205 22211 20563 22846 24166
refl 22202
law 24168
subst 22204 2391 20563 24167 24169
+ 1 12995
= 12996 24171
= 12992 1
+ 12936 12942
+ 12933 24174
+ 12932 24175
+ 13009 24176
+ 12950 13062
+ 13060 24178
+ 13059 24179
+ 13070 24180
= 24181 1
+ 12942 13008
+ 12936 24183
+ 12933 24184
+ 12932 24185
+ 12943 24186
+ 13062 13069
+ 12950 24188
+ 13060 24189
+ 13059 24190
+ 13063 24191
= 24192 1
+ 12943 24185
+ 12932 24194
+ 13063 24190
+ 13059 24196
= 24197 14563
= 24196 1
+ 12943 24184
+ 12933 24200
+ 13063 24189
+ 13060 24202
= 24203 14790
= 24202 1
+ 12943 24183
+ 12936 24206
+ 13063 24188
+ 12950 24208
= 24209 15026
+ 13063 15287
+ 13062 15566
= 24211 24212
spec 15574 12942 15575
spec 24213 13008 24214
refl 24207
law 24216
subst 24210 24206 13010 24215 24217
+ 13063 15026
+ 12950 15566
= 24219 24220
spec 15574 12936 15575
spec 24221 24183 24222
subst 24205 24207 13011 24218 24223
refl 24201
law 24225
subst 24204 24200 13011 24224 24226
+ 13063 14790
+ 13060 15566
= 24228 24229
spec 15574 12933 15575
spec 24230 24184 24231
subst 24199 24201 13012 24227 24232
refl 24195
law 24234
subst 24198 24194 13012 24233 24235
+ 13063 14563
+ 13059 15566
= 24237 24238
spec 15574 12932 15575
spec 24239 24185 24240
subst 24193 24195 13013 24236 24241
+ 13008 24176
+ 12943 24243
+ 13069 24180
+ 13063 24245
= 24246 15566
= 24245 1
+ 12942 13007
+ 12936 24249
+ 12933 24250
+ 12932 24251
+ 12946 24252
+ 13062 13068
+ 12950 24254
+ 13060 24255
+ 13059 24256
+ 13064 24257
= 24258 1
+ 12946 24251
+ 12932 24260
+ 13064 24256
+ 13059 24262
= 24263 14563
= 24262 1
+ 12946 24250
+ 12933 24266
+ 13064 24255
+ 13060 24268
= 24269 14790
= 24268 1
+ 12946 24249
+ 12936 24272
+ 13064 24254
+ 12950 24274
= 24275 15026
+ 13064 15287
+ 13062 15862
= 24277 24278
spec 15870 12942 15871
spec 24279 13007 24280
refl 24273
law 24282
subst 24276 24272 24183 24281 24283
+ 13064 15026
+ 12950 15862
= 24285 24286
spec 15870 12936 15871
spec 24287 24249 24288
subst 24271 24273 24184 24284 24289
refl 24267
law 24291
subst 24270 24266 24184 24290 24292
+ 13064 14790
+ 13060 15862
= 24294 24295
spec 15870 12933 15871
spec 24296 24250 24297
subst 24265 24267 24185 24293 24298
refl 24261
law 24300
subst 24264 24260 24185 24299 24301
+ 13064 14563
+ 13059 15862
= 24303 24304
spec 15870 12932 15871
spec 24305 24251 24306
subst 24259 24261 24186 24302 24307
+ 13007 24176
+ 12946 24309
+ 13068 24180
+ 13064 24311
= 24312 15862
= 24311 1
+ 12942 12949
+ 12936 24315
+ 12933 24316
+ 12932 24317
+ 12948 24318
+ 13062 13067
+ 12950 24320
+ 13060 24321
+ 13059 24322
+ 13066 24323
= 24324 1
+ 12948 24317
+ 12932 24326
+ 13066 24322
+ 13059 24328
= 24329 14563
= 24328 1
+ 12948 24316
+ 12933 24332
+ 13066 24321
+ 13060 24334
= 24335 14790
= 24334 1
+ 12948 24315
+ 12936 24338
+ 13066 24320
+ 12950 24340
= 24341 15026
+ 13066 15287
+ 13062 16183
= 24343 24344
spec 16192 12942 16193
spec 24345 12949 24346
refl 24339
law 24348
subst 24342 24338 24249 24347 24349
+ 13066 15026
+ 12950 16183
= 24351 24352
spec 16192 12936 16193
spec 24353 24315 24354
subst 24337 24339 24250 24350 24355
refl 24333
law 24357
subst 24336 24332 24250 24356 24358
+ 13066 14790
+ 13060 16183
= 24360 24361
spec 16192 12933 16193
spec 24362 24316 24363
subst 24331 24333 24251 24359 24364
refl 24327
law 24366
subst 24330 24326 24251 24365 24367
+ 13066 14563
+ 13059 16183
= 24369 24370
spec 16192 12932 16193
spec 24371 24317 24372
subst 24325 24327 24252 24368 24373
+ 12949 24176
+ 12948 24375
+ 13067 24180
+ 13066 24377
= 24378 16183
= 24377 1
+ 12949 24175
+ 12932 24381
+ 13067 24179
+ 13059 24383
= 24384 14563
= 24383 1
+ 12949 24174
+ 12933 24387
+ 13067 24178
+ 13060 24389
= 24390 14790
= 24389 1
+ 12949 12942
+ 12936 24393
+ 13067 13062
+ 12950 24395
= 24396 15026
spec 22058 12942 22059
refl 24394
law 24399
subst 24397 24393 24315 24398 24400
+ 13067 15026
+ 12950 16472
= 24402 24403
spec 16481 12936 16482
spec 24404 12942 24405
subst 24392 24394 24316 24401 24406
refl 24388
law 24408
subst 24391 24387 24316 24407 24409
+ 13067 14790
+ 13060 16472
= 24411 24412
spec 16481 12933 16482
spec 24413 24174 24414
subst 24386 24388 24317 24410 24415
refl 24382
law 24417
subst 24385 24381 24317 24416 24418
+ 13067 14563
+ 13059 16472
= 24420 24421
spec 16481 12932 16482
spec 24422 24175 24423
subst 24380 24382 24318 24419 24424
refl 24376
law 24426
subst 24379 24375 24318 24425 24427
spec 16652 24176 16658
subst 24314 24376 24319 24428 24429
subst 24314 24319 24252 24374 24430
refl 24310
law 24432
subst 24313 24309 24252 24431 24433
spec 16667 24176 16673
subst 24248 24310 24253 24434 24435
subst 24248 24253 24186 24308 24436
refl 24244
law 24438
subst 24247 24243 24186 24437 24439
spec 16682 24176 16688
subst 24182 24244 24187 24440 24441
subst 24182 24187 13013 24242 24442
+ 13009 2387
+ 13070 12991
= 24445 16680
= 12991 1
+ 12935 12941
+ 12903 24448
+ 12897 24449
* 24450 17
+ 12941 13061
+ 12913 24452
+ 12907 24453
* 24454 94
= 24455 1
* 12897 17
* 24449 17
+ 24457 24458
* 12907 94
* 24453 94
+ 24460 24461
= 24462 1
+ 12932 24458
+ 13059 24461
= 24465 14563
= 24461 1
* 12903 17
* 24448 17
+ 24468 24469
* 12913 94
* 24452 94
+ 24471 24472
= 24473 1
+ 12933 24469
+ 13060 24472
= 24476 14790
= 24472 1
* 12935 17
* 12941 17
+ 24479 24480
* 12941 94
* 13061 94
+ 24482 24483
= 24484 1
+ 12936 24480
+ 12950 24483
= 24487 15026
= 24483 1
* 386 847
* 375 994
= 24491 1
* 18485 370
* 866 1
* 94 1895
= 24494 24495
spec 18613 386 18614
spec 24496 370 24497
* 458 370
* 475 689
= 24500 979
refl 24499
law 24502
subst 24501 458 18485 20175 24503
= 1 24500
* 475 1
* 375 2098
= 24506 24507
spec 22937 17 22938
spec 24508 370 24509
subst 24505 24499 24490 24510 24503
subst 24492 24499 24493 24504 24511
subst 24492 24493 12942 24498 24512
* 386 1892
* 375 717
= 24515 1895
refl 24514
law 24517
subst 24516 1892 847 20302 24518
* 13061 1
* 375 700
= 24520 24521
spec 22937 370 22938
spec 24522 17 24523
subst 24489 24514 24490 24519 24524
subst 24489 24490 12942 24513 24525
refl 24486
law 24527
subst 24488 24480 12942 24526 24528
+ 1 24483
= 24484 24530
= 24482 1
* 390 840
* 386 839
= 24534 1
* 18484 374
* 20202 1
* 94 1978
= 24537 24538
spec 18613 390 18614
spec 24539 374 24540
* 472 374
* 471 370
= 24543 868
refl 24542
law 24545
subst 24544 472 18484 20516 24546
= 1 24543
* 471 1
* 386 2098
= 24549 24550
spec 22982 17 22983
spec 24551 374 24552
subst 24548 24542 24533 24553 24546
subst 24535 24542 24536 24547 24554
subst 24535 24536 12936 24541 24555
* 390 1900
* 386 1899
= 24558 1978
refl 24557
law 24560
subst 24559 1900 840 19964 24561
* 386 1909
= 23125 24563
spec 22982 374 22983
spec 24564 17 24565
subst 24532 24557 24533 24562 24566
subst 24532 24533 12936 24556 24567
refl 24481
law 24569
subst 24531 24479 12936 24568 24570
subst 24485 24486 24174 24529 24571
* 24452 1
+ 23125 24520
= 24573 24574
+ 13061 5
* 24576 1
+ 24520 56
= 24577 24578
all 24579
spec 77 12935 2542
spec 24580 12941 24581
spec 24575 17 24582
subst 24478 24481 24174 24572 24583
refl 24475
law 24585
subst 24477 24469 24174 24584 24586
+ 1 24472
= 24473 24588
= 24471 1
* 387 857
* 390 856
= 24592 1
* 18476 375
* 18486 1
* 94 1969
= 24595 24596
spec 18613 387 18614
spec 24597 375 24598
* 1981 375
* 457 371
= 24601 842
refl 24600
law 24603
subst 24602 1981 18476 19052 24604
= 1 24601
* 457 1
* 390 2098
= 24607 24608
spec 23044 17 23045
spec 24609 375 24610
subst 24606 24600 24591 24611 24604
subst 24593 24600 24594 24605 24612
subst 24593 24594 12933 24599 24613
* 387 462
* 390 461
= 24616 1969
refl 24615
law 24618
subst 24617 462 857 19241 24619
spec 23766 17 23767
subst 24590 24615 24591 24620 24621
subst 24590 24591 12933 24614 24622
refl 24470
law 24624
subst 24589 24468 12933 24623 24625
subst 24474 24475 24175 24587 24626
* 24453 1
+ 22907 24573
= 24628 24629
spec 23782 24448 23783
spec 24630 17 24631
subst 24467 24470 24175 24627 24632
refl 24464
law 24634
subst 24466 24458 24175 24633 24635
+ 1 24461
= 24462 24637
= 24460 1
* 391 865
* 387 848
= 24641 1
* 19116 371
* 19117 1
* 94 1958
= 24644 24645
spec 18613 391 18614
spec 24646 371 24647
* 1972 371
* 1971 374
= 24650 860
refl 24649
law 24652
subst 24651 1972 19116 19655 24653
= 1 24650
* 1971 1
* 387 2098
= 24656 24657
spec 23155 17 23156
spec 24658 371 24659
subst 24655 24649 24640 24660 24653
subst 24642 24649 24643 24654 24661
subst 24642 24643 12932 24648 24662
* 391 476
* 387 1891
= 24665 1958
refl 24664
law 24667
subst 24666 476 865 18621 24668
spec 23874 17 23875
subst 24639 24664 24640 24669 24670
subst 24639 24640 12932 24663 24671
refl 24459
law 24673
subst 24638 24457 12932 24672 24674
subst 24463 24464 24176 24636 24675
* 24454 1
+ 22896 24628
= 24677 24678
spec 23890 24449 23891
spec 24679 17 24680
subst 24456 24459 24176 24676 24681
* 1 94
= 12991 24683
= 12852 1
+ 24448 23899
+ 24452 23902
= 24687 1
+ 12903 12941
+ 12897 24689
+ 12935 24690
+ 12913 13061
+ 12907 24692
+ 12941 24693
= 24694 1
+ 12935 24689
+ 12897 24696
+ 12941 24692
+ 12907 24698
= 24699 23907
+ 12941 23938
+ 12941 1
+ 12913 24702
= 24701 24703
+ 13061 8
+ 13061 1
+ 5 24706
= 24705 24707
all 24708
spec 34 12935 2542
spec 24709 12903 24710
spec 24704 12941 24711
refl 24697
law 24713
subst 24700 24696 24449 24712 24714
+ 12941 23907
+ 12907 24702
= 24716 24717
spec 24709 12897 24710
spec 24718 24689 24719
subst 24695 24697 24450 24715 24720
+ 12941 23899
+ 12935 24722
+ 13061 23902
+ 12941 24724
= 24725 24702
= 24724 1
+ 12941 12903
+ 12897 24728
+ 13061 12913
+ 12907 24730
= 24731 23907
+ 1 13061
= 24706 24733
spec 15 12941 2542
spec 24734 12903 24735
refl 24729
law 24737
subst 24732 24728 24689 24736 24738
+ 13061 23907
+ 12907 24706
= 24740 24741
+ 15290 8
+ 15290 1
+ 5 24744
= 24743 24745
all 24746
spec 34 12941 2542
spec 24747 12897 24748
spec 24742 12903 24749
subst 24727 24729 24690 24739 24750
refl 24723
law 24752
subst 24726 24722 24690 24751 24753
+ 24452 1
+ 12941 24706
= 24755 24756
+ 24576 1
= 24758 24705
all 24759
spec 23 12935 2542
spec 24760 12941 24761
spec 24757 23899 24762
subst 24688 24723 24691 24754 24763
subst 24688 24691 24450 24721 24764
+ 24448 407
+ 24452 12851
= 24767 24755
refl 24766
law 24769
subst 24768 407 23899 24091 24770
= 12852 24095
= 12850 1
+ 12941 12935
spec 24734 12935 24735
+ 12941 403
+ 13061 402
= 24777 24706
refl 24776
law 24779
subst 24778 403 12935 19913 24780
+ 1 402
= 12850 24782
refl 404
law 24784
subst 24783 402 12941 20249 24785
subst 24773 24776 24774 24781 24786
subst 24773 24774 24448 24775 24787
refl 408
law 24789
subst 24772 404 24448 24788 24790
subst 24685 24766 24686 24771 24791
subst 24685 24686 24450 24765 24792
refl 2387
law 24794
subst 24684 408 24450 24793 24795
subst 24447 24451 24176 24682 24796
refl 24444
law 24798
subst 24446 2387 24176 24797 24799
+ 1 12991
= 12992 24801
= 12990 1
+ 12937 12939
+ 12905 24804
+ 12895 24805
* 24806 94
+ 13065 829
+ 12935 24808
+ 12905 24809
* 24810 391
= 24811 1
* 12895 94
* 24805 94
+ 24813 24814
* 12905 391
* 24809 391
+ 24816 24817
= 24818 1
+ 12943 24814
+ 13063 24817
= 24821 15566
= 24817 1
* 12905 94
* 24804 94
+ 24824 24825
* 12935 391
* 24808 391
+ 24827 24828
= 24829 1
+ 12946 24825
+ 13064 24828
= 24832 15862
= 24828 1
* 12937 94
* 12939 94
+ 24835 24836
* 13065 391
* 829 391
+ 24838 24839
= 24840 1
+ 12948 24836
+ 13066 24839
= 24843 16183
= 24839 1
* 386 848
* 375 12901
= 24847 1
* 20202 374
= 22864 23213
spec 18566 386 18567
spec 24850 374 24851
* 471 374
* 423 370
= 24854 868
refl 24853
law 24856
subst 24855 471 20202 20522 24857
= 1 24854
* 423 1
* 375 1963
= 24860 24861
spec 22937 94 22938
spec 24862 374 24863
subst 24859 24853 24846 24864 24857
subst 24848 24853 24849 24858 24865
subst 24848 24849 12949 24852 24866
* 386 1891
* 375 427
= 24869 1895
refl 24868
law 24871
subst 24870 1891 848 19925 24872
* 375 1909
= 23011 24874
spec 22937 374 22938
spec 24875 94 24876
subst 24845 24868 24846 24873 24877
subst 24845 24846 12949 24867 24878
refl 24842
law 24880
subst 24844 24836 12949 24879 24881
+ 1 24839
= 24840 24883
= 24838 1
* 390 839
* 386 20254
= 24887 1
* 18486 370
* 18906 1
* 391 1978
= 24890 24891
spec 18566 390 18567
spec 24892 370 24893
* 457 370
* 479 689
= 24896 979
refl 24895
law 24898
subst 24897 457 18486 20181 24899
= 1 24896
* 479 1
* 386 1963
= 24902 24903
spec 22982 94 22983
spec 24904 370 24905
subst 24901 24895 24886 24906 24899
subst 24888 24895 24889 24900 24907
subst 24888 24889 12948 24894 24908
* 390 1899
* 386 1767
= 24911 1978
refl 24910
law 24913
subst 24912 1899 839 20263 24914
* 386 700
= 23073 24916
spec 22982 370 22983
spec 24917 94 24918
subst 24885 24910 24886 24915 24919
subst 24885 24886 12948 24909 24920
refl 24837
law 24922
subst 24884 24835 12948 24921 24923
subst 24841 24842 13007 24882 24924
* 24808 1
+ 23073 23011
= 24926 24927
+ 16186 5
* 24929 1
* 16186 1
+ 24931 56
= 24930 24932
all 24933
spec 77 12937 2542
spec 24934 12939 24935
spec 24928 94 24936
subst 24834 24837 13007 24925 24937
refl 24831
law 24939
subst 24833 24825 13007 24938 24940
+ 1 24828
= 24829 24942
= 24827 1
* 387 856
* 390 12899
= 24946 1
* 19117 371
* 19124 1
* 391 1969
= 24949 24950
spec 18566 387 18567
spec 24951 371 24952
* 1971 371
* 465 374
= 24955 860
refl 24954
law 24957
subst 24956 1971 19117 19661 24958
= 1 24955
* 465 1
* 390 1963
= 24961 24962
spec 23044 94 23045
spec 24963 371 24964
subst 24960 24954 24945 24965 24958
subst 24947 24954 24948 24959 24966
subst 24947 24948 12946 24953 24967
* 387 461
* 390 410
= 24970 1969
refl 24969
law 24972
subst 24971 461 856 18574 24973
spec 23111 94 23112
subst 24944 24969 24945 24974 24975
subst 24944 24945 12946 24968 24976
refl 24826
law 24978
subst 24943 24824 12946 24977 24979
subst 24830 24831 13008 24941 24980
* 24809 1
+ 23109 24926
= 24982 24983
spec 23128 24804 23129
spec 24984 94 24985
subst 24823 24826 13008 24981 24986
refl 24820
law 24988
subst 24822 24814 13008 24987 24989
+ 1 24817
= 24818 24991
= 24816 1
* 391 866
* 387 12897
= 24995 1
* 18477 375
* 18487 1
* 391 1958
= 24998 24999
spec 18566 391 18567
spec 25000 375 25001
* 1980 375
* 12886 371
= 25004 842
refl 25003
law 25006
subst 25005 1980 18477 19058 25007
= 1 25004
* 12886 1
* 387 1963
= 25010 25011
spec 23155 94 23156
spec 25012 375 25013
subst 25009 25003 24994 25014 25007
subst 24996 25003 24997 25008 25015
subst 24996 24997 12943 25002 25016
* 391 475
* 387 406
= 25019 1958
refl 25018
law 25021
subst 25020 475 866 19203 25022
spec 23219 94 23220
subst 24993 25018 24994 25023 25024
subst 24993 24994 12943 25017 25025
refl 24815
law 25027
subst 24992 24813 12943 25026 25028
subst 24819 24820 13009 24990 25029
* 24810 1
+ 22885 24982
= 25031 25032
spec 23235 24805 23236
spec 25033 94 25034
subst 24812 24815 13009 25030 25035
= 12990 18472
= 12856 1
+ 24804 23243
+ 24808 23246
= 25040 1
+ 12905 12939
+ 12895 25042
+ 12937 25043
+ 12935 829
+ 12905 25045
+ 13065 25046
= 25047 1
+ 12937 25042
+ 12895 25049
+ 13065 25045
+ 12905 25051
= 25052 20480
+ 13065 23281
+ 12935 23287
= 25054 25055
+ 16186 8
+ 16186 1
+ 5 25058
= 25057 25059
all 25060
spec 34 12937 2542
spec 25061 12905 25062
spec 25056 12939 25063
refl 25050
law 25065
subst 25053 25049 24805 25064 25066
+ 13065 20480
+ 12905 23287
= 25068 25069
spec 25061 12895 25062
spec 25070 25042 25071
subst 25048 25050 24806 25067 25072
+ 12939 23243
+ 12937 25074
+ 829 23246
+ 13065 25076
= 25077 23287
= 25076 1
+ 12939 12905
+ 12895 25080
+ 829 12935
+ 12905 25082
= 25083 20480
+ 1 829
= 23326 25085
spec 15 12939 2542
spec 25086 12905 25087
refl 25081
law 25089
subst 25084 25080 25042 25088 25090
+ 829 20480
+ 12905 23326
= 25092 25093
+ 16475 8
+ 16475 1
+ 5 25096
= 25095 25097
all 25098
spec 34 12939 2542
spec 25099 12895 25100
spec 25094 12905 25101
subst 25079 25081 25043 25091 25102
refl 25075
law 25104
subst 25078 25074 25043 25103 25105
+ 24808 1
+ 13065 23326
= 25107 25108
+ 24929 1
= 25110 25057
all 25111
spec 23 12937 2542
spec 25112 12939 25113
spec 25109 23243 25114
subst 25041 25075 25044 25106 25115
subst 25041 25044 24806 25073 25116
+ 24804 424
+ 24808 12855
= 25119 25107
refl 25118
law 25121
subst 25120 424 23243 23436 25122
= 12856 23440
= 12854 1
+ 12939 12937
spec 25086 12937 25087
+ 12939 420
+ 829 1799
= 25129 23326
refl 25128
law 25131
subst 25130 420 12937 20290 25132
+ 1 1799
= 12854 25134
refl 421
law 25136
subst 25135 419 12939 19952 25137
subst 25125 25128 25126 25133 25138
subst 25125 25126 24804 25127 25139
refl 425
law 25141
subst 25124 421 24804 25140 25142
subst 25038 25118 25039 25123 25143
subst 25038 25039 24806 25117 25144
refl 2386
law 25146
subst 25037 425 24806 25145 25147
subst 24803 24807 13009 25036 25148
refl 2388
law 25150
subst 24802 2386 13009 25149 25151
subst 24173 24444 24177 24800 25152
subst 24173 24177 13013 24443 25153
refl 2392
law 25155
subst 24172 2388 13013 25154 25156
subst 20552 22202 20564 24170 25157
subst 20552 20564 13025 22201 25158
refl 2400
law 25160
subst 20551 2392 13025 25159 25161
subst 13006 16932 13045 20549 25162
subst 13006 13045 12989 16931 25163
subst 13005 2400 12989 25164 25161
+ 13044 13025
+ 13115 13086
= 25167 1
+ 12896 12987
+ 12898 25169
+ 12925 13122
+ 12924 13171
= 25171 25172
+ 12938 8
+ 5 13971
= 25174 25175
all 25176
spec 34 12898 2542
spec 25177 12896 25178
spec 25173 12987 25179
+ 13043 13025
+ 12898 25181
+ 13114 13086
+ 12925 25183
= 25184 13171
= 25183 1
+ 12896 12986
+ 12900 25187
+ 12926 13122
+ 12924 13173
= 25189 25190
spec 16981 12896 16982
spec 25191 12986 25192
+ 13042 13025
+ 12900 25194
+ 13113 13086
+ 12926 25196
= 25197 13173
= 25196 1
+ 12902 12984
+ 12896 25200
+ 12904 25201
+ 13047 13161
+ 12924 25203
+ 12928 25204
= 25205 1
+ 12904 25200
+ 12896 25207
+ 12928 25203
+ 12924 25209
= 25210 13122
+ 12928 13175
+ 13047 13223
= 25212 25213
spec 18099 12902 18100
spec 25214 12984 25215
refl 25208
law 25217
subst 25211 25207 12986 25216 25218
+ 12928 13122
+ 12924 13223
= 25220 25221
spec 18099 12896 18100
spec 25222 25200 25223
subst 25206 25208 25187 25219 25224
+ 13041 13025
+ 12904 25226
+ 13112 13086
+ 12928 25228
= 25229 13223
= 25228 1
+ 12908 12981
+ 12906 25232
+ 12902 25233
+ 12896 25234
+ 12910 25235
+ 13049 13158
+ 13048 25237
+ 13047 25238
+ 12924 25239
+ 13087 25240
= 25241 1
+ 12910 25234
+ 12896 25243
+ 13087 25239
+ 12924 25245
= 25246 13122
= 25245 1
+ 12910 25233
+ 12902 25249
+ 13087 25238
+ 13047 25251
= 25252 13175
= 25251 1
+ 12910 25232
+ 12906 25255
+ 13087 25237
+ 13048 25257
= 25258 13225
+ 13087 13281
+ 13049 13352
= 25260 25261
spec 17011 12908 17012
spec 25262 12981 25263
refl 25256
law 25265
subst 25259 25255 12983 25264 25266
+ 13087 13225
+ 13048 13352
= 25268 25269
spec 17011 12906 17012
spec 25270 25232 25271
subst 25254 25256 12984 25267 25272
refl 25250
law 25274
subst 25253 25249 12984 25273 25275
+ 13087 13175
+ 13047 13352
= 25277 25278
spec 17011 12902 17012
spec 25279 25233 25280
subst 25248 25250 25200 25276 25281
refl 25244
law 25283
subst 25247 25243 25200 25282 25284
+ 13087 13122
+ 12924 13352
= 25286 25287
spec 17011 12896 17012
spec 25288 25234 25289
subst 25242 25244 25201 25285 25290
+ 13040 13025
+ 12910 25292
+ 13111 13086
+ 13087 25294
= 25295 13352
= 25294 1
+ 12908 12980
+ 12906 25298
+ 12902 25299
+ 12896 25300
+ 12912 25301
+ 13049 13157
+ 13048 25303
+ 13047 25304
+ 12924 25305
+ 12930 25306
= 25307 1
+ 12912 25300
+ 12896 25309
+ 12930 25305
+ 12924 25311
= 25312 13122
= 25311 1
+ 12912 25299
+ 12902 25315
+ 12930 25304
+ 13047 25317
= 25318 13175
= 25317 1
+ 12912 25298
+ 12906 25321
+ 12930 25303
+ 13048 25323
= 25324 13225
+ 12930 13281
+ 13049 13354
= 25326 25327
spec 18117 12908 18118
spec 25328 12980 25329
refl 25322
law 25331
subst 25325 25321 25232 25330 25332
+ 12930 13225
+ 13048 13354
= 25334 25335
spec 18117 12906 18118
spec 25336 25298 25337
subst 25320 25322 25233 25333 25338
refl 25316
law 25340
subst 25319 25315 25233 25339 25341
+ 12930 13175
+ 13047 13354
= 25343 25344
spec 18117 12902 18118
spec 25345 25299 25346
subst 25314 25316 25234 25342 25347
refl 25310
law 25349
subst 25313 25309 25234 25348 25350
+ 12930 13122
+ 12924 13354
= 25352 25353
spec 18117 12896 18118
spec 25354 25300 25355
subst 25308 25310 25235 25351 25356
+ 13039 13025
+ 12912 25358
+ 13110 13086
+ 12930 25360
= 25361 13354
= 25360 1
+ 12916 12977
+ 12914 25364
+ 12908 25365
+ 12906 25366
+ 12902 25367
+ 12896 25368
+ 12918 25369
+ 13051 13154
+ 13050 25371
+ 13049 25372
+ 13048 25373
+ 13047 25374
+ 12924 25375
+ 13088 25376
= 25377 1
+ 12918 25368
+ 12896 25379
+ 13088 25375
+ 12924 25381
= 25382 13122
= 25381 1
+ 12918 25367
+ 12902 25385
+ 13088 25374
+ 13047 25387
= 25388 13175
= 25387 1
+ 12918 25366
+ 12906 25391
+ 13088 25373
+ 13048 25393
= 25394 13225
= 25393 1
+ 12918 25365
+ 12908 25397
+ 13088 25372
+ 13049 25399
= 25400 13281
= 25399 1
+ 12918 25364
+ 12914 25403
+ 13088 25371
+ 13050 25405
= 25406 13356
+ 13088 13447
+ 13051 13552
= 25408 25409
* 17 820
+ 25411 8
+ 25411 1
+ 5 25413
= 25412 25414
all 25415
spec 34 12918 2542
spec 25416 12916 25417
spec 25410 12977 25418
refl 25404
law 25420
subst 25407 25403 12979 25419 25421
+ 13088 13356
+ 13050 13552
= 25423 25424
spec 25416 12914 25417
spec 25425 25364 25426
subst 25402 25404 12980 25422 25427
refl 25398
law 25429
subst 25401 25397 12980 25428 25430
+ 13088 13281
+ 13049 13552
= 25432 25433
spec 25416 12908 25417
spec 25434 25365 25435
subst 25396 25398 25298 25431 25436
refl 25392
law 25438
subst 25395 25391 25298 25437 25439
+ 13088 13225
+ 13048 13552
= 25441 25442
spec 25416 12906 25417
spec 25443 25366 25444
subst 25390 25392 25299 25440 25445
refl 25386
law 25447
subst 25389 25385 25299 25446 25448
+ 13088 13175
+ 13047 13552
= 25450 25451
spec 25416 12902 25417
spec 25452 25367 25453
subst 25384 25386 25300 25449 25454
refl 25380
law 25456
subst 25383 25379 25300 25455 25457
+ 13088 13122
+ 12924 13552
= 25459 25460
spec 25416 12896 25417
spec 25461 25368 25462
subst 25378 25380 25301 25458 25463
+ 13038 13025
+ 12918 25465
+ 13109 13086
+ 13088 25467
= 25468 13552
= 25467 1
+ 12916 12976
+ 12914 25471
+ 12908 25472
+ 12906 25473
+ 12902 25474
+ 12896 25475
+ 12919 25476
+ 13051 13153
+ 13050 25478
+ 13049 25479
+ 13048 25480
+ 13047 25481
+ 12924 25482
+ 12934 25483
= 25484 1
+ 12919 25475
+ 12896 25486
+ 12934 25482
+ 12924 25488
= 25489 13122
= 25488 1
+ 12919 25474
+ 12902 25492
+ 12934 25481
+ 13047 25494
= 25495 13175
= 25494 1
+ 12919 25473
+ 12906 25498
+ 12934 25480
+ 13048 25500
= 25501 13225
= 25500 1
+ 12919 25472
+ 12908 25504
+ 12934 25479
+ 13049 25506
= 25507 13281
= 25506 1
+ 12919 25471
+ 12914 25510
+ 12934 25478
+ 13050 25512
= 25513 13356
+ 12934 13447
+ 13051 13554
= 25515 25516
spec 18145 12916 18146
spec 25517 12976 25518
refl 25511
law 25520
subst 25514 25510 25364 25519 25521
+ 12934 13356
+ 13050 13554
= 25523 25524
spec 18145 12914 18146
spec 25525 25471 25526
subst 25509 25511 25365 25522 25527
refl 25505
law 25529
subst 25508 25504 25365 25528 25530
+ 12934 13281
+ 13049 13554
= 25532 25533
spec 18145 12908 18146
spec 25534 25472 25535
subst 25503 25505 25366 25531 25536
refl 25499
law 25538
subst 25502 25498 25366 25537 25539
+ 12934 13225
+ 13048 13554
= 25541 25542
spec 18145 12906 18146
spec 25543 25473 25544
subst 25497 25499 25367 25540 25545
refl 25493
law 25547
subst 25496 25492 25367 25546 25548
+ 12934 13175
+ 13047 13554
= 25550 25551
spec 18145 12902 18146
spec 25552 25474 25553
subst 25491 25493 25368 25549 25554
refl 25487
law 25556
subst 25490 25486 25368 25555 25557
+ 12934 13122
+ 12924 13554
= 25559 25560
spec 18145 12896 18146
spec 25561 25475 25562
subst 25485 25487 25369 25558 25563
+ 13037 13025
+ 12919 25565
+ 13108 13086
+ 12934 25567
= 25568 13554
= 25567 1
+ 12921 12973
+ 12920 25571
+ 12916 25572
+ 12914 25573
+ 12908 25574
+ 12906 25575
+ 12902 25576
+ 12896 25577
+ 12922 25578
+ 13053 13150
+ 13052 25580
+ 13051 25581
+ 13050 25582
+ 13049 25583
+ 13048 25584
+ 13047 25585
+ 12924 25586
+ 13089 25587
= 25588 1
+ 12922 25577
+ 12896 25590
+ 13089 25586
+ 12924 25592
= 25593 13122
= 25592 1
+ 12922 25576
+ 12902 25596
+ 13089 25585
+ 13047 25598
= 25599 13175
= 25598 1
+ 12922 25575
+ 12906 25602
+ 13089 25584
+ 13048 25604
= 25605 13225
= 25604 1
+ 12922 25574
+ 12908 25608
+ 13089 25583
+ 13049 25610
= 25611 13281
= 25610 1
+ 12922 25573
+ 12914 25614
+ 13089 25582
+ 13050 25616
= 25617 13356
= 25616 1
+ 12922 25572
+ 12916 25620
+ 13089 25581
+ 13051 25622
= 25623 13447
= 25622 1
+ 12922 25571
+ 12920 25626
+ 13089 25580
+ 13052 25628
= 25629 13556
+ 13089 13680
+ 13053 13812
= 25631 25632
spec 17074 12921 17075
spec 25633 12973 25634
refl 25627
law 25636
subst 25630 25626 12975 25635 25637
+ 13089 13556
+ 13052 13812
= 25639 25640
spec 17074 12920 17075
spec 25641 25571 25642
subst 25625 25627 12976 25638 25643
refl 25621
law 25645
subst 25624 25620 12976 25644 25646
+ 13089 13447
+ 13051 13812
= 25648 25649
spec 17074 12916 17075
spec 25650 25572 25651
subst 25619 25621 25471 25647 25652
refl 25615
law 25654
subst 25618 25614 25471 25653 25655
+ 13089 13356
+ 13050 13812
= 25657 25658
spec 17074 12914 17075
spec 25659 25573 25660
subst 25613 25615 25472 25656 25661
refl 25609
law 25663
subst 25612 25608 25472 25662 25664
+ 13089 13281
+ 13049 13812
= 25666 25667
spec 17074 12908 17075
spec 25668 25574 25669
subst 25607 25609 25473 25665 25670
refl 25603
law 25672
subst 25606 25602 25473 25671 25673
+ 13089 13225
+ 13048 13812
= 25675 25676
spec 17074 12906 17075
spec 25677 25575 25678
subst 25601 25603 25474 25674 25679
refl 25597
law 25681
subst 25600 25596 25474 25680 25682
+ 13089 13175
+ 13047 13812
= 25684 25685
spec 17074 12902 17075
spec 25686 25576 25687
subst 25595 25597 25475 25683 25688
refl 25591
law 25690
subst 25594 25590 25475 25689 25691
+ 13089 13122
+ 12924 13812
= 25693 25694
spec 17074 12896 17075
spec 25695 25577 25696
subst 25589 25591 25476 25692 25697
+ 13036 13025
+ 12922 25699
+ 13107 13086
+ 13089 25701
= 25702 13812
= 25701 1
+ 12923 12971
+ 12921 25705
+ 12920 25706
+ 12916 25707
+ 12914 25708
+ 12908 25709
+ 12906 25710
+ 12902 25711
+ 12896 25712
+ 12924 25713
+ 13054 13148
+ 13053 25715
+ 13052 25716
+ 13051 25717
+ 13050 25718
+ 13049 25719
+ 13048 25720
+ 13047 25721
+ 12924 25722
+ 12936 25723
= 25724 1
+ 12924 25712
+ 12896 25726
+ 12936 25722
+ 12924 25728
= 25729 13122
= 25728 1
+ 12924 25711
+ 12902 25732
+ 12936 25721
+ 13047 25734
= 25735 13175
= 25734 1
+ 12924 25710
+ 12906 25738
+ 12936 25720
+ 13048 25740
= 25741 13225
= 25740 1
+ 12924 25709
+ 12908 25744
+ 12936 25719
+ 13049 25746
= 25747 13281
= 25746 1
+ 12924 25708
+ 12914 25750
+ 12936 25718
+ 13050 25752
= 25753 13356
= 25752 1
+ 12924 25707
+ 12916 25756
+ 12936 25717
+ 13051 25758
= 25759 13447
= 25758 1
+ 12924 25706
+ 12920 25762
+ 12936 25716
+ 13052 25764
= 25765 13556
= 25764 1
+ 12924 25705
+ 12921 25768
+ 12936 25715
+ 13053 25770
= 25771 13680
+ 12936 13814
+ 13054 13969
= 25773 25774
+ 12950 8
+ 5 15026
= 25776 25777
all 25778
spec 34 12924 2542
spec 25779 12923 25780
spec 25775 12971 25781
refl 25769
law 25783
subst 25772 25768 12973 25782 25784
+ 12936 13680
+ 13053 13969
= 25786 25787
spec 25779 12921 25780
spec 25788 25705 25789
subst 25767 25769 25571 25785 25790
refl 25763
law 25792
subst 25766 25762 25571 25791 25793
+ 12936 13556
+ 13052 13969
= 25795 25796
spec 25779 12920 25780
spec 25797 25706 25798
subst 25761 25763 25572 25794 25799
refl 25757
law 25801
subst 25760 25756 25572 25800 25802
+ 12936 13447
+ 13051 13969
= 25804 25805
spec 25779 12916 25780
spec 25806 25707 25807
subst 25755 25757 25573 25803 25808
refl 25751
law 25810
subst 25754 25750 25573 25809 25811
+ 12936 13356
+ 13050 13969
= 25813 25814
spec 25779 12914 25780
spec 25815 25708 25816
subst 25749 25751 25574 25812 25817
refl 25745
law 25819
subst 25748 25744 25574 25818 25820
+ 12936 13281
+ 13049 13969
= 25822 25823
spec 25779 12908 25780
spec 25824 25709 25825
subst 25743 25745 25575 25821 25826
refl 25739
law 25828
subst 25742 25738 25575 25827 25829
+ 12936 13225
+ 13048 13969
= 25831 25832
spec 25779 12906 25780
spec 25833 25710 25834
subst 25737 25739 25576 25830 25835
refl 25733
law 25837
subst 25736 25732 25576 25836 25838
+ 12936 13175
+ 13047 13969
= 25840 25841
spec 25779 12902 25780
spec 25842 25711 25843
subst 25731 25733 25577 25839 25844
refl 25727
law 25846
subst 25730 25726 25577 25845 25847
+ 12936 13122
+ 12924 13969
= 25849 25850
spec 25779 12896 25780
spec 25851 25712 25852
subst 25725 25727 25578 25848 25853
+ 13035 13025
+ 12924 25855
+ 13106 13086
+ 12936 25857
= 25858 13969
= 25857 1
+ 12923 12970
+ 12921 25861
+ 12920 25862
+ 12916 25863
+ 12914 25864
+ 12908 25865
+ 12906 25866
+ 12902 25867
+ 12896 25868
+ 12925 25869
+ 13054 13147
+ 13053 25871
+ 13052 25872
+ 13051 25873
+ 13050 25874
+ 13049 25875
+ 13048 25876
+ 13047 25877
+ 12924 25878
+ 12938 25879
= 25880 1
+ 12925 25868
+ 12896 25882
+ 12938 25878
+ 12924 25884
= 25885 13122
= 25884 1
+ 12925 25867
+ 12902 25888
+ 12938 25877
+ 13047 25890
= 25891 13175
= 25890 1
+ 12925 25866
+ 12906 25894
+ 12938 25876
+ 13048 25896
= 25897 13225
= 25896 1
+ 12925 25865
+ 12908 25900
+ 12938 25875
+ 13049 25902
= 25903 13281
= 25902 1
+ 12925 25864
+ 12914 25906
+ 12938 25874
+ 13050 25908
= 25909 13356
= 25908 1
+ 12925 25863
+ 12916 25912
+ 12938 25873
+ 13051 25914
= 25915 13447
= 25914 1
+ 12925 25862
+ 12920 25918
+ 12938 25872
+ 13052 25920
= 25921 13556
= 25920 1
+ 12925 25861
+ 12921 25924
+ 12938 25871
+ 13053 25926
= 25927 13680
+ 12938 13814
+ 13054 13971
= 25929 25930
spec 17170 12923 17171
spec 25931 12970 25932
refl 25925
law 25934
subst 25928 25924 25705 25933 25935
+ 12938 13680
+ 13053 13971
= 25937 25938
spec 17170 12921 17171
spec 25939 25861 25940
subst 25923 25925 25706 25936 25941
refl 25919
law 25943
subst 25922 25918 25706 25942 25944
+ 12938 13556
+ 13052 13971
= 25946 25947
spec 17170 12920 17171
spec 25948 25862 25949
subst 25917 25919 25707 25945 25950
refl 25913
law 25952
subst 25916 25912 25707 25951 25953
+ 12938 13447
+ 13051 13971
= 25955 25956
spec 17170 12916 17171
spec 25957 25863 25958
subst 25911 25913 25708 25954 25959
refl 25907
law 25961
subst 25910 25906 25708 25960 25962
+ 12938 13356
+ 13050 13971
= 25964 25965
spec 17170 12914 17171
spec 25966 25864 25967
subst 25905 25907 25709 25963 25968
refl 25901
law 25970
subst 25904 25900 25709 25969 25971
+ 12938 13281
+ 13049 13971
= 25973 25974
spec 17170 12908 17171
spec 25975 25865 25976
subst 25899 25901 25710 25972 25977
refl 25895
law 25979
subst 25898 25894 25710 25978 25980
+ 12938 13225
+ 13048 13971
= 25982 25983
spec 17170 12906 17171
spec 25984 25866 25985
subst 25893 25895 25711 25981 25986
refl 25889
law 25988
subst 25892 25888 25711 25987 25989
+ 12938 13175
+ 13047 13971
= 25991 25992
spec 17170 12902 17171
spec 25993 25867 25994
subst 25887 25889 25712 25990 25995
refl 25883
law 25997
subst 25886 25882 25712 25996 25998
+ 12938 13122
+ 12924 13971
= 26000 26001
spec 17170 12896 17171
spec 26002 25868 26003
subst 25881 25883 25713 25999 26004
+ 13034 13025
+ 12925 26006
+ 13105 13086
+ 12938 26008
= 26009 13971
= 26008 1
+ 12927 12967
+ 12926 26012
+ 12923 26013
+ 12921 26014
+ 12920 26015
+ 12916 26016
+ 12914 26017
+ 12908 26018
+ 12906 26019
+ 12902 26020
+ 12896 26021
+ 12928 26022
+ 13057 13144
+ 13056 26024
+ 13054 26025
+ 13053 26026
+ 13052 26027
+ 13051 26028
+ 13050 26029
+ 13049 26030
+ 13048 26031
+ 13047 26032
+ 12924 26033
+ 12940 26034
= 26035 1
+ 12928 26021
+ 12896 26037
+ 12940 26033
+ 12924 26039
= 26040 13122
= 26039 1
+ 12928 26020
+ 12902 26043
+ 12940 26032
+ 13047 26045
= 26046 13175
= 26045 1
+ 12928 26019
+ 12906 26049
+ 12940 26031
+ 13048 26051
= 26052 13225
= 26051 1
+ 12928 26018
+ 12908 26055
+ 12940 26030
+ 13049 26057
= 26058 13281
= 26057 1
+ 12928 26017
+ 12914 26061
+ 12940 26029
+ 13050 26063
= 26064 13356
= 26063 1
+ 12928 26016
+ 12916 26067
+ 12940 26028
+ 13051 26069
= 26070 13447
= 26069 1
+ 12928 26015
+ 12920 26073
+ 12940 26027
+ 13052 26075
= 26076 13556
= 26075 1
+ 12928 26014
+ 12921 26079
+ 12940 26026
+ 13053 26081
= 26082 13680
= 26081 1
+ 12928 26013
+ 12923 26085
+ 12940 26025
+ 13054 26087
= 26088 13814
= 26087 1
+ 12928 26012
+ 12926 26091
+ 12940 26024
+ 13056 26093
= 26094 13973
+ 12940 14150
+ 13057 14340
= 26096 26097
+ 13092 8
+ 5 15285
= 26099 26100
all 26101
spec 34 12928 2542
spec 26102 12927 26103
spec 26098 12967 26104
refl 26092
law 26106
subst 26095 26091 12969 26105 26107
+ 12940 13973
+ 13056 14340
= 26109 26110
spec 26102 12926 26103
spec 26111 26012 26112
subst 26090 26092 12970 26108 26113
refl 26086
law 26115
subst 26089 26085 12970 26114 26116
+ 12940 13814
+ 13054 14340
= 26118 26119
spec 26102 12923 26103
spec 26120 26013 26121
subst 26084 26086 25861 26117 26122
refl 26080
law 26124
subst 26083 26079 25861 26123 26125
+ 12940 13680
+ 13053 14340
= 26127 26128
spec 26102 12921 26103
spec 26129 26014 26130
subst 26078 26080 25862 26126 26131
refl 26074
law 26133
subst 26077 26073 25862 26132 26134
+ 12940 13556
+ 13052 14340
= 26136 26137
spec 26102 12920 26103
spec 26138 26015 26139
subst 26072 26074 25863 26135 26140
refl 26068
law 26142
subst 26071 26067 25863 26141 26143
+ 12940 13447
+ 13051 14340
= 26145 26146
spec 26102 12916 26103
spec 26147 26016 26148
subst 26066 26068 25864 26144 26149
refl 26062
law 26151
subst 26065 26061 25864 26150 26152
+ 12940 13356
+ 13050 14340
= 26154 26155
spec 26102 12914 26103
spec 26156 26017 26157
subst 26060 26062 25865 26153 26158
refl 26056
law 26160
subst 26059 26055 25865 26159 26161
+ 12940 13281
+ 13049 14340
= 26163 26164
spec 26102 12908 26103
spec 26165 26018 26166
subst 26054 26056 25866 26162 26167
refl 26050
law 26169
subst 26053 26049 25866 26168 26170
+ 12940 13225
+ 13048 14340
= 26172 26173
spec 26102 12906 26103
spec 26174 26019 26175
subst 26048 26050 25867 26171 26176
refl 26044
law 26178
subst 26047 26043 25867 26177 26179
+ 12940 13175
+ 13047 14340
= 26181 26182
spec 26102 12902 26103
spec 26183 26020 26184
subst 26042 26044 25868 26180 26185
refl 26038
law 26187
subst 26041 26037 25868 26186 26188
+ 12940 13122
+ 12924 14340
= 26190 26191
spec 26102 12896 26103
spec 26192 26021 26193
subst 26036 26038 25869 26189 26194
+ 13033 13025
+ 12928 26196
+ 13104 13086
+ 12940 26198
= 26199 14340
= 26198 1
+ 12927 12966
+ 12926 26202
+ 12923 26203
+ 12921 26204
+ 12920 26205
+ 12916 26206
+ 12914 26207
+ 12908 26208
+ 12906 26209
+ 12902 26210
+ 12896 26211
+ 12929 26212
+ 13057 13143
+ 13056 26214
+ 13054 26215
+ 13053 26216
+ 13052 26217
+ 13051 26218
+ 13050 26219
+ 13049 26220
+ 13048 26221
+ 13047 26222
+ 12924 26223
+ 13090 26224
= 26225 1
+ 12929 26211
+ 12896 26227
+ 13090 26223
+ 12924 26229
= 26230 13122
= 26229 1
+ 12929 26210
+ 12902 26233
+ 13090 26222
+ 13047 26235
= 26236 13175
= 26235 1
+ 12929 26209
+ 12906 26239
+ 13090 26221
+ 13048 26241
= 26242 13225
= 26241 1
+ 12929 26208
+ 12908 26245
+ 13090 26220
+ 13049 26247
= 26248 13281
= 26247 1
+ 12929 26207
+ 12914 26251
+ 13090 26219
+ 13050 26253
= 26254 13356
= 26253 1
+ 12929 26206
+ 12916 26257
+ 13090 26218
+ 13051 26259
= 26260 13447
= 26259 1
+ 12929 26205
+ 12920 26263
+ 13090 26217
+ 13052 26265
= 26266 13556
= 26265 1
+ 12929 26204
+ 12921 26269
+ 13090 26216
+ 13053 26271
= 26272 13680
= 26271 1
+ 12929 26203
+ 12923 26275
+ 13090 26215
+ 13054 26277
= 26278 13814
= 26277 1
+ 12929 26202
+ 12926 26281
+ 13090 26214
+ 13056 26283
= 26284 13973
+ 13090 14150
+ 13057 14342
= 26286 26287
spec 18200 12927 18201
spec 26288 12966 26289
refl 26282
law 26291
subst 26285 26281 26012 26290 26292
+ 13090 13973
+ 13056 14342
= 26294 26295
spec 18200 12926 18201
spec 26296 26202 26297
subst 26280 26282 26013 26293 26298
refl 26276
law 26300
subst 26279 26275 26013 26299 26301
+ 13090 13814
+ 13054 14342
= 26303 26304
spec 18200 12923 18201
spec 26305 26203 26306
subst 26274 26276 26014 26302 26307
refl 26270
law 26309
subst 26273 26269 26014 26308 26310
+ 13090 13680
+ 13053 14342
= 26312 26313
spec 18200 12921 18201
spec 26314 26204 26315
subst 26268 26270 26015 26311 26316
refl 26264
law 26318
subst 26267 26263 26015 26317 26319
+ 13090 13556
+ 13052 14342
= 26321 26322
spec 18200 12920 18201
spec 26323 26205 26324
subst 26262 26264 26016 26320 26325
refl 26258
law 26327
subst 26261 26257 26016 26326 26328
+ 13090 13447
+ 13051 14342
= 26330 26331
spec 18200 12916 18201
spec 26332 26206 26333
subst 26256 26258 26017 26329 26334
refl 26252
law 26336
subst 26255 26251 26017 26335 26337
+ 13090 13356
+ 13050 14342
= 26339 26340
spec 18200 12914 18201
spec 26341 26207 26342
subst 26250 26252 26018 26338 26343
refl 26246
law 26345
subst 26249 26245 26018 26344 26346
+ 13090 13281
+ 13049 14342
= 26348 26349
spec 18200 12908 18201
spec 26350 26208 26351
subst 26244 26246 26019 26347 26352
refl 26240
law 26354
subst 26243 26239 26019 26353 26355
+ 13090 13225
+ 13048 14342
= 26357 26358
spec 18200 12906 18201
spec 26359 26209 26360
subst 26238 26240 26020 26356 26361
refl 26234
law 26363
subst 26237 26233 26020 26362 26364
+ 13090 13175
+ 13047 14342
= 26366 26367
spec 18200 12902 18201
spec 26368 26210 26369
subst 26232 26234 26021 26365 26370
refl 26228
law 26372
subst 26231 26227 26021 26371 26373
+ 13090 13122
+ 12924 14342
= 26375 26376
spec 18200 12896 18201
spec 26377 26211 26378
subst 26226 26228 26022 26374 26379
+ 13032 13025
+ 12929 26381
+ 13103 13086
+ 13090 26383
= 26384 14342
= 26383 1
+ 12930 12964
+ 12927 26387
+ 12926 26388
+ 12923 26389
+ 12921 26390
+ 12920 26391
+ 12916 26392
+ 12914 26393
+ 12908 26394
+ 12906 26395
+ 12902 26396
+ 12896 26397
+ 12931 26398
+ 13058 13141
+ 13057 26400
+ 13056 26401
+ 13054 26402
+ 13053 26403
+ 13052 26404
+ 13051 26405
+ 13050 26406
+ 13049 26407
+ 13048 26408
+ 13047 26409
+ 12924 26410
+ 12946 26411
= 26412 1
+ 12931 26397
+ 12896 26414
+ 12946 26410
+ 12924 26416
= 26417 13122
= 26416 1
+ 12931 26396
+ 12902 26420
+ 12946 26409
+ 13047 26422
= 26423 13175
= 26422 1
+ 12931 26395
+ 12906 26426
+ 12946 26408
+ 13048 26428
= 26429 13225
= 26428 1
+ 12931 26394
+ 12908 26432
+ 12946 26407
+ 13049 26434
= 26435 13281
= 26434 1
+ 12931 26393
+ 12914 26438
+ 12946 26406
+ 13050 26440
= 26441 13356
= 26440 1
+ 12931 26392
+ 12916 26444
+ 12946 26405
+ 13051 26446
= 26447 13447
= 26446 1
+ 12931 26391
+ 12920 26450
+ 12946 26404
+ 13052 26452
= 26453 13556
= 26452 1
+ 12931 26390
+ 12921 26456
+ 12946 26403
+ 13053 26458
= 26459 13680
= 26458 1
+ 12931 26389
+ 12923 26462
+ 12946 26402
+ 13054 26464
= 26465 13814
= 26464 1
+ 12931 26388
+ 12926 26468
+ 12946 26401
+ 13056 26470
= 26471 13973
= 26470 1
+ 12931 26387
+ 12927 26474
+ 12946 26400
+ 13057 26476
= 26477 14150
+ 12946 14344
+ 13058 14561
= 26479 26480
spec 18271 12930 18272
spec 26481 12964 26482
refl 26475
law 26484
subst 26478 26474 12966 26483 26485
+ 12946 14150
+ 13057 14561
= 26487 26488
spec 18271 12927 18272
spec 26489 26387 26490
subst 26473 26475 26202 26486 26491
refl 26469
law 26493
subst 26472 26468 26202 26492 26494
+ 12946 13973
+ 13056 14561
= 26496 26497
spec 18271 12926 18272
spec 26498 26388 26499
subst 26467 26469 26203 26495 26500
refl 26463
law 26502
subst 26466 26462 26203 26501 26503
+ 12946 13814
+ 13054 14561
= 26505 26506
spec 18271 12923 18272
spec 26507 26389 26508
subst 26461 26463 26204 26504 26509
refl 26457
law 26511
subst 26460 26456 26204 26510 26512
+ 12946 13680
+ 13053 14561
= 26514 26515
spec 18271 12921 18272
spec 26516 26390 26517
subst 26455 26457 26205 26513 26518
refl 26451
law 26520
subst 26454 26450 26205 26519 26521
+ 12946 13556
+ 13052 14561
= 26523 26524
spec 18271 12920 18272
spec 26525 26391 26526
subst 26449 26451 26206 26522 26527
refl 26445
law 26529
subst 26448 26444 26206 26528 26530
+ 12946 13447
+ 13051 14561
= 26532 26533
spec 18271 12916 18272
spec 26534 26392 26535
subst 26443 26445 26207 26531 26536
refl 26439
law 26538
subst 26442 26438 26207 26537 26539
+ 12946 13356
+ 13050 14561
= 26541 26542
spec 18271 12914 18272
spec 26543 26393 26544
subst 26437 26439 26208 26540 26545
refl 26433
law 26547
subst 26436 26432 26208 26546 26548
+ 12946 13281
+ 13049 14561
= 26550 26551
spec 18271 12908 18272
spec 26552 26394 26553
subst 26431 26433 26209 26549 26554
refl 26427
law 26556
subst 26430 26426 26209 26555 26557
+ 12946 13225
+ 13048 14561
= 26559 26560
spec 18271 12906 18272
spec 26561 26395 26562
subst 26425 26427 26210 26558 26563
refl 26421
law 26565
subst 26424 26420 26210 26564 26566
+ 12946 13175
+ 13047 14561
= 26568 26569
spec 18271 12902 18272
spec 26570 26396 26571
subst 26419 26421 26211 26567 26572
refl 26415
law 26574
subst 26418 26414 26211 26573 26575
+ 12946 13122
+ 12924 14561
= 26577 26578
spec 18271 12896 18272
spec 26579 26397 26580
subst 26413 26415 26212 26576 26581
+ 13031 13025
+ 12931 26583
+ 13102 13086
+ 12946 26585
= 26586 14561
= 26585 1
+ 12933 12961
+ 12932 26589
+ 12930 26590
+ 12927 26591
+ 12926 26592
+ 12923 26593
+ 12921 26594
+ 12920 26595
+ 12916 26596
+ 12914 26597
+ 12908 26598
+ 12906 26599
+ 12902 26600
+ 12896 26601
+ 12934 26602
+ 13060 13138
+ 13059 26604
+ 13058 26605
+ 13057 26606
+ 13056 26607
+ 13054 26608
+ 13053 26609
+ 13052 26610
+ 13051 26611
+ 13050 26612
+ 13049 26613
+ 13048 26614
+ 13047 26615
+ 12924 26616
+ 12947 26617
= 26618 1
+ 12934 26601
+ 12896 26620
+ 12947 26616
+ 12924 26622
= 26623 13122
= 26622 1
+ 12934 26600
+ 12902 26626
+ 12947 26615
+ 13047 26628
= 26629 13175
= 26628 1
+ 12934 26599
+ 12906 26632
+ 12947 26614
+ 13048 26634
= 26635 13225
= 26634 1
+ 12934 26598
+ 12908 26638
+ 12947 26613
+ 13049 26640
= 26641 13281
= 26640 1
+ 12934 26597
+ 12914 26644
+ 12947 26612
+ 13050 26646
= 26647 13356
= 26646 1
+ 12934 26596
+ 12916 26650
+ 12947 26611
+ 13051 26652
= 26653 13447
= 26652 1
+ 12934 26595
+ 12920 26656
+ 12947 26610
+ 13052 26658
= 26659 13556
= 26658 1
+ 12934 26594
+ 12921 26662
+ 12947 26609
+ 13053 26664
= 26665 13680
= 26664 1
+ 12934 26593
+ 12923 26668
+ 12947 26608
+ 13054 26670
= 26671 13814
= 26670 1
+ 12934 26592
+ 12926 26674
+ 12947 26607
+ 13056 26676
= 26677 13973
= 26676 1
+ 12934 26591
+ 12927 26680
+ 12947 26606
+ 13057 26682
= 26683 14150
= 26682 1
+ 12934 26590
+ 12930 26686
+ 12947 26605
+ 13058 26688
= 26689 14344
= 26688 1
+ 12934 26589
+ 12932 26692
+ 12947 26604
+ 13059 26694
= 26695 14563
+ 12947 14790
+ 13060 15024
= 26697 26698
+ 13095 8
+ 5 16181
= 26700 26701
all 26702
spec 34 12934 2542
spec 26703 12933 26704
spec 26699 12961 26705
refl 26693
law 26707
subst 26696 26692 12963 26706 26708
+ 12947 14563
+ 13059 15024
= 26710 26711
spec 26703 12932 26704
spec 26712 26589 26713
subst 26691 26693 12964 26709 26714
refl 26687
law 26716
subst 26690 26686 12964 26715 26717
+ 12947 14344
+ 13058 15024
= 26719 26720
spec 26703 12930 26704
spec 26721 26590 26722
subst 26685 26687 26387 26718 26723
refl 26681
law 26725
subst 26684 26680 26387 26724 26726
+ 12947 14150
+ 13057 15024
= 26728 26729
spec 26703 12927 26704
spec 26730 26591 26731
subst 26679 26681 26388 26727 26732
refl 26675
law 26734
subst 26678 26674 26388 26733 26735
+ 12947 13973
+ 13056 15024
= 26737 26738
spec 26703 12926 26704
spec 26739 26592 26740
subst 26673 26675 26389 26736 26741
refl 26669
law 26743
subst 26672 26668 26389 26742 26744
+ 12947 13814
+ 13054 15024
= 26746 26747
spec 26703 12923 26704
spec 26748 26593 26749
subst 26667 26669 26390 26745 26750
refl 26663
law 26752
subst 26666 26662 26390 26751 26753
+ 12947 13680
+ 13053 15024
= 26755 26756
spec 26703 12921 26704
spec 26757 26594 26758
subst 26661 26663 26391 26754 26759
refl 26657
law 26761
subst 26660 26656 26391 26760 26762
+ 12947 13556
+ 13052 15024
= 26764 26765
spec 26703 12920 26704
spec 26766 26595 26767
subst 26655 26657 26392 26763 26768
refl 26651
law 26770
subst 26654 26650 26392 26769 26771
+ 12947 13447
+ 13051 15024
= 26773 26774
spec 26703 12916 26704
spec 26775 26596 26776
subst 26649 26651 26393 26772 26777
refl 26645
law 26779
subst 26648 26644 26393 26778 26780
+ 12947 13356
+ 13050 15024
= 26782 26783
spec 26703 12914 26704
spec 26784 26597 26785
subst 26643 26645 26394 26781 26786
refl 26639
law 26788
subst 26642 26638 26394 26787 26789
+ 12947 13281
+ 13049 15024
= 26791 26792
spec 26703 12908 26704
spec 26793 26598 26794
subst 26637 26639 26395 26790 26795
refl 26633
law 26797
subst 26636 26632 26395 26796 26798
+ 12947 13225
+ 13048 15024
= 26800 26801
spec 26703 12906 26704
spec 26802 26599 26803
subst 26631 26633 26396 26799 26804
refl 26627
law 26806
subst 26630 26626 26396 26805 26807
+ 12947 13175
+ 13047 15024
= 26809 26810
spec 26703 12902 26704
spec 26811 26600 26812
subst 26625 26627 26397 26808 26813
refl 26621
law 26815
subst 26624 26620 26397 26814 26816
+ 12947 13122
+ 12924 15024
= 26818 26819
spec 26703 12896 26704
spec 26820 26601 26821
subst 26619 26621 26398 26817 26822
+ 13030 13025
+ 12934 26824
+ 13101 13086
+ 12947 26826
= 26827 15024
= 26826 1
+ 12936 12959
+ 12933 26830
+ 12932 26831
+ 12930 26832
+ 12927 26833
+ 12926 26834
+ 12923 26835
+ 12921 26836
+ 12920 26837
+ 12916 26838
+ 12914 26839
+ 12908 26840
+ 12906 26841
+ 12902 26842
+ 12896 26843
+ 12938 26844
+ 12950 13136
+ 13060 26846
+ 13059 26847
+ 13058 26848
+ 13057 26849
+ 13056 26850
+ 13054 26851
+ 13053 26852
+ 13052 26853
+ 13051 26854
+ 13050 26855
+ 13049 26856
+ 13048 26857
+ 13047 26858
+ 12924 26859
+ 13091 26860
= 26861 1
+ 12938 26843
+ 12896 26863
+ 13091 26859
+ 12924 26865
= 26866 13122
= 26865 1
+ 12938 26842
+ 12902 26869
+ 13091 26858
+ 13047 26871
= 26872 13175
= 26871 1
+ 12938 26841
+ 12906 26875
+ 13091 26857
+ 13048 26877
= 26878 13225
= 26877 1
+ 12938 26840
+ 12908 26881
+ 13091 26856
+ 13049 26883
= 26884 13281
= 26883 1
+ 12938 26839
+ 12914 26887
+ 13091 26855
+ 13050 26889
= 26890 13356
= 26889 1
+ 12938 26838
+ 12916 26893
+ 13091 26854
+ 13051 26895
= 26896 13447
= 26895 1
+ 12938 26837
+ 12920 26899
+ 13091 26853
+ 13052 26901
= 26902 13556
= 26901 1
+ 12938 26836
+ 12921 26905
+ 13091 26852
+ 13053 26907
= 26908 13680
= 26907 1
+ 12938 26835
+ 12923 26911
+ 13091 26851
+ 13054 26913
= 26914 13814
= 26913 1
+ 12938 26834
+ 12926 26917
+ 13091 26850
+ 13056 26919
= 26920 13973
= 26919 1
+ 12938 26833
+ 12927 26923
+ 13091 26849
+ 13057 26925
= 26926 14150
= 26925 1
+ 12938 26832
+ 12930 26929
+ 13091 26848
+ 13058 26931
= 26932 14344
= 26931 1
+ 12938 26831
+ 12932 26935
+ 13091 26847
+ 13059 26937
= 26938 14563
= 26937 1
+ 12938 26830
+ 12933 26941
+ 13091 26846
+ 13060 26943
= 26944 14790
+ 13091 15026
+ 12950 15283
= 26946 26947
spec 17309 12936 17310
spec 26948 12959 26949
refl 26942
law 26951
subst 26945 26941 12961 26950 26952
+ 13091 14790
+ 13060 15283
= 26954 26955
spec 17309 12933 17310
spec 26956 26830 26957
subst 26940 26942 26589 26953 26958
refl 26936
law 26960
subst 26939 26935 26589 26959 26961
+ 13091 14563
+ 13059 15283
= 26963 26964
spec 17309 12932 17310
spec 26965 26831 26966
subst 26934 26936 26590 26962 26967
refl 26930
law 26969
subst 26933 26929 26590 26968 26970
+ 13091 14344
+ 13058 15283
= 26972 26973
spec 17309 12930 17310
spec 26974 26832 26975
subst 26928 26930 26591 26971 26976
refl 26924
law 26978
subst 26927 26923 26591 26977 26979
+ 13091 14150
+ 13057 15283
= 26981 26982
spec 17309 12927 17310
spec 26983 26833 26984
subst 26922 26924 26592 26980 26985
refl 26918
law 26987
subst 26921 26917 26592 26986 26988
+ 13091 13973
+ 13056 15283
= 26990 26991
spec 17309 12926 17310
spec 26992 26834 26993
subst 26916 26918 26593 26989 26994
refl 26912
law 26996
subst 26915 26911 26593 26995 26997
+ 13091 13814
+ 13054 15283
= 26999 27000
spec 17309 12923 17310
spec 27001 26835 27002
subst 26910 26912 26594 26998 27003
refl 26906
law 27005
subst 26909 26905 26594 27004 27006
+ 13091 13680
+ 13053 15283
= 27008 27009
spec 17309 12921 17310
spec 27010 26836 27011
subst 26904 26906 26595 27007 27012
refl 26900
law 27014
subst 26903 26899 26595 27013 27015
+ 13091 13556
+ 13052 15283
= 27017 27018
spec 17309 12920 17310
spec 27019 26837 27020
subst 26898 26900 26596 27016 27021
refl 26894
law 27023
subst 26897 26893 26596 27022 27024
+ 13091 13447
+ 13051 15283
= 27026 27027
spec 17309 12916 17310
spec 27028 26838 27029
subst 26892 26894 26597 27025 27030
refl 26888
law 27032
subst 26891 26887 26597 27031 27033
+ 13091 13356
+ 13050 15283
= 27035 27036
spec 17309 12914 17310
spec 27037 26839 27038
subst 26886 26888 26598 27034 27039
refl 26882
law 27041
subst 26885 26881 26598 27040 27042
+ 13091 13281
+ 13049 15283
= 27044 27045
spec 17309 12908 17310
spec 27046 26840 27047
subst 26880 26882 26599 27043 27048
refl 26876
law 27050
subst 26879 26875 26599 27049 27051
+ 13091 13225
+ 13048 15283
= 27053 27054
spec 17309 12906 17310
spec 27055 26841 27056
subst 26874 26876 26600 27052 27057
refl 26870
law 27059
subst 26873 26869 26600 27058 27060
+ 13091 13175
+ 13047 15283
= 27062 27063
spec 17309 12902 17310
spec 27064 26842 27065
subst 26868 26870 26601 27061 27066
refl 26864
law 27068
subst 26867 26863 26601 27067 27069
+ 13091 13122
+ 12924 15283
= 27071 27072
spec 17309 12896 17310
spec 27073 26843 27074
subst 26862 26864 26602 27070 27075
+ 13029 13025
+ 12938 27077
+ 13100 13086
+ 13091 27079
= 27080 15283
= 27079 1
+ 12936 12958
+ 12933 27083
+ 12932 27084
+ 12930 27085
+ 12927 27086
+ 12926 27087
+ 12923 27088
+ 12921 27089
+ 12920 27090
+ 12916 27091
+ 12914 27092
+ 12908 27093
+ 12906 27094
+ 12902 27095
+ 12896 27096
+ 12940 27097
+ 12950 13135
+ 13060 27099
+ 13059 27100
+ 13058 27101
+ 13057 27102
+ 13056 27103
+ 13054 27104
+ 13053 27105
+ 13052 27106
+ 13051 27107
+ 13050 27108
+ 13049 27109
+ 13048 27110
+ 13047 27111
+ 12924 27112
+ 13092 27113
= 27114 1
+ 12940 27096
+ 12896 27116
+ 13092 27112
+ 12924 27118
= 27119 13122
= 27118 1
+ 12940 27095
+ 12902 27122
+ 13092 27111
+ 13047 27124
= 27125 13175
= 27124 1
+ 12940 27094
+ 12906 27128
+ 13092 27110
+ 13048 27130
= 27131 13225
= 27130 1
+ 12940 27093
+ 12908 27134
+ 13092 27109
+ 13049 27136
= 27137 13281
= 27136 1
+ 12940 27092
+ 12914 27140
+ 13092 27108
+ 13050 27142
= 27143 13356
= 27142 1
+ 12940 27091
+ 12916 27146
+ 13092 27107
+ 13051 27148
= 27149 13447
= 27148 1
+ 12940 27090
+ 12920 27152
+ 13092 27106
+ 13052 27154
= 27155 13556
= 27154 1
+ 12940 27089
+ 12921 27158
+ 13092 27105
+ 13053 27160
= 27161 13680
= 27160 1
+ 12940 27088
+ 12923 27164
+ 13092 27104
+ 13054 27166
= 27167 13814
= 27166 1
+ 12940 27087
+ 12926 27170
+ 13092 27103
+ 13056 27172
= 27173 13973
= 27172 1
+ 12940 27086
+ 12927 27176
+ 13092 27102
+ 13057 27178
= 27179 14150
= 27178 1
+ 12940 27085
+ 12930 27182
+ 13092 27101
+ 13058 27184
= 27185 14344
= 27184 1
+ 12940 27084
+ 12932 27188
+ 13092 27100
+ 13059 27190
= 27191 14563
= 27190 1
+ 12940 27083
+ 12933 27194
+ 13092 27099
+ 13060 27196
= 27197 14790
+ 13092 15026
+ 12950 15285
= 27199 27200
spec 17484 12936 17485
spec 27201 12958 27202
refl 27195
law 27204
subst 27198 27194 26830 27203 27205
+ 13092 14790
+ 13060 15285
= 27207 27208
spec 17484 12933 17485
spec 27209 27083 27210
subst 27193 27195 26831 27206 27211
refl 27189
law 27213
subst 27192 27188 26831 27212 27214
+ 13092 14563
+ 13059 15285
= 27216 27217
spec 17484 12932 17485
spec 27218 27084 27219
subst 27187 27189 26832 27215 27220
refl 27183
law 27222
subst 27186 27182 26832 27221 27223
+ 13092 14344
+ 13058 15285
= 27225 27226
spec 17484 12930 17485
spec 27227 27085 27228
subst 27181 27183 26833 27224 27229
refl 27177
law 27231
subst 27180 27176 26833 27230 27232
+ 13092 14150
+ 13057 15285
= 27234 27235
spec 17484 12927 17485
spec 27236 27086 27237
subst 27175 27177 26834 27233 27238
refl 27171
law 27240
subst 27174 27170 26834 27239 27241
+ 13092 13973
+ 13056 15285
= 27243 27244
spec 17484 12926 17485
spec 27245 27087 27246
subst 27169 27171 26835 27242 27247
refl 27165
law 27249
subst 27168 27164 26835 27248 27250
+ 13092 13814
+ 13054 15285
= 27252 27253
spec 17484 12923 17485
spec 27254 27088 27255
subst 27163 27165 26836 27251 27256
refl 27159
law 27258
subst 27162 27158 26836 27257 27259
+ 13092 13680
+ 13053 15285
= 27261 27262
spec 17484 12921 17485
spec 27263 27089 27264
subst 27157 27159 26837 27260 27265
refl 27153
law 27267
subst 27156 27152 26837 27266 27268
+ 13092 13556
+ 13052 15285
= 27270 27271
spec 17484 12920 17485
spec 27272 27090 27273
subst 27151 27153 26838 27269 27274
refl 27147
law 27276
subst 27150 27146 26838 27275 27277
+ 13092 13447
+ 13051 15285
= 27279 27280
spec 17484 12916 17485
spec 27281 27091 27282
subst 27145 27147 26839 27278 27283
refl 27141
law 27285
subst 27144 27140 26839 27284 27286
+ 13092 13356
+ 13050 15285
= 27288 27289
spec 17484 12914 17485
spec 27290 27092 27291
subst 27139 27141 26840 27287 27292
refl 27135
law 27294
subst 27138 27134 26840 27293 27295
+ 13092 13281
+ 13049 15285
= 27297 27298
spec 17484 12908 17485
spec 27299 27093 27300
subst 27133 27135 26841 27296 27301
refl 27129
law 27303
subst 27132 27128 26841 27302 27304
+ 13092 13225
+ 13048 15285
= 27306 27307
spec 17484 12906 17485
spec 27308 27094 27309
subst 27127 27129 26842 27305 27310
refl 27123
law 27312
subst 27126 27122 26842 27311 27313
+ 13092 13175
+ 13047 15285
= 27315 27316
spec 17484 12902 17485
spec 27317 27095 27318
subst 27121 27123 26843 27314 27319
refl 27117
law 27321
subst 27120 27116 26843 27320 27322
+ 13092 13122
+ 12924 15285
= 27324 27325
spec 17484 12896 17485
spec 27326 27096 27327
subst 27115 27117 26844 27323 27328
+ 13028 13025
+ 12940 27330
+ 13099 13086
+ 13092 27332
= 27333 15285
= 27332 1
+ 12943 12955
+ 12942 27336
+ 12936 27337
+ 12933 27338
+ 12932 27339
+ 12930 27340
+ 12927 27341
+ 12926 27342
+ 12923 27343
+ 12921 27344
+ 12920 27345
+ 12916 27346
+ 12914 27347
+ 12908 27348
+ 12906 27349
+ 12902 27350
+ 12896 27351
+ 12944 27352
+ 13063 13132
+ 13062 27354
+ 12950 27355
+ 13060 27356
+ 13059 27357
+ 13058 27358
+ 13057 27359
+ 13056 27360
+ 13054 27361
+ 13053 27362
+ 13052 27363
+ 13051 27364
+ 13050 27365
+ 13049 27366
+ 13048 27367
+ 13047 27368
+ 12924 27369
+ 13093 27370
= 27371 1
+ 12944 27351
+ 12896 27373
+ 13093 27369
+ 12924 27375
= 27376 13122
= 27375 1
+ 12944 27350
+ 12902 27379
+ 13093 27368
+ 13047 27381
= 27382 13175
= 27381 1
+ 12944 27349
+ 12906 27385
+ 13093 27367
+ 13048 27387
= 27388 13225
= 27387 1
+ 12944 27348
+ 12908 27391
+ 13093 27366
+ 13049 27393
= 27394 13281
= 27393 1
+ 12944 27347
+ 12914 27397
+ 13093 27365
+ 13050 27399
= 27400 13356
= 27399 1
+ 12944 27346
+ 12916 27403
+ 13093 27364
+ 13051 27405
= 27406 13447
= 27405 1
+ 12944 27345
+ 12920 27409
+ 13093 27363
+ 13052 27411
= 27412 13556
= 27411 1
+ 12944 27344
+ 12921 27415
+ 13093 27362
+ 13053 27417
= 27418 13680
= 27417 1
+ 12944 27343
+ 12923 27421
+ 13093 27361
+ 13054 27423
= 27424 13814
= 27423 1
+ 12944 27342
+ 12926 27427
+ 13093 27360
+ 13056 27429
= 27430 13973
= 27429 1
+ 12944 27341
+ 12927 27433
+ 13093 27359
+ 13057 27435
= 27436 14150
= 27435 1
+ 12944 27340
+ 12930 27439
+ 13093 27358
+ 13058 27441
= 27442 14344
= 27441 1
+ 12944 27339
+ 12932 27445
+ 13093 27357
+ 13059 27447
= 27448 14563
= 27447 1
+ 12944 27338
+ 12933 27451
+ 13093 27356
+ 13060 27453
= 27454 14790
= 27453 1
+ 12944 27337
+ 12936 27457
+ 13093 27355
+ 12950 27459
= 27460 15026
= 27459 1
+ 12944 27336
+ 12942 27463
+ 13093 27354
+ 13062 27465
= 27466 15287
+ 13093 15566
+ 13063 15858
= 27468 27469
* 387 12937
+ 27471 8
+ 27471 1
+ 5 27473
= 27472 27474
all 27475
spec 34 12944 2542
spec 27476 12943 27477
spec 27470 12955 27478
refl 27464
law 27480
subst 27467 27463 12957 27479 27481
+ 13093 15287
+ 13062 15858
= 27483 27484
spec 27476 12942 27477
spec 27485 27336 27486
subst 27462 27464 12958 27482 27487
refl 27458
law 27489
subst 27461 27457 12958 27488 27490
+ 13093 15026
+ 12950 15858
= 27492 27493
spec 27476 12936 27477
spec 27494 27337 27495
subst 27456 27458 27083 27491 27496
refl 27452
law 27498
subst 27455 27451 27083 27497 27499
+ 13093 14790
+ 13060 15858
= 27501 27502
spec 27476 12933 27477
spec 27503 27338 27504
subst 27450 27452 27084 27500 27505
refl 27446
law 27507
subst 27449 27445 27084 27506 27508
+ 13093 14563
+ 13059 15858
= 27510 27511
spec 27476 12932 27477
spec 27512 27339 27513
subst 27444 27446 27085 27509 27514
refl 27440
law 27516
subst 27443 27439 27085 27515 27517
+ 13093 14344
+ 13058 15858
= 27519 27520
spec 27476 12930 27477
spec 27521 27340 27522
subst 27438 27440 27086 27518 27523
refl 27434
law 27525
subst 27437 27433 27086 27524 27526
+ 13093 14150
+ 13057 15858
= 27528 27529
spec 27476 12927 27477
spec 27530 27341 27531
subst 27432 27434 27087 27527 27532
refl 27428
law 27534
subst 27431 27427 27087 27533 27535
+ 13093 13973
+ 13056 15858
= 27537 27538
spec 27476 12926 27477
spec 27539 27342 27540
subst 27426 27428 27088 27536 27541
refl 27422
law 27543
subst 27425 27421 27088 27542 27544
+ 13093 13814
+ 13054 15858
= 27546 27547
spec 27476 12923 27477
spec 27548 27343 27549
subst 27420 27422 27089 27545 27550
refl 27416
law 27552
subst 27419 27415 27089 27551 27553
+ 13093 13680
+ 13053 15858
= 27555 27556
spec 27476 12921 27477
spec 27557 27344 27558
subst 27414 27416 27090 27554 27559
refl 27410
law 27561
subst 27413 27409 27090 27560 27562
+ 13093 13556
+ 13052 15858
= 27564 27565
spec 27476 12920 27477
spec 27566 27345 27567
subst 27408 27410 27091 27563 27568
refl 27404
law 27570
subst 27407 27403 27091 27569 27571
+ 13093 13447
+ 13051 15858
= 27573 27574
spec 27476 12916 27477
spec 27575 27346 27576
subst 27402 27404 27092 27572 27577
refl 27398
law 27579
subst 27401 27397 27092 27578 27580
+ 13093 13356
+ 13050 15858
= 27582 27583
spec 27476 12914 27477
spec 27584 27347 27585
subst 27396 27398 27093 27581 27586
refl 27392
law 27588
subst 27395 27391 27093 27587 27589
+ 13093 13281
+ 13049 15858
= 27591 27592
spec 27476 12908 27477
spec 27593 27348 27594
subst 27390 27392 27094 27590 27595
refl 27386
law 27597
subst 27389 27385 27094 27596 27598
+ 13093 13225
+ 13048 15858
= 27600 27601
spec 27476 12906 27477
spec 27602 27349 27603
subst 27384 27386 27095 27599 27604
refl 27380
law 27606
subst 27383 27379 27095 27605 27607
+ 13093 13175
+ 13047 15858
= 27609 27610
spec 27476 12902 27477
spec 27611 27350 27612
subst 27378 27380 27096 27608 27613
refl 27374
law 27615
subst 27377 27373 27096 27614 27616
+ 13093 13122
+ 12924 15858
= 27618 27619
spec 27476 12896 27477
spec 27620 27351 27621
subst 27372 27374 27097 27617 27622
+ 13027 13025
+ 12944 27624
+ 13098 13086
+ 13093 27626
= 27627 15858
= 27626 1
+ 12943 12954
+ 12942 27630
+ 12936 27631
+ 12933 27632
+ 12932 27633
+ 12930 27634
+ 12927 27635
+ 12926 27636
+ 12923 27637
+ 12921 27638
+ 12920 27639
+ 12916 27640
+ 12914 27641
+ 12908 27642
+ 12906 27643
+ 12902 27644
+ 12896 27645
+ 12945 27646
+ 13063 13131
+ 13062 27648
+ 12950 27649
+ 13060 27650
+ 13059 27651
+ 13058 27652
+ 13057 27653
+ 13056 27654
+ 13054 27655
+ 13053 27656
+ 13052 27657
+ 13051 27658
+ 13050 27659
+ 13049 27660
+ 13048 27661
+ 13047 27662
+ 12924 27663
+ 13094 27664
= 27665 1
+ 12945 27645
+ 12896 27667
+ 13094 27663
+ 12924 27669
= 27670 13122
= 27669 1
+ 12945 27644
+ 12902 27673
+ 13094 27662
+ 13047 27675
= 27676 13175
= 27675 1
+ 12945 27643
+ 12906 27679
+ 13094 27661
+ 13048 27681
= 27682 13225
= 27681 1
+ 12945 27642
+ 12908 27685
+ 13094 27660
+ 13049 27687
= 27688 13281
= 27687 1
+ 12945 27641
+ 12914 27691
+ 13094 27659
+ 13050 27693
= 27694 13356
= 27693 1
+ 12945 27640
+ 12916 27697
+ 13094 27658
+ 13051 27699
= 27700 13447
= 27699 1
+ 12945 27639
+ 12920 27703
+ 13094 27657
+ 13052 27705
= 27706 13556
= 27705 1
+ 12945 27638
+ 12921 27709
+ 13094 27656
+ 13053 27711
= 27712 13680
= 27711 1
+ 12945 27637
+ 12923 27715
+ 13094 27655
+ 13054 27717
= 27718 13814
= 27717 1
+ 12945 27636
+ 12926 27721
+ 13094 27654
+ 13056 27723
= 27724 13973
= 27723 1
+ 12945 27635
+ 12927 27727
+ 13094 27653
+ 13057 27729
= 27730 14150
= 27729 1
+ 12945 27634
+ 12930 27733
+ 13094 27652
+ 13058 27735
= 27736 14344
= 27735 1
+ 12945 27633
+ 12932 27739
+ 13094 27651
+ 13059 27741
= 27742 14563
= 27741 1
+ 12945 27632
+ 12933 27745
+ 13094 27650
+ 13060 27747
= 27748 14790
= 27747 1
+ 12945 27631
+ 12936 27751
+ 13094 27649
+ 12950 27753
= 27754 15026
= 27753 1
+ 12945 27630
+ 12942 27757
+ 13094 27648
+ 13062 27759
= 27760 15287
+ 13094 15566
+ 13063 15860
= 27762 27763
spec 18352 12943 18353
spec 27764 12954 27765
refl 27758
law 27767
subst 27761 27757 27336 27766 27768
+ 13094 15287
+ 13062 15860
= 27770 27771
spec 18352 12942 18353
spec 27772 27630 27773
subst 27756 27758 27337 27769 27774
refl 27752
law 27776
subst 27755 27751 27337 27775 27777
+ 13094 15026
+ 12950 15860
= 27779 27780
spec 18352 12936 18353
spec 27781 27631 27782
subst 27750 27752 27338 27778 27783
refl 27746
law 27785
subst 27749 27745 27338 27784 27786
+ 13094 14790
+ 13060 15860
= 27788 27789
spec 18352 12933 18353
spec 27790 27632 27791
subst 27744 27746 27339 27787 27792
refl 27740
law 27794
subst 27743 27739 27339 27793 27795
+ 13094 14563
+ 13059 15860
= 27797 27798
spec 18352 12932 18353
spec 27799 27633 27800
subst 27738 27740 27340 27796 27801
refl 27734
law 27803
subst 27737 27733 27340 27802 27804
+ 13094 14344
+ 13058 15860
= 27806 27807
spec 18352 12930 18353
spec 27808 27634 27809
subst 27732 27734 27341 27805 27810
refl 27728
law 27812
subst 27731 27727 27341 27811 27813
+ 13094 14150
+ 13057 15860
= 27815 27816
spec 18352 12927 18353
spec 27817 27635 27818
subst 27726 27728 27342 27814 27819
refl 27722
law 27821
subst 27725 27721 27342 27820 27822
+ 13094 13973
+ 13056 15860
= 27824 27825
spec 18352 12926 18353
spec 27826 27636 27827
subst 27720 27722 27343 27823 27828
refl 27716
law 27830
subst 27719 27715 27343 27829 27831
+ 13094 13814
+ 13054 15860
= 27833 27834
spec 18352 12923 18353
spec 27835 27637 27836
subst 27714 27716 27344 27832 27837
refl 27710
law 27839
subst 27713 27709 27344 27838 27840
+ 13094 13680
+ 13053 15860
= 27842 27843
spec 18352 12921 18353
spec 27844 27638 27845
subst 27708 27710 27345 27841 27846
refl 27704
law 27848
subst 27707 27703 27345 27847 27849
+ 13094 13556
+ 13052 15860
= 27851 27852
spec 18352 12920 18353
spec 27853 27639 27854
subst 27702 27704 27346 27850 27855
refl 27698
law 27857
subst 27701 27697 27346 27856 27858
+ 13094 13447
+ 13051 15860
= 27860 27861
spec 18352 12916 18353
spec 27862 27640 27863
subst 27696 27698 27347 27859 27864
refl 27692
law 27866
subst 27695 27691 27347 27865 27867
+ 13094 13356
+ 13050 15860
= 27869 27870
spec 18352 12914 18353
spec 27871 27641 27872
subst 27690 27692 27348 27868 27873
refl 27686
law 27875
subst 27689 27685 27348 27874 27876
+ 13094 13281
+ 13049 15860
= 27878 27879
spec 18352 12908 18353
spec 27880 27642 27881
subst 27684 27686 27349 27877 27882
refl 27680
law 27884
subst 27683 27679 27349 27883 27885
+ 13094 13225
+ 13048 15860
= 27887 27888
spec 18352 12906 18353
spec 27889 27643 27890
subst 27678 27680 27350 27886 27891
refl 27674
law 27893
subst 27677 27673 27350 27892 27894
+ 13094 13175
+ 13047 15860
= 27896 27897
spec 18352 12902 18353
spec 27898 27644 27899
subst 27672 27674 27351 27895 27900
refl 27668
law 27902
subst 27671 27667 27351 27901 27903
+ 13094 13122
+ 12924 15860
= 27905 27906
spec 18352 12896 18353
spec 27907 27645 27908
subst 27666 27668 27352 27904 27909
+ 13026 13025
+ 12945 27911
+ 13097 13086
+ 13094 27913
= 27914 15860
= 27913 1
+ 12946 12952
+ 12943 27917
+ 12942 27918
+ 12936 27919
+ 12933 27920
+ 12932 27921
+ 12930 27922
+ 12927 27923
+ 12926 27924
+ 12923 27925
+ 12921 27926
+ 12920 27927
+ 12916 27928
+ 12914 27929
+ 12908 27930
+ 12906 27931
+ 12902 27932
+ 12896 27933
+ 12947 27934
+ 13064 13129
+ 13063 27936
+ 13062 27937
+ 12950 27938
+ 13060 27939
+ 13059 27940
+ 13058 27941
+ 13057 27942
+ 13056 27943
+ 13054 27944
+ 13053 27945
+ 13052 27946
+ 13051 27947
+ 13050 27948
+ 13049 27949
+ 13048 27950
+ 13047 27951
+ 12924 27952
+ 13095 27953
= 27954 1
+ 12947 27933
+ 12896 27956
+ 13095 27952
+ 12924 27958
= 27959 13122
= 27958 1
+ 12947 27932
+ 12902 27962
+ 13095 27951
+ 13047 27964
= 27965 13175
= 27964 1
+ 12947 27931
+ 12906 27968
+ 13095 27950
+ 13048 27970
= 27971 13225
= 27970 1
+ 12947 27930
+ 12908 27974
+ 13095 27949
+ 13049 27976
= 27977 13281
= 27976 1
+ 12947 27929
+ 12914 27980
+ 13095 27948
+ 13050 27982
= 27983 13356
= 27982 1
+ 12947 27928
+ 12916 27986
+ 13095 27947
+ 13051 27988
= 27989 13447
= 27988 1
+ 12947 27927
+ 12920 27992
+ 13095 27946
+ 13052 27994
= 27995 13556
= 27994 1
+ 12947 27926
+ 12921 27998
+ 13095 27945
+ 13053 28000
= 28001 13680
= 28000 1
+ 12947 27925
+ 12923 28004
+ 13095 27944
+ 13054 28006
= 28007 13814
= 28006 1
+ 12947 27924
+ 12926 28010
+ 13095 27943
+ 13056 28012
= 28013 13973
= 28012 1
+ 12947 27923
+ 12927 28016
+ 13095 27942
+ 13057 28018
= 28019 14150
= 28018 1
+ 12947 27922
+ 12930 28022
+ 13095 27941
+ 13058 28024
= 28025 14344
= 28024 1
+ 12947 27921
+ 12932 28028
+ 13095 27940
+ 13059 28030
= 28031 14563
= 28030 1
+ 12947 27920
+ 12933 28034
+ 13095 27939
+ 13060 28036
= 28037 14790
= 28036 1
+ 12947 27919
+ 12936 28040
+ 13095 27938
+ 12950 28042
= 28043 15026
= 28042 1
+ 12947 27918
+ 12942 28046
+ 13095 27937
+ 13062 28048
= 28049 15287
= 28048 1
+ 12947 27917
+ 12943 28052
+ 13095 27936
+ 13063 28054
= 28055 15566
+ 13095 15862
+ 13064 16181
= 28057 28058
spec 17675 12946 17676
spec 28059 12952 28060
refl 28053
law 28062
subst 28056 28052 12954 28061 28063
+ 13095 15566
+ 13063 16181
= 28065 28066
spec 17675 12943 17676
spec 28067 27917 28068
subst 28051 28053 27630 28064 28069
refl 28047
law 28071
subst 28050 28046 27630 28070 28072
+ 13095 15287
+ 13062 16181
= 28074 28075
spec 17675 12942 17676
spec 28076 27918 28077
subst 28045 28047 27631 28073 28078
refl 28041
law 28080
subst 28044 28040 27631 28079 28081
+ 13095 15026
+ 12950 16181
= 28083 28084
spec 17675 12936 17676
spec 28085 27919 28086
subst 28039 28041 27632 28082 28087
refl 28035
law 28089
subst 28038 28034 27632 28088 28090
+ 13095 14790
+ 13060 16181
= 28092 28093
spec 17675 12933 17676
spec 28094 27920 28095
subst 28033 28035 27633 28091 28096
refl 28029
law 28098
subst 28032 28028 27633 28097 28099
+ 13095 14563
+ 13059 16181
= 28101 28102
spec 17675 12932 17676
spec 28103 27921 28104
subst 28027 28029 27634 28100 28105
refl 28023
law 28107
subst 28026 28022 27634 28106 28108
+ 13095 14344
+ 13058 16181
= 28110 28111
spec 17675 12930 17676
spec 28112 27922 28113
subst 28021 28023 27635 28109 28114
refl 28017
law 28116
subst 28020 28016 27635 28115 28117
+ 13095 14150
+ 13057 16181
= 28119 28120
spec 17675 12927 17676
spec 28121 27923 28122
subst 28015 28017 27636 28118 28123
refl 28011
law 28125
subst 28014 28010 27636 28124 28126
+ 13095 13973
+ 13056 16181
= 28128 28129
spec 17675 12926 17676
spec 28130 27924 28131
subst 28009 28011 27637 28127 28132
refl 28005
law 28134
subst 28008 28004 27637 28133 28135
+ 13095 13814
+ 13054 16181
= 28137 28138
spec 17675 12923 17676
spec 28139 27925 28140
subst 28003 28005 27638 28136 28141
refl 27999
law 28143
subst 28002 27998 27638 28142 28144
+ 13095 13680
+ 13053 16181
= 28146 28147
spec 17675 12921 17676
spec 28148 27926 28149
subst 27997 27999 27639 28145 28150
refl 27993
law 28152
subst 27996 27992 27639 28151 28153
+ 13095 13556
+ 13052 16181
= 28155 28156
spec 17675 12920 17676
spec 28157 27927 28158
subst 27991 27993 27640 28154 28159
refl 27987
law 28161
subst 27990 27986 27640 28160 28162
+ 13095 13447
+ 13051 16181
= 28164 28165
spec 17675 12916 17676
spec 28166 27928 28167
subst 27985 27987 27641 28163 28168
refl 27981
law 28170
subst 27984 27980 27641 28169 28171
+ 13095 13356
+ 13050 16181
= 28173 28174
spec 17675 12914 17676
spec 28175 27929 28176
subst 27979 27981 27642 28172 28177
refl 27975
law 28179
subst 27978 27974 27642 28178 28180
+ 13095 13281
+ 13049 16181
= 28182 28183
spec 17675 12908 17676
spec 28184 27930 28185
subst 27973 27975 27643 28181 28186
refl 27969
law 28188
subst 27972 27968 27643 28187 28189
+ 13095 13225
+ 13048 16181
= 28191 28192
spec 17675 12906 17676
spec 28193 27931 28194
subst 27967 27969 27644 28190 28195
refl 27963
law 28197
subst 27966 27962 27644 28196 28198
+ 13095 13175
+ 13047 16181
= 28200 28201
spec 17675 12902 17676
spec 28202 27932 28203
subst 27961 27963 27645 28199 28204
refl 27957
law 28206
subst 27960 27956 27645 28205 28207
+ 13095 13122
+ 12924 16181
= 28209 28210
spec 17675 12896 17676
spec 28211 27933 28212
subst 27955 27957 27646 28208 28213
+ 12950 13025
+ 12947 28215
+ 13096 13086
+ 13095 28217
= 28218 16181
= 28217 1
+ 12950 13024
+ 12896 28221
+ 13096 13085
+ 12924 28223
= 28224 13122
= 28223 1
+ 12950 13023
+ 12902 28227
+ 13096 13084
+ 13047 28229
= 28230 13175
= 28229 1
+ 12950 13022
+ 12906 28233
+ 13096 13083
+ 13048 28235
= 28236 13225
= 28235 1
+ 12950 13021
+ 12908 28239
+ 13096 13082
+ 13049 28241
= 28242 13281
= 28241 1
+ 12950 13020
+ 12914 28245
+ 13096 13081
+ 13050 28247
= 28248 13356
= 28247 1
+ 12950 13019
+ 12916 28251
+ 13096 13080
+ 13051 28253
= 28254 13447
= 28253 1
+ 12950 13018
+ 12920 28257
+ 13096 13079
+ 13052 28259
= 28260 13556
= 28259 1
+ 12950 13017
+ 12921 28263
+ 13096 13078
+ 13053 28265
= 28266 13680
= 28265 1
+ 12950 13016
+ 12923 28269
+ 13096 13077
+ 13054 28271
= 28272 13814
= 28271 1
+ 12950 13015
+ 12926 28275
+ 13096 13076
+ 13056 28277
= 28278 13973
= 28277 1
+ 12950 13014
+ 12927 28281
+ 13096 13075
+ 13057 28283
= 28284 14150
= 28283 1
+ 12950 13013
+ 12930 28287
+ 13096 13074
+ 13058 28289
= 28290 14344
= 28289 1
+ 12950 13012
+ 12932 28293
+ 13096 13073
+ 13059 28295
= 28296 14563
= 28295 1
+ 12950 13011
+ 12933 28299
+ 13096 13072
+ 13060 28301
= 28302 14790
= 28301 1
+ 12950 13010
+ 12936 28305
+ 13096 13071
+ 12950 28307
= 28308 15026
= 28307 1
+ 12950 13009
+ 12942 28311
+ 13096 13070
+ 13062 28313
= 28314 15287
= 28313 1
+ 12950 13008
+ 12943 28317
+ 13096 13069
+ 13063 28319
= 28320 15566
= 28319 1
+ 12950 13007
+ 12946 28323
+ 13096 13068
+ 13064 28325
= 28326 15862
= 28325 1
+ 12950 12949
+ 12948 28329
+ 13096 13067
+ 13066 28331
= 28332 16183
spec 17850 12949 17851
refl 28330
law 28335
subst 28333 28329 12951 28334 28336
+ 13096 16183
+ 13066 15030
= 28338 28339
spec 17864 12948 17865
spec 28340 12949 28341
subst 28328 28330 12952 28337 28342
refl 28324
law 28344
subst 28327 28323 12952 28343 28345
+ 13096 15862
+ 13064 15030
= 28347 28348
spec 17864 12946 17865
spec 28349 13007 28350
subst 28322 28324 27917 28346 28351
refl 28318
law 28353
subst 28321 28317 27917 28352 28354
+ 13096 15566
+ 13063 15030
= 28356 28357
spec 17864 12943 17865
spec 28358 13008 28359
subst 28316 28318 27918 28355 28360
refl 28312
law 28362
subst 28315 28311 27918 28361 28363
+ 13096 15287
+ 13062 15030
= 28365 28366
spec 17864 12942 17865
spec 28367 13009 28368
subst 28310 28312 27919 28364 28369
refl 28306
law 28371
subst 28309 28305 27919 28370 28372
+ 13096 15026
+ 12950 15030
= 28374 28375
spec 17864 12936 17865
spec 28376 13010 28377
subst 28304 28306 27920 28373 28378
refl 28300
law 28380
subst 28303 28299 27920 28379 28381
+ 13096 14790
+ 13060 15030
= 28383 28384
spec 17864 12933 17865
spec 28385 13011 28386
subst 28298 28300 27921 28382 28387
refl 28294
law 28389
subst 28297 28293 27921 28388 28390
+ 13096 14563
+ 13059 15030
= 28392 28393
spec 17864 12932 17865
spec 28394 13012 28395
subst 28292 28294 27922 28391 28396
refl 28288
law 28398
subst 28291 28287 27922 28397 28399
+ 13096 14344
+ 13058 15030
= 28401 28402
spec 17864 12930 17865
spec 28403 13013 28404
subst 28286 28288 27923 28400 28405
refl 28282
law 28407
subst 28285 28281 27923 28406 28408
+ 13096 14150
+ 13057 15030
= 28410 28411
spec 17864 12927 17865
spec 28412 13014 28413
subst 28280 28282 27924 28409 28414
refl 28276
law 28416
subst 28279 28275 27924 28415 28417
+ 13096 13973
+ 13056 15030
= 28419 28420
spec 17864 12926 17865
spec 28421 13015 28422
subst 28274 28276 27925 28418 28423
refl 28270
law 28425
subst 28273 28269 27925 28424 28426
+ 13096 13814
+ 13054 15030
= 28428 28429
spec 17864 12923 17865
spec 28430 13016 28431
subst 28268 28270 27926 28427 28432
refl 28264
law 28434
subst 28267 28263 27926 28433 28435
+ 13096 13680
+ 13053 15030
= 28437 28438
spec 17864 12921 17865
spec 28439 13017 28440
subst 28262 28264 27927 28436 28441
refl 28258
law 28443
subst 28261 28257 27927 28442 28444
+ 13096 13556
+ 13052 15030
= 28446 28447
spec 17864 12920 17865
spec 28448 13018 28449
subst 28256 28258 27928 28445 28450
refl 28252
law 28452
subst 28255 28251 27928 28451 28453
+ 13096 13447
+ 13051 15030
= 28455 28456
spec 17864 12916 17865
spec 28457 13019 28458
subst 28250 28252 27929 28454 28459
refl 28246
law 28461
subst 28249 28245 27929 28460 28462
+ 13096 13356
+ 13050 15030
= 28464 28465
spec 17864 12914 17865
spec 28466 13020 28467
subst 28244 28246 27930 28463 28468
refl 28240
law 28470
subst 28243 28239 27930 28469 28471
+ 13096 13281
+ 13049 15030
= 28473 28474
spec 17864 12908 17865
spec 28475 13021 28476
subst 28238 28240 27931 28472 28477
refl 28234
law 28479
subst 28237 28233 27931 28478 28480
+ 13096 13225
+ 13048 15030
= 28482 28483
spec 17864 12906 17865
spec 28484 13022 28485
subst 28232 28234 27932 28481 28486
refl 28228
law 28488
subst 28231 28227 27932 28487 28489
+ 13096 13175
+ 13047 15030
= 28491 28492
spec 17864 12902 17865
spec 28493 13023 28494
subst 28226 28228 27933 28490 28495
refl 28222
law 28497
subst 28225 28221 27933 28496 28498
+ 13096 13122
+ 12924 15030
= 28500 28501
spec 17864 12896 17865
spec 28502 13024 28503
subst 28220 28222 27934 28499 28504
refl 28216
law 28506
subst 28219 28215 27934 28505 28507
spec 17964 13025 17970
subst 27916 28216 27935 28508 28509
subst 27916 27935 27646 28214 28510
refl 27912
law 28512
subst 27915 27911 27646 28511 28513
+ 13098 1
+ 13094 17962
= 28515 28516
+ 18347 5
+ 28518 1
= 28519 18348
all 28520
spec 23 12945 2542
spec 28521 13026 28522
spec 28517 13025 28523
subst 27629 27912 27647 28514 28524
subst 27629 27647 27352 27910 28525
refl 27625
law 28527
subst 27628 27624 27352 28526 28528
+ 13099 1
+ 13093 28515
= 28530 28531
+ 27471 5
+ 28533 1
= 28534 27472
all 28535
spec 23 12944 2542
spec 28536 13027 28537
spec 28532 13025 28538
subst 27335 27625 27353 28529 28539
subst 27335 27353 27097 27623 28540
refl 27331
law 28542
subst 27334 27330 27097 28541 28543
+ 13100 1
+ 13092 28530
= 28545 28546
spec 17983 13028 17984
spec 28547 13025 28548
subst 27082 27331 27098 28544 28549
subst 27082 27098 26844 27329 28550
refl 27078
law 28552
subst 27081 27077 26844 28551 28553
+ 13101 1
+ 13091 28545
= 28555 28556
spec 17998 13029 17999
spec 28557 13025 28558
subst 26829 27078 26845 28554 28559
subst 26829 26845 26602 27076 28560
refl 26825
law 28562
subst 26828 26824 26602 28561 28563
+ 13102 1
+ 12947 28555
= 28565 28566
+ 13095 5
+ 28568 1
= 28569 26700
all 28570
spec 23 12934 2542
spec 28571 13030 28572
spec 28567 13025 28573
subst 26588 26825 26603 28564 28574
subst 26588 26603 26398 26823 28575
refl 26584
law 28577
subst 26587 26583 26398 28576 28578
+ 13103 1
+ 12946 28565
= 28580 28581
spec 18402 13031 18403
spec 28582 13025 28583
subst 26386 26584 26399 28579 28584
subst 26386 26399 26212 26582 28585
refl 26382
law 28587
subst 26385 26381 26212 28586 28588
+ 13104 1
+ 13090 28580
= 28590 28591
spec 18417 13032 18418
spec 28592 13025 28593
subst 26201 26382 26213 28589 28594
subst 26201 26213 26022 26380 28595
refl 26197
law 28597
subst 26200 26196 26022 28596 28598
+ 13105 1
+ 12940 28590
= 28600 28601
+ 13092 5
+ 28603 1
= 28604 26099
all 28605
spec 23 12928 2542
spec 28606 13033 28607
spec 28602 13025 28608
subst 26011 26197 26023 28599 28609
subst 26011 26023 25869 26195 28610
refl 26007
law 28612
subst 26010 26006 25869 28611 28613
+ 13106 1
+ 12938 28600
= 28615 28616
spec 18013 13034 18014
spec 28617 13025 28618
subst 25860 26007 25870 28614 28619
subst 25860 25870 25713 26005 28620
refl 25856
law 28622
subst 25859 25855 25713 28621 28623
+ 13107 1
+ 12936 28615
= 28625 28626
+ 12950 5
+ 28628 1
= 28629 25776
all 28630
spec 23 12924 2542
spec 28631 13035 28632
spec 28627 13025 28633
subst 25704 25856 25714 28624 28634
subst 25704 25714 25578 25854 28635
refl 25700
law 28637
subst 25703 25699 25578 28636 28638
+ 13108 1
+ 13089 28625
= 28640 28641
spec 18028 13036 18029
spec 28642 13025 28643
subst 25570 25700 25579 28639 28644
subst 25570 25579 25476 25698 28645
refl 25566
law 28647
subst 25569 25565 25476 28646 28648
+ 13109 1
+ 12934 28640
= 28650 28651
spec 18432 13037 18433
spec 28652 13025 28653
subst 25470 25566 25477 28649 28654
subst 25470 25477 25369 25564 28655
refl 25466
law 28657
subst 25469 25465 25369 28656 28658
+ 13110 1
+ 13088 28650
= 28660 28661
+ 25411 5
+ 28663 1
= 28664 25412
all 28665
spec 23 12918 2542
spec 28666 13038 28667
spec 28662 13025 28668
subst 25363 25466 25370 28659 28669
subst 25363 25370 25301 25464 28670
refl 25359
law 28672
subst 25362 25358 25301 28671 28673
+ 13111 1
+ 12930 28660
= 28675 28676
spec 18447 13039 18448
spec 28677 13025 28678
subst 25297 25359 25302 28674 28679
subst 25297 25302 25235 25357 28680
refl 25293
law 28682
subst 25296 25292 25235 28681 28683
+ 13112 1
+ 13087 28675
= 28685 28686
spec 18043 13040 18044
spec 28687 13025 28688
subst 25231 25293 25236 28684 28689
subst 25231 25236 25201 25291 28690
refl 25227
law 28692
subst 25230 25226 25201 28691 28693
+ 13113 1
+ 12928 28685
= 28695 28696
spec 18462 13041 18463
spec 28697 13025 28698
subst 25199 25227 25202 28694 28699
subst 25199 25202 25187 25225 28700
refl 25195
law 28702
subst 25198 25194 25187 28701 28703
+ 13114 1
+ 12926 28695
= 28705 28706
spec 18058 13042 18059
spec 28707 13025 28708
subst 25186 25195 25188 28704 28709
subst 25186 25188 25169 25193 28710
refl 25182
law 28712
subst 25185 25181 25169 28711 28713
+ 13115 1
+ 12925 28705
= 28715 28716
+ 12938 5
+ 28718 1
= 28719 25174
all 28720
spec 23 12898 2542
spec 28721 13043 28722
spec 28717 13025 28723
subst 25168 25182 25170 28714 28724
subst 25168 25170 12989 25180 28725
+ 13044 2384
+ 13115 12892
= 28728 28715
= 12892 1
+ 12926 24250
+ 12921 28731
+ 12908 28732
+ 12902 28733
+ 12943 12946
+ 12933 28735
+ 12932 28736
+ 12930 28737
+ 12927 28738
+ 12923 28739
+ 12920 28740
+ 12916 28741
+ 12914 28742
+ 12906 28743
+ 12896 28744
+ 28734 28745
+ 13056 24255
+ 13053 28747
+ 13049 28748
+ 13047 28749
+ 13063 13064
+ 13060 28751
+ 13059 28752
+ 13058 28753
+ 13057 28754
+ 13054 28755
+ 13052 28756
+ 13051 28757
+ 13050 28758
+ 13048 28759
+ 12924 28760
+ 28750 28761
= 28762 1
+ 12896 13023
+ 12902 28764
+ 13047 13122
+ 12924 13175
= 28766 28767
spec 13184 12896 13185
spec 28768 13023 28769
+ 28733 28745
+ 12902 28771
+ 28749 28761
+ 13047 28773
= 28774 13175
= 28773 1
+ 12906 13021
+ 12896 28777
+ 12908 28778
+ 13048 13082
+ 12924 28780
+ 13049 28781
= 28782 1
+ 12908 28777
+ 12896 28784
+ 13049 28780
+ 12924 28786
= 28787 13122
+ 13049 13225
+ 13048 13281
= 28789 28790
spec 13289 12906 13290
spec 28791 13021 28792
refl 28785
law 28794
subst 28788 28784 13023 28793 28795
+ 13049 13122
+ 12924 13281
= 28797 28798
spec 13289 12896 13290
spec 28799 28777 28800
subst 28783 28785 28764 28796 28801
+ 28732 28745
+ 12908 28803
+ 28748 28761
+ 13049 28805
= 28806 13281
= 28805 1
+ 12920 13017
+ 12916 28809
+ 12914 28810
+ 12906 28811
+ 12896 28812
+ 12921 28813
+ 13052 13078
+ 13051 28815
+ 13050 28816
+ 13048 28817
+ 12924 28818
+ 13053 28819
= 28820 1
+ 12921 28812
+ 12896 28822
+ 13053 28818
+ 12924 28824
= 28825 13122
= 28824 1
+ 12921 28811
+ 12906 28828
+ 13053 28817
+ 13048 28830
= 28831 13225
= 28830 1
+ 12921 28810
+ 12914 28834
+ 13053 28816
+ 13050 28836
= 28837 13356
= 28836 1
+ 12921 28809
+ 12916 28840
+ 13053 28815
+ 13051 28842
= 28843 13447
+ 13053 13556
+ 13052 13680
= 28845 28846
spec 13688 12920 13689
spec 28847 13017 28848
refl 28841
law 28850
subst 28844 28840 13019 28849 28851
spec 22365 28809 22366
subst 28839 28841 13020 28852 28853
refl 28835
law 28855
subst 28838 28834 13020 28854 28856
spec 22373 28810 22374
subst 28833 28835 13021 28857 28858
refl 28829
law 28860
subst 28832 28828 13021 28859 28861
spec 22391 28811 22392
subst 28827 28829 28777 28862 28863
refl 28823
law 28865
subst 28826 28822 28777 28864 28866
spec 22409 28812 22410
subst 28821 28823 28778 28867 28868
+ 28731 28745
+ 12921 28870
+ 28747 28761
+ 13053 28872
= 28873 13680
= 28872 1
+ 12923 13015
+ 12920 28876
+ 12916 28877
+ 12914 28878
+ 12906 28879
+ 12896 28880
+ 12926 28881
+ 13054 13076
+ 13052 28883
+ 13051 28884
+ 13050 28885
+ 13048 28886
+ 12924 28887
+ 13056 28888
= 28889 1
+ 12926 28880
+ 12896 28891
+ 13056 28887
+ 12924 28893
= 28894 13122
= 28893 1
+ 12926 28879
+ 12906 28897
+ 13056 28886
+ 13048 28899
= 28900 13225
= 28899 1
+ 12926 28878
+ 12914 28903
+ 13056 28885
+ 13050 28905
= 28906 13356
= 28905 1
+ 12926 28877
+ 12916 28909
+ 13056 28884
+ 13051 28911
= 28912 13447
= 28911 1
+ 12926 28876
+ 12920 28915
+ 13056 28883
+ 13052 28917
= 28918 13556
+ 13056 13814
+ 13054 13973
= 28920 28921
spec 13982 12923 13983
spec 28922 13015 28923
refl 28916
law 28925
subst 28919 28915 13017 28924 28926
+ 13056 13556
+ 13052 13973
= 28928 28929
spec 13982 12920 13983
spec 28930 28876 28931
subst 28914 28916 28809 28927 28932
refl 28910
law 28934
subst 28913 28909 28809 28933 28935
spec 22565 28877 22566
subst 28908 28910 28810 28936 28937
refl 28904
law 28939
subst 28907 28903 28810 28938 28940
spec 22573 28878 22574
subst 28902 28904 28811 28941 28942
refl 28898
law 28944
subst 28901 28897 28811 28943 28945
spec 22591 28879 22592
subst 28896 28898 28812 28946 28947
refl 28892
law 28949
subst 28895 28891 28812 28948 28950
spec 22609 28880 22610
subst 28890 28892 28813 28951 28952
+ 24250 28745
+ 12926 28954
+ 24255 28761
+ 13056 28956
= 28957 13973
= 28956 1
+ 12933 13010
+ 12932 28960
+ 12930 28961
+ 12927 28962
+ 12923 28963
+ 12920 28964
+ 12916 28965
+ 12914 28966
+ 12906 28967
+ 12896 28968
+ 12936 28969
+ 13060 13071
+ 13059 28971
+ 13058 28972
+ 13057 28973
+ 13054 28974
+ 13052 28975
+ 13051 28976
+ 13050 28977
+ 13048 28978
+ 12924 28979
+ 12950 28980
= 28981 1
+ 12936 28968
+ 12896 28983
+ 12950 28979
+ 12924 28985
= 28986 13122
= 28985 1
+ 12936 28967
+ 12906 28989
+ 12950 28978
+ 13048 28991
= 28992 13225
= 28991 1
+ 12936 28966
+ 12914 28995
+ 12950 28977
+ 13050 28997
= 28998 13356
= 28997 1
+ 12936 28965
+ 12916 29001
+ 12950 28976
+ 13051 29003
= 29004 13447
= 29003 1
+ 12936 28964
+ 12920 29007
+ 12950 28975
+ 13052 29009
= 29010 13556
= 29009 1
+ 12936 28963
+ 12923 29013
+ 12950 28974
+ 13054 29015
= 29016 13814
= 29015 1
+ 12936 28962
+ 12927 29019
+ 12950 28973
+ 13057 29021
= 29022 14150
= 29021 1
+ 12936 28961
+ 12930 29025
+ 12950 28972
+ 13058 29027
= 29028 14344
= 29027 1
+ 12936 28960
+ 12932 29031
+ 12950 28971
+ 13059 29033
= 29034 14563
+ 12950 14790
+ 13060 15026
= 29036 29037
spec 15033 12933 15034
spec 29038 13010 29039
refl 29032
law 29041
subst 29035 29031 13012 29040 29042
+ 12950 14563
+ 13059 15026
= 29044 29045
spec 15033 12932 15034
spec 29046 28960 29047
subst 29030 29032 13013 29043 29048
refl 29026
law 29050
subst 29029 29025 13013 29049 29051
spec 21076 28961 21077
subst 29024 29026 13014 29052 29053
refl 29020
law 29055
subst 29023 29019 13014 29054 29056
spec 21084 28962 21085
subst 29018 29020 13015 29057 29058
refl 29014
law 29060
subst 29017 29013 13015 29059 29061
spec 21102 28963 21103
subst 29012 29014 28876 29062 29063
refl 29008
law 29065
subst 29011 29007 28876 29064 29066
spec 21120 28964 21121
subst 29006 29008 28877 29067 29068
refl 29002
law 29070
subst 29005 29001 28877 29069 29071
spec 21129 28965 21130
subst 29000 29002 28878 29072 29073
refl 28996
law 29075
subst 28999 28995 28878 29074 29076
spec 21138 28966 21139
subst 28994 28996 28879 29077 29078
refl 28990
law 29080
subst 28993 28989 28879 29079 29081
spec 21156 28967 21157
subst 28988 28990 28880 29082 29083
refl 28984
law 29085
subst 28987 28983 28880 29084 29086
spec 21174 28968 21175
subst 28982 28984 28881 29087 29088
+ 24249 28745
+ 12936 29090
+ 24254 28761
+ 12950 29092
= 29093 15026
= 29092 1
+ 12933 13009
+ 12932 29096
+ 12930 29097
+ 12927 29098
+ 12923 29099
+ 12920 29100
+ 12916 29101
+ 12914 29102
+ 12906 29103
+ 12896 29104
+ 12942 29105
+ 13060 13070
+ 13059 29107
+ 13058 29108
+ 13057 29109
+ 13054 29110
+ 13052 29111
+ 13051 29112
+ 13050 29113
+ 13048 29114
+ 12924 29115
+ 13062 29116
= 29117 1
+ 12942 29104
+ 12896 29119
+ 13062 29115
+ 12924 29121
= 29122 13122
= 29121 1
+ 12942 29103
+ 12906 29125
+ 13062 29114
+ 13048 29127
= 29128 13225
= 29127 1
+ 12942 29102
+ 12914 29131
+ 13062 29113
+ 13050 29133
= 29134 13356
= 29133 1
+ 12942 29101
+ 12916 29137
+ 13062 29112
+ 13051 29139
= 29140 13447
= 29139 1
+ 12942 29100
+ 12920 29143
+ 13062 29111
+ 13052 29145
= 29146 13556
= 29145 1
+ 12942 29099
+ 12923 29149
+ 13062 29110
+ 13054 29151
= 29152 13814
= 29151 1
+ 12942 29098
+ 12927 29155
+ 13062 29109
+ 13057 29157
= 29158 14150
= 29157 1
+ 12942 29097
+ 12930 29161
+ 13062 29108
+ 13058 29163
= 29164 14344
= 29163 1
+ 12942 29096
+ 12932 29167
+ 13062 29107
+ 13059 29169
= 29170 14563
+ 13062 14790
+ 13060 15287
= 29172 29173
spec 15296 12933 15297
spec 29174 13009 29175
refl 29168
law 29177
subst 29171 29167 28960 29176 29178
+ 13062 14563
+ 13059 15287
= 29180 29181
spec 15296 12932 15297
spec 29182 29096 29183
subst 29166 29168 28961 29179 29184
refl 29162
law 29186
subst 29165 29161 28961 29185 29187
spec 21278 29097 21279
subst 29160 29162 28962 29188 29189
refl 29156
law 29191
subst 29159 29155 28962 29190 29192
spec 21286 29098 21287
subst 29154 29156 28963 29193 29194
refl 29150
law 29196
subst 29153 29149 28963 29195 29197
spec 21304 29099 21305
subst 29148 29150 28964 29198 29199
refl 29144
law 29201
subst 29147 29143 28964 29200 29202
spec 21322 29100 21323
subst 29142 29144 28965 29203 29204
refl 29138
law 29206
subst 29141 29137 28965 29205 29207
spec 21331 29101 21332
subst 29136 29138 28966 29208 29209
refl 29132
law 29211
subst 29135 29131 28966 29210 29212
spec 21340 29102 21341
subst 29130 29132 28967 29213 29214
refl 29126
law 29216
subst 29129 29125 28967 29215 29217
spec 21358 29103 21359
subst 29124 29126 28968 29218 29219
refl 29120
law 29221
subst 29123 29119 28968 29220 29222
spec 21376 29104 21377
subst 29118 29120 28969 29223 29224
+ 13007 28745
+ 12942 29226
+ 13068 28761
+ 13062 29228
= 29229 15287
= 29228 1
+ 12946 12949
+ 12943 29232
+ 12933 29233
+ 12932 29234
+ 12930 29235
+ 12927 29236
+ 12923 29237
+ 12920 29238
+ 12916 29239
+ 12914 29240
+ 12906 29241
+ 12896 29242
+ 12948 29243
+ 13064 13067
+ 13063 29245
+ 13060 29246
+ 13059 29247
+ 13058 29248
+ 13057 29249
+ 13054 29250
+ 13052 29251
+ 13051 29252
+ 13050 29253
+ 13048 29254
+ 12924 29255
+ 13066 29256
= 29257 1
+ 12948 29242
+ 12896 29259
+ 13066 29255
+ 12924 29261
= 29262 13122
= 29261 1
+ 12948 29241
+ 12906 29265
+ 13066 29254
+ 13048 29267
= 29268 13225
= 29267 1
+ 12948 29240
+ 12914 29271
+ 13066 29253
+ 13050 29273
= 29274 13356
= 29273 1
+ 12948 29239
+ 12916 29277
+ 13066 29252
+ 13051 29279
= 29280 13447
= 29279 1
+ 12948 29238
+ 12920 29283
+ 13066 29251
+ 13052 29285
= 29286 13556
= 29285 1
+ 12948 29237
+ 12923 29289
+ 13066 29250
+ 13054 29291
= 29292 13814
= 29291 1
+ 12948 29236
+ 12927 29295
+ 13066 29249
+ 13057 29297
= 29298 14150
= 29297 1
+ 12948 29235
+ 12930 29301
+ 13066 29248
+ 13058 29303
= 29304 14344
= 29303 1
+ 12948 29234
+ 12932 29307
+ 13066 29247
+ 13059 29309
= 29310 14563
= 29309 1
+ 12948 29233
+ 12933 29313
+ 13066 29246
+ 13060 29315
= 29316 14790
= 29315 1
+ 12948 29232
+ 12943 29319
+ 13066 29245
+ 13063 29321
= 29322 15566
+ 13066 15862
+ 13064 16183
= 29324 29325
spec 16192 12946 16193
spec 29326 12949 29327
refl 29320
law 29329
subst 29323 29319 13008 29328 29330
+ 13066 15566
+ 13063 16183
= 29332 29333
spec 16192 12943 16193
spec 29334 29232 29335
subst 29318 29320 13009 29331 29336
refl 29314
law 29338
subst 29317 29313 13009 29337 29339
spec 24362 29233 24363
subst 29312 29314 29096 29340 29341
refl 29308
law 29343
subst 29311 29307 29096 29342 29344
spec 24371 29234 24372
subst 29306 29308 29097 29345 29346
refl 29302
law 29348
subst 29305 29301 29097 29347 29349
spec 21884 29235 21885
subst 29300 29302 29098 29350 29351
refl 29296
law 29353
subst 29299 29295 29098 29352 29354
spec 21892 29236 21893
subst 29294 29296 29099 29355 29356
refl 29290
law 29358
subst 29293 29289 29099 29357 29359
spec 21910 29237 21911
subst 29288 29290 29100 29360 29361
refl 29284
law 29363
subst 29287 29283 29100 29362 29364
spec 21928 29238 21929
subst 29282 29284 29101 29365 29366
refl 29278
law 29368
subst 29281 29277 29101 29367 29369
spec 21937 29239 21938
subst 29276 29278 29102 29370 29371
refl 29272
law 29373
subst 29275 29271 29102 29372 29374
spec 21946 29240 21947
subst 29270 29272 29103 29375 29376
refl 29266
law 29378
subst 29269 29265 29103 29377 29379
spec 21964 29241 21965
subst 29264 29266 29104 29380 29381
refl 29260
law 29383
subst 29263 29259 29104 29382 29384
spec 21982 29242 21983
subst 29258 29260 29105 29385 29386
+ 12949 28745
+ 12948 29388
+ 13067 28761
+ 13066 29390
= 29391 16183
= 29390 1
+ 12949 28744
+ 12896 29394
+ 13067 28760
+ 12924 29396
= 29397 13122
= 29396 1
+ 12949 28743
+ 12906 29400
+ 13067 28759
+ 13048 29402
= 29403 13225
= 29402 1
+ 12949 28742
+ 12914 29406
+ 13067 28758
+ 13050 29408
= 29409 13356
= 29408 1
+ 12949 28741
+ 12916 29412
+ 13067 28757
+ 13051 29414
= 29415 13447
= 29414 1
+ 12949 28740
+ 12920 29418
+ 13067 28756
+ 13052 29420
= 29421 13556
= 29420 1
+ 12949 28739
+ 12923 29424
+ 13067 28755
+ 13054 29426
= 29427 13814
= 29426 1
+ 12949 28738
+ 12927 29430
+ 13067 28754
+ 13057 29432
= 29433 14150
= 29432 1
+ 12949 28737
+ 12930 29436
+ 13067 28753
+ 13058 29438
= 29439 14344
= 29438 1
+ 12949 28736
+ 12932 29442
+ 13067 28752
+ 13059 29444
= 29445 14563
= 29444 1
+ 12949 28735
+ 12933 29448
+ 13067 28751
+ 13060 29450
= 29451 14790
= 29450 1
+ 12949 12946
+ 12943 29454
+ 13067 13064
+ 13063 29456
= 29457 15566
spec 22058 12946 22059
refl 29455
law 29460
subst 29458 29454 29232 29459 29461
+ 13067 15566
+ 13063 16472
= 29463 29464
spec 16481 12943 16482
spec 29465 12946 29466
subst 29453 29455 29233 29462 29467
refl 29449
law 29469
subst 29452 29448 29233 29468 29470
spec 24413 28735 24414
subst 29447 29449 29234 29471 29472
refl 29443
law 29474
subst 29446 29442 29234 29473 29475
spec 24422 28736 24423
subst 29441 29443 29235 29476 29477
refl 29437
law 29479
subst 29440 29436 29235 29478 29480
+ 13067 14344
+ 13058 16472
= 29482 29483
spec 16481 12930 16482
spec 29484 28737 29485
subst 29435 29437 29236 29481 29486
refl 29431
law 29488
subst 29434 29430 29236 29487 29489
spec 22066 28738 22067
subst 29429 29431 29237 29490 29491
refl 29425
law 29493
subst 29428 29424 29237 29492 29494
spec 22084 28739 22085
subst 29423 29425 29238 29495 29496
refl 29419
law 29498
subst 29422 29418 29238 29497 29499
spec 22102 28740 22103
subst 29417 29419 29239 29500 29501
refl 29413
law 29503
subst 29416 29412 29239 29502 29504
spec 22111 28741 22112
subst 29411 29413 29240 29505 29506
refl 29407
law 29508
subst 29410 29406 29240 29507 29509
spec 22120 28742 22121
subst 29405 29407 29241 29510 29511
refl 29401
law 29513
subst 29404 29400 29241 29512 29514
spec 22138 28743 22139
subst 29399 29401 29242 29515 29516
refl 29395
law 29518
subst 29398 29394 29242 29517 29519
spec 22156 28744 22157
subst 29393 29395 29243 29520 29521
refl 29389
law 29523
subst 29392 29388 29243 29522 29524
spec 16652 28745 16658
subst 29231 29389 29244 29525 29526
subst 29231 29244 29105 29387 29527
refl 29227
law 29529
subst 29230 29226 29105 29528 29530
+ 24254 1
+ 13062 16650
= 29532 29533
spec 16701 13007 16702
spec 29534 28745 29535
subst 29095 29227 29106 29531 29536
subst 29095 29106 28969 29225 29537
refl 29091
law 29539
subst 29094 29090 28969 29538 29540
+ 24255 1
+ 12950 29532
= 29542 29543
spec 16716 24249 16717
spec 29544 28745 29545
subst 28959 29091 28970 29541 29546
subst 28959 28970 28881 29089 29547
refl 28955
law 29549
subst 28958 28954 28881 29548 29550
+ 28747 1
+ 13056 29542
= 29552 29553
spec 16791 24250 16792
spec 29554 28745 29555
subst 28875 28955 28882 29551 29556
subst 28875 28882 28813 28953 29557
refl 28871
law 29559
subst 28874 28870 28813 29558 29560
+ 28748 1
+ 13053 29552
= 29562 29563
spec 16821 28731 16822
spec 29564 28745 29565
subst 28808 28871 28814 29561 29566
subst 28808 28814 28778 28869 29567
refl 28804
law 29569
subst 28807 28803 28778 29568 29570
+ 28749 1
+ 13049 29562
= 29572 29573
spec 16881 28732 16882
spec 29574 28745 29575
subst 28776 28804 28779 29571 29576
subst 28776 28779 28764 28802 29577
refl 28772
law 29579
subst 28775 28771 28764 29578 29580
+ 28750 1
+ 13047 29572
= 29582 29583
spec 16911 28733 16912
spec 29584 28745 29585
subst 28763 28772 28765 29581 29586
subst 28763 28765 13025 28770 29587
+ 28734 2383
+ 28750 12891
= 29590 29582
= 12891 1
+ 12932 12946
+ 12930 29593
+ 12920 29594
+ 12914 29595
+ 12906 29596
+ 12933 12943
+ 12927 29598
+ 12923 29599
+ 12916 29600
+ 12896 29601
+ 29597 29602
+ 13059 13064
+ 13058 29604
+ 13052 29605
+ 13050 29606
+ 13048 29607
+ 13060 13063
+ 13057 29609
+ 13054 29610
+ 13051 29611
+ 12924 29612
+ 29608 29613
= 29614 1
+ 12896 28743
+ 12906 29616
+ 13048 13122
+ 12924 13225
= 29618 29619
spec 13232 12896 13233
spec 29620 28743 29621
+ 29596 29602
+ 12906 29623
+ 29607 29613
+ 13048 29625
= 29626 13225
= 29625 1
+ 12896 28742
+ 12914 29629
+ 13050 13122
+ 12924 13356
= 29631 29632
spec 13364 12896 13365
spec 29633 28742 29634
+ 29595 29602
+ 12914 29636
+ 29606 29613
+ 13050 29638
= 29639 13356
= 29638 1
+ 12916 28740
+ 12896 29642
+ 12920 29643
+ 13051 28756
+ 12924 29645
+ 13052 29646
= 29647 1
+ 12920 29642
+ 12896 29649
+ 13052 29645
+ 12924 29651
= 29652 13122
spec 22265 28740 22266
refl 29650
law 29655
subst 29653 29649 28742 29654 29656
spec 22309 29642 22310
subst 29648 29650 29629 29657 29658
+ 29594 29602
+ 12920 29660
+ 29605 29613
+ 13052 29662
= 29663 13556
= 29662 1
+ 12927 28737
+ 12923 29666
+ 12916 29667
+ 12896 29668
+ 12930 29669
+ 13057 28753
+ 13054 29671
+ 13051 29672
+ 12924 29673
+ 13058 29674
= 29675 1
+ 12930 29668
+ 12896 29677
+ 13058 29673
+ 12924 29679
= 29680 13122
= 29679 1
+ 12930 29667
+ 12916 29683
+ 13058 29672
+ 13051 29685
= 29686 13447
= 29685 1
+ 12930 29666
+ 12923 29689
+ 13058 29671
+ 13054 29691
= 29692 13814
+ 13058 14150
= 29694 22801
spec 14352 12927 14353
spec 29695 28737 29696
refl 29690
law 29698
subst 29693 29689 28739 29697 29699
+ 13058 13814
+ 13054 14344
= 29701 29702
spec 14352 12923 14353
spec 29703 29666 29704
subst 29688 29690 28740 29700 29705
refl 29684
law 29707
subst 29687 29683 28740 29706 29708
+ 13058 13447
+ 13051 14344
= 29710 29711
spec 14352 12916 14353
spec 29712 29667 29713
subst 29682 29684 29642 29709 29714
refl 29678
law 29716
subst 29681 29677 29642 29715 29717
spec 22793 29668 22794
subst 29676 29678 29643 29718 29719
+ 29593 29602
+ 12930 29721
+ 29604 29613
+ 13058 29723
= 29724 14344
= 29723 1
+ 12927 28736
+ 12923 29727
+ 12916 29728
+ 12896 29729
+ 12932 29730
+ 13057 28752
+ 13054 29732
+ 13051 29733
+ 12924 29734
+ 13059 29735
= 29736 1
+ 12932 29729
+ 12896 29738
+ 13059 29734
+ 12924 29740
= 29741 13122
= 29740 1
+ 12932 29728
+ 12916 29744
+ 13059 29733
+ 13051 29746
= 29747 13447
= 29746 1
+ 12932 29727
+ 12923 29750
+ 13059 29732
+ 13054 29752
= 29753 13814
spec 20680 28736 20681
refl 29751
law 29756
subst 29754 29750 29666 29755 29757
spec 20698 29727 20699
subst 29749 29751 29667 29758 29759
refl 29745
law 29761
subst 29748 29744 29667 29760 29762
spec 20725 29728 20726
subst 29743 29745 29668 29763 29764
refl 29739
law 29766
subst 29742 29738 29668 29765 29767
spec 20770 29729 20771
subst 29737 29739 29669 29768 29769
+ 12946 29602
+ 12932 29771
+ 13064 29613
+ 13059 29773
= 29774 14563
= 29773 1
+ 12946 29601
+ 12896 29777
+ 13064 29612
+ 12924 29779
= 29780 13122
= 29779 1
+ 12946 29600
+ 12916 29783
+ 13064 29611
+ 13051 29785
= 29786 13447
= 29785 1
+ 12946 29599
+ 12923 29789
+ 13064 29610
+ 13054 29791
= 29792 13814
= 29791 1
+ 12946 29598
+ 12927 29795
+ 13064 29609
+ 13057 29797
= 29798 14150
= 29797 1
+ 12946 12943
+ 12933 29801
+ 13064 13063
+ 13060 29803
= 29804 14790
+ 1 13064
= 15862 29806
spec 15 12946 2542
spec 29807 12943 29808
refl 29802
law 29810
subst 29805 29801 28735 29809 29811
spec 24296 12943 24297
subst 29800 29802 28736 29812 29813
refl 29796
law 29815
subst 29799 29795 28736 29814 29816
spec 21690 29598 21691
subst 29794 29796 29727 29817 29818
refl 29790
law 29820
subst 29793 29789 29727 29819 29821
spec 21708 29599 21709
subst 29788 29790 29728 29822 29823
refl 29784
law 29825
subst 29787 29783 29728 29824 29826
spec 21735 29600 21736
subst 29782 29784 29729 29827 29828
refl 29778
law 29830
subst 29781 29777 29729 29829 29831
spec 21780 29601 21781
subst 29776 29778 29730 29832 29833
refl 29772
law 29835
subst 29775 29771 29730 29834 29836
+ 29604 1
= 29838 24304
spec 16746 12946 16747
spec 29839 29602 29840
subst 29726 29772 29731 29837 29841
subst 29726 29731 29669 29770 29842
refl 29722
law 29844
subst 29725 29721 29669 29843 29845
+ 29605 1
+ 13058 29838
= 29847 29848
spec 16761 29593 16762
spec 29849 29602 29850
subst 29665 29722 29670 29846 29851
subst 29665 29670 29643 29720 29852
refl 29661
law 29854
subst 29664 29660 29643 29853 29855
+ 29606 1
+ 13052 29847
= 29857 29858
spec 16836 29594 16837
spec 29859 29602 29860
subst 29641 29661 29644 29856 29861
subst 29641 29644 29629 29659 29862
refl 29637
law 29864
subst 29640 29636 29629 29863 29865
+ 29607 1
+ 13050 29857
= 29867 29868
spec 16866 29595 16867
spec 29869 29602 29870
subst 29628 29637 29630 29866 29871
subst 29628 29630 29616 29635 29872
refl 29624
law 29874
subst 29627 29623 29616 29873 29875
+ 29608 1
+ 13048 29867
= 29877 29878
spec 16896 29596 16897
spec 29879 29602 29880
subst 29615 29624 29617 29876 29881
subst 29615 29617 28745 29622 29882
+ 29597 2382
+ 29608 12890
= 29885 29877
= 12890 1
* 375 18482
* 371 18492
= 29889 1
* 375 18472
* 375 18481
+ 29891 29892
* 371 18491
+ 18517 29894
= 29895 1
+ 12896 29892
+ 12924 29894
= 29898 13122
= 29894 1
* 375 18473
* 375 18480
+ 29901 29902
* 371 843
* 371 18490
+ 29904 29905
= 29906 1
+ 12916 29902
+ 13051 29905
= 29909 13447
= 29905 1
* 375 18474
* 375 18479
+ 29912 29913
* 371 18484
* 371 18489
+ 29915 29916
= 29917 1
+ 12923 29913
+ 13054 29916
= 29920 13814
= 29916 1
* 375 18475
* 375 18478
+ 29923 29924
* 371 18485
* 371 18488
+ 29926 29927
= 29928 1
+ 12927 29924
+ 13057 29927
= 29931 14150
= 29927 1
* 375 18476
* 375 18477
+ 29934 29935
* 371 18486
* 371 18487
+ 29937 29938
= 29939 1
+ 12933 29935
+ 13060 29938
= 29942 14790
= 29938 1
* 94 423
* 391 422
= 29946 1963
refl 29945
law 29948
subst 29947 423 12895 19228 29949
* 866 391
spec 19197 391 19198
* 475 391
* 406 387
= 29954 18572
refl 29953
law 29956
subst 29955 475 866 19203 29957
= 1 29954
spec 19210 391 19213
subst 29959 29953 29935 29960 29957
subst 29944 29953 29951 29958 29961
subst 29944 29951 29945 29952 29962
subst 29944 29945 12943 29950 29963
refl 29941
law 29965
subst 29943 29935 12943 29964 29966
+ 1 29938
= 29939 29968
= 29937 1
* 17 405
* 94 430
= 29972 2098
refl 29971
law 29974
subst 29973 405 12903 19190 29975
* 857 387
spec 19235 387 19236
* 462 387
* 461 390
= 29980 18619
refl 29979
law 29982
subst 29981 462 857 19241 29983
= 1 29980
spec 19248 387 19249
subst 29985 29979 29934 29986 29983
subst 29970 29979 29977 29984 29987
subst 29970 29977 29971 29978 29988
subst 29970 29971 12933 29976 29989
refl 29936
law 29991
subst 29969 29934 12933 29990 29992
subst 29940 29941 29598 29967 29993
* 371 18639
+ 29937 1903
= 29995 29996
spec 19266 18476 19267
spec 29997 18477 29998
subst 29933 29936 29598 29994 29999
refl 29930
law 30001
subst 29932 29924 29598 30000 30002
+ 1 29927
= 29928 30004
= 29926 1
* 5 413
* 17 412
= 30008 67
refl 30007
law 30010
subst 30009 413 12911 19362 30011
* 843 390
spec 19287 390 19288
* 1902 390
* 476 386
= 30016 18473
refl 30015
law 30018
subst 30017 1902 843 19293 30019
= 1 30016
spec 19300 390 19301
subst 30021 30015 29923 30022 30019
subst 30006 30015 30013 30020 30023
subst 30006 30013 30007 30014 30024
subst 30006 30007 12927 30012 30025
refl 29925
law 30027
subst 30005 29923 12927 30026 30028
subst 29929 29930 29599 30003 30029
* 371 18696
+ 29926 1903
= 30031 30032
spec 19266 18475 19267
spec 30033 18478 30034
subst 29922 29925 29599 30030 30035
refl 29919
law 30037
subst 29921 29913 29599 30036 30038
+ 1 29916
= 29917 30040
= 29915 1
* 5 405
* 17 430
= 30044 67
refl 30043
law 30046
subst 30045 405 12903 19190 30047
* 843 387
spec 19287 387 19288
* 1902 387
* 476 390
= 30052 18619
refl 30051
law 30054
subst 30053 1902 843 19293 30055
= 1 30052
spec 19300 387 19301
subst 30057 30051 29912 30058 30055
subst 30042 30051 30049 30056 30059
subst 30042 30049 30043 30050 30060
subst 30042 30043 12923 30048 30061
refl 29914
law 30063
subst 30041 29912 12923 30062 30064
subst 29918 29919 29600 30039 30065
* 371 18733
+ 29915 1903
= 30067 30068
spec 19266 18474 19267
spec 30069 18479 30070
subst 29911 29914 29600 30066 30071
refl 29908
law 30073
subst 29910 29902 29600 30072 30074
+ 1 29905
= 29906 30076
= 29904 1
* 1 429
* 5 804
= 30080 56
refl 30079
law 30082
subst 30081 429 12915 19280 30083
* 851 386
spec 19369 386 19370
* 1895 386
* 1894 375
= 30088 851
refl 30087
law 30090
subst 30089 1895 851 19375 30091
= 1 30088
spec 19382 386 19383
subst 30093 30087 29901 30094 30091
subst 30078 30087 30085 30092 30095
subst 30078 30085 30079 30086 30096
subst 30078 30079 12916 30084 30097
refl 29903
law 30099
subst 30077 29901 12916 30098 30100
subst 29907 29908 29601 30075 30101
* 371 18781
+ 29904 1903
= 30103 30104
spec 19266 18473 19267
spec 30105 18480 30106
subst 29900 29903 29601 30102 30107
refl 29897
law 30109
subst 29899 29892 29601 30108 30110
+ 1 29894
= 29895 30112
= 18517 1
* 1 423
= 18709 56
refl 30115
law 30117
subst 30116 423 12895 19228 30118
* 851 391
spec 19369 391 19370
* 1895 391
= 18717 18572
refl 30122
law 30124
subst 30123 1895 851 19375 30125
= 1 18717
spec 19382 391 19383
subst 30127 30122 29891 30128 30125
subst 30114 30122 30120 30126 30129
subst 30114 30120 30115 30121 30130
subst 30114 30115 12896 30119 30131
refl 29893
law 30133
subst 30113 29891 12896 30132 30134
subst 29896 29897 29602 30111 30135
* 371 18818
+ 18517 1903
= 30137 30138
spec 19266 18472 19267
spec 30139 18481 30140
subst 29890 29893 29602 30136 30141
= 12890 1903
refl 2382
law 30144
subst 30143 1984 18482 19103 30145
subst 29887 29888 29602 30142 30146
refl 29884
law 30148
subst 29886 2382 29602 30147 30149
+ 1 12890
= 12891 30151
= 12884 1
* 371 19122
* 374 19129
= 30155 1
* 371 18572
* 371 19121
+ 30157 30158
* 374 18475
* 374 19128
+ 30160 30161
= 30162 1
+ 12906 30158
+ 13048 30161
= 30165 13225
= 30161 1
* 371 18619
* 371 19120
+ 30168 30169
* 374 19115
* 374 19127
+ 30171 30172
= 30173 1
+ 12914 30169
+ 13050 30172
= 30176 13356
= 30172 1
* 371 19114
* 371 19119
+ 30179 30180
* 374 18476
* 374 19126
+ 30182 30183
= 30184 1
+ 12920 30180
+ 13052 30183
= 30187 13556
= 30183 1
* 371 19118
+ 19145 30190
* 374 857
* 374 19125
+ 30192 30193
= 30194 1
+ 12930 30190
+ 13058 30193
= 30197 14344
= 30193 1
* 371 19116
+ 30200 19177
* 374 19117
* 374 19124
+ 30202 30203
= 30204 1
+ 12932 19177
+ 13059 30203
= 30207 14563
= 30203 1
* 391 403
= 30210 1963
refl 19226
law 30212
subst 30211 422 12905 18602 30213
* 856 387
spec 18562 387 18568
* 410 390
= 30217 18619
refl 19239
law 30219
subst 30218 461 856 18574 30220
= 1 30217
spec 18581 387 18587
subst 30222 19239 19177 30223 30220
subst 30209 19239 30215 30221 30224
subst 30209 30215 19226 30216 30225
subst 30209 19226 12946 30214 30226
refl 30206
law 30228
subst 30208 19177 12946 30227 30229
+ 1 30203
= 30204 30231
= 30202 1
* 17 406
* 94 426
= 30235 2098
refl 30234
law 30237
subst 30236 406 12897 18555 30238
* 865 391
spec 18609 391 18615
* 476 391
* 1891 387
= 30243 18572
refl 30242
law 30245
subst 30244 476 865 18621 30246
= 1 30243
spec 18628 391 18629
subst 30248 30242 30200 30249 30246
subst 30233 30242 30240 30247 30250
subst 30233 30240 30234 30241 30251
subst 30233 30234 12932 30239 30252
refl 30201
law 30254
subst 30232 30200 12932 30253 30255
subst 30205 30206 29593 30230 30256
* 374 19259
+ 30202 1915
= 30258 30259
spec 18646 19116 18647
spec 30260 19117 30261
subst 30199 30201 29593 30257 30262
refl 30196
law 30264
subst 30198 30190 29593 30263 30265
+ 1 30193
= 30194 30267
= 30192 1
* 17 818
= 30270 67
refl 19360
law 30272
subst 30271 412 12917 18749 30273
* 850 386
spec 18667 386 18673
* 1900 375
= 30277 851
refl 19373
law 30279
subst 30278 1894 850 18678 30280
= 1 30277
spec 18685 386 18686
subst 30282 19373 19145 30283 30280
subst 30269 19373 30275 30281 30284
subst 30269 30275 19360 30276 30285
subst 30269 19360 12930 30274 30286
refl 30191
law 30288
subst 30268 19145 12930 30287 30289
subst 30195 30196 29594 30266 30290
* 374 19311
+ 30192 1915
= 30292 30293
spec 18646 19115 18647
spec 30294 19118 30295
subst 30189 30191 29594 30291 30296
refl 30186
law 30298
subst 30188 30180 29594 30297 30299
+ 1 30183
= 30184 30301
= 30182 1
* 5 406
* 17 426
= 30305 67
refl 30304
law 30307
subst 30306 406 12897 18555 30308
* 850 391
spec 18667 391 18673
* 1894 391
* 1900 387
= 30313 18572
refl 30312
law 30315
subst 30314 1894 850 18678 30316
= 1 30313
spec 18685 391 18686
subst 30318 30312 30179 30319 30316
subst 30303 30312 30310 30317 30320
subst 30303 30310 30304 30311 30321
subst 30303 30304 12920 30309 30322
refl 30181
law 30324
subst 30302 30179 12920 30323 30325
subst 30185 30186 29595 30300 30326
* 374 19346
+ 30182 1915
= 30328 30329
spec 18646 19114 18647
spec 30330 19119 30331
subst 30178 30181 29595 30327 30332
refl 30175
law 30334
subst 30177 30169 29595 30333 30335
+ 1 30172
= 30173 30337
= 30171 1
* 1 430
* 5 419
= 30341 56
refl 30340
law 30343
subst 30342 430 12913 18660 30344
* 842 390
spec 18756 390 18758
* 1903 390
* 1908 386
= 30349 18473
refl 30348
law 30351
subst 30350 1903 842 18763 30352
= 1 30349
spec 18770 390 18771
subst 30354 30348 30168 30355 30352
subst 30339 30348 30346 30353 30356
subst 30339 30346 30340 30347 30357
subst 30339 30340 12914 30345 30358
refl 30170
law 30360
subst 30338 30168 12914 30359 30361
subst 30174 30175 29596 30336 30362
* 374 19393
+ 30171 1915
= 30364 30365
spec 18646 18619 18647
spec 30366 19120 30367
subst 30167 30170 29596 30363 30368
refl 30164
law 30370
subst 30166 30158 29596 30369 30371
+ 1 30161
= 30162 30373
= 30160 1
* 1 422
* 5 403
= 30377 56
refl 30376
law 30379
subst 30378 422 12905 18602 30380
* 842 387
spec 18756 387 18758
* 1903 387
* 1908 390
= 30385 18619
refl 30384
law 30387
subst 30386 1903 842 18763 30388
= 1 30385
spec 18770 387 18771
subst 30390 30384 30157 30391 30388
subst 30375 30384 30382 30389 30392
subst 30375 30382 30376 30383 30393
subst 30375 30376 12906 30381 30394
refl 30159
law 30396
subst 30374 30157 12906 30395 30397
subst 30163 30164 29597 30372 30398
* 374 19428
+ 30160 1915
= 30400 30401
spec 18646 18572 18647
spec 30402 19121 30403
subst 30156 30159 29597 30399 30404
= 12884 1915
refl 2381
law 30407
subst 30406 1975 19122 19702 30408
subst 30153 30154 29597 30405 30409
refl 2383
law 30411
subst 30152 2381 29597 30410 30412
subst 29592 29884 29603 30150 30413
subst 29592 29603 28745 29883 30414
refl 29589
law 30416
subst 29591 2383 28745 30415 30417
+ 1 12891
= 12892 30419
= 12879 1
+ 12936 12949
+ 12921 30422
+ 12908 30423
+ 12942 12948
+ 12926 30425
+ 12902 30426
+ 30424 30427
+ 12950 13067
+ 13053 30429
+ 13049 30430
+ 13062 13066
+ 13056 30432
+ 13047 30433
+ 30431 30434
= 30435 1
+ 12902 28732
+ 12908 30437
+ 13049 13175
+ 13047 13281
= 30439 30440
spec 13289 12902 13290
spec 30441 28732 30442
+ 30423 30427
+ 12908 30444
+ 30430 30434
+ 13049 30446
= 30447 13281
= 30446 1
+ 12902 28731
+ 12921 30450
spec 22400 28731 22401
+ 30422 30427
+ 12921 30453
+ 30429 30434
+ 13053 30455
= 30456 13680
= 30455 1
+ 12926 24249
+ 12902 30459
+ 12936 30460
+ 13056 24254
+ 13047 30462
+ 12950 30463
= 30464 1
+ 12936 30459
+ 12902 30466
+ 12950 30462
+ 13047 30468
= 30469 13175
spec 21093 24249 21094
refl 30467
law 30472
subst 30470 30466 28731 30471 30473
spec 21165 30459 21166
subst 30465 30467 30450 30474 30475
+ 12949 30427
+ 12936 30477
+ 13067 30434
+ 12950 30479
= 30480 15026
= 30479 1
+ 12949 30426
+ 12902 30483
+ 13067 30433
+ 13047 30485
= 30486 13175
= 30485 1
+ 12949 30425
+ 12926 30489
+ 13067 30432
+ 13056 30491
= 30492 13973
= 30491 1
+ 12949 12948
+ 12942 30495
+ 13067 13066
+ 13062 30497
= 30498 15287
spec 22058 12948 22059
refl 30496
law 30501
subst 30499 30495 13007 30500 30502
+ 13067 15287
+ 13062 16472
= 30504 30505
spec 16481 12942 16482
spec 30506 12948 30507
subst 30494 30496 24249 30503 30508
refl 30490
law 30510
subst 30493 30489 24249 30509 30511
spec 22075 30425 22076
subst 30488 30490 30459 30512 30513
refl 30484
law 30515
subst 30487 30483 30459 30514 30516
spec 22147 30426 22148
subst 30482 30484 30460 30517 30518
refl 30478
law 30520
subst 30481 30477 30460 30519 30521
+ 30429 1
= 30523 24403
spec 16716 12949 16717
spec 30524 30427 30525
subst 30458 30478 30461 30522 30526
subst 30458 30461 30450 30476 30527
refl 30454
law 30529
subst 30457 30453 30450 30528 30530
+ 30430 1
+ 13053 30523
= 30532 30533
spec 16821 30422 16822
spec 30534 30427 30535
subst 30449 30454 30451 30531 30536
subst 30449 30451 30437 30452 30537
refl 30445
law 30539
subst 30448 30444 30437 30538 30540
+ 30431 1
+ 13049 30532
= 30542 30543
spec 16881 30423 16882
spec 30544 30427 30545
subst 30436 30445 30438 30541 30546
subst 30436 30438 28734 30443 30547
+ 30424 2379
+ 30431 12878
= 30550 30542
= 12878 1
* 370 19872
* 689 19876
= 30554 1
* 370 18472
* 370 19871
+ 30556 30557
* 689 18474
* 689 19875
+ 30559 30560
= 30561 1
+ 12902 30557
+ 13047 30560
= 30564 13175
= 30560 1
* 370 19870
+ 19882 30567
* 689 18484
* 689 19874
+ 30569 30570
= 30571 1
+ 12926 30567
+ 13056 30570
= 30574 13973
= 30570 1
* 370 18485
* 370 18486
+ 30577 30578
* 689 866
* 689 18906
+ 30580 30581
= 30582 1
+ 12942 30578
+ 13062 30581
= 30585 15287
= 30581 1
* 94 420
* 391 1799
= 30589 1963
refl 30588
law 30591
subst 30590 420 12937 20290 30592
* 839 390
spec 20257 390 20258
* 1899 390
* 1767 386
= 30597 18473
refl 30596
law 30599
subst 30598 1899 839 20263 30600
= 1 30597
spec 20270 390 20276
subst 30602 30596 30578 30603 30600
subst 30587 30596 30594 30601 30604
subst 30587 30594 30588 30595 30605
subst 30587 30588 12948 30593 30606
refl 30584
law 30608
subst 30586 30578 12948 30607 30609
+ 1 30581
= 30582 30611
= 30580 1
* 17 402
* 94 12849
= 30615 2098
refl 30614
law 30617
subst 30616 402 12941 20249 30618
* 847 386
spec 20297 386 20298
* 1892 386
* 717 375
= 30623 851
refl 30622
law 30625
subst 30624 1892 847 20302 30626
= 1 30623
spec 20309 386 20310
subst 30628 30622 30577 30629 30626
subst 30613 30622 30620 30627 30630
subst 30613 30620 30614 30621 30631
subst 30613 30614 12942 30619 30632
refl 30579
law 30634
subst 30612 30577 12942 30633 30635
subst 30583 30584 30425 30610 30636
* 689 18869
+ 30580 700
= 30638 30639
spec 20327 18485 20328
spec 30640 18486 30641
subst 30576 30579 30425 30637 30642
refl 30573
law 30644
subst 30575 30567 30425 30643 30645
+ 1 30570
= 30571 30647
= 30569 1
* 17 1783
= 30650 67
refl 20044
law 30652
subst 30651 409 12909 20387 30653
* 859 387
spec 20348 387 20349
* 709 390
= 30657 18619
refl 20057
law 30659
subst 30658 1914 859 20354 30660
= 1 30657
spec 20361 387 20362
subst 30662 20057 19882 30663 30660
subst 30649 20057 30655 30661 30664
subst 30649 30655 20044 30656 30665
subst 30649 20044 12926 30654 30666
refl 30568
law 30668
subst 30648 19882 12926 30667 30669
subst 30572 30573 30426 30646 30670
* 689 18733
+ 30569 700
= 30672 30673
spec 20327 18474 20328
spec 30674 19870 30675
subst 30566 30568 30426 30671 30676
refl 30563
law 30678
subst 30565 30557 30426 30677 30679
+ 1 30560
= 30561 30681
= 30559 1
* 1 427
* 5 1751
= 30685 56
refl 30684
law 30687
subst 30686 427 12901 20341 30688
* 868 391
spec 20394 391 20395
* 1909 391
* 690 387
= 30693 18572
refl 30692
law 30695
subst 30694 1909 868 20400 30696
= 1 30693
spec 19935 391 20405
subst 30698 30692 30556 30699 30696
subst 30683 30692 30690 30697 30700
subst 30683 30690 30684 30691 30701
subst 30683 30684 12902 30689 30702
refl 30558
law 30704
subst 30682 30556 12902 30703 30705
subst 30562 30563 30427 30680 30706
* 689 18818
+ 30559 700
= 30708 30709
spec 20327 18472 20328
spec 30710 19871 30711
subst 30555 30558 30427 30707 30712
= 12878 700
refl 2379
law 30715
subst 30714 1965 19872 20191 30716
subst 30552 30553 30427 30713 30717
refl 30549
law 30719
subst 30551 2379 30427 30718 30720
+ 1 12878
= 12879 30722
= 12874 1
* 374 20205
* 370 20209
= 30726 1
* 374 18572
* 374 20204
+ 30728 30729
* 370 18475
* 370 20208
+ 30731 30732
= 30733 1
+ 12908 30729
+ 13049 30732
= 30736 13281
= 30732 1
* 374 19114
* 374 20203
+ 30739 30740
* 370 18476
* 370 20207
+ 30742 30743
= 30744 1
+ 12921 30740
+ 13053 30743
= 30747 13680
= 30743 1
* 374 20202
+ 18520 30750
* 370 12895
+ 20234 30752
= 30753 1
+ 12936 30750
+ 12950 30752
= 30756 15026
= 30752 1
* 94 419
* 391 827
= 30760 1963
refl 30759
law 30762
subst 30761 419 12939 19952 30763
* 848 386
spec 19920 386 19921
* 1891 386
* 427 375
= 30768 851
refl 30767
law 30770
subst 30769 1891 848 19925 30771
= 1 30768
spec 19932 386 19938
subst 30773 30767 30750 30774 30771
subst 30758 30767 30765 30772 30775
subst 30758 30765 30759 30766 30776
subst 30758 30759 12949 30764 30777
refl 30755
law 30779
subst 30757 30750 12949 30778 30780
+ 1 30752
= 30753 30782
= 20234 1
= 20244 2098
refl 18710
law 30786
subst 30785 403 12935 19913 30787
* 840 390
spec 19959 390 19960
= 20260 18473
refl 18718
law 30792
subst 30791 1900 840 19964 30793
= 1 20260
spec 19971 390 19972
subst 30795 18718 18520 30796 30793
subst 30784 18718 30789 30794 30797
subst 30784 30789 18710 30790 30798
subst 30784 18710 12936 30788 30799
refl 30751
law 30801
subst 30783 18520 12936 30800 30802
subst 30754 30755 30422 30781 30803
* 370 20320
+ 20234 1909
= 30805 30806
spec 19988 18484 19989
spec 30807 20202 30808
subst 30749 30751 30422 30804 30809
refl 30746
law 30811
subst 30748 30740 30422 30810 30812
+ 1 30743
= 30744 30814
= 30742 1
* 5 410
* 17 409
= 30818 67
refl 30817
law 30820
subst 30819 410 12899 20046 30821
* 869 391
spec 20008 391 20009
* 1908 391
* 1892 387
= 30826 18572
refl 30825
law 30828
subst 30827 1908 869 20013 30829
= 1 30826
spec 20020 391 20021
subst 30831 30825 30739 30832 30829
subst 30816 30825 30823 30830 30833
subst 30816 30823 30817 30824 30834
subst 30816 30817 12921 30822 30835
refl 30741
law 30837
subst 30815 30739 12921 30836 30838
subst 30745 30746 30423 30813 30839
* 370 19346
+ 30742 1909
= 30841 30842
spec 19988 19114 19989
spec 30843 20203 30844
subst 30738 30741 30423 30840 30845
refl 30735
law 30847
subst 30737 30729 30423 30846 30848
+ 1 30732
= 30733 30850
= 30731 1
* 1 426
* 5 420
= 30854 56
refl 30853
law 30856
subst 30855 426 12907 20001 30857
* 860 387
spec 20053 387 20054
* 1915 387
* 1914 390
= 30862 18619
refl 30861
law 30864
subst 30863 1915 860 20059 30865
= 1 30862
spec 18584 387 20064
subst 30867 30861 30728 30868 30865
subst 30852 30861 30859 30866 30869
subst 30852 30859 30853 30860 30870
subst 30852 30853 12908 30858 30871
refl 30730
law 30873
subst 30851 30728 12908 30872 30874
subst 30734 30735 30424 30849 30875
* 370 19428
+ 30731 1909
= 30877 30878
spec 19988 18572 19989
spec 30879 20204 30880
subst 30727 30730 30424 30876 30881
= 12874 1909
refl 2378
law 30884
subst 30883 1960 20205 20532 30885
subst 30724 30725 30424 30882 30886
refl 2380
law 30888
subst 30723 2378 30424 30887 30889
subst 30421 30549 30428 30721 30890
subst 30421 30428 28734 30548 30891
refl 2384
law 30893
subst 30420 2380 28734 30892 30894
subst 28730 29589 28746 30418 30895
subst 28730 28746 13025 29588 30896
refl 28727
law 30898
subst 28729 2384 13025 30897 30899
+ 1 12892
= 12893 30901
= 12870 1
+ 12928 12929
+ 12925 30904
+ 12924 30905
+ 12922 30906
+ 12919 30907
+ 12918 30908
+ 12912 30909
+ 12910 30910
+ 12904 30911
+ 12900 30912
+ 12898 30913
+ 13032 30914
+ 12940 13090
+ 12938 30916
+ 12936 30917
+ 13089 30918
+ 12934 30919
+ 13088 30920
+ 12930 30921
+ 13087 30922
+ 12928 30923
+ 12926 30924
+ 12925 30925
+ 13103 30926
= 30927 1
+ 12929 13031
+ 12928 30929
+ 12925 30930
+ 12924 30931
+ 12922 30932
+ 12919 30933
+ 12918 30934
+ 12912 30935
+ 12910 30936
+ 12904 30937
+ 12900 30938
+ 12898 30939
+ 12931 30940
+ 13090 13102
+ 12940 30942
+ 12938 30943
+ 12936 30944
+ 13089 30945
+ 12934 30946
+ 13088 30947
+ 12930 30948
+ 13087 30949
+ 12928 30950
+ 12926 30951
+ 12925 30952
+ 12946 30953
= 30954 1
+ 12931 30939
+ 12898 30956
+ 12946 30952
+ 12925 30958
= 30959 13171
= 30958 1
+ 12931 30938
+ 12900 30962
+ 12946 30951
+ 12926 30964
= 30965 13173
= 30964 1
+ 12931 30937
+ 12904 30968
+ 12946 30950
+ 12928 30970
= 30971 13223
= 30970 1
+ 12931 30936
+ 12910 30974
+ 12946 30949
+ 13087 30976
= 30977 13352
= 30976 1
+ 12931 30935
+ 12912 30980
+ 12946 30948
+ 12930 30982
= 30983 13354
= 30982 1
+ 12931 30934
+ 12918 30986
+ 12946 30947
+ 13088 30988
= 30989 13552
= 30988 1
+ 12931 30933
+ 12919 30992
+ 12946 30946
+ 12934 30994
= 30995 13554
= 30994 1
+ 12931 30932
+ 12922 30998
+ 12946 30945
+ 13089 31000
= 31001 13812
= 31000 1
+ 12931 30931
+ 12924 31004
+ 12946 30944
+ 12936 31006
= 31007 13969
= 31006 1
+ 12931 30930
+ 12925 31010
+ 12946 30943
+ 12938 31012
= 31013 13971
= 31012 1
+ 12931 30929
+ 12928 31016
+ 12946 30942
+ 12940 31018
= 31019 14340
+ 12946 14342
+ 13090 14561
= 31021 31022
spec 18271 12929 18272
spec 31023 13031 31024
refl 31017
law 31026
subst 31020 31016 13033 31025 31027
spec 18267 30929 18273
subst 31015 31017 13034 31028 31029
refl 31011
law 31031
subst 31014 31010 13034 31030 31032
+ 12946 13971
+ 12938 14561
= 31034 31035
spec 18271 12925 18272
spec 31036 30930 31037
subst 31009 31011 13035 31033 31038
refl 31005
law 31040
subst 31008 31004 13035 31039 31041
spec 18280 30931 18281
subst 31003 31005 13036 31042 31043
refl 30999
law 31045
subst 31002 30998 13036 31044 31046
+ 12946 13812
+ 13089 14561
= 31048 31049
spec 18271 12922 18272
spec 31050 30932 31051
subst 30997 30999 13037 31047 31052
refl 30993
law 31054
subst 30996 30992 13037 31053 31055
+ 12946 13554
+ 12934 14561
= 31057 31058
spec 18271 12919 18272
spec 31059 30933 31060
subst 30991 30993 13038 31056 31061
refl 30987
law 31063
subst 30990 30986 13038 31062 31064
spec 18289 30934 18290
subst 30985 30987 13039 31065 31066
refl 30981
law 31068
subst 30984 30980 13039 31067 31069
+ 12946 13354
+ 12930 14561
= 31071 31072
spec 18271 12912 18272
spec 31073 30935 31074
subst 30979 30981 13040 31070 31075
refl 30975
law 31077
subst 30978 30974 13040 31076 31078
+ 12946 13352
+ 13087 14561
= 31080 31081
spec 18271 12910 18272
spec 31082 30936 31083
subst 30973 30975 13041 31079 31084
refl 30969
law 31086
subst 30972 30968 13041 31085 31087
+ 12946 13223
+ 12928 14561
= 31089 31090
spec 18271 12904 18272
spec 31091 30937 31092
subst 30967 30969 13042 31088 31093
refl 30963
law 31095
subst 30966 30962 13042 31094 31096
+ 12946 13173
+ 12926 14561
= 31098 31099
spec 18271 12900 18272
spec 31100 30938 31101
subst 30961 30963 13043 31097 31102
refl 30957
law 31104
subst 30960 30956 13043 31103 31105
spec 18298 30939 18299
subst 30955 30957 13044 31106 31107
+ 13031 30914
+ 12931 31109
+ 13102 30926
+ 12946 31111
= 31112 14561
= 31111 1
+ 12929 13030
+ 12928 31115
+ 12925 31116
+ 12924 31117
+ 12922 31118
+ 12919 31119
+ 12918 31120
+ 12912 31121
+ 12910 31122
+ 12904 31123
+ 12900 31124
+ 12898 31125
+ 12934 31126
+ 13090 13101
+ 12940 31128
+ 12938 31129
+ 12936 31130
+ 13089 31131
+ 12934 31132
+ 13088 31133
+ 12930 31134
+ 13087 31135
+ 12928 31136
+ 12926 31137
+ 12925 31138
+ 12947 31139
= 31140 1
+ 12934 31125
+ 12898 31142
+ 12947 31138
+ 12925 31144
= 31145 13171
= 31144 1
+ 12934 31124
+ 12900 31148
+ 12947 31137
+ 12926 31150
= 31151 13173
= 31150 1
+ 12934 31123
+ 12904 31154
+ 12947 31136
+ 12928 31156
= 31157 13223
= 31156 1
+ 12934 31122
+ 12910 31160
+ 12947 31135
+ 13087 31162
= 31163 13352
= 31162 1
+ 12934 31121
+ 12912 31166
+ 12947 31134
+ 12930 31168
= 31169 13354
= 31168 1
+ 12934 31120
+ 12918 31172
+ 12947 31133
+ 13088 31174
= 31175 13552
= 31174 1
+ 12934 31119
+ 12919 31178
+ 12947 31132
+ 12934 31180
= 31181 13554
= 31180 1
+ 12934 31118
+ 12922 31184
+ 12947 31131
+ 13089 31186
= 31187 13812
= 31186 1
+ 12934 31117
+ 12924 31190
+ 12947 31130
+ 12936 31192
= 31193 13969
= 31192 1
+ 12934 31116
+ 12925 31196
+ 12947 31129
+ 12938 31198
= 31199 13971
= 31198 1
+ 12934 31115
+ 12928 31202
+ 12947 31128
+ 12940 31204
= 31205 14340
+ 12947 14342
+ 13090 15024
= 31207 31208
spec 26703 12929 26704
spec 31209 13030 31210
refl 31203
law 31212
subst 31206 31202 30929 31211 31213
+ 12947 14340
+ 12940 15024
= 31215 31216
spec 26703 12928 26704
spec 31217 31115 31218
subst 31201 31203 30930 31214 31219
refl 31197
law 31221
subst 31200 31196 30930 31220 31222
+ 12947 13971
+ 12938 15024
= 31224 31225
spec 26703 12925 26704
spec 31226 31116 31227
subst 31195 31197 30931 31223 31228
refl 31191
law 31230
subst 31194 31190 30931 31229 31231
+ 12947 13969
+ 12936 15024
= 31233 31234
spec 26703 12924 26704
spec 31235 31117 31236
subst 31189 31191 30932 31232 31237
refl 31185
law 31239
subst 31188 31184 30932 31238 31240
+ 12947 13812
+ 13089 15024
= 31242 31243
spec 26703 12922 26704
spec 31244 31118 31245
subst 31183 31185 30933 31241 31246
refl 31179
law 31248
subst 31182 31178 30933 31247 31249
+ 12947 13554
+ 12934 15024
= 31251 31252
spec 26703 12919 26704
spec 31253 31119 31254
subst 31177 31179 30934 31250 31255
refl 31173
law 31257
subst 31176 31172 30934 31256 31258
+ 12947 13552
+ 13088 15024
= 31260 31261
spec 26703 12918 26704
spec 31262 31120 31263
subst 31171 31173 30935 31259 31264
refl 31167
law 31266
subst 31170 31166 30935 31265 31267
+ 12947 13354
+ 12930 15024
= 31269 31270
spec 26703 12912 26704
spec 31271 31121 31272
subst 31165 31167 30936 31268 31273
refl 31161
law 31275
subst 31164 31160 30936 31274 31276
+ 12947 13352
+ 13087 15024
= 31278 31279
spec 26703 12910 26704
spec 31280 31122 31281
subst 31159 31161 30937 31277 31282
refl 31155
law 31284
subst 31158 31154 30937 31283 31285
+ 12947 13223
+ 12928 15024
= 31287 31288
spec 26703 12904 26704
spec 31289 31123 31290
subst 31153 31155 30938 31286 31291
refl 31149
law 31293
subst 31152 31148 30938 31292 31294
+ 12947 13173
+ 12926 15024
= 31296 31297
spec 26703 12900 26704
spec 31298 31124 31299
subst 31147 31149 30939 31295 31300
refl 31143
law 31302
subst 31146 31142 30939 31301 31303
+ 12947 13171
+ 12925 15024
= 31305 31306
spec 26703 12898 26704
spec 31307 31125 31308
subst 31141 31143 30940 31304 31309
+ 13030 30914
+ 12934 31311
+ 13101 30926
+ 12947 31313
= 31314 15024
= 31313 1
+ 12929 13029
+ 12928 31317
+ 12925 31318
+ 12924 31319
+ 12922 31320
+ 12919 31321
+ 12918 31322
+ 12912 31323
+ 12910 31324
+ 12904 31325
+ 12900 31326
+ 12898 31327
+ 12938 31328
+ 13090 13100
+ 12940 31330
+ 12938 31331
+ 12936 31332
+ 13089 31333
+ 12934 31334
+ 13088 31335
+ 12930 31336
+ 13087 31337
+ 12928 31338
+ 12926 31339
+ 12925 31340
+ 13091 31341
= 31342 1
+ 12938 31327
+ 12898 31344
+ 13091 31340
+ 12925 31346
= 31347 13171
= 31346 1
+ 12938 31326
+ 12900 31350
+ 13091 31339
+ 12926 31352
= 31353 13173
= 31352 1
+ 12938 31325
+ 12904 31356
+ 13091 31338
+ 12928 31358
= 31359 13223
= 31358 1
+ 12938 31324
+ 12910 31362
+ 13091 31337
+ 13087 31364
= 31365 13352
= 31364 1
+ 12938 31323
+ 12912 31368
+ 13091 31336
+ 12930 31370
= 31371 13354
= 31370 1
+ 12938 31322
+ 12918 31374
+ 13091 31335
+ 13088 31376
= 31377 13552
= 31376 1
+ 12938 31321
+ 12919 31380
+ 13091 31334
+ 12934 31382
= 31383 13554
= 31382 1
+ 12938 31320
+ 12922 31386
+ 13091 31333
+ 13089 31388
= 31389 13812
= 31388 1
+ 12938 31319
+ 12924 31392
+ 13091 31332
+ 12936 31394
= 31395 13969
= 31394 1
+ 12938 31318
+ 12925 31398
+ 13091 31331
+ 12938 31400
= 31401 13971
= 31400 1
+ 12938 31317
+ 12928 31404
+ 13091 31330
+ 12940 31406
= 31407 14340
spec 17327 13029 17328
refl 31405
law 31410
subst 31408 31404 31115 31409 31411
spec 17336 31317 17337
subst 31403 31405 31116 31412 31413
refl 31399
law 31415
subst 31402 31398 31116 31414 31416
spec 19773 31318 19774
subst 31397 31399 31117 31417 31418
refl 31393
law 31420
subst 31396 31392 31117 31419 31421
spec 17345 31319 17346
subst 31391 31393 31118 31422 31423
refl 31387
law 31425
subst 31390 31386 31118 31424 31426
+ 13091 13812
+ 13089 15283
= 31428 31429
spec 17309 12922 17310
spec 31430 31320 31431
subst 31385 31387 31119 31427 31432
refl 31381
law 31434
subst 31384 31380 31119 31433 31435
spec 17354 31321 17355
subst 31379 31381 31120 31436 31437
refl 31375
law 31439
subst 31378 31374 31120 31438 31440
spec 17363 31322 17364
subst 31373 31375 31121 31441 31442
refl 31369
law 31444
subst 31372 31368 31121 31443 31445
spec 17372 31323 17373
subst 31367 31369 31122 31446 31447
refl 31363
law 31449
subst 31366 31362 31122 31448 31450
+ 13091 13352
+ 13087 15283
= 31452 31453
spec 17309 12910 17310
spec 31454 31324 31455
subst 31361 31363 31123 31451 31456
refl 31357
law 31458
subst 31360 31356 31123 31457 31459
spec 17381 31325 17382
subst 31355 31357 31124 31460 31461
refl 31351
law 31463
subst 31354 31350 31124 31462 31464
spec 19781 31326 19782
subst 31349 31351 31125 31465 31466
refl 31345
law 31468
subst 31348 31344 31125 31467 31469
spec 17390 31327 17391
subst 31343 31345 31126 31470 31471
+ 13029 30914
+ 12938 31473
+ 13100 30926
+ 13091 31475
= 31476 15283
= 31475 1
+ 12929 13028
+ 12928 31479
+ 12925 31480
+ 12924 31481
+ 12922 31482
+ 12919 31483
+ 12918 31484
+ 12912 31485
+ 12910 31486
+ 12904 31487
+ 12900 31488
+ 12898 31489
+ 12940 31490
+ 13090 13099
+ 12940 31492
+ 12938 31493
+ 12936 31494
+ 13089 31495
+ 12934 31496
+ 13088 31497
+ 12930 31498
+ 13087 31499
+ 12928 31500
+ 12926 31501
+ 12925 31502
+ 13092 31503
= 31504 1
+ 12940 31489
+ 12898 31506
+ 13092 31502
+ 12925 31508
= 31509 13171
= 31508 1
+ 12940 31488
+ 12900 31512
+ 13092 31501
+ 12926 31514
= 31515 13173
= 31514 1
+ 12940 31487
+ 12904 31518
+ 13092 31500
+ 12928 31520
= 31521 13223
= 31520 1
+ 12940 31486
+ 12910 31524
+ 13092 31499
+ 13087 31526
= 31527 13352
= 31526 1
+ 12940 31485
+ 12912 31530
+ 13092 31498
+ 12930 31532
= 31533 13354
= 31532 1
+ 12940 31484
+ 12918 31536
+ 13092 31497
+ 13088 31538
= 31539 13552
= 31538 1
+ 12940 31483
+ 12919 31542
+ 13092 31496
+ 12934 31544
= 31545 13554
= 31544 1
+ 12940 31482
+ 12922 31548
+ 13092 31495
+ 13089 31550
= 31551 13812
= 31550 1
+ 12940 31481
+ 12924 31554
+ 13092 31494
+ 12936 31556
= 31557 13969
= 31556 1
+ 12940 31480
+ 12925 31560
+ 13092 31493
+ 12938 31562
= 31563 13971
= 31562 1
+ 12940 31479
+ 12928 31566
+ 13092 31492
+ 12940 31568
= 31569 14340
spec 17502 13028 17503
refl 31567
law 31572
subst 31570 31566 31317 31571 31573
spec 17511 31479 17512
subst 31565 31567 31318 31574 31575
refl 31561
law 31577
subst 31564 31560 31318 31576 31578
+ 13092 13971
+ 12938 15285
= 31580 31581
spec 17484 12925 17485
spec 31582 31480 31583
subst 31559 31561 31319 31579 31584
refl 31555
law 31586
subst 31558 31554 31319 31585 31587
spec 17520 31481 17521
subst 31553 31555 31320 31588 31589
refl 31549
law 31591
subst 31552 31548 31320 31590 31592
+ 13092 13812
+ 13089 15285
= 31594 31595
spec 17484 12922 17485
spec 31596 31482 31597
subst 31547 31549 31321 31593 31598
refl 31543
law 31600
subst 31546 31542 31321 31599 31601
spec 17529 31483 17530
subst 31541 31543 31322 31602 31603
refl 31537
law 31605
subst 31540 31536 31322 31604 31606
spec 17538 31484 17539
subst 31535 31537 31323 31607 31608
refl 31531
law 31610
subst 31534 31530 31323 31609 31611
spec 17547 31485 17548
subst 31529 31531 31324 31612 31613
refl 31525
law 31615
subst 31528 31524 31324 31614 31616
+ 13092 13352
+ 13087 15285
= 31618 31619
spec 17484 12910 17485
spec 31620 31486 31621
subst 31523 31525 31325 31617 31622
refl 31519
law 31624
subst 31522 31518 31325 31623 31625
spec 17556 31487 17557
subst 31517 31519 31326 31626 31627
refl 31513
law 31629
subst 31516 31512 31326 31628 31630
+ 13092 13173
+ 12926 15285
= 31632 31633
spec 17484 12900 17485
spec 31634 31488 31635
subst 31511 31513 31327 31631 31636
refl 31507
law 31638
subst 31510 31506 31327 31637 31639
spec 17565 31489 17566
subst 31505 31507 31328 31640 31641
+ 13028 30914
+ 12940 31643
+ 13099 30926
+ 13092 31645
= 31646 15285
= 31645 1
+ 12929 13027
+ 12928 31649
+ 12925 31650
+ 12924 31651
+ 12922 31652
+ 12919 31653
+ 12918 31654
+ 12912 31655
+ 12910 31656
+ 12904 31657
+ 12900 31658
+ 12898 31659
+ 12944 31660
+ 13090 13098
+ 12940 31662
+ 12938 31663
+ 12936 31664
+ 13089 31665
+ 12934 31666
+ 13088 31667
+ 12930 31668
+ 13087 31669
+ 12928 31670
+ 12926 31671
+ 12925 31672
+ 13093 31673
= 31674 1
+ 12944 31659
+ 12898 31676
+ 13093 31672
+ 12925 31678
= 31679 13171
= 31678 1
+ 12944 31658
+ 12900 31682
+ 13093 31671
+ 12926 31684
= 31685 13173
= 31684 1
+ 12944 31657
+ 12904 31688
+ 13093 31670
+ 12928 31690
= 31691 13223
= 31690 1
+ 12944 31656
+ 12910 31694
+ 13093 31669
+ 13087 31696
= 31697 13352
= 31696 1
+ 12944 31655
+ 12912 31700
+ 13093 31668
+ 12930 31702
= 31703 13354
= 31702 1
+ 12944 31654
+ 12918 31706
+ 13093 31667
+ 13088 31708
= 31709 13552
= 31708 1
+ 12944 31653
+ 12919 31712
+ 13093 31666
+ 12934 31714
= 31715 13554
= 31714 1
+ 12944 31652
+ 12922 31718
+ 13093 31665
+ 13089 31720
= 31721 13812
= 31720 1
+ 12944 31651
+ 12924 31724
+ 13093 31664
+ 12936 31726
= 31727 13969
= 31726 1
+ 12944 31650
+ 12925 31730
+ 13093 31663
+ 12938 31732
= 31733 13971
= 31732 1
+ 12944 31649
+ 12928 31736
+ 13093 31662
+ 12940 31738
= 31739 14340
+ 13093 14342
+ 13090 15858
= 31741 31742
spec 27476 12929 27477
spec 31743 13027 31744
refl 31737
law 31746
subst 31740 31736 31479 31745 31747
+ 13093 14340
+ 12940 15858
= 31749 31750
spec 27476 12928 27477
spec 31751 31649 31752
subst 31735 31737 31480 31748 31753
refl 31731
law 31755
subst 31734 31730 31480 31754 31756
+ 13093 13971
+ 12938 15858
= 31758 31759
spec 27476 12925 27477
spec 31760 31650 31761
subst 31729 31731 31481 31757 31762
refl 31725
law 31764
subst 31728 31724 31481 31763 31765
+ 13093 13969
+ 12936 15858
= 31767 31768
spec 27476 12924 27477
spec 31769 31651 31770
subst 31723 31725 31482 31766 31771
refl 31719
law 31773
subst 31722 31718 31482 31772 31774
+ 13093 13812
+ 13089 15858
= 31776 31777
spec 27476 12922 27477
spec 31778 31652 31779
subst 31717 31719 31483 31775 31780
refl 31713
law 31782
subst 31716 31712 31483 31781 31783
+ 13093 13554
+ 12934 15858
= 31785 31786
spec 27476 12919 27477
spec 31787 31653 31788
subst 31711 31713 31484 31784 31789
refl 31707
law 31791
subst 31710 31706 31484 31790 31792
+ 13093 13552
+ 13088 15858
= 31794 31795
spec 27476 12918 27477
spec 31796 31654 31797
subst 31705 31707 31485 31793 31798
refl 31701
law 31800
subst 31704 31700 31485 31799 31801
+ 13093 13354
+ 12930 15858
= 31803 31804
spec 27476 12912 27477
spec 31805 31655 31806
subst 31699 31701 31486 31802 31807
refl 31695
law 31809
subst 31698 31694 31486 31808 31810
+ 13093 13352
+ 13087 15858
= 31812 31813
spec 27476 12910 27477
spec 31814 31656 31815
subst 31693 31695 31487 31811 31816
refl 31689
law 31818
subst 31692 31688 31487 31817 31819
+ 13093 13223
+ 12928 15858
= 31821 31822
spec 27476 12904 27477
spec 31823 31657 31824
subst 31687 31689 31488 31820 31825
refl 31683
law 31827
subst 31686 31682 31488 31826 31828
+ 13093 13173
+ 12926 15858
= 31830 31831
spec 27476 12900 27477
spec 31832 31658 31833
subst 31681 31683 31489 31829 31834
refl 31677
law 31836
subst 31680 31676 31489 31835 31837
+ 13093 13171
+ 12925 15858
= 31839 31840
spec 27476 12898 27477
spec 31841 31659 31842
subst 31675 31677 31490 31838 31843
+ 13027 30914
+ 12944 31845
+ 13098 30926
+ 13093 31847
= 31848 15858
= 31847 1
+ 12929 13026
+ 12928 31851
+ 12925 31852
+ 12924 31853
+ 12922 31854
+ 12919 31855
+ 12918 31856
+ 12912 31857
+ 12910 31858
+ 12904 31859
+ 12900 31860
+ 12898 31861
+ 12945 31862
+ 13090 13097
+ 12940 31864
+ 12938 31865
+ 12936 31866
+ 13089 31867
+ 12934 31868
+ 13088 31869
+ 12930 31870
+ 13087 31871
+ 12928 31872
+ 12926 31873
+ 12925 31874
+ 13094 31875
= 31876 1
+ 12945 31861
+ 12898 31878
+ 13094 31874
+ 12925 31880
= 31881 13171
= 31880 1
+ 12945 31860
+ 12900 31884
+ 13094 31873
+ 12926 31886
= 31887 13173
= 31886 1
+ 12945 31859
+ 12904 31890
+ 13094 31872
+ 12928 31892
= 31893 13223
= 31892 1
+ 12945 31858
+ 12910 31896
+ 13094 31871
+ 13087 31898
= 31899 13352
= 31898 1
+ 12945 31857
+ 12912 31902
+ 13094 31870
+ 12930 31904
= 31905 13354
= 31904 1
+ 12945 31856
+ 12918 31908
+ 13094 31869
+ 13088 31910
= 31911 13552
= 31910 1
+ 12945 31855
+ 12919 31914
+ 13094 31868
+ 12934 31916
= 31917 13554
= 31916 1
+ 12945 31854
+ 12922 31920
+ 13094 31867
+ 13089 31922
= 31923 13812
= 31922 1
+ 12945 31853
+ 12924 31926
+ 13094 31866
+ 12936 31928
= 31929 13969
= 31928 1
+ 12945 31852
+ 12925 31932
+ 13094 31865
+ 12938 31934
= 31935 13971
= 31934 1
+ 12945 31851
+ 12928 31938
+ 13094 31864
+ 12940 31940
= 31941 14340
+ 13094 14342
+ 13090 15860
= 31943 31944
spec 18352 12929 18353
spec 31945 13026 31946
refl 31939
law 31948
subst 31942 31938 31649 31947 31949
spec 18362 31851 18363
subst 31937 31939 31650 31950 31951
refl 31933
law 31953
subst 31936 31932 31650 31952 31954
+ 13094 13971
+ 12938 15860
= 31956 31957
spec 18352 12925 18353
spec 31958 31852 31959
subst 31931 31933 31651 31955 31960
refl 31927
law 31962
subst 31930 31926 31651 31961 31963
spec 18371 31853 18372
subst 31925 31927 31652 31964 31965
refl 31921
law 31967
subst 31924 31920 31652 31966 31968
+ 13094 13812
+ 13089 15860
= 31970 31971
spec 18352 12922 18353
spec 31972 31854 31973
subst 31919 31921 31653 31969 31974
refl 31915
law 31976
subst 31918 31914 31653 31975 31977
+ 13094 13554
+ 12934 15860
= 31979 31980
spec 18352 12919 18353
spec 31981 31855 31982
subst 31913 31915 31654 31978 31983
refl 31909
law 31985
subst 31912 31908 31654 31984 31986
spec 18380 31856 18381
subst 31907 31909 31655 31987 31988
refl 31903
law 31990
subst 31906 31902 31655 31989 31991
+ 13094 13354
+ 12930 15860
= 31993 31994
spec 18352 12912 18353
spec 31995 31857 31996
subst 31901 31903 31656 31992 31997
refl 31897
law 31999
subst 31900 31896 31656 31998 32000
+ 13094 13352
+ 13087 15860
= 32002 32003
spec 18352 12910 18353
spec 32004 31858 32005
subst 31895 31897 31657 32001 32006
refl 31891
law 32008
subst 31894 31890 31657 32007 32009
+ 13094 13223
+ 12928 15860
= 32011 32012
spec 18352 12904 18353
spec 32013 31859 32014
subst 31889 31891 31658 32010 32015
refl 31885
law 32017
subst 31888 31884 31658 32016 32018
+ 13094 13173
+ 12926 15860
= 32020 32021
spec 18352 12900 18353
spec 32022 31860 32023
subst 31883 31885 31659 32019 32024
refl 31879
law 32026
subst 31882 31878 31659 32025 32027
spec 18389 31861 18390
subst 31877 31879 31660 32028 32029
+ 13026 30914
+ 12945 32031
+ 13097 30926
+ 13094 32033
= 32034 15860
= 32033 1
+ 12929 12950
+ 12928 32037
+ 12925 32038
+ 12924 32039
+ 12922 32040
+ 12919 32041
+ 12918 32042
+ 12912 32043
+ 12910 32044
+ 12904 32045
+ 12900 32046
+ 12898 32047
+ 12947 32048
+ 13090 13096
+ 12940 32050
+ 12938 32051
+ 12936 32052
+ 13089 32053
+ 12934 32054
+ 13088 32055
+ 12930 32056
+ 13087 32057
+ 12928 32058
+ 12926 32059
+ 12925 32060
+ 13095 32061
= 32062 1
+ 12947 32047
+ 12898 32064
+ 13095 32060
+ 12925 32066
= 32067 13171
= 32066 1
+ 12947 32046
+ 12900 32070
+ 13095 32059
+ 12926 32072
= 32073 13173
= 32072 1
+ 12947 32045
+ 12904 32076
+ 13095 32058
+ 12928 32078
= 32079 13223
= 32078 1
+ 12947 32044
+ 12910 32082
+ 13095 32057
+ 13087 32084
= 32085 13352
= 32084 1
+ 12947 32043
+ 12912 32088
+ 13095 32056
+ 12930 32090
= 32091 13354
= 32090 1
+ 12947 32042
+ 12918 32094
+ 13095 32055
+ 13088 32096
= 32097 13552
= 32096 1
+ 12947 32041
+ 12919 32100
+ 13095 32054
+ 12934 32102
= 32103 13554
= 32102 1
+ 12947 32040
+ 12922 32106
+ 13095 32053
+ 13089 32108
= 32109 13812
= 32108 1
+ 12947 32039
+ 12924 32112
+ 13095 32052
+ 12936 32114
= 32115 13969
= 32114 1
+ 12947 32038
+ 12925 32118
+ 13095 32051
+ 12938 32120
= 32121 13971
= 32120 1
+ 12947 32037
+ 12928 32124
+ 13095 32050
+ 12940 32126
= 32127 14340
spec 17711 12950 17712
refl 32125
law 32130
subst 32128 32124 31851 32129 32131
spec 17720 32037 17721
subst 32123 32125 31852 32132 32133
refl 32119
law 32135
subst 32122 32118 31852 32134 32136
+ 13095 13971
+ 12938 16181
= 32138 32139
spec 17675 12925 17676
spec 32140 32038 32141
subst 32117 32119 31853 32137 32142
refl 32113
law 32144
subst 32116 32112 31853 32143 32145
spec 17729 32039 17730
subst 32111 32113 31854 32146 32147
refl 32107
law 32149
subst 32110 32106 31854 32148 32150
+ 13095 13812
+ 13089 16181
= 32152 32153
spec 17675 12922 17676
spec 32154 32040 32155
subst 32105 32107 31855 32151 32156
refl 32101
law 32158
subst 32104 32100 31855 32157 32159
spec 17738 32041 17739
subst 32099 32101 31856 32160 32161
refl 32095
law 32163
subst 32098 32094 31856 32162 32164
spec 17747 32042 17748
subst 32093 32095 31857 32165 32166
refl 32089
law 32168
subst 32092 32088 31857 32167 32169
spec 17756 32043 17757
subst 32087 32089 31858 32170 32171
refl 32083
law 32173
subst 32086 32082 31858 32172 32174
+ 13095 13352
+ 13087 16181
= 32176 32177
spec 17675 12910 17676
spec 32178 32044 32179
subst 32081 32083 31859 32175 32180
refl 32077
law 32182
subst 32080 32076 31859 32181 32183
spec 17765 32045 17766
subst 32075 32077 31860 32184 32185
refl 32071
law 32187
subst 32074 32070 31860 32186 32188
+ 13095 13173
+ 12926 16181
= 32190 32191
spec 17675 12900 17676
spec 32192 32046 32193
subst 32069 32071 31861 32189 32194
refl 32065
law 32196
subst 32068 32064 31861 32195 32197
spec 17774 32047 17775
subst 32063 32065 31862 32198 32199
+ 12950 30914
+ 12947 32201
+ 13096 30926
+ 13095 32203
= 32204 16181
= 32203 1
+ 12950 30913
+ 12898 32207
+ 13096 30925
+ 12925 32209
= 32210 13171
= 32209 1
+ 12950 30912
+ 12900 32213
+ 13096 30924
+ 12926 32215
= 32216 13173
= 32215 1
+ 12950 30911
+ 12904 32219
+ 13096 30923
+ 12928 32221
= 32222 13223
= 32221 1
+ 12950 30910
+ 12910 32225
+ 13096 30922
+ 13087 32227
= 32228 13352
= 32227 1
+ 12950 30909
+ 12912 32231
+ 13096 30921
+ 12930 32233
= 32234 13354
= 32233 1
+ 12950 30908
+ 12918 32237
+ 13096 30920
+ 13088 32239
= 32240 13552
= 32239 1
+ 12950 30907
+ 12919 32243
+ 13096 30919
+ 12934 32245
= 32246 13554
= 32245 1
+ 12950 30906
+ 12922 32249
+ 13096 30918
+ 13089 32251
= 32252 13812
= 32251 1
+ 12950 30905
+ 12924 32255
+ 13096 30917
+ 12936 32257
= 32258 13969
= 32257 1
+ 12950 30904
+ 12925 32261
+ 13096 30916
+ 12938 32263
= 32264 13971
= 32263 1
+ 12950 12929
+ 12928 32267
+ 13096 13090
+ 12940 32269
= 32270 14340
spec 17850 12929 17851
refl 32268
law 32273
subst 32271 32267 32037 32272 32274
spec 17901 12929 17902
subst 32266 32268 32038 32275 32276
refl 32262
law 32278
subst 32265 32261 32038 32277 32279
spec 19823 30904 19824
subst 32260 32262 32039 32280 32281
refl 32256
law 32283
subst 32259 32255 32039 32282 32284
spec 17910 30905 17911
subst 32254 32256 32040 32285 32286
refl 32250
law 32288
subst 32253 32249 32040 32287 32289
+ 13096 13812
+ 13089 15030
= 32291 32292
spec 17864 12922 17865
spec 32293 30906 32294
subst 32248 32250 32041 32290 32295
refl 32244
law 32297
subst 32247 32243 32041 32296 32298
spec 17919 30907 17920
subst 32242 32244 32042 32299 32300
refl 32238
law 32302
subst 32241 32237 32042 32301 32303
spec 17928 30908 17929
subst 32236 32238 32043 32304 32305
refl 32232
law 32307
subst 32235 32231 32043 32306 32308
spec 17937 30909 17938
subst 32230 32232 32044 32309 32310
refl 32226
law 32312
subst 32229 32225 32044 32311 32313
+ 13096 13352
+ 13087 15030
= 32315 32316
spec 17864 12910 17865
spec 32317 30910 32318
subst 32224 32226 32045 32314 32319
refl 32220
law 32321
subst 32223 32219 32045 32320 32322
spec 17946 30911 17947
subst 32218 32220 32046 32323 32324
refl 32214
law 32326
subst 32217 32213 32046 32325 32327
spec 19832 30912 19833
subst 32212 32214 32047 32328 32329
refl 32208
law 32331
subst 32211 32207 32047 32330 32332
spec 17955 30913 17956
subst 32206 32208 32048 32333 32334
refl 32202
law 32336
subst 32205 32201 32048 32335 32337
spec 17964 30914 17970
subst 32036 32202 32049 32338 32339
subst 32036 32049 31862 32200 32340
refl 32032
law 32342
subst 32035 32031 31862 32341 32343
spec 28517 30914 28523
subst 31850 32032 31863 32344 32345
subst 31850 31863 31660 32030 32346
refl 31846
law 32348
subst 31849 31845 31660 32347 32349
spec 28532 30914 28538
subst 31648 31846 31661 32350 32351
subst 31648 31661 31490 31844 32352
refl 31644
law 32354
subst 31647 31643 31490 32353 32355
spec 28547 30914 28548
subst 31478 31644 31491 32356 32357
subst 31478 31491 31328 31642 32358
refl 31474
law 32360
subst 31477 31473 31328 32359 32361
spec 28557 30914 28558
subst 31316 31474 31329 32362 32363
subst 31316 31329 31126 31472 32364
refl 31312
law 32366
subst 31315 31311 31126 32365 32367
spec 28567 30914 28573
subst 31114 31312 31127 32368 32369
subst 31114 31127 30940 31310 32370
refl 31110
law 32372
subst 31113 31109 30940 32371 32373
spec 28582 30914 28583
subst 30928 31110 30941 32374 32375
subst 30928 30941 13044 31108 32376
+ 13032 2376
+ 13103 12869
= 32379 28580
= 12869 1
+ 12912 12918
+ 12910 32382
+ 12904 32383
+ 12900 32384
+ 12898 32385
+ 30908 32386
+ 12930 13088
+ 13087 32388
+ 12928 32389
+ 12926 32390
+ 12925 32391
+ 30920 32392
= 32393 1
+ 12918 30907
+ 12912 32395
+ 12910 32396
+ 12904 32397
+ 12900 32398
+ 12898 32399
+ 12919 32400
+ 13088 30919
+ 12930 32402
+ 13087 32403
+ 12928 32404
+ 12926 32405
+ 12925 32406
+ 12934 32407
= 32408 1
+ 12919 32399
+ 12898 32410
+ 12934 32406
+ 12925 32412
= 32413 13171
= 32412 1
+ 12919 32398
+ 12900 32416
+ 12934 32405
+ 12926 32418
= 32419 13173
= 32418 1
+ 12919 32397
+ 12904 32422
+ 12934 32404
+ 12928 32424
= 32425 13223
= 32424 1
+ 12919 32396
+ 12910 32428
+ 12934 32403
+ 13087 32430
= 32431 13352
= 32430 1
+ 12919 32395
+ 12912 32434
+ 12934 32402
+ 12930 32436
= 32437 13354
spec 18141 30907 18147
refl 32435
law 32440
subst 32438 32434 30909 32439 32441
+ 12934 13354
+ 12930 13554
= 32443 32444
spec 18145 12912 18146
spec 32445 32395 32446
subst 32433 32435 30910 32442 32447
refl 32429
law 32449
subst 32432 32428 30910 32448 32450
+ 12934 13352
+ 13087 13554
= 32452 32453
spec 18145 12910 18146
spec 32454 32396 32455
subst 32427 32429 30911 32451 32456
refl 32423
law 32458
subst 32426 32422 30911 32457 32459
+ 12934 13223
+ 12928 13554
= 32461 32462
spec 18145 12904 18146
spec 32463 32397 32464
subst 32421 32423 30912 32460 32465
refl 32417
law 32467
subst 32420 32416 30912 32466 32468
+ 12934 13173
+ 12926 13554
= 32470 32471
spec 18145 12900 18146
spec 32472 32398 32473
subst 32415 32417 30913 32469 32474
refl 32411
law 32476
subst 32414 32410 30913 32475 32477
spec 18154 32399 18155
subst 32409 32411 30914 32478 32479
+ 30907 32386
+ 12919 32481
+ 30919 32392
+ 12934 32483
= 32484 13554
= 32483 1
+ 12918 30906
+ 12912 32487
+ 12910 32488
+ 12904 32489
+ 12900 32490
+ 12898 32491
+ 12922 32492
+ 13088 30918
+ 12930 32494
+ 13087 32495
+ 12928 32496
+ 12926 32497
+ 12925 32498
+ 13089 32499
= 32500 1
+ 12922 32491
+ 12898 32502
+ 13089 32498
+ 12925 32504
= 32505 13171
= 32504 1
+ 12922 32490
+ 12900 32508
+ 13089 32497
+ 12926 32510
= 32511 13173
= 32510 1
+ 12922 32489
+ 12904 32514
+ 13089 32496
+ 12928 32516
= 32517 13223
= 32516 1
+ 12922 32488
+ 12910 32520
+ 13089 32495
+ 13087 32522
= 32523 13352
= 32522 1
+ 12922 32487
+ 12912 32526
+ 13089 32494
+ 12930 32528
= 32529 13354
spec 17083 30906 17084
refl 32527
law 32532
subst 32530 32526 32395 32531 32533
spec 17092 32487 17093
subst 32525 32527 32396 32534 32535
refl 32521
law 32537
subst 32524 32520 32396 32536 32538
+ 13089 13352
+ 13087 13812
= 32540 32541
spec 17074 12910 17075
spec 32542 32488 32543
subst 32519 32521 32397 32539 32544
refl 32515
law 32546
subst 32518 32514 32397 32545 32547
spec 17101 32489 17102
subst 32513 32515 32398 32548 32549
refl 32509
law 32551
subst 32512 32508 32398 32550 32552
spec 19750 32490 19751
subst 32507 32509 32399 32553 32554
refl 32503
law 32556
subst 32506 32502 32399 32555 32557
spec 17110 32491 17111
subst 32501 32503 32400 32558 32559
+ 30906 32386
+ 12922 32561
+ 30918 32392
+ 13089 32563
= 32564 13812
= 32563 1
+ 12918 30905
+ 12912 32567
+ 12910 32568
+ 12904 32569
+ 12900 32570
+ 12898 32571
+ 12924 32572
+ 13088 30917
+ 12930 32574
+ 13087 32575
+ 12928 32576
+ 12926 32577
+ 12925 32578
+ 12936 32579
= 32580 1
+ 12924 32571
+ 12898 32582
+ 12936 32578
+ 12925 32584
= 32585 13171
= 32584 1
+ 12924 32570
+ 12900 32588
+ 12936 32577
+ 12926 32590
= 32591 13173
= 32590 1
+ 12924 32569
+ 12904 32594
+ 12936 32576
+ 12928 32596
= 32597 13223
= 32596 1
+ 12924 32568
+ 12910 32600
+ 12936 32575
+ 13087 32602
= 32603 13352
= 32602 1
+ 12924 32567
+ 12912 32606
+ 12936 32574
+ 12930 32608
= 32609 13354
+ 12936 13552
+ 13088 13969
= 32611 32612
spec 25779 12918 25780
spec 32613 30905 32614
refl 32607
law 32616
subst 32610 32606 32487 32615 32617
+ 12936 13354
+ 12930 13969
= 32619 32620
spec 25779 12912 25780
spec 32621 32567 32622
subst 32605 32607 32488 32618 32623
refl 32601
law 32625
subst 32604 32600 32488 32624 32626
+ 12936 13352
+ 13087 13969
= 32628 32629
spec 25779 12910 25780
spec 32630 32568 32631
subst 32599 32601 32489 32627 32632
refl 32595
law 32634
subst 32598 32594 32489 32633 32635
+ 12936 13223
+ 12928 13969
= 32637 32638
spec 25779 12904 25780
spec 32639 32569 32640
subst 32593 32595 32490 32636 32641
refl 32589
law 32643
subst 32592 32588 32490 32642 32644
+ 12936 13173
+ 12926 13969
= 32646 32647
spec 25779 12900 25780
spec 32648 32570 32649
subst 32587 32589 32491 32645 32650
refl 32583
law 32652
subst 32586 32582 32491 32651 32653
+ 12936 13171
+ 12925 13969
= 32655 32656
spec 25779 12898 25780
spec 32657 32571 32658
subst 32581 32583 32492 32654 32659
+ 30905 32386
+ 12924 32661
+ 30917 32392
+ 12936 32663
= 32664 13969
= 32663 1
+ 12918 30904
+ 12912 32667
+ 12910 32668
+ 12904 32669
+ 12900 32670
+ 12898 32671
+ 12925 32672
+ 13088 30916
+ 12930 32674
+ 13087 32675
+ 12928 32676
+ 12926 32677
+ 12925 32678
+ 12938 32679
= 32680 1
+ 12925 32671
+ 12898 32682
+ 12938 32678
+ 12925 32684
= 32685 13171
= 32684 1
+ 12925 32670
+ 12900 32688
+ 12938 32677
+ 12926 32690
= 32691 13173
= 32690 1
+ 12925 32669
+ 12904 32694
+ 12938 32676
+ 12928 32696
= 32697 13223
= 32696 1
+ 12925 32668
+ 12910 32700
+ 12938 32675
+ 13087 32702
= 32703 13352
= 32702 1
+ 12925 32667
+ 12912 32706
+ 12938 32674
+ 12930 32708
= 32709 13354
spec 17188 30904 17189
refl 32707
law 32712
subst 32710 32706 32567 32711 32713
spec 17197 32667 17198
subst 32705 32707 32568 32714 32715
refl 32701
law 32717
subst 32704 32700 32568 32716 32718
+ 12938 13352
+ 13087 13971
= 32720 32721
spec 17170 12910 17171
spec 32722 32668 32723
subst 32699 32701 32569 32719 32724
refl 32695
law 32726
subst 32698 32694 32569 32725 32727
spec 17206 32669 17207
subst 32693 32695 32570 32728 32729
refl 32689
law 32731
subst 32692 32688 32570 32730 32732
+ 12938 13173
+ 12926 13971
= 32734 32735
spec 17170 12900 17171
spec 32736 32670 32737
subst 32687 32689 32571 32733 32738
refl 32683
law 32740
subst 32686 32682 32571 32739 32741
spec 17215 32671 17216
subst 32681 32683 32572 32742 32743
+ 30904 32386
+ 12925 32745
+ 30916 32392
+ 12938 32747
= 32748 13971
= 32747 1
+ 12918 12929
+ 12912 32751
+ 12910 32752
+ 12904 32753
+ 12900 32754
+ 12898 32755
+ 12928 32756
+ 13088 13090
+ 12930 32758
+ 13087 32759
+ 12928 32760
+ 12926 32761
+ 12925 32762
+ 12940 32763
= 32764 1
+ 12928 32755
+ 12898 32766
+ 12940 32762
+ 12925 32768
= 32769 13171
= 32768 1
+ 12928 32754
+ 12900 32772
+ 12940 32761
+ 12926 32774
= 32775 13173
= 32774 1
+ 12928 32753
+ 12904 32778
+ 12940 32760
+ 12928 32780
= 32781 13223
= 32780 1
+ 12928 32752
+ 12910 32784
+ 12940 32759
+ 13087 32786
= 32787 13352
= 32786 1
+ 12928 32751
+ 12912 32790
+ 12940 32758
+ 12930 32792
= 32793 13354
+ 12940 13552
+ 13088 14340
= 32795 32796
spec 26102 12918 26103
spec 32797 12929 32798
refl 32791
law 32800
subst 32794 32790 32667 32799 32801
+ 12940 13354
+ 12930 14340
= 32803 32804
spec 26102 12912 26103
spec 32805 32751 32806
subst 32789 32791 32668 32802 32807
refl 32785
law 32809
subst 32788 32784 32668 32808 32810
+ 12940 13352
+ 13087 14340
= 32812 32813
spec 26102 12910 26103
spec 32814 32752 32815
subst 32783 32785 32669 32811 32816
refl 32779
law 32818
subst 32782 32778 32669 32817 32819
+ 12940 13223
+ 12928 14340
= 32821 32822
spec 26102 12904 26103
spec 32823 32753 32824
subst 32777 32779 32670 32820 32825
refl 32773
law 32827
subst 32776 32772 32670 32826 32828
+ 12940 13173
+ 12926 14340
= 32830 32831
spec 26102 12900 26103
spec 32832 32754 32833
subst 32771 32773 32671 32829 32834
refl 32767
law 32836
subst 32770 32766 32671 32835 32837
+ 12940 13171
+ 12925 14340
= 32839 32840
spec 26102 12898 26103
spec 32841 32755 32842
subst 32765 32767 32672 32838 32843
+ 12929 32386
+ 12928 32845
+ 13090 32392
+ 12940 32847
= 32848 14340
= 32847 1
+ 12929 32385
+ 12898 32851
+ 13090 32391
+ 12925 32853
= 32854 13171
= 32853 1
+ 12929 32384
+ 12900 32857
+ 13090 32390
+ 12926 32859
= 32860 13173
= 32859 1
+ 12929 32383
+ 12904 32863
+ 13090 32389
+ 12928 32865
= 32866 13223
= 32865 1
+ 12929 32382
+ 12910 32869
+ 13090 32388
+ 13087 32871
= 32872 13352
= 32871 1
+ 12929 12918
+ 12912 32875
+ 13090 13088
+ 12930 32877
= 32878 13354
+ 1 13090
= 14342 32880
spec 15 12929 2542
spec 32881 12918 32882
refl 32876
law 32884
subst 32879 32875 32751 32883 32885
+ 13090 13354
+ 12930 14342
= 32887 32888
spec 18200 12912 18201
spec 32889 12918 32890
subst 32874 32876 32752 32886 32891
refl 32870
law 32893
subst 32873 32869 32752 32892 32894
+ 13090 13352
+ 13087 14342
= 32896 32897
spec 18200 12910 18201
spec 32898 32382 32899
subst 32868 32870 32753 32895 32900
refl 32864
law 32902
subst 32867 32863 32753 32901 32903
+ 13090 13223
+ 12928 14342
= 32905 32906
spec 18200 12904 18201
spec 32907 32383 32908
subst 32862 32864 32754 32904 32909
refl 32858
law 32911
subst 32861 32857 32754 32910 32912
+ 13090 13173
+ 12926 14342
= 32914 32915
spec 18200 12900 18201
spec 32916 32384 32917
subst 32856 32858 32755 32913 32918
refl 32852
law 32920
subst 32855 32851 32755 32919 32921
spec 18227 32385 18228
subst 32850 32852 32756 32922 32923
refl 32846
law 32925
subst 32849 32845 32756 32924 32926
+ 30916 1
= 32928 18193
spec 28606 12929 28607
spec 32929 32386 32930
subst 32750 32846 32757 32927 32931
subst 32750 32757 32672 32844 32932
refl 32746
law 32934
subst 32749 32745 32672 32933 32935
+ 30917 1
+ 12938 32928
= 32937 32938
spec 18013 30904 18014
spec 32939 32386 32940
subst 32666 32746 32673 32936 32941
subst 32666 32673 32572 32744 32942
refl 32662
law 32944
subst 32665 32661 32572 32943 32945
+ 30918 1
+ 12936 32937
= 32947 32948
spec 28631 30905 28632
spec 32949 32386 32950
subst 32566 32662 32573 32946 32951
subst 32566 32573 32492 32660 32952
refl 32562
law 32954
subst 32565 32561 32492 32953 32955
+ 30919 1
+ 13089 32947
= 32957 32958
spec 18028 30906 18029
spec 32959 32386 32960
subst 32486 32562 32493 32956 32961
subst 32486 32493 32400 32560 32962
refl 32482
law 32964
subst 32485 32481 32400 32963 32965
+ 30920 1
+ 12934 32957
= 32967 32968
spec 18432 30907 18433
spec 32969 32386 32970
subst 32394 32482 32401 32966 32971
subst 32394 32401 30914 32480 32972
+ 30908 2375
+ 30920 12868
= 32975 32967
= 12868 1
* 23518 1
* 23524 5
= 32979 1
* 23517 1
+ 19195 32981
* 12907 5
* 23523 5
+ 32983 32984
= 32985 1
+ 12898 32981
+ 12925 32984
= 32988 13171
= 32984 1
* 23516 1
+ 18560 32991
* 23522 5
+ 23560 32993
= 32994 1
+ 12900 32991
+ 12926 32993
= 32997 13173
= 32993 1
* 12903 1
* 23515 1
+ 33000 33001
* 12913 5
* 23521 5
+ 33003 33004
= 33005 1
+ 12904 33001
+ 12928 33004
= 33008 13223
= 33004 1
* 23514 1
+ 23823 33011
* 13055 5
* 23520 5
+ 33013 33014
= 33015 1
+ 12910 33011
+ 13087 33014
= 33018 13352
= 33014 1
* 12911 1
+ 33021 23655
* 821 5
+ 23572 33023
= 33024 1
+ 12912 23655
+ 12930 33023
= 33027 13354
= 33023 1
* 386 842
* 375 869
= 33031 1
* 18473 371
spec 22924 371 22925
* 1978 371
* 1902 374
= 33036 860
refl 33035
law 33038
subst 33037 1978 18473 19080 33039
= 1 33036
spec 22936 371 22939
subst 33041 33035 33030 33042 33039
subst 33032 33035 33033 33040 33043
subst 33032 33033 12918 33034 33044
* 375 1908
= 33046 1895
refl 23656
law 33048
subst 33047 1903 842 18763 33049
spec 23614 1 23615
subst 33029 23656 33030 33050 33051
subst 33029 33030 12918 33045 33052
refl 33026
law 33054
subst 33028 23655 12918 33053 33055
+ 1 33023
= 33024 33057
= 23572 1
* 390 851
= 23582 1
* 18619 375
spec 22969 375 22970
* 1969 375
= 23591 842
refl 33064
law 33066
subst 33065 1969 18619 19681 33067
= 1 23591
spec 22981 375 22984
subst 33069 33064 33060 33070 33067
subst 33061 33064 33062 33068 33071
subst 33061 33062 12912 33063 33072
* 390 1895
= 23606 1978
refl 33074
law 33076
subst 33075 1895 851 19375 33077
spec 23657 1 23658
subst 33059 33074 33060 33078 33079
subst 33059 33060 12912 33073 33080
refl 33022
law 33082
subst 33058 33021 12912 33081 33083
subst 33025 33026 32382 33056 33084
spec 23668 1 23675
subst 33020 33022 32382 33085 33086
refl 33017
law 33088
subst 33019 33011 32382 33087 33089
+ 1 33014
= 33015 33091
= 33013 1
* 387 868
* 390 971
= 33095 1
* 18572 370
spec 23031 370 23032
* 1958 370
* 1977 689
= 33100 979
refl 33099
law 33102
subst 33101 1958 18572 19620 33103
= 1 33100
spec 23043 370 23046
subst 33105 33099 33094 33106 33103
subst 33096 33099 33097 33104 33107
subst 33096 33097 12910 33098 33108
* 390 690
= 33110 1969
refl 23824
law 33112
subst 33111 1909 868 20400 33113
spec 23716 1 23717
subst 33093 23824 33094 33114 33115
subst 33093 33094 12910 33109 33116
refl 33012
law 33118
subst 33092 23823 12910 33117 33119
subst 33016 33017 32383 33090 33120
spec 23727 1 23735
subst 33010 33012 32383 33121 33122
refl 33007
law 33124
subst 33009 33001 32383 33123 33125
+ 1 33004
= 33005 33127
= 33003 1
* 387 851
* 390 850
= 33131 1
* 18572 375
spec 23031 375 23032
* 1958 375
* 1977 371
= 33136 842
refl 33135
law 33138
subst 33137 1958 18572 19620 33139
= 1 33136
spec 23043 375 23046
subst 33141 33135 33130 33142 33139
subst 33132 33135 33133 33140 33143
subst 33132 33133 12904 33134 33144
* 387 1895
* 390 1894
= 33147 1969
refl 33146
law 33149
subst 33148 1895 851 19375 33150
spec 23766 1 23767
subst 33129 33146 33130 33151 33152
subst 33129 33130 12904 33145 33153
refl 33002
law 33155
subst 33128 33000 12904 33154 33156
subst 33006 33007 32384 33126 33157
spec 23777 1 23784
subst 32999 33002 32384 33158 33159
refl 32996
law 33161
subst 32998 32991 32384 33160 33162
+ 1 32993
= 32994 33164
= 23560 1
* 391 860
= 23684 1
* 18472 374
spec 23145 374 23146
* 1963 374
= 23693 868
refl 33171
law 33173
subst 33172 1963 18472 19015 33174
= 1 23693
spec 18565 374 23157
subst 33176 33171 33167 33177 33174
subst 33168 33171 33169 33175 33178
subst 33168 33169 12900 33170 33179
= 23708 1958
refl 18561
law 33182
subst 33181 1915 860 20059 33183
spec 23825 1 23826
subst 33166 18561 33167 33184 33185
subst 33166 33167 12900 33180 33186
refl 32992
law 33188
subst 33165 18560 12900 33187 33189
subst 32995 32996 32385 33163 33190
spec 23836 1 23843
subst 32990 32992 32385 33191 33192
refl 32987
law 33194
subst 32989 32981 32385 33193 33195
+ 1 32984
= 32985 33197
= 32983 1
* 391 842
* 387 869
= 33201 1
* 18472 371
spec 23145 371 23146
* 1963 371
* 1962 374
= 33206 860
refl 33205
law 33208
subst 33207 1963 18472 19015 33209
= 1 33206
spec 18565 371 23157
subst 33211 33205 33200 33212 33209
subst 33202 33205 33203 33210 33213
subst 33202 33203 12898 33204 33214
* 387 1908
= 33216 1958
refl 19196
law 33218
subst 33217 1903 842 18763 33219
spec 23874 1 23875
subst 33199 19196 33200 33220 33221
subst 33199 33200 12898 33215 33222
refl 32982
law 33224
subst 33198 19195 12898 33223 33225
subst 32986 32987 32386 33196 33226
spec 23885 1 23892
subst 32980 32982 32386 33227 33228
= 12868 61
refl 2375
law 33231
subst 33230 416 23518 24158 33232
subst 32977 32978 32386 33229 33233
refl 32974
law 33235
subst 32976 2375 32386 33234 33236
+ 1 12868
= 12869 33238
= 12863 1
* 22855 5
* 22861 17
= 33242 1
* 12895 5
* 22854 5
+ 33244 33245
* 12905 17
* 22860 17
+ 33247 33248
= 33249 1
+ 12919 33245
+ 12934 33248
= 33252 13554
= 33248 1
* 12901 5
* 22853 5
+ 33255 33256
* 13046 17
* 22859 17
+ 33258 33259
= 33260 1
+ 12922 33256
+ 13089 33259
= 33263 13812
= 33259 1
* 22852 5
+ 22867 33266
* 22858 17
+ 24479 33268
= 33269 1
+ 12924 33266
+ 12936 33268
= 33272 13969
= 33268 1
* 22851 5
+ 32983 33275
* 12937 17
* 22857 17
+ 33277 33278
= 33279 1
+ 12925 33275
+ 12938 33278
= 33282 13971
= 33278 1
* 12915 5
+ 33003 33285
* 12939 17
* 803 17
+ 33287 33288
= 33289 1
+ 12928 33285
+ 12940 33288
= 33292 14340
= 33288 1
* 386 843
* 375 865
= 33296 1
* 19115 375
spec 23588 375 23589
* 1968 375
* 462 371
= 33301 842
refl 33300
law 33303
subst 33302 1968 19115 19687 33304
= 1 33301
spec 23600 375 23601
subst 33306 33300 33295 33307 33304
subst 33297 33300 33298 33305 33308
subst 33297 33298 12929 33299 33309
* 386 1902
* 375 476
= 33312 1895
refl 33311
law 33314
subst 33313 1902 843 19293 33315
spec 22952 5 22953
subst 33294 33311 33295 33316 33317
subst 33294 33295 12929 33310 33318
refl 33291
law 33320
subst 33293 33285 12929 33319 33321
+ 1 33288
= 33289 33323
= 33287 1
* 386 840
= 33326 1
* 18475 371
spec 23631 371 23632
* 458 374
= 33330 860
refl 33136
law 33332
subst 33331 1977 18475 19088 33333
= 1 33330
spec 23643 371 23644
subst 33335 33136 33131 33336 33333
subst 33327 33136 33328 33334 33337
subst 33327 33328 12928 33329 33338
* 386 1900
= 33340 1978
refl 33147
law 33342
subst 33341 1894 850 18678 33343
spec 22997 5 22998
subst 33325 33147 33131 33344 33345
subst 33325 33131 12928 33339 33346
refl 33286
law 33348
subst 33324 33003 12928 33347 33349
subst 33290 33291 30904 33322 33350
spec 23008 5 23016
subst 33284 33286 30904 33351 33352
refl 33281
law 33354
subst 33283 33275 30904 33353 33355
+ 1 33278
= 33279 33357
= 33277 1
* 390 847
= 33360 1
* 18474 374
spec 23690 374 23691
* 472 370
= 33364 868
refl 33206
law 33366
subst 33365 1962 18474 19023 33367
= 1 33364
spec 23702 374 23703
subst 33369 33206 33201 33370 33367
subst 33361 33206 33362 33368 33371
subst 33361 33362 12925 33363 33372
* 390 1892
= 33374 1969
refl 33216
law 33376
subst 33375 1908 869 20013 33377
spec 23059 5 23060
subst 33359 33216 33201 33378 33379
subst 33359 33201 12925 33373 33380
refl 33276
law 33382
subst 33358 32983 12925 33381 33383
subst 33280 33281 30905 33356 33384
spec 23070 5 23078
subst 33274 33276 30905 33385 33386
refl 33271
law 33388
subst 33273 33266 30905 33387 33389
+ 1 33268
= 33269 33391
= 24479 1
= 24533 1
* 18474 371
spec 23690 371 23691
= 24542 860
refl 23203
law 33398
subst 33397 1962 18474 19023 33399
= 1 24542
spec 23702 371 23703
subst 33401 23203 23198 33402 33399
subst 33394 23203 33395 33400 33403
subst 33394 33395 12924 33396 33404
= 24557 1969
refl 23214
law 33407
subst 33406 1894 850 18678 33408
spec 23111 5 23112
subst 33393 23214 23198 33409 33410
subst 33393 23198 12924 33405 33411
refl 33267
law 33413
subst 33392 22867 12924 33412 33414
subst 33270 33271 30906 33390 33415
spec 23122 5 23130
subst 33265 33267 30906 33416 33417
refl 33262
law 33419
subst 33264 33256 30906 33418 33420
+ 1 33259
= 33260 33422
= 33258 1
* 391 859
* 387 985
= 33426 1
* 19114 370
spec 23799 370 23800
* 1957 370
* 1981 689
= 33431 979
refl 33430
law 33433
subst 33432 1957 19114 19626 33434
= 1 33431
spec 23811 370 23812
subst 33436 33430 33425 33437 33434
subst 33427 33430 33428 33435 33438
subst 33427 33428 12922 33429 33439
* 391 1914
* 387 709
= 33442 1958
refl 33441
law 33444
subst 33443 1914 859 20354 33445
spec 23169 5 23170
subst 33424 33441 33425 33446 33447
subst 33424 33425 12922 33440 33448
refl 33257
law 33450
subst 33423 33255 12922 33449 33451
subst 33261 33262 30907 33421 33452
spec 23180 5 23188
subst 33254 33257 30907 33453 33454
refl 33251
law 33456
subst 33253 33245 30907 33455 33457
+ 1 33248
= 33249 33459
= 33247 1
* 391 843
* 387 865
= 33463 1
* 19114 375
spec 23799 375 23800
* 1957 375
* 1981 371
= 33468 842
refl 33467
law 33470
subst 33469 1957 19114 19626 33471
= 1 33468
spec 23811 375 23812
subst 33473 33467 33462 33474 33471
subst 33464 33467 33465 33472 33475
subst 33464 33465 12919 33466 33476
* 391 1902
* 387 476
= 33479 1958
refl 33478
law 33481
subst 33480 1902 843 19293 33482
spec 23219 5 23220
subst 33461 33478 33462 33483 33484
subst 33461 33462 12919 33477 33485
refl 33246
law 33487
subst 33460 33244 12919 33486 33488
subst 33250 33251 30908 33458 33489
spec 23230 5 23237
subst 33243 33246 30908 33490 33491
= 12863 23895
refl 2374
law 33494
subst 33493 433 22855 23503 33495
subst 33240 33241 30908 33492 33496
refl 2376
law 33498
subst 33239 2374 30908 33497 33499
subst 32381 32974 32387 33237 33500
subst 32381 32387 30914 32973 33501
refl 32378
law 33503
subst 32380 2376 30914 33502 33504
+ 1 12869
= 12870 33506
= 12858 1
+ 12938 12940
+ 12934 33509
+ 12931 33510
+ 13028 33511
+ 13091 13092
+ 12947 33513
+ 12946 33514
+ 13099 33515
= 33516 1
+ 12940 13027
+ 12938 33518
+ 12934 33519
+ 12931 33520
+ 12944 33521
+ 13092 13098
+ 13091 33523
+ 12947 33524
+ 12946 33525
+ 13093 33526
= 33527 1
+ 12944 33520
+ 12931 33529
+ 13093 33525
+ 12946 33531
= 33532 14561
= 33531 1
+ 12944 33519
+ 12934 33535
+ 13093 33524
+ 12947 33537
= 33538 15024
= 33537 1
+ 12944 33518
+ 12938 33541
+ 13093 33523
+ 13091 33543
= 33544 15283
+ 13093 15285
+ 13092 15858
= 33546 33547
spec 27476 12940 27477
spec 33548 13027 33549
refl 33542
law 33551
subst 33545 33541 13029 33550 33552
+ 13093 15283
+ 13091 15858
= 33554 33555
spec 27476 12938 27477
spec 33556 33518 33557
subst 33540 33542 13030 33553 33558
refl 33536
law 33560
subst 33539 33535 13030 33559 33561
+ 13093 15024
+ 12947 15858
= 33563 33564
spec 27476 12934 27477
spec 33565 33519 33566
subst 33534 33536 13031 33562 33567
refl 33530
law 33569
subst 33533 33529 13031 33568 33570
+ 13093 14561
+ 12946 15858
= 33572 33573
spec 27476 12931 27477
spec 33574 33520 33575
subst 33528 33530 13032 33571 33576
+ 13027 33511
+ 12944 33578
+ 13098 33515
+ 13093 33580
= 33581 15858
= 33580 1
+ 12934 16937
+ 12931 33584
+ 12945 33585
+ 12947 16955
+ 12946 33587
+ 13094 33588
= 33589 1
+ 12945 33584
+ 12931 33591
+ 13094 33587
+ 12946 33593
= 33594 14561
= 33593 1
+ 12945 16937
+ 12934 33597
+ 13094 16955
+ 12947 33599
= 33600 15024
= 33599 1
+ 12945 16936
+ 12938 33603
+ 13094 16954
+ 13091 33605
= 33606 15283
+ 13094 15285
+ 13092 15860
= 33608 33609
spec 18352 12940 18353
spec 33610 13026 33611
refl 33604
law 33613
subst 33607 33603 33518 33612 33614
+ 13094 15283
+ 13091 15860
= 33616 33617
spec 18352 12938 18353
spec 33618 16936 33619
subst 33602 33604 33519 33615 33620
refl 33598
law 33622
subst 33601 33597 33519 33621 33623
spec 18346 16937 18354
subst 33596 33598 33520 33624 33625
refl 33592
law 33627
subst 33595 33591 33520 33626 33628
+ 13094 14561
= 33630 18397
spec 18352 12931 18353
spec 33631 33584 33632
subst 33590 33592 33521 33629 33633
+ 13026 33511
+ 12945 33635
+ 13097 33515
+ 13094 33637
= 33638 15860
= 33637 1
+ 12940 12950
+ 12938 33641
+ 12934 33642
+ 12931 33643
+ 12947 33644
+ 13092 13096
+ 13091 33646
+ 12947 33647
+ 12946 33648
+ 13095 33649
= 33650 1
+ 12947 33643
+ 12931 33652
+ 13095 33648
+ 12946 33654
= 33655 14561
= 33654 1
+ 12947 33642
+ 12934 33658
+ 13095 33647
+ 12947 33660
= 33661 15024
= 33660 1
+ 12947 33641
+ 12938 33664
+ 13095 33646
+ 13091 33666
= 33667 15283
+ 13095 15285
+ 13092 16181
= 33669 33670
spec 17675 12940 17676
spec 33671 12950 33672
refl 33665
law 33674
subst 33668 33664 16936 33673 33675
+ 13095 15283
+ 13091 16181
= 33677 33678
spec 17675 12938 17676
spec 33679 33641 33680
subst 33663 33665 16937 33676 33681
refl 33659
law 33683
subst 33662 33658 16937 33682 33684
spec 17693 33642 17694
subst 33657 33659 33584 33685 33686
refl 33653
law 33688
subst 33656 33652 33584 33687 33689
spec 17702 33643 17703
subst 33651 33653 33585 33690 33691
+ 12950 33511
+ 12947 33693
+ 13096 33515
+ 13095 33695
= 33696 16181
= 33695 1
+ 12950 33510
+ 12931 33699
+ 13096 33514
+ 12946 33701
= 33702 14561
= 33701 1
+ 12950 33509
+ 12934 33705
+ 13096 33513
+ 12947 33707
= 33708 15024
= 33707 1
+ 12950 12940
+ 12938 33711
+ 13096 13092
+ 13091 33713
= 33714 15283
spec 17850 12940 17851
refl 33712
law 33717
subst 33715 33711 33641 33716 33718
+ 13096 15283
= 33720 19840
spec 17864 12938 17865
spec 33721 12940 33722
subst 33710 33712 33642 33719 33723
refl 33706
law 33725
subst 33709 33705 33642 33724 33726
spec 17874 33509 17875
subst 33704 33706 33643 33727 33728
refl 33700
law 33730
subst 33703 33699 33643 33729 33731
spec 17883 33510 17884
subst 33698 33700 33644 33732 33733
refl 33694
law 33735
subst 33697 33693 33644 33734 33736
spec 17964 33511 17970
subst 33640 33694 33645 33737 33738
subst 33640 33645 33585 33692 33739
refl 33636
law 33741
subst 33639 33635 33585 33740 33742
spec 28517 33511 28523
subst 33583 33636 33586 33743 33744
subst 33583 33586 33521 33634 33745
refl 33579
law 33747
subst 33582 33578 33521 33746 33748
spec 28532 33511 28538
subst 33517 33579 33522 33749 33750
subst 33517 33522 13032 33577 33751
+ 13028 2372
+ 13099 12857
= 33754 28530
= 12857 1
* 24806 17
* 24810 94
= 33758 1
* 12895 17
* 24805 17
+ 33760 33761
* 24809 94
+ 24824 33763
= 33764 1
+ 12931 33761
+ 12946 33763
= 33767 14561
= 33763 1
* 24804 17
+ 33247 33770
* 12935 94
* 24808 94
+ 33772 33773
= 33774 1
+ 12934 33770
+ 12947 33773
= 33777 15024
= 33773 1
+ 33277 33287
* 13065 94
* 829 94
+ 33781 33782
= 33783 1
+ 12938 33287
+ 13091 33782
= 33786 15283
= 33782 1
* 375 839
= 33789 1
* 18485 374
spec 24496 374 24497
* 475 370
= 33793 868
refl 33330
law 33795
subst 33794 458 18485 20175 33796
= 1 33793
spec 24508 374 24509
subst 33798 33330 33326 33799 33796
subst 33790 33330 33791 33797 33800
subst 33790 33791 12940 33792 33801
* 375 1899
= 33803 1895
refl 33340
law 33805
subst 33804 1900 840 19964 33806
spec 24875 17 24876
subst 33788 33340 33326 33807 33808
subst 33788 33326 12940 33802 33809
refl 33785
law 33811
subst 33787 33287 12940 33810 33812
+ 1 33782
= 33783 33814
= 33781 1
* 386 994
= 33817 1
* 18484 370
spec 24539 370 24540
* 471 689
= 33821 979
refl 33364
law 33823
subst 33822 472 18484 20516 33824
= 1 33821
spec 24551 370 24552
subst 33826 33364 33360 33827 33824
subst 33818 33364 33819 33825 33828
subst 33818 33819 12938 33820 33829
* 386 717
= 33831 1978
refl 33374
law 33833
subst 33832 1892 847 20302 33834
spec 24917 17 24918
subst 33816 33374 33360 33835 33836
subst 33816 33360 12938 33830 33837
refl 33780
law 33839
subst 33815 33277 12938 33838 33840
subst 33784 33785 33509 33813 33841
spec 24928 17 24936
subst 33779 33780 33509 33842 33843
refl 33776
law 33845
subst 33778 33770 33509 33844 33846
+ 1 33773
= 33774 33848
= 33772 1
* 390 848
= 33851 1
* 18476 371
spec 24597 371 24598
* 457 374
= 33855 860
refl 33468
law 33857
subst 33856 1981 18476 19052 33858
= 1 33855
spec 24609 371 24610
subst 33860 33468 33463 33861 33858
subst 33852 33468 33853 33859 33862
subst 33852 33853 12934 33854 33863
* 390 1891
= 33865 1969
refl 33479
law 33867
subst 33866 476 865 18621 33868
spec 23111 17 23112
subst 33850 33479 33463 33869 33870
subst 33850 33463 12934 33864 33871
refl 33771
law 33873
subst 33849 33247 12934 33872 33874
subst 33775 33776 33510 33847 33875
spec 24984 17 24985
subst 33769 33771 33510 33876 33877
refl 33766
law 33879
subst 33768 33761 33510 33878 33880
+ 1 33763
= 33764 33882
= 24824 1
* 391 857
= 24945 1
* 19116 375
spec 24646 375 24647
* 1972 375
= 24954 842
refl 33889
law 33891
subst 33890 1972 19116 19655 33892
= 1 24954
spec 24658 375 24659
subst 33894 33889 33885 33895 33892
subst 33886 33889 33887 33893 33896
subst 33886 33887 12931 33888 33897
* 391 462
= 24969 1958
refl 33899
law 33901
subst 33900 462 857 19241 33902
spec 23219 17 23220
subst 33884 33899 33885 33903 33904
subst 33884 33885 12931 33898 33905
refl 33762
law 33907
subst 33883 33760 12931 33906 33908
subst 33765 33766 33511 33881 33909
spec 25033 17 25034
subst 33759 33762 33511 33910 33911
= 12857 24683
refl 2372
law 33914
subst 33913 425 24806 25145 33915
subst 33756 33757 33511 33912 33916
refl 33753
law 33918
subst 33755 2372 33511 33917 33919
+ 1 12857
= 12858 33921
= 12853 1
* 24450 94
* 24454 391
= 33925 1
* 12897 94
* 24449 94
+ 33927 33928
* 12907 391
* 24453 391
+ 33930 33931
= 33932 1
+ 12944 33928
+ 13093 33931
= 33935 15858
= 33931 1
* 12903 94
* 24448 94
+ 33938 33939
* 12913 391
* 24452 391
+ 33941 33942
= 33943 1
+ 12945 33939
+ 13094 33942
= 33946 15860
= 33942 1
+ 33772 24482
* 12941 391
* 13061 391
+ 33950 33951
= 33952 1
+ 12947 24482
+ 13095 33951
= 33955 16181
= 33951 1
* 375 20254
= 33958 1
* 20202 370
spec 24850 370 24851
* 423 689
= 33962 979
refl 24543
law 33964
subst 33963 471 20202 20522 33965
= 1 33962
spec 24862 370 24863
subst 33967 24543 24534 33968 33965
subst 33959 24543 33960 33966 33969
subst 33959 33960 12950 33961 33970
* 375 1767
= 33972 1895
refl 24558
law 33974
subst 33973 1899 839 20263 33975
spec 24522 94 24523
subst 33957 24558 24534 33976 33977
subst 33957 24534 12950 33971 33978
refl 33954
law 33980
subst 33956 24482 12950 33979 33981
+ 1 33951
= 33952 33983
= 33950 1
* 386 12901
= 33986 1
* 18486 374
spec 24892 374 24893
* 479 370
= 33990 868
refl 33855
law 33992
subst 33991 457 18486 20181 33993
= 1 33990
spec 24904 374 24905
subst 33995 33855 33851 33996 33993
subst 33987 33855 33988 33994 33997
subst 33987 33988 12947 33989 33998
* 386 427
= 34000 1978
refl 33865
law 34002
subst 34001 1891 848 19925 34003
spec 24564 94 24565
subst 33985 33865 33851 34004 34005
subst 33985 33851 12947 33999 34006
refl 33949
law 34008
subst 33984 33772 12947 34007 34009
subst 33953 33954 13026 33982 34010
spec 24575 94 24582
subst 33948 33949 13026 34011 34012
refl 33945
law 34014
subst 33947 33939 13026 34013 34015
+ 1 33942
= 33943 34017
= 33941 1
* 387 866
* 390 12897
= 34021 1
* 19117 375
spec 24951 375 24952
* 1971 375
* 465 371
= 34026 842
refl 34025
law 34028
subst 34027 1971 19117 19661 34029
= 1 34026
spec 24963 375 24964
subst 34031 34025 34020 34032 34029
subst 34022 34025 34023 34030 34033
subst 34022 34023 12945 34024 34034
* 387 475
* 390 406
= 34037 1969
refl 34036
law 34039
subst 34038 475 866 19203 34040
spec 23766 94 23767
subst 34019 34036 34020 34041 34042
subst 34019 34020 12945 34035 34043
refl 33940
law 34045
subst 34018 33938 12945 34044 34046
subst 33944 33945 13027 34016 34047
spec 24630 94 24631
subst 33937 33940 13027 34048 34049
refl 33934
law 34051
subst 33936 33928 13027 34050 34052
+ 1 33931
= 33932 34054
= 33930 1
* 391 856
* 387 12899
= 34058 1
* 18477 371
spec 25000 371 25001
* 1980 371
* 12886 374
= 34063 860
refl 34062
law 34065
subst 34064 1980 18477 19058 34066
= 1 34063
spec 25012 371 25013
subst 34068 34062 34057 34069 34066
subst 34059 34062 34060 34067 34070
subst 34059 34060 12944 34061 34071
* 391 461
* 387 410
= 34074 1958
refl 34073
law 34076
subst 34075 461 856 18574 34077
spec 23874 94 23875
subst 34056 34073 34057 34078 34079
subst 34056 34057 12944 34072 34080
refl 33929
law 34082
subst 34055 33927 12944 34081 34083
subst 33933 33934 13028 34053 34084
spec 24679 94 24680
subst 33926 33929 13028 34085 34086
= 12853 18472
refl 2371
law 34089
subst 34088 408 24450 24793 34090
subst 33923 33924 13028 34087 34091
refl 2373
law 34093
subst 33922 2371 13028 34092 34094
subst 33508 33753 33512 33920 34095
subst 33508 33512 13032 33752 34096
refl 2377
law 34098
subst 33507 2373 13032 34097 34099
subst 30903 32378 30915 33505 34100
subst 30903 30915 13044 32377 34101
refl 2385
law 34103
subst 30902 2377 13044 34102 34104
subst 12894 28727 25166 30900 34105
subst 12894 25166 12989 28726 34106
subst 12894 12989 2400 25165 34107
mp 2401 2542 34108
* 404 5
* 421 1
+ 34110 34111
* 407 5
* 424 1
+ 34113 34114
+ 34112 34115
* 411 94
* 428 17
+ 34117 34118
* 414 94
* 431 17
+ 34120 34121
+ 34119 34122
* 407 94
* 424 17
+ 34124 34125
+ 34123 34126
+ 34116 34127
* 428 5
* 411 1
+ 34129 34130
* 431 5
* 414 1
+ 34132 34133
+ 34131 34134
* 424 5
* 407 1
+ 34136 34137
+ 34135 34138
+ 34128 34139
+ 34140 2417
* 421 5
* 404 1
+ 34142 34143
+ 34144 34138
* 428 94
* 411 17
+ 34146 34147
* 431 94
* 414 17
+ 34149 34150
+ 34148 34151
* 424 94
* 407 17
+ 34153 34154
+ 34152 34155
+ 34145 34156
* 411 5
* 428 1
+ 34158 34159
* 414 5
* 431 1
+ 34161 34162
+ 34160 34163
+ 34164 34115
+ 34157 34165
+ 34166 2434
= 34141 34167
+ 2409 34166
+ 2426 34140
= 34169 34170
* 12852 17
* 12856 5
+ 34172 34173
* 12867 391
* 12862 94
+ 34175 34176
+ 34174 34177
+ 34178 12869
* 12854 17
* 12850 5
+ 34180 34181
* 12855 17
* 12851 5
+ 34183 34184
+ 34182 34185
* 12859 391
* 12864 94
+ 34187 34188
* 12860 391
* 12865 94
+ 34190 34191
+ 34189 34192
* 12855 391
* 12851 94
+ 34194 34195
+ 34193 34196
+ 34186 34197
* 12864 17
* 12859 5
+ 34199 34200
* 12865 17
* 12860 5
+ 34202 34203
+ 34201 34204
* 12851 17
* 12855 5
+ 34206 34207
+ 34205 34208
+ 34198 34209
+ 34179 34210
* 12856 17
* 12852 5
+ 34212 34213
* 12862 391
* 12867 94
+ 34215 34216
+ 34214 34217
+ 34218 12995
* 12850 17
* 12854 5
+ 34220 34221
+ 34222 34208
* 12864 391
* 12859 94
+ 34224 34225
* 12865 391
* 12860 94
+ 34227 34228
+ 34226 34229
* 12851 391
* 12855 94
+ 34231 34232
+ 34230 34233
+ 34223 34234
* 12859 17
* 12864 5
+ 34236 34237
* 12860 17
* 12865 5
+ 34239 34240
+ 34238 34241
+ 34242 34185
+ 34235 34243
+ 34219 34244
= 34211 34245
+ 34244 1
* 689 12883
* 370 12889
+ 34248 34249
* 374 12873
* 371 12877
+ 34251 34252
+ 34250 34253
+ 34254 13002
+ 34210 34255
= 34247 34256
+ 34179 1
+ 34219 34255
= 34258 34259
imp 34257 34260
imp 34246 34261
* 691 371
+ 34263 12849
+ 34264 421
* 34265 94
* 689 371
* 691 375
+ 34267 34268
+ 34269 404
* 34270 17
+ 34266 34271
+ 1784 819
+ 34273 421
* 34274 387
+ 1801 828
+ 34276 404
* 34277 391
+ 34275 34278
+ 34272 34279
* 34277 94
* 34274 17
+ 34281 34282
+ 34280 34283
* 34269 94
* 34264 17
+ 34285 34286
* 404 94
* 421 17
+ 34288 34289
+ 34287 34290
* 1801 387
* 1784 391
+ 34292 34293
* 828 387
* 819 391
+ 34295 34296
+ 34294 34297
* 404 387
* 421 391
+ 34299 34300
+ 34298 34301
+ 34291 34302
* 1784 94
* 1801 17
+ 34304 34305
* 819 94
* 828 17
+ 34307 34308
+ 34306 34309
* 421 94
* 404 17
+ 34311 34312
+ 34310 34313
+ 34303 34314
+ 34284 34315
* 34270 94
* 34265 17
+ 34317 34318
* 34277 387
* 34274 391
+ 34320 34321
+ 34319 34322
* 34274 94
* 34277 17
+ 34324 34325
+ 34323 34326
* 34264 94
* 34269 17
+ 34328 34329
+ 34330 34313
* 1784 387
* 1801 391
+ 34332 34333
* 819 387
* 828 391
+ 34335 34336
+ 34334 34337
* 421 387
* 404 391
+ 34339 34340
+ 34338 34341
+ 34331 34342
* 1801 94
* 1784 17
+ 34344 34345
* 828 94
* 819 17
+ 34347 34348
+ 34346 34349
+ 34350 34290
+ 34343 34351
+ 34327 34352
= 34316 34353
+ 34352 1
+ 34315 5
= 34355 34356
+ 34284 1
+ 34327 5
= 34358 34359
imp 34357 34360
imp 34354 34361
all 34362
* 686 374
+ 34364 34263
+ 34365 12854
* 34366 391
* 691 374
* 686 371
+ 34368 34369
+ 34370 12850
* 34371 94
+ 34367 34372
+ 2764 1782
* 689 374
+ 34375 817
+ 34374 34376
+ 34377 12854
* 34378 390
+ 34268 1763
+ 809 34267
+ 34380 34381
+ 34382 12850
* 34383 387
+ 34379 34384
+ 34373 34385
* 34383 391
* 34378 94
+ 34387 34388
+ 34386 34389
+ 34390 17
* 34371 391
* 34366 94
+ 34392 34393
* 34383 390
* 34378 387
+ 34395 34396
+ 34394 34397
* 34378 391
* 34383 94
+ 34399 34400
+ 34398 34401
* 34365 391
* 34370 94
+ 34403 34404
* 12854 391
* 12850 94
+ 34406 34407
+ 34405 34408
* 34374 390
* 34380 387
+ 34410 34411
* 34376 390
* 34381 387
+ 34413 34414
+ 34412 34415
* 12854 390
* 12850 387
+ 34417 34418
+ 34416 34419
+ 34409 34420
* 34380 391
* 34374 94
+ 34422 34423
* 34381 391
* 34376 94
+ 34425 34426
+ 34424 34427
* 12850 391
* 12854 94
+ 34429 34430
+ 34428 34431
+ 34421 34432
+ 34402 34433
= 34391 34434
+ 34433 1
= 34436 18
+ 34390 1
+ 34402 5
= 34438 34439
imp 34437 34440
imp 34435 34441
all 34442
all 34443
* 684 370
+ 34445 34364
+ 34446 34269
* 34447 387
* 686 370
* 684 374
+ 34449 34450
+ 34451 34264
* 34452 391
+ 34448 34453
* 684 371
+ 34455 2764
* 691 370
+ 34457 34375
+ 34456 34458
+ 34459 34269
* 34460 386
+ 34369 2776
* 689 370
+ 34463 34368
+ 34462 34464
+ 34465 34264
* 34466 390
+ 34461 34467
+ 34454 34468
* 34466 387
* 34460 391
+ 34470 34471
+ 34469 34472
+ 34473 17
* 34452 387
* 34447 391
+ 34475 34476
* 34466 386
* 34460 390
+ 34478 34479
+ 34477 34480
* 34460 387
* 34466 391
+ 34482 34483
+ 34481 34484
+ 34485 94
= 34474 34486
+ 34473 1
+ 34485 5
= 34488 34489
imp 634 34490
imp 34487 34491
all 34492
all 34493
all 34494
* 1084 689
+ 34496 34445
+ 34497 34370
* 34498 390
* 1084 370
+ 955 34500
+ 34501 34365
* 34502 387
+ 34499 34503
* 1084 374
+ 34505 34455
+ 946 34457
+ 34506 34507
+ 34508 34370
* 34509 375
+ 34450 2860
+ 932 34449
+ 34511 34512
+ 34513 34365
* 34514 386
+ 34510 34515
+ 34504 34516
* 34514 390
* 34509 387
+ 34518 34519
+ 34517 34520
+ 34521 17
= 34522 632
+ 34521 1
= 34524 636
imp 634 34525
imp 34523 34526
all 34527
all 34528
all 34529
all 34530
spec 644 2409 2542
spec 34531 2426 34532
spec 34495 34140 34533
spec 34444 34166 34534
spec 34363 2434 34535
spec 34262 2417 34536
+ 2376 34165
+ 2391 34139
= 34538 34539
+ 2408 34157
+ 2425 34128
= 34541 34542
+ 34178 34198
+ 34218 34235
= 34544 34545
+ 12869 1
+ 12995 34243
= 34547 34548
+ 34198 1
+ 34179 34550
= 34551 34245
imp 34549 34552
imp 34546 34553
+ 34280 34303
+ 34323 34343
= 34555 34556
+ 34283 1
+ 34326 5
= 34558 34559
+ 34303 1
+ 34284 34561
+ 34343 5
+ 34327 34563
= 34562 34564
imp 34560 34565
imp 34557 34566
all 34567
* 34370 391
* 34365 94
+ 34569 34570
+ 34571 34431
* 34380 390
* 34374 387
+ 34573 34574
* 34381 390
* 34376 387
+ 34576 34577
+ 34575 34578
* 12850 390
* 12854 387
+ 34580 34581
+ 34579 34582
+ 34572 34583
+ 34386 34584
+ 34398 34421
= 34585 34586
+ 34389 1
= 34588 18
+ 34584 1
+ 34390 34590
+ 34398 17
+ 34421 5
+ 34592 34593
= 34591 34594
imp 34589 34595
imp 34587 34596
all 34597
all 34598
* 34451 387
* 34446 391
+ 34600 34601
* 34264 387
* 34269 391
+ 34603 34604
+ 34602 34605
* 34462 386
* 34456 390
+ 34607 34608
* 34464 386
* 34458 390
+ 34610 34611
+ 34609 34612
* 34264 386
* 34269 390
+ 34614 34615
+ 34613 34616
+ 34606 34617
+ 34469 34618
* 34446 387
* 34451 391
+ 34620 34621
* 34269 387
* 34264 391
+ 34623 34624
+ 34622 34625
* 34456 386
* 34462 390
+ 34627 34628
* 34458 386
* 34464 390
+ 34630 34631
+ 34629 34632
* 34269 386
* 34264 390
+ 34634 34635
+ 34633 34636
+ 34626 34637
+ 34481 34638
= 34619 34639
+ 34469 94
+ 34618 1
+ 34641 34642
+ 34481 17
+ 34638 5
+ 34644 34645
= 34643 34646
imp 634 34647
imp 34640 34648
all 34649
all 34650
all 34651
+ 34517 391
* 34502 390
* 34498 387
+ 34654 34655
* 34514 375
* 34509 386
+ 34657 34658
+ 34656 34659
* 34497 390
* 34501 387
+ 34661 34662
* 34370 390
* 34365 387
+ 34664 34665
+ 34663 34666
* 34506 375
* 34511 386
+ 34668 34669
* 34507 375
* 34512 386
+ 34671 34672
+ 34670 34673
* 34370 375
* 34365 386
+ 34675 34676
+ 34674 34677
+ 34667 34678
+ 34660 34679
= 34653 34680
+ 34517 94
+ 34682 2082
+ 34660 17
+ 34679 5
+ 34684 34685
= 34683 34686
imp 634 34687
imp 34681 34688
all 34689
all 34690
all 34691
all 34692
* 1081 691
+ 34694 34496
+ 34695 34451
* 34696 386
* 1081 689
+ 6511 34698
+ 34699 34446
* 34700 390
+ 34697 34701
* 1081 370
+ 34703 34505
+ 34704 947
+ 34705 34451
* 34706 371
* 1081 374
+ 34500 34708
+ 34709 956
+ 34710 34446
* 34711 375
+ 34707 34712
+ 34702 34713
+ 34714 391
* 34700 386
* 34696 390
+ 34716 34717
* 34711 371
* 34706 375
+ 34719 34720
+ 34718 34721
+ 34722 387
= 34715 34723
+ 34714 94
+ 34725 2082
+ 34722 17
+ 34727 2085
= 34726 34728
imp 634 34729
imp 34724 34730
all 34731
all 34732
all 34733
all 34734
all 34735
* 1077 686
+ 34737 34694
+ 34738 34501
* 34739 375
* 1077 691
+ 6608 34741
+ 34742 34497
* 34743 386
+ 34740 34744
* 1077 689
+ 34746 34703
+ 34747 6506
+ 34748 34501
* 34749 374
* 1077 370
+ 34698 34751
+ 34752 6512
+ 34753 34497
* 34754 371
+ 34750 34755
+ 34745 34756
+ 34757 391
= 34758 2079
+ 34757 94
+ 34760 2082
= 34761 2086
imp 634 34762
imp 34759 34763
all 34764
all 34765
all 34766
all 34767
all 34768
all 34769
spec 2096 2408 2542
spec 34770 2425 34771
spec 34736 34128 34772
spec 34693 34157 34773
spec 34652 2376 34774
spec 34599 2391 34775
spec 34568 34139 34776
spec 34554 34165 34777
+ 2407 34156
+ 2424 34127
= 34779 34780
+ 2404 34145
+ 2421 34116
= 34782 34783
+ 34174 34186
+ 34214 34223
= 34785 34786
+ 34177 1
+ 34217 34234
= 34788 34789
+ 34186 1
+ 34178 34791
= 34792 34545
imp 34790 34793
imp 34787 34794
+ 34272 34291
+ 34319 34331
= 34796 34797
+ 34279 1
+ 34322 5
= 34799 34800
+ 34291 1
+ 34280 34802
+ 34331 5
+ 34323 34804
= 34803 34805
imp 34801 34806
imp 34798 34807
all 34808
+ 34373 34572
+ 34394 34409
= 34810 34811
+ 34385 1
= 34813 18
+ 34572 1
+ 34386 34815
+ 34394 17
+ 34409 5
+ 34817 34818
= 34816 34819
imp 34814 34820
imp 34812 34821
all 34822
all 34823
+ 34454 34606
+ 34477 34626
= 34825 34826
+ 34454 94
+ 34606 1
+ 34828 34829
+ 34477 17
+ 34626 5
+ 34831 34832
= 34830 34833
imp 634 34834
imp 34827 34835
all 34836
all 34837
all 34838
+ 34504 391
+ 34656 34667
= 34840 34841
+ 34504 94
+ 34843 2082
+ 34656 17
+ 34667 5
+ 34845 34846
= 34844 34847
imp 634 34848
imp 34842 34849
all 34850
all 34851
all 34852
all 34853
+ 34702 391
+ 34718 387
= 34855 34856
+ 34702 94
+ 34858 2082
+ 34718 17
+ 34860 2085
= 34859 34861
imp 634 34862
imp 34857 34863
all 34864
all 34865
all 34866
all 34867
all 34868
+ 34745 391
= 34870 2079
+ 34745 94
+ 34872 2082
= 34873 2086
imp 634 34874
imp 34871 34875
all 34876
all 34877
all 34878
all 34879
all 34880
all 34881
spec 2096 2404 2542
spec 34882 2421 34883
spec 34869 34116 34884
spec 34854 34145 34885
spec 34839 2407 34886
spec 34824 2424 34887
spec 34809 34127 34888
spec 34795 34156 34889
* 12856 1
+ 34172 34891
* 12850 1
+ 34180 34893
* 12851 1
+ 34183 34895
+ 34894 34896
+ 34892 34897
* 12852 1
+ 34212 34899
* 12854 1
+ 34220 34901
* 12855 1
+ 34206 34903
+ 34902 34904
+ 34900 34905
= 34898 34906
* 34265 5
* 34270 1
+ 34908 34909
* 34269 5
* 34264 1
+ 34911 34912
+ 34913 34112
+ 34910 34914
* 34270 5
* 34265 1
+ 34916 34917
* 34264 5
* 34269 1
+ 34919 34920
+ 34921 34144
+ 34918 34922
= 34915 34923
all 34924
+ 34365 17
* 34926 5
* 34371 1
+ 34927 34928
* 34370 5
* 34365 1
+ 34930 34931
+ 34181 67
+ 34932 34933
+ 34929 34934
* 34371 5
* 34926 1
+ 34936 34937
* 34365 5
* 34370 1
+ 34939 34940
+ 66 34893
+ 34941 34942
+ 34938 34943
= 34935 34944
all 34945
all 34946
+ 34446 17
* 34948 5
+ 34451 94
* 34950 1
+ 34949 34951
* 34451 5
* 34446 1
+ 34953 34954
+ 34955 2102
+ 34952 34956
* 34950 5
* 34948 1
+ 34958 34959
* 34446 5
* 34451 1
+ 34961 34962
+ 34963 2099
+ 34960 34964
= 34957 34965
all 34966
all 34967
all 34968
+ 34497 17
* 34970 5
+ 34971 2202
* 34497 1
+ 1957 34973
+ 34974 2102
+ 34972 34975
* 34970 1
+ 2205 34977
* 34497 5
+ 34979 1963
+ 34980 2099
+ 34978 34981
= 34976 34982
all 34983
all 34984
all 34985
all 34986
spec 2214 404 2542
spec 34987 421 34988
spec 34969 424 34989
spec 34947 407 34990
spec 34925 5 34991
spec 34907 1 34992
mp 34784 34890 34993
* 12862 1
+ 34175 34995
* 12864 1
+ 34187 34997
* 12865 1
+ 34190 34999
+ 34998 35000
+ 34194 34895
+ 35001 35002
+ 34996 35003
* 12867 1
+ 34215 35005
* 12859 1
+ 34224 35007
* 12860 1
+ 34227 35009
+ 35008 35010
+ 34231 34903
+ 35011 35012
+ 35006 35013
= 35004 35014
* 34274 5
* 34277 1
+ 35016 35017
* 1801 5
* 1784 1
+ 35019 35020
* 828 5
* 819 1
+ 35022 35023
+ 35021 35024
+ 35025 34112
+ 35018 35026
* 34277 5
* 34274 1
+ 35028 35029
* 1784 5
* 1801 1
+ 35031 35032
* 819 5
* 828 1
+ 35034 35035
+ 35033 35036
+ 35037 34144
+ 35030 35038
= 35027 35039
all 35040
+ 34377 17
* 35042 5
* 34383 1
+ 35043 35044
* 34380 5
* 34374 1
+ 35046 35047
* 34381 5
* 34376 1
+ 35049 35050
+ 35048 35051
+ 35052 34933
+ 35045 35053
* 34383 5
* 35042 1
+ 35055 35056
* 34374 5
* 34380 1
+ 35058 35059
* 34376 5
* 34381 1
+ 35061 35062
+ 35060 35063
+ 35064 34942
+ 35057 35065
= 35054 35066
all 35067
all 35068
+ 34459 17
* 35070 5
+ 34465 94
* 35072 1
+ 35071 35073
* 34462 5
* 34456 1
+ 35075 35076
* 34464 5
* 34458 1
+ 35078 35079
+ 35077 35080
+ 35081 2102
+ 35074 35082
* 35072 5
* 35070 1
+ 35084 35085
* 34456 5
* 34462 1
+ 35087 35088
* 34458 5
* 34464 1
+ 35090 35091
+ 35089 35092
+ 35093 2099
+ 35086 35094
= 35083 35095
all 35096
all 35097
all 35098
+ 34508 17
* 35100 5
+ 34511 391
+ 35102 94
* 35103 1
+ 35101 35104
* 34511 5
* 34506 1
+ 35106 35107
* 34507 1
+ 1957 35109
+ 35108 35110
+ 35111 2102
+ 35105 35112
* 35103 5
* 35100 1
+ 35114 35115
* 34506 5
* 34511 1
+ 35117 35118
* 34507 5
+ 35120 1963
+ 35119 35121
+ 35122 2099
+ 35116 35123
= 35113 35124
all 35125
all 35126
all 35127
all 35128
+ 34704 387
+ 35130 17
* 35131 5
+ 34709 391
+ 35133 94
* 35134 1
+ 35132 35135
* 34709 5
* 34704 1
+ 35137 35138
+ 35139 1959
+ 35140 2102
+ 35136 35141
* 35134 5
* 35131 1
+ 35143 35144
* 34704 5
* 34709 1
+ 35146 35147
+ 35148 1964
+ 35149 2099
+ 35145 35150
= 35142 35151
all 35152
all 35153
all 35154
all 35155
all 35156
+ 34747 387
+ 35158 17
* 35159 5
+ 35160 2219
* 34747 1
+ 1977 35162
+ 35163 1959
+ 35164 2102
+ 35161 35165
* 35159 1
+ 2224 35167
* 34747 5
+ 35169 1969
+ 35170 1964
+ 35171 2099
+ 35168 35172
= 35166 35173
all 35174
all 35175
all 35176
all 35177
all 35178
all 35179
spec 2237 411 2542
spec 35180 428 35181
spec 35157 414 35182
spec 35129 431 35183
spec 35099 424 35184
spec 35069 407 35185
spec 35041 94 35186
spec 35015 17 35187
mp 34781 34994 35188
mp 34543 34778 35189
= 34539 34538
+ 12995 1
+ 12869 34209
= 35192 35193
= 35193 35192
imp 35194 35195
+ 34326 1
+ 34283 5
= 35197 35198
= 35198 35197
imp 35199 35200
all 35201
+ 34401 1
= 35203 18
= 18 35203
imp 35204 35205
all 35206
all 35207
spec 2127 2391 2542
spec 35208 2376 35209
spec 35202 34165 35210
spec 35196 34139 35211
+ 12993 34995
+ 34236 34997
+ 34239 34999
+ 35214 35215
+ 35216 34896
+ 35213 35217
+ 12863 35005
+ 34199 35007
+ 34202 35009
+ 35220 35221
+ 35222 34904
+ 35219 35223
= 35218 35224
spec 35041 5 35186
spec 35225 1 35226
mp 35191 35212 35227
mp 34540 35190 35228
mp 34171 34537 35229
+ 34112 34119
+ 35231 34122
+ 34126 34131
+ 35233 34134
+ 35232 35234
+ 35235 2417
+ 34144 34148
+ 35237 34151
+ 34155 34160
+ 35239 34163
+ 35238 35240
+ 35241 2434
= 35236 35242
+ 34140 35241
+ 34166 35235
= 35244 35245
+ 34182 34189
+ 35247 34192
+ 34196 34201
+ 35249 34204
+ 35248 35250
+ 34244 35251
+ 34222 34226
+ 35253 34229
+ 34233 34238
+ 35255 34241
+ 35254 35256
+ 34210 35257
= 35252 35258
+ 35257 1
+ 35251 34255
= 35260 35261
imp 35262 34257
imp 35259 35263
+ 34287 34294
+ 35265 34297
+ 34301 34306
+ 35267 34309
+ 35266 35268
+ 34352 35269
+ 34330 34334
+ 35271 34337
+ 34341 34346
+ 35273 34349
+ 35272 35274
+ 34315 35275
= 35270 35276
+ 35275 1
+ 35269 5
= 35278 35279
imp 35280 34357
imp 35277 35281
all 35282
+ 34433 17
* 34374 391
* 34380 94
+ 35285 35286
* 34376 391
* 34381 94
+ 35288 35289
+ 35287 35290
+ 35291 34408
+ 34584 35292
+ 34405 34412
+ 35294 34415
+ 34419 34424
+ 35296 34427
+ 35295 35297
+ 35293 35298
= 35284 35299
+ 35298 1
= 35301 18
+ 35293 5
= 34436 35303
imp 35302 35304
imp 35300 35305
all 35306
all 35307
* 34462 387
* 34456 391
+ 35309 35310
* 34464 387
* 34458 391
+ 35312 35313
+ 35311 35314
+ 35315 34605
+ 34638 35316
+ 35317 17
* 34456 387
* 34462 391
+ 35319 35320
* 34458 387
* 34464 391
+ 35322 35323
+ 35321 35324
+ 35325 34625
+ 34618 35326
+ 35327 94
= 35318 35328
+ 35317 1
+ 35327 5
= 35330 35331
imp 634 35332
imp 35329 35333
all 35334
all 35335
all 35336
* 34511 390
* 34506 387
+ 35338 35339
* 34512 390
* 34507 387
+ 35341 35342
+ 35340 35343
* 34365 390
* 34370 387
+ 35345 35346
+ 35344 35347
+ 34679 35348
+ 35349 17
= 35350 632
+ 35349 1
= 35352 636
imp 634 35353
imp 35351 35354
all 35355
all 35356
all 35357
all 35358
spec 644 34140 2542
spec 35359 34166 35360
spec 35337 35235 35361
spec 35308 35241 35362
spec 35283 2434 35363
spec 35264 2417 35364
+ 34238 1
+ 35366 34185
+ 34235 35367
+ 35368 35251
+ 35255 1
+ 35254 35370
+ 34210 35371
= 35369 35372
+ 34346 1
+ 35374 34290
+ 34343 35375
+ 35267 5
+ 35266 35377
+ 35376 35378
+ 34306 5
+ 35380 34313
+ 34303 35381
+ 35273 1
+ 35272 35383
+ 35382 35384
= 35379 35385
all 35386
+ 25 34431
+ 34421 35388
+ 34571 34575
+ 35390 34578
+ 34582 35287
+ 35392 5
+ 35391 35393
+ 35389 35394
+ 35287 5
+ 35396 34408
+ 34584 35397
+ 34419 17
+ 35399 1
+ 35295 35400
+ 35398 35401
= 35395 35402
all 35403
all 35404
+ 25 34605
+ 34638 35406
+ 34602 34609
+ 35408 34612
+ 34616 94
+ 35410 5
+ 35409 35411
+ 35407 35412
+ 2252 34625
+ 34618 35414
+ 34622 34629
+ 35416 34632
+ 34636 17
+ 35418 1
+ 35417 35419
+ 35415 35420
= 35413 35421
all 35422
all 35423
all 35424
+ 34674 391
+ 34667 35426
+ 25 35347
+ 35427 35428
* 34501 390
* 34497 387
+ 35430 35431
* 34511 375
* 34506 386
+ 35433 35434
+ 35432 35435
* 34512 375
* 34507 386
+ 35437 35438
+ 35436 35439
* 34365 375
* 34370 386
+ 35441 35442
+ 35443 94
+ 35444 5
+ 35440 35445
+ 35429 35446
+ 35432 35347
+ 35435 35439
+ 35449 35443
+ 35448 35450
+ 2252 34666
+ 35451 35452
+ 34663 34670
+ 35454 34673
+ 35455 2257
+ 35453 35456
= 35447 35457
all 35458
all 35459
all 35460
all 35461
* 34695 386
* 34699 390
+ 35463 35464
* 34451 386
* 34446 390
+ 35466 35467
+ 35465 35468
* 34704 371
* 34709 375
+ 35470 35471
* 947 371
* 956 375
+ 35473 35474
+ 35472 35475
+ 35476 391
+ 35469 35477
* 34446 386
* 34451 390
+ 35479 35480
+ 25 35481
+ 35478 35482
* 34699 386
* 34695 390
+ 35484 35485
* 34709 371
* 34704 375
+ 35487 35488
+ 35486 35489
* 956 371
* 947 375
+ 35491 35492
+ 35490 35493
+ 35494 2246
+ 35483 35495
+ 35486 35481
+ 35489 35493
+ 35498 387
+ 35497 35499
+ 2252 35468
+ 35500 35501
+ 35465 35472
+ 35503 35475
+ 35504 2257
+ 35502 35505
= 35496 35506
all 35507
all 35508
all 35509
all 35510
all 35511
* 34738 375
* 34742 386
+ 35513 35514
* 34501 375
* 34497 386
+ 35516 35517
+ 35515 35518
* 34747 374
* 34752 371
+ 35520 35521
* 6506 374
* 6512 371
+ 35523 35524
+ 35522 35525
+ 35526 391
+ 35519 35527
* 34497 375
* 34501 386
+ 35529 35530
+ 25 35531
+ 35528 35532
* 34742 375
* 34738 386
+ 35534 35535
* 34752 374
* 34747 371
+ 35537 35538
+ 35536 35539
+ 35540 390
+ 35541 2246
+ 35533 35542
+ 35536 35531
+ 35539 390
+ 35545 387
+ 35544 35546
+ 2252 35518
+ 35547 35548
+ 35515 35522
+ 35550 35525
+ 35551 2257
+ 35549 35552
= 35543 35553
all 35554
all 35555
all 35556
all 35557
all 35558
all 35559
* 1074 684
+ 35561 34737
* 35562 371
* 1074 686
+ 6701 35564
* 35565 375
+ 35563 35566
* 34699 371
* 34695 375
+ 35568 35569
+ 35567 35570
* 1074 691
+ 35572 34746
* 35573 370
* 1074 689
+ 34741 35575
* 35576 374
+ 35574 35577
+ 35578 386
+ 35579 391
+ 35571 35580
* 34695 371
* 34699 375
+ 35582 35583
+ 25 35584
+ 35581 35585
* 35565 371
* 35562 375
+ 35587 35588
* 35576 370
* 35573 374
+ 35590 35591
+ 35589 35592
+ 35593 390
+ 35594 2246
+ 35586 35595
+ 35589 35584
+ 35592 390
+ 35598 387
+ 35597 35599
+ 2252 35570
+ 35600 35601
+ 35567 35578
+ 35603 386
+ 35604 2257
+ 35602 35605
= 35596 35606
all 35607
all 35608
all 35609
all 35610
all 35611
all 35612
all 35613
+ 1093 35561
* 35615 374
* 1080 684
+ 1346 35617
* 35618 371
+ 35616 35619
* 34742 374
* 34738 371
+ 35621 35622
+ 35620 35623
* 1080 686
+ 35625 35572
* 35626 689
* 1080 691
+ 35564 35628
* 35629 370
+ 35627 35630
+ 35631 386
+ 35632 391
+ 35624 35633
* 34738 374
* 34742 371
+ 35635 35636
+ 25 35637
+ 35634 35638
* 35618 374
* 35615 371
+ 35640 35641
+ 35642 375
+ 35643 390
+ 35644 2246
+ 35639 35645
+ 35642 35637
+ 35647 2250
+ 2252 35623
+ 35648 35649
+ 35620 35631
+ 35651 386
+ 35652 2257
+ 35650 35653
= 35646 35654
all 35655
all 35656
all 35657
all 35658
all 35659
all 35660
all 35661
all 35662
* 1094 370
* 1086 374
+ 35664 35665
* 35565 370
* 35562 374
+ 35667 35668
+ 35666 35669
+ 35670 2240
* 35562 370
* 35565 374
+ 35672 35673
+ 25 35674
+ 35671 35675
* 1086 370
* 1094 374
+ 35677 35678
+ 35679 375
+ 35680 390
+ 35681 2246
+ 35676 35682
+ 35679 35674
+ 35684 2250
+ 2252 35669
+ 35685 35686
+ 35666 371
+ 35688 386
+ 35689 2257
+ 35687 35690
= 35683 35691
all 35692
all 35693
all 35694
all 35695
all 35696
all 35697
all 35698
all 35699
all 35700
+ 1078 1092
* 35702 689
+ 1111 1107
* 35704 370
+ 35703 35705
+ 35706 374
+ 35707 2240
* 35615 689
* 35618 370
+ 35709 35710
+ 25 35711
+ 35708 35712
* 35704 689
* 35702 370
+ 35714 35715
+ 35716 375
+ 35717 390
+ 35718 2246
+ 35713 35719
+ 35716 35711
+ 35721 2250
+ 35722 2253
+ 35706 371
+ 35724 386
+ 35725 2257
+ 35723 35726
= 35720 35727
all 35728
all 35729
all 35730
all 35731
all 35732
all 35733
all 35734
all 35735
all 35736
all 35737
* 1079 691
* 1091 689
+ 35739 35740
+ 35741 374
+ 35742 2240
+ 35743 2242
* 1091 691
* 1079 689
+ 35745 35746
+ 35747 375
+ 35748 390
+ 35749 2246
+ 35744 35750
+ 35747 370
+ 35752 2250
+ 35753 2253
+ 35741 371
+ 35755 386
+ 35756 2257
+ 35754 35757
= 35751 35758
all 35759
all 35760
all 35761
all 35762
all 35763
all 35764
all 35765
all 35766
all 35767
all 35768
all 35769
+ 1491 1075
* 35771 686
+ 1244 1553
* 35773 691
+ 35772 35774
+ 35775 374
+ 35776 2240
+ 35777 2242
+ 35778 2247
+ 35775 371
+ 35780 386
+ 35781 2257
+ 2254 35782
= 35779 35783
all 35784
all 35785
all 35786
all 35787
all 35788
all 35789
all 35790
all 35791
all 35792
all 35793
all 35794
all 35795
spec 2273 34112 2542
spec 35796 34144 35797
spec 35770 34138 35798
spec 35738 34115 35799
spec 35701 34119 35800
spec 35663 34148 35801
spec 35614 34122 35802
spec 35560 34151 35803
spec 35512 34155 35804
spec 35462 34126 35805
spec 35425 34160 35806
spec 35405 34131 35807
spec 35387 34163 35808
spec 35373 34134 35809
mp 35246 35365 35810
+ 35231 34131
+ 34122 34115
+ 35812 35813
+ 34134 34126
+ 35815 34138
+ 35814 35816
+ 35817 2417
+ 35237 34160
+ 34151 34138
+ 35819 35820
+ 34163 34155
+ 35822 34115
+ 35821 35823
+ 35824 2434
= 35818 35825
+ 35235 35824
+ 35241 35817
= 35827 35828
+ 35247 34201
+ 34192 34185
+ 35830 35831
+ 34204 34196
+ 35833 34208
+ 35832 35834
+ 35257 35835
+ 35253 34238
+ 34229 34208
+ 35837 35838
+ 34241 34233
+ 35840 34185
+ 35839 35841
+ 35251 35842
= 35836 35843
+ 35842 1
+ 35835 34255
= 35845 35846
imp 35847 35262
imp 35844 35848
+ 35265 34306
+ 34297 34290
+ 35850 35851
+ 34309 34301
+ 35853 34313
+ 35852 35854
+ 35275 35855
+ 35271 34346
+ 34337 34313
+ 35857 35858
+ 34349 34341
+ 35860 34290
+ 35859 35861
+ 35269 35862
= 35856 35863
+ 35862 1
+ 35855 5
= 35865 35866
imp 35867 35280
imp 35864 35868
all 35869
+ 35298 17
+ 35392 35290
+ 35391 35872
+ 35294 34424
+ 34415 34408
+ 35874 35875
+ 34427 34419
+ 35877 34431
+ 35876 35878
+ 35873 35879
= 35871 35880
+ 35879 1
= 35882 18
+ 35873 5
= 35301 35884
imp 35883 35885
imp 35881 35886
all 35887
all 35888
+ 34636 35311
+ 35890 35314
+ 35417 35891
+ 35892 17
+ 34616 35321
+ 35894 35324
+ 35409 35895
+ 35896 94
= 35893 35897
+ 35892 1
+ 35896 5
= 35899 35900
imp 634 35901
imp 35898 35902
all 35903
all 35904
all 35905
+ 34677 35340
+ 35907 35343
+ 35455 35908
+ 35909 17
= 35910 632
+ 35909 1
= 35912 636
imp 634 35913
imp 35911 35914
all 35915
all 35916
all 35917
all 35918
spec 644 35235 2542
spec 35919 35241 35920
spec 35906 35817 35921
spec 35889 35824 35922
spec 35870 2434 35923
spec 35849 2417 35924
+ 35817 35241
+ 35824 35235
= 35926 35927
+ 35835 35257
= 35845 35929
+ 1 35842
= 35836 35931
imp 35930 35932
+ 5 35855
+ 1 35862
= 35934 35935
imp 35867 35936
all 35937
+ 1 35879
= 774 35939
imp 35883 35940
all 35941
all 35942
spec 780 35817 2542
spec 35943 35824 35944
spec 35938 35235 35945
spec 35933 35241 35946
+ 1 34233
+ 35948 34185
+ 35839 35949
+ 35950 35251
+ 35835 35371
= 35951 35952
+ 1 34341
+ 35954 34290
+ 35859 35955
+ 35956 35378
+ 5 34301
+ 35958 34313
+ 35852 35959
+ 35960 35384
= 35957 35961
all 35962
+ 35294 17
+ 35964 35875
+ 1 34419
+ 35966 34431
+ 35965 35967
+ 35968 35394
+ 35390 35287
+ 34578 34431
+ 35970 35971
+ 5 34582
+ 35973 34408
+ 35972 35974
+ 35975 35401
= 35969 35976
all 35977
all 35978
+ 35416 17
+ 34632 34625
+ 35980 35981
+ 1 34636
+ 35983 34605
+ 35982 35984
+ 35985 35412
+ 35408 94
+ 34612 34605
+ 35987 35988
+ 5 34616
+ 35990 34625
+ 35989 35991
+ 35992 35420
= 35986 35993
all 35994
all 35995
all 35996
+ 35454 17
+ 34673 34666
+ 35998 35999
+ 2279 35347
+ 36000 36001
+ 36002 35446
+ 35436 94
+ 35439 35347
+ 36004 36005
+ 5 35443
+ 36007 34666
+ 36006 36008
+ 36009 35456
= 36003 36010
all 36011
all 36012
all 36013
all 36014
+ 35503 17
+ 35475 35468
+ 36016 36017
+ 2279 35481
+ 36018 36019
+ 36020 35495
+ 35490 94
+ 35493 35481
+ 36022 36023
+ 2289 35468
+ 36024 36025
+ 36026 35505
= 36021 36027
all 36028
all 36029
all 36030
all 36031
all 36032
+ 35550 17
+ 35525 390
+ 36034 36035
+ 2279 35531
+ 36036 36037
* 6512 374
* 6506 371
+ 36039 36040
+ 35540 36041
+ 36042 2246
+ 36038 36043
+ 35540 94
+ 36041 35531
+ 36045 36046
+ 36047 2290
+ 36048 35552
= 36044 36049
all 36050
all 36051
all 36052
all 36053
all 36054
all 36055
+ 35603 17
* 6602 370
* 6609 374
+ 36058 36059
+ 36060 390
+ 36057 36061
+ 36062 2280
* 6609 370
* 6602 374
+ 36064 36065
+ 35593 36066
+ 36067 2246
+ 36063 36068
+ 35593 94
+ 36066 386
+ 36070 36071
+ 36072 2290
+ 35603 36060
+ 36074 2257
+ 36073 36075
= 36069 36076
all 36077
all 36078
all 36079
all 36080
all 36081
all 36082
all 36083
+ 35651 17
* 6696 689
* 6702 370
+ 36086 36087
+ 36088 390
+ 36085 36089
+ 36090 2280
* 35629 689
* 35626 370
+ 36092 36093
+ 35642 36094
+ 36095 375
+ 36096 2246
+ 36091 36097
+ 36095 94
+ 36099 2287
+ 36100 2290
+ 35651 36088
+ 36102 2257
+ 36101 36103
= 36098 36104
all 36105
all 36106
all 36107
all 36108
all 36109
all 36110
all 36111
all 36112
* 1083 684
+ 36114 35625
* 36115 691
* 1083 686
+ 35617 36117
* 36118 689
+ 36116 36119
+ 35666 36120
+ 36121 17
+ 36122 2277
+ 36123 2280
* 36118 691
* 36115 689
+ 36125 36126
+ 35679 36127
+ 36128 375
+ 36129 2246
+ 36124 36130
+ 36128 94
+ 36132 2287
+ 36133 2290
+ 36121 371
+ 36135 2257
+ 36134 36136
= 36131 36137
all 36138
all 36139
all 36140
all 36141
all 36142
all 36143
all 36144
all 36145
all 36146
+ 1099 36114
* 36148 686
* 1076 684
+ 1085 36150
* 36151 691
+ 36149 36152
+ 35706 36153
+ 36154 17
+ 36155 2277
+ 36156 2280
+ 35716 374
+ 36158 375
+ 36159 2246
+ 36157 36160
+ 36158 94
+ 36162 2287
+ 36163 2290
+ 36154 371
+ 36165 2257
+ 36164 36166
= 36161 36167
all 36168
all 36169
all 36170
all 36171
all 36172
all 36173
all 36174
all 36175
all 36176
all 36177
+ 35741 370
+ 36179 17
+ 36180 2277
+ 36181 2280
+ 35747 374
+ 36183 375
+ 36184 2246
+ 36182 36185
+ 36183 94
+ 36187 2287
+ 36188 2290
+ 36179 371
+ 36190 2257
+ 36189 36191
= 36186 36192
all 36193
all 36194
all 36195
all 36196
all 36197
all 36198
all 36199
all 36200
all 36201
all 36202
all 36203
+ 35775 370
+ 36205 17
+ 36206 2277
+ 36207 2280
+ 36208 2284
+ 36205 371
+ 36210 2257
+ 2291 36211
= 36209 36212
all 36213
all 36214
all 36215
all 36216
all 36217
all 36218
all 36219
all 36220
all 36221
all 36222
all 36223
all 36224
spec 2308 34112 2542
spec 36225 34144 36226
spec 36204 34119 36227
spec 36178 34148 36228
spec 36147 34122 36229
spec 36113 34151 36230
spec 36084 34138 36231
spec 36056 34115 36232
spec 36033 34155 36233
spec 36015 34126 36234
spec 35997 34160 36235
spec 35979 34131 36236
spec 35963 34163 36237
spec 35953 34134 36238
mp 35928 35947 36239
mp 35829 35925 36240
+ 2434 35824
+ 2417 35817
= 36242 36243
+ 34255 1
* 370 12883
* 689 12889
+ 36246 36247
* 371 12873
* 374 12877
+ 36249 36250
+ 36248 36251
+ 36252 12891
+ 36253 35842
= 36245 36254
+ 35842 36253
+ 1 34255
= 36256 36257
imp 36255 36258
* 691 468
* 689 482
+ 36260 36261
* 370 460
* 374 474
+ 36263 36264
+ 36262 36265
* 374 468
* 370 482
+ 36267 36268
+ 36266 36269
+ 36270 1
* 689 468
* 691 482
+ 36272 36273
* 374 460
* 370 474
+ 36275 36276
+ 36274 36277
* 370 468
* 374 482
+ 36279 36280
+ 36278 36281
+ 36282 5
= 36271 36283
+ 5 36282
+ 1 36270
= 36285 36286
imp 36284 36287
all 36288
+ 410 461
+ 413 464
+ 36290 36291
+ 36292 12875
* 686 36293
+ 406 1891
* 386 390
+ 36296 405
+ 36295 36297
+ 36298 12871
* 691 36299
+ 36294 36300
+ 12855 12875
* 689 36302
+ 12851 12871
* 370 36304
+ 36303 36305
+ 36301 36306
* 370 36293
* 689 36299
+ 36308 36309
+ 36307 36310
+ 36311 1
= 36312 18
+ 1 36311
= 774 36314
imp 36313 36315
all 36316
all 36317
spec 780 2434 2542
spec 36318 2417 36319
spec 36289 35817 36320
spec 36259 35824 36321
+ 2398 35823
+ 2383 35816
= 36323 36324
+ 2433 35821
+ 2416 35814
= 36326 36327
+ 34254 35832
+ 36252 35839
= 36329 36330
+ 13002 1
+ 12891 35841
= 36332 36333
+ 35832 1
+ 34255 36335
= 36336 36254
imp 36334 36337
imp 36331 36338
+ 36266 35852
+ 36278 35859
= 36340 36341
+ 36269 1
+ 36281 5
= 36343 36344
+ 35852 1
+ 36270 36346
+ 35859 5
+ 36282 36348
= 36347 36349
imp 36345 36350
imp 36342 36351
all 36352
+ 36307 35972
* 691 36293
* 686 36299
+ 36355 36356
* 370 36302
* 689 36304
+ 36358 36359
+ 36357 36360
+ 36361 35876
= 36354 36362
+ 36310 1
= 36364 18
+ 35972 1
+ 36311 36366
+ 36361 17
+ 35876 5
+ 36368 36369
= 36367 36370
imp 36365 36371
imp 36363 36372
all 36373
all 36374
* 684 416
* 686 433
+ 36376 36377
* 691 408
* 689 425
+ 36379 36380
+ 36378 36381
+ 35408 35321
+ 36383 35988
+ 36382 36384
* 686 416
* 684 433
+ 36386 36387
* 689 408
* 691 425
+ 36389 36390
+ 36388 36391
+ 35416 35311
+ 36393 35981
+ 36392 36394
= 36385 36395
+ 36382 94
+ 36384 1
+ 36397 36398
+ 36392 17
+ 36394 5
+ 36400 36401
= 36399 36402
imp 634 36403
imp 36396 36404
all 36405
all 36406
all 36407
* 1084 12867
* 684 12862
+ 36409 36410
* 686 12852
* 691 12856
+ 36412 36413
+ 36411 36414
+ 36415 391
* 684 12867
* 1084 12862
+ 36417 36418
* 691 12852
* 686 12856
+ 36420 36421
+ 36419 36422
+ 35454 35340
+ 36424 35999
+ 36423 36425
= 36416 36426
+ 36415 94
+ 36428 2082
+ 36423 17
+ 36425 5
+ 36430 36431
= 36429 36432
imp 634 36433
imp 36427 36434
all 36435
all 36436
all 36437
all 36438
* 1081 34274
* 1084 34277
+ 36440 36441
* 684 34265
* 686 34270
+ 36443 36444
+ 36442 36445
+ 36446 391
* 1084 34274
* 1081 34277
+ 36448 36449
* 686 34265
* 684 34270
+ 36451 36452
+ 36450 36453
+ 36454 387
= 36447 36455
+ 36446 94
+ 36457 2082
+ 36454 17
+ 36459 2085
= 36458 36460
imp 634 36461
imp 36456 36462
all 36463
all 36464
all 36465
all 36466
all 36467
* 1077 34378
* 1081 34383
+ 36469 36470
* 1084 34366
* 684 34371
+ 36472 36473
+ 36471 36474
+ 36475 391
= 36476 2079
+ 36475 94
+ 36478 2082
= 36479 2086
imp 634 36480
imp 36477 36481
all 36482
all 36483
all 36484
all 36485
all 36486
all 36487
spec 2096 2433 2542
spec 36488 2416 36489
spec 36468 35814 36490
spec 36439 35821 36491
spec 36408 2398 36492
spec 36375 2383 36493
spec 36353 35816 36494
spec 36339 35823 36495
+ 2432 35820
+ 2415 35813
= 36497 36498
+ 2429 35819
+ 2412 35812
= 36500 36501
+ 34250 35830
+ 36248 35837
= 36503 36504
+ 34253 1
+ 36251 35838
= 36506 36507
+ 35830 1
+ 34254 36509
= 36510 36330
imp 36508 36511
imp 36505 36512
+ 36262 35850
+ 36274 35857
= 36514 36515
+ 36265 1
+ 36277 5
= 36517 36518
+ 35850 1
+ 36266 36520
+ 35857 5
+ 36278 36522
= 36521 36523
imp 36519 36524
imp 36516 36525
all 36526
+ 36301 35970
+ 36357 35874
= 36528 36529
+ 36306 1
= 36531 18
+ 35970 1
+ 36307 36533
+ 36357 17
+ 35874 5
+ 36535 36536
= 36534 36537
imp 36532 36538
imp 36530 36539
all 36540
all 36541
+ 36378 36383
+ 36388 36393
= 36543 36544
+ 36378 94
+ 36383 1
+ 36546 36547
+ 36388 17
+ 36393 5
+ 36549 36550
= 36548 36551
imp 634 36552
imp 36545 36553
all 36554
all 36555
all 36556
+ 36411 391
+ 36419 36424
= 36558 36559
+ 36411 94
+ 36561 2082
+ 36419 17
+ 36424 5
+ 36563 36564
= 36562 36565
imp 634 36566
imp 36560 36567
all 36568
all 36569
all 36570
all 36571
+ 36442 391
+ 36450 387
= 36573 36574
+ 36442 94
+ 36576 2082
+ 36450 17
+ 36578 2085
= 36577 36579
imp 634 36580
imp 36575 36581
all 36582
all 36583
all 36584
all 36585
all 36586
+ 36471 391
= 36588 2079
+ 36471 94
+ 36590 2082
= 36591 2086
imp 634 36592
imp 36589 36593
all 36594
all 36595
all 36596
all 36597
all 36598
all 36599
spec 2096 2429 2542
spec 36600 2412 36601
spec 36587 35812 36602
spec 36572 35819 36603
spec 36557 2432 36604
spec 36542 2415 36605
spec 36527 35813 36606
spec 36513 35820 36607
* 370 1970
* 374 1979
+ 36609 36610
* 370 1973
* 374 1982
+ 36612 36613
+ 36611 36614
* 374 1964
* 370 1959
+ 36616 36617
+ 36615 36618
+ 36619 35819
* 374 1970
* 370 1979
+ 36621 36622
* 374 1973
* 370 1982
+ 36624 36625
+ 36623 36626
* 370 1964
* 374 1959
+ 36628 36629
+ 36627 36630
+ 36631 35812
= 36620 36632
+ 2429 36631
+ 2412 36619
= 36634 36635
* 370 12880
* 689 12885
+ 36637 36638
* 370 12881
* 689 12887
+ 36640 36641
+ 36639 36642
* 689 12876
* 370 12872
+ 36644 36645
+ 36643 36646
+ 34250 36647
* 689 12880
* 370 12885
+ 36649 36650
* 689 12881
* 370 12887
+ 36652 36653
+ 36651 36654
* 370 12876
* 689 12872
+ 36656 36657
+ 36655 36658
+ 36248 36659
= 36648 36660
+ 36659 1
+ 36647 35837
= 36662 36663
+ 34250 1
= 36665 36504
imp 36664 36666
imp 36661 36667
* 689 463
* 691 477
+ 36669 36670
* 689 466
* 691 480
+ 36672 36673
+ 36671 36674
* 691 473
* 689 459
+ 36676 36677
+ 36675 36678
+ 36262 36679
* 691 463
* 689 477
+ 36681 36682
* 691 466
* 689 480
+ 36684 36685
+ 36683 36686
* 689 473
* 691 459
+ 36688 36689
+ 36687 36690
+ 36274 36691
= 36680 36692
+ 36691 1
+ 36679 5
= 36694 36695
+ 36262 1
+ 36274 5
= 36697 36698
imp 36696 36699
imp 36693 36700
all 36701
+ 36301 17
* 686 36290
* 691 36295
+ 36704 36705
* 686 36291
* 691 36297
+ 36707 36708
+ 36706 36709
* 691 12871
* 686 12875
+ 36711 36712
+ 36710 36713
+ 36357 36714
= 36703 36715
+ 36714 1
= 36717 18
+ 36301 1
+ 36357 5
= 36719 36720
imp 36718 36721
imp 36716 36722
all 36723
all 36724
+ 36378 17
+ 36388 94
= 36726 36727
+ 36378 1
+ 36388 5
= 36729 36730
imp 634 36731
imp 36728 36732
all 36733
all 36734
all 36735
+ 36411 17
= 36737 632
+ 36411 1
= 36739 636
imp 634 36740
imp 36738 36741
all 36742
all 36743
all 36744
all 36745
spec 644 2429 2542
spec 36746 2412 36747
spec 36736 36619 36748
spec 36725 36631 36749
spec 36702 35812 36750
spec 36668 35819 36751
+ 12882 1
* 689 36753
+ 36754 34249
+ 36644 1909
+ 36643 36756
+ 36755 36757
* 370 36753
+ 36759 36247
+ 36656 700
+ 36655 36761
+ 36760 36762
= 36758 36763
+ 467 1
* 691 36765
+ 481 5
* 689 36767
+ 36766 36768
+ 36675 701
+ 36769 36770
* 689 36765
* 691 36767
+ 36772 36773
+ 36687 693
+ 36774 36775
= 36771 36776
all 36777
+ 36292 1
* 686 36779
+ 36295 17
+ 36781 5
* 691 36782
+ 36780 36783
* 691 36290
* 686 36295
+ 36785 36786
* 691 36291
+ 36788 687
+ 36787 36789
+ 714 692
+ 36790 36791
+ 36784 36792
* 691 36779
* 686 36782
+ 36794 36795
+ 36707 718
+ 36706 36797
+ 699 706
+ 36798 36799
+ 36796 36800
= 36793 36801
all 36802
all 36803
+ 411 94
+ 36805 1
* 684 36806
+ 428 17
+ 36808 5
* 686 36809
+ 36807 36810
* 686 411
* 684 428
+ 36812 36813
+ 36814 698
+ 36815 707
+ 36811 36816
* 686 36806
* 684 36809
+ 36818 36819
* 684 411
* 686 428
+ 36821 36822
+ 36823 688
+ 36824 716
+ 36820 36825
= 36817 36826
all 36827
all 36828
all 36829
+ 12864 94
+ 36831 1
* 1084 36832
* 684 2312
+ 36833 36834
* 684 12864
* 1084 391
+ 36836 36837
* 1084 17
+ 685 36839
+ 36838 36840
* 1084 5
+ 36842 715
+ 36841 36843
+ 36835 36844
* 684 36832
* 1084 2312
+ 36846 36847
* 1084 12864
+ 36849 1797
* 1084 94
+ 36851 697
+ 36850 36852
* 1084 1
+ 705 36854
+ 36853 36855
+ 36848 36856
= 36845 36857
all 36858
all 36859
all 36860
all 36861
* 1081 2310
+ 36863 36847
* 1084 387
* 1081 391
+ 36865 36866
* 1081 17
+ 36851 36868
+ 36867 36869
* 1081 5
+ 36871 36854
+ 36870 36872
+ 36864 36873
* 1084 2310
* 1081 2312
+ 36875 36876
* 1081 387
+ 36878 36837
* 1081 94
+ 36880 36839
+ 36879 36881
* 1081 1
+ 36842 36883
+ 36882 36884
+ 36877 36885
= 36874 36886
all 36887
all 36888
all 36889
all 36890
all 36891
* 1077 2310
+ 36893 2313
* 1077 391
+ 478 36895
* 1077 17
+ 457 36897
+ 36896 36898
* 1077 5
+ 36900 1969
+ 36899 36901
+ 36894 36902
* 1077 2312
+ 2318 36904
* 1077 387
+ 36906 465
* 1077 94
+ 36908 472
+ 36907 36909
* 1077 1
+ 1977 36911
+ 36910 36912
+ 36905 36913
= 36903 36914
all 36915
all 36916
all 36917
all 36918
all 36919
all 36920
spec 2331 370 2542
spec 36921 374 36922
spec 36892 1970 36923
spec 36862 1979 36924
spec 36830 1973 36925
spec 36804 1982 36926
spec 36778 1964 36927
spec 36764 1959 36928
mp 36636 36752 36929
+ 36618 34160
+ 36630 34131
= 36931 36932
+ 36615 35237
+ 36627 35231
= 36934 36935
+ 36655 35247
+ 36643 35253
= 36937 36938
+ 36658 1
+ 36646 34238
= 36940 36941
+ 35247 1
+ 36659 36943
= 36944 36663
imp 36942 36945
imp 36939 36946
+ 36687 35265
+ 36675 35271
= 36948 36949
+ 36690 1
+ 36678 5
= 36951 36952
+ 35265 1
+ 36691 36954
+ 35271 5
+ 36679 36956
= 36955 36957
imp 36953 36958
imp 36950 36959
all 36960
+ 36710 35390
* 686 36297
+ 36788 36963
+ 36787 36964
+ 36965 35294
= 36962 36966
+ 36713 1
= 36968 18
+ 35390 1
+ 36714 36970
+ 36965 17
+ 35294 5
+ 36972 36973
= 36971 36974
imp 36969 36975
imp 36967 36976
all 36977
all 36978
* 684 414
* 686 431
+ 36980 36981
+ 36823 36982
+ 36983 35408
* 686 414
* 684 431
+ 36985 36986
+ 36814 36987
+ 36988 35416
= 36984 36989
+ 36983 94
+ 35408 1
+ 36991 36992
+ 36988 17
+ 35416 5
+ 36994 36995
= 36993 36996
imp 634 36997
imp 36990 36998
all 36999
all 37000
all 37001
* 684 12859
+ 36849 37003
* 1084 12865
* 684 12860
+ 37005 37006
+ 37004 37007
+ 37008 391
* 1084 12859
+ 36836 37010
* 684 12865
* 1084 12860
+ 37012 37013
+ 37011 37014
+ 37015 35454
= 37009 37016
+ 37008 94
+ 37018 2082
+ 37015 17
+ 35454 5
+ 37020 37021
= 37019 37022
imp 634 37023
imp 37017 37024
all 37025
all 37026
all 37027
all 37028
* 1081 1784
* 1084 1801
+ 37030 37031
* 1081 819
* 1084 828
+ 37033 37034
+ 37032 37035
+ 37036 391
* 1084 1784
* 1081 1801
+ 37038 37039
* 1084 819
* 1081 828
+ 37041 37042
+ 37040 37043
+ 37044 387
= 37037 37045
+ 37036 94
+ 37047 2082
+ 37044 17
+ 37049 2085
= 37048 37050
imp 634 37051
imp 37046 37052
all 37053
all 37054
all 37055
all 37056
all 37057
* 1077 34374
* 1081 34380
+ 37059 37060
* 1077 34376
* 1081 34381
+ 37062 37063
+ 37061 37064
+ 37065 391
= 37066 2079
+ 37065 94
+ 37068 2082
= 37069 2086
imp 634 37070
imp 37067 37071
all 37072
all 37073
all 37074
all 37075
all 37076
all 37077
spec 2096 36615 2542
spec 37078 36627 37079
spec 37058 35231 37080
spec 37029 35237 37081
spec 37002 36618 37082
spec 36979 36630 37083
spec 36961 34131 37084
spec 36947 34160 37085
+ 36614 34148
+ 36626 34119
= 37087 37088
+ 36611 34144
+ 36623 34112
= 37090 37091
+ 36651 34182
+ 36639 34222
= 37093 37094
+ 36654 1
+ 36642 34226
= 37096 37097
+ 34182 1
+ 36655 37099
= 37100 36938
imp 37098 37101
imp 37095 37102
+ 36683 34287
+ 36671 34330
= 37104 37105
+ 36686 1
+ 36674 5
= 37107 37108
+ 34287 1
+ 36687 37110
+ 34330 5
+ 36675 37112
= 37111 37113
imp 37109 37114
imp 37106 37115
all 37116
+ 36706 34571
+ 36787 34405
= 37118 37119
+ 36709 1
= 37121 18
+ 34571 1
+ 36710 37123
+ 36787 17
+ 34405 5
+ 37125 37126
= 37124 37127
imp 37122 37128
imp 37120 37129
all 37130
all 37131
+ 36823 34602
+ 36814 34622
= 37133 37134
+ 36823 94
+ 34602 1
+ 37136 37137
+ 36814 17
+ 34622 5
+ 37139 37140
= 37138 37141
imp 634 37142
imp 37135 37143
all 37144
all 37145
all 37146
+ 37004 391
+ 37011 34663
= 37148 37149
+ 37004 94
+ 37151 2082
+ 37011 17
+ 34663 5
+ 37153 37154
= 37152 37155
imp 634 37156
imp 37150 37157
all 37158
all 37159
all 37160
all 37161
+ 37032 391
+ 37040 387
= 37163 37164
+ 37032 94
+ 37166 2082
+ 37040 17
+ 37168 2085
= 37167 37169
imp 634 37170
imp 37165 37171
all 37172
all 37173
all 37174
all 37175
all 37176
+ 37061 391
= 37178 2079
+ 37061 94
+ 37180 2082
= 37181 2086
imp 634 37182
imp 37179 37183
all 37184
all 37185
all 37186
all 37187
all 37188
all 37189
spec 2096 36611 2542
spec 37190 36623 37191
spec 37177 34112 37192
spec 37162 34144 37193
spec 37147 36614 37194
spec 37132 36626 37195
spec 37117 34119 37196
spec 37103 34148 37197
+ 34112 36623
+ 34144 36611
= 37199 37200
+ 34222 1
+ 34182 36651
= 37202 37203
+ 1 34222
= 37093 37205
imp 37204 37206
+ 34330 1
+ 34287 5
= 37208 37209
+ 5 34287
+ 1 34330
= 37211 37212
imp 37210 37213
all 37214
+ 34405 1
= 37216 18
+ 1 34405
= 774 37218
imp 37217 37219
all 37220
all 37221
spec 780 34112 2542
spec 37222 34144 37223
spec 37215 36611 37224
spec 37207 36623 37225
+ 462 1978
* 370 37227
+ 458 1895
* 689 37229
+ 37228 37230
+ 34902 37231
* 689 37227
* 370 37229
+ 37233 37234
+ 34894 37235
= 37232 37236
* 689 1896
* 691 1904
+ 37238 37239
+ 34921 37240
* 691 1896
* 689 1904
+ 37242 37243
+ 34913 37244
= 37241 37245
all 37246
+ 34364 718
* 37248 5
+ 34368 687
* 37250 1
+ 37249 37251
+ 1908 67
* 691 37253
+ 66 1915
* 686 37255
+ 37254 37256
+ 37252 37257
* 37250 5
* 37248 1
+ 37259 37260
* 686 37253
* 691 37255
+ 37262 37263
+ 37261 37264
= 37258 37265
all 37266
all 37267
* 688 5
* 698 1
+ 37269 37270
* 686 2102
* 684 2099
+ 37272 37273
+ 37271 37274
* 698 5
* 688 1
+ 37276 37277
* 684 2102
* 686 2099
+ 37279 37280
+ 37278 37281
= 37275 37282
all 37283
all 37284
all 37285
+ 36851 1972
* 37287 5
+ 1980 36839
* 37289 1
+ 37288 37290
* 1084 2099
+ 2336 37292
+ 37291 37293
* 37289 5
* 37287 1
+ 37295 37296
* 1084 2102
+ 37298 2344
+ 37297 37299
= 37294 37300
all 37301
all 37302
all 37303
all 37304
spec 2352 370 2542
spec 37305 374 37306
spec 37286 386 37307
spec 37268 390 37308
spec 37247 5 37309
spec 37237 1 37310
mp 37201 37226 37311
mp 37092 37198 37312
+ 34119 36626
+ 34148 36614
= 37314 37315
+ 34226 1
+ 34189 36654
= 37317 37318
+ 36654 34189
+ 1 34226
= 37320 37321
imp 37319 37322
+ 34334 1
+ 34294 5
= 37324 37325
+ 5 34294
+ 1 34334
= 37327 37328
imp 37326 37329
all 37330
+ 34412 1
= 37332 18
+ 1 34412
= 774 37334
imp 37333 37335
all 37336
all 37337
spec 780 34119 2542
spec 37338 34148 37339
spec 37331 36614 37340
spec 37323 36626 37341
+ 465 1958
* 370 37343
+ 12886 1969
* 689 37345
+ 37344 37346
+ 35008 37347
* 689 37343
* 370 37345
+ 37349 37350
+ 34998 37351
= 37348 37352
* 689 1970
* 691 1979
+ 37354 37355
+ 35033 37356
* 691 1970
* 689 1979
+ 37358 37359
+ 35021 37360
= 37357 37361
all 37362
+ 2764 718
* 37364 5
+ 34268 687
* 37366 1
+ 37365 37367
+ 1902 67
* 691 37369
+ 66 1895
* 686 37371
+ 37370 37372
+ 37368 37373
* 37366 5
* 37364 1
+ 37375 37376
* 686 37369
* 691 37371
+ 37378 37379
+ 37377 37380
= 37374 37381
all 37382
all 37383
spec 37286 387 37307
spec 37384 391 37385
spec 37363 94 37386
spec 37353 17 37387
mp 37316 37342 37388
mp 37089 37313 37389
mp 36936 37086 37390
= 36932 36931
+ 36646 1
+ 36658 34201
= 37393 37394
= 37394 37393
imp 37395 37396
+ 36678 1
+ 36690 5
= 37398 37399
= 37399 37398
imp 37400 37401
all 37402
* 686 12871
* 691 12875
+ 37404 37405
+ 37406 1
= 37407 18
= 18 37407
imp 37408 37409
all 37410
all 37411
spec 2127 36630 2542
spec 37412 36618 37413
spec 37403 34160 37414
spec 37397 34131 37415
+ 34160 36618
+ 34131 36630
= 37417 37418
+ 34201 1
+ 34238 36646
= 37420 37421
+ 1 34201
= 36941 37423
imp 37422 37424
+ 34306 1
+ 34346 5
= 37426 37427
+ 5 34346
+ 1 34306
= 37429 37430
imp 37428 37431
all 37432
+ 35287 1
= 37434 18
+ 1 35287
= 774 37436
imp 37435 37437
all 37438
all 37439
spec 780 34160 2542
spec 37440 34131 37441
spec 37433 36630 37442
spec 37425 36618 37443
+ 472 1958
* 370 37445
+ 1981 1969
* 689 37447
+ 37446 37448
+ 35220 37449
* 689 37445
* 370 37447
+ 37451 37452
+ 35214 37453
= 37450 37454
spec 37363 5 37386
spec 37455 1 37456
mp 37419 37444 37457
mp 37392 37416 37458
mp 36933 37391 37459
mp 36633 36930 37460
mp 36502 36608 37461
* 371 473
* 375 459
+ 37463 37464
* 375 1964
* 371 1959
+ 37466 37467
+ 37465 37468
+ 37469 35820
* 375 473
* 371 459
+ 37471 37472
* 371 1964
* 375 1959
+ 37474 37475
+ 37473 37476
+ 37477 35813
= 37470 37478
+ 2432 37477
+ 2415 37469
= 37480 37481
* 371 12871
* 374 12875
+ 37483 37484
* 374 12876
* 371 12872
+ 37486 37487
+ 37485 37488
+ 34253 37489
* 374 12871
* 371 12875
+ 37491 37492
* 371 12876
* 374 12872
+ 37494 37495
+ 37493 37496
+ 36251 37497
= 37490 37498
+ 37497 1
+ 37489 35838
= 37500 37501
imp 37502 36508
imp 37499 37503
* 374 424
* 370 407
+ 37505 37506
* 370 473
* 374 459
+ 37508 37509
+ 37507 37510
+ 36265 37511
* 370 424
* 374 407
+ 37513 37514
* 374 473
* 370 459
+ 37516 37517
+ 37515 37518
+ 36277 37519
= 37512 37520
+ 37519 1
+ 37511 5
= 37522 37523
imp 37524 36519
imp 37521 37525
all 37526
+ 36306 17
* 689 12855
* 370 12851
+ 37529 37530
* 370 12871
* 689 12875
+ 37532 37533
+ 37531 37534
+ 36360 37535
= 37528 37536
+ 37535 1
= 37538 18
+ 36360 5
= 36531 37540
imp 37539 37541
imp 37537 37542
all 37543
all 37544
+ 36381 17
+ 36391 94
= 37546 37547
+ 36381 1
+ 36391 5
= 37549 37550
imp 634 37551
imp 37548 37552
all 37553
all 37554
all 37555
+ 36414 17
= 37557 632
+ 36414 1
= 37559 636
imp 634 37560
imp 37558 37561
all 37562
all 37563
all 37564
all 37565
spec 644 2432 2542
spec 37566 2415 37567
spec 37556 37469 37568
spec 37545 37477 37569
spec 37527 35813 37570
spec 37504 35820 37571
+ 12871 1
* 374 37573
+ 37574 34252
+ 37486 1903
+ 37485 37576
+ 37575 37577
* 371 37573
+ 37579 36250
+ 37494 1915
+ 37493 37581
+ 37580 37582
= 37578 37583
+ 424 1
* 370 37585
+ 407 5
* 374 37587
+ 37586 37588
+ 37507 1916
+ 37589 37590
* 374 37585
* 370 37587
+ 37592 37593
+ 37515 1910
+ 37594 37595
= 37591 37596
all 37597
+ 12855 1
* 689 37599
* 370 18
+ 37600 37601
* 370 12855
+ 37603 709
+ 690 1909
+ 37604 37605
+ 37602 37606
* 370 37599
* 689 18
+ 37608 37609
+ 37529 1892
+ 1914 700
+ 37611 37612
+ 37610 37613
= 37607 37614
all 37615
all 37616
* 691 95
+ 37618 37609
+ 719 701
+ 37619 37620
* 689 95
* 691 18
+ 37622 37623
+ 710 693
+ 37624 37625
= 37621 37626
all 37627
all 37628
all 37629
* 686 95
+ 37631 2355
+ 1980 687
+ 714 1963
+ 37633 37634
+ 37632 37635
* 686 18
+ 2359 37637
+ 696 1972
+ 1957 706
+ 37639 37640
+ 37638 37641
= 37636 37642
all 37643
all 37644
all 37645
all 37646
spec 2369 371 2542
spec 37647 375 37648
spec 37630 473 37649
spec 37617 459 37650
spec 37598 1964 37651
spec 37584 1959 37652
mp 37482 37572 37653
+ 37468 34138
+ 37476 34115
= 37655 37656
+ 37465 34151
+ 37473 34122
= 37658 37659
+ 37493 34192
+ 37485 34229
= 37661 37662
+ 37496 1
+ 37488 34208
= 37664 37665
+ 34192 1
+ 37497 37667
= 37668 37501
imp 37666 37669
imp 37663 37670
+ 37515 34297
+ 37507 34337
= 37672 37673
+ 37518 1
+ 37510 5
= 37675 37676
+ 34297 1
+ 37519 37678
+ 34337 5
+ 37511 37680
= 37679 37681
imp 37677 37682
imp 37674 37683
all 37684
+ 37531 34578
* 689 12851
+ 37603 37687
+ 37688 34415
= 37686 37689
+ 37534 1
= 37691 18
+ 34578 1
+ 37535 37693
+ 37688 17
+ 34415 5
+ 37695 37696
= 37694 37697
imp 37692 37698
imp 37690 37699
all 37700
all 37701
* 691 404
* 689 421
+ 37703 37704
+ 37705 34612
* 689 404
* 691 421
+ 37707 37708
+ 37709 34632
= 37706 37710
+ 37705 94
+ 34612 1
+ 37712 37713
+ 37709 17
+ 34632 5
+ 37715 37716
= 37714 37717
imp 634 37718
imp 37711 37719
all 37720
all 37721
all 37722
* 686 12850
* 691 12854
+ 37724 37725
+ 37726 391
* 691 12850
* 686 12854
+ 37728 37729
+ 37730 34673
= 37727 37731
+ 37726 94
+ 37733 2082
+ 37730 17
+ 34673 5
+ 37735 37736
= 37734 37737
imp 634 37738
imp 37732 37739
all 37740
all 37741
all 37742
all 37743
* 684 34264
* 686 34269
+ 37745 37746
+ 37747 391
* 686 34264
* 684 34269
+ 37749 37750
+ 37751 387
= 37748 37752
+ 37747 94
+ 37754 2082
+ 37751 17
+ 37756 2085
= 37755 37757
imp 634 37758
imp 37753 37759
all 37760
all 37761
all 37762
all 37763
all 37764
* 1084 34365
* 684 34370
+ 37766 37767
+ 37768 391
= 37769 2079
+ 37768 94
+ 37771 2082
= 37772 2086
imp 634 37773
imp 37770 37774
all 37775
all 37776
all 37777
all 37778
all 37779
all 37780
spec 2096 37465 2542
spec 37781 37473 37782
spec 37765 34122 37783
spec 37744 34151 37784
spec 37723 37468 37785
spec 37702 37476 37786
spec 37685 34115 37787
spec 37671 34138 37788
+ 34122 37473
+ 34151 37465
= 37790 37791
+ 34229 1
+ 34192 37493
= 37793 37794
+ 1 34229
= 37661 37796
imp 37795 37797
+ 34337 1
+ 34297 5
= 37799 37800
+ 5 34297
+ 1 34337
= 37802 37803
imp 37801 37804
all 37805
+ 34415 1
= 37807 18
+ 1 34415
= 774 37809
imp 37808 37810
all 37811
all 37812
spec 780 34122 2542
spec 37813 34151 37814
spec 37806 37465 37815
spec 37798 37473 37816
+ 423 1978
* 371 37818
+ 479 1895
* 374 37820
+ 37819 37821
+ 35010 37822
* 374 37818
* 371 37820
+ 37824 37825
+ 35000 37826
= 37823 37827
* 374 1896
* 370 1904
+ 37829 37830
+ 35036 37831
* 370 1896
* 374 1904
+ 37833 37834
+ 35024 37835
= 37832 37836
all 37837
+ 34375 1892
* 37839 5
+ 809 709
* 37841 1
+ 37840 37842
* 370 37253
* 689 37255
+ 37844 37845
+ 37843 37846
* 37841 5
* 37839 1
+ 37848 37849
* 689 37253
* 370 37255
+ 37851 37852
+ 37850 37853
= 37847 37854
all 37855
all 37856
* 710 5
* 719 1
+ 37858 37859
* 689 2102
* 691 2099
+ 37861 37862
+ 37860 37863
* 719 5
* 710 1
+ 37865 37866
* 691 2102
* 689 2099
+ 37868 37869
+ 37867 37870
= 37864 37871
all 37872
all 37873
all 37874
* 37639 5
* 37633 1
+ 37876 37877
+ 2336 37280
+ 37878 37879
* 37633 5
* 37639 1
+ 37881 37882
+ 37272 2344
+ 37883 37884
= 37880 37885
all 37886
all 37887
all 37888
all 37889
spec 2352 371 2542
spec 37890 375 37891
spec 37875 386 37892
spec 37857 390 37893
spec 37838 94 37894
spec 37828 17 37895
mp 37792 37817 37896
mp 37660 37789 37897
= 37656 37655
+ 37488 1
+ 37496 34185
= 37900 37901
= 37901 37900
imp 37902 37903
+ 37510 1
+ 37518 5
= 37905 37906
= 37906 37905
imp 37907 37908
all 37909
* 689 12871
* 370 12875
+ 37911 37912
+ 37913 1
= 37914 18
= 18 37914
imp 37915 37916
all 37917
all 37918
spec 2127 37476 2542
spec 37919 37468 37920
spec 37910 34138 37921
spec 37904 34115 37922
+ 34138 37468
+ 34115 37476
= 37924 37925
+ 34185 1
+ 34208 37488
= 37927 37928
+ 1 34185
= 37665 37930
imp 37929 37931
+ 34290 1
+ 34313 5
= 37933 37934
+ 5 34313
+ 1 34290
= 37936 37937
imp 37935 37938
all 37939
+ 34431 1
= 37941 18
+ 1 34431
= 774 37943
imp 37942 37944
all 37945
all 37946
spec 780 34138 2542
spec 37947 34115 37948
spec 37940 37476 37949
spec 37932 37468 37950
* 371 37445
* 374 37447
+ 37952 37953
+ 34896 37954
* 374 37445
* 371 37447
+ 37956 37957
+ 34904 37958
= 37955 37959
all 37201
+ 12849 1892
* 37962 5
+ 827 709
* 37964 1
+ 37963 37965
* 370 37369
* 689 37371
+ 37967 37968
+ 37966 37969
* 37964 5
* 37962 1
+ 37971 37972
* 689 37369
* 370 37371
+ 37974 37975
+ 37973 37976
= 37970 37977
all 37978
all 37979
spec 37875 387 37892
spec 37980 391 37981
spec 37961 5 37982
spec 37960 1 37983
mp 37926 37951 37984
mp 37899 37923 37985
mp 37657 37898 37986
mp 37479 37654 37987
mp 36499 37462 37988
mp 36328 36496 37989
= 36324 36323
+ 12891 1
+ 13002 35834
= 37992 37993
= 37993 37992
imp 37994 37995
+ 36281 1
+ 36269 5
= 37997 37998
= 37998 37997
imp 37999 38000
all 38001
* 689 36293
* 370 36299
+ 38003 38004
+ 38005 1
= 38006 18
= 18 38006
imp 38007 38008
all 38009
all 38010
spec 2127 2383 2542
spec 38011 2398 38012
spec 38002 35823 38013
spec 37996 35816 38014
* 371 1970
* 375 1979
+ 38016 38017
* 371 1973
* 375 1982
+ 38019 38020
+ 38018 38021
+ 38022 37468
+ 38023 35816
* 375 1970
* 371 1979
+ 38025 38026
* 375 1973
* 371 1982
+ 38028 38029
+ 38027 38030
+ 38031 37476
+ 38032 35823
= 38024 38033
+ 2383 38032
+ 2398 38023
= 38035 38036
* 371 12880
* 374 12885
+ 38038 38039
* 371 12881
* 374 12887
+ 38041 38042
+ 38040 38043
+ 38044 37488
+ 12891 38045
* 374 12880
* 371 12885
+ 38047 38048
* 374 12881
* 371 12887
+ 38050 38051
+ 38049 38052
+ 38053 37496
+ 13002 38054
= 38046 38055
+ 38054 1
+ 38045 35834
= 38057 38058
imp 38059 37994
imp 38056 38060
* 374 463
* 370 477
+ 38062 38063
* 374 466
* 370 480
+ 38065 38066
+ 38064 38067
+ 38068 37510
+ 36281 38069
* 370 463
* 374 477
+ 38071 38072
* 370 466
* 374 480
+ 38074 38075
+ 38073 38076
+ 38077 37518
+ 36269 38078
= 38070 38079
+ 38078 1
+ 38069 5
= 38081 38082
imp 38083 37999
imp 38080 38084
all 38085
+ 38005 17
* 689 36290
* 370 36295
+ 38088 38089
* 689 36291
* 370 36297
+ 38091 38092
+ 38090 38093
+ 38094 37534
+ 36310 38095
= 38087 38096
+ 38095 1
= 38098 18
+ 36310 5
= 38006 38100
imp 38099 38101
imp 38097 38102
all 38103
all 38104
* 691 416
* 689 433
+ 38106 38107
+ 38108 17
* 689 416
* 691 433
+ 38110 38111
+ 38112 94
= 38109 38113
+ 38108 1
+ 38112 5
= 38115 38116
imp 634 38117
imp 38114 38118
all 38119
all 38120
all 38121
* 686 12867
* 691 12862
+ 38123 38124
+ 38125 17
= 38126 632
+ 38125 1
= 38128 636
imp 634 38129
imp 38127 38130
all 38131
all 38132
all 38133
all 38134
spec 644 2383 2542
spec 38135 2398 38136
spec 38122 38023 38137
spec 38105 38032 38138
spec 38086 35823 38139
spec 38061 35816 38140
* 374 36753
+ 38142 12890
+ 38044 37576
+ 38143 38144
* 371 36753
+ 38146 13001
+ 38053 37581
+ 38147 38148
= 38145 38149
* 370 36765
* 374 36767
+ 38151 38152
+ 38068 1916
+ 38153 38154
* 374 36765
* 370 36767
+ 38156 38157
+ 38077 1910
+ 38158 38159
= 38155 38160
all 38161
* 689 36779
* 370 36782
+ 38163 38164
* 370 36290
* 689 36295
+ 38166 38167
* 370 36291
+ 38169 709
+ 38168 38170
+ 38171 37605
+ 38165 38172
* 370 36779
* 689 36782
+ 38174 38175
+ 38091 1892
+ 38090 38177
+ 38178 37612
+ 38176 38179
= 38173 38180
all 38181
all 38182
* 691 36806
* 689 36809
+ 38184 38185
* 689 411
* 691 428
+ 38187 38188
+ 38189 719
+ 38190 701
+ 38186 38191
* 689 36806
* 691 36809
+ 38193 38194
* 691 411
* 689 428
+ 38196 38197
+ 38198 710
+ 38199 693
+ 38195 38200
= 38192 38201
all 38202
all 38203
all 38204
* 686 36832
* 691 2312
+ 38206 38207
* 691 12864
+ 38209 1780
+ 708 687
+ 38210 38211
+ 38212 36791
+ 38208 38213
* 691 36832
* 686 2312
+ 38215 38216
* 686 12864
+ 38218 1752
+ 696 718
+ 38219 38220
+ 38221 36799
+ 38217 38222
= 38214 38223
all 38224
all 38225
all 38226
all 38227
* 684 2310
+ 38229 38216
+ 1798 698
+ 38231 707
+ 38230 38232
* 686 2310
+ 38234 36834
+ 1781 688
+ 38236 716
+ 38235 38237
= 38233 38238
all 38239
all 38240
all 38241
all 38242
all 38243
+ 36875 2313
+ 478 36837
+ 457 36839
+ 38246 38247
+ 36842 1969
+ 38248 38249
+ 38245 38250
+ 2318 36847
+ 36865 465
+ 36851 472
+ 38253 38254
+ 1977 36854
+ 38255 38256
+ 38252 38257
= 38251 38258
all 38259
all 38260
all 38261
all 38262
all 38263
all 38264
spec 2331 371 2542
spec 38265 375 38266
spec 38244 1970 38267
spec 38228 1979 38268
spec 38205 1973 38269
spec 38183 1982 38270
spec 38162 1964 38271
spec 38150 1959 38272
mp 38037 38141 38273
+ 38022 35815
+ 38031 35822
= 38275 38276
+ 38053 35840
+ 38044 35833
= 38278 38279
+ 35840 1
+ 38054 38281
= 38282 38058
imp 37666 38283
imp 38280 38284
+ 38077 35860
+ 38068 35853
= 38286 38287
+ 35860 1
+ 38078 38289
+ 35853 5
+ 38069 38291
= 38290 38292
imp 37677 38293
imp 38288 38294
all 38295
+ 38094 35877
* 689 36297
+ 38169 38298
+ 38168 38299
+ 35290 34582
+ 38300 38301
= 38297 38302
+ 35877 1
+ 38095 38304
+ 38300 17
+ 38301 5
+ 38306 38307
= 38305 38308
imp 37692 38309
imp 38303 38310
all 38311
all 38312
* 691 414
* 689 431
+ 38314 38315
+ 38198 38316
+ 35314 34636
+ 38317 38318
* 689 414
* 691 431
+ 38320 38321
+ 38189 38322
+ 35324 34616
+ 38323 38324
= 38319 38325
+ 38317 94
+ 38318 1
+ 38327 38328
+ 38323 17
+ 38324 5
+ 38330 38331
= 38329 38332
imp 634 38333
imp 38326 38334
all 38335
all 38336
all 38337
* 691 12859
+ 38218 38339
* 686 12865
* 691 12860
+ 38341 38342
+ 38340 38343
+ 38344 391
* 686 12859
+ 38209 38346
* 691 12865
* 686 12860
+ 38348 38349
+ 38347 38350
* 34507 390
* 34512 387
+ 38352 38353
+ 38354 35443
+ 38351 38355
= 38345 38356
+ 38344 94
+ 38358 2082
+ 38351 17
+ 38355 5
+ 38360 38361
= 38359 38362
imp 634 38363
imp 38357 38364
all 38365
all 38366
all 38367
all 38368
* 684 1784
* 686 1801
+ 38370 38371
* 684 819
* 686 828
+ 38373 38374
+ 38372 38375
+ 38376 391
* 686 1784
* 684 1801
+ 38378 38379
* 686 819
* 684 828
+ 38381 38382
+ 38380 38383
+ 38384 387
= 38377 38385
+ 38376 94
+ 38387 2082
+ 38384 17
+ 38389 2085
= 38388 38390
imp 634 38391
imp 38386 38392
all 38393
all 38394
all 38395
all 38396
all 38397
* 1084 34374
* 684 34380
+ 38399 38400
* 1084 34376
* 684 34381
+ 38402 38403
+ 38401 38404
+ 38405 391
= 38406 2079
+ 38405 94
+ 38408 2082
= 38409 2086
imp 634 38410
imp 38407 38411
all 38412
all 38413
all 38414
all 38415
all 38416
all 38417
spec 2096 38022 2542
spec 38418 38031 38419
spec 38398 35822 38420
spec 38369 35815 38421
spec 38338 37468 38422
spec 38313 37476 38423
spec 38296 34115 38424
spec 38285 34138 38425
+ 38021 34126
+ 38030 34155
= 38427 38428
+ 38018 34134
+ 38027 34163
= 38430 38431
+ 38049 34241
+ 38040 34204
= 38433 38434
+ 38052 1
+ 38043 34196
= 38436 38437
+ 34241 1
+ 38053 38439
= 38440 38279
imp 38438 38441
imp 38435 38442
+ 38073 34349
+ 38064 34309
= 38444 38445
+ 38076 1
+ 38067 5
= 38447 38448
+ 34349 1
+ 38077 38450
+ 34309 5
+ 38068 38452
= 38451 38453
imp 38449 38454
imp 38446 38455
all 38456
+ 38090 34427
+ 38168 35290
= 38458 38459
+ 38093 1
= 38461 18
+ 34427 1
+ 38094 38463
+ 38168 17
+ 35290 5
+ 38465 38466
= 38464 38467
imp 38462 38468
imp 38460 38469
all 38470
all 38471
+ 38198 35314
+ 38189 35324
= 38473 38474
+ 38198 94
+ 35314 1
+ 38476 38477
+ 38189 17
+ 35324 5
+ 38479 38480
= 38478 38481
imp 634 38482
imp 38475 38483
all 38484
all 38485
all 38486
+ 38340 391
+ 38347 38354
= 38488 38489
+ 38340 94
+ 38491 2082
+ 38347 17
+ 38354 5
+ 38493 38494
= 38492 38495
imp 634 38496
imp 38490 38497
all 38498
all 38499
all 38500
all 38501
+ 38372 391
+ 38380 387
= 38503 38504
+ 38372 94
+ 38506 2082
+ 38380 17
+ 38508 2085
= 38507 38509
imp 634 38510
imp 38505 38511
all 38512
all 38513
all 38514
all 38515
all 38516
+ 38401 391
= 38518 2079
+ 38401 94
+ 38520 2082
= 38521 2086
imp 634 38522
imp 38519 38523
all 38524
all 38525
all 38526
all 38527
all 38528
all 38529
spec 2096 38018 2542
spec 38530 38027 38531
spec 38517 34163 38532
spec 38502 34134 38533
spec 38487 38021 38534
spec 38472 38030 38535
spec 38457 34155 38536
spec 38443 34126 38537
+ 34163 38027
+ 34134 38018
= 38539 38540
+ 34204 1
+ 34241 38049
= 38542 38543
+ 1 34204
= 38433 38545
imp 38544 38546
+ 34309 1
+ 34349 5
= 38548 38549
+ 5 34349
+ 1 34309
= 38551 38552
imp 38550 38553
all 38554
+ 35290 1
= 38556 18
+ 1 35290
= 774 38558
imp 38557 38559
all 38560
all 38561
spec 780 34163 2542
spec 38562 34134 38563
spec 38555 38018 38564
spec 38547 38027 38565
* 371 37227
* 374 37229
+ 38567 38568
+ 35221 38569
* 374 37227
* 371 37229
+ 38571 38572
+ 35215 38573
= 38570 38574
spec 37838 5 37894
spec 38575 1 38576
mp 38541 38566 38577
mp 38432 38538 38578
+ 34155 38030
+ 34126 38021
= 38580 38581
+ 34196 1
+ 34233 38052
= 38583 38584
+ 38052 34233
+ 1 34196
= 38586 38587
imp 38585 38588
+ 34301 1
+ 34341 5
= 38590 38591
+ 5 34341
+ 1 34301
= 38593 38594
imp 38592 38595
all 38596
+ 34582 1
= 38598 18
+ 1 34582
= 774 38600
imp 38599 38601
all 38602
all 38603
spec 780 34155 2542
spec 38604 34126 38605
spec 38597 38021 38606
spec 38589 38030 38607
* 371 37343
* 374 37345
+ 38609 38610
+ 35002 38611
* 374 37343
* 371 37345
+ 38613 38614
+ 35012 38615
= 38612 38616
spec 37961 94 37982
spec 38617 17 38618
mp 38582 38608 38619
mp 38429 38579 38620
mp 38277 38426 38621
mp 37657 38622 37986
mp 38034 38274 38623
mp 37991 38015 38624
mp 36325 37990 38625
mp 36244 36322 38626
mp 35826 36241 38627
mp 35243 35811 38628
mp 34168 35230 38629
mp 2436 34109 38630
intro 38631
gen 38632
gen 38633
gen 38634
gen 38635
gen 38636
gen 38637
gen 38638
gen 38639
gen 38640
gen 38641
gen 38642
gen 38643
mp 2451 12848 38644
intro 38645
* 390 636
* 387 2191
+ 38647 38648
+ 12887 12876
+ 38649 38650
= 38651 1
+ 18477 19117
+ 18476 38653
+ 19116 38654
+ 18474 38655
+ 19114 38656
+ 18572 38657
+ 18472 38658
* 387 636
* 390 2191
+ 38660 38661
+ 12881 12872
+ 38662 38663
= 1 38664
= 38664 1
+ 18854 19463
+ 18857 19466
= 38668 1
+ 18853 19463
+ 18472 38670
+ 18856 19466
+ 18474 38672
= 38673 18818
= 38672 1
+ 19114 38655
+ 18572 38676
+ 18474 38677
+ 18487 19124
+ 18486 38679
+ 19117 38680
+ 18476 38681
+ 18475 38682
+ 18484 38683
= 38684 1
+ 18474 38676
+ 18572 38686
+ 18484 38682
+ 18475 38688
= 38689 19428
+ 18484 19346
+ 18476 18733
= 38691 38692
+ 20202 8
+ 5 20320
= 38694 38695
all 38696
spec 34 18474 2542
spec 38697 19114 38698
spec 38693 38655 38699
refl 38687
law 38701
subst 38690 38686 38657 38700 38702
+ 18484 19428
+ 18475 18733
= 38704 38705
spec 38697 18572 38698
spec 38706 38676 38707
subst 38685 38687 38658 38703 38708
+ 18478 19463
+ 18474 38710
+ 18488 19466
+ 18484 38712
= 38713 18733
= 38712 1
+ 19116 38653
+ 19114 38716
+ 18572 38717
+ 18476 38718
+ 19117 38679
+ 18476 38720
+ 18475 38721
+ 18486 38722
= 38723 1
+ 18476 38717
+ 18572 38725
+ 18486 38721
+ 18475 38727
= 38728 19428
= 38727 1
+ 18476 38716
+ 19114 38731
+ 18486 38720
+ 18476 38733
= 38734 19346
+ 18486 19259
+ 19117 18639
= 38736 38737
spec 18911 19116 18912
spec 38738 38653 38739
refl 38732
law 38741
subst 38735 38731 38655 38740 38742
+ 18486 19346
+ 18476 18639
= 38744 38745
spec 18911 19114 18912
spec 38746 38716 38747
subst 38730 38732 38676 38743 38748
refl 38726
law 38750
subst 38729 38725 38676 38749 38751
+ 18486 19428
+ 18475 18639
= 38753 38754
spec 18911 18572 18912
spec 38755 38717 38756
subst 38724 38726 38677 38752 38757
+ 18477 19463
+ 18476 38759
+ 18487 19466
+ 18486 38761
= 38762 18639
= 38761 1
+ 18477 19462
+ 18572 38765
+ 18487 19465
+ 18475 38767
= 38768 19428
= 38767 1
+ 18477 19118
+ 19114 38771
+ 18487 19125
+ 18476 38773
= 38774 19346
+ 18487 19259
+ 19117 18935
= 38776 38777
spec 18951 19116 18952
spec 38778 19117 38779
refl 38772
law 38781
subst 38775 38771 38716 38780 38782
+ 18487 19346
+ 18476 18935
= 38784 38785
spec 18951 19114 18952
spec 38786 19118 38787
subst 38770 38772 38717 38783 38788
refl 38766
law 38790
subst 38769 38765 38717 38789 38791
+ 18487 19428
+ 18475 18935
= 38793 38794
spec 18951 18572 18952
spec 38795 19462 38796
subst 38764 38766 38718 38792 38797
refl 38760
law 38799
subst 38763 38759 38718 38798 38800
spec 18961 19463 18967
subst 38715 38760 38719 38801 38802
subst 38715 38719 38677 38758 38803
refl 38711
law 38805
subst 38714 38710 38677 38804 38806
+ 18856 1
+ 18484 18959
= 38808 38809
+ 20202 5
+ 38811 1
= 38812 38694
all 38813
spec 23 18474 2542
spec 38814 18478 38815
spec 38810 19463 38816
subst 38675 38711 38678 38807 38817
subst 38675 38678 38658 38709 38818
refl 38671
law 38820
subst 38674 38670 38658 38819 38821
+ 18857 1
+ 18474 38808
= 38823 38824
+ 18484 5
+ 38826 1
+ 18484 8
= 38827 38828
all 38829
spec 23 18472 2542
spec 38830 18853 38831
spec 38825 19463 38832
subst 38669 38671 38659 38822 38833
+ 18854 2362
+ 18857 38663
= 38836 38823
= 38663 1
+ 19118 1959
+ 19125 12872
= 38840 19566
refl 38839
law 38842
subst 38841 1959 19438 19631 38843
= 38663 19635
refl 2362
law 38846
subst 38845 1973 19118 19666 38847
subst 38838 38839 19494 38844 38848
subst 38838 19494 19463 19577 38849
refl 38835
law 38851
subst 38837 2362 19463 38850 38852
+ 1 38663
= 38664 38854
= 38662 1
+ 18472 18477
+ 18474 18476
+ 38857 38858
+ 18474 18487
+ 18484 18486
+ 38860 38861
= 38862 1
+ 18477 38858
+ 18472 38864
+ 18487 38861
+ 18474 38866
= 38867 18818
= 38866 1
+ 18474 19047
+ 18487 18486
+ 18484 38871
= 38872 18733
refl 38870
law 38874
subst 38873 19047 18478 19048 38875
+ 18487 18733
+ 18484 18935
= 38877 38878
spec 18951 18474 18952
spec 38879 18476 38880
subst 38869 38870 18853 38876 38881
refl 38865
law 38883
subst 38868 38864 18853 38882 38884
+ 38860 1
= 38886 18944
spec 38830 18477 38831
spec 38887 38858 38888
subst 38863 38865 18854 38885 38889
+ 38857 2360
+ 38860 38661
= 38892 38886
= 38661 1
* 387 774
* 390 2192
= 38896 1
+ 1962 1981
+ 472 457
= 38899 1
+ 18474 1981
+ 18484 457
= 38902 18733
refl 38901
law 38904
subst 38903 1981 18476 19052 38905
= 38899 19056
refl 38898
law 38908
subst 38907 1962 18474 19023 38909
subst 38900 38901 38858 38906 38910
* 390 25
+ 472 1969
= 38912 38913
* 386 8
+ 1968 1978
= 38915 38916
all 38917
spec 71 387 2542
spec 38918 5 38919
spec 38914 17 38920
subst 38897 38898 38858 38911 38921
= 38661 1969
= 95 775
spec 15 17 2542
spec 38924 5 38925
refl 2360
law 38927
subst 38923 18 774 38926 38928
subst 38894 38895 38858 38922 38929
refl 38891
law 38931
subst 38893 2360 38858 38930 38932
+ 1 38661
= 38662 38934
= 38660 1
* 391 775
* 387 785
= 38938 1
+ 1963 1980
+ 1962 12886
= 38941 1
+ 18472 1980
+ 18474 12886
= 38944 18818
refl 38943
law 38946
subst 38945 1980 18477 19058 38947
+ 1 12886
= 38941 38949
refl 38940
law 38951
subst 38950 1963 18472 19015 38952
subst 38942 38943 38857 38948 38953
* 387 8
+ 1962 1958
= 38955 38956
* 390 8
+ 1977 1969
= 38958 38959
all 38960
spec 71 391 2542
spec 38961 1 38962
spec 38957 94 38963
subst 38939 38940 38857 38954 38964
= 38660 1958
= 2082 2279
spec 15 94 2542
spec 38967 1 38968
refl 2359
law 38970
subst 38966 95 775 38969 38971
subst 38936 38937 38857 38965 38972
refl 2361
law 38974
subst 38935 2359 38857 38973 38975
subst 38856 38891 38859 38933 38976
subst 38856 38859 18854 38890 38977
refl 2363
law 38979
subst 38855 2361 18854 38978 38980
subst 38666 38835 38667 38853 38981
subst 38666 38667 38659 38834 38982
subst 38665 2363 38659 38983 38980
+ 19463 18854
+ 19466 18857
= 38986 1
+ 18472 38657
+ 18572 38988
+ 18475 18818
+ 18474 19428
= 38990 38991
+ 18485 8
+ 5 18696
= 38993 38994
all 38995
spec 34 18572 2542
spec 38996 18472 38997
spec 38992 38657 38998
+ 19462 18854
+ 18572 39000
+ 19465 18857
+ 18475 39002
= 39003 19428
= 39002 1
+ 18472 38656
+ 19114 39006
+ 18476 18818
+ 18474 19346
= 39008 39009
+ 18486 8
+ 5 18639
= 39011 39012
all 39013
spec 34 19114 2542
spec 39014 18472 39015
spec 39010 38656 39016
+ 19118 18854
+ 19114 39018
+ 19125 18857
+ 18476 39020
= 39021 19346
= 39020 1
+ 18474 38654
+ 18472 39024
+ 19116 39025
+ 18484 38680
+ 18474 39027
+ 19117 39028
= 39029 1
+ 19116 39024
+ 18472 39031
+ 19117 39027
+ 18474 39033
= 39034 18818
+ 19117 18733
+ 18484 19259
= 39036 39037
spec 19519 18474 19520
spec 39038 38654 39039
refl 39032
law 39041
subst 39035 39031 38656 39040 39042
+ 19117 18818
+ 18474 19259
= 39044 39045
spec 19519 18472 19520
spec 39046 39024 39047
subst 39030 39032 39006 39043 39048
+ 19117 18854
+ 19116 39050
+ 19124 18857
+ 19117 39052
= 39053 19259
= 39052 1
+ 19117 18853
+ 18472 39056
+ 19124 18856
+ 18474 39058
= 39059 18818
= 39058 1
+ 19117 18478
+ 18474 39062
+ 19124 18488
+ 18484 39064
= 39065 18733
= 39064 1
+ 19117 18477
+ 18476 39068
+ 19124 18487
+ 18486 39070
= 39071 18639
spec 19544 18477 19545
refl 39069
law 39074
subst 39072 39068 38653 39073 39075
+ 19124 18639
+ 18486 19516
= 39077 39078
spec 19558 18476 19559
spec 39079 18477 39080
subst 39067 39069 38654 39076 39081
refl 39063
law 39083
subst 39066 39062 38654 39082 39084
+ 19124 18733
+ 18484 19516
= 39086 39087
spec 19558 18474 19559
spec 39088 18478 39089
subst 39061 39063 39024 39085 39090
refl 39057
law 39092
subst 39060 39056 39024 39091 39093
+ 19124 18818
+ 18474 19516
= 39095 39096
spec 19558 18472 19559
spec 39097 18853 39098
subst 39055 39057 39025 39094 39099
refl 39051
law 39101
subst 39054 39050 39025 39100 39102
spec 19568 18854 19574
subst 39023 39051 39026 39103 39104
subst 39023 39026 39006 39049 39105
refl 39019
law 39107
subst 39022 39018 39006 39106 39108
+ 19465 1
+ 18476 19566
= 39110 39111
+ 18486 5
+ 39113 1
= 39114 39011
all 39115
spec 23 19114 2542
spec 39116 19118 39117
spec 39112 18854 39118
subst 39005 39019 39007 39109 39119
subst 39005 39007 38988 39017 39120
refl 39001
law 39122
subst 39004 39000 38988 39121 39123
+ 19466 1
+ 18475 39110
= 39125 39126
+ 18485 5
+ 39128 1
= 39129 38993
all 39130
spec 23 18572 2542
spec 39131 19462 39132
spec 39127 18854 39133
subst 38987 39001 38989 39124 39134
subst 38987 38989 38659 38999 39135
+ 19463 2357
+ 19466 38650
= 39138 39125
= 38650 1
+ 18478 1964
+ 18488 12876
= 39142 18959
refl 39141
law 39144
subst 39143 1964 18828 19028 39145
= 38650 19032
refl 2357
law 39148
subst 39147 1982 18478 19063 39149
subst 39140 39141 18885 39146 39150
subst 39140 18885 18854 18970 39151
refl 39137
law 39153
subst 39139 2357 18854 39152 39154
+ 1 38650
= 38651 39156
= 38649 1
+ 18572 19117
+ 19114 19116
+ 39159 39160
+ 18475 19124
+ 18476 19117
+ 39162 39163
= 39164 1
+ 19117 39160
+ 18572 39166
+ 19124 39163
+ 18475 39168
= 39169 19428
= 39168 1
+ 19114 19650
+ 19124 19117
+ 18476 39173
= 39174 19346
refl 39172
law 39176
subst 39175 19650 19118 19651 39177
+ 19124 19346
+ 18476 19516
= 39179 39180
spec 19558 19114 19559
spec 39181 19116 39182
subst 39171 39172 19462 39178 39183
refl 39167
law 39185
subst 39170 39166 19462 39184 39186
+ 39162 1
= 39188 19551
spec 39131 19117 39132
spec 39189 39160 39190
subst 39165 39167 19463 39187 39191
+ 39159 2355
+ 39162 38648
= 39194 39188
= 38648 1
* 391 774
* 387 2192
= 39198 1
+ 1957 1972
+ 1981 1971
= 39201 1
+ 19114 1972
+ 18476 1971
= 39204 19346
refl 39203
law 39206
subst 39205 1972 19116 19655 39207
= 39201 19659
refl 39200
law 39210
subst 39209 1957 19114 19626 39211
subst 39202 39203 39160 39208 39212
* 387 25
+ 1981 1958
= 39214 39215
spec 38961 5 38962
spec 39216 17 39217
subst 39199 39200 39160 39213 39218
= 38648 1958
refl 2355
law 39221
subst 39220 18 774 38926 39222
subst 39196 39197 39160 39219 39223
refl 39193
law 39225
subst 39195 2355 39160 39224 39226
+ 1 38648
= 38649 39228
= 38647 1
* 387 775
* 390 785
= 39232 1
+ 1958 1971
+ 1977 465
= 39235 1
+ 18572 1971
+ 18475 465
= 39238 19428
refl 39237
law 39240
subst 39239 1971 19117 19661 39241
+ 1 465
= 39235 39243
refl 39234
law 39245
subst 39244 1958 18572 19620 39246
subst 39236 39237 39159 39242 39247
spec 38918 1 38919
spec 38960 94 39249
subst 39233 39234 39159 39248 39250
= 38647 1969
refl 2354
law 39253
subst 39252 95 775 38969 39254
subst 39230 39231 39159 39251 39255
refl 2356
law 39257
subst 39229 2354 39159 39256 39258
subst 39158 39193 39161 39227 39259
subst 39158 39161 19463 39192 39260
refl 2358
law 39262
subst 39157 2356 19463 39261 39263
subst 38652 39137 38985 39155 39264
subst 38652 38985 38659 39136 39265
subst 38652 38659 2363 38984 39266
gen 39267
gen 39268
gen 39269
gen 39270
gen 39271
gen 39272
mp 2370 38646 39273
intro 39274
* 12881 17
* 12887 5
+ 39276 39277
+ 1972 2101
* 387 39279
+ 435 1957
* 390 39281
+ 39280 39282
+ 39278 39283
= 39284 1
* 1 19116
* 1 18476
* 1 18477
* 1 19117
* 5 19116
* 5 18476
* 5 18477
* 5 19117
+ 39292 39293
+ 39291 39294
+ 39290 39295
+ 39289 39296
+ 39288 39297
+ 39287 39298
+ 39286 39299
* 12887 17
* 12881 5
+ 39301 39302
* 390 39279
* 387 39281
+ 39304 39305
+ 39303 39306
= 1 39307
= 39307 1
+ 39291 39292
+ 39289 39310
+ 39286 39311
+ 39290 39293
+ 39288 39313
+ 39287 39314
+ 39312 39315
* 5 19124
* 17 18486
* 17 18487
+ 39318 39319
+ 39317 39320
+ 39293 39321
* 5 18486
* 5 18487
* 17 19117
* 17 19124
+ 39325 39326
+ 39324 39327
+ 39323 39328
+ 39322 39329
= 39330 1
+ 39311 39315
+ 39286 39332
+ 39321 39329
+ 39293 39334
+ 39293 1
= 39335 39336
= 39334 1
+ 39288 39296
+ 39287 39339
+ 39289 39340
+ 39319 39326
+ 39318 39342
+ 39325 39343
+ 39324 39344
+ 39323 39345
+ 39317 39346
= 39347 1
+ 39289 39339
+ 39287 39349
+ 39317 39345
+ 39323 39351
+ 39323 1
= 39352 39353
+ 39324 1
+ 39317 39355
+ 39317 1
+ 39324 39357
= 39356 39358
* 17 19553
+ 39360 8
+ 39360 1
+ 5 39362
= 39361 39363
all 39364
spec 34 39289 2542
spec 39365 39288 39366
spec 39359 39296 39367
refl 39350
law 39369
subst 39354 39349 39298 39368 39370
+ 39317 39353
+ 39323 39357
= 39372 39373
spec 39365 39287 39366
spec 39374 39339 39375
subst 39348 39350 39299 39371 39376
+ 39310 39315
+ 39289 39378
+ 39320 39329
+ 39317 39380
= 39381 39357
= 39380 1
+ 39290 39294
+ 39288 39384
+ 39287 39385
+ 39291 39386
+ 39325 39342
+ 39324 39388
+ 39323 39389
+ 39318 39390
= 39391 1
+ 39291 39385
+ 39287 39393
+ 39318 39389
+ 39323 39395
= 39396 39353
= 39395 1
+ 39291 39384
+ 39288 39399
+ 39318 39388
+ 39324 39401
= 39402 39355
+ 39325 1
+ 39318 39404
+ 39318 1
+ 39325 39406
= 39405 39407
* 94 18906
+ 39409 8
+ 39409 1
+ 5 39411
= 39410 39412
all 39413
spec 34 39291 2542
spec 39414 39290 39415
spec 39408 39294 39416
refl 39400
law 39418
subst 39403 39399 39296 39417 39419
+ 39318 39355
+ 39324 39406
= 39421 39422
spec 39414 39288 39415
spec 39423 39384 39424
subst 39398 39400 39339 39420 39425
refl 39394
law 39427
subst 39397 39393 39339 39426 39428
+ 39318 39353
+ 39323 39406
= 39430 39431
spec 39414 39287 39415
spec 39432 39385 39433
subst 39392 39394 39340 39429 39434
+ 39292 39315
+ 39291 39436
+ 39319 39329
+ 39318 39438
= 39439 39406
= 39438 1
+ 39292 39314
+ 39287 39442
+ 39319 39328
+ 39323 39444
= 39445 39353
= 39444 1
+ 39292 39313
+ 39288 39448
+ 39319 39327
+ 39324 39450
= 39451 39355
+ 39319 39404
+ 39319 1
+ 39325 39454
= 39453 39455
* 94 18946
+ 39457 8
+ 39457 1
+ 5 39459
= 39458 39460
all 39461
spec 34 39292 2542
spec 39462 39290 39463
spec 39456 39293 39464
refl 39449
law 39466
subst 39452 39448 39384 39465 39467
+ 39319 39355
+ 39324 39454
= 39469 39470
spec 39462 39288 39463
spec 39471 39313 39472
subst 39447 39449 39385 39468 39473
refl 39443
law 39475
subst 39446 39442 39385 39474 39476
+ 39319 39353
+ 39323 39454
= 39478 39479
spec 39462 39287 39463
spec 39480 39314 39481
subst 39441 39443 39386 39477 39482
refl 39437
law 39484
subst 39440 39436 39386 39483 39485
+ 39320 1
+ 39318 39454
= 39487 39488
+ 39409 5
+ 39490 1
= 39491 39410
all 39492
spec 23 39291 2542
spec 39493 39292 39494
spec 39489 39315 39495
subst 39383 39437 39387 39486 39496
subst 39383 39387 39340 39435 39497
refl 39379
law 39499
subst 39382 39378 39340 39498 39500
+ 39321 1
+ 39317 39487
= 39502 39503
+ 39360 5
+ 39505 1
= 39506 39361
all 39507
spec 23 39289 2542
spec 39508 39310 39509
spec 39504 39315 39510
subst 39338 39379 39341 39501 39511
subst 39338 39341 39299 39377 39512
refl 39333
law 39514
subst 39337 39332 39299 39513 39515
+ 39322 1
+ 39293 39502
= 39517 39518
+ 39326 5
+ 39520 1
+ 39326 8
= 39521 39522
all 39523
spec 23 39286 2542
spec 39524 39311 39525
spec 39519 39315 39526
subst 39331 39333 39300 39516 39527
+ 39312 2345
+ 39322 39306
= 39530 39517
= 39306 1
+ 39287 39293
+ 39288 39290
+ 39533 39534
+ 39323 39326
+ 39324 39325
+ 39536 39537
= 39538 1
+ 39293 39534
+ 39287 39540
+ 39326 39537
+ 39323 39542
= 39543 39353
= 39542 1
+ 39293 39290
+ 39288 39546
+ 39326 39325
+ 39324 39548
= 39549 39355
+ 39326 1
+ 1 39326
= 39551 39552
spec 15 39293 2542
spec 39553 39290 39554
refl 39547
law 39556
subst 39550 39546 39313 39555 39557
+ 39326 39355
+ 39324 39551
= 39559 39560
* 94 19553
+ 39562 8
+ 39562 1
+ 5 39564
= 39563 39565
all 39566
spec 34 39293 2542
spec 39567 39288 39568
spec 39561 39290 39569
subst 39545 39547 39314 39558 39570
refl 39541
law 39572
subst 39544 39540 39314 39571 39573
+ 39536 1
+ 39323 39551
= 39575 39576
* 17 18906
+ 39578 5
+ 39579 1
+ 39578 8
= 39580 39581
all 39582
spec 23 39287 2542
spec 39583 39293 39584
spec 39577 39534 39585
subst 39539 39541 39315 39574 39586
+ 39533 2344
+ 39536 39305
= 39589 39575
= 39305 1
* 5 17
+ 24683 39592
* 391 39593
* 17 94
+ 19114 39595
* 387 39596
= 39597 1
* 391 24683
* 391 39592
+ 39599 39600
* 387 19114
* 387 39595
+ 39602 39603
= 39604 1
+ 39288 39600
+ 39324 39603
= 39607 39355
= 39603 1
* 5 1972
* 17 1971
= 39611 67
refl 39610
law 39613
subst 39612 1972 19116 19655 39614
* 19114 17
spec 23799 17 23800
* 1957 17
* 1981 94
= 39619 24683
refl 39618
law 39621
subst 39620 1957 19114 19626 39622
= 1 39619
spec 23811 17 23812
subst 39624 39618 39600 39625 39622
subst 39609 39618 39616 39623 39626
subst 39609 39616 39610 39617 39627
subst 39609 39610 39290 39615 39628
refl 39606
law 39630
subst 39608 39600 39290 39629 39631
+ 1 39603
= 39604 39633
= 39602 1
* 1 1980
* 5 12886
= 39637 56
refl 39636
law 39639
subst 39638 1980 18477 19058 39640
* 18472 94
spec 23145 94 23146
* 1963 94
* 1962 391
= 39645 18472
refl 39644
law 39647
subst 39646 1963 18472 19015 39648
= 1 39645
spec 18565 94 23157
subst 39650 39644 39599 39651 39648
subst 39635 39644 39642 39649 39652
subst 39635 39642 39636 39643 39653
subst 39635 39636 39288 39641 39654
refl 39601
law 39656
subst 39634 39599 39288 39655 39657
subst 39605 39606 39534 39632 39658
+ 19114 1
* 387 39660
+ 39602 1958
= 39661 39662
spec 38961 24683 38962
spec 39663 39592 39664
subst 39598 39601 39534 39659 39665
= 39305 1958
= 39281 1
+ 39592 24683
+ 39595 1
+ 1 39595
= 39670 39671
spec 15 39592 2542
spec 39672 24683 39673
+ 39592 2098
+ 39595 1957
= 39676 39670
= 1963 18472
spec 63 94 2542
spec 39678 1 39679
refl 39675
law 39681
subst 39677 2098 24683 39680 39682
+ 1 1957
= 39281 39684
= 2098 24683
spec 63 17 2542
spec 39686 5 39687
refl 2099
law 39689
subst 39685 66 39592 39688 39690
subst 39668 39675 39669 39683 39691
subst 39668 39669 39593 39674 39692
refl 2344
law 39694
subst 39667 2099 39593 39693 39695
subst 39591 39594 39534 39666 39696
refl 39588
law 39698
subst 39590 2344 39534 39697 39699
+ 1 39305
= 39306 39701
= 39304 1
* 5 94
+ 23895 39704
* 387 39705
+ 39704 19116
* 390 39707
= 39708 1
* 387 23895
* 387 39704
+ 39710 39711
* 390 39704
* 390 19116
+ 39713 39714
= 39715 1
+ 39287 39711
+ 39323 39714
= 39718 39353
= 39714 1
* 5 1971
* 17 465
= 39722 67
refl 39721
law 39724
subst 39723 1971 19117 19661 39725
* 18474 94
spec 23690 94 23691
* 1962 94
* 472 391
= 39730 18472
refl 39729
law 39732
subst 39731 1962 18474 19023 39733
= 1 39730
spec 23702 94 23703
subst 39735 39729 39711 39736 39733
subst 39720 39729 39727 39734 39737
subst 39720 39727 39721 39728 39738
subst 39720 39721 39293 39726 39739
refl 39717
law 39741
subst 39719 39711 39293 39740 39742
+ 1 39714
= 39715 39744
= 39713 1
* 1 1981
* 5 457
= 39748 56
refl 39747
law 39750
subst 39749 1981 18476 19052 39751
* 18572 17
spec 23031 17 23032
* 1958 17
* 1977 94
= 39756 24683
refl 39755
law 39758
subst 39757 1958 18572 19620 39759
= 1 39756
spec 23043 17 23046
subst 39761 39755 39710 39762 39759
subst 39746 39755 39753 39760 39763
subst 39746 39753 39747 39754 39764
subst 39746 39747 39287 39752 39765
refl 39712
law 39767
subst 39745 39710 39287 39766 39768
subst 39716 39717 39533 39743 39769
+ 39704 1
* 390 39771
+ 39713 1969
= 39772 39773
spec 38918 23895 38919
spec 39774 39704 39775
subst 39709 39712 39533 39770 39776
= 39304 1969
= 39279 1
+ 39704 23895
+ 19116 1
+ 1 19116
= 39781 39782
spec 15 39704 2542
spec 39783 23895 39784
+ 39704 67
+ 19116 2101
= 39787 39781
spec 39686 1 39687
refl 39786
law 39790
subst 39788 67 23895 39789 39791
+ 1 2101
= 39279 39793
spec 39678 5 39679
refl 2102
law 39796
subst 39794 2101 39704 39795 39797
subst 39779 39786 39780 39792 39798
subst 39779 39780 39705 39785 39799
refl 2343
law 39801
subst 39778 2102 39705 39800 39802
subst 39703 39706 39533 39777 39803
refl 2345
law 39805
subst 39702 2343 39533 39804 39806
subst 39532 39588 39535 39700 39807
subst 39532 39535 39315 39587 39808
refl 39529
law 39810
subst 39531 2345 39315 39809 39811
+ 1 39306
= 39307 39813
= 39303 1
+ 39286 39289
+ 39310 39816
+ 39293 39317
+ 39320 39818
= 39819 1
+ 39289 39292
+ 39286 39821
+ 39291 39822
+ 39317 39319
+ 39293 39824
+ 39318 39825
= 39826 1
+ 39291 39821
+ 39286 39828
+ 39318 39824
+ 39293 39830
= 39831 39336
+ 39318 39357
+ 39317 39406
= 39833 39834
spec 39414 39289 39415
spec 39835 39292 39836
refl 39829
law 39838
subst 39832 39828 39311 39837 39839
+ 39318 39336
+ 39293 39406
= 39841 39842
spec 39414 39286 39415
spec 39843 39821 39844
subst 39827 39829 39312 39840 39845
+ 39292 39816
+ 39291 39847
+ 39319 39818
+ 39318 39849
= 39850 39406
= 39849 1
+ 39292 39289
+ 39286 39853
+ 39319 39317
+ 39293 39855
= 39856 39336
+ 1 39319
= 39454 39858
spec 15 39292 2542
spec 39859 39289 39860
refl 39854
law 39862
subst 39857 39853 39821 39861 39863
+ 39319 39336
+ 39293 39454
= 39865 39866
spec 39462 39286 39463
spec 39867 39289 39868
subst 39852 39854 39822 39864 39869
refl 39848
law 39871
subst 39851 39847 39822 39870 39872
spec 39489 39816 39495
subst 39820 39848 39823 39873 39874
subst 39820 39823 39312 39846 39875
+ 39310 2341
+ 39320 39302
= 39878 39487
= 39302 1
* 19118 1
* 19125 5
= 39882 1
* 19116 1
+ 39884 24644
* 19117 5
* 19124 5
+ 39886 39887
= 39888 1
+ 39286 24644
+ 39293 39887
= 39891 39336
= 39887 1
* 94 18572
* 391 18475
= 39895 1
* 24683 387
* 19114 1
* 5 1963
= 39898 39899
spec 82 94 18757
spec 39900 387 39901
* 2098 387
* 1957 390
= 39904 18619
refl 39903
law 39906
subst 39905 2098 24683 39680 39907
= 1 39904
spec 18566 1 18567
spec 18612 387 39910
subst 39909 39903 39894 39911 39907
subst 39896 39903 39897 39908 39912
subst 39896 39897 39289 39902 39913
* 391 1977
= 39915 1963
refl 24645
law 39917
subst 39916 1958 18572 19620 39918
spec 24951 1 24952
subst 39893 24645 39894 39919 39920
subst 39893 39894 39289 39914 39921
refl 39890
law 39923
subst 39892 24644 39289 39922 39924
+ 1 39887
= 39888 39926
= 39886 1
* 17 18472
* 94 18474
= 39930 1
* 23895 391
* 39704 1
* 5 2098
= 39933 39934
spec 82 17 18757
spec 39935 391 39936
* 67 391
* 2101 387
= 39939 18572
refl 39938
law 39941
subst 39940 67 23895 39789 39942
= 1 39939
spec 18613 1 18614
spec 18670 391 39945
subst 39944 39938 39929 39946 39942
subst 39931 39938 39932 39943 39947
subst 39931 39932 39286 39937 39948
* 17 1963
* 94 1962
= 39951 2098
refl 39950
law 39953
subst 39952 1963 18472 19015 39954
spec 24646 1 24647
subst 39928 39950 39929 39955 39956
subst 39928 39929 39286 39949 39957
refl 39885
law 39959
subst 39927 39884 39286 39958 39960
subst 39889 39890 39816 39925 39961
* 19125 1
+ 24644 24949
= 39963 39964
* 19569 1
+ 24949 56
= 39966 39967
all 39968
spec 77 19116 2542
spec 39969 19117 39970
spec 39965 1 39971
subst 39883 39885 39816 39962 39972
= 39302 61
refl 2341
law 39975
subst 39974 1973 19118 19666 39976
subst 39880 39881 39816 39973 39977
refl 39877
law 39979
subst 39879 2341 39816 39978 39980
+ 1 39302
= 39303 39982
= 39301 1
* 18478 5
* 18488 17
= 39986 1
* 18476 5
* 18477 5
+ 39988 39989
* 18486 17
* 18487 17
+ 39991 39992
= 39993 1
+ 39291 39989
+ 39318 39992
= 39996 39406
= 39992 1
* 94 19114
* 391 18476
= 40000 1
* 39704 391
= 39884 39950
spec 18671 94 18672
spec 40003 391 40004
* 2101 391
* 1972 387
= 40007 18572
refl 40006
law 40009
subst 40008 2101 39704 39795 40010
= 1 40007
* 1972 1
* 391 67
= 40013 40014
spec 18566 5 18567
spec 40015 391 40016
subst 40012 40006 39999 40017 40010
subst 40001 40006 40002 40011 40018
subst 40001 40002 39292 40005 40019
* 94 1957
* 391 1981
= 40022 1963
refl 40021
law 40024
subst 40023 1957 19114 19626 40025
spec 25000 5 25001
subst 39998 40021 39999 40026 40027
subst 39998 39999 39292 40020 40028
refl 39995
law 40030
subst 39997 39989 39292 40029 40031
+ 1 39992
= 39993 40033
= 39991 1
* 17 18474
* 94 18484
= 40037 1
* 39592 387
* 39595 1
* 17 2098
= 40040 40041
spec 18671 17 18672
spec 40042 387 40043
* 66 387
* 435 390
= 40046 18619
refl 40045
law 40048
subst 40047 66 39592 39688 40049
= 1 40046
* 435 1
* 94 67
= 40052 40053
spec 18613 5 18614
spec 40054 387 40055
subst 40051 40045 40036 40056 40049
subst 40038 40045 40039 40050 40057
subst 40038 40039 39291 40044 40058
* 17 1962
* 94 472
= 40061 2098
refl 40060
law 40063
subst 40062 1962 18474 19023 40064
spec 24597 5 24598
subst 40035 40060 40036 40065 40066
subst 40035 40036 39291 40059 40067
refl 39990
law 40069
subst 40034 39988 39291 40068 40070
subst 39994 39995 39310 40032 40071
* 18488 1
+ 24595 24998
= 40073 40074
* 18962 1
+ 24890 56
= 40076 40077
all 40078
spec 77 18476 2542
spec 40079 18477 40080
spec 40075 5 40081
subst 39987 39990 39310 40072 40082
= 39301 23895
refl 2340
law 40085
subst 40084 1982 18478 19063 40086
subst 39984 39985 39310 40083 40087
refl 2342
law 40089
subst 39983 2340 39310 40088 40090
subst 39815 39877 39817 39981 40091
subst 39815 39817 39312 39876 40092
refl 2346
law 40094
subst 39814 2342 39312 40093 40095
subst 39309 39529 39316 39812 40096
subst 39309 39316 39300 39528 40097
subst 39308 2346 39300 40098 40095
+ 39315 39312
+ 39329 39322
= 40101 1
+ 39286 39298
+ 39287 40103
+ 39323 39336
+ 39293 39353
= 40105 40106
+ 39578 1
+ 5 40108
= 39581 40109
all 40110
spec 34 39287 2542
spec 40111 39286 40112
spec 40107 39298 40113
+ 39314 39312
+ 39287 40115
+ 39328 39322
+ 39323 40117
= 40118 39353
= 40117 1
+ 39286 39297
+ 39288 40121
+ 39324 39336
+ 39293 39355
= 40123 40124
* 17 18946
+ 40126 8
+ 40126 1
+ 5 40128
= 40127 40129
all 40130
spec 34 39288 2542
spec 40131 39286 40132
spec 40125 39297 40133
+ 39313 39312
+ 39288 40135
+ 39327 39322
+ 39324 40137
= 40138 39355
= 40137 1
+ 39289 39295
+ 39286 40141
+ 39290 40142
+ 39317 39343
+ 39293 40144
+ 39325 40145
= 40146 1
+ 39290 40141
+ 39286 40148
+ 39325 40144
+ 39293 40150
= 40151 39336
+ 39325 39357
+ 39317 39404
= 40153 40154
* 94 19124
+ 40156 8
+ 40156 1
+ 5 40158
= 40157 40159
all 40160
spec 34 39290 2542
spec 40161 39289 40162
spec 40155 39295 40163
refl 40149
law 40165
subst 40152 40148 39297 40164 40166
+ 39325 39336
+ 39293 39404
= 40168 40169
spec 40161 39286 40162
spec 40170 40141 40171
subst 40147 40149 40121 40167 40172
+ 39293 39312
+ 39290 40174
+ 39326 39322
+ 39325 40176
= 40177 39404
= 40176 1
+ 39293 39311
+ 39286 40180
+ 39326 39321
+ 39293 40182
= 40183 39336
= 40182 1
+ 39293 39310
+ 39289 40186
+ 39326 39320
+ 39317 40188
= 40189 39357
= 40188 1
+ 39293 39292
+ 39291 40192
+ 39326 39319
+ 39318 40194
= 40195 39406
spec 39553 39292 39554
refl 40193
law 40198
subst 40196 40192 39294 40197 40199
+ 39326 39406
+ 39318 39551
= 40201 40202
spec 39567 39291 39568
spec 40203 39292 40204
subst 40191 40193 39295 40200 40205
refl 40187
law 40207
subst 40190 40186 39295 40206 40208
+ 39326 39357
+ 39317 39551
= 40210 40211
spec 39567 39289 39568
spec 40212 39310 40213
subst 40185 40187 40141 40209 40214
refl 40181
law 40216
subst 40184 40180 40141 40215 40217
+ 39326 39336
+ 39293 39551
= 40219 40220
spec 39567 39286 39568
spec 40221 39311 40222
subst 40179 40181 40142 40218 40223
refl 40175
law 40225
subst 40178 40174 40142 40224 40226
+ 39327 1
+ 39325 39551
= 40228 40229
+ 40156 5
+ 40231 1
= 40232 40157
all 40233
spec 23 39290 2542
spec 40234 39293 40235
spec 40230 39312 40236
subst 40140 40175 40143 40227 40237
subst 40140 40143 40121 40173 40238
refl 40136
law 40240
subst 40139 40135 40121 40239 40241
+ 39328 1
+ 39324 40228
= 40243 40244
+ 40126 5
+ 40246 1
= 40247 40127
all 40248
spec 23 39288 2542
spec 40249 39313 40250
spec 40245 39312 40251
subst 40120 40136 40122 40242 40252
subst 40120 40122 40103 40134 40253
refl 40116
law 40255
subst 40119 40115 40103 40254 40256
+ 39329 1
+ 39323 40243
= 40258 40259
spec 39583 39314 39584
spec 40260 39312 40261
subst 40102 40116 40104 40257 40262
subst 40102 40104 39300 40114 40263
+ 39315 2338
+ 39329 39283
= 40266 40258
= 39283 1
+ 39286 39292
+ 39289 39291
+ 40269 40270
+ 39293 39319
+ 39317 39318
+ 40272 40273
= 40274 1
+ 39292 40270
+ 39286 40276
+ 39319 40273
+ 39293 40278
= 40279 39336
= 40278 1
+ 39292 39291
+ 39289 40282
+ 39319 39318
+ 39317 40284
= 40285 39357
spec 39859 39291 39860
refl 40283
law 40288
subst 40286 40282 39310 40287 40289
+ 39319 39357
+ 39317 39454
= 40291 40292
spec 39462 39289 39463
spec 40293 39291 40294
subst 40281 40283 39311 40290 40295
refl 40277
law 40297
subst 40280 40276 39311 40296 40298
+ 40272 1
= 40300 39866
spec 39524 39292 39525
spec 40301 40270 40302
subst 40275 40277 39312 40299 40303
+ 40269 2337
+ 40272 39282
= 40306 40300
= 39282 1
* 387 39593
* 390 39596
= 40310 1
* 387 24683
* 387 39592
+ 40312 40313
* 390 19114
* 390 39595
+ 40315 40316
= 40317 1
+ 39289 40313
+ 39317 40316
= 40320 39357
= 40316 1
* 5 1981
* 17 457
= 40324 67
refl 40323
law 40326
subst 40325 1981 18476 19052 40327
* 18474 17
spec 23690 17 23691
* 1962 17
* 472 94
= 40332 24683
refl 40331
law 40334
subst 40333 1962 18474 19023 40335
= 1 40332
spec 23702 17 23703
subst 40337 40331 40313 40338 40335
subst 40322 40331 40329 40336 40339
subst 40322 40329 40323 40330 40340
subst 40322 40323 39291 40328 40341
refl 40319
law 40343
subst 40321 40313 39291 40342 40344
+ 1 40316
= 40317 40346
= 40315 1
* 1 1971
* 5 465
= 40350 56
refl 40349
law 40352
subst 40351 1971 19117 19661 40353
* 18572 94
spec 23031 94 23032
* 1958 94
* 1977 391
= 40358 18472
refl 40357
law 40360
subst 40359 1958 18572 19620 40361
= 1 40358
spec 23043 94 23046
subst 40363 40357 40312 40364 40361
subst 40348 40357 40355 40362 40365
subst 40348 40355 40349 40356 40366
subst 40348 40349 39289 40354 40367
refl 40314
law 40369
subst 40347 40312 39289 40368 40370
subst 40318 40319 40270 40345 40371
* 390 39660
+ 40315 1969
= 40373 40374
spec 38918 24683 38919
spec 40375 39592 40376
subst 40311 40314 40270 40372 40377
= 39282 1969
refl 2337
law 40380
subst 40379 2099 39593 39693 40381
subst 40308 40309 40270 40378 40382
refl 40305
law 40384
subst 40307 2337 40270 40383 40385
+ 1 39282
= 39283 40387
= 39280 1
* 391 39705
* 387 39707
= 40391 1
* 391 23895
* 391 39704
+ 40393 40394
* 387 19116
+ 39711 40396
= 40397 1
+ 39286 40394
+ 39293 40396
= 40400 39336
= 40396 1
* 5 1980
* 17 12886
= 40404 67
refl 40403
law 40406
subst 40405 1980 18477 19058 40407
* 19114 94
spec 23799 94 23800
* 1957 94
* 1981 391
= 40412 18472
refl 40411
law 40414
subst 40413 1957 19114 19626 40415
= 1 40412
spec 23811 94 23812
subst 40417 40411 40394 40418 40415
subst 40402 40411 40409 40416 40419
subst 40402 40409 40403 40410 40420
subst 40402 40403 39292 40408 40421
refl 40399
law 40423
subst 40401 40394 39292 40422 40424
+ 1 40396
= 40397 40426
= 39711 1
* 1 1972
= 39721 56
refl 40429
law 40431
subst 40430 1972 19116 19655 40432
* 18472 17
spec 23145 17 23146
* 1963 17
= 39729 24683
refl 40436
law 40438
subst 40437 1963 18472 19015 40439
= 1 39729
spec 18565 17 23157
subst 40441 40436 40393 40442 40439
subst 40428 40436 40434 40440 40443
subst 40428 40434 40429 40435 40444
subst 40428 40429 39286 40433 40445
refl 40395
law 40447
subst 40427 40393 39286 40446 40448
subst 40398 40399 40269 40425 40449
* 387 39771
+ 39711 1958
= 40451 40452
spec 38961 23895 38962
spec 40453 39704 40454
subst 40392 40395 40269 40450 40455
= 39280 1958
refl 2336
law 40458
subst 40457 2102 39705 39800 40459
subst 40389 40390 40269 40456 40460
refl 2338
law 40462
subst 40388 2336 40269 40461 40463
subst 40268 40305 40271 40386 40464
subst 40268 40271 39312 40304 40465
refl 40265
law 40467
subst 40267 2338 39312 40466 40468
+ 1 39283
= 39284 40470
= 39278 1
+ 39287 39288
+ 39313 40473
+ 39323 39324
+ 39327 40475
= 40476 1
+ 39288 39293
+ 39287 40478
+ 39290 40479
+ 39324 39326
+ 39323 40481
+ 39325 40482
= 40483 1
+ 39290 40478
+ 39287 40485
+ 39325 40481
+ 39323 40487
= 40488 39353
+ 39325 39355
+ 39324 39404
= 40490 40491
spec 40161 39288 40162
spec 40492 39293 40493
refl 40486
law 40495
subst 40489 40485 39314 40494 40496
+ 39325 39353
+ 39323 39404
= 40498 40499
spec 40161 39287 40162
spec 40500 40478 40501
subst 40484 40486 39315 40497 40502
+ 39293 40473
+ 39290 40504
+ 39326 40475
+ 39325 40506
= 40507 39404
= 40506 1
+ 39293 39288
+ 39287 40510
+ 39326 39324
+ 39323 40512
= 40513 39353
spec 39553 39288 39554
refl 40511
law 40516
subst 40514 40510 40478 40515 40517
+ 39326 39353
= 40519 39576
spec 39567 39287 39568
spec 40520 39288 40521
subst 40509 40511 40479 40518 40522
refl 40505
law 40524
subst 40508 40504 40479 40523 40525
spec 40230 40473 40236
subst 40477 40505 40480 40526 40527
subst 40477 40480 39315 40503 40528
+ 39313 2334
+ 39327 39277
= 40531 40228
= 39277 1
* 18478 1
* 18488 5
= 40535 1
* 18477 1
+ 23797 40537
* 18486 5
* 18487 5
+ 40539 40540
= 40541 1
+ 39287 40537
+ 39323 40540
= 40544 39353
= 40540 1
* 94 18472
* 391 18474
= 40548 1
* 24683 391
spec 39900 391 39901
* 2098 391
* 1957 387
= 40553 18572
refl 40552
law 40555
subst 40554 2098 24683 39680 40556
= 1 40553
spec 18612 391 39910
subst 40558 40552 40547 40559 40556
subst 40549 40552 40550 40557 40560
subst 40549 40550 39288 40551 40561
* 94 1963
* 391 1962
= 40564 1963
refl 40563
law 40566
subst 40565 1963 18472 19015 40567
spec 25000 1 25001
subst 40546 40563 40547 40568 40569
subst 40546 40547 39288 40562 40570
refl 40543
law 40572
subst 40545 40537 39288 40571 40573
+ 1 40540
= 40541 40575
= 40539 1
* 17 18572
* 94 18475
= 40579 1
* 23895 387
spec 39935 387 39936
* 67 387
* 2101 390
= 40584 18619
refl 40583
law 40586
subst 40585 67 23895 39789 40587
= 1 40584
spec 18670 387 39945
subst 40589 40583 40578 40590 40587
subst 40580 40583 40581 40588 40591
subst 40580 40581 39287 40582 40592
* 94 1977
= 40594 2098
refl 23798
law 40596
subst 40595 1958 18572 19620 40597
spec 24597 1 24598
subst 40577 23798 40578 40598 40599
subst 40577 40578 39287 40593 40600
refl 40538
law 40602
subst 40576 23797 39287 40601 40603
subst 40542 40543 40473 40574 40604
spec 40075 1 40081
subst 40536 40538 40473 40605 40606
= 39277 61
refl 2334
law 40609
subst 40608 1982 18478 19063 40610
subst 40533 40534 40473 40607 40611
refl 40530
law 40613
subst 40532 2334 40473 40612 40614
+ 1 39277
= 39278 40616
= 39276 1
* 19118 5
* 19125 17
= 40620 1
* 19116 5
+ 40622 39886
* 19117 17
* 19124 17
+ 40624 40625
= 40626 1
+ 39290 39886
+ 39325 40625
= 40629 39404
= 40625 1
* 391 18484
= 40632 1
* 39704 387
spec 40003 387 40004
* 1972 390
= 40636 18619
refl 39939
law 40638
subst 40637 2101 39704 39795 40639
= 1 40636
spec 40015 387 40016
subst 40641 39939 39930 40642 40639
subst 40633 39939 40634 40640 40643
subst 40633 40634 39293 40635 40644
* 391 472
= 40646 1963
refl 39951
law 40648
subst 40647 1962 18474 19023 40649
spec 24951 5 24952
subst 40631 39951 39930 40650 40651
subst 40631 39930 39293 40645 40652
refl 40628
law 40654
subst 40630 39886 39293 40653 40655
+ 1 40625
= 40626 40657
= 40624 1
* 17 19114
* 94 18476
= 40661 1
* 39592 391
spec 40042 391 40043
* 66 391
* 435 387
= 40666 18572
refl 40665
law 40668
subst 40667 66 39592 39688 40669
= 1 40666
spec 40054 391 40055
subst 40671 40665 40660 40672 40669
subst 40662 40665 40663 40670 40673
subst 40662 40663 39290 40664 40674
* 17 1957
* 94 1981
= 40677 2098
refl 40676
law 40679
subst 40678 1957 19114 19626 40680
spec 24646 5 24647
subst 40659 40676 40660 40681 40682
subst 40659 40660 39290 40675 40683
refl 40623
law 40685
subst 40658 40622 39290 40684 40686
subst 40627 40628 39313 40656 40687
spec 39965 5 39971
subst 40621 40623 39313 40688 40689
= 39276 23895
refl 2333
law 40692
subst 40691 1973 19118 19666 40693
subst 40618 40619 39313 40690 40694
refl 2335
law 40696
subst 40617 2333 39313 40695 40697
subst 40472 40530 40474 40615 40698
subst 40472 40474 39315 40529 40699
refl 2339
law 40701
subst 40471 2335 39315 40700 40702
subst 39285 40265 40100 40469 40703
subst 39285 40100 39300 40264 40704
subst 39285 39300 2346 40099 40705
gen 40706
gen 40707
gen 40708
gen 40709
gen 40710
gen 40711
mp 2353 39275 40712
intro 40713
+ 392 5
* 375 40715
+ 506 17
* 386 40717
+ 40716 40718
+ 36297 12875
+ 40720 12880
+ 40719 40721
= 40722 1
+ 18946 19553
+ 18906 40724
+ 19124 40725
+ 20202 40726
+ 18486 40727
+ 18485 40728
+ 18484 40729
+ 19115 40730
+ 18475 40731
+ 18473 40732
+ 18619 40733
* 386 40715
* 375 40717
+ 40735 40736
+ 36291 12871
+ 40738 12885
+ 40737 40739
= 1 40740
= 40740 1
+ 18906 18946
+ 18486 40743
+ 18485 40744
+ 19115 40745
+ 18619 40746
+ 19124 19553
+ 20202 40748
+ 18484 40749
+ 18475 40750
+ 18473 40751
+ 40747 40752
* 390 386
+ 12903 40754
+ 18906 40755
+ 866 40756
+ 857 40757
+ 19115 40758
+ 19553 12911
+ 12895 40760
+ 20202 40761
+ 18485 40762
+ 843 40763
+ 40759 40764
= 40765 1
+ 40746 40752
+ 18619 40767
+ 40758 40764
+ 19115 40769
= 40770 19393
= 40769 1
+ 18475 40730
+ 18473 40773
+ 19115 40774
+ 40754 12911
+ 12903 40776
+ 19553 40777
+ 12895 40778
+ 18906 40779
+ 866 40780
+ 20202 40781
+ 18485 40782
+ 843 40783
+ 857 40784
= 40785 1
+ 19115 40773
+ 18473 40787
+ 857 40783
+ 843 40789
= 40790 18781
+ 857 18696
+ 18485 19311
= 40792 40793
spec 19481 18475 19482
spec 40794 40730 40795
refl 40788
law 40797
subst 40791 40787 40732 40796 40798
+ 857 18781
+ 843 19311
= 40800 40801
spec 19481 18473 19482
spec 40802 40773 40803
subst 40786 40788 40733 40799 40804
+ 40745 40752
+ 19115 40806
+ 40757 40764
+ 857 40808
= 40809 19311
= 40808 1
+ 18484 40728
+ 18475 40812
+ 18473 40813
+ 18485 40814
+ 20202 40780
+ 18485 40816
+ 843 40817
+ 866 40818
= 40819 1
+ 18485 40813
+ 18473 40821
+ 866 40817
+ 843 40823
= 40824 18781
= 40823 1
+ 18485 40812
+ 18475 40827
+ 866 40816
+ 18485 40829
= 40830 18696
+ 866 20320
+ 20202 18869
= 40832 40833
spec 20104 18484 20105
spec 40834 40728 40835
refl 40828
law 40837
subst 40831 40827 40730 40836 40838
+ 866 18696
+ 18485 18869
= 40840 40841
spec 20104 18475 20105
spec 40842 40812 40843
subst 40826 40828 40773 40839 40844
refl 40822
law 40846
subst 40825 40821 40773 40845 40847
+ 866 18781
+ 843 18869
= 40849 40850
spec 20104 18473 20105
spec 40851 40813 40852
subst 40820 40822 40774 40848 40853
+ 40744 40752
+ 18485 40855
+ 40756 40764
+ 866 40857
= 40858 18869
= 40857 1
+ 18484 40727
+ 18475 40861
+ 18473 40862
+ 18486 40863
+ 20202 40779
+ 18485 40865
+ 843 40866
+ 18906 40867
= 40868 1
+ 18486 40862
+ 18473 40870
+ 18906 40866
+ 843 40872
= 40873 18781
= 40872 1
+ 18486 40861
+ 18475 40876
+ 18906 40865
+ 18485 40878
= 40879 18696
+ 18906 20320
+ 20202 18908
= 40881 40882
spec 20142 18484 20143
spec 40883 40727 40884
refl 40877
law 40886
subst 40880 40876 40812 40885 40887
+ 18906 18696
+ 18485 18908
= 40889 40890
spec 20142 18475 20143
spec 40891 40861 40892
subst 40875 40877 40813 40888 40893
refl 40871
law 40895
subst 40874 40870 40813 40894 40896
+ 18906 18781
+ 843 18908
= 40898 40899
spec 20142 18473 20143
spec 40900 40862 40901
subst 40869 40871 40814 40897 40902
+ 40743 40752
+ 18486 40904
+ 40755 40764
+ 18906 40906
= 40907 18908
= 40906 1
+ 19124 40724
+ 20202 40910
+ 18484 40911
+ 18475 40912
+ 18473 40913
+ 18906 40914
+ 19553 40776
+ 12895 40916
+ 20202 40917
+ 18485 40918
+ 843 40919
+ 12903 40920
= 40921 1
+ 18906 40913
+ 18473 40923
+ 12903 40919
+ 843 40925
= 40926 18781
= 40925 1
+ 18906 40912
+ 18475 40929
+ 12903 40918
+ 18485 40931
= 40932 18696
= 40931 1
+ 18906 40911
+ 18484 40935
+ 12903 40917
+ 20202 40937
= 40938 20320
= 40937 1
+ 18906 40910
+ 20202 40941
+ 12903 40916
+ 12895 40943
= 40944 20442
+ 12903 19555
+ 19553 20139
= 40946 40947
+ 12913 8
+ 5 23938
= 40949 40950
all 40951
spec 34 18906 2542
spec 40952 19124 40953
spec 40948 40724 40954
refl 40942
law 40956
subst 40945 40941 40726 40955 40957
+ 12903 20442
+ 12895 20139
= 40959 40960
spec 40952 20202 40953
spec 40961 40910 40962
subst 40940 40942 40727 40958 40963
refl 40936
law 40965
subst 40939 40935 40727 40964 40966
+ 12903 20320
+ 20202 20139
= 40968 40969
spec 40952 18484 40953
spec 40970 40911 40971
subst 40934 40936 40861 40967 40972
refl 40930
law 40974
subst 40933 40929 40861 40973 40975
+ 12903 18696
+ 18485 20139
= 40977 40978
spec 40952 18475 40953
spec 40979 40912 40980
subst 40928 40930 40862 40976 40981
refl 40924
law 40983
subst 40927 40923 40862 40982 40984
+ 12903 18781
+ 843 20139
= 40986 40987
spec 40952 18473 40953
spec 40988 40913 40989
subst 40922 40924 40863 40985 40990
+ 18946 40752
+ 18906 40992
+ 40754 40764
+ 12903 40994
= 40995 20139
= 40994 1
+ 18946 40751
+ 18473 40998
+ 40754 40763
+ 843 41000
= 41001 18781
= 41000 1
+ 18946 40750
+ 18475 41004
+ 40754 40762
+ 18485 41006
= 41007 18696
= 41006 1
+ 18946 40749
+ 18484 41010
+ 40754 40761
+ 20202 41012
= 41013 20320
= 41012 1
+ 18946 40748
+ 20202 41016
+ 40754 40760
+ 12895 41018
= 41019 20442
+ 40754 19555
+ 40754 1
+ 19553 41022
= 41021 41023
+ 12915 8
+ 12915 1
+ 5 41026
= 41025 41027
all 41028
spec 34 18946 2542
spec 41029 19124 41030
spec 41024 19553 41031
refl 41017
law 41033
subst 41020 41016 40910 41032 41034
+ 40754 20442
+ 12895 41022
= 41036 41037
spec 41029 20202 41030
spec 41038 40748 41039
subst 41015 41017 40911 41035 41040
refl 41011
law 41042
subst 41014 41010 40911 41041 41043
+ 40754 20320
+ 20202 41022
= 41045 41046
spec 41029 18484 41030
spec 41047 40749 41048
subst 41009 41011 40912 41044 41049
refl 41005
law 41051
subst 41008 41004 40912 41050 41052
+ 40754 18696
+ 18485 41022
= 41054 41055
spec 41029 18475 41030
spec 41056 40750 41057
subst 41003 41005 40913 41053 41058
refl 40999
law 41060
subst 41002 40998 40913 41059 41061
+ 40754 18781
+ 843 41022
= 41063 41064
spec 41029 18473 41030
spec 41065 40751 41066
subst 40997 40999 40914 41062 41067
refl 40993
law 41069
subst 40996 40992 40914 41068 41070
+ 40755 1
+ 12903 41022
= 41072 41073
+ 12913 5
+ 41075 1
= 41076 40949
all 41077
spec 23 18906 2542
spec 41078 18946 41079
spec 41074 40752 41080
subst 40909 40993 40915 41071 41081
subst 40909 40915 40863 40991 41082
refl 40905
law 41084
subst 40908 40904 40863 41083 41085
+ 40756 1
+ 18906 41072
= 41087 41088
+ 12903 5
+ 41090 1
= 41091 20138
all 41092
spec 23 18486 2542
spec 41093 40743 41094
spec 41089 40752 41095
subst 40860 40905 40864 41086 41096
subst 40860 40864 40814 40903 41097
refl 40856
law 41099
subst 40859 40855 40814 41098 41100
+ 40757 1
+ 866 41087
= 41102 41103
spec 20156 40744 20157
spec 41104 40752 41105
subst 40811 40856 40815 41101 41106
subst 40811 40815 40774 40854 41107
refl 40807
law 41109
subst 40810 40806 40774 41108 41110
+ 40758 1
+ 857 41102
= 41112 41113
spec 19587 40745 19588
spec 41114 40752 41115
subst 40772 40807 40775 41111 41116
subst 40772 40775 40733 40805 41117
refl 40768
law 41119
subst 40771 40767 40733 41118 41120
+ 40759 1
+ 19115 41112
= 41122 41123
spec 19602 40746 19603
spec 41124 40752 41125
subst 40766 40768 40734 41121 41126
+ 40747 2322
+ 40759 40739
= 41129 41122
= 40739 1
+ 40750 19035
+ 40762 19037
= 41133 1
+ 18475 40749
+ 18473 41135
+ 18484 41136
+ 18485 40761
+ 843 41138
+ 20202 41139
= 41140 1
+ 18484 41135
+ 18473 41142
+ 20202 41138
+ 843 41144
= 41145 18781
+ 20202 18696
+ 18485 20320
= 41147 41148
spec 20445 18475 20446
spec 41149 40749 41150
refl 41143
law 41152
subst 41146 41142 40751 41151 41153
+ 20202 18781
+ 843 20320
= 41155 41156
spec 20445 18473 20446
spec 41157 41135 41158
subst 41141 41143 40752 41154 41159
+ 40749 19035
+ 18484 41161
+ 40761 19037
+ 20202 41163
= 41164 20320
= 41163 1
+ 18475 40748
+ 18473 41167
+ 20202 41168
+ 18485 40760
+ 843 41170
+ 12895 41171
= 41172 1
+ 20202 41167
+ 18473 41174
+ 12895 41170
+ 843 41176
= 41177 18781
+ 12895 18696
+ 18485 20442
= 41179 41180
spec 20483 18475 20484
spec 41181 40748 41182
refl 41175
law 41184
subst 41178 41174 41135 41183 41185
+ 12895 18781
+ 843 20442
= 41187 41188
spec 20483 18473 20484
spec 41189 41167 41190
subst 41173 41175 41136 41186 41191
+ 40748 19035
+ 20202 41193
+ 40760 19037
+ 12895 41195
= 41196 20442
= 41195 1
+ 18475 19553
+ 18473 41199
+ 19124 41200
+ 18485 12911
+ 843 41202
+ 19553 41203
= 41204 1
+ 19124 41199
+ 18473 41206
+ 19553 41202
+ 843 41208
= 41209 18781
+ 19553 18696
+ 18485 19555
= 41211 41212
+ 12911 8
+ 12911 1
+ 5 41215
= 41214 41216
all 41217
spec 34 19124 2542
spec 41218 18475 41219
spec 41213 19553 41220
refl 41207
law 41222
subst 41210 41206 41167 41221 41223
+ 19553 18781
+ 843 19555
= 41225 41226
spec 41218 18473 41219
spec 41227 41199 41228
subst 41205 41207 41168 41224 41229
+ 19553 19035
+ 19124 41231
+ 12911 19037
+ 19553 41233
= 41234 19555
= 41233 1
+ 19553 18475
+ 18473 41237
+ 12911 18485
+ 843 41239
= 41240 18781
+ 1 12911
= 41215 41242
spec 15 19553 2542
spec 41243 18475 41244
refl 41238
law 41246
subst 41241 41237 41199 41245 41247
+ 12911 18781
+ 843 41215
= 41249 41250
+ 12917 8
+ 5 23978
= 41252 41253
all 41254
spec 34 19553 2542
spec 41255 18473 41256
spec 41251 18475 41257
subst 41236 41238 41200 41248 41258
refl 41232
law 41260
subst 41235 41231 41200 41259 41261
+ 40760 1
+ 19553 41215
= 41263 41264
+ 12911 5
+ 41266 1
= 41267 41214
all 41268
spec 23 19124 2542
spec 41269 19553 41270
spec 41265 19035 41271
subst 41198 41232 41201 41262 41272
subst 41198 41201 41168 41230 41273
refl 41194
law 41275
subst 41197 41193 41168 41274 41276
+ 40761 1
+ 12895 41263
= 41278 41279
+ 12905 5
+ 41281 1
= 41282 20479
all 41283
spec 23 20202 2542
spec 41284 40748 41285
spec 41280 19035 41286
subst 41166 41194 41169 41277 41287
subst 41166 41169 41136 41192 41288
refl 41162
law 41290
subst 41165 41161 41136 41289 41291
+ 40762 1
+ 20202 41278
= 41293 41294
spec 20497 40749 20498
spec 41295 19035 41296
subst 41134 41162 41137 41292 41297
subst 41134 41137 40752 41160 41298
+ 40750 1979
+ 40762 12885
= 41301 41293
refl 41300
law 41303
subst 41302 1979 19035 19093 41304
+ 1 12885
= 40739 41306
= 40738 1
+ 40748 20203
+ 40760 20207
= 41310 1
+ 20202 19553
+ 18484 41312
+ 19124 41313
+ 12895 12911
+ 20202 41315
+ 19553 41316
= 41317 1
+ 19124 41312
+ 18484 41319
+ 19553 41315
+ 20202 41321
= 41322 20320
+ 19553 20442
+ 12895 19555
= 41324 41325
spec 41218 20202 41219
spec 41326 19553 41327
refl 41320
law 41329
subst 41323 41319 40749 41328 41330
+ 19553 20320
+ 20202 19555
= 41332 41333
spec 41218 18484 41219
spec 41334 41312 41335
subst 41318 41320 40750 41331 41336
+ 19553 20203
+ 19124 41338
+ 12911 20207
+ 19553 41340
= 41341 19555
= 41340 1
+ 19553 20202
+ 18484 41344
+ 12911 12895
+ 20202 41346
= 41347 20320
spec 41243 20202 41244
refl 41345
law 41350
subst 41348 41344 41312 41349 41351
+ 12911 20320
+ 20202 41215
= 41353 41354
spec 41255 18484 41256
spec 41355 20202 41356
subst 41343 41345 41313 41352 41357
refl 41339
law 41359
subst 41342 41338 41313 41358 41360
spec 41265 20203 41271
subst 41311 41339 41314 41361 41362
subst 41311 41314 40750 41337 41363
+ 40748 473
+ 40760 12871
= 41366 41263
refl 41365
law 41368
subst 41367 473 20203 20527 41369
+ 1 12871
= 40738 41371
= 36291 1
+ 19553 19124
spec 41243 19124 41244
+ 19553 465
+ 12911 464
= 41377 41215
spec 19086 391 19087
refl 41376
law 41380
subst 41378 465 19124 41379 41381
+ 1 464
= 36291 41383
spec 19078 387 19079
refl 466
law 41386
subst 41384 464 19553 41385 41387
subst 41373 41376 41374 41382 41388
subst 41373 41374 40748 41375 41389
refl 2321
law 41391
subst 41372 466 40748 41390 41392
subst 41308 41365 41309 41370 41393
subst 41308 41309 40750 41364 41394
refl 2322
law 41396
subst 41307 2321 40750 41395 41397
subst 41131 41300 41132 41305 41398
subst 41131 41132 40752 41299 41399
refl 41128
law 41401
subst 41130 2322 40752 41400 41402
+ 1 40739
= 40740 41404
= 40737 1
+ 18486 18946
+ 18619 41407
+ 18485 18906
+ 19115 41409
+ 41408 41410
+ 18906 40754
+ 19115 41412
+ 866 12903
+ 857 41414
+ 41413 41415
= 41416 1
+ 41407 41410
+ 18619 41418
+ 41412 41415
+ 19115 41420
= 41421 19393
= 41420 1
+ 18485 40743
+ 19115 41424
+ 18486 41425
+ 866 40755
+ 857 41427
+ 18906 41428
= 41429 1
+ 18486 41424
+ 19115 41431
+ 18906 41427
+ 857 41433
= 41434 19311
+ 18906 18869
= 41436 20151
spec 20142 18485 20143
spec 41437 40743 41438
refl 41432
law 41440
subst 41435 41431 40745 41439 41441
+ 18906 19311
+ 857 18908
= 41443 41444
spec 20142 19115 20143
spec 41445 41424 41446
subst 41430 41432 40746 41442 41447
+ 18946 41410
+ 18486 41449
+ 40754 41415
+ 18906 41451
= 41452 18908
= 41451 1
+ 18946 41409
+ 19115 41455
+ 40754 41414
+ 857 41457
= 41458 19311
= 41457 1
+ 18946 18906
+ 18485 41461
+ 40754 12903
+ 866 41463
= 41464 18869
+ 1 40754
= 41022 41466
spec 15 18946 2542
spec 41467 18906 41468
refl 41462
law 41470
subst 41465 41461 40743 41469 41471
+ 40754 18869
+ 866 41022
= 41473 41474
spec 41029 18485 41030
spec 41475 18906 41476
subst 41460 41462 41424 41472 41477
refl 41456
law 41479
subst 41459 41455 41424 41478 41480
+ 40754 19311
+ 857 41022
= 41482 41483
spec 41029 19115 41030
spec 41484 41409 41485
subst 41454 41456 41425 41481 41486
refl 41450
law 41488
subst 41453 41449 41425 41487 41489
+ 41412 1
+ 18906 41022
= 41491 41492
spec 41093 18946 41094
spec 41493 41410 41494
subst 41423 41450 41426 41490 41495
subst 41423 41426 40746 41448 41496
refl 41419
law 41498
subst 41422 41418 40746 41497 41499
+ 41413 1
+ 19115 41491
= 41501 41502
spec 19602 41407 19603
spec 41503 41410 41504
subst 41417 41419 40747 41500 41505
+ 41408 2319
+ 41413 40736
= 41508 41501
= 40736 1
+ 17 391
+ 5 41511
* 386 41512
+ 94 387
+ 17 41514
* 375 41515
= 41516 1
* 386 41511
+ 1968 41518
* 375 41514
+ 462 41520
= 41521 1
+ 19115 41518
+ 857 41520
= 41524 19311
= 41520 1
+ 458 479
+ 475 405
= 41528 1
+ 18485 479
+ 866 405
= 41531 18869
spec 19078 391 19079
refl 41530
law 41534
subst 41532 479 18906 41533 41535
+ 1 405
= 41528 41537
refl 41527
law 41539
subst 41538 458 18485 20175 41540
subst 41529 41530 41409 41536 41541
* 375 95
+ 475 1895
= 41543 41544
* 371 8
+ 1894 1903
= 41546 41547
all 41548
spec 71 386 2542
spec 41549 17 41550
spec 41545 391 41551
subst 41526 41527 41409 41542 41552
refl 41523
law 41554
subst 41525 41518 41409 41553 41555
+ 1 41520
= 41521 41557
refl 41519
law 41559
subst 41558 1968 19115 19687 41560
subst 41522 41523 41410 41556 41561
* 375 25
+ 462 1895
= 41563 41564
spec 41549 5 41550
spec 41565 41511 41566
subst 41517 41519 41410 41562 41567
= 40736 1895
= 40717 1
+ 41511 5
+ 41514 17
= 41572 1
+ 17 785
+ 94 25
+ 17 95
= 41575 41576
+ 391 8
+ 5 2082
= 41578 41579
all 41580
spec 34 17 2542
spec 41581 5 41582
spec 41577 391 41583
+ 17 636
+ 94 631
= 41586 95
= 635 786
spec 15 391 2542
spec 41588 5 41589
refl 41585
law 41591
subst 41587 636 785 41590 41592
+ 41514 1
+ 94 635
= 41594 41595
+ 636 1
= 41597 41578
all 41598
spec 23 17 2542
spec 41599 391 41600
spec 41596 5 41601
subst 41573 41585 41574 41593 41602
subst 41573 41574 41512 41584 41603
= 40717 42
spec 41588 17 41589
refl 2312
law 41607
subst 41605 508 41511 41606 41608
subst 41570 41571 41512 41604 41609
refl 2319
law 41611
subst 41569 2312 41512 41610 41612
subst 41510 41513 41410 41568 41613
refl 41507
law 41615
subst 41509 2319 41410 41614 41616
+ 1 40736
= 40737 41618
= 40735 1
+ 1 41514
* 390 41621
+ 391 390
+ 5 41623
* 386 41624
= 41625 1
* 390 41514
+ 1969 41627
* 386 41623
+ 1968 41629
= 41630 1
+ 18619 41627
+ 19115 41629
= 41633 19393
= 41629 1
+ 457 478
+ 479 36296
= 41637 1
+ 18486 478
+ 18906 36296
= 41640 18908
spec 19086 387 19087
refl 41639
law 41643
subst 41641 478 18946 41642 41644
+ 1 36296
= 41637 41646
refl 41636
law 41648
subst 41647 457 18486 20181 41649
subst 41638 41639 41407 41645 41650
* 386 2082
+ 479 1978
= 41652 41653
* 375 8
+ 1902 1895
= 41655 41656
all 41657
spec 71 390 2542
spec 41658 94 41659
spec 41654 387 41660
subst 41635 41636 41407 41651 41661
refl 41632
law 41663
subst 41634 41627 41407 41662 41664
+ 1 41629
= 41630 41666
refl 41628
law 41668
subst 41667 1969 18619 19681 41669
subst 41631 41632 41408 41665 41670
spec 41658 1 41659
spec 38917 41514 41672
subst 41626 41628 41408 41671 41673
= 40735 1978
= 40715 1
+ 41623 5
= 41677 1
+ 94 786
+ 387 8
+ 5 635
= 41680 41681
all 41682
spec 34 94 2542
spec 41683 1 41684
spec 41580 387 41685
+ 391 11600
= 41687 2082
spec 15 387 2542
spec 12094 1 41689
refl 41595
law 41691
subst 41688 635 786 41690 41692
+ 41623 1
+ 391 3925
= 41694 41695
+ 2085 1
= 41697 41680
all 41698
spec 23 94 2542
spec 41699 387 41700
spec 41696 1 41701
subst 41678 41595 41679 41693 41702
subst 41678 41679 41621 41686 41703
= 40715 13
spec 12094 94 41689
refl 2310
law 41707
subst 41705 506 41514 41706 41708
subst 41676 41594 41621 41704 41709
refl 2318
law 41711
subst 41675 2310 41621 41710 41712
subst 41620 41622 41408 41674 41713
refl 2320
law 41715
subst 41619 2318 41408 41714 41716
subst 41406 41507 41411 41617 41717
subst 41406 41411 40747 41506 41718
refl 2323
law 41720
subst 41405 2320 40747 41719 41721
subst 40742 41128 40753 41403 41722
subst 40742 40753 40734 41127 41723
subst 40741 2323 40734 41724 41721
+ 40752 40747
+ 40764 40759
= 41727 1
+ 18619 40732
+ 18473 41729
+ 843 19393
+ 19115 18781
= 41731 41732
spec 18843 18619 18844
spec 41733 40732 41734
+ 40751 40747
+ 18473 41736
+ 40763 40759
+ 843 41738
= 41739 18781
= 41738 1
+ 18619 40731
+ 18475 41742
+ 18485 19393
+ 19115 18696
= 41744 41745
spec 18872 18619 18873
spec 41746 40731 41747
+ 40750 40747
+ 18475 41749
+ 40762 40759
+ 18485 41751
= 41752 18696
= 41751 1
+ 19115 40729
+ 18619 41755
+ 18484 41756
+ 857 40781
+ 19115 41758
+ 20202 41759
= 41760 1
+ 18484 41755
+ 18619 41762
+ 20202 41758
+ 19115 41764
= 41765 19393
+ 20202 19311
+ 857 20320
= 41767 41768
spec 20445 19115 20446
spec 41769 40729 41770
refl 41763
law 41772
subst 41766 41762 40731 41771 41773
+ 20202 19393
+ 19115 20320
= 41775 41776
spec 20445 18619 20446
spec 41777 41755 41778
subst 41761 41763 41742 41774 41779
+ 40749 40747
+ 18484 41781
+ 40761 40759
+ 20202 41783
= 41784 20320
= 41783 1
+ 18486 40726
+ 18485 41787
+ 19115 41788
+ 18619 41789
+ 20202 41790
+ 18906 40778
+ 866 41792
+ 857 41793
+ 19115 41794
+ 12895 41795
= 41796 1
+ 20202 41789
+ 18619 41798
+ 12895 41794
+ 19115 41800
= 41801 19393
= 41800 1
+ 20202 41788
+ 19115 41804
+ 12895 41793
+ 857 41806
= 41807 19311
= 41806 1
+ 20202 41787
+ 18485 41810
+ 12895 41792
+ 866 41812
= 41813 18869
+ 12895 18908
+ 18906 20442
= 41815 41816
spec 20483 18486 20484
spec 41817 40726 41818
refl 41811
law 41820
subst 41814 41810 40728 41819 41821
+ 12895 18869
+ 866 20442
= 41823 41824
spec 20483 18485 20484
spec 41825 41787 41826
subst 41809 41811 40729 41822 41827
refl 41805
law 41829
subst 41808 41804 40729 41828 41830
+ 12895 19311
+ 857 20442
= 41832 41833
spec 20483 19115 20484
spec 41834 41788 41835
subst 41803 41805 41755 41831 41836
refl 41799
law 41838
subst 41802 41798 41755 41837 41839
+ 12895 19393
+ 19115 20442
= 41841 41842
spec 20483 18619 20484
spec 41843 41789 41844
subst 41797 41799 41756 41840 41845
+ 40748 40747
+ 20202 41847
+ 40760 40759
+ 12895 41849
= 41850 20442
= 41849 1
+ 18486 40725
+ 18485 41853
+ 19115 41854
+ 18619 41855
+ 19124 41856
+ 18906 40777
+ 866 41858
+ 857 41859
+ 19115 41860
+ 19553 41861
= 41862 1
+ 19124 41855
+ 18619 41864
+ 19553 41860
+ 19115 41866
= 41867 19393
= 41866 1
+ 19124 41854
+ 19115 41870
+ 19553 41859
+ 857 41872
= 41873 19311
= 41872 1
+ 19124 41853
+ 18485 41876
+ 19553 41858
+ 866 41878
= 41879 18869
+ 19553 18908
+ 18906 19555
= 41881 41882
spec 41218 18486 41219
spec 41883 40725 41884
refl 41877
law 41886
subst 41880 41876 41787 41885 41887
+ 19553 18869
+ 866 19555
= 41889 41890
spec 41218 18485 41219
spec 41891 41853 41892
subst 41875 41877 41788 41888 41893
refl 41871
law 41895
subst 41874 41870 41788 41894 41896
+ 19553 19311
+ 857 19555
= 41898 41899
spec 41218 19115 41219
spec 41900 41854 41901
subst 41869 41871 41789 41897 41902
refl 41865
law 41904
subst 41868 41864 41789 41903 41905
+ 19553 19393
+ 19115 19555
= 41907 41908
spec 41218 18619 41219
spec 41909 41855 41910
subst 41863 41865 41790 41906 41911
+ 19553 40747
+ 19124 41913
+ 12911 40759
+ 19553 41915
= 41916 19555
= 41915 1
+ 19553 40746
+ 18619 41919
+ 12911 40758
+ 19115 41921
= 41922 19393
= 41921 1
+ 19553 40745
+ 19115 41925
+ 12911 40757
+ 857 41927
= 41928 19311
= 41927 1
+ 19553 40744
+ 18485 41931
+ 12911 40756
+ 866 41933
= 41934 18869
= 41933 1
+ 19553 40743
+ 18486 41937
+ 12911 40755
+ 18906 41939
= 41940 18908
= 41939 1
+ 19553 18946
+ 18906 41943
+ 12911 40754
+ 12903 41945
= 41946 20139
spec 41243 18946 41244
refl 41944
law 41949
subst 41947 41943 40724 41948 41950
+ 12911 20139
+ 12903 41215
= 41952 41953
spec 41255 18906 41256
spec 41954 18946 41955
subst 41942 41944 40725 41951 41956
refl 41938
law 41958
subst 41941 41937 40725 41957 41959
+ 12911 18908
+ 18906 41215
= 41961 41962
spec 41255 18486 41256
spec 41963 40743 41964
subst 41936 41938 41853 41960 41965
refl 41932
law 41967
subst 41935 41931 41853 41966 41968
+ 12911 18869
+ 866 41215
= 41970 41971
spec 41255 18485 41256
spec 41972 40744 41973
subst 41930 41932 41854 41969 41974
refl 41926
law 41976
subst 41929 41925 41854 41975 41977
+ 12911 19311
+ 857 41215
= 41979 41980
spec 41255 19115 41256
spec 41981 40745 41982
subst 41924 41926 41855 41978 41983
refl 41920
law 41985
subst 41923 41919 41855 41984 41986
+ 12911 19393
+ 19115 41215
= 41988 41989
spec 41255 18619 41256
spec 41990 40746 41991
subst 41918 41920 41856 41987 41992
refl 41914
law 41994
subst 41917 41913 41856 41993 41995
spec 41265 40747 41271
subst 41852 41914 41857 41996 41997
subst 41852 41857 41790 41912 41998
refl 41848
law 42000
subst 41851 41847 41790 41999 42001
spec 41280 40747 41286
subst 41786 41848 41791 42002 42003
subst 41786 41791 41756 41846 42004
refl 41782
law 42006
subst 41785 41781 41756 42005 42007
spec 41295 40747 41296
subst 41754 41782 41757 42008 42009
subst 41754 41757 41742 41780 42010
refl 41750
law 42012
subst 41753 41749 41742 42011 42013
+ 40763 1
+ 18485 41293
= 42015 42016
spec 18980 40750 18981
spec 42017 40747 42018
subst 41741 41750 41743 42014 42019
subst 41741 41743 41729 41748 42020
refl 41737
law 42022
subst 41740 41736 41729 42021 42023
+ 40764 1
+ 843 42015
= 42025 42026
spec 18995 40751 18996
spec 42027 40747 42028
subst 41728 41737 41730 42024 42029
subst 41728 41730 40734 41735 42030
+ 40752 2316
+ 40764 40721
= 42033 42025
= 40721 1
+ 40745 19638
+ 40757 19640
= 42037 1
+ 19115 40744
+ 18619 42039
+ 18485 42040
+ 857 40756
+ 19115 42042
+ 866 42043
= 42044 1
+ 18485 42039
+ 18619 42046
+ 866 42042
+ 19115 42048
= 42049 19393
+ 866 19311
+ 857 18869
= 42051 42052
spec 20104 19115 20105
spec 42053 40744 42054
refl 42047
law 42056
subst 42050 42046 40746 42055 42057
+ 866 19393
+ 19115 18869
= 42059 42060
spec 20104 18619 20105
spec 42061 42039 42062
subst 42045 42047 40747 42058 42063
+ 40744 19638
+ 18485 42065
+ 40756 19640
+ 866 42067
= 42068 18869
= 42067 1
+ 19115 40743
+ 18619 42071
+ 18486 42072
+ 857 40755
+ 19115 42074
+ 18906 42075
= 42076 1
+ 18486 42071
+ 18619 42078
+ 18906 42074
+ 19115 42080
= 42081 19393
spec 41445 40743 41446
refl 42079
law 42084
subst 42082 42078 42039 42083 42085
+ 18906 19393
+ 19115 18908
= 42087 42088
spec 20142 18619 20143
spec 42089 42071 42090
subst 42077 42079 42040 42086 42091
+ 40743 19638
+ 18486 42093
+ 40755 19640
+ 18906 42095
= 42096 18908
= 42095 1
+ 19115 18946
+ 18619 42099
+ 18906 42100
+ 857 40754
+ 19115 42102
+ 12903 42103
= 42104 1
+ 18906 42099
+ 18619 42106
+ 12903 42102
+ 19115 42108
= 42109 19393
+ 12903 19311
+ 857 20139
= 42111 42112
spec 40952 19115 40953
spec 42113 18946 42114
refl 42107
law 42116
subst 42110 42106 42071 42115 42117
+ 12903 19393
+ 19115 20139
= 42119 42120
spec 40952 18619 40953
spec 42121 42099 42122
subst 42105 42107 42072 42118 42123
+ 18946 19638
+ 18906 42125
+ 40754 19640
+ 12903 42127
= 42128 20139
= 42127 1
+ 18946 19115
+ 18619 42131
+ 40754 857
+ 19115 42133
= 42134 19393
spec 41467 19115 41468
refl 42132
law 42137
subst 42135 42131 42099 42136 42138
+ 40754 19393
+ 19115 41022
= 42140 42141
spec 41029 18619 41030
spec 42142 19115 42143
subst 42130 42132 42100 42139 42144
refl 42126
law 42146
subst 42129 42125 42100 42145 42147
spec 41074 19638 41080
subst 42098 42126 42101 42148 42149
subst 42098 42101 42072 42124 42150
refl 42094
law 42152
subst 42097 42093 42072 42151 42153
spec 41089 19638 41095
subst 42070 42094 42073 42154 42155
subst 42070 42073 42040 42092 42156
refl 42066
law 42158
subst 42069 42065 42040 42157 42159
spec 41104 19638 41105
subst 42038 42066 42041 42160 42161
subst 42038 42041 40747 42064 42162
+ 40745 1970
+ 40757 12880
= 42165 41102
refl 42164
law 42167
subst 42166 1970 19638 19692 42168
+ 1 12880
= 40721 42170
= 40720 1
+ 40743 19870
+ 40755 19874
= 42174 1
+ 18485 41407
+ 18906 42176
+ 866 41412
+ 12903 42178
= 42179 1
+ 18906 41407
+ 18485 42181
+ 12903 41412
+ 866 42183
= 42184 18869
+ 12903 18908
+ 18906 20139
= 42186 42187
spec 40952 18486 40953
spec 42188 18946 42189
refl 42182
law 42191
subst 42185 42181 40744 42190 42192
+ 12903 18869
+ 866 20139
= 42194 42195
spec 40952 18485 40953
spec 42196 41407 42197
subst 42180 42182 40745 42193 42198
+ 18946 19870
+ 18906 42200
+ 40754 19874
+ 12903 42202
= 42203 20139
= 42202 1
+ 18946 18486
+ 18485 42206
+ 40754 18906
+ 866 42208
= 42209 18869
spec 41467 18486 41468
refl 42207
law 42212
subst 42210 42206 41407 42211 42213
spec 41475 18486 41476
subst 42205 42207 42176 42214 42215
refl 42201
law 42217
subst 42204 42200 42176 42216 42218
spec 41074 19870 41080
subst 42175 42201 42177 42219 42220
subst 42175 42177 40745 42199 42221
+ 40743 459
+ 40755 12875
= 42224 41072
refl 42223
law 42226
subst 42225 459 19870 20186 42227
+ 1 12875
= 40720 42229
= 36297 1
+ 18946 479
+ 40754 405
= 42233 41022
refl 42232
law 42235
subst 42234 479 18906 41533 42236
= 36297 41537
refl 480
law 42239
subst 42238 478 18946 41642 42240
subst 42231 42232 41461 42237 42241
subst 42231 41461 40743 41469 42242
refl 2315
law 42244
subst 42230 480 40743 42243 42245
subst 42172 42223 42173 42228 42246
subst 42172 42173 40745 42222 42247
refl 2316
law 42249
subst 42171 2315 40745 42248 42250
subst 42035 42164 42036 42169 42251
subst 42035 42036 40747 42163 42252
refl 42032
law 42254
subst 42034 2316 40747 42253 42255
+ 1 40721
= 40722 42257
= 40719 1
+ 18473 41312
+ 18484 19124
+ 18475 42261
+ 42260 42262
+ 843 41315
+ 18485 41312
+ 42264 42265
= 42266 1
+ 41312 42262
+ 18473 42268
+ 41315 42265
+ 843 42270
= 42271 18781
= 42270 1
+ 18484 40748
+ 18475 42274
+ 20202 42275
+ 20202 40760
+ 18485 42277
+ 12895 42278
= 42279 1
+ 20202 42274
+ 18475 42281
+ 12895 42277
+ 18485 42283
= 42284 18696
+ 12895 20320
= 42286 20492
spec 20483 18484 20484
spec 42287 40748 42288
refl 42282
law 42290
subst 42285 42281 40750 42289 42291
spec 41181 42274 41182
subst 42280 42282 40751 42292 42293
+ 19553 42262
+ 20202 42295
+ 12911 42265
+ 12895 42297
= 42298 20442
= 42297 1
+ 19553 42261
+ 18475 42301
+ 12911 41312
+ 18485 42303
= 42304 18696
= 42303 1
+ 18484 41374
+ 12911 19553
+ 20202 42308
= 42309 20320
refl 42307
law 42311
subst 42310 41374 40748 41375 42312
spec 41355 19124 41356
subst 42306 42307 42274 42313 42314
refl 42302
law 42316
subst 42305 42301 42274 42315 42317
+ 12911 18696
+ 18485 41215
= 42319 42320
spec 41255 18475 41256
spec 42321 42261 42322
subst 42300 42302 42275 42318 42323
refl 42296
law 42325
subst 42299 42295 42275 42324 42326
+ 41315 1
+ 12895 41215
= 42328 42329
spec 41284 19553 41285
spec 42330 42262 42331
subst 42273 42296 42276 42327 42332
subst 42273 42276 40751 42294 42333
refl 42269
law 42335
subst 42272 42268 40751 42334 42336
+ 42264 1
+ 843 42328
= 42338 42339
spec 18995 41312 18996
spec 42340 42262 42341
subst 42267 42269 40752 42337 42342
+ 42260 2313
+ 42264 40718
= 42345 42338
= 40718 1
* 390 41512
* 386 41515
= 42349 1
* 390 41511
+ 1977 42351
* 386 41514
+ 458 42353
= 42354 1
+ 18475 42351
+ 18485 42353
= 42357 18696
= 42353 1
+ 472 465
+ 471 464
= 42361 1
+ 18484 465
+ 20202 464
= 42364 20320
refl 42363
law 42366
subst 42365 465 19124 41379 42367
= 42361 41383
refl 42360
law 42370
subst 42369 472 18484 20516 42371
subst 42362 42363 42261 42368 42372
* 386 95
+ 471 1978
= 42374 42375
spec 41658 17 41659
spec 42376 391 42377
subst 42359 42360 42261 42373 42378
refl 42356
law 42380
subst 42358 42351 42261 42379 42381
+ 1 42353
= 42354 42383
refl 42352
law 42385
subst 42384 1977 18475 19088 42386
subst 42355 42356 42262 42382 42387
* 386 25
+ 458 1978
= 42389 42390
spec 41658 5 41659
spec 42391 41511 42392
subst 42350 42352 42262 42388 42393
= 40718 1978
refl 2313
law 42396
subst 42395 2312 41512 41610 42397
subst 42347 42348 42262 42394 42398
refl 42344
law 42400
subst 42346 2313 42262 42399 42401
+ 1 40718
= 40719 42403
= 40716 1
* 386 41621
* 375 41624
= 42407 1
+ 1978 42353
* 375 41623
+ 1902 42410
= 42411 1
+ 18473 42353
+ 843 42410
= 42414 18781
= 42410 1
+ 423 413
= 42417 1
+ 12895 413
= 42419 20442
refl 42364
law 42421
subst 42420 464 19553 41385 42422
+ 1 413
= 42417 42424
refl 42361
law 42426
subst 42425 471 20202 20522 42427
subst 42418 42364 41312 42423 42428
* 375 2082
+ 423 1895
= 42430 42431
spec 41549 94 41550
spec 42432 387 42433
subst 42416 42361 41312 42429 42434
refl 42413
law 42436
subst 42415 42353 41312 42435 42437
+ 1 42410
= 42411 42439
refl 42409
law 42441
subst 42440 1978 18473 19080 42442
subst 42412 42413 42260 42438 42443
spec 41549 1 41550
spec 41657 41514 42445
subst 42408 42409 42260 42444 42446
= 40716 1895
refl 2311
law 42449
subst 42448 2310 41621 41710 42450
subst 42405 42406 42260 42447 42451
refl 2314
law 42453
subst 42404 2311 42260 42452 42454
subst 42259 42344 42263 42402 42455
subst 42259 42263 40752 42343 42456
refl 2317
law 42458
subst 42258 2314 40752 42457 42459
subst 40723 42032 41726 42256 42460
subst 40723 41726 40734 42031 42461
subst 40723 40734 2323 41725 42462
gen 42463
gen 42464
gen 42465
gen 42466
gen 42467
gen 42468
gen 42469
gen 42470
mp 2332 40714 42471
intro 42472
+ 686 689
+ 42474 94
+ 42475 647
+ 2289 375
+ 42476 42477
+ 2292 393
+ 42478 42479
= 42480 1
+ 689 691
+ 370 42482
+ 374 42483
+ 371 42484
+ 375 42485
+ 386 42486
+ 390 42487
+ 387 42488
+ 391 42489
+ 94 42490
+ 17 42491
+ 5 42492
+ 1 42493
+ 2275 391
+ 42495 11596
+ 4354 386
+ 42496 42497
+ 42474 374
+ 42499 2246
+ 42498 42500
= 1 42501
= 42501 1
+ 374 689
+ 375 42504
+ 386 42505
+ 390 42506
+ 387 42507
+ 94 42508
+ 5 42509
+ 370 691
+ 371 42511
+ 391 42512
+ 17 42513
+ 1 42514
+ 42510 42515
+ 375 42512
+ 386 42517
+ 390 42518
+ 391 42519
+ 17 42520
+ 689 686
+ 374 42522
+ 387 42523
+ 94 42524
+ 5 42525
+ 42521 42526
= 42527 1
+ 1 42492
+ 5 42529
+ 94 8
+ 5 95
= 42531 42532
all 42533
spec 34 5 2542
spec 42534 1 42535
spec 32 42492 42536
+ 42509 42515
+ 5 42538
+ 42520 42526
+ 17 42540
= 42541 25
= 42540 1
+ 17 42490
+ 1 42544
+ 94 42545
+ 691 686
+ 689 42547
+ 370 42548
+ 374 42549
+ 371 42550
+ 375 42551
+ 386 42552
+ 390 42553
+ 387 42554
+ 94 42555
+ 5 42556
+ 391 42557
= 42558 1
+ 94 42544
+ 1 42560
+ 391 42556
+ 5 42562
= 42563 8
+ 391 95
+ 94 2082
= 42565 42566
spec 41683 17 41684
spec 42567 42490 42568
refl 42561
law 42570
subst 42564 42560 42492 42569 42571
spec 41580 42544 41685
subst 42559 42561 42529 42572 42573
+ 42508 42515
+ 94 42575
+ 42519 42526
+ 391 42577
= 42578 2082
= 42577 1
+ 391 42488
+ 17 42581
+ 1 42582
+ 387 42583
+ 387 42553
+ 94 42585
+ 5 42586
+ 390 42587
= 42588 1
+ 387 42582
+ 1 42590
+ 390 42586
+ 5 42592
= 42593 8
= 42592 1
+ 387 42581
+ 17 42596
+ 390 42585
+ 94 42598
= 42599 95
+ 390 635
+ 387 3925
= 42601 42602
+ 386 8
+ 5 11599
= 42604 42605
all 42606
spec 34 387 2542
spec 42607 391 42608
spec 42603 42488 42609
refl 42597
law 42611
subst 42600 42596 42490 42610 42612
+ 390 95
+ 94 3925
= 42614 42615
spec 42607 17 42608
spec 42616 42581 42617
subst 42595 42597 42544 42613 42618
refl 42591
law 42620
subst 42594 42590 42544 42619 42621
+ 390 8
+ 5 3925
= 42623 42624
spec 42607 1 42608
spec 42625 42582 42626
subst 42589 42591 42545 42622 42627
+ 42507 42515
+ 387 42629
+ 42518 42526
+ 390 42631
= 42632 3925
= 42631 1
+ 391 42487
+ 17 42635
+ 1 42636
+ 390 42637
+ 387 42552
+ 94 42639
+ 5 42640
+ 386 42641
= 42642 1
+ 390 42636
+ 1 42644
+ 386 42640
+ 5 42646
= 42647 8
= 42646 1
+ 390 42635
+ 17 42650
+ 386 42639
+ 94 42652
= 42653 95
+ 386 635
+ 387 11599
= 42655 42656
+ 375 8
+ 5 11633
= 42658 42659
all 42660
spec 34 390 2542
spec 42661 391 42662
spec 42657 42487 42663
refl 42651
law 42665
subst 42654 42650 42581 42664 42666
+ 386 95
+ 94 11599
= 42668 42669
spec 42661 17 42662
spec 42670 42635 42671
subst 42649 42651 42582 42667 42672
refl 42645
law 42674
subst 42648 42644 42582 42673 42675
spec 42661 1 42662
spec 42606 42636 42677
subst 42643 42645 42583 42676 42678
+ 42506 42515
+ 390 42680
+ 42517 42526
+ 386 42682
= 42683 11599
= 42682 1
+ 391 42486
+ 17 42686
+ 1 42687
+ 386 42688
+ 387 42551
+ 94 42690
+ 5 42691
+ 375 42692
= 42693 1
+ 386 42687
+ 1 42695
+ 375 42691
+ 5 42697
= 42698 8
= 42697 1
+ 386 42686
+ 17 42701
+ 375 42690
+ 94 42703
= 42704 95
+ 375 635
+ 387 11633
= 42706 42707
+ 371 8
+ 5 664
= 42709 42710
all 42711
spec 34 386 2542
spec 42712 391 42713
spec 42708 42486 42714
refl 42702
law 42716
subst 42705 42701 42635 42715 42717
+ 375 95
+ 94 11633
= 42719 42720
spec 42712 17 42713
spec 42721 42686 42722
subst 42700 42702 42636 42718 42723
refl 42696
law 42725
subst 42699 42695 42636 42724 42726
spec 42712 1 42713
spec 42660 42687 42728
subst 42694 42696 42637 42727 42729
+ 42505 42515
+ 386 42731
+ 42512 42526
+ 375 42733
= 42734 11633
= 42733 1
+ 391 42485
+ 17 42737
+ 1 42738
+ 375 42739
+ 387 42550
+ 94 42741
+ 5 42742
+ 371 42743
= 42744 1
+ 375 42738
+ 1 42746
+ 371 42742
+ 5 42748
= 42749 8
= 42748 1
+ 375 42737
+ 17 42752
+ 371 42741
+ 94 42754
= 42755 95
+ 371 635
+ 387 664
= 42757 42758
+ 374 8
+ 5 11697
= 42760 42761
all 42762
spec 34 375 2542
spec 42763 391 42764
spec 42759 42485 42765
refl 42753
law 42767
subst 42756 42752 42686 42766 42768
+ 371 95
+ 94 664
= 42770 42771
spec 42763 17 42764
spec 42772 42737 42773
subst 42751 42753 42687 42769 42774
refl 42747
law 42776
subst 42750 42746 42687 42775 42777
spec 42763 1 42764
spec 42711 42738 42779
subst 42745 42747 42688 42778 42780
+ 42504 42515
+ 375 42782
+ 42511 42526
+ 371 42784
= 42785 664
= 42784 1
+ 371 42483
+ 391 42788
+ 17 42789
+ 1 42790
+ 374 42791
+ 374 42548
+ 387 42793
+ 94 42794
+ 5 42795
+ 370 42796
= 42797 1
+ 374 42790
+ 1 42799
+ 370 42795
+ 5 42801
= 42802 8
= 42801 1
+ 374 42789
+ 17 42805
+ 370 42794
+ 94 42807
= 42808 95
= 42807 1
+ 374 42788
+ 391 42811
+ 370 42793
+ 387 42813
= 42814 635
+ 370 11697
+ 370 1
+ 374 42817
= 42816 42818
+ 689 8
+ 689 1
+ 5 42821
= 42820 42822
all 42823
spec 34 374 2542
spec 42824 371 42825
spec 42819 42483 42826
refl 42812
law 42828
subst 42815 42811 42485 42827 42829
+ 370 635
+ 387 42817
= 42831 42832
spec 42824 391 42825
spec 42833 42788 42834
subst 42810 42812 42737 42830 42835
refl 42806
law 42837
subst 42809 42805 42737 42836 42838
+ 370 95
+ 94 42817
= 42840 42841
spec 42824 17 42825
spec 42842 42789 42843
subst 42804 42806 42738 42839 42844
refl 42800
law 42846
subst 42803 42799 42738 42845 42847
+ 370 8
+ 5 42817
= 42849 42850
spec 42824 1 42825
spec 42851 42790 42852
subst 42798 42800 42739 42848 42853
+ 689 42515
+ 374 42855
+ 691 42526
+ 370 42857
= 42858 42817
= 42857 1
+ 689 42514
+ 1 42861
+ 691 42525
+ 5 42863
= 42864 8
= 42863 1
+ 689 42513
+ 17 42867
+ 691 42524
+ 94 42869
= 42870 95
= 42869 1
+ 689 42512
+ 391 42873
+ 691 42523
+ 387 42875
= 42876 635
= 42875 1
+ 689 42511
+ 371 42879
+ 691 42522
+ 374 42881
= 42882 11697
+ 691 42821
+ 691 1
+ 689 42885
= 42884 42886
+ 686 8
+ 5 7871
= 42888 42889
all 42890
spec 34 689 2542
spec 42891 370 42892
spec 42887 691 42893
refl 42880
law 42895
subst 42883 42879 42483 42894 42896
+ 691 11697
+ 374 42885
= 42898 42899
spec 42891 371 42892
spec 42900 42511 42901
subst 42878 42880 42788 42897 42902
refl 42874
law 42904
subst 42877 42873 42788 42903 42905
+ 691 635
+ 387 42885
= 42907 42908
spec 42891 391 42892
spec 42909 42512 42910
subst 42872 42874 42789 42906 42911
refl 42868
law 42913
subst 42871 42867 42789 42912 42914
+ 691 95
+ 94 42885
= 42916 42917
spec 42891 17 42892
spec 42918 42513 42919
subst 42866 42868 42790 42915 42920
refl 42862
law 42922
subst 42865 42861 42790 42921 42923
+ 691 8
+ 5 42885
= 42925 42926
spec 42891 1 42892
spec 42927 42514 42928
subst 42860 42862 42791 42924 42929
refl 42856
law 42931
subst 42859 42855 42791 42930 42932
+ 42511 1
+ 370 42885
= 42934 42935
+ 689 5
+ 42937 1
= 42938 42820
all 42939
spec 23 374 2542
spec 42940 689 42941
spec 42936 42515 42942
subst 42787 42856 42792 42933 42943
subst 42787 42792 42739 42854 42944
refl 42783
law 42946
subst 42786 42782 42739 42945 42947
+ 42512 1
+ 371 42934
= 42949 42950
+ 374 5
+ 42952 1
= 42953 42760
all 42954
spec 23 375 2542
spec 42955 42504 42956
spec 42951 42515 42957
subst 42736 42783 42740 42948 42958
subst 42736 42740 42688 42781 42959
refl 42732
law 42961
subst 42735 42731 42688 42960 42962
+ 42517 1
+ 375 42949
= 42964 42965
+ 371 5
+ 42967 1
= 42968 42709
all 42969
spec 23 386 2542
spec 42970 42505 42971
spec 42966 42515 42972
subst 42685 42732 42689 42963 42973
subst 42685 42689 42637 42730 42974
refl 42681
law 42976
subst 42684 42680 42637 42975 42977
+ 42518 1
+ 386 42964
= 42979 42980
+ 665 1
= 42982 42658
all 42983
spec 23 390 2542
spec 42984 42506 42985
spec 42981 42515 42986
subst 42634 42681 42638 42978 42987
subst 42634 42638 42583 42679 42988
refl 42630
law 42990
subst 42633 42629 42583 42989 42991
+ 42519 1
+ 390 42979
= 42993 42994
+ 11634 1
= 42996 42604
all 42997
spec 23 387 2542
spec 42998 42507 42999
spec 42995 42515 43000
subst 42580 42630 42584 42992 43001
subst 42580 42584 42545 42628 43002
refl 42576
law 43004
subst 42579 42575 42545 43003 43005
+ 42520 1
+ 391 42993
= 43007 43008
spec 41699 42508 41700
spec 43009 42515 43010
subst 42543 42576 42546 43006 43011
subst 42543 42546 42529 42574 43012
refl 42539
law 43014
subst 42542 42538 42529 43013 43015
+ 42521 1
+ 17 43007
= 43017 43018
+ 2252 1
= 43020 42531
all 43021
spec 23 5 2542
spec 43022 42509 43023
spec 43019 42515 43024
subst 42528 42539 42530 43016 43025
subst 42528 42530 42494 42537 43026
+ 42510 2293
+ 42521 42500
= 43029 43017
= 42500 1
+ 1 41511
+ 42512 43032
+ 5 41514
+ 42523 43034
= 43035 1
+ 391 42511
+ 17 43037
+ 1 43038
+ 371 43039
+ 387 42522
+ 94 43041
+ 5 43042
+ 374 43043
= 43044 1
+ 371 43038
+ 1 43046
+ 374 43042
+ 5 43048
= 43049 8
= 43048 1
+ 371 43037
+ 17 43052
+ 374 43041
+ 94 43054
= 43055 95
+ 374 635
+ 387 11697
= 43057 43058
all 42851
spec 34 371 2542
spec 43060 391 43061
spec 43059 42511 43062
refl 43053
law 43064
subst 43056 43052 42513 43063 43065
+ 374 95
+ 94 11697
= 43067 43068
spec 43060 17 43061
spec 43069 43037 43070
subst 43051 43053 42514 43066 43071
refl 43047
law 43073
subst 43050 43046 42514 43072 43074
spec 43060 1 43061
spec 42762 43038 43076
subst 43045 43047 42515 43075 43077
+ 42511 43032
+ 371 43079
+ 42522 43034
+ 374 43081
= 43082 11697
= 43081 1
+ 391 691
+ 17 43085
+ 1 43086
+ 370 43087
+ 387 686
+ 94 43089
+ 5 43090
+ 689 43091
= 43092 1
+ 370 43086
+ 1 43094
+ 689 43090
+ 5 43096
= 43097 8
= 43096 1
+ 370 43085
+ 17 43100
+ 689 43089
+ 94 43102
= 43103 95
+ 689 635
+ 387 42821
= 43105 43106
all 42927
spec 34 370 2542
spec 43108 391 43109
spec 43107 691 43110
refl 43101
law 43112
subst 43104 43100 43037 43111 43113
+ 689 95
+ 94 42821
= 43115 43116
spec 43108 17 43109
spec 43117 43085 43118
subst 43099 43101 43038 43114 43119
refl 43095
law 43121
subst 43098 43094 43038 43120 43122
spec 43108 1 43109
spec 42823 43086 43124
subst 43093 43095 43039 43123 43125
+ 691 43032
+ 370 43127
+ 686 43034
+ 689 43129
= 43130 42821
= 43129 1
+ 691 41511
+ 1 43133
+ 686 41514
+ 5 43135
= 43136 8
= 43135 1
+ 691 391
+ 17 43139
+ 686 387
+ 94 43141
= 43142 95
+ 1 686
= 7871 43144
spec 15 691 2542
spec 43145 391 43146
refl 43140
law 43148
subst 43143 43139 43085 43147 43149
+ 686 95
+ 94 7871
= 43151 43152
+ 684 8
+ 5 7891
= 43154 43155
all 43156
spec 34 691 2542
spec 43157 17 43158
spec 43153 391 43159
subst 43138 43140 43086 43150 43160
refl 43134
law 43162
subst 43137 43133 43086 43161 43163
spec 43157 1 43158
spec 42890 41511 43165
subst 43132 43134 43087 43164 43166
refl 43128
law 43168
subst 43131 43127 43087 43167 43169
+ 42522 1
+ 689 7871
= 43171 43172
+ 691 5
+ 43174 1
= 43175 42925
all 43176
spec 23 370 2542
spec 43177 691 43178
spec 43173 43032 43179
subst 43084 43128 43088 43170 43180
subst 43084 43088 43039 43126 43181
refl 43080
law 43183
subst 43083 43079 43039 43182 43184
+ 42523 1
+ 374 43171
= 43186 43187
+ 370 5
+ 43189 1
= 43190 42849
all 43191
spec 23 371 2542
spec 43192 42511 43193
spec 43188 43032 43194
subst 43036 43080 43040 43185 43195
subst 43036 43040 42515 43078 43196
+ 42512 2257
+ 42523 2246
= 43199 43186
= 2246 1
+ 41511 1
+ 41514 5
= 43203 1
+ 17 2279
spec 41581 1 41582
spec 42533 391 43206
+ 17 2082
+ 94 2085
= 43209 95
spec 41588 1 41589
refl 43208
law 43212
subst 43210 2082 2279 43211 43213
spec 41596 1 41601
subst 43204 43208 43205 43214 43215
subst 43204 43205 43032 43207 43216
= 2246 13
refl 2257
law 43219
subst 43218 508 41511 41606 43220
subst 43201 43202 43032 43217 43221
refl 43198
law 43223
subst 43200 2257 43032 43222 43224
+ 1 2246
= 42500 43226
= 42499 1
+ 42511 371
+ 42522 374
= 43230 1
+ 371 691
+ 370 43232
+ 689 11697
+ 374 42821
= 43234 43235
spec 43108 371 43109
spec 43236 691 43237
+ 370 2255
+ 686 374
+ 689 43240
= 43241 42821
spec 43145 371 43146
refl 43239
law 43244
subst 43242 2255 43232 43243 43245
spec 43173 371 43179
subst 43231 43239 43233 43246 43247
subst 43231 43233 42512 43238 43248
+ 1 374
= 42499 43250
spec 43145 370 43146
refl 2292
law 43253
subst 43251 2275 42511 43252 43254
subst 43228 43229 42512 43249 43255
refl 2293
law 43257
subst 43227 2292 42512 43256 43258
subst 43031 43198 43033 43225 43259
subst 43031 43033 42515 43197 43260
refl 43028
law 43262
subst 43030 2293 42515 43261 43263
+ 1 42500
= 42501 43265
= 42498 1
+ 94 42506
+ 5 3880
+ 43268 43269
+ 391 42517
+ 17 11551
+ 43271 43272
= 43273 1
+ 5 42508
+ 94 43275
+ 391 25
= 43277 43208
spec 41683 5 41684
spec 43278 42508 43279
+ 42506 43269
+ 94 43281
+ 42517 43272
+ 391 43283
= 43284 2082
= 43283 1
+ 390 42505
+ 387 43287
+ 5 43288
+ 386 43289
+ 386 42512
+ 390 43291
+ 17 43292
+ 375 43293
= 43294 1
+ 386 43288
+ 5 43296
+ 375 43292
+ 17 43298
= 43299 25
= 43298 1
+ 386 43287
+ 387 43302
+ 375 43291
+ 390 43304
= 43305 3925
+ 375 11599
+ 386 11633
= 43307 43308
spec 42712 390 42713
spec 43309 42505 43310
refl 43303
law 43312
subst 43306 43302 42507 43311 43313
+ 375 3925
+ 390 11633
= 43315 43316
spec 42712 387 42713
spec 43317 43287 43318
subst 43301 43303 42508 43314 43319
refl 43297
law 43321
subst 43300 43296 42508 43320 43322
+ 375 25
+ 17 11633
= 43324 43325
spec 42712 5 42713
spec 43326 43288 43327
subst 43295 43297 43275 43323 43328
+ 42505 43269
+ 386 43330
+ 42512 43272
+ 375 43332
= 43333 11633
= 43332 1
+ 390 42504
+ 387 43336
+ 5 43337
+ 375 43338
+ 386 42511
+ 390 43340
+ 17 43341
+ 371 43342
= 43343 1
+ 375 43337
+ 5 43345
+ 371 43341
+ 17 43347
= 43348 25
= 43347 1
+ 375 43336
+ 387 43351
+ 371 43340
+ 390 43353
= 43354 3925
+ 371 11599
+ 386 664
= 43356 43357
spec 42763 390 42764
spec 43358 42504 43359
refl 43352
law 43361
subst 43355 43351 43287 43360 43362
+ 371 3925
+ 390 664
= 43364 43365
spec 42763 387 42764
spec 43366 43336 43367
subst 43350 43352 43288 43363 43368
refl 43346
law 43370
subst 43349 43345 43288 43369 43371
+ 371 25
+ 17 664
= 43373 43374
spec 42763 5 42764
spec 43375 43337 43376
subst 43344 43346 43289 43372 43377
+ 42504 43269
+ 375 43379
+ 42511 43272
+ 371 43381
= 43382 664
= 43381 1
+ 390 689
+ 387 43385
+ 5 43386
+ 374 43387
+ 386 691
+ 390 43389
+ 17 43390
+ 370 43391
= 43392 1
+ 374 43386
+ 5 43394
+ 370 43390
+ 17 43396
= 43397 25
= 43396 1
+ 374 43385
+ 387 43400
+ 370 43389
+ 390 43402
= 43403 3925
+ 370 11599
+ 386 42817
= 43405 43406
spec 42824 390 42825
spec 43407 689 43408
refl 43401
law 43410
subst 43404 43400 43336 43409 43411
+ 370 3925
+ 390 42817
= 43413 43414
spec 42824 387 42825
spec 43415 43385 43416
subst 43399 43401 43337 43412 43417
refl 43395
law 43419
subst 43398 43394 43337 43418 43420
+ 370 25
+ 17 42817
= 43422 43423
spec 42824 5 42825
spec 43424 43386 43425
subst 43393 43395 43338 43421 43426
+ 689 43269
+ 374 43428
+ 691 43272
+ 370 43430
= 43431 42817
= 43430 1
+ 689 3880
+ 5 43434
+ 691 11551
+ 17 43436
= 43437 25
= 43436 1
+ 689 390
+ 387 43440
+ 691 386
+ 390 43442
= 43443 3925
+ 1 691
= 42885 43445
spec 15 689 2542
spec 43446 390 43447
refl 43441
law 43449
subst 43444 43440 43385 43448 43450
+ 691 3925
+ 390 42885
= 43452 43453
spec 42891 387 42892
spec 43454 390 43455
subst 43439 43441 43386 43451 43456
refl 43435
law 43458
subst 43438 43434 43386 43457 43459
+ 691 25
+ 17 42885
= 43461 43462
spec 42891 5 42892
spec 43463 3880 43464
subst 43433 43435 43387 43460 43465
refl 43429
law 43467
subst 43432 43428 43387 43466 43468
spec 42936 43269 42942
subst 43384 43429 43388 43469 43470
subst 43384 43388 43338 43427 43471
refl 43380
law 43473
subst 43383 43379 43338 43472 43474
spec 42951 43269 42957
subst 43335 43380 43339 43475 43476
subst 43335 43339 43289 43378 43477
refl 43331
law 43479
subst 43334 43330 43289 43478 43480
spec 42966 43269 42972
subst 43286 43331 43290 43481 43482
subst 43286 43290 43275 43329 43483
refl 43282
law 43485
subst 43285 43281 43275 43484 43486
+ 43271 1
+ 391 42964
= 43488 43489
spec 41699 42506 41700
spec 43490 43269 43491
subst 43274 43282 43276 43487 43492
subst 43274 43276 42510 43280 43493
+ 43268 2290
+ 43271 42497
= 43496 43488
+ 4354 1
+ 17 3925
= 43498 43499
spec 43022 387 43023
spec 43500 390 43501
refl 43495
law 43503
subst 43497 2290 43269 43502 43504
+ 1 42497
= 42498 43506
= 42496 1
+ 94 42504
+ 43509 11565
+ 43037 11597
= 43511 1
+ 42504 11565
+ 94 43513
+ 42511 11597
+ 391 43515
= 43516 2082
= 43515 1
+ 375 689
+ 386 43519
+ 374 43520
+ 375 43232
+ 370 43522
= 43523 1
+ 374 43519
+ 386 43525
+ 375 43233
= 43527 11633
+ 370 664
+ 371 42817
= 43529 43530
spec 42824 375 42825
spec 43531 689 43532
refl 43526
law 43534
subst 43528 43525 42505 43533 43535
+ 370 11633
+ 375 42817
= 43537 43538
spec 42824 386 42825
spec 43539 43519 43540
subst 43524 43526 42506 43536 43541
+ 689 11565
+ 374 43543
+ 691 11597
+ 370 43545
= 43546 42817
= 43545 1
+ 386 2244
+ 375 2255
= 43550 11633
spec 43446 375 43447
refl 43549
law 43553
subst 43551 2244 43519 43552 43554
+ 691 11633
+ 375 42885
= 43556 43557
spec 42891 386 42892
spec 43558 375 43559
subst 43548 43549 43520 43555 43560
refl 43544
law 43562
subst 43547 43543 43520 43561 43563
spec 42936 11565 42942
subst 43518 43544 43521 43564 43565
subst 43518 43521 42506 43542 43566
refl 43514
law 43568
subst 43517 43513 42506 43567 43569
+ 43037 1
+ 391 42934
= 43571 43572
spec 41699 42504 41700
spec 43573 11565 43574
subst 43512 43514 43268 43570 43575
+ 43509 2287
+ 43037 11596
= 43578 43571
+ 1 371
= 664 43580
spec 15 375 2542
spec 43581 386 43582
refl 43577
law 43584
subst 43579 2287 11565 43583 43585
+ 1 11596
= 42496 43587
= 42495 1
+ 42504 94
+ 42511 391
= 43591 1
+ 94 689
+ 374 43593
+ 370 2082
+ 391 42817
= 43595 43596
spec 42824 94 42825
spec 43597 689 43598
+ 374 11726
+ 370 43139
= 43601 42817
spec 43446 94 43447
refl 43600
law 43604
subst 43602 11726 43593 43603 43605
spec 42936 94 42942
subst 43592 43600 43594 43606 43607
subst 43592 43594 43509 43599 43608
= 42495 2279
spec 43446 374 43447
refl 2286
law 43612
subst 43610 2282 42504 43611 43613
subst 43589 43590 43509 43609 43614
refl 2288
law 43616
subst 43588 2286 43509 43615 43617
subst 43508 43577 43510 43586 43618
subst 43508 43510 43268 43576 43619
refl 2291
law 43621
subst 43507 2288 43268 43620 43622
subst 43267 43495 43270 43505 43623
subst 43267 43270 42510 43494 43624
refl 2294
law 43626
subst 43266 2291 42510 43625 43627
subst 42503 43028 42516 43264 43628
subst 42503 42516 42494 43027 43629
subst 42502 2294 42494 43630 43627
+ 391 43292
+ 17 43632
+ 1 43633
+ 387 42505
+ 94 43635
+ 5 43636
+ 43634 43637
+ 375 42523
+ 386 43639
+ 387 43640
+ 94 43641
+ 5 43642
+ 390 42512
+ 391 43644
+ 17 43645
+ 43643 43646
= 43647 1
+ 43633 43637
+ 1 43649
+ 43642 43646
+ 5 43651
= 43652 8
= 43651 1
+ 5 42491
+ 17 43655
spec 41577 42491 41583
+ 43632 43637
+ 17 43658
+ 43641 43646
+ 94 43660
= 43661 95
= 43660 1
+ 94 42489
+ 5 43664
+ 391 43665
+ 391 42554
+ 17 43667
+ 387 43668
= 43669 1
+ 391 43664
+ 5 43671
+ 387 43667
+ 17 43673
= 43674 25
+ 387 2082
+ 391 635
= 43676 43677
all 42625
spec 34 391 2542
spec 43679 94 43680
spec 43678 42489 43681
refl 43672
law 43683
subst 43675 43671 42491 43682 43684
+ 387 25
+ 17 635
= 43686 43687
spec 43679 5 43680
spec 43688 43664 43689
subst 43670 43672 43655 43685 43690
+ 43292 43637
+ 391 43692
+ 43640 43646
+ 387 43694
= 43695 635
= 43694 1
+ 387 42487
+ 94 43698
+ 5 43699
+ 390 43700
+ 390 42552
+ 391 43702
+ 17 43703
+ 386 43704
= 43705 1
+ 390 43699
+ 5 43707
+ 386 43703
+ 17 43709
= 43710 25
= 43709 1
+ 390 43698
+ 94 43713
+ 386 43702
+ 391 43715
= 43716 2082
+ 386 3925
+ 390 11599
= 43718 43719
spec 42661 387 42662
spec 43720 42487 43721
refl 43714
law 43723
subst 43717 43713 42489 43722 43724
+ 386 2082
+ 391 11599
= 43726 43727
spec 42661 94 42662
spec 43728 43698 43729
subst 43712 43714 43664 43725 43730
refl 43708
law 43732
subst 43711 43707 43664 43731 43733
+ 386 25
+ 17 11599
= 43735 43736
spec 42661 5 42662
spec 43737 43699 43738
subst 43706 43708 43665 43734 43739
+ 43291 43637
+ 390 43741
+ 43639 43646
+ 386 43743
= 43744 11599
= 43743 1
+ 387 42486
+ 94 43747
+ 5 43748
+ 386 43749
+ 390 42551
+ 391 43751
+ 17 43752
+ 375 43753
= 43754 1
+ 386 43748
+ 5 43756
+ 375 43752
+ 17 43758
= 43759 25
= 43758 1
+ 386 43747
+ 94 43762
+ 375 43751
+ 391 43764
= 43765 2082
spec 43317 42486 43318
refl 43763
law 43768
subst 43766 43762 43698 43767 43769
+ 375 2082
+ 391 11633
= 43771 43772
spec 42712 94 42713
spec 43773 43747 43774
subst 43761 43763 43699 43770 43775
refl 43757
law 43777
subst 43760 43756 43699 43776 43778
spec 43326 43748 43327
subst 43755 43757 43700 43779 43780
+ 42512 43637
+ 386 43782
+ 42523 43646
+ 375 43784
= 43785 11633
= 43784 1
+ 375 42484
+ 387 43788
+ 94 43789
+ 5 43790
+ 371 43791
+ 371 42549
+ 390 43793
+ 391 43794
+ 17 43795
+ 374 43796
= 43797 1
+ 371 43790
+ 5 43799
+ 374 43795
+ 17 43801
= 43802 25
= 43801 1
+ 371 43789
+ 94 43805
+ 374 43794
+ 391 43807
= 43808 2082
= 43807 1
+ 371 43788
+ 387 43811
+ 374 43793
+ 390 43813
= 43814 3925
+ 374 664
+ 371 11697
= 43816 43817
spec 43060 375 43061
spec 43818 42484 43819
refl 43812
law 43821
subst 43815 43811 42486 43820 43822
+ 374 3925
+ 390 11697
= 43824 43825
spec 43060 387 43061
spec 43826 43788 43827
subst 43810 43812 43747 43823 43828
refl 43806
law 43830
subst 43809 43805 43747 43829 43831
+ 374 2082
+ 391 11697
= 43833 43834
spec 43060 94 43061
spec 43835 43789 43836
subst 43804 43806 43748 43832 43837
refl 43800
law 43839
subst 43803 43799 43748 43838 43840
+ 374 25
+ 17 11697
= 43842 43843
spec 43060 5 43061
spec 43844 43790 43845
subst 43798 43800 43749 43841 43846
+ 42511 43637
+ 371 43848
+ 42522 43646
+ 374 43850
= 43851 11697
= 43850 1
+ 374 42482
+ 375 43854
+ 387 43855
+ 94 43856
+ 5 43857
+ 370 43858
+ 370 42547
+ 371 43860
+ 390 43861
+ 391 43862
+ 17 43863
+ 689 43864
= 43865 1
+ 370 43857
+ 5 43867
+ 689 43863
+ 17 43869
= 43870 25
= 43869 1
+ 370 43856
+ 94 43873
+ 689 43862
+ 391 43875
= 43876 2082
= 43875 1
+ 370 43855
+ 387 43879
+ 689 43861
+ 390 43881
= 43882 3925
= 43881 1
+ 370 43854
+ 375 43885
+ 689 43860
+ 371 43887
= 43888 664
+ 689 42817
+ 370 42821
= 43890 43891
spec 43108 374 43109
spec 43892 42482 43893
refl 43886
law 43895
subst 43889 43885 42484 43894 43896
+ 689 664
+ 371 42821
= 43898 43899
spec 43108 375 43109
spec 43900 43854 43901
subst 43884 43886 43788 43897 43902
refl 43880
law 43904
subst 43883 43879 43788 43903 43905
+ 689 3925
+ 390 42821
= 43907 43908
spec 43108 387 43109
spec 43909 43855 43910
subst 43878 43880 43789 43906 43911
refl 43874
law 43913
subst 43877 43873 43789 43912 43914
+ 689 2082
+ 391 42821
= 43916 43917
spec 43108 94 43109
spec 43918 43856 43919
subst 43872 43874 43790 43915 43920
refl 43868
law 43922
subst 43871 43867 43790 43921 43923
+ 689 25
+ 17 42821
= 43925 43926
spec 43108 5 43109
spec 43927 43857 43928
subst 43866 43868 43791 43924 43929
+ 691 43637
+ 370 43931
+ 686 43646
+ 689 43933
= 43934 42821
= 43933 1
+ 691 43636
+ 5 43937
+ 686 43645
+ 17 43939
= 43940 25
= 43939 1
+ 691 43635
+ 94 43943
+ 686 43644
+ 391 43945
= 43946 2082
= 43945 1
+ 691 42505
+ 387 43949
+ 686 42512
+ 390 43951
= 43952 3925
= 43951 1
+ 691 42504
+ 375 43955
+ 686 42511
+ 371 43957
= 43958 664
= 43957 1
+ 691 689
+ 374 43961
+ 686 691
+ 370 43963
= 43964 42817
spec 43145 689 43146
refl 43962
law 43967
subst 43965 43961 42482 43966 43968
+ 686 42817
+ 370 7871
= 43970 43971
spec 43157 374 43158
spec 43972 689 43973
subst 43960 43962 43854 43969 43974
refl 43956
law 43976
subst 43959 43955 43854 43975 43977
+ 686 664
+ 371 7871
= 43979 43980
spec 43157 375 43158
spec 43981 42504 43982
subst 43954 43956 43855 43978 43983
refl 43950
law 43985
subst 43953 43949 43855 43984 43986
+ 686 3925
+ 390 7871
= 43988 43989
spec 43157 387 43158
spec 43990 42505 43991
subst 43948 43950 43856 43987 43992
refl 43944
law 43994
subst 43947 43943 43856 43993 43995
+ 686 2082
+ 391 7871
= 43997 43998
spec 43157 94 43158
spec 43999 43635 44000
subst 43942 43944 43857 43996 44001
refl 43938
law 44003
subst 43941 43937 43857 44002 44004
+ 686 25
+ 17 7871
= 44006 44007
spec 43157 5 43158
spec 44008 43636 44009
subst 43936 43938 43858 44005 44010
refl 43932
law 44012
subst 43935 43931 43858 44011 44013
spec 43173 43637 43179
subst 43853 43932 43859 44014 44015
subst 43853 43859 43791 43930 44016
refl 43849
law 44018
subst 43852 43848 43791 44017 44019
spec 43188 43637 43194
subst 43787 43849 43792 44020 44021
subst 43787 43792 43749 43847 44022
refl 43783
law 44024
subst 43786 43782 43749 44023 44025
+ 43639 1
+ 375 43186
= 44027 44028
spec 42970 42512 42971
spec 44029 43637 44030
subst 43746 43783 43750 44026 44031
subst 43746 43750 43700 43781 44032
refl 43742
law 44034
subst 43745 43741 43700 44033 44035
+ 43640 1
+ 386 44027
= 44037 44038
spec 42984 43291 42985
spec 44039 43637 44040
subst 43697 43742 43701 44036 44041
subst 43697 43701 43665 43740 44042
refl 43693
law 44044
subst 43696 43692 43665 44043 44045
+ 43641 1
+ 387 44037
= 44047 44048
+ 11600 1
= 44050 42623
all 44051
spec 23 391 2542
spec 44052 43292 44053
spec 44049 43637 44054
subst 43663 43693 43666 44046 44055
subst 43663 43666 43655 43691 44056
refl 43659
law 44058
subst 43662 43658 43655 44057 44059
+ 43642 1
+ 94 44047
= 44061 44062
spec 41599 43632 41600
spec 44063 43637 44064
subst 43654 43659 43656 44060 44065
subst 43654 43656 42493 43657 44066
refl 43650
law 44068
subst 43653 43649 42493 44067 44069
+ 43643 1
+ 5 44061
= 44071 44072
spec 23 1 2542
spec 22 43633 44074
spec 44073 43637 44075
subst 43648 43650 42494 44070 44076
+ 43634 2284
+ 43643 42479
= 44079 44071
= 42479 1
+ 42505 43034
+ 17 41623
+ 42512 44083
= 44084 1
+ 387 42504
+ 94 44086
+ 5 44087
+ 375 44088
+ 390 42511
+ 391 44090
+ 17 44091
+ 371 44092
= 44093 1
+ 375 44087
+ 5 44095
+ 371 44091
+ 17 44097
= 44098 25
= 44097 1
+ 375 44086
+ 94 44101
+ 371 44090
+ 391 44103
= 44104 2082
spec 43366 42504 43367
refl 44102
law 44107
subst 44105 44101 43635 44106 44108
+ 371 2082
+ 391 664
= 44110 44111
spec 42763 94 42764
spec 44112 44086 44113
subst 44100 44102 43636 44109 44114
refl 44096
law 44116
subst 44099 44095 43636 44115 44117
spec 43375 44087 43376
subst 44094 44096 43637 44118 44119
+ 42504 43034
+ 375 44121
+ 42511 44083
+ 371 44123
= 44124 664
= 44123 1
+ 387 689
+ 94 44127
+ 5 44128
+ 374 44129
+ 390 691
+ 391 44131
+ 17 44132
+ 370 44133
= 44134 1
+ 374 44128
+ 5 44136
+ 370 44132
+ 17 44138
= 44139 25
= 44138 1
+ 374 44127
+ 94 44142
+ 370 44131
+ 391 44144
= 44145 2082
spec 43415 689 43416
refl 44143
law 44148
subst 44146 44142 44086 44147 44149
spec 43597 44127 43598
subst 44141 44143 44087 44150 44151
refl 44137
law 44153
subst 44140 44136 44087 44152 44154
spec 43424 44128 43425
subst 44135 44137 44088 44155 44156
+ 689 43034
+ 374 44158
+ 691 44083
+ 370 44160
= 44161 42817
= 44160 1
+ 689 41514
+ 5 44164
+ 691 41623
+ 17 44166
= 44167 25
= 44166 1
+ 689 387
+ 94 44170
+ 691 390
+ 391 44172
= 44173 2082
spec 43446 387 43447
refl 44171
law 44176
subst 44174 44170 44127 44175 44177
+ 691 2082
+ 391 42885
= 44179 44180
spec 42891 94 42892
spec 44181 387 44182
subst 44169 44171 44128 44178 44183
refl 44165
law 44185
subst 44168 44164 44128 44184 44186
spec 43463 41514 43464
subst 44163 44165 44129 44187 44188
refl 44159
law 44190
subst 44162 44158 44129 44189 44191
spec 42936 43034 42942
subst 44126 44159 44130 44192 44193
subst 44126 44130 44088 44157 44194
refl 44122
law 44196
subst 44125 44121 44088 44195 44197
spec 42951 43034 42957
subst 44085 44122 44089 44198 44199
subst 44085 44089 43637 44120 44200
+ 42505 2246
+ 42512 393
= 44203 42949
= 393 1
+ 41623 17
= 44206 1
+ 94 2289
spec 43278 387 43279
+ 391 2084
= 44210 2082
spec 12094 5 41689
refl 43209
law 44213
subst 44211 2085 2289 44212 44214
spec 41696 5 41701
subst 44207 43209 44208 44215 44216
subst 44207 44208 43034 44209 44217
= 393 42
refl 2246
law 44220
subst 44219 506 41514 41706 44221
subst 44205 43203 43034 44218 44222
refl 44202
law 44224
subst 44204 2246 43034 44223 44225
+ 1 393
= 42479 44227
= 2292 1
+ 42504 375
= 43229 1
+ 374 2244
= 43239 42817
refl 44232
law 44234
subst 44233 2244 43519 43552 44235
spec 42936 375 42942
subst 44231 44232 43525 44236 44237
subst 44231 43525 42505 43533 44238
= 2292 43580
refl 2283
law 44241
subst 44240 2282 42504 43611 44242
subst 44229 44230 42505 44239 44243
refl 2284
law 44245
subst 44228 2283 42505 44244 44246
subst 44081 44202 44082 44226 44247
subst 44081 44082 43637 44201 44248
refl 44078
law 44250
subst 44080 2284 43637 44249 44251
+ 1 42479
= 42480 44253
= 42478 1
+ 17 43644
+ 391 386
+ 1 44257
+ 44256 44258
+ 386 42523
+ 94 44260
+ 387 375
+ 5 44262
+ 44261 44263
= 44264 1
+ 1 43632
+ 17 44266
spec 42533 43632 43206
+ 43644 44258
+ 17 44269
+ 44260 44263
+ 94 44271
= 44272 95
= 44271 1
+ 391 43291
+ 1 44275
+ 390 44276
+ 387 43639
+ 5 44278
+ 386 44279
= 44280 1
+ 390 44275
+ 1 44282
+ 386 44278
+ 5 44284
= 44285 8
spec 42657 43291 42663
refl 44283
law 44288
subst 44286 44282 43632 44287 44289
spec 42606 44275 42677
subst 44281 44283 44266 44290 44291
+ 42512 44258
+ 390 44293
+ 42523 44263
+ 386 44295
= 44296 11599
= 44295 1
+ 391 43340
+ 1 44299
+ 371 44300
+ 375 42522
+ 387 44302
+ 5 44303
+ 374 44304
= 44305 1
+ 371 44299
+ 1 44307
+ 374 44303
+ 5 44309
= 44310 8
= 44309 1
+ 391 43353
+ 374 44302
+ 387 44314
= 44315 635
+ 374 11633
+ 375 11697
= 44317 44318
spec 43060 386 43061
spec 44319 42511 44320
refl 44313
law 44322
subst 44316 43353 43291 44321 44323
spec 43059 43340 43062
subst 44312 44313 44275 44324 44325
refl 44308
law 44327
subst 44311 44307 44275 44326 44328
spec 42762 44299 43076
subst 44306 44308 44276 44329 44330
+ 42511 44258
+ 371 44332
+ 42522 44263
+ 374 44334
= 44335 11697
= 44334 1
+ 391 43389
+ 1 44338
+ 370 44339
+ 375 686
+ 387 44341
+ 5 44342
+ 689 44343
= 44344 1
+ 370 44338
+ 1 44346
+ 689 44342
+ 5 44348
= 44349 8
= 44348 1
+ 391 43402
+ 689 44341
+ 387 44353
= 44354 635
+ 689 11633
+ 375 42821
= 44356 44357
spec 43108 386 43109
spec 44358 691 44359
refl 44352
law 44361
subst 44355 43402 43340 44360 44362
spec 43107 43389 43110
subst 44351 44352 44299 44363 44364
refl 44347
law 44366
subst 44350 44346 44299 44365 44367
spec 42823 44338 43124
subst 44345 44347 44300 44368 44369
+ 691 44258
+ 370 44371
+ 686 44263
+ 689 44373
= 44374 42821
= 44373 1
+ 691 44257
+ 1 44377
+ 686 44262
+ 5 44379
= 44380 8
= 44379 1
+ 391 43442
+ 686 375
+ 387 44384
= 44385 635
spec 43145 386 43146
refl 44383
law 44388
subst 44386 43442 43389 44387 44389
+ 686 635
+ 387 7871
= 44391 44392
spec 43157 391 43158
spec 44393 386 44394
subst 44382 44383 44338 44390 44395
refl 44378
law 44397
subst 44381 44377 44338 44396 44398
spec 42890 44257 43165
subst 44376 44378 44339 44399 44400
refl 44372
law 44402
subst 44375 44371 44339 44401 44403
spec 43173 44258 43179
subst 44337 44372 44340 44404 44405
subst 44337 44340 44300 44370 44406
refl 44333
law 44408
subst 44336 44332 44300 44407 44409
spec 43188 44258 43194
subst 44298 44333 44301 44410 44411
subst 44298 44301 44276 44331 44412
refl 44294
law 44414
subst 44297 44293 44276 44413 44415
+ 44260 1
+ 386 43186
= 44417 44418
spec 42984 42512 42985
spec 44419 44258 44420
subst 44274 44294 44277 44416 44421
subst 44274 44277 44266 44292 44422
refl 44270
law 44424
subst 44273 44269 44266 44423 44425
+ 44261 1
+ 94 44417
= 44427 44428
spec 41599 43644 41600
spec 44429 44258 44430
subst 44265 44270 44267 44426 44431
subst 44265 44267 43634 44268 44432
+ 44256 2280
+ 44261 42477
= 44435 44427
+ 2289 1
= 44437 41681
spec 22 391 44074
spec 44438 386 44439
refl 44434
law 44441
subst 44436 2280 44258 44440 44442
+ 1 42477
= 42478 44444
= 42476 1
+ 17 42511
+ 390 371
+ 44447 44448
+ 94 42522
+ 386 374
+ 44450 44451
= 44452 1
+ 42511 44448
+ 17 44454
+ 42522 44451
+ 94 44456
= 44457 95
= 44456 1
+ 390 43232
+ 370 44460
+ 374 686
+ 386 44462
+ 689 44463
= 44464 1
+ 390 43233
+ 689 44462
+ 386 44467
= 44468 11599
refl 44466
law 44470
subst 44469 43233 42512 43238 44471
+ 689 11599
+ 386 42821
= 44473 44474
spec 43108 390 43109
spec 44475 43232 44476
subst 44465 44466 43644 44472 44477
+ 691 44448
+ 370 44479
+ 686 44451
+ 689 44481
= 44482 42821
= 44481 1
+ 390 2255
+ 386 43240
= 44486 11599
refl 44485
law 44488
subst 44487 2255 43232 43243 44489
+ 686 11599
+ 386 7871
= 44491 44492
spec 43157 390 43158
spec 44493 371 44494
subst 44484 44485 44460 44490 44495
refl 44480
law 44497
subst 44483 44479 44460 44496 44498
spec 43173 44448 43179
subst 44459 44480 44461 44499 44500
subst 44459 44461 43644 44478 44501
refl 44455
law 44503
subst 44458 44454 43644 44502 44504
+ 44450 1
+ 94 43171
= 44506 44507
spec 41599 42511 41600
spec 44508 44448 44509
subst 44453 44455 44256 44505 44510
+ 44447 2277
+ 44450 647
= 44513 44506
= 11697 43250
spec 15 371 2542
spec 44515 390 44516
refl 44512
law 44518
subst 44514 2277 44448 44517 44519
+ 1 647
= 42476 44521
= 42475 1
+ 42511 17
+ 42522 94
= 44525 1
+ 17 691
+ 370 44527
spec 43117 691 43118
+ 370 11725
+ 686 94
+ 689 44531
= 44532 42821
spec 43145 17 43146
refl 44530
law 44535
subst 44533 11725 44527 44534 44536
spec 43173 17 43179
subst 44526 44530 44528 44537 44538
subst 44526 44528 44447 44529 44539
= 42475 775
refl 2276
law 44542
subst 44541 2275 42511 43252 44543
subst 44523 44524 44447 44540 44544
refl 2278
law 44546
subst 44522 2276 44447 44545 44547
subst 44446 44512 44449 44520 44548
subst 44446 44449 44256 44511 44549
refl 2281
law 44551
subst 44445 2278 44256 44550 44552
subst 44255 44434 44259 44443 44553
subst 44255 44259 43634 44433 44554
refl 2285
law 44556
subst 44254 2281 43634 44555 44557
subst 42481 44078 43638 44252 44558
subst 42481 43638 42494 44077 44559
subst 42481 42494 2294 43631 44560
gen 44561
gen 44562
gen 44563
gen 44564
gen 44565
gen 44566
gen 44567
gen 44568
gen 44569
gen 44570
gen 44571
gen 44572
gen 44573
gen 44574
mp 2309 42473 44575
intro 44576
+ 376 387
+ 2130 44578
+ 2252 689
+ 44579 44580
+ 2256 393
+ 44581 44582
= 44583 1
+ 493 390
+ 43961 44585
+ 508 370
+ 44586 44587
+ 43240 375
+ 44589 2246
+ 44588 44590
= 1 44591
= 44591 1
+ 370 689
+ 374 44594
+ 375 44595
+ 390 44596
+ 387 44597
+ 94 44598
+ 5 44599
+ 386 43232
+ 391 44601
+ 17 44602
+ 1 44603
+ 44600 44604
+ 386 42788
+ 390 44606
+ 391 44607
+ 17 44608
+ 375 44462
+ 387 44610
+ 94 44611
+ 5 44612
+ 44609 44613
= 44614 1
+ 44599 44604
+ 5 44616
+ 44608 44613
+ 17 44618
= 44619 25
= 44618 1
+ 44598 44604
+ 94 44622
+ 44607 44613
+ 391 44624
= 44625 2082
= 44624 1
+ 44597 44604
+ 387 44628
+ 44606 44613
+ 390 44630
= 44631 3925
= 44630 1
+ 44596 44604
+ 390 44634
+ 42788 44613
+ 386 44636
= 44637 11599
= 44636 1
+ 386 42485
+ 391 44640
+ 17 44641
+ 1 44642
+ 375 44643
+ 375 42550
+ 387 44645
+ 94 44646
+ 5 44647
+ 371 44648
= 44649 1
+ 375 44642
+ 1 44651
+ 371 44647
+ 5 44653
= 44654 8
= 44653 1
+ 375 44641
+ 17 44657
+ 371 44646
+ 94 44659
= 44660 95
= 44659 1
+ 375 44640
+ 391 44663
+ 371 44645
+ 387 44665
= 44666 635
+ 371 11633
+ 375 664
= 44668 44669
spec 42763 386 42764
spec 44670 42485 44671
refl 44664
law 44673
subst 44667 44663 42487 44672 44674
spec 42759 44640 42765
subst 44662 44664 42635 44675 44676
refl 44658
law 44678
subst 44661 44657 42635 44677 44679
spec 42772 44641 42773
subst 44656 44658 42636 44680 44681
refl 44652
law 44683
subst 44655 44651 42636 44682 44684
spec 42711 44642 42779
subst 44650 44652 42637 44685 44686
+ 44595 44604
+ 375 44688
+ 42483 44613
+ 371 44690
= 44691 664
= 44690 1
+ 391 44606
+ 17 44694
+ 1 44695
+ 374 44696
+ 375 42793
+ 387 44698
+ 94 44699
+ 5 44700
+ 370 44701
= 44702 1
+ 374 44695
+ 1 44704
+ 370 44700
+ 5 44706
= 44707 8
= 44706 1
+ 374 44694
+ 17 44710
+ 370 44699
+ 94 44712
= 44713 95
= 44712 1
+ 374 44606
+ 391 44716
+ 370 44698
+ 387 44718
= 44719 635
= 44718 1
+ 386 42811
+ 375 42813
= 44723 11633
refl 44722
law 44725
subst 44724 42811 42485 42827 44726
spec 43539 42788 43540
subst 44721 44722 44640 44727 44728
refl 44717
law 44730
subst 44720 44716 44640 44729 44731
spec 42833 44606 42834
subst 44715 44717 44641 44732 44733
refl 44711
law 44735
subst 44714 44710 44641 44734 44736
spec 42842 44694 42843
subst 44709 44711 44642 44737 44738
refl 44705
law 44740
subst 44708 44704 44642 44739 44741
spec 42851 44695 42852
subst 44703 44705 44643 44742 44743
+ 44594 44604
+ 374 44745
+ 42482 44613
+ 370 44747
= 44748 42817
= 44747 1
+ 371 42482
+ 386 44751
+ 391 44752
+ 17 44753
+ 1 44754
+ 370 44755
+ 374 42547
+ 375 44757
+ 387 44758
+ 94 44759
+ 5 44760
+ 689 44761
= 44762 1
+ 370 44754
+ 1 44764
+ 689 44760
+ 5 44766
= 44767 8
= 44766 1
+ 370 44753
+ 17 44770
+ 689 44759
+ 94 44772
= 44773 95
= 44772 1
+ 370 44752
+ 391 44776
+ 689 44758
+ 387 44778
= 44779 635
= 44778 1
+ 370 44751
+ 386 44782
+ 689 44757
+ 375 44784
= 44785 11633
spec 43236 42482 43237
refl 44783
law 44788
subst 44786 44782 42788 44787 44789
spec 44358 44751 44359
subst 44781 44783 44606 44790 44791
refl 44777
law 44793
subst 44780 44776 44606 44792 44794
spec 43107 44752 43110
subst 44775 44777 44694 44795 44796
refl 44771
law 44798
subst 44774 44770 44694 44797 44799
spec 43117 44753 43118
subst 44769 44771 44695 44800 44801
refl 44765
law 44803
subst 44768 44764 44695 44802 44804
spec 42823 44754 43124
subst 44763 44765 44696 44805 44806
+ 689 44604
+ 370 44808
+ 691 44613
+ 689 44810
= 44811 42821
= 44810 1
+ 689 44603
+ 1 44814
+ 691 44612
+ 5 44816
= 44817 8
= 44816 1
+ 689 44602
+ 17 44820
+ 691 44611
+ 94 44822
= 44823 95
= 44822 1
+ 689 44601
+ 391 44826
+ 691 44610
+ 387 44828
= 44829 635
= 44828 1
+ 689 43232
+ 386 44832
+ 691 44462
+ 375 44834
= 44835 11633
spec 42900 691 42901
refl 44833
law 44838
subst 44836 44832 44751 44837 44839
spec 43558 43232 43559
subst 44831 44833 44752 44840 44841
refl 44827
law 44843
subst 44830 44826 44752 44842 44844
spec 42909 44601 42910
subst 44825 44827 44753 44845 44846
refl 44821
law 44848
subst 44824 44820 44753 44847 44849
spec 42918 44602 42919
subst 44819 44821 44754 44850 44851
refl 44815
law 44853
subst 44818 44814 44754 44852 44854
spec 42927 44603 42928
subst 44813 44815 44755 44855 44856
refl 44809
law 44858
subst 44812 44808 44755 44857 44859
+ 42482 1
= 44861 42886
spec 43177 689 43178
spec 44862 44604 44863
subst 44750 44809 44756 44860 44864
subst 44750 44756 44696 44807 44865
refl 44746
law 44867
subst 44749 44745 44696 44866 44868
+ 42483 1
+ 370 44861
= 44870 44871
spec 42940 44594 42941
spec 44872 44604 44873
subst 44693 44746 44697 44869 44874
subst 44693 44697 44643 44744 44875
refl 44689
law 44877
subst 44692 44688 44643 44876 44878
+ 42788 1
+ 371 44870
= 44880 44881
spec 42955 44595 42956
spec 44882 44604 44883
subst 44639 44689 44644 44879 44884
subst 44639 44644 42637 44687 44885
refl 44635
law 44887
subst 44638 44634 42637 44886 44888
+ 44606 1
+ 386 44880
= 44890 44891
spec 42984 44596 42985
spec 44892 44604 44893
subst 44633 44635 42638 44889 44894
subst 44633 42638 42583 42679 44895
refl 44629
law 44897
subst 44632 44628 42583 44896 44898
+ 44607 1
+ 390 44890
= 44900 44901
spec 42998 44597 42999
spec 44902 44604 44903
subst 44627 44629 42584 44899 44904
subst 44627 42584 42545 42628 44905
refl 44623
law 44907
subst 44626 44622 42545 44906 44908
+ 44608 1
+ 391 44900
= 44910 44911
spec 41699 44598 41700
spec 44912 44604 44913
subst 44621 44623 42546 44909 44914
subst 44621 42546 42529 42574 44915
refl 44617
law 44917
subst 44620 44616 42529 44916 44918
+ 44609 1
+ 17 44910
= 44920 44921
spec 43022 44599 43023
spec 44922 44604 44923
subst 44615 44617 42530 44919 44924
subst 44615 42530 42494 42537 44925
+ 44600 2258
+ 44609 44590
= 44928 44920
= 44590 1
+ 44601 43032
+ 44610 43034
= 44932 1
+ 391 43232
+ 17 44934
+ 1 44935
+ 386 44936
+ 387 44462
+ 94 44938
+ 5 44939
+ 375 44940
= 44941 1
+ 386 44935
+ 1 44943
+ 375 44939
+ 5 44945
= 44946 8
= 44945 1
+ 386 44934
+ 17 44949
+ 375 44938
+ 94 44951
= 44952 95
spec 42708 43232 42714
refl 44950
law 44955
subst 44953 44949 44602 44954 44956
spec 42721 44934 42722
subst 44948 44950 44603 44957 44958
refl 44944
law 44960
subst 44947 44943 44603 44959 44961
spec 42660 44935 42728
subst 44942 44944 44604 44962 44963
+ 43232 43032
+ 386 44965
+ 44462 43034
+ 375 44967
= 44968 11633
= 44967 1
+ 371 43087
+ 374 43091
= 44972 1
+ 371 43086
+ 1 44974
+ 374 43090
+ 5 44976
= 44977 8
= 44976 1
+ 371 43085
+ 17 44980
+ 374 43089
+ 94 44982
= 44983 95
spec 43059 691 43062
refl 44981
law 44986
subst 44984 44980 44934 44985 44987
spec 43069 43085 43070
subst 44979 44981 44935 44988 44989
refl 44975
law 44991
subst 44978 44974 44935 44990 44992
spec 42762 43086 43076
subst 44973 44975 44936 44993 44994
+ 371 43127
+ 374 43129
= 44997 11697
refl 44996
law 44999
subst 44998 43127 43087 43167 45000
+ 44462 1
+ 374 7871
= 45002 45003
spec 43192 691 43193
spec 45004 43032 45005
subst 44970 44996 44971 45001 45006
subst 44970 44971 44936 44995 45007
refl 44966
law 45009
subst 44969 44965 44936 45008 45010
+ 44610 1
+ 375 45002
= 45012 45013
spec 42970 43232 42971
spec 45014 43032 45015
subst 44933 44966 44937 45011 45016
subst 44933 44937 44604 44964 45017
+ 44601 2257
+ 44610 2246
= 45020 45012
refl 45019
law 45022
subst 45021 2257 43032 43222 45023
= 44590 43226
= 44589 1
+ 43232 386
+ 44462 375
= 45028 1
+ 371 43389
spec 44319 691 44320
+ 371 43442
+ 374 44384
= 45033 11697
refl 45032
law 45035
subst 45034 43442 43389 44387 45036
spec 45004 386 45005
subst 45029 45032 45030 45037 45038
subst 45029 45030 44601 45031 45039
+ 1 375
= 44589 45041
refl 2256
law 45043
subst 45042 2255 43232 43243 45044
subst 45026 45027 44601 45040 45045
refl 2258
law 45047
subst 45025 2256 44601 45046 45048
subst 44930 45019 44931 45024 45049
subst 44930 44931 44604 45018 45050
refl 44927
law 45052
subst 44929 2258 44604 45051 45053
+ 1 44590
= 44591 45055
= 44588 1
+ 375 44594
+ 390 45058
+ 387 45059
+ 94 374
+ 5 45061
+ 45060 45062
+ 390 44752
+ 391 370
+ 17 45065
+ 45064 45066
= 45067 1
+ 94 44597
+ 5 45069
+ 387 45070
+ 390 44695
= 45072 1
+ 387 45069
+ 5 45074
+ 390 44694
+ 17 45076
= 45077 25
+ 390 2082
= 45079 41695
spec 42607 94 42608
spec 45080 44597 45081
refl 45075
law 45083
subst 45078 45074 44599 45082 45084
+ 390 25
= 45086 43499
spec 42607 5 42608
spec 45087 45069 45088
subst 45073 45075 44600 45085 45089
+ 45059 45062
+ 387 45091
+ 44752 45066
+ 390 45093
= 45094 3925
= 45093 1
+ 94 44596
+ 5 45097
+ 390 45098
+ 386 42790
= 45100 1
+ 390 45097
+ 5 45102
+ 386 42789
+ 17 45104
= 45105 25
spec 43728 44596 43729
refl 45103
law 45108
subst 45106 45102 45069 45107 45109
spec 43737 45097 43738
subst 45101 45103 45070 45110 45111
+ 45058 45062
+ 390 45113
+ 44751 45066
+ 386 45115
= 45116 11599
= 45115 1
+ 94 44595
+ 5 45119
+ 375 45120
+ 391 42483
+ 17 45122
+ 371 45123
= 45124 1
+ 375 45119
+ 5 45126
+ 371 45122
+ 17 45128
= 45129 25
spec 44112 44595 44113
refl 45127
law 45132
subst 45130 45126 45097 45131 45133
spec 43375 45119 43376
subst 45125 45127 45098 45134 45135
+ 44594 45062
+ 375 45137
+ 42482 45066
+ 371 45139
= 45140 664
= 45139 1
+ 5 43509
+ 370 45143
+ 689 43038
= 45145 1
+ 370 43509
+ 5 45147
+ 689 43037
+ 17 45149
= 45150 25
= 45149 1
+ 370 42504
+ 94 45153
+ 391 42879
= 45155 2082
spec 43892 689 43893
refl 45154
law 45158
subst 45156 45153 44595 45157 45159
spec 43918 42504 43919
subst 45152 45154 45119 45160 45161
refl 45148
law 45163
subst 45151 45147 45119 45162 45164
spec 43927 43509 43928
subst 45146 45148 45120 45165 45166
+ 689 45062
+ 370 45168
+ 691 45066
+ 689 45170
= 45171 42821
= 45170 1
+ 689 45061
+ 5 45174
+ 691 45065
+ 17 45176
= 45177 25
= 45176 1
+ 94 2282
+ 391 2275
= 45181 2082
refl 45180
law 45183
subst 45182 2282 42504 43611 45184
spec 44181 374 44182
subst 45179 45180 43509 45185 45186
refl 45175
law 45188
subst 45178 45174 43509 45187 45189
spec 43463 45061 43464
subst 45173 45175 45143 45190 45191
refl 45169
law 45193
subst 45172 45168 45143 45192 45194
spec 44862 45062 44863
subst 45142 45169 45144 45195 45196
subst 45142 45144 45120 45167 45197
refl 45138
law 45199
subst 45141 45137 45120 45198 45200
+ 44751 1
+ 371 44861
= 45202 45203
spec 42955 44594 42956
spec 45204 45062 45205
subst 45118 45138 45121 45201 45206
subst 45118 45121 45098 45136 45207
refl 45114
law 45209
subst 45117 45113 45098 45208 45210
+ 44752 1
+ 386 45202
= 45212 45213
spec 42984 45058 42985
spec 45214 45062 45215
subst 45096 45114 45099 45211 45216
subst 45096 45099 45070 45112 45217
refl 45092
law 45219
subst 45095 45091 45070 45218 45220
+ 45064 1
+ 390 45212
= 45222 45223
spec 42998 45059 42999
spec 45224 45062 45225
subst 45068 45092 45071 45221 45226
subst 45068 45071 44600 45090 45227
+ 45060 2253
+ 45064 44587
= 45230 45222
= 44587 1
+ 5 94
+ 45233 374
= 43202 43208
spec 43022 94 43023
spec 45235 374 45236
+ 1 370
= 44587 45238
spec 38967 5 38968
refl 2253
law 45241
subst 45239 2252 45233 45240 45242
subst 45232 45234 45062 45237 45243
refl 45229
law 45245
subst 45231 2253 45062 45244 45246
+ 1 44587
= 44588 45248
= 44586 1
+ 390 375
+ 387 45251
+ 44594 45252
+ 386 371
+ 390 45254
+ 42482 45255
= 45256 1
+ 390 43519
+ 387 45258
+ 370 45259
+ 390 44601
+ 689 45261
= 45262 1
+ 370 45258
+ 387 45264
+ 390 44826
= 45266 3925
= 44826 1
+ 370 43519
+ 390 45269
= 44833 11599
spec 43900 689 43901
refl 45270
law 45273
subst 45271 45269 45058 45272 45274
spec 44475 43519 44476
subst 45268 45270 45059 45275 45276
refl 45265
law 45278
subst 45267 45264 45059 45277 45279
spec 43909 45258 43910
subst 45263 45265 45060 45280 45281
+ 689 45252
+ 370 45283
+ 691 45255
+ 689 45285
= 45286 42821
= 45285 1
+ 689 45251
+ 387 45289
+ 691 45254
+ 390 45291
= 45292 3925
= 45291 1
+ 390 2244
+ 386 2255
= 45296 11599
refl 45295
law 45298
subst 45297 2244 43519 43552 45299
+ 691 11599
+ 386 42885
= 45301 45302
spec 42891 390 42892
spec 45303 375 45304
subst 45294 45295 45258 45300 45305
refl 45290
law 45307
subst 45293 45289 45258 45306 45308
spec 43454 45251 43455
subst 45288 45290 45259 45309 45310
refl 45284
law 45312
subst 45287 45283 45259 45311 45313
spec 44862 45252 44863
subst 45257 45284 45260 45314 45315
subst 45257 45260 45060 45282 45316
+ 44594 2250
+ 42482 44585
= 45319 44861
= 44585 1
+ 45251 387
+ 45254 390
= 45323 1
+ 390 44262
spec 43720 375 43721
+ 390 650
+ 386 2277
= 45328 11599
spec 43581 387 43582
refl 45327
law 45331
subst 45329 650 44262 45330 45332
+ 45254 1
= 45334 43357
spec 42984 375 42985
spec 45335 387 45336
subst 45324 45327 45325 45333 45337
subst 45324 45325 45252 45326 45338
= 44585 12093
spec 43581 390 43582
refl 2250
law 45342
subst 45340 495 45251 45341 45343
subst 45321 45322 45252 45339 45344
refl 45318
law 45346
subst 45320 2250 45252 45345 45347
+ 1 44585
= 44586 45349
spec 43446 370 43447
refl 2251
law 45352
subst 45350 2249 44594 45351 45353
subst 45250 45318 45253 45348 45354
subst 45250 45253 45060 45317 45355
refl 2254
law 45357
subst 45249 2251 45060 45356 45358
subst 45057 45229 45063 45247 45359
subst 45057 45063 44600 45228 45360
refl 2259
law 45362
subst 45056 2254 44600 45361 45363
subst 44593 44927 44605 45054 45364
subst 44593 44605 42494 44926 45365
subst 44592 2259 42494 45366 45363
+ 374 42511
+ 371 45368
+ 386 45369
+ 391 45370
+ 17 45371
+ 1 45372
+ 94 45259
+ 5 45374
+ 45373 45375
+ 370 42522
+ 374 45377
+ 375 45378
+ 387 45379
+ 94 45380
+ 5 45381
+ 391 45261
+ 17 45383
+ 45382 45384
= 45385 1
+ 45372 45375
+ 1 45387
+ 45381 45384
+ 5 45389
= 45390 8
= 45389 1
+ 45371 45375
+ 17 45393
+ 45380 45384
+ 94 45395
= 45396 95
= 45395 1
+ 45370 45375
+ 391 45399
+ 45379 45384
+ 387 45401
= 45402 635
= 45401 1
+ 390 42486
+ 387 45405
+ 94 45406
+ 5 45407
+ 386 45408
+ 386 42551
+ 390 45410
+ 391 45411
+ 17 45412
+ 375 45413
= 45414 1
+ 386 45407
+ 5 45416
+ 375 45412
+ 17 45418
= 45419 25
= 45418 1
+ 386 45406
+ 94 45422
+ 375 45411
+ 391 45424
= 45425 2082
= 45424 1
+ 386 45405
+ 387 45428
+ 375 45410
+ 390 45430
= 45431 3925
spec 43309 42486 43310
refl 45429
law 45434
subst 45432 45428 42488 45433 45435
spec 43317 45405 43318
subst 45427 45429 42489 45436 45437
refl 45423
law 45439
subst 45426 45422 42489 45438 45440
spec 43773 45406 43774
subst 45421 45423 43664 45441 45442
refl 45417
law 45444
subst 45420 45416 43664 45443 45445
spec 43326 45407 43327
subst 45415 45417 43665 45446 45447
+ 45369 45375
+ 386 45449
+ 45378 45384
+ 375 45451
= 45452 11633
= 45451 1
+ 390 43788
+ 387 45455
+ 94 45456
+ 5 45457
+ 371 45458
+ 386 43793
+ 390 45460
+ 391 45461
+ 17 45462
+ 374 45463
= 45464 1
+ 371 45457
+ 5 45466
+ 374 45462
+ 17 45468
= 45469 25
= 45468 1
+ 371 45456
+ 94 45472
+ 374 45461
+ 391 45474
= 45475 2082
= 45474 1
+ 371 45455
+ 387 45478
+ 374 45460
+ 390 45480
= 45481 3925
= 45480 1
+ 390 43811
+ 386 43813
= 45485 11599
refl 45484
law 45487
subst 45486 43811 42486 43820 45488
+ 374 11599
+ 386 11697
= 45490 45491
spec 43060 390 43061
spec 45492 43788 45493
subst 45483 45484 45405 45489 45494
refl 45479
law 45496
subst 45482 45478 45405 45495 45497
spec 43826 45455 43827
subst 45477 45479 45406 45498 45499
refl 45473
law 45501
subst 45476 45472 45406 45500 45502
spec 43835 45456 43836
subst 45471 45473 45407 45503 45504
refl 45467
law 45506
subst 45470 45466 45407 45505 45507
spec 43844 45457 43845
subst 45465 45467 45408 45508 45509
+ 45368 45375
+ 371 45511
+ 45377 45384
+ 374 45513
= 45514 11697
= 45513 1
+ 375 42483
+ 390 45517
+ 387 45518
+ 94 45519
+ 5 45520
+ 374 45521
+ 371 42548
+ 386 45523
+ 390 45524
+ 391 45525
+ 17 45526
+ 370 45527
= 45528 1
+ 374 45520
+ 5 45530
+ 370 45526
+ 17 45532
= 45533 25
= 45532 1
+ 374 45519
+ 94 45536
+ 370 45525
+ 391 45538
= 45539 2082
= 45538 1
+ 374 45518
+ 387 45542
+ 370 45524
+ 390 45544
= 45545 3925
= 45544 1
+ 374 45517
+ 390 45548
+ 370 45523
+ 386 45550
= 45551 11599
spec 43531 42483 43532
refl 45549
law 45554
subst 45552 45548 43788 45553 45555
spec 43407 45517 43408
subst 45547 45549 45455 45556 45557
refl 45543
law 45559
subst 45546 45542 45455 45558 45560
spec 43415 45518 43416
subst 45541 45543 45456 45561 45562
refl 45537
law 45564
subst 45540 45536 45456 45563 45565
spec 43597 45519 43598
subst 45535 45537 45457 45566 45567
refl 45531
law 45569
subst 45534 45530 45457 45568 45570
spec 43424 45520 43425
subst 45529 45531 45458 45571 45572
+ 42511 45375
+ 374 45574
+ 42522 45384
+ 370 45576
= 45577 42817
= 45576 1
+ 375 42482
+ 390 45580
+ 387 45581
+ 94 45582
+ 5 45583
+ 370 45584
+ 371 42547
+ 386 45586
+ 390 45587
+ 391 45588
+ 17 45589
+ 689 45590
= 45591 1
+ 370 45583
+ 5 45593
+ 689 45589
+ 17 45595
= 45596 25
= 45595 1
+ 370 45582
+ 94 45599
+ 689 45588
+ 391 45601
= 45602 2082
= 45601 1
+ 370 45581
+ 387 45605
+ 689 45587
+ 390 45607
= 45608 3925
= 45607 1
+ 370 45580
+ 390 45611
+ 689 45586
+ 386 45613
= 45614 11599
spec 43900 42482 43901
refl 45612
law 45617
subst 45615 45611 45517 45616 45618
spec 44475 45580 44476
subst 45610 45612 45518 45619 45620
refl 45606
law 45622
subst 45609 45605 45518 45621 45623
spec 43909 45581 43910
subst 45604 45606 45519 45624 45625
refl 45600
law 45627
subst 45603 45599 45519 45626 45628
spec 43918 45582 43919
subst 45598 45600 45520 45629 45630
refl 45594
law 45632
subst 45597 45593 45520 45631 45633
spec 43927 45583 43928
subst 45592 45594 45521 45634 45635
+ 691 45375
+ 370 45637
+ 686 45384
+ 689 45639
= 45640 42821
= 45639 1
+ 691 45374
+ 5 45643
+ 686 45383
+ 17 45645
= 45646 25
= 45645 1
+ 691 45259
+ 94 45649
+ 686 45261
+ 391 45651
= 45652 2082
= 45651 1
+ 691 45258
+ 387 45655
+ 686 44601
+ 390 45657
= 45658 3925
= 45657 1
+ 691 43519
+ 390 45661
+ 686 43232
+ 386 45663
= 45664 11599
= 45663 1
+ 375 43961
+ 371 43963
= 45668 664
refl 45667
law 45670
subst 45669 43961 42482 43966 45671
spec 43981 689 43982
subst 45666 45667 45580 45672 45673
refl 45662
law 45675
subst 45665 45661 45580 45674 45676
spec 44493 43519 44494
subst 45660 45662 45581 45677 45678
refl 45656
law 45680
subst 45659 45655 45581 45679 45681
spec 43990 45258 43991
subst 45654 45656 45582 45682 45683
refl 45650
law 45685
subst 45653 45649 45582 45684 45686
spec 43999 45259 44000
subst 45648 45650 45583 45687 45688
refl 45644
law 45690
subst 45647 45643 45583 45689 45691
spec 44008 45374 44009
subst 45642 45644 45584 45692 45693
refl 45638
law 45695
subst 45641 45637 45584 45694 45696
spec 43173 45375 43179
subst 45579 45638 45585 45697 45698
subst 45579 45585 45521 45636 45699
refl 45575
law 45701
subst 45578 45574 45521 45700 45702
+ 45377 1
+ 370 43171
= 45704 45705
spec 42940 42511 42941
spec 45706 45375 45707
subst 45516 45575 45522 45703 45708
subst 45516 45522 45458 45573 45709
refl 45512
law 45711
subst 45515 45511 45458 45710 45712
+ 45378 1
+ 374 45704
= 45714 45715
spec 43192 45368 43193
spec 45716 45375 45717
subst 45454 45512 45459 45713 45718
subst 45454 45459 45408 45510 45719
refl 45450
law 45721
subst 45453 45449 45408 45720 45722
+ 45379 1
+ 375 45714
= 45724 45725
spec 42970 45369 42971
spec 45726 45375 45727
subst 45404 45450 45409 45723 45728
subst 45404 45409 43665 45448 45729
refl 45400
law 45731
subst 45403 45399 43665 45730 45732
+ 45380 1
+ 387 45724
= 45734 45735
spec 44052 45370 44053
spec 45736 45375 45737
subst 45398 45400 43666 45733 45738
subst 45398 43666 43655 43691 45739
refl 45394
law 45741
subst 45397 45393 43655 45740 45742
+ 45381 1
+ 94 45734
= 45744 45745
spec 41599 45371 41600
spec 45746 45375 45747
subst 45392 45394 43656 45743 45748
subst 45392 43656 42493 43657 45749
refl 45388
law 45751
subst 45391 45387 42493 45750 45752
+ 45382 1
+ 5 45744
= 45754 45755
spec 22 45372 44074
spec 45756 45375 45757
subst 45386 45388 42494 45753 45758
+ 45373 2247
+ 45382 44582
= 45761 45754
= 44582 1
+ 45258 43034
+ 44601 44083
= 45765 1
+ 387 43519
+ 94 45767
+ 5 45768
+ 390 45769
+ 391 44460
+ 17 45771
+ 386 45772
= 45773 1
+ 390 45768
+ 5 45775
+ 386 45771
+ 17 45777
= 45778 25
= 45777 1
+ 390 45767
+ 94 45781
+ 386 44460
+ 391 45783
= 45784 2082
spec 43720 43519 43721
refl 45782
law 45787
subst 45785 45781 45259 45786 45788
spec 43728 45767 43729
subst 45780 45782 45374 45789 45790
refl 45776
law 45792
subst 45779 45775 45374 45791 45793
spec 43737 45768 43738
subst 45774 45776 45375 45794 45795
+ 43519 43034
+ 390 45797
+ 43232 44083
+ 386 45799
= 45800 11599
= 45799 1
+ 375 44129
+ 371 44133
= 45804 1
+ 375 44128
+ 5 45806
+ 371 44132
+ 17 45808
= 45809 25
= 45808 1
+ 375 44127
+ 94 45812
+ 371 44131
+ 391 45814
= 45815 2082
spec 43366 689 43367
refl 45813
law 45818
subst 45816 45812 45767 45817 45819
spec 44112 44127 44113
subst 45811 45813 45768 45820 45821
refl 45807
law 45823
subst 45810 45806 45768 45822 45824
spec 43375 44128 43376
subst 45805 45807 45769 45825 45826
+ 375 44158
+ 371 44160
= 45829 664
refl 45828
law 45831
subst 45830 44158 44129 44189 45832
+ 43232 1
+ 371 42885
= 45834 45835
spec 42955 689 42956
spec 45836 43034 45837
subst 45802 45828 45803 45833 45838
subst 45802 45803 45769 45827 45839
refl 45798
law 45841
subst 45801 45797 45769 45840 45842
+ 44601 1
+ 386 45834
= 45844 45845
spec 42984 43519 42985
spec 45846 43034 45847
subst 45766 45798 45770 45843 45848
subst 45766 45770 45375 45796 45849
+ 45258 2246
+ 44601 393
= 45852 45844
refl 45851
law 45854
subst 45853 2246 43034 44223 45855
= 44582 44227
= 2256 1
+ 43519 390
= 45027 1
+ 375 43385
spec 43358 689 43359
+ 375 43440
= 45032 664
refl 45863
law 45865
subst 45864 43440 43385 43448 45866
spec 45836 390 45837
subst 45860 45863 45861 45867 45868
subst 45860 45861 45258 45862 45869
+ 1 386
= 2256 45871
refl 2245
law 45873
subst 45872 2244 43519 43552 45874
subst 45858 45859 45258 45870 45875
refl 2247
law 45877
subst 45857 2245 45258 45876 45878
subst 45763 45851 45764 45856 45879
subst 45763 45764 45375 45850 45880
refl 45760
law 45882
subst 45762 2247 45375 45881 45883
+ 1 44582
= 44583 45885
= 44581 1
+ 374 691
+ 371 45888
+ 386 45889
+ 391 45890
+ 17 370
+ 1 45892
+ 45891 45893
+ 370 686
+ 374 45895
+ 375 45896
+ 387 45897
+ 5 43593
+ 45898 45899
= 45900 1
+ 17 45370
+ 1 45902
+ 391 45903
+ 94 45379
+ 5 45905
+ 387 45906
= 45907 1
+ 391 45902
+ 1 45909
+ 387 45905
+ 5 45911
= 45912 8
+ 387 95
= 45914 41595
spec 43679 17 43680
spec 45915 45370 45916
refl 45910
law 45918
subst 45913 45909 45372 45917 45919
spec 43679 1 43680
spec 41682 45902 45921
subst 45908 45910 45373 45920 45922
+ 45890 45893
+ 391 45924
+ 45897 45899
+ 387 45926
= 45927 635
= 45926 1
+ 17 45369
+ 1 45930
+ 386 45931
+ 94 45378
+ 5 45933
+ 375 45934
= 45935 1
+ 386 45930
+ 1 45937
+ 375 45933
+ 5 45939
= 45940 8
spec 42721 45369 42722
refl 45938
law 45943
subst 45941 45937 45902 45942 45944
spec 42660 45930 42728
subst 45936 45938 45903 45945 45946
+ 45889 45893
+ 386 45948
+ 45896 45899
+ 375 45950
= 45951 11633
= 45950 1
+ 17 45368
+ 1 45954
+ 371 45955
+ 94 45377
+ 5 45957
+ 374 45958
= 45959 1
+ 371 45954
+ 1 45961
+ 374 45957
+ 5 45963
= 45964 8
spec 43069 45368 43070
refl 45962
law 45967
subst 45965 45961 45930 45966 45968
spec 42762 45954 43076
subst 45960 45962 45931 45969 45970
+ 45888 45893
+ 371 45972
+ 45895 45899
+ 374 45974
= 45975 11697
= 45974 1
+ 1 44447
+ 374 45978
+ 5 44450
+ 370 45980
= 45981 1
+ 374 44447
+ 1 45983
+ 370 44450
+ 5 45985
= 45986 8
spec 42842 42511 42843
refl 45984
law 45989
subst 45987 45983 45954 45988 45990
spec 42851 44447 42852
subst 45982 45984 45955 45991 45992
+ 691 45893
+ 374 45994
+ 686 45899
+ 370 45996
= 45997 42817
= 45996 1
+ 691 45892
+ 1 46000
+ 686 43593
+ 5 46002
= 46003 8
= 46002 1
+ 17 2275
+ 94 42474
= 46007 95
refl 46006
law 46009
subst 46008 2275 42511 43252 46010
spec 43153 370 43159
subst 46005 46006 44447 46011 46012
refl 46001
law 46014
subst 46004 46000 44447 46013 46015
spec 42890 45892 43165
subst 45999 46001 45978 46016 46017
refl 45995
law 46019
subst 45998 45994 45978 46018 46020
+ 45895 1
= 46022 43971
spec 42940 691 42941
spec 46023 45893 46024
subst 45977 45995 45979 46021 46025
subst 45977 45979 45955 45993 46026
refl 45973
law 46028
subst 45976 45972 45955 46027 46029
+ 45896 1
+ 374 46022
= 46031 46032
spec 43192 45888 43193
spec 46033 45893 46034
subst 45953 45973 45956 46030 46035
subst 45953 45956 45931 45971 46036
refl 45949
law 46038
subst 45952 45948 45931 46037 46039
+ 45897 1
+ 375 46031
= 46041 46042
spec 42970 45889 42971
spec 46043 45893 46044
subst 45929 45949 45932 46040 46045
subst 45929 45932 45903 45947 46046
refl 45925
law 46048
subst 45928 45924 45903 46047 46049
+ 45898 1
+ 387 46041
= 46051 46052
spec 44052 45890 44053
spec 46053 45893 46054
subst 45901 45925 45904 46050 46055
subst 45901 45904 45373 45923 46056
+ 45891 2242
+ 45898 44580
= 46059 46051
= 44580 1
+ 42 370
+ 45233 1
= 46063 42532
spec 22 17 44074
spec 46064 370 46065
+ 1 689
= 44580 46067
spec 38924 1 38925
refl 2242
law 46070
subst 46068 25 42 46069 46071
subst 46061 46062 45893 46066 46072
refl 46058
law 46074
subst 46060 2242 45893 46073 46075
+ 1 44580
= 44581 46077
= 44579 1
+ 391 45254
+ 45888 46080
+ 375 374
+ 387 46082
+ 45895 46083
= 46084 1
+ 374 44602
+ 370 44611
= 46087 1
+ 374 44601
+ 391 46089
+ 370 44610
+ 387 46091
= 46092 635
= 46091 1
+ 374 43232
+ 386 46095
+ 370 44462
+ 375 46097
= 46098 11633
spec 42819 691 42826
refl 46096
law 46101
subst 46099 46095 45889 46100 46102
spec 43539 43232 43540
subst 46094 46096 45890 46103 46104
refl 46090
law 46106
subst 46093 46089 45890 46105 46107
spec 42833 44601 42834
subst 46088 46090 45891 46108 46109
+ 691 46080
+ 374 46111
+ 686 46083
+ 370 46113
= 46114 42817
= 46113 1
+ 391 45291
+ 686 46082
+ 387 46118
= 46119 635
= 46118 1
+ 375 43240
= 46122 11633
refl 45296
law 46124
subst 46123 2255 43232 43243 46125
+ 686 11633
+ 375 7871
= 46127 46128
spec 43157 386 43158
spec 46129 371 46130
subst 46121 45296 44601 46126 46131
refl 46117
law 46133
subst 46120 45291 44601 46132 46134
spec 44393 45254 44394
subst 46116 46117 44602 46135 46136
refl 46112
law 46138
subst 46115 46111 44602 46137 46139
spec 46023 46080 46024
subst 46085 46112 46086 46140 46141
subst 46085 46086 45891 46110 46142
+ 45888 2240
+ 45895 44578
= 46145 46022
= 44578 1
+ 45254 391
+ 46082 387
= 46149 1
+ 391 371
+ 386 46151
spec 42708 371 42714
+ 386 649
+ 374 387
+ 375 46155
= 46156 11633
spec 44515 391 44516
refl 46154
law 46159
subst 46157 649 46151 46158 46160
+ 46082 1
= 46162 44318
spec 42970 371 42971
spec 46163 391 46164
subst 46150 46154 46152 46161 46165
subst 46150 46152 46080 46153 46166
= 44578 786
spec 44515 386 44516
refl 2240
law 46170
subst 46168 493 45254 46169 46171
subst 46147 46148 46080 46167 46172
refl 46144
law 46174
subst 46146 2240 46080 46173 46175
+ 1 44578
= 44579 46177
spec 43145 374 43146
refl 2241
law 46180
subst 46178 2239 45888 46179 46181
subst 46079 46144 46081 46176 46182
subst 46079 46081 45891 46143 46183
refl 2243
law 46185
subst 46078 2241 45891 46184 46186
subst 45887 46058 45894 46076 46187
subst 45887 45894 45373 46057 46188
refl 2248
law 46190
subst 45886 2243 45373 46189 46191
subst 44584 45760 45376 45884 46192
subst 44584 45376 42494 45759 46193
subst 44584 42494 2259 45367 46194
gen 46195
gen 46196
gen 46197
gen 46198
gen 46199
gen 46200
gen 46201
gen 46202
gen 46203
gen 46204
gen 46205
gen 46206
gen 46207
gen 46208
mp 2274 44577 46209
intro 46210
+ 495 94
* 46212 17
+ 388 391
* 46214 5
+ 46213 46215
+ 12885 12872
+ 46217 39279
+ 46216 46218
= 46219 1
+ 18475 19115
+ 18474 46221
+ 19114 46222
+ 39704 46223
+ 39592 46224
+ 18473 46225
+ 18619 46226
+ 18572 46227
+ 18472 46228
+ 24683 46229
+ 23895 46230
* 46214 17
* 46212 5
+ 46232 46233
+ 12880 12876
+ 46235 39281
+ 46234 46236
= 1 46237
= 46237 1
+ 19114 18475
+ 39704 46240
+ 18473 46241
+ 18572 46242
+ 23895 46243
+ 18474 19115
+ 39592 46245
+ 18619 46246
+ 18472 46247
+ 24683 46248
+ 46244 46249
+ 18476 18485
+ 19116 46251
+ 843 46252
+ 18475 46253
+ 39704 46254
+ 18484 857
+ 39595 46256
+ 19115 46257
+ 18474 46258
+ 19114 46259
+ 46255 46260
= 46261 1
+ 46243 46249
+ 23895 46263
+ 46254 46260
+ 39704 46265
= 46266 39771
= 46265 1
+ 18472 46227
+ 24683 46269
+ 18572 46270
+ 18485 857
+ 18484 46272
+ 18476 46273
+ 19116 46274
+ 39595 46275
+ 843 46276
+ 19115 46277
+ 18474 46278
+ 19114 46279
+ 18475 46280
= 46281 1
+ 18572 46269
+ 24683 46283
+ 18475 46279
+ 19114 46285
= 46286 39660
spec 38992 46227 38998
refl 46284
law 46289
subst 46287 46283 46229 46288 46290
+ 18475 39660
+ 19114 19428
= 46292 46293
spec 38996 24683 38997
spec 46294 46269 46295
subst 46282 46284 46230 46291 46296
+ 46242 46249
+ 18572 46298
+ 46253 46260
+ 18475 46300
= 46301 19428
= 46300 1
+ 18619 46225
+ 18472 46304
+ 24683 46305
+ 18473 46306
+ 19115 46276
+ 18474 46308
+ 19114 46309
+ 843 46310
= 46311 1
+ 18473 46305
+ 24683 46313
+ 843 46309
+ 19114 46315
= 46316 39660
= 46315 1
+ 18473 46304
+ 18472 46319
+ 843 46308
+ 18474 46321
= 46322 18818
spec 41733 46225 41734
refl 46320
law 46325
subst 46323 46319 46227 46324 46326
spec 18838 46304 18845
subst 46318 46320 46269 46327 46328
refl 46314
law 46330
subst 46317 46313 46269 46329 46331
+ 843 39660
+ 19114 18781
= 46333 46334
spec 18843 24683 18844
spec 46335 46305 46336
subst 46312 46314 46270 46332 46337
+ 46241 46249
+ 18473 46339
+ 46252 46260
+ 843 46341
= 46342 18781
= 46341 1
+ 39592 46223
+ 18619 46345
+ 18472 46346
+ 24683 46347
+ 39704 46348
+ 39595 46274
+ 19115 46350
+ 18474 46351
+ 19114 46352
+ 19116 46353
= 46354 1
+ 39704 46347
+ 24683 46356
+ 19116 46352
+ 19114 46358
= 46359 39660
= 46358 1
+ 39704 46346
+ 18472 46362
+ 19116 46351
+ 18474 46364
= 46365 18818
= 46364 1
+ 39704 46345
+ 18619 46368
+ 19116 46350
+ 19115 46370
= 46371 19393
+ 19116 39670
+ 39595 39781
= 46373 46374
+ 19117 8
+ 5 19259
= 46376 46377
all 46378
spec 34 39704 2542
spec 46379 39592 46380
spec 46375 46223 46381
refl 46369
law 46383
subst 46372 46368 46225 46382 46384
+ 19116 19393
+ 19115 39781
= 46386 46387
spec 46379 18619 46380
spec 46388 46345 46389
subst 46367 46369 46304 46385 46390
refl 46363
law 46392
subst 46366 46362 46304 46391 46393
+ 19116 18818
+ 18474 39781
= 46395 46396
spec 46379 18472 46380
spec 46397 46346 46398
subst 46361 46363 46305 46394 46399
refl 46357
law 46401
subst 46360 46356 46305 46400 46402
+ 19116 39660
+ 19114 39781
= 46404 46405
spec 46379 24683 46380
spec 46406 46347 46407
subst 46355 46357 46306 46403 46408
+ 46240 46249
+ 39704 46410
+ 46251 46260
+ 19116 46412
= 46413 39781
= 46412 1
+ 39592 46222
+ 18619 46416
+ 18472 46417
+ 24683 46418
+ 19114 46419
+ 39595 46273
+ 19115 46421
+ 18474 46422
+ 19114 46423
+ 18476 46424
= 46425 1
+ 19114 46418
+ 24683 46427
+ 18476 46423
+ 19114 46429
= 46430 39660
= 46429 1
+ 19114 46417
+ 18472 46433
+ 18476 46422
+ 18474 46435
= 46436 18818
= 46435 1
+ 19114 46416
+ 18619 46439
+ 18476 46421
+ 19115 46441
= 46442 19393
+ 18476 39670
+ 39595 19346
= 46444 46445
spec 39014 39592 39015
spec 46446 46222 46447
refl 46440
law 46449
subst 46443 46439 46345 46448 46450
+ 18476 19393
+ 19115 19346
= 46452 46453
spec 39014 18619 39015
spec 46454 46416 46455
subst 46438 46440 46346 46451 46456
refl 46434
law 46458
subst 46437 46433 46346 46457 46459
spec 39010 46417 39016
subst 46432 46434 46347 46460 46461
refl 46428
law 46463
subst 46431 46427 46347 46462 46464
+ 18476 39660
+ 19114 19346
= 46466 46467
spec 39014 24683 39015
spec 46468 46418 46469
subst 46426 46428 46348 46465 46470
+ 18475 46249
+ 19114 46472
+ 18485 46260
+ 18476 46474
= 46475 19346
= 46474 1
+ 18475 46248
+ 24683 46478
+ 18485 46259
+ 19114 46480
= 46481 39660
= 46480 1
+ 18475 46247
+ 18472 46484
+ 18485 46258
+ 18474 46486
= 46487 18818
= 46486 1
+ 18475 46246
+ 18619 46490
+ 18485 46257
+ 19115 46492
= 46493 19393
= 46492 1
+ 18475 46245
+ 39592 46496
+ 18485 46256
+ 39595 46498
= 46499 39670
spec 18867 19115 18874
refl 46497
law 46502
subst 46500 46496 46222 46501 46503
+ 18485 39670
+ 39595 18696
= 46505 46506
spec 18872 39592 18873
spec 46507 46245 46508
subst 46495 46497 46416 46504 46509
refl 46491
law 46511
subst 46494 46490 46416 46510 46512
spec 41746 46246 41747
subst 46489 46491 46417 46513 46514
refl 46485
law 46516
subst 46488 46484 46417 46515 46517
spec 18881 46247 18882
subst 46483 46485 46418 46518 46519
refl 46479
law 46521
subst 46482 46478 46418 46520 46522
+ 18485 39660
+ 19114 18696
= 46524 46525
spec 18872 24683 18873
spec 46526 46248 46527
subst 46477 46479 46419 46523 46528
refl 46473
law 46530
subst 46476 46472 46419 46529 46531
+ 46251 1
+ 18476 18696
= 46533 46534
spec 39116 18475 39117
spec 46535 46249 46536
subst 46415 46473 46420 46532 46537
subst 46415 46420 46348 46471 46538
refl 46411
law 46540
subst 46414 46410 46348 46539 46541
+ 46252 1
+ 19116 46533
= 46543 46544
+ 19117 5
+ 46546 1
= 46547 46376
all 46548
spec 23 39704 2542
spec 46549 46240 46550
spec 46545 46249 46551
subst 46344 46411 46349 46542 46552
subst 46344 46349 46306 46409 46553
refl 46340
law 46555
subst 46343 46339 46306 46554 46556
+ 46253 1
+ 843 46543
= 46558 46559
spec 18995 46241 18996
spec 46560 46249 46561
subst 46303 46340 46307 46557 46562
subst 46303 46307 46270 46338 46563
refl 46299
law 46565
subst 46302 46298 46270 46564 46566
+ 46254 1
+ 18475 46558
= 46568 46569
spec 39131 46242 39132
spec 46570 46249 46571
subst 46268 46299 46271 46567 46572
subst 46268 46271 46230 46297 46573
refl 46264
law 46575
subst 46267 46263 46230 46574 46576
+ 46255 1
+ 39704 46568
= 46578 46579
+ 19116 5
+ 46581 1
+ 19116 8
= 46582 46583
all 46584
spec 23 23895 2542
spec 46585 46243 46586
spec 46580 46249 46587
subst 46262 46264 46231 46577 46588
+ 46244 2228
+ 46255 46236
= 46591 46578
= 46236 1
+ 18619 46245
+ 18472 46594
+ 46595 39593
+ 19115 46256
+ 18474 46597
+ 46598 39596
= 46599 1
+ 24683 46247
+ 18472 46601
+ 18474 39660
+ 19114 18818
= 46603 46604
+ 5 18733
= 38828 46606
all 46607
spec 34 18472 2542
spec 46608 24683 46609
spec 46605 46247 46610
+ 46594 39593
+ 18472 46612
+ 46597 39596
+ 18474 46614
= 46615 18818
= 46614 1
+ 24683 46246
+ 18619 46618
+ 19115 39660
+ 19114 19393
= 46620 46621
spec 19452 24683 19453
spec 46622 46246 46623
+ 46245 39593
+ 18619 46625
+ 46256 39596
+ 19115 46627
= 46628 19393
= 46627 1
+ 39592 19115
+ 24683 46631
+ 18474 46632
+ 39595 857
+ 19114 46634
+ 18484 46635
= 46636 1
+ 18474 46631
+ 24683 46638
+ 18484 46634
+ 19114 46640
= 46641 39660
+ 18484 39670
+ 39595 18733
= 46643 46644
spec 38697 39592 38698
spec 46645 19115 46646
refl 46639
law 46648
subst 46642 46638 46246 46647 46649
+ 18484 39660
+ 19114 18733
= 46651 46652
spec 38697 24683 38698
spec 46653 46631 46654
subst 46637 46639 46618 46650 46655
+ 19115 39593
+ 18474 46657
+ 857 39596
+ 18484 46659
= 46660 18733
= 46659 1
+ 19115 39592
+ 24683 46663
+ 857 39595
+ 19114 46665
= 46666 39660
spec 19675 39592 19676
refl 46664
law 46669
subst 46667 46663 46631 46668 46670
+ 857 39660
+ 19114 19311
= 46672 46673
spec 19481 24683 19482
spec 46674 39592 46675
subst 46662 46664 46632 46671 46676
refl 46658
law 46678
subst 46661 46657 46632 46677 46679
+ 46256 1
+ 18484 19311
= 46681 46682
spec 38814 19115 38815
spec 46683 39593 46684
subst 46630 46658 46633 46680 46685
subst 46630 46633 46618 46656 46686
refl 46626
law 46688
subst 46629 46625 46618 46687 46689
+ 46597 1
+ 19115 46681
= 46691 46692
spec 19602 46245 19603
spec 46693 39593 46694
subst 46617 46626 46619 46690 46695
subst 46617 46619 46601 46624 46696
refl 46613
law 46698
subst 46616 46612 46601 46697 46699
+ 46598 1
+ 18474 46691
= 46701 46702
spec 38830 46594 38831
spec 46703 39593 46704
subst 46600 46613 46602 46700 46705
subst 46600 46602 46249 46611 46706
+ 46595 2099
+ 46598 39281
= 46709 46701
refl 46708
law 46711
subst 46710 2099 39593 39693 46712
+ 1 39281
= 46236 46714
= 46235 1
+ 19638 18828
+ 19640 18831
= 46718 1
+ 18472 46245
+ 18619 46720
+ 19115 18818
+ 18474 19393
= 46722 46723
spec 19452 18472 19453
spec 46724 46245 46725
+ 19115 18828
+ 18619 46727
+ 857 18831
+ 19115 46729
= 46730 19393
= 46729 1
+ 19115 18474
+ 18472 46733
+ 857 18484
+ 18474 46735
= 46736 18818
spec 19675 18474 19676
refl 46734
law 46739
subst 46737 46733 46245 46738 46740
+ 857 18818
+ 18474 19311
= 46742 46743
spec 19481 18472 19482
spec 46744 18474 46745
subst 46732 46734 46720 46741 46746
refl 46728
law 46748
subst 46731 46727 46720 46747 46749
spec 19643 18828 19644
subst 46719 46728 46721 46750 46751
subst 46719 46721 46595 46726 46752
+ 19638 1964
+ 19640 12876
= 46755 19641
refl 46754
law 46757
subst 46756 1964 18828 19028 46758
= 46235 19032
refl 2227
law 46761
subst 46760 1970 19638 19692 46762
subst 46716 46754 46717 46759 46763
subst 46716 46717 46595 46753 46764
refl 2228
law 46766
subst 46715 2227 46595 46765 46767
subst 46593 46708 46596 46713 46768
subst 46593 46596 46249 46707 46769
refl 46590
law 46771
subst 46592 2228 46249 46770 46772
+ 1 46236
= 46237 46774
= 46234 1
+ 18572 18473
+ 23895 46777
+ 46241 46778
+ 18475 843
+ 39704 46780
+ 46252 46781
= 46782 1
+ 18473 46240
+ 18572 46784
+ 23895 46785
+ 39704 46786
+ 843 46251
+ 18475 46788
+ 39704 46789
+ 19116 46790
= 46791 1
+ 39704 46785
+ 23895 46793
+ 19116 46789
+ 39704 46795
= 46796 39771
= 46795 1
+ 39704 46784
+ 18572 46799
+ 19116 46788
+ 18475 46801
= 46802 19428
+ 19116 18781
+ 843 39781
= 46804 46805
spec 46379 18473 46380
spec 46806 46240 46807
refl 46800
law 46809
subst 46803 46799 46242 46808 46810
+ 19116 19428
+ 18475 39781
= 46812 46813
spec 46379 18572 46380
spec 46814 46784 46815
subst 46798 46800 46243 46811 46816
refl 46794
law 46818
subst 46797 46793 46243 46817 46819
+ 19116 39771
+ 39704 39781
= 46821 46822
spec 46379 23895 46380
spec 46823 46785 46824
subst 46792 46794 46244 46820 46825
+ 46240 46778
+ 39704 46827
+ 46251 46781
+ 19116 46829
= 46830 39781
= 46829 1
+ 18572 19035
+ 23895 46833
+ 19114 46834
+ 18475 19037
+ 39704 46836
+ 18476 46837
= 46838 1
+ 19114 46833
+ 23895 46840
+ 18476 46836
+ 39704 46842
= 46843 39771
= 46842 1
+ 19114 19035
+ 18572 46846
+ 18476 19037
+ 18475 46848
= 46849 19428
+ 18476 18781
+ 843 19346
= 46851 46852
spec 39014 18473 39015
spec 46853 18475 46854
refl 46847
law 46856
subst 46850 46846 46784 46855 46857
+ 18476 19428
+ 18475 19346
= 46859 46860
spec 39014 18572 39015
spec 46861 19035 46862
subst 46845 46847 46785 46858 46863
refl 46841
law 46865
subst 46844 46840 46785 46864 46866
+ 18476 39771
+ 39704 19346
= 46868 46869
spec 39014 23895 39015
spec 46870 46833 46871
subst 46839 46841 46786 46867 46872
+ 18475 46778
+ 19114 46874
+ 18485 46781
+ 18476 46876
= 46877 19346
= 46876 1
+ 18475 46777
+ 23895 46880
+ 18485 46780
+ 39704 46882
= 46883 39771
= 46882 1
+ 18572 19070
+ 18485 843
+ 18475 46887
= 46888 19428
refl 46886
law 46890
subst 46889 19070 19035 19074 46891
+ 18485 19428
+ 18475 18696
= 46893 46894
spec 18872 18572 18873
spec 46895 18473 46896
subst 46885 46886 46833 46892 46897
refl 46881
law 46899
subst 46884 46880 46833 46898 46900
+ 18485 39771
+ 39704 18696
= 46902 46903
spec 18872 23895 18873
spec 46904 46777 46905
subst 46879 46881 46834 46901 46906
refl 46875
law 46908
subst 46878 46874 46834 46907 46909
spec 46535 46778 46536
subst 46832 46875 46835 46910 46911
subst 46832 46835 46786 46873 46912
refl 46828
law 46914
subst 46831 46827 46786 46913 46915
spec 46545 46778 46551
subst 46783 46828 46787 46916 46917
subst 46783 46787 46244 46826 46918
+ 46241 2225
+ 46252 46233
= 46921 46543
= 46233 1
+ 387 386
+ 17 46924
* 46925 1
+ 94 45251
* 46927 5
= 46928 1
* 46924 1
+ 67 46930
* 45251 5
+ 2101 46932
= 46933 1
+ 23895 46930
+ 39704 46932
= 46936 39771
= 46932 1
+ 1958 1978
+ 1977 1902
= 46940 1
+ 18572 1978
+ 18475 1902
= 46943 19428
refl 46942
law 46945
subst 46944 1978 18473 19080 46946
= 46940 19084
refl 46939
law 46949
subst 46948 1958 18572 19620 46950
subst 46941 46942 46777 46947 46951
* 45251 1
+ 1969 1895
= 46953 46954
* 11634 1
+ 1978 56
= 46956 46957
all 46958
spec 77 387 2542
spec 46959 386 46960
spec 46955 1 46961
subst 46938 46939 46777 46952 46962
refl 46935
law 46964
subst 46937 46930 46777 46963 46965
+ 1 46932
= 46933 46967
refl 46931
law 46969
subst 46968 67 23895 39789 46970
subst 46934 46935 46778 46966 46971
* 46927 1
+ 2098 46953
= 46973 46974
* 636 1
+ 1963 56
= 46976 46977
all 46978
spec 77 17 2542
spec 46979 46924 46980
spec 46975 1 46981
subst 46929 46931 46778 46972 46982
= 46233 61
= 46212 1
+ 46924 17
+ 45251 94
= 46987 1
+ 387 783
spec 42616 386 42617
+ 387 655
+ 390 3955
= 46992 3925
= 11633 45041
spec 15 386 2542
spec 46994 17 46995
refl 46991
law 46997
subst 46993 655 783 46996 46998
+ 45251 1
= 47000 43316
spec 42998 386 42999
spec 47001 17 47002
subst 46988 46991 46989 46999 47003
subst 46988 46989 46925 46990 47004
= 46212 775
spec 46994 387 46995
refl 2216
law 47008
subst 47006 388 46924 47007 47009
subst 46985 46986 46925 47005 47010
refl 2225
law 47012
subst 46984 2216 46925 47011 47013
subst 46923 46926 46778 46983 47014
refl 46920
law 47016
subst 46922 2225 46778 47015 47017
+ 1 46233
= 46234 47019
= 46232 1
+ 94 41623
* 47022 5
+ 391 46924
* 47024 17
= 47025 1
* 41623 5
+ 2101 47027
* 46924 17
+ 1972 47029
= 47030 1
+ 39704 47027
+ 19116 47029
= 47033 39781
= 47029 1
+ 1957 1977
+ 1981 458
= 47037 1
+ 19114 1977
+ 18476 458
= 47040 19346
refl 47039
law 47042
subst 47041 1977 18475 19088 47043
+ 1 458
= 47037 47045
refl 47036
law 47047
subst 47046 1957 19114 19626 47048
subst 47038 47039 46240 47044 47049
= 46930 46939
* 11600 1
+ 1969 56
= 47052 47053
all 47054
spec 77 391 2542
spec 47055 390 47056
spec 47051 5 47057
subst 47035 47036 46240 47050 47058
refl 47032
law 47060
subst 47034 47027 46240 47059 47061
+ 1 47029
= 47030 47063
refl 47028
law 47065
subst 47064 2101 39704 39795 47066
subst 47031 47032 46241 47062 47067
* 47024 1
+ 1963 46930
= 47069 47070
* 2085 1
+ 1958 56
= 47072 47073
all 47074
spec 77 94 2542
spec 47075 41623 47076
spec 47071 5 47077
subst 47026 47028 46241 47068 47078
= 46232 23895
= 46214 1
+ 41623 94
+ 46924 391
= 47083 1
+ 391 782
spec 43678 390 43681
+ 391 656
+ 387 2078
= 47088 635
= 11599 45871
spec 15 390 2542
spec 47090 94 47091
refl 47087
law 47093
subst 47089 656 782 47092 47094
+ 46924 1
= 47096 42656
spec 44052 390 44053
spec 47097 94 47098
subst 47084 47087 47085 47095 47099
subst 47084 47085 47022 47086 47100
= 46214 2279
spec 47090 391 47091
refl 2218
law 47104
subst 47102 392 41623 47103 47105
subst 47081 47082 47022 47101 47106
refl 2224
law 47108
subst 47080 2218 47022 47107 47109
subst 47021 47023 46241 47079 47110
refl 2226
law 47112
subst 47020 2224 46241 47111 47113
subst 46776 46920 46779 47018 47114
subst 46776 46779 46244 46919 47115
refl 2229
law 47117
subst 46775 2226 46244 47116 47118
subst 46239 46590 46250 46773 47119
subst 46239 46250 46231 46589 47120
subst 46238 2229 46231 47121 47118
+ 46249 46244
+ 46260 46255
= 47124 1
+ 23895 46229
+ 24683 47126
+ 19114 39771
+ 39704 39660
= 47128 47129
+ 18476 8
+ 5 19346
= 47131 47132
all 47133
spec 34 24683 2542
spec 47134 23895 47135
spec 47130 46229 47136
+ 46248 46244
+ 24683 47138
+ 46259 46255
+ 19114 47140
= 47141 39660
= 47140 1
+ 23895 46228
+ 18472 47144
+ 18474 39771
+ 39704 18818
= 47146 47147
spec 46608 23895 46609
spec 47148 46228 47149
+ 46247 46244
+ 18472 47151
+ 46258 46255
+ 18474 47153
= 47154 18818
= 47153 1
+ 18572 46226
+ 23895 47157
+ 18619 47158
+ 18475 46277
+ 39704 47160
+ 19115 47161
= 47162 1
+ 18619 47157
+ 23895 47164
+ 19115 47160
+ 39704 47166
= 47167 39771
spec 19448 46226 19454
refl 47165
law 47170
subst 47168 47164 46228 47169 47171
+ 19115 39771
+ 39704 19393
= 47173 47174
spec 19452 23895 19453
spec 47175 47157 47176
subst 47163 47165 47144 47172 47177
+ 46246 46244
+ 18619 47179
+ 46257 46255
+ 19115 47181
= 47182 19393
= 47181 1
+ 18473 46224
+ 18572 47185
+ 23895 47186
+ 39592 47187
+ 843 46275
+ 18475 47189
+ 39704 47190
+ 39595 47191
= 47192 1
+ 39592 47186
+ 23895 47194
+ 39595 47190
+ 39704 47196
= 47197 39771
= 47196 1
+ 39592 47185
+ 18572 47200
+ 39595 47189
+ 18475 47202
= 47203 19428
+ 39595 18781
+ 843 39670
= 47205 47206
+ 18477 8
+ 18477 1
+ 5 47209
= 47208 47210
all 47211
spec 34 39592 2542
spec 47212 18473 47213
spec 47207 46224 47214
refl 47201
law 47216
subst 47204 47200 46226 47215 47217
+ 39595 19428
+ 18475 39670
= 47219 47220
spec 47212 18572 47213
spec 47221 47185 47222
subst 47199 47201 47157 47218 47223
refl 47195
law 47225
subst 47198 47194 47157 47224 47226
+ 39595 39771
+ 39704 39670
= 47228 47229
spec 47212 23895 47213
spec 47230 47186 47231
subst 47193 47195 47158 47227 47232
+ 46245 46244
+ 39592 47234
+ 46256 46255
+ 39595 47236
= 47237 39670
= 47236 1
+ 19114 46221
+ 39704 47240
+ 18473 47241
+ 18572 47242
+ 23895 47243
+ 18474 47244
+ 18476 46272
+ 19116 47246
+ 843 47247
+ 18475 47248
+ 39704 47249
+ 18484 47250
= 47251 1
+ 18474 47243
+ 23895 47253
+ 18484 47249
+ 39704 47255
= 47256 39771
= 47255 1
+ 18474 47242
+ 18572 47259
+ 18484 47248
+ 18475 47261
= 47262 19428
= 47261 1
+ 18474 47241
+ 18473 47265
+ 18484 47247
+ 843 47267
= 47268 18781
= 47267 1
+ 18474 47240
+ 39704 47271
+ 18484 47246
+ 19116 47273
= 47274 39781
spec 38693 46221 38699
refl 47272
law 47277
subst 47275 47271 46223 47276 47278
+ 18484 39781
+ 19116 18733
= 47280 47281
spec 38697 39704 38698
spec 47282 47240 47283
subst 47270 47272 46224 47279 47284
refl 47266
law 47286
subst 47269 47265 46224 47285 47287
+ 18484 18781
+ 843 18733
= 47289 47290
spec 38697 18473 38698
spec 47291 47241 47292
subst 47264 47266 47185 47288 47293
refl 47260
law 47295
subst 47263 47259 47185 47294 47296
spec 38706 47242 38707
subst 47258 47260 47186 47297 47298
refl 47254
law 47300
subst 47257 47253 47186 47299 47301
+ 18484 39771
+ 39704 18733
= 47303 47304
spec 38697 23895 38698
spec 47305 47243 47306
subst 47252 47254 47187 47302 47307
+ 19115 46244
+ 18474 47309
+ 857 46255
+ 18484 47311
= 47312 18733
= 47311 1
+ 19115 46243
+ 23895 47315
+ 857 46254
+ 39704 47317
= 47318 39771
= 47317 1
+ 19115 46242
+ 18572 47321
+ 857 46253
+ 18475 47323
= 47324 19428
= 47323 1
+ 19115 46241
+ 18473 47327
+ 857 46252
+ 843 47329
= 47330 18781
= 47329 1
+ 19115 46240
+ 39704 47333
+ 857 46251
+ 19116 47335
= 47336 39781
= 47335 1
+ 19115 18475
+ 19114 47339
+ 857 18485
+ 18476 47341
= 47342 19346
spec 19675 18475 19676
refl 47340
law 47345
subst 47343 47339 46221 47344 47346
spec 19476 18475 19483
subst 47338 47340 47240 47347 47348
refl 47334
law 47350
subst 47337 47333 47240 47349 47351
+ 857 39781
+ 19116 19311
= 47353 47354
spec 19481 39704 19482
spec 47355 46240 47356
subst 47332 47334 47241 47352 47357
refl 47328
law 47359
subst 47331 47327 47241 47358 47360
spec 40802 46241 40803
subst 47326 47328 47242 47361 47362
refl 47322
law 47364
subst 47325 47321 47242 47363 47365
spec 19490 46242 19491
subst 47320 47322 47243 47366 47367
refl 47316
law 47369
subst 47319 47315 47243 47368 47370
+ 857 39771
+ 39704 19311
= 47372 47373
spec 19481 23895 19482
spec 47374 46243 47375
subst 47314 47316 47244 47371 47376
refl 47310
law 47378
subst 47313 47309 47244 47377 47379
spec 46683 46244 46684
subst 47239 47310 47245 47380 47381
subst 47239 47245 47187 47308 47382
refl 47235
law 47384
subst 47238 47234 47187 47383 47385
+ 46257 1
+ 39595 46681
= 47387 47388
+ 18477 5
+ 47390 1
= 47391 47208
all 47392
spec 23 39592 2542
spec 47393 46245 47394
spec 47389 46244 47395
subst 47184 47235 47188 47386 47396
subst 47184 47188 47158 47233 47397
refl 47180
law 47399
subst 47183 47179 47158 47398 47400
+ 46258 1
+ 19115 47387
= 47402 47403
spec 19602 46246 19603
spec 47404 46244 47405
subst 47156 47180 47159 47401 47406
subst 47156 47159 47144 47178 47407
refl 47152
law 47409
subst 47155 47151 47144 47408 47410
+ 46259 1
+ 18474 47402
= 47412 47413
spec 38830 46247 38831
spec 47414 46244 47415
subst 47143 47152 47145 47411 47416
subst 47143 47145 47126 47150 47417
refl 47139
law 47419
subst 47142 47138 47126 47418 47420
+ 46260 1
+ 19114 47412
= 47422 47423
+ 18476 5
+ 47425 1
= 47426 47131
all 47427
spec 23 24683 2542
spec 47428 46248 47429
spec 47424 46244 47430
subst 47125 47139 47127 47421 47431
subst 47125 47127 46231 47137 47432
+ 46249 2222
+ 46260 46218
= 47435 47422
= 46218 1
+ 46785 39705
+ 46789 39707
= 47439 1
+ 23895 46242
+ 18572 47441
+ 18475 39771
+ 39704 19428
= 47443 47444
spec 38996 23895 38997
spec 47445 46242 47446
+ 46784 39705
+ 18572 47448
+ 46788 39707
+ 18475 47450
= 47451 19428
= 47450 1
+ 23895 46241
+ 18473 47454
+ 843 39771
+ 39704 18781
= 47456 47457
spec 18843 23895 18844
spec 47458 46241 47459
+ 46240 39705
+ 18473 47461
+ 46251 39707
+ 843 47463
= 47464 18781
= 47463 1
+ 39704 18475
+ 23895 47467
+ 19114 47468
+ 19116 18485
+ 39704 47470
+ 18476 47471
= 47472 1
+ 19114 47467
+ 23895 47474
+ 18476 47470
+ 39704 47476
= 47477 39771
+ 18476 39781
+ 19116 19346
= 47479 47480
spec 39014 39704 39015
spec 47481 18475 47482
refl 47475
law 47484
subst 47478 47474 46241 47483 47485
spec 46870 47467 46871
subst 47473 47475 47454 47486 47487
+ 18475 39705
+ 19114 47489
+ 18485 39707
+ 18476 47491
= 47492 19346
= 47491 1
+ 18475 39704
+ 23895 47495
+ 18485 19116
+ 39704 47497
= 47498 39771
spec 19072 39704 19073
refl 47496
law 47501
subst 47499 47495 47467 47500 47502
spec 46904 39704 46905
subst 47494 47496 47468 47503 47504
refl 47490
law 47506
subst 47493 47489 47468 47505 47507
spec 46535 39705 46536
subst 47466 47490 47469 47508 47509
subst 47466 47469 47454 47488 47510
refl 47462
law 47512
subst 47465 47461 47454 47511 47513
+ 46788 1
+ 843 46533
= 47515 47516
spec 18995 46240 18996
spec 47517 39705 47518
subst 47453 47462 47455 47514 47519
subst 47453 47455 47441 47460 47520
refl 47449
law 47522
subst 47452 47448 47441 47521 47523
+ 46789 1
+ 18475 47515
= 47525 47526
spec 39131 46784 39132
spec 47527 39705 47528
subst 47440 47449 47442 47524 47529
subst 47440 47442 46244 47447 47530
+ 46785 2102
+ 46789 39279
= 47533 47525
refl 47532
law 47535
subst 47534 2102 39705 39800 47536
+ 1 39279
= 46218 47538
= 46217 1
+ 19035 19438
+ 19037 19441
= 47542 1
+ 18572 46240
+ 18473 47544
+ 843 19428
+ 18475 18781
= 47546 47547
spec 18843 18572 18844
spec 47548 46240 47549
+ 18475 19438
+ 18473 47551
+ 18485 19441
+ 843 47553
= 47554 18781
= 47553 1
+ 18475 19114
+ 18572 47557
+ 18485 18476
+ 18475 47559
= 47560 19428
spec 19072 19114 19073
refl 47558
law 47563
subst 47561 47557 46240 47562 47564
spec 46895 19114 46896
subst 47556 47558 47544 47565 47566
refl 47552
law 47568
subst 47555 47551 47544 47567 47569
spec 19040 19438 19041
subst 47543 47552 47545 47570 47571
subst 47543 47545 46785 47550 47572
+ 19035 1959
+ 19037 12872
= 47575 19038
refl 47574
law 47577
subst 47576 1959 19438 19631 47578
= 46217 19635
refl 2221
law 47581
subst 47580 1979 19035 19093 47582
subst 47540 47574 47541 47579 47583
subst 47540 47541 46785 47573 47584
refl 2222
law 47586
subst 47539 2221 46785 47585 47587
subst 47437 47532 47438 47537 47588
subst 47437 47438 46244 47531 47589
refl 47434
law 47591
subst 47436 2222 46244 47590 47592
+ 1 46218
= 46219 47594
= 46216 1
+ 18472 18619
+ 24683 47597
+ 46246 47598
+ 19114 46245
+ 46257 47600
= 47601 1
+ 24683 46595
+ 39592 47603
+ 19114 46598
+ 39595 47605
= 47606 1
+ 39592 46595
+ 24683 47608
+ 39595 46598
+ 19114 47610
= 47611 39660
= 47610 1
+ 39592 46594
+ 18472 47614
+ 39595 46597
+ 18474 47616
= 47617 18818
+ 39595 19393
+ 19115 39670
= 47619 47620
spec 47212 18619 47213
spec 47621 46245 47622
refl 47615
law 47624
subst 47618 47614 46247 47623 47625
+ 39595 18818
+ 18474 39670
= 47627 47628
spec 47212 18472 47213
spec 47629 46594 47630
subst 47613 47615 46248 47626 47631
refl 47609
law 47633
subst 47612 47608 46248 47632 47634
+ 39595 39660
+ 19114 39670
= 47636 47637
spec 47212 24683 47213
spec 47638 46595 47639
subst 47607 47609 46249 47635 47640
+ 46245 47598
+ 39592 47642
+ 46256 47600
+ 39595 47644
= 47645 39670
= 47644 1
+ 18472 19638
+ 24683 47648
+ 18474 47649
+ 18474 19640
+ 19114 47651
+ 18484 47652
= 47653 1
+ 18474 47648
+ 24683 47655
+ 18484 47651
+ 19114 47657
= 47658 39660
= 47657 1
+ 18474 19638
+ 18472 47661
+ 18484 19640
+ 18474 47663
= 47664 18818
+ 18484 19393
+ 19115 18733
= 47666 47667
spec 38697 18619 38698
spec 47668 19115 47669
refl 47662
law 47671
subst 47665 47661 46594 47670 47672
+ 18484 18818
+ 18474 18733
= 47674 47675
spec 38697 18472 38698
spec 47676 19638 47677
subst 47660 47662 46595 47673 47678
refl 47656
law 47680
subst 47659 47655 46595 47679 47681
spec 46653 47648 46654
subst 47654 47656 47603 47682 47683
+ 19115 47598
+ 18474 47685
+ 857 47600
+ 18484 47687
= 47688 18733
= 47687 1
+ 19115 47597
+ 24683 47691
+ 857 46245
+ 19114 47693
= 47694 39660
= 47693 1
+ 18472 19673
+ 857 19115
+ 18474 47698
= 47699 18818
refl 47697
law 47701
subst 47700 19673 19638 19677 47702
spec 46744 18619 46745
subst 47696 47697 47648 47703 47704
refl 47692
law 47706
subst 47695 47691 47648 47705 47707
spec 46674 47597 46675
subst 47690 47692 47649 47708 47709
refl 47686
law 47711
subst 47689 47685 47649 47710 47712
spec 46683 47598 46684
subst 47647 47686 47650 47713 47714
subst 47647 47650 47603 47684 47715
refl 47643
law 47717
subst 47646 47642 47603 47716 47718
spec 47389 47598 47395
subst 47602 47643 47604 47719 47720
subst 47602 47604 46249 47641 47721
+ 46246 2219
+ 46257 46215
= 47724 47387
= 46215 1
* 47022 1
* 47024 5
= 47728 1
* 41623 1
+ 2098 47730
* 46924 5
+ 1957 47732
= 47733 1
+ 24683 47730
+ 19114 47732
= 47736 39660
= 47732 1
+ 1963 1969
+ 1962 1968
= 47740 1
+ 18472 1969
+ 18474 1968
= 47743 18818
refl 47742
law 47745
subst 47744 1969 18619 19681 47746
= 47740 19685
refl 47739
law 47749
subst 47748 1963 18472 19015 47750
subst 47741 47742 47597 47747 47751
spec 47051 1 47057
subst 47738 47739 47597 47752 47753
refl 47735
law 47755
subst 47737 47730 47597 47754 47756
+ 1 47732
= 47733 47758
refl 47731
law 47760
subst 47759 2098 24683 39680 47761
subst 47734 47735 47598 47757 47762
spec 47071 1 47077
subst 47729 47731 47598 47763 47764
= 46215 61
refl 2219
law 47767
subst 47766 2218 47022 47107 47768
subst 47726 47727 47598 47765 47769
refl 47723
law 47771
subst 47725 2219 47598 47770 47772
+ 1 46215
= 46216 47774
= 46213 1
* 46925 5
* 46927 17
= 47778 1
+ 66 47732
* 45251 17
+ 435 47781
= 47782 1
+ 39592 47732
+ 39595 47781
= 47785 39670
= 47781 1
+ 472 462
= 47788 1
+ 18484 462
= 47790 18733
refl 47743
law 47792
subst 47791 1968 19115 19687 47793
+ 1 462
= 47788 47795
refl 47740
law 47797
subst 47796 1962 18474 19023 47798
subst 47789 47743 46245 47794 47799
spec 46955 5 46961
subst 47787 47740 46245 47800 47801
refl 47784
law 47803
subst 47786 47732 46245 47802 47804
+ 1 47781
= 47782 47806
refl 47780
law 47808
subst 47807 66 39592 39688 47809
subst 47783 47784 46246 47805 47810
spec 46975 5 46981
subst 47779 47780 46246 47811 47812
= 46213 23895
refl 2217
law 47815
subst 47814 2216 46925 47011 47816
subst 47776 47777 46246 47813 47817
refl 2220
law 47819
subst 47775 2217 46246 47818 47820
subst 47596 47723 47599 47773 47821
subst 47596 47599 46249 47722 47822
refl 2223
law 47824
subst 47595 2220 46249 47823 47825
subst 46220 47434 47123 47593 47826
subst 46220 47123 46231 47433 47827
subst 46220 46231 2229 47122 47828
gen 47829
gen 47830
gen 47831
gen 47832
gen 47833
gen 47834
gen 47835
gen 47836
mp 2238 46211 47837
intro 47838
* 656 17
* 3856 5
+ 47840 47841
+ 12872 39279
+ 47842 47843
= 47844 1
+ 19114 18474
+ 39704 47846
+ 39592 47847
+ 18572 47848
+ 18472 47849
+ 24683 47850
+ 23895 47851
* 3856 17
* 656 5
+ 47853 47854
+ 12876 39281
+ 47855 47856
= 1 47857
= 47857 1
+ 39704 19114
+ 18572 47860
+ 23895 47861
+ 39592 18474
+ 18472 47863
+ 24683 47864
+ 47862 47865
+ 19116 18476
+ 18475 47867
+ 39704 47868
+ 39595 18484
+ 18474 47870
+ 19114 47871
+ 47869 47872
= 47873 1
+ 47861 47865
+ 23895 47875
+ 47868 47872
+ 39704 47877
= 47878 39771
= 47877 1
+ 18472 47848
+ 24683 47881
+ 18572 47882
+ 18476 18484
+ 19116 47884
+ 39595 47885
+ 18474 47886
+ 19114 47887
+ 18475 47888
= 47889 1
+ 18572 47881
+ 24683 47891
+ 18475 47887
+ 19114 47893
= 47894 39660
spec 38992 47848 38998
refl 47892
law 47897
subst 47895 47891 47850 47896 47898
spec 46294 47881 46295
subst 47890 47892 47851 47899 47900
+ 47860 47865
+ 18572 47902
+ 47867 47872
+ 18475 47904
= 47905 19428
= 47904 1
+ 39592 47846
+ 18472 47908
+ 24683 47909
+ 39704 47910
+ 39595 47884
+ 18474 47912
+ 19114 47913
+ 19116 47914
= 47915 1
+ 39704 47909
+ 24683 47917
+ 19116 47913
+ 19114 47919
= 47920 39660
= 47919 1
+ 39704 47908
+ 18472 47923
+ 19116 47912
+ 18474 47925
= 47926 18818
spec 46375 47846 46381
refl 47924
law 47929
subst 47927 47923 47848 47928 47930
spec 46397 47908 46398
subst 47922 47924 47881 47931 47932
refl 47918
law 47934
subst 47921 47917 47881 47933 47935
spec 46406 47909 46407
subst 47916 47918 47882 47936 47937
+ 19114 47865
+ 39704 47939
+ 18476 47872
+ 19116 47941
= 47942 39781
= 47941 1
+ 19114 47864
+ 24683 47945
+ 18476 47871
+ 19114 47947
= 47948 39660
= 47947 1
+ 19114 47863
+ 18472 47951
+ 18476 47870
+ 18474 47953
= 47954 18818
spec 46446 18474 46447
refl 47952
law 47957
subst 47955 47951 47908 47956 47958
spec 39010 47863 39016
subst 47950 47952 47909 47959 47960
refl 47946
law 47962
subst 47949 47945 47909 47961 47963
spec 46468 47864 46469
subst 47944 47946 47910 47964 47965
refl 47940
law 47967
subst 47943 47939 47910 47966 47968
+ 47867 1
= 47970 47480
spec 46549 19114 46550
spec 47971 47865 47972
subst 47907 47940 47911 47969 47973
subst 47907 47911 47882 47938 47974
refl 47903
law 47976
subst 47906 47902 47882 47975 47977
+ 47868 1
+ 18475 47970
= 47979 47980
spec 39131 47860 39132
spec 47981 47865 47982
subst 47880 47903 47883 47978 47983
subst 47880 47883 47851 47901 47984
refl 47876
law 47986
subst 47879 47875 47851 47985 47987
+ 47869 1
+ 39704 47979
= 47989 47990
spec 46585 47861 46586
spec 47991 47865 47992
subst 47874 47876 47852 47988 47993
+ 47862 2100
+ 47869 47856
= 47996 47989
= 47856 1
+ 18828 39593
+ 18831 39596
= 48000 1
+ 24683 47863
+ 18472 48002
spec 46605 47863 46610
+ 18474 39593
+ 18472 48005
+ 18484 39596
+ 18474 48007
= 48008 18818
= 48007 1
+ 18474 39592
+ 24683 48011
+ 18484 39595
+ 19114 48013
= 48014 39660
spec 19007 39592 19008
refl 48012
law 48017
subst 48015 48011 47863 48016 48018
spec 46653 39592 46654
subst 48010 48012 48002 48019 48020
refl 48006
law 48022
subst 48009 48005 48002 48021 48023
+ 18831 1
= 48025 47675
spec 38830 18474 38831
spec 48026 39593 48027
subst 48001 48006 48003 48024 48028
subst 48001 48003 47865 48004 48029
+ 18828 2099
+ 18831 39281
= 48032 48025
refl 48031
law 48034
subst 48033 2099 39593 39693 48035
= 47856 46714
refl 2100
law 48038
subst 48037 1964 18828 19028 48039
subst 47998 48031 47999 48036 48040
subst 47998 47999 47865 48030 48041
refl 47995
law 48043
subst 47997 2100 47865 48042 48044
+ 1 47856
= 47857 48046
= 47855 1
+ 23895 18572
+ 47860 48049
+ 47867 47467
= 48051 1
+ 23895 19438
+ 39704 48053
+ 39704 19441
+ 19116 48055
= 48056 1
+ 39704 19438
+ 23895 48058
+ 19116 19441
+ 39704 48060
= 48061 39771
spec 46814 19114 46815
refl 48059
law 48064
subst 48062 48058 47861 48063 48065
spec 46823 19438 46824
subst 48057 48059 47862 48066 48067
+ 19114 48049
+ 39704 48069
+ 18476 47467
+ 19116 48071
= 48072 39781
= 48071 1
+ 23895 19612
+ 18476 18475
+ 39704 48076
= 48077 39771
refl 48075
law 48079
subst 48078 19612 19438 19616 48080
spec 46870 18572 46871
subst 48074 48075 48053 48081 48082
refl 48070
law 48084
subst 48073 48069 48053 48083 48085
spec 47971 48049 47972
subst 48052 48070 48054 48086 48087
subst 48052 48054 47862 48068 48088
+ 47860 2206
+ 47867 47854
= 48091 47970
= 47854 1
+ 17 387
* 48094 1
* 782 5
= 48096 1
+ 67 1958
+ 2101 1977
= 48099 1
+ 23895 1958
+ 39704 1977
= 48102 39771
refl 48101
law 48104
subst 48103 1958 18572 19620 48105
= 48099 19624
refl 48098
law 48108
subst 48107 67 23895 39789 48109
subst 48100 48101 48049 48106 48110
* 782 1
+ 2098 1969
= 48112 48113
spec 46979 387 46980
spec 48114 1 48115
subst 48097 48098 48049 48111 48116
= 47854 61
spec 12094 17 41689
refl 2206
law 48120
subst 48118 631 48094 48119 48121
subst 48093 48095 48049 48117 48122
refl 48090
law 48124
subst 48092 2206 48049 48123 48125
+ 1 47854
= 47855 48127
= 47853 1
* 3829 5
* 3857 17
= 48131 1
+ 2101 1957
+ 1972 1981
= 48134 1
+ 39704 1957
+ 19116 1981
= 48137 39781
refl 48136
law 48139
subst 48138 1957 19114 19626 48140
+ 1 1981
= 48134 48142
refl 48133
law 48144
subst 48143 2101 39704 39795 48145
subst 48135 48136 47860 48141 48146
* 3857 1
+ 1963 1958
= 48148 48149
spec 47075 391 47076
spec 48150 5 48151
subst 48132 48133 47860 48147 48152
= 47853 23895
spec 41588 94 41589
refl 2205
law 48156
subst 48154 632 3829 48155 48157
subst 48129 48130 47860 48153 48158
refl 2207
law 48160
subst 48128 2205 47860 48159 48161
subst 48048 48090 48050 48126 48162
subst 48048 48050 47862 48089 48163
refl 2208
law 48165
subst 48047 2207 47862 48164 48166
subst 47859 47995 47866 48045 48167
subst 47859 47866 47852 47994 48168
subst 47858 2208 47852 48169 48166
+ 47865 47862
+ 47872 47869
= 48172 1
+ 23895 47850
+ 24683 48174
spec 47130 47850 47136
+ 47864 47862
+ 24683 48177
+ 47871 47869
+ 19114 48179
= 48180 39660
= 48179 1
+ 23895 47849
+ 18472 48183
spec 47148 47849 47149
+ 47863 47862
+ 18472 48186
+ 47870 47869
+ 18474 48188
= 48189 18818
= 48188 1
+ 18572 47847
+ 23895 48192
+ 39592 48193
+ 18475 47885
+ 39704 48195
+ 39595 48196
= 48197 1
+ 39592 48192
+ 23895 48199
+ 39595 48195
+ 39704 48201
= 48202 39771
spec 47221 47847 47222
refl 48200
law 48205
subst 48203 48199 47849 48204 48206
spec 47230 48192 47231
subst 48198 48200 48183 48207 48208
+ 18474 47862
+ 39592 48210
+ 18484 47869
+ 39595 48212
= 48213 39670
= 48212 1
+ 18474 47861
+ 23895 48216
+ 18484 47868
+ 39704 48218
= 48219 39771
= 48218 1
+ 18474 47860
+ 18572 48222
+ 18484 47867
+ 18475 48224
= 48225 19428
= 48224 1
+ 18474 19114
+ 39704 48228
+ 18484 18476
+ 19116 48230
= 48231 39781
spec 19007 19114 19008
refl 48229
law 48234
subst 48232 48228 47846 48233 48235
spec 47282 19114 47283
subst 48227 48229 47847 48236 48237
refl 48223
law 48239
subst 48226 48222 47847 48238 48240
spec 38706 47860 38707
subst 48221 48223 48192 48241 48242
refl 48217
law 48244
subst 48220 48216 48192 48243 48245
spec 47305 47861 47306
subst 48215 48217 48193 48246 48247
refl 48211
law 48249
subst 48214 48210 48193 48248 48250
+ 47870 1
= 48252 46644
spec 47393 18474 47394
spec 48253 47862 48254
subst 48191 48211 48194 48251 48255
subst 48191 48194 48183 48209 48256
refl 48187
law 48258
subst 48190 48186 48183 48257 48259
+ 47871 1
+ 18474 48252
= 48261 48262
spec 38830 47863 38831
spec 48263 47862 48264
subst 48182 48187 48184 48260 48265
subst 48182 48184 48174 48185 48266
refl 48178
law 48268
subst 48181 48177 48174 48267 48269
+ 47872 1
+ 19114 48261
= 48271 48272
spec 47428 47864 47429
spec 48273 47862 48274
subst 48173 48178 48175 48270 48275
subst 48173 48175 47852 48176 48276
+ 47865 2103
+ 47872 47843
= 48279 48271
= 47843 1
+ 19438 39705
+ 19441 39707
= 48283 1
+ 23895 47860
+ 18572 48285
spec 47445 47860 47446
+ 19114 39705
+ 18572 48288
+ 18476 39707
+ 18475 48290
= 48291 19428
= 48290 1
+ 19114 39704
+ 23895 48294
+ 18476 19116
+ 39704 48296
= 48297 39771
spec 19614 39704 19615
refl 48295
law 48300
subst 48298 48294 47860 48299 48301
spec 46870 39704 46871
subst 48293 48295 48285 48302 48303
refl 48289
law 48305
subst 48292 48288 48285 48304 48306
+ 19441 1
= 48308 46860
spec 39131 19114 39132
spec 48309 39705 48310
subst 48284 48289 48286 48307 48311
subst 48284 48286 47862 48287 48312
+ 19438 2102
+ 19441 39279
= 48315 48308
refl 48314
law 48317
subst 48316 2102 39705 39800 48318
= 47843 47538
refl 2103
law 48321
subst 48320 1959 19438 19631 48322
subst 48281 48314 48282 48319 48323
subst 48281 48282 47862 48313 48324
refl 48278
law 48326
subst 48280 2103 47862 48325 48327
+ 1 47843
= 47844 48329
= 47842 1
+ 24683 18472
+ 47863 48332
+ 47870 47846
= 48334 1
+ 24683 18828
+ 39592 48336
+ 19114 18831
+ 39595 48338
= 48339 1
+ 39592 18828
+ 24683 48341
+ 39595 18831
+ 19114 48343
= 48344 39660
spec 47629 18474 47630
refl 48342
law 48347
subst 48345 48341 47864 48346 48348
spec 47638 18828 47639
subst 48340 48342 47865 48349 48350
+ 18474 48332
+ 39592 48352
+ 18484 47846
+ 39595 48354
= 48355 39670
= 48354 1
+ 24683 19005
+ 18484 18474
+ 19114 48359
= 48360 39660
refl 48358
law 48362
subst 48361 19005 18828 19009 48363
spec 46653 18472 46654
subst 48357 48358 48336 48364 48365
refl 48353
law 48367
subst 48356 48352 48336 48366 48368
spec 48253 48332 48254
subst 48335 48353 48337 48369 48370
subst 48335 48337 47865 48351 48371
+ 47863 2202
+ 47870 47841
= 48374 48252
= 47841 1
* 3829 1
* 3857 5
= 48378 1
+ 2098 1963
+ 1957 1962
= 48381 1
+ 24683 1963
+ 19114 1962
= 48384 39660
refl 48383
law 48386
subst 48385 1963 18472 19015 48387
= 48381 19019
refl 48380
law 48390
subst 48389 2098 24683 39680 48391
subst 48382 48383 48332 48388 48392
spec 48150 1 48151
subst 48379 48380 48332 48393 48394
= 47841 61
refl 2202
law 48397
subst 48396 632 3829 48155 48398
subst 48376 48377 48332 48395 48399
refl 48373
law 48401
subst 48375 2202 48332 48400 48402
+ 1 47841
= 47842 48404
= 47840 1
* 48094 5
* 782 17
= 48408 1
+ 66 1962
+ 435 472
= 48411 1
+ 39592 1962
+ 39595 472
= 48414 39670
refl 48413
law 48416
subst 48415 1962 18474 19023 48417
+ 1 472
= 48411 48419
refl 48410
law 48421
subst 48420 66 39592 39688 48422
subst 48412 48413 47863 48418 48423
spec 48114 5 48115
subst 48409 48410 47863 48424 48425
= 47840 23895
refl 2201
law 48428
subst 48427 631 48094 48119 48429
subst 48406 48407 47863 48426 48430
refl 2203
law 48432
subst 48405 2201 47863 48431 48433
subst 48331 48373 48333 48403 48434
subst 48331 48333 47865 48372 48435
refl 2204
law 48437
subst 48330 2203 47865 48436 48438
subst 47845 48278 48171 48328 48439
subst 47845 48171 47852 48277 48440
subst 47845 47852 2208 48170 48441
gen 48442
gen 48443
gen 48444
gen 48445
gen 48446
gen 48447
mp 2215 47839 48448
intro 48449
spec 38967 17 38968
mp 2193 2542 48451
spec 15 5 2542
spec 4347 1 48453
mp 14 48452 48454
intro 48455
gen 48456
gen 48457
gen 48458
gen 48459
mp 2200 48450 48460
intro 48461
= 2169 1
+ 51 51
+ 51 48464
+ 51 48465
+ 51 48466
+ 51 48467
+ 51 48468
+ 51 48469
+ 51 48470
= 1 2175
= 2175 1
+ 48471 0
add0 48471
law 48475
= 2175 1951
= 2174 1
+ 48465 48468
= 48479 1
+ 48464 48468
+ 51 48481
= 48482 6422
+ 48464 1
+ 51 6422
= 48484 48485
+ 51 5
+ 48487 1
+ 51 8
= 48488 48489
all 48490
spec 23 51 2542
spec 48491 51 48492
spec 48486 48468 48493
refl 48482
law 48495
subst 48483 48481 48470 48494 48496
+ 48465 1
+ 51 48484
= 48498 48499
spec 48491 48464 48492
spec 48500 48468 48501
subst 48480 48482 48471 48497 48502
+ 48465 2173
= 48504 48498
= 2173 1
+ 48468 0
add0 48468
law 48508
+ 48468 125
+ 48468 1
= 48510 48511
mul0 0
law 48513
refl 48510
law 48515
subst 48512 125 0 48514 48516
+ 1 125
= 2173 48518
= 2172 1
* 48468 51
= 48521 1
* 48467 51
+ 126 48523
= 48524 1
+ 51 48523
= 48526 6422
= 48523 1
* 48466 51
+ 126 48529
= 48530 1
+ 51 48529
= 48532 6422
= 48529 1
* 48465 51
+ 126 48535
= 48536 1
+ 51 48535
= 48538 6422
= 48535 1
* 48464 51
+ 126 48541
= 48542 1
+ 51 48541
= 48544 6422
= 48541 1
+ 126 126
= 48547 1
+ 51 126
= 48549 6422
spec 53 51 2542
refl 48549
law 48552
subst 48550 126 51 48551 48553
+ 1 126
= 48547 48555
refl 48547
law 48557
subst 48556 126 51 48551 48558
subst 48548 48549 48464 48554 48559
* 48464 1
+ 52 52
= 48561 48562
* 48487 1
+ 52 56
= 48564 48565
all 48566
spec 77 51 2542
spec 48567 51 48568
spec 48563 51 48569
subst 48546 48547 48464 48560 48570
refl 48544
law 48572
subst 48545 48541 48464 48571 48573
+ 1 48541
= 48542 48575
refl 48542
law 48577
subst 48576 126 51 48551 48578
subst 48543 48544 48465 48574 48579
* 48465 1
+ 52 48561
= 48581 48582
spec 48567 48464 48568
spec 48583 51 48584
subst 48540 48542 48465 48580 48585
refl 48538
law 48587
subst 48539 48535 48465 48586 48588
+ 1 48535
= 48536 48590
refl 48536
law 48592
subst 48591 126 51 48551 48593
subst 48537 48538 48466 48589 48594
* 48466 1
+ 52 48581
= 48596 48597
spec 48567 48465 48568
spec 48598 51 48599
subst 48534 48536 48466 48595 48600
refl 48532
law 48602
subst 48533 48529 48466 48601 48603
+ 1 48529
= 48530 48605
refl 48530
law 48607
subst 48606 126 51 48551 48608
subst 48531 48532 48467 48604 48609
* 48467 1
+ 52 48596
= 48611 48612
spec 48567 48466 48568
spec 48613 51 48614
subst 48528 48530 48467 48610 48615
refl 48526
law 48617
subst 48527 48523 48467 48616 48618
+ 1 48523
= 48524 48620
refl 48524
law 48622
subst 48621 126 51 48551 48623
subst 48525 48526 48468 48619 48624
* 48468 1
+ 52 48611
= 48626 48627
spec 48567 48467 48568
spec 48628 51 48629
subst 48522 48524 48468 48625 48630
= 2172 162
= 187 1
+ 48467 51
= 48634 1
+ 48466 51
+ 51 48636
= 48637 6422
= 48636 1
+ 48465 51
+ 51 48640
= 48641 6422
= 48640 1
+ 48464 51
+ 51 48644
= 48645 6422
spec 48486 51 48493
refl 48645
law 48648
subst 48646 48644 48465 48647 48649
spec 48500 51 48501
subst 48643 48645 48466 48650 48651
refl 48641
law 48653
subst 48642 48640 48466 48652 48654
+ 48466 1
+ 51 48498
= 48656 48657
spec 48491 48465 48492
spec 48658 51 48659
subst 48639 48641 48467 48655 48660
refl 48637
law 48662
subst 48638 48636 48467 48661 48663
+ 48467 1
+ 51 48656
= 48665 48666
spec 48491 48466 48492
spec 48667 51 48668
subst 48635 48637 48468 48664 48669
s 48467
= 1 48634
+ 48467 0
s 48673
s 1
= 48674 48675
add0 48467
law 48677
refl 48674
law 48679
subst 48676 48673 48467 48678 48680
addS 48467 0
law 48682
subst 48635 48674 48671 48681 48683
refl 48634
law 48685
subst 48672 48634 48671 48684 48686
= 187 48675
= 186 1
s 48466
= 1 48636
+ 48466 0
s 48692
= 48693 48675
add0 48466
law 48695
refl 48693
law 48697
subst 48694 48692 48466 48696 48698
addS 48466 0
law 48700
subst 48639 48693 48690 48699 48701
refl 48636
law 48703
subst 48691 48636 48690 48702 48704
= 186 48675
= 185 1
s 48465
= 1 48640
+ 48465 0
s 48710
= 48711 48675
add0 48465
law 48713
refl 48711
law 48715
subst 48712 48710 48465 48714 48716
addS 48465 0
law 48718
subst 48643 48711 48708 48717 48719
refl 48640
law 48721
subst 48709 48640 48708 48720 48722
= 185 48675
= 141 1
s 48464
= 1 48644
= 48644 1
+ 48464 0
s 48729
= 48730 48675
add0 48464
law 48732
refl 48730
law 48734
subst 48731 48729 48464 48733 48735
addS 48464 0
law 48737
subst 48728 48730 48726 48736 48738
refl 48644
law 48740
subst 48727 48644 48726 48739 48741
= 141 48675
= 1 48464
= 48464 1
s 5994
= 48746 48675
add0 51
law 48748
refl 48746
law 48750
subst 48747 5994 51 48749 48751
addS 51 0
law 48753
subst 48745 48746 140 48752 48754
refl 48464
law 48756
subst 48744 48464 140 48755 48757
refl 141
law 48759
subst 48743 140 48464 48758 48760
subst 48725 48726 48644 48742 48761
subst 48725 48644 48465 48647 48762
refl 185
law 48764
subst 48724 141 48465 48763 48765
subst 48707 48708 48640 48723 48766
subst 48707 48640 48466 48652 48767
refl 186
law 48769
subst 48706 185 48466 48768 48770
subst 48689 48690 48636 48705 48771
subst 48689 48636 48467 48661 48772
refl 187
law 48774
subst 48688 186 48467 48773 48775
subst 48633 48671 48634 48687 48776
subst 48633 48634 48468 48670 48777
refl 2172
law 48779
subst 48632 187 48468 48778 48780
subst 48520 48521 48468 48631 48781
refl 2173
law 48783
subst 48519 2172 48468 48782 48784
subst 48506 48510 48507 48517 48785
subst 48506 48507 48468 48509 48786
refl 48504
law 48788
subst 48505 2173 48468 48787 48789
+ 1 2173
= 2174 48791
= 2171 1
+ 0 48465
spec 3 48465 2542
+ 0 2170
= 48796 2
= 2170 1
= 2170 162
refl 2170
law 48800
subst 48799 141 48465 48763 48801
subst 48798 48535 48465 48586 48802
refl 48796
law 48804
subst 48797 2170 48465 48803 48805
+ 1 2170
= 2171 48807
refl 2171
law 48809
subst 48808 125 0 48514 48810
subst 48793 48796 48794 48806 48811
subst 48793 48794 48465 48795 48812
refl 2174
law 48814
subst 48792 2171 48465 48813 48815
subst 48478 48504 48479 48790 48816
subst 48478 48479 48471 48503 48817
refl 2175
law 48819
subst 48477 2174 48471 48818 48820
subst 48473 48474 48471 48476 48821
subst 48472 2175 48471 48822 48820
+ 0 48471
spec 3 48471 2542
+ 0 215
= 48826 2
= 215 1
+ 48470 51
= 48829 1
+ 48469 51
+ 51 48831
= 48832 6422
= 48831 1
+ 48468 51
+ 51 48835
= 48836 6422
= 48835 1
+ 51 48634
= 48839 6422
refl 48839
law 48841
subst 48840 48634 48468 48670 48842
+ 51 48665
= 48511 48844
spec 48491 48467 48492
spec 48845 51 48846
subst 48838 48839 48469 48843 48847
refl 48836
law 48849
subst 48837 48835 48469 48848 48850
+ 48469 1
+ 51 48511
= 48852 48853
spec 48491 48468 48492
spec 48854 51 48855
subst 48834 48836 48470 48851 48856
refl 48832
law 48858
subst 48833 48831 48470 48857 48859
+ 48470 1
+ 51 48852
= 48861 48862
spec 48491 48469 48492
spec 48863 51 48864
subst 48830 48832 48471 48860 48865
s 48470
= 1 48829
+ 48470 0
s 48869
= 48870 48675
add0 48470
law 48872
refl 48870
law 48874
subst 48871 48869 48470 48873 48875
addS 48470 0
law 48877
subst 48830 48870 48867 48876 48878
refl 48829
law 48880
subst 48868 48829 48867 48879 48881
= 215 48675
= 214 1
s 48469
= 1 48831
+ 48469 0
s 48887
= 48888 48675
add0 48469
law 48890
refl 48888
law 48892
subst 48889 48887 48469 48891 48893
addS 48469 0
law 48895
subst 48834 48888 48885 48894 48896
refl 48831
law 48898
subst 48886 48831 48885 48897 48899
= 214 48675
= 213 1
s 48468
= 1 48835
s 48507
= 48905 48675
refl 48905
law 48907
subst 48906 48507 48468 48509 48908
addS 48468 0
law 48910
subst 48838 48905 48903 48909 48911
refl 48835
law 48913
subst 48904 48835 48903 48912 48914
= 213 48675
refl 213
law 48917
subst 48916 187 48468 48778 48918
subst 48902 48903 48835 48915 48919
subst 48902 48835 48469 48848 48920
refl 214
law 48922
subst 48901 213 48469 48921 48923
subst 48884 48885 48831 48900 48924
subst 48884 48831 48470 48857 48925
refl 215
law 48927
subst 48883 214 48470 48926 48928
subst 48828 48867 48829 48882 48929
subst 48828 48829 48471 48866 48930
refl 48826
law 48932
subst 48827 215 48471 48931 48933
+ 1 215
= 2169 48935
= 2168 1
add0 0
law 48938
+ 0 2167
= 48940 2
= 2167 1
+ 0 2166
= 48943 2
= 2166 1
* 48468 0
mul0 48468
law 48947
= 2166 171
refl 2166
law 48950
subst 48949 187 48468 48778 48951
subst 48945 48946 0 48948 48952
refl 48943
law 48954
subst 48944 2166 0 48953 48955
+ 1 2166
= 2167 48957
spec 49 51 2542
refl 2167
law 48960
subst 48958 128 0 48959 48961
subst 48942 48943 2069 48956 48962
subst 48942 2069 0 48939 48963
refl 48940
law 48965
subst 48941 2167 0 48964 48966
+ 1 2167
= 2168 48968
= 2165 1
+ 0 128
= 48971 2
refl 48971
law 48973
subst 48972 128 0 48959 48974
+ 1 128
= 2165 48976
= 209 1
* 48465 0
mul0 48465
law 48980
= 209 171
refl 209
law 48983
subst 48982 141 48465 48763 48984
subst 48978 48979 0 48981 48985
refl 2165
law 48987
subst 48977 209 0 48986 48988
subst 48970 48971 2069 48975 48989
subst 48970 2069 0 48939 48990
refl 2168
law 48992
subst 48969 2165 0 48991 48993
subst 48937 48940 2069 48967 48994
subst 48937 2069 0 48939 48995
refl 2169
law 48997
subst 48936 2168 0 48996 48998
subst 48463 48826 48824 48934 48999
subst 48463 48824 48471 48825 49000
subst 48463 48471 2175 48823 49001
mp 2176 2542 49002
= 2181 1
+ 51 48471
+ 51 49005
+ 51 49006
= 1 2186
= 2186 1
+ 49007 0
add0 49007
law 49011
= 2186 1951
= 2185 1
+ 48468 48468
= 49015 1
+ 48467 48468
+ 51 49017
= 49018 6422
= 49017 1
+ 48466 48468
+ 51 49021
= 49022 6422
= 49021 1
+ 51 48479
= 49025 6422
refl 49025
law 49027
subst 49026 48479 48471 48503 49028
spec 48658 48468 48659
subst 49024 49025 49005 49029 49030
refl 49022
law 49032
subst 49023 49021 49005 49031 49033
spec 48667 48468 48668
subst 49020 49022 49006 49034 49035
refl 49018
law 49037
subst 49019 49017 49006 49036 49038
spec 48845 48468 48846
subst 49016 49018 49007 49039 49040
+ 48468 2173
= 49042 48511
refl 49042
law 49044
subst 49043 2173 48468 48787 49045
= 2185 48791
= 2184 1
+ 0 48468
spec 3 48468 2542
+ 0 2183
= 49051 2
= 2183 1
+ 0 2172
= 49054 2
refl 49054
law 49056
subst 49055 2172 48468 48782 49057
+ 1 2172
= 2183 49059
refl 2183
law 49061
subst 49060 125 0 48514 49062
subst 49053 49054 49049 49058 49063
subst 49053 49049 48468 49050 49064
refl 49051
law 49066
subst 49052 2183 48468 49065 49067
+ 1 2183
= 2184 49069
= 2182 1
+ 0 209
= 49072 2
refl 49072
law 49074
subst 49073 209 0 48986 49075
+ 1 209
= 2182 49077
refl 2182
law 49079
subst 49078 128 0 48959 49080
subst 49071 49072 2069 49076 49081
subst 49071 2069 0 48939 49082
refl 2184
law 49084
subst 49070 2182 0 49083 49085
subst 49048 49051 49049 49068 49086
subst 49048 49049 48468 49050 49087
refl 2185
law 49089
subst 49047 2184 48468 49088 49090
subst 49014 49042 49015 49046 49091
subst 49014 49015 49007 49041 49092
refl 2186
law 49094
subst 49013 2185 49007 49093 49095
subst 49009 49010 49007 49012 49096
subst 49008 2186 49007 49097 49095
+ 48465 48471
= 49099 1
+ 48464 48471
+ 51 49101
= 49102 6422
spec 48486 48471 48493
refl 49102
law 49105
subst 49103 49101 49006 49104 49106
spec 48500 48471 48501
subst 49100 49102 49007 49107 49108
+ 48465 215
= 49110 48498
refl 49110
law 49112
subst 49111 215 48471 48931 49113
= 2181 48935
= 2180 1
+ 48465 2167
= 49117 48498
refl 49117
law 49119
subst 49118 2167 0 48964 49120
= 2180 48968
= 2179 1
+ 48465 2178
= 49124 48498
= 2178 1
= 2178 48976
refl 2178
law 49128
subst 49127 2166 0 48953 49129
subst 49126 48971 2069 48975 49130
subst 49126 2069 0 48939 49131
refl 49124
law 49133
subst 49125 2178 0 49132 49134
+ 1 2178
= 2179 49136
= 2177 1
+ 48465 125
= 49139 48498
refl 49139
law 49141
subst 49140 125 0 48514 49142
= 2177 48518
refl 2177
law 49145
subst 49144 2170 48465 48803 49146
subst 49138 49139 48710 49143 49147
subst 49138 48710 48465 48714 49148
refl 2179
law 49150
subst 49137 2177 48465 49149 49151
subst 49123 49124 48710 49135 49152
subst 49123 48710 48465 48714 49153
refl 2180
law 49155
subst 49122 2179 48465 49154 49156
subst 49116 49117 48710 49121 49157
subst 49116 48710 48465 48714 49158
refl 2181
law 49160
subst 49115 2180 48465 49159 49161
subst 49004 49110 49099 49114 49162
subst 49004 49099 49007 49109 49163
subst 49004 49007 2186 49098 49164
mp 2187 49003 49165
intro 49166
mp 2190 48462 49167
intro 49168
+ 1753 1896
+ 1768 1904
= 49170 49171
+ 1750 1893
+ 1765 1901
= 49173 49174
+ 2784 1748
+ 427 717
+ 49176 49177
* 1084 386
+ 2776 49179
+ 1767 1899
+ 49180 49181
= 49178 49182
+ 1800 1796
+ 49184 1
+ 1749 1766
+ 476 1908
+ 49186 49187
= 49185 49188
+ 49176 49184
+ 49177 1
+ 49190 49191
+ 49180 49186
+ 49181 49187
+ 49193 49194
= 49192 49195
imp 49189 49196
imp 49183 49197
+ 2854 1753
+ 2862 1768
= 49199 49200
+ 1765 1
+ 1750 5
= 49202 49203
+ 2854 1765
+ 1753 1
+ 49205 49206
+ 2862 1750
+ 1768 5
+ 49208 49209
= 49207 49210
imp 49204 49211
imp 49201 49212
all 49213
+ 2923 2853
+ 49215 49184
+ 34708 2928
+ 49217 49186
= 49216 49218
+ 49180 1
= 49220 18
+ 49215 49180
+ 49222 49185
+ 49217 17
+ 49186 5
+ 49224 49225
= 49223 49226
imp 49221 49227
imp 49219 49228
all 49229
all 49230
* 1074 370
+ 49232 2923
+ 49233 1765
* 1074 374
+ 34751 49235
+ 49236 1750
= 49234 49237
+ 49233 94
+ 49239 49202
+ 49236 17
+ 49241 49203
= 49240 49242
imp 634 49243
imp 49238 49244
all 49245
all 49246
all 49247
* 1080 689
+ 49249 49232
+ 49250 391
* 1080 370
+ 35575 49252
+ 49253 49176
= 49251 49254
+ 49250 94
+ 49256 2082
+ 49253 17
+ 49176 5
+ 49258 49259
= 49257 49260
imp 634 49261
imp 49255 49262
all 49263
all 49264
all 49265
all 49266
* 1083 691
+ 49268 49249
+ 49269 391
* 1083 689
+ 35628 49271
+ 49272 387
= 49270 49273
+ 49269 94
+ 49275 2082
+ 49272 17
+ 49277 2085
= 49276 49278
imp 634 49279
imp 49274 49280
all 49281
all 49282
all 49283
all 49284
all 49285
* 1076 686
+ 49287 49268
+ 49288 391
= 49289 2079
+ 49288 94
+ 49291 2082
= 49292 2086
imp 634 49293
imp 49290 49294
all 49295
all 49296
all 49297
all 49298
all 49299
all 49300
spec 2096 1750 2542
spec 49301 1765 49302
spec 49286 1901 49303
spec 49267 1893 49304
spec 49248 1753 49305
spec 49231 1768 49306
spec 49214 1904 49307
spec 49198 1896 49308
+ 1084 370
+ 684 689
= 49310 49311
= 11633 2078
+ 427 700
+ 49176 49314
+ 1767 1909
+ 49180 49316
= 49315 49317
imp 49313 49318
imp 49312 49319
+ 1081 689
+ 1084 691
= 49321 49322
+ 2854 693
+ 2862 701
= 49324 49325
imp 666 49326
imp 49323 49327
all 49328
+ 1077 691
+ 1081 686
= 49330 49331
= 11697 18
+ 2923 36868
+ 49334 36799
+ 34708 36897
+ 49336 36791
= 49335 49337
imp 49333 49338
imp 49332 49339
all 49340
all 49341
+ 1074 686
+ 1077 684
= 49343 49344
* 1074 94
+ 49346 36897
+ 49347 716
* 1074 17
+ 36908 49349
+ 49350 707
= 49348 49351
imp 634 49352
imp 49345 49353
all 49354
all 49355
all 49356
+ 1074 1084
= 10868 49358
* 1080 94
+ 49360 49349
+ 1957 36854
+ 49361 49362
* 1080 17
+ 49346 49364
+ 36842 1963
+ 49365 49366
= 49363 49367
imp 634 49368
imp 49359 49369
all 49370
all 49371
all 49372
all 49373
* 1083 94
+ 49375 49364
+ 49376 1959
* 1083 17
+ 49360 49378
+ 49379 1964
= 49377 49380
imp 634 49381
imp 10899 49382
all 49383
all 49384
all 49385
all 49386
all 49387
= 10924 2079
* 1076 94
+ 49390 472
+ 49391 1959
* 1076 17
+ 457 49393
+ 49394 1964
= 49392 49395
imp 634 49396
imp 49389 49397
all 49398
all 49399
all 49400
all 49401
all 49402
all 49403
spec 2121 684 2542
spec 49404 686 49405
spec 49388 370 49406
spec 49374 374 49407
spec 49357 386 49408
spec 49342 390 49409
spec 49329 94 49410
spec 49320 17 49411
mp 2131 49412 2542
mp 657 49413 2542
mp 49175 49309 49414
= 49171 49170
+ 49186 1
+ 1900 1894
+ 49184 49418
= 49417 49419
= 49419 49417
imp 49420 49421
+ 1750 1
+ 1765 5
= 49423 49424
= 49424 49423
imp 49425 49426
all 49427
+ 49176 1
= 49429 18
= 18 49429
imp 49430 49431
all 49432
all 49433
spec 2127 1768 2542
spec 49434 1753 49435
spec 49428 1896 49436
spec 49422 1904 49437
+ 686 371
= 49439 2239
= 3925 631
+ 476 1915
+ 49186 49442
+ 1900 1903
+ 49184 49444
= 49443 49445
imp 49441 49446
imp 49440 49447
+ 1750 1910
+ 1765 1916
= 49449 49450
imp 11601 49451
imp 2131 49452
all 49453
= 11633 18
+ 2784 697
+ 49456 37612
+ 2776 36839
+ 49458 37605
= 49457 49459
imp 49455 49460
imp 49312 49461
all 49462
all 49463
+ 36881 693
+ 36869 701
= 49465 49466
imp 634 49467
imp 49323 49468
all 49469
all 49470
all 49471
= 10804 49331
+ 36908 36868
+ 49474 37640
+ 36880 36897
+ 49476 37634
= 49475 49477
imp 634 49478
imp 49473 49479
all 49480
all 49481
all 49482
all 49483
+ 49347 1959
+ 49350 1964
= 49485 49486
imp 634 49487
imp 10841 49488
all 49489
all 49490
all 49491
all 49492
all 49493
= 10868 2079
+ 49360 472
+ 49496 1959
+ 457 49364
+ 49498 1964
= 49497 49499
imp 634 49500
imp 49495 49501
all 49502
all 49503
all 49504
all 49505
all 49506
all 49507
spec 2121 691 2542
spec 49508 689 49509
spec 49494 371 49510
spec 49484 375 49511
spec 49472 387 49512
spec 49464 391 49513
spec 49454 5 49514
spec 49448 1 49515
mp 2134 49516 2542
mp 637 49517 2542
mp 49416 49438 49518
mp 49172 49415 49519
mp 2140 2542 49520
+ 1785 1911
+ 1802 1917
= 49522 49523
* 1084 390
+ 49525 1779
+ 49526 34374
+ 1892 690
+ 49528 36295
+ 49527 49529
+ 1764 36865
+ 49531 34380
+ 709 1914
+ 49533 36290
+ 49532 49534
= 49530 49535
+ 49527 49184
+ 49529 1
+ 49537 49538
+ 49532 49186
+ 49534 49187
+ 49540 49541
= 49539 49542
imp 49189 49543
imp 49536 49544
* 1081 386
+ 49546 49525
+ 49547 34456
+ 719 428
+ 49548 49549
* 1081 390
+ 49179 49551
+ 49552 34462
+ 710 411
+ 49553 49554
= 49550 49555
+ 49548 1765
+ 49549 1
+ 49557 49558
+ 49553 1750
+ 49554 5
+ 49560 49561
= 49559 49562
imp 49204 49563
imp 49556 49564
all 49565
+ 2935 49546
+ 49567 34506
+ 1752 696
+ 49569 12859
+ 49568 49570
* 1077 386
+ 2861 49572
+ 49573 34511
+ 1780 708
+ 49575 12864
+ 49574 49576
= 49571 49577
+ 49568 49180
+ 49570 1
+ 49579 49580
+ 49574 17
+ 49576 5
+ 49582 49583
= 49581 49584
imp 49221 49585
imp 49578 49586
all 49587
all 49588
* 1074 371
+ 49590 2935
+ 49591 34704
+ 49592 1802
+ 2928 6807
+ 49594 34709
+ 49595 1785
= 49593 49596
+ 49592 94
+ 1802 1
+ 49598 49599
+ 49595 17
+ 1785 5
+ 49601 49602
= 49600 49603
imp 634 49604
imp 49597 49605
all 49606
all 49607
all 49608
* 1080 374
+ 49610 49590
+ 49611 34747
+ 49612 391
+ 49235 6902
+ 49614 34752
+ 49615 49527
= 49613 49616
+ 49612 94
+ 49618 2082
+ 49615 17
+ 49527 5
+ 49620 49621
= 49619 49622
imp 634 49623
imp 49617 49624
all 49625
all 49626
all 49627
all 49628
* 1083 370
+ 49630 49610
+ 49631 35573
+ 49632 391
* 1083 374
+ 49252 49634
+ 49635 35576
+ 49636 387
= 49633 49637
+ 49632 94
+ 49639 2082
+ 49636 17
+ 49641 2085
= 49640 49642
imp 634 49643
imp 49638 49644
all 49645
all 49646
all 49647
all 49648
all 49649
* 1076 689
+ 49651 49630
+ 49652 35626
+ 49653 391
= 49654 2079
+ 49653 94
+ 49656 2082
= 49657 2086
imp 634 49658
imp 49655 49659
all 49660
all 49661
all 49662
all 49663
all 49664
all 49665
spec 2096 1785 2542
spec 49666 1802 49667
spec 49650 1917 49668
spec 49629 1911 49669
spec 49609 1753 49670
spec 49589 1768 49671
spec 49566 1904 49672
spec 49545 1896 49673
+ 1784 477
+ 1801 463
= 49675 49676
+ 1781 1910
+ 1798 1916
= 49678 49679
+ 49526 49528
+ 49531 49533
= 49681 49682
+ 34374 1
+ 34380 36290
= 49684 49685
+ 49528 1
+ 49527 49687
= 49688 49535
imp 49686 49689
imp 49683 49690
+ 49547 719
+ 49552 710
= 49692 49693
+ 34456 1
+ 34462 5
= 49695 49696
+ 719 1
+ 49548 49698
+ 710 5
+ 49553 49700
= 49699 49701
imp 49697 49702
imp 49694 49703
all 49704
+ 49567 49569
+ 49573 49575
= 49706 49707
+ 34506 1
= 49709 18
+ 49569 1
+ 49568 49711
+ 49573 17
+ 49575 5
+ 49713 49714
= 49712 49715
imp 49710 49716
imp 49708 49717
all 49718
all 49719
+ 49591 1798
+ 49594 1781
= 49721 49722
+ 49591 94
+ 1798 1
+ 49724 49725
+ 49594 17
+ 1781 5
+ 49727 49728
= 49726 49729
imp 634 49730
imp 49723 49731
all 49732
all 49733
all 49734
+ 49611 391
+ 49614 49526
= 49736 49737
+ 49611 94
+ 49739 2082
+ 49614 17
+ 49526 5
+ 49741 49742
= 49740 49743
imp 634 49744
imp 49738 49745
all 49746
all 49747
all 49748
all 49749
+ 49631 391
+ 49635 387
= 49751 49752
+ 49631 94
+ 49754 2082
+ 49635 17
+ 49756 2085
= 49755 49757
imp 634 49758
imp 49753 49759
all 49760
all 49761
all 49762
all 49763
all 49764
+ 49652 391
= 49766 2079
+ 49652 94
+ 49768 2082
= 49769 2086
imp 634 49770
imp 49767 49771
all 49772
all 49773
all 49774
all 49775
all 49776
all 49777
spec 2096 1781 2542
spec 49778 1798 49779
spec 49765 1916 49780
spec 49750 1910 49781
spec 49735 1784 49782
spec 49720 1801 49783
spec 49705 463 49784
spec 49691 477 49785
+ 1892 700
+ 49526 49787
+ 709 1909
+ 49531 49789
= 49788 49790
imp 49441 49791
imp 49312 49792
+ 49547 693
+ 49552 701
= 49794 49795
imp 11601 49796
imp 49323 49797
all 49798
+ 2935 36868
+ 49800 36799
+ 2861 36897
+ 49802 36791
= 49801 49803
imp 49455 49804
imp 49332 49805
all 49806
all 49807
spec 49357 387 49408
spec 49808 391 49809
spec 49799 5 49810
spec 49793 1 49811
mp 2131 49812 2542
mp 637 49813 2542
mp 49680 49786 49814
+ 406 1915
+ 34374 49816
+ 410 1903
+ 34380 49818
= 49817 49819
imp 49313 49820
imp 49440 49821
+ 34456 1910
+ 34462 1916
= 49823 49824
imp 666 49825
imp 2131 49826
all 49827
+ 34505 697
+ 49829 37612
+ 34450 36839
+ 49831 37605
= 49830 49832
imp 49333 49833
imp 49312 49834
all 49835
all 49836
spec 49472 386 49512
spec 49837 390 49838
spec 49828 94 49839
spec 49822 17 49840
mp 2134 49841 2542
mp 657 49842 2542
mp 49677 49815 49843
mp 49524 49674 49844
mp 49172 49845 49519
mp 2143 49521 49846
intro 49847
intro 49848
mp 637 2542 2542
intro 49850
intro 49851
mp 659 2542 49852
intro 49853
dne 49854
mp 637 49849 49855
intro 49856
mp 657 2542 2542
intro 49858
intro 49859
mp 659 2542 49860
intro 49861
dne 49862
mp 657 49857 49863
intro 49864
mp 660 49865 2542
intro 49866
mp 2134 2542 2542
intro 49868
intro 49869
mp 2136 2542 49870
intro 49871
dne 49872
mp 2134 49867 49873
intro 49874
mp 2131 2542 2542
intro 49876
intro 49877
mp 2136 2542 49878
intro 49879
dne 49880
mp 2131 49875 49881
intro 49882
mp 2137 49883 2542
intro 49884
intro 49885
gen 49886
gen 49887
gen 49888
gen 49889
gen 49890
gen 49891
gen 49892
gen 49893
gen 49894
gen 49895
gen 49896
gen 49897
gen 49898
gen 49899
gen 49900
gen 49901
mp 2164 49169 49902
intro 49903
= 2191 1
refl 95
law 49906
= 1 636
subst 49908 95 18 2542 49907
subst 49905 95 95 49907 49909
refl 18
law 49911
subst 49905 18 95 49910 49912
intro 49913
gen 49914
gen 49915
gen 49916
gen 49917
mp 2128 49904 49918
intro 49919
= 2362 2357
+ 473 1982
+ 459 1973
= 49922 49923
+ 12871 12887
+ 12875 12881
= 49925 49926
+ 12881 1
= 49928 38650
= 37573 12877
imp 49929 49930
imp 49927 49931
+ 424 480
+ 407 466
= 49933 49934
+ 466 1
+ 480 5
= 49936 49937
= 37585 37587
imp 49938 49939
imp 49935 49940
all 49941
+ 12855 17
+ 12851 36291
= 49943 49944
+ 36291 1
= 49946 18
+ 12851 5
= 37599 49948
imp 49947 49949
imp 49945 49950
all 49951
all 49952
+ 404 17
+ 421 94
= 49954 49955
+ 404 1
+ 421 5
= 49957 49958
imp 634 49959
imp 49956 49960
all 49961
all 49962
all 49963
+ 12850 17
= 49965 632
+ 12850 1
= 49967 636
imp 634 49968
imp 49966 49969
all 49970
all 49971
all 49972
all 49973
spec 644 473 2542
spec 49974 459 49975
spec 49964 1973 49976
spec 49953 1982 49977
spec 49942 1964 49978
spec 49932 1959 49979
= 650 11550
+ 37818 37345
+ 37820 37343
= 49982 49983
imp 49981 49984
= 2277 2287
+ 1896 1979
+ 1904 1970
= 49987 49988
imp 49986 49989
all 49990
= 3981 11596
+ 1908 1903
+ 49993 37371
+ 1894 1915
+ 49995 37369
= 49994 49996
imp 49992 49997
all 49998
all 49999
+ 1916 2099
+ 1910 2102
= 50001 50002
imp 663 50003
all 50004
all 50005
all 50006
= 11694 632
+ 690 1963
+ 50009 2099
+ 1957 700
+ 50011 2102
= 50010 50012
imp 50008 50013
all 50014
all 50015
all 50016
all 50017
spec 2110 386 2542
spec 50018 390 50019
spec 50007 387 50020
spec 50000 391 50021
spec 49991 94 50022
spec 49985 17 50023
mp 2080 50024 2542
mp 49924 49980 50025
+ 19650 1959
= 50027 39141
+ 1973 18478
+ 1982 19650
= 50029 50030
+ 12881 18488
+ 12887 39173
= 50032 50033
+ 39173 1
= 50035 39142
imp 50036 49929
imp 50034 50037
+ 466 40743
+ 480 41374
= 50039 50040
+ 41374 1
+ 40743 5
= 50042 50043
imp 50044 49938
imp 50041 50045
all 50046
+ 36291 17
+ 36297 42308
= 50048 50049
+ 42308 1
= 50051 18
+ 36297 5
= 49946 50053
imp 50052 50054
imp 50050 50055
all 50056
all 50057
+ 414 17
+ 431 94
= 50059 50060
+ 414 1
+ 431 5
= 50062 50063
imp 634 50064
imp 50061 50065
all 50066
all 50067
all 50068
+ 12865 17
= 50070 632
+ 12865 1
= 50072 636
imp 634 50073
imp 50071 50074
all 50075
all 50076
all 50077
all 50078
spec 644 1973 2542
spec 50079 1982 50080
spec 50069 19650 50081
spec 50058 18478 50082
spec 50047 1964 50083
spec 50038 1959 50084
= 50032 1
= 1 50033
= 50033 1
+ 18478 19118
+ 18488 19125
= 50090 1
+ 18476 38771
+ 18486 38773
= 50093 18639
refl 50092
law 50095
subst 50094 38771 38716 38780 50096
spec 18961 19118 18967
subst 50091 50092 38731 50097 50098
subst 50091 38731 38655 38740 50099
+ 18478 19650
+ 18488 39173
= 50102 18959
refl 50101
law 50104
subst 50103 19650 19118 19651 50105
+ 1 39173
= 50033 50107
refl 50030
law 50109
subst 50108 1982 18478 19063 50110
subst 50088 50101 50089 50106 50111
subst 50088 50089 38655 50100 50112
subst 50087 50030 38655 50113 50110
+ 19118 18478
+ 19125 18488
= 50116 1
+ 19116 39062
+ 19117 39064
= 50119 19259
refl 50118
law 50121
subst 50120 39062 38654 39082 50122
spec 19568 18478 19574
subst 50117 50118 38655 50123 50124
+ 1 18488
= 50032 50126
refl 50029
law 50128
subst 50127 1973 19118 19666 50129
subst 50086 50115 38655 50125 50130
subst 50086 38655 50030 50114 50131
mp 50031 50085 50132
+ 19005 1959
+ 19438 1964
= 50134 50135
+ 19650 19438
+ 18478 19005
= 50137 50138
+ 39173 19441
+ 18488 48359
= 50140 50141
+ 48359 1
+ 19441 12876
= 50143 50144
imp 50145 50036
imp 50142 50146
+ 41374 19870
+ 40743 20511
= 50148 50149
+ 20511 1
+ 19870 5
= 50151 50152
imp 50153 50044
imp 50150 50154
all 50155
+ 42308 17
+ 12895 20202
+ 40755 50158
= 50157 50159
+ 50158 1
= 50161 18
+ 40755 5
= 50051 50163
imp 50162 50164
imp 50160 50165
all 50166
all 50167
+ 24110 17
+ 22851 94
= 50169 50170
+ 24110 1
+ 22851 5
= 50172 50173
imp 634 50174
imp 50171 50175
all 50176
all 50177
all 50178
+ 821 12917
+ 50180 17
= 50181 632
+ 50180 1
= 50183 636
imp 634 50184
imp 50182 50185
all 50186
all 50187
all 50188
all 50189
spec 644 19650 2542
spec 50190 18478 50191
spec 50179 19005 50192
spec 50168 19438 50193
spec 50156 1964 50194
spec 50147 1959 50195
= 636 2191
+ 19124 2098
+ 18475 67
+ 50198 50199
+ 18486 1963
+ 18484 56
+ 50201 50202
= 50200 50203
imp 50197 50204
= 2084 3856
+ 1977 1958
+ 66 1963
+ 50207 50208
+ 1962 1969
+ 1957 67
+ 50210 50211
= 50209 50212
imp 50206 50213
all 50214
all 50215
+ 1970 2099
+ 1979 2102
= 50217 50218
imp 657 50219
all 50220
all 50221
all 50222
= 3923 632
+ 1902 1963
+ 50225 2099
+ 1957 1895
+ 50227 2102
= 50226 50228
imp 50224 50229
all 50230
all 50231
all 50232
all 50233
spec 2110 94 2542
spec 50234 17 50235
spec 50223 5 50236
spec 50216 1 50237
spec 2106 387 50238
spec 50205 391 50239
mp 634 50240 2542
mp 50139 50196 50241
+ 48359 12872
= 50243 1
+ 18572 47846
+ 18472 50245
= 1 50144
= 50144 1
+ 19438 18828
+ 19441 18831
= 50250 1
+ 18472 47846
+ 18572 50252
spec 38992 47846 38998
+ 19114 18828
+ 18572 50255
+ 18476 18831
+ 18475 50257
= 50258 19428
spec 39010 18474 39016
refl 50256
law 50261
subst 50259 50255 50252 50260 50262
spec 48309 18828 48310
subst 50251 50256 50253 50263 50264
subst 50251 50253 50246 50254 50265
= 50144 48308
refl 50135
law 50268
subst 50267 1964 18828 19028 50269
subst 50248 50249 50246 50266 50270
subst 50247 50135 50246 50271 50269
+ 18828 19438
+ 18831 19441
= 50274 1
+ 18474 19438
+ 18472 50276
+ 18484 19441
+ 18474 50278
= 50279 18818
= 50278 1
+ 18572 48228
+ 18475 48230
= 50283 19428
refl 50282
law 50285
subst 50284 48228 47846 48233 50286
spec 38706 19114 38707
subst 50281 50282 50245 50287 50288
refl 50277
law 50290
subst 50280 50276 50245 50289 50291
spec 48026 19438 48027
subst 50275 50277 50246 50292 50293
+ 18828 1959
+ 18831 12872
= 50296 48025
refl 50295
law 50298
subst 50297 1959 19438 19631 50299
= 50243 19635
refl 50134
law 50302
subst 50301 19005 18828 19009 50303
subst 50244 50295 50273 50300 50304
subst 50244 50273 50246 50294 50305
subst 50244 50246 50135 50272 50306
mp 50136 50242 50307
mp 50028 50133 50308
mp 49921 50026 50309
intro 50310
intro 50311
gen 50312
gen 50313
gen 50314
gen 50315
gen 50316
gen 50317
gen 50318
gen 50319
mp 2122 49920 50320
intro 50321
+ 2205 2202
+ 47853 47841
= 50324 1
= 1 47843
subst 50326 2103 47862 48325 48322
subst 48048 47862 2103 50327 48164
+ 47853 61
= 50324 50329
= 1 656
refl 631
law 50332
subst 50331 631 632 2542 50333
refl 50323
law 50335
subst 50330 632 631 50334 50336
subst 50325 2207 2103 50328 50337
+ 23895 47841
= 47842 50339
subst 50340 631 632 2542 48433
subst 48331 50323 2103 50338 50341
= 1 47842
subst 50343 2203 47865 48436 48433
subst 47998 47865 2203 50344 48042
subst 47998 2203 2103 50342 50345
intro 50346
gen 50347
gen 50348
gen 50349
gen 50350
gen 50351
gen 50352
mp 2111 50322 50353
intro 50354
+ 375 391
+ 50356 2085
= 50357 1
+ 2078 95
+ 650 636
= 50360 1
+ 2079 95
+ 11550 636
= 50363 1
+ 2079 18
+ 11550 2191
= 50366 1
+ 17 3880
+ 5 50368
+ 2081 2084
= 1 50370
= 50370 1
+ 4354 2289
+ 94 386
+ 50374 4354
= 50375 1
+ 17 43269
spec 41577 3880 41583
+ 390 2289
+ 17 50379
+ 386 4354
+ 94 50381
= 50382 95
= 50381 1
+ 5 2079
+ 17 11550
= 50386 25
spec 47090 387 47091
refl 50385
law 50389
subst 50387 2079 3880 50388 50390
spec 43737 387 43738
subst 50384 50385 43269 50391 50392
refl 50380
law 50394
subst 50383 50379 43269 50393 50395
+ 50374 1
= 50397 42669
spec 41599 390 41600
spec 50398 2289 50399
subst 50376 50380 50377 50396 50400
subst 50376 50377 50369 50378 50401
+ 4354 2085
+ 50374 2084
= 50404 50397
refl 50403
law 50406
subst 50405 2085 2289 44212 50407
+ 1 2084
= 50370 50409
spec 47090 17 47091
refl 2086
law 50412
subst 50410 2084 4354 50411 50413
subst 50372 50403 50373 50408 50414
subst 50372 50373 50369 50402 50415
subst 50371 2086 50369 50416 50413
+ 3880 774
+ 11551 2192
= 50419 1
+ 5 4354
+ 387 50421
+ 17 50374
+ 390 50423
= 50424 1
+ 387 4354
+ 5 50426
+ 390 50374
+ 17 50428
= 50429 25
spec 42616 390 42617
refl 50427
law 50432
subst 50430 50426 50368 50431 50433
spec 45087 4354 45088
subst 50425 50427 50369 50434 50435
+ 390 774
+ 387 50437
+ 386 2192
+ 390 50439
= 50440 3925
= 50439 1
+ 5 2084
+ 17 2081
= 50444 25
refl 50443
law 50446
subst 50445 2084 4354 50411 50447
spec 43737 17 43738
subst 50442 50443 50421 50448 50449
refl 50438
law 50451
subst 50441 50437 50421 50450 50452
+ 11551 1
= 50454 43719
spec 42998 390 42999
spec 50455 774 50456
subst 50420 50438 50422 50453 50457
subst 50420 50422 50369 50436 50458
+ 3880 18
+ 11551 2191
= 50461 50454
refl 50460
law 50463
subst 50462 18 774 38926 50464
+ 1 2191
= 50366 50466
refl 50365
law 50468
subst 50467 2079 3880 50388 50469
subst 50367 50460 50418 50465 50470
subst 50367 50418 50369 50459 50471
subst 50367 50369 2086 50417 50472
+ 11550 1
= 50474 50366
subst 50475 18 95 49909 50469
subst 50364 50365 2086 50473 50476
+ 1 636
= 50478 50363
= 1 650
refl 2078
law 50481
subst 50480 2078 2079 2542 50482
refl 50362
law 50484
subst 50479 2079 2078 50483 50485
subst 50361 50362 2086 50477 50486
+ 94 44257
+ 1 50488
= 1 50360
+ 44257 775
+ 44262 785
= 50492 1
+ 1 50374
+ 391 50494
+ 391 375
+ 5 50496
+ 387 50497
= 50498 1
+ 391 50374
+ 1 50500
+ 387 50496
+ 5 50502
= 50503 8
spec 43678 386 43681
refl 50501
law 50506
subst 50504 50500 50488 50505 50507
spec 41682 50374 45921
subst 50499 50501 50489 50508 50509
+ 386 775
+ 391 50511
+ 375 785
+ 387 50513
= 50514 635
= 50513 1
+ 1 2081
+ 5 50356
= 50518 8
spec 46994 94 46995
refl 50517
law 50521
subst 50519 2081 50374 50520 50522
spec 42660 94 42728
subst 50516 50517 50494 50523 50524
refl 50512
law 50526
subst 50515 50511 50494 50525 50527
+ 44262 1
= 50529 42707
spec 44052 386 44053
spec 50530 775 50531
subst 50493 50512 50495 50528 50532
subst 50493 50495 50489 50510 50533
+ 44257 95
+ 44262 636
= 50536 50529
refl 50535
law 50538
subst 50537 95 775 38969 50539
= 50360 50478
spec 46994 391 46995
refl 50359
law 50543
subst 50541 2078 44257 50542 50544
subst 50361 50535 50491 50540 50545
subst 50361 50491 50489 50534 50546
subst 50490 50359 50489 50547 50544
+ 50374 2279
+ 50496 2289
= 50550 1
+ 94 44258
spec 41580 44257 41685
+ 386 2279
+ 94 50554
+ 375 2289
+ 391 50556
= 50557 2082
= 50556 1
+ 1 2078
+ 5 650
= 50561 8
refl 50560
law 50563
subst 50562 2078 44257 50542 50564
spec 42660 391 42728
subst 50559 50560 44258 50565 50566
refl 50555
law 50568
subst 50558 50554 44258 50567 50569
+ 50496 1
= 50571 43772
spec 41699 386 41700
spec 50572 2279 50573
subst 50551 50555 50552 50570 50574
subst 50551 50552 50489 50553 50575
+ 50374 2082
+ 50496 2085
= 50578 50571
refl 50577
law 50580
subst 50579 2082 2279 43211 50581
+ 1 2085
= 50357 50583
refl 2083
law 50585
subst 50584 2081 50374 50520 50586
subst 50358 50577 50549 50582 50587
subst 50358 50549 50489 50576 50588
subst 50358 50489 50359 50548 50589
subst 50358 50359 2086 50487 50590
intro 50591
intro 50592
gen 50593
gen 50594
gen 50595
gen 50596
gen 50597
gen 50598
gen 50599
gen 50600
mp 2097 50355 50601
intro 50602
mp 1876 2542 2542
intro 50604
intro 50605
mp 1878 2542 50606
intro 50607
dne 50608
mp 1873 2542 2542
intro 50610
intro 50611
mp 1875 50609 50612
intro 50613
dne 50614
mp 1870 2542 2542
intro 50616
intro 50617
mp 1872 50615 50618
intro 50619
dne 50620
mp 1867 2542 2542
intro 50622
intro 50623
mp 1869 50621 50624
intro 50625
dne 50626
mp 1467 2542 2542
intro 50628
intro 50629
mp 1866 50627 50630
intro 50631
dne 50632
intro 50633
mp 2077 50603 50634
intro 50635
= 0 141
= 6422 141
imp 50638 87
all 50639
imp 50640 87
= 6422 5
imp 50642 87
all 50643
imp 50644 87
= 0 1
imp 50646 87
imp 50645 50647
spec 123 0 2542
spec 50648 141 50649
+ 51 140
= 50651 141
spec 50639 140 2542
= 50651 1
= 1 141
subst 50655 141 48465 48763 48760
= 50651 6422
refl 50651
law 50658
subst 50657 140 48464 48758 50659
subst 50654 48465 141 50656 50660
mp 50652 50653 50661
intro 50662
mp 50641 50650 50663
= 2068 1
mp 2070 2542 2542
intro 50666
intro 50667
mp 2074 2542 50668
intro 50669
dne 50670
subst 50665 2069 0 48939 50671
= 1 2068
= 2068 1951
refl 2068
law 50675
subst 50674 141 48465 48763 50676
subst 50665 48710 48465 48714 50677
subst 50673 2068 48465 50678 50676
subst 48725 48465 2068 50679 48763
subst 48725 2068 0 50672 50680
subst 50655 141 0 50681 48760
mp 50637 50664 50682
intro 50683
mp 2076 50636 50684
intro 50685
mp 1937 2542 2542
intro 50687
intro 50688
mp 2065 2542 50689
intro 50690
dne 50691
intro 50692
mp 2067 50686 50693
intro 50694
mp 927 2542 2542
intro 50696
intro 50697
mp 1878 2542 50698
intro 50699
dne 50700
intro 50701
mp 1880 50695 50702
intro 50703
+ 533 370
+ 540 689
= 50705 50706
+ 544 371
+ 547 374
= 50708 50709
imp 50710 87
imp 50707 50711
imp 50712 87
imp 50713 87
all 50714
imp 50715 87
imp 50716 87
all 50717
imp 50718 87
imp 50719 87
all 50720
imp 50721 87
imp 50722 87
all 50723
imp 50724 87
+ 533 689
+ 540 691
= 50726 50727
+ 544 374
+ 547 370
= 50729 50730
imp 50731 87
imp 50728 50732
imp 50733 87
imp 50734 87
all 50735
imp 50736 87
imp 50737 87
all 50738
imp 50739 87
imp 50740 87
all 50741
imp 50742 87
imp 50743 87
all 50744
imp 50745 87
+ 533 691
+ 540 686
= 50747 50748
+ 544 370
+ 547 689
= 50750 50751
imp 50752 87
imp 50749 50753
imp 50754 87
imp 50755 87
all 50756
imp 50757 87
imp 50758 87
all 50759
imp 50760 87
imp 50761 87
all 50762
imp 50763 87
imp 50764 87
all 50765
imp 50766 87
imp 607 87
imp 50768 3106
mp 50768 2542 2542
mp 3106 2542 50770
intro 50771
imp 3106 87
imp 50773 3106
mp 50773 2542 2542
mp 3106 2542 50775
intro 50776
dne 50777
intro 50778
+ 533 942
+ 540 934
= 50780 50781
+ 544 961
+ 547 952
= 50783 50784
imp 50785 87
imp 50782 50786
imp 50787 87
imp 50788 87
all 50789
imp 50790 87
imp 50791 87
all 50792
imp 50793 87
imp 50794 87
all 50795
imp 50796 87
imp 50797 87
all 50798
imp 50799 87
+ 929 1752
+ 2770 50801
+ 533 50802
+ 958 1780
+ 2762 50804
+ 540 50805
= 50803 50806
+ 937 36837
+ 50808 6514
+ 50809 50801
+ 544 50810
+ 2775 1797
+ 50812 6507
+ 50813 50804
+ 547 50814
= 50811 50815
imp 50816 87
imp 50807 50817
imp 50818 87
imp 50819 87
all 50820
imp 50821 87
imp 50822 87
all 50823
imp 50824 87
imp 50825 87
all 50826
imp 50827 87
imp 50828 87
all 50829
imp 50830 87
imp 6576 87
= 590 6560
imp 50833 87
imp 6558 50834
imp 50835 87
imp 50836 87
all 50837
imp 50838 87
imp 50839 87
all 50840
imp 50841 87
imp 50842 87
all 50843
imp 50844 87
imp 50845 87
all 50846
imp 50847 87
imp 50832 50848
imp 50831 50849
+ 1324 1781
+ 533 50851
+ 1332 1798
+ 540 50853
= 50852 50854
+ 36867 6611
+ 50856 1781
+ 544 50857
+ 36879 6604
+ 50859 1798
+ 547 50860
= 50858 50861
imp 50862 87
imp 50855 50863
imp 50864 87
imp 50865 87
all 50866
imp 50867 87
imp 50868 87
all 50869
imp 50870 87
imp 50871 87
all 50872
imp 50873 87
imp 50874 87
all 50875
imp 50876 87
imp 6669 87
imp 6651 593
imp 50879 87
imp 50880 87
all 50881
imp 50882 87
imp 50883 87
all 50884
imp 50885 87
imp 50886 87
all 50887
imp 50888 87
imp 50889 87
all 50890
imp 50891 87
imp 50878 50892
imp 50877 50893
all 50894
* 1077 390
+ 1349 50896
+ 36865 1797
+ 50897 50898
+ 533 50899
+ 1320 49551
+ 1779 36837
+ 50901 50902
+ 540 50903
= 50900 50904
+ 36878 36895
+ 6703 49525
+ 50906 50907
+ 50908 50898
+ 544 50909
+ 36906 36866
+ 1340 1764
+ 50911 50912
+ 50913 50902
+ 547 50914
= 50910 50915
imp 50916 87
imp 50905 50917
imp 50918 87
imp 50919 87
all 50920
imp 50921 87
imp 50922 87
all 50923
imp 50924 87
imp 50925 87
all 50926
imp 50927 87
imp 50928 87
all 50929
imp 50930 87
imp 6766 87
= 587 6747
imp 50933 593
imp 50934 87
imp 50935 87
all 50936
imp 50937 87
imp 50938 87
all 50939
imp 50940 87
imp 50941 87
all 50942
imp 50943 87
imp 50944 87
all 50945
imp 50946 87
imp 50932 50947
imp 50931 50948
all 50949
all 50950
* 1074 390
+ 49572 50952
+ 50953 36879
+ 533 50954
* 1074 386
+ 50956 50896
+ 50957 36867
+ 540 50958
= 50955 50959
* 1074 391
+ 36906 50961
+ 50962 49552
+ 50963 36879
+ 544 50964
* 1074 387
+ 50966 36895
+ 50967 49547
+ 50968 36867
+ 547 50969
= 50965 50970
imp 50971 87
imp 50960 50972
imp 50973 87
imp 50974 87
all 50975
imp 50976 87
imp 50977 87
all 50978
imp 50979 87
imp 50980 87
all 50981
imp 50982 87
imp 50983 87
all 50984
imp 50985 87
imp 6791 87
imp 50987 607
imp 50986 50988
all 50989
all 50990
all 50991
* 1080 390
+ 50956 50993
+ 36906 423
+ 50994 50995
+ 533 50996
* 1080 386
+ 50998 50952
+ 405 36895
+ 50999 51000
+ 540 51001
= 50997 51002
* 1080 391
+ 50966 51004
+ 429 50896
+ 51005 51006
+ 51007 50995
+ 544 51008
* 1080 387
+ 51010 50961
+ 49572 413
+ 51011 51012
+ 51013 51000
+ 547 51014
= 51009 51015
imp 51016 87
imp 51003 51017
imp 51018 87
imp 51019 87
all 51020
imp 51021 87
imp 51022 87
all 51023
imp 51024 87
imp 51025 87
all 51026
imp 51027 87
imp 51028 87
all 51029
imp 51030 87
imp 6883 87
imp 51032 607
imp 51031 51033
all 51034
all 51035
all 51036
all 51037
* 1083 390
+ 50998 51039
+ 51040 424
+ 533 51041
* 1083 386
+ 51043 50993
+ 51044 407
+ 540 51045
= 51042 51046
* 1083 391
+ 51010 51048
+ 51049 431
+ 51050 424
+ 544 51051
* 1083 387
+ 51053 51004
+ 51054 414
+ 51055 407
+ 547 51056
= 51052 51057
imp 51058 87
imp 51047 51059
imp 51060 87
imp 51061 87
all 51062
imp 51063 87
imp 51064 87
all 51065
imp 51066 87
imp 51067 87
all 51068
imp 51069 87
imp 51070 87
all 51071
imp 51072 87
imp 6961 87
imp 51074 607
imp 51073 51075
all 51076
all 51077
all 51078
all 51079
all 51080
* 1076 390
+ 419 51082
+ 51083 424
+ 533 51084
* 1076 386
+ 51086 403
+ 51087 407
+ 540 51088
= 51085 51089
* 1076 391
+ 426 51091
+ 51092 431
+ 51093 424
+ 544 51094
* 1076 387
+ 51096 410
+ 51097 414
+ 51098 407
+ 547 51099
= 51095 51100
imp 51101 87
imp 51090 51102
imp 51103 87
imp 51104 87
all 51105
imp 51106 87
imp 51107 87
all 51108
imp 51109 87
imp 51110 87
all 51111
imp 51112 87
imp 51113 87
all 51114
imp 51115 87
imp 7045 87
imp 51117 607
imp 51116 51118
all 51119
all 51120
all 51121
all 51122
all 51123
all 51124
spec 616 370 2545
spec 51125 374 51126
spec 51081 371 51127
spec 51038 375 51128
spec 50992 370 51129
spec 50951 374 51130
spec 50895 371 51131
spec 50850 375 51132
+ 94 814
+ 17 806
= 51134 51135
+ 5 833
+ 1 824
= 51137 51138
imp 51139 87
imp 51136 51140
imp 51141 87
+ 544 387
= 51143 6482
imp 51144 87
imp 6481 51145
imp 51146 87
imp 51147 87
all 51148
imp 51149 87
imp 51150 87
all 51151
imp 51152 87
imp 51153 87
all 51154
imp 51155 87
imp 51156 87
all 51157
imp 51158 87
* 370 689
+ 51160 34463
+ 801 811
+ 51161 51162
+ 391 51163
+ 940 800
+ 830 826
+ 51165 51166
+ 94 51167
= 51164 51168
* 374 689
+ 51170 820
+ 34376 51171
+ 51172 51166
+ 5 51173
= 25 51174
imp 51175 87
imp 51169 51176
imp 51177 87
+ 533 6503
+ 540 6500
= 51179 51180
+ 547 6509
= 590 51182
imp 51183 87
imp 51181 51184
imp 51185 87
imp 51186 87
all 51187
imp 51188 87
imp 51189 87
all 51190
imp 51191 87
imp 51192 87
all 51193
imp 51194 87
imp 51195 87
all 51196
imp 51197 87
imp 51178 51198
imp 51159 51199
+ 544 390
+ 547 386
= 51201 51202
imp 51203 87
imp 6581 51204
imp 51205 87
imp 51206 87
all 51207
imp 51208 87
imp 51209 87
all 51210
imp 51211 87
imp 51212 87
all 51213
imp 51214 87
imp 51215 87
all 51216
imp 51217 87
+ 933 802
+ 387 51219
+ 941 810
+ 391 51221
= 51220 51222
imp 51223 3859
imp 51224 87
+ 533 6598
+ 540 6596
= 51226 51227
imp 51228 593
imp 51229 87
imp 51230 87
all 51231
imp 51232 87
imp 51233 87
all 51234
imp 51235 87
imp 51236 87
all 51237
imp 51238 87
imp 51239 87
all 51240
imp 51241 87
imp 51225 51242
imp 51218 51243
all 51244
+ 533 371
= 51246 6673
+ 544 386
+ 547 375
= 51248 51249
imp 51250 87
imp 51247 51251
imp 51252 87
imp 51253 87
all 51254
imp 51255 87
imp 51256 87
all 51257
imp 51258 87
imp 51259 87
all 51260
imp 51261 87
imp 51262 87
all 51263
imp 51264 87
+ 6502 51161
+ 387 51266
= 2084 51267
imp 51268 3883
imp 51269 87
+ 540 6690
= 587 51271
imp 51272 593
imp 51273 87
imp 51274 87
all 51275
imp 51276 87
imp 51277 87
all 51278
imp 51279 87
imp 51280 87
all 51281
imp 51282 87
imp 51283 87
all 51284
imp 51285 87
imp 51270 51286
imp 51265 51287
all 51288
all 51289
imp 660 607
imp 585 51291
all 51292
all 51293
all 51294
= 568 50709
imp 51296 87
imp 50707 51297
imp 51298 87
imp 51299 87
all 51300
imp 51301 87
imp 51302 87
all 51303
imp 51304 87
imp 51305 87
all 51306
imp 51307 87
imp 51308 87
all 51309
imp 51310 87
imp 3929 607
imp 51311 51312
all 51313
all 51314
all 51315
all 51316
imp 50728 571
imp 51318 87
imp 51319 87
all 51320
imp 51321 87
imp 51322 87
all 51323
imp 51324 87
imp 51325 87
all 51326
imp 51327 87
imp 51328 87
all 51329
imp 51330 87
imp 3958 607
imp 51331 51332
all 51333
all 51334
all 51335
all 51336
all 51337
= 565 50748
imp 51339 571
imp 51340 87
imp 51341 87
all 51342
imp 51343 87
imp 51344 87
all 51345
imp 51346 87
imp 51347 87
all 51348
imp 51349 87
imp 51350 87
all 51351
imp 51352 87
imp 3984 607
imp 51353 51354
all 51355
all 51356
all 51357
all 51358
all 51359
all 51360
all 51295
all 51362
all 51363
all 51364
+ 690 52
+ 530 51366
+ 51367 374
+ 538 700
+ 537 51369
+ 51370 370
= 51368 51371
+ 535 709
+ 532 51373
+ 51374 51366
+ 51375 375
+ 717 529
+ 539 51377
+ 51378 51369
+ 51379 371
= 51376 51380
imp 51381 87
imp 51372 51382
imp 51383 87
imp 51384 87
all 51385
imp 51386 87
imp 51387 87
all 51388
imp 51389 87
imp 51390 87
all 51391
imp 51392 87
imp 51393 87
all 51394
imp 51395 87
+ 51367 390
+ 51370 386
= 51397 51398
+ 51375 391
+ 51379 387
= 51400 51401
imp 51402 87
imp 51399 51403
imp 51404 87
imp 51405 87
all 51406
imp 51407 87
imp 51408 87
all 51409
imp 51410 87
imp 51411 87
all 51412
imp 51413 87
imp 51414 87
all 51415
imp 51416 87
imp 660 51417
imp 51396 51418
all 51419
all 51420
all 51421
all 51422
all 51423
all 51424
all 51425
all 51426
+ 530 693
+ 51428 374
+ 537 701
+ 51430 370
= 51429 51431
+ 532 710
+ 51433 693
+ 51434 375
+ 539 719
+ 51436 701
+ 51437 371
= 51435 51438
imp 51439 87
imp 51432 51440
imp 51441 87
imp 51442 87
all 51443
imp 51444 87
imp 51445 87
all 51446
imp 51447 87
imp 51448 87
all 51449
imp 51450 87
imp 51451 87
all 51452
imp 51453 87
+ 51428 390
+ 51430 386
= 51455 51456
+ 51434 391
+ 51437 387
= 51458 51459
imp 51460 87
imp 51457 51461
imp 51462 87
imp 51463 87
all 51464
imp 51465 87
imp 51466 87
all 51467
imp 51468 87
imp 51469 87
all 51470
imp 51471 87
imp 51472 87
all 51473
imp 51474 87
imp 660 51475
imp 51454 51476
all 51477
all 51478
all 51479
all 51480
all 51481
all 51482
all 51483
all 51484
all 51485
+ 528 687
+ 51487 693
+ 51488 374
+ 696 536
+ 51490 701
+ 51491 370
= 51489 51492
+ 531 706
+ 51494 710
+ 51495 693
+ 51496 375
+ 714 48
+ 51498 719
+ 51499 701
+ 51500 371
= 51497 51501
imp 51502 87
imp 51493 51503
imp 51504 87
imp 51505 87
all 51506
imp 51507 87
imp 51508 87
all 51509
imp 51510 87
imp 51511 87
all 51512
imp 51513 87
imp 51514 87
all 51515
imp 51516 87
+ 51488 390
+ 51491 386
= 51518 51519
+ 51496 391
+ 51500 387
= 51521 51522
imp 51523 87
imp 51520 51524
imp 51525 87
imp 51526 87
all 51527
imp 51528 87
imp 51529 87
all 51530
imp 51531 87
imp 51532 87
all 51533
imp 51534 87
imp 51535 87
all 51536
imp 51537 87
imp 660 51538
imp 51517 51539
all 51540
all 51541
all 51542
all 51543
all 51544
all 51545
all 51546
all 51547
all 51548
all 51549
spec 772 0 2542
spec 51550 51 51551
spec 51486 51 51552
spec 51427 0 51553
spec 51365 94 51554
spec 51361 17 51555
spec 51338 5 51556
spec 51317 1 51557
spec 51295 806 51558
spec 51290 814 51559
spec 51245 824 51560
spec 51200 833 51561
mp 607 51562 2542
+ 51167 94
+ 51163 391
= 51564 51565
+ 51173 1
+ 16475 808
+ 34381 51568
+ 51569 51162
+ 51570 17
= 51567 51571
imp 51572 87
imp 51566 51573
imp 51574 87
+ 17 51570
+ 1 51173
= 51576 51577
imp 51578 87
imp 51169 51579
imp 51580 87
imp 51575 51581
+ 51221 391
+ 51219 387
= 51583 51584
* 370 691
+ 51586 51170
+ 34458 51587
+ 51588 810
+ 51589 1
* 374 691
+ 51591 51160
+ 34464 51592
+ 51593 802
+ 51594 5
= 51590 51595
imp 51596 87
imp 51585 51597
imp 51598 87
+ 5 51594
+ 1 51589
= 51600 51601
imp 51602 87
imp 51223 51603
imp 51604 87
imp 51599 51605
all 51606
+ 51266 17
+ 6499 51165
+ 51609 390
= 51608 51610
+ 949 51586
+ 34507 51612
+ 51613 51161
+ 51614 1
* 370 686
+ 51616 931
+ 34512 51617
+ 51618 51165
+ 51619 5
= 51615 51620
imp 51621 87
imp 51611 51622
imp 51623 87
+ 390 51609
+ 17 51266
= 51625 51626
+ 5 51619
+ 1 51614
= 51628 51629
imp 51630 87
imp 51627 51631
imp 51632 87
imp 51624 51633
all 51634
all 51635
+ 94 942
+ 17 934
= 51637 51638
+ 5 961
+ 1 952
= 51640 51641
imp 51642 87
imp 51639 51643
imp 51644 87
imp 966 51645
all 51646
all 51647
all 51648
= 6510 636
imp 51650 87
imp 6505 51651
imp 51652 87
+ 94 6503
+ 17 6500
= 51654 51655
+ 1 6509
= 785 51657
imp 51658 87
imp 51656 51659
imp 51660 87
imp 51653 51661
all 51662
all 51663
all 51664
all 51665
imp 6600 658
imp 51667 87
+ 94 6598
+ 17 6596
= 51669 51670
imp 51671 788
imp 51672 87
imp 51668 51673
all 51674
all 51675
all 51676
all 51677
all 51678
= 6691 656
imp 51680 658
imp 51681 87
+ 17 6690
= 782 51683
imp 51684 788
imp 51685 87
imp 51682 51686
all 51687
all 51688
all 51689
all 51690
all 51691
all 51692
spec 798 806 2542
spec 51693 814 51694
spec 51679 824 51695
spec 51666 833 51696
spec 51649 94 51697
spec 51636 17 51698
spec 51607 5 51699
spec 51582 1 51700
mp 838 51701 2542
mp 51142 51563 51702
mp 50800 51133 51703
mp 50774 50779 51704
mp 3106 2542 51705
intro 51706
mp 50768 50772 51707
intro 51708
dne 51709
intro 51710
* 390 684
* 386 686
+ 51712 51713
* 387 691
+ 51715 20254
+ 51714 51716
+ 533 51717
* 386 684
* 390 686
+ 51719 51720
* 391 691
+ 51722 13046
+ 51721 51723
+ 540 51724
= 51718 51725
+ 13178 13065
* 391 684
* 387 686
+ 51728 51729
+ 51727 51730
+ 51731 51716
+ 544 51732
+ 13976 13055
* 387 684
* 391 686
+ 51735 51736
+ 51734 51737
+ 51738 51723
+ 547 51739
= 51733 51740
imp 51741 87
imp 51726 51742
imp 51743 87
imp 51744 87
all 51745
imp 51746 87
imp 51747 87
all 51748
imp 51749 87
imp 51750 87
all 51751
imp 51752 87
imp 51753 87
all 51754
imp 51755 87
* 386 1084
+ 51757 2779
+ 51720 12886
+ 51758 51759
+ 533 51760
+ 2786 51719
+ 51729 465
+ 51762 51763
+ 540 51764
= 51761 51765
+ 51713 423
* 387 1084
+ 51768 51712
+ 51767 51769
+ 51770 51759
+ 544 51771
+ 2763 479
* 390 1084
+ 51774 51735
+ 51773 51775
+ 51776 51763
+ 547 51777
= 51772 51778
imp 51779 87
imp 51766 51780
imp 51781 87
imp 51782 87
all 51783
imp 51784 87
imp 51785 87
all 51786
imp 51787 87
imp 51788 87
all 51789
imp 51790 87
imp 51791 87
all 51792
imp 51793 87
imp 51159 87
imp 51795 50848
imp 51794 51796
+ 2865 466
+ 533 51798
+ 2856 480
+ 540 51800
= 51799 51801
* 390 1081
+ 51803 51757
+ 407 51804
+ 51805 466
+ 544 51806
* 386 1081
+ 51808 51774
+ 424 51809
+ 51810 480
+ 547 51811
= 51807 51812
imp 51813 87
imp 51802 51814
imp 51815 87
imp 51816 87
all 51817
imp 51818 87
imp 51819 87
all 51820
imp 51821 87
imp 51822 87
all 51823
imp 51824 87
imp 51825 87
all 51826
imp 51827 87
imp 51218 87
imp 51829 50892
imp 51828 51830
all 51831
+ 2930 403
+ 405 479
+ 51833 51834
+ 533 51835
+ 2922 430
+ 464 423
+ 51837 51838
+ 540 51839
= 51836 51840
+ 422 410
* 386 1077
+ 51843 413
+ 51842 51844
+ 51845 51834
+ 544 51846
+ 426 406
+ 2937 36296
+ 51848 51849
+ 51850 51838
+ 547 51851
= 51847 51852
imp 51853 87
imp 51841 51854
imp 51855 87
imp 51856 87
all 51857
imp 51858 87
imp 51859 87
all 51860
imp 51861 87
imp 51862 87
all 51863
imp 51864 87
imp 51865 87
all 51866
imp 51867 87
imp 51265 87
imp 51869 50947
imp 51868 51870
all 51871
all 51872
+ 402 1783
+ 426 423
+ 51874 51875
+ 533 51876
+ 1799 420
+ 405 410
+ 51878 51879
+ 540 51880
= 51877 51881
+ 409 1767
+ 429 403
+ 51883 51884
+ 51885 51875
+ 544 51886
+ 1751 427
+ 419 413
+ 51888 51889
+ 51890 51879
+ 547 51891
= 51887 51892
imp 51893 87
imp 51882 51894
imp 51895 87
imp 51896 87
all 51897
imp 51898 87
imp 51899 87
all 51900
imp 51901 87
imp 51902 87
all 51903
imp 51904 87
imp 51905 87
all 51906
imp 51907 87
imp 51311 87
imp 51909 607
imp 51908 51910
all 51911
all 51912
all 51913
all 51914
+ 1801 424
+ 533 51916
+ 1784 407
+ 540 51918
= 51917 51919
+ 1753 431
+ 51921 424
+ 544 51922
+ 1768 414
+ 51924 407
+ 547 51925
= 51923 51926
imp 51927 87
imp 51920 51928
imp 51929 87
imp 51930 87
all 51931
imp 51932 87
imp 51933 87
all 51934
imp 51935 87
imp 51936 87
all 51937
imp 51938 87
imp 51939 87
all 51940
imp 51941 87
imp 51331 87
imp 51943 607
imp 51942 51944
all 51945
all 51946
all 51947
all 51948
all 51949
+ 419 1749
+ 51951 424
+ 533 51952
+ 1763 403
+ 51954 407
+ 540 51955
= 51953 51956
+ 426 1780
+ 51958 431
+ 51959 424
+ 544 51960
+ 1796 410
+ 51962 414
+ 51963 407
+ 547 51964
= 51961 51965
imp 51966 87
imp 51957 51967
imp 51968 87
imp 51969 87
all 51970
imp 51971 87
imp 51972 87
all 51973
imp 51974 87
imp 51975 87
all 51976
imp 51977 87
imp 51978 87
all 51979
imp 51980 87
imp 51353 87
imp 51982 607
imp 51981 51983
all 51984
all 51985
all 51986
all 51987
all 51988
all 51989
spec 616 94 2545
spec 51990 17 51991
spec 51950 5 51992
spec 51915 1 51993
spec 612 370 51994
spec 51873 374 51995
spec 51832 371 51996
spec 51797 375 51997
+ 386 853
+ 390 845
= 51999 52000
+ 387 872
+ 391 863
= 52002 52003
imp 52004 87
imp 52001 52005
imp 52006 87
+ 994 12901
+ 840 850
+ 52008 52009
+ 375 52010
+ 20254 839
+ 869 865
+ 52012 52013
+ 386 52014
= 52011 52015
+ 12899 856
+ 985 859
+ 52017 52018
+ 52019 52013
+ 387 52020
= 3925 52021
imp 52022 87
imp 52016 52023
imp 52024 87
+ 51720 51715
+ 51758 52026
+ 533 52027
+ 51729 13178
+ 51762 52029
+ 540 52030
= 52028 52031
+ 2763 13976
+ 52033 51775
+ 52034 52029
+ 547 52035
= 590 52036
imp 52037 87
imp 52032 52038
imp 52039 87
imp 52040 87
all 52041
imp 52042 87
imp 52043 87
all 52044
imp 52045 87
imp 52046 87
all 52047
imp 52048 87
imp 52049 87
all 52050
imp 52051 87
imp 52025 52052
imp 50725 52053
+ 51723 841
+ 371 52055
+ 51716 849
+ 375 52057
= 52056 52058
imp 52059 11602
imp 52060 87
+ 2865 51721
+ 533 52062
+ 2856 51714
+ 540 52064
= 52063 52065
imp 52066 593
imp 52067 87
imp 52068 87
all 52069
imp 52070 87
imp 52071 87
all 52072
imp 52073 87
imp 52074 87
all 52075
imp 52076 87
imp 52077 87
all 52078
imp 52079 87
imp 52061 52080
imp 50746 52081
all 52082
+ 52026 52008
+ 371 52084
= 3981 52085
imp 52086 11636
imp 52087 87
+ 2922 2855
+ 52089 51758
+ 540 52090
= 587 52091
imp 52092 593
imp 52093 87
imp 52094 87
all 52095
imp 52096 87
imp 52097 87
all 52098
imp 52099 87
imp 52100 87
all 52101
imp 52102 87
imp 52103 87
all 52104
imp 52105 87
imp 52088 52106
imp 50767 52107
all 52108
all 52109
imp 669 607
imp 3106 52111
all 52112
all 52113
all 52114
= 568 6560
imp 52116 87
imp 6558 52117
imp 52118 87
imp 52119 87
all 52120
imp 52121 87
imp 52122 87
all 52123
imp 52124 87
imp 52125 87
all 52126
imp 52127 87
imp 52128 87
all 52129
imp 52130 87
imp 11701 607
imp 52131 52132
all 52133
all 52134
all 52135
all 52136
imp 6651 571
imp 52138 87
imp 52139 87
all 52140
imp 52141 87
imp 52142 87
all 52143
imp 52144 87
imp 52145 87
all 52146
imp 52147 87
imp 52148 87
all 52149
imp 52150 87
imp 11729 607
imp 52151 52152
all 52153
all 52154
all 52155
all 52156
all 52157
= 565 6747
imp 52159 571
imp 52160 87
imp 52161 87
all 52162
imp 52163 87
imp 52164 87
all 52165
imp 52166 87
imp 52167 87
all 52168
imp 52169 87
imp 52170 87
all 52171
imp 52172 87
imp 11755 607
imp 52173 52174
all 52175
all 52176
all 52177
all 52178
all 52179
all 52180
spec 51365 386 51554
spec 52181 390 52182
spec 52158 387 52183
spec 52137 391 52184
spec 52115 845 52185
spec 52110 853 52186
spec 52083 863 52187
spec 52054 872 52188
mp 585 52189 2542
+ 52014 386
+ 52010 375
= 52191 52192
+ 52020 1
+ 848 12897
+ 971 847
+ 52195 52196
+ 52197 52009
+ 52198 390
= 52194 52199
imp 52200 87
imp 52193 52201
imp 52202 87
+ 390 52198
+ 1 52020
= 52204 52205
imp 52206 87
imp 52016 52207
imp 52208 87
imp 52203 52209
+ 52057 375
+ 52055 371
= 52211 52212
+ 24131 986
+ 52214 849
+ 52215 1
+ 23443 995
+ 52217 841
+ 52218 5
= 52216 52219
imp 52220 87
imp 52213 52221
imp 52222 87
+ 5 52218
+ 1 52215
= 52224 52225
imp 52226 87
imp 52059 52227
imp 52228 87
imp 52223 52229
all 52230
+ 52084 17
+ 52029 52012
+ 52233 374
= 52232 52234
+ 13055 12909
+ 51736 984
+ 52236 52237
+ 52238 52008
+ 52239 1
+ 976 51722
+ 23445 52241
+ 52242 52012
+ 52243 5
= 52240 52244
imp 52245 87
imp 52235 52246
imp 52247 87
+ 374 52233
+ 17 52084
= 52249 52250
+ 5 52243
+ 1 52239
= 52252 52253
imp 52254 87
imp 52251 52255
imp 52256 87
imp 52248 52257
all 52258
all 52259
+ 51724 17
+ 51717 94
= 52261 52262
+ 51739 1
+ 51732 5
= 52264 52265
imp 52266 87
imp 52263 52267
imp 52268 87
+ 94 51717
+ 17 51724
= 52270 52271
+ 5 51732
+ 1 51739
= 52273 52274
imp 52275 87
imp 52272 52276
imp 52277 87
imp 52269 52278
all 52279
all 52280
all 52281
+ 52030 17
+ 52027 94
= 52283 52284
+ 52035 1
= 52286 636
imp 52287 87
imp 52285 52288
imp 52289 87
+ 94 52027
+ 17 52030
= 52291 52292
+ 1 52035
= 785 52294
imp 52295 87
imp 52293 52296
imp 52297 87
imp 52290 52298
all 52299
all 52300
all 52301
all 52302
+ 52064 17
+ 52062 94
= 52304 52305
imp 52306 658
imp 52307 87
+ 94 52062
+ 17 52064
= 52309 52310
imp 52311 788
imp 52312 87
imp 52308 52313
all 52314
all 52315
all 52316
all 52317
all 52318
+ 52090 17
= 52320 656
imp 52321 658
imp 52322 87
+ 17 52090
= 782 52324
imp 52325 788
imp 52326 87
imp 52323 52327
all 52328
all 52329
all 52330
all 52331
all 52332
all 52333
spec 798 845 2542
spec 52334 853 52335
spec 52319 863 52336
spec 52303 872 52337
spec 52282 386 52338
spec 52260 390 52339
spec 52231 387 52340
spec 52210 391 52341
mp 877 52342 2542
mp 52007 52190 52343
mp 51756 51998 52344
mp 50769 51711 52345
intro 52346
mp 877 2542 2542
intro 52348
intro 52349
mp 879 2542 52350
intro 52351
dne 52352
mp 877 52347 52353
intro 52354
mp 838 2542 2542
intro 52356
intro 52357
mp 879 2542 52358
intro 52359
dne 52360
mp 838 52355 52361
intro 52362
mp 880 52363 2542
mp 3106 2542 52364
intro 52365
gen 52366
mp 882 2542 52367
intro 52368
dne 52369
mp 50767 2542 52370
intro 52371
gen 52372
mp 885 2542 52373
intro 52374
dne 52375
mp 50746 2542 52376
intro 52377
gen 52378
mp 888 2542 52379
intro 52380
dne 52381
mp 50725 2542 52382
intro 52383
gen 52384
mp 891 2542 52385
intro 52386
dne 52387
intro 52388
intro 52389
gen 52390
gen 52391
gen 52392
gen 52393
gen 52394
gen 52395
gen 52396
gen 52397
intro 52398
mp 903 50704 52399
intro 52400
= 44257 45041
imp 49313 52402
+ 5 375
= 52404 43580
imp 666 52405
all 52406
= 774 43250
imp 49333 52408
all 52409
all 52410
spec 780 386 2542
spec 52411 390 52412
spec 52407 94 52413
spec 52403 17 52414
mp 657 52415 2542
mp 784 2542 52416
= 48094 12093
imp 49441 52418
+ 5 390
= 52420 45871
imp 11601 52421
all 52422
= 774 45041
imp 49455 52424
all 52425
all 52426
spec 780 387 2542
spec 52427 391 52428
spec 52423 5 52429
spec 52419 1 52430
mp 637 52431 2542
mp 787 52417 52432
intro 52433
intro 52434
mp 637 52435 49855
intro 52436
mp 657 52437 49863
intro 52438
mp 660 52439 2542
intro 52440
gen 52441
gen 52442
gen 52443
gen 52444
gen 52445
gen 52446
gen 52447
gen 52448
mp 799 52401 52449
intro 52450
= 2192 1
subst 49905 95 775 38969 49909
= 1 2191
subst 52454 18 774 38926 49912
subst 52452 18 775 52453 52455
intro 52456
gen 52457
gen 52458
gen 52459
gen 52460
mp 781 52451 52461
intro 52462
+ 36852 36799
+ 52464 386
+ 36840 36791
+ 52466 375
= 52465 52467
+ 36843 38220
+ 52469 36799
+ 52470 387
+ 36855 38211
+ 52472 36791
+ 52473 390
= 52471 52474
imp 52475 87
imp 52468 52476
imp 52477 87
imp 52478 87
all 52479
imp 52480 87
imp 52481 87
all 52482
imp 52483 87
imp 52484 87
all 52485
imp 52486 87
imp 52487 87
all 52488
imp 52489 87
+ 36881 716
+ 52491 375
+ 36869 707
+ 52493 371
= 52492 52494
+ 36872 688
+ 52496 716
+ 52497 390
+ 36884 698
+ 52499 707
+ 52500 386
= 52498 52501
imp 52502 87
imp 52495 52503
imp 52504 87
imp 52505 87
all 52506
imp 52507 87
imp 52508 87
all 52509
imp 52510 87
imp 52511 87
all 52512
imp 52513 87
imp 52514 87
all 52515
imp 52516 87
+ 49474 36855
+ 52518 371
+ 49476 36843
+ 52520 374
= 52519 52521
+ 36900 36883
+ 52523 36852
+ 52524 36855
+ 52525 386
+ 36871 36911
+ 52527 36840
+ 52528 36843
+ 52529 375
= 52526 52530
imp 52531 87
imp 52522 52532
imp 52533 87
imp 52534 87
all 52535
imp 52536 87
imp 52537 87
all 52538
imp 52539 87
imp 52540 87
all 52541
imp 52542 87
imp 52543 87
all 52544
imp 52545 87
+ 49347 36884
+ 52547 374
+ 49350 36872
+ 52549 370
= 52548 52550
* 1074 5
+ 52552 36911
+ 52553 36881
+ 52554 36884
+ 52555 375
* 1074 1
+ 36900 52557
+ 52558 36869
+ 52559 36872
+ 52560 371
= 52556 52561
imp 52562 87
imp 52551 52563
imp 52564 87
imp 52565 87
all 52566
imp 52567 87
imp 52568 87
all 52569
imp 52570 87
imp 52571 87
all 52572
imp 52573 87
imp 52574 87
all 52575
imp 52576 87
+ 50896 36868
+ 52578 36855
+ 52579 371
+ 49551 36897
+ 52581 36843
+ 52582 374
= 52580 52583
+ 49525 697
+ 52523 52585
+ 52586 36855
+ 52587 386
+ 1764 36839
+ 52527 52589
+ 52590 36843
+ 52591 375
= 52588 52592
imp 52593 87
imp 52584 52594
imp 52595 87
imp 52596 87
all 52597
imp 52598 87
imp 52599 87
all 52600
imp 52601 87
imp 52602 87
all 52603
imp 52604 87
spec 52575 94 2542
+ 36879 716
+ 52607 375
+ 36867 707
+ 52609 371
= 52608 52610
+ 36872 1781
+ 52612 716
+ 52613 390
+ 36884 1798
+ 52615 707
+ 52616 386
= 52614 52617
imp 52618 87
imp 52611 52619
imp 52620 87
imp 52621 87
all 52622
imp 52623 87
imp 52624 87
all 52625
imp 52626 87
spec 52603 17 2542
+ 36837 685
+ 718 706
+ 52629 52630
+ 52631 386
+ 1797 36851
+ 687 692
+ 52633 52634
+ 52635 375
= 52632 52636
+ 36839 715
+ 52638 49575
+ 52639 52630
+ 52640 387
+ 697 36854
+ 52642 49569
+ 52643 52634
+ 52644 390
= 52641 52645
imp 52646 87
imp 52637 52647
imp 52648 87
imp 52649 87
all 52650
imp 52651 87
spec 52625 5 2542
spec 52650 1 2542
+ 718 714
+ 52629 52655
+ 52656 370
+ 687 699
+ 52633 52658
+ 52659 689
= 52657 52660
+ 36839 705
+ 52662 49575
+ 52663 52655
+ 52664 371
+ 697 36842
+ 52666 49569
+ 52667 52658
+ 52668 374
= 52665 52669
imp 52670 87
imp 52661 52671
imp 52672 87
+ 689 386
+ 370 375
= 52674 52675
= 11697 2277
imp 52677 87
imp 52676 52678
imp 52679 87
+ 52656 386
+ 52659 375
= 52681 52682
+ 52664 1
+ 52668 390
= 52684 52685
imp 52686 87
imp 52683 52687
imp 52688 87
imp 52680 52689
imp 52673 52690
+ 36879 698
+ 52692 689
+ 36867 688
+ 52694 691
= 52693 52695
+ 36881 1781
+ 52697 698
+ 52698 374
+ 36869 1798
+ 52700 688
+ 52701 370
= 52699 52702
imp 52703 87
imp 52696 52704
imp 52705 87
= 42817 42952
imp 52707 87
imp 2134 52708
imp 52709 87
+ 52692 375
+ 52694 371
= 52711 52712
+ 52698 1
+ 52701 5
= 52714 52715
imp 52716 87
imp 52713 52717
imp 52718 87
imp 52710 52719
imp 52706 52720
all 52721
+ 50896 36878
+ 52723 52633
+ 52724 691
+ 49551 36906
+ 52726 52629
+ 52727 686
= 52725 52728
+ 36895 36880
+ 52730 49526
+ 52731 52633
+ 52732 370
+ 36866 36908
+ 52734 49531
+ 52735 52629
+ 52736 689
= 52733 52737
imp 52738 87
imp 52729 52739
imp 52740 87
= 11752 2239
= 42821 43189
imp 52743 87
imp 52742 52744
imp 52745 87
+ 52724 17
+ 52727 374
= 52747 52748
+ 52732 1
+ 52736 5
= 52750 52751
imp 52752 87
imp 52749 52753
imp 52754 87
imp 52746 52755
imp 52741 52756
all 52757
all 52758
+ 50958 686
+ 50954 684
= 52760 52761
+ 50969 689
+ 50964 691
= 52763 52764
imp 52765 87
imp 52762 52766
imp 52767 87
+ 684 17
= 52769 44531
= 42885 42937
imp 52771 87
imp 52770 52772
imp 52773 87
+ 50958 17
+ 50954 94
= 52775 52776
+ 50969 1
+ 50964 5
= 52778 52779
imp 52780 87
imp 52777 52781
imp 52782 87
imp 52774 52783
imp 52768 52784
all 52785
all 52786
all 52787
+ 6815 50956
+ 52789 52726
+ 52790 684
+ 6807 50998
+ 52792 52723
+ 52793 1084
= 52791 52794
+ 50993 50966
+ 52796 49567
+ 52797 52726
+ 52798 391
+ 50952 51010
+ 52800 49573
+ 52801 52723
+ 52802 686
= 52799 52803
imp 52804 87
imp 52795 52805
imp 52806 87
+ 1084 17
+ 684 94
= 52808 52809
= 7871 636
imp 52811 87
imp 52810 52812
imp 52813 87
+ 52790 17
+ 52793 94
= 52815 52816
+ 52798 1
+ 52802 5
= 52818 52819
imp 52820 87
imp 52817 52821
imp 52822 87
imp 52814 52823
imp 52807 52824
all 52825
all 52826
all 52827
all 52828
+ 6896 50953
+ 52830 1084
+ 6904 50957
+ 52832 1081
= 52831 52833
+ 51044 49591
+ 52835 50953
+ 52836 391
+ 51040 49594
+ 52838 50957
+ 52839 387
= 52837 52840
imp 52841 87
imp 52834 52842
imp 52843 87
+ 1081 17
+ 1084 94
= 52845 52846
imp 52847 658
imp 52848 87
+ 52830 17
+ 52832 94
= 52850 52851
+ 52836 1
+ 52839 5
= 52853 52854
imp 52855 87
imp 52852 52856
imp 52857 87
imp 52849 52858
imp 52844 52859
all 52860
all 52861
all 52862
all 52863
all 52864
+ 6973 6895
+ 52866 52792
+ 52867 390
+ 49634 6978
+ 52869 52789
+ 52870 1077
= 52868 52871
+ 6985 51043
+ 52873 49611
+ 52874 52792
+ 52875 391
+ 6903 51086
+ 52877 49614
+ 52878 52789
+ 52879 387
= 52876 52880
imp 52881 87
imp 52872 52882
imp 52883 87
= 7909 656
imp 52885 658
imp 52886 87
+ 52867 17
+ 52870 94
= 52888 52889
+ 52875 1
+ 52879 5
= 52891 52892
imp 52893 87
imp 52890 52894
imp 52895 87
imp 52887 52896
imp 52884 52897
all 52898
all 52899
all 52900
all 52901
all 52902
all 52903
* 1073 370
+ 52905 6973
+ 52906 6904
+ 52907 390
* 1076 370
* 1073 374
+ 52909 52910
+ 52911 6896
+ 52912 386
= 52908 52913
* 1073 371
+ 52915 6985
+ 52916 49631
+ 52917 6904
+ 52918 391
* 1073 375
+ 6978 52920
+ 52921 49635
+ 52922 6896
+ 52923 387
= 52919 52924
imp 52925 87
imp 52914 52926
imp 52927 87
+ 52907 17
+ 52912 94
= 52929 52930
+ 52918 1
+ 52923 5
= 52932 52933
imp 52934 87
imp 52931 52935
imp 52936 87
imp 660 52937
imp 52928 52938
all 52939
all 52940
all 52941
all 52942
all 52943
all 52944
all 52945
* 1125 689
+ 52947 52905
+ 52948 52869
+ 52949 390
* 1073 689
* 1125 370
+ 52951 52952
+ 52953 52866
+ 52954 386
= 52950 52955
* 1125 374
+ 52957 52915
+ 52958 49652
+ 52959 52869
+ 52960 391
= 52961 650
imp 52962 87
imp 52956 52963
imp 52964 87
+ 52949 17
+ 52954 94
= 52966 52967
+ 52960 1
= 52969 665
imp 52970 87
imp 52968 52971
imp 52972 87
imp 660 52973
imp 52965 52974
all 52975
all 52976
all 52977
all 52978
all 52979
all 52980
all 52981
all 52982
* 1126 691
+ 52984 52947
+ 52985 52911
+ 52986 390
* 1125 691
* 1126 689
+ 52988 52989
+ 52990 52906
+ 52991 386
= 52987 52992
imp 52993 652
imp 52994 87
+ 52986 17
+ 52991 94
= 52996 52997
imp 52998 667
imp 52999 87
imp 660 53000
imp 52995 53001
all 53002
all 53003
all 53004
all 53005
all 53006
all 53007
all 53008
all 53009
all 53010
* 1122 686
+ 53012 52984
+ 53013 52953
+ 53014 390
= 53015 647
imp 53016 652
imp 53017 87
+ 53014 17
= 53019 662
imp 53020 667
imp 53021 87
imp 660 53022
imp 53018 53023
all 53024
all 53025
all 53026
all 53027
all 53028
all 53029
all 53030
all 53031
all 53032
all 53033
spec 682 694 2542
spec 53034 702 53035
spec 53011 712 53036
spec 52983 721 53037
spec 52946 370 53038
spec 52904 374 53039
spec 52865 371 53040
spec 52829 375 53041
spec 52788 386 53042
spec 52759 390 53043
spec 52722 387 53044
spec 52691 391 53045
mp 726 53046 2542
mp 654 53047 2542
mp 747 52654 53048
intro 53049
mp 52652 52653 53050
intro 53051
mp 52627 52628 53052
intro 53053
mp 52605 52606 53054
intro 53055
mp 52577 2542 53056
intro 53057
gen 53058
mp 728 2542 53059
intro 53060
dne 53061
mp 52546 2542 53062
intro 53063
gen 53064
mp 731 2542 53065
intro 53066
dne 53067
mp 52517 2542 53068
intro 53069
gen 53070
mp 734 2542 53071
intro 53072
dne 53073
mp 52490 2542 53074
intro 53075
gen 53076
mp 737 2542 53077
intro 53078
dne 53079
intro 53080
intro 53081
gen 53082
gen 53083
gen 53084
gen 53085
gen 53086
gen 53087
gen 53088
gen 53089
gen 53090
gen 53091
gen 53092
gen 53093
mp 773 52463 53094
intro 53095
+ 370 391
= 42821 53097
imp 49313 53098
imp 52676 53099
imp 666 52771
imp 2134 53101
all 53102
= 7871 43174
imp 49333 53104
imp 52742 53105
all 53106
all 53107
imp 634 7893
imp 52770 53109
all 53110
all 53111
all 53112
= 52808 632
= 7912 636
imp 634 53115
imp 53114 53116
all 53117
all 53118
all 53119
all 53120
spec 644 370 2542
spec 53121 374 53122
spec 53113 386 53123
spec 53108 390 53124
spec 53103 94 53125
spec 53100 17 53126
mp 648 53127 2542
mp 657 53128 2542
mp 663 2542 53129
= 46155 2277
= 11697 3954
imp 49441 53132
imp 53131 53133
imp 11601 52707
imp 648 53135
all 53136
= 11694 52675
imp 49455 52743
imp 53138 53139
all 53140
all 53141
imp 634 52771
imp 11727 53143
all 53144
all 53145
all 53146
= 11752 632
imp 634 52811
imp 53148 53149
all 53150
all 53151
all 53152
all 53153
spec 644 371 2542
spec 53154 375 53155
spec 53147 387 53156
spec 53142 391 53157
spec 53137 5 53158
spec 53134 1 53159
mp 651 53160 2542
mp 637 53161 2542
mp 666 53130 53162
intro 53163
intro 53164
mp 637 53165 49855
intro 53166
mp 657 53167 49863
intro 53168
mp 660 53169 2542
intro 53170
mp 651 2542 2542
intro 53172
intro 53173
mp 653 2542 53174
intro 53175
dne 53176
mp 651 53171 53177
intro 53178
mp 648 2542 2542
intro 53180
intro 53181
mp 653 2542 53182
intro 53183
dne 53184
mp 648 53179 53185
intro 53186
mp 654 53187 2542
intro 53188
intro 53189
gen 53190
gen 53191
gen 53192
gen 53193
gen 53194
gen 53195
gen 53196
gen 53197
gen 53198
gen 53199
gen 53200
gen 53201
mp 683 53096 53202
intro 53203
+ 635 2191
+ 636 2191
= 53205 53206
+ 631 1
= 44050 53208
= 11600 631
imp 53209 53210
+ 655 1
= 53212 8
= 655 5
imp 53213 53214
all 53215
spec 40 635 2542
spec 53216 636 53217
spec 53211 2191 53218
mp 53207 53219 2542
intro 53220
+ 11600 632
= 53222 1
+ 631 95
+ 656 636
= 53225 1
+ 632 18
+ 3856 2191
= 53228 1
+ 17 3829
+ 5 53230
+ 631 632
= 1 53232
= 53232 1
+ 785 2192
+ 48094 3829
= 53236 1
+ 391 2192
+ 5 53238
+ 387 3829
+ 17 53240
= 53241 25
= 53240 1
+ 17 632
+ 94 3856
= 53245 95
refl 53244
law 53247
subst 53246 632 3829 48155 53248
spec 45915 94 45916
subst 53243 53244 53230 53249 53250
refl 53239
law 53252
subst 53242 53238 53230 53251 53253
+ 48094 1
= 53255 43687
spec 43022 391 43023
spec 53256 2192 53257
subst 53237 53239 53231 53254 53258
+ 785 2191
+ 48094 632
= 53261 53255
refl 53260
law 53263
subst 53262 2191 2192 48451 53264
+ 1 632
= 53232 53266
refl 53206
law 53268
subst 53267 636 785 41590 53269
subst 53234 53260 53235 53265 53270
subst 53234 53235 53231 53259 53271
subst 53233 53206 53231 53272 53269
+ 3829 774
+ 3857 2192
= 53275 1
+ 94 41512
+ 391 41515
= 53278 1
+ 94 41511
+ 5 53280
+ 391 41514
+ 17 53282
= 53283 25
spec 42567 391 42568
refl 53281
law 53286
subst 53284 53280 53230 53285 53287
spec 43278 41511 43279
subst 53279 53281 53231 53288 53289
+ 391 774
+ 94 53291
+ 387 2192
+ 391 53293
= 53294 2082
= 53293 1
+ 5 508
+ 17 506
= 53298 25
refl 53297
law 53300
subst 53299 508 41511 41606 53301
spec 43688 17 43689
subst 53296 53297 41512 53302 53303
refl 53292
law 53305
subst 53295 53291 41512 53304 53306
+ 3857 1
= 53308 43677
spec 41699 391 41700
spec 53309 774 53310
subst 53276 53292 53277 53307 53311
subst 53276 53277 53231 53290 53312
+ 3829 18
+ 3857 2191
= 53315 53308
refl 53314
law 53317
subst 53316 18 774 38926 53318
= 53228 50466
refl 53227
law 53321
subst 53320 632 3829 48155 53322
subst 53229 53314 53274 53319 53323
subst 53229 53274 53231 53313 53324
subst 53229 53231 53206 53273 53325
= 50478 53228
+ 3856 1
= 53328 53228
subst 53329 18 95 49909 53322
subst 53327 632 631 50334 53330
subst 53226 53227 53206 53326 53331
+ 1 41515
= 1 53225
+ 48094 775
+ 782 785
= 53336 1
+ 17 41621
spec 42533 41514 43206
+ 387 775
+ 17 53340
+ 390 785
+ 94 53342
= 53343 95
= 53342 1
+ 1 506
+ 5 392
= 53347 8
refl 53346
law 53349
subst 53348 506 41514 41706 53350
spec 42625 94 42626
subst 53345 53346 41621 53351 53352
refl 53341
law 53354
subst 53344 53340 41621 53353 53355
+ 782 1
= 53357 42615
spec 41599 387 41600
spec 53358 775 53359
subst 53337 53341 53338 53356 53360
subst 53337 53338 53333 53339 53361
+ 48094 95
+ 782 636
= 53364 53357
refl 53363
law 53366
subst 53365 95 775 38969 53367
= 53225 50478
refl 53224
law 53370
subst 53369 631 48094 48119 53371
subst 53226 53363 53335 53368 53372
subst 53226 53335 53333 53362 53373
subst 53334 53224 53333 53374 53371
+ 786 2192
+ 52420 3829
= 53377 1
+ 1 53293
+ 390 3829
+ 5 53380
= 53381 8
= 53380 1
+ 94 392
= 53384 95
refl 53298
law 53386
subst 53385 506 41514 41706 53387
spec 42616 94 42617
subst 53383 53298 41515 53388 53389
refl 53379
law 53391
subst 53382 53293 41515 53390 53392
+ 52420 1
= 53394 42624
spec 22 387 44074
spec 53395 2192 53396
subst 53378 53379 53333 53393 53397
+ 786 2191
+ 52420 632
= 53400 53394
refl 53399
law 53402
subst 53401 2191 2192 48451 53403
= 53222 53266
refl 53205
law 53406
subst 53405 635 786 41690 53407
subst 53223 53399 53376 53404 53408
subst 53223 53376 53333 53398 53409
subst 53223 53333 53224 53375 53410
subst 53223 53224 53206 53332 53411
mp 53207 53221 53412
intro 53413
intro 53414
gen 53415
gen 53416
gen 53417
gen 53418
gen 53419
gen 53420
mp 645 53204 53421
intro 53422
mp 626 2542 2542
intro 53424
intro 53425
mp 628 2542 53426
intro 53427
dne 53428
mp 623 2542 2542
intro 53430
intro 53431
mp 625 53429 53432
intro 53433
dne 53434
mp 620 2542 2542
intro 53436
intro 53437
mp 622 53435 53438
intro 53439
dne 53440
mp 617 2542 2542
intro 53442
intro 53443
mp 619 53441 53444
intro 53445
dne 53446
intro 53447
mp 630 53423 53448
intro 53449
= 235 220
imp 53451 241
imp 53452 87
+ 125 167
+ 53454 246
+ 53455 265
+ 167 125
+ 53457 269
+ 53458 0
= 53456 53459
+ 125 273
+ 53461 275
+ 53462 246
+ 53463 0
+ 167 210
+ 53465 281
+ 53466 269
+ 53467 0
= 53464 53468
imp 53469 87
imp 53460 53470
imp 53471 87
imp 53472 87
imp 53453 53473
imp 53474 87
imp 53475 87
all 53476
imp 53477 87
imp 53478 87
all 53479
imp 53480 87
imp 53481 87
all 53482
imp 53483 87
spec 301 0 2542
imp 221 241
imp 53486 87
* 215 0
+ 125 53488
+ 53489 246
+ 53490 265
+ 53488 125
+ 53492 269
+ 53493 0
= 53491 53494
* 215 141
+ 125 53496
+ 53497 275
+ 53498 246
+ 53499 0
+ 53488 210
+ 53501 281
+ 53502 269
+ 53503 0
= 53500 53504
imp 53505 87
imp 53495 53506
imp 53507 87
imp 53508 87
imp 53487 53509
imp 53510 87
imp 53511 87
all 53512
imp 53513 87
imp 53514 87
all 53515
imp 53516 87
spec 53482 215 2542
= 238 230
imp 53519 87
imp 221 53520
imp 53521 87
+ 171 210
+ 53489 53523
+ 53524 265
+ 125 268
+ 53492 53526
+ 53527 0
= 53525 53528
+ 125 171
+ 53497 53530
+ 53531 53523
+ 53532 0
+ 171 125
+ 53501 53534
+ 53535 53526
+ 53536 0
= 53533 53537
imp 53538 87
imp 53529 53539
imp 53540 87
imp 53541 87
imp 53522 53542
imp 53543 87
imp 53544 87
all 53545
imp 53546 87
spec 53515 0 2542
+ 53489 53501
+ 53549 265
+ 53492 53497
+ 53551 0
= 53550 53552
+ 53497 53489
+ 53554 53501
+ 53555 0
+ 53501 53492
+ 53557 53497
+ 53558 0
= 53556 53559
imp 53560 87
imp 53553 53561
imp 53562 87
imp 53563 87
imp 234 53564
imp 53565 87
spec 53545 215 2542
mp 234 2542 2542
= 53550 1
+ 51 49007
+ 51 53570
+ 51 53571
+ 51 53572
+ 51 53573
+ 51 53574
+ 51 53575
+ 51 53576
+ 51 53577
+ 51 53578
+ 51 53579
+ 51 53580
+ 51 53581
+ 51 53582
+ 51 53583
= 1 53552
= 53552 1
+ 53584 0
add0 53584
law 53588
= 53552 1951
= 53551 1
+ 0 53584
spec 3 53584 2542
+ 0 53497
= 53594 2
= 53497 1
+ 0 53496
= 53597 2
= 53496 1
* 48471 48465
= 53600 1
+ 48465 53581
= 53602 1
+ 48464 53581
+ 51 53604
= 53605 6422
spec 48486 53581 48493
refl 53605
law 53608
subst 53606 53604 53583 53607 53609
spec 48500 53581 48501
subst 53603 53605 53584 53610 53611
* 51 48465
* 48470 48465
+ 53613 53614
= 53615 1
+ 48465 53614
= 53617 48498
= 53614 1
+ 48465 53578
= 53620 1
+ 48464 53578
+ 51 53622
= 53623 6422
spec 48486 53578 48493
refl 53623
law 53626
subst 53624 53622 53580 53625 53627
spec 48500 53578 48501
subst 53621 53623 53581 53628 53629
* 48469 48465
+ 53613 53631
= 53632 1
+ 48465 53631
= 53634 48498
= 53631 1
+ 48465 53575
= 53637 1
+ 48464 53575
+ 51 53639
= 53640 6422
spec 48486 53575 48493
refl 53640
law 53643
subst 53641 53639 53577 53642 53644
spec 48500 53575 48501
subst 53638 53640 53578 53645 53646
* 48468 48465
+ 53613 53648
= 53649 1
+ 48465 53648
= 53651 48498
= 53648 1
+ 48465 53572
= 53654 1
+ 48464 53572
+ 51 53656
= 53657 6422
spec 48486 53572 48493
refl 53657
law 53660
subst 53658 53656 53574 53659 53661
spec 48500 53572 48501
subst 53655 53657 53575 53662 53663
* 48467 48465
+ 53613 53665
= 53666 1
+ 48465 53665
= 53668 48498
= 53665 1
+ 48465 49007
= 53671 1
+ 48464 49007
+ 51 53673
= 53674 6422
spec 48486 49007 48493
refl 53674
law 53677
subst 53675 53673 53571 53676 53678
spec 48500 49007 48501
subst 53672 53674 53572 53679 53680
* 48466 48465
+ 53613 53682
= 53683 1
+ 48465 53682
= 53685 48498
= 53682 1
* 48465 48465
+ 53613 53688
= 53689 1
+ 48465 53688
= 53691 48498
= 53688 1
* 48464 48465
+ 53613 53694
= 53695 1
+ 48465 53694
= 53697 48498
= 53694 1
+ 48465 48465
= 53700 1
+ 48464 48465
+ 51 53702
= 53703 6422
spec 48486 48465 48493
refl 53703
law 53706
subst 53704 53702 48467 53705 53707
spec 48500 48465 48501
subst 53701 53703 48468 53708 53709
+ 53613 53613
= 53711 1
+ 48465 53613
= 53713 48498
= 53613 1
* 51 48464
+ 126 53716
= 53717 1
+ 51 53716
= 53719 6422
= 53716 1
* 51 6422
+ 126 52
= 53722 53723
* 51 8
+ 538 52
= 53725 53726
all 53727
spec 71 51 2542
spec 53728 51 53729
spec 53724 51 53730
subst 53721 48547 48464 48560 53731
refl 53719
law 53733
subst 53720 53716 48464 53732 53734
+ 1 53716
= 53717 53736
refl 53717
law 53738
subst 53737 126 51 48551 53739
subst 53718 53719 48465 53735 53740
spec 53724 48464 53730
subst 53715 53717 48465 53741 53742
refl 53713
law 53744
subst 53714 53613 48465 53743 53745
+ 1 53613
= 53711 53747
refl 53711
law 53749
subst 53748 53613 48465 53743 53750
subst 53712 53713 53700 53746 53751
spec 48563 48465 48569
subst 53699 53711 53700 53752 53753
subst 53699 53700 48468 53710 53754
refl 53697
law 53756
subst 53698 53694 48468 53755 53757
+ 1 53694
= 53695 53759
refl 53695
law 53761
subst 53760 53613 48465 53743 53762
subst 53696 53697 48479 53758 53763
spec 48583 48465 48584
subst 53693 53695 48479 53764 53765
subst 53693 48479 48471 48503 53766
refl 53691
law 53768
subst 53692 53688 48471 53767 53769
+ 1 53688
= 53689 53771
refl 53689
law 53773
subst 53772 53613 48465 53743 53774
subst 53690 53691 49099 53770 53775
spec 48598 48465 48599
subst 53687 53689 49099 53776 53777
subst 53687 49099 49007 49109 53778
refl 53685
law 53780
subst 53686 53682 49007 53779 53781
+ 1 53682
= 53683 53783
refl 53683
law 53785
subst 53784 53613 48465 53743 53786
subst 53684 53685 53671 53782 53787
spec 48613 48465 48614
subst 53670 53683 53671 53788 53789
subst 53670 53671 53572 53681 53790
refl 53668
law 53792
subst 53669 53665 53572 53791 53793
+ 1 53665
= 53666 53795
refl 53666
law 53797
subst 53796 53613 48465 53743 53798
subst 53667 53668 53654 53794 53799
spec 48628 48465 48629
subst 53653 53666 53654 53800 53801
subst 53653 53654 53575 53664 53802
refl 53651
law 53804
subst 53652 53648 53575 53803 53805
+ 1 53648
= 53649 53807
refl 53649
law 53809
subst 53808 53613 48465 53743 53810
subst 53650 53651 53637 53806 53811
* 48469 1
+ 52 48626
= 53813 53814
spec 48567 48468 48568
spec 53815 48465 53816
subst 53636 53649 53637 53812 53817
subst 53636 53637 53578 53647 53818
refl 53634
law 53820
subst 53635 53631 53578 53819 53821
+ 1 53631
= 53632 53823
refl 53632
law 53825
subst 53824 53613 48465 53743 53826
subst 53633 53634 53620 53822 53827
* 48470 1
+ 52 53813
= 53829 53830
spec 48567 48469 48568
spec 53831 48465 53832
subst 53619 53632 53620 53828 53833
subst 53619 53620 53581 53630 53834
refl 53617
law 53836
subst 53618 53614 53581 53835 53837
+ 1 53614
= 53615 53839
refl 53615
law 53841
subst 53840 53613 48465 53743 53842
subst 53616 53617 53602 53838 53843
* 48471 1
+ 52 53829
= 53845 53846
spec 48567 48470 48568
spec 53847 48465 53848
subst 53601 53615 53602 53844 53849
subst 53601 53602 53584 53612 53850
* 48471 141
= 53852 53845
refl 53852
law 53854
subst 53853 141 48465 48763 53855
= 53496 268
refl 53496
law 53858
subst 53857 215 48471 48931 53859
subst 53599 53852 53600 53856 53860
subst 53599 53600 53584 53851 53861
refl 53597
law 53863
subst 53598 53496 53584 53862 53864
+ 1 53496
= 53497 53866
refl 53497
law 53868
subst 53867 125 0 48514 53869
subst 53596 53597 53592 53865 53870
subst 53596 53592 53584 53593 53871
refl 53594
law 53873
subst 53595 53497 53584 53872 53874
+ 1 53497
= 53551 53876
= 53492 1
+ 0 125
= 53879 2
refl 53879
law 53881
subst 53880 125 0 48514 53882
= 53492 48518
= 53488 1
* 48471 0
mul0 48471
law 53887
= 53488 171
refl 53488
law 53890
subst 53889 215 48471 48931 53891
subst 53885 53886 0 53888 53892
refl 53492
law 53894
subst 53884 53488 0 53893 53895
subst 53878 53879 2069 53883 53896
subst 53878 2069 0 48939 53897
refl 53551
law 53899
subst 53877 53492 0 53898 53900
subst 53591 53594 53592 53875 53901
subst 53591 53592 53584 53593 53902
refl 53552
law 53904
subst 53590 53551 53584 53903 53905
subst 53586 53587 53584 53589 53906
subst 53585 53552 53584 53907 53905
+ 0 265
= 53909 2
= 265 1
+ 53583 51
= 53912 1
+ 53582 51
+ 51 53914
= 53915 6422
= 53914 1
+ 53581 51
+ 51 53918
= 53919 6422
= 53918 1
+ 53580 51
+ 51 53922
= 53923 6422
= 53922 1
+ 53579 51
+ 51 53926
= 53927 6422
= 53926 1
+ 53578 51
+ 51 53930
= 53931 6422
= 53930 1
+ 53577 51
+ 51 53934
= 53935 6422
= 53934 1
+ 53576 51
+ 51 53938
= 53939 6422
= 53938 1
+ 53575 51
+ 51 53942
= 53943 6422
= 53942 1
+ 53574 51
+ 51 53946
= 53947 6422
= 53946 1
+ 53573 51
+ 51 53950
= 53951 6422
= 53950 1
+ 53572 51
+ 51 53954
= 53955 6422
= 53954 1
+ 53571 51
+ 51 53958
= 53959 6422
= 53958 1
+ 53570 51
+ 51 53962
= 53963 6422
= 53962 1
+ 49007 51
+ 51 53966
= 53967 6422
= 53966 1
+ 49006 51
+ 51 53970
= 53971 6422
= 53970 1
+ 49005 51
+ 51 53974
= 53975 6422
= 53974 1
+ 48471 51
+ 51 53978
= 53979 6422
= 53978 1
+ 51 48829
= 53982 6422
refl 53982
law 53984
subst 53983 48829 48471 48866 53985
+ 48471 1
+ 51 48861
= 53987 53988
spec 48491 48470 48492
spec 53989 51 53990
subst 53981 53982 49005 53986 53991
refl 53979
law 53993
subst 53980 53978 49005 53992 53994
+ 49005 1
+ 51 53987
= 53996 53997
spec 48491 48471 48492
spec 53998 51 53999
subst 53977 53979 49006 53995 54000
refl 53975
law 54002
subst 53976 53974 49006 54001 54003
+ 49006 1
+ 51 53996
= 54005 54006
spec 48491 49005 48492
spec 54007 51 54008
subst 53973 53975 49007 54004 54009
refl 53971
law 54011
subst 53972 53970 49007 54010 54012
+ 49007 1
+ 51 54005
= 54014 54015
spec 48491 49006 48492
spec 54016 51 54017
subst 53969 53971 53570 54013 54018
refl 53967
law 54020
subst 53968 53966 53570 54019 54021
+ 53570 1
+ 51 54014
= 54023 54024
spec 48491 49007 48492
spec 54025 51 54026
subst 53965 53967 53571 54022 54027
refl 53963
law 54029
subst 53964 53962 53571 54028 54030
+ 53571 1
+ 51 54023
= 54032 54033
spec 48491 53570 48492
spec 54034 51 54035
subst 53961 53963 53572 54031 54036
refl 53959
law 54038
subst 53960 53958 53572 54037 54039
+ 53572 1
+ 51 54032
= 54041 54042
spec 48491 53571 48492
spec 54043 51 54044
subst 53957 53959 53573 54040 54045
refl 53955
law 54047
subst 53956 53954 53573 54046 54048
+ 53573 1
+ 51 54041
= 54050 54051
spec 48491 53572 48492
spec 54052 51 54053
subst 53953 53955 53574 54049 54054
refl 53951
law 54056
subst 53952 53950 53574 54055 54057
+ 53574 1
+ 51 54050
= 54059 54060
spec 48491 53573 48492
spec 54061 51 54062
subst 53949 53951 53575 54058 54063
refl 53947
law 54065
subst 53948 53946 53575 54064 54066
+ 53575 1
+ 51 54059
= 54068 54069
spec 48491 53574 48492
spec 54070 51 54071
subst 53945 53947 53576 54067 54072
refl 53943
law 54074
subst 53944 53942 53576 54073 54075
+ 53576 1
+ 51 54068
= 54077 54078
spec 48491 53575 48492
spec 54079 51 54080
subst 53941 53943 53577 54076 54081
refl 53939
law 54083
subst 53940 53938 53577 54082 54084
+ 53577 1
+ 51 54077
= 54086 54087
spec 48491 53576 48492
spec 54088 51 54089
subst 53937 53939 53578 54085 54090
refl 53935
law 54092
subst 53936 53934 53578 54091 54093
+ 53578 1
+ 51 54086
= 54095 54096
spec 48491 53577 48492
spec 54097 51 54098
subst 53933 53935 53579 54094 54099
refl 53931
law 54101
subst 53932 53930 53579 54100 54102
+ 53579 1
+ 51 54095
= 54104 54105
spec 48491 53578 48492
spec 54106 51 54107
subst 53929 53931 53580 54103 54108
refl 53927
law 54110
subst 53928 53926 53580 54109 54111
+ 53580 1
+ 51 54104
= 54113 54114
spec 48491 53579 48492
spec 54115 51 54116
subst 53925 53927 53581 54112 54117
refl 53923
law 54119
subst 53924 53922 53581 54118 54120
+ 53581 1
+ 51 54113
= 54122 54123
spec 48491 53580 48492
spec 54124 51 54125
subst 53921 53923 53582 54121 54126
refl 53919
law 54128
subst 53920 53918 53582 54127 54129
+ 53582 1
+ 51 54122
= 54131 54132
spec 48491 53581 48492
spec 54133 51 54134
subst 53917 53919 53583 54130 54135
refl 53915
law 54137
subst 53916 53914 53583 54136 54138
+ 53583 1
+ 51 54131
= 54140 54141
spec 48491 53582 48492
spec 54142 51 54143
subst 53913 53915 53584 54139 54144
s 53583
= 1 53912
+ 53583 0
s 54148
= 54149 48675
add0 53583
law 54151
refl 54149
law 54153
subst 54150 54148 53583 54152 54154
addS 53583 0
law 54156
subst 53913 54149 54146 54155 54157
refl 53912
law 54159
subst 54147 53912 54146 54158 54160
= 265 48675
= 264 1
s 53582
= 1 53914
+ 53582 0
s 54166
= 54167 48675
add0 53582
law 54169
refl 54167
law 54171
subst 54168 54166 53582 54170 54172
addS 53582 0
law 54174
subst 53917 54167 54164 54173 54175
refl 53914
law 54177
subst 54165 53914 54164 54176 54178
= 264 48675
= 263 1
s 53581
= 1 53918
+ 53581 0
s 54184
= 54185 48675
add0 53581
law 54187
refl 54185
law 54189
subst 54186 54184 53581 54188 54190
addS 53581 0
law 54192
subst 53921 54185 54182 54191 54193
refl 53918
law 54195
subst 54183 53918 54182 54194 54196
= 263 48675
= 262 1
s 53580
= 1 53922
+ 53580 0
s 54202
= 54203 48675
add0 53580
law 54205
refl 54203
law 54207
subst 54204 54202 53580 54206 54208
addS 53580 0
law 54210
subst 53925 54203 54200 54209 54211
refl 53922
law 54213
subst 54201 53922 54200 54212 54214
= 262 48675
= 261 1
s 53579
= 1 53926
+ 53579 0
s 54220
= 54221 48675
add0 53579
law 54223
refl 54221
law 54225
subst 54222 54220 53579 54224 54226
addS 53579 0
law 54228
subst 53929 54221 54218 54227 54229
refl 53926
law 54231
subst 54219 53926 54218 54230 54232
= 261 48675
= 260 1
s 53578
= 1 53930
+ 53578 0
s 54238
= 54239 48675
add0 53578
law 54241
refl 54239
law 54243
subst 54240 54238 53578 54242 54244
addS 53578 0
law 54246
subst 53933 54239 54236 54245 54247
refl 53930
law 54249
subst 54237 53930 54236 54248 54250
= 260 48675
= 259 1
s 53577
= 1 53934
+ 53577 0
s 54256
= 54257 48675
add0 53577
law 54259
refl 54257
law 54261
subst 54258 54256 53577 54260 54262
addS 53577 0
law 54264
subst 53937 54257 54254 54263 54265
refl 53934
law 54267
subst 54255 53934 54254 54266 54268
= 259 48675
= 258 1
s 53576
= 1 53938
+ 53576 0
s 54274
= 54275 48675
add0 53576
law 54277
refl 54275
law 54279
subst 54276 54274 53576 54278 54280
addS 53576 0
law 54282
subst 53941 54275 54272 54281 54283
refl 53938
law 54285
subst 54273 53938 54272 54284 54286
= 258 48675
= 257 1
s 53575
= 1 53942
+ 53575 0
s 54292
= 54293 48675
add0 53575
law 54295
refl 54293
law 54297
subst 54294 54292 53575 54296 54298
addS 53575 0
law 54300
subst 53945 54293 54290 54299 54301
refl 53942
law 54303
subst 54291 53942 54290 54302 54304
= 257 48675
= 256 1
s 53574
= 1 53946
+ 53574 0
s 54310
= 54311 48675
add0 53574
law 54313
refl 54311
law 54315
subst 54312 54310 53574 54314 54316
addS 53574 0
law 54318
subst 53949 54311 54308 54317 54319
refl 53946
law 54321
subst 54309 53946 54308 54320 54322
= 256 48675
= 255 1
s 53573
= 1 53950
+ 53573 0
s 54328
= 54329 48675
add0 53573
law 54331
refl 54329
law 54333
subst 54330 54328 53573 54332 54334
addS 53573 0
law 54336
subst 53953 54329 54326 54335 54337
refl 53950
law 54339
subst 54327 53950 54326 54338 54340
= 255 48675
= 254 1
s 53572
= 1 53954
+ 53572 0
s 54346
= 54347 48675
add0 53572
law 54349
refl 54347
law 54351
subst 54348 54346 53572 54350 54352
addS 53572 0
law 54354
subst 53957 54347 54344 54353 54355
refl 53954
law 54357
subst 54345 53954 54344 54356 54358
= 254 48675
= 253 1
s 53571
= 1 53958
+ 53571 0
s 54364
= 54365 48675
add0 53571
law 54367
refl 54365
law 54369
subst 54366 54364 53571 54368 54370
addS 53571 0
law 54372
subst 53961 54365 54362 54371 54373
refl 53958
law 54375
subst 54363 53958 54362 54374 54376
= 253 48675
= 252 1
s 53570
= 1 53962
+ 53570 0
s 54382
= 54383 48675
add0 53570
law 54385
refl 54383
law 54387
subst 54384 54382 53570 54386 54388
addS 53570 0
law 54390
subst 53965 54383 54380 54389 54391
refl 53962
law 54393
subst 54381 53962 54380 54392 54394
= 252 48675
= 251 1
s 49007
= 1 53966
s 49010
= 54400 48675
refl 54400
law 54402
subst 54401 49010 49007 49012 54403
addS 49007 0
law 54405
subst 53969 54400 54398 54404 54406
refl 53966
law 54408
subst 54399 53966 54398 54407 54409
= 251 48675
= 250 1
s 49006
= 1 53970
+ 49006 0
s 54415
= 54416 48675
add0 49006
law 54418
refl 54416
law 54420
subst 54417 54415 49006 54419 54421
addS 49006 0
law 54423
subst 53973 54416 54413 54422 54424
refl 53970
law 54426
subst 54414 53970 54413 54425 54427
= 250 48675
= 249 1
s 49005
= 1 53974
+ 49005 0
s 54433
= 54434 48675
add0 49005
law 54436
refl 54434
law 54438
subst 54435 54433 49005 54437 54439
addS 49005 0
law 54441
subst 53977 54434 54431 54440 54442
refl 53974
law 54444
subst 54432 53974 54431 54443 54445
= 249 48675
= 248 1
s 48471
= 1 53978
s 48474
= 54451 48675
refl 54451
law 54453
subst 54452 48474 48471 48476 54454
addS 48471 0
law 54456
subst 53981 54451 54449 54455 54457
refl 53978
law 54459
subst 54450 53978 54449 54458 54460
= 248 48675
refl 248
law 54463
subst 54462 215 48471 48931 54464
subst 54448 54449 53978 54461 54465
subst 54448 53978 49005 53992 54466
refl 249
law 54468
subst 54447 248 49005 54467 54469
subst 54430 54431 53974 54446 54470
subst 54430 53974 49006 54001 54471
refl 250
law 54473
subst 54429 249 49006 54472 54474
subst 54412 54413 53970 54428 54475
subst 54412 53970 49007 54010 54476
refl 251
law 54478
subst 54411 250 49007 54477 54479
subst 54397 54398 53966 54410 54480
subst 54397 53966 53570 54019 54481
refl 252
law 54483
subst 54396 251 53570 54482 54484
subst 54379 54380 53962 54395 54485
subst 54379 53962 53571 54028 54486
refl 253
law 54488
subst 54378 252 53571 54487 54489
subst 54361 54362 53958 54377 54490
subst 54361 53958 53572 54037 54491
refl 254
law 54493
subst 54360 253 53572 54492 54494
subst 54343 54344 53954 54359 54495
subst 54343 53954 53573 54046 54496
refl 255
law 54498
subst 54342 254 53573 54497 54499
subst 54325 54326 53950 54341 54500
subst 54325 53950 53574 54055 54501
refl 256
law 54503
subst 54324 255 53574 54502 54504
subst 54307 54308 53946 54323 54505
subst 54307 53946 53575 54064 54506
refl 257
law 54508
subst 54306 256 53575 54507 54509
subst 54289 54290 53942 54305 54510
subst 54289 53942 53576 54073 54511
refl 258
law 54513
subst 54288 257 53576 54512 54514
subst 54271 54272 53938 54287 54515
subst 54271 53938 53577 54082 54516
refl 259
law 54518
subst 54270 258 53577 54517 54519
subst 54253 54254 53934 54269 54520
subst 54253 53934 53578 54091 54521
refl 260
law 54523
subst 54252 259 53578 54522 54524
subst 54235 54236 53930 54251 54525
subst 54235 53930 53579 54100 54526
refl 261
law 54528
subst 54234 260 53579 54527 54529
subst 54217 54218 53926 54233 54530
subst 54217 53926 53580 54109 54531
refl 262
law 54533
subst 54216 261 53580 54532 54534
subst 54199 54200 53922 54215 54535
subst 54199 53922 53581 54118 54536
refl 263
law 54538
subst 54198 262 53581 54537 54539
subst 54181 54182 53918 54197 54540
subst 54181 53918 53582 54127 54541
refl 264
law 54543
subst 54180 263 53582 54542 54544
subst 54163 54164 53914 54179 54545
subst 54163 53914 53583 54136 54546
refl 265
law 54548
subst 54162 264 53583 54547 54549
subst 53911 54146 53912 54161 54550
subst 53911 53912 53584 54145 54551
refl 53909
law 54553
subst 53910 265 53584 54552 54554
+ 1 265
= 53550 54556
= 53549 1
+ 0 53501
= 54559 2
= 53501 1
+ 0 210
= 54562 2
= 210 1
* 0 48465
spec 49 48465 2542
= 210 48
refl 210
law 54568
subst 54567 141 48465 48763 54569
subst 54564 54565 0 54566 54570
refl 54562
law 54572
subst 54563 210 0 54571 54573
+ 1 210
= 53501 54575
refl 53501
law 54577
subst 54576 53488 0 53893 54578
subst 54561 54562 2069 54574 54579
subst 54561 2069 0 48939 54580
refl 54559
law 54582
subst 54560 53501 0 54581 54583
+ 1 53501
= 53549 54585
= 53489 1
+ 0 53488
= 54588 2
refl 54588
law 54590
subst 54589 53488 0 53893 54591
+ 1 53488
= 53489 54593
refl 53489
law 54595
subst 54594 125 0 48514 54596
subst 54587 54588 2069 54592 54597
subst 54587 2069 0 48939 54598
refl 53549
law 54600
subst 54586 53489 0 54599 54601
subst 54558 54559 2069 54584 54602
subst 54558 2069 0 48939 54603
refl 53550
law 54605
subst 54557 53549 0 54604 54606
subst 53569 53909 53592 54555 54607
subst 53569 53592 53584 53593 54608
subst 53569 53584 53552 53908 54609
mp 53553 2542 54610
= 53556 1
= 1 53559
= 53559 1
= 53559 1951
= 53558 1
= 53558 53876
= 53557 1
+ 0 53492
= 54619 2
refl 54619
law 54621
subst 54620 53492 0 53898 54622
+ 1 53492
= 53557 54624
refl 53557
law 54626
subst 54625 53501 0 54581 54627
subst 54618 54619 2069 54623 54628
subst 54618 2069 0 48939 54629
refl 53558
law 54631
subst 54617 53557 0 54630 54632
subst 54616 53594 53592 53875 54633
subst 54616 53592 53584 53593 54634
refl 53559
law 54636
subst 54615 53558 53584 54635 54637
subst 54614 53587 53584 53589 54638
subst 54613 53559 53584 54639 54637
= 53556 1951
= 53555 1
+ 53584 53501
+ 53584 1
= 54643 54644
refl 54643
law 54646
subst 54645 53501 0 54581 54647
= 53555 54585
= 53554 1
+ 53584 53489
= 54651 54644
refl 54651
law 54653
subst 54652 53489 0 54599 54654
+ 1 53489
= 53554 54656
refl 53554
law 54658
subst 54657 53497 53584 53872 54659
subst 54650 54651 53587 54655 54660
subst 54650 53587 53584 53589 54661
refl 53555
law 54663
subst 54649 53554 53584 54662 54664
subst 54642 54643 53587 54648 54665
subst 54642 53587 53584 53589 54666
refl 53556
law 54668
subst 54641 53555 53584 54667 54669
subst 54612 53587 53584 53589 54670
subst 54612 53584 53559 54640 54671
mp 53560 54611 54672
intro 54673
mp 53563 53568 54674
intro 54675
mp 53566 53567 54676
intro 54677
mp 53547 53548 54678
intro 54679
mp 53517 53518 54680
intro 54681
mp 53484 53485 54682
intro 54683
mp 303 53450 54684
intro 54685
= 216 1
= 1 220
= 220 1
= 220 1951
= 219 1
+ 0 218
= 54692 2
= 218 1
+ 0 217
= 54695 2
= 217 1
* 48465 141
= 54698 48581
refl 54698
law 54700
subst 54699 141 48465 48763 54701
= 217 268
refl 217
law 54704
subst 54703 141 48465 48763 54705
subst 54697 54698 53688 54702 54706
subst 54697 53688 48471 53767 54707
refl 54695
law 54709
subst 54696 217 48471 54708 54710
+ 1 217
= 218 54712
refl 218
law 54714
subst 54713 125 0 48514 54715
subst 54694 54695 48824 54711 54716
subst 54694 48824 48471 48825 54717
refl 54692
law 54719
subst 54693 218 48471 54718 54720
+ 1 218
= 219 54722
= 208 1
= 208 48518
refl 208
law 54726
subst 54725 125 0 48514 54727
subst 54724 53879 2069 53883 54728
subst 54724 2069 0 48939 54729
refl 219
law 54731
subst 54723 208 0 54730 54732
subst 54691 54692 48824 54721 54733
subst 54691 48824 48471 48825 54734
refl 220
law 54736
subst 54690 219 48471 54735 54737
subst 54689 48474 48471 48476 54738
subst 54688 220 48471 54739 54737
= 216 48935
= 212 1
+ 0 211
= 54743 2
= 211 1
= 211 54575
refl 211
law 54747
subst 54746 209 0 48986 54748
subst 54745 54562 2069 54574 54749
subst 54745 2069 0 48939 54750
refl 54743
law 54752
subst 54744 211 0 54751 54753
+ 1 211
= 212 54755
refl 212
law 54757
subst 54756 208 0 54730 54758
subst 54742 54743 2069 54754 54759
subst 54742 2069 0 48939 54760
refl 216
law 54762
subst 54741 212 0 54761 54763
subst 54687 48826 48824 48934 54764
subst 54687 48824 48471 48825 54765
subst 54687 48471 220 54740 54766
mp 221 2542 54767
= 226 1
= 1 230
= 230 1
= 230 1951
= 229 1
= 229 54722
= 228 1
+ 0 227
= 54776 2
= 227 1
= 227 48518
refl 227
law 54780
subst 54779 209 0 48986 54781
subst 54778 53879 2069 53883 54782
subst 54778 2069 0 48939 54783
refl 54776
law 54785
subst 54777 227 0 54784 54786
+ 1 227
= 228 54788
= 222 1
= 222 54575
refl 222
law 54792
subst 54791 125 0 48514 54793
subst 54790 54562 2069 54574 54794
subst 54790 2069 0 48939 54795
refl 228
law 54797
subst 54789 222 0 54796 54798
subst 54775 54776 2069 54787 54799
subst 54775 2069 0 48939 54800
refl 229
law 54802
subst 54774 228 0 54801 54803
subst 54773 54692 48824 54721 54804
subst 54773 48824 48471 48825 54805
refl 230
law 54807
subst 54772 229 48471 54806 54808
subst 54771 48474 48471 48476 54809
subst 54770 230 48471 54810 54808
= 226 48935
= 225 1
= 225 54755
= 224 1
+ 0 223
= 54816 2
= 223 1
= 223 49077
refl 223
law 54820
subst 54819 125 0 48514 54821
subst 54818 49072 2069 49076 54822
subst 54818 2069 0 48939 54823
refl 54816
law 54825
subst 54817 223 0 54824 54826
+ 1 223
= 224 54828
refl 224
law 54830
subst 54829 222 0 54796 54831
subst 54815 54816 2069 54827 54832
subst 54815 2069 0 48939 54833
refl 225
law 54835
subst 54814 224 0 54834 54836
subst 54813 54743 2069 54754 54837
subst 54813 2069 0 48939 54838
refl 226
law 54840
subst 54812 225 0 54839 54841
subst 54769 48826 48824 48934 54842
subst 54769 48824 48471 48825 54843
subst 54769 48471 230 54811 54844
mp 231 54768 54845
intro 54846
mp 234 54686 54847
intro 54848
+ 125 160
+ 54850 164
+ 54851 0
+ 167 128
+ 54853 172
+ 54854 141
= 54852 54855
+ 128 167
+ 54857 177
+ 54858 164
+ 54859 0
+ 160 125
+ 54861 182
+ 54862 172
+ 54863 187
= 54860 54864
imp 54865 87
imp 54856 54866
imp 54867 87
imp 54868 87
imp 4285 54869
imp 54870 87
imp 54871 87
all 54872
imp 54873 87
imp 54874 87
all 54875
imp 54876 87
imp 54877 87
all 54878
imp 54879 87
spec 205 0 2542
+ 125 128
+ 54882 164
+ 54883 0
+ 54882 172
+ 54885 141
= 54884 54886
+ 128 125
+ 54888 177
+ 54889 164
+ 54890 0
+ 54888 182
+ 54892 172
+ 54893 187
= 54891 54894
imp 54895 87
imp 54887 54896
imp 54897 87
imp 54898 87
imp 4275 54899
imp 54900 87
imp 54901 87
all 54902
imp 54903 87
imp 54904 87
all 54905
imp 54906 87
spec 54878 0 2542
+ 162 125
+ 54882 54909
+ 54910 0
+ 128 171
+ 54882 54912
+ 54913 141
= 54911 54914
+ 125 162
+ 54888 54916
+ 54917 54909
+ 54918 0
+ 171 128
+ 54888 54920
+ 54921 54912
+ 54922 187
= 54919 54923
imp 54924 87
imp 54915 54925
imp 54926 87
imp 54927 87
imp 4267 54928
imp 54929 87
imp 54930 87
all 54931
imp 54932 87
spec 54905 0 2542
+ 54882 2177
+ 54935 0
+ 54882 2182
+ 54937 141
= 54936 54938
+ 54888 2171
+ 54940 2177
+ 54941 0
+ 54888 2165
+ 54943 2182
+ 54944 187
= 54942 54945
imp 54946 87
imp 54939 54947
imp 54948 87
imp 54949 87
imp 149 54950
imp 54951 87
spec 54931 141 2542
mp 149 2542 2542
= 54936 1
= 1 54938
= 54938 1
+ 0 141
= 54958 2
refl 54958
law 54960
subst 54959 141 48465 48763 54961
+ 1 141
= 54938 54963
= 54937 1
+ 0 2182
= 54966 2
refl 54966
law 54968
subst 54967 2182 0 49083 54969
+ 1 2182
= 54937 54971
= 54882 1
= 54882 48976
refl 54882
law 54975
subst 54974 125 0 48514 54976
subst 54973 48971 2069 48975 54977
subst 54973 2069 0 48939 54978
refl 54937
law 54980
subst 54972 54882 0 54979 54981
subst 54965 54966 2069 54970 54982
subst 54965 2069 0 48939 54983
refl 54938
law 54985
subst 54964 54937 0 54984 54986
subst 54957 54958 48794 54962 54987
subst 54957 48794 48465 48795 54988
subst 54956 54938 48465 54989 54986
= 54936 1951
= 54935 1
+ 0 2177
= 54993 2
refl 54993
law 54995
subst 54994 2177 48465 49149 54996
+ 1 2177
= 54935 54998
refl 54935
law 55000
subst 54999 54882 0 54979 55001
subst 54992 54993 48794 54997 55002
subst 54992 48794 48465 48795 55003
refl 54936
law 55005
subst 54991 54935 48465 55004 55006
subst 54955 48710 48465 48714 55007
subst 54955 48465 54938 54990 55008
mp 54939 2542 55009
= 54942 1
= 1 54945
= 54945 1
+ 0 187
= 55014 2
refl 55014
law 55016
subst 55015 187 48468 48778 55017
+ 1 187
= 54945 55019
= 54944 1
= 54944 54971
= 54943 1
+ 0 2165
= 55024 2
refl 55024
law 55026
subst 55025 2165 0 48991 55027
+ 1 2165
= 54943 55029
= 54888 1
= 54888 48518
refl 54888
law 55033
subst 55032 128 0 48959 55034
subst 55031 53879 2069 53883 55035
subst 55031 2069 0 48939 55036
refl 54943
law 55038
subst 55030 54888 0 55037 55039
subst 55023 55024 2069 55028 55040
subst 55023 2069 0 48939 55041
refl 54944
law 55043
subst 55022 54943 0 55042 55044
subst 55021 54966 2069 54970 55045
subst 55021 2069 0 48939 55046
refl 54945
law 55048
subst 55020 54944 0 55047 55049
subst 55013 55014 49049 55018 55050
subst 55013 49049 48468 49050 55051
subst 55012 54945 48468 55052 55049
= 54942 1951
= 54941 1
+ 48465 2177
= 55056 48498
refl 55056
law 55058
subst 55057 2177 48465 49149 55059
= 54941 54998
= 54940 1
+ 0 2171
= 55063 2
refl 55063
law 55065
subst 55064 2171 48465 48813 55066
+ 1 2171
= 54940 55068
refl 54940
law 55070
subst 55069 54888 0 55037 55071
subst 55062 55063 48794 55067 55072
subst 55062 48794 48465 48795 55073
refl 54941
law 55075
subst 55061 54940 48465 55074 55076
subst 55055 55056 53700 55060 55077
subst 55055 53700 48468 53710 55078
refl 54942
law 55080
subst 55054 54941 48468 55079 55081
subst 55011 48507 48468 48509 55082
subst 55011 48468 54945 55053 55083
mp 54946 55010 55084
intro 55085
mp 54949 54954 55086
intro 55087
mp 54952 54953 55088
intro 55089
mp 54933 54934 55090
intro 55091
mp 54907 54908 55092
intro 55093
mp 54880 54881 55094
intro 55095
mp 207 54849 55096
intro 55097
= 132 1
= 1 136
= 136 1
= 136 1951
= 135 1
spec 3 51 2542
+ 0 134
= 55105 2
= 134 1
+ 51 125
= 55108 6422
refl 55108
law 55110
subst 55109 125 0 48514 55111
= 134 48518
refl 134
law 55114
subst 55113 126 51 48551 55115
subst 55107 55108 5994 55112 55116
subst 55107 5994 51 48749 55117
refl 55105
law 55119
subst 55106 134 51 55118 55120
+ 1 134
= 135 55122
= 133 1
= 133 48976
mul0 51
law 55126
refl 133
law 55128
subst 55125 129 0 55127 55129
subst 55124 48971 2069 48975 55130
subst 55124 2069 0 48939 55131
refl 135
law 55133
subst 55123 133 0 55132 55134
subst 55103 55105 5993 55121 55135
subst 55103 5993 51 55104 55136
refl 136
law 55138
subst 55102 135 51 55137 55139
subst 55101 5994 51 48749 55140
subst 55100 136 51 55141 55139
= 132 1951
= 131 1
+ 51 130
= 55145 6422
= 130 1
+ 0 129
= 55148 2
refl 55148
law 55150
subst 55149 129 0 55127 55151
+ 1 129
= 130 55153
refl 130
law 55155
subst 55154 128 0 48959 55156
subst 55147 55148 2069 55152 55157
subst 55147 2069 0 48939 55158
refl 55145
law 55160
subst 55146 130 0 55159 55161
+ 1 130
= 131 55163
= 127 1
+ 0 126
= 55166 2
refl 55166
law 55168
subst 55167 126 51 48551 55169
= 127 48555
refl 127
law 55172
subst 55171 125 0 48514 55173
subst 55165 55166 5993 55170 55174
subst 55165 5993 51 55104 55175
refl 131
law 55177
subst 55164 127 51 55176 55178
subst 55144 55145 5994 55162 55179
subst 55144 5994 51 48749 55180
refl 132
law 55182
subst 55143 131 51 55181 55183
subst 55099 5994 51 48749 55184
subst 55099 51 136 55142 55185
mp 137 2542 55186
= 142 1
= 1 145
= 145 1
= 145 1951
= 144 1
+ 48464 134
= 55193 48484
refl 55193
law 55195
subst 55194 134 51 55118 55196
= 144 55122
= 143 1
+ 51 127
= 55200 6422
refl 55200
law 55202
subst 55201 127 51 55176 55203
+ 1 127
= 143 55205
refl 143
law 55207
subst 55206 134 51 55118 55208
subst 55199 55200 48464 55204 55209
refl 144
law 55211
subst 55198 143 48464 55210 55212
subst 55192 55193 48644 55197 55213
subst 55192 48644 48465 48647 55214
refl 145
law 55216
subst 55191 144 48465 55215 55217
subst 55190 48710 48465 48714 55218
subst 55189 145 48465 55219 55217
= 142 54963
= 139 1
+ 0 130
= 55223 2
refl 55223
law 55225
subst 55224 130 0 55159 55226
= 139 55163
= 138 1
+ 0 133
= 55230 2
refl 55230
law 55232
subst 55231 133 0 55132 55233
+ 1 133
= 138 55235
refl 138
law 55237
subst 55236 130 0 55159 55238
subst 55229 55230 2069 55234 55239
subst 55229 2069 0 48939 55240
refl 139
law 55242
subst 55228 138 0 55241 55243
subst 55222 55223 2069 55227 55244
subst 55222 2069 0 48939 55245
refl 142
law 55247
subst 55221 139 0 55246 55248
subst 55188 54958 48794 54962 55249
subst 55188 48794 48465 48795 55250
subst 55188 48465 145 55220 55251
mp 146 55187 55252
intro 55253
mp 149 55098 55254
intro 55255
= 116 17
imp 55257 87
all 55258
imp 55259 87
spec 113 5 2542
= 8 17
imp 55262 87
all 55263
imp 55264 87
s 94
+ 55266 1
= 55267 17
imp 55268 87
all 55269
imp 55270 87
= 55267 5
imp 55272 87
all 55273
imp 55274 87
imp 90 55275
imp 55271 55276
s 391
+ 55278 1
= 55279 17
imp 55280 87
all 55281
imp 55282 87
= 55279 5
imp 55284 87
all 55285
imp 55286 87
imp 90 55287
imp 55283 55288
all 55289
spec 107 6 2542
spec 55290 1 55291
spec 55277 5 55292
mp 120 55293 2542
= 1 5
spec 92 1 2542
spec 91 5 55296
= 1 17
refl 5
law 55299
subst 55298 5 1 2542 55300
mp 55295 55297 55301
mp 55265 55294 55302
mp 55260 55261 55303
intro 55304
intro 55305
gen 55306
gen 55307
mp 124 55256 55308
intro 55309
= 48675 0
nz 1
law 55312
+ 5 48675
= 55314 1950
+ 1 6
= 55316 1951
= 6 0
imp 55317 55318
+ 1 115
= 55320 13
= 115 5
imp 55321 55322
all 55323
spec 46 48675 2542
spec 55324 0 55325
spec 55319 5 55326
+ 17 6
= 55328 1
+ 115 5
= 55330 1
= 1 337
add0 5
law 55333
refl 1950
law 55335
subst 55332 1950 5 55334 55336
subst 55331 5 1950 55337 2542
+ 51 13
= 1 55330
+ 51 17
+ 55341 5
= 55342 1
+ 51 18
= 55344 6422
refl 48489
law 55346
subst 55345 8 13 48454 55347
+ 55341 1
+ 51 25
= 55349 55350
spec 48491 5 48492
spec 55351 1 55352
subst 55343 48489 55339 55348 55353
= 55330 13
= 115 1
spec 4347 51 48453
= 1 347
= 347 1
s 1950
s 337
= 55361 48675
refl 55360
law 55363
subst 55362 1950 5 55334 55364
addS 5 0
law 55366
subst 55359 55360 6 55365 55367
refl 2037
law 55369
subst 55358 2037 6 55368 55370
subst 55356 2037 48487 55357 55371
refl 7
law 55373
subst 55355 6 48487 55372 55374
subst 55331 48488 55339 55354 55375
subst 55340 7 55339 55376 55374
+ 5 6422
+ 17 48487
= 55379 1
+ 17 6422
= 55381 55350
spec 42534 51 42535
spec 55382 1 55383
subst 55380 48489 55339 55348 55384
= 55328 25
= 6 1
spec 15 1 2542
spec 14 51 55388
= 1 2037
= 2037 1
s 1951
= 55360 48675
add0 1
law 55394
refl 55392
law 55396
subst 55393 1951 1 55395 55397
addS 1 0
law 55399
subst 55391 55392 48675 55398 55400
refl 2031
law 55402
subst 55390 2031 48675 55401 55403
subst 55387 2031 6422 55389 55404
refl 55314
law 55406
subst 55386 48675 6422 55405 55407
subst 55329 55378 55339 55385 55408
subst 55329 55339 7 55377 55409
subst 55329 7 1950 55338 55410
mp 55315 55327 55411
mp 55311 55313 55412
mp 87 2542 55413
intro 55414
gen 55415
mp 111 2542 55416
intro 55417
dne 55418
intro 55419
gen 55420
mp 114 55310 55421
intro 55422
= 2082 17
imp 55424 87
all 55425
imp 55426 87
= 635 94
imp 55428 87
all 55429
imp 55430 87
= 41578 17
spec 55429 8 2542
+ 387 18
= 55434 1
= 1 94
subst 49908 95 17 2542 49907
refl 17
law 55438
subst 55436 17 95 55437 55439
= 55434 13
= 1 391
= 1 631
refl 636
law 55444
subst 55443 636 94 2542 55445
refl 94
law 55447
subst 55442 94 636 55446 55448
+ 1 785
+ 631 5
= 1 55451
= 55451 1
+ 785 1
+ 48094 5
= 55455 1
+ 5 2279
spec 32 391 42536
+ 17 2085
= 55459 25
refl 41579
law 55461
subst 55460 2082 2279 43211 55462
spec 53256 1 53257
subst 55456 41579 55457 55463 55464
subst 55456 55457 55450 55458 55465
= 55451 13
refl 41597
law 55468
subst 55467 636 785 41590 55469
subst 55453 55454 55450 55466 55470
subst 55452 41597 55450 55471 55469
+ 391 13
+ 387 774
= 55474 1
+ 5 631
= 55476 8
refl 50478
law 55478
subst 55477 636 785 41590 55479
spec 41682 5 45921
subst 55475 50478 55450 55480 55481
= 55434 635
refl 41578
law 55484
subst 55483 8 13 48454 55485
subst 55435 55473 55450 55482 55486
subst 55435 55450 41597 55472 55487
subst 55441 636 94 55449 55488
subst 55435 95 17 55440 55489
mp 55432 55433 55490
intro 55491
mp 55431 2542 55492
intro 55493
gen 55494
mp 98 2542 55495
intro 55496
dne 55497
mp 55427 2542 55498
intro 55499
gen 55500
mp 98 2542 55501
intro 55502
dne 55503
intro 55504
intro 55505
gen 55506
gen 55507
gen 55508
mp 108 55423 55509
intro 55510
= 1950 1
spec 88 0 2542
= 337 1
subst 55514 5 1 2542 55334
mp 55512 55513 55515
intro 55516
intro 55517
gen 55518
gen 55519
mp 93 55511 55520
intro 55521
* 66 48675
* 5 48675
* 17 55524
= 55523 55525
imp 81 55526
all 55527
* 56 0
* 5 171
= 55529 55530
ind 81
* 66 0
= 55533 1
= 167 67
= 1 163
mul0 1
law 55537
refl 171
law 55539
subst 55536 171 0 55538 55540
refl 163
law 55542
subst 55535 0 171 55541 55543
= 1 167
mul0 5
law 55546
subst 55545 163 0 55547 55543
subst 50646 163 55530 55544 55548
mul0 56
law 55550
subst 55534 0 55530 55549 55551
mp 55531 55532 55552
* 435 6
= 55554 1
+ 79 66
* 435 5
+ 55557 435
= 55558 1
+ 80 66
* 94 66
+ 55561 435
= 55562 1
+ 56 5
* 17 55564
+ 66 17
* 94 55566
= 55567 2098
* 17 6
= 1 55569
mulS 5 1
law 55571
refl 55524
law 55573
subst 55570 55524 55564 55572 55574
refl 55565
law 55576
subst 55568 55564 55524 55575 55577
= 1 55567
+ 66 1
* 94 55580
+ 55561 2098
= 55581 55582
* 391 8
+ 1957 1963
= 55584 55585
all 55586
spec 71 17 2542
spec 55587 56 55588
spec 55583 5 55589
subst 55579 55565 55560 55590 55577
subst 55563 55565 55525 55578 55591
+ 1 435
= 55558 55593
refl 55556
law 55595
subst 55594 79 80 2542 55596
subst 55559 55560 55525 55592 55597
mulS 66 1
law 55599
subst 55555 55556 55525 55598 55600
intro 55601
gen 55602
mp 55528 55553 55603
gen 55604
gen 55605
mp 84 55522 55606
intro 55607
* 2191 5
= 55609 1
* 1 18
* 5 2191
= 55612 1
+ 23895 61
+ 39704 39592
= 55615 1
+ 67 61
+ 2101 39592
+ 2101 1
= 55618 55619
spec 63 1 2542
spec 62 5 55621
refl 55617
law 55623
subst 55620 61 56 55622 55624
+ 1 39592
= 55615 55626
spec 62 17 55621
refl 55614
law 55629
subst 55627 23895 67 55628 55630
subst 55616 55617 74 55625 55631
* 5 95
+ 39704 56
= 55633 55634
spec 71 1 2542
spec 70 17 55636
spec 55635 5 55637
subst 55613 55614 74 55632 55638
* 2191 1
* 1 2191
= 55640 55641
spec 63 18 2542
spec 55642 1 55643
subst 55610 55611 74 55639 55644
gen 55645
gen 55646
gen 55647
mp 78 55608 55648
intro 55649
* 17 55314
* 17 48675
+ 66 55652
= 55651 55653
imp 69 55654
all 55655
* 5 1951
+ 56 163
= 55657 55658
ind 69
* 17 1950
= 55661 1
= 66 1
+ 56 0
+ 66 0
= 55665 55580
refl 55664
law 55667
subst 55666 0 163 55548 55668
= 1 55665
add0 56
law 55671
subst 55670 55664 56 55672 55668
subst 55663 55664 55658 55669 55673
= 55661 67
refl 55657
law 55676
subst 55675 1951 1 55395 55677
subst 55662 56 55658 55674 55678
mp 55659 55660 55679
* 94 55328
= 55681 1
* 17 9
s 18
* 94 55684
= 55685 1
+ 65 17
* 94 18
+ 55688 94
= 55689 1
+ 68 17
+ 435 2101
+ 55692 94
= 55693 1
+ 67 17
+ 66 55695
+ 2101 94
+ 435 55697
+ 435 1
= 55698 55699
* 94 6
= 1 55701
mulS 17 1
law 55703
refl 55652
law 55705
subst 55702 55652 55695 55704 55706
refl 55696
law 55708
subst 55700 55695 55652 55707 55709
+ 55692 1
+ 435 55619
= 55711 55712
+ 1980 5
+ 55714 1
+ 1980 8
= 55715 55716
all 55717
spec 23 66 2542
spec 55718 67 55719
spec 55713 17 55720
subst 55694 55696 55653 55710 55721
= 55689 775
refl 55687
law 55724
subst 55723 65 68 2542 55725
subst 55690 55691 55653 55722 55726
mulS 17 8
law 55728
subst 55686 55687 55653 55727 55729
= 55681 2098
addS 5 1
law 55732
refl 55651
law 55734
subst 55731 55314 9 55733 55735
subst 55682 55683 55653 55730 55736
intro 55737
gen 55738
mp 55656 55680 55739
gen 55740
gen 55741
mp 72 55650 55742
intro 55743
* 48675 5
= 55524 55745
imp 62 55746
all 55747
= 171 48
ind 62
= 163 1
= 1 531
spec 49 1 2542
refl 48
law 55754
subst 55752 48 0 55753 55755
subst 55751 0 48 55756 55538
mp 55749 55750 55757
= 55569 1
= 55566 1
+ 61 5
* 6 17
= 1 55762
spec 59 1 2542
spec 58 5 55764
refl 55745
law 55766
subst 55763 55745 55761 55765 55767
= 55566 42
refl 55564
law 55770
subst 55769 56 61 2542 55771
subst 55760 55761 55745 55768 55772
subst 55759 55564 55745 55773 55572
intro 55774
gen 55775
mp 55748 55758 55776
gen 55777
mp 64 55744 55778
intro 55779
* 6 48675
+ 55524 48675
= 55781 55782
imp 58 55783
all 55784
* 48675 0
+ 171 0
= 55786 55787
ind 58
* 6 0
= 55790 1
+ 163 0
= 1 55792
add0 171
law 55794
refl 55787
law 55796
subst 55793 55787 171 55795 55797
subst 50646 171 55787 55798 55541
mul0 48675
law 55800
subst 55791 0 55787 55799 55801
mp 55788 55789 55802
* 115 6
= 55804 1
+ 55 6
* 115 5
+ 55807 115
= 55808 1
+ 57 6
+ 66 5
+ 55811 115
= 55812 1
+ 57 5
s 55814
+ 55811 17
s 55816
= 55817 1
+ 55564 1
s 55819
+ 55566 5
s 55821
= 55822 1
+ 55564 48675
+ 55566 6
= 55825 55316
refl 55824
law 55827
subst 55826 55564 55524 55575 55828
= 1 55825
addS 55564 1
law 55831
subst 55830 55824 55820 55832 55828
subst 55823 55824 55782 55829 55833
= 55817 48675
+ 55811 1
+ 55580 5
= 55836 55837
+ 435 5
+ 55839 1
+ 55699 5
= 55840 55841
all 55842
spec 29 56 2542
spec 55843 1 55844
spec 55838 5 55845
refl 55815
law 55847
subst 55835 55814 55819 55846 55848
subst 55818 55820 55782 55834 55849
addS 57 5
law 55851
subst 55813 55815 55782 55850 55852
= 55808 55320
refl 55806
law 55855
subst 55854 55 57 2542 55856
subst 55809 55810 55782 55853 55857
mulS 6 1
law 55859
subst 55805 55806 55782 55858 55860
intro 55861
gen 55862
mp 55785 55803 55863
gen 55864
mp 60 55780 55865
intro 55866
* 51 48675
= 55868 48675
imp 53 55869
all 55870
= 129 0
ind 53
mp 55872 55873 55127
* 51 6
= 55875 1
+ 52 51
+ 538 51
= 55878 1
+ 52 0
s 55880
+ 538 0
s 55882
= 55883 1
s 52
s 538
= 55886 48675
refl 55885
law 55888
subst 55887 52 1 2542 55889
= 55883 48675
add0 52
law 55892
refl 55881
law 55894
subst 55891 55880 52 55893 55895
subst 55884 55885 48675 55890 55896
addS 52 0
law 55898
subst 55879 55881 48675 55897 55899
mulS 51 1
law 55901
subst 55876 55877 48675 55900 55902
intro 55903
gen 55904
mp 55871 55874 55905
mp 54 55867 55906
intro 55907
* 0 48675
= 55909 0
imp 49 55910
all 55911
= 125 0
ind 49
mp 55913 55914 48514
* 0 6
= 55916 1
+ 48 0
+ 531 0
= 55919 1
add0 48
law 55921
subst 55920 48 0 2542 55922
mulS 0 1
law 55924
subst 55917 55918 0 55923 55925
intro 55926
gen 55927
mp 55912 55915 55928
mp 50 55908 55929
intro 55930
= 95 25
= 94 17
imp 55932 55933
= 2082 8
= 391 5
imp 55935 55936
all 55937
spec 40 17 2542
spec 55938 5 55939
spec 55934 1 55940
= 2252 1
= 45233 1
spec 14 5 55388
subst 55943 13 8 55944 2542
subst 55942 42 8 55945 46069
mp 36 55941 55946
intro 55947
gen 55948
gen 55949
gen 55950
mp 47 55931 55951
intro 55952
+ 17 48675
= 55954 55314
imp 55955 37
imp 38 55956
all 55957
imp 1952 85
ind 38
= 17 1
subst 55514 1951 1 55395 2542
subst 55961 1950 1 55962 55337
intro 55963
mp 55959 55960 55964
s 25
= 55966 9
inj 25 8
law 55968
s 2252
= 55970 1
+ 94 6
= 55972 1
subst 55973 55314 9 55733 2542
= 1 55972
addS 17 1
law 55976
refl 55954
law 55978
subst 55975 55954 55966 55977 55979
subst 55971 55954 9 55974 55980
mp 55967 55969 55981
mp 36 2542 55982
intro 55983
intro 55984
gen 55985
mp 55958 55965 55986
gen 55987
gen 55988
mp 41 55953 55989
intro 55990
+ 94 18
= 55992 1
+ 2191 5
= 55994 1
+ 774 1
+ 2192 1
= 55997 41576
spec 43022 17 43023
spec 55998 1 55999
= 55994 13
refl 19
law 56002
subst 56001 18 774 38926 56003
subst 55995 55996 31 56000 56004
= 1 55994
+ 2191 1
= 56007 41575
spec 41599 5 41600
spec 56008 1 56009
subst 56006 19 20 56010 56003
subst 55993 19 31 56005 56011
gen 56012
gen 56013
gen 56014
mp 35 55991 56015
intro 56016
+ 17 13
+ 2252 17
= 1 56019
spec 41599 1 41600
spec 43021 5 56021
refl 26
law 56023
subst 56020 26 56018 56022 56024
= 55992 95
refl 20
law 56027
subst 56026 8 13 48454 56028
subst 55993 56018 26 56025 56029
subst 55995 20 26 56030 56010
gen 56031
gen 56032
gen 56033
mp 30 56017 56034
intro 56035
+ 18 48675
+ 17 55314
= 56037 56038
imp 21 56039
all 56040
+ 8 0
+ 5 1951
= 56042 56043
ind 21
+ 18 0
= 56046 1
= 18 25
= 1 1950
refl 1951
law 56050
subst 56049 1951 1 55395 56051
refl 8
law 56053
subst 56048 1 1951 56052 56054
add0 8
law 56056
subst 56047 8 56043 56055 56057
mp 56044 56045 56058
+ 2191 6
= 56060 1
s 19
s 55994
= 56063 1
s 20
s 55992
= 56066 1
+ 17 9
+ 94 55684
= 56069 95
= 1 55328
subst 56071 55314 9 55733 55407
refl 56068
law 56073
subst 56070 9 55314 56072 56074
= 1 56069
addS 17 8
law 56077
subst 56076 56068 56065 56078 56074
subst 56067 56068 56038 56075 56079
= 56063 48675
refl 56062
law 56082
subst 56081 19 20 2542 56083
subst 56064 56065 56038 56080 56084
addS 18 1
law 56086
subst 56061 56062 56038 56085 56087
intro 56088
gen 56089
mp 56041 56059 56090
gen 56091
gen 56092
mp 24 56036 56093
intro 56094
+ 48675 5
= 55314 56096
imp 14 56097
all 56098
= 1951 2
ind 14
+ 0 5
= 1 56102
spec 3 1 2542
refl 2
law 56105
subst 56103 2 1 56104 56106
subst 55512 1 2 56107 55395
mp 56100 56101 56108
= 55684 1
s 13
+ 6 17
= 1 56112
spec 11 1 2542
spec 10 5 56114
refl 56096
law 56116
subst 56113 56096 56111 56115 56117
= 55684 48675
refl 9
law 56120
subst 56119 8 13 2542 56121
subst 56110 56111 56096 56118 56122
subst 55329 9 56096 56123 55733
intro 56124
gen 56125
mp 56099 56109 56126
gen 56127
mp 16 56095 56128
intro 56129
+ 6 48675
s 55314
= 56131 56132
imp 10 56133
all 56134
+ 48675 0
= 56136 55392
ind 10
+ 6 0
= 56139 1
= 6 48675
refl 48675
law 56142
subst 56141 1 1951 56052 56143
add0 48675
law 56145
subst 56140 48675 55392 56144 56146
mp 56137 56138 56147
+ 115 6
= 56149 1
s 7
s 55330
= 56152 1
s 9
s 55684
= 56155 48675
refl 56154
law 56157
subst 56156 9 55314 56072 56158
= 56152 48675
refl 56151
law 56161
subst 56160 7 9 2542 56162
subst 56153 56154 56132 56159 56163
addS 6 1
law 56165
subst 56150 56151 56132 56164 56166
intro 56167
gen 56168
mp 56135 56148 56169
gen 56170
mp 12 56130 56171
intro 56172
+ 0 48675
= 56174 48675
imp 3 56175
all 56176
= 2069 0
ind 3
mp 56178 56179 48939
+ 0 6
= 56181 1
s 2
s 56102
= 56184 48675
refl 56183
law 56186
subst 56185 2 1 2542 56187
addS 0 1
law 56189
subst 56182 56183 48675 56188 56190
intro 56191
gen 56192
mp 56177 56180 56193
mp 4 56173 56194"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False) → ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + (((n1 * n8) + (n0 * n9)) + ((n2 * n10) + (n3 * n11)))) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (((n0 * n8) + (n1 * n9)) + ((n3 * n10) + (n2 * n11))))) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + ((((n1 * n10) + (n0 * n11)) + ((n3 * n8) + (n2 * n9))) + ((n2 * n10) + (n3 * n11)))) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + ((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + ((n3 * n10) + (n2 * n11))))) → False)) → False) → ((((n4 + n9) = (n5 + n8)) → (((n6 + n11) = (n7 + n10)) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False) → ((((((n4 + 0) = (n5 + 0)) → (((n6 + 0) = (n7 + 0)) → False)) → False) → False) → ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + 0)) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0)) → False)) → False) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (Nat.succ 0))) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (Nat.succ 0))) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n0 + 0) = (n1 + (Nat.succ 0))) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False) → ((((((n0 + (Nat.succ 0)) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False) → ((((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + (Nat.succ 0))) → False)) → False) → False) → ((((((n0 + 0) = (n1 + 0)) → (((n2 + (Nat.succ 0)) = (n3 + 0)) → False)) → False) → False) → ((((((n0 + 0) = (n1 + (Nat.succ 0))) → (((n2 + 0) = (n3 + (Nat.succ 0))) → False)) → False) → False) → ((((n0 + (Nat.succ 0)) = (n1 + 0)) → (((n2 + (Nat.succ 0)) = (n3 + 0)) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((n4 * n5) = 0) → (((n6 * n7) = 0) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n9) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n8)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n11) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n10)) → False)) → False) → ((((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + n5) = ((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + n4)) → (((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + n7) = (((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n13) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n12)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n15) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n14)) → False)) → False) → ((((((((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3))) + n5) = ((((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3))) + n4)) → (((((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3))) + n7) = (((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n13) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n12)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n15) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n14)) → False)) → False) → ((((((((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3))) + n9) = ((((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3))) + n8)) → (((((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3))) + n11) = (((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 + n9) = (n5 + n8)) → (((n6 + n11) = (n7 + n10)) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n13) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n12)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n15) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n14)) → False)) → False) → ((((((((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3))) + n9) = ((((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3))) + n8)) → (((((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3))) + n11) = (((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n0 + n5) = (n1 + n4)) → (((n2 + n7) = (n3 + n6)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n13) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n12)) → (((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n15) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n14)) → False)) → False) → ((((((((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7))) + n9) = ((((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7))) + n8)) → (((((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7))) + n11) = (((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + n8)) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + n11) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + n10)) → False)) → False) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n25) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n24)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n27) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n26)) → False)) → False) → ((((((((n24 * n0) + (n25 * n1)) + ((n27 * n2) + (n26 * n3))) + n13) = ((((n25 * n0) + (n24 * n1)) + ((n26 * n2) + (n27 * n3))) + n12)) → (((((((n24 * n2) + (n25 * n3)) + ((n26 * n0) + (n27 * n1))) + ((n27 * n2) + (n26 * n3))) + n15) = (((((n25 * n2) + (n24 * n3)) + ((n27 * n0) + (n26 * n1))) + ((n26 * n2) + (n27 * n3))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n25) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n24)) → (((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n27) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n26)) → False)) → False) → ((((((((n24 * n4) + (n25 * n5)) + ((n27 * n6) + (n26 * n7))) + n17) = ((((n25 * n4) + (n24 * n5)) + ((n26 * n6) + (n27 * n7))) + n16)) → (((((((n24 * n6) + (n25 * n7)) + ((n26 * n4) + (n27 * n5))) + ((n27 * n6) + (n26 * n7))) + n19) = (((((n25 * n6) + (n24 * n7)) + ((n27 * n4) + (n26 * n5))) + ((n26 * n6) + (n27 * n7))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((n12 * n16) + (n13 * n17)) + ((n15 * n18) + (n14 * n19))) + n21) = ((((n13 * n16) + (n12 * n17)) + ((n14 * n18) + (n15 * n19))) + n20)) → (((((((n12 * n18) + (n13 * n19)) + ((n14 * n16) + (n15 * n17))) + ((n15 * n18) + (n14 * n19))) + n23) = (((((n13 * n18) + (n12 * n19)) + ((n15 * n16) + (n14 * n17))) + ((n14 * n18) + (n15 * n19))) + n22)) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n25) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n24)) → (((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n27) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n26)) → False)) → False) → ((((((((n24 * n8) + (n25 * n9)) + ((n27 * n10) + (n26 * n11))) + n21) = ((((n25 * n8) + (n24 * n9)) + ((n26 * n10) + (n27 * n11))) + n20)) → (((((((n24 * n10) + (n25 * n11)) + ((n26 * n8) + (n27 * n9))) + ((n27 * n10) + (n26 * n11))) + n23) = (((((n25 * n10) + (n24 * n11)) + ((n27 * n8) + (n26 * n9))) + ((n26 * n10) + (n27 * n11))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + n8)) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + n11) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + n10)) → False)) → False) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n25) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n24)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n27) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n26)) → False)) → False) → ((((((((n24 * n0) + (n25 * n1)) + ((n27 * n2) + (n26 * n3))) + n13) = ((((n25 * n0) + (n24 * n1)) + ((n26 * n2) + (n27 * n3))) + n12)) → (((((((n24 * n2) + (n25 * n3)) + ((n26 * n0) + (n27 * n1))) + ((n27 * n2) + (n26 * n3))) + n15) = (((((n25 * n2) + (n24 * n3)) + ((n27 * n0) + (n26 * n1))) + ((n26 * n2) + (n27 * n3))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n25) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n24)) → (((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n27) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n26)) → False)) → False) → ((((((((n24 * n4) + (n25 * n5)) + ((n27 * n6) + (n26 * n7))) + n17) = ((((n25 * n4) + (n24 * n5)) + ((n26 * n6) + (n27 * n7))) + n16)) → (((((((n24 * n6) + (n25 * n7)) + ((n26 * n4) + (n27 * n5))) + ((n27 * n6) + (n26 * n7))) + n19) = (((((n25 * n6) + (n24 * n7)) + ((n27 * n4) + (n26 * n5))) + ((n26 * n6) + (n27 * n7))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n25) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n24)) → (((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n27) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n26)) → False)) → False) → ((((((((n24 * n8) + (n25 * n9)) + ((n27 * n10) + (n26 * n11))) + n21) = ((((n25 * n8) + (n24 * n9)) + ((n26 * n10) + (n27 * n11))) + n20)) → (((((((n24 * n10) + (n25 * n11)) + ((n26 * n8) + (n27 * n9))) + ((n27 * n10) + (n26 * n11))) + n23) = (((((n25 * n10) + (n24 * n11)) + ((n27 * n8) + (n26 * n9))) + ((n26 * n10) + (n27 * n11))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n12 * n16) + (n13 * n17)) + ((n15 * n18) + (n14 * n19))) + n21) = ((((n13 * n16) + (n12 * n17)) + ((n14 * n18) + (n15 * n19))) + n20)) → (((((((n12 * n18) + (n13 * n19)) + ((n14 * n16) + (n15 * n17))) + ((n15 * n18) + (n14 * n19))) + n23) = (((((n13 * n18) + (n12 * n19)) + ((n15 * n16) + (n14 * n17))) + ((n14 * n18) + (n15 * n19))) + n22)) → False)) → False))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (∀ n29 : Nat, (∀ n30 : Nat, (∀ n31 : Nat, (∀ n32 : Nat, (∀ n33 : Nat, (∀ n34 : Nat, (∀ n35 : Nat, (∀ n36 : Nat, (∀ n37 : Nat, (∀ n38 : Nat, (∀ n39 : Nat, ((((((n12 + 0) = (n13 + 0)) → (((n14 + 0) = (n15 + 0)) → False)) → False) → False) → ((((((((n12 * n16) + (n13 * n17)) + ((n15 * n18) + (n14 * n19))) + n1) = ((((n13 * n16) + (n12 * n17)) + ((n14 * n18) + (n15 * n19))) + n0)) → (((((((n12 * n18) + (n13 * n19)) + ((n14 * n16) + (n15 * n17))) + ((n15 * n18) + (n14 * n19))) + n3) = (((((n13 * n18) + (n12 * n19)) + ((n15 * n16) + (n14 * n17))) + ((n14 * n18) + (n15 * n19))) + n2)) → False)) → False) → ((((((((n12 * n20) + (n13 * n21)) + ((n15 * n22) + (n14 * n23))) + n9) = ((((n13 * n20) + (n12 * n21)) + ((n14 * n22) + (n15 * n23))) + n8)) → (((((((n12 * n22) + (n13 * n23)) + ((n14 * n20) + (n15 * n21))) + ((n15 * n22) + (n14 * n23))) + n11) = (((((n13 * n22) + (n12 * n23)) + ((n15 * n20) + (n14 * n21))) + ((n14 * n22) + (n15 * n23))) + n10)) → False)) → False) → ((((((((n12 * n12) + (n13 * n13)) + ((n15 * n14) + (n14 * n15))) + n25) = ((((n13 * n12) + (n12 * n13)) + ((n14 * n14) + (n15 * n15))) + n24)) → (((((((n12 * n14) + (n13 * n15)) + ((n14 * n12) + (n15 * n13))) + ((n15 * n14) + (n14 * n15))) + n27) = (((((n13 * n14) + (n12 * n15)) + ((n15 * n12) + (n14 * n13))) + ((n14 * n14) + (n15 * n15))) + n26)) → False)) → False) → ((((((((n24 * n12) + (n25 * n13)) + ((n27 * n14) + (n26 * n15))) + n29) = ((((n25 * n12) + (n24 * n13)) + ((n26 * n14) + (n27 * n15))) + n28)) → (((((((n24 * n14) + (n25 * n15)) + ((n26 * n12) + (n27 * n13))) + ((n27 * n14) + (n26 * n15))) + n31) = (((((n25 * n14) + (n24 * n15)) + ((n27 * n12) + (n26 * n13))) + ((n26 * n14) + (n27 * n15))) + n30)) → False)) → False) → (((∀ n40 : Nat, (((∀ n41 : Nat, (((∀ n42 : Nat, (((∀ n43 : Nat, ((((((((((n20 * n20) + (n21 * n21)) + ((n23 * n22) + (n22 * n23))) + n41) = ((((n21 * n20) + (n20 * n21)) + ((n22 * n22) + (n23 * n23))) + n40)) → (((((((n20 * n22) + (n21 * n23)) + ((n22 * n20) + (n23 * n21))) + ((n23 * n22) + (n22 * n23))) + n43) = (((((n21 * n22) + (n20 * n23)) + ((n23 * n20) + (n22 * n21))) + ((n22 * n22) + (n23 * n23))) + n42)) → False)) → False) → ((((((((n40 * n20) + (n41 * n21)) + ((n43 * n22) + (n42 * n23))) + n33) = ((((n41 * n20) + (n40 * n21)) + ((n42 * n22) + (n43 * n23))) + n32)) → (((((((n40 * n22) + (n41 * n23)) + ((n42 * n20) + (n43 * n21))) + ((n43 * n22) + (n42 * n23))) + n35) = (((((n41 * n22) + (n40 * n23)) + ((n43 * n20) + (n42 * n21))) + ((n42 * n22) + (n43 * n23))) + n34)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n40 : Nat, (((∀ n41 : Nat, (((∀ n42 : Nat, (((∀ n43 : Nat, ((((((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n41) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n40)) → (((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n43) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n42)) → False)) → False) → ((((((((n40 * n8) + (n41 * n9)) + ((n43 * n10) + (n42 * n11))) + n37) = ((((n41 * n8) + (n40 * n9)) + ((n42 * n10) + (n43 * n11))) + n36)) → (((((((n40 * n10) + (n41 * n11)) + ((n42 * n8) + (n43 * n9))) + ((n43 * n10) + (n42 * n11))) + n39) = (((((n41 * n10) + (n40 * n11)) + ((n43 * n8) + (n42 * n9))) + ((n42 * n10) + (n43 * n11))) + n38)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + n37) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + n36)) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + n39) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + n38)) → False)) → False) → (((((((n24 * n32) + (n25 * n33)) + ((n27 * n34) + (n26 * n35))) + (((n17 * n4) + (n16 * n5)) + ((n18 * n6) + (n19 * n7)))) = ((((n25 * n32) + (n24 * n33)) + ((n26 * n34) + (n27 * n35))) + (((n16 * n4) + (n17 * n5)) + ((n19 * n6) + (n18 * n7))))) → (((((((n24 * n34) + (n25 * n35)) + ((n26 * n32) + (n27 * n33))) + ((n27 * n34) + (n26 * n35))) + ((((n17 * n6) + (n16 * n7)) + ((n19 * n4) + (n18 * n5))) + ((n18 * n6) + (n19 * n7)))) = (((((n25 * n34) + (n24 * n35)) + ((n27 * n32) + (n26 * n33))) + ((n26 * n34) + (n27 * n35))) + ((((n16 * n6) + (n17 * n7)) + ((n18 * n4) + (n19 * n5))) + ((n19 * n6) + (n18 * n7))))) → False)) → False))))))))))))))))))))))))))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → False)) → False) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n1 + n3) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n5 + n7) + n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = ((((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) + (n8 * n9)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, ((((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = (((n1 + n3) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = (((n5 + n7) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + (((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7)))) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + (((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))))) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n1) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n0)) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n3) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n5) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n4)) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n7) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n1) = (((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n0)) → (((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))) + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n3) = ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))) + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n2)) → False)) → False) → ((((((((n0 * 0) + (n1 * (Nat.succ 0))) + ((n3 * (Nat.succ 0)) + (n2 * 0))) + 0) = ((((n1 * 0) + (n0 * (Nat.succ 0))) + ((n2 * (Nat.succ 0)) + (n3 * 0))) + (Nat.succ (Nat.succ (Nat.succ 0))))) → (((((((n0 * (Nat.succ 0)) + (n1 * 0)) + ((n2 * 0) + (n3 * (Nat.succ 0)))) + ((n3 * (Nat.succ 0)) + (n2 * 0))) + 0) = (((((n1 * (Nat.succ 0)) + (n0 * 0)) + ((n3 * 0) + (n2 * (Nat.succ 0)))) + ((n2 * (Nat.succ 0)) + (n3 * 0))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((((((((0 * 0) + (0 * 0)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + n1) = ((((0 * 0) + (0 * 0)) + ((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ (Nat.succ (Nat.succ 0)))))) + n0)) → (((((((0 * 0) + (0 * (Nat.succ (Nat.succ (Nat.succ 0))))) + ((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * 0))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + n3) = (((((0 * 0) + (0 * (Nat.succ (Nat.succ (Nat.succ 0))))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0))) + ((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2)) → False)) → False) → ((((((((n0 * 0) + (n1 * 0)) + ((n3 * 0) + (n2 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))) = ((((n1 * 0) + (n0 * 0)) + ((n2 * 0) + (n3 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + 0)) → (((((((n0 * 0) + (n1 * (Nat.succ (Nat.succ (Nat.succ 0))))) + ((n2 * 0) + (n3 * 0))) + ((n3 * 0) + (n2 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + 0) = (((((n1 * 0) + (n0 * (Nat.succ (Nat.succ (Nat.succ 0))))) + ((n3 * 0) + (n2 * 0))) + ((n2 * 0) + (n3 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n5) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n4)) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n7) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n9) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n8)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n11) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n10)) → False)) → False) → ((((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + n5) = ((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + n4)) → (((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + n7) = (((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n1) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n0)) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n3) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n1) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n0)) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n3) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n9) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n8)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n11) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n10)) → False)) → False) → ((((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + n5) = ((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + n4)) → (((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + n7) = (((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n9)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n10) + (0 * n11))) + n5) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n8) + (0 * n9)) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n11))) + n4)) → (((((((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n11)) + ((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n9))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n10) + (0 * n11))) + n7) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n10) + (0 * n11)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + (0 * n9)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + n1) = ((((0 * n8) + (0 * n9)) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + n0)) → (((((((0 * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + n3) = (((((0 * n10) + (0 * n11)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))) → False) → (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + (((n1 * n8) + (n0 * n9)) + ((n2 * n10) + (n3 * n11)))) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (((n0 * n8) + (n1 * n9)) + ((n3 * n10) + (n2 * n11))))) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + ((((n1 * n10) + (n0 * n11)) + ((n3 * n8) + (n2 * n9))) + ((n2 * n10) + (n3 * n11)))) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + ((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + ((n3 * n10) + (n2 * n11)))))) → (((n4 + n9) = (n5 + n8)) ∧ ((n6 + n11) = (n7 + n10))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))) → False) → (((((n4 + 0) = (n5 + 0)) ∧ ((n6 + 0) = (n7 + 0))) → False) → (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + 0)) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0))) → False))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (Nat.succ 0))) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0))))))) → ((((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))) → False)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (Nat.succ 0))) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0))))))) → (((((n0 + 0) = (n1 + (Nat.succ 0))) ∧ ((n2 + 0) = (n3 + 0))) → False) → (((((n0 + (Nat.succ 0)) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))) → False) → (((((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + (Nat.succ 0)))) → False) → (((((n0 + 0) = (n1 + 0)) ∧ ((n2 + (Nat.succ 0)) = (n3 + 0))) → False) → (((((n0 + 0) = (n1 + (Nat.succ 0))) ∧ ((n2 + 0) = (n3 + (Nat.succ 0)))) → False) → (((n0 + (Nat.succ 0)) = (n1 + 0)) ∧ ((n2 + (Nat.succ 0)) = (n3 + 0)))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n4 * n5) = 0) ∧ ((n6 * n7) = 0)) ∧ (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n9) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n8)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n11) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n10))) ∧ ((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + n5) = ((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + n4)) ∧ ((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + n7) = (((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + n6))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n13) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n12)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n15) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n14))) ∧ ((((((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3))) + n5) = ((((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3))) + n4)) ∧ ((((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3))) + n7) = (((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3))) + n6)))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n13) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n12)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n15) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n14))) ∧ ((((((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3))) + n9) = ((((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3))) + n8)) ∧ ((((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3))) + n11) = (((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3))) + n10)))))))) → (((n4 + n9) = (n5 + n8)) ∧ ((n6 + n11) = (n7 + n10))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n13) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n12)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n15) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n14))) ∧ ((((((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3))) + n9) = ((((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3))) + n8)) ∧ ((((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3))) + n11) = (((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3))) + n10)))))))) → ((((n0 + n5) = (n1 + n4)) ∧ ((n2 + n7) = (n3 + n6))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n13) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n12)) ∧ ((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n15) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n14))) ∧ ((((((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7))) + n9) = ((((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7))) + n8)) ∧ ((((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7))) + n11) = (((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7))) + n10)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + n8)) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + n11) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + n10))) → ((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n25) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n24)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n27) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n26))) ∧ ((((((n24 * n0) + (n25 * n1)) + ((n27 * n2) + (n26 * n3))) + n13) = ((((n25 * n0) + (n24 * n1)) + ((n26 * n2) + (n27 * n3))) + n12)) ∧ ((((((n24 * n2) + (n25 * n3)) + ((n26 * n0) + (n27 * n1))) + ((n27 * n2) + (n26 * n3))) + n15) = (((((n25 * n2) + (n24 * n3)) + ((n27 * n0) + (n26 * n1))) + ((n26 * n2) + (n27 * n3))) + n14)))))))) → ((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n25) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n24)) ∧ ((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n27) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n26))) ∧ ((((((n24 * n4) + (n25 * n5)) + ((n27 * n6) + (n26 * n7))) + n17) = ((((n25 * n4) + (n24 * n5)) + ((n26 * n6) + (n27 * n7))) + n16)) ∧ ((((((n24 * n6) + (n25 * n7)) + ((n26 * n4) + (n27 * n5))) + ((n27 * n6) + (n26 * n7))) + n19) = (((((n25 * n6) + (n24 * n7)) + ((n27 * n4) + (n26 * n5))) + ((n26 * n6) + (n27 * n7))) + n18)))))))) → (((((((n12 * n16) + (n13 * n17)) + ((n15 * n18) + (n14 * n19))) + n21) = ((((n13 * n16) + (n12 * n17)) + ((n14 * n18) + (n15 * n19))) + n20)) ∧ ((((((n12 * n18) + (n13 * n19)) + ((n14 * n16) + (n15 * n17))) + ((n15 * n18) + (n14 * n19))) + n23) = (((((n13 * n18) + (n12 * n19)) + ((n15 * n16) + (n14 * n17))) + ((n14 * n18) + (n15 * n19))) + n22))) → (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n25) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n24)) ∧ ((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n27) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n26))) ∧ ((((((n24 * n8) + (n25 * n9)) + ((n27 * n10) + (n26 * n11))) + n21) = ((((n25 * n8) + (n24 * n9)) + ((n26 * n10) + (n27 * n11))) + n20)) ∧ ((((((n24 * n10) + (n25 * n11)) + ((n26 * n8) + (n27 * n9))) + ((n27 * n10) + (n26 * n11))) + n23) = (((((n25 * n10) + (n24 * n11)) + ((n27 * n8) + (n26 * n9))) + ((n26 * n10) + (n27 * n11))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + n8)) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + n11) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + n10))) → ((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n25) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n24)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n27) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n26))) ∧ ((((((n24 * n0) + (n25 * n1)) + ((n27 * n2) + (n26 * n3))) + n13) = ((((n25 * n0) + (n24 * n1)) + ((n26 * n2) + (n27 * n3))) + n12)) ∧ ((((((n24 * n2) + (n25 * n3)) + ((n26 * n0) + (n27 * n1))) + ((n27 * n2) + (n26 * n3))) + n15) = (((((n25 * n2) + (n24 * n3)) + ((n27 * n0) + (n26 * n1))) + ((n26 * n2) + (n27 * n3))) + n14)))))))) → ((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n25) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n24)) ∧ ((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n27) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n26))) ∧ ((((((n24 * n4) + (n25 * n5)) + ((n27 * n6) + (n26 * n7))) + n17) = ((((n25 * n4) + (n24 * n5)) + ((n26 * n6) + (n27 * n7))) + n16)) ∧ ((((((n24 * n6) + (n25 * n7)) + ((n26 * n4) + (n27 * n5))) + ((n27 * n6) + (n26 * n7))) + n19) = (((((n25 * n6) + (n24 * n7)) + ((n27 * n4) + (n26 * n5))) + ((n26 * n6) + (n27 * n7))) + n18)))))))) → ((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n25) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n24)) ∧ ((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n27) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n26))) ∧ ((((((n24 * n8) + (n25 * n9)) + ((n27 * n10) + (n26 * n11))) + n21) = ((((n25 * n8) + (n24 * n9)) + ((n26 * n10) + (n27 * n11))) + n20)) ∧ ((((((n24 * n10) + (n25 * n11)) + ((n26 * n8) + (n27 * n9))) + ((n27 * n10) + (n26 * n11))) + n23) = (((((n25 * n10) + (n24 * n11)) + ((n27 * n8) + (n26 * n9))) + ((n26 * n10) + (n27 * n11))) + n22)))))))) → ((((((n12 * n16) + (n13 * n17)) + ((n15 * n18) + (n14 * n19))) + n21) = ((((n13 * n16) + (n12 * n17)) + ((n14 * n18) + (n15 * n19))) + n20)) ∧ ((((((n12 * n18) + (n13 * n19)) + ((n14 * n16) + (n15 * n17))) + ((n15 * n18) + (n14 * n19))) + n23) = (((((n13 * n18) + (n12 * n19)) + ((n15 * n16) + (n14 * n17))) + ((n14 * n18) + (n15 * n19))) + n22))))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (∀ n29 : Nat, (∀ n30 : Nat, (∀ n31 : Nat, (∀ n32 : Nat, (∀ n33 : Nat, (∀ n34 : Nat, (∀ n35 : Nat, (∀ n36 : Nat, (∀ n37 : Nat, (∀ n38 : Nat, (∀ n39 : Nat, (((((n12 + 0) = (n13 + 0)) ∧ ((n14 + 0) = (n15 + 0))) → False) → (((((((n12 * n16) + (n13 * n17)) + ((n15 * n18) + (n14 * n19))) + n1) = ((((n13 * n16) + (n12 * n17)) + ((n14 * n18) + (n15 * n19))) + n0)) ∧ ((((((n12 * n18) + (n13 * n19)) + ((n14 * n16) + (n15 * n17))) + ((n15 * n18) + (n14 * n19))) + n3) = (((((n13 * n18) + (n12 * n19)) + ((n15 * n16) + (n14 * n17))) + ((n14 * n18) + (n15 * n19))) + n2))) → (((((((n12 * n20) + (n13 * n21)) + ((n15 * n22) + (n14 * n23))) + n9) = ((((n13 * n20) + (n12 * n21)) + ((n14 * n22) + (n15 * n23))) + n8)) ∧ ((((((n12 * n22) + (n13 * n23)) + ((n14 * n20) + (n15 * n21))) + ((n15 * n22) + (n14 * n23))) + n11) = (((((n13 * n22) + (n12 * n23)) + ((n15 * n20) + (n14 * n21))) + ((n14 * n22) + (n15 * n23))) + n10))) → (((((((n12 * n12) + (n13 * n13)) + ((n15 * n14) + (n14 * n15))) + n25) = ((((n13 * n12) + (n12 * n13)) + ((n14 * n14) + (n15 * n15))) + n24)) ∧ ((((((n12 * n14) + (n13 * n15)) + ((n14 * n12) + (n15 * n13))) + ((n15 * n14) + (n14 * n15))) + n27) = (((((n13 * n14) + (n12 * n15)) + ((n15 * n12) + (n14 * n13))) + ((n14 * n14) + (n15 * n15))) + n26))) → (((((((n24 * n12) + (n25 * n13)) + ((n27 * n14) + (n26 * n15))) + n29) = ((((n25 * n12) + (n24 * n13)) + ((n26 * n14) + (n27 * n15))) + n28)) ∧ ((((((n24 * n14) + (n25 * n15)) + ((n26 * n12) + (n27 * n13))) + ((n27 * n14) + (n26 * n15))) + n31) = (((((n25 * n14) + (n24 * n15)) + ((n27 * n12) + (n26 * n13))) + ((n26 * n14) + (n27 * n15))) + n30))) → ((∃ n40 : Nat, (∃ n41 : Nat, (∃ n42 : Nat, (∃ n43 : Nat, (((((((n20 * n20) + (n21 * n21)) + ((n23 * n22) + (n22 * n23))) + n41) = ((((n21 * n20) + (n20 * n21)) + ((n22 * n22) + (n23 * n23))) + n40)) ∧ ((((((n20 * n22) + (n21 * n23)) + ((n22 * n20) + (n23 * n21))) + ((n23 * n22) + (n22 * n23))) + n43) = (((((n21 * n22) + (n20 * n23)) + ((n23 * n20) + (n22 * n21))) + ((n22 * n22) + (n23 * n23))) + n42))) ∧ ((((((n40 * n20) + (n41 * n21)) + ((n43 * n22) + (n42 * n23))) + n33) = ((((n41 * n20) + (n40 * n21)) + ((n42 * n22) + (n43 * n23))) + n32)) ∧ ((((((n40 * n22) + (n41 * n23)) + ((n42 * n20) + (n43 * n21))) + ((n43 * n22) + (n42 * n23))) + n35) = (((((n41 * n22) + (n40 * n23)) + ((n43 * n20) + (n42 * n21))) + ((n42 * n22) + (n43 * n23))) + n34)))))))) → ((∃ n40 : Nat, (∃ n41 : Nat, (∃ n42 : Nat, (∃ n43 : Nat, (((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n41) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n40)) ∧ ((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n43) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n42))) ∧ ((((((n40 * n8) + (n41 * n9)) + ((n43 * n10) + (n42 * n11))) + n37) = ((((n41 * n8) + (n40 * n9)) + ((n42 * n10) + (n43 * n11))) + n36)) ∧ ((((((n40 * n10) + (n41 * n11)) + ((n42 * n8) + (n43 * n9))) + ((n43 * n10) + (n42 * n11))) + n39) = (((((n41 * n10) + (n40 * n11)) + ((n43 * n8) + (n42 * n9))) + ((n42 * n10) + (n43 * n11))) + n38)))))))) → (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + n37) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + n36)) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + n39) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + n38))) → ((((((n24 * n32) + (n25 * n33)) + ((n27 * n34) + (n26 * n35))) + (((n17 * n4) + (n16 * n5)) + ((n18 * n6) + (n19 * n7)))) = ((((n25 * n32) + (n24 * n33)) + ((n26 * n34) + (n27 * n35))) + (((n16 * n4) + (n17 * n5)) + ((n19 * n6) + (n18 * n7))))) ∧ ((((((n24 * n34) + (n25 * n35)) + ((n26 * n32) + (n27 * n33))) + ((n27 * n34) + (n26 * n35))) + ((((n17 * n6) + (n16 * n7)) + ((n19 * n4) + (n18 * n5))) + ((n18 * n6) + (n19 * n7)))) = (((((n25 * n34) + (n24 * n35)) + ((n27 * n32) + (n26 * n33))) + ((n26 * n34) + (n27 * n35))) + ((((n16 * n6) + (n17 * n7)) + ((n18 * n4) + (n19 * n5))) + ((n19 * n6) + (n18 * n7))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) → (((∀ n0 : Nat, (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))))) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))) → False) → (∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n1 + n3) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n5 + n7) + n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = ((((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) + (n8 * n9)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))))) → (((∃ n8 : Nat, (∃ n9 : Nat, (((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = (((n1 + n3) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))))) → False) → (∃ n8 : Nat, (∃ n9 : Nat, (((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = (((n5 + n7) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + (((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7)))) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + (((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))))) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7)))))))))) → (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n1) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n0)) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n3) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n2))))))) → False) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n5) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n4)) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n7) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n6))))))))))))))))))))) → ((∃ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n1) = (((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n0)) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))) + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n3) = ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))) + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n2))) ∧ ((((((n0 * 0) + (n1 * (Nat.succ 0))) + ((n3 * (Nat.succ 0)) + (n2 * 0))) + 0) = ((((n1 * 0) + (n0 * (Nat.succ 0))) + ((n2 * (Nat.succ 0)) + (n3 * 0))) + (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((((n0 * (Nat.succ 0)) + (n1 * 0)) + ((n2 * 0) + (n3 * (Nat.succ 0)))) + ((n3 * (Nat.succ 0)) + (n2 * 0))) + 0) = (((((n1 * (Nat.succ 0)) + (n0 * 0)) + ((n3 * 0) + (n2 * (Nat.succ 0)))) + ((n2 * (Nat.succ 0)) + (n3 * 0))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))) ∧ ((∃ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((((((0 * 0) + (0 * 0)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + n1) = ((((0 * 0) + (0 * 0)) + ((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ (Nat.succ (Nat.succ 0)))))) + n0)) ∧ ((((((0 * 0) + (0 * (Nat.succ (Nat.succ (Nat.succ 0))))) + ((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * 0))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + n3) = (((((0 * 0) + (0 * (Nat.succ (Nat.succ (Nat.succ 0))))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0))) + ((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2))) ∧ ((((((n0 * 0) + (n1 * 0)) + ((n3 * 0) + (n2 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))) = ((((n1 * 0) + (n0 * 0)) + ((n2 * 0) + (n3 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + 0)) ∧ ((((((n0 * 0) + (n1 * (Nat.succ (Nat.succ (Nat.succ 0))))) + ((n2 * 0) + (n3 * 0))) + ((n3 * 0) + (n2 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + 0) = (((((n1 * 0) + (n0 * (Nat.succ (Nat.succ (Nat.succ 0))))) + ((n3 * 0) + (n2 * 0))) + ((n2 * 0) + (n3 * (Nat.succ (Nat.succ (Nat.succ 0)))))) + 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n5) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n4)) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n7) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n6))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n9) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n8)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n11) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n10))) ∧ ((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + n5) = ((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + n4)) ∧ ((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + n7) = (((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + n6)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n1) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n0)) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n3) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n2))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n1) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n0)) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n3) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n2))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n9) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n8)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n11) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n10))) ∧ ((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + n5) = ((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + n4)) ∧ ((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + n7) = (((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + n6)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n9)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n10) + (0 * n11))) + n5) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n8) + (0 * n9)) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n11))) + n4)) ∧ ((((((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n11)) + ((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n9))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n10) + (0 * n11))) + n7) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n10) + (0 * n11)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n11))) + n6))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + (0 * n9)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + n1) = ((((0 * n8) + (0 * n9)) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + n0)) ∧ ((((((0 * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + n3) = (((((0 * n10) + (0 * n11)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + n2)))))))))))))))))))))))) :=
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
