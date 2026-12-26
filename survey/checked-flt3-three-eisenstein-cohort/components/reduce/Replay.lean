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
v n3
* 0 1
v n2
* 0 3
+ 2 4
s 0
s 6
s 7
v n1
* 8 9
v n0
* 0 11
+ 10 12
+ 5 13
v n22
v n19
* 0 16
v n18
* 6 18
+ 17 19
v n17
* 0 21
v n16
* 0 23
+ 22 24
+ 20 25
+ 15 26
+ 14 27
* 0 9
* 8 11
+ 29 30
+ 5 31
v n23
* 6 16
* 0 18
+ 34 35
+ 36 25
+ 33 37
+ 32 38
= 28 39
+ 29 12
* 8 3
+ 2 42
+ 41 43
+ 44 13
v n20
* 6 23
+ 22 47
+ 17 35
+ 48 49
+ 50 25
+ 46 51
+ 45 52
* 8 1
+ 54 4
+ 41 55
+ 56 31
v n21
* 6 21
+ 59 24
+ 60 49
+ 61 25
+ 58 62
+ 57 63
= 53 64
bot
imp 65 66
imp 40 67
imp 68 66
imp 69 66
all 70
imp 71 66
imp 72 66
all 73
imp 74 66
imp 75 66
all 76
imp 77 66
imp 78 66
all 79
imp 80 66
* 6 3
+ 2 82
* 6 11
+ 29 84
+ 83 85
+ 86 18
* 6 1
+ 88 4
* 6 9
+ 90 12
+ 89 91
+ 92 16
= 87 93
+ 85 89
+ 95 85
+ 96 23
+ 91 83
+ 98 91
+ 99 21
= 97 100
imp 101 66
imp 94 102
imp 103 66
imp 104 66
all 105
imp 106 66
imp 107 66
all 108
imp 109 66
imp 110 66
all 111
imp 112 66
imp 113 66
all 114
imp 115 66
imp 116 66
v n14
+ 14 118
v n15
+ 32 120
= 119 121
v n12
+ 45 123
v n13
+ 57 125
= 124 126
imp 127 66
imp 122 128
imp 129 66
imp 130 66
all 131
imp 132 66
imp 133 66
all 134
imp 135 66
imp 136 66
all 137
imp 138 66
imp 139 66
all 140
imp 141 66
* 120 120
* 118 118
+ 143 144
* 123 125
* 125 123
+ 146 147
+ 145 148
+ 149 3
* 118 120
* 120 118
+ 151 152
* 125 125
* 123 123
+ 154 155
+ 153 156
+ 157 1
= 150 158
* 120 125
* 118 123
+ 160 161
* 125 120
* 123 118
+ 163 164
+ 162 165
+ 166 148
+ 167 11
* 118 125
* 120 123
+ 169 170
* 123 120
* 125 118
+ 172 173
+ 171 174
+ 175 156
+ 176 9
= 168 177
imp 178 66
imp 159 179
imp 180 66
* 1 120
* 3 118
+ 182 183
* 11 125
* 9 123
+ 185 186
+ 184 187
v n6
+ 188 189
* 3 120
* 1 118
+ 191 192
* 9 125
* 11 123
+ 194 195
+ 193 196
v n7
+ 197 198
= 190 199
* 1 125
* 3 123
+ 201 202
* 9 120
* 11 118
+ 204 205
+ 203 206
+ 207 187
v n4
+ 208 209
* 3 125
* 1 123
+ 211 212
* 11 120
* 9 118
+ 214 215
+ 213 216
+ 217 196
v n5
+ 218 219
= 210 220
imp 221 66
imp 200 222
imp 223 66
imp 224 66
imp 181 225
imp 226 66
imp 227 66
all 228
imp 229 66
imp 230 66
all 231
imp 232 66
imp 233 66
all 234
imp 235 66
imp 236 66
all 237
imp 238 66
* 6 120
* 0 118
+ 240 241
* 0 125
* 0 123
+ 243 244
+ 242 245
+ 16 246
* 0 120
+ 248 241
* 6 123
+ 243 250
+ 249 251
+ 16 252
* 6 118
+ 248 254
* 6 125
+ 256 244
+ 255 257
+ 16 258
* 253 259
+ 249 257
+ 18 261
+ 242 251
+ 18 263
* 262 264
+ 260 265
+ 245 255
+ 267 257
+ 23 268
+ 251 255
+ 270 257
+ 21 271
* 269 272
+ 245 242
+ 274 251
+ 21 275
+ 257 242
+ 277 251
+ 23 278
* 276 279
+ 273 280
+ 266 281
* 247 282
+ 255 245
+ 18 284
* 262 259
* 253 264
+ 286 287
* 276 272
* 269 279
+ 289 290
+ 288 291
* 285 292
+ 283 293
+ 251 249
+ 295 245
+ 23 296
* 253 272
* 262 279
+ 298 299
* 276 259
* 269 264
+ 301 302
+ 300 303
+ 304 281
* 297 305
+ 257 249
+ 307 245
+ 21 308
* 262 272
* 253 279
+ 310 311
* 269 259
* 276 264
+ 313 314
+ 312 315
+ 316 291
* 309 317
+ 306 318
+ 294 319
* 189 1
* 198 3
+ 321 322
* 219 9
* 209 11
+ 324 325
+ 323 326
+ 320 327
* 285 282
* 247 292
+ 329 330
* 309 305
* 297 317
+ 332 333
+ 331 334
* 198 1
* 189 3
+ 336 337
* 209 9
* 219 11
+ 339 340
+ 338 341
+ 335 342
= 328 343
* 247 305
* 285 317
+ 345 346
* 309 282
* 297 292
+ 348 349
+ 347 350
+ 351 319
* 189 9
* 198 11
+ 353 354
* 209 1
* 219 3
+ 356 357
+ 355 358
+ 359 326
+ 352 360
* 285 305
* 247 317
+ 362 363
* 297 282
* 309 292
+ 365 366
+ 364 367
+ 368 334
* 198 9
* 189 11
+ 370 371
* 219 1
* 209 3
+ 373 374
+ 372 375
+ 376 341
+ 369 377
= 361 378
imp 379 66
imp 344 380
imp 381 66
s 8
s 383
s 384
s 385
s 386
s 387
* 388 18
+ 17 389
* 388 21
+ 391 24
+ 390 392
v n38
v n35
* 0 395
v n34
* 6 397
+ 396 398
v n33
* 0 400
v n32
* 0 402
+ 401 403
+ 399 404
+ 394 405
+ 393 406
* 388 16
+ 408 35
* 388 23
+ 22 410
+ 409 411
v n39
* 6 395
* 0 397
+ 414 415
+ 416 404
+ 413 417
+ 412 418
= 407 419
+ 411 390
+ 421 392
v n36
* 6 402
+ 401 424
+ 396 415
+ 425 426
+ 427 404
+ 423 428
+ 422 429
+ 392 409
+ 431 411
v n37
* 6 400
+ 434 403
+ 435 426
+ 436 404
+ 433 437
+ 432 438
= 430 439
imp 440 66
imp 420 441
imp 442 66
+ 255 251
+ 426 435
+ 394 445
+ 444 446
+ 242 257
+ 426 425
+ 413 449
+ 448 450
= 447 451
+ 251 242
+ 453 251
+ 404 399
+ 455 435
+ 423 456
+ 454 457
+ 257 255
+ 459 257
+ 404 416
+ 461 425
+ 433 462
+ 460 463
= 458 464
imp 465 66
imp 452 466
imp 467 66
v n11
* 0 469
v n10
* 6 471
+ 470 472
v n9
* 0 474
v n8
* 6 476
+ 475 477
+ 473 478
+ 416 425
+ 394 480
+ 479 481
* 6 469
* 0 471
+ 483 484
* 6 474
* 0 476
+ 486 487
+ 485 488
+ 399 435
+ 413 490
+ 489 491
= 482 492
+ 478 485
+ 494 478
+ 435 416
+ 496 425
+ 423 497
+ 495 498
+ 488 473
+ 500 488
+ 425 399
+ 502 435
+ 433 503
+ 501 504
= 499 505
imp 506 66
imp 493 507
imp 508 66
* 0 198
* 0 189
+ 510 511
* 8 219
* 0 209
+ 513 514
+ 512 515
v n30
+ 516 517
* 0 219
* 8 209
+ 519 520
+ 512 521
v n31
+ 522 523
= 518 524
+ 519 514
* 8 189
+ 510 527
+ 526 528
+ 529 515
v n28
+ 530 531
* 8 198
+ 533 511
+ 526 534
+ 535 521
v n29
+ 536 537
= 532 538
imp 539 66
imp 525 540
imp 541 66
* 469 469
* 471 471
+ 543 544
* 476 474
* 474 476
+ 546 547
+ 545 548
+ 549 3
* 471 469
* 469 471
+ 551 552
* 474 474
* 476 476
+ 554 555
+ 553 556
+ 557 1
= 550 558
* 469 474
* 471 476
+ 560 561
* 474 469
* 476 471
+ 563 564
+ 562 565
+ 566 548
+ 567 11
* 471 474
* 469 476
+ 569 570
* 476 469
* 474 471
+ 572 573
+ 571 574
+ 575 556
+ 576 9
= 568 577
imp 578 66
imp 559 579
imp 580 66
* 1 469
* 3 471
+ 582 583
* 11 474
* 9 476
+ 585 586
+ 584 587
+ 588 189
* 3 469
* 1 471
+ 590 591
* 9 474
* 11 476
+ 593 594
+ 592 595
+ 596 198
= 589 597
* 1 474
* 3 476
+ 599 600
* 9 469
* 11 471
+ 602 603
+ 601 604
+ 605 587
+ 606 209
* 3 474
* 1 476
+ 608 609
* 11 469
* 9 471
+ 611 612
+ 610 613
+ 614 595
+ 615 219
= 607 616
imp 617 66
imp 598 618
imp 619 66
imp 620 66
imp 581 621
imp 622 66
imp 623 66
all 624
imp 625 66
imp 626 66
all 627
imp 628 66
imp 629 66
all 630
imp 631 66
imp 632 66
all 633
imp 634 66
* 120 469
* 118 471
+ 636 637
* 123 474
* 125 476
+ 639 640
+ 638 641
* 16 642
* 118 469
* 120 471
+ 644 645
* 125 474
* 123 476
+ 647 648
+ 646 649
* 18 650
+ 643 651
* 120 474
* 118 476
+ 653 654
* 125 469
* 123 471
+ 656 657
+ 655 658
+ 659 641
* 23 660
* 118 474
* 120 476
+ 662 663
* 123 469
* 125 471
+ 665 666
+ 664 667
+ 668 649
* 21 669
+ 661 670
+ 652 671
v n26
* 673 1
v n27
* 675 3
+ 674 676
v n25
* 678 9
v n24
* 680 11
+ 679 681
+ 677 682
+ 672 683
* 18 642
* 16 650
+ 685 686
* 21 660
* 23 669
+ 688 689
+ 687 690
* 675 1
* 673 3
+ 692 693
* 680 9
* 678 11
+ 695 696
+ 694 697
+ 691 698
= 684 699
* 16 660
* 18 669
+ 701 702
* 21 642
* 23 650
+ 704 705
+ 703 706
+ 707 671
* 673 9
* 675 11
+ 709 710
* 680 1
* 678 3
+ 712 713
+ 711 714
+ 715 682
+ 708 716
* 18 660
* 16 669
+ 718 719
* 23 642
* 21 650
+ 721 722
+ 720 723
+ 724 690
* 675 9
* 673 11
+ 726 727
* 678 1
* 680 3
+ 729 730
+ 728 731
+ 732 697
+ 725 733
= 717 734
imp 735 66
imp 700 736
imp 737 66
+ 86 118
+ 92 120
= 739 740
+ 96 123
+ 99 125
= 742 743
imp 744 66
imp 741 745
imp 746 66
imp 747 66
all 748
imp 749 66
imp 750 66
all 751
imp 752 66
imp 753 66
all 754
imp 755 66
imp 756 66
all 757
imp 758 66
imp 759 66
imp 760 66
imp 117 761
imp 762 66
imp 763 66
imp 738 764
imp 765 66
imp 766 66
imp 635 767
imp 768 66
imp 769 66
imp 542 770
imp 771 66
imp 772 66
imp 509 773
imp 774 66
imp 775 66
imp 468 776
imp 777 66
imp 778 66
imp 443 779
imp 780 66
imp 781 66
all 782
imp 783 66
imp 784 66
all 785
imp 786 66
imp 787 66
all 788
imp 789 66
imp 790 66
all 791
imp 792 66
imp 793 66
all 794
imp 795 66
imp 796 66
all 797
imp 798 66
imp 799 66
all 800
imp 801 66
imp 802 66
all 803
imp 804 66
imp 805 66
all 806
imp 807 66
imp 808 66
all 809
imp 810 66
imp 811 66
all 812
imp 813 66
imp 814 66
all 815
imp 816 66
imp 817 66
all 818
imp 819 66
imp 820 66
all 821
imp 822 66
imp 823 66
all 824
imp 825 66
imp 826 66
all 827
imp 828 66
imp 829 66
all 830
imp 831 66
imp 832 66
all 833
imp 834 66
imp 835 66
all 836
imp 837 66
imp 838 66
all 839
imp 840 66
imp 382 841
imp 239 842
imp 142 843
imp 117 844
imp 81 845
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
* 469 1
* 471 3
+ 867 868
* 476 9
* 474 11
+ 870 871
+ 869 872
+ 873 6
* 471 1
* 469 3
+ 875 876
* 474 9
* 476 11
+ 878 879
+ 877 880
+ 881 0
= 874 882
* 469 9
* 471 11
+ 884 885
* 474 1
* 476 3
+ 887 888
+ 886 889
+ 890 872
+ 891 0
* 471 9
* 469 11
+ 893 894
* 476 1
* 474 3
+ 896 897
+ 895 898
+ 899 880
+ 900 6
= 892 901
imp 902 66
imp 883 903
imp 904 66
imp 905 66
all 906
imp 907 66
imp 908 66
all 909
imp 910 66
imp 911 66
all 912
imp 913 66
imp 914 66
all 915
imp 916 66
+ 873 189
+ 881 198
= 918 919
+ 891 209
+ 900 219
= 921 922
imp 923 66
imp 920 924
imp 925 66
imp 926 66
all 927
imp 928 66
imp 929 66
all 930
imp 931 66
imp 932 66
all 933
imp 934 66
imp 935 66
all 936
imp 937 66
+ 86 189
+ 92 198
= 939 940
+ 96 209
+ 99 219
= 942 943
imp 944 66
imp 941 945
imp 946 66
imp 947 66
all 948
imp 949 66
imp 950 66
all 951
imp 952 66
imp 953 66
all 954
imp 955 66
imp 956 66
all 957
imp 958 66
imp 959 66
+ 873 0
+ 881 6
= 961 962
+ 900 0
= 892 964
imp 965 66
imp 963 966
imp 967 66
imp 968 66
all 969
imp 970 66
imp 971 66
all 972
imp 973 66
imp 974 66
all 975
imp 976 66
imp 977 66
all 978
imp 979 66
imp 960 980
imp 938 981
imp 917 982
all 983
all 984
all 985
all 986
all 987
all 988
all 989
all 990
* 198 33
* 189 15
+ 992 993
* 209 58
* 219 46
+ 995 996
+ 994 997
* 1 16
* 3 18
+ 999 1000
* 11 21
* 9 23
+ 1002 1003
+ 1001 1004
+ 998 1005
+ 1006 0
* 189 33
* 198 15
+ 1008 1009
* 219 58
* 209 46
+ 1011 1012
+ 1010 1013
* 3 16
* 1 18
+ 1015 1016
* 9 21
* 11 23
+ 1018 1019
+ 1017 1020
+ 1014 1021
+ 1022 6
= 1007 1023
* 198 58
* 189 46
+ 1025 1026
* 219 33
* 209 15
+ 1028 1029
+ 1027 1030
+ 1031 997
* 1 21
* 3 23
+ 1033 1034
* 9 16
* 11 18
+ 1036 1037
+ 1035 1038
+ 1039 1004
+ 1032 1040
+ 1041 0
* 189 58
* 198 46
+ 1043 1044
* 209 33
* 219 15
+ 1046 1047
+ 1045 1048
+ 1049 1013
* 3 21
* 1 23
+ 1051 1052
* 11 16
* 9 18
+ 1054 1055
+ 1053 1056
+ 1057 1020
+ 1050 1058
+ 1059 0
= 1042 1060
imp 1061 66
imp 1024 1062
imp 1063 66
imp 1064 66
all 1065
imp 1066 66
imp 1067 66
all 1068
imp 1069 66
imp 1070 66
all 1071
imp 1072 66
imp 1073 66
all 1074
imp 1075 66
imp 1076 66
all 1077
imp 1078 66
imp 1079 66
all 1080
imp 1081 66
imp 1082 66
all 1083
imp 1084 66
imp 1085 66
all 1086
imp 1087 66
+ 873 285
+ 881 247
= 1089 1090
+ 891 297
+ 900 309
= 1092 1093
imp 1094 66
imp 1091 1095
imp 1096 66
imp 1097 66
all 1098
imp 1099 66
imp 1100 66
all 1101
imp 1102 66
imp 1103 66
all 1104
imp 1105 66
imp 1106 66
all 1107
imp 1108 66
+ 342 262
+ 327 253
= 1110 1111
+ 377 269
+ 360 276
= 1113 1114
imp 1115 66
imp 1112 1116
imp 1117 66
imp 1118 66
all 1119
imp 1120 66
imp 1121 66
all 1122
imp 1123 66
imp 1124 66
all 1125
imp 1126 66
imp 1127 66
all 1128
imp 1129 66
* 198 120
* 189 118
+ 1131 1132
* 209 125
* 219 123
+ 1134 1135
+ 1133 1136
+ 1137 588
+ 1138 0
* 189 120
* 198 118
+ 1140 1141
* 219 125
* 209 123
+ 1143 1144
+ 1142 1145
+ 1146 596
+ 1147 6
= 1139 1148
* 198 125
* 189 123
+ 1150 1151
* 219 120
* 209 118
+ 1153 1154
+ 1152 1155
+ 1156 1136
+ 1157 606
+ 1158 0
* 189 125
* 198 123
+ 1160 1161
* 209 120
* 219 118
+ 1163 1164
+ 1162 1165
+ 1166 1145
+ 1167 615
+ 1168 0
= 1159 1169
imp 1170 66
imp 1149 1171
imp 1172 66
imp 1173 66
all 1174
imp 1175 66
imp 1176 66
all 1177
imp 1178 66
imp 1179 66
all 1180
imp 1181 66
imp 1182 66
all 1183
imp 1184 66
imp 1185 66
all 1186
imp 1187 66
imp 1188 66
all 1189
imp 1190 66
imp 1191 66
all 1192
imp 1193 66
imp 1194 66
all 1195
imp 1196 66
imp 960 1197
imp 1130 1198
imp 1109 1199
imp 1088 1200
all 1201
all 1202
all 1203
all 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
+ 342 264
+ 327 259
= 1218 1219
+ 377 279
+ 360 272
= 1221 1222
imp 1223 66
imp 1220 1224
imp 1225 66
imp 1226 66
all 1227
imp 1228 66
imp 1229 66
all 1230
imp 1231 66
imp 1232 66
all 1233
imp 1234 66
imp 1235 66
all 1236
imp 1237 66
imp 1238 1198
imp 1109 1239
imp 1088 1240
all 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
all 1248
all 1249
all 1250
all 1251
all 1252
all 1253
all 1254
all 1255
all 1256
+ 873 262
+ 881 253
= 1258 1259
+ 891 269
+ 900 276
= 1261 1262
imp 1263 66
imp 1260 1264
imp 1265 66
imp 1266 66
all 1267
imp 1268 66
imp 1269 66
all 1270
imp 1271 66
imp 1272 66
all 1273
imp 1274 66
imp 1275 66
all 1276
imp 1277 66
imp 1278 1239
imp 1088 1279
all 1280
all 1281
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
imp 1296 66
imp 1257 1297
imp 1298 66
imp 1299 66
imp 1217 1300
imp 1301 66
imp 1302 66
imp 991 1303
imp 1304 66
+ 1 0
+ 3 0
= 1306 1307
+ 9 0
+ 11 0
= 1309 1310
imp 1311 66
imp 1308 1312
imp 1313 66
imp 1314 66
+ 198 0
+ 189 0
= 1316 1317
+ 219 0
+ 209 0
= 1319 1320
imp 1321 66
imp 1318 1322
imp 1323 66
imp 1324 66
imp 1315 1325
imp 938 1326
all 1327
all 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
+ 469 0
+ 471 0
= 1336 1337
+ 474 0
+ 476 0
= 1339 1340
imp 1341 66
imp 1338 1342
imp 1343 66
imp 1344 66
* 469 198
* 471 189
+ 1346 1347
* 476 219
* 474 209
+ 1349 1350
+ 1348 1351
+ 1352 18
* 471 198
* 469 189
+ 1354 1355
* 474 219
* 476 209
+ 1357 1358
+ 1356 1359
+ 1360 16
= 1353 1361
* 469 219
* 471 209
+ 1363 1364
* 474 198
* 476 189
+ 1366 1367
+ 1365 1368
+ 1369 1351
+ 1370 23
* 471 219
* 469 209
+ 1372 1373
* 476 198
* 474 189
+ 1375 1376
+ 1374 1377
+ 1378 1359
+ 1379 21
= 1371 1380
imp 1381 66
imp 1362 1382
imp 1383 66
+ 873 118
+ 881 120
= 1385 1386
+ 891 123
+ 900 125
= 1388 1389
imp 1390 66
imp 1387 1391
imp 1392 66
* 198 675
* 189 673
+ 1394 1395
* 209 678
* 219 680
+ 1397 1398
+ 1396 1399
* 1 33
* 3 15
+ 1401 1402
* 11 58
* 9 46
+ 1404 1405
+ 1403 1406
+ 1400 1407
+ 1408 18
* 189 675
* 198 673
+ 1410 1411
* 219 678
* 209 680
+ 1413 1414
+ 1412 1415
* 3 33
* 1 15
+ 1417 1418
* 9 58
* 11 46
+ 1420 1421
+ 1419 1422
+ 1416 1423
+ 1424 16
= 1409 1425
* 198 678
* 189 680
+ 1427 1428
* 219 675
* 209 673
+ 1430 1431
+ 1429 1432
+ 1433 1399
* 1 58
* 3 46
+ 1435 1436
* 9 33
* 11 15
+ 1438 1439
+ 1437 1440
+ 1441 1406
+ 1434 1442
+ 1443 23
* 189 678
* 198 680
+ 1445 1446
* 209 675
* 219 673
+ 1448 1449
+ 1447 1450
+ 1451 1415
* 3 58
* 1 46
+ 1453 1454
* 11 33
* 9 15
+ 1456 1457
+ 1455 1458
+ 1459 1422
+ 1452 1460
+ 1461 21
= 1444 1462
imp 1463 66
imp 1426 1464
imp 1465 66
imp 1466 66
all 1467
imp 1468 66
imp 1469 66
all 1470
imp 1471 66
imp 1472 66
all 1473
imp 1474 66
imp 1475 66
all 1476
imp 1477 66
imp 1478 66
all 1479
imp 1480 66
imp 1481 66
all 1482
imp 1483 66
imp 1484 66
all 1485
imp 1486 66
imp 1487 66
all 1488
imp 1489 66
imp 1490 1197
imp 1393 1491
imp 1384 1492
imp 1345 1493
all 1494
all 1495
all 1496
all 1497
all 1498
all 1499
all 1500
all 1501
all 1502
all 1503
all 1504
all 1505
all 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
all 1513
+ 342 471
+ 327 469
= 1515 1516
+ 377 476
+ 360 474
= 1518 1519
imp 1520 66
imp 1517 1521
imp 1522 66
imp 1523 66
all 1524
imp 1525 66
imp 1526 66
all 1527
imp 1528 66
imp 1529 66
all 1530
imp 1531 66
imp 1532 66
all 1533
imp 1534 66
+ 342 0
+ 327 6
= 1536 1537
+ 377 0
+ 360 0
= 1539 1540
imp 1541 66
imp 1538 1542
imp 1543 66
imp 1544 66
all 1545
imp 1546 66
imp 1547 66
all 1548
imp 1549 66
imp 1550 66
all 1551
imp 1552 66
imp 1553 66
all 1554
imp 1555 66
imp 1556 927
imp 1557 66
imp 1558 66
all 1559
imp 1560 66
imp 1561 66
all 1562
imp 1563 66
imp 1564 66
all 1565
imp 1566 66
imp 1567 66
all 1568
imp 1569 66
imp 1535 1570
imp 938 1571
imp 1325 1572
all 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
all 1580
+ 998 588
+ 1582 0
+ 1014 596
+ 1584 6
= 1583 1585
+ 1032 606
+ 1587 0
+ 1050 615
+ 1589 0
= 1588 1590
imp 1591 66
imp 1586 1592
imp 1593 66
imp 1594 66
all 1595
imp 1596 66
imp 1597 66
all 1598
imp 1599 66
imp 1600 66
all 1601
imp 1602 66
imp 1603 66
all 1604
imp 1605 66
imp 1606 66
all 1607
imp 1608 66
imp 1609 66
all 1610
imp 1611 66
imp 1612 66
all 1613
imp 1614 66
imp 1615 66
all 1616
imp 1617 66
+ 1137 1005
+ 1619 0
+ 1146 1021
+ 1621 6
= 1620 1622
+ 1157 1040
+ 1624 0
+ 1167 1058
+ 1626 0
= 1625 1627
imp 1628 66
imp 1623 1629
imp 1630 66
imp 1631 66
all 1632
imp 1633 66
imp 1634 66
all 1635
imp 1636 66
imp 1637 66
all 1638
imp 1639 66
imp 1640 66
all 1641
imp 1642 66
imp 1643 66
all 1644
imp 1645 66
imp 1646 66
all 1647
imp 1648 66
imp 1649 66
all 1650
imp 1651 66
imp 1652 66
all 1653
imp 1654 66
+ 642 327
+ 650 342
= 1656 1657
+ 660 360
+ 669 377
= 1659 1660
imp 1661 66
imp 1658 1662
imp 1663 66
+ 873 18
+ 881 16
= 1665 1666
+ 891 23
+ 900 21
= 1668 1669
imp 1670 66
imp 1667 1671
imp 1672 66
imp 1673 66
imp 1556 1674
imp 1675 66
imp 1676 66
all 1677
imp 1678 66
imp 1679 66
all 1680
imp 1681 66
imp 1682 66
all 1683
imp 1684 66
imp 1685 66
all 1686
imp 1687 66
imp 1664 1688
imp 1655 1689
imp 1618 1690
imp 1325 1691
all 1692
all 1693
all 1694
all 1695
all 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
all 1707
imp 1708 66
imp 1581 1709
imp 1710 66
imp 1711 66
imp 1514 1712
imp 1713 66
imp 1714 66
imp 1335 1715
imp 1716 66
* 189 189
* 1718 189
= 209 1719
* 1 3
* 209 1721
* 219 219
* 1723 219
= 1722 1724
+ 6 11
= 1726 209
imp 1727 66
all 1728
imp 1729 66
= 1726 1
imp 1731 66
all 1732
imp 1733 66
= 1726 189
imp 1735 66
all 1736
imp 1737 66
* 388 219
= 9 1739
= 11 527
s 9
+ 1742 11
= 1743 3
imp 1744 66
all 1745
imp 1746 66
imp 1741 1747
imp 1740 1748
imp 1738 1749
imp 1734 1750
imp 1730 1751
imp 1725 1752
imp 1720 1753
all 1754
all 1755
all 1756
all 1757
all 1758
all 1759
all 1760
* 209 209
* 1 1
+ 1762 1763
+ 1721 339
+ 1764 1765
* 3 3
* 9 9
+ 1767 1768
+ 1766 1769
+ 1770 0
* 1 209
+ 1772 356
* 1 9
+ 374 1774
+ 1773 1775
* 9 3
* 3 9
+ 1777 1778
+ 1776 1779
+ 1780 11
= 1771 1781
= 1320 1306
= 1307 1309
imp 1784 66
imp 1783 1785
imp 1786 66
imp 1787 66
= 1726 9
imp 1789 66
all 1790
imp 1791 66
imp 1788 1792
imp 1782 1793
all 1794
all 1795
all 1796
all 1797
all 1798
imp 1325 1315
imp 635 1800
all 1801
all 1802
all 1803
all 1804
all 1805
all 1806
all 1807
all 1808
v n40
+ 1810 0
+ 413 0
= 1811 1812
+ 394 0
+ 433 0
= 1814 1815
imp 1816 66
imp 1813 1817
imp 1818 66
imp 1819 66
+ 123 0
= 1821 1336
= 1337 1339
imp 1823 66
imp 1822 1824
imp 1825 66
imp 1826 66
+ 531 0
+ 675 0
= 1828 1829
+ 673 0
+ 678 0
= 1831 1832
imp 1833 66
imp 1830 1834
imp 1835 66
imp 1836 66
+ 680 0
+ 33 0
= 1838 1839
+ 15 0
+ 58 0
= 1841 1842
imp 1843 66
imp 1840 1844
imp 1845 66
imp 1846 66
* 0 423
+ 1848 396
* 8 397
+ 1850 401
+ 1849 1851
+ 1852 413
* 8 400
+ 415 1854
+ 1849 1855
+ 1856 1810
= 1853 1857
+ 415 401
* 8 395
+ 1848 1860
+ 1859 1861
+ 1862 1851
+ 1863 433
* 8 423
+ 1865 396
+ 1859 1866
+ 1867 1855
+ 1868 394
= 1864 1869
imp 1870 66
imp 1858 1871
imp 1872 66
* 1810 1810
* 413 413
+ 1874 1875
* 433 394
* 394 433
+ 1877 1878
+ 1876 1879
+ 1880 3
* 413 1810
* 1810 413
+ 1882 1883
* 394 394
* 433 433
+ 1885 1886
+ 1884 1887
+ 1888 1
= 1881 1889
* 1810 394
* 413 433
+ 1891 1892
* 394 1810
* 433 413
+ 1894 1895
+ 1893 1896
+ 1897 1879
+ 1898 11
* 413 394
* 1810 433
+ 1900 1901
* 433 1810
* 394 413
+ 1903 1904
+ 1902 1905
+ 1906 1887
+ 1907 9
= 1899 1908
imp 1909 66
imp 1890 1910
imp 1911 66
* 1 1810
* 3 413
+ 1913 1914
* 11 394
* 9 433
+ 1916 1917
+ 1915 1918
+ 1919 16
* 3 1810
* 1 413
+ 1921 1922
* 9 394
* 11 433
+ 1924 1925
+ 1923 1926
+ 1927 46
= 1920 1928
* 1 394
* 3 433
+ 1930 1931
* 9 1810
* 11 413
+ 1933 1934
+ 1932 1935
+ 1936 1918
+ 1937 21
* 3 394
* 1 433
+ 1939 1940
* 11 1810
* 9 413
+ 1942 1943
+ 1941 1944
+ 1945 1926
+ 1946 18
= 1938 1947
imp 1948 66
imp 1929 1949
imp 1950 66
imp 1951 66
imp 1912 1952
imp 1953 66
imp 1954 66
all 1955
imp 1956 66
imp 1957 66
all 1958
imp 1959 66
imp 1960 66
all 1961
imp 1962 66
imp 1963 66
all 1964
imp 1965 66
* 33 3
+ 712 1967
* 58 9
* 15 11
+ 1969 1970
+ 1968 1971
+ 1972 0
* 33 1
+ 1974 730
* 15 9
* 58 11
+ 1976 1977
+ 1975 1978
+ 1979 6
= 1973 1980
* 33 11
+ 695 1982
* 15 1
* 58 3
+ 1984 1985
+ 1983 1986
+ 1987 1971
+ 1988 0
* 33 9
+ 1990 681
* 58 1
* 15 3
+ 1992 1993
+ 1991 1994
+ 1995 1978
+ 1996 0
= 1989 1997
imp 1998 66
imp 1981 1999
imp 2000 66
imp 2001 66
all 2002
imp 2003 66
imp 2004 66
all 2005
imp 2006 66
imp 2007 66
all 2008
imp 2009 66
imp 2010 66
all 2011
imp 2012 66
* 531 680
* 675 33
+ 2014 2015
* 678 15
* 673 58
+ 2017 2018
+ 2016 2019
* 402 2020
* 675 680
* 531 33
+ 2022 2023
* 673 15
* 678 58
+ 2025 2026
+ 2024 2027
* 523 2028
+ 2021 2029
* 531 15
* 675 58
+ 2031 2032
* 673 680
* 678 33
+ 2034 2035
+ 2033 2036
+ 2037 2019
* 537 2038
* 675 15
* 531 58
+ 2040 2041
* 678 680
* 673 33
+ 2043 2044
+ 2042 2045
+ 2046 2027
* 517 2047
+ 2039 2048
+ 2030 2049
* 16 23
* 46 120
+ 2051 2052
* 18 118
* 21 125
+ 2054 2055
+ 2053 2056
+ 2050 2057
* 523 2020
* 402 2028
+ 2059 2060
* 517 2038
* 537 2047
+ 2062 2063
+ 2061 2064
* 46 23
* 16 120
+ 2066 2067
* 21 118
* 18 125
+ 2069 2070
+ 2068 2071
+ 2065 2072
= 2058 2073
* 402 2038
* 523 2047
+ 2075 2076
* 517 2020
* 537 2028
+ 2078 2079
+ 2077 2080
+ 2081 2049
* 16 118
* 46 125
+ 2083 2084
* 21 23
* 18 120
+ 2086 2087
+ 2085 2088
+ 2089 2056
+ 2082 2090
* 523 2038
* 402 2047
+ 2092 2093
* 537 2020
* 517 2028
+ 2095 2096
+ 2094 2097
+ 2098 2064
* 46 118
* 16 125
+ 2100 2101
* 18 23
* 21 120
+ 2103 2104
+ 2102 2105
+ 2106 2071
+ 2099 2107
= 2091 2108
imp 2109 66
imp 2074 2110
imp 2111 66
* 23 23
+ 2113 143
+ 173 169
+ 2114 2115
+ 2116 3
* 120 23
* 23 120
+ 2118 2119
+ 144 154
+ 2120 2121
+ 2122 1
= 2117 2123
* 23 118
+ 2125 160
* 118 23
+ 2127 163
+ 2126 2128
+ 2129 2115
+ 2130 11
* 23 125
+ 152 2132
* 125 23
+ 2134 151
+ 2133 2135
+ 2136 2121
+ 2137 9
= 2131 2138
imp 2139 66
imp 2124 2140
imp 2141 66
+ 1052 191
+ 205 194
+ 2143 2144
+ 2145 469
+ 1034 182
+ 215 185
+ 2147 2148
+ 2149 123
= 2146 2150
+ 192 211
+ 1003 214
+ 2152 2153
+ 2154 2144
+ 2155 474
+ 183 201
+ 1019 204
+ 2157 2158
+ 2159 2148
+ 2160 471
= 2156 2161
imp 2162 66
imp 2151 2163
imp 2164 66
imp 2165 66
imp 2142 2166
imp 2167 66
imp 2168 66
all 2169
imp 2170 66
imp 2171 66
all 2172
imp 2173 66
imp 2174 66
all 2175
imp 2176 66
imp 2177 66
all 2178
imp 2179 66
+ 896 322
+ 324 371
+ 2181 2182
+ 2183 0
+ 336 888
+ 353 340
+ 2185 2186
+ 2187 6
= 2184 2188
+ 870 354
+ 321 357
+ 2190 2191
+ 2192 2182
+ 2193 0
+ 370 879
+ 373 337
+ 2195 2196
+ 2197 2186
+ 2198 0
= 2194 2199
imp 2200 66
imp 2189 2201
imp 2202 66
imp 2203 66
all 2204
imp 2205 66
imp 2206 66
all 2207
imp 2208 66
imp 2209 66
all 2210
imp 2211 66
imp 2212 66
all 2213
imp 2214 66
+ 1358 336
+ 357 353
+ 2216 2217
+ 2218 523
* 198 209
+ 2220 896
+ 337 324
+ 2221 2222
+ 2223 402
= 2219 2224
+ 888 370
* 189 209
+ 2227 373
+ 2226 2228
+ 2229 2217
+ 2230 537
+ 322 870
* 219 209
+ 2233 321
+ 2232 2234
+ 2235 2222
+ 2236 517
= 2231 2237
imp 2238 66
imp 2225 2239
imp 2240 66
imp 2241 66
imp 2215 2242
imp 2243 66
imp 2244 66
imp 2180 2245
imp 2246 66
+ 1876 1902
+ 2248 1887
+ 2249 0
+ 1884 1893
+ 2251 1879
+ 2252 11
= 2250 2253
= 356 0
= 1778 0
imp 2256 66
imp 2255 2257
imp 2258 66
+ 48 255
+ 2260 1
+ 60 242
+ 2262 209
= 2261 2263
+ 255 60
+ 2265 255
+ 2266 9
+ 242 48
+ 2268 242
+ 2269 3
= 2267 2270
imp 2271 66
imp 2264 2272
imp 2273 66
= 1743 189
imp 2275 66
all 2276
imp 2277 66
imp 1788 66
imp 2278 2279
imp 2280 66
imp 2281 66
imp 1782 2282
imp 2283 66
imp 2284 66
imp 2274 2285
imp 2286 66
imp 2287 66
imp 2259 2288
imp 2289 66
imp 2290 66
all 2291
imp 2292 66
imp 2293 66
all 2294
imp 2295 66
imp 2296 66
all 2297
imp 2298 66
imp 2299 66
all 2300
imp 2301 66
imp 2302 66
all 2303
imp 2304 66
imp 2254 2305
imp 2247 2306
imp 2112 2307
imp 2013 2308
imp 1966 2309
imp 1873 2310
imp 1847 2311
imp 1837 2312
imp 1827 2313
imp 1820 2314
all 2315
all 2316
all 2317
all 2318
all 2319
all 2320
all 2321
all 2322
all 2323
all 2324
all 2325
all 2326
all 2327
all 2328
all 2329
all 2330
all 2331
all 2332
all 2333
all 2334
all 2335
all 2336
all 2337
all 2338
all 2339
all 2340
all 2341
all 2342
all 2343
all 2344
all 2345
all 2346
all 2347
all 2348
all 2349
all 2350
all 2351
all 2352
all 2353
all 2354
all 2355
imp 2356 66
imp 1809 2357
imp 2358 66
imp 2359 66
imp 1799 2360
imp 2361 66
imp 2362 66
imp 1761 2363
imp 2364 66
+ 1352 881
+ 1360 873
= 2366 2367
+ 1370 900
+ 1379 891
= 2369 2370
imp 2371 66
imp 2368 2372
imp 2373 66
+ 198 3
+ 189 1
= 2375 2376
+ 219 11
+ 209 9
= 2378 2379
imp 2380 66
imp 2377 2381
imp 2382 66
imp 2374 2383
imp 1345 2384
all 2385
all 2386
all 2387
all 2388
all 2389
all 2390
all 2391
all 2392
all 2393
all 2394
all 2395
all 2396
+ 327 0
= 1536 2398
imp 2399 1542
imp 2400 66
imp 2401 66
imp 1315 2402
imp 1325 2403
all 2404
all 2405
all 2406
all 2407
all 2408
all 2409
all 2410
all 2411
imp 1556 1315
all 2413
all 2414
all 2415
all 2416
+ 3 6
= 1306 2418
imp 2419 1312
imp 2420 66
imp 2421 66
+ 1 6
= 2423 1307
imp 2424 1312
imp 2425 66
imp 2426 66
+ 11 6
= 1309 2428
imp 2429 66
imp 1308 2430
imp 2431 66
imp 2432 66
+ 9 6
= 2434 1310
imp 2435 66
imp 1308 2436
imp 2437 66
imp 2438 66
imp 2419 2430
imp 2440 66
imp 2441 66
imp 2424 2436
imp 2443 66
imp 2442 2444
imp 2439 2445
imp 2433 2446
imp 2427 2447
imp 2422 2448
imp 1556 2449
all 2450
all 2451
all 2452
all 2453
imp 2454 66
imp 2417 2455
imp 2456 66
imp 2457 66
imp 2412 2458
imp 2459 66
imp 2460 66
imp 2397 2461
imp 2462 66
+ 120 0
+ 118 0
= 2464 2465
+ 125 0
= 2467 1821
imp 2468 66
imp 2466 2469
imp 2470 66
imp 2471 66
* 120 1
* 118 3
+ 2473 2474
* 123 9
* 125 11
+ 2476 2477
+ 2475 2478
+ 2479 0
* 118 1
* 120 3
+ 2481 2482
* 125 9
* 123 11
+ 2484 2485
+ 2483 2486
+ 2487 6
= 2480 2488
* 120 9
* 118 11
+ 2490 2491
* 125 1
* 123 3
+ 2493 2494
+ 2492 2495
+ 2496 2478
+ 2497 0
* 118 9
* 120 11
+ 2499 2500
* 123 1
* 125 3
+ 2502 2503
+ 2501 2504
+ 2505 2486
+ 2506 0
= 2498 2507
imp 2508 66
imp 2489 2509
imp 2510 66
imp 2511 66
all 2512
imp 2513 66
imp 2514 66
all 2515
imp 2516 66
imp 2517 66
all 2518
imp 2519 66
imp 2520 66
all 2521
imp 2522 66
* 16 16
* 18 18
+ 2524 2525
* 23 21
+ 2527 2086
+ 2526 2528
+ 2529 3
* 18 16
* 16 18
+ 2531 2532
* 21 21
+ 2534 2113
+ 2533 2535
+ 2536 1
= 2530 2537
* 16 21
+ 2539 2103
* 21 16
* 23 18
+ 2541 2542
+ 2540 2543
+ 2544 2528
+ 2545 11
* 18 21
+ 2547 2051
* 23 16
* 21 18
+ 2549 2550
+ 2548 2551
+ 2552 2535
+ 2553 9
= 2546 2554
imp 2555 66
imp 2538 2556
imp 2557 66
+ 1005 189
+ 1021 198
= 2559 2560
+ 1040 209
+ 1058 219
= 2562 2563
imp 2564 66
imp 2561 2565
imp 2566 66
imp 2567 66
imp 2558 2568
imp 2569 66
imp 2570 66
all 2571
imp 2572 66
imp 2573 66
all 2574
imp 2575 66
imp 2576 66
all 2577
imp 2578 66
imp 2579 66
all 2580
imp 2581 66
+ 14 18
+ 32 16
= 2583 2584
+ 45 23
+ 57 21
= 2586 2587
imp 2588 66
imp 2585 2589
imp 2590 66
imp 2591 66
all 2592
imp 2593 66
imp 2594 66
all 2595
imp 2596 66
imp 2597 66
all 2598
imp 2599 66
imp 2600 66
all 2601
imp 2602 66
* 33 33
* 15 15
+ 2604 2605
* 46 58
* 58 46
+ 2607 2608
+ 2606 2609
+ 2610 3
* 15 33
* 33 15
+ 2612 2613
* 58 58
* 46 46
+ 2615 2616
+ 2614 2617
+ 2618 1
= 2611 2619
* 33 58
* 15 46
+ 2621 2622
* 58 33
* 46 15
+ 2624 2625
+ 2623 2626
+ 2627 2609
+ 2628 11
* 15 58
* 33 46
+ 2630 2631
* 46 33
* 58 15
+ 2633 2634
+ 2632 2635
+ 2636 2617
+ 2637 9
= 2629 2638
imp 2639 66
imp 2620 2640
imp 2641 66
+ 1407 471
+ 1423 469
= 2643 2644
+ 1442 476
+ 1460 474
= 2646 2647
imp 2648 66
imp 2645 2649
imp 2650 66
imp 2651 66
imp 2642 2652
imp 2653 66
imp 2654 66
all 2655
imp 2656 66
imp 2657 66
all 2658
imp 2659 66
imp 2660 66
all 2661
imp 2662 66
imp 2663 66
all 2664
imp 2665 66
* 198 523
* 189 517
+ 2667 2668
* 209 537
* 219 531
+ 2670 2671
+ 2669 2672
* 1 675
* 3 673
+ 2674 2675
* 11 678
* 9 680
+ 2677 2678
+ 2676 2679
+ 2673 2680
+ 2681 0
* 189 523
* 198 517
+ 2683 2684
* 219 537
* 209 531
+ 2686 2687
+ 2685 2688
* 3 675
* 1 673
+ 2690 2691
* 9 678
* 11 680
+ 2693 2694
+ 2692 2695
+ 2689 2696
+ 2697 6
= 2682 2698
* 198 537
* 189 531
+ 2700 2701
* 219 523
* 209 517
+ 2703 2704
+ 2702 2705
+ 2706 2672
* 1 678
* 3 680
+ 2708 2709
* 9 675
* 11 673
+ 2711 2712
+ 2710 2713
+ 2714 2679
+ 2707 2715
+ 2716 0
* 189 537
* 198 531
+ 2718 2719
* 209 523
* 219 517
+ 2721 2722
+ 2720 2723
+ 2724 2688
* 3 678
* 1 680
+ 2726 2727
* 11 675
* 9 673
+ 2729 2730
+ 2728 2731
+ 2732 2695
+ 2725 2733
+ 2734 0
= 2717 2735
imp 2736 66
imp 2699 2737
imp 2738 66
imp 2739 66
all 2740
imp 2741 66
imp 2742 66
all 2743
imp 2744 66
imp 2745 66
all 2746
imp 2747 66
imp 2748 66
all 2749
imp 2750 66
imp 2751 66
all 2752
imp 2753 66
imp 2754 66
all 2755
imp 2756 66
imp 2757 66
all 2758
imp 2759 66
imp 2760 66
all 2761
imp 2762 66
+ 86 15
+ 92 33
= 2764 2765
+ 96 46
+ 99 58
= 2767 2768
imp 2769 66
imp 2766 2770
imp 2771 66
imp 2772 66
all 2773
imp 2774 66
imp 2775 66
all 2776
imp 2777 66
imp 2778 66
all 2779
imp 2780 66
imp 2781 66
all 2782
imp 2783 66
imp 2784 66
* 0 33
* 6 15
+ 2786 2787
* 0 58
* 0 46
+ 2789 2790
+ 2788 2791
+ 673 2792
+ 14 2793
* 6 33
* 0 15
+ 2795 2796
+ 2797 2791
+ 675 2798
+ 32 2799
= 2794 2800
* 6 46
+ 2789 2802
+ 2786 2796
+ 2803 2804
+ 2805 2791
+ 680 2806
+ 45 2807
* 6 58
+ 2809 2790
+ 2810 2804
+ 2811 2791
+ 678 2812
+ 57 2813
= 2808 2814
imp 2815 66
imp 2801 2816
imp 2817 66
imp 2818 66
all 2819
imp 2820 66
imp 2821 66
all 2822
imp 2823 66
imp 2824 66
all 2825
imp 2826 66
imp 2827 66
all 2828
imp 2829 66
+ 49 48
+ 33 2831
+ 20 60
+ 33 2833
* 2832 2834
+ 49 60
+ 15 2836
+ 36 48
+ 15 2838
* 2837 2839
+ 2835 2840
+ 25 20
+ 2842 60
+ 46 2843
+ 48 20
+ 2845 60
+ 58 2846
* 2844 2847
+ 25 36
+ 2849 48
+ 58 2850
+ 60 36
+ 2852 48
+ 46 2853
* 2851 2854
+ 2848 2855
+ 2841 2856
* 38 2857
* 2837 2834
* 2832 2839
+ 2859 2860
* 2851 2847
* 2844 2854
+ 2862 2863
+ 2861 2864
* 27 2865
+ 2858 2866
* 2832 2847
* 2837 2854
+ 2868 2869
* 2851 2834
* 2844 2839
+ 2871 2872
+ 2870 2873
+ 2874 2856
* 52 2875
* 2837 2847
* 2832 2854
+ 2877 2878
* 2844 2834
* 2851 2839
+ 2880 2881
+ 2879 2882
+ 2883 2864
* 63 2884
+ 2876 2885
+ 2867 2886
+ 2887 881
* 27 2857
* 38 2865
+ 2889 2890
* 63 2875
* 52 2884
+ 2892 2893
+ 2891 2894
+ 2895 873
= 2888 2896
* 38 2875
* 27 2884
+ 2898 2899
* 63 2857
* 52 2865
+ 2901 2902
+ 2900 2903
+ 2904 2886
+ 2905 900
* 27 2875
* 38 2884
+ 2907 2908
* 52 2857
* 63 2865
+ 2910 2911
+ 2909 2912
+ 2913 2894
+ 2914 891
= 2906 2915
imp 2916 66
imp 2897 2917
imp 2918 66
imp 2919 66
imp 2830 2920
imp 2921 66
imp 2922 66
imp 2785 2923
imp 2924 66
imp 2925 66
imp 2763 2926
imp 2927 66
imp 2928 66
imp 2666 2929
imp 2930 66
imp 2931 66
imp 2603 2932
imp 2933 66
v n42
* 0 413
* 6 394
+ 2936 2937
* 0 433
+ 2939 1848
+ 2938 2940
+ 2935 2941
+ 393 2942
v n43
* 6 413
* 0 394
+ 2945 2946
+ 2947 2940
+ 2944 2948
+ 412 2949
= 2943 2950
* 6 423
+ 2939 2952
+ 2936 2946
+ 2953 2954
+ 2955 2940
+ 1810 2956
+ 422 2957
v n41
* 6 433
+ 2960 1848
+ 2961 2954
+ 2962 2940
+ 2959 2963
+ 432 2964
= 2958 2965
imp 2966 66
imp 2951 2967
imp 2968 66
+ 2954 2961
+ 2935 2970
+ 444 2971
+ 2954 2953
+ 2944 2973
+ 448 2974
= 2972 2975
+ 2940 2938
+ 2977 2961
+ 1810 2978
+ 454 2979
+ 2940 2947
+ 2981 2953
+ 2959 2982
+ 460 2983
= 2980 2984
imp 2985 66
imp 2976 2986
imp 2987 66
+ 2947 2953
+ 2935 2989
+ 479 2990
+ 2938 2961
+ 2944 2992
+ 489 2993
= 2991 2994
+ 2961 2947
+ 2996 2953
+ 1810 2997
+ 495 2998
+ 2953 2938
+ 3000 2961
+ 2959 3001
+ 501 3002
= 2999 3003
imp 3004 66
imp 2995 3005
imp 3006 66
+ 516 397
+ 522 395
= 3008 3009
+ 530 402
+ 536 400
= 3011 3012
imp 3013 66
imp 3010 3014
imp 3015 66
* 517 1
* 523 3
+ 3017 3018
* 537 9
* 531 11
+ 3020 3021
+ 3019 3022
+ 672 3023
* 523 1
* 517 3
+ 3025 3026
* 531 9
* 537 11
+ 3028 3029
+ 3027 3030
+ 691 3031
= 3024 3032
* 517 9
* 523 11
+ 3034 3035
* 531 1
* 537 3
+ 3037 3038
+ 3036 3039
+ 3040 3022
+ 708 3041
* 523 9
* 517 11
+ 3043 3044
* 537 1
* 531 3
+ 3046 3047
+ 3045 3048
+ 3049 3030
+ 725 3050
= 3042 3051
imp 3052 66
imp 3033 3053
imp 3054 66
+ 1408 0
+ 1424 6
= 3056 3057
+ 1443 0
+ 1461 0
= 3059 3060
imp 3061 66
imp 3058 3062
imp 3063 66
imp 3064 66
all 3065
imp 3066 66
imp 3067 66
all 3068
imp 3069 66
imp 3070 66
all 3071
imp 3072 66
imp 3073 66
all 3074
imp 3075 66
imp 3076 66
all 3077
imp 3078 66
imp 3079 66
all 3080
imp 3081 66
imp 3082 66
all 3083
imp 3084 66
imp 3085 66
all 3086
imp 3087 66
+ 1400 1005
+ 3089 0
+ 1416 1021
+ 3091 6
= 3090 3092
+ 1434 1040
+ 3094 0
+ 1452 1058
+ 3096 0
= 3095 3097
imp 3098 66
imp 3093 3099
imp 3100 66
imp 3101 66
all 3102
imp 3103 66
imp 3104 66
all 3105
imp 3106 66
imp 3107 66
all 3108
imp 3109 66
imp 3110 66
all 3111
imp 3112 66
imp 3113 66
all 3114
imp 3115 66
imp 3116 66
all 3117
imp 3118 66
imp 3119 66
all 3120
imp 3121 66
imp 3122 66
all 3123
imp 3124 66
+ 16 0
+ 18 0
= 3126 3127
+ 21 0
+ 23 0
= 3129 3130
imp 3131 66
imp 3128 3132
imp 3133 66
imp 3134 66
imp 1345 66
imp 2472 3136
imp 3137 66
imp 3138 66
imp 3135 3139
imp 3140 66
imp 3141 66
imp 1088 3142
imp 3143 66
imp 3144 66
imp 3125 3145
imp 3146 66
imp 3147 66
imp 3088 3148
imp 3149 66
imp 3150 66
imp 760 3151
imp 3152 66
imp 3153 66
imp 117 3154
imp 3155 66
imp 3156 66
imp 3055 3157
imp 3158 66
imp 3159 66
imp 635 3160
imp 3161 66
imp 3162 66
imp 3016 3163
imp 3164 66
imp 3165 66
imp 3007 3166
imp 3167 66
imp 3168 66
imp 2988 3169
imp 3170 66
imp 3171 66
imp 2969 3172
imp 3173 66
imp 3174 66
all 3175
imp 3176 66
imp 3177 66
all 3178
imp 3179 66
imp 3180 66
all 3181
imp 3182 66
imp 3183 66
all 3184
imp 3185 66
imp 3186 66
all 3187
imp 3188 66
imp 3189 66
all 3190
imp 3191 66
imp 3192 66
all 3193
imp 3194 66
imp 3195 66
all 3196
imp 3197 66
imp 3198 66
all 3199
imp 3200 66
imp 3201 66
all 3202
imp 3203 66
imp 3204 66
all 3205
imp 3206 66
imp 3207 66
all 3208
imp 3209 66
imp 3210 66
all 3211
imp 3212 66
imp 3213 66
all 3214
imp 3215 66
imp 3216 66
all 3217
imp 3218 66
imp 3219 66
all 3220
imp 3221 66
imp 3222 66
all 3223
imp 3224 66
imp 3225 66
all 3226
imp 3227 66
imp 3228 66
all 3229
imp 3230 66
imp 3231 66
all 3232
imp 3233 66
imp 2934 3234
imp 2582 3235
imp 2523 3236
imp 2472 3237
all 3238
all 3239
all 3240
all 3241
all 3242
all 3243
all 3244
all 3245
all 3246
all 3247
all 3248
all 3249
all 3250
all 3251
all 3252
all 3253
all 3254
all 3255
all 3256
all 3257
all 3258
all 3259
all 3260
all 3261
imp 2463 3262
imp 2365 3263
imp 1717 3264
imp 1305 3265
imp 866 3266"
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
* 0 1
= 42 0
all 43
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 18 1
+ 57 46
= 63 64
all 65
all 66
all 67
v n3
* 0 69
* 0 17
+ 70 71
s 0
s 73
s 74
* 75 5
+ 76 42
+ 72 77
v n22
v n19
* 0 80
v n18
* 73 82
+ 81 83
v n17
* 0 85
v n16
* 0 87
+ 86 88
+ 84 89
+ 79 90
+ 78 91
* 0 5
* 75 1
+ 93 94
+ 72 95
v n23
* 73 80
* 0 82
+ 98 99
+ 100 89
+ 97 101
+ 96 102
= 92 103
+ 93 42
* 75 17
+ 70 106
+ 105 107
+ 108 77
v n20
* 73 87
+ 86 111
+ 81 99
+ 112 113
+ 114 89
+ 110 115
+ 109 116
* 75 69
+ 118 71
+ 105 119
+ 120 95
v n21
* 73 85
+ 123 88
+ 124 113
+ 125 89
+ 122 126
+ 121 127
= 117 128
bot
imp 129 130
imp 104 131
imp 132 130
imp 133 130
all 134
imp 135 130
imp 136 130
all 137
imp 138 130
imp 139 130
all 140
imp 141 130
imp 142 130
all 143
imp 144 130
* 73 17
+ 70 146
* 73 1
+ 93 148
+ 147 149
+ 150 82
* 73 69
+ 152 71
* 73 5
+ 154 42
+ 153 155
+ 156 80
= 151 157
+ 149 153
+ 159 149
+ 160 87
+ 155 147
+ 162 155
+ 163 85
= 161 164
imp 165 130
imp 158 166
imp 167 130
imp 168 130
all 169
imp 170 130
imp 171 130
all 172
imp 173 130
imp 174 130
all 175
imp 176 130
imp 177 130
all 178
imp 179 130
imp 180 130
v n14
+ 78 182
v n15
+ 96 184
= 183 185
v n12
+ 109 187
v n13
+ 121 189
= 188 190
imp 191 130
imp 186 192
imp 193 130
imp 194 130
all 195
imp 196 130
imp 197 130
all 198
imp 199 130
imp 200 130
all 201
imp 202 130
imp 203 130
all 204
imp 205 130
* 184 184
* 182 182
+ 207 208
* 187 189
* 189 187
+ 210 211
+ 209 212
+ 213 17
* 182 184
* 184 182
+ 215 216
* 189 189
* 187 187
+ 218 219
+ 217 220
+ 221 69
= 214 222
* 184 189
* 182 187
+ 224 225
* 189 184
* 187 182
+ 227 228
+ 226 229
+ 230 212
+ 231 1
* 182 189
* 184 187
+ 233 234
* 187 184
* 189 182
+ 236 237
+ 235 238
+ 239 220
+ 240 5
= 232 241
imp 242 130
imp 223 243
imp 244 130
* 69 184
* 17 182
+ 246 247
* 1 189
* 5 187
+ 249 250
+ 248 251
v n6
+ 252 253
* 17 184
* 69 182
+ 255 256
* 5 189
* 1 187
+ 258 259
+ 257 260
v n7
+ 261 262
= 254 263
* 69 189
* 17 187
+ 265 266
* 5 184
* 1 182
+ 268 269
+ 267 270
+ 271 251
v n4
+ 272 273
* 17 189
* 69 187
+ 275 276
* 1 184
* 5 182
+ 278 279
+ 277 280
+ 281 260
v n5
+ 282 283
= 274 284
imp 285 130
imp 264 286
imp 287 130
imp 288 130
imp 245 289
imp 290 130
imp 291 130
all 292
imp 293 130
imp 294 130
all 295
imp 296 130
imp 297 130
all 298
imp 299 130
imp 300 130
all 301
imp 302 130
* 73 184
* 0 182
+ 304 305
* 0 189
* 0 187
+ 307 308
+ 306 309
+ 80 310
* 0 184
+ 312 305
* 73 187
+ 307 314
+ 313 315
+ 80 316
* 73 182
+ 312 318
* 73 189
+ 320 308
+ 319 321
+ 80 322
* 317 323
+ 313 321
+ 82 325
+ 306 315
+ 82 327
* 326 328
+ 324 329
+ 309 319
+ 331 321
+ 87 332
+ 315 319
+ 334 321
+ 85 335
* 333 336
+ 309 306
+ 338 315
+ 85 339
+ 321 306
+ 341 315
+ 87 342
* 340 343
+ 337 344
+ 330 345
* 311 346
+ 319 309
+ 82 348
* 326 323
* 317 328
+ 350 351
* 340 336
* 333 343
+ 353 354
+ 352 355
* 349 356
+ 347 357
+ 315 313
+ 359 309
+ 87 360
* 317 336
* 326 343
+ 362 363
* 340 323
* 333 328
+ 365 366
+ 364 367
+ 368 345
* 361 369
+ 321 313
+ 371 309
+ 85 372
* 326 336
* 317 343
+ 374 375
* 333 323
* 340 328
+ 377 378
+ 376 379
+ 380 355
* 373 381
+ 370 382
+ 358 383
* 253 69
* 262 17
+ 385 386
* 283 5
* 273 1
+ 388 389
+ 387 390
+ 384 391
* 349 346
* 311 356
+ 393 394
* 373 369
* 361 381
+ 396 397
+ 395 398
* 262 69
* 253 17
+ 400 401
* 273 5
* 283 1
+ 403 404
+ 402 405
+ 399 406
= 392 407
* 311 369
* 349 381
+ 409 410
* 373 346
* 361 356
+ 412 413
+ 411 414
+ 415 383
* 253 5
* 262 1
+ 417 418
* 273 69
* 283 17
+ 420 421
+ 419 422
+ 423 390
+ 416 424
* 349 369
* 311 381
+ 426 427
* 361 346
* 373 356
+ 429 430
+ 428 431
+ 432 398
* 262 5
* 253 1
+ 434 435
* 283 69
* 273 17
+ 437 438
+ 436 439
+ 440 405
+ 433 441
= 425 442
imp 443 130
imp 408 444
imp 445 130
s 75
s 447
s 448
s 449
s 450
s 451
* 452 82
+ 81 453
* 452 85
+ 455 88
+ 454 456
v n38
v n35
* 0 459
v n34
* 73 461
+ 460 462
v n33
* 0 464
v n32
* 0 466
+ 465 467
+ 463 468
+ 458 469
+ 457 470
* 452 80
+ 472 99
* 452 87
+ 86 474
+ 473 475
v n39
* 73 459
* 0 461
+ 478 479
+ 480 468
+ 477 481
+ 476 482
= 471 483
+ 475 454
+ 485 456
v n36
* 73 466
+ 465 488
+ 460 479
+ 489 490
+ 491 468
+ 487 492
+ 486 493
+ 456 473
+ 495 475
v n37
* 73 464
+ 498 467
+ 499 490
+ 500 468
+ 497 501
+ 496 502
= 494 503
imp 504 130
imp 484 505
imp 506 130
+ 319 315
+ 490 499
+ 458 509
+ 508 510
+ 306 321
+ 490 489
+ 477 513
+ 512 514
= 511 515
+ 315 306
+ 517 315
+ 468 463
+ 519 499
+ 487 520
+ 518 521
+ 321 319
+ 523 321
+ 468 480
+ 525 489
+ 497 526
+ 524 527
= 522 528
imp 529 130
imp 516 530
imp 531 130
v n11
* 0 533
v n10
* 73 535
+ 534 536
v n9
* 0 538
v n8
* 73 540
+ 539 541
+ 537 542
+ 480 489
+ 458 544
+ 543 545
* 73 533
* 0 535
+ 547 548
* 73 538
* 0 540
+ 550 551
+ 549 552
+ 463 499
+ 477 554
+ 553 555
= 546 556
+ 542 549
+ 558 542
+ 499 480
+ 560 489
+ 487 561
+ 559 562
+ 552 537
+ 564 552
+ 489 463
+ 566 499
+ 497 567
+ 565 568
= 563 569
imp 570 130
imp 557 571
imp 572 130
* 0 262
* 0 253
+ 574 575
* 75 283
* 0 273
+ 577 578
+ 576 579
v n30
+ 580 581
* 0 283
* 75 273
+ 583 584
+ 576 585
v n31
+ 586 587
= 582 588
+ 583 578
* 75 253
+ 574 591
+ 590 592
+ 593 579
v n28
+ 594 595
* 75 262
+ 597 575
+ 590 598
+ 599 585
v n29
+ 600 601
= 596 602
imp 603 130
imp 589 604
imp 605 130
* 533 533
* 535 535
+ 607 608
* 540 538
* 538 540
+ 610 611
+ 609 612
+ 613 17
* 535 533
* 533 535
+ 615 616
* 538 538
* 540 540
+ 618 619
+ 617 620
+ 621 69
= 614 622
* 533 538
* 535 540
+ 624 625
* 538 533
* 540 535
+ 627 628
+ 626 629
+ 630 612
+ 631 1
* 535 538
* 533 540
+ 633 634
* 540 533
* 538 535
+ 636 637
+ 635 638
+ 639 620
+ 640 5
= 632 641
imp 642 130
imp 623 643
imp 644 130
* 69 533
* 17 535
+ 646 647
* 1 538
* 5 540
+ 649 650
+ 648 651
+ 652 253
* 17 533
* 69 535
+ 654 655
* 5 538
* 1 540
+ 657 658
+ 656 659
+ 660 262
= 653 661
* 69 538
* 17 540
+ 663 664
* 5 533
* 1 535
+ 666 667
+ 665 668
+ 669 651
+ 670 273
* 17 538
* 69 540
+ 672 673
* 1 533
* 5 535
+ 675 676
+ 674 677
+ 678 659
+ 679 283
= 671 680
imp 681 130
imp 662 682
imp 683 130
imp 684 130
imp 645 685
imp 686 130
imp 687 130
all 688
imp 689 130
imp 690 130
all 691
imp 692 130
imp 693 130
all 694
imp 695 130
imp 696 130
all 697
imp 698 130
* 184 533
* 182 535
+ 700 701
* 187 538
* 189 540
+ 703 704
+ 702 705
* 80 706
* 182 533
* 184 535
+ 708 709
* 189 538
* 187 540
+ 711 712
+ 710 713
* 82 714
+ 707 715
* 184 538
* 182 540
+ 717 718
* 189 533
* 187 535
+ 720 721
+ 719 722
+ 723 705
* 87 724
* 182 538
* 184 540
+ 726 727
* 187 533
* 189 535
+ 729 730
+ 728 731
+ 732 713
* 85 733
+ 725 734
+ 716 735
v n26
* 737 69
v n27
* 739 17
+ 738 740
v n25
* 742 5
v n24
* 744 1
+ 743 745
+ 741 746
+ 736 747
* 82 706
* 80 714
+ 749 750
* 85 724
* 87 733
+ 752 753
+ 751 754
* 739 69
* 737 17
+ 756 757
* 744 5
* 742 1
+ 759 760
+ 758 761
+ 755 762
= 748 763
* 80 724
* 82 733
+ 765 766
* 85 706
* 87 714
+ 768 769
+ 767 770
+ 771 735
* 737 5
* 739 1
+ 773 774
* 744 69
* 742 17
+ 776 777
+ 775 778
+ 779 746
+ 772 780
* 82 724
* 80 733
+ 782 783
* 87 706
* 85 714
+ 785 786
+ 784 787
+ 788 754
* 739 5
* 737 1
+ 790 791
* 742 69
* 744 17
+ 793 794
+ 792 795
+ 796 761
+ 789 797
= 781 798
imp 799 130
imp 764 800
imp 801 130
+ 150 182
+ 156 184
= 803 804
+ 160 187
+ 163 189
= 806 807
imp 808 130
imp 805 809
imp 810 130
imp 811 130
all 812
imp 813 130
imp 814 130
all 815
imp 816 130
imp 817 130
all 818
imp 819 130
imp 820 130
all 821
imp 822 130
imp 823 130
imp 824 130
imp 181 825
imp 826 130
imp 827 130
imp 802 828
imp 829 130
imp 830 130
imp 699 831
imp 832 130
imp 833 130
imp 606 834
imp 835 130
imp 836 130
imp 573 837
imp 838 130
imp 839 130
imp 532 840
imp 841 130
imp 842 130
imp 507 843
imp 844 130
imp 845 130
all 846
imp 847 130
imp 848 130
all 849
imp 850 130
imp 851 130
all 852
imp 853 130
imp 854 130
all 855
imp 856 130
imp 857 130
all 858
imp 859 130
imp 860 130
all 861
imp 862 130
imp 863 130
all 864
imp 865 130
imp 866 130
all 867
imp 868 130
imp 869 130
all 870
imp 871 130
imp 872 130
all 873
imp 874 130
imp 875 130
all 876
imp 877 130
imp 878 130
all 879
imp 880 130
imp 881 130
all 882
imp 883 130
imp 884 130
all 885
imp 886 130
imp 887 130
all 888
imp 889 130
imp 890 130
all 891
imp 892 130
imp 893 130
all 894
imp 895 130
imp 896 130
all 897
imp 898 130
imp 899 130
all 900
imp 901 130
imp 902 130
all 903
imp 904 130
imp 446 905
imp 303 906
imp 206 907
imp 181 908
imp 145 909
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
all 925
all 926
all 927
all 928
all 929
imp 930 930
* 533 69
* 535 17
+ 932 933
* 540 5
* 538 1
+ 935 936
+ 934 937
+ 938 73
* 535 69
* 533 17
+ 940 941
* 538 5
* 540 1
+ 943 944
+ 942 945
+ 946 0
= 939 947
* 533 5
* 535 1
+ 949 950
* 538 69
* 540 17
+ 952 953
+ 951 954
+ 955 937
+ 956 0
* 535 5
* 533 1
+ 958 959
* 540 69
* 538 17
+ 961 962
+ 960 963
+ 964 945
+ 965 73
= 957 966
imp 967 130
imp 948 968
imp 969 130
imp 970 130
all 971
imp 972 130
imp 973 130
all 974
imp 975 130
imp 976 130
all 977
imp 978 130
imp 979 130
all 980
imp 981 130
+ 938 253
+ 946 262
= 983 984
+ 956 273
+ 965 283
= 986 987
imp 988 130
imp 985 989
imp 990 130
imp 991 130
all 992
imp 993 130
imp 994 130
all 995
imp 996 130
imp 997 130
all 998
imp 999 130
imp 1000 130
all 1001
imp 1002 130
+ 150 253
+ 156 262
= 1004 1005
+ 160 273
+ 163 283
= 1007 1008
imp 1009 130
imp 1006 1010
imp 1011 130
imp 1012 130
all 1013
imp 1014 130
imp 1015 130
all 1016
imp 1017 130
imp 1018 130
all 1019
imp 1020 130
imp 1021 130
all 1022
imp 1023 130
imp 1024 130
+ 938 0
+ 946 73
= 1026 1027
+ 965 0
= 957 1029
imp 1030 130
imp 1028 1031
imp 1032 130
imp 1033 130
all 1034
imp 1035 130
imp 1036 130
all 1037
imp 1038 130
imp 1039 130
all 1040
imp 1041 130
imp 1042 130
all 1043
imp 1044 130
imp 1025 1045
imp 1003 1046
imp 982 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
* 262 97
* 253 79
+ 1057 1058
* 273 122
* 283 110
+ 1060 1061
+ 1059 1062
* 69 80
* 17 82
+ 1064 1065
* 1 85
* 5 87
+ 1067 1068
+ 1066 1069
+ 1063 1070
+ 1071 0
* 253 97
* 262 79
+ 1073 1074
* 283 122
* 273 110
+ 1076 1077
+ 1075 1078
* 17 80
* 69 82
+ 1080 1081
* 5 85
* 1 87
+ 1083 1084
+ 1082 1085
+ 1079 1086
+ 1087 73
= 1072 1088
* 262 122
* 253 110
+ 1090 1091
* 283 97
* 273 79
+ 1093 1094
+ 1092 1095
+ 1096 1062
* 69 85
* 17 87
+ 1098 1099
* 5 80
* 1 82
+ 1101 1102
+ 1100 1103
+ 1104 1069
+ 1097 1105
+ 1106 0
* 253 122
* 262 110
+ 1108 1109
* 273 97
* 283 79
+ 1111 1112
+ 1110 1113
+ 1114 1078
* 17 85
* 69 87
+ 1116 1117
* 1 80
* 5 82
+ 1119 1120
+ 1118 1121
+ 1122 1085
+ 1115 1123
+ 1124 0
= 1107 1125
imp 1126 130
imp 1089 1127
imp 1128 130
imp 1129 130
all 1130
imp 1131 130
imp 1132 130
all 1133
imp 1134 130
imp 1135 130
all 1136
imp 1137 130
imp 1138 130
all 1139
imp 1140 130
imp 1141 130
all 1142
imp 1143 130
imp 1144 130
all 1145
imp 1146 130
imp 1147 130
all 1148
imp 1149 130
imp 1150 130
all 1151
imp 1152 130
+ 938 349
+ 946 311
= 1154 1155
+ 956 361
+ 965 373
= 1157 1158
imp 1159 130
imp 1156 1160
imp 1161 130
imp 1162 130
all 1163
imp 1164 130
imp 1165 130
all 1166
imp 1167 130
imp 1168 130
all 1169
imp 1170 130
imp 1171 130
all 1172
imp 1173 130
+ 406 326
+ 391 317
= 1175 1176
+ 441 333
+ 424 340
= 1178 1179
imp 1180 130
imp 1177 1181
imp 1182 130
imp 1183 130
all 1184
imp 1185 130
imp 1186 130
all 1187
imp 1188 130
imp 1189 130
all 1190
imp 1191 130
imp 1192 130
all 1193
imp 1194 130
* 262 184
* 253 182
+ 1196 1197
* 273 189
* 283 187
+ 1199 1200
+ 1198 1201
+ 1202 652
+ 1203 0
* 253 184
* 262 182
+ 1205 1206
* 283 189
* 273 187
+ 1208 1209
+ 1207 1210
+ 1211 660
+ 1212 73
= 1204 1213
* 262 189
* 253 187
+ 1215 1216
* 283 184
* 273 182
+ 1218 1219
+ 1217 1220
+ 1221 1201
+ 1222 670
+ 1223 0
* 253 189
* 262 187
+ 1225 1226
* 273 184
* 283 182
+ 1228 1229
+ 1227 1230
+ 1231 1210
+ 1232 679
+ 1233 0
= 1224 1234
imp 1235 130
imp 1214 1236
imp 1237 130
imp 1238 130
all 1239
imp 1240 130
imp 1241 130
all 1242
imp 1243 130
imp 1244 130
all 1245
imp 1246 130
imp 1247 130
all 1248
imp 1249 130
imp 1250 130
all 1251
imp 1252 130
imp 1253 130
all 1254
imp 1255 130
imp 1256 130
all 1257
imp 1258 130
imp 1259 130
all 1260
imp 1261 130
imp 1025 1262
imp 1195 1263
imp 1174 1264
imp 1153 1265
all 1266
all 1267
all 1268
all 1269
all 1270
all 1271
all 1272
all 1273
all 1274
all 1275
all 1276
all 1277
all 1278
all 1279
all 1280
all 1281
+ 406 328
+ 391 323
= 1283 1284
+ 441 343
+ 424 336
= 1286 1287
imp 1288 130
imp 1285 1289
imp 1290 130
imp 1291 130
all 1292
imp 1293 130
imp 1294 130
all 1295
imp 1296 130
imp 1297 130
all 1298
imp 1299 130
imp 1300 130
all 1301
imp 1302 130
imp 1303 1263
imp 1174 1304
imp 1153 1305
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
+ 938 326
+ 946 317
= 1323 1324
+ 956 333
+ 965 340
= 1326 1327
imp 1328 130
imp 1325 1329
imp 1330 130
imp 1331 130
all 1332
imp 1333 130
imp 1334 130
all 1335
imp 1336 130
imp 1337 130
all 1338
imp 1339 130
imp 1340 130
all 1341
imp 1342 130
imp 1343 1304
imp 1153 1344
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
imp 1361 130
imp 1322 1362
imp 1363 130
imp 1364 130
imp 1282 1365
imp 1366 130
imp 1367 130
imp 1056 1368
imp 1369 130
imp 1370 1282
+ 283 17
+ 273 69
= 1372 1373
+ 69 1
= 1375 18
+ 283 1
+ 273 5
= 1377 1378
imp 1376 1379
imp 1374 1380
all 1381
all 1382
all 1383
all 1384
all 1385
all 1386
+ 533 253
+ 535 262
= 1388 1389
+ 538 273
+ 540 283
= 1391 1392
imp 1393 130
imp 1390 1394
imp 1395 130
+ 262 17
+ 253 69
= 1397 1398
imp 1379 130
imp 1399 1400
imp 1401 130
+ 533 17
+ 535 69
= 1403 1404
+ 538 1
+ 540 5
= 1406 1407
imp 1408 130
imp 1405 1409
imp 1410 130
imp 1402 1411
imp 1396 1412
all 1413
all 1414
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
* 17 262
* 69 253
+ 1426 1427
* 5 283
* 1 273
+ 1429 1430
+ 1428 1431
+ 406 1432
* 69 262
* 17 253
+ 1434 1435
* 1 283
* 5 273
+ 1437 1438
+ 1436 1439
+ 391 1440
= 1433 1441
* 17 283
* 69 273
+ 1443 1444
* 1 262
* 5 253
+ 1446 1447
+ 1445 1448
+ 1449 1431
+ 441 1450
* 69 283
* 17 273
+ 1452 1453
* 5 262
* 1 253
+ 1455 1456
+ 1454 1457
+ 1458 1439
+ 424 1459
= 1451 1460
imp 1461 130
imp 1442 1462
imp 1463 130
all 1464
all 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
imp 1370 1322
imp 1370 1361
+ 533 0
+ 535 0
= 1475 1476
+ 538 0
+ 540 0
= 1478 1479
imp 1480 130
imp 1477 1481
imp 1482 130
imp 1483 130
* 533 262
* 535 253
+ 1485 1486
* 540 283
* 538 273
+ 1488 1489
+ 1487 1490
+ 1491 946
* 535 262
* 533 253
+ 1493 1494
* 538 283
* 540 273
+ 1496 1497
+ 1495 1498
+ 1499 938
= 1492 1500
* 533 283
* 535 273
+ 1502 1503
* 538 262
* 540 253
+ 1505 1506
+ 1504 1507
+ 1508 1490
+ 1509 965
* 535 283
* 533 273
+ 1511 1512
* 540 262
* 538 253
+ 1514 1515
+ 1513 1516
+ 1517 1498
+ 1518 956
= 1510 1519
imp 1520 130
imp 1501 1521
imp 1522 130
imp 1523 1402
imp 1484 1524
all 1525
all 1526
all 1527
all 1528
all 1529
all 1530
all 1531
all 1532
all 1533
all 1534
all 1535
all 1536
+ 262 0
+ 253 0
= 1538 1539
+ 283 0
+ 273 0
= 1541 1542
imp 1543 130
imp 1540 1544
imp 1545 130
imp 1546 130
+ 69 0
+ 17 0
= 1548 1549
+ 5 0
+ 1 0
= 1551 1552
imp 1553 130
imp 1550 1554
imp 1555 130
imp 1556 130
+ 406 0
+ 391 0
= 1558 1559
+ 441 0
+ 424 0
= 1561 1562
imp 1563 130
imp 1560 1564
imp 1565 130
imp 1566 130
imp 1557 1567
imp 1547 1568
all 1569
all 1570
all 1571
all 1572
all 1573
all 1574
all 1575
all 1576
+ 391 73
= 1558 1578
imp 1579 1564
imp 1580 130
imp 1581 130
all 1582
imp 1583 130
imp 1584 130
all 1585
imp 1586 130
imp 1587 130
all 1588
imp 1589 130
imp 1590 130
all 1591
imp 1592 130
imp 1593 1557
all 1594
all 1595
all 1596
all 1597
+ 17 73
= 1548 1599
imp 1600 1554
imp 1601 130
imp 1602 130
+ 69 73
= 1604 1549
imp 1605 1554
imp 1606 130
imp 1607 130
+ 1 73
= 1551 1609
imp 1610 130
imp 1550 1611
imp 1612 130
imp 1613 130
+ 5 73
= 1615 1552
imp 1616 130
imp 1550 1617
imp 1618 130
imp 1619 130
imp 1600 1611
imp 1621 130
imp 1622 130
imp 1605 1617
imp 1624 130
imp 1623 1625
imp 1620 1626
imp 1614 1627
imp 1608 1628
imp 1603 1629
imp 1593 1630
all 1631
all 1632
all 1633
all 1634
imp 1635 130
imp 1598 1636
imp 1637 130
imp 1638 130
imp 1577 1639
imp 1640 130
imp 1641 130
imp 1537 1642
imp 1643 130
imp 1644 1577
imp 1644 1598
* 253 253
* 1647 253
= 273 1648
* 69 17
* 273 1650
* 283 283
* 1652 283
= 1651 1653
+ 73 1
= 1655 273
imp 1656 130
all 1657
imp 1658 130
= 1655 69
imp 1660 130
all 1661
imp 1662 130
= 1655 253
imp 1664 130
all 1665
imp 1666 130
* 452 283
= 5 1668
= 1 591
= 7 17
imp 1671 130
all 1672
imp 1673 130
imp 1670 1674
imp 1669 1675
imp 1667 1676
imp 1663 1677
imp 1659 1678
imp 1654 1679
imp 1649 1680
all 1681
all 1682
all 1683
all 1684
all 1685
all 1686
all 1687
* 273 273
* 69 69
+ 1689 1690
+ 1650 403
+ 1691 1692
* 17 17
* 5 5
+ 1694 1695
+ 1693 1696
+ 1697 0
+ 1444 420
* 69 5
+ 438 1700
+ 1699 1701
* 5 17
+ 1703 56
+ 1702 1704
+ 1705 1
= 1698 1706
= 1542 1548
= 1549 1551
imp 1709 130
imp 1708 1710
imp 1711 130
imp 1712 130
= 1655 5
imp 1714 130
all 1715
imp 1716 130
imp 1713 1717
imp 1707 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 1547 1557
imp 699 1725
all 1726
all 1727
all 1728
all 1729
all 1730
all 1731
all 1732
all 1733
v n40
+ 1735 0
+ 477 0
= 1736 1737
+ 458 0
+ 497 0
= 1739 1740
imp 1741 130
imp 1738 1742
imp 1743 130
imp 1744 130
+ 187 0
= 1746 1475
= 1476 1478
imp 1748 130
imp 1747 1749
imp 1750 130
imp 1751 130
+ 595 0
+ 739 0
= 1753 1754
+ 737 0
+ 742 0
= 1756 1757
imp 1758 130
imp 1755 1759
imp 1760 130
imp 1761 130
+ 744 0
+ 97 0
= 1763 1764
+ 79 0
+ 122 0
= 1766 1767
imp 1768 130
imp 1765 1769
imp 1770 130
imp 1771 130
* 0 487
+ 1773 460
* 75 461
+ 1775 465
+ 1774 1776
+ 1777 477
* 75 464
+ 479 1779
+ 1774 1780
+ 1781 1735
= 1778 1782
+ 479 465
* 75 459
+ 1773 1785
+ 1784 1786
+ 1787 1776
+ 1788 497
* 75 487
+ 1790 460
+ 1784 1791
+ 1792 1780
+ 1793 458
= 1789 1794
imp 1795 130
imp 1783 1796
imp 1797 130
* 1735 1735
* 477 477
+ 1799 1800
* 497 458
* 458 497
+ 1802 1803
+ 1801 1804
+ 1805 17
* 477 1735
* 1735 477
+ 1807 1808
* 458 458
* 497 497
+ 1810 1811
+ 1809 1812
+ 1813 69
= 1806 1814
* 1735 458
* 477 497
+ 1816 1817
* 458 1735
* 497 477
+ 1819 1820
+ 1818 1821
+ 1822 1804
+ 1823 1
* 477 458
* 1735 497
+ 1825 1826
* 497 1735
* 458 477
+ 1828 1829
+ 1827 1830
+ 1831 1812
+ 1832 5
= 1824 1833
imp 1834 130
imp 1815 1835
imp 1836 130
* 69 1735
* 17 477
+ 1838 1839
* 1 458
* 5 497
+ 1841 1842
+ 1840 1843
+ 1844 80
* 17 1735
* 69 477
+ 1846 1847
* 5 458
* 1 497
+ 1849 1850
+ 1848 1851
+ 1852 110
= 1845 1853
* 69 458
* 17 497
+ 1855 1856
* 5 1735
* 1 477
+ 1858 1859
+ 1857 1860
+ 1861 1843
+ 1862 85
* 17 458
* 69 497
+ 1864 1865
* 1 1735
* 5 477
+ 1867 1868
+ 1866 1869
+ 1870 1851
+ 1871 82
= 1863 1872
imp 1873 130
imp 1854 1874
imp 1875 130
imp 1876 130
imp 1837 1877
imp 1878 130
imp 1879 130
all 1880
imp 1881 130
imp 1882 130
all 1883
imp 1884 130
imp 1885 130
all 1886
imp 1887 130
imp 1888 130
all 1889
imp 1890 130
* 97 17
+ 776 1892
* 122 5
* 79 1
+ 1894 1895
+ 1893 1896
+ 1897 0
* 97 69
+ 1899 794
* 79 5
* 122 1
+ 1901 1902
+ 1900 1903
+ 1904 73
= 1898 1905
* 97 1
+ 759 1907
* 79 69
* 122 17
+ 1909 1910
+ 1908 1911
+ 1912 1896
+ 1913 0
* 97 5
+ 1915 745
* 122 69
* 79 17
+ 1917 1918
+ 1916 1919
+ 1920 1903
+ 1921 0
= 1914 1922
imp 1923 130
imp 1906 1924
imp 1925 130
imp 1926 130
all 1927
imp 1928 130
imp 1929 130
all 1930
imp 1931 130
imp 1932 130
all 1933
imp 1934 130
imp 1935 130
all 1936
imp 1937 130
* 595 744
* 739 97
+ 1939 1940
* 742 79
* 737 122
+ 1942 1943
+ 1941 1944
* 466 1945
* 739 744
* 595 97
+ 1947 1948
* 737 79
* 742 122
+ 1950 1951
+ 1949 1952
* 587 1953
+ 1946 1954
* 595 79
* 739 122
+ 1956 1957
* 737 744
* 742 97
+ 1959 1960
+ 1958 1961
+ 1962 1944
* 601 1963
* 739 79
* 595 122
+ 1965 1966
* 742 744
* 737 97
+ 1968 1969
+ 1967 1970
+ 1971 1952
* 581 1972
+ 1964 1973
+ 1955 1974
* 80 87
* 110 184
+ 1976 1977
* 82 182
* 85 189
+ 1979 1980
+ 1978 1981
+ 1975 1982
* 587 1945
* 466 1953
+ 1984 1985
* 581 1963
* 601 1972
+ 1987 1988
+ 1986 1989
* 110 87
* 80 184
+ 1991 1992
* 85 182
* 82 189
+ 1994 1995
+ 1993 1996
+ 1990 1997
= 1983 1998
* 466 1963
* 587 1972
+ 2000 2001
* 581 1945
* 601 1953
+ 2003 2004
+ 2002 2005
+ 2006 1974
* 80 182
* 110 189
+ 2008 2009
* 85 87
* 82 184
+ 2011 2012
+ 2010 2013
+ 2014 1981
+ 2007 2015
* 587 1963
* 466 1972
+ 2017 2018
* 601 1945
* 581 1953
+ 2020 2021
+ 2019 2022
+ 2023 1989
* 110 182
* 80 189
+ 2025 2026
* 82 87
* 85 184
+ 2028 2029
+ 2027 2030
+ 2031 1996
+ 2024 2032
= 2016 2033
imp 2034 130
imp 1999 2035
imp 2036 130
* 87 87
+ 2038 207
+ 237 233
+ 2039 2040
+ 2041 17
* 184 87
* 87 184
+ 2043 2044
+ 208 218
+ 2045 2046
+ 2047 69
= 2042 2048
* 87 182
+ 2050 224
* 182 87
+ 2052 227
+ 2051 2053
+ 2054 2040
+ 2055 1
* 87 189
+ 216 2057
* 189 87
+ 2059 215
+ 2058 2060
+ 2061 2046
+ 2062 5
= 2056 2063
imp 2064 130
imp 2049 2065
imp 2066 130
+ 1117 255
+ 269 258
+ 2068 2069
+ 2070 533
+ 1099 246
+ 279 249
+ 2072 2073
+ 2074 187
= 2071 2075
+ 256 275
+ 1068 278
+ 2077 2078
+ 2079 2069
+ 2080 538
+ 247 265
+ 1084 268
+ 2082 2083
+ 2084 2073
+ 2085 535
= 2081 2086
imp 2087 130
imp 2076 2088
imp 2089 130
imp 2090 130
imp 2067 2091
imp 2092 130
imp 2093 130
all 2094
imp 2095 130
imp 2096 130
all 2097
imp 2098 130
imp 2099 130
all 2100
imp 2101 130
imp 2102 130
all 2103
imp 2104 130
+ 961 386
+ 388 435
+ 2106 2107
+ 2108 0
+ 400 953
+ 417 404
+ 2110 2111
+ 2112 73
= 2109 2113
+ 935 418
+ 385 421
+ 2115 2116
+ 2117 2107
+ 2118 0
+ 434 944
+ 437 401
+ 2120 2121
+ 2122 2111
+ 2123 0
= 2119 2124
imp 2125 130
imp 2114 2126
imp 2127 130
imp 2128 130
all 2129
imp 2130 130
imp 2131 130
all 2132
imp 2133 130
imp 2134 130
all 2135
imp 2136 130
imp 2137 130
all 2138
imp 2139 130
+ 1497 400
+ 421 417
+ 2141 2142
+ 2143 587
* 262 273
+ 2145 961
+ 401 388
+ 2146 2147
+ 2148 466
= 2144 2149
+ 953 434
* 253 273
+ 2152 437
+ 2151 2153
+ 2154 2142
+ 2155 601
+ 386 935
* 283 273
+ 2158 385
+ 2157 2159
+ 2160 2147
+ 2161 581
= 2156 2162
imp 2163 130
imp 2150 2164
imp 2165 130
imp 2166 130
imp 2140 2167
imp 2168 130
imp 2169 130
imp 2105 2170
imp 2171 130
+ 1801 1827
+ 2173 1812
+ 2174 0
+ 1809 1818
+ 2176 1804
+ 2177 1
= 2175 2178
= 420 0
= 56 0
imp 2181 130
imp 2180 2182
imp 2183 130
+ 112 319
+ 2185 69
+ 124 306
+ 2187 273
= 2186 2188
+ 319 124
+ 2190 319
+ 2191 5
+ 306 112
+ 2193 306
+ 2194 17
= 2192 2195
imp 2196 130
imp 2189 2197
imp 2198 130
= 7 253
imp 2200 130
all 2201
imp 2202 130
imp 1713 130
imp 2203 2204
imp 2205 130
imp 2206 130
imp 1707 2207
imp 2208 130
imp 2209 130
imp 2199 2210
imp 2211 130
imp 2212 130
imp 2184 2213
imp 2214 130
imp 2215 130
all 2216
imp 2217 130
imp 2218 130
all 2219
imp 2220 130
imp 2221 130
all 2222
imp 2223 130
imp 2224 130
all 2225
imp 2226 130
imp 2227 130
all 2228
imp 2229 130
imp 2179 2230
imp 2172 2231
imp 2037 2232
imp 1938 2233
imp 1891 2234
imp 1798 2235
imp 1772 2236
imp 1762 2237
imp 1752 2238
imp 1745 2239
all 2240
all 2241
all 2242
all 2243
all 2244
all 2245
all 2246
all 2247
all 2248
all 2249
all 2250
all 2251
all 2252
all 2253
all 2254
all 2255
all 2256
all 2257
all 2258
all 2259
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
all 2274
all 2275
all 2276
all 2277
all 2278
all 2279
all 2280
imp 2281 130
imp 1734 2282
imp 2283 130
imp 2284 130
imp 1724 2285
imp 2286 130
imp 2287 130
imp 1688 2288
imp 2289 130
imp 2290 1734
imp 1557 1547
imp 1003 2292
all 2293
all 2294
all 2295
all 2296
all 2297
all 2298
all 2299
all 2300
+ 1491 82
+ 1499 80
= 2302 2303
+ 1509 87
+ 1518 85
= 2305 2306
imp 2307 130
imp 2304 2308
imp 2309 130
+ 938 182
+ 946 184
= 2311 2312
+ 956 187
+ 965 189
= 2314 2315
imp 2316 130
imp 2313 2317
imp 2318 130
* 262 739
* 253 737
+ 2320 2321
* 273 742
* 283 744
+ 2323 2324
+ 2322 2325
* 69 97
* 17 79
+ 2327 2328
* 1 122
* 5 110
+ 2330 2331
+ 2329 2332
+ 2326 2333
+ 2334 82
* 253 739
* 262 737
+ 2336 2337
* 283 742
* 273 744
+ 2339 2340
+ 2338 2341
* 17 97
* 69 79
+ 2343 2344
* 5 122
* 1 110
+ 2346 2347
+ 2345 2348
+ 2342 2349
+ 2350 80
= 2335 2351
* 262 742
* 253 744
+ 2353 2354
* 283 739
* 273 737
+ 2356 2357
+ 2355 2358
+ 2359 2325
* 69 122
* 17 110
+ 2361 2362
* 5 97
* 1 79
+ 2364 2365
+ 2363 2366
+ 2367 2332
+ 2360 2368
+ 2369 87
* 253 742
* 262 744
+ 2371 2372
* 273 739
* 283 737
+ 2374 2375
+ 2373 2376
+ 2377 2341
* 17 122
* 69 110
+ 2379 2380
* 1 97
* 5 79
+ 2382 2383
+ 2381 2384
+ 2385 2348
+ 2378 2386
+ 2387 85
= 2370 2388
imp 2389 130
imp 2352 2390
imp 2391 130
imp 2392 130
all 2393
imp 2394 130
imp 2395 130
all 2396
imp 2397 130
imp 2398 130
all 2399
imp 2400 130
imp 2401 130
all 2402
imp 2403 130
imp 2404 130
all 2405
imp 2406 130
imp 2407 130
all 2408
imp 2409 130
imp 2410 130
all 2411
imp 2412 130
imp 2413 130
all 2414
imp 2415 130
imp 2416 1262
imp 2319 2417
imp 2310 2418
imp 1484 2419
all 2420
all 2421
all 2422
all 2423
all 2424
all 2425
all 2426
all 2427
all 2428
all 2429
all 2430
all 2431
all 2432
all 2433
all 2434
all 2435
all 2436
all 2437
all 2438
all 2439
+ 406 535
+ 391 533
= 2441 2442
+ 441 540
+ 424 538
= 2444 2445
imp 2446 130
imp 2443 2447
imp 2448 130
imp 2449 130
all 2450
imp 2451 130
imp 2452 130
all 2453
imp 2454 130
imp 2455 130
all 2456
imp 2457 130
imp 2458 130
all 2459
imp 2460 130
imp 1593 992
imp 2462 130
imp 2463 130
all 2464
imp 2465 130
imp 2466 130
all 2467
imp 2468 130
imp 2469 130
all 2470
imp 2471 130
imp 2472 130
all 2473
imp 2474 130
imp 2461 2475
imp 1003 2476
imp 1547 2477
all 2478
all 2479
all 2480
all 2481
all 2482
all 2483
all 2484
all 2485
+ 1063 652
+ 2487 0
+ 1079 660
+ 2489 73
= 2488 2490
+ 1097 670
+ 2492 0
+ 1115 679
+ 2494 0
= 2493 2495
imp 2496 130
imp 2491 2497
imp 2498 130
imp 2499 130
all 2500
imp 2501 130
imp 2502 130
all 2503
imp 2504 130
imp 2505 130
all 2506
imp 2507 130
imp 2508 130
all 2509
imp 2510 130
imp 2511 130
all 2512
imp 2513 130
imp 2514 130
all 2515
imp 2516 130
imp 2517 130
all 2518
imp 2519 130
imp 2520 130
all 2521
imp 2522 130
+ 1202 1070
+ 2524 0
+ 1211 1086
+ 2526 73
= 2525 2527
+ 1222 1105
+ 2529 0
+ 1232 1123
+ 2531 0
= 2530 2532
imp 2533 130
imp 2528 2534
imp 2535 130
imp 2536 130
all 2537
imp 2538 130
imp 2539 130
all 2540
imp 2541 130
imp 2542 130
all 2543
imp 2544 130
imp 2545 130
all 2546
imp 2547 130
imp 2548 130
all 2549
imp 2550 130
imp 2551 130
all 2552
imp 2553 130
imp 2554 130
all 2555
imp 2556 130
imp 2557 130
all 2558
imp 2559 130
+ 706 391
+ 714 406
= 2561 2562
+ 724 424
+ 733 441
= 2564 2565
imp 2566 130
imp 2563 2567
imp 2568 130
+ 938 82
+ 946 80
= 2570 2571
+ 956 87
+ 965 85
= 2573 2574
imp 2575 130
imp 2572 2576
imp 2577 130
imp 2578 130
imp 1593 2579
imp 2580 130
imp 2581 130
all 2582
imp 2583 130
imp 2584 130
all 2585
imp 2586 130
imp 2587 130
all 2588
imp 2589 130
imp 2590 130
all 2591
imp 2592 130
imp 2569 2593
imp 2560 2594
imp 2523 2595
imp 1547 2596
all 2597
all 2598
all 2599
all 2600
all 2601
all 2602
all 2603
all 2604
all 2605
all 2606
all 2607
all 2608
all 2609
all 2610
all 2611
all 2612
imp 2613 130
imp 2486 2614
imp 2615 130
imp 2616 130
imp 2440 2617
imp 2618 130
imp 2619 130
imp 2301 2620
imp 2621 130
imp 2622 2301
+ 5 17
+ 1 69
= 2624 2625
imp 1376 2626
all 2627
all 2628
all 2629
all 2630
+ 69 253
+ 17 262
= 2632 2633
+ 5 273
+ 1 283
= 2635 2636
imp 2637 130
imp 2634 2638
imp 2639 130
imp 1402 2640
all 2641
all 2642
all 2643
all 2644
all 2645
all 2646
all 2647
all 2648
+ 262 273
+ 253 283
= 2650 2651
+ 262 69
+ 273 1
+ 2653 2654
+ 253 17
+ 283 5
+ 2656 2657
= 2655 2658
imp 1376 2659
imp 2652 2660
all 2661
all 2662
all 2663
all 2664
all 2665
all 2666
all 2667
all 2668
* 69 1
+ 56 2670
+ 390 2671
+ 1700 57
+ 405 2673
= 2672 2674
imp 1374 2675
all 2676
all 2677
all 2678
all 2679
all 2680
all 2681
= 406 391
imp 1376 2683
imp 2652 2684
all 2685
all 2686
all 2687
all 2688
all 2689
all 2690
all 2691
all 2692
= 18 1375
imp 1376 2694
all 2695
all 2696
all 2697
all 2698
+ 184 535
+ 182 533
= 2700 2701
+ 189 540
+ 187 538
= 2703 2704
imp 2705 130
imp 2702 2706
imp 2707 130
* 184 262
* 182 253
+ 2709 2710
* 187 283
* 189 273
+ 2712 2713
+ 2711 2714
+ 2715 946
* 182 262
* 184 253
+ 2717 2718
* 189 283
* 187 273
+ 2720 2721
+ 2719 2722
+ 2723 938
= 2716 2724
* 184 283
* 182 273
+ 2726 2727
* 189 262
* 187 253
+ 2729 2730
+ 2728 2731
+ 2732 2714
+ 2733 965
* 182 283
* 184 273
+ 2735 2736
* 187 262
* 189 253
+ 2738 2739
+ 2737 2740
+ 2741 2722
+ 2742 956
= 2734 2743
imp 2744 130
imp 2725 2745
imp 2746 130
imp 1402 2747
imp 2708 2748
all 2749
all 2750
all 2751
all 2752
all 2753
all 2754
all 2755
all 2756
all 2757
all 2758
all 2759
all 2760
all 2761
all 2762
all 2763
all 2764
+ 69 17
+ 17 69
= 2766 2767
imp 14 130
imp 2768 2769
imp 2770 130
all 2771
all 2772
all 2773
all 2774
* 69 0
* 17 0
+ 2776 2777
* 1 0
* 5 0
+ 2779 2780
+ 2778 2781
+ 2782 0
+ 2777 2776
+ 2780 2779
+ 2784 2785
+ 2786 0
= 2783 2787
+ 2778 2785
+ 2789 2781
+ 2790 0
+ 2784 2781
+ 2792 2785
+ 2793 0
= 2791 2794
imp 2795 130
imp 2788 2796
imp 2797 130
all 2798
all 2799
all 2800
all 2801
* 184 69
* 182 17
+ 2803 2804
* 187 5
* 189 1
+ 2806 2807
+ 2805 2808
+ 2809 535
* 182 69
* 184 17
+ 2811 2812
* 189 5
* 187 1
+ 2814 2815
+ 2813 2816
+ 2817 533
= 2810 2818
* 184 5
* 182 1
+ 2820 2821
* 189 69
* 187 17
+ 2823 2824
+ 2822 2825
+ 2826 2808
+ 2827 540
* 182 5
* 184 1
+ 2829 2830
* 187 69
* 189 17
+ 2832 2833
+ 2831 2834
+ 2835 2816
+ 2836 538
= 2828 2837
imp 2838 130
imp 2819 2839
imp 2840 130
imp 2841 130
all 2842
imp 2843 130
imp 2844 130
all 2845
imp 2846 130
imp 2847 130
all 2848
imp 2849 130
imp 2850 130
all 2851
imp 2852 130
+ 2809 253
+ 2817 262
= 2854 2855
+ 2827 273
+ 2836 283
= 2857 2858
imp 2859 130
imp 2856 2860
imp 2861 130
imp 2862 130
all 2863
imp 2864 130
imp 2865 130
all 2866
imp 2867 130
imp 2868 130
all 2869
imp 2870 130
imp 2871 130
all 2872
imp 2873 130
imp 1402 2874
imp 2853 2875
all 2876
all 2877
all 2878
all 2879
all 2880
all 2881
all 2882
all 2883
all 2884
all 2885
all 2886
all 2887
all 1567
imp 2889 130
imp 2890 130
all 2891
imp 2892 130
imp 2893 130
all 2894
imp 2895 130
imp 2896 130
all 2897
imp 2898 130
all 2899
all 2900
all 2901
all 2902
imp 1025 1557
all 2904
all 2905
all 2906
all 2907
+ 78 82
+ 96 80
= 2909 2910
+ 109 87
+ 121 85
= 2912 2913
imp 2914 130
imp 2911 2915
imp 2916 130
imp 2917 130
all 2918
imp 2919 130
imp 2920 130
all 2921
imp 2922 130
imp 2923 130
all 2924
imp 2925 130
imp 2926 130
all 2927
imp 2928 130
* 97 97
* 79 79
+ 2930 2931
* 110 122
* 122 110
+ 2933 2934
+ 2932 2935
+ 2936 17
* 79 97
* 97 79
+ 2938 2939
* 122 122
* 110 110
+ 2941 2942
+ 2940 2943
+ 2944 69
= 2937 2945
* 97 122
* 79 110
+ 2947 2948
* 122 97
* 110 79
+ 2950 2951
+ 2949 2952
+ 2953 2935
+ 2954 1
* 79 122
* 97 110
+ 2956 2957
* 110 97
* 122 79
+ 2959 2960
+ 2958 2961
+ 2962 2943
+ 2963 5
= 2955 2964
imp 2965 130
imp 2946 2966
imp 2967 130
+ 2333 535
+ 2349 533
= 2969 2970
+ 2368 540
+ 2386 538
= 2972 2973
imp 2974 130
imp 2971 2975
imp 2976 130
imp 2977 130
imp 2968 2978
imp 2979 130
imp 2980 130
all 2981
imp 2982 130
imp 2983 130
all 2984
imp 2985 130
imp 2986 130
all 2987
imp 2988 130
imp 2989 130
all 2990
imp 2991 130
* 262 587
* 253 581
+ 2993 2994
* 273 601
* 283 595
+ 2996 2997
+ 2995 2998
* 69 739
* 17 737
+ 3000 3001
* 1 742
* 5 744
+ 3003 3004
+ 3002 3005
+ 2999 3006
+ 3007 0
* 253 587
* 262 581
+ 3009 3010
* 283 601
* 273 595
+ 3012 3013
+ 3011 3014
* 17 739
* 69 737
+ 3016 3017
* 5 742
* 1 744
+ 3019 3020
+ 3018 3021
+ 3015 3022
+ 3023 73
= 3008 3024
* 262 601
* 253 595
+ 3026 3027
* 283 587
* 273 581
+ 3029 3030
+ 3028 3031
+ 3032 2998
* 69 742
* 17 744
+ 3034 3035
* 5 739
* 1 737
+ 3037 3038
+ 3036 3039
+ 3040 3005
+ 3033 3041
+ 3042 0
* 253 601
* 262 595
+ 3044 3045
* 273 587
* 283 581
+ 3047 3048
+ 3046 3049
+ 3050 3014
* 17 742
* 69 744
+ 3052 3053
* 1 739
* 5 737
+ 3055 3056
+ 3054 3057
+ 3058 3021
+ 3051 3059
+ 3060 0
= 3043 3061
imp 3062 130
imp 3025 3063
imp 3064 130
imp 3065 130
all 3066
imp 3067 130
imp 3068 130
all 3069
imp 3070 130
imp 3071 130
all 3072
imp 3073 130
imp 3074 130
all 3075
imp 3076 130
imp 3077 130
all 3078
imp 3079 130
imp 3080 130
all 3081
imp 3082 130
imp 3083 130
all 3084
imp 3085 130
imp 3086 130
all 3087
imp 3088 130
+ 150 79
+ 156 97
= 3090 3091
+ 160 110
+ 163 122
= 3093 3094
imp 3095 130
imp 3092 3096
imp 3097 130
imp 3098 130
all 3099
imp 3100 130
imp 3101 130
all 3102
imp 3103 130
imp 3104 130
all 3105
imp 3106 130
imp 3107 130
all 3108
imp 3109 130
imp 3110 130
* 0 97
* 73 79
+ 3112 3113
* 0 122
* 0 110
+ 3115 3116
+ 3114 3117
+ 737 3118
+ 78 3119
* 73 97
* 0 79
+ 3121 3122
+ 3123 3117
+ 739 3124
+ 96 3125
= 3120 3126
* 73 110
+ 3115 3128
+ 3112 3122
+ 3129 3130
+ 3131 3117
+ 744 3132
+ 109 3133
* 73 122
+ 3135 3116
+ 3136 3130
+ 3137 3117
+ 742 3138
+ 121 3139
= 3134 3140
imp 3141 130
imp 3127 3142
imp 3143 130
imp 3144 130
all 3145
imp 3146 130
imp 3147 130
all 3148
imp 3149 130
imp 3150 130
all 3151
imp 3152 130
imp 3153 130
all 3154
imp 3155 130
+ 113 112
+ 97 3157
+ 84 124
+ 97 3159
* 3158 3160
+ 113 124
+ 79 3162
+ 100 112
+ 79 3164
* 3163 3165
+ 3161 3166
+ 89 84
+ 3168 124
+ 110 3169
+ 112 84
+ 3171 124
+ 122 3172
* 3170 3173
+ 89 100
+ 3175 112
+ 122 3176
+ 124 100
+ 3178 112
+ 110 3179
* 3177 3180
+ 3174 3181
+ 3167 3182
* 102 3183
* 3163 3160
* 3158 3165
+ 3185 3186
* 3177 3173
* 3170 3180
+ 3188 3189
+ 3187 3190
* 91 3191
+ 3184 3192
* 3158 3173
* 3163 3180
+ 3194 3195
* 3177 3160
* 3170 3165
+ 3197 3198
+ 3196 3199
+ 3200 3182
* 116 3201
* 3163 3173
* 3158 3180
+ 3203 3204
* 3170 3160
* 3177 3165
+ 3206 3207
+ 3205 3208
+ 3209 3190
* 127 3210
+ 3202 3211
+ 3193 3212
+ 3213 946
* 91 3183
* 102 3191
+ 3215 3216
* 127 3201
* 116 3210
+ 3218 3219
+ 3217 3220
+ 3221 938
= 3214 3222
* 102 3201
* 91 3210
+ 3224 3225
* 127 3183
* 116 3191
+ 3227 3228
+ 3226 3229
+ 3230 3212
+ 3231 965
* 91 3201
* 102 3210
+ 3233 3234
* 116 3183
* 127 3191
+ 3236 3237
+ 3235 3238
+ 3239 3220
+ 3240 956
= 3232 3241
imp 3242 130
imp 3223 3243
imp 3244 130
imp 3245 130
imp 3156 3246
imp 3247 130
imp 3248 130
imp 3111 3249
imp 3250 130
imp 3251 130
imp 3089 3252
imp 3253 130
imp 3254 130
imp 2992 3255
imp 3256 130
imp 3257 130
imp 2929 3258
imp 3259 130
v n42
* 0 477
* 73 458
+ 3262 3263
* 0 497
+ 3265 1773
+ 3264 3266
+ 3261 3267
+ 457 3268
v n43
* 73 477
* 0 458
+ 3271 3272
+ 3273 3266
+ 3270 3274
+ 476 3275
= 3269 3276
* 73 487
+ 3265 3278
+ 3262 3272
+ 3279 3280
+ 3281 3266
+ 1735 3282
+ 486 3283
v n41
* 73 497
+ 3286 1773
+ 3287 3280
+ 3288 3266
+ 3285 3289
+ 496 3290
= 3284 3291
imp 3292 130
imp 3277 3293
imp 3294 130
+ 3280 3287
+ 3261 3296
+ 508 3297
+ 3280 3279
+ 3270 3299
+ 512 3300
= 3298 3301
+ 3266 3264
+ 3303 3287
+ 1735 3304
+ 518 3305
+ 3266 3273
+ 3307 3279
+ 3285 3308
+ 524 3309
= 3306 3310
imp 3311 130
imp 3302 3312
imp 3313 130
+ 3273 3279
+ 3261 3315
+ 543 3316
+ 3264 3287
+ 3270 3318
+ 553 3319
= 3317 3320
+ 3287 3273
+ 3322 3279
+ 1735 3323
+ 559 3324
+ 3279 3264
+ 3326 3287
+ 3285 3327
+ 565 3328
= 3325 3329
imp 3330 130
imp 3321 3331
imp 3332 130
+ 580 461
+ 586 459
= 3334 3335
+ 594 466
+ 600 464
= 3337 3338
imp 3339 130
imp 3336 3340
imp 3341 130
* 581 69
* 587 17
+ 3343 3344
* 601 5
* 595 1
+ 3346 3347
+ 3345 3348
+ 736 3349
* 587 69
* 581 17
+ 3351 3352
* 595 5
* 601 1
+ 3354 3355
+ 3353 3356
+ 755 3357
= 3350 3358
* 581 5
* 587 1
+ 3360 3361
* 595 69
* 601 17
+ 3363 3364
+ 3362 3365
+ 3366 3348
+ 772 3367
* 587 5
* 581 1
+ 3369 3370
* 601 69
* 595 17
+ 3372 3373
+ 3371 3374
+ 3375 3356
+ 789 3376
= 3368 3377
imp 3378 130
imp 3359 3379
imp 3380 130
imp 3381 828
imp 3382 130
imp 3383 130
imp 699 3384
imp 3385 130
imp 3386 130
imp 3342 3387
imp 3388 130
imp 3389 130
imp 3333 3390
imp 3391 130
imp 3392 130
imp 3314 3393
imp 3394 130
imp 3395 130
imp 3295 3396
imp 3397 130
imp 3398 130
all 3399
imp 3400 130
imp 3401 130
all 3402
imp 3403 130
imp 3404 130
all 3405
imp 3406 130
imp 3407 130
all 3408
imp 3409 130
imp 3410 130
all 3411
imp 3412 130
imp 3413 130
all 3414
imp 3415 130
imp 3416 130
all 3417
imp 3418 130
imp 3419 130
all 3420
imp 3421 130
imp 3422 130
all 3423
imp 3424 130
imp 3425 130
all 3426
imp 3427 130
imp 3428 130
all 3429
imp 3430 130
imp 3431 130
all 3432
imp 3433 130
imp 3434 130
all 3435
imp 3436 130
imp 3437 130
all 3438
imp 3439 130
imp 3440 130
all 3441
imp 3442 130
imp 3443 130
all 3444
imp 3445 130
imp 3446 130
all 3447
imp 3448 130
imp 3449 130
all 3450
imp 3451 130
imp 3452 130
all 3453
imp 3454 130
imp 3455 130
all 3456
* 80 80
* 82 82
+ 3458 3459
* 87 85
+ 3461 2011
+ 3460 3462
+ 3463 17
* 82 80
* 80 82
+ 3465 3466
* 85 85
+ 3468 2038
+ 3467 3469
+ 3470 69
= 3464 3471
* 80 85
+ 3473 2028
* 85 80
* 87 82
+ 3475 3476
+ 3474 3477
+ 3478 3462
+ 3479 1
* 82 85
+ 3481 1976
* 87 80
* 85 82
+ 3483 3484
+ 3482 3485
+ 3486 3469
+ 3487 5
= 3480 3488
imp 3489 130
imp 3472 3490
imp 3491 130
+ 1070 253
+ 1086 262
= 3493 3494
+ 1105 273
+ 1123 283
= 3496 3497
imp 3498 130
imp 3495 3499
imp 3500 130
imp 3501 130
imp 3492 3502
imp 3503 130
imp 3504 130
all 3505
imp 3506 130
imp 3507 130
all 3508
imp 3509 130
imp 3510 130
all 3511
imp 3512 130
imp 3513 130
all 3514
imp 3515 130
* 0 744
+ 3517 3121
+ 3122 3115
+ 3518 3519
+ 739 3520
+ 78 3521
* 73 744
+ 3523 3112
+ 3524 3519
+ 595 3525
+ 96 3526
= 3522 3527
+ 3122 3135
+ 3517 3112
+ 3529 3530
+ 3531 3519
+ 742 3532
+ 109 3533
+ 3113 3115
+ 3535 3530
+ 3536 3519
+ 737 3537
+ 121 3538
= 3534 3539
imp 3540 130
imp 3528 3541
imp 3542 130
imp 3543 130
all 3544
imp 3545 130
imp 3546 130
all 3547
imp 3548 130
imp 3549 130
all 3550
imp 3551 130
imp 3552 130
all 3553
imp 3554 130
+ 150 97
+ 156 744
= 3556 3557
+ 160 122
+ 163 79
= 3559 3560
imp 3561 130
imp 3558 3562
imp 3563 130
imp 3564 130
all 3565
imp 3566 130
imp 3567 130
all 3568
imp 3569 130
imp 3570 130
all 3571
imp 3572 130
imp 3573 130
all 3574
imp 3575 130
imp 3576 130
+ 78 80
+ 96 110
= 3578 3579
+ 109 85
+ 121 82
= 3581 3582
imp 3583 130
imp 3580 3584
imp 3585 130
imp 3586 130
all 3587
imp 3588 130
imp 3589 130
all 3590
imp 3591 130
imp 3592 130
all 3593
imp 3594 130
imp 3595 130
all 3596
imp 3597 130
+ 2942 3458
+ 3484 3481
+ 3599 3600
+ 3601 17
* 80 110
* 110 80
+ 3603 3604
+ 3459 3468
+ 3605 3606
+ 3607 69
= 3602 3608
* 110 82
+ 3610 3473
* 82 110
+ 3612 3475
+ 3611 3613
+ 3614 3600
+ 3615 1
* 110 85
+ 3466 3617
* 85 110
+ 3619 3465
+ 3618 3620
+ 3621 3606
+ 3622 5
= 3616 3623
imp 3624 130
imp 3609 3625
imp 3626 130
+ 2380 1080
+ 1102 1083
+ 3628 3629
+ 3630 262
+ 2362 1064
+ 1120 1067
+ 3632 3633
+ 3634 540
= 3631 3635
+ 1081 1116
+ 2331 1119
+ 3637 3638
+ 3639 3629
+ 3640 273
+ 1065 1098
+ 2347 1101
+ 3642 3643
+ 3644 3633
+ 3645 253
= 3641 3646
imp 3647 130
imp 3636 3648
imp 3649 130
imp 3650 130
imp 3627 3651
imp 3652 130
imp 3653 130
all 3654
imp 3655 130
imp 3656 130
all 3657
imp 3658 130
imp 3659 130
all 3660
imp 3661 130
imp 3662 130
all 3663
imp 3664 130
+ 3128 81
+ 99 86
+ 3666 3667
+ 744 3668
+ 3116 81
+ 99 123
+ 3670 3671
+ 744 3672
+ 3116 98
+ 83 86
+ 3674 3675
+ 744 3676
* 3673 3677
+ 3670 3675
+ 97 3679
+ 3666 3671
+ 97 3681
* 3680 3682
+ 3678 3683
+ 3667 3674
+ 3685 3675
+ 122 3686
+ 3671 3674
+ 3688 3675
+ 79 3689
* 3687 3690
+ 3667 3666
+ 3692 3671
+ 79 3693
+ 3675 3666
+ 3695 3671
+ 122 3696
* 3694 3697
+ 3691 3698
+ 3684 3699
* 3669 3700
+ 3674 3667
+ 97 3702
* 3680 3677
* 3673 3682
+ 3704 3705
* 3694 3690
* 3687 3697
+ 3707 3708
+ 3706 3709
* 3703 3710
+ 3701 3711
+ 3671 3670
+ 3713 3667
+ 122 3714
* 3673 3690
* 3680 3697
+ 3716 3717
* 3694 3677
* 3687 3682
+ 3719 3720
+ 3718 3721
+ 3722 3699
* 3715 3723
+ 3675 3670
+ 3725 3667
+ 79 3726
* 3680 3690
* 3673 3697
+ 3728 3729
* 3687 3677
* 3694 3682
+ 3731 3732
+ 3730 3733
+ 3734 3709
* 3727 3735
+ 3724 3736
+ 3712 3737
+ 1512 2832
+ 933 936
+ 3739 3740
+ 3738 3741
* 3703 3700
* 3669 3710
+ 3743 3744
* 3727 3723
* 3715 3735
+ 3746 3747
+ 3745 3748
+ 2721 932
+ 962 950
+ 3750 3751
+ 3749 3752
= 3742 3753
* 3669 3723
* 3703 3735
+ 3755 3756
* 3727 3700
* 3715 3710
+ 3758 3759
+ 3757 3760
+ 3761 3737
+ 941 2815
+ 1489 940
+ 3763 3764
+ 3765 3740
+ 3762 3766
* 3703 3723
* 3669 3735
+ 3768 3769
* 3715 3700
* 3727 3710
+ 3771 3772
+ 3770 3773
+ 3774 3748
+ 2824 959
+ 1503 952
+ 3776 3777
+ 3778 3751
+ 3775 3779
= 3767 3780
imp 3781 130
imp 3754 3782
imp 3783 130
* 0 1735
+ 3785 3271
+ 3272 3265
+ 3786 3787
+ 3270 3788
+ 457 3789
v n44
* 73 1735
+ 3792 3262
+ 3793 3787
+ 3791 3794
+ 476 3795
= 3790 3796
+ 3272 3286
+ 3785 3262
+ 3798 3799
+ 3800 3787
+ 3285 3801
+ 486 3802
+ 3263 3265
+ 3804 3799
+ 3805 3787
+ 3261 3806
+ 496 3807
= 3803 3808
imp 3809 130
imp 3797 3810
imp 3811 130
+ 3799 3804
+ 3270 3813
+ 508 3814
+ 3799 3798
+ 3791 3816
+ 512 3817
= 3815 3818
+ 3787 3786
+ 3820 3804
+ 3285 3821
+ 518 3822
+ 3787 3793
+ 3824 3798
+ 3261 3825
+ 524 3826
= 3823 3827
imp 3828 130
imp 3819 3829
imp 3830 130
+ 3793 3798
+ 3270 3832
+ 543 3833
+ 3786 3804
+ 3791 3835
+ 553 3836
= 3834 3837
+ 3804 3793
+ 3839 3798
+ 3285 3840
+ 559 3841
+ 3798 3786
+ 3843 3804
+ 3261 3844
+ 565 3845
= 3842 3846
imp 3847 130
imp 3838 3848
imp 3849 130
+ 580 459
+ 586 487
= 3851 3852
+ 594 464
+ 600 461
= 3854 3855
imp 3856 130
imp 3853 3857
imp 3858 130
* 466 17
+ 3351 3860
+ 3360 3355
+ 3861 3862
+ 736 3863
* 466 69
+ 3865 3344
+ 3346 3370
+ 3866 3867
+ 755 3868
= 3864 3869
* 466 1
+ 3369 3871
+ 3372 3352
+ 3872 3873
+ 3874 3862
+ 772 3875
* 466 5
+ 3877 3361
+ 3343 3364
+ 3878 3879
+ 3880 3867
+ 789 3881
= 3876 3882
imp 3883 130
imp 3870 3884
imp 3885 130
imp 3886 828
imp 3887 130
imp 3888 130
imp 699 3889
imp 3890 130
imp 3891 130
imp 3859 3892
imp 3893 130
imp 3894 130
imp 3850 3895
imp 3896 130
imp 3897 130
imp 3831 3898
imp 3899 130
imp 3900 130
imp 3812 3901
imp 3902 130
imp 3903 130
all 3904
imp 3905 130
imp 3906 130
all 3907
imp 3908 130
imp 3909 130
all 3910
imp 3911 130
imp 3912 130
all 3913
imp 3914 130
imp 3915 130
all 3916
imp 3917 130
imp 3918 130
all 3919
imp 3920 130
imp 3921 130
all 3922
imp 3923 130
imp 3924 130
all 3925
imp 3926 130
imp 3927 130
all 3928
imp 3929 130
imp 3930 130
all 3931
imp 3932 130
imp 3933 130
all 3934
imp 3935 130
imp 3936 130
all 3937
imp 3938 130
imp 3939 130
all 3940
imp 3941 130
imp 3942 130
all 3943
imp 3944 130
imp 3945 130
all 3946
imp 3947 130
imp 3948 130
all 3949
imp 3950 130
imp 3951 130
all 3952
imp 3953 130
imp 3954 130
all 3955
imp 3956 130
imp 3957 130
all 3958
imp 3959 130
imp 3960 130
all 3961
imp 3962 130
imp 3784 3963
imp 3665 3964
imp 3598 3965
imp 3577 3966
imp 3555 3967
* 0 742
+ 3969 3523
+ 3970 3130
+ 595 3971
+ 78 3972
* 73 742
+ 3974 3517
+ 3975 3130
+ 601 3976
+ 96 3977
= 3973 3978
+ 3969 3517
+ 3114 3980
+ 3981 3130
+ 737 3982
+ 109 3983
+ 3123 3980
+ 3985 3130
+ 739 3986
+ 121 3987
= 3984 3988
imp 3989 130
imp 3979 3990
imp 3991 130
imp 3992 130
all 3993
imp 3994 130
imp 3995 130
all 3996
imp 3997 130
imp 3998 130
all 3999
imp 4000 130
imp 4001 130
all 4002
imp 4003 130
+ 150 744
+ 156 742
= 4005 4006
+ 160 79
+ 163 97
= 4008 4009
imp 4010 130
imp 4007 4011
imp 4012 130
imp 4013 130
all 4014
imp 4015 130
imp 4016 130
all 4017
imp 4018 130
imp 4019 130
all 4020
imp 4021 130
imp 4022 130
all 4023
imp 4024 130
imp 4025 130
+ 78 110
+ 96 122
= 4027 4028
+ 109 82
+ 121 80
= 4030 4031
imp 4032 130
imp 4029 4033
imp 4034 130
imp 4035 130
all 4036
imp 4037 130
imp 4038 130
all 4039
imp 4040 130
imp 4041 130
all 4042
imp 4043 130
imp 4044 130
all 4045
imp 4046 130
+ 2943 3467
+ 4048 17
+ 2935 3460
+ 4050 69
= 4049 4051
* 122 80
+ 4053 3610
* 80 122
+ 4055 3612
+ 4054 4056
+ 4057 3467
+ 4058 1
* 122 82
+ 3604 4060
* 82 122
+ 4062 3603
+ 4061 4063
+ 4064 3460
+ 4065 5
= 4059 4066
imp 4067 130
imp 4052 4068
imp 4069 130
+ 2363 1121
+ 4071 540
+ 2381 1103
+ 4073 538
= 4072 4074
+ 1066 2348
+ 4076 1121
+ 4077 273
+ 1082 2332
+ 4079 1103
+ 4080 283
= 4078 4081
imp 4082 130
imp 4075 4083
imp 4084 130
imp 4085 130
imp 4070 4086
imp 4087 130
imp 4088 130
all 4089
imp 4090 130
imp 4091 130
all 4092
imp 4093 130
imp 4094 130
all 4095
imp 4096 130
imp 4097 130
all 4098
imp 4099 130
+ 3136 113
+ 742 4101
+ 3117 84
+ 742 4103
+ 3129 100
+ 742 4105
* 4104 4106
+ 3117 100
+ 744 4108
+ 3136 84
+ 744 4110
* 4109 4111
+ 4107 4112
+ 113 3129
+ 4114 100
+ 79 4115
+ 84 3129
+ 4117 100
+ 97 4118
* 4116 4119
+ 113 3136
+ 4121 84
+ 97 4122
+ 100 3136
+ 4124 84
+ 79 4125
* 4123 4126
+ 4120 4127
+ 4113 4128
* 4102 4129
+ 3129 113
+ 744 4131
* 4109 4106
* 4104 4111
+ 4133 4134
* 4123 4119
* 4116 4126
+ 4136 4137
+ 4135 4138
* 4132 4139
+ 4130 4140
+ 84 3117
+ 4142 113
+ 79 4143
* 4104 4119
* 4109 4126
+ 4145 4146
* 4123 4106
* 4116 4111
+ 4148 4149
+ 4147 4150
+ 4151 4128
* 4144 4152
+ 100 3117
+ 4154 113
+ 97 4155
* 4109 4119
* 4104 4126
+ 4157 4158
* 4116 4106
* 4123 4111
+ 4160 4161
+ 4159 4162
+ 4163 4138
* 4156 4164
+ 4153 4165
+ 4141 4166
+ 2714 951
+ 4167 4168
* 4132 4129
* 4102 4139
+ 4170 4171
* 4156 4152
* 4144 4164
+ 4173 4174
+ 4172 4175
+ 2722 960
+ 4176 4177
= 4169 4178
* 4102 4152
* 4132 4164
+ 4180 4181
* 4156 4129
* 4144 4139
+ 4183 4184
+ 4182 4185
+ 4186 4166
+ 2808 1513
+ 4188 951
+ 4187 4189
* 4132 4152
* 4102 4164
+ 4191 4192
* 4144 4129
* 4156 4139
+ 4194 4195
+ 4193 4196
+ 4197 4175
+ 2816 1504
+ 4199 960
+ 4198 4200
= 4190 4201
imp 4202 130
imp 4179 4203
imp 4204 130
* 0 3285
+ 4206 3792
+ 4207 3280
+ 3791 4208
+ 457 4209
v n45
* 73 3285
+ 4212 3785
+ 4213 3280
+ 4211 4214
+ 476 4215
= 4210 4216
+ 4206 3785
+ 3264 4218
+ 4219 3280
+ 3261 4220
+ 486 4221
+ 3273 4218
+ 4223 3280
+ 3270 4224
+ 496 4225
= 4222 4226
imp 4227 130
imp 4217 4228
imp 4229 130
+ 4218 3273
+ 3791 4231
+ 508 4232
+ 4218 3264
+ 4211 4234
+ 512 4235
= 4233 4236
+ 3280 4207
+ 4238 3273
+ 3261 4239
+ 518 4240
+ 3280 4213
+ 4242 3264
+ 3270 4243
+ 524 4244
= 4241 4245
imp 4246 130
imp 4237 4247
imp 4248 130
+ 4213 3264
+ 3791 4250
+ 543 4251
+ 4207 3273
+ 4211 4253
+ 553 4254
= 4252 4255
+ 3273 4213
+ 4257 3264
+ 3261 4258
+ 559 4259
+ 3264 4207
+ 4261 3273
+ 3270 4262
+ 565 4263
= 4260 4264
imp 4265 130
imp 4256 4266
imp 4267 130
+ 580 487
+ 586 497
= 4269 4270
+ 594 461
+ 600 459
= 4272 4273
imp 4274 130
imp 4271 4275
imp 4276 130
* 464 17
+ 3865 4278
+ 4279 3371
+ 736 4280
* 464 69
+ 4282 3860
+ 4283 3362
+ 755 4284
= 4281 4285
* 464 1
+ 3877 4287
+ 4288 3345
+ 4289 3371
+ 772 4290
* 464 5
+ 4292 3871
+ 4293 3353
+ 4294 3362
+ 789 4295
= 4291 4296
imp 4297 130
imp 4286 4298
imp 4299 130
imp 4300 828
imp 4301 130
imp 4302 130
imp 699 4303
imp 4304 130
imp 4305 130
imp 4277 4306
imp 4307 130
imp 4308 130
imp 4268 4309
imp 4310 130
imp 4311 130
imp 4249 4312
imp 4313 130
imp 4314 130
imp 4230 4315
imp 4316 130
imp 4317 130
all 4318
imp 4319 130
imp 4320 130
all 4321
imp 4322 130
imp 4323 130
all 4324
imp 4325 130
imp 4326 130
all 4327
imp 4328 130
imp 4329 130
all 4330
imp 4331 130
imp 4332 130
all 4333
imp 4334 130
imp 4335 130
all 4336
imp 4337 130
imp 4338 130
all 4339
imp 4340 130
imp 4341 130
all 4342
imp 4343 130
imp 4344 130
all 4345
imp 4346 130
imp 4347 130
all 4348
imp 4349 130
imp 4350 130
all 4351
imp 4352 130
imp 4353 130
all 4354
imp 4355 130
imp 4356 130
all 4357
imp 4358 130
imp 4359 130
all 4360
imp 4361 130
imp 4362 130
all 4363
imp 4364 130
imp 4365 130
all 4366
imp 4367 130
imp 4368 130
all 4369
imp 4370 130
imp 4371 130
all 4372
imp 4373 130
imp 4374 130
all 4375
imp 4376 130
imp 4205 4377
imp 4100 4378
imp 4047 4379
imp 4026 4380
imp 4004 4381
all 4382
* 0 737
+ 4384 3974
+ 4385 3530
+ 601 4386
+ 78 4387
* 73 737
+ 4389 3969
+ 4390 3530
+ 581 4391
+ 96 4392
= 4388 4393
+ 4384 3969
+ 3518 4395
+ 4396 3530
+ 739 4397
+ 109 4398
+ 3524 4395
+ 4400 3530
+ 595 4401
+ 121 4402
= 4399 4403
imp 4404 130
imp 4394 4405
imp 4406 130
imp 4407 130
all 4408
imp 4409 130
imp 4410 130
all 4411
imp 4412 130
imp 4413 130
all 4414
imp 4415 130
imp 4416 130
all 4417
imp 4418 130
+ 150 742
+ 156 737
= 4420 4421
+ 160 97
+ 163 744
= 4423 4424
imp 4425 130
imp 4422 4426
imp 4427 130
imp 4428 130
all 4429
imp 4430 130
imp 4431 130
all 4432
imp 4433 130
imp 4434 130
all 4435
imp 4436 130
imp 4437 130
all 4438
imp 4439 130
imp 4440 130
+ 78 122
+ 96 79
= 4442 4443
+ 109 80
+ 121 110
= 4445 4446
imp 4447 130
imp 4444 4448
imp 4449 130
imp 4450 130
all 4451
imp 4452 130
imp 4453 130
all 4454
imp 4455 130
imp 4456 130
all 4457
imp 4458 130
imp 4459 130
all 4460
imp 4461 130
+ 2931 2941
+ 4463 3605
+ 4464 17
+ 2960 2956
+ 4466 3599
+ 4467 69
= 4465 4468
+ 2948 4053
+ 2951 4055
+ 4470 4471
+ 4472 3605
+ 4473 1
* 79 80
+ 2934 4475
* 80 79
+ 4477 2933
+ 4476 4478
+ 4479 3599
+ 4480 5
= 4474 4481
imp 4482 130
imp 4469 4483
imp 4484 130
+ 2344 2379
+ 4486 3643
+ 4487 253
+ 2328 2361
+ 4489 3638
+ 4490 535
= 4488 4491
+ 2383 2330
+ 3628 4493
+ 4494 3643
+ 4495 273
+ 2365 2346
+ 3632 4497
+ 4498 3638
+ 4499 283
= 4496 4500
imp 4501 130
imp 4492 4502
imp 4503 130
imp 4504 130
imp 4485 4505
imp 4506 130
imp 4507 130
all 4508
imp 4509 130
imp 4510 130
all 4511
imp 4512 130
imp 4513 130
all 4514
imp 4515 130
imp 4516 130
all 4517
imp 4518 130
+ 3535 3670
+ 737 4520
+ 3519 3674
+ 737 4522
+ 3529 3666
+ 737 4524
* 4523 4525
+ 3519 3666
+ 742 4527
+ 3535 3674
+ 742 4529
* 4528 4530
+ 4526 4531
+ 3670 3529
+ 4533 3666
+ 97 4534
+ 3674 3529
+ 4536 3666
+ 744 4537
* 4535 4538
+ 3670 3535
+ 4540 3674
+ 744 4541
+ 3666 3535
+ 4543 3674
+ 97 4544
* 4542 4545
+ 4539 4546
+ 4532 4547
* 4521 4548
+ 3529 3670
+ 742 4550
* 4528 4525
* 4523 4530
+ 4552 4553
* 4542 4538
* 4535 4545
+ 4555 4556
+ 4554 4557
* 4551 4558
+ 4549 4559
+ 3674 3519
+ 4561 3670
+ 97 4562
* 4523 4538
* 4528 4545
+ 4564 4565
* 4542 4525
* 4535 4530
+ 4567 4568
+ 4566 4569
+ 4570 4547
* 4563 4571
+ 3666 3519
+ 4573 3670
+ 744 4574
* 4528 4538
* 4523 4545
+ 4576 4577
* 4535 4525
* 4542 4530
+ 4579 4580
+ 4578 4581
+ 4582 4557
* 4575 4583
+ 4572 4584
+ 4560 4585
+ 2739 2804
+ 2806 959
+ 4587 4588
+ 4586 4589
* 4551 4548
* 4521 4558
+ 4591 4592
* 4575 4571
* 4563 4583
+ 4594 4595
+ 4593 4596
+ 2710 2833
+ 949 2815
+ 4598 4599
+ 4597 4600
= 4590 4601
* 4521 4571
* 4551 4583
+ 4603 4604
* 4575 4548
* 4563 4558
+ 4606 4607
+ 4605 4608
+ 4609 4585
+ 2814 2821
+ 1494 2824
+ 4611 4612
+ 4613 4588
+ 4610 4614
* 4551 4571
* 4521 4583
+ 4616 4617
* 4563 4548
* 4575 4558
+ 4619 4620
+ 4618 4621
+ 4622 4596
+ 2829 2807
+ 2730 941
+ 4624 4625
+ 4626 4599
+ 4623 4627
= 4615 4628
imp 4629 130
imp 4602 4630
imp 4631 130
* 0 3261
+ 4633 4212
+ 4634 3799
+ 4211 4635
+ 457 4636
v n46
* 73 3261
+ 4639 4206
+ 4640 3799
+ 4638 4641
+ 476 4642
= 4637 4643
+ 4633 4206
+ 3786 4645
+ 4646 3799
+ 3270 4647
+ 486 4648
+ 3793 4645
+ 4650 3799
+ 3791 4651
+ 496 4652
= 4649 4653
imp 4654 130
imp 4644 4655
imp 4656 130
+ 4645 3793
+ 4211 4658
+ 508 4659
+ 4645 3786
+ 4638 4661
+ 512 4662
= 4660 4663
+ 3799 4634
+ 4665 3793
+ 3270 4666
+ 518 4667
+ 3799 4640
+ 4669 3786
+ 3791 4670
+ 524 4671
= 4668 4672
imp 4673 130
imp 4664 4674
imp 4675 130
+ 4640 3786
+ 4211 4677
+ 543 4678
+ 4634 3793
+ 4638 4680
+ 553 4681
= 4679 4682
+ 3793 4640
+ 4684 3786
+ 3270 4685
+ 559 4686
+ 3786 4634
+ 4688 3793
+ 3791 4689
+ 565 4690
= 4687 4691
imp 4692 130
imp 4683 4693
imp 4694 130
+ 580 497
+ 586 458
= 4696 4697
+ 594 459
+ 600 487
= 4699 4700
imp 4701 130
imp 4698 4702
imp 4703 130
* 461 17
+ 4282 4705
+ 4706 3878
+ 736 4707
* 461 69
+ 4709 4278
+ 4710 3872
+ 755 4711
= 4708 4712
* 461 1
+ 4292 4714
+ 4715 3861
+ 4716 3878
+ 772 4717
* 461 5
+ 4719 4287
+ 4720 3866
+ 4721 3872
+ 789 4722
= 4718 4723
imp 4724 130
imp 4713 4725
imp 4726 130
imp 4727 828
imp 4728 130
imp 4729 130
imp 699 4730
imp 4731 130
imp 4732 130
imp 4704 4733
imp 4734 130
imp 4735 130
imp 4695 4736
imp 4737 130
imp 4738 130
imp 4676 4739
imp 4740 130
imp 4741 130
imp 4657 4742
imp 4743 130
imp 4744 130
all 4745
imp 4746 130
imp 4747 130
all 4748
imp 4749 130
imp 4750 130
all 4751
imp 4752 130
imp 4753 130
all 4754
imp 4755 130
imp 4756 130
all 4757
imp 4758 130
imp 4759 130
all 4760
imp 4761 130
imp 4762 130
all 4763
imp 4764 130
imp 4765 130
all 4766
imp 4767 130
imp 4768 130
all 4769
imp 4770 130
imp 4771 130
all 4772
imp 4773 130
imp 4774 130
all 4775
imp 4776 130
imp 4777 130
all 4778
imp 4779 130
imp 4780 130
all 4781
imp 4782 130
imp 4783 130
all 4784
imp 4785 130
imp 4786 130
all 4787
imp 4788 130
imp 4789 130
all 4790
imp 4791 130
imp 4792 130
all 4793
imp 4794 130
imp 4795 130
all 4796
imp 4797 130
imp 4798 130
all 4799
imp 4800 130
imp 4801 130
all 4802
imp 4803 130
imp 4632 4804
imp 4519 4805
imp 4462 4806
imp 4441 4807
imp 4419 4808
all 4809
all 4810
* 0 739
+ 4812 4389
+ 4813 3980
+ 581 4814
+ 78 4815
* 73 739
+ 4817 4384
+ 4818 3980
+ 587 4819
+ 96 4820
= 4816 4821
+ 4812 4384
+ 3970 4823
+ 4824 3980
+ 595 4825
+ 109 4826
+ 3975 4823
+ 4828 3980
+ 601 4829
+ 121 4830
= 4827 4831
imp 4832 130
imp 4822 4833
imp 4834 130
imp 4835 130
all 4836
imp 4837 130
imp 4838 130
all 4839
imp 4840 130
imp 4841 130
all 4842
imp 4843 130
imp 4844 130
all 4845
imp 4846 130
+ 150 737
+ 156 739
= 4848 4849
+ 160 744
+ 163 742
= 4851 4852
imp 4853 130
imp 4850 4854
imp 4855 130
imp 4856 130
all 4857
imp 4858 130
imp 4859 130
all 4860
imp 4861 130
imp 4862 130
all 4863
imp 4864 130
imp 4865 130
all 4866
imp 4867 130
imp 4868 130
+ 78 79
+ 96 97
= 4870 4871
+ 109 110
+ 121 122
= 4873 4874
imp 4875 130
imp 4872 4876
imp 4877 130
imp 4878 130
all 4879
imp 4880 130
imp 4881 130
all 4882
imp 4883 130
imp 4884 130
all 4885
imp 4886 130
imp 4887 130
all 4888
imp 4889 130
+ 2333 253
+ 2349 262
= 4891 4892
+ 2368 273
+ 2386 283
= 4894 4895
imp 4896 130
imp 4893 4897
imp 4898 130
imp 4899 130
imp 2968 4900
imp 4901 130
imp 4902 130
all 4903
imp 4904 130
imp 4905 130
all 4906
imp 4907 130
imp 4908 130
all 4909
imp 4910 130
imp 4911 130
all 4912
imp 4913 130
+ 3130 3129
+ 739 4915
+ 3114 3136
+ 739 4917
* 4916 4918
+ 3130 3136
+ 737 4920
+ 3123 3129
+ 737 4922
* 4921 4923
+ 4919 4924
+ 3117 3114
+ 4926 3136
+ 744 4927
+ 3129 3114
+ 4929 3136
+ 742 4930
* 4928 4931
+ 3117 3123
+ 4933 3129
+ 742 4934
+ 3136 3123
+ 4936 3129
+ 744 4937
* 4935 4938
+ 4932 4939
+ 4925 4940
* 3125 4941
* 4921 4918
* 4916 4923
+ 4943 4944
* 4935 4931
* 4928 4938
+ 4946 4947
+ 4945 4948
* 3119 4949
+ 4942 4950
* 4916 4931
* 4921 4938
+ 4952 4953
* 4935 4918
* 4928 4923
+ 4955 4956
+ 4954 4957
+ 4958 4940
* 3133 4959
* 4921 4931
* 4916 4938
+ 4961 4962
* 4928 4918
* 4935 4923
+ 4964 4965
+ 4963 4966
+ 4967 4948
* 3139 4968
+ 4960 4969
+ 4951 4970
+ 4971 2817
* 3119 4941
* 3125 4949
+ 4973 4974
* 3139 4959
* 3133 4968
+ 4976 4977
+ 4975 4978
+ 4979 2809
= 4972 4980
* 3125 4959
* 3119 4968
+ 4982 4983
* 3139 4941
* 3133 4949
+ 4985 4986
+ 4984 4987
+ 4988 4970
+ 4989 2836
* 3119 4959
* 3125 4968
+ 4991 4992
* 3133 4941
* 3139 4949
+ 4994 4995
+ 4993 4996
+ 4997 4978
+ 4998 2827
= 4990 4999
imp 5000 130
imp 4981 5001
imp 5002 130
* 0 3270
+ 5004 4639
+ 5005 4218
+ 4638 5006
+ 457 5007
v n47
* 73 3270
+ 5010 4633
+ 5011 4218
+ 5009 5012
+ 476 5013
= 5008 5014
+ 5004 4633
+ 4207 5016
+ 5017 4218
+ 3791 5018
+ 486 5019
+ 4213 5016
+ 5021 4218
+ 4211 5022
+ 496 5023
= 5020 5024
imp 5025 130
imp 5015 5026
imp 5027 130
+ 5016 4213
+ 4638 5029
+ 508 5030
+ 5016 4207
+ 5009 5032
+ 512 5033
= 5031 5034
+ 4218 5005
+ 5036 4213
+ 3791 5037
+ 518 5038
+ 4218 5011
+ 5040 4207
+ 4211 5041
+ 524 5042
= 5039 5043
imp 5044 130
imp 5035 5045
imp 5046 130
+ 5011 4207
+ 4638 5048
+ 543 5049
+ 5005 4213
+ 5009 5051
+ 553 5052
= 5050 5053
+ 4213 5011
+ 5055 4207
+ 3791 5056
+ 559 5057
+ 4207 5005
+ 5059 4213
+ 4211 5060
+ 565 5061
= 5058 5062
imp 5063 130
imp 5054 5064
imp 5065 130
+ 580 458
+ 586 477
= 5067 5068
+ 594 487
+ 600 497
= 5070 5071
imp 5072 130
imp 5069 5073
imp 5074 130
* 459 17
+ 4709 5076
+ 5077 4293
+ 736 5078
* 459 69
+ 5080 4705
+ 5081 4288
+ 755 5082
= 5079 5083
* 459 1
+ 4719 5085
+ 5086 4279
+ 5087 4293
+ 772 5088
* 459 5
+ 5090 4714
+ 5091 4283
+ 5092 4288
+ 789 5093
= 5089 5094
imp 5095 130
imp 5084 5096
imp 5097 130
imp 5098 828
imp 5099 130
imp 5100 130
imp 699 5101
imp 5102 130
imp 5103 130
imp 5075 5104
imp 5105 130
imp 5106 130
imp 5066 5107
imp 5108 130
imp 5109 130
imp 5047 5110
imp 5111 130
imp 5112 130
imp 5028 5113
imp 5114 130
imp 5115 130
all 5116
imp 5117 130
imp 5118 130
all 5119
imp 5120 130
imp 5121 130
all 5122
imp 5123 130
imp 5124 130
all 5125
imp 5126 130
imp 5127 130
all 5128
imp 5129 130
imp 5130 130
all 5131
imp 5132 130
imp 5133 130
all 5134
imp 5135 130
imp 5136 130
all 5137
imp 5138 130
imp 5139 130
all 5140
imp 5141 130
imp 5142 130
all 5143
imp 5144 130
imp 5145 130
all 5146
imp 5147 130
imp 5148 130
all 5149
imp 5150 130
imp 5151 130
all 5152
imp 5153 130
imp 5154 130
all 5155
imp 5156 130
imp 5157 130
all 5158
imp 5159 130
imp 5160 130
all 5161
imp 5162 130
imp 5163 130
all 5164
imp 5165 130
imp 5166 130
all 5167
imp 5168 130
imp 5169 130
all 5170
imp 5171 130
imp 5172 130
all 5173
imp 5174 130
imp 5003 5175
imp 4914 5176
imp 4890 5177
imp 4869 5178
imp 4847 5179
all 5180
all 5181
all 5182
* 0 595
+ 5184 4817
+ 5185 4395
+ 587 5186
+ 78 5187
* 73 595
+ 5189 4812
+ 5190 4395
+ 466 5191
+ 96 5192
= 5188 5193
+ 5184 4812
+ 4385 5195
+ 5196 4395
+ 601 5197
+ 109 5198
+ 4390 5195
+ 5200 4395
+ 581 5201
+ 121 5202
= 5199 5203
imp 5204 130
imp 5194 5205
imp 5206 130
imp 5207 130
all 5208
imp 5209 130
imp 5210 130
all 5211
imp 5212 130
imp 5213 130
all 5214
imp 5215 130
imp 5216 130
all 5217
imp 5218 130
+ 150 739
+ 156 595
= 5220 5221
+ 160 742
+ 163 737
= 5223 5224
imp 5225 130
imp 5222 5226
imp 5227 130
imp 5228 130
all 5229
imp 5230 130
imp 5231 130
all 5232
imp 5233 130
imp 5234 130
all 5235
imp 5236 130
imp 5237 130
all 5238
imp 5239 130
imp 5240 130
+ 78 97
+ 96 744
= 5242 5243
+ 109 122
+ 121 79
= 5245 5246
imp 5247 130
imp 5244 5248
imp 5249 130
imp 5250 130
all 5251
imp 5252 130
imp 5253 130
all 5254
imp 5255 130
imp 5256 130
all 5257
imp 5258 130
imp 5259 130
all 5260
imp 5261 130
* 744 744
+ 5263 2930
+ 5264 4466
+ 5265 17
* 97 744
* 744 97
+ 5267 5268
+ 5269 4463
+ 5270 69
= 5266 5271
* 744 79
+ 5273 2947
* 79 744
+ 5275 2950
+ 5274 5276
+ 5277 4466
+ 5278 1
* 744 122
+ 2939 5280
* 122 744
+ 5282 2938
+ 5281 5283
+ 5284 4463
+ 5285 5
= 5279 5286
imp 5287 130
imp 5272 5288
imp 5289 130
+ 3053 2343
+ 5291 4497
+ 5292 253
+ 3035 2327
+ 5294 4493
+ 5295 262
= 5293 5296
+ 3004 2382
+ 4486 5298
+ 5299 4497
+ 5300 273
+ 3020 2364
+ 4489 5302
+ 5303 4493
+ 5304 283
= 5301 5305
imp 5306 130
imp 5297 5307
imp 5308 130
imp 5309 130
imp 5290 5310
imp 5311 130
imp 5312 130
all 5313
imp 5314 130
imp 5315 130
all 5316
imp 5317 130
imp 5318 130
all 5319
imp 5320 130
imp 5321 130
all 5322
imp 5323 130
+ 3530 3529
+ 595 5325
+ 3518 3535
+ 595 5327
* 5326 5328
+ 3530 3535
+ 739 5330
+ 3524 3529
+ 739 5332
* 5331 5333
+ 5329 5334
+ 3519 3518
+ 5336 3535
+ 742 5337
+ 3529 3518
+ 5339 3535
+ 737 5340
* 5338 5341
+ 3519 3524
+ 5343 3529
+ 737 5344
+ 3535 3524
+ 5346 3529
+ 742 5347
* 5345 5348
+ 5342 5349
+ 5335 5350
* 3526 5351
* 5331 5328
* 5326 5333
+ 5353 5354
* 5345 5341
* 5338 5348
+ 5356 5357
+ 5355 5358
* 3521 5359
+ 5352 5360
* 5326 5341
* 5331 5348
+ 5362 5363
* 5345 5328
* 5338 5333
+ 5365 5366
+ 5364 5367
+ 5368 5350
* 3533 5369
* 5331 5341
* 5326 5348
+ 5371 5372
* 5338 5328
* 5345 5333
+ 5374 5375
+ 5373 5376
+ 5377 5358
* 3538 5378
+ 5370 5379
+ 5361 5380
* 87 17
+ 2803 5382
+ 2829 389
+ 5383 5384
+ 5381 5385
* 3521 5351
* 3526 5359
+ 5387 5388
* 3538 5369
* 3533 5378
+ 5390 5391
+ 5389 5392
* 87 69
+ 5394 2812
+ 403 2821
+ 5395 5396
+ 5393 5397
= 5386 5398
* 3526 5369
* 3521 5378
+ 5400 5401
* 3538 5351
* 3533 5359
+ 5403 5404
+ 5402 5405
+ 5406 5380
* 87 1
+ 2820 5408
+ 420 2804
+ 5409 5410
+ 5411 5384
+ 5407 5412
* 3521 5369
* 3526 5378
+ 5414 5415
* 3533 5351
* 3538 5359
+ 5417 5418
+ 5416 5419
+ 5420 5392
* 87 5
+ 5422 2830
+ 2811 438
+ 5423 5424
+ 5425 5396
+ 5421 5426
= 5413 5427
imp 5428 130
imp 5399 5429
imp 5430 130
* 0 3791
+ 5432 5010
+ 5433 4645
+ 5009 5434
+ 457 5435
v n48
* 73 3791
+ 5438 5004
+ 5439 4645
+ 5437 5440
+ 476 5441
= 5436 5442
+ 5432 5004
+ 4634 5444
+ 5445 4645
+ 4211 5446
+ 486 5447
+ 4640 5444
+ 5449 4645
+ 4638 5450
+ 496 5451
= 5448 5452
imp 5453 130
imp 5443 5454
imp 5455 130
+ 5444 4640
+ 5009 5457
+ 508 5458
+ 5444 4634
+ 5437 5460
+ 512 5461
= 5459 5462
+ 4645 5433
+ 5464 4640
+ 4211 5465
+ 518 5466
+ 4645 5439
+ 5468 4634
+ 4638 5469
+ 524 5470
= 5467 5471
imp 5472 130
imp 5463 5473
imp 5474 130
+ 5439 4634
+ 5009 5476
+ 543 5477
+ 5433 4640
+ 5437 5479
+ 553 5480
= 5478 5481
+ 4640 5439
+ 5483 4634
+ 4211 5484
+ 559 5485
+ 4634 5433
+ 5487 4640
+ 4638 5488
+ 565 5489
= 5486 5490
imp 5491 130
imp 5482 5492
imp 5493 130
+ 580 477
+ 586 1735
= 5495 5496
+ 594 497
+ 600 458
= 5498 5499
imp 5500 130
imp 5497 5501
imp 5502 130
* 487 17
+ 5080 5504
+ 4719 745
+ 5505 5506
+ 736 5507
* 487 69
+ 5509 5076
+ 759 4714
+ 5510 5511
+ 755 5512
= 5508 5513
* 487 1
+ 5090 5515
+ 776 4705
+ 5516 5517
+ 5518 5506
+ 772 5519
* 487 5
+ 5521 5085
+ 4709 794
+ 5522 5523
+ 5524 5511
+ 789 5525
= 5520 5526
imp 5527 130
imp 5514 5528
imp 5529 130
imp 5530 828
imp 5531 130
imp 5532 130
imp 699 5533
imp 5534 130
imp 5535 130
imp 5503 5536
imp 5537 130
imp 5538 130
imp 5494 5539
imp 5540 130
imp 5541 130
imp 5475 5542
imp 5543 130
imp 5544 130
imp 5456 5545
imp 5546 130
imp 5547 130
all 5548
imp 5549 130
imp 5550 130
all 5551
imp 5552 130
imp 5553 130
all 5554
imp 5555 130
imp 5556 130
all 5557
imp 5558 130
imp 5559 130
all 5560
imp 5561 130
imp 5562 130
all 5563
imp 5564 130
imp 5565 130
all 5566
imp 5567 130
imp 5568 130
all 5569
imp 5570 130
imp 5571 130
all 5572
imp 5573 130
imp 5574 130
all 5575
imp 5576 130
imp 5577 130
all 5578
imp 5579 130
imp 5580 130
all 5581
imp 5582 130
imp 5583 130
all 5584
imp 5585 130
imp 5586 130
all 5587
imp 5588 130
imp 5589 130
all 5590
imp 5591 130
imp 5592 130
all 5593
imp 5594 130
imp 5595 130
all 5596
imp 5597 130
imp 5598 130
all 5599
imp 5600 130
imp 5601 130
all 5602
imp 5603 130
imp 5604 130
all 5605
imp 5606 130
imp 5431 5607
imp 5324 5608
imp 5262 5609
imp 5241 5610
imp 5219 5611
all 5612
all 5613
all 5614
all 5615
* 0 601
+ 5617 5189
+ 5618 4823
+ 466 5619
+ 78 5620
* 73 601
+ 5622 5184
+ 5623 4823
+ 464 5624
+ 96 5625
= 5621 5626
+ 5617 5184
+ 4813 5628
+ 5629 4823
+ 581 5630
+ 109 5631
+ 4818 5628
+ 5633 4823
+ 587 5634
+ 121 5635
= 5632 5636
imp 5637 130
imp 5627 5638
imp 5639 130
imp 5640 130
all 5641
imp 5642 130
imp 5643 130
all 5644
imp 5645 130
imp 5646 130
all 5647
imp 5648 130
imp 5649 130
all 5650
imp 5651 130
+ 150 595
+ 156 601
= 5653 5654
+ 160 737
+ 163 739
= 5656 5657
imp 5658 130
imp 5655 5659
imp 5660 130
imp 5661 130
all 5662
imp 5663 130
imp 5664 130
all 5665
imp 5666 130
imp 5667 130
all 5668
imp 5669 130
imp 5670 130
all 5671
imp 5672 130
imp 5673 130
+ 78 744
+ 96 742
= 5675 5676
+ 109 79
+ 121 97
= 5678 5679
imp 5680 130
imp 5677 5681
imp 5682 130
imp 5683 130
all 5684
imp 5685 130
imp 5686 130
all 5687
imp 5688 130
imp 5689 130
all 5690
imp 5691 130
imp 5692 130
all 5693
imp 5694 130
* 742 742
+ 5696 5263
+ 5697 2940
+ 5698 17
* 744 742
+ 5700 1968
+ 5701 2932
+ 5702 69
= 5699 5703
+ 1960 5273
* 97 742
+ 5706 5275
+ 5705 5707
+ 5708 2940
+ 5709 1
+ 5268 1942
* 79 742
+ 5712 5267
+ 5711 5713
+ 5714 2932
+ 5715 5
= 5710 5716
imp 5717 130
imp 5704 5718
imp 5719 130
+ 3036 2384
+ 5721 253
+ 3054 2366
+ 5723 262
= 5722 5724
+ 2329 3021
+ 5726 2384
+ 5727 273
+ 2345 3005
+ 5729 2366
+ 5730 283
= 5728 5731
imp 5732 130
imp 5725 5733
imp 5734 130
imp 5735 130
imp 5720 5736
imp 5737 130
imp 5738 130
all 5739
imp 5740 130
imp 5741 130
all 5742
imp 5743 130
imp 5744 130
all 5745
imp 5746 130
imp 5747 130
all 5748
imp 5749 130
+ 3980 3114
+ 601 5751
+ 3970 3123
+ 601 5753
* 5752 5754
+ 3980 3123
+ 595 5756
+ 3975 3114
+ 595 5758
* 5757 5759
+ 5755 5760
+ 3130 3970
+ 5762 3123
+ 737 5763
+ 3114 3970
+ 5765 3123
+ 739 5766
* 5764 5767
+ 3130 3975
+ 5769 3114
+ 739 5770
+ 3123 3975
+ 5772 3114
+ 737 5773
* 5771 5774
+ 5768 5775
+ 5761 5776
* 3977 5777
* 5757 5754
* 5752 5759
+ 5779 5780
* 5771 5767
* 5764 5774
+ 5782 5783
+ 5781 5784
* 3972 5785
+ 5778 5786
* 5752 5767
* 5757 5774
+ 5788 5789
* 5771 5754
* 5764 5759
+ 5791 5792
+ 5790 5793
+ 5794 5776
* 3983 5795
* 5757 5767
* 5752 5774
+ 5797 5798
* 5764 5754
* 5771 5759
+ 5800 5801
+ 5799 5802
+ 5803 5784
* 3987 5804
+ 5796 5805
+ 5787 5806
* 85 17
+ 5394 5808
+ 5809 390
+ 5807 5810
* 3972 5777
* 3977 5785
+ 5812 5813
* 3987 5795
* 3983 5804
+ 5815 5816
+ 5814 5817
* 85 69
+ 5819 5382
+ 5820 405
+ 5818 5821
= 5811 5822
* 3977 5795
* 3972 5804
+ 5824 5825
* 3987 5777
* 3983 5785
+ 5827 5828
+ 5826 5829
+ 5830 5806
* 85 1
+ 5422 5832
+ 5833 422
+ 5834 390
+ 5831 5835
* 3972 5795
* 3977 5804
+ 5837 5838
* 3983 5777
* 3987 5785
+ 5840 5841
+ 5839 5842
+ 5843 5817
* 85 5
+ 5845 5408
+ 5846 439
+ 5847 405
+ 5844 5848
= 5836 5849
imp 5850 130
imp 5823 5851
imp 5852 130
* 0 4211
+ 5854 5438
+ 5855 5016
+ 5437 5856
+ 457 5857
v n49
* 73 4211
+ 5860 5432
+ 5861 5016
+ 5859 5862
+ 476 5863
= 5858 5864
+ 5854 5432
+ 5005 5866
+ 5867 5016
+ 4638 5868
+ 486 5869
+ 5011 5866
+ 5871 5016
+ 5009 5872
+ 496 5873
= 5870 5874
imp 5875 130
imp 5865 5876
imp 5877 130
+ 5866 5011
+ 5437 5879
+ 508 5880
+ 5866 5005
+ 5859 5882
+ 512 5883
= 5881 5884
+ 5016 5855
+ 5886 5011
+ 4638 5887
+ 518 5888
+ 5016 5861
+ 5890 5005
+ 5009 5891
+ 524 5892
= 5889 5893
imp 5894 130
imp 5885 5895
imp 5896 130
+ 5861 5005
+ 5437 5898
+ 543 5899
+ 5855 5011
+ 5859 5901
+ 553 5902
= 5900 5903
+ 5011 5861
+ 5905 5005
+ 4638 5906
+ 559 5907
+ 5005 5855
+ 5909 5011
+ 5009 5910
+ 565 5911
= 5908 5912
imp 5913 130
imp 5904 5914
imp 5915 130
+ 580 1735
+ 586 3285
= 5917 5918
+ 594 458
+ 600 477
= 5920 5921
imp 5922 130
imp 5919 5923
imp 5924 130
* 497 17
+ 5509 5926
+ 5927 746
+ 736 5928
* 497 69
+ 5930 5504
+ 5931 761
+ 755 5932
= 5929 5933
* 497 1
+ 5521 5935
+ 5936 778
+ 5937 746
+ 772 5938
* 497 5
+ 5940 5515
+ 5941 795
+ 5942 761
+ 789 5943
= 5939 5944
imp 5945 130
imp 5934 5946
imp 5947 130
imp 5948 828
imp 5949 130
imp 5950 130
imp 699 5951
imp 5952 130
imp 5953 130
imp 5925 5954
imp 5955 130
imp 5956 130
imp 5916 5957
imp 5958 130
imp 5959 130
imp 5897 5960
imp 5961 130
imp 5962 130
imp 5878 5963
imp 5964 130
imp 5965 130
all 5966
imp 5967 130
imp 5968 130
all 5969
imp 5970 130
imp 5971 130
all 5972
imp 5973 130
imp 5974 130
all 5975
imp 5976 130
imp 5977 130
all 5978
imp 5979 130
imp 5980 130
all 5981
imp 5982 130
imp 5983 130
all 5984
imp 5985 130
imp 5986 130
all 5987
imp 5988 130
imp 5989 130
all 5990
imp 5991 130
imp 5992 130
all 5993
imp 5994 130
imp 5995 130
all 5996
imp 5997 130
imp 5998 130
all 5999
imp 6000 130
imp 6001 130
all 6002
imp 6003 130
imp 6004 130
all 6005
imp 6006 130
imp 6007 130
all 6008
imp 6009 130
imp 6010 130
all 6011
imp 6012 130
imp 6013 130
all 6014
imp 6015 130
imp 6016 130
all 6017
imp 6018 130
imp 6019 130
all 6020
imp 6021 130
imp 6022 130
all 6023
imp 6024 130
imp 5853 6025
imp 5750 6026
imp 5695 6027
imp 5674 6028
imp 5652 6029
all 6030
all 6031
all 6032
all 6033
all 6034
* 0 581
+ 6036 5622
+ 6037 5195
+ 464 6038
+ 78 6039
* 73 581
+ 6041 5617
+ 6042 5195
+ 461 6043
+ 96 6044
= 6040 6045
+ 6036 5617
+ 5185 6047
+ 6048 5195
+ 587 6049
+ 109 6050
+ 5190 6047
+ 6052 5195
+ 466 6053
+ 121 6054
= 6051 6055
imp 6056 130
imp 6046 6057
imp 6058 130
imp 6059 130
all 6060
imp 6061 130
imp 6062 130
all 6063
imp 6064 130
imp 6065 130
all 6066
imp 6067 130
imp 6068 130
all 6069
imp 6070 130
+ 150 601
+ 156 581
= 6072 6073
+ 160 739
+ 163 595
= 6075 6076
imp 6077 130
imp 6074 6078
imp 6079 130
imp 6080 130
all 6081
imp 6082 130
imp 6083 130
all 6084
imp 6085 130
imp 6086 130
all 6087
imp 6088 130
imp 6089 130
all 6090
imp 6091 130
imp 6092 130
+ 78 742
+ 96 737
= 6094 6095
+ 109 97
+ 121 744
= 6097 6098
imp 6099 130
imp 6096 6100
imp 6101 130
imp 6102 130
all 6103
imp 6104 130
imp 6105 130
all 6106
imp 6107 130
imp 6108 130
all 6109
imp 6110 130
imp 6111 130
all 6112
imp 6113 130
* 737 737
+ 6115 5696
+ 6116 5269
+ 6117 17
* 742 737
* 737 742
+ 6119 6120
+ 6121 5264
+ 6122 69
= 6118 6123
* 744 737
+ 6125 5706
+ 1961 6126
+ 6127 5269
+ 6128 1
* 97 737
+ 6130 5700
+ 1970 6131
+ 6132 5264
+ 6133 5
= 6129 6134
imp 6135 130
imp 6124 6136
imp 6137 130
+ 3017 3052
+ 6139 5302
+ 6140 253
+ 3001 3034
+ 6142 5298
+ 6143 262
= 6141 6144
+ 3056 3003
+ 5291 6146
+ 6147 5302
+ 6148 273
+ 3038 3019
+ 5294 6150
+ 6151 5298
+ 6152 283
= 6149 6153
imp 6154 130
imp 6145 6155
imp 6156 130
imp 6157 130
imp 6138 6158
imp 6159 130
imp 6160 130
all 6161
imp 6162 130
imp 6163 130
all 6164
imp 6165 130
imp 6166 130
all 6167
imp 6168 130
imp 6169 130
all 6170
imp 6171 130
+ 4395 3518
+ 581 6173
+ 4385 3524
+ 581 6175
* 6174 6176
+ 4395 3524
+ 601 6178
+ 4390 3518
+ 601 6180
* 6179 6181
+ 6177 6182
+ 3530 4385
+ 6184 3524
+ 739 6185
+ 3518 4385
+ 6187 3524
+ 595 6188
* 6186 6189
+ 3530 4390
+ 6191 3518
+ 595 6192
+ 3524 4390
+ 6194 3518
+ 739 6195
* 6193 6196
+ 6190 6197
+ 6183 6198
* 4392 6199
* 6179 6176
* 6174 6181
+ 6201 6202
* 6193 6189
* 6186 6196
+ 6204 6205
+ 6203 6206
* 4387 6207
+ 6200 6208
* 6174 6189
* 6179 6196
+ 6210 6211
* 6193 6176
* 6186 6181
+ 6213 6214
+ 6212 6215
+ 6216 6198
* 4398 6217
* 6179 6189
* 6174 6196
+ 6219 6220
* 6186 6176
* 6193 6181
+ 6222 6223
+ 6221 6224
+ 6225 6206
* 4402 6226
+ 6218 6227
+ 6209 6228
* 82 17
+ 385 6230
+ 6231 390
+ 6229 6232
* 4387 6199
* 4392 6207
+ 6234 6235
* 4402 6217
* 4398 6226
+ 6237 6238
+ 6236 6239
* 82 69
+ 6241 401
+ 6242 405
+ 6240 6243
= 6233 6244
* 4392 6217
* 4387 6226
+ 6246 6247
* 4402 6199
* 4398 6207
+ 6249 6250
+ 6248 6251
+ 6252 6228
* 82 1
+ 417 6254
+ 6255 422
+ 6256 390
+ 6253 6257
* 4387 6217
* 4392 6226
+ 6259 6260
* 4398 6199
* 4402 6207
+ 6262 6263
+ 6261 6264
+ 6265 6239
* 82 5
+ 6267 435
+ 6268 439
+ 6269 405
+ 6266 6270
= 6258 6271
imp 6272 130
imp 6245 6273
imp 6274 130
* 0 4638
+ 6276 5860
+ 6277 5444
+ 5859 6278
+ 457 6279
v n50
* 73 4638
+ 6282 5854
+ 6283 5444
+ 6281 6284
+ 476 6285
= 6280 6286
+ 6276 5854
+ 5433 6288
+ 6289 5444
+ 5009 6290
+ 486 6291
+ 5439 6288
+ 6293 5444
+ 5437 6294
+ 496 6295
= 6292 6296
imp 6297 130
imp 6287 6298
imp 6299 130
+ 6288 5439
+ 5859 6301
+ 508 6302
+ 6288 5433
+ 6281 6304
+ 512 6305
= 6303 6306
+ 5444 6277
+ 6308 5439
+ 5009 6309
+ 518 6310
+ 5444 6283
+ 6312 5433
+ 5437 6313
+ 524 6314
= 6311 6315
imp 6316 130
imp 6307 6317
imp 6318 130
+ 6283 5433
+ 5859 6320
+ 543 6321
+ 6277 5439
+ 6281 6323
+ 553 6324
= 6322 6325
+ 5439 6283
+ 6327 5433
+ 5009 6328
+ 559 6329
+ 5433 6277
+ 6331 5439
+ 5437 6332
+ 565 6333
= 6330 6334
imp 6335 130
imp 6326 6336
imp 6337 130
+ 580 3285
+ 586 3261
= 6339 6340
+ 594 477
+ 600 1735
= 6342 6343
imp 6344 130
imp 6341 6345
imp 6346 130
* 458 17
+ 738 6348
+ 6349 746
+ 736 6350
* 458 69
+ 6352 757
+ 6353 761
+ 755 6354
= 6351 6355
* 458 1
+ 773 6357
+ 6358 778
+ 6359 746
+ 772 6360
* 458 5
+ 6362 791
+ 6363 795
+ 6364 761
+ 789 6365
= 6361 6366
imp 6367 130
imp 6356 6368
imp 6369 130
imp 6370 828
imp 6371 130
imp 6372 130
imp 699 6373
imp 6374 130
imp 6375 130
imp 6347 6376
imp 6377 130
imp 6378 130
imp 6338 6379
imp 6380 130
imp 6381 130
imp 6319 6382
imp 6383 130
imp 6384 130
imp 6300 6385
imp 6386 130
imp 6387 130
all 6388
imp 6389 130
imp 6390 130
all 6391
imp 6392 130
imp 6393 130
all 6394
imp 6395 130
imp 6396 130
all 6397
imp 6398 130
imp 6399 130
all 6400
imp 6401 130
imp 6402 130
all 6403
imp 6404 130
imp 6405 130
all 6406
imp 6407 130
imp 6408 130
all 6409
imp 6410 130
imp 6411 130
all 6412
imp 6413 130
imp 6414 130
all 6415
imp 6416 130
imp 6417 130
all 6418
imp 6419 130
imp 6420 130
all 6421
imp 6422 130
imp 6423 130
all 6424
imp 6425 130
imp 6426 130
all 6427
imp 6428 130
imp 6429 130
all 6430
imp 6431 130
imp 6432 130
all 6433
imp 6434 130
imp 6435 130
all 6436
imp 6437 130
imp 6438 130
all 6439
imp 6440 130
imp 6441 130
all 6442
imp 6443 130
imp 6444 130
all 6445
imp 6446 130
imp 6275 6447
imp 6172 6448
imp 6114 6449
imp 6093 6450
imp 6071 6451
all 6452
all 6453
all 6454
all 6455
all 6456
all 6457
* 0 587
+ 6459 6041
+ 6460 5628
+ 461 6461
+ 78 6462
* 73 587
+ 6464 6036
+ 6465 5628
+ 459 6466
+ 96 6467
= 6463 6468
+ 6459 6036
+ 5618 6470
+ 6471 5628
+ 466 6472
+ 109 6473
+ 5623 6470
+ 6475 5628
+ 464 6476
+ 121 6477
= 6474 6478
imp 6479 130
imp 6469 6480
imp 6481 130
imp 6482 130
all 6483
imp 6484 130
imp 6485 130
all 6486
imp 6487 130
imp 6488 130
all 6489
imp 6490 130
imp 6491 130
all 6492
imp 6493 130
+ 150 581
+ 156 587
= 6495 6496
+ 160 595
+ 163 601
= 6498 6499
imp 6500 130
imp 6497 6501
imp 6502 130
imp 6503 130
all 6504
imp 6505 130
imp 6506 130
all 6507
imp 6508 130
imp 6509 130
all 6510
imp 6511 130
imp 6512 130
all 6513
imp 6514 130
imp 6515 130
+ 78 737
+ 96 739
= 6517 6518
+ 109 744
+ 121 742
= 6520 6521
imp 6522 130
imp 6519 6523
imp 6524 130
imp 6525 130
all 6526
imp 6527 130
imp 6528 130
all 6529
imp 6530 130
imp 6531 130
all 6532
imp 6533 130
imp 6534 130
all 6535
imp 6536 130
* 739 739
+ 6538 6115
+ 6539 5701
+ 6540 17
* 737 739
* 739 737
+ 6542 6543
+ 6544 5697
+ 6545 69
= 6541 6546
* 739 742
+ 6548 1959
* 742 739
+ 6550 6125
+ 6549 6551
+ 6552 5701
+ 6553 1
+ 6120 1947
* 744 739
+ 6556 6119
+ 6555 6557
+ 6558 5697
+ 6559 5
= 6554 6560
imp 6561 130
imp 6547 6562
imp 6563 130
+ 3006 253
+ 3022 262
= 6565 6566
+ 3041 273
+ 3059 283
= 6568 6569
imp 6570 130
imp 6567 6571
imp 6572 130
imp 6573 130
imp 6564 6574
imp 6575 130
imp 6576 130
all 6577
imp 6578 130
imp 6579 130
all 6580
imp 6581 130
imp 6582 130
all 6583
imp 6584 130
imp 6585 130
all 6586
imp 6587 130
+ 4823 3970
+ 587 6589
+ 4813 3975
+ 587 6591
* 6590 6592
+ 4823 3975
+ 581 6594
+ 4818 3970
+ 581 6596
* 6595 6597
+ 6593 6598
+ 3980 4813
+ 6600 3975
+ 595 6601
+ 3970 4813
+ 6603 3975
+ 601 6604
* 6602 6605
+ 3980 4818
+ 6607 3970
+ 601 6608
+ 3975 4818
+ 6610 3970
+ 595 6611
* 6609 6612
+ 6606 6613
+ 6599 6614
* 4820 6615
* 6595 6592
* 6590 6597
+ 6617 6618
* 6609 6605
* 6602 6612
+ 6620 6621
+ 6619 6622
* 4815 6623
+ 6616 6624
* 6590 6605
* 6595 6612
+ 6626 6627
* 6609 6592
* 6602 6597
+ 6629 6630
+ 6628 6631
+ 6632 6614
* 4826 6633
* 6595 6605
* 6590 6612
+ 6635 6636
* 6602 6592
* 6609 6597
+ 6638 6639
+ 6637 6640
+ 6641 6622
* 4830 6642
+ 6634 6643
+ 6625 6644
+ 6645 391
* 4815 6615
* 4820 6623
+ 6647 6648
* 4830 6633
* 4826 6642
+ 6650 6651
+ 6649 6652
+ 6653 406
= 6646 6654
* 4820 6633
* 4815 6642
+ 6656 6657
* 4830 6615
* 4826 6623
+ 6659 6660
+ 6658 6661
+ 6662 6644
+ 6663 424
* 4815 6633
* 4820 6642
+ 6665 6666
* 4826 6615
* 4830 6623
+ 6668 6669
+ 6667 6670
+ 6671 6652
+ 6672 441
= 6664 6673
imp 6674 130
imp 6655 6675
imp 6676 130
* 0 5009
+ 6678 6282
+ 6679 5866
+ 6281 6680
+ 457 6681
v n51
* 73 5009
+ 6684 6276
+ 6685 5866
+ 6683 6686
+ 476 6687
= 6682 6688
+ 6678 6276
+ 5855 6690
+ 6691 5866
+ 5437 6692
+ 486 6693
+ 5861 6690
+ 6695 5866
+ 5859 6696
+ 496 6697
= 6694 6698
imp 6699 130
imp 6689 6700
imp 6701 130
+ 6690 5861
+ 6281 6703
+ 508 6704
+ 6690 5855
+ 6683 6706
+ 512 6707
= 6705 6708
+ 5866 6679
+ 6710 5861
+ 5437 6711
+ 518 6712
+ 5866 6685
+ 6714 5855
+ 5859 6715
+ 524 6716
= 6713 6717
imp 6718 130
imp 6709 6719
imp 6720 130
+ 6685 5855
+ 6281 6722
+ 543 6723
+ 6679 5861
+ 6683 6725
+ 553 6726
= 6724 6727
+ 5861 6685
+ 6729 5855
+ 5437 6730
+ 559 6731
+ 5855 6679
+ 6733 5861
+ 5859 6734
+ 565 6735
= 6732 6736
imp 6737 130
imp 6728 6738
imp 6739 130
+ 580 3261
+ 586 3270
= 6741 6742
+ 594 1735
+ 600 3285
= 6744 6745
imp 6746 130
imp 6743 6747
imp 6748 130
imp 6749 834
imp 6750 130
imp 6751 130
imp 6740 6752
imp 6753 130
imp 6754 130
imp 6721 6755
imp 6756 130
imp 6757 130
imp 6702 6758
imp 6759 130
imp 6760 130
all 6761
imp 6762 130
imp 6763 130
all 6764
imp 6765 130
imp 6766 130
all 6767
imp 6768 130
imp 6769 130
all 6770
imp 6771 130
imp 6772 130
all 6773
imp 6774 130
imp 6775 130
all 6776
imp 6777 130
imp 6778 130
all 6779
imp 6780 130
imp 6781 130
all 6782
imp 6783 130
imp 6784 130
all 6785
imp 6786 130
imp 6787 130
all 6788
imp 6789 130
imp 6790 130
all 6791
imp 6792 130
imp 6793 130
all 6794
imp 6795 130
imp 6796 130
all 6797
imp 6798 130
imp 6799 130
all 6800
imp 6801 130
imp 6802 130
all 6803
imp 6804 130
imp 6805 130
all 6806
imp 6807 130
imp 6808 130
all 6809
imp 6810 130
imp 6811 130
all 6812
imp 6813 130
imp 6814 130
all 6815
imp 6816 130
imp 6817 130
all 6818
imp 6819 130
imp 6677 6820
imp 6588 6821
imp 6537 6822
imp 6516 6823
imp 6494 6824
all 6825
all 6826
all 6827
all 6828
all 6829
all 6830
all 6831
+ 467 6464
+ 6833 6047
+ 459 6834
+ 78 6835
+ 488 6459
+ 6837 6047
+ 487 6838
+ 96 6839
= 6836 6840
+ 467 6459
+ 6037 6842
+ 6843 6047
+ 464 6844
+ 109 6845
+ 6042 6842
+ 6847 6047
+ 461 6848
+ 121 6849
= 6846 6850
imp 6851 130
imp 6841 6852
imp 6853 130
imp 6854 130
all 6855
imp 6856 130
imp 6857 130
all 6858
imp 6859 130
imp 6860 130
all 6861
imp 6862 130
imp 6863 130
all 6864
imp 6865 130
+ 150 587
+ 156 466
= 6867 6868
+ 160 601
+ 163 581
= 6870 6871
imp 6872 130
imp 6869 6873
imp 6874 130
imp 6875 130
all 6876
imp 6877 130
imp 6878 130
all 6879
imp 6880 130
imp 6881 130
all 6882
imp 6883 130
imp 6884 130
all 6885
imp 6886 130
imp 6887 130
+ 78 739
+ 96 595
= 6889 6890
+ 121 737
= 188 6892
imp 6893 130
imp 6891 6894
imp 6895 130
imp 6896 130
all 6897
imp 6898 130
imp 6899 130
all 6900
imp 6901 130
imp 6902 130
all 6903
imp 6904 130
imp 6905 130
all 6906
imp 6907 130
* 595 595
+ 6909 6538
* 187 737
* 737 187
+ 6911 6912
+ 6910 6913
+ 6914 17
* 739 595
* 595 739
+ 6916 6917
+ 6115 219
+ 6918 6919
+ 6920 69
= 6915 6921
* 595 737
* 739 187
+ 6923 6924
* 737 595
* 187 739
+ 6926 6927
+ 6925 6928
+ 6929 6913
+ 6930 1
* 595 187
+ 6543 6932
* 187 595
+ 6934 6542
+ 6933 6935
+ 6936 6919
+ 6937 5
= 6931 6938
imp 6939 130
imp 6922 6940
imp 6941 130
* 69 595
+ 6943 3016
+ 3038 250
+ 6944 6945
+ 6946 253
* 17 595
+ 6948 3000
+ 3056 259
+ 6949 6950
+ 6951 262
= 6947 6952
+ 3017 266
* 5 595
+ 6955 3055
+ 6954 6956
+ 6957 6945
+ 6958 273
+ 3001 276
* 1 595
+ 6961 3037
+ 6960 6962
+ 6963 6950
+ 6964 283
= 6959 6965
imp 6966 130
imp 6953 6967
imp 6968 130
imp 6969 130
imp 6942 6970
imp 6971 130
imp 6972 130
all 6973
imp 6974 130
imp 6975 130
all 6976
imp 6977 130
imp 6978 130
all 6979
imp 6980 130
imp 6981 130
all 6982
imp 6983 130
+ 5195 4385
+ 466 6985
+ 5185 4390
+ 466 6987
* 6986 6988
+ 5195 4390
+ 587 6990
+ 5190 4385
+ 587 6992
* 6991 6993
+ 6989 6994
+ 4395 5185
+ 6996 4390
+ 601 6997
+ 4385 5185
+ 6999 4390
+ 581 7000
* 6998 7001
+ 4395 5190
+ 7003 4385
+ 581 7004
+ 4390 5190
+ 7006 4385
+ 601 7007
* 7005 7008
+ 7002 7009
+ 6995 7010
* 5192 7011
* 6991 6988
* 6986 6993
+ 7013 7014
* 7005 7001
* 6998 7008
+ 7016 7017
+ 7015 7018
* 5187 7019
+ 7012 7020
* 6986 7001
* 6991 7008
+ 7022 7023
* 7005 6988
* 6998 6993
+ 7025 7026
+ 7024 7027
+ 7028 7010
* 5198 7029
* 6991 7001
* 6986 7008
+ 7031 7032
* 6998 6988
* 7005 6993
+ 7034 7035
+ 7033 7036
+ 7037 7018
* 5202 7038
+ 7030 7039
+ 7021 7040
+ 7041 391
* 5187 7011
* 5192 7019
+ 7043 7044
* 5202 7029
* 5198 7038
+ 7046 7047
+ 7045 7048
+ 7049 406
= 7042 7050
* 5192 7029
* 5187 7038
+ 7052 7053
* 5202 7011
* 5198 7019
+ 7055 7056
+ 7054 7057
+ 7058 7040
+ 7059 424
* 5187 7029
* 5192 7038
+ 7061 7062
* 5198 7011
* 5202 7019
+ 7064 7065
+ 7063 7066
+ 7067 7048
+ 7068 441
= 7060 7069
imp 7070 130
imp 7051 7071
imp 7072 130
* 0 5437
+ 7074 6684
+ 7075 6288
+ 6683 7076
+ 457 7077
v n52
* 73 5437
+ 7080 6678
+ 7081 6288
+ 7079 7082
+ 476 7083
= 7078 7084
+ 7074 6678
+ 6277 7086
+ 7087 6288
+ 5859 7088
+ 486 7089
+ 6283 7086
+ 7091 6288
+ 6281 7092
+ 496 7093
= 7090 7094
imp 7095 130
imp 7085 7096
imp 7097 130
+ 7086 6283
+ 6683 7099
+ 508 7100
+ 7086 6277
+ 7079 7102
+ 512 7103
= 7101 7104
+ 6288 7075
+ 7106 6283
+ 5859 7107
+ 518 7108
+ 6288 7081
+ 7110 6277
+ 6281 7111
+ 524 7112
= 7109 7113
imp 7114 130
imp 7105 7115
imp 7116 130
+ 7081 6277
+ 6683 7118
+ 543 7119
+ 7075 6283
+ 7079 7121
+ 553 7122
= 7120 7123
+ 6283 7081
+ 7125 6277
+ 5859 7126
+ 559 7127
+ 6277 7075
+ 7129 6283
+ 6281 7130
+ 565 7131
= 7128 7132
imp 7133 130
imp 7124 7134
imp 7135 130
+ 580 3270
+ 586 3791
= 7137 7138
+ 600 3261
= 596 7140
imp 7141 130
imp 7139 7142
imp 7143 130
imp 7144 834
imp 7145 130
imp 7146 130
imp 7136 7147
imp 7148 130
imp 7149 130
imp 7117 7150
imp 7151 130
imp 7152 130
imp 7098 7153
imp 7154 130
imp 7155 130
all 7156
imp 7157 130
imp 7158 130
all 7159
imp 7160 130
imp 7161 130
all 7162
imp 7163 130
imp 7164 130
all 7165
imp 7166 130
imp 7167 130
all 7168
imp 7169 130
imp 7170 130
all 7171
imp 7172 130
imp 7173 130
all 7174
imp 7175 130
imp 7176 130
all 7177
imp 7178 130
imp 7179 130
all 7180
imp 7181 130
imp 7182 130
all 7183
imp 7184 130
imp 7185 130
all 7186
imp 7187 130
imp 7188 130
all 7189
imp 7190 130
imp 7191 130
all 7192
imp 7193 130
imp 7194 130
all 7195
imp 7196 130
imp 7197 130
all 7198
imp 7199 130
imp 7200 130
all 7201
imp 7202 130
imp 7203 130
all 7204
imp 7205 130
imp 7206 130
all 7207
imp 7208 130
imp 7209 130
all 7210
imp 7211 130
imp 7212 130
all 7213
imp 7214 130
imp 7073 7215
imp 6984 7216
imp 6908 7217
imp 6888 7218
imp 6866 7219
all 7220
all 7221
all 7222
all 7223
all 7224
all 7225
all 7226
all 7227
+ 489 6470
+ 487 7229
+ 78 7230
+ 499 6470
+ 497 7232
+ 96 7233
= 7231 7234
+ 6460 468
+ 7236 6470
+ 461 7237
+ 109 7238
+ 6465 468
+ 7240 6470
+ 459 7241
+ 121 7242
= 7239 7243
imp 7244 130
imp 7235 7245
imp 7246 130
imp 7247 130
all 7248
imp 7249 130
imp 7250 130
all 7251
imp 7252 130
imp 7253 130
all 7254
imp 7255 130
imp 7256 130
all 7257
imp 7258 130
+ 150 466
+ 156 464
= 7260 7261
+ 160 581
+ 163 587
= 7263 7264
imp 7265 130
imp 7262 7266
imp 7267 130
imp 7268 130
all 7269
imp 7270 130
imp 7271 130
all 7272
imp 7273 130
imp 7274 130
all 7275
imp 7276 130
imp 7277 130
all 7278
imp 7279 130
imp 7280 130
+ 78 595
+ 96 601
= 7282 7283
imp 7284 192
imp 7285 130
imp 7286 130
all 7287
imp 7288 130
imp 7289 130
all 7290
imp 7291 130
imp 7292 130
all 7293
imp 7294 130
imp 7295 130
all 7296
imp 7297 130
* 601 601
+ 7299 6909
+ 7300 212
+ 7301 17
* 595 601
* 601 595
+ 7303 7304
+ 7305 220
+ 7306 69
= 7302 7307
* 601 189
+ 7309 6932
* 189 601
+ 7311 6934
+ 7310 7312
+ 7313 212
+ 7314 1
* 595 189
* 601 187
+ 7316 7317
* 187 601
* 189 595
+ 7319 7320
+ 7318 7321
+ 7322 220
+ 7323 5
= 7315 7324
imp 7325 130
imp 7308 7326
imp 7327 130
* 69 601
+ 7329 6948
+ 7330 251
+ 7331 253
* 17 601
+ 7333 6943
+ 7334 260
+ 7335 262
= 7332 7336
* 5 601
+ 7338 6961
+ 267 7339
+ 7340 251
+ 7341 273
* 1 601
+ 7343 6955
+ 277 7344
+ 7345 260
+ 7346 283
= 7342 7347
imp 7348 130
imp 7337 7349
imp 7350 130
imp 7351 130
imp 7328 7352
imp 7353 130
imp 7354 130
all 7355
imp 7356 130
imp 7357 130
all 7358
imp 7359 130
imp 7360 130
all 7361
imp 7362 130
imp 7363 130
all 7364
imp 7365 130
+ 5628 4813
+ 464 7367
+ 5618 4818
+ 464 7369
* 7368 7370
+ 5628 4818
+ 466 7372
+ 5623 4813
+ 466 7374
* 7373 7375
+ 7371 7376
+ 4823 5618
+ 7378 4818
+ 581 7379
+ 4813 5618
+ 7381 4818
+ 587 7382
* 7380 7383
+ 4823 5623
+ 7385 4813
+ 587 7386
+ 4818 5623
+ 7388 4813
+ 581 7389
* 7387 7390
+ 7384 7391
+ 7377 7392
* 5625 7393
* 7373 7370
* 7368 7375
+ 7395 7396
* 7387 7383
* 7380 7390
+ 7398 7399
+ 7397 7400
* 5620 7401
+ 7394 7402
* 7368 7383
* 7373 7390
+ 7404 7405
* 7387 7370
* 7380 7375
+ 7407 7408
+ 7406 7409
+ 7410 7392
* 5631 7411
* 7373 7383
* 7368 7390
+ 7413 7414
* 7380 7370
* 7387 7375
+ 7416 7417
+ 7415 7418
+ 7419 7400
* 5635 7420
+ 7412 7421
+ 7403 7422
+ 7423 391
* 5620 7393
* 5625 7401
+ 7425 7426
* 5635 7411
* 5631 7420
+ 7428 7429
+ 7427 7430
+ 7431 406
= 7424 7432
* 5625 7411
* 5620 7420
+ 7434 7435
* 5635 7393
* 5631 7401
+ 7437 7438
+ 7436 7439
+ 7440 7422
+ 7441 424
* 5620 7411
* 5625 7420
+ 7443 7444
* 5631 7393
* 5635 7401
+ 7446 7447
+ 7445 7448
+ 7449 7430
+ 7450 441
= 7442 7451
imp 7452 130
imp 7433 7453
imp 7454 130
* 0 5859
+ 7456 7080
+ 7457 6690
+ 7079 7458
+ 457 7459
v n53
* 73 5859
+ 7462 7074
+ 7463 6690
+ 7461 7464
+ 476 7465
= 7460 7466
+ 7456 7074
+ 6679 7468
+ 7469 6690
+ 6281 7470
+ 486 7471
+ 6685 7468
+ 7473 6690
+ 6683 7474
+ 496 7475
= 7472 7476
imp 7477 130
imp 7467 7478
imp 7479 130
+ 7468 6685
+ 7079 7481
+ 508 7482
+ 7468 6679
+ 7461 7484
+ 512 7485
= 7483 7486
+ 6690 7457
+ 7488 6685
+ 6281 7489
+ 518 7490
+ 6690 7463
+ 7492 6679
+ 6683 7493
+ 524 7494
= 7491 7495
imp 7496 130
imp 7487 7497
imp 7498 130
+ 7463 6679
+ 7079 7500
+ 543 7501
+ 7457 6685
+ 7461 7503
+ 553 7504
= 7502 7505
+ 6685 7463
+ 7507 6679
+ 6281 7508
+ 559 7509
+ 6679 7457
+ 7511 6685
+ 6683 7512
+ 565 7513
= 7510 7514
imp 7515 130
imp 7506 7516
imp 7517 130
+ 580 3791
+ 586 4211
= 7519 7520
imp 7521 604
imp 7522 130
imp 7523 834
imp 7524 130
imp 7525 130
imp 7518 7526
imp 7527 130
imp 7528 130
imp 7499 7529
imp 7530 130
imp 7531 130
imp 7480 7532
imp 7533 130
imp 7534 130
all 7535
imp 7536 130
imp 7537 130
all 7538
imp 7539 130
imp 7540 130
all 7541
imp 7542 130
imp 7543 130
all 7544
imp 7545 130
imp 7546 130
all 7547
imp 7548 130
imp 7549 130
all 7550
imp 7551 130
imp 7552 130
all 7553
imp 7554 130
imp 7555 130
all 7556
imp 7557 130
imp 7558 130
all 7559
imp 7560 130
imp 7561 130
all 7562
imp 7563 130
imp 7564 130
all 7565
imp 7566 130
imp 7567 130
all 7568
imp 7569 130
imp 7570 130
all 7571
imp 7572 130
imp 7573 130
all 7574
imp 7575 130
imp 7576 130
all 7577
imp 7578 130
imp 7579 130
all 7580
imp 7581 130
imp 7582 130
all 7583
imp 7584 130
imp 7585 130
all 7586
imp 7587 130
imp 7588 130
all 7589
imp 7590 130
imp 7591 130
all 7592
imp 7593 130
imp 7455 7594
imp 7366 7595
imp 7298 7596
imp 7281 7597
imp 7259 7598
all 7599
all 7600
all 7601
all 7602
all 7603
all 7604
all 7605
all 7606
all 7607
+ 479 498
+ 7609 6842
+ 497 7610
+ 78 7611
+ 462 465
+ 7613 6842
+ 458 7614
+ 96 7615
= 7612 7616
+ 6833 1784
+ 7618 6842
+ 459 7619
+ 109 7620
+ 6837 1784
+ 7622 6842
+ 487 7623
+ 121 7624
= 7621 7625
imp 7626 130
imp 7617 7627
imp 7628 130
imp 7629 130
all 7630
imp 7631 130
imp 7632 130
all 7633
imp 7634 130
imp 7635 130
all 7636
imp 7637 130
imp 7638 130
all 7639
imp 7640 130
+ 150 464
+ 156 461
= 7642 7643
+ 160 587
+ 163 466
= 7645 7646
imp 7647 130
imp 7644 7648
imp 7649 130
imp 7650 130
all 7651
imp 7652 130
imp 7653 130
all 7654
imp 7655 130
imp 7656 130
all 7657
imp 7658 130
imp 7659 130
all 7660
imp 7661 130
imp 7662 130
+ 96 581
= 183 7664
imp 7665 192
imp 7666 130
imp 7667 130
all 7668
imp 7669 130
imp 7670 130
all 7671
imp 7672 130
imp 7673 130
all 7674
imp 7675 130
imp 7676 130
all 7677
imp 7678 130
* 581 581
+ 7680 208
+ 7681 212
+ 7682 17
* 182 581
* 581 182
+ 7684 7685
+ 7686 220
+ 7687 69
= 7683 7688
* 581 189
+ 7690 225
* 189 581
+ 7692 228
+ 7691 7693
+ 7694 212
+ 7695 1
* 581 187
+ 233 7697
* 187 581
+ 7699 237
+ 7698 7700
+ 7701 220
+ 7702 5
= 7696 7703
imp 7704 130
imp 7689 7705
imp 7706 130
* 69 581
+ 7708 247
+ 7709 251
+ 7710 253
* 17 581
+ 7712 256
+ 7713 260
+ 7714 262
= 7711 7715
* 5 581
+ 7717 269
+ 267 7718
+ 7719 251
+ 7720 273
* 1 581
+ 7722 279
+ 277 7723
+ 7724 260
+ 7725 283
= 7721 7726
imp 7727 130
imp 7716 7728
imp 7729 130
imp 7730 130
imp 7707 7731
imp 7732 130
imp 7733 130
all 7734
imp 7735 130
imp 7736 130
all 7737
imp 7738 130
imp 7739 130
all 7740
imp 7741 130
imp 7742 130
all 7743
imp 7744 130
+ 6047 5185
+ 461 7746
+ 6037 5190
+ 461 7748
* 7747 7749
+ 6047 5190
+ 464 7751
+ 6042 5185
+ 464 7753
* 7752 7754
+ 7750 7755
+ 5195 6037
+ 7757 5190
+ 587 7758
+ 5185 6037
+ 7760 5190
+ 466 7761
* 7759 7762
+ 5195 6042
+ 7764 5185
+ 466 7765
+ 5190 6042
+ 7767 5185
+ 587 7768
* 7766 7769
+ 7763 7770
+ 7756 7771
* 6044 7772
* 7752 7749
* 7747 7754
+ 7774 7775
* 7766 7762
* 7759 7769
+ 7777 7778
+ 7776 7779
* 6039 7780
+ 7773 7781
* 7747 7762
* 7752 7769
+ 7783 7784
* 7766 7749
* 7759 7754
+ 7786 7787
+ 7785 7788
+ 7789 7771
* 6050 7790
* 7752 7762
* 7747 7769
+ 7792 7793
* 7759 7749
* 7766 7754
+ 7795 7796
+ 7794 7797
+ 7798 7779
* 6054 7799
+ 7791 7800
+ 7782 7801
+ 7802 391
* 6039 7772
* 6044 7780
+ 7804 7805
* 6054 7790
* 6050 7799
+ 7807 7808
+ 7806 7809
+ 7810 406
= 7803 7811
* 6044 7790
* 6039 7799
+ 7813 7814
* 6054 7772
* 6050 7780
+ 7816 7817
+ 7815 7818
+ 7819 7801
+ 7820 424
* 6039 7790
* 6044 7799
+ 7822 7823
* 6050 7772
* 6054 7780
+ 7825 7826
+ 7824 7827
+ 7828 7809
+ 7829 441
= 7821 7830
imp 7831 130
imp 7812 7832
imp 7833 130
* 0 6281
+ 7835 7462
+ 7836 7086
+ 7461 7837
+ 457 7838
v n54
* 73 6281
+ 7841 7456
+ 7842 7086
+ 7840 7843
+ 476 7844
= 7839 7845
+ 7835 7456
+ 7075 7847
+ 7848 7086
+ 6683 7849
+ 486 7850
+ 7081 7847
+ 7852 7086
+ 7079 7853
+ 496 7854
= 7851 7855
imp 7856 130
imp 7846 7857
imp 7858 130
+ 7847 7081
+ 7461 7860
+ 508 7861
+ 7847 7075
+ 7840 7863
+ 512 7864
= 7862 7865
+ 7086 7836
+ 7867 7081
+ 6683 7868
+ 518 7869
+ 7086 7842
+ 7871 7075
+ 7079 7872
+ 524 7873
= 7870 7874
imp 7875 130
imp 7866 7876
imp 7877 130
+ 7842 7075
+ 7461 7879
+ 543 7880
+ 7836 7081
+ 7840 7882
+ 553 7883
= 7881 7884
+ 7081 7842
+ 7886 7075
+ 6683 7887
+ 559 7888
+ 7075 7836
+ 7890 7081
+ 7079 7891
+ 565 7892
= 7889 7893
imp 7894 130
imp 7885 7895
imp 7896 130
+ 586 4638
= 582 7898
imp 7899 604
imp 7900 130
imp 7901 834
imp 7902 130
imp 7903 130
imp 7897 7904
imp 7905 130
imp 7906 130
imp 7878 7907
imp 7908 130
imp 7909 130
imp 7859 7910
imp 7911 130
imp 7912 130
all 7913
imp 7914 130
imp 7915 130
all 7916
imp 7917 130
imp 7918 130
all 7919
imp 7920 130
imp 7921 130
all 7922
imp 7923 130
imp 7924 130
all 7925
imp 7926 130
imp 7927 130
all 7928
imp 7929 130
imp 7930 130
all 7931
imp 7932 130
imp 7933 130
all 7934
imp 7935 130
imp 7936 130
all 7937
imp 7938 130
imp 7939 130
all 7940
imp 7941 130
imp 7942 130
all 7943
imp 7944 130
imp 7945 130
all 7946
imp 7947 130
imp 7948 130
all 7949
imp 7950 130
imp 7951 130
all 7952
imp 7953 130
imp 7954 130
all 7955
imp 7956 130
imp 7957 130
all 7958
imp 7959 130
imp 7960 130
all 7961
imp 7962 130
imp 7963 130
all 7964
imp 7965 130
imp 7966 130
all 7967
imp 7968 130
imp 7969 130
all 7970
imp 7971 130
imp 7834 7972
imp 7745 7973
imp 7679 7974
imp 7663 7975
imp 7641 7976
all 7977
all 7978
all 7979
all 7980
all 7981
all 7982
all 7983
all 7984
all 7985
all 7986
+ 78 470
+ 96 482
= 7988 7989
+ 109 493
+ 121 502
= 7991 7992
imp 7993 130
imp 7990 7994
imp 7995 130
imp 7996 130
all 7997
imp 7998 130
imp 7999 130
all 8000
imp 8001 130
imp 8002 130
all 8003
imp 8004 130
imp 8005 130
all 8006
imp 8007 130
+ 150 461
+ 156 459
= 8009 8010
+ 160 466
+ 163 464
= 8012 8013
imp 8014 130
imp 8011 8015
imp 8016 130
imp 8017 130
all 8018
imp 8019 130
imp 8020 130
all 8021
imp 8022 130
imp 8023 130
all 8024
imp 8025 130
imp 8026 130
all 8027
imp 8028 130
imp 8029 130
+ 6470 5618
+ 459 8031
+ 6460 5623
+ 459 8033
* 8032 8034
+ 6470 5623
+ 461 8036
+ 6465 5618
+ 461 8038
* 8037 8039
+ 8035 8040
+ 5628 6460
+ 8042 5623
+ 466 8043
+ 5618 6460
+ 8045 5623
+ 464 8046
* 8044 8047
+ 5628 6465
+ 8049 5618
+ 464 8050
+ 5623 6465
+ 8052 5618
+ 466 8053
* 8051 8054
+ 8048 8055
+ 8041 8056
* 6467 8057
* 8037 8034
* 8032 8039
+ 8059 8060
* 8051 8047
* 8044 8054
+ 8062 8063
+ 8061 8064
* 6462 8065
+ 8058 8066
* 8032 8047
* 8037 8054
+ 8068 8069
* 8051 8034
* 8044 8039
+ 8071 8072
+ 8070 8073
+ 8074 8056
* 6473 8075
* 8037 8047
* 8032 8054
+ 8077 8078
* 8044 8034
* 8051 8039
+ 8080 8081
+ 8079 8082
+ 8083 8064
* 6477 8084
+ 8076 8085
+ 8067 8086
+ 8087 391
* 6462 8057
* 6467 8065
+ 8089 8090
* 6477 8075
* 6473 8084
+ 8092 8093
+ 8091 8094
+ 8095 406
= 8088 8096
* 6467 8075
* 6462 8084
+ 8098 8099
* 6477 8057
* 6473 8065
+ 8101 8102
+ 8100 8103
+ 8104 8086
+ 8105 424
* 6462 8075
* 6467 8084
+ 8107 8108
* 6473 8057
* 6477 8065
+ 8110 8111
+ 8109 8112
+ 8113 8094
+ 8114 441
= 8106 8115
imp 8116 130
imp 8097 8117
imp 8118 130
* 0 6683
+ 8120 7841
+ 8121 7468
+ 7840 8122
+ 457 8123
v n55
* 73 6683
+ 8126 7835
+ 8127 7468
+ 8125 8128
+ 476 8129
= 8124 8130
+ 8120 7835
+ 7457 8132
+ 8133 7468
+ 7079 8134
+ 486 8135
+ 7463 8132
+ 8137 7468
+ 7461 8138
+ 496 8139
= 8136 8140
imp 8141 130
imp 8131 8142
imp 8143 130
+ 8132 7463
+ 7840 8145
+ 508 8146
+ 8132 7457
+ 8125 8148
+ 512 8149
= 8147 8150
+ 7468 8121
+ 8152 7463
+ 7079 8153
+ 518 8154
+ 7468 8127
+ 8156 7457
+ 7461 8157
+ 524 8158
= 8155 8159
imp 8160 130
imp 8151 8161
imp 8162 130
+ 8127 7457
+ 7840 8164
+ 543 8165
+ 8121 7463
+ 8125 8167
+ 553 8168
= 8166 8169
+ 7463 8127
+ 8171 7457
+ 7079 8172
+ 559 8173
+ 7457 8121
+ 8175 7463
+ 7461 8176
+ 565 8177
= 8174 8178
imp 8179 130
imp 8170 8180
imp 8181 130
imp 8182 837
imp 8183 130
imp 8184 130
imp 8163 8185
imp 8186 130
imp 8187 130
imp 8144 8188
imp 8189 130
imp 8190 130
all 8191
imp 8192 130
imp 8193 130
all 8194
imp 8195 130
imp 8196 130
all 8197
imp 8198 130
imp 8199 130
all 8200
imp 8201 130
imp 8202 130
all 8203
imp 8204 130
imp 8205 130
all 8206
imp 8207 130
imp 8208 130
all 8209
imp 8210 130
imp 8211 130
all 8212
imp 8213 130
imp 8214 130
all 8215
imp 8216 130
imp 8217 130
all 8218
imp 8219 130
imp 8220 130
all 8221
imp 8222 130
imp 8223 130
all 8224
imp 8225 130
imp 8226 130
all 8227
imp 8228 130
imp 8229 130
all 8230
imp 8231 130
imp 8232 130
all 8233
imp 8234 130
imp 8235 130
all 8236
imp 8237 130
imp 8238 130
all 8239
imp 8240 130
imp 8241 130
all 8242
imp 8243 130
imp 8244 130
all 8245
imp 8246 130
imp 8247 130
all 8248
imp 8249 130
imp 8119 8250
imp 303 8251
imp 206 8252
imp 8030 8253
imp 8008 8254
all 8255
all 8256
all 8257
all 8258
all 8259
all 8260
all 8261
all 8262
all 8263
all 8264
all 8265
+ 1773 478
+ 479 88
+ 8267 8268
+ 477 8269
+ 78 8270
+ 3278 460
+ 8272 8268
+ 1735 8273
+ 96 8274
= 8271 8275
+ 479 111
+ 8277 1774
+ 8278 8268
+ 497 8279
+ 109 8280
+ 462 88
+ 8282 1774
+ 8283 8268
+ 458 8284
+ 121 8285
= 8281 8286
imp 8287 130
imp 8276 8288
imp 8289 130
imp 8290 130
all 8291
imp 8292 130
imp 8293 130
all 8294
imp 8295 130
imp 8296 130
all 8297
imp 8298 130
imp 8299 130
all 8300
imp 8301 130
+ 150 459
+ 156 487
= 8303 8304
+ 163 461
= 161 8306
imp 8307 130
imp 8305 8308
imp 8309 130
imp 8310 130
all 8311
imp 8312 130
imp 8313 130
all 8314
imp 8315 130
imp 8316 130
all 8317
imp 8318 130
imp 8319 130
all 8320
imp 8321 130
imp 8322 130
+ 6036 308
+ 6837 8324
+ 487 8325
+ 6036 314
+ 6842 8327
+ 487 8328
+ 6041 308
+ 6833 8330
+ 487 8331
* 8329 8332
+ 6842 8330
+ 459 8334
+ 6837 8327
+ 459 8336
* 8335 8337
+ 8333 8338
+ 8324 6833
+ 8340 8330
+ 464 8341
+ 8327 6833
+ 8343 8330
+ 461 8344
* 8342 8345
+ 8324 6837
+ 8347 8327
+ 461 8348
+ 8330 6837
+ 8350 8327
+ 464 8351
* 8349 8352
+ 8346 8353
+ 8339 8354
* 8326 8355
+ 6833 8324
+ 459 8357
* 8335 8332
* 8329 8337
+ 8359 8360
* 8349 8345
* 8342 8352
+ 8362 8363
+ 8361 8364
* 8358 8365
+ 8356 8366
+ 8327 6842
+ 8368 8324
+ 464 8369
* 8329 8345
* 8335 8352
+ 8371 8372
* 8349 8332
* 8342 8337
+ 8374 8375
+ 8373 8376
+ 8377 8354
* 8370 8378
+ 8330 6842
+ 8380 8324
+ 461 8381
* 8335 8345
* 8329 8352
+ 8383 8384
* 8342 8332
* 8349 8337
+ 8386 8387
+ 8385 8388
+ 8389 8364
* 8382 8390
+ 8379 8391
+ 8367 8392
+ 8393 391
* 8358 8355
* 8326 8365
+ 8395 8396
* 8382 8378
* 8370 8390
+ 8398 8399
+ 8397 8400
+ 8401 406
= 8394 8402
* 8326 8378
* 8358 8390
+ 8404 8405
* 8382 8355
* 8370 8365
+ 8407 8408
+ 8406 8409
+ 8410 8392
+ 8411 424
* 8358 8378
* 8326 8390
+ 8413 8414
* 8370 8355
* 8382 8365
+ 8416 8417
+ 8415 8418
+ 8419 8400
+ 8420 441
= 8412 8421
imp 8422 130
imp 8403 8423
imp 8424 130
* 0 7079
+ 8426 8126
+ 7835 467
+ 8427 8428
+ 8125 8429
+ 457 8430
v n56
* 73 7079
+ 8433 8120
+ 8434 8428
+ 8432 8435
+ 476 8436
= 8431 8437
+ 7835 488
+ 8426 8120
+ 8439 8440
+ 8441 8428
+ 7461 8442
+ 486 8443
+ 7841 467
+ 8445 8440
+ 8446 8428
+ 7840 8447
+ 496 8448
= 8444 8449
imp 8450 130
imp 8438 8451
imp 8452 130
+ 8440 8445
+ 8125 8454
+ 508 8455
+ 8440 8439
+ 8432 8457
+ 512 8458
= 8456 8459
+ 8428 8427
+ 8461 8445
+ 7461 8462
+ 518 8463
+ 8428 8434
+ 8465 8439
+ 7840 8466
+ 524 8467
= 8464 8468
imp 8469 130
imp 8460 8470
imp 8471 130
+ 8434 8439
+ 8125 8473
+ 543 8474
+ 8427 8445
+ 8432 8476
+ 553 8477
= 8475 8478
+ 8445 8434
+ 8480 8439
+ 7461 8481
+ 559 8482
+ 8439 8427
+ 8484 8445
+ 7840 8485
+ 565 8486
= 8483 8487
imp 8488 130
imp 8479 8489
imp 8490 130
imp 8491 837
imp 8492 130
imp 8493 130
imp 8472 8494
imp 8495 130
imp 8496 130
imp 8453 8497
imp 8498 130
imp 8499 130
all 8500
imp 8501 130
imp 8502 130
all 8503
imp 8504 130
imp 8505 130
all 8506
imp 8507 130
imp 8508 130
all 8509
imp 8510 130
imp 8511 130
all 8512
imp 8513 130
imp 8514 130
all 8515
imp 8516 130
imp 8517 130
all 8518
imp 8519 130
imp 8520 130
all 8521
imp 8522 130
imp 8523 130
all 8524
imp 8525 130
imp 8526 130
all 8527
imp 8528 130
imp 8529 130
all 8530
imp 8531 130
imp 8532 130
all 8533
imp 8534 130
imp 8535 130
all 8536
imp 8537 130
imp 8538 130
all 8539
imp 8540 130
imp 8541 130
all 8542
imp 8543 130
imp 8544 130
all 8545
imp 8546 130
imp 8547 130
all 8548
imp 8549 130
imp 8550 130
all 8551
imp 8552 130
imp 8553 130
all 8554
imp 8555 130
imp 8556 130
all 8557
imp 8558 130
imp 8425 8559
imp 303 8560
imp 206 8561
imp 8323 8562
imp 8302 8563
all 8564
all 8565
all 8566
all 8567
all 8568
all 8569
all 8570
all 8571
all 8572
all 8573
all 8574
all 8575
+ 3279 89
+ 1735 8577
+ 78 8578
+ 3287 89
+ 3285 8580
+ 96 8581
= 8579 8582
+ 112 3266
+ 8584 89
+ 458 8585
+ 109 8586
+ 124 3266
+ 8588 89
+ 477 8589
+ 121 8590
= 8587 8591
imp 8592 130
imp 8583 8593
imp 8594 130
imp 8595 130
all 8596
imp 8597 130
imp 8598 130
all 8599
imp 8600 130
imp 8601 130
all 8602
imp 8603 130
imp 8604 130
all 8605
imp 8606 130
+ 150 487
+ 156 497
= 8608 8609
imp 8610 166
imp 8611 130
imp 8612 130
all 8613
imp 8614 130
imp 8615 130
all 8616
imp 8617 130
imp 8618 130
all 8619
imp 8620 130
imp 8621 130
all 8622
imp 8623 130
imp 8624 130
+ 499 309
+ 497 8626
+ 468 315
+ 497 8628
+ 489 321
+ 497 8630
* 8629 8631
+ 468 321
+ 487 8633
+ 499 315
+ 487 8635
* 8634 8636
+ 8632 8637
+ 309 489
+ 8639 321
+ 461 8640
+ 315 489
+ 8642 321
+ 459 8643
* 8641 8644
+ 309 499
+ 8646 315
+ 459 8647
+ 321 499
+ 8649 315
+ 461 8650
* 8648 8651
+ 8645 8652
+ 8638 8653
* 8627 8654
+ 489 309
+ 487 8656
* 8634 8631
* 8629 8636
+ 8658 8659
* 8648 8644
* 8641 8651
+ 8661 8662
+ 8660 8663
* 8657 8664
+ 8655 8665
+ 315 468
+ 8667 309
+ 461 8668
* 8629 8644
* 8634 8651
+ 8670 8671
* 8648 8631
* 8641 8636
+ 8673 8674
+ 8672 8675
+ 8676 8653
* 8669 8677
+ 321 468
+ 8679 309
+ 459 8680
* 8634 8644
* 8629 8651
+ 8682 8683
* 8641 8631
* 8648 8636
+ 8685 8686
+ 8684 8687
+ 8688 8663
* 8681 8689
+ 8678 8690
+ 8666 8691
+ 8692 391
* 8657 8654
* 8627 8664
+ 8694 8695
* 8681 8677
* 8669 8689
+ 8697 8698
+ 8696 8699
+ 8700 406
= 8693 8701
* 8627 8677
* 8657 8689
+ 8703 8704
* 8681 8654
* 8669 8664
+ 8706 8707
+ 8705 8708
+ 8709 8691
+ 8710 424
* 8657 8677
* 8627 8689
+ 8712 8713
* 8669 8654
* 8681 8664
+ 8715 8716
+ 8714 8717
+ 8718 8699
+ 8719 441
= 8711 8720
imp 8721 130
imp 8702 8722
imp 8723 130
* 0 7461
+ 8725 8433
+ 8726 468
+ 8432 8727
+ 457 8728
v n57
* 73 7461
+ 8731 8426
+ 8732 468
+ 8730 8733
+ 476 8734
= 8729 8735
+ 8725 8426
+ 489 8737
+ 8738 468
+ 7840 8739
+ 486 8740
+ 499 8737
+ 8742 468
+ 8125 8743
+ 496 8744
= 8741 8745
imp 8746 130
imp 8736 8747
imp 8748 130
+ 8737 499
+ 8432 8750
+ 508 8751
+ 8737 489
+ 8730 8753
+ 512 8754
= 8752 8755
+ 468 8726
+ 8757 499
+ 7840 8758
+ 518 8759
+ 468 8732
+ 8761 489
+ 8125 8762
+ 524 8763
= 8760 8764
imp 8765 130
imp 8756 8766
imp 8767 130
+ 8732 489
+ 8432 8769
+ 543 8770
+ 8726 499
+ 8730 8772
+ 553 8773
= 8771 8774
+ 499 8732
+ 8776 489
+ 7840 8777
+ 559 8778
+ 489 8726
+ 8780 499
+ 8125 8781
+ 565 8782
= 8779 8783
imp 8784 130
imp 8775 8785
imp 8786 130
imp 8787 837
imp 8788 130
imp 8789 130
imp 8768 8790
imp 8791 130
imp 8792 130
imp 8749 8793
imp 8794 130
imp 8795 130
all 8796
imp 8797 130
imp 8798 130
all 8799
imp 8800 130
imp 8801 130
all 8802
imp 8803 130
imp 8804 130
all 8805
imp 8806 130
imp 8807 130
all 8808
imp 8809 130
imp 8810 130
all 8811
imp 8812 130
imp 8813 130
all 8814
imp 8815 130
imp 8816 130
all 8817
imp 8818 130
imp 8819 130
all 8820
imp 8821 130
imp 8822 130
all 8823
imp 8824 130
imp 8825 130
all 8826
imp 8827 130
imp 8828 130
all 8829
imp 8830 130
imp 8831 130
all 8832
imp 8833 130
imp 8834 130
all 8835
imp 8836 130
imp 8837 130
all 8838
imp 8839 130
imp 8840 130
all 8841
imp 8842 130
imp 8843 130
all 8844
imp 8845 130
imp 8846 130
all 8847
imp 8848 130
imp 8849 130
all 8850
imp 8851 130
imp 8852 130
all 8853
imp 8854 130
imp 8724 8855
imp 303 8856
imp 206 8857
imp 8625 8858
imp 8607 8859
all 8860
all 8861
all 8862
all 8863
all 8864
all 8865
all 8866
all 8867
all 8868
all 8869
all 8870
all 8871
all 8872
+ 3272 83
+ 8874 89
+ 3285 8875
+ 78 8876
+ 3263 99
+ 8878 89
+ 3261 8879
+ 96 8880
= 8877 8881
+ 3272 99
+ 112 8883
+ 8884 89
+ 477 8885
+ 109 8886
+ 124 8883
+ 8888 89
+ 1735 8889
+ 121 8890
= 8887 8891
imp 8892 130
imp 8882 8893
imp 8894 130
imp 8895 130
all 8896
imp 8897 130
imp 8898 130
all 8899
imp 8900 130
imp 8901 130
all 8902
imp 8903 130
imp 8904 130
all 8905
imp 8906 130
+ 156 458
= 151 8908
imp 8909 166
imp 8910 130
imp 8911 130
all 8912
imp 8913 130
imp 8914 130
all 8915
imp 8916 130
imp 8917 130
all 8918
imp 8919 130
imp 8920 130
all 8921
imp 8922 130
imp 8923 130
+ 462 305
+ 8925 309
+ 458 8926
+ 479 305
+ 8928 315
+ 458 8929
+ 479 318
+ 8931 321
+ 458 8932
* 8930 8933
+ 8928 321
+ 497 8935
+ 8925 315
+ 497 8937
* 8936 8938
+ 8934 8939
+ 309 8931
+ 8941 321
+ 459 8942
+ 315 8931
+ 8944 321
+ 487 8945
* 8943 8946
+ 309 8925
+ 8948 315
+ 487 8949
+ 321 8925
+ 8951 315
+ 459 8952
* 8950 8953
+ 8947 8954
+ 8940 8955
* 8927 8956
+ 8931 309
+ 497 8958
* 8936 8933
* 8930 8938
+ 8960 8961
* 8950 8946
* 8943 8953
+ 8963 8964
+ 8962 8965
* 8959 8966
+ 8957 8967
+ 315 8928
+ 8969 309
+ 459 8970
* 8930 8946
* 8936 8953
+ 8972 8973
* 8950 8933
* 8943 8938
+ 8975 8976
+ 8974 8977
+ 8978 8955
* 8971 8979
+ 321 8928
+ 8981 309
+ 487 8982
* 8936 8946
* 8930 8953
+ 8984 8985
* 8943 8933
* 8950 8938
+ 8987 8988
+ 8986 8989
+ 8990 8965
* 8983 8991
+ 8980 8992
+ 8968 8993
+ 8994 391
* 8959 8956
* 8927 8966
+ 8996 8997
* 8983 8979
* 8971 8991
+ 8999 9000
+ 8998 9001
+ 9002 406
= 8995 9003
* 8927 8979
* 8959 8991
+ 9005 9006
* 8983 8956
* 8971 8966
+ 9008 9009
+ 9007 9010
+ 9011 8993
+ 9012 424
* 8959 8979
* 8927 8991
+ 9014 9015
* 8971 8956
* 8983 8966
+ 9017 9018
+ 9016 9019
+ 9020 9001
+ 9021 441
= 9013 9022
imp 9023 130
imp 9004 9024
imp 9025 130
* 0 7840
+ 9027 462
+ 9028 468
+ 8730 9029
+ 457 9030
v n58
* 73 7840
+ 9033 479
+ 9034 468
+ 9032 9035
+ 476 9036
= 9031 9037
+ 9027 479
+ 489 9039
+ 9040 468
+ 8125 9041
+ 486 9042
+ 499 9039
+ 9044 468
+ 8432 9045
+ 496 9046
= 9043 9047
imp 9048 130
imp 9038 9049
imp 9050 130
+ 9039 499
+ 8730 9052
+ 508 9053
+ 9039 489
+ 9032 9055
+ 512 9056
= 9054 9057
+ 468 9028
+ 9059 499
+ 8125 9060
+ 518 9061
+ 468 9034
+ 9063 489
+ 8432 9064
+ 524 9065
= 9062 9066
imp 9067 130
imp 9058 9068
imp 9069 130
+ 9034 489
+ 8730 9071
+ 543 9072
+ 9028 499
+ 9032 9074
+ 553 9075
= 9073 9076
+ 499 9034
+ 9078 489
+ 8125 9079
+ 559 9080
+ 489 9028
+ 9082 499
+ 8432 9083
+ 565 9084
= 9081 9085
imp 9086 130
imp 9077 9087
imp 9088 130
imp 9089 837
imp 9090 130
imp 9091 130
imp 9070 9092
imp 9093 130
imp 9094 130
imp 9051 9095
imp 9096 130
imp 9097 130
all 9098
imp 9099 130
imp 9100 130
all 9101
imp 9102 130
imp 9103 130
all 9104
imp 9105 130
imp 9106 130
all 9107
imp 9108 130
imp 9109 130
all 9110
imp 9111 130
imp 9112 130
all 9113
imp 9114 130
imp 9115 130
all 9116
imp 9117 130
imp 9118 130
all 9119
imp 9120 130
imp 9121 130
all 9122
imp 9123 130
imp 9124 130
all 9125
imp 9126 130
imp 9127 130
all 9128
imp 9129 130
imp 9130 130
all 9131
imp 9132 130
imp 9133 130
all 9134
imp 9135 130
imp 9136 130
all 9137
imp 9138 130
imp 9139 130
all 9140
imp 9141 130
imp 9142 130
all 9143
imp 9144 130
imp 9145 130
all 9146
imp 9147 130
imp 9148 130
all 9149
imp 9150 130
imp 9151 130
all 9152
imp 9153 130
imp 9154 130
all 9155
imp 9156 130
imp 9026 9157
imp 303 9158
imp 206 9159
imp 8924 9160
imp 8907 9161
all 9162
all 9163
all 9164
all 9165
all 9166
all 9167
all 9168
all 9169
all 9170
all 9171
all 9172
all 9173
all 9174
all 9175
+ 3261 90
+ 78 9177
+ 3270 101
+ 96 9179
= 9178 9180
+ 1735 115
+ 109 9182
+ 3285 126
+ 121 9184
= 9183 9185
imp 9186 130
imp 9181 9187
imp 9188 130
imp 9189 130
all 9190
imp 9191 130
imp 9192 130
all 9193
imp 9194 130
imp 9195 130
all 9196
imp 9197 130
imp 9198 130
all 9199
imp 9200 130
+ 477 310
+ 477 316
+ 477 322
* 9203 9204
+ 458 325
+ 458 327
* 9206 9207
+ 9205 9208
+ 487 332
+ 497 335
* 9210 9211
+ 497 339
+ 487 342
* 9213 9214
+ 9212 9215
+ 9209 9216
* 9202 9217
+ 458 348
* 9206 9204
* 9203 9207
+ 9220 9221
* 9213 9211
* 9210 9214
+ 9223 9224
+ 9222 9225
* 9219 9226
+ 9218 9227
+ 487 360
* 9203 9211
* 9206 9214
+ 9230 9231
* 9213 9204
* 9210 9207
+ 9233 9234
+ 9232 9235
+ 9236 9216
* 9229 9237
+ 497 372
* 9206 9211
* 9203 9214
+ 9240 9241
* 9210 9204
* 9213 9207
+ 9243 9244
+ 9242 9245
+ 9246 9225
* 9239 9247
+ 9238 9248
+ 9228 9249
+ 9250 391
* 9219 9217
* 9202 9226
+ 9252 9253
* 9239 9237
* 9229 9247
+ 9255 9256
+ 9254 9257
+ 9258 406
= 9251 9259
* 9202 9237
* 9219 9247
+ 9261 9262
* 9239 9217
* 9229 9226
+ 9264 9265
+ 9263 9266
+ 9267 9249
+ 9268 424
* 9219 9237
* 9202 9247
+ 9270 9271
* 9229 9217
* 9239 9226
+ 9273 9274
+ 9272 9275
+ 9276 9257
+ 9277 441
= 9269 9278
imp 9279 130
imp 9260 9280
imp 9281 130
+ 9032 469
+ 457 9283
v n59
+ 9285 481
+ 476 9286
= 9284 9287
+ 8432 492
+ 486 9289
+ 8730 501
+ 496 9291
= 9290 9292
imp 9293 130
imp 9288 9294
imp 9295 130
+ 9032 509
+ 508 9297
+ 9285 513
+ 512 9299
= 9298 9300
+ 8432 520
+ 518 9302
+ 8730 526
+ 524 9304
= 9303 9305
imp 9306 130
imp 9301 9307
imp 9308 130
+ 9032 544
+ 543 9310
+ 9285 554
+ 553 9312
= 9311 9313
+ 8432 561
+ 559 9315
+ 8730 567
+ 565 9317
= 9316 9318
imp 9319 130
imp 9314 9320
imp 9321 130
imp 9322 837
imp 9323 130
imp 9324 130
imp 9309 9325
imp 9326 130
imp 9327 130
imp 9296 9328
imp 9329 130
imp 9330 130
all 9331
imp 9332 130
imp 9333 130
all 9334
imp 9335 130
imp 9336 130
all 9337
imp 9338 130
imp 9339 130
all 9340
imp 9341 130
imp 9342 130
all 9343
imp 9344 130
imp 9345 130
all 9346
imp 9347 130
imp 9348 130
all 9349
imp 9350 130
imp 9351 130
all 9352
imp 9353 130
imp 9354 130
all 9355
imp 9356 130
imp 9357 130
all 9358
imp 9359 130
imp 9360 130
all 9361
imp 9362 130
imp 9363 130
all 9364
imp 9365 130
imp 9366 130
all 9367
imp 9368 130
imp 9369 130
all 9370
imp 9371 130
imp 9372 130
all 9373
imp 9374 130
imp 9375 130
all 9376
imp 9377 130
imp 9378 130
all 9379
imp 9380 130
imp 9381 130
all 9382
imp 9383 130
imp 9384 130
all 9385
imp 9386 130
imp 9387 130
all 9388
imp 9389 130
imp 9282 9390
imp 303 9391
imp 206 9392
imp 181 9393
imp 9201 9394
all 9395
all 9396
all 9397
all 9398
all 9399
all 9400
all 9401
all 9402
all 9403
all 9404
all 9405
all 9406
all 9407
all 9408
all 9409
+ 3270 90
+ 78 9411
+ 3791 101
+ 96 9413
= 9412 9414
+ 3261 126
+ 121 9416
= 117 9417
imp 9418 130
imp 9415 9419
imp 9420 130
imp 9421 130
all 9422
imp 9423 130
imp 9424 130
all 9425
imp 9426 130
imp 9427 130
all 9428
imp 9429 130
imp 9430 130
all 9431
imp 9432 130
+ 1735 310
+ 1735 316
+ 1735 322
* 9435 9436
+ 477 325
+ 477 327
* 9438 9439
+ 9437 9440
+ 458 335
* 333 9442
+ 458 339
* 9444 343
+ 9443 9445
+ 9441 9446
* 9434 9447
+ 477 348
* 9438 9436
* 9435 9439
+ 9450 9451
* 9444 9442
+ 9453 354
+ 9452 9454
* 9449 9455
+ 9448 9456
* 9435 9442
* 9438 343
+ 9458 9459
* 9444 9436
* 333 9439
+ 9461 9462
+ 9460 9463
+ 9464 9446
* 361 9465
+ 458 372
* 9438 9442
* 9435 343
+ 9468 9469
* 333 9436
* 9444 9439
+ 9471 9472
+ 9470 9473
+ 9474 9454
* 9467 9475
+ 9466 9476
+ 9457 9477
+ 9478 391
* 9449 9447
* 9434 9455
+ 9480 9481
* 9467 9465
* 361 9475
+ 9483 9484
+ 9482 9485
+ 9486 406
= 9479 9487
* 9434 9465
* 9449 9475
+ 9489 9490
* 9467 9447
* 361 9455
+ 9492 9493
+ 9491 9494
+ 9495 9477
+ 9496 424
* 9449 9465
* 9434 9475
+ 9498 9499
* 361 9447
* 9467 9455
+ 9501 9502
+ 9500 9503
+ 9504 9485
+ 9505 441
= 9497 9506
imp 9507 130
imp 9488 9508
imp 9509 130
+ 9285 469
+ 457 9511
v n60
+ 9513 481
+ 476 9514
= 9512 9515
+ 9032 501
+ 496 9517
= 494 9518
imp 9519 130
imp 9516 9520
imp 9521 130
+ 9285 509
+ 508 9523
+ 9513 513
+ 512 9525
= 9524 9526
+ 9032 526
+ 524 9528
= 522 9529
imp 9530 130
imp 9527 9531
imp 9532 130
+ 9285 544
+ 543 9534
+ 9513 554
+ 553 9536
= 9535 9537
+ 9032 567
+ 565 9539
= 563 9540
imp 9541 130
imp 9538 9542
imp 9543 130
imp 9544 837
imp 9545 130
imp 9546 130
imp 9533 9547
imp 9548 130
imp 9549 130
imp 9522 9550
imp 9551 130
imp 9552 130
all 9553
imp 9554 130
imp 9555 130
all 9556
imp 9557 130
imp 9558 130
all 9559
imp 9560 130
imp 9561 130
all 9562
imp 9563 130
imp 9564 130
all 9565
imp 9566 130
imp 9567 130
all 9568
imp 9569 130
imp 9570 130
all 9571
imp 9572 130
imp 9573 130
all 9574
imp 9575 130
imp 9576 130
all 9577
imp 9578 130
imp 9579 130
all 9580
imp 9581 130
imp 9582 130
all 9583
imp 9584 130
imp 9585 130
all 9586
imp 9587 130
imp 9588 130
all 9589
imp 9590 130
imp 9591 130
all 9592
imp 9593 130
imp 9594 130
all 9595
imp 9596 130
imp 9597 130
all 9598
imp 9599 130
imp 9600 130
all 9601
imp 9602 130
imp 9603 130
all 9604
imp 9605 130
imp 9606 130
all 9607
imp 9608 130
imp 9609 130
all 9610
imp 9611 130
imp 9510 9612
imp 303 9613
imp 206 9614
imp 181 9615
imp 9433 9616
all 9617
all 9618
all 9619
all 9620
all 9621
all 9622
all 9623
all 9624
all 9625
all 9626
all 9627
all 9628
all 9629
all 9630
all 9631
all 9632
+ 3791 90
+ 78 9634
+ 4211 101
+ 96 9636
= 9635 9637
imp 9638 131
imp 9639 130
imp 9640 130
all 9641
imp 9642 130
imp 9643 130
all 9644
imp 9645 130
imp 9646 130
all 9647
imp 9648 130
imp 9649 130
all 9650
imp 9651 130
+ 3285 310
+ 3285 316
+ 3285 322
* 9654 9655
+ 1735 325
+ 1735 327
* 9657 9658
+ 9656 9659
+ 9660 345
* 9653 9661
+ 1735 348
* 9657 9655
* 9654 9658
+ 9664 9665
+ 9666 355
* 9663 9667
+ 9662 9668
* 9654 336
* 9657 343
+ 9670 9671
* 340 9655
* 333 9658
+ 9673 9674
+ 9672 9675
+ 9676 345
* 361 9677
* 9657 336
* 9654 343
+ 9679 9680
* 333 9655
* 340 9658
+ 9682 9683
+ 9681 9684
+ 9685 355
* 373 9686
+ 9678 9687
+ 9669 9688
+ 9689 391
* 9663 9661
* 9653 9667
+ 9691 9692
* 373 9677
* 361 9686
+ 9694 9695
+ 9693 9696
+ 9697 406
= 9690 9698
* 9653 9677
* 9663 9686
+ 9700 9701
* 373 9661
* 361 9667
+ 9703 9704
+ 9702 9705
+ 9706 9688
+ 9707 424
* 9663 9677
* 9653 9686
+ 9709 9710
* 361 9661
* 373 9667
+ 9712 9713
+ 9711 9714
+ 9715 9696
+ 9716 441
= 9708 9717
imp 9718 130
imp 9699 9719
imp 9720 130
+ 9513 469
+ 457 9722
v n61
+ 9724 481
+ 476 9725
= 9723 9726
imp 9727 505
imp 9728 130
+ 9513 509
+ 508 9730
+ 9724 513
+ 512 9732
= 9731 9733
imp 9734 530
imp 9735 130
+ 9513 544
+ 543 9737
+ 9724 554
+ 553 9739
= 9738 9740
imp 9741 571
imp 9742 130
imp 9743 837
imp 9744 130
imp 9745 130
imp 9736 9746
imp 9747 130
imp 9748 130
imp 9729 9749
imp 9750 130
imp 9751 130
all 9752
imp 9753 130
imp 9754 130
all 9755
imp 9756 130
imp 9757 130
all 9758
imp 9759 130
imp 9760 130
all 9761
imp 9762 130
imp 9763 130
all 9764
imp 9765 130
imp 9766 130
all 9767
imp 9768 130
imp 9769 130
all 9770
imp 9771 130
imp 9772 130
all 9773
imp 9774 130
imp 9775 130
all 9776
imp 9777 130
imp 9778 130
all 9779
imp 9780 130
imp 9781 130
all 9782
imp 9783 130
imp 9784 130
all 9785
imp 9786 130
imp 9787 130
all 9788
imp 9789 130
imp 9790 130
all 9791
imp 9792 130
imp 9793 130
all 9794
imp 9795 130
imp 9796 130
all 9797
imp 9798 130
imp 9799 130
all 9800
imp 9801 130
imp 9802 130
all 9803
imp 9804 130
imp 9805 130
all 9806
imp 9807 130
imp 9808 130
all 9809
imp 9810 130
imp 9721 9811
imp 303 9812
imp 206 9813
imp 181 9814
imp 9652 9815
all 9816
all 9817
all 9818
all 9819
all 9820
all 9821
all 9822
all 9823
all 9824
all 9825
all 9826
all 9827
all 9828
all 9829
all 9830
all 9831
all 9832
+ 4638 101
+ 96 9834
= 92 9835
imp 9836 131
imp 9837 130
imp 9838 130
all 9839
imp 9840 130
imp 9841 130
all 9842
imp 9843 130
imp 9844 130
all 9845
imp 9846 130
imp 9847 130
all 9848
imp 9849 130
+ 3261 310
+ 3261 316
+ 3261 322
* 9852 9853
+ 9854 329
+ 9855 345
* 9851 9856
* 326 9853
* 9852 328
+ 9858 9859
+ 9860 355
* 349 9861
+ 9857 9862
* 9852 336
+ 9864 363
* 340 9853
+ 9866 366
+ 9865 9867
+ 9868 345
* 361 9869
* 9852 343
+ 374 9871
* 333 9853
+ 9873 378
+ 9872 9874
+ 9875 355
* 373 9876
+ 9870 9877
+ 9863 9878
+ 9879 391
* 349 9856
* 9851 9861
+ 9881 9882
* 373 9869
* 361 9876
+ 9884 9885
+ 9883 9886
+ 9887 406
= 9880 9888
* 9851 9869
* 349 9876
+ 9890 9891
* 373 9856
* 361 9861
+ 9893 9894
+ 9892 9895
+ 9896 9878
+ 9897 424
* 349 9869
* 9851 9876
+ 9899 9900
* 361 9856
* 373 9861
+ 9902 9903
+ 9901 9904
+ 9905 9886
+ 9906 441
= 9898 9907
imp 9908 130
imp 9889 9909
imp 9910 130
v n62
+ 9912 481
+ 476 9913
= 471 9914
imp 9915 505
imp 9916 130
+ 9912 513
+ 512 9918
= 511 9919
imp 9920 530
imp 9921 130
+ 9912 554
+ 553 9923
= 546 9924
imp 9925 571
imp 9926 130
imp 9927 837
imp 9928 130
imp 9929 130
imp 9922 9930
imp 9931 130
imp 9932 130
imp 9917 9933
imp 9934 130
imp 9935 130
all 9936
imp 9937 130
imp 9938 130
all 9939
imp 9940 130
imp 9941 130
all 9942
imp 9943 130
imp 9944 130
all 9945
imp 9946 130
imp 9947 130
all 9948
imp 9949 130
imp 9950 130
all 9951
imp 9952 130
imp 9953 130
all 9954
imp 9955 130
imp 9956 130
all 9957
imp 9958 130
imp 9959 130
all 9960
imp 9961 130
imp 9962 130
all 9963
imp 9964 130
imp 9965 130
all 9966
imp 9967 130
imp 9968 130
all 9969
imp 9970 130
imp 9971 130
all 9972
imp 9973 130
imp 9974 130
all 9975
imp 9976 130
imp 9977 130
all 9978
imp 9979 130
imp 9980 130
all 9981
imp 9982 130
imp 9983 130
all 9984
imp 9985 130
imp 9986 130
all 9987
imp 9988 130
imp 9989 130
all 9990
imp 9991 130
imp 9992 130
all 9993
imp 9994 130
imp 9911 9995
imp 303 9996
imp 206 9997
imp 181 9998
imp 9850 9999
all 10000
all 10001
all 10002
all 10003
all 10004
all 10005
all 10006
all 10007
all 10008
all 10009
all 10010
all 10011
all 10012
all 10013
all 10014
all 10015
all 10016
all 10017
hyp
mp 930 10019 10019
spec 929 97 10020
spec 10018 79 10021
spec 9833 122 10022
spec 9633 110 10023
spec 9410 80 10024
spec 9176 82 10025
spec 8873 85 10026
spec 8576 87 10027
spec 8266 184 10028
spec 7987 182 10029
spec 7608 189 10030
spec 7228 187 10031
spec 6832 533 10032
spec 6458 535 10033
spec 6035 538 10034
spec 5616 540 10035
spec 5183 69 10036
spec 4811 17 10037
spec 4383 5 10038
spec 3968 1 10039
mp 3156 10040 10019
mp 3111 10041 10019
mp 2929 10042 10019
mp 3516 10043 10019
mp 3245 10044 10019
+ 2334 0
+ 2350 73
= 10046 10047
+ 2369 0
+ 2387 0
= 10049 10050
imp 10051 130
imp 10048 10052
imp 10053 130
imp 10054 130
all 10055
imp 10056 130
imp 10057 130
all 10058
imp 10059 130
imp 10060 130
all 10061
imp 10062 130
imp 10063 130
all 10064
imp 10065 130
imp 10066 130
all 10067
imp 10068 130
imp 10069 130
all 10070
imp 10071 130
imp 10072 130
all 10073
imp 10074 130
imp 10075 130
all 10076
imp 10077 130
+ 2326 1070
+ 10079 0
+ 2342 1086
+ 10081 73
= 10080 10082
+ 2360 1105
+ 10084 0
+ 2378 1123
+ 10086 0
= 10085 10087
imp 10088 130
imp 10083 10089
imp 10090 130
imp 10091 130
all 10092
imp 10093 130
imp 10094 130
all 10095
imp 10096 130
imp 10097 130
all 10098
imp 10099 130
imp 10100 130
all 10101
imp 10102 130
imp 10103 130
all 10104
imp 10105 130
imp 10106 130
all 10107
imp 10108 130
imp 10109 130
all 10110
imp 10111 130
imp 10112 130
all 10113
imp 10114 130
+ 80 0
+ 82 0
= 10116 10117
+ 85 0
+ 87 0
= 10119 10120
imp 10121 130
imp 10118 10122
imp 10123 130
imp 10124 130
+ 184 0
+ 182 0
= 10126 10127
+ 189 0
= 10129 1746
imp 10130 130
imp 10128 10131
imp 10132 130
imp 10133 130
imp 1484 130
imp 10134 10135
imp 10136 130
imp 10137 130
imp 10125 10138
imp 10139 130
imp 10140 130
imp 1153 10141
imp 10142 130
imp 10143 130
imp 10115 10144
imp 10145 130
imp 10146 130
imp 10078 10147
imp 10148 130
imp 10149 130
imp 824 10150
imp 10151 130
imp 10152 130
imp 181 10153
imp 10154 130
imp 10155 130
imp 3886 10156
imp 10157 130
imp 10158 130
imp 699 10159
imp 10160 130
imp 10161 130
imp 3859 10162
imp 10163 130
imp 10164 130
imp 3850 10165
imp 10166 130
imp 10167 130
imp 3831 10168
imp 10169 130
imp 10170 130
imp 3812 10171
imp 10172 130
imp 10173 130
all 10174
imp 10175 130
imp 10176 130
all 10177
imp 10178 130
imp 10179 130
all 10180
imp 10181 130
imp 10182 130
all 10183
imp 10184 130
imp 10185 130
all 10186
imp 10187 130
imp 10188 130
all 10189
imp 10190 130
imp 10191 130
all 10192
imp 10193 130
imp 10194 130
all 10195
imp 10196 130
imp 10197 130
all 10198
imp 10199 130
imp 10200 130
all 10201
imp 10202 130
imp 10203 130
all 10204
imp 10205 130
imp 10206 130
all 10207
imp 10208 130
imp 10209 130
all 10210
imp 10211 130
imp 10212 130
all 10213
imp 10214 130
imp 10215 130
all 10216
imp 10217 130
imp 10218 130
all 10219
imp 10220 130
imp 10221 130
all 10222
imp 10223 130
imp 10224 130
all 10225
imp 10226 130
imp 10227 130
all 10228
imp 10229 130
imp 10230 130
all 10231
imp 10232 130
imp 4300 10156
imp 10234 130
imp 10235 130
imp 699 10236
imp 10237 130
imp 10238 130
imp 4277 10239
imp 10240 130
imp 10241 130
imp 4268 10242
imp 10243 130
imp 10244 130
imp 4249 10245
imp 10246 130
imp 10247 130
imp 4230 10248
imp 10249 130
imp 10250 130
all 10251
imp 10252 130
imp 10253 130
all 10254
imp 10255 130
imp 10256 130
all 10257
imp 10258 130
imp 10259 130
all 10260
imp 10261 130
imp 10262 130
all 10263
imp 10264 130
imp 10265 130
all 10266
imp 10267 130
imp 10268 130
all 10269
imp 10270 130
imp 10271 130
all 10272
imp 10273 130
imp 10274 130
all 10275
imp 10276 130
imp 10277 130
all 10278
imp 10279 130
imp 10280 130
all 10281
imp 10282 130
imp 10283 130
all 10284
imp 10285 130
imp 10286 130
all 10287
imp 10288 130
imp 10289 130
all 10290
imp 10291 130
imp 10292 130
all 10293
imp 10294 130
imp 10295 130
all 10296
imp 10297 130
imp 10298 130
all 10299
imp 10300 130
imp 10301 130
all 10302
imp 10303 130
imp 10304 130
all 10305
imp 10306 130
imp 10307 130
all 10308
imp 10309 130
imp 4727 10156
imp 10311 130
imp 10312 130
imp 699 10313
imp 10314 130
imp 10315 130
imp 4704 10316
imp 10317 130
imp 10318 130
imp 4695 10319
imp 10320 130
imp 10321 130
imp 4676 10322
imp 10323 130
imp 10324 130
imp 4657 10325
imp 10326 130
imp 10327 130
all 10328
imp 10329 130
imp 10330 130
all 10331
imp 10332 130
imp 10333 130
all 10334
imp 10335 130
imp 10336 130
all 10337
imp 10338 130
imp 10339 130
all 10340
imp 10341 130
imp 10342 130
all 10343
imp 10344 130
imp 10345 130
all 10346
imp 10347 130
imp 10348 130
all 10349
imp 10350 130
imp 10351 130
all 10352
imp 10353 130
imp 10354 130
all 10355
imp 10356 130
imp 10357 130
all 10358
imp 10359 130
imp 10360 130
all 10361
imp 10362 130
imp 10363 130
all 10364
imp 10365 130
imp 10366 130
all 10367
imp 10368 130
imp 10369 130
all 10370
imp 10371 130
imp 10372 130
all 10373
imp 10374 130
imp 10375 130
all 10376
imp 10377 130
imp 10378 130
all 10379
imp 10380 130
imp 10381 130
all 10382
imp 10383 130
imp 10384 130
all 10385
imp 10386 130
imp 5098 10156
imp 10388 130
imp 10389 130
imp 699 10390
imp 10391 130
imp 10392 130
imp 5075 10393
imp 10394 130
imp 10395 130
imp 5066 10396
imp 10397 130
imp 10398 130
imp 5047 10399
imp 10400 130
imp 10401 130
imp 5028 10402
imp 10403 130
imp 10404 130
all 10405
imp 10406 130
imp 10407 130
all 10408
imp 10409 130
imp 10410 130
all 10411
imp 10412 130
imp 10413 130
all 10414
imp 10415 130
imp 10416 130
all 10417
imp 10418 130
imp 10419 130
all 10420
imp 10421 130
imp 10422 130
all 10423
imp 10424 130
imp 10425 130
all 10426
imp 10427 130
imp 10428 130
all 10429
imp 10430 130
imp 10431 130
all 10432
imp 10433 130
imp 10434 130
all 10435
imp 10436 130
imp 10437 130
all 10438
imp 10439 130
imp 10440 130
all 10441
imp 10442 130
imp 10443 130
all 10444
imp 10445 130
imp 10446 130
all 10447
imp 10448 130
imp 10449 130
all 10450
imp 10451 130
imp 10452 130
all 10453
imp 10454 130
imp 10455 130
all 10456
imp 10457 130
imp 10458 130
all 10459
imp 10460 130
imp 10461 130
all 10462
imp 10463 130
+ 5505 4720
+ 736 10465
+ 5510 4715
+ 755 10467
= 10466 10468
+ 5516 4706
+ 10470 4720
+ 772 10471
+ 5522 4710
+ 10473 4715
+ 789 10474
= 10472 10475
imp 10476 130
imp 10469 10477
imp 10478 130
imp 10479 10156
imp 10480 130
imp 10481 130
imp 699 10482
imp 10483 130
imp 10484 130
imp 5503 10485
imp 10486 130
imp 10487 130
imp 5494 10488
imp 10489 130
imp 10490 130
imp 5475 10491
imp 10492 130
imp 10493 130
imp 5456 10494
imp 10495 130
imp 10496 130
all 10497
imp 10498 130
imp 10499 130
all 10500
imp 10501 130
imp 10502 130
all 10503
imp 10504 130
imp 10505 130
all 10506
imp 10507 130
imp 10508 130
all 10509
imp 10510 130
imp 10511 130
all 10512
imp 10513 130
imp 10514 130
all 10515
imp 10516 130
imp 10517 130
all 10518
imp 10519 130
imp 10520 130
all 10521
imp 10522 130
imp 10523 130
all 10524
imp 10525 130
imp 10526 130
all 10527
imp 10528 130
imp 10529 130
all 10530
imp 10531 130
imp 10532 130
all 10533
imp 10534 130
imp 10535 130
all 10536
imp 10537 130
imp 10538 130
all 10539
imp 10540 130
imp 10541 130
all 10542
imp 10543 130
imp 10544 130
all 10545
imp 10546 130
imp 10547 130
all 10548
imp 10549 130
imp 10550 130
all 10551
imp 10552 130
imp 10553 130
all 10554
imp 10555 130
+ 5927 5091
+ 736 10557
+ 5931 5086
+ 755 10559
= 10558 10560
+ 5936 5077
+ 10562 5091
+ 772 10563
+ 5941 5081
+ 10565 5086
+ 789 10566
= 10564 10567
imp 10568 130
imp 10561 10569
imp 10570 130
imp 10571 10156
imp 10572 130
imp 10573 130
imp 699 10574
imp 10575 130
imp 10576 130
imp 5925 10577
imp 10578 130
imp 10579 130
imp 5916 10580
imp 10581 130
imp 10582 130
imp 5897 10583
imp 10584 130
imp 10585 130
imp 5878 10586
imp 10587 130
imp 10588 130
all 10589
imp 10590 130
imp 10591 130
all 10592
imp 10593 130
imp 10594 130
all 10595
imp 10596 130
imp 10597 130
all 10598
imp 10599 130
imp 10600 130
all 10601
imp 10602 130
imp 10603 130
all 10604
imp 10605 130
imp 10606 130
all 10607
imp 10608 130
imp 10609 130
all 10610
imp 10611 130
imp 10612 130
all 10613
imp 10614 130
imp 10615 130
all 10616
imp 10617 130
imp 10618 130
all 10619
imp 10620 130
imp 10621 130
all 10622
imp 10623 130
imp 10624 130
all 10625
imp 10626 130
imp 10627 130
all 10628
imp 10629 130
imp 10630 130
all 10631
imp 10632 130
imp 10633 130
all 10634
imp 10635 130
imp 10636 130
all 10637
imp 10638 130
imp 10639 130
all 10640
imp 10641 130
imp 10642 130
all 10643
imp 10644 130
imp 10645 130
all 10646
imp 10647 130
+ 5930 6348
+ 10649 5522
+ 736 10650
+ 6352 5926
+ 10652 5516
+ 755 10653
= 10651 10654
+ 5940 6357
+ 10656 5505
+ 10657 5522
+ 772 10658
+ 6362 5935
+ 10660 5510
+ 10661 5516
+ 789 10662
= 10659 10663
imp 10664 130
imp 10655 10665
imp 10666 130
imp 10667 10156
imp 10668 130
imp 10669 130
imp 699 10670
imp 10671 130
imp 10672 130
imp 6347 10673
imp 10674 130
imp 10675 130
imp 6338 10676
imp 10677 130
imp 10678 130
imp 6319 10679
imp 10680 130
imp 10681 130
imp 6300 10682
imp 10683 130
imp 10684 130
all 10685
imp 10686 130
imp 10687 130
all 10688
imp 10689 130
imp 10690 130
all 10691
imp 10692 130
imp 10693 130
all 10694
imp 10695 130
imp 10696 130
all 10697
imp 10698 130
imp 10699 130
all 10700
imp 10701 130
imp 10702 130
all 10703
imp 10704 130
imp 10705 130
all 10706
imp 10707 130
imp 10708 130
all 10709
imp 10710 130
imp 10711 130
all 10712
imp 10713 130
imp 10714 130
all 10715
imp 10716 130
imp 10717 130
all 10718
imp 10719 130
imp 10720 130
all 10721
imp 10722 130
imp 10723 130
all 10724
imp 10725 130
imp 10726 130
all 10727
imp 10728 130
imp 10729 130
all 10730
imp 10731 130
imp 10732 130
all 10733
imp 10734 130
imp 10735 130
all 10736
imp 10737 130
imp 10738 130
all 10739
imp 10740 130
imp 10741 130
all 10742
imp 10743 130
* 477 17
+ 6352 10745
+ 10746 5941
+ 736 10747
* 477 69
+ 10749 6348
+ 10750 5936
+ 755 10751
= 10748 10752
* 477 1
+ 6362 10754
+ 10755 5927
+ 10756 5941
+ 772 10757
* 477 5
+ 10759 6357
+ 10760 5931
+ 10761 5936
+ 789 10762
= 10758 10763
imp 10764 130
imp 10753 10765
imp 10766 130
imp 10767 10156
imp 10768 130
imp 10769 130
imp 699 10770
imp 10771 130
imp 10772 130
imp 6749 10773
imp 10774 130
imp 10775 130
imp 6740 10776
imp 10777 130
imp 10778 130
imp 6721 10779
imp 10780 130
imp 10781 130
imp 6702 10782
imp 10783 130
imp 10784 130
all 10785
imp 10786 130
imp 10787 130
all 10788
imp 10789 130
imp 10790 130
all 10791
imp 10792 130
imp 10793 130
all 10794
imp 10795 130
imp 10796 130
all 10797
imp 10798 130
imp 10799 130
all 10800
imp 10801 130
imp 10802 130
all 10803
imp 10804 130
imp 10805 130
all 10806
imp 10807 130
imp 10808 130
all 10809
imp 10810 130
imp 10811 130
all 10812
imp 10813 130
imp 10814 130
all 10815
imp 10816 130
imp 10817 130
all 10818
imp 10819 130
imp 10820 130
all 10821
imp 10822 130
imp 10823 130
all 10824
imp 10825 130
imp 10826 130
all 10827
imp 10828 130
imp 10829 130
all 10830
imp 10831 130
imp 10832 130
all 10833
imp 10834 130
imp 10835 130
all 10836
imp 10837 130
imp 10838 130
all 10839
imp 10840 130
imp 10841 130
all 10842
imp 10843 130
+ 594 3285
= 10845 7140
imp 10846 130
imp 7139 10847
imp 10848 130
* 1735 17
+ 10749 10850
+ 10851 10660
+ 736 10852
* 1735 69
+ 10854 10745
+ 10855 10656
+ 755 10856
= 10853 10857
* 1735 1
+ 10759 10859
+ 10860 10649
+ 10861 10660
+ 772 10862
* 1735 5
+ 10864 10754
+ 10865 10652
+ 10866 10656
+ 789 10867
= 10863 10868
imp 10869 130
imp 10858 10870
imp 10871 130
imp 10872 10156
imp 10873 130
imp 10874 130
imp 699 10875
imp 10876 130
imp 10877 130
imp 10849 10878
imp 10879 130
imp 10880 130
imp 7136 10881
imp 10882 130
imp 10883 130
imp 7117 10884
imp 10885 130
imp 10886 130
imp 7098 10887
imp 10888 130
imp 10889 130
all 10890
imp 10891 130
imp 10892 130
all 10893
imp 10894 130
imp 10895 130
all 10896
imp 10897 130
imp 10898 130
all 10899
imp 10900 130
imp 10901 130
all 10902
imp 10903 130
imp 10904 130
all 10905
imp 10906 130
imp 10907 130
all 10908
imp 10909 130
imp 10910 130
all 10911
imp 10912 130
imp 10913 130
all 10914
imp 10915 130
imp 10916 130
all 10917
imp 10918 130
imp 10919 130
all 10920
imp 10921 130
imp 10922 130
all 10923
imp 10924 130
imp 10925 130
all 10926
imp 10927 130
imp 10928 130
all 10929
imp 10930 130
imp 10931 130
all 10932
imp 10933 130
imp 10934 130
all 10935
imp 10936 130
imp 10937 130
all 10938
imp 10939 130
imp 10940 130
all 10941
imp 10942 130
imp 10943 130
all 10944
imp 10945 130
imp 10946 130
all 10947
imp 10948 130
+ 594 3261
+ 600 3270
= 10950 10951
imp 10952 130
imp 7521 10953
imp 10954 130
* 3285 17
+ 10854 10956
+ 10957 10760
+ 736 10958
* 3285 69
+ 10960 10850
+ 10961 10755
+ 755 10962
= 10959 10963
* 3285 1
+ 10864 10965
+ 10966 10746
+ 10967 10760
+ 772 10968
* 3285 5
+ 10970 10859
+ 10971 10750
+ 10972 10755
+ 789 10973
= 10969 10974
imp 10975 130
imp 10964 10976
imp 10977 130
imp 10978 10156
imp 10979 130
imp 10980 130
imp 699 10981
imp 10982 130
imp 10983 130
imp 10955 10984
imp 10985 130
imp 10986 130
imp 7518 10987
imp 10988 130
imp 10989 130
imp 7499 10990
imp 10991 130
imp 10992 130
imp 7480 10993
imp 10994 130
imp 10995 130
all 10996
imp 10997 130
imp 10998 130
all 10999
imp 11000 130
imp 11001 130
all 11002
imp 11003 130
imp 11004 130
all 11005
imp 11006 130
imp 11007 130
all 11008
imp 11009 130
imp 11010 130
all 11011
imp 11012 130
imp 11013 130
all 11014
imp 11015 130
imp 11016 130
all 11017
imp 11018 130
imp 11019 130
all 11020
imp 11021 130
imp 11022 130
all 11023
imp 11024 130
imp 11025 130
all 11026
imp 11027 130
imp 11028 130
all 11029
imp 11030 130
imp 11031 130
all 11032
imp 11033 130
imp 11034 130
all 11035
imp 11036 130
imp 11037 130
all 11038
imp 11039 130
imp 11040 130
all 11041
imp 11042 130
imp 11043 130
all 11044
imp 11045 130
imp 11046 130
all 11047
imp 11048 130
imp 11049 130
all 11050
imp 11051 130
imp 11052 130
all 11053
imp 11054 130
+ 580 4211
= 11056 7898
+ 594 3270
+ 600 3791
= 11058 11059
imp 11060 130
imp 11057 11061
imp 11062 130
* 3261 17
+ 10960 11064
+ 11065 10865
+ 736 11066
* 3261 69
+ 11068 10956
+ 11069 10860
+ 755 11070
= 11067 11071
* 3261 1
+ 10970 11073
+ 11074 10851
+ 11075 10865
+ 772 11076
* 3261 5
+ 11078 10965
+ 11079 10855
+ 11080 10860
+ 789 11081
= 11077 11082
imp 11083 130
imp 11072 11084
imp 11085 130
imp 11086 10156
imp 11087 130
imp 11088 130
imp 699 11089
imp 11090 130
imp 11091 130
imp 11063 11092
imp 11093 130
imp 11094 130
imp 7897 11095
imp 11096 130
imp 11097 130
imp 7878 11098
imp 11099 130
imp 11100 130
imp 7859 11101
imp 11102 130
imp 11103 130
all 11104
imp 11105 130
imp 11106 130
all 11107
imp 11108 130
imp 11109 130
all 11110
imp 11111 130
imp 11112 130
all 11113
imp 11114 130
imp 11115 130
all 11116
imp 11117 130
imp 11118 130
all 11119
imp 11120 130
imp 11121 130
all 11122
imp 11123 130
imp 11124 130
all 11125
imp 11126 130
imp 11127 130
all 11128
imp 11129 130
imp 11130 130
all 11131
imp 11132 130
imp 11133 130
all 11134
imp 11135 130
imp 11136 130
all 11137
imp 11138 130
imp 11139 130
all 11140
imp 11141 130
imp 11142 130
all 11143
imp 11144 130
imp 11145 130
all 11146
imp 11147 130
imp 11148 130
all 11149
imp 11150 130
imp 11151 130
all 11152
imp 11153 130
imp 11154 130
all 11155
imp 11156 130
imp 11157 130
all 11158
imp 11159 130
imp 11160 130
all 11161
imp 11162 130
+ 580 4638
+ 586 5009
= 11164 11165
+ 594 3791
+ 600 4211
= 11167 11168
imp 11169 130
imp 11166 11170
imp 11171 130
* 3270 17
+ 11068 11173
+ 11174 10971
+ 736 11175
* 3270 69
+ 11177 11064
+ 11178 10966
+ 755 11179
= 11176 11180
* 3270 1
+ 11078 11182
+ 11183 10957
+ 11184 10971
+ 772 11185
* 3270 5
+ 11187 11073
+ 11188 10961
+ 11189 10966
+ 789 11190
= 11186 11191
imp 11192 130
imp 11181 11193
imp 11194 130
imp 11195 10156
imp 11196 130
imp 11197 130
imp 699 11198
imp 11199 130
imp 11200 130
imp 11172 11201
imp 11202 130
imp 11203 130
imp 8182 11204
imp 11205 130
imp 11206 130
imp 8163 11207
imp 11208 130
imp 11209 130
imp 8144 11210
imp 11211 130
imp 11212 130
all 11213
imp 11214 130
imp 11215 130
all 11216
imp 11217 130
imp 11218 130
all 11219
imp 11220 130
imp 11221 130
all 11222
imp 11223 130
imp 11224 130
all 11225
imp 11226 130
imp 11227 130
all 11228
imp 11229 130
imp 11230 130
all 11231
imp 11232 130
imp 11233 130
all 11234
imp 11235 130
imp 11236 130
all 11237
imp 11238 130
imp 11239 130
all 11240
imp 11241 130
imp 11242 130
all 11243
imp 11244 130
imp 11245 130
all 11246
imp 11247 130
imp 11248 130
all 11249
imp 11250 130
imp 11251 130
all 11252
imp 11253 130
imp 11254 130
all 11255
imp 11256 130
imp 11257 130
all 11258
imp 11259 130
imp 11260 130
all 11261
imp 11262 130
imp 11263 130
all 11264
imp 11265 130
imp 11266 130
all 11267
imp 11268 130
imp 11269 130
all 11270
imp 11271 130
+ 8427 7847
+ 8125 11273
+ 457 11274
+ 8434 7847
+ 8432 11276
+ 476 11277
= 11275 11278
+ 7836 8440
+ 11280 7847
+ 7461 11281
+ 486 11282
+ 7842 8440
+ 11284 7847
+ 7840 11285
+ 496 11286
= 11283 11287
imp 11288 130
imp 11279 11289
imp 11290 130
+ 8440 7842
+ 8125 11292
+ 508 11293
+ 8440 7836
+ 8432 11295
+ 512 11296
= 11294 11297
+ 7847 8427
+ 11299 7842
+ 7461 11300
+ 518 11301
+ 7847 8434
+ 11303 7836
+ 7840 11304
+ 524 11305
= 11302 11306
imp 11307 130
imp 11298 11308
imp 11309 130
+ 8434 7836
+ 8125 11311
+ 543 11312
+ 8427 7842
+ 8432 11314
+ 553 11315
= 11313 11316
+ 7842 8434
+ 11318 7836
+ 7461 11319
+ 559 11320
+ 7836 8427
+ 11322 7842
+ 7840 11323
+ 565 11324
= 11321 11325
imp 11326 130
imp 11317 11327
imp 11328 130
+ 580 5009
+ 586 5437
= 11330 11331
+ 594 4211
+ 600 4638
= 11333 11334
imp 11335 130
imp 11332 11336
imp 11337 130
* 3791 17
+ 11177 11339
+ 11340 11079
+ 736 11341
* 3791 69
+ 11343 11173
+ 11344 11074
+ 755 11345
= 11342 11346
* 3791 1
+ 11187 11348
+ 11349 11065
+ 11350 11079
+ 772 11351
* 3791 5
+ 11353 11182
+ 11354 11069
+ 11355 11074
+ 789 11356
= 11352 11357
imp 11358 130
imp 11347 11359
imp 11360 130
imp 11361 10156
imp 11362 130
imp 11363 130
imp 699 11364
imp 11365 130
imp 11366 130
imp 11338 11367
imp 11368 130
imp 11369 130
imp 11329 11370
imp 11371 130
imp 11372 130
imp 11310 11373
imp 11374 130
imp 11375 130
imp 11291 11376
imp 11377 130
imp 11378 130
all 11379
imp 11380 130
imp 11381 130
all 11382
imp 11383 130
imp 11384 130
all 11385
imp 11386 130
imp 11387 130
all 11388
imp 11389 130
imp 11390 130
all 11391
imp 11392 130
imp 11393 130
all 11394
imp 11395 130
imp 11396 130
all 11397
imp 11398 130
imp 11399 130
all 11400
imp 11401 130
imp 11402 130
all 11403
imp 11404 130
imp 11405 130
all 11406
imp 11407 130
imp 11408 130
all 11409
imp 11410 130
imp 11411 130
all 11412
imp 11413 130
imp 11414 130
all 11415
imp 11416 130
imp 11417 130
all 11418
imp 11419 130
imp 11420 130
all 11421
imp 11422 130
imp 11423 130
all 11424
imp 11425 130
imp 11426 130
all 11427
imp 11428 130
imp 11429 130
all 11430
imp 11431 130
imp 11432 130
all 11433
imp 11434 130
imp 11435 130
all 11436
imp 11437 130
+ 8726 8132
+ 8432 11439
+ 457 11440
+ 8732 8132
+ 8730 11442
+ 476 11443
= 11441 11444
+ 8121 8737
+ 11446 8132
+ 7840 11447
+ 486 11448
+ 8127 8737
+ 11450 8132
+ 8125 11451
+ 496 11452
= 11449 11453
imp 11454 130
imp 11445 11455
imp 11456 130
+ 8737 8127
+ 8432 11458
+ 508 11459
+ 8737 8121
+ 8730 11461
+ 512 11462
= 11460 11463
+ 8132 8726
+ 11465 8127
+ 7840 11466
+ 518 11467
+ 8132 8732
+ 11469 8121
+ 8125 11470
+ 524 11471
= 11468 11472
imp 11473 130
imp 11464 11474
imp 11475 130
+ 8732 8121
+ 8432 11477
+ 543 11478
+ 8726 8127
+ 8730 11480
+ 553 11481
= 11479 11482
+ 8127 8732
+ 11484 8121
+ 7840 11485
+ 559 11486
+ 8121 8726
+ 11488 8127
+ 8125 11489
+ 565 11490
= 11487 11491
imp 11492 130
imp 11483 11493
imp 11494 130
+ 580 5437
+ 586 5859
= 11496 11497
+ 594 4638
+ 600 5009
= 11499 11500
imp 11501 130
imp 11498 11502
imp 11503 130
* 4211 17
+ 11343 11505
+ 11506 11188
+ 736 11507
* 4211 69
+ 11509 11339
+ 11510 11183
+ 755 11511
= 11508 11512
* 4211 1
+ 11353 11514
+ 11515 11174
+ 11516 11188
+ 772 11517
* 4211 5
+ 11519 11348
+ 11520 11178
+ 11521 11183
+ 789 11522
= 11518 11523
imp 11524 130
imp 11513 11525
imp 11526 130
imp 11527 10156
imp 11528 130
imp 11529 130
imp 699 11530
imp 11531 130
imp 11532 130
imp 11504 11533
imp 11534 130
imp 11535 130
imp 11495 11536
imp 11537 130
imp 11538 130
imp 11476 11539
imp 11540 130
imp 11541 130
imp 11457 11542
imp 11543 130
imp 11544 130
all 11545
imp 11546 130
imp 11547 130
all 11548
imp 11549 130
imp 11550 130
all 11551
imp 11552 130
imp 11553 130
all 11554
imp 11555 130
imp 11556 130
all 11557
imp 11558 130
imp 11559 130
all 11560
imp 11561 130
imp 11562 130
all 11563
imp 11564 130
imp 11565 130
all 11566
imp 11567 130
imp 11568 130
all 11569
imp 11570 130
imp 11571 130
all 11572
imp 11573 130
imp 11574 130
all 11575
imp 11576 130
imp 11577 130
all 11578
imp 11579 130
imp 11580 130
all 11581
imp 11582 130
imp 11583 130
all 11584
imp 11585 130
imp 11586 130
all 11587
imp 11588 130
imp 11589 130
all 11590
imp 11591 130
imp 11592 130
all 11593
imp 11594 130
imp 11595 130
all 11596
imp 11597 130
imp 11598 130
all 11599
imp 11600 130
imp 11601 130
all 11602
imp 11603 130
+ 9027 8731
+ 11605 8440
+ 8730 11606
+ 457 11607
+ 9033 8725
+ 11609 8440
+ 9032 11610
+ 476 11611
= 11608 11612
+ 9027 8725
+ 8427 11614
+ 11615 8440
+ 8125 11616
+ 486 11617
+ 8434 11614
+ 11619 8440
+ 8432 11620
+ 496 11621
= 11618 11622
imp 11623 130
imp 11613 11624
imp 11625 130
+ 11614 8434
+ 8730 11627
+ 508 11628
+ 11614 8427
+ 9032 11630
+ 512 11631
= 11629 11632
+ 8440 11605
+ 11634 8434
+ 8125 11635
+ 518 11636
+ 8440 11609
+ 11638 8427
+ 8432 11639
+ 524 11640
= 11637 11641
imp 11642 130
imp 11633 11643
imp 11644 130
+ 11609 8427
+ 8730 11646
+ 543 11647
+ 11605 8434
+ 9032 11649
+ 553 11650
= 11648 11651
+ 8434 11609
+ 11653 8427
+ 8125 11654
+ 559 11655
+ 8427 11605
+ 11657 8434
+ 8432 11658
+ 565 11659
= 11656 11660
imp 11661 130
imp 11652 11662
imp 11663 130
+ 580 5859
+ 586 6281
= 11665 11666
+ 594 5009
+ 600 5437
= 11668 11669
imp 11670 130
imp 11667 11671
imp 11672 130
* 4638 17
+ 11509 11674
+ 11675 11354
+ 736 11676
* 4638 69
+ 11678 11505
+ 11679 11349
+ 755 11680
= 11677 11681
* 4638 1
+ 11519 11683
+ 11684 11340
+ 11685 11354
+ 772 11686
* 4638 5
+ 11688 11514
+ 11689 11344
+ 11690 11349
+ 789 11691
= 11687 11692
imp 11693 130
imp 11682 11694
imp 11695 130
imp 11696 10156
imp 11697 130
imp 11698 130
imp 699 11699
imp 11700 130
imp 11701 130
imp 11673 11702
imp 11703 130
imp 11704 130
imp 11664 11705
imp 11706 130
imp 11707 130
imp 11645 11708
imp 11709 130
imp 11710 130
imp 11626 11711
imp 11712 130
imp 11713 130
all 11714
imp 11715 130
imp 11716 130
all 11717
imp 11718 130
imp 11719 130
all 11720
imp 11721 130
imp 11722 130
all 11723
imp 11724 130
imp 11725 130
all 11726
imp 11727 130
imp 11728 130
all 11729
imp 11730 130
imp 11731 130
all 11732
imp 11733 130
imp 11734 130
all 11735
imp 11736 130
imp 11737 130
all 11738
imp 11739 130
imp 11740 130
all 11741
imp 11742 130
imp 11743 130
all 11744
imp 11745 130
imp 11746 130
all 11747
imp 11748 130
imp 11749 130
all 11750
imp 11751 130
imp 11752 130
all 11753
imp 11754 130
imp 11755 130
all 11756
imp 11757 130
imp 11758 130
all 11759
imp 11760 130
imp 11761 130
all 11762
imp 11763 130
imp 11764 130
all 11765
imp 11766 130
imp 11767 130
all 11768
imp 11769 130
imp 11770 130
all 11771
imp 11772 130
* 0 8125
+ 11774 9033
+ 11775 8737
+ 9032 11776
+ 457 11777
* 73 8125
+ 11779 9027
+ 11780 8737
+ 9285 11781
+ 476 11782
= 11778 11783
+ 11774 9027
+ 8726 11785
+ 11786 8737
+ 8432 11787
+ 486 11788
+ 8732 11785
+ 11790 8737
+ 8730 11791
+ 496 11792
= 11789 11793
imp 11794 130
imp 11784 11795
imp 11796 130
+ 11785 8732
+ 9032 11798
+ 508 11799
+ 11785 8726
+ 9285 11801
+ 512 11802
= 11800 11803
+ 8737 11775
+ 11805 8732
+ 8432 11806
+ 518 11807
+ 8737 11780
+ 11809 8726
+ 8730 11810
+ 524 11811
= 11808 11812
imp 11813 130
imp 11804 11814
imp 11815 130
+ 11780 8726
+ 9032 11817
+ 543 11818
+ 11775 8732
+ 9285 11820
+ 553 11821
= 11819 11822
+ 8732 11780
+ 11824 8726
+ 8432 11825
+ 559 11826
+ 8726 11775
+ 11828 8732
+ 8730 11829
+ 565 11830
= 11827 11831
imp 11832 130
imp 11823 11833
imp 11834 130
+ 580 6281
+ 586 6683
= 11836 11837
+ 594 5437
+ 600 5859
= 11839 11840
imp 11841 130
imp 11838 11842
imp 11843 130
* 5009 17
+ 11678 11845
+ 11846 11520
+ 736 11847
* 5009 69
+ 11849 11674
+ 11850 11515
+ 755 11851
= 11848 11852
* 5009 1
+ 11688 11854
+ 11855 11506
+ 11856 11520
+ 772 11857
* 5009 5
+ 11859 11683
+ 11860 11510
+ 11861 11515
+ 789 11862
= 11858 11863
imp 11864 130
imp 11853 11865
imp 11866 130
imp 11867 10156
imp 11868 130
imp 11869 130
imp 699 11870
imp 11871 130
imp 11872 130
imp 11844 11873
imp 11874 130
imp 11875 130
imp 11835 11876
imp 11877 130
imp 11878 130
imp 11816 11879
imp 11880 130
imp 11881 130
imp 11797 11882
imp 11883 130
imp 11884 130
all 11885
imp 11886 130
imp 11887 130
all 11888
imp 11889 130
imp 11890 130
all 11891
imp 11892 130
imp 11893 130
all 11894
imp 11895 130
imp 11896 130
all 11897
imp 11898 130
imp 11899 130
all 11900
imp 11901 130
imp 11902 130
all 11903
imp 11904 130
imp 11905 130
all 11906
imp 11907 130
imp 11908 130
all 11909
imp 11910 130
imp 11911 130
all 11912
imp 11913 130
imp 11914 130
all 11915
imp 11916 130
imp 11917 130
all 11918
imp 11919 130
imp 11920 130
all 11921
imp 11922 130
imp 11923 130
all 11924
imp 11925 130
imp 11926 130
all 11927
imp 11928 130
imp 11929 130
all 11930
imp 11931 130
imp 11932 130
all 11933
imp 11934 130
imp 11935 130
all 11936
imp 11937 130
imp 11938 130
all 11939
imp 11940 130
imp 11941 130
all 11942
imp 11943 130
* 0 8432
+ 11945 11779
+ 11946 11614
+ 9285 11947
+ 457 11948
* 73 8432
+ 11950 11774
+ 11951 11614
+ 9513 11952
+ 476 11953
= 11949 11954
+ 11945 11774
+ 11605 11956
+ 11957 11614
+ 8730 11958
+ 486 11959
+ 11609 11956
+ 11961 11614
+ 9032 11962
+ 496 11963
= 11960 11964
imp 11965 130
imp 11955 11966
imp 11967 130
+ 11956 11609
+ 9285 11969
+ 508 11970
+ 11956 11605
+ 9513 11972
+ 512 11973
= 11971 11974
+ 11614 11946
+ 11976 11609
+ 8730 11977
+ 518 11978
+ 11614 11951
+ 11980 11605
+ 9032 11981
+ 524 11982
= 11979 11983
imp 11984 130
imp 11975 11985
imp 11986 130
+ 11951 11605
+ 9285 11988
+ 543 11989
+ 11946 11609
+ 9513 11991
+ 553 11992
= 11990 11993
+ 11609 11951
+ 11995 11605
+ 8730 11996
+ 559 11997
+ 11605 11946
+ 11999 11609
+ 9032 12000
+ 565 12001
= 11998 12002
imp 12003 130
imp 11994 12004
imp 12005 130
+ 580 6683
+ 586 7079
= 12007 12008
+ 594 5859
+ 600 6281
= 12010 12011
imp 12012 130
imp 12009 12013
imp 12014 130
* 5437 17
+ 11849 12016
+ 12017 11689
+ 736 12018
* 5437 69
+ 12020 11845
+ 12021 11684
+ 755 12022
= 12019 12023
* 5437 1
+ 11859 12025
+ 12026 11675
+ 12027 11689
+ 772 12028
* 5437 5
+ 12030 11854
+ 12031 11679
+ 12032 11684
+ 789 12033
= 12029 12034
imp 12035 130
imp 12024 12036
imp 12037 130
imp 12038 10156
imp 12039 130
imp 12040 130
imp 699 12041
imp 12042 130
imp 12043 130
imp 12015 12044
imp 12045 130
imp 12046 130
imp 12006 12047
imp 12048 130
imp 12049 130
imp 11987 12050
imp 12051 130
imp 12052 130
imp 11968 12053
imp 12054 130
imp 12055 130
all 12056
imp 12057 130
imp 12058 130
all 12059
imp 12060 130
imp 12061 130
all 12062
imp 12063 130
imp 12064 130
all 12065
imp 12066 130
imp 12067 130
all 12068
imp 12069 130
imp 12070 130
all 12071
imp 12072 130
imp 12073 130
all 12074
imp 12075 130
imp 12076 130
all 12077
imp 12078 130
imp 12079 130
all 12080
imp 12081 130
imp 12082 130
all 12083
imp 12084 130
imp 12085 130
all 12086
imp 12087 130
imp 12088 130
all 12089
imp 12090 130
imp 12091 130
all 12092
imp 12093 130
imp 12094 130
all 12095
imp 12096 130
imp 12097 130
all 12098
imp 12099 130
imp 12100 130
all 12101
imp 12102 130
imp 12103 130
all 12104
imp 12105 130
imp 12106 130
all 12107
imp 12108 130
imp 12109 130
all 12110
imp 12111 130
imp 12112 130
all 12113
imp 12114 130
* 0 8730
+ 12116 11950
+ 12117 11785
+ 9513 12118
+ 457 12119
* 73 8730
+ 12121 11945
+ 12122 11785
+ 9724 12123
+ 476 12124
= 12120 12125
+ 12116 11945
+ 11775 12127
+ 12128 11785
+ 9032 12129
+ 486 12130
+ 11780 12127
+ 12132 11785
+ 9285 12133
+ 496 12134
= 12131 12135
imp 12136 130
imp 12126 12137
imp 12138 130
+ 12127 11780
+ 9513 12140
+ 508 12141
+ 12127 11775
+ 9724 12143
+ 512 12144
= 12142 12145
+ 11785 12117
+ 12147 11780
+ 9032 12148
+ 518 12149
+ 11785 12122
+ 12151 11775
+ 9285 12152
+ 524 12153
= 12150 12154
imp 12155 130
imp 12146 12156
imp 12157 130
+ 12122 11775
+ 9513 12159
+ 543 12160
+ 12117 11780
+ 9724 12162
+ 553 12163
= 12161 12164
+ 11780 12122
+ 12166 11775
+ 9032 12167
+ 559 12168
+ 11775 12117
+ 12170 11780
+ 9285 12171
+ 565 12172
= 12169 12173
imp 12174 130
imp 12165 12175
imp 12176 130
+ 580 7079
+ 586 7461
= 12178 12179
+ 594 6281
+ 600 6683
= 12181 12182
imp 12183 130
imp 12180 12184
imp 12185 130
* 5859 17
+ 12020 12187
+ 12188 11860
+ 736 12189
* 5859 69
+ 12191 12016
+ 12192 11855
+ 755 12193
= 12190 12194
* 5859 1
+ 12030 12196
+ 12197 11846
+ 12198 11860
+ 772 12199
* 5859 5
+ 12201 12025
+ 12202 11850
+ 12203 11855
+ 789 12204
= 12200 12205
imp 12206 130
imp 12195 12207
imp 12208 130
imp 12209 10156
imp 12210 130
imp 12211 130
imp 699 12212
imp 12213 130
imp 12214 130
imp 12186 12215
imp 12216 130
imp 12217 130
imp 12177 12218
imp 12219 130
imp 12220 130
imp 12158 12221
imp 12222 130
imp 12223 130
imp 12139 12224
imp 12225 130
imp 12226 130
all 12227
imp 12228 130
imp 12229 130
all 12230
imp 12231 130
imp 12232 130
all 12233
imp 12234 130
imp 12235 130
all 12236
imp 12237 130
imp 12238 130
all 12239
imp 12240 130
imp 12241 130
all 12242
imp 12243 130
imp 12244 130
all 12245
imp 12246 130
imp 12247 130
all 12248
imp 12249 130
imp 12250 130
all 12251
imp 12252 130
imp 12253 130
all 12254
imp 12255 130
imp 12256 130
all 12257
imp 12258 130
imp 12259 130
all 12260
imp 12261 130
imp 12262 130
all 12263
imp 12264 130
imp 12265 130
all 12266
imp 12267 130
imp 12268 130
all 12269
imp 12270 130
imp 12271 130
all 12272
imp 12273 130
imp 12274 130
all 12275
imp 12276 130
imp 12277 130
all 12278
imp 12279 130
imp 12280 130
all 12281
imp 12282 130
imp 12283 130
all 12284
imp 12285 130
* 0 9032
+ 12287 12121
+ 12288 11956
+ 9724 12289
+ 457 12290
* 73 9032
+ 12292 12116
+ 12293 11956
+ 9912 12294
+ 476 12295
= 12291 12296
+ 12287 12116
+ 11946 12298
+ 12299 11956
+ 9285 12300
+ 486 12301
+ 11951 12298
+ 12303 11956
+ 9513 12304
+ 496 12305
= 12302 12306
imp 12307 130
imp 12297 12308
imp 12309 130
+ 12298 11951
+ 9724 12311
+ 508 12312
+ 12298 11946
+ 9912 12314
+ 512 12315
= 12313 12316
+ 11956 12288
+ 12318 11951
+ 9285 12319
+ 518 12320
+ 11956 12293
+ 12322 11946
+ 9513 12323
+ 524 12324
= 12321 12325
imp 12326 130
imp 12317 12327
imp 12328 130
+ 12293 11946
+ 9724 12330
+ 543 12331
+ 12288 11951
+ 9912 12333
+ 553 12334
= 12332 12335
+ 11951 12293
+ 12337 11946
+ 9285 12338
+ 559 12339
+ 11946 12288
+ 12341 11951
+ 9513 12342
+ 565 12343
= 12340 12344
imp 12345 130
imp 12336 12346
imp 12347 130
+ 580 7461
+ 586 7840
= 12349 12350
+ 594 6683
+ 600 7079
= 12352 12353
imp 12354 130
imp 12351 12355
imp 12356 130
* 6281 17
+ 12191 12358
+ 12359 12031
+ 736 12360
* 6281 69
+ 12362 12187
+ 12363 12026
+ 755 12364
= 12361 12365
* 6281 1
+ 12201 12367
+ 12368 12017
+ 12369 12031
+ 772 12370
* 6281 5
+ 12372 12196
+ 12373 12021
+ 12374 12026
+ 789 12375
= 12371 12376
imp 12377 130
imp 12366 12378
imp 12379 130
imp 12380 10156
imp 12381 130
imp 12382 130
imp 699 12383
imp 12384 130
imp 12385 130
imp 12357 12386
imp 12387 130
imp 12388 130
imp 12348 12389
imp 12390 130
imp 12391 130
imp 12329 12392
imp 12393 130
imp 12394 130
imp 12310 12395
imp 12396 130
imp 12397 130
all 12398
imp 12399 130
imp 12400 130
all 12401
imp 12402 130
imp 12403 130
all 12404
imp 12405 130
imp 12406 130
all 12407
imp 12408 130
imp 12409 130
all 12410
imp 12411 130
imp 12412 130
all 12413
imp 12414 130
imp 12415 130
all 12416
imp 12417 130
imp 12418 130
all 12419
imp 12420 130
imp 12421 130
all 12422
imp 12423 130
imp 12424 130
all 12425
imp 12426 130
imp 12427 130
all 12428
imp 12429 130
imp 12430 130
all 12431
imp 12432 130
imp 12433 130
all 12434
imp 12435 130
imp 12436 130
all 12437
imp 12438 130
imp 12439 130
all 12440
imp 12441 130
imp 12442 130
all 12443
imp 12444 130
imp 12445 130
all 12446
imp 12447 130
imp 12448 130
all 12449
imp 12450 130
imp 12451 130
all 12452
imp 12453 130
imp 12454 130
all 12455
imp 12456 130
* 0 9285
+ 12458 12292
+ 12459 12127
+ 9912 12460
+ 457 12461
v n63
* 73 9285
+ 12464 12287
+ 12465 12127
+ 12463 12466
+ 476 12467
= 12462 12468
+ 12458 12287
+ 12117 12470
+ 12471 12127
+ 9513 12472
+ 486 12473
+ 12122 12470
+ 12475 12127
+ 9724 12476
+ 496 12477
= 12474 12478
imp 12479 130
imp 12469 12480
imp 12481 130
+ 12470 12122
+ 9912 12483
+ 508 12484
+ 12470 12117
+ 12463 12486
+ 512 12487
= 12485 12488
+ 12127 12459
+ 12490 12122
+ 9513 12491
+ 518 12492
+ 12127 12465
+ 12494 12117
+ 9724 12495
+ 524 12496
= 12493 12497
imp 12498 130
imp 12489 12499
imp 12500 130
+ 12465 12117
+ 9912 12502
+ 543 12503
+ 12459 12122
+ 12463 12505
+ 553 12506
= 12504 12507
+ 12122 12465
+ 12509 12117
+ 9513 12510
+ 559 12511
+ 12117 12459
+ 12513 12122
+ 9724 12514
+ 565 12515
= 12512 12516
imp 12517 130
imp 12508 12518
imp 12519 130
+ 580 7840
+ 586 8125
= 12521 12522
+ 594 7079
+ 600 7461
= 12524 12525
imp 12526 130
imp 12523 12527
imp 12528 130
* 6683 17
+ 12362 12530
+ 12531 12202
+ 736 12532
* 6683 69
+ 12534 12358
+ 12535 12197
+ 755 12536
= 12533 12537
* 6683 1
+ 12372 12539
+ 12540 12188
+ 12541 12202
+ 772 12542
* 6683 5
+ 12544 12367
+ 12545 12192
+ 12546 12197
+ 789 12547
= 12543 12548
imp 12549 130
imp 12538 12550
imp 12551 130
imp 12552 10156
imp 12553 130
imp 12554 130
imp 699 12555
imp 12556 130
imp 12557 130
imp 12529 12558
imp 12559 130
imp 12560 130
imp 12520 12561
imp 12562 130
imp 12563 130
imp 12501 12564
imp 12565 130
imp 12566 130
imp 12482 12567
imp 12568 130
imp 12569 130
all 12570
imp 12571 130
imp 12572 130
all 12573
imp 12574 130
imp 12575 130
all 12576
imp 12577 130
imp 12578 130
all 12579
imp 12580 130
imp 12581 130
all 12582
imp 12583 130
imp 12584 130
all 12585
imp 12586 130
imp 12587 130
all 12588
imp 12589 130
imp 12590 130
all 12591
imp 12592 130
imp 12593 130
all 12594
imp 12595 130
imp 12596 130
all 12597
imp 12598 130
imp 12599 130
all 12600
imp 12601 130
imp 12602 130
all 12603
imp 12604 130
imp 12605 130
all 12606
imp 12607 130
imp 12608 130
all 12609
imp 12610 130
imp 12611 130
all 12612
imp 12613 130
imp 12614 130
all 12615
imp 12616 130
imp 12617 130
all 12618
imp 12619 130
imp 12620 130
all 12621
imp 12622 130
imp 12623 130
all 12624
imp 12625 130
imp 12626 130
all 12627
imp 12628 130
+ 3272 453
+ 12630 456
+ 12631 12290
* 452 458
+ 12633 99
+ 12634 475
+ 12635 12295
= 12632 12636
+ 475 12630
+ 12638 456
+ 12639 12301
+ 456 12634
+ 12641 475
+ 12642 12305
= 12640 12643
imp 12644 130
imp 12637 12645
imp 12646 130
* 458 706
+ 12648 715
+ 12649 735
+ 12650 12360
* 458 714
+ 749 12652
+ 12653 754
+ 12654 12364
= 12651 12655
* 458 724
+ 12657 766
+ 12658 770
+ 12659 735
+ 12660 12370
* 458 733
+ 782 12662
+ 12663 787
+ 12664 754
+ 12665 12375
= 12661 12666
imp 12667 130
imp 12656 12668
imp 12669 130
* 262 4638
+ 12671 2321
+ 12672 2325
+ 12673 2333
+ 12674 0
* 253 4638
+ 12676 2337
+ 12677 2341
+ 12678 2349
+ 12679 73
= 12675 12680
* 283 4638
+ 12682 2357
+ 2355 12683
+ 12684 2325
+ 12685 2368
+ 12686 0
* 273 4638
+ 12688 2375
+ 2373 12689
+ 12690 2341
+ 12691 2386
+ 12692 0
= 12687 12693
imp 12694 130
imp 12681 12695
imp 12696 130
imp 12697 130
all 12698
imp 12699 130
imp 12700 130
all 12701
imp 12702 130
imp 12703 130
all 12704
imp 12705 130
imp 12706 130
all 12707
imp 12708 130
imp 12709 130
all 12710
imp 12711 130
imp 12712 130
all 12713
imp 12714 130
imp 12715 130
all 12716
imp 12717 130
imp 12718 130
all 12719
imp 12720 130
+ 12673 1070
+ 12722 0
+ 12678 1086
+ 12724 73
= 12723 12725
+ 12685 1105
+ 12727 0
+ 12691 1123
+ 12729 0
= 12728 12730
imp 12731 130
imp 12726 12732
imp 12733 130
imp 12734 130
all 12735
imp 12736 130
imp 12737 130
all 12738
imp 12739 130
imp 12740 130
all 12741
imp 12742 130
imp 12743 130
all 12744
imp 12745 130
imp 12746 130
all 12747
imp 12748 130
imp 12749 130
all 12750
imp 12751 130
imp 12752 130
all 12753
imp 12754 130
imp 12755 130
all 12756
imp 12757 130
= 1739 10117
imp 12759 10122
imp 12760 130
imp 12761 130
imp 12762 10138
imp 12763 130
imp 12764 130
imp 1153 12765
imp 12766 130
imp 12767 130
imp 12758 12768
imp 12769 130
imp 12770 130
imp 12721 12771
imp 12772 130
imp 12773 130
imp 824 12774
imp 12775 130
imp 12776 130
imp 181 12777
imp 12778 130
imp 12779 130
imp 12670 12780
imp 12781 130
imp 12782 130
imp 699 12783
imp 12784 130
imp 12785 130
imp 12357 12786
imp 12787 130
imp 12788 130
imp 12348 12789
imp 12790 130
imp 12791 130
imp 12329 12792
imp 12793 130
imp 12794 130
imp 12647 12795
imp 12796 130
imp 12797 130
all 12798
imp 12799 130
imp 12800 130
all 12801
imp 12802 130
imp 12803 130
all 12804
imp 12805 130
imp 12806 130
all 12807
imp 12808 130
imp 12809 130
all 12810
imp 12811 130
imp 12812 130
all 12813
imp 12814 130
imp 12815 130
all 12816
imp 12817 130
imp 12818 130
all 12819
imp 12820 130
imp 12821 130
all 12822
imp 12823 130
imp 12824 130
all 12825
imp 12826 130
imp 12827 130
all 12828
imp 12829 130
imp 12830 130
all 12831
imp 12832 130
imp 12833 130
all 12834
imp 12835 130
imp 12836 130
all 12837
imp 12838 130
imp 12839 130
all 12840
imp 12841 130
imp 12842 130
all 12843
imp 12844 130
imp 12845 130
all 12846
imp 12847 130
imp 12848 130
all 12849
imp 12850 130
imp 12851 130
all 12852
imp 12853 130
spec 12627 80 10019
* 452 487
+ 3265 12856
+ 12857 456
+ 12858 12119
* 452 497
+ 12860 1773
+ 12861 475
+ 12862 12124
= 12859 12863
+ 475 12857
+ 12865 456
+ 12866 12130
+ 456 12861
+ 12868 475
+ 12869 12134
= 12867 12870
imp 12871 130
imp 12864 12872
imp 12873 130
* 497 706
* 487 714
+ 12875 12876
+ 12877 735
+ 12878 12189
* 487 706
* 497 714
+ 12880 12881
+ 12882 754
+ 12883 12193
= 12879 12884
* 497 724
* 487 733
+ 12886 12887
+ 12888 770
+ 12889 735
+ 12890 12199
* 487 724
* 497 733
+ 12892 12893
+ 12894 787
+ 12895 754
+ 12896 12204
= 12891 12897
imp 12898 130
imp 12885 12899
imp 12900 130
* 262 4211
* 253 3791
+ 12902 12903
+ 12904 2325
+ 12905 2333
+ 12906 0
* 253 4211
* 262 3791
+ 12908 12909
+ 12910 2341
+ 12911 2349
+ 12912 73
= 12907 12913
* 283 4211
* 273 3791
+ 12915 12916
+ 2355 12917
+ 12918 2325
+ 12919 2368
+ 12920 0
* 273 4211
* 283 3791
+ 12922 12923
+ 2373 12924
+ 12925 2341
+ 12926 2386
+ 12927 0
= 12921 12928
imp 12929 130
imp 12914 12930
imp 12931 130
imp 12932 130
all 12933
imp 12934 130
imp 12935 130
all 12936
imp 12937 130
imp 12938 130
all 12939
imp 12940 130
imp 12941 130
all 12942
imp 12943 130
imp 12944 130
all 12945
imp 12946 130
imp 12947 130
all 12948
imp 12949 130
imp 12950 130
all 12951
imp 12952 130
imp 12953 130
all 12954
imp 12955 130
+ 12905 1070
+ 12957 0
+ 12911 1086
+ 12959 73
= 12958 12960
+ 12919 1105
+ 12962 0
+ 12926 1123
+ 12964 0
= 12963 12965
imp 12966 130
imp 12961 12967
imp 12968 130
imp 12969 130
all 12970
imp 12971 130
imp 12972 130
all 12973
imp 12974 130
imp 12975 130
all 12976
imp 12977 130
imp 12978 130
all 12979
imp 12980 130
imp 12981 130
all 12982
imp 12983 130
imp 12984 130
all 12985
imp 12986 130
imp 12987 130
all 12988
imp 12989 130
imp 12990 130
all 12991
imp 12992 130
+ 487 0
= 1740 12994
imp 12995 10122
imp 12996 130
imp 12997 130
imp 12998 10138
imp 12999 130
imp 13000 130
imp 1153 13001
imp 13002 130
imp 13003 130
imp 12993 13004
imp 13005 130
imp 13006 130
imp 12956 13007
imp 13008 130
imp 13009 130
imp 824 13010
imp 13011 130
imp 13012 130
imp 181 13013
imp 13014 130
imp 13015 130
imp 12901 13016
imp 13017 130
imp 13018 130
imp 699 13019
imp 13020 130
imp 13021 130
imp 12186 13022
imp 13023 130
imp 13024 130
imp 12177 13025
imp 13026 130
imp 13027 130
imp 12158 13028
imp 13029 130
imp 13030 130
imp 12874 13031
imp 13032 130
imp 13033 130
all 13034
imp 13035 130
imp 13036 130
all 13037
imp 13038 130
imp 13039 130
all 13040
imp 13041 130
imp 13042 130
all 13043
imp 13044 130
imp 13045 130
all 13046
imp 13047 130
imp 13048 130
all 13049
imp 13050 130
imp 13051 130
all 13052
imp 13053 130
imp 13054 130
all 13055
imp 13056 130
imp 13057 130
all 13058
imp 13059 130
imp 13060 130
all 13061
imp 13062 130
imp 13063 130
all 13064
imp 13065 130
imp 13066 130
all 13067
imp 13068 130
imp 13069 130
all 13070
imp 13071 130
imp 13072 130
all 13073
imp 13074 130
imp 13075 130
all 13076
imp 13077 130
imp 13078 130
all 13079
imp 13080 130
imp 13081 130
all 13082
imp 13083 130
imp 13084 130
all 13085
imp 13086 130
spec 12852 82 10019
* 452 459
+ 1773 13089
* 452 461
+ 13091 88
+ 13090 13092
+ 13093 11948
+ 12856 460
+ 479 474
+ 13095 13096
+ 13097 11953
= 13094 13098
+ 13096 13090
+ 13100 13092
+ 13101 11959
+ 13092 13095
+ 13103 13096
+ 13104 11963
= 13102 13105
imp 13106 130
imp 13099 13107
imp 13108 130
* 459 714
+ 12880 13110
* 461 733
+ 725 13112
+ 13111 13113
+ 13114 12018
* 459 706
+ 13116 12876
* 461 724
+ 13118 753
+ 13117 13119
+ 13120 12022
= 13115 13121
* 459 733
+ 12892 13123
* 461 706
+ 13125 769
+ 13124 13126
+ 13127 13113
+ 13128 12028
* 459 724
+ 13130 12887
* 461 714
+ 785 13132
+ 13131 13133
+ 13134 13119
+ 13135 12033
= 13129 13136
imp 13137 130
imp 13122 13138
imp 13139 130
* 253 3270
+ 12909 13141
* 273 3261
+ 13143 2324
+ 13142 13144
+ 13145 2333
+ 13146 0
* 262 3270
+ 12903 13148
* 283 3261
+ 13150 2340
+ 13149 13151
+ 13152 2349
+ 13153 73
= 13147 13154
* 262 3261
+ 13156 2354
* 273 3270
+ 12923 13158
+ 13157 13159
+ 13160 13144
+ 13161 2368
+ 13162 0
* 253 3261
+ 13164 2372
* 283 3270
+ 12916 13166
+ 13165 13167
+ 13168 13151
+ 13169 2386
+ 13170 0
= 13163 13171
imp 13172 130
imp 13155 13173
imp 13174 130
imp 13175 130
all 13176
imp 13177 130
imp 13178 130
all 13179
imp 13180 130
imp 13181 130
all 13182
imp 13183 130
imp 13184 130
all 13185
imp 13186 130
imp 13187 130
all 13188
imp 13189 130
imp 13190 130
all 13191
imp 13192 130
imp 13193 130
all 13194
imp 13195 130
imp 13196 130
all 13197
imp 13198 130
+ 13145 1070
+ 13200 0
+ 13152 1086
+ 13202 73
= 13201 13203
+ 13161 1105
+ 13205 0
+ 13169 1123
+ 13207 0
= 13206 13208
imp 13209 130
imp 13204 13210
imp 13211 130
imp 13212 130
all 13213
imp 13214 130
imp 13215 130
all 13216
imp 13217 130
imp 13218 130
all 13219
imp 13220 130
imp 13221 130
all 13222
imp 13223 130
imp 13224 130
all 13225
imp 13226 130
imp 13227 130
all 13228
imp 13229 130
imp 13230 130
all 13231
imp 13232 130
imp 13233 130
all 13234
imp 13235 130
+ 459 0
= 12994 13237
+ 461 0
= 13239 10120
imp 13240 130
imp 13238 13241
imp 13242 130
imp 13243 130
imp 13244 10138
imp 13245 130
imp 13246 130
imp 1153 13247
imp 13248 130
imp 13249 130
imp 13236 13250
imp 13251 130
imp 13252 130
imp 13199 13253
imp 13254 130
imp 13255 130
imp 824 13256
imp 13257 130
imp 13258 130
imp 181 13259
imp 13260 130
imp 13261 130
imp 13140 13262
imp 13263 130
imp 13264 130
imp 699 13265
imp 13266 130
imp 13267 130
imp 12015 13268
imp 13269 130
imp 13270 130
imp 12006 13271
imp 13272 130
imp 13273 130
imp 11987 13274
imp 13275 130
imp 13276 130
imp 13109 13277
imp 13278 130
imp 13279 130
all 13280
imp 13281 130
imp 13282 130
all 13283
imp 13284 130
imp 13285 130
all 13286
imp 13287 130
imp 13288 130
all 13289
imp 13290 130
imp 13291 130
all 13292
imp 13293 130
imp 13294 130
all 13295
imp 13296 130
imp 13297 130
all 13298
imp 13299 130
imp 13300 130
all 13301
imp 13302 130
imp 13303 130
all 13304
imp 13305 130
imp 13306 130
all 13307
imp 13308 130
imp 13309 130
all 13310
imp 13311 130
imp 13312 130
all 13313
imp 13314 130
imp 13315 130
all 13316
imp 13317 130
imp 13318 130
all 13319
imp 13320 130
imp 13321 130
all 13322
imp 13323 130
imp 13324 130
all 13325
imp 13326 130
imp 13327 130
all 13328
imp 13329 130
spec 13085 85 10019
+ 460 13091
* 452 464
+ 13333 467
+ 13332 13334
+ 13335 11777
+ 13089 479
* 452 466
+ 465 13338
+ 13337 13339
+ 13340 11782
= 13336 13341
+ 13339 13332
+ 13343 13334
+ 13344 11788
+ 13334 13337
+ 13346 13339
+ 13347 11792
= 13345 13348
imp 13349 130
imp 13342 13350
imp 13351 130
+ 13116 13132
* 466 724
* 464 733
+ 13354 13355
+ 13353 13356
+ 13357 11847
+ 13125 13110
* 464 724
* 466 733
+ 13360 13361
+ 13359 13362
+ 13363 11851
= 13358 13364
+ 13130 13112
* 464 706
* 466 714
+ 13367 13368
+ 13366 13369
+ 13370 13356
+ 13371 11857
+ 13118 13123
* 466 706
* 464 714
+ 13374 13375
+ 13373 13376
+ 13377 13362
+ 13378 11862
= 13372 13379
imp 13380 130
imp 13365 13381
imp 13382 130
+ 13148 13164
* 273 3285
* 283 1735
+ 13385 13386
+ 13384 13387
+ 13388 2333
+ 13389 0
+ 13141 13156
* 283 3285
* 273 1735
+ 13392 13393
+ 13391 13394
+ 13395 2349
+ 13396 73
= 13390 13397
* 262 3285
* 253 1735
+ 13399 13400
+ 13166 13143
+ 13401 13402
+ 13403 13387
+ 13404 2368
+ 13405 0
* 253 3285
* 262 1735
+ 13407 13408
+ 13158 13150
+ 13409 13410
+ 13411 13394
+ 13412 2386
+ 13413 0
= 13406 13414
imp 13415 130
imp 13398 13416
imp 13417 130
imp 13418 130
all 13419
imp 13420 130
imp 13421 130
all 13422
imp 13423 130
imp 13424 130
all 13425
imp 13426 130
imp 13427 130
all 13428
imp 13429 130
imp 13430 130
all 13431
imp 13432 130
imp 13433 130
all 13434
imp 13435 130
imp 13436 130
all 13437
imp 13438 130
imp 13439 130
all 13440
imp 13441 130
+ 13388 1070
+ 13443 0
+ 13395 1086
+ 13445 73
= 13444 13446
+ 13404 1105
+ 13448 0
+ 13412 1123
+ 13450 0
= 13449 13451
imp 13452 130
imp 13447 13453
imp 13454 130
imp 13455 130
all 13456
imp 13457 130
imp 13458 130
all 13459
imp 13460 130
imp 13461 130
all 13462
imp 13463 130
imp 13464 130
all 13465
imp 13466 130
imp 13467 130
all 13468
imp 13469 130
imp 13470 130
all 13471
imp 13472 130
imp 13473 130
all 13474
imp 13475 130
imp 13476 130
all 13477
imp 13478 130
= 13237 13239
+ 464 0
+ 466 0
= 13481 13482
imp 13483 130
imp 13480 13484
imp 13485 130
imp 13486 130
imp 13487 10138
imp 13488 130
imp 13489 130
imp 1153 13490
imp 13491 130
imp 13492 130
imp 13479 13493
imp 13494 130
imp 13495 130
imp 13442 13496
imp 13497 130
imp 13498 130
imp 824 13499
imp 13500 130
imp 13501 130
imp 181 13502
imp 13503 130
imp 13504 130
imp 13383 13505
imp 13506 130
imp 13507 130
imp 699 13508
imp 13509 130
imp 13510 130
imp 11844 13511
imp 13512 130
imp 13513 130
imp 11835 13514
imp 13515 130
imp 13516 130
imp 11816 13517
imp 13518 130
imp 13519 130
imp 13352 13520
imp 13521 130
imp 13522 130
all 13523
imp 13524 130
imp 13525 130
all 13526
imp 13527 130
imp 13528 130
all 13529
imp 13530 130
imp 13531 130
all 13532
imp 13533 130
imp 13534 130
all 13535
imp 13536 130
imp 13537 130
all 13538
imp 13539 130
imp 13540 130
all 13541
imp 13542 130
imp 13543 130
all 13544
imp 13545 130
imp 13546 130
all 13547
imp 13548 130
imp 13549 130
all 13550
imp 13551 130
imp 13552 130
all 13553
imp 13554 130
imp 13555 130
all 13556
imp 13557 130
imp 13558 130
all 13559
imp 13560 130
imp 13561 130
all 13562
imp 13563 130
imp 13564 130
all 13565
imp 13566 130
imp 13567 130
all 13568
imp 13569 130
spec 13328 87 10019
+ 479 13333
+ 13338 6459
+ 13572 13573
+ 13574 11607
+ 13091 465
* 452 587
+ 467 13577
+ 13576 13578
+ 13579 11611
= 13575 13580
+ 13578 13572
+ 13582 13573
+ 13583 11617
+ 13573 13576
+ 13585 13578
+ 13586 11621
= 13584 13587
imp 13588 130
imp 13581 13589
imp 13590 130
+ 6036 318
+ 13592 315
+ 13593 11628
+ 6041 305
+ 13595 321
+ 13596 11631
= 13594 13597
+ 315 13595
+ 13599 315
+ 13600 11636
+ 321 13592
+ 13602 321
+ 13603 11640
= 13601 13604
imp 13605 130
imp 13598 13606
imp 13607 130
* 581 533
+ 13609 701
+ 13610 705
* 461 13611
* 581 535
+ 708 13613
+ 13614 713
* 464 13615
+ 13612 13616
* 581 538
+ 13618 718
+ 13619 722
+ 13620 705
* 587 13621
* 581 540
+ 726 13623
+ 13624 731
+ 13625 713
* 466 13626
+ 13622 13627
+ 13617 13628
+ 13629 11676
* 464 13611
* 461 13615
+ 13631 13632
* 466 13621
* 587 13626
+ 13634 13635
+ 13633 13636
+ 13637 11680
= 13630 13638
* 461 13621
* 464 13626
+ 13640 13641
* 466 13611
* 587 13615
+ 13643 13644
+ 13642 13645
+ 13646 13628
+ 13647 11686
* 464 13621
* 461 13626
+ 13649 13650
* 587 13611
* 466 13615
+ 13652 13653
+ 13651 13654
+ 13655 13636
+ 13656 11691
= 13648 13657
imp 13658 130
imp 13639 13659
imp 13660 130
= 151 7643
imp 13662 166
imp 13663 130
imp 13664 130
all 13665
imp 13666 130
imp 13667 130
all 13668
imp 13669 130
imp 13670 130
all 13671
imp 13672 130
imp 13673 130
all 13674
imp 13675 130
imp 13676 130
+ 13156 13407
* 283 477
+ 13393 13679
+ 13678 13680
+ 1855 2328
+ 13682 2332
+ 13681 13683
+ 13684 0
+ 13164 13399
* 273 477
+ 13386 13687
+ 13686 13688
+ 1864 2344
+ 13690 2348
+ 13689 13691
+ 13692 73
= 13685 13693
* 253 477
+ 13408 13695
+ 13150 13385
+ 13696 13697
+ 13698 13680
+ 1849 2365
+ 2363 13700
+ 13701 2332
+ 13699 13702
+ 13703 0
* 262 477
+ 13400 13705
+ 13143 13392
+ 13706 13707
+ 13708 13688
+ 1841 2383
+ 2381 13710
+ 13711 2348
+ 13709 13712
+ 13713 0
= 13704 13714
imp 13715 130
imp 13694 13716
imp 13717 130
imp 13718 130
all 13719
imp 13720 130
imp 13721 130
all 13722
imp 13723 130
imp 13724 130
all 13725
imp 13726 130
imp 13727 130
all 13728
imp 13729 130
imp 13730 130
all 13731
imp 13732 130
imp 13733 130
all 13734
imp 13735 130
imp 13736 130
all 13737
imp 13738 130
imp 13739 130
all 13740
imp 13741 130
+ 13681 1070
+ 13743 0
+ 13689 1086
+ 13745 73
= 13744 13746
+ 13699 1105
+ 13748 0
+ 13709 1123
+ 13750 0
= 13749 13751
imp 13752 130
imp 13747 13753
imp 13754 130
imp 13755 130
all 13756
imp 13757 130
imp 13758 130
all 13759
imp 13760 130
imp 13761 130
all 13762
imp 13763 130
imp 13764 130
all 13765
imp 13766 130
imp 13767 130
all 13768
imp 13769 130
imp 13770 130
all 13771
imp 13772 130
imp 13773 130
all 13774
imp 13775 130
imp 13776 130
all 13777
imp 13778 130
* 262 458
+ 13780 1058
+ 13781 1062
+ 13782 1070
+ 13783 0
* 253 458
+ 13785 1074
+ 13786 1078
+ 13787 1086
+ 13788 73
= 13784 13789
* 283 458
+ 13791 1094
+ 1092 13792
+ 13793 1062
+ 13794 1105
+ 13795 0
* 273 458
+ 13797 1112
+ 1110 13798
+ 13799 1078
+ 13800 1123
+ 13801 0
= 13796 13802
imp 13803 130
imp 13790 13804
imp 13805 130
imp 13806 130
all 13807
imp 13808 130
imp 13809 130
all 13810
imp 13811 130
imp 13812 130
all 13813
imp 13814 130
imp 13815 130
all 13816
imp 13817 130
imp 13818 130
all 13819
imp 13820 130
imp 13821 130
all 13822
imp 13823 130
imp 13824 130
all 13825
imp 13826 130
imp 13827 130
all 13828
imp 13829 130
= 13239 13481
+ 587 0
= 13482 13832
imp 13833 130
imp 13831 13834
imp 13835 130
imp 13836 130
+ 581 0
= 13838 10127
imp 13839 10131
imp 13840 130
imp 13841 130
imp 13842 10135
imp 13843 130
imp 13844 130
imp 13837 13845
imp 13846 130
imp 13847 130
imp 13830 13848
imp 13849 130
imp 13850 130
imp 13779 13851
imp 13852 130
imp 13853 130
imp 13742 13854
imp 13855 130
imp 13856 130
imp 824 13857
imp 13858 130
imp 13859 130
imp 13677 13860
imp 13861 130
imp 13862 130
imp 13661 13863
imp 13864 130
imp 13865 130
imp 699 13866
imp 13867 130
imp 13868 130
imp 11673 13869
imp 13870 130
imp 13871 130
imp 11664 13872
imp 13873 130
imp 13874 130
imp 13608 13875
imp 13876 130
imp 13877 130
imp 13591 13878
imp 13879 130
imp 13880 130
all 13881
imp 13882 130
imp 13883 130
all 13884
imp 13885 130
imp 13886 130
all 13887
imp 13888 130
imp 13889 130
all 13890
imp 13891 130
imp 13892 130
all 13893
imp 13894 130
imp 13895 130
all 13896
imp 13897 130
imp 13898 130
all 13899
imp 13900 130
imp 13901 130
all 13902
imp 13903 130
imp 13904 130
all 13905
imp 13906 130
imp 13907 130
all 13908
imp 13909 130
imp 13910 130
all 13911
imp 13912 130
imp 13913 130
all 13914
imp 13915 130
imp 13916 130
all 13917
imp 13918 130
imp 13919 130
all 13920
imp 13921 130
imp 13922 130
all 13923
imp 13924 130
spec 13568 184 10019
+ 13577 6036
+ 13339 13927
+ 13928 11440
* 452 581
+ 6459 13930
+ 13334 13931
+ 13932 11443
= 13929 13933
+ 13931 13339
+ 13935 13927
+ 13936 11448
+ 13927 13334
+ 13938 13931
+ 13939 11452
= 13937 13940
imp 13941 130
imp 13934 13942
imp 13943 130
+ 5618 315
+ 13945 11459
+ 5623 321
+ 13947 11462
= 13946 13948
+ 315 5623
+ 13950 315
+ 13951 11467
+ 321 5618
+ 13953 321
+ 13954 11471
= 13952 13955
imp 13956 130
imp 13949 13957
imp 13958 130
* 601 533
* 595 535
+ 13960 13961
+ 13962 705
* 464 13963
* 595 533
* 601 535
+ 13965 13966
+ 13967 713
* 466 13968
+ 13964 13969
* 601 538
* 595 540
+ 13971 13972
+ 13973 722
+ 13974 705
* 581 13975
* 595 538
* 601 540
+ 13977 13978
+ 13979 731
+ 13980 713
* 587 13981
+ 13976 13982
+ 13970 13983
+ 13984 11507
* 466 13963
* 464 13968
+ 13986 13987
* 587 13975
* 581 13981
+ 13989 13990
+ 13988 13991
+ 13992 11511
= 13985 13993
* 464 13975
* 466 13981
+ 13995 13996
* 587 13963
* 581 13968
+ 13998 13999
+ 13997 14000
+ 14001 13983
+ 14002 11517
* 466 13975
* 464 13981
+ 14004 14005
* 581 13963
* 587 13968
+ 14007 14008
+ 14006 14009
+ 14010 13991
+ 14011 11522
= 14003 14012
imp 14013 130
imp 13994 14014
imp 14015 130
imp 7262 166
imp 14017 130
imp 14018 130
all 14019
imp 14020 130
imp 14021 130
all 14022
imp 14023 130
imp 14024 130
all 14025
imp 14026 130
imp 14027 130
all 14028
imp 14029 130
imp 14030 130
+ 13687 13791
+ 13401 14032
* 17 487
+ 1865 14034
+ 14035 2332
+ 14033 14036
+ 14037 0
+ 13679 13797
+ 13409 14039
* 69 487
+ 1856 14041
+ 14042 2348
+ 14040 14043
+ 14044 73
= 14038 14045
+ 13705 13785
+ 14047 13394
+ 14048 14032
* 1 487
+ 1842 14050
+ 2363 14051
+ 14052 2332
+ 14049 14053
+ 14054 0
+ 13695 13780
+ 14056 13387
+ 14057 14039
* 5 487
+ 1850 14059
+ 2381 14060
+ 14061 2348
+ 14058 14062
+ 14063 0
= 14055 14064
imp 14065 130
imp 14046 14066
imp 14067 130
imp 14068 130
all 14069
imp 14070 130
imp 14071 130
all 14072
imp 14073 130
imp 14074 130
all 14075
imp 14076 130
imp 14077 130
all 14078
imp 14079 130
imp 14080 130
all 14081
imp 14082 130
imp 14083 130
all 14084
imp 14085 130
imp 14086 130
all 14087
imp 14088 130
imp 14089 130
all 14090
imp 14091 130
+ 14033 1070
+ 14093 0
+ 14040 1086
+ 14095 73
= 14094 14096
+ 14049 1105
+ 14098 0
+ 14058 1123
+ 14100 0
= 14099 14101
imp 14102 130
imp 14097 14103
imp 14104 130
imp 14105 130
all 14106
imp 14107 130
imp 14108 130
all 14109
imp 14110 130
imp 14111 130
all 14112
imp 14113 130
imp 14114 130
all 14115
imp 14116 130
imp 14117 130
all 14118
imp 14119 130
imp 14120 130
all 14121
imp 14122 130
imp 14123 130
all 14124
imp 14125 130
imp 14126 130
all 14127
imp 14128 130
* 262 497
* 253 487
+ 14130 14131
+ 14132 1062
+ 14133 1070
+ 14134 0
* 253 497
* 262 487
+ 14136 14137
+ 14138 1078
+ 14139 1086
+ 14140 73
= 14135 14141
* 283 497
* 273 487
+ 14143 14144
+ 1092 14145
+ 14146 1062
+ 14147 1105
+ 14148 0
* 273 497
* 283 487
+ 14150 14151
+ 1110 14152
+ 14153 1078
+ 14154 1123
+ 14155 0
= 14149 14156
imp 14157 130
imp 14142 14158
imp 14159 130
imp 14160 130
all 14161
imp 14162 130
imp 14163 130
all 14164
imp 14165 130
imp 14166 130
all 14167
imp 14168 130
imp 14169 130
all 14170
imp 14171 130
imp 14172 130
all 14173
imp 14174 130
imp 14175 130
all 14176
imp 14177 130
imp 14178 130
all 14179
imp 14180 130
imp 14181 130
all 14182
imp 14183 130
= 13832 13838
imp 14185 130
imp 13483 14186
imp 14187 130
imp 14188 130
+ 601 0
= 14190 1753
imp 14191 10131
imp 14192 130
imp 14193 130
imp 14194 10135
imp 14195 130
imp 14196 130
imp 14189 14197
imp 14198 130
imp 14199 130
imp 14184 14200
imp 14201 130
imp 14202 130
imp 14129 14203
imp 14204 130
imp 14205 130
imp 14092 14206
imp 14207 130
imp 14208 130
imp 824 14209
imp 14210 130
imp 14211 130
imp 14031 14212
imp 14213 130
imp 14214 130
imp 14016 14215
imp 14216 130
imp 14217 130
imp 699 14218
imp 14219 130
imp 14220 130
imp 11504 14221
imp 14222 130
imp 14223 130
imp 11495 14224
imp 14225 130
imp 14226 130
imp 13959 14227
imp 14228 130
imp 14229 130
imp 13944 14230
imp 14231 130
imp 14232 130
all 14233
imp 14234 130
imp 14235 130
all 14236
imp 14237 130
imp 14238 130
all 14239
imp 14240 130
imp 14241 130
all 14242
imp 14243 130
imp 14244 130
all 14245
imp 14246 130
imp 14247 130
all 14248
imp 14249 130
imp 14250 130
all 14251
imp 14252 130
imp 14253 130
all 14254
imp 14255 130
imp 14256 130
all 14257
imp 14258 130
imp 14259 130
all 14260
imp 14261 130
imp 14262 130
all 14263
imp 14264 130
imp 14265 130
all 14266
imp 14267 130
imp 14268 130
all 14269
imp 14270 130
imp 14271 130
all 14272
imp 14273 130
spec 13923 182 10019
+ 13930 5617
+ 13578 14276
+ 14277 11274
* 452 601
+ 6036 14279
+ 13573 14280
+ 14281 11277
= 14278 14282
+ 14280 13578
+ 14284 14276
+ 14285 11282
+ 14276 13573
+ 14287 14280
+ 14288 11286
= 14286 14289
imp 14290 130
imp 14283 14291
imp 14292 130
+ 4384 314
+ 5185 14294
+ 14295 11293
+ 4389 308
+ 5190 14297
+ 14298 11296
= 14296 14299
+ 14294 5190
+ 14301 14294
+ 14302 11301
+ 14297 5185
+ 14304 14297
+ 14305 11305
= 14303 14306
imp 14307 130
imp 14300 14308
imp 14309 130
* 739 535
+ 13965 14311
* 737 540
+ 703 14313
+ 14312 14314
* 466 14315
* 739 533
+ 14317 13961
* 737 538
+ 14319 712
+ 14318 14320
* 587 14321
+ 14316 14322
* 739 540
+ 13977 14324
* 737 533
+ 14326 721
+ 14325 14327
+ 14328 14314
* 601 14329
* 739 538
+ 14331 13972
* 737 535
+ 729 14333
+ 14332 14334
+ 14335 14320
* 581 14336
+ 14330 14337
+ 14323 14338
+ 14339 11341
* 587 14315
* 466 14321
+ 14341 14342
* 581 14329
* 601 14336
+ 14344 14345
+ 14343 14346
+ 14347 11345
= 14340 14348
* 466 14329
* 587 14336
+ 14350 14351
* 581 14315
* 601 14321
+ 14353 14354
+ 14352 14355
+ 14356 14338
+ 14357 11351
* 587 14329
* 466 14336
+ 14359 14360
* 601 14315
* 581 14321
+ 14362 14363
+ 14361 14364
+ 14365 14346
+ 14366 11356
= 14358 14367
imp 14368 130
imp 14349 14369
imp 14370 130
= 161 6871
imp 14372 130
imp 6869 14373
imp 14374 130
imp 14375 130
all 14376
imp 14377 130
imp 14378 130
all 14379
imp 14380 130
imp 14381 130
all 14382
imp 14383 130
imp 14384 130
all 14385
imp 14386 130
imp 14387 130
+ 13797 14143
+ 13696 14389
* 17 459
+ 14041 14391
* 1 461
+ 14393 2331
+ 14392 14394
+ 14390 14395
+ 14396 0
+ 13791 14150
+ 13706 14398
* 69 459
+ 14034 14400
* 5 461
+ 14402 2347
+ 14401 14403
+ 14399 14404
+ 14405 73
= 14397 14406
+ 13780 14136
+ 14408 13688
+ 14409 14389
* 69 461
+ 14411 2362
* 1 459
+ 14059 14413
+ 14412 14414
+ 14415 14394
+ 14410 14416
+ 14417 0
+ 13785 14130
+ 14419 13680
+ 14420 14398
* 17 461
+ 14422 2380
* 5 459
+ 14050 14424
+ 14423 14425
+ 14426 14403
+ 14421 14427
+ 14428 0
= 14418 14429
imp 14430 130
imp 14407 14431
imp 14432 130
imp 14433 130
all 14434
imp 14435 130
imp 14436 130
all 14437
imp 14438 130
imp 14439 130
all 14440
imp 14441 130
imp 14442 130
all 14443
imp 14444 130
imp 14445 130
all 14446
imp 14447 130
imp 14448 130
all 14449
imp 14450 130
imp 14451 130
all 14452
imp 14453 130
imp 14454 130
all 14455
imp 14456 130
+ 14390 1070
+ 14458 0
+ 14399 1086
+ 14460 73
= 14459 14461
+ 14410 1105
+ 14463 0
+ 14421 1123
+ 14465 0
= 14464 14466
imp 14467 130
imp 14462 14468
imp 14469 130
imp 14470 130
all 14471
imp 14472 130
imp 14473 130
all 14474
imp 14475 130
imp 14476 130
all 14477
imp 14478 130
imp 14479 130
all 14480
imp 14481 130
imp 14482 130
all 14483
imp 14484 130
imp 14485 130
all 14486
imp 14487 130
imp 14488 130
all 14489
imp 14490 130
imp 14491 130
all 14492
imp 14493 130
* 253 459
+ 14137 14495
* 273 461
+ 14497 1061
+ 14496 14498
+ 14499 1070
+ 14500 0
* 262 459
+ 14131 14502
* 283 461
+ 14504 1077
+ 14503 14505
+ 14506 1086
+ 14507 73
= 14501 14508
* 262 461
+ 14510 1091
* 273 459
+ 14151 14512
+ 14511 14513
+ 14514 14498
+ 14515 1105
+ 14516 0
* 253 461
+ 14518 1109
* 283 459
+ 14144 14520
+ 14519 14521
+ 14522 14505
+ 14523 1123
+ 14524 0
= 14517 14525
imp 14526 130
imp 14509 14527
imp 14528 130
imp 14529 130
all 14530
imp 14531 130
imp 14532 130
all 14533
imp 14534 130
imp 14535 130
all 14536
imp 14537 130
imp 14538 130
all 14539
imp 14540 130
imp 14541 130
all 14542
imp 14543 130
imp 14544 130
all 14545
imp 14546 130
imp 14547 130
all 14548
imp 14549 130
imp 14550 130
all 14551
imp 14552 130
= 13838 14190
imp 14554 130
imp 13833 14555
imp 14556 130
imp 14557 130
= 1756 1746
imp 14559 130
imp 1755 14560
imp 14561 130
imp 14562 130
imp 14563 10135
imp 14564 130
imp 14565 130
imp 14558 14566
imp 14567 130
imp 14568 130
imp 14553 14569
imp 14570 130
imp 14571 130
imp 14494 14572
imp 14573 130
imp 14574 130
imp 14457 14575
imp 14576 130
imp 14577 130
imp 824 14578
imp 14579 130
imp 14580 130
imp 14388 14581
imp 14582 130
imp 14583 130
imp 14371 14584
imp 14585 130
imp 14586 130
imp 699 14587
imp 14588 130
imp 14589 130
imp 11338 14590
imp 14591 130
imp 14592 130
imp 11329 14593
imp 14594 130
imp 14595 130
imp 14310 14596
imp 14597 130
imp 14598 130
imp 14293 14599
imp 14600 130
imp 14601 130
all 14602
imp 14603 130
imp 14604 130
all 14605
imp 14606 130
imp 14607 130
all 14608
imp 14609 130
imp 14610 130
all 14611
imp 14612 130
imp 14613 130
all 14614
imp 14615 130
imp 14616 130
all 14617
imp 14618 130
imp 14619 130
all 14620
imp 14621 130
imp 14622 130
all 14623
imp 14624 130
imp 14625 130
all 14626
imp 14627 130
imp 14628 130
all 14629
imp 14630 130
imp 14631 130
all 14632
imp 14633 130
imp 14634 130
all 14635
imp 14636 130
imp 14637 130
all 14638
imp 14639 130
spec 14272 189 10019
+ 14279 5184
+ 13931 14642
+ 14643 8123
* 452 595
+ 5617 14645
+ 13927 14646
+ 14647 8129
= 14644 14648
+ 14646 13931
+ 14650 14642
+ 14651 8135
+ 14642 13927
+ 14653 14646
+ 14654 8139
= 14652 14655
imp 14656 130
imp 14649 14657
imp 14658 130
+ 4813 3970
+ 14660 8146
+ 4818 3975
+ 14662 8149
= 14661 14663
+ 3970 4818
+ 14665 3970
+ 14666 8154
+ 3975 4813
+ 14668 3975
+ 14669 8158
= 14667 14670
imp 14671 130
imp 14664 14672
imp 14673 130
+ 14317 14333
* 744 538
* 742 540
+ 14676 14677
+ 14675 14678
* 587 14679
+ 14326 14311
* 742 538
* 744 540
+ 14682 14683
+ 14681 14684
* 581 14685
+ 14680 14686
+ 14331 14313
* 742 533
* 744 535
+ 14689 14690
+ 14688 14691
+ 14692 14678
* 595 14693
+ 14319 14324
* 744 533
* 742 535
+ 14696 14697
+ 14695 14698
+ 14699 14684
* 601 14700
+ 14694 14701
+ 14687 14702
+ 14703 11175
* 581 14679
* 587 14685
+ 14705 14706
* 601 14693
* 595 14700
+ 14708 14709
+ 14707 14710
+ 14711 11179
= 14704 14712
* 587 14693
* 581 14700
+ 14714 14715
* 601 14679
* 595 14685
+ 14717 14718
+ 14716 14719
+ 14720 14702
+ 14721 11185
* 581 14693
* 587 14700
+ 14723 14724
* 595 14679
* 601 14685
+ 14726 14727
+ 14725 14728
+ 14729 14710
+ 14730 11190
= 14722 14731
imp 14732 130
imp 14713 14733
imp 14734 130
+ 14047 14152
+ 14400 14422
* 1 464
* 5 466
+ 14738 14739
+ 14737 14740
+ 14736 14741
+ 14742 0
+ 14056 14145
+ 14391 14411
* 5 464
* 1 466
+ 14746 14747
+ 14745 14748
+ 14744 14749
+ 14750 73
= 14743 14751
+ 14132 14039
+ 14753 14152
* 69 464
* 17 466
+ 14755 14756
+ 14424 14393
+ 14757 14758
+ 14759 14740
+ 14754 14760
+ 14761 0
+ 14138 14032
+ 14763 14145
* 17 464
* 69 466
+ 14765 14766
+ 14413 14402
+ 14767 14768
+ 14769 14748
+ 14764 14770
+ 14771 0
= 14762 14772
imp 14773 130
imp 14752 14774
imp 14775 130
imp 14776 130
all 14777
imp 14778 130
imp 14779 130
all 14780
imp 14781 130
imp 14782 130
all 14783
imp 14784 130
imp 14785 130
all 14786
imp 14787 130
imp 14788 130
all 14789
imp 14790 130
imp 14791 130
all 14792
imp 14793 130
imp 14794 130
all 14795
imp 14796 130
imp 14797 130
all 14798
imp 14799 130
+ 14736 1070
+ 14801 0
+ 14744 1086
+ 14803 73
= 14802 14804
+ 14754 1105
+ 14806 0
+ 14764 1123
+ 14808 0
= 14807 14809
imp 14810 130
imp 14805 14811
imp 14812 130
imp 14813 130
all 14814
imp 14815 130
imp 14816 130
all 14817
imp 14818 130
imp 14819 130
all 14820
imp 14821 130
imp 14822 130
all 14823
imp 14824 130
imp 14825 130
all 14826
imp 14827 130
imp 14828 130
all 14829
imp 14830 130
imp 14831 130
all 14832
imp 14833 130
imp 14834 130
all 14835
imp 14836 130
+ 14502 14518
* 273 464
* 283 466
+ 14839 14840
+ 14838 14841
+ 14842 1070
+ 14843 0
+ 14495 14510
* 283 464
* 273 466
+ 14846 14847
+ 14845 14848
+ 14849 1086
+ 14850 73
= 14844 14851
* 262 464
* 253 466
+ 14853 14854
+ 14520 14497
+ 14855 14856
+ 14857 14841
+ 14858 1105
+ 14859 0
* 253 464
* 262 466
+ 14861 14862
+ 14512 14504
+ 14863 14864
+ 14865 14848
+ 14866 1123
+ 14867 0
= 14860 14868
imp 14869 130
imp 14852 14870
imp 14871 130
imp 14872 130
all 14873
imp 14874 130
imp 14875 130
all 14876
imp 14877 130
imp 14878 130
all 14879
imp 14880 130
imp 14881 130
all 14882
imp 14883 130
imp 14884 130
all 14885
imp 14886 130
imp 14887 130
all 14888
imp 14889 130
imp 14890 130
all 14891
imp 14892 130
imp 14893 130
all 14894
imp 14895 130
imp 14191 130
imp 14185 14897
imp 14898 130
imp 14899 130
= 1754 1756
= 1757 1763
imp 14902 130
imp 14901 14903
imp 14904 130
imp 14905 130
imp 14906 10135
imp 14907 130
imp 14908 130
imp 14900 14909
imp 14910 130
imp 14911 130
imp 14896 14912
imp 14913 130
imp 14914 130
imp 14837 14915
imp 14916 130
imp 14917 130
imp 14800 14918
imp 14919 130
imp 14920 130
imp 824 14921
imp 14922 130
imp 14923 130
imp 6516 14924
imp 14925 130
imp 14926 130
imp 14735 14927
imp 14928 130
imp 14929 130
imp 699 14930
imp 14931 130
imp 14932 130
imp 11172 14933
imp 14934 130
imp 14935 130
imp 8182 14936
imp 14937 130
imp 14938 130
imp 14674 14939
imp 14940 130
imp 14941 130
imp 14659 14942
imp 14943 130
imp 14944 130
all 14945
imp 14946 130
imp 14947 130
all 14948
imp 14949 130
imp 14950 130
all 14951
imp 14952 130
imp 14953 130
all 14954
imp 14955 130
imp 14956 130
all 14957
imp 14958 130
imp 14959 130
all 14960
imp 14961 130
imp 14962 130
all 14963
imp 14964 130
imp 14965 130
all 14966
imp 14967 130
imp 14968 130
all 14969
imp 14970 130
imp 14971 130
all 14972
imp 14973 130
imp 14974 130
all 14975
imp 14976 130
imp 14977 130
all 14978
imp 14979 130
spec 14638 187 10019
+ 14645 4812
+ 14280 14982
+ 14983 7838
* 452 739
+ 5184 14985
+ 14276 14986
+ 14987 7844
= 14984 14988
+ 14986 14280
+ 14990 14982
+ 14991 7850
+ 14982 14276
+ 14993 14986
+ 14994 7854
= 14992 14995
imp 14996 130
imp 14989 14997
imp 14998 130
+ 4385 3518
+ 15000 7861
+ 4390 3524
+ 15002 7864
= 15001 15003
+ 3518 4390
+ 15005 3518
+ 15006 7869
+ 3524 4385
+ 15008 3524
+ 15009 7873
= 15007 15010
imp 15011 130
imp 15004 15012
imp 15013 130
+ 3122 536
+ 15015 542
+ 15016 7880
+ 3113 548
+ 15018 552
+ 15019 7883
= 15017 15020
+ 542 15018
+ 15022 542
+ 15023 7888
+ 552 15015
+ 15025 552
+ 15026 7892
= 15024 15027
imp 15028 130
imp 15021 15029
imp 15030 130
+ 1950 14697
* 97 538
+ 15033 14683
+ 15032 15034
* 581 15035
+ 1942 14333
* 97 540
+ 14676 15038
+ 15037 15039
* 601 15040
+ 15036 15041
+ 14319 14677
* 97 535
+ 5273 15044
+ 15043 15045
+ 15046 15034
* 739 15047
+ 14682 14313
+ 2939 14690
+ 15049 15050
+ 15051 15039
* 595 15052
+ 15048 15053
+ 15042 15054
+ 15055 11066
* 601 15035
* 581 15040
+ 15057 15058
* 595 15047
* 739 15052
+ 15060 15061
+ 15059 15062
+ 15063 11070
= 15056 15064
* 581 15047
* 601 15052
+ 15066 15067
* 595 15035
* 739 15040
+ 15069 15070
+ 15068 15071
+ 15072 15054
+ 15073 11076
* 601 15047
* 581 15052
+ 15075 15076
* 739 15035
* 595 15040
+ 15078 15079
+ 15077 15080
+ 15081 15062
+ 15082 11081
= 15074 15083
imp 15084 130
imp 15065 15085
imp 15086 130
= 803 4421
imp 15088 809
imp 15089 130
imp 15090 130
all 15091
imp 15092 130
imp 15093 130
all 15094
imp 15095 130
imp 15096 130
all 15097
imp 15098 130
imp 15099 130
all 15100
imp 15101 130
imp 15102 130
+ 14408 14521
+ 14411 14765
* 5 587
+ 14747 15106
+ 15105 15107
+ 15104 15108
+ 15109 0
+ 14419 14513
+ 14422 14755
* 1 587
+ 14739 15113
+ 15112 15114
+ 15111 15115
+ 15116 73
= 15110 15117
+ 14496 14398
+ 15119 14521
* 17 587
+ 14766 15121
+ 14402 14738
+ 15122 15123
+ 15124 15107
+ 15120 15125
+ 15126 0
+ 14503 14389
+ 15128 14513
* 69 587
+ 14756 15130
+ 14393 14746
+ 15131 15132
+ 15133 15114
+ 15129 15134
+ 15135 0
= 15127 15136
imp 15137 130
imp 15118 15138
imp 15139 130
imp 15140 130
all 15141
imp 15142 130
imp 15143 130
all 15144
imp 15145 130
imp 15146 130
all 15147
imp 15148 130
imp 15149 130
all 15150
imp 15151 130
imp 15152 130
all 15153
imp 15154 130
imp 15155 130
all 15156
imp 15157 130
imp 15158 130
all 15159
imp 15160 130
imp 15161 130
all 15162
imp 15163 130
+ 7708 1065
+ 15165 1069
+ 15104 15166
+ 15167 0
+ 7712 1081
+ 15169 1085
+ 15111 15170
+ 15171 73
= 15168 15172
+ 7717 1102
+ 1100 15174
+ 15175 1069
+ 15120 15176
+ 15177 0
+ 7722 1120
+ 1118 15179
+ 15180 1085
+ 15129 15181
+ 15182 0
= 15178 15183
imp 15184 130
imp 15173 15185
imp 15186 130
imp 15187 130
all 15188
imp 15189 130
imp 15190 130
all 15191
imp 15192 130
imp 15193 130
all 15194
imp 15195 130
imp 15196 130
all 15197
imp 15198 130
imp 15199 130
all 15200
imp 15201 130
imp 15202 130
all 15203
imp 15204 130
imp 15205 130
all 15206
imp 15207 130
imp 15208 130
all 15209
imp 15210 130
+ 14510 14861
+ 14847 3029
+ 15212 15213
+ 15214 15166
+ 15215 0
+ 14518 14853
+ 14840 3047
+ 15217 15218
+ 15219 15170
+ 15220 73
= 15216 15221
+ 14862 3009
+ 14504 14839
+ 15223 15224
+ 15225 15213
+ 15226 15176
+ 15227 0
+ 14854 2993
+ 14497 14846
+ 15229 15230
+ 15231 15218
+ 15232 15181
+ 15233 0
= 15228 15234
imp 15235 130
imp 15222 15236
imp 15237 130
imp 15238 130
all 15239
imp 15240 130
imp 15241 130
all 15242
imp 15243 130
imp 15244 130
all 15245
imp 15246 130
imp 15247 130
all 15248
imp 15249 130
imp 15250 130
all 15251
imp 15252 130
imp 15253 130
all 15254
imp 15255 130
imp 15256 130
all 15257
imp 15258 130
imp 15259 130
all 15260
imp 15261 130
imp 1755 130
imp 14554 15263
imp 15264 130
imp 15265 130
imp 1765 130
imp 1758 15267
imp 15268 130
imp 15269 130
= 1766 1476
imp 15271 1481
imp 15272 130
imp 15273 130
imp 15274 130
imp 15270 15275
imp 15276 130
imp 15277 130
imp 15266 15278
imp 15279 130
imp 15280 130
imp 15262 15281
imp 15282 130
imp 15283 130
imp 15211 15284
imp 15285 130
imp 15286 130
imp 15164 15287
imp 15288 130
imp 15289 130
imp 15103 15290
imp 15291 130
imp 15292 130
imp 6093 15293
imp 15294 130
imp 15295 130
imp 15087 15296
imp 15297 130
imp 15298 130
imp 699 15299
imp 15300 130
imp 15301 130
imp 11063 15302
imp 15303 130
imp 15304 130
imp 15031 15305
imp 15306 130
imp 15307 130
imp 15014 15308
imp 15309 130
imp 15310 130
imp 14999 15311
imp 15312 130
imp 15313 130
all 15314
imp 15315 130
imp 15316 130
all 15317
imp 15318 130
imp 15319 130
all 15320
imp 15321 130
imp 15322 130
all 15323
imp 15324 130
imp 15325 130
all 15326
imp 15327 130
imp 15328 130
all 15329
imp 15330 130
imp 15331 130
all 15332
imp 15333 130
imp 15334 130
all 15335
imp 15336 130
imp 15337 130
all 15338
imp 15339 130
imp 15340 130
all 15341
imp 15342 130
imp 15343 130
all 15344
imp 15345 130
spec 14978 533 10019
+ 14985 4384
+ 14646 15348
+ 15349 7459
* 452 737
+ 4812 15351
+ 14642 15352
+ 15353 7465
= 15350 15354
+ 15352 14646
+ 15356 15348
+ 15357 7471
+ 15348 14642
+ 15359 15352
+ 15360 7475
= 15358 15361
imp 15362 130
imp 15355 15363
imp 15364 130
+ 3970 3114
+ 15366 7482
+ 3975 3123
+ 15368 7485
= 15367 15369
+ 3114 3975
+ 15371 3114
+ 15372 7490
+ 3123 3970
+ 15374 3123
+ 15375 7494
= 15373 15376
imp 15377 130
imp 15370 15378
imp 15379 130
+ 3129 542
+ 15381 7501
+ 3136 552
+ 15383 7504
= 15382 15384
+ 542 3136
+ 15386 542
+ 15387 7509
+ 552 3129
+ 15389 552
+ 15390 7513
= 15388 15391
imp 15392 130
imp 15385 15393
imp 15394 130
* 744 110
+ 1951 15396
* 79 538
+ 15398 15038
+ 15397 15399
* 601 15400
* 742 110
+ 5280 15402
* 79 540
+ 15033 15404
+ 15403 15405
* 595 15406
+ 15401 15407
+ 14684 2949
+ 15409 15399
* 737 15410
+ 14678 2958
+ 15412 15405
* 739 15413
+ 15411 15414
+ 15408 15415
+ 15416 10958
* 595 15400
* 601 15406
+ 15418 15419
* 739 15410
* 737 15413
+ 15421 15422
+ 15420 15423
+ 15424 10962
= 15417 15425
* 601 15410
* 595 15413
+ 15427 15428
* 739 15400
* 737 15406
+ 15430 15431
+ 15429 15432
+ 15433 15415
+ 15434 10968
* 595 15410
* 601 15413
+ 15436 15437
* 737 15400
* 739 15406
+ 15439 15440
+ 15438 15441
+ 15442 15423
+ 15443 10973
= 15435 15444
imp 15445 130
imp 15426 15446
imp 15447 130
imp 4007 809
imp 15449 130
imp 15450 130
all 15451
imp 15452 130
imp 15453 130
all 15454
imp 15455 130
imp 15456 130
all 15457
imp 15458 130
imp 15459 130
all 15460
imp 15461 130
imp 15462 130
+ 14132 14864
+ 15113 7717
+ 14757 15465
+ 15464 15466
+ 15467 0
+ 14138 14856
+ 15106 7722
+ 14767 15470
+ 15469 15471
+ 15472 73
= 15468 15473
+ 14838 14145
+ 15475 14864
+ 15130 7712
+ 15477 14748
+ 15478 15465
+ 15476 15479
+ 15480 0
+ 14845 14152
+ 15482 14856
+ 15121 7708
+ 15484 14740
+ 15485 15470
+ 15483 15486
+ 15487 0
= 15481 15488
imp 15489 130
imp 15474 15490
imp 15491 130
imp 15492 130
all 15493
imp 15494 130
imp 15495 130
all 15496
imp 15497 130
imp 15498 130
all 15499
imp 15500 130
imp 15501 130
all 15502
imp 15503 130
imp 15504 130
all 15505
imp 15506 130
imp 15507 130
all 15508
imp 15509 130
imp 15510 130
all 15511
imp 15512 130
imp 15513 130
all 15514
imp 15515 130
+ 7330 1069
+ 15464 15517
+ 15518 0
+ 7334 1085
+ 15469 15520
+ 15521 73
= 15519 15522
+ 1100 7339
+ 15524 1069
+ 15476 15525
+ 15526 0
+ 1118 7344
+ 15528 1085
+ 15483 15529
+ 15530 0
= 15527 15531
imp 15532 130
imp 15523 15533
imp 15534 130
imp 15535 130
all 15536
imp 15537 130
imp 15538 130
all 15539
imp 15540 130
imp 15541 130
all 15542
imp 15543 130
imp 15544 130
all 15545
imp 15546 130
imp 15547 130
all 15548
imp 15549 130
imp 15550 130
all 15551
imp 15552 130
imp 15553 130
all 15554
imp 15555 130
imp 15556 130
all 15557
imp 15558 130
+ 14855 3049
+ 15560 15517
+ 15561 0
+ 14863 3031
+ 15563 15520
+ 15564 73
= 15562 15565
+ 2995 14848
+ 15567 3049
+ 15568 15525
+ 15569 0
+ 3011 14841
+ 15571 3031
+ 15572 15529
+ 15573 0
= 15570 15574
imp 15575 130
imp 15566 15576
imp 15577 130
imp 15578 130
all 15579
imp 15580 130
imp 15581 130
all 15582
imp 15583 130
imp 15584 130
all 15585
imp 15586 130
imp 15587 130
all 15588
imp 15589 130
imp 15590 130
all 15591
imp 15592 130
imp 15593 130
all 15594
imp 15595 130
imp 15596 130
all 15597
imp 15598 130
imp 15599 130
all 15600
imp 15601 130
imp 14901 130
imp 14191 15603
imp 15604 130
imp 15605 130
= 1764 1766
imp 15607 130
imp 14902 15608
imp 15609 130
imp 15610 130
+ 110 0
= 1767 15612
imp 15613 1481
imp 15614 130
imp 15615 130
imp 15616 130
imp 15611 15617
imp 15618 130
imp 15619 130
imp 15606 15620
imp 15621 130
imp 15622 130
imp 15602 15623
imp 15624 130
imp 15625 130
imp 15559 15626
imp 15627 130
imp 15628 130
imp 15516 15629
imp 15630 130
imp 15631 130
imp 15463 15632
imp 15633 130
imp 15634 130
imp 5674 15635
imp 15636 130
imp 15637 130
imp 15448 15638
imp 15639 130
imp 15640 130
imp 699 15641
imp 15642 130
imp 15643 130
imp 10955 15644
imp 15645 130
imp 15646 130
imp 15395 15647
imp 15648 130
imp 15649 130
imp 15380 15650
imp 15651 130
imp 15652 130
imp 15365 15653
imp 15654 130
imp 15655 130
all 15656
imp 15657 130
imp 15658 130
all 15659
imp 15660 130
imp 15661 130
all 15662
imp 15663 130
imp 15664 130
all 15665
imp 15666 130
imp 15667 130
all 15668
imp 15669 130
imp 15670 130
all 15671
imp 15672 130
imp 15673 130
all 15674
imp 15675 130
imp 15676 130
all 15677
imp 15678 130
imp 15679 130
all 15680
imp 15681 130
imp 15682 130
all 15683
imp 15684 130
spec 15344 535 10019
+ 15351 3969
+ 14986 15687
+ 15688 7077
* 452 742
+ 4384 15690
+ 14982 15691
+ 15692 7083
= 15689 15693
+ 15691 14986
+ 15695 15687
+ 15696 7089
+ 15687 14982
+ 15698 15691
+ 15699 7093
= 15697 15700
imp 15701 130
imp 15694 15702
imp 15703 130
+ 3518 3529
+ 15705 7100
+ 3524 3535
+ 15707 7103
= 15706 15708
+ 3529 3524
+ 15710 3529
+ 15711 7108
+ 3535 3518
+ 15713 3535
+ 15714 7112
= 15712 15715
imp 15716 130
imp 15709 15717
imp 15718 130
+ 99 541
+ 3674 15720
+ 15721 7119
+ 83 551
+ 3666 15723
+ 15724 7122
= 15722 15725
+ 15720 3666
+ 15727 15720
+ 15728 7127
+ 15723 3674
+ 15730 15723
+ 15731 7131
= 15729 15732
imp 15733 130
imp 15726 15734
imp 15735 130
* 97 80
+ 15396 15737
+ 4060 15404
+ 15738 15739
* 595 15740
* 744 80
+ 2957 15742
* 79 82
* 122 540
+ 15744 15745
+ 15743 15746
* 739 15747
+ 15741 15748
* 744 82
+ 15750 15038
+ 15751 4470
+ 15752 15739
* 742 15753
* 97 82
+ 15755 14683
+ 15756 4476
+ 15757 15746
* 737 15758
+ 15754 15759
+ 15749 15760
+ 15761 10852
* 739 15740
* 595 15747
+ 15763 15764
* 737 15753
* 742 15758
+ 15766 15767
+ 15765 15768
+ 15769 10856
= 15762 15770
* 595 15753
* 739 15758
+ 15772 15773
* 737 15740
* 742 15747
+ 15775 15776
+ 15774 15777
+ 15778 15760
+ 15779 10862
* 739 15753
* 595 15758
+ 15781 15782
* 742 15740
* 737 15747
+ 15784 15785
+ 15783 15786
+ 15787 15768
+ 15788 10867
= 15780 15789
imp 15790 130
imp 15771 15791
imp 15792 130
= 806 3560
imp 15794 130
imp 3558 15795
imp 15796 130
imp 15797 130
all 15798
imp 15799 130
imp 15800 130
all 15801
imp 15802 130
imp 15803 130
all 15804
imp 15805 130
imp 15806 130
all 15807
imp 15808 130
imp 15809 130
+ 14496 15230
+ 7722 7338
+ 15122 15812
+ 15811 15813
+ 15814 0
+ 14503 15224
+ 7717 7343
+ 15131 15817
+ 15816 15818
+ 15819 73
= 15815 15820
+ 15212 14513
+ 15822 15230
+ 7708 7333
+ 15824 15114
+ 15825 15812
+ 15823 15826
+ 15827 0
+ 15217 14521
+ 15829 15224
+ 7712 7329
+ 15831 15107
+ 15832 15817
+ 15830 15833
+ 15834 0
= 15828 15835
imp 15836 130
imp 15821 15837
imp 15838 130
imp 15839 130
all 15840
imp 15841 130
imp 15842 130
all 15843
imp 15844 130
imp 15845 130
all 15846
imp 15847 130
imp 15848 130
all 15849
imp 15850 130
imp 15851 130
all 15852
imp 15853 130
imp 15854 130
all 15855
imp 15856 130
imp 15857 130
all 15858
imp 15859 130
imp 15860 130
all 15861
imp 15862 130
+ 3038 1068
+ 6944 15864
+ 15811 15865
+ 15866 0
+ 3056 1084
+ 6949 15868
+ 15816 15869
+ 15870 73
= 15867 15871
+ 3017 1099
+ 15873 6956
+ 15874 15864
+ 15823 15875
+ 15876 0
+ 3001 1117
+ 15878 6962
+ 15879 15868
+ 15830 15880
+ 15881 0
= 15877 15882
imp 15883 130
imp 15872 15884
imp 15885 130
imp 15886 130
all 15887
imp 15888 130
imp 15889 130
all 15890
imp 15891 130
imp 15892 130
all 15893
imp 15894 130
imp 15895 130
all 15896
imp 15897 130
imp 15898 130
all 15899
imp 15900 130
imp 15901 130
all 15902
imp 15903 130
imp 15904 130
all 15905
imp 15906 130
imp 15907 130
all 15908
imp 15909 130
+ 3030 3012
+ 15223 15911
+ 15912 15865
+ 15913 0
+ 3048 2996
+ 15229 15915
+ 15916 15869
+ 15917 73
= 15914 15918
+ 3010 3044
+ 15920 15218
+ 15921 15911
+ 15922 15875
+ 15923 0
+ 2994 3026
+ 15925 15213
+ 15926 15915
+ 15927 15880
+ 15928 0
= 15924 15929
imp 15930 130
imp 15919 15931
imp 15932 130
imp 15933 130
all 15934
imp 15935 130
imp 15936 130
all 15937
imp 15938 130
imp 15939 130
all 15940
imp 15941 130
imp 15942 130
all 15943
imp 15944 130
imp 15945 130
all 15946
imp 15947 130
imp 15948 130
all 15949
imp 15950 130
imp 15951 130
all 15952
imp 15953 130
imp 15954 130
all 15955
imp 15956 130
= 15612 10116
= 10117 1479
imp 15959 130
imp 15958 15960
imp 15961 130
imp 15962 130
imp 15963 130
imp 1772 15964
imp 15965 130
imp 15966 130
imp 1762 15967
imp 15968 130
imp 15969 130
imp 15957 15970
imp 15971 130
imp 15972 130
imp 15910 15973
imp 15974 130
imp 15975 130
imp 15863 15976
imp 15977 130
imp 15978 130
imp 15810 15979
imp 15980 130
imp 15981 130
imp 5241 15982
imp 15983 130
imp 15984 130
imp 15793 15985
imp 15986 130
imp 15987 130
imp 699 15988
imp 15989 130
imp 15990 130
imp 10849 15991
imp 15992 130
imp 15993 130
imp 15736 15994
imp 15995 130
imp 15996 130
imp 15719 15997
imp 15998 130
imp 15999 130
imp 15704 16000
imp 16001 130
imp 16002 130
all 16003
imp 16004 130
imp 16005 130
all 16006
imp 16007 130
imp 16008 130
all 16009
imp 16010 130
imp 16011 130
all 16012
imp 16013 130
imp 16014 130
all 16015
imp 16016 130
imp 16017 130
all 16018
imp 16019 130
imp 16020 130
all 16021
imp 16022 130
imp 16023 130
all 16024
imp 16025 130
imp 16026 130
all 16027
imp 16028 130
spec 15683 538 10019
+ 15690 3517
+ 15352 16031
+ 16032 6681
* 452 744
+ 3969 16034
+ 15348 16035
+ 16036 6687
= 16033 16037
+ 16035 15352
+ 16039 16031
+ 16040 6693
+ 16031 15348
+ 16042 16035
+ 16043 6697
= 16041 16044
imp 16045 130
imp 16038 16046
imp 16047 130
+ 3114 3129
+ 16049 6704
+ 3123 3136
+ 16051 6707
= 16050 16052
+ 3129 3123
+ 16054 3129
+ 16055 6712
+ 3136 3114
+ 16057 3136
+ 16058 6716
= 16056 16059
imp 16060 130
imp 16053 16061
imp 16062 130
+ 84 112
+ 16064 6723
+ 100 124
+ 16066 6726
= 16065 16067
+ 112 100
+ 16069 112
+ 16070 6731
+ 124 84
+ 16072 124
+ 16073 6735
= 16071 16074
imp 16075 130
imp 16068 16076
imp 16077 130
+ 15737 15744
* 122 87
+ 3617 16080
+ 16079 16081
* 739 16082
+ 4475 15755
* 122 85
+ 16085 1991
+ 16084 16086
* 737 16087
+ 16083 16088
* 97 85
* 79 87
+ 16090 16091
+ 16092 4054
+ 16093 16081
* 744 16094
* 79 85
* 97 87
+ 16096 16097
+ 16098 4061
+ 16099 16086
* 742 16100
+ 16095 16101
+ 16089 16102
+ 16103 10747
* 737 16082
* 739 16087
+ 16105 16106
* 742 16094
* 744 16100
+ 16108 16109
+ 16107 16110
+ 16111 10751
= 16104 16112
* 739 16094
* 737 16100
+ 16114 16115
* 742 16082
* 744 16087
+ 16117 16118
+ 16116 16119
+ 16120 16102
+ 16121 10757
* 737 16094
* 739 16100
+ 16123 16124
* 744 16082
* 742 16087
+ 16126 16127
+ 16125 16128
+ 16129 16110
+ 16130 10762
= 16122 16131
imp 16132 130
imp 16113 16133
imp 16134 130
+ 15477 7344
+ 14842 16136
+ 16137 0
+ 15484 7339
+ 14849 16139
+ 16140 73
= 16138 16141
+ 7330 15470
+ 16143 7344
+ 14858 16144
+ 16145 0
+ 7334 15465
+ 16147 7339
+ 14866 16148
+ 16149 0
= 16146 16150
imp 16151 130
imp 16142 16152
imp 16153 130
imp 16154 130
all 16155
imp 16156 130
imp 16157 130
all 16158
imp 16159 130
imp 16160 130
all 16161
imp 16162 130
imp 16163 130
all 16164
imp 16165 130
imp 16166 130
all 16167
imp 16168 130
imp 16169 130
all 16170
imp 16171 130
imp 16172 130
all 16173
imp 16174 130
imp 16175 130
all 16176
imp 16177 130
+ 14842 3006
+ 16179 0
+ 14849 3022
+ 16181 73
= 16180 16182
+ 14858 3041
+ 16184 0
+ 14866 3059
+ 16186 0
= 16185 16187
imp 16188 130
imp 16183 16189
imp 16190 130
imp 16191 130
all 16192
imp 16193 130
imp 16194 130
all 16195
imp 16196 130
imp 16197 130
all 16198
imp 16199 130
imp 16200 130
all 16201
imp 16202 130
imp 16203 130
all 16204
imp 16205 130
imp 16206 130
all 16207
imp 16208 130
imp 16209 130
all 16210
imp 16211 130
imp 16212 130
all 16213
imp 16214 130
imp 15613 130
imp 15607 16216
imp 16217 130
imp 16218 130
imp 10125 130
imp 16219 16220
imp 16221 130
imp 16222 130
imp 14906 16223
imp 16224 130
imp 16225 130
imp 3089 16226
imp 16227 130
imp 16228 130
imp 16215 16229
imp 16230 130
imp 16231 130
imp 16178 16232
imp 16233 130
imp 16234 130
imp 3111 16235
imp 16236 130
imp 16237 130
imp 4869 16238
imp 16239 130
imp 16240 130
imp 16135 16241
imp 16242 130
imp 16243 130
imp 699 16244
imp 16245 130
imp 16246 130
imp 6749 16247
imp 16248 130
imp 16249 130
imp 16078 16250
imp 16251 130
imp 16252 130
imp 16063 16253
imp 16254 130
imp 16255 130
imp 16048 16256
imp 16257 130
imp 16258 130
all 16259
imp 16260 130
imp 16261 130
all 16262
imp 16263 130
imp 16264 130
all 16265
imp 16266 130
imp 16267 130
all 16268
imp 16269 130
imp 16270 130
all 16271
imp 16272 130
imp 16273 130
all 16274
imp 16275 130
imp 16276 130
all 16277
imp 16278 130
imp 16279 130
all 16280
imp 16281 130
spec 16027 540 10019
+ 16034 3112
+ 15691 16284
+ 16285 6279
* 452 97
+ 3517 16287
+ 15687 16288
+ 16289 6285
= 16286 16290
+ 16288 15691
+ 16292 16284
+ 16293 6291
+ 16284 15687
+ 16295 16288
+ 16296 6295
= 16294 16297
imp 16298 130
imp 16291 16299
imp 16300 130
+ 3529 3674
+ 16302 6302
+ 3535 3666
+ 16304 6305
= 16303 16305
+ 3674 3535
+ 16307 3674
+ 16308 6310
+ 3666 3529
+ 16310 3666
+ 16311 6314
= 16309 16312
imp 16313 130
imp 16306 16314
imp 16315 130
+ 88 304
+ 3671 16317
+ 16318 6321
+ 111 312
+ 3675 16320
+ 16321 6324
= 16319 16322
+ 16317 3675
+ 16324 16317
+ 16325 6329
+ 16320 3671
+ 16327 16320
+ 16328 6333
= 16326 16329
imp 16330 130
imp 16323 16331
imp 16332 130
+ 305 575
+ 16334 579
+ 16335 3285
+ 16334 585
+ 16337 3261
= 16336 16338
+ 305 591
+ 590 16340
+ 16341 579
+ 16342 477
* 75 182
+ 16344 575
+ 590 16345
+ 16346 585
+ 16347 1735
= 16343 16348
imp 16349 130
imp 16339 16350
imp 16351 130
+ 3459 608
+ 16353 612
+ 16354 17
* 535 82
* 82 535
+ 16356 16357
+ 16358 620
+ 16359 69
= 16355 16360
* 82 538
+ 16362 625
* 538 82
+ 16364 628
+ 16363 16365
+ 16366 612
+ 16367 1
* 82 540
+ 633 16369
* 540 82
+ 16371 637
+ 16370 16372
+ 16373 620
+ 16374 5
= 16368 16375
imp 16376 130
imp 16361 16377
imp 16378 130
+ 1081 647
+ 16380 651
+ 16381 253
+ 1065 655
+ 16383 659
+ 16384 262
= 16382 16385
+ 1120 667
+ 665 16387
+ 16388 651
+ 16389 273
+ 1102 676
+ 674 16391
+ 16392 659
+ 16393 283
= 16390 16394
imp 16395 130
imp 16386 16396
imp 16397 130
imp 16398 130
imp 16379 16399
imp 16400 130
imp 16401 130
all 16402
imp 16403 130
imp 16404 130
all 16405
imp 16406 130
imp 16407 130
all 16408
imp 16409 130
imp 16410 130
all 16411
imp 16412 130
+ 15744 16085
+ 16414 1978
* 737 16415
+ 4060 16096
+ 16417 1993
* 742 16418
+ 16416 16419
* 122 184
+ 16091 16421
+ 16422 3611
+ 16423 1978
* 97 16424
* 79 184
+ 16080 16426
+ 16427 3618
+ 16428 1993
* 744 16429
+ 16425 16430
+ 16420 16431
+ 16432 10650
* 742 16415
* 737 16418
+ 16434 16435
* 744 16424
* 97 16429
+ 16437 16438
+ 16436 16439
+ 16440 10653
= 16433 16441
* 737 16424
* 742 16429
+ 16443 16444
* 744 16415
* 97 16418
+ 16446 16447
+ 16445 16448
+ 16449 16431
+ 16450 10658
* 742 16424
* 737 16429
+ 16452 16453
* 97 16415
* 744 16418
+ 16455 16456
+ 16454 16457
+ 16458 16439
+ 16459 10662
= 16451 16460
imp 16461 130
imp 16442 16462
imp 16463 130
+ 150 122
+ 156 79
= 16465 16466
+ 160 80
+ 163 110
= 16468 16469
imp 16470 130
imp 16467 16471
imp 16472 130
imp 16473 130
all 16474
imp 16475 130
imp 16476 130
all 16477
imp 16478 130
imp 16479 130
all 16480
imp 16481 130
imp 16482 130
all 16483
imp 16484 130
imp 16485 130
+ 15824 6962
+ 15214 16487
+ 16488 0
+ 15831 6956
+ 15219 16490
+ 16491 73
= 16489 16492
+ 6944 15817
+ 16494 6962
+ 15226 16495
+ 16496 0
+ 6949 15812
+ 16498 6956
+ 15232 16499
+ 16500 0
= 16497 16501
imp 16502 130
imp 16493 16503
imp 16504 130
imp 16505 130
all 16506
imp 16507 130
imp 16508 130
all 16509
imp 16510 130
imp 16511 130
all 16512
imp 16513 130
imp 16514 130
all 16515
imp 16516 130
imp 16517 130
all 16518
imp 16519 130
imp 16520 130
all 16521
imp 16522 130
imp 16523 130
all 16524
imp 16525 130
imp 16526 130
all 16527
imp 16528 130
+ 15214 6140
+ 16530 0
+ 15219 6143
+ 16532 73
= 16531 16533
+ 15226 6148
+ 16535 0
+ 15232 6152
+ 16537 0
= 16536 16538
imp 16539 130
imp 16534 16540
imp 16541 130
imp 16542 130
all 16543
imp 16544 130
imp 16545 130
all 16546
imp 16547 130
imp 16548 130
all 16549
imp 16550 130
imp 16551 130
all 16552
imp 16553 130
imp 16554 130
all 16555
imp 16556 130
imp 16557 130
all 16558
imp 16559 130
imp 16560 130
all 16561
imp 16562 130
imp 16563 130
all 16564
imp 16565 130
+ 3013 2356
+ 15920 16567
+ 16568 6140
+ 16569 0
+ 2997 2374
+ 15925 16571
+ 16572 6143
+ 16573 73
= 16570 16574
+ 3045 2336
+ 16576 15915
+ 16577 16567
+ 16578 6148
+ 16579 0
+ 3027 2320
+ 16581 15911
+ 16582 16571
+ 16583 6152
+ 16584 0
= 16580 16585
imp 16586 130
imp 16575 16587
imp 16588 130
imp 16589 130
all 16590
imp 16591 130
imp 16592 130
all 16593
imp 16594 130
imp 16595 130
all 16596
imp 16597 130
imp 16598 130
all 16599
imp 16600 130
imp 16601 130
all 16602
imp 16603 130
imp 16604 130
all 16605
imp 16606 130
imp 16607 130
all 16608
imp 16609 130
imp 16610 130
all 16611
imp 16612 130
imp 15958 130
imp 1768 16614
imp 16615 130
imp 16616 130
= 10117 10119
= 10120 10126
imp 16619 130
imp 16618 16620
imp 16621 130
imp 16622 130
imp 16623 130
imp 16617 16624
imp 16625 130
imp 16626 130
imp 15270 16627
imp 16628 130
imp 16629 130
imp 16613 16630
imp 16631 130
imp 16632 130
imp 16566 16633
imp 16634 130
imp 16635 130
imp 16529 16636
imp 16637 130
imp 16638 130
imp 16486 16639
imp 16640 130
imp 16641 130
imp 4441 16642
imp 16643 130
imp 16644 130
imp 16464 16645
imp 16646 130
imp 16647 130
imp 16413 16648
imp 16649 130
imp 16650 130
imp 16352 16651
imp 16652 130
imp 16653 130
imp 16333 16654
imp 16655 130
imp 16656 130
imp 16316 16657
imp 16658 130
imp 16659 130
imp 16301 16660
imp 16661 130
imp 16662 130
all 16663
imp 16664 130
imp 16665 130
all 16666
imp 16667 130
imp 16668 130
all 16669
imp 16670 130
imp 16671 130
all 16672
imp 16673 130
imp 16674 130
all 16675
imp 16676 130
imp 16677 130
all 16678
imp 16679 130
imp 16680 130
all 16681
imp 16682 130
spec 16280 262 10019
+ 16287 3122
+ 16035 16685
+ 16686 5857
* 452 79
+ 3112 16688
+ 16031 16689
+ 16690 5863
= 16687 16691
+ 16689 16035
+ 16693 16685
+ 16694 5869
+ 16685 16031
+ 16696 16689
+ 16697 5873
= 16695 16698
imp 16699 130
imp 16692 16700
imp 16701 130
+ 3129 84
+ 16703 5880
+ 3136 100
+ 16705 5883
= 16704 16706
+ 84 3136
+ 16708 84
+ 16709 5888
+ 100 3129
+ 16711 100
+ 16712 5892
= 16710 16713
imp 16714 130
imp 16707 16715
imp 16716 130
+ 2185 5899
+ 2187 5902
= 16718 16719
+ 2191 5907
+ 2194 5911
= 16721 16722
imp 16723 130
imp 16720 16724
imp 16725 130
+ 309 579
+ 16727 1735
+ 309 585
+ 16729 3285
= 16728 16730
* 75 187
+ 307 16732
+ 590 16733
+ 16734 579
+ 16735 458
* 75 189
+ 16737 308
+ 590 16738
+ 16739 585
+ 16740 477
= 16736 16741
imp 16742 130
imp 16731 16743
imp 16744 130
+ 3469 612
+ 16746 17
+ 3462 620
+ 16748 69
= 16747 16749
* 85 538
* 87 540
+ 16751 16752
* 538 85
* 540 87
+ 16754 16755
+ 16753 16756
+ 16757 612
+ 16758 1
* 87 538
* 85 540
+ 16760 16761
* 540 85
* 538 87
+ 16763 16764
+ 16762 16765
+ 16766 620
+ 16767 5
= 16759 16768
imp 16769 130
imp 16750 16770
imp 16771 130
+ 1100 651
+ 16773 253
+ 1118 659
+ 16775 262
= 16774 16776
+ 665 1085
+ 16778 651
+ 16779 273
+ 674 1069
+ 16781 659
+ 16782 283
= 16780 16783
imp 16784 130
imp 16777 16785
imp 16786 130
imp 16787 130
imp 16772 16788
imp 16789 130
imp 16790 130
all 16791
imp 16792 130
imp 16793 130
all 16794
imp 16795 130
imp 16796 130
all 16797
imp 16798 130
imp 16799 130
all 16800
imp 16801 130
+ 2012 2008
+ 16086 16803
* 742 16804
+ 1992 1979
+ 16081 16806
* 744 16807
+ 16805 16808
+ 16421 2025
+ 16810 3474
+ 16811 16803
* 79 16812
* 122 182
+ 1977 16814
+ 16815 3482
+ 16816 16806
* 97 16817
+ 16813 16818
+ 16809 16819
+ 16820 10557
* 744 16804
* 742 16807
+ 16822 16823
* 97 16812
* 79 16817
+ 16825 16826
+ 16824 16827
+ 16828 10559
= 16821 16829
* 742 16812
* 744 16817
+ 16831 16832
* 97 16804
* 79 16807
+ 16834 16835
+ 16833 16836
+ 16837 16819
+ 16838 10563
* 744 16812
* 742 16817
+ 16840 16841
* 79 16804
* 97 16807
+ 16843 16844
+ 16842 16845
+ 16846 16827
+ 16847 10566
= 16839 16848
imp 16849 130
imp 16830 16850
imp 16851 130
+ 150 110
+ 156 122
= 16853 16854
+ 160 82
+ 163 80
= 16856 16857
imp 16858 130
imp 16855 16859
imp 16860 130
imp 16861 130
all 16862
imp 16863 130
imp 16864 130
all 16865
imp 16866 130
imp 16867 130
all 16868
imp 16869 130
imp 16870 130
all 16871
imp 16872 130
imp 16873 130
+ 7330 3057
+ 15560 16875
+ 16876 0
+ 7334 3039
+ 15563 16878
+ 16879 73
= 16877 16880
+ 3002 7339
+ 16882 3057
+ 15568 16883
+ 16884 0
+ 3018 7344
+ 16886 3039
+ 15572 16887
+ 16888 0
= 16885 16889
imp 16890 130
imp 16881 16891
imp 16892 130
imp 16893 130
all 16894
imp 16895 130
imp 16896 130
all 16897
imp 16898 130
imp 16899 130
all 16900
imp 16901 130
imp 16902 130
all 16903
imp 16904 130
imp 16905 130
all 16906
imp 16907 130
imp 16908 130
all 16909
imp 16910 130
imp 16911 130
all 16912
imp 16913 130
imp 16914 130
all 16915
imp 16916 130
+ 15560 5721
+ 16918 0
+ 15563 5723
+ 16920 73
= 16919 16921
+ 15568 5727
+ 16923 0
+ 15572 5730
+ 16925 0
= 16924 16926
imp 16927 130
imp 16922 16928
imp 16929 130
imp 16930 130
all 16931
imp 16932 130
imp 16933 130
all 16934
imp 16935 130
imp 16936 130
all 16937
imp 16938 130
imp 16939 130
all 16940
imp 16941 130
imp 16942 130
all 16943
imp 16944 130
imp 16945 130
all 16946
imp 16947 130
imp 16948 130
all 16949
imp 16950 130
imp 16951 130
all 16952
imp 16953 130
+ 3028 2376
+ 16955 5721
+ 16956 0
+ 3046 2358
+ 16958 5723
+ 16959 73
= 16957 16960
+ 2322 3014
+ 16962 2376
+ 16963 5727
+ 16964 0
+ 2338 2998
+ 16966 2358
+ 16967 5730
+ 16968 0
= 16965 16969
imp 16970 130
imp 16961 16971
imp 16972 130
imp 16973 130
all 16974
imp 16975 130
imp 16976 130
all 16977
imp 16978 130
imp 16979 130
all 16980
imp 16981 130
imp 16982 130
all 16983
imp 16984 130
imp 16985 130
all 16986
imp 16987 130
imp 16988 130
all 16989
imp 16990 130
imp 16991 130
all 16992
imp 16993 130
imp 16994 130
all 16995
imp 16996 130
imp 10118 130
imp 15613 16998
imp 16999 130
imp 17000 130
imp 10128 130
imp 10121 17002
imp 17003 130
imp 17004 130
imp 17005 130
imp 17001 17006
imp 17007 130
imp 17008 130
imp 15611 17009
imp 17010 130
imp 17011 130
imp 16997 17012
imp 17013 130
imp 17014 130
imp 16954 17015
imp 17016 130
imp 17017 130
imp 16917 17018
imp 17019 130
imp 17020 130
imp 16874 17021
imp 17022 130
imp 17023 130
imp 4026 17024
imp 17025 130
imp 17026 130
imp 16852 17027
imp 17028 130
imp 17029 130
imp 16802 17030
imp 17031 130
imp 17032 130
imp 16745 17033
imp 17034 130
imp 17035 130
imp 16726 17036
imp 17037 130
imp 17038 130
imp 16717 17039
imp 17040 130
imp 17041 130
imp 16702 17042
imp 17043 130
imp 17044 130
all 17045
imp 17046 130
imp 17047 130
all 17048
imp 17049 130
imp 17050 130
all 17051
imp 17052 130
imp 17053 130
all 17054
imp 17055 130
imp 17056 130
all 17057
imp 17058 130
imp 17059 130
all 17060
imp 17061 130
spec 16681 253 10019
+ 16688 3115
+ 16288 17064
+ 17065 5435
* 452 122
+ 3122 17067
+ 16284 17068
+ 17069 5441
= 17066 17070
+ 17068 16288
+ 17072 17064
+ 17073 5447
+ 17064 16284
+ 17075 17068
+ 17076 5451
= 17074 17077
imp 17078 130
imp 17071 17079
imp 17080 130
+ 3674 3671
+ 17082 5458
+ 3666 3675
+ 17084 5461
= 17083 17085
+ 3671 3666
+ 17087 3671
+ 17088 5466
+ 3675 3674
+ 17090 3675
+ 17091 5470
= 17089 17092
imp 17093 130
imp 17086 17094
imp 17095 130
+ 305 320
+ 16317 17097
+ 17098 5477
+ 318 307
+ 16320 17100
+ 17101 5480
= 17099 17102
+ 17097 16320
+ 17104 17097
+ 17105 5485
+ 17100 16317
+ 17107 17100
+ 17108 5489
= 17106 17109
imp 17110 130
imp 17103 17111
imp 17112 130
+ 308 534
* 75 535
+ 17115 578
+ 17114 17116
+ 17117 477
+ 548 584
+ 17114 17119
+ 17120 1735
= 17118 17121
+ 548 578
* 75 533
+ 308 17124
+ 17123 17125
+ 17126 17116
+ 17127 497
+ 16732 534
+ 17123 17129
+ 17130 17119
+ 17131 458
= 17128 17132
imp 17133 130
imp 17122 17134
imp 17135 130
* 540 182
+ 17137 718
+ 2039 17138
+ 17139 17
+ 208 619
+ 2045 17141
+ 17142 69
= 17140 17143
+ 2050 727
* 540 184
+ 2052 17146
+ 17145 17147
+ 17148 17138
+ 17149 1
+ 216 16752
+ 16755 215
+ 17151 17152
+ 17153 17141
+ 17154 5
= 17150 17155
imp 17156 130
imp 17144 17157
imp 17158 130
+ 269 650
+ 2068 17160
+ 17161 253
+ 279 658
+ 2072 17163
+ 17164 262
= 17162 17165
+ 256 664
+ 17167 2078
+ 17168 17160
+ 17169 273
+ 247 673
+ 17171 2083
+ 17172 17163
+ 17173 283
= 17170 17174
imp 17175 130
imp 17166 17176
imp 17177 130
imp 17178 130
imp 17159 17179
imp 17180 130
imp 17181 130
all 17182
imp 17183 130
imp 17184 130
all 17185
imp 17186 130
imp 17187 130
all 17188
imp 17189 130
imp 17190 130
all 17191
imp 17192 130
* 744 1997
* 97 1982
+ 17194 17195
* 122 2032
* 79 2015
+ 17197 17198
+ 17196 17199
+ 17200 10465
* 97 1997
* 744 1982
+ 17202 17203
* 79 2032
* 122 2015
+ 17205 17206
+ 17204 17207
+ 17208 10467
= 17201 17209
* 744 2032
* 97 2015
+ 17211 17212
* 79 1997
* 122 1982
+ 17214 17215
+ 17213 17216
+ 17217 17199
+ 17218 10471
* 97 2032
* 744 2015
+ 17220 17221
* 122 1997
* 79 1982
+ 17223 17224
+ 17222 17225
+ 17226 17207
+ 17227 10474
= 17219 17228
imp 17229 130
imp 17210 17230
imp 17231 130
+ 150 80
+ 156 110
= 17233 17234
+ 160 85
+ 163 82
= 17236 17237
imp 17238 130
imp 17235 17239
imp 17240 130
imp 17241 130
all 17242
imp 17243 130
imp 17244 130
all 17245
imp 17246 130
imp 17247 130
all 17248
imp 17249 130
imp 17250 130
all 17251
imp 17252 130
imp 17253 130
+ 6944 6150
+ 15912 17255
+ 17256 0
+ 6949 6146
+ 15916 17258
+ 17259 73
= 17257 17260
+ 6139 6956
+ 17262 6150
+ 15922 17263
+ 17264 0
+ 6142 6962
+ 17266 6146
+ 15927 17267
+ 17268 0
= 17265 17269
imp 17270 130
imp 17261 17271
imp 17272 130
imp 17273 130
all 17274
imp 17275 130
imp 17276 130
all 17277
imp 17278 130
imp 17279 130
all 17280
imp 17281 130
imp 17282 130
all 17283
imp 17284 130
imp 17285 130
all 17286
imp 17287 130
imp 17288 130
all 17289
imp 17290 130
imp 17291 130
all 17292
imp 17293 130
imp 17294 130
all 17295
imp 17296 130
+ 15912 5292
+ 17298 0
+ 15916 5295
+ 17300 73
= 17299 17301
+ 15922 5300
+ 17303 0
+ 15927 5304
+ 17305 0
= 17304 17306
imp 17307 130
imp 17302 17308
imp 17309 130
imp 17310 130
all 17311
imp 17312 130
imp 17313 130
all 17314
imp 17315 130
imp 17316 130
all 17317
imp 17318 130
imp 17319 130
all 17320
imp 17321 130
imp 17322 130
all 17323
imp 17324 130
imp 17325 130
all 17326
imp 17327 130
imp 17328 130
all 17329
imp 17330 130
imp 17331 130
all 17332
imp 17333 130
+ 2357 2339
+ 16576 17335
+ 17336 5292
+ 17337 0
+ 2375 2323
+ 16581 17339
+ 17340 5295
+ 17341 73
= 17338 17342
+ 2337 2371
+ 17344 16571
+ 17345 17335
+ 17346 5300
+ 17347 0
+ 2321 2353
+ 17349 16567
+ 17350 17339
+ 17351 5304
+ 17352 0
= 17348 17353
imp 17354 130
imp 17343 17355
imp 17356 130
imp 17357 130
all 17358
imp 17359 130
imp 17360 130
all 17361
imp 17362 130
imp 17363 130
all 17364
imp 17365 130
imp 17366 130
all 17367
imp 17368 130
imp 17369 130
all 17370
imp 17371 130
imp 17372 130
all 17373
imp 17374 130
imp 17375 130
all 17376
imp 17377 130
imp 17378 130
all 17379
imp 17380 130
imp 16618 130
imp 15958 17382
imp 17383 130
imp 17384 130
= 10127 10129
imp 17386 130
imp 16619 17387
imp 17388 130
imp 17389 130
imp 17390 130
imp 17385 17391
imp 17392 130
imp 17393 130
imp 1772 17394
imp 17395 130
imp 17396 130
imp 17381 17397
imp 17398 130
imp 17399 130
imp 17334 17400
imp 17401 130
imp 17402 130
imp 17297 17403
imp 17404 130
imp 17405 130
imp 17254 17406
imp 17407 130
imp 17408 130
imp 3577 17409
imp 17410 130
imp 17411 130
imp 17232 17412
imp 17413 130
imp 17414 130
imp 17193 17415
imp 17416 130
imp 17417 130
imp 17136 17418
imp 17419 130
imp 17420 130
imp 17113 17421
imp 17422 130
imp 17423 130
imp 17096 17424
imp 17425 130
imp 17426 130
imp 17081 17427
imp 17428 130
imp 17429 130
all 17430
imp 17431 130
imp 17432 130
all 17433
imp 17434 130
imp 17435 130
all 17436
imp 17437 130
imp 17438 130
all 17439
imp 17440 130
imp 17441 130
all 17442
imp 17443 130
spec 17060 283 10019
+ 17067 3116
+ 16689 17446
+ 17447 5007
* 452 110
+ 3115 17449
+ 16685 17450
+ 17451 5013
= 17448 17452
+ 17450 16689
+ 17454 17446
+ 17455 5019
+ 17446 16685
+ 17457 17450
+ 17458 5023
= 17456 17459
imp 17460 130
imp 17453 17461
imp 17462 130
+ 16064 5030
+ 16066 5033
= 17464 17465
+ 16070 5038
+ 16073 5042
= 17467 17468
imp 17469 130
imp 17466 17470
imp 17471 130
+ 508 5049
+ 512 5052
= 17473 17474
+ 518 5057
+ 524 5061
= 17476 17477
imp 17478 130
imp 17475 17479
imp 17480 130
+ 534 548
* 75 538
+ 17483 551
+ 17482 17484
+ 17485 458
* 75 540
+ 539 17487
+ 17482 17488
+ 17489 477
= 17486 17490
+ 539 551
+ 534 17115
+ 17492 17493
+ 17494 17484
+ 17495 487
+ 17124 548
+ 17492 17497
+ 17498 17488
+ 17499 497
= 17496 17500
imp 17501 130
imp 17491 17502
imp 17503 130
* 85 187
+ 2057 17505
+ 16806 17506
* 97 17507
* 87 187
+ 1980 17509
+ 16803 17510
* 79 17511
+ 17508 17512
* 82 187
+ 2026 17514
+ 2029 2050
+ 17515 17516
+ 17517 17506
* 110 17518
* 80 187
+ 1995 17520
+ 2044 1994
+ 17521 17522
+ 17523 17510
* 122 17524
+ 17519 17525
+ 17513 17526
+ 17527 5078
* 79 17507
* 97 17511
+ 17529 17530
* 122 17518
* 110 17524
+ 17532 17533
+ 17531 17534
+ 17535 5082
= 17528 17536
* 97 17518
* 79 17524
+ 17538 17539
* 122 17507
* 110 17511
+ 17541 17542
+ 17540 17543
+ 17544 17526
+ 17545 5088
* 79 17518
* 97 17524
+ 17547 17548
* 110 17507
* 122 17511
+ 17550 17551
+ 17549 17552
+ 17553 17534
+ 17554 5093
= 17546 17555
imp 17556 130
imp 17537 17557
imp 17558 130
+ 2999 2333
+ 17560 0
+ 3015 2349
+ 17562 73
= 17561 17563
+ 3033 2368
+ 17565 0
+ 3051 2386
+ 17567 0
= 17566 17568
imp 17569 130
imp 17564 17570
imp 17571 130
imp 17572 130
all 17573
imp 17574 130
imp 17575 130
all 17576
imp 17577 130
imp 17578 130
all 17579
imp 17580 130
imp 17581 130
all 17582
imp 17583 130
imp 17584 130
all 17585
imp 17586 130
imp 17587 130
all 17588
imp 17589 130
imp 17590 130
all 17591
imp 17592 130
imp 17593 130
all 17594
imp 17595 130
imp 10134 130
imp 10125 17597
imp 17598 130
imp 17599 130
imp 16219 17600
imp 17601 130
imp 17602 130
imp 10078 17603
imp 17604 130
imp 17605 130
imp 17596 17606
imp 17607 130
imp 17608 130
imp 3089 17609
imp 17610 130
imp 17611 130
imp 181 17612
imp 17613 130
imp 17614 130
imp 3111 17615
imp 17616 130
imp 17617 130
imp 17559 17618
imp 17619 130
imp 17620 130
imp 303 17621
imp 17622 130
imp 17623 130
imp 17504 17624
imp 17625 130
imp 17626 130
imp 17481 17627
imp 17628 130
imp 17629 130
imp 17472 17630
imp 17631 130
imp 17632 130
imp 17463 17633
imp 17634 130
imp 17635 130
all 17636
imp 17637 130
imp 17638 130
all 17639
imp 17640 130
imp 17641 130
all 17642
imp 17643 130
imp 17644 130
all 17645
imp 17646 130
spec 17442 273 10019
+ 17449 81
+ 17068 17649
+ 17650 4636
+ 3116 472
+ 17064 17652
+ 17653 4642
= 17651 17654
+ 17652 17068
+ 17656 17649
+ 17657 4648
+ 17649 17064
+ 17659 17652
+ 17660 4652
= 17658 17661
imp 17662 130
imp 17655 17663
imp 17664 130
+ 16318 4659
+ 16321 4662
= 17666 17667
+ 16325 4667
+ 16328 4671
= 17669 17670
imp 17671 130
imp 17668 17672
imp 17673 130
+ 308 547
+ 17097 17675
+ 17676 4678
+ 314 534
+ 17100 17678
+ 17679 4681
= 17677 17680
+ 17675 17100
+ 17682 17675
+ 17683 4686
+ 17678 17097
+ 17685 17678
+ 17686 4690
= 17684 17687
imp 17688 130
imp 17681 17689
imp 17690 130
+ 548 539
+ 17487 574
+ 17692 17693
+ 17694 497
+ 551 597
+ 17692 17696
+ 17697 458
= 17695 17698
+ 551 574
+ 548 17483
+ 17700 17701
+ 17702 17693
+ 17703 459
+ 17115 539
+ 17700 17705
+ 17706 17696
+ 17707 487
= 17704 17708
imp 17709 130
imp 17699 17710
imp 17711 130
* 533 187
+ 17713 729
+ 2046 17714
+ 17715 17
+ 219 607
+ 2040 17717
+ 17718 69
= 17716 17719
+ 225 720
* 533 189
+ 228 17722
+ 17721 17723
+ 17724 17714
+ 17725 1
+ 211 708
* 533 182
+ 17728 210
+ 17727 17729
+ 17730 17717
+ 17731 5
= 17726 17732
imp 17733 130
imp 17720 17734
imp 17735 130
+ 259 666
+ 2077 17737
+ 17738 253
+ 250 675
+ 2082 17740
+ 17741 535
= 17739 17742
+ 276 654
+ 17744 2073
+ 17745 17737
+ 17746 273
+ 266 646
+ 17748 2069
+ 17749 17740
+ 17750 283
= 17747 17751
imp 17752 130
imp 17743 17753
imp 17754 130
imp 17755 130
imp 17736 17756
imp 17757 130
imp 17758 130
all 17759
imp 17760 130
imp 17761 130
all 17762
imp 17763 130
imp 17764 130
all 17765
imp 17766 130
imp 17767 130
all 17768
imp 17769 130
* 87 533
+ 234 17771
+ 1981 17772
* 79 17773
+ 17509 700
+ 1996 17775
* 122 17776
+ 17774 17777
* 85 533
+ 17514 17779
+ 17780 2051
+ 17781 17772
* 80 17782
* 82 533
+ 17505 17784
+ 17785 2058
+ 17786 17775
* 110 17787
+ 17783 17788
+ 17778 17789
* 464 253
+ 17791 4705
+ 17792 3878
+ 17790 17793
* 122 17773
* 79 17776
+ 17795 17796
* 110 17782
* 80 17787
+ 17798 17799
+ 17797 17800
* 461 253
+ 17802 4278
+ 17803 3872
+ 17801 17804
= 17794 17805
* 79 17782
* 122 17787
+ 17807 17808
* 110 17773
* 80 17776
+ 17810 17811
+ 17809 17812
+ 17813 17789
* 587 253
+ 17815 3860
+ 4715 17816
+ 17817 3878
+ 17814 17818
* 122 17782
* 79 17787
+ 17820 17821
* 80 17773
* 110 17776
+ 17823 17824
+ 17822 17825
+ 17826 17800
* 466 253
+ 17828 3344
+ 4720 17829
+ 17830 3872
+ 17827 17831
= 17819 17832
imp 17833 130
imp 17806 17834
imp 17835 130
+ 150 85
+ 156 82
= 17837 17838
+ 160 184
+ 163 87
= 17840 17841
imp 17842 130
imp 17839 17843
imp 17844 130
imp 17845 130
all 17846
imp 17847 130
imp 17848 130
all 17849
imp 17850 130
imp 17851 130
all 17852
imp 17853 130
imp 17854 130
all 17855
imp 17856 130
imp 17857 130
+ 16568 4487
+ 17859 0
+ 16572 4490
+ 17861 73
= 17860 17862
+ 16578 4495
+ 17864 0
+ 16583 4499
+ 17866 0
= 17865 17867
imp 17868 130
imp 17863 17869
imp 17870 130
imp 17871 130
all 17872
imp 17873 130
imp 17874 130
all 17875
imp 17876 130
imp 17877 130
all 17878
imp 17879 130
imp 17880 130
all 17881
imp 17882 130
imp 17883 130
all 17884
imp 17885 130
imp 17886 130
all 17887
imp 17888 130
imp 17889 130
all 17890
imp 17891 130
imp 17892 130
all 17893
imp 17894 130
+ 2340 1093
+ 17344 17896
+ 17897 4487
+ 17898 0
+ 2324 1111
+ 17349 17900
+ 17901 4490
+ 17902 73
= 17899 17903
+ 2372 1073
+ 17905 17339
+ 17906 17896
+ 17907 4495
+ 17908 0
+ 2354 1057
+ 17910 17335
+ 17911 17900
+ 17912 4499
+ 17913 0
= 17909 17914
imp 17915 130
imp 17904 17916
imp 17917 130
imp 17918 130
all 17919
imp 17920 130
imp 17921 130
all 17922
imp 17923 130
imp 17924 130
all 17925
imp 17926 130
imp 17927 130
all 17928
imp 17929 130
imp 17930 130
all 17931
imp 17932 130
imp 17933 130
all 17934
imp 17935 130
imp 17936 130
all 17937
imp 17938 130
imp 17939 130
all 17940
imp 17941 130
imp 1747 130
imp 17386 17943
imp 17944 130
imp 17945 130
imp 17946 130
imp 16623 17947
imp 17948 130
imp 17949 130
imp 16617 17950
imp 17951 130
imp 17952 130
imp 17942 17953
imp 17954 130
imp 17955 130
imp 17895 17956
imp 17957 130
imp 17958 130
imp 16613 17959
imp 17960 130
imp 17961 130
imp 17858 17962
imp 17963 130
imp 17964 130
imp 16486 17965
imp 17966 130
imp 17967 130
imp 17836 17968
imp 17969 130
imp 17970 130
imp 17770 17971
imp 17972 130
imp 17973 130
imp 17712 17974
imp 17975 130
imp 17976 130
imp 17691 17977
imp 17978 130
imp 17979 130
imp 17674 17980
imp 17981 130
imp 17982 130
imp 17665 17983
imp 17984 130
imp 17985 130
all 17986
imp 17987 130
imp 17988 130
all 17989
imp 17990 130
imp 17991 130
all 17992
imp 17993 130
spec 17645 69 10019
+ 17450 473
+ 17996 4209
+ 17446 454
+ 17998 4215
= 17997 17999
+ 454 17450
+ 18001 473
+ 18002 4221
+ 473 17446
+ 18004 454
+ 18005 4225
= 18003 18006
imp 18007 130
imp 18000 18008
imp 18009 130
+ 2185 4232
+ 2187 4235
= 18011 18012
+ 2191 4240
+ 2194 4244
= 18014 18015
imp 18016 130
imp 18013 18017
imp 18018 130
+ 315 537
+ 18020 4251
+ 321 549
+ 18022 4254
= 18021 18023
+ 537 321
+ 18025 537
+ 18026 4259
+ 549 315
+ 18028 549
+ 18029 4263
= 18027 18030
imp 18031 130
imp 18024 18032
imp 18033 130
+ 17492 598
+ 18035 487
+ 17492 592
+ 18037 497
= 18036 18038
+ 576 17488
+ 18040 598
+ 18041 461
+ 576 17484
+ 18043 592
+ 18044 459
= 18042 18045
imp 18046 130
imp 18039 18047
imp 18048 130
+ 220 617
+ 18050 17
+ 212 609
+ 18052 69
= 18051 18053
* 535 187
+ 17722 18055
+ 722 18056
+ 18057 617
+ 18058 1
* 535 189
+ 18060 17713
+ 731 18061
+ 18062 609
+ 18063 5
= 18059 18064
imp 18065 130
imp 18054 18066
imp 18067 130
+ 267 677
+ 18069 540
+ 277 668
+ 18071 538
= 18070 18072
+ 648 260
+ 18074 677
+ 18075 273
+ 656 251
+ 18077 668
+ 18078 283
= 18076 18079
imp 18080 130
imp 18073 18081
imp 18082 130
imp 18083 130
imp 18068 18084
imp 18085 130
imp 18086 130
all 18087
imp 18088 130
imp 18089 130
all 18090
imp 18091 130
imp 18092 130
all 18093
imp 18094 130
imp 18095 130
all 18096
imp 18097 130
+ 17510 710
* 122 18099
+ 17506 702
* 110 18101
+ 18100 18102
* 87 535
+ 17779 18104
+ 18105 226
+ 18106 710
* 82 18107
* 85 535
+ 17771 18109
+ 18110 235
+ 18111 702
* 80 18112
+ 18108 18113
+ 18103 18114
* 466 283
* 464 273
+ 18116 18117
+ 18118 3371
+ 18115 18119
* 110 18099
* 122 18101
+ 18121 18122
* 80 18107
* 82 18112
+ 18124 18125
+ 18123 18126
* 464 283
* 466 273
+ 18128 18129
+ 18130 3362
+ 18127 18131
= 18120 18132
* 122 18107
* 110 18112
+ 18134 18135
* 80 18099
* 82 18101
+ 18137 18138
+ 18136 18139
+ 18140 18114
* 581 283
* 587 273
+ 18142 18143
+ 4288 18144
+ 18145 3371
+ 18141 18146
* 110 18107
* 122 18112
+ 18148 18149
* 82 18099
* 80 18101
+ 18151 18152
+ 18150 18153
+ 18154 18126
* 587 283
* 581 273
+ 18156 18157
+ 4293 18158
+ 18159 3362
+ 18155 18160
= 18147 18161
imp 18162 130
imp 18133 18163
imp 18164 130
+ 150 87
+ 156 85
= 18166 18167
+ 160 182
+ 163 184
= 18169 18170
imp 18171 130
imp 18168 18172
imp 18173 130
imp 18174 130
all 18175
imp 18176 130
imp 18177 130
all 18178
imp 18179 130
imp 18180 130
all 18181
imp 18182 130
imp 18183 130
all 18184
imp 18185 130
imp 18186 130
+ 16955 4071
+ 18188 0
+ 16958 4073
+ 18190 73
= 18189 18191
+ 16963 4077
+ 18193 0
+ 16967 4080
+ 18195 0
= 18194 18196
imp 18197 130
imp 18192 18198
imp 18199 130
imp 18200 130
all 18201
imp 18202 130
imp 18203 130
all 18204
imp 18205 130
imp 18206 130
all 18207
imp 18208 130
imp 18209 130
all 18210
imp 18211 130
imp 18212 130
all 18213
imp 18214 130
imp 18215 130
all 18216
imp 18217 130
imp 18218 130
all 18219
imp 18220 130
imp 18221 130
all 18222
imp 18223 130
+ 2355 1113
+ 18225 4071
+ 18226 0
+ 2373 1095
+ 18228 4073
+ 18229 73
= 18227 18230
+ 1059 2341
+ 18232 1113
+ 18233 4077
+ 18234 0
+ 1075 2325
+ 18236 1095
+ 18237 4080
+ 18238 0
= 18235 18239
imp 18240 130
imp 18231 18241
imp 18242 130
imp 18243 130
all 18244
imp 18245 130
imp 18246 130
all 18247
imp 18248 130
imp 18249 130
all 18250
imp 18251 130
imp 18252 130
all 18253
imp 18254 130
imp 18255 130
all 18256
imp 18257 130
imp 18258 130
all 18259
imp 18260 130
imp 18261 130
all 18262
imp 18263 130
imp 18264 130
all 18265
imp 18266 130
imp 1477 130
imp 10130 18268
imp 18269 130
imp 18270 130
imp 18271 130
imp 17005 18272
imp 18273 130
imp 18274 130
imp 17001 18275
imp 18276 130
imp 18277 130
imp 18267 18278
imp 18279 130
imp 18280 130
imp 18224 18281
imp 18282 130
imp 18283 130
imp 16997 18284
imp 18285 130
imp 18286 130
imp 18187 18287
imp 18288 130
imp 18289 130
imp 16874 18290
imp 18291 130
imp 18292 130
imp 18165 18293
imp 18294 130
imp 18295 130
imp 18098 18296
imp 18297 130
imp 18298 130
imp 18049 18299
imp 18300 130
imp 18301 130
imp 18034 18302
imp 18303 130
imp 18304 130
imp 18019 18305
imp 18306 130
imp 18307 130
imp 18010 18308
imp 18309 130
imp 18310 130
all 18311
imp 18312 130
imp 18313 130
all 18314
imp 18315 130
spec 17992 17 10019
+ 453 86
+ 17652 18318
+ 18319 3789
+ 99 455
+ 17649 18321
+ 18322 3795
= 18320 18323
+ 18321 17652
+ 18325 18318
+ 18326 3802
+ 18318 17649
+ 18328 18321
+ 18329 3807
= 18327 18330
imp 18331 130
imp 18324 18332
imp 18333 130
+ 17098 3814
+ 17101 3817
= 18335 18336
+ 17105 3822
+ 17108 3826
= 18338 18339
imp 18340 130
imp 18337 18341
imp 18342 130
+ 548 550
+ 17675 18344
+ 18345 3833
+ 536 539
+ 17678 18347
+ 18348 3836
= 18346 18349
+ 18344 17678
+ 18351 18344
+ 18352 3841
+ 18347 17675
+ 18354 18347
+ 18355 3845
= 18353 18356
imp 18357 130
imp 18350 18358
imp 18359 130
+ 591 583
+ 17700 18361
+ 18362 459
+ 575 577
+ 17700 18364
+ 18365 487
= 18363 18366
+ 575 583
+ 18368 17696
+ 18369 18361
+ 18370 464
+ 18368 17693
+ 18372 18364
+ 18373 461
= 18371 18374
imp 18375 130
imp 18367 18376
imp 18377 130
+ 637 633
+ 17717 18379
+ 18380 17
+ 608 618
+ 17714 18382
+ 18383 69
= 18381 18384
+ 721 624
+ 18055 627
+ 18386 18387
+ 18388 18379
+ 18389 1
+ 616 703
* 538 187
+ 18392 615
+ 18391 18393
+ 18394 18382
+ 18395 5
= 18390 18396
imp 18397 130
imp 18385 18398
imp 18399 130
+ 667 657
+ 17744 18401
+ 18402 262
+ 676 649
+ 17748 18404
+ 18405 540
= 18403 18406
+ 655 672
+ 18408 17740
+ 18409 18401
+ 18410 273
+ 647 663
+ 18412 17737
+ 18413 18404
+ 18414 253
= 18411 18415
imp 18416 130
imp 18407 18417
imp 18418 130
imp 18419 130
imp 18400 18420
imp 18421 130
imp 18422 130
all 18423
imp 18424 130
imp 18425 130
all 18426
imp 18427 130
imp 18428 130
all 18429
imp 18430 130
imp 18431 130
all 18432
imp 18433 130
+ 730 726
+ 17775 18435
* 110 18436
+ 701 711
+ 17772 18438
* 80 18439
+ 18437 18440
+ 18104 717
+ 18442 17721
+ 18443 18435
* 85 18444
+ 709 16760
+ 18446 17727
+ 18447 18438
* 82 18448
+ 18445 18449
+ 18441 18450
+ 18143 3865
+ 3352 3355
+ 18452 18453
+ 18451 18454
* 80 18436
* 110 18439
+ 18456 18457
* 82 18444
* 85 18448
+ 18459 18460
+ 18458 18461
+ 18129 3351
+ 3364 3370
+ 18463 18464
+ 18462 18465
= 18455 18466
* 110 18444
* 80 18448
+ 18468 18469
* 82 18436
* 85 18439
+ 18471 18472
+ 18470 18473
+ 18474 18450
+ 3344 3871
* 601 273
+ 18477 3343
+ 18476 18478
+ 18479 18453
+ 18475 18480
* 80 18444
* 110 18448
+ 18482 18483
* 85 18436
* 82 18439
+ 18485 18486
+ 18484 18487
+ 18488 18461
+ 3860 3361
+ 18157 3372
+ 18490 18491
+ 18492 18464
+ 18489 18493
= 18481 18494
imp 18495 130
imp 18467 18496
imp 18497 130
+ 150 184
+ 156 87
= 18499 18500
+ 160 189
+ 163 182
= 18502 18503
imp 18504 130
imp 18501 18505
imp 18506 130
imp 18507 130
all 18508
imp 18509 130
imp 18510 130
all 18511
imp 18512 130
imp 18513 130
all 18514
imp 18515 130
imp 18516 130
all 18517
imp 18518 130
imp 18519 130
+ 17336 3630
+ 18521 0
+ 17340 3634
+ 18523 73
= 18522 18524
+ 17346 3640
+ 18526 0
+ 17351 3645
+ 18528 0
= 18527 18529
imp 18530 130
imp 18525 18531
imp 18532 130
imp 18533 130
all 18534
imp 18535 130
imp 18536 130
all 18537
imp 18538 130
imp 18539 130
all 18540
imp 18541 130
imp 18542 130
all 18543
imp 18544 130
imp 18545 130
all 18546
imp 18547 130
imp 18548 130
all 18549
imp 18550 130
imp 18551 130
all 18552
imp 18553 130
imp 18554 130
all 18555
imp 18556 130
+ 1094 1076
+ 17905 18558
+ 18559 3630
+ 18560 0
+ 1112 1060
+ 17910 18562
+ 18563 3634
+ 18564 73
= 18561 18565
+ 1074 1108
+ 18567 17900
+ 18568 18558
+ 18569 3640
+ 18570 0
+ 1058 1090
+ 18572 17896
+ 18573 18562
+ 18574 3645
+ 18575 0
= 18571 18576
imp 18577 130
imp 18566 18578
imp 18579 130
imp 18580 130
all 18581
imp 18582 130
imp 18583 130
all 18584
imp 18585 130
imp 18586 130
all 18587
imp 18588 130
imp 18589 130
all 18590
imp 18591 130
imp 18592 130
all 18593
imp 18594 130
imp 18595 130
all 18596
imp 18597 130
imp 18598 130
all 18599
imp 18600 130
imp 18601 130
all 18602
imp 18603 130
imp 1752 130
imp 17390 18605
imp 18606 130
imp 18607 130
imp 17385 18608
imp 18609 130
imp 18610 130
imp 18604 18611
imp 18612 130
imp 18613 130
imp 18557 18614
imp 18615 130
imp 18616 130
imp 17381 18617
imp 18618 130
imp 18619 130
imp 18520 18620
imp 18621 130
imp 18622 130
imp 17254 18623
imp 18624 130
imp 18625 130
imp 18498 18626
imp 18627 130
imp 18628 130
imp 18434 18629
imp 18630 130
imp 18631 130
imp 18378 18632
imp 18633 130
imp 18634 130
imp 18360 18635
imp 18636 130
imp 18637 130
imp 18343 18638
imp 18639 130
imp 18640 130
imp 18334 18641
imp 18642 130
imp 18643 130
all 18644
imp 18645 130
spec 18314 5 10019
imp 3381 10156
imp 18648 130
imp 18649 130
imp 699 18650
imp 18651 130
imp 18652 130
imp 3342 18653
imp 18654 130
imp 18655 130
imp 3333 18656
imp 18657 130
imp 18658 130
imp 3314 18659
imp 18660 130
imp 18661 130
imp 3295 18662
imp 18663 130
spec 18644 1 10019
mp 3295 10019 10019
mp 3314 10019 10019
mp 3333 10019 10019
mp 3342 10019 10019
mp 699 10019 10019
mp 3381 10019 10019
mp 181 10019 10019
mp 824 10019 10019
* 80 69
+ 18674 6230
+ 18675 5833
+ 18676 5030
* 80 17
+ 6241 18678
+ 18679 5846
+ 18680 5033
= 18677 18681
* 80 5
+ 18683 6254
+ 18684 5820
+ 18685 5833
+ 18686 5038
* 80 1
+ 6267 18688
+ 18689 5809
+ 18690 5846
+ 18691 5042
= 18687 18692
imp 18693 130
imp 18682 18694
imp 18695 130
imp 18696 130
all 18697
imp 18698 130
imp 18699 130
all 18700
imp 18701 130
imp 18702 130
all 18703
imp 18704 130
imp 18705 130
all 18706
imp 18707 130
+ 1899 1918
* 110 5
+ 18710 1902
+ 18709 18711
+ 18712 5007
+ 1909 1892
* 110 1
+ 1894 18715
+ 18714 18716
+ 18717 5013
= 18713 18718
+ 1915 1895
* 110 17
+ 1917 18721
+ 18720 18722
+ 18723 18711
+ 18724 5019
+ 1901 1907
* 110 69
+ 18727 1910
+ 18726 18728
+ 18729 18716
+ 18730 5023
= 18725 18731
imp 18732 130
imp 18719 18733
imp 18734 130
imp 18735 130
all 18736
imp 18737 130
imp 18738 130
all 18739
imp 18740 130
imp 18741 130
all 18742
imp 18743 130
imp 18744 130
all 18745
imp 18746 130
* 262 6683
* 253 6281
+ 18748 18749
* 273 5859
* 283 5437
+ 18751 18752
+ 18750 18753
* 69 5009
* 17 4638
+ 18755 18756
* 1 4211
* 5 3791
+ 18758 18759
+ 18757 18760
+ 18754 18761
+ 18762 0
* 253 6683
* 262 6281
+ 18764 18765
* 283 5859
* 273 5437
+ 18767 18768
+ 18766 18769
* 17 5009
* 69 4638
+ 18771 18772
* 5 4211
* 1 3791
+ 18774 18775
+ 18773 18776
+ 18770 18777
+ 18778 73
= 18763 18779
* 262 5859
* 253 5437
+ 18781 18782
* 283 6683
* 273 6281
+ 18784 18785
+ 18783 18786
+ 18787 18753
* 69 4211
* 17 3791
+ 18789 18790
* 5 5009
* 1 4638
+ 18792 18793
+ 18791 18794
+ 18795 18760
+ 18788 18796
+ 18797 0
* 253 5859
* 262 5437
+ 18799 18800
* 273 6683
* 283 6281
+ 18802 18803
+ 18801 18804
+ 18805 18769
* 17 4211
* 69 3791
+ 18807 18808
* 1 5009
* 5 4638
+ 18810 18811
+ 18809 18812
+ 18813 18776
+ 18806 18814
+ 18815 0
= 18798 18816
imp 18817 130
imp 18780 18818
imp 18819 130
imp 18820 130
all 18821
imp 18822 130
imp 18823 130
all 18824
imp 18825 130
imp 18826 130
all 18827
imp 18828 130
imp 18829 130
all 18830
imp 18831 130
imp 18832 130
all 18833
imp 18834 130
imp 18835 130
all 18836
imp 18837 130
imp 18838 130
all 18839
imp 18840 130
imp 18841 130
all 18842
imp 18843 130
* 262 7079
+ 18845 18764
+ 18785 18767
+ 18846 18847
* 69 5437
+ 18849 18771
+ 18793 18774
+ 18850 18851
+ 18848 18852
+ 18853 0
* 253 7079
+ 18855 18748
+ 18803 18751
+ 18856 18857
* 17 5437
+ 18859 18755
+ 18811 18758
+ 18860 18861
+ 18858 18862
+ 18863 73
= 18854 18864
+ 18765 18799
* 283 7079
+ 18867 18802
+ 18866 18868
+ 18869 18847
+ 18772 18807
* 5 5437
+ 18872 18810
+ 18871 18873
+ 18874 18851
+ 18870 18875
+ 18876 0
+ 18749 18781
* 273 7079
+ 18879 18784
+ 18878 18880
+ 18881 18857
+ 18756 18789
* 1 5437
+ 18884 18792
+ 18883 18885
+ 18886 18861
+ 18882 18887
+ 18888 0
= 18877 18889
imp 18890 130
imp 18865 18891
imp 18892 130
imp 18893 130
all 18894
imp 18895 130
imp 18896 130
all 18897
imp 18898 130
imp 18899 130
all 18900
imp 18901 130
imp 18902 130
all 18903
imp 18904 130
imp 18905 130
all 18906
imp 18907 130
imp 18908 130
all 18909
imp 18910 130
imp 18911 130
all 18912
imp 18913 130
imp 18914 130
all 18915
imp 18916 130
+ 1897 5435
+ 1904 5441
= 18918 18919
+ 1913 5447
+ 1921 5451
= 18921 18922
imp 18923 130
imp 18920 18924
imp 18925 130
imp 18926 130
all 18927
imp 18928 130
imp 18929 130
all 18930
imp 18931 130
imp 18932 130
all 18933
imp 18934 130
imp 18935 130
all 18936
imp 18937 130
+ 18727 18678
+ 403 6254
+ 18939 18940
+ 18941 5458
+ 18674 18721
+ 6267 389
+ 18943 18944
+ 18945 5461
= 18942 18946
+ 18710 18688
+ 6241 438
+ 18948 18949
+ 18950 18940
+ 18951 5466
+ 18683 18715
+ 420 6230
+ 18953 18954
+ 18955 18944
+ 18956 5470
= 18952 18957
imp 18958 130
imp 18947 18959
imp 18960 130
imp 18961 130
all 18962
imp 18963 130
imp 18964 130
all 18965
imp 18966 130
imp 18967 130
all 18968
imp 18969 130
imp 18970 130
all 18971
imp 18972 130
= 1007 17237
imp 18974 130
imp 17235 18975
imp 18976 130
imp 18977 130
all 18978
imp 18979 130
imp 18980 130
all 18981
imp 18982 130
imp 18983 130
all 18984
imp 18985 130
imp 18986 130
all 18987
imp 18988 130
imp 18989 130
+ 2365 650
+ 5291 18991
+ 17336 18992
+ 18993 0
+ 2383 658
+ 5294 18995
+ 17340 18996
+ 18997 73
= 18994 18998
+ 2344 664
+ 19000 5298
+ 19001 18991
+ 17346 19002
+ 19003 0
+ 2328 673
+ 19005 5302
+ 19006 18995
+ 17351 19007
+ 19008 0
= 19004 19009
imp 19010 130
imp 18999 19011
imp 19012 130
imp 19013 130
all 19014
imp 19015 130
imp 19016 130
all 19017
imp 19018 130
imp 19019 130
all 19020
imp 19021 130
imp 19022 130
all 19023
imp 19024 130
imp 19025 130
all 19026
imp 19027 130
imp 19028 130
all 19029
imp 19030 130
imp 19031 130
all 19032
imp 19033 130
imp 19034 130
all 19035
imp 19036 130
imp 18990 19037
imp 18973 19038
imp 18938 19039
imp 18917 19040
* 262 7461
+ 19042 18855
+ 19043 18804
* 69 5859
+ 19045 18859
+ 19046 18812
+ 19044 19047
+ 19048 0
* 253 7461
+ 19050 18845
+ 19051 18786
* 17 5859
+ 19053 18849
+ 19054 18794
+ 19052 19055
+ 19056 73
= 19049 19057
* 283 7461
+ 19059 18879
+ 18750 19060
+ 19061 18804
* 5 5859
+ 19063 18884
+ 18757 19064
+ 19065 18812
+ 19062 19066
+ 19067 0
* 273 7461
+ 19069 18867
+ 18766 19070
+ 19071 18786
* 1 5859
+ 19073 18872
+ 18773 19074
+ 19075 18794
+ 19072 19076
+ 19077 0
= 19068 19078
imp 19079 130
imp 19058 19080
imp 19081 130
imp 19082 130
all 19083
imp 19084 130
imp 19085 130
all 19086
imp 19087 130
imp 19088 130
all 19089
imp 19090 130
imp 19091 130
all 19092
imp 19093 130
imp 19094 130
all 19095
imp 19096 130
imp 19097 130
all 19098
imp 19099 130
imp 19100 130
all 19101
imp 19102 130
imp 19103 130
all 19104
imp 19105 130
+ 795 18726
+ 19107 5857
+ 778 18720
+ 19109 5863
= 19108 19110
+ 746 18709
+ 19112 18726
+ 19113 5869
+ 761 18714
+ 19115 18720
+ 19116 5873
= 19114 19117
imp 19118 130
imp 19111 19119
imp 19120 130
imp 19121 130
all 19122
imp 19123 130
imp 19124 130
all 19125
imp 19126 130
imp 19127 130
all 19128
imp 19129 130
imp 19130 130
all 19131
imp 19132 130
+ 18722 405
+ 19134 5880
+ 18728 390
+ 19136 5883
= 19135 19137
+ 18716 439
+ 19139 405
+ 19140 5888
+ 18711 422
+ 19142 390
+ 19143 5892
= 19141 19144
imp 19145 130
imp 19138 19146
imp 19147 130
imp 19148 130
all 19149
imp 19150 130
imp 19151 130
all 19152
imp 19153 130
imp 19154 130
all 19155
imp 19156 130
imp 19157 130
all 19158
imp 19159 130
imp 16855 1010
imp 19161 130
imp 19162 130
all 19163
imp 19164 130
imp 19165 130
all 19166
imp 19167 130
imp 19168 130
all 19169
imp 19170 130
imp 19171 130
all 19172
imp 19173 130
imp 19174 130
+ 3036 651
+ 16955 19176
+ 19177 0
+ 3054 659
+ 16958 19179
+ 19180 73
= 19178 19181
+ 665 3021
+ 19183 651
+ 16963 19184
+ 19185 0
+ 674 3005
+ 19187 659
+ 16967 19188
+ 19189 0
= 19186 19190
imp 19191 130
imp 19182 19192
imp 19193 130
imp 19194 130
all 19195
imp 19196 130
imp 19197 130
all 19198
imp 19199 130
imp 19200 130
all 19201
imp 19202 130
imp 19203 130
all 19204
imp 19205 130
imp 19206 130
all 19207
imp 19208 130
imp 19209 130
all 19210
imp 19211 130
imp 19212 130
all 19213
imp 19214 130
imp 19215 130
all 19216
imp 19217 130
imp 19175 19218
imp 19160 19219
imp 19133 19220
imp 19106 19221
all 19222
* 262 7840
+ 19224 19050
+ 19225 18880
* 69 6281
+ 19227 19053
+ 19228 18885
+ 19226 19229
+ 19230 0
* 253 7840
+ 19232 19042
+ 19233 18868
* 17 6281
+ 19235 19045
+ 19236 18873
+ 19234 19237
+ 19238 73
= 19231 19239
* 283 7840
+ 19241 19069
+ 18846 19242
+ 19243 18880
* 5 6281
+ 19245 19073
+ 18850 19246
+ 19247 18885
+ 19244 19248
+ 19249 0
* 273 7840
+ 19251 19059
+ 18856 19252
+ 19253 18868
* 1 6281
+ 19255 19063
+ 18860 19256
+ 19257 18873
+ 19254 19258
+ 19259 0
= 19250 19260
imp 19261 130
imp 19240 19262
imp 19263 130
imp 19264 130
all 19265
imp 19266 130
imp 19267 130
all 19268
imp 19269 130
imp 19270 130
all 19271
imp 19272 130
imp 19273 130
all 19274
imp 19275 130
imp 19276 130
all 19277
imp 19278 130
imp 19279 130
all 19280
imp 19281 130
imp 19282 130
all 19283
imp 19284 130
imp 19285 130
all 19286
imp 19287 130
+ 738 777
+ 19289 1916
+ 19290 6279
+ 793 757
+ 19292 1908
+ 19293 6285
= 19291 19294
+ 773 760
+ 19296 1893
+ 19297 1916
+ 19298 6291
+ 743 791
+ 19300 1900
+ 19301 1908
+ 19302 6295
= 19299 19303
imp 19304 130
imp 19295 19305
imp 19306 130
imp 19307 130
all 19308
imp 19309 130
imp 19310 130
all 19311
imp 19312 130
imp 19313 130
all 19314
imp 19315 130
imp 19316 130
all 19317
imp 19318 130
+ 1909 401
+ 19320 405
+ 19321 6302
+ 385 1918
+ 19323 390
+ 19324 6305
= 19322 19325
+ 1901 435
+ 19327 439
+ 19328 405
+ 19329 6310
+ 417 1895
+ 19331 422
+ 19332 390
+ 19333 6314
= 19330 19334
imp 19335 130
imp 19326 19336
imp 19337 130
imp 19338 130
all 19339
imp 19340 130
imp 19341 130
all 19342
imp 19343 130
imp 19344 130
all 19345
imp 19346 130
imp 19347 130
all 19348
imp 19349 130
= 1004 16466
imp 19351 1010
imp 19352 130
imp 19353 130
all 19354
imp 19355 130
imp 19356 130
all 19357
imp 19358 130
imp 19359 130
all 19360
imp 19361 130
imp 19362 130
all 19363
imp 19364 130
imp 19365 130
+ 3017 647
+ 19367 651
+ 16568 19368
+ 19369 0
+ 3001 655
+ 19371 659
+ 16572 19372
+ 19373 73
= 19370 19374
+ 3056 667
+ 665 19376
+ 19377 651
+ 16578 19378
+ 19379 0
+ 3038 676
+ 674 19381
+ 19382 659
+ 16583 19383
+ 19384 0
= 19380 19385
imp 19386 130
imp 19375 19387
imp 19388 130
imp 19389 130
all 19390
imp 19391 130
imp 19392 130
all 19393
imp 19394 130
imp 19395 130
all 19396
imp 19397 130
imp 19398 130
all 19399
imp 19400 130
imp 19401 130
all 19402
imp 19403 130
imp 19404 130
all 19405
imp 19406 130
imp 19407 130
all 19408
imp 19409 130
imp 19410 130
all 19411
imp 19412 130
imp 19366 19413
imp 19350 19414
imp 19319 19415
imp 19288 19416
all 19417
all 19418
* 262 8125
+ 19420 19232
+ 19421 19070
* 69 6683
+ 19423 19235
+ 19424 19074
+ 19422 19425
+ 19426 0
* 253 8125
+ 19428 19224
+ 19429 19060
* 17 6683
+ 19431 19227
+ 19432 19064
+ 19430 19433
+ 19434 73
= 19427 19435
* 283 8125
+ 19437 19251
+ 19043 19438
+ 19439 19070
* 5 6683
+ 19441 19255
+ 19046 19442
+ 19443 19074
+ 19440 19444
+ 19445 0
* 273 8125
+ 19447 19241
+ 19051 19448
+ 19449 19060
* 1 6683
+ 19451 19245
+ 19054 19452
+ 19453 19064
+ 19450 19454
+ 19455 0
= 19446 19456
imp 19457 130
imp 19436 19458
imp 19459 130
imp 19460 130
all 19461
imp 19462 130
imp 19463 130
all 19464
imp 19465 130
imp 19466 130
all 19467
imp 19468 130
imp 19469 130
all 19470
imp 19471 130
imp 19472 130
all 19473
imp 19474 130
imp 19475 130
all 19476
imp 19477 130
imp 19478 130
all 19479
imp 19480 130
imp 19481 130
all 19482
imp 19483 130
+ 762 6681
+ 747 6687
= 19485 19486
+ 797 6693
+ 780 6697
= 19488 19489
imp 19490 130
imp 19487 19491
imp 19492 130
imp 19493 130
all 19494
imp 19495 130
imp 19496 130
all 19497
imp 19498 130
imp 19499 130
all 19500
imp 19501 130
imp 19502 130
all 19503
imp 19504 130
+ 406 6704
+ 391 6707
= 19506 19507
+ 441 6712
+ 424 6716
= 19509 19510
imp 19511 130
imp 19508 19512
imp 19513 130
imp 19514 130
all 19515
imp 19516 130
imp 19517 130
all 19518
imp 19519 130
imp 19520 130
all 19521
imp 19522 130
imp 19523 130
all 19524
imp 19525 130
+ 2999 652
+ 19527 0
+ 3015 660
+ 19529 73
= 19528 19530
+ 3033 670
+ 19532 0
+ 3051 679
+ 19534 0
= 19533 19535
imp 19536 130
imp 19531 19537
imp 19538 130
imp 19539 130
all 19540
imp 19541 130
imp 19542 130
all 19543
imp 19544 130
imp 19545 130
all 19546
imp 19547 130
imp 19548 130
all 19549
imp 19550 130
imp 19551 130
all 19552
imp 19553 130
imp 19554 130
all 19555
imp 19556 130
imp 19557 130
all 19558
imp 19559 130
imp 19560 130
all 19561
imp 19562 130
imp 1025 19563
imp 19526 19564
imp 19505 19565
imp 19484 19566
all 19567
all 19568
all 19569
* 262 8432
+ 19571 19428
+ 19572 19252
* 69 7079
+ 19574 19431
+ 19575 19256
+ 19573 19576
+ 19577 0
* 253 8432
+ 19579 19420
+ 19580 19242
* 17 7079
+ 19582 19423
+ 19583 19246
+ 19581 19584
+ 19585 73
= 19578 19586
* 283 8432
+ 19588 19447
+ 19225 19589
+ 19590 19252
* 5 7079
+ 19592 19451
+ 19228 19593
+ 19594 19256
+ 19591 19595
+ 19596 0
* 273 8432
+ 19598 19437
+ 19233 19599
+ 19600 19242
* 1 7079
+ 19602 19441
+ 19236 19603
+ 19604 19246
+ 19601 19605
+ 19606 0
= 19597 19607
imp 19608 130
imp 19587 19609
imp 19610 130
imp 19611 130
all 19612
imp 19613 130
imp 19614 130
all 19615
imp 19616 130
imp 19617 130
all 19618
imp 19619 130
imp 19620 130
all 19621
imp 19622 130
imp 19623 130
all 19624
imp 19625 130
imp 19626 130
all 19627
imp 19628 130
imp 19629 130
all 19630
imp 19631 130
imp 19632 130
all 19633
imp 19634 130
+ 3363 740
+ 935 791
+ 19636 19637
+ 19638 7077
+ 756 3373
+ 773 944
+ 19640 19641
+ 19642 7083
= 19639 19643
+ 3354 774
+ 738 953
+ 19645 19646
+ 19647 19637
+ 19648 7089
+ 790 3347
+ 961 757
+ 19650 19651
+ 19652 19641
+ 19653 7093
= 19649 19654
imp 19655 130
imp 19644 19656
imp 19657 130
imp 19658 130
all 19659
imp 19660 130
imp 19661 130
all 19662
imp 19663 130
imp 19664 130
all 19665
imp 19666 130
imp 19667 130
all 19668
imp 19669 130
+ 406 7100
+ 391 7103
= 19671 19672
+ 441 7108
+ 424 7112
= 19674 19675
imp 19676 130
imp 19673 19677
imp 19678 130
imp 19679 130
all 19680
imp 19681 130
imp 19682 130
all 19683
imp 19684 130
imp 19685 130
all 19686
imp 19687 130
imp 19688 130
all 19689
imp 19690 130
+ 3030 1200
+ 15223 19692
+ 19693 652
+ 19694 0
+ 3048 1209
+ 15229 19696
+ 19697 660
+ 19698 73
= 19695 19699
+ 3010 1216
+ 19701 15218
+ 19702 19692
+ 19703 670
+ 19704 0
+ 2994 1226
+ 19706 15213
+ 19707 19696
+ 19708 679
+ 19709 0
= 19705 19710
imp 19711 130
imp 19700 19712
imp 19713 130
imp 19714 130
all 19715
imp 19716 130
imp 19717 130
all 19718
imp 19719 130
imp 19720 130
all 19721
imp 19722 130
imp 19723 130
all 19724
imp 19725 130
imp 19726 130
all 19727
imp 19728 130
imp 19729 130
all 19730
imp 19731 130
imp 19732 130
all 19733
imp 19734 130
imp 19735 130
all 19736
imp 19737 130
imp 1025 19738
imp 19691 19739
imp 19670 19740
imp 19635 19741
all 19742
all 19743
all 19744
all 19745
* 262 8730
+ 19747 19579
+ 19748 19448
* 69 7461
+ 19750 19582
+ 19751 19452
+ 19749 19752
+ 19753 0
* 253 8730
+ 19755 19571
+ 19756 19438
* 17 7461
+ 19758 19574
+ 19759 19442
+ 19757 19760
+ 19761 73
= 19754 19762
* 283 8730
+ 19764 19598
+ 19421 19765
+ 19766 19448
* 5 7461
+ 19768 19602
+ 19424 19769
+ 19770 19452
+ 19767 19771
+ 19772 0
* 273 8730
+ 19774 19588
+ 19429 19775
+ 19776 19438
* 1 7461
+ 19778 19592
+ 19432 19779
+ 19780 19442
+ 19777 19781
+ 19782 0
= 19773 19783
imp 19784 130
imp 19763 19785
imp 19786 130
imp 19787 130
all 19788
imp 19789 130
imp 19790 130
all 19791
imp 19792 130
imp 19793 130
all 19794
imp 19795 130
imp 19796 130
all 19797
imp 19798 130
imp 19799 130
all 19800
imp 19801 130
imp 19802 130
all 19803
imp 19804 130
imp 19805 130
all 19806
imp 19807 130
imp 19808 130
all 19809
imp 19810 130
+ 3374 937
+ 19812 7459
+ 3365 945
+ 19814 7465
= 19813 19815
+ 3348 954
+ 19817 937
+ 19818 7471
+ 3356 963
+ 19820 945
+ 19821 7475
= 19819 19822
imp 19823 130
imp 19816 19824
imp 19825 130
imp 19826 130
all 19827
imp 19828 130
imp 19829 130
all 19830
imp 19831 130
imp 19832 130
all 19833
imp 19834 130
imp 19835 130
all 19836
imp 19837 130
+ 406 7482
+ 391 7485
= 19839 19840
+ 441 7490
+ 424 7494
= 19842 19843
imp 19844 130
imp 19841 19845
imp 19846 130
imp 19847 130
all 19848
imp 19849 130
imp 19850 130
all 19851
imp 19852 130
imp 19853 130
all 19854
imp 19855 130
imp 19856 130
all 19857
imp 19858 130
+ 14855 1201
+ 19860 652
+ 19861 0
+ 14863 1210
+ 19863 660
+ 19864 73
= 19862 19865
+ 1217 14848
+ 19867 1201
+ 19868 670
+ 19869 0
+ 1227 14841
+ 19871 1210
+ 19872 679
+ 19873 0
= 19870 19874
imp 19875 130
imp 19866 19876
imp 19877 130
imp 19878 130
all 19879
imp 19880 130
imp 19881 130
all 19882
imp 19883 130
imp 19884 130
all 19885
imp 19886 130
imp 19887 130
all 19888
imp 19889 130
imp 19890 130
all 19891
imp 19892 130
imp 19893 130
all 19894
imp 19895 130
imp 19896 130
all 19897
imp 19898 130
imp 19899 130
all 19900
imp 19901 130
imp 1025 19902
imp 19859 19903
imp 19838 19904
imp 19811 19905
all 19906
all 19907
all 19908
all 19909
all 19910
* 262 9032
+ 19912 19755
+ 19913 19599
* 69 7840
+ 19915 19758
+ 19916 19603
+ 19914 19917
+ 19918 0
* 253 9032
+ 19920 19747
+ 19921 19589
* 17 7840
+ 19923 19750
+ 19924 19593
+ 19922 19925
+ 19926 73
= 19919 19927
* 283 9032
+ 19929 19774
+ 19572 19930
+ 19931 19599
* 5 7840
+ 19933 19778
+ 19575 19934
+ 19935 19603
+ 19932 19936
+ 19937 0
* 273 9032
+ 19939 19764
+ 19580 19940
+ 19941 19589
* 1 7840
+ 19943 19768
+ 19583 19944
+ 19945 19593
+ 19942 19946
+ 19947 0
= 19938 19948
imp 19949 130
imp 19928 19950
imp 19951 130
imp 19952 130
all 19953
imp 19954 130
imp 19955 130
all 19956
imp 19957 130
imp 19958 130
all 19959
imp 19960 130
imp 19961 130
all 19962
imp 19963 130
imp 19964 130
all 19965
imp 19966 130
imp 19967 130
all 19968
imp 19969 130
imp 19970 130
all 19971
imp 19972 130
imp 19973 130
all 19974
imp 19975 130
+ 3343 933
+ 19977 937
+ 19978 7838
+ 940 3352
+ 19980 945
+ 19981 7844
= 19979 19982
+ 3360 950
+ 19984 954
+ 19985 937
+ 19986 7850
+ 958 3370
+ 19988 963
+ 19989 945
+ 19990 7854
= 19987 19991
imp 19992 130
imp 19983 19993
imp 19994 130
imp 19995 130
all 19996
imp 19997 130
imp 19998 130
all 19999
imp 20000 130
imp 20001 130
all 20002
imp 20003 130
imp 20004 130
all 20005
imp 20006 130
+ 406 7861
+ 391 7864
= 20008 20009
+ 441 7869
+ 424 7873
= 20011 20012
imp 20013 130
imp 20010 20014
imp 20015 130
imp 20016 130
all 20017
imp 20018 130
imp 20019 130
all 20020
imp 20021 130
imp 20022 130
all 20023
imp 20024 130
imp 20025 130
all 20026
imp 20027 130
+ 14510 1197
+ 20029 1201
+ 20030 652
+ 20031 0
+ 14518 1206
+ 20033 1210
+ 20034 660
+ 20035 73
= 20032 20036
+ 14504 1219
+ 1217 20038
+ 20039 1201
+ 20040 670
+ 20041 0
+ 14497 1229
+ 1227 20043
+ 20044 1210
+ 20045 679
+ 20046 0
= 20042 20047
imp 20048 130
imp 20037 20049
imp 20050 130
imp 20051 130
all 20052
imp 20053 130
imp 20054 130
all 20055
imp 20056 130
imp 20057 130
all 20058
imp 20059 130
imp 20060 130
all 20061
imp 20062 130
imp 20063 130
all 20064
imp 20065 130
imp 20066 130
all 20067
imp 20068 130
imp 20069 130
all 20070
imp 20071 130
imp 20072 130
all 20073
imp 20074 130
imp 1025 20075
imp 20028 20076
imp 20007 20077
imp 19976 20078
all 20079
all 20080
all 20081
all 20082
all 20083
all 20084
* 262 9285
+ 20086 19920
+ 20087 19775
* 69 8125
+ 20089 19923
+ 20090 19779
+ 20088 20091
+ 20092 0
* 253 9285
+ 20094 19912
+ 20095 19765
* 17 8125
+ 20097 19915
+ 20098 19769
+ 20096 20099
+ 20100 73
= 20093 20101
* 283 9285
+ 20103 19939
+ 19748 20104
+ 20105 19775
* 5 8125
+ 20107 19943
+ 19751 20108
+ 20109 19779
+ 20106 20110
+ 20111 0
* 273 9285
+ 20113 19929
+ 19756 20114
+ 20115 19765
* 1 8125
+ 20117 19933
+ 19759 20118
+ 20119 19769
+ 20116 20120
+ 20121 0
= 20112 20122
imp 20123 130
imp 20102 20124
imp 20125 130
imp 20126 130
all 20127
imp 20128 130
imp 20129 130
all 20130
imp 20131 130
imp 20132 130
all 20133
imp 20134 130
imp 20135 130
all 20136
imp 20137 130
imp 20138 130
all 20139
imp 20140 130
imp 20141 130
all 20142
imp 20143 130
imp 20144 130
all 20145
imp 20146 130
imp 20147 130
all 20148
imp 20149 130
+ 938 8123
+ 946 8129
= 20151 20152
+ 956 8135
+ 965 8139
= 20154 20155
imp 20156 130
imp 20153 20157
imp 20158 130
imp 20159 130
all 20160
imp 20161 130
imp 20162 130
all 20163
imp 20164 130
imp 20165 130
all 20166
imp 20167 130
imp 20168 130
all 20169
imp 20170 130
+ 406 8146
+ 391 8149
= 20172 20173
+ 441 8154
+ 424 8158
= 20175 20176
imp 20177 130
imp 20174 20178
imp 20179 130
imp 20180 130
all 20181
imp 20182 130
imp 20183 130
all 20184
imp 20185 130
imp 20186 130
all 20187
imp 20188 130
imp 20189 130
all 20190
imp 20191 130
imp 20192 1263
imp 20171 20193
imp 20150 20194
all 20195
all 20196
all 20197
all 20198
all 20199
all 20200
all 20201
* 262 9513
+ 20203 20094
+ 20204 19940
* 69 8432
+ 20206 20097
+ 19943 1068
+ 20207 20208
+ 20205 20209
+ 20210 0
* 253 9513
+ 20212 20086
+ 20213 19930
* 17 8432
+ 20215 20089
+ 19933 1084
+ 20216 20217
+ 20214 20218
+ 20219 73
= 20211 20220
* 283 9513
+ 20222 20113
+ 19913 20223
+ 20224 19940
+ 19915 1099
* 5 8432
+ 20227 20117
+ 20226 20228
+ 20229 20208
+ 20225 20230
+ 20231 0
* 273 9513
+ 20233 20103
+ 19921 20234
+ 20235 19930
+ 19923 1117
* 1 8432
+ 20238 20107
+ 20237 20239
+ 20240 20217
+ 20236 20241
+ 20242 0
= 20232 20243
imp 20244 130
imp 20221 20245
imp 20246 130
imp 20247 130
all 20248
imp 20249 130
imp 20250 130
all 20251
imp 20252 130
imp 20253 130
all 20254
imp 20255 130
imp 20256 130
all 20257
imp 20258 130
imp 20259 130
all 20260
imp 20261 130
imp 20262 130
all 20263
imp 20264 130
imp 20265 130
all 20266
imp 20267 130
imp 20268 130
all 20269
imp 20270 130
+ 7835 308
+ 8427 20272
+ 8125 20273
+ 938 20274
+ 8434 20272
+ 8432 20276
+ 946 20277
= 20275 20278
+ 7835 314
+ 20280 8440
+ 20281 20272
+ 7461 20282
+ 956 20283
+ 7841 308
+ 20285 8440
+ 20286 20272
+ 7840 20287
+ 965 20288
= 20284 20289
imp 20290 130
imp 20279 20291
imp 20292 130
imp 20293 130
all 20294
imp 20295 130
imp 20296 130
all 20297
imp 20298 130
imp 20299 130
all 20300
imp 20301 130
imp 20302 130
all 20303
imp 20304 130
+ 8440 20285
+ 8125 20306
+ 406 20307
+ 8440 20280
+ 8432 20309
+ 391 20310
= 20308 20311
+ 20272 8427
+ 20313 20285
+ 7461 20314
+ 441 20315
+ 20272 8434
+ 20317 20280
+ 7840 20318
+ 424 20319
= 20316 20320
imp 20321 130
imp 20312 20322
imp 20323 130
imp 20324 130
all 20325
imp 20326 130
imp 20327 130
all 20328
imp 20329 130
imp 20330 130
all 20331
imp 20332 130
imp 20333 130
all 20334
imp 20335 130
imp 20336 1263
imp 20305 20337
imp 20271 20338
all 20339
all 20340
all 20341
all 20342
all 20343
all 20344
all 20345
all 20346
* 262 9724
+ 20348 20212
+ 20349 20114
* 69 8730
+ 20351 20215
+ 20352 1069
+ 20350 20353
+ 20354 0
* 253 9724
+ 20356 20203
+ 20357 20104
* 17 8730
+ 20359 20206
+ 20360 1085
+ 20358 20361
+ 20362 73
= 20355 20363
* 283 9724
+ 20365 20233
+ 20087 20366
+ 20367 20114
* 5 8730
+ 20369 20238
+ 1100 20370
+ 20371 1069
+ 20368 20372
+ 20373 0
* 273 9724
+ 20375 20222
+ 20095 20376
+ 20377 20104
* 1 8730
+ 20379 20227
+ 1118 20380
+ 20381 1085
+ 20378 20382
+ 20383 0
= 20374 20384
imp 20385 130
imp 20364 20386
imp 20387 130
imp 20388 130
all 20389
imp 20390 130
imp 20391 130
all 20392
imp 20393 130
imp 20394 130
all 20395
imp 20396 130
imp 20397 130
all 20398
imp 20399 130
imp 20400 130
all 20401
imp 20402 130
imp 20403 130
all 20404
imp 20405 130
imp 20406 130
all 20407
imp 20408 130
imp 20409 130
all 20410
imp 20411 130
+ 8726 309
+ 8432 20413
+ 938 20414
+ 8732 309
+ 8730 20416
+ 946 20417
= 20415 20418
+ 315 8737
+ 20420 309
+ 7840 20421
+ 956 20422
+ 321 8737
+ 20424 309
+ 8125 20425
+ 965 20426
= 20423 20427
imp 20428 130
imp 20419 20429
imp 20430 130
imp 20431 130
all 20432
imp 20433 130
imp 20434 130
all 20435
imp 20436 130
imp 20437 130
all 20438
imp 20439 130
imp 20440 130
all 20441
imp 20442 130
+ 8737 321
+ 8432 20444
+ 406 20445
+ 8737 315
+ 8730 20447
+ 391 20448
= 20446 20449
+ 309 8726
+ 20451 321
+ 7840 20452
+ 441 20453
+ 309 8732
+ 20455 315
+ 8125 20456
+ 424 20457
= 20454 20458
imp 20459 130
imp 20450 20460
imp 20461 130
imp 20462 130
all 20463
imp 20464 130
imp 20465 130
all 20466
imp 20467 130
imp 20468 130
all 20469
imp 20470 130
imp 20471 130
all 20472
imp 20473 130
imp 20474 1263
imp 20443 20475
imp 20412 20476
all 20477
all 20478
all 20479
all 20480
all 20481
all 20482
all 20483
all 20484
all 20485
* 262 9912
+ 20487 20356
+ 20488 20234
* 69 9032
+ 20490 1065
+ 20491 1069
+ 20489 20492
+ 20493 0
* 253 9912
+ 20495 20348
+ 20496 20223
* 17 9032
+ 20498 1081
+ 20499 1085
+ 20497 20500
+ 20501 73
= 20494 20502
* 283 9912
+ 20504 20375
+ 20204 20505
+ 20506 20234
* 5 9032
+ 20508 1102
+ 1100 20509
+ 20510 1069
+ 20507 20511
+ 20512 0
* 273 9912
+ 20514 20365
+ 20213 20515
+ 20516 20223
* 1 9032
+ 20518 1120
+ 1118 20519
+ 20520 1085
+ 20517 20521
+ 20522 0
= 20513 20523
imp 20524 130
imp 20503 20525
imp 20526 130
imp 20527 130
all 20528
imp 20529 130
imp 20530 130
all 20531
imp 20532 130
imp 20533 130
all 20534
imp 20535 130
imp 20536 130
all 20537
imp 20538 130
imp 20539 130
all 20540
imp 20541 130
imp 20542 130
all 20543
imp 20544 130
imp 20545 130
all 20546
imp 20547 130
imp 20548 130
all 20549
imp 20550 130
+ 9027 318
+ 20552 309
+ 8730 20553
+ 938 20554
+ 9033 305
+ 20556 309
+ 9032 20557
+ 946 20558
= 20555 20559
+ 9027 305
+ 315 20561
+ 20562 309
+ 8125 20563
+ 956 20564
+ 321 20561
+ 20566 309
+ 8432 20567
+ 965 20568
= 20565 20569
imp 20570 130
imp 20560 20571
imp 20572 130
imp 20573 130
all 20574
imp 20575 130
imp 20576 130
all 20577
imp 20578 130
imp 20579 130
all 20580
imp 20581 130
imp 20582 130
all 20583
imp 20584 130
+ 20561 321
+ 8730 20586
+ 406 20587
+ 20561 315
+ 9032 20589
+ 391 20590
= 20588 20591
+ 309 20552
+ 20593 321
+ 8125 20594
+ 441 20595
+ 309 20556
+ 20597 315
+ 8432 20598
+ 424 20599
= 20596 20600
imp 20601 130
imp 20592 20602
imp 20603 130
imp 20604 130
all 20605
imp 20606 130
imp 20607 130
all 20608
imp 20609 130
imp 20610 130
all 20611
imp 20612 130
imp 20613 130
all 20614
imp 20615 130
imp 20616 1263
imp 20585 20617
imp 20551 20618
all 20619
all 20620
all 20621
all 20622
all 20623
all 20624
all 20625
all 20626
all 20627
all 20628
* 262 12463
+ 20630 20495
+ 20631 20376
+ 20632 1070
+ 20633 0
* 253 12463
+ 20635 20487
+ 20636 20366
+ 20637 1086
+ 20638 73
= 20634 20639
* 283 12463
+ 20641 20514
+ 20349 20642
+ 20643 20376
+ 20644 1105
+ 20645 0
* 273 12463
+ 20647 20504
+ 20357 20648
+ 20649 20366
+ 20650 1123
+ 20651 0
= 20646 20652
imp 20653 130
imp 20640 20654
imp 20655 130
imp 20656 130
all 20657
imp 20658 130
imp 20659 130
all 20660
imp 20661 130
imp 20662 130
all 20663
imp 20664 130
imp 20665 130
all 20666
imp 20667 130
imp 20668 130
all 20669
imp 20670 130
imp 20671 130
all 20672
imp 20673 130
imp 20674 130
all 20675
imp 20676 130
imp 20677 130
all 20678
imp 20679 130
+ 9032 348
+ 938 20681
+ 9285 310
+ 946 20683
= 20682 20684
+ 8432 360
+ 956 20686
+ 8730 372
+ 965 20688
= 20687 20689
imp 20690 130
imp 20685 20691
imp 20692 130
imp 20693 130
all 20694
imp 20695 130
imp 20696 130
all 20697
imp 20698 130
imp 20699 130
all 20700
imp 20701 130
imp 20702 130
all 20703
imp 20704 130
+ 9032 325
+ 406 20706
+ 9285 316
+ 391 20708
= 20707 20709
+ 8432 332
+ 441 20711
+ 8730 339
+ 424 20713
= 20712 20714
imp 20715 130
imp 20710 20716
imp 20717 130
imp 20718 130
all 20719
imp 20720 130
imp 20721 130
all 20722
imp 20723 130
imp 20724 130
all 20725
imp 20726 130
imp 20727 130
all 20728
imp 20729 130
imp 20730 1263
imp 20705 20731
imp 20680 20732
all 20733
all 20734
all 20735
all 20736
all 20737
all 20738
all 20739
all 20740
all 20741
all 20742
all 20743
v n64
* 262 20745
+ 20746 20635
+ 20514 1061
+ 20747 20748
+ 20749 1070
+ 20750 0
* 253 20745
+ 20752 20630
+ 20504 1077
+ 20753 20754
+ 20755 1086
+ 20756 73
= 20751 20757
+ 20487 1091
* 283 20745
+ 20760 20647
+ 20759 20761
+ 20762 20748
+ 20763 1105
+ 20764 0
+ 20495 1109
* 273 20745
+ 20767 20641
+ 20766 20768
+ 20769 20754
+ 20770 1123
+ 20771 0
= 20765 20772
imp 20773 130
imp 20758 20774
imp 20775 130
imp 20776 130
all 20777
imp 20778 130
imp 20779 130
all 20780
imp 20781 130
imp 20782 130
all 20783
imp 20784 130
imp 20785 130
all 20786
imp 20787 130
imp 20788 130
all 20789
imp 20790 130
imp 20791 130
all 20792
imp 20793 130
imp 20794 130
all 20795
imp 20796 130
imp 20797 130
all 20798
imp 20799 130
+ 9285 348
+ 938 20801
+ 9513 310
+ 946 20803
= 20802 20804
+ 9032 372
+ 965 20806
= 1157 20807
imp 20808 130
imp 20805 20809
imp 20810 130
imp 20811 130
all 20812
imp 20813 130
imp 20814 130
all 20815
imp 20816 130
imp 20817 130
all 20818
imp 20819 130
imp 20820 130
all 20821
imp 20822 130
+ 9285 325
+ 406 20824
+ 9513 316
+ 391 20826
= 20825 20827
+ 9032 339
+ 424 20829
= 1178 20830
imp 20831 130
imp 20828 20832
imp 20833 130
imp 20834 130
all 20835
imp 20836 130
imp 20837 130
all 20838
imp 20839 130
imp 20840 130
all 20841
imp 20842 130
imp 20843 130
all 20844
imp 20845 130
imp 20846 1263
imp 20823 20847
imp 20800 20848
all 20849
all 20850
all 20851
all 20852
all 20853
all 20854
all 20855
all 20856
all 20857
all 20858
all 20859
all 20860
v n65
* 262 20862
+ 20863 20752
+ 20864 1062
+ 20865 1070
+ 20866 0
* 253 20862
+ 20868 20746
+ 20869 1078
+ 20870 1086
+ 20871 73
= 20867 20872
* 283 20862
+ 20874 20767
+ 1092 20875
+ 20876 1062
+ 20877 1105
+ 20878 0
* 273 20862
+ 20880 20760
+ 1110 20881
+ 20882 1078
+ 20883 1123
+ 20884 0
= 20879 20885
imp 20886 130
imp 20873 20887
imp 20888 130
imp 20889 130
all 20890
imp 20891 130
imp 20892 130
all 20893
imp 20894 130
imp 20895 130
all 20896
imp 20897 130
imp 20898 130
all 20899
imp 20900 130
imp 20901 130
all 20902
imp 20903 130
imp 20904 130
all 20905
imp 20906 130
imp 20907 130
all 20908
imp 20909 130
imp 20910 130
all 20911
imp 20912 130
+ 9513 348
+ 938 20914
+ 9724 310
+ 946 20916
= 20915 20917
imp 20918 1160
imp 20919 130
imp 20920 130
all 20921
imp 20922 130
imp 20923 130
all 20924
imp 20925 130
imp 20926 130
all 20927
imp 20928 130
imp 20929 130
all 20930
imp 20931 130
+ 9513 325
+ 406 20933
+ 9724 316
+ 391 20935
= 20934 20936
imp 20937 1181
imp 20938 130
imp 20939 130
all 20940
imp 20941 130
imp 20942 130
all 20943
imp 20944 130
imp 20945 130
all 20946
imp 20947 130
imp 20948 130
all 20949
imp 20950 130
imp 20951 1263
imp 20932 20952
imp 20913 20953
all 20954
all 20955
all 20956
all 20957
all 20958
all 20959
all 20960
all 20961
all 20962
all 20963
all 20964
all 20965
all 20966
v n66
* 262 20968
+ 20969 1058
+ 20970 1062
+ 20971 1070
+ 20972 0
* 253 20968
+ 20974 1074
+ 20975 1078
+ 20976 1086
+ 20977 73
= 20973 20978
* 283 20968
+ 20980 1094
+ 1092 20981
+ 20982 1062
+ 20983 1105
+ 20984 0
* 273 20968
+ 20986 1112
+ 1110 20987
+ 20988 1078
+ 20989 1123
+ 20990 0
= 20985 20991
imp 20992 130
imp 20979 20993
imp 20994 130
imp 20995 130
all 20996
imp 20997 130
imp 20998 130
all 20999
imp 21000 130
imp 21001 130
all 21002
imp 21003 130
imp 21004 130
all 21005
imp 21006 130
imp 21007 130
all 21008
imp 21009 130
imp 21010 130
all 21011
imp 21012 130
imp 21013 130
all 21014
imp 21015 130
imp 21016 130
all 21017
imp 21018 130
+ 9912 310
+ 946 21020
= 1154 21021
imp 21022 1160
imp 21023 130
imp 21024 130
all 21025
imp 21026 130
imp 21027 130
all 21028
imp 21029 130
imp 21030 130
all 21031
imp 21032 130
imp 21033 130
all 21034
imp 21035 130
+ 9912 316
+ 391 21037
= 1175 21038
imp 21039 1181
imp 21040 130
imp 21041 130
all 21042
imp 21043 130
imp 21044 130
all 21045
imp 21046 130
imp 21047 130
all 21048
imp 21049 130
imp 21050 130
all 21051
imp 21052 130
imp 21053 1263
imp 21036 21054
imp 21019 21055
all 21056
all 21057
all 21058
all 21059
all 21060
all 21061
all 21062
all 21063
all 21064
all 21065
all 21066
all 21067
all 21068
all 21069
mp 1370 10019 10019
spec 1281 3270 21071
spec 21070 3261 21072
spec 20967 3285 21073
spec 20861 1735 21074
spec 20744 477 21075
spec 20629 458 21076
spec 20486 497 21077
spec 20347 487 21078
spec 20202 80 21079
spec 20085 82 21080
spec 19911 85 21081
spec 19746 87 21082
spec 19570 184 21083
spec 19419 182 21084
spec 19223 189 21085
spec 19041 187 21086
mp 18844 21087 10019
* 79 0
+ 21089 1910
+ 21090 18953
+ 21091 4636
* 122 0
+ 21093 1918
+ 21094 18948
+ 21095 4642
= 21092 21096
* 110 0
+ 21098 18678
+ 1903 21099
+ 21100 18953
+ 21101 4648
* 80 0
+ 21103 18721
+ 1896 21104
+ 21105 18948
+ 21106 4652
= 21102 21107
imp 21108 130
imp 21097 21109
imp 21110 130
imp 21111 130
all 21112
imp 21113 130
imp 21114 130
all 21115
imp 21116 130
imp 21117 130
all 21118
imp 21119 130
spec 18745 0 10019
* 110 452
+ 21093 21122
+ 21123 18689
+ 21124 4209
* 122 452
+ 21098 21126
+ 21127 18684
+ 21128 4215
= 21125 21129
* 82 452
+ 21103 21131
+ 18716 21132
+ 21133 18689
+ 21134 4221
* 82 0
* 80 452
+ 21136 21137
+ 18711 21138
+ 21139 18684
+ 21140 4225
= 21135 21141
imp 21142 130
imp 21130 21143
imp 21144 130
imp 21145 130
all 21146
imp 21147 130
imp 21148 130
all 21149
imp 21150 130
spec 21118 452 10019
+ 21098 21137
* 85 0
+ 21154 6254
+ 21153 21155
+ 21156 3789
+ 21103 21122
+ 21136 5832
+ 21158 21159
+ 21160 3795
= 21157 21161
+ 21098 18688
* 85 452
+ 21136 21164
+ 21163 21165
+ 21166 21155
+ 21167 3802
+ 21103 18715
+ 21154 21131
+ 21169 21170
+ 21171 21159
+ 21172 3807
= 21168 21173
imp 21174 130
imp 21162 21175
imp 21176 130
imp 21177 130
all 21178
imp 21179 130
spec 21149 0 10019
* 87 0
+ 21182 21164
+ 21132 21183
+ 21184 3268
* 87 452
+ 21154 21186
+ 21138 21187
+ 21188 3275
= 21185 21189
+ 21132 21187
+ 21191 21183
+ 21192 3283
+ 21138 21183
+ 21194 21187
+ 21195 3290
= 21193 21196
imp 21197 130
imp 21190 21198
imp 21199 130
spec 21178 452 10019
+ 21184 476
+ 21188 457
= 21202 21203
+ 21192 496
+ 21195 486
= 21205 21206
imp 21207 130
imp 21204 21208
imp 21209 130
+ 21153 21170
+ 21211 18322
+ 21158 21165
+ 21213 18319
= 21212 21214
+ 21153 21165
+ 21216 21170
+ 21217 18329
+ 21158 21170
+ 21219 21165
+ 21220 18326
= 21218 21221
imp 21222 130
imp 21215 21223
imp 21224 130
+ 18326 1
= 21226 18330
imp 21227 130
imp 18324 21228
imp 21229 130
+ 21211 3789
+ 21213 3795
= 21231 21232
+ 21217 1
+ 21220 3807
= 21234 21235
imp 21236 130
imp 21233 21237
imp 21238 130
imp 21230 21239
imp 21225 21240
+ 21123 21138
+ 21242 17998
+ 21127 21132
+ 21244 17996
= 21243 21245
+ 21123 21132
+ 21247 21138
+ 21248 18005
+ 21127 21138
+ 21250 21132
+ 21251 18002
= 21249 21252
imp 21253 130
imp 21246 21254
imp 21255 130
+ 18002 1
+ 18005 5
= 21257 21258
imp 21259 130
imp 18000 21260
imp 21261 130
+ 21242 4209
+ 21244 4215
= 21263 21264
+ 21248 1
+ 21251 5
= 21266 21267
imp 21268 130
imp 21265 21269
imp 21270 130
imp 21262 21271
imp 21256 21272
all 21273
+ 21089 21126
+ 21275 21158
+ 21276 17653
* 79 452
+ 21093 21278
+ 21279 21153
+ 21280 17650
= 21277 21281
+ 21275 21153
+ 21283 21158
+ 21284 17660
+ 21279 21158
+ 21286 21153
+ 21287 17657
= 21285 21288
imp 21289 130
imp 21282 21290
imp 21291 130
+ 17650 17
= 21293 17654
+ 17657 1
+ 17660 5
= 21295 21296
imp 21297 130
imp 21294 21298
imp 21299 130
+ 21276 17
+ 21280 4642
= 21301 21302
+ 21284 1
+ 21287 5
= 21304 21305
imp 21306 130
imp 21303 21307
imp 21308 130
imp 21300 21309
imp 21292 21310
all 21311
all 21312
* 97 0
+ 21314 21278
+ 21315 21127
+ 21316 17451
* 97 452
+ 21089 21318
+ 21319 21123
+ 21320 17447
= 21317 21321
+ 21315 21123
+ 21323 21127
+ 21324 17458
+ 21319 21127
+ 21326 21123
+ 21327 17455
= 21325 21328
imp 21329 130
imp 21322 21330
imp 21331 130
+ 17447 17
+ 17451 69
= 21333 21334
+ 17455 1
+ 17458 5
= 21336 21337
imp 21338 130
imp 21335 21339
imp 21340 130
+ 21316 17
+ 21320 69
= 21342 21343
+ 21324 1
+ 21327 5
= 21345 21346
imp 21347 130
imp 21344 21348
imp 21349 130
imp 21341 21350
imp 21332 21351
all 21352
all 21353
all 21354
* 744 0
+ 21356 21318
+ 21357 21279
+ 21358 17069
* 744 452
+ 21314 21360
+ 21361 21275
+ 21362 17065
= 21359 21363
+ 21357 21275
+ 21365 21279
+ 21366 273
+ 21361 21279
+ 21368 21275
+ 21369 17073
= 21367 21370
imp 21371 130
imp 21364 21372
imp 21373 130
+ 17065 17
+ 17069 69
= 21375 21376
+ 17073 1
= 21378 1378
imp 21379 130
imp 21377 21380
imp 21381 130
+ 21358 17
+ 21362 69
= 21383 21384
+ 21366 1
+ 21369 5
= 21386 21387
imp 21388 130
imp 21385 21389
imp 21390 130
imp 21382 21391
imp 21374 21392
all 21393
all 21394
all 21395
all 21396
* 742 0
+ 21398 21360
+ 21399 21319
+ 21400 16690
* 742 452
+ 21356 21402
+ 21403 21315
+ 21404 16686
= 21401 21405
+ 21399 21315
+ 21407 21319
+ 21408 273
+ 21403 21319
+ 21410 21315
+ 21411 283
= 21409 21412
imp 21413 130
imp 21406 21414
imp 21415 130
+ 16686 17
+ 16690 69
= 21417 21418
imp 21419 1400
imp 21420 130
+ 21400 17
+ 21404 69
= 21422 21423
+ 21408 1
+ 21411 5
= 21425 21426
imp 21427 130
imp 21424 21428
imp 21429 130
imp 21421 21430
imp 21416 21431
all 21432
all 21433
all 21434
all 21435
all 21436
* 737 0
+ 21438 21402
+ 21439 21361
+ 21440 253
* 737 452
+ 21398 21442
+ 21443 21357
+ 21444 16285
= 21441 21445
+ 21439 21357
+ 21447 21361
+ 21448 273
+ 21443 21361
+ 21450 21357
+ 21451 283
= 21449 21452
imp 21453 130
imp 21446 21454
imp 21455 130
+ 16285 17
= 21457 1398
imp 21458 1400
imp 21459 130
+ 21440 17
+ 21444 69
= 21461 21462
+ 21448 1
+ 21451 5
= 21464 21465
imp 21466 130
imp 21463 21467
imp 21468 130
imp 21460 21469
imp 21456 21470
all 21471
all 21472
all 21473
all 21474
all 21475
all 21476
* 739 0
+ 21478 21442
+ 21479 21403
+ 21480 253
* 739 452
+ 21438 21482
+ 21483 21399
+ 21484 262
= 21481 21485
+ 21479 21399
+ 21487 21403
+ 21488 273
+ 21483 21403
+ 21490 21399
+ 21491 283
= 21489 21492
imp 21493 130
imp 21486 21494
imp 21495 130
+ 21480 17
+ 21484 69
= 21497 21498
+ 21488 1
+ 21491 5
= 21500 21501
imp 21502 130
imp 21499 21503
imp 21504 130
imp 1402 21505
imp 21496 21506
all 21507
all 21508
all 21509
all 21510
all 21511
all 21512
all 21513
* 595 0
+ 21515 21482
+ 21516 21443
+ 21517 253
* 595 452
+ 21478 21519
+ 21520 21439
+ 21521 262
= 21518 21522
+ 21516 21439
+ 21524 21443
+ 21525 273
= 21526 1392
imp 21527 130
imp 21523 21528
imp 21529 130
+ 21517 17
+ 21521 69
= 21531 21532
+ 21525 1
= 21534 1407
imp 21535 130
imp 21533 21536
imp 21537 130
imp 1402 21538
imp 21530 21539
all 21540
all 21541
all 21542
all 21543
all 21544
all 21545
all 21546
all 21547
* 601 0
+ 21549 21519
+ 21550 21483
+ 21551 253
* 601 452
+ 21515 21553
+ 21554 21479
+ 21555 262
= 21552 21556
imp 21557 1394
imp 21558 130
+ 21551 17
+ 21555 69
= 21560 21561
imp 21562 1409
imp 21563 130
imp 1402 21564
imp 21559 21565
all 21566
all 21567
all 21568
all 21569
all 21570
all 21571
all 21572
all 21573
all 21574
* 581 0
+ 21576 21553
+ 21577 21520
+ 21578 253
= 21579 1389
imp 21580 1394
imp 21581 130
+ 21578 17
= 21583 1404
imp 21584 1409
imp 21585 130
imp 1402 21586
imp 21582 21587
all 21588
all 21589
all 21590
all 21591
all 21592
all 21593
all 21594
all 21595
all 21596
all 21597
spec 1424 21184 10019
spec 21598 21188 21599
spec 21575 21192 21600
spec 21548 21195 21601
spec 21514 457 21602
spec 21477 476 21603
spec 21437 486 21604
spec 21397 496 21605
spec 21355 3275 21606
spec 21313 3268 21607
spec 21274 3290 21608
spec 21241 3283 21609
+ 99 1067
+ 17649 21611
+ 21156 21612
+ 1102 86
+ 17652 21614
+ 21160 21615
= 21613 21616
+ 2347 81
+ 18318 21618
+ 21619 21611
+ 21167 21620
+ 3116 1119
+ 18321 21622
+ 21623 21614
+ 21172 21624
= 21621 21625
imp 21626 130
imp 21617 21627
imp 21628 130
+ 17446 1103
+ 21124 21630
+ 17450 1121
+ 21128 21632
= 21631 21633
+ 473 2332
+ 21635 1103
+ 21134 21636
+ 454 2348
+ 21638 1121
+ 21140 21639
= 21637 21640
imp 21641 130
imp 21634 21642
imp 21643 130
all 21644
+ 2328 3115
+ 21646 3638
+ 21091 21647
+ 3122 2379
+ 21649 3643
+ 21095 21650
= 21648 21651
+ 2362 81
+ 21653 4497
+ 21654 3638
+ 21101 21655
+ 3116 1080
+ 21657 4493
+ 21658 3643
+ 21106 21659
= 21656 21660
imp 21661 130
imp 21652 21662
imp 21663 130
all 21664
all 21665
+ 18712 2349
+ 18717 2333
= 21667 21668
+ 18724 2386
+ 18730 2368
= 21670 21671
imp 21672 130
imp 21669 21673
imp 21674 130
all 21675
all 21676
all 21677
+ 403 1895
+ 1893 21679
+ 2383 1430
+ 5294 21681
+ 21680 21682
+ 1901 389
+ 1900 21684
+ 2365 1438
+ 5291 21686
+ 21685 21687
= 21683 21688
+ 1909 438
+ 1908 21690
+ 21691 21679
+ 2328 1444
+ 21693 5302
+ 21694 21681
+ 21692 21695
+ 420 1918
+ 1916 21697
+ 21698 21684
+ 2344 1453
+ 21700 5298
+ 21701 21686
+ 21699 21702
= 21696 21703
imp 21704 130
imp 21689 21705
imp 21706 130
all 21707
all 21708
all 21709
all 21710
+ 795 405
+ 3054 1431
+ 21712 21713
+ 778 390
+ 3036 1439
+ 21715 21716
= 21714 21717
+ 746 439
+ 21719 405
+ 1445 3005
+ 21721 1431
+ 21720 21722
+ 761 422
+ 21724 390
+ 1454 3021
+ 21726 1439
+ 21725 21727
= 21723 21728
imp 21729 130
imp 21718 21730
imp 21731 130
all 21732
all 21733
all 21734
all 21735
all 21736
+ 738 401
+ 21738 405
+ 3001 1427
+ 21740 1431
+ 21739 21741
+ 385 757
+ 21743 390
+ 3017 1435
+ 21745 1439
+ 21744 21746
= 21742 21747
+ 773 435
+ 21749 439
+ 21750 405
+ 3038 1447
+ 1445 21752
+ 21753 1431
+ 21751 21754
+ 417 791
+ 21756 422
+ 21757 390
+ 3056 1456
+ 1454 21759
+ 21760 1439
+ 21758 21761
= 21755 21762
imp 21763 130
imp 21748 21764
imp 21765 130
all 21766
all 21767
all 21768
all 21769
all 21770
all 21771
spec 1471 80 10019
spec 21772 82 21773
spec 21737 85 21774
spec 21711 87 21775
spec 21678 0 21776
spec 21666 452 21777
spec 21645 0 21778
spec 21629 452 21779
mp 21210 21610 21780
mp 3295 21781 10019
mp 21200 21201 21782
intro 21783
mp 21180 21181 21784
intro 21785
mp 21151 21152 21786
intro 21787
mp 21120 21121 21788
intro 21789
mp 18747 21088 21790
+ 21136 5808
+ 21792 5409
+ 21793 4659
+ 21154 6230
+ 21795 5423
+ 21796 4662
= 21794 21797
+ 6267 5832
+ 21182 2812
+ 21799 21800
+ 21801 5409
+ 21802 4667
+ 5845 6254
* 184 0
+ 21805 5382
+ 21804 21806
+ 21807 5423
+ 21808 4671
= 21803 21809
imp 21810 130
imp 21798 21811
imp 21812 130
imp 21813 130
all 21814
imp 21815 130
imp 21816 130
all 21817
imp 21818 130
imp 21819 130
all 21820
imp 21821 130
spec 18706 0 10019
* 87 73
+ 21154 21824
+ 21825 2831
+ 21826 4232
* 85 73
+ 21182 21828
+ 21829 2822
+ 21830 4235
= 21827 21831
* 182 73
+ 21805 21833
+ 5846 21834
+ 21835 2831
+ 21836 4240
* 182 0
* 184 73
+ 21838 21839
+ 5833 21840
+ 21841 2822
+ 21842 4244
= 21837 21843
imp 21844 130
imp 21832 21845
imp 21846 130
imp 21847 130
all 21848
imp 21849 130
imp 21850 130
all 21851
imp 21852 130
spec 21820 73 10019
+ 21182 21839
* 189 73
+ 21856 2821
+ 21855 21857
+ 21858 3814
+ 21805 21824
+ 21833 2807
+ 21860 21861
+ 21862 3817
= 21859 21863
+ 21824 2830
+ 21838 21856
+ 21865 21866
+ 21867 21857
+ 21868 3822
+ 21839 5408
* 189 0
+ 21871 21833
+ 21870 21872
+ 21873 21861
+ 21874 3826
= 21869 21875
imp 21876 130
imp 21864 21877
imp 21878 130
imp 21879 130
all 21880
imp 21881 130
spec 21851 73 10019
* 187 73
+ 21884 21871
+ 21834 21885
+ 21886 3297
* 187 0
+ 21856 21888
+ 21840 21889
+ 21890 3300
= 21887 21891
+ 21839 21838
+ 21871 21884
+ 21893 21894
+ 21895 21885
+ 21896 3305
+ 21833 21805
+ 21888 21856
+ 21898 21899
+ 21900 21889
+ 21901 3309
= 21897 21902
imp 21903 130
imp 21892 21904
imp 21905 130
spec 21880 0 10019
+ 21886 512
+ 21890 508
= 21908 21909
+ 21896 524
+ 21901 518
= 21911 21912
imp 21913 130
imp 21910 21914
imp 21915 130
+ 21856 21838
+ 21855 21917
+ 21918 17101
+ 21833 21871
+ 21860 21920
+ 21921 17098
= 21919 21922
+ 21824 21805
+ 21924 21866
+ 21925 21917
+ 21926 17108
+ 21839 21182
+ 21928 21872
+ 21929 21920
+ 21930 17105
= 21927 21931
imp 21932 130
imp 21923 21933
imp 21934 130
+ 17105 1
= 21936 18339
imp 21937 130
imp 18337 21938
imp 21939 130
+ 21918 3814
+ 21921 3817
= 21941 21942
+ 21926 1
+ 21930 3826
= 21944 21945
imp 21946 130
imp 21943 21947
imp 21948 130
imp 21940 21949
imp 21935 21950
+ 21825 21898
+ 21952 2187
+ 21829 21893
+ 21954 2185
= 21953 21955
+ 21828 21182
+ 21957 21834
+ 21958 21898
+ 21959 2194
+ 21824 21154
+ 21961 21840
+ 21962 21893
+ 21963 2191
= 21960 21964
imp 21965 130
imp 21956 21966
imp 21967 130
+ 2191 1
+ 2194 5
= 21969 21970
imp 21971 130
imp 18013 21972
imp 21973 130
+ 21952 4232
+ 21954 4235
= 21975 21976
+ 21959 1
+ 21963 5
= 21978 21979
imp 21980 130
imp 21977 21981
imp 21982 130
imp 21974 21983
imp 21968 21984
all 21985
+ 21136 21828
+ 21987 21928
+ 21988 16321
* 82 73
+ 21154 21990
+ 21991 21924
+ 21992 16318
= 21989 21993
+ 21990 21154
+ 21995 21855
+ 21996 21928
+ 21997 16328
+ 21828 21136
+ 21999 21860
+ 22000 21924
+ 22001 16325
= 21998 22002
imp 22003 130
imp 21994 22004
imp 22005 130
+ 16318 17
= 22007 17667
+ 16325 1
+ 16328 5
= 22009 22010
imp 22011 130
imp 22008 22012
imp 22013 130
+ 21988 17
+ 21992 4662
= 22015 22016
+ 21997 1
+ 22001 5
= 22018 22019
imp 22020 130
imp 22017 22021
imp 22022 130
imp 22014 22023
imp 22006 22024
all 22025
all 22026
+ 21103 21990
+ 22028 21961
+ 22029 16066
* 80 73
+ 21136 22031
+ 22032 21957
+ 22033 16064
= 22030 22034
+ 22031 21136
+ 22036 21825
+ 22037 21961
+ 22038 16073
+ 21990 21103
+ 22040 21829
+ 22041 21957
+ 22042 16070
= 22039 22043
imp 22044 130
imp 22035 22045
imp 22046 130
+ 16064 17
+ 16066 69
= 22048 22049
+ 16070 1
+ 16073 5
= 22051 22052
imp 22053 130
imp 22050 22054
imp 22055 130
+ 22029 17
+ 22033 69
= 22057 22058
+ 22038 1
+ 22042 5
= 22060 22061
imp 22062 130
imp 22059 22063
imp 22064 130
imp 22056 22065
imp 22047 22066
all 22067
all 22068
all 22069
+ 21098 22031
+ 22071 21999
+ 22072 17084
* 110 73
+ 21103 22074
+ 22075 21995
+ 22076 17082
= 22073 22077
+ 22074 21103
+ 22079 21987
+ 22080 21999
+ 22081 273
+ 22031 21098
+ 22083 21991
+ 22084 21995
+ 22085 17088
= 22082 22086
imp 22087 130
imp 22078 22088
imp 22089 130
+ 17082 17
+ 17084 69
= 22091 22092
+ 17088 1
= 22094 1378
imp 22095 130
imp 22093 22096
imp 22097 130
+ 22072 17
+ 22076 69
= 22099 22100
+ 22081 1
+ 22085 5
= 22102 22103
imp 22104 130
imp 22101 22105
imp 22106 130
imp 22098 22107
imp 22090 22108
all 22109
all 22110
all 22111
all 22112
+ 21093 22074
+ 22114 22040
+ 22115 16705
* 122 73
+ 21098 22117
+ 22118 22036
+ 22119 16703
= 22116 22120
+ 22117 21098
+ 22122 22028
+ 22123 22040
+ 22124 273
+ 22074 21093
+ 22126 22032
+ 22127 22036
+ 22128 283
= 22125 22129
imp 22130 130
imp 22121 22131
imp 22132 130
+ 16703 17
+ 16705 69
= 22134 22135
imp 22136 1400
imp 22137 130
+ 22115 17
+ 22119 69
= 22139 22140
+ 22124 1
+ 22128 5
= 22142 22143
imp 22144 130
imp 22141 22145
imp 22146 130
imp 22138 22147
imp 22133 22148
all 22149
all 22150
all 22151
all 22152
all 22153
+ 21089 22117
+ 22155 22083
+ 22156 253
* 79 73
+ 21093 22158
+ 22159 22079
+ 22160 16302
= 22157 22161
+ 22158 21093
+ 22163 22071
+ 22164 22083
+ 22165 273
+ 22117 21089
+ 22167 22075
+ 22168 22079
+ 22169 283
= 22166 22170
imp 22171 130
imp 22162 22172
imp 22173 130
+ 16302 17
= 22175 1398
imp 22176 1400
imp 22177 130
+ 22156 17
+ 22160 69
= 22179 22180
+ 22165 1
+ 22169 5
= 22182 22183
imp 22184 130
imp 22181 22185
imp 22186 130
imp 22178 22187
imp 22174 22188
all 22189
all 22190
all 22191
all 22192
all 22193
all 22194
+ 21314 22158
+ 22196 22126
+ 22197 253
* 97 73
+ 21089 22199
+ 22200 22122
+ 22201 262
= 22198 22202
+ 22199 21089
+ 22204 22114
+ 22205 22126
+ 22206 273
+ 22158 21314
+ 22208 22118
+ 22209 22122
+ 22210 283
= 22207 22211
imp 22212 130
imp 22203 22213
imp 22214 130
+ 22197 17
+ 22201 69
= 22216 22217
+ 22206 1
+ 22210 5
= 22219 22220
imp 22221 130
imp 22218 22222
imp 22223 130
imp 1402 22224
imp 22215 22225
all 22226
all 22227
all 22228
all 22229
all 22230
all 22231
all 22232
+ 21356 22199
+ 22234 22167
+ 22235 253
* 744 73
+ 21314 22237
+ 22238 22163
+ 22239 262
= 22236 22240
+ 22237 21314
+ 22242 22155
+ 22243 22167
+ 22244 273
= 22245 1392
imp 22246 130
imp 22241 22247
imp 22248 130
+ 22235 17
+ 22239 69
= 22250 22251
+ 22244 1
= 22253 1407
imp 22254 130
imp 22252 22255
imp 22256 130
imp 1402 22257
imp 22249 22258
all 22259
all 22260
all 22261
all 22262
all 22263
all 22264
all 22265
all 22266
+ 21398 22237
+ 22268 22208
+ 22269 253
* 742 73
+ 21356 22271
+ 22272 22204
+ 22273 262
= 22270 22274
imp 22275 1394
imp 22276 130
+ 22269 17
+ 22273 69
= 22278 22279
imp 22280 1409
imp 22281 130
imp 1402 22282
imp 22277 22283
all 22284
all 22285
all 22286
all 22287
all 22288
all 22289
all 22290
all 22291
all 22292
+ 21438 22271
+ 22199 21356
+ 22294 22295
+ 22296 253
= 22297 1389
imp 22298 1394
imp 22299 130
+ 22296 17
= 22301 1404
imp 22302 1409
imp 22303 130
imp 1402 22304
imp 22300 22305
all 22306
all 22307
all 22308
all 22309
all 22310
all 22311
all 22312
all 22313
all 22314
all 22315
spec 1424 21886 10019
spec 22316 21890 22317
spec 22293 21896 22318
spec 22267 21901 22319
spec 22233 508 22320
spec 22195 512 22321
spec 22154 518 22322
spec 22113 524 22323
spec 22070 3300 22324
spec 22027 3297 22325
spec 21986 3309 22326
spec 21951 3305 22327
+ 318 249
+ 16320 22329
+ 21858 22330
+ 269 320
+ 16317 22332
+ 21862 22333
= 22331 22334
+ 1084 304
+ 17100 22336
+ 22337 22329
+ 21868 22338
+ 111 278
+ 17097 22340
+ 22341 22332
+ 21874 22342
= 22339 22343
imp 22344 130
imp 22335 22345
imp 22346 130
+ 124 270
+ 21826 22348
+ 112 280
+ 21830 22350
= 22349 22351
+ 306 1069
+ 22353 270
+ 21836 22354
+ 319 1085
+ 22356 280
+ 21842 22357
= 22355 22358
imp 22359 130
imp 22352 22360
imp 22361 130
all 22362
+ 1065 86
+ 22364 2078
+ 21793 22365
+ 99 1116
+ 22367 2083
+ 21796 22368
= 22366 22369
+ 1099 312
+ 22371 3629
+ 22372 2078
+ 21802 22373
+ 88 255
+ 22375 3633
+ 22376 2083
+ 21808 22377
= 22374 22378
imp 22379 130
imp 22370 22380
imp 22381 130
all 22382
all 22383
+ 18676 1086
+ 18680 1070
= 22385 22386
+ 18686 1123
+ 18691 1105
= 22388 22389
imp 22390 130
imp 22387 22391
imp 22392 130
all 22393
all 22394
all 22395
+ 1120 1430
+ 3632 22397
+ 18941 22398
+ 1102 1438
+ 3628 22400
+ 18945 22401
= 22399 22402
+ 1065 1444
+ 22404 3643
+ 22405 22397
+ 18951 22406
+ 1081 1453
+ 22408 3638
+ 22409 22400
+ 18956 22410
= 22407 22411
imp 22412 130
imp 22403 22413
imp 22414 130
all 22415
all 22416
all 22417
all 22418
+ 2381 1431
+ 19134 22420
+ 2363 1439
+ 19136 22422
= 22421 22423
+ 1445 2332
+ 22425 1431
+ 19140 22426
+ 1454 2348
+ 22428 1439
+ 19143 22429
= 22427 22430
imp 22431 130
imp 22424 22432
imp 22433 130
all 22434
all 22435
all 22436
all 22437
all 22438
+ 2328 1427
+ 22440 1431
+ 19321 22441
+ 2344 1435
+ 22443 1439
+ 19324 22444
= 22442 22445
+ 2365 1447
+ 1445 22447
+ 22448 1431
+ 19329 22449
+ 2383 1456
+ 1454 22451
+ 22452 1439
+ 19333 22453
= 22450 22454
imp 22455 130
imp 22446 22456
imp 22457 130
all 22458
all 22459
all 22460
all 22461
all 22462
all 22463
spec 1471 184 10019
spec 22464 182 22465
spec 22439 189 22466
spec 22419 187 22467
spec 22396 0 22468
spec 22384 73 22469
spec 22363 73 22470
spec 22347 0 22471
mp 21916 22328 22472
mp 3314 22473 10019
mp 21906 21907 22474
intro 22475
mp 21882 21883 22476
intro 22477
mp 21853 21854 22478
intro 22479
mp 21822 21823 22480
intro 22481
mp 18708 21791 22482
mp 181 22483 10019
mp 10078 10019 22484
+ 2809 5049
+ 2817 5052
= 22486 22487
+ 2827 5057
+ 2836 5061
= 22489 22490
imp 22491 130
imp 22488 22492
imp 22493 130
imp 22494 130
all 22495
imp 22496 130
imp 22497 130
all 22498
imp 22499 130
imp 22500 130
all 22501
imp 22502 130
imp 22503 130
all 22504
imp 22505 130
+ 5397 5477
+ 5385 5480
= 22507 22508
+ 5426 5485
+ 5412 5489
= 22510 22511
imp 22512 130
imp 22509 22513
imp 22514 130
imp 22515 130
all 22516
imp 22517 130
imp 22518 130
all 22519
imp 22520 130
imp 22521 130
all 22522
imp 22523 130
imp 22524 130
all 22525
imp 22526 130
= 1007 18503
imp 22528 130
imp 18501 22529
imp 22530 130
imp 22531 130
all 22532
imp 22533 130
imp 22534 130
all 22535
imp 22536 130
imp 22537 130
all 22538
imp 22539 130
imp 22540 130
all 22541
imp 22542 130
imp 22543 130
+ 1102 650
+ 3628 22545
+ 17336 22546
+ 22547 0
+ 1120 658
+ 3632 22549
+ 17340 22550
+ 22551 73
= 22548 22552
+ 1081 664
+ 22554 3638
+ 22555 22545
+ 17346 22556
+ 22557 0
+ 1065 673
+ 22559 3643
+ 22560 22549
+ 17351 22561
+ 22562 0
= 22558 22563
imp 22564 130
imp 22553 22565
imp 22566 130
imp 22567 130
all 22568
imp 22569 130
imp 22570 130
all 22571
imp 22572 130
imp 22573 130
all 22574
imp 22575 130
imp 22576 130
all 22577
imp 22578 130
imp 22579 130
all 22580
imp 22581 130
imp 22582 130
all 22583
imp 22584 130
imp 22585 130
all 22586
imp 22587 130
imp 22588 130
all 22589
imp 22590 130
imp 22544 22591
imp 22527 22592
imp 18938 22593
imp 18917 22594
+ 5821 5899
+ 5810 5902
= 22596 22597
+ 5848 5907
+ 5835 5911
= 22599 22600
imp 22601 130
imp 22598 22602
imp 22603 130
imp 22604 130
all 22605
imp 22606 130
imp 22607 130
all 22608
imp 22609 130
imp 22610 130
all 22611
imp 22612 130
imp 22613 130
all 22614
imp 22615 130
imp 18168 1010
imp 22617 130
imp 22618 130
all 22619
imp 22620 130
imp 22621 130
all 22622
imp 22623 130
imp 22624 130
all 22625
imp 22626 130
imp 22627 130
all 22628
imp 22629 130
imp 22630 130
+ 2363 651
+ 16955 22632
+ 22633 0
+ 2381 659
+ 16958 22635
+ 22636 73
= 22634 22637
+ 665 2348
+ 22639 651
+ 16963 22640
+ 22641 0
+ 674 2332
+ 22643 659
+ 16967 22644
+ 22645 0
= 22642 22646
imp 22647 130
imp 22638 22648
imp 22649 130
imp 22650 130
all 22651
imp 22652 130
imp 22653 130
all 22654
imp 22655 130
imp 22656 130
all 22657
imp 22658 130
imp 22659 130
all 22660
imp 22661 130
imp 22662 130
all 22663
imp 22664 130
imp 22665 130
all 22666
imp 22667 130
imp 22668 130
all 22669
imp 22670 130
imp 22671 130
all 22672
imp 22673 130
imp 22631 22674
imp 22616 22675
imp 19133 22676
imp 19106 22677
all 22678
+ 6243 6321
+ 6232 6324
= 22680 22681
+ 6270 6329
+ 6257 6333
= 22683 22684
imp 22685 130
imp 22682 22686
imp 22687 130
imp 22688 130
all 22689
imp 22690 130
imp 22691 130
all 22692
imp 22693 130
imp 22694 130
all 22695
imp 22696 130
imp 22697 130
all 22698
imp 22699 130
= 1004 17838
imp 22701 1010
imp 22702 130
imp 22703 130
all 22704
imp 22705 130
imp 22706 130
all 22707
imp 22708 130
imp 22709 130
all 22710
imp 22711 130
imp 22712 130
all 22713
imp 22714 130
imp 22715 130
+ 2344 647
+ 22717 651
+ 16568 22718
+ 22719 0
+ 2328 655
+ 22721 659
+ 16572 22722
+ 22723 73
= 22720 22724
+ 2383 667
+ 665 22726
+ 22727 651
+ 16578 22728
+ 22729 0
+ 2365 676
+ 674 22731
+ 22732 659
+ 16583 22733
+ 22734 0
= 22730 22735
imp 22736 130
imp 22725 22737
imp 22738 130
imp 22739 130
all 22740
imp 22741 130
imp 22742 130
all 22743
imp 22744 130
imp 22745 130
all 22746
imp 22747 130
imp 22748 130
all 22749
imp 22750 130
imp 22751 130
all 22752
imp 22753 130
imp 22754 130
all 22755
imp 22756 130
imp 22757 130
all 22758
imp 22759 130
imp 22760 130
all 22761
imp 22762 130
imp 22716 22763
imp 22700 22764
imp 19319 22765
imp 19288 22766
all 22767
all 22768
+ 406 6723
+ 391 6726
= 22770 22771
+ 441 6731
+ 424 6735
= 22773 22774
imp 22775 130
imp 22772 22776
imp 22777 130
imp 22778 130
all 22779
imp 22780 130
imp 22781 130
all 22782
imp 22783 130
imp 22784 130
all 22785
imp 22786 130
imp 22787 130
all 22788
imp 22789 130
imp 22790 19564
imp 19505 22791
imp 19484 22792
all 22793
all 22794
all 22795
+ 406 7119
+ 391 7122
= 22797 22798
+ 441 7127
+ 424 7131
= 22800 22801
imp 22802 130
imp 22799 22803
imp 22804 130
imp 22805 130
all 22806
imp 22807 130
imp 22808 130
all 22809
imp 22810 130
imp 22811 130
all 22812
imp 22813 130
imp 22814 130
all 22815
imp 22816 130
imp 22817 19739
imp 19670 22818
imp 19635 22819
all 22820
all 22821
all 22822
all 22823
+ 406 7501
+ 391 7504
= 22825 22826
+ 441 7509
+ 424 7513
= 22828 22829
imp 22830 130
imp 22827 22831
imp 22832 130
imp 22833 130
all 22834
imp 22835 130
imp 22836 130
all 22837
imp 22838 130
imp 22839 130
all 22840
imp 22841 130
imp 22842 130
all 22843
imp 22844 130
imp 22845 19903
imp 19838 22846
imp 19811 22847
all 22848
all 22849
all 22850
all 22851
all 22852
+ 406 7880
+ 391 7883
= 22854 22855
+ 441 7888
+ 424 7892
= 22857 22858
imp 22859 130
imp 22856 22860
imp 22861 130
imp 22862 130
all 22863
imp 22864 130
imp 22865 130
all 22866
imp 22867 130
imp 22868 130
all 22869
imp 22870 130
imp 22871 130
all 22872
imp 22873 130
imp 22874 20076
imp 20007 22875
imp 19976 22876
all 22877
all 22878
all 22879
all 22880
all 22881
all 22882
+ 406 8165
+ 391 8168
= 22884 22885
+ 441 8173
+ 424 8177
= 22887 22888
imp 22889 130
imp 22886 22890
imp 22891 130
imp 22892 130
all 22893
imp 22894 130
imp 22895 130
all 22896
imp 22897 130
imp 22898 130
all 22899
imp 22900 130
imp 22901 130
all 22902
imp 22903 130
imp 22904 1263
imp 20171 22905
imp 20150 22906
all 22907
all 22908
all 22909
all 22910
all 22911
all 22912
all 22913
+ 8434 20280
+ 8125 22915
+ 406 22916
+ 8427 20285
+ 8432 22918
+ 391 22919
= 22917 22920
+ 20285 8434
+ 22922 20280
+ 7461 22923
+ 441 22924
+ 20280 8427
+ 22926 20285
+ 7840 22927
+ 424 22928
= 22925 22929
imp 22930 130
imp 22921 22931
imp 22932 130
imp 22933 130
all 22934
imp 22935 130
imp 22936 130
all 22937
imp 22938 130
imp 22939 130
all 22940
imp 22941 130
imp 22942 130
all 22943
imp 22944 130
imp 22945 1263
imp 20305 22946
imp 20271 22947
all 22948
all 22949
all 22950
all 22951
all 22952
all 22953
all 22954
all 22955
+ 8732 315
+ 8432 22957
+ 406 22958
+ 8726 321
+ 8730 22960
+ 391 22961
= 22959 22962
+ 321 8732
+ 22964 315
+ 7840 22965
+ 441 22966
+ 315 8726
+ 22968 321
+ 8125 22969
+ 424 22970
= 22967 22971
imp 22972 130
imp 22963 22973
imp 22974 130
imp 22975 130
all 22976
imp 22977 130
imp 22978 130
all 22979
imp 22980 130
imp 22981 130
all 22982
imp 22983 130
imp 22984 130
all 22985
imp 22986 130
imp 22987 1263
imp 20443 22988
imp 20412 22989
all 22990
all 22991
all 22992
all 22993
all 22994
all 22995
all 22996
all 22997
all 22998
+ 20556 315
+ 8730 23000
+ 406 23001
+ 20552 321
+ 9032 23003
+ 391 23004
= 23002 23005
+ 321 20556
+ 23007 315
+ 8125 23008
+ 441 23009
+ 315 20552
+ 23011 321
+ 8432 23012
+ 424 23013
= 23010 23014
imp 23015 130
imp 23006 23016
imp 23017 130
imp 23018 130
all 23019
imp 23020 130
imp 23021 130
all 23022
imp 23023 130
imp 23024 130
all 23025
imp 23026 130
imp 23027 130
all 23028
imp 23029 130
imp 23030 1263
imp 20585 23031
imp 20551 23032
all 23033
all 23034
all 23035
all 23036
all 23037
all 23038
all 23039
all 23040
all 23041
all 23042
+ 9032 327
+ 406 23044
+ 9285 322
+ 391 23046
= 23045 23047
+ 8432 342
+ 441 23049
+ 8730 335
+ 424 23051
= 23050 23052
imp 23053 130
imp 23048 23054
imp 23055 130
imp 23056 130
all 23057
imp 23058 130
imp 23059 130
all 23060
imp 23061 130
imp 23062 130
all 23063
imp 23064 130
imp 23065 130
all 23066
imp 23067 130
imp 23068 1263
imp 20705 23069
imp 20680 23070
all 23071
all 23072
all 23073
all 23074
all 23075
all 23076
all 23077
all 23078
all 23079
all 23080
all 23081
+ 9285 327
+ 406 23083
+ 9513 322
+ 391 23085
= 23084 23086
+ 9032 335
+ 424 23088
= 1286 23089
imp 23090 130
imp 23087 23091
imp 23092 130
imp 23093 130
all 23094
imp 23095 130
imp 23096 130
all 23097
imp 23098 130
imp 23099 130
all 23100
imp 23101 130
imp 23102 130
all 23103
imp 23104 130
imp 23105 1263
imp 20823 23106
imp 20800 23107
all 23108
all 23109
all 23110
all 23111
all 23112
all 23113
all 23114
all 23115
all 23116
all 23117
all 23118
all 23119
+ 9513 327
+ 406 23121
+ 9724 322
+ 391 23123
= 23122 23124
imp 23125 1289
imp 23126 130
imp 23127 130
all 23128
imp 23129 130
imp 23130 130
all 23131
imp 23132 130
imp 23133 130
all 23134
imp 23135 130
imp 23136 130
all 23137
imp 23138 130
imp 23139 1263
imp 20932 23140
imp 20913 23141
all 23142
all 23143
all 23144
all 23145
all 23146
all 23147
all 23148
all 23149
all 23150
all 23151
all 23152
all 23153
all 23154
+ 9912 322
+ 391 23156
= 1283 23157
imp 23158 1289
imp 23159 130
imp 23160 130
all 23161
imp 23162 130
imp 23163 130
all 23164
imp 23165 130
imp 23166 130
all 23167
imp 23168 130
imp 23169 130
all 23170
imp 23171 130
imp 23172 1263
imp 21036 23173
imp 21019 23174
all 23175
all 23176
all 23177
all 23178
all 23179
all 23180
all 23181
all 23182
all 23183
all 23184
all 23185
all 23186
all 23187
all 23188
spec 1321 3270 21071
spec 23189 3261 23190
spec 23155 3285 23191
spec 23120 1735 23192
spec 23082 477 23193
spec 23043 458 23194
spec 22999 497 23195
spec 22956 487 23196
spec 22914 80 23197
spec 22883 82 23198
spec 22853 85 23199
spec 22824 87 23200
spec 22796 533 23201
spec 22769 535 23202
spec 22679 538 23203
spec 22595 540 23204
mp 18844 23205 10019
mp 18747 23206 21790
+ 21838 2833
+ 23208 4599
+ 23209 4678
+ 21871 2804
+ 23211 4588
+ 23212 4681
= 23210 23213
+ 21888 941
+ 4624 23215
+ 23216 4599
+ 23217 4686
* 533 0
+ 23219 2824
+ 4611 23220
+ 23221 4588
+ 23222 4690
= 23218 23223
imp 23224 130
imp 23214 23225
imp 23226 130
imp 23227 130
all 23228
imp 23229 130
imp 23230 130
all 23231
imp 23232 130
imp 23233 130
all 23234
imp 23235 130
spec 22504 0 10019
+ 21894 960
+ 23238 4251
+ 21899 951
+ 23240 4254
= 23239 23241
* 535 73
+ 23219 23243
+ 2816 23244
+ 23245 960
+ 23246 4259
* 535 0
* 533 73
+ 23248 23249
+ 2808 23250
+ 23251 951
+ 23252 4263
= 23247 23253
imp 23254 130
imp 23242 23255
imp 23256 130
imp 23257 130
all 23258
imp 23259 130
imp 23260 130
all 23261
imp 23262 130
spec 23234 73 10019
+ 21888 23249
* 538 73
+ 23266 950
+ 23265 23267
+ 23268 3833
+ 23219 21884
+ 23243 936
+ 23270 23271
+ 23272 3836
= 23269 23273
+ 21884 959
+ 23248 23266
+ 23275 23276
+ 23277 23267
+ 23278 3841
+ 23249 2815
* 538 0
+ 23281 23243
+ 23280 23282
+ 23283 23271
+ 23284 3845
= 23279 23285
imp 23286 130
imp 23274 23287
imp 23288 130
imp 23289 130
all 23290
imp 23291 130
spec 23261 73 10019
* 540 73
+ 23294 23281
+ 23244 23295
+ 23296 3316
* 540 0
+ 23266 23298
+ 23250 23299
+ 23300 3319
= 23297 23301
+ 23249 23248
+ 23281 23294
+ 23303 23304
+ 23305 23295
+ 23306 3324
+ 23243 23219
+ 23298 23266
+ 23308 23309
+ 23310 23299
+ 23311 3328
= 23307 23312
imp 23313 130
imp 23302 23314
imp 23315 130
spec 23290 0 10019
+ 23296 553
+ 23300 543
= 23318 23319
+ 23306 565
+ 23311 559
= 23321 23322
imp 23323 130
imp 23320 23324
imp 23325 130
+ 23266 23248
+ 23265 23327
+ 23328 18348
+ 23243 23281
+ 23270 23330
+ 23331 18345
= 23329 23332
+ 21884 23219
+ 23334 23276
+ 23335 23327
+ 23336 18355
+ 23249 21888
+ 23338 23282
+ 23339 23330
+ 23340 18352
= 23337 23341
imp 23342 130
imp 23333 23343
imp 23344 130
+ 18352 1
= 23346 18356
imp 23347 130
imp 18350 23348
imp 23349 130
+ 23328 3833
+ 23331 3836
= 23351 23352
+ 23336 1
+ 23340 3845
= 23354 23355
imp 23356 130
imp 23353 23357
imp 23358 130
imp 23350 23359
imp 23345 23360
+ 21894 23308
+ 23362 18022
+ 21899 23303
+ 23364 18020
= 23363 23365
+ 21889 23244
+ 23367 23308
+ 23368 18029
+ 21885 23250
+ 23370 23303
+ 23371 18026
= 23369 23372
imp 23373 130
imp 23366 23374
imp 23375 130
+ 18026 1
+ 18029 5
= 23377 23378
imp 23379 130
imp 18024 23380
imp 23381 130
+ 23362 4251
+ 23364 4254
= 23383 23384
+ 23368 1
+ 23371 5
= 23386 23387
imp 23388 130
imp 23385 23389
imp 23390 130
imp 23382 23391
imp 23376 23392
all 23393
+ 21866 23338
+ 23395 17679
+ 21872 23334
+ 23397 17676
= 23396 23398
+ 21920 23265
+ 23400 23338
+ 23401 17686
+ 21917 23270
+ 23403 23334
+ 23404 17683
= 23402 23405
imp 23406 130
imp 23399 23407
imp 23408 130
+ 17676 17
= 23410 17680
+ 17683 1
+ 17686 5
= 23412 23413
imp 23414 130
imp 23411 23415
imp 23416 130
+ 23395 17
+ 23397 4681
= 23418 23419
+ 23401 1
+ 23404 5
= 23421 23422
imp 23423 130
imp 23420 23424
imp 23425 130
imp 23417 23426
imp 23409 23427
all 23428
all 23429
+ 508 17
+ 512 69
= 23431 23432
+ 518 1
+ 524 5
= 23434 23435
imp 23436 130
imp 23433 23437
imp 23438 130
+ 21886 17
+ 21890 69
= 23440 23441
+ 21896 1
+ 21901 5
= 23443 23444
imp 23445 130
imp 23442 23446
imp 23447 130
imp 23439 23448
imp 21916 23449
all 23450
all 23451
all 23452
+ 21926 273
= 23454 21931
imp 23455 130
imp 21923 23456
imp 23457 130
+ 17098 17
+ 17101 69
= 23459 23460
= 21936 1378
imp 23462 130
imp 23461 23463
imp 23464 130
+ 21918 17
+ 21921 69
= 23466 23467
+ 21930 5
= 21944 23469
imp 23470 130
imp 23468 23471
imp 23472 130
imp 23465 23473
imp 23458 23474
all 23475
all 23476
all 23477
all 23478
+ 21959 273
+ 21963 283
= 23480 23481
imp 23482 130
imp 21956 23483
imp 23484 130
+ 2185 17
+ 2187 69
= 23486 23487
imp 23488 1400
imp 23489 130
+ 21952 17
+ 21954 69
= 23491 23492
imp 23493 21981
imp 23494 130
imp 23490 23495
imp 23485 23496
all 23497
all 23498
all 23499
all 23500
all 23501
+ 21988 253
= 23503 21993
+ 21997 273
+ 22001 283
= 23505 23506
imp 23507 130
imp 23504 23508
imp 23509 130
= 22007 1398
imp 23511 1400
imp 23512 130
+ 21992 69
= 22015 23514
imp 23515 22021
imp 23516 130
imp 23513 23517
imp 23510 23518
all 23519
all 23520
all 23521
all 23522
all 23523
all 23524
+ 22029 253
+ 22033 262
= 23526 23527
+ 22038 273
+ 22042 283
= 23529 23530
imp 23531 130
imp 23528 23532
imp 23533 130
imp 1402 22065
imp 23534 23535
all 23536
all 23537
all 23538
all 23539
all 23540
all 23541
all 23542
+ 22072 253
+ 22076 262
= 23544 23545
= 22082 1392
imp 23547 130
imp 23546 23548
imp 23549 130
= 22102 1407
imp 23551 130
imp 22101 23552
imp 23553 130
imp 1402 23554
imp 23550 23555
all 23556
all 23557
all 23558
all 23559
all 23560
all 23561
all 23562
all 23563
+ 22115 253
+ 22119 262
= 23565 23566
imp 23567 1394
imp 23568 130
imp 22141 1409
imp 23570 130
imp 1402 23571
imp 23569 23572
all 23573
all 23574
all 23575
all 23576
all 23577
all 23578
all 23579
all 23580
all 23581
= 22157 1389
imp 23583 1394
imp 23584 130
= 22179 1404
imp 23586 1409
imp 23587 130
imp 1402 23588
imp 23585 23589
all 23590
all 23591
all 23592
all 23593
all 23594
all 23595
all 23596
all 23597
all 23598
all 23599
spec 1424 23296 10019
spec 23600 23300 23601
spec 23582 23306 23602
spec 23564 23311 23603
spec 23543 543 23604
spec 23525 553 23605
spec 23502 559 23606
spec 23479 565 23607
spec 23453 3319 23608
spec 23430 3316 23609
spec 23394 3328 23610
spec 23361 3324 23611
+ 536 649
+ 17678 23613
+ 23268 23614
+ 667 550
+ 17675 23616
+ 23272 23617
= 23615 23618
+ 259 547
+ 18347 23620
+ 23621 23613
+ 23278 23622
+ 314 675
+ 18344 23624
+ 23625 23616
+ 23284 23626
= 23623 23627
imp 23628 130
imp 23619 23629
imp 23630 130
+ 321 668
+ 23238 23632
+ 315 677
+ 23240 23634
= 23633 23635
+ 549 251
+ 23637 668
+ 23246 23638
+ 537 260
+ 23640 677
+ 23252 23641
= 23639 23642
imp 23643 130
imp 23636 23644
imp 23645 130
all 23646
+ 247 307
+ 23648 17740
+ 23209 23649
+ 305 275
+ 23651 17737
+ 23212 23652
= 23650 23653
+ 266 534
+ 23655 2069
+ 23656 17740
+ 23217 23657
+ 308 654
+ 23659 2073
+ 23660 17737
+ 23222 23661
= 23658 23662
imp 23663 130
imp 23654 23664
imp 23665 130
all 23666
all 23667
+ 2809 261
+ 2817 252
= 23669 23670
+ 2827 282
+ 2836 272
= 23672 23673
imp 23674 130
imp 23671 23675
imp 23676 130
all 23677
all 23678
all 23679
+ 279 1430
+ 2072 23681
+ 5397 23682
+ 269 1438
+ 2068 23684
+ 5385 23685
= 23683 23686
+ 247 1444
+ 23688 2083
+ 23689 23681
+ 5426 23690
+ 256 1453
+ 23692 2078
+ 23693 23684
+ 5412 23694
= 23691 23695
imp 23696 130
imp 23687 23697
imp 23698 130
all 23699
all 23700
all 23701
all 23702
+ 1118 1431
+ 5821 23704
+ 1100 1439
+ 5810 23706
= 23705 23707
+ 1445 1069
+ 23709 1431
+ 5848 23710
+ 1454 1085
+ 23712 1439
+ 5835 23713
= 23711 23714
imp 23715 130
imp 23708 23716
imp 23717 130
all 23718
all 23719
all 23720
all 23721
all 23722
+ 1065 1427
+ 23724 1431
+ 6243 23725
+ 1081 1435
+ 23727 1439
+ 6232 23728
= 23726 23729
+ 1102 1447
+ 1445 23731
+ 23732 1431
+ 6270 23733
+ 1120 1456
+ 1454 23735
+ 23736 1439
+ 6257 23737
= 23734 23738
imp 23739 130
imp 23730 23740
imp 23741 130
all 23742
all 23743
all 23744
all 23745
all 23746
all 23747
spec 1471 533 10019
spec 23748 535 23749
spec 23723 538 23750
spec 23703 540 23751
spec 23680 0 23752
spec 23668 73 23753
spec 23647 73 23754
spec 23631 0 23755
mp 23326 23612 23756
mp 3333 23757 10019
mp 23316 23317 23758
intro 23759
mp 23292 23293 23760
intro 23761
mp 23263 23264 23762
intro 23763
mp 23236 23237 23764
intro 23765
mp 22506 23207 23766
mp 824 23767 10019
mp 10115 10019 23768
+ 18939 21804
+ 23770 5458
+ 18943 21799
+ 23772 5461
= 23771 23773
+ 6241 5808
+ 18948 23775
+ 23776 21804
+ 23777 5466
+ 5819 6230
+ 18953 23779
+ 23780 21799
+ 23781 5470
= 23778 23782
imp 23783 130
imp 23774 23784
imp 23785 130
imp 23786 130
all 23787
imp 23788 130
imp 23789 130
all 23790
imp 23791 130
imp 23792 130
all 23793
imp 23794 130
imp 23795 130
all 23796
imp 23797 130
+ 18559 22546
+ 23799 0
+ 18563 22550
+ 23801 73
= 23800 23802
+ 18569 22556
+ 23804 0
+ 18574 22561
+ 23806 0
= 23805 23807
imp 23808 130
imp 23803 23809
imp 23810 130
imp 23811 130
all 23812
imp 23813 130
imp 23814 130
all 23815
imp 23816 130
imp 23817 130
all 23818
imp 23819 130
imp 23820 130
all 23821
imp 23822 130
imp 23823 130
all 23824
imp 23825 130
imp 23826 130
all 23827
imp 23828 130
imp 23829 130
all 23830
imp 23831 130
imp 23832 130
all 23833
imp 23834 130
imp 22544 23835
imp 22527 23836
imp 23798 23837
imp 18917 23838
+ 18722 18689
+ 23840 5880
+ 18728 18684
+ 23842 5883
= 23841 23843
+ 18716 18675
+ 23845 18689
+ 23846 5888
+ 18711 18679
+ 23848 18684
+ 23849 5892
= 23847 23850
imp 23851 130
imp 23844 23852
imp 23853 130
imp 23854 130
all 23855
imp 23856 130
imp 23857 130
all 23858
imp 23859 130
imp 23860 130
all 23861
imp 23862 130
imp 23863 130
all 23864
imp 23865 130
+ 18225 22632
+ 23867 0
+ 18228 22635
+ 23869 73
= 23868 23870
+ 18233 22640
+ 23872 0
+ 18237 22644
+ 23874 0
= 23873 23875
imp 23876 130
imp 23871 23877
imp 23878 130
imp 23879 130
all 23880
imp 23881 130
imp 23882 130
all 23883
imp 23884 130
imp 23885 130
all 23886
imp 23887 130
imp 23888 130
all 23889
imp 23890 130
imp 23891 130
all 23892
imp 23893 130
imp 23894 130
all 23895
imp 23896 130
imp 23897 130
all 23898
imp 23899 130
imp 23900 130
all 23901
imp 23902 130
imp 22631 23903
imp 22616 23904
imp 23866 23905
imp 19106 23906
all 23907
+ 1911 18953
+ 23909 6302
+ 1919 18948
+ 23911 6305
= 23910 23912
+ 1903 18939
+ 23914 18953
+ 23915 6310
+ 1896 18943
+ 23917 18948
+ 23918 6314
= 23916 23919
imp 23920 130
imp 23913 23921
imp 23922 130
imp 23923 130
all 23924
imp 23925 130
imp 23926 130
all 23927
imp 23928 130
imp 23929 130
all 23930
imp 23931 130
imp 23932 130
all 23933
imp 23934 130
+ 17897 22718
+ 23936 0
+ 17901 22722
+ 23938 73
= 23937 23939
+ 17907 22728
+ 23941 0
+ 17912 22733
+ 23943 0
= 23942 23944
imp 23945 130
imp 23940 23946
imp 23947 130
imp 23948 130
all 23949
imp 23950 130
imp 23951 130
all 23952
imp 23953 130
imp 23954 130
all 23955
imp 23956 130
imp 23957 130
all 23958
imp 23959 130
imp 23960 130
all 23961
imp 23962 130
imp 23963 130
all 23964
imp 23965 130
imp 23966 130
all 23967
imp 23968 130
imp 23969 130
all 23970
imp 23971 130
imp 22716 23972
imp 22700 23973
imp 23935 23974
imp 19288 23975
all 23976
all 23977
+ 18712 6704
+ 18717 6707
= 23979 23980
+ 18724 6712
+ 18730 6716
= 23982 23983
imp 23984 130
imp 23981 23985
imp 23986 130
imp 23987 130
all 23988
imp 23989 130
imp 23990 130
all 23991
imp 23992 130
imp 23993 130
all 23994
imp 23995 130
imp 23996 130
all 23997
imp 23998 130
+ 2326 652
+ 24000 0
+ 2342 660
+ 24002 73
= 24001 24003
+ 2360 670
+ 24005 0
+ 2378 679
+ 24007 0
= 24006 24008
imp 24009 130
imp 24004 24010
imp 24011 130
imp 24012 130
all 24013
imp 24014 130
imp 24015 130
all 24016
imp 24017 130
imp 24018 130
all 24019
imp 24020 130
imp 24021 130
all 24022
imp 24023 130
imp 24024 130
all 24025
imp 24026 130
imp 24027 130
all 24028
imp 24029 130
imp 24030 130
all 24031
imp 24032 130
imp 24033 130
all 24034
imp 24035 130
imp 1025 24036
imp 22790 24037
imp 23999 24038
imp 19484 24039
all 24040
all 24041
all 24042
+ 935 1895
+ 1893 24044
+ 24045 7100
+ 1901 944
+ 1900 24047
+ 24048 7103
= 24046 24049
+ 1909 953
+ 1908 24051
+ 24052 24044
+ 24053 7108
+ 961 1918
+ 1916 24055
+ 24056 24047
+ 24057 7112
= 24054 24058
imp 24059 130
imp 24050 24060
imp 24061 130
imp 24062 130
all 24063
imp 24064 130
imp 24065 130
all 24066
imp 24067 130
imp 24068 130
all 24069
imp 24070 130
imp 24071 130
all 24072
imp 24073 130
+ 2357 1200
+ 16576 24075
+ 24076 652
+ 24077 0
+ 2375 1209
+ 16581 24079
+ 24080 660
+ 24081 73
= 24078 24082
+ 2337 1216
+ 24084 16571
+ 24085 24075
+ 24086 670
+ 24087 0
+ 2321 1226
+ 24089 16567
+ 24090 24079
+ 24091 679
+ 24092 0
= 24088 24093
imp 24094 130
imp 24083 24095
imp 24096 130
imp 24097 130
all 24098
imp 24099 130
imp 24100 130
all 24101
imp 24102 130
imp 24103 130
all 24104
imp 24105 130
imp 24106 130
all 24107
imp 24108 130
imp 24109 130
all 24110
imp 24111 130
imp 24112 130
all 24113
imp 24114 130
imp 24115 130
all 24116
imp 24117 130
imp 24118 130
all 24119
imp 24120 130
imp 1025 24121
imp 22817 24122
imp 24074 24123
imp 19635 24124
all 24125
all 24126
all 24127
all 24128
+ 795 937
+ 24130 7482
+ 778 945
+ 24132 7485
= 24131 24133
+ 746 954
+ 24135 937
+ 24136 7490
+ 761 963
+ 24138 945
+ 24139 7494
= 24137 24140
imp 24141 130
imp 24134 24142
imp 24143 130
imp 24144 130
all 24145
imp 24146 130
imp 24147 130
all 24148
imp 24149 130
imp 24150 130
all 24151
imp 24152 130
imp 24153 130
all 24154
imp 24155 130
+ 3028 1201
+ 24157 652
+ 24158 0
+ 3046 1210
+ 24160 660
+ 24161 73
= 24159 24162
+ 1217 3014
+ 24164 1201
+ 24165 670
+ 24166 0
+ 1227 2998
+ 24168 1210
+ 24169 679
+ 24170 0
= 24167 24171
imp 24172 130
imp 24163 24173
imp 24174 130
imp 24175 130
all 24176
imp 24177 130
imp 24178 130
all 24179
imp 24180 130
imp 24181 130
all 24182
imp 24183 130
imp 24184 130
all 24185
imp 24186 130
imp 24187 130
all 24188
imp 24189 130
imp 24190 130
all 24191
imp 24192 130
imp 24193 130
all 24194
imp 24195 130
imp 24196 130
all 24197
imp 24198 130
imp 1025 24199
imp 22845 24200
imp 24156 24201
imp 19811 24202
all 24203
all 24204
all 24205
all 24206
all 24207
+ 738 933
+ 24209 937
+ 24210 7861
+ 940 757
+ 24212 945
+ 24213 7864
= 24211 24214
+ 773 950
+ 24216 954
+ 24217 937
+ 24218 7869
+ 958 791
+ 24220 963
+ 24221 945
+ 24222 7873
= 24219 24223
imp 24224 130
imp 24215 24225
imp 24226 130
imp 24227 130
all 24228
imp 24229 130
imp 24230 130
all 24231
imp 24232 130
imp 24233 130
all 24234
imp 24235 130
imp 24236 130
all 24237
imp 24238 130
+ 3010 1197
+ 24240 1201
+ 24241 652
+ 24242 0
+ 2994 1206
+ 24244 1210
+ 24245 660
+ 24246 73
= 24243 24247
+ 3048 1219
+ 1217 24249
+ 24250 1201
+ 24251 670
+ 24252 0
+ 3030 1229
+ 1227 24254
+ 24255 1210
+ 24256 679
+ 24257 0
= 24253 24258
imp 24259 130
imp 24248 24260
imp 24261 130
imp 24262 130
all 24263
imp 24264 130
imp 24265 130
all 24266
imp 24267 130
imp 24268 130
all 24269
imp 24270 130
imp 24271 130
all 24272
imp 24273 130
imp 24274 130
all 24275
imp 24276 130
imp 24277 130
all 24278
imp 24279 130
imp 24280 130
all 24281
imp 24282 130
imp 24283 130
all 24284
imp 24285 130
imp 1025 24286
imp 22874 24287
imp 24239 24288
imp 19976 24289
all 24290
all 24291
all 24292
all 24293
all 24294
all 24295
+ 938 8146
+ 946 8149
= 24297 24298
+ 956 8154
+ 965 8158
= 24300 24301
imp 24302 130
imp 24299 24303
imp 24304 130
imp 24305 130
all 24306
imp 24307 130
imp 24308 130
all 24309
imp 24310 130
imp 24311 130
all 24312
imp 24313 130
imp 24314 130
all 24315
imp 24316 130
imp 24317 22905
imp 20150 24318
all 24319
all 24320
all 24321
all 24322
all 24323
all 24324
all 24325
+ 938 20307
+ 946 20310
= 24327 24328
+ 956 20315
+ 965 20319
= 24330 24331
imp 24332 130
imp 24329 24333
imp 24334 130
imp 24335 130
all 24336
imp 24337 130
imp 24338 130
all 24339
imp 24340 130
imp 24341 130
all 24342
imp 24343 130
imp 24344 130
all 24345
imp 24346 130
imp 24347 22946
imp 20271 24348
all 24349
all 24350
all 24351
all 24352
all 24353
all 24354
all 24355
all 24356
+ 938 20445
+ 946 20448
= 24358 24359
+ 956 20453
+ 965 20457
= 24361 24362
imp 24363 130
imp 24360 24364
imp 24365 130
imp 24366 130
all 24367
imp 24368 130
imp 24369 130
all 24370
imp 24371 130
imp 24372 130
all 24373
imp 24374 130
imp 24375 130
all 24376
imp 24377 130
imp 24378 22988
imp 20412 24379
all 24380
all 24381
all 24382
all 24383
all 24384
all 24385
all 24386
all 24387
all 24388
+ 938 20587
+ 946 20590
= 24390 24391
+ 956 20595
+ 965 20599
= 24393 24394
imp 24395 130
imp 24392 24396
imp 24397 130
imp 24398 130
all 24399
imp 24400 130
imp 24401 130
all 24402
imp 24403 130
imp 24404 130
all 24405
imp 24406 130
imp 24407 130
all 24408
imp 24409 130
imp 24410 23031
imp 20551 24411
all 24412
all 24413
all 24414
all 24415
all 24416
all 24417
all 24418
all 24419
all 24420
all 24421
+ 938 20706
+ 946 20708
= 24423 24424
+ 956 20711
+ 965 20713
= 24426 24427
imp 24428 130
imp 24425 24429
imp 24430 130
imp 24431 130
all 24432
imp 24433 130
imp 24434 130
all 24435
imp 24436 130
imp 24437 130
all 24438
imp 24439 130
imp 24440 130
all 24441
imp 24442 130
imp 24443 23069
imp 20680 24444
all 24445
all 24446
all 24447
all 24448
all 24449
all 24450
all 24451
all 24452
all 24453
all 24454
all 24455
+ 938 20824
+ 946 20826
= 24457 24458
+ 965 20829
= 1326 24460
imp 24461 130
imp 24459 24462
imp 24463 130
imp 24464 130
all 24465
imp 24466 130
imp 24467 130
all 24468
imp 24469 130
imp 24470 130
all 24471
imp 24472 130
imp 24473 130
all 24474
imp 24475 130
imp 24476 23106
imp 20800 24477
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
+ 938 20933
+ 946 20935
= 24491 24492
imp 24493 1329
imp 24494 130
imp 24495 130
all 24496
imp 24497 130
imp 24498 130
all 24499
imp 24500 130
imp 24501 130
all 24502
imp 24503 130
imp 24504 130
all 24505
imp 24506 130
imp 24507 23140
imp 20913 24508
all 24509
all 24510
all 24511
all 24512
all 24513
all 24514
all 24515
all 24516
all 24517
all 24518
all 24519
all 24520
all 24521
+ 946 21037
= 1323 24523
imp 24524 1329
imp 24525 130
imp 24526 130
all 24527
imp 24528 130
imp 24529 130
all 24530
imp 24531 130
imp 24532 130
all 24533
imp 24534 130
imp 24535 130
all 24536
imp 24537 130
imp 24538 23173
imp 21019 24539
all 24540
all 24541
all 24542
all 24543
all 24544
all 24545
all 24546
all 24547
all 24548
all 24549
all 24550
all 24551
all 24552
all 24553
spec 1360 3270 21071
spec 24554 3261 24555
spec 24522 3285 24556
spec 24490 1735 24557
spec 24456 477 24558
spec 24422 458 24559
spec 24389 497 24560
spec 24357 487 24561
spec 24326 184 24562
spec 24296 182 24563
spec 24208 189 24564
spec 24129 187 24565
spec 24043 533 24566
spec 23978 535 24567
spec 23908 538 24568
spec 23839 540 24569
mp 18844 24570 10019
mp 18708 24571 22482
mp 22506 24572 23766
mp 824 24573 10019
mp 1153 10019 24574
+ 3357 0
+ 3349 0
= 24576 24577
+ 3376 0
+ 3367 0
= 24579 24580
imp 24581 130
imp 24578 24582
imp 24583 130
= 1549 1552
imp 24585 130
imp 1708 24586
imp 24587 130
imp 24588 130
+ 18465 0
+ 18454 0
= 24590 24591
+ 18493 0
+ 18480 0
= 24593 24594
imp 24595 130
imp 24592 24596
imp 24597 130
imp 24598 130
imp 24589 24599
imp 14558 24600
imp 1543 1554
imp 24602 130
imp 24603 130
+ 18131 0
+ 18119 0
= 24605 24606
+ 18160 0
+ 18146 0
= 24608 24609
imp 24610 130
imp 24607 24611
imp 24612 130
imp 24613 130
imp 24604 24614
imp 14189 24615
all 24616
= 1539 1549
imp 24618 1554
imp 24619 130
imp 24620 130
+ 17804 0
+ 17793 0
= 24622 24623
+ 17831 0
+ 17818 0
= 24625 24626
imp 24627 130
imp 24624 24628
imp 24629 130
imp 24630 130
imp 24621 24631
imp 13837 24632
all 24633
all 24634
+ 5082 0
+ 5078 0
= 24636 24637
+ 5093 0
+ 5088 0
= 24639 24640
imp 24641 130
imp 24638 24642
imp 24643 130
imp 24644 130
imp 1557 24645
imp 13487 24646
all 24647
all 24648
all 24649
= 13239 1542
imp 24651 130
imp 13238 24652
imp 24653 130
imp 24654 130
+ 403 4714
+ 5510 24656
+ 24657 0
+ 4719 389
+ 5505 24659
+ 24660 0
= 24658 24661
+ 4709 438
+ 5522 24663
+ 24664 24656
+ 24665 0
+ 420 4705
+ 5516 24667
+ 24668 24659
+ 24669 0
= 24666 24670
imp 24671 130
imp 24662 24672
imp 24673 130
imp 24674 130
imp 1557 24675
imp 24655 24676
all 24677
all 24678
all 24679
all 24680
imp 12995 1544
imp 24682 130
imp 24683 130
+ 5931 405
+ 24685 0
+ 5927 390
+ 24687 0
= 24686 24688
+ 5941 439
+ 24690 405
+ 24691 0
+ 5936 422
+ 24693 390
+ 24694 0
= 24692 24695
imp 24696 130
imp 24689 24697
imp 24698 130
imp 24699 130
imp 1557 24700
imp 24684 24701
all 24702
all 24703
all 24704
all 24705
all 24706
= 1739 1539
imp 24708 1544
imp 24709 130
imp 24710 130
+ 6352 401
+ 24712 405
+ 24713 0
+ 385 6348
+ 24715 390
+ 24716 0
= 24714 24717
+ 6362 435
+ 24719 439
+ 24720 405
+ 24721 0
+ 417 6357
+ 24723 422
+ 24724 390
+ 24725 0
= 24722 24726
imp 24727 130
imp 24718 24728
imp 24729 130
imp 24730 130
imp 1557 24731
imp 24711 24732
all 24733
all 24734
all 24735
all 24736
all 24737
all 24738
mp 1644 10019 10019
spec 1576 587 24740
spec 24739 581 24741
spec 24707 601 24742
spec 24681 595 24743
spec 24650 69 24744
spec 24635 17 24745
spec 24617 5 24746
spec 24601 1 24747
+ 5078 73
= 24636 24749
imp 24750 24642
imp 24751 130
imp 24752 130
all 24753
imp 24754 130
imp 24755 130
all 24756
imp 24757 130
imp 24758 130
all 24759
imp 24760 130
imp 24761 130
all 24762
imp 24763 130
+ 24660 73
= 24658 24765
imp 24766 24672
imp 24767 130
imp 24768 130
all 24769
imp 24770 130
imp 24771 130
all 24772
imp 24773 130
imp 24774 130
all 24775
imp 24776 130
imp 24777 130
all 24778
imp 24779 130
= 13838 1552
imp 24781 130
imp 13833 24782
imp 24783 130
imp 24784 130
imp 24780 24785
+ 24687 73
= 24686 24787
imp 24788 24697
imp 24789 130
imp 24790 130
all 24791
imp 24792 130
imp 24793 130
all 24794
imp 24795 130
imp 24796 130
all 24797
imp 24798 130
imp 24799 130
all 24800
imp 24801 130
imp 13483 1554
imp 24803 130
imp 24804 130
imp 24802 24805
all 24806
+ 24716 73
= 24714 24808
imp 24809 24728
imp 24810 130
imp 24811 130
all 24812
imp 24813 130
imp 24814 130
all 24815
imp 24816 130
imp 24817 130
all 24818
imp 24819 130
imp 24820 130
all 24821
imp 24822 130
= 13239 1549
imp 24824 1554
imp 24825 130
imp 24826 130
imp 24823 24827
all 24828
all 24829
spec 1597 587 24740
spec 24830 581 24831
spec 24807 601 24832
spec 24786 595 24833
mp 24764 24834 10019
mp 14900 24748 24835
= 1479 1538
= 1539 1541
imp 24838 130
imp 24837 24839
imp 24840 130
imp 24841 130
imp 24842 24589
imp 18434 24843
imp 1540 130
imp 1480 24845
imp 24846 130
imp 24847 130
imp 24848 24604
imp 18098 24849
all 24850
imp 24837 130
imp 1748 24852
imp 24853 130
imp 24854 130
imp 24855 24621
imp 17770 24856
all 24857
all 24858
imp 1484 1557
imp 303 24860
all 24861
all 24862
all 24863
= 1476 1542
imp 24865 130
imp 1747 24866
imp 24867 130
imp 24868 130
imp 24869 1557
imp 17193 24870
all 24871
all 24872
all 24873
all 24874
imp 10130 1544
imp 24876 130
imp 24877 130
imp 24878 1557
imp 16802 24879
all 24880
all 24881
all 24882
all 24883
all 24884
= 10127 1539
imp 24886 1544
imp 24887 130
imp 24888 130
imp 24889 1557
imp 16413 24890
all 24891
all 24892
all 24893
all 24894
all 24895
all 24896
mp 2290 10019 10019
spec 1733 262 24898
spec 24897 253 24899
spec 24885 283 24900
spec 24875 273 24901
spec 24864 69 24902
spec 24859 17 24903
spec 24851 5 24904
spec 24844 1 24905
mp 699 24906 10019
+ 938 458
+ 946 477
= 24908 24909
+ 956 487
+ 965 497
= 24911 24912
imp 24913 130
imp 24910 24914
imp 24915 130
imp 24916 130
all 24917
imp 24918 130
imp 24919 130
all 24920
imp 24921 130
imp 24922 130
all 24923
imp 24924 130
imp 24925 130
all 24926
imp 24927 130
+ 2832 941
+ 943 950
+ 24929 24930
+ 24931 477
+ 932 2824
+ 958 936
+ 24933 24934
+ 24935 1735
= 24932 24936
+ 940 962
+ 4588 24938
+ 24939 24930
+ 24940 273
+ 952 933
+ 4599 24942
+ 24943 24934
+ 24944 458
= 24941 24945
imp 24946 130
imp 24937 24947
imp 24948 130
imp 24949 130
all 24950
imp 24951 130
imp 24952 130
all 24953
imp 24954 130
imp 24955 130
all 24956
imp 24957 130
imp 24958 130
all 24959
imp 24960 130
= 13239 1552
imp 24962 130
imp 13238 24963
imp 24964 130
imp 24965 130
imp 24966 24842
imp 24961 24967
+ 2825 960
+ 24969 1735
+ 2834 951
+ 24971 3285
= 24970 24972
+ 2816 934
+ 24974 960
+ 24975 273
+ 2808 942
+ 24977 951
+ 24978 283
= 24976 24979
imp 24980 130
imp 24973 24981
imp 24982 130
imp 24983 130
all 24984
imp 24985 130
imp 24986 130
all 24987
imp 24988 130
imp 24989 130
all 24990
imp 24991 130
imp 24992 130
all 24993
imp 24994 130
imp 12995 1554
imp 24996 130
imp 24997 130
imp 24998 24848
imp 24995 24999
all 25000
+ 2811 2833
+ 25002 4599
+ 25003 253
+ 2823 2804
+ 25005 4588
+ 25006 3261
= 25004 25007
+ 4624 24929
+ 25009 4599
+ 25010 273
+ 4611 24933
+ 25012 4588
+ 25013 283
= 25011 25014
imp 25015 130
imp 25008 25016
imp 25017 130
imp 25018 130
all 25019
imp 25020 130
imp 25021 130
all 25022
imp 25023 130
imp 25024 130
all 25025
imp 25026 130
imp 25027 130
all 25028
imp 25029 130
= 1739 1549
imp 25031 1554
imp 25032 130
imp 25033 130
imp 25034 24855
imp 25030 25035
all 25036
all 25037
imp 1557 1484
imp 2874 25039
all 25040
all 25041
all 25042
+ 935 2821
+ 5395 25044
+ 25045 253
+ 2829 944
+ 5383 25047
+ 25048 262
= 25046 25049
+ 2811 953
+ 5423 25051
+ 25052 25044
+ 25053 273
+ 961 2804
+ 5409 25055
+ 25056 25047
+ 25057 283
= 25054 25058
imp 25059 130
imp 25050 25060
imp 25061 130
imp 25062 130
all 25063
imp 25064 130
imp 25065 130
all 25066
imp 25067 130
imp 25068 130
all 25069
imp 25070 130
imp 25071 130
all 25072
imp 25073 130
imp 1557 24869
imp 25074 25075
all 25076
all 25077
all 25078
all 25079
+ 5820 937
+ 25081 253
+ 5809 945
+ 25083 262
= 25082 25084
+ 5846 954
+ 25086 937
+ 25087 273
+ 5833 963
+ 25089 945
+ 25090 283
= 25088 25091
imp 25092 130
imp 25085 25093
imp 25094 130
imp 25095 130
all 25096
imp 25097 130
imp 25098 130
all 25099
imp 25100 130
imp 25101 130
all 25102
imp 25103 130
imp 25104 130
all 25105
imp 25106 130
imp 1557 24878
imp 25107 25108
all 25109
all 25110
all 25111
all 25112
all 25113
+ 6241 933
+ 25115 937
+ 25116 253
+ 940 6230
+ 25118 945
+ 25119 262
= 25117 25120
+ 6267 950
+ 25122 954
+ 25123 937
+ 25124 273
+ 958 6254
+ 25126 963
+ 25127 945
+ 25128 283
= 25125 25129
imp 25130 130
imp 25121 25131
imp 25132 130
imp 25133 130
all 25134
imp 25135 130
imp 25136 130
all 25137
imp 25138 130
imp 25139 130
all 25140
imp 25141 130
imp 25142 130
all 25143
imp 25144 130
imp 1557 24889
imp 25145 25146
all 25147
all 25148
all 25149
all 25150
all 25151
all 25152
mp 2622 10019 10019
spec 2300 262 25154
spec 25153 253 25155
spec 25114 283 25156
spec 25080 273 25157
spec 25043 459 25158
spec 25038 461 25159
spec 25001 464 25160
spec 24968 466 25161
+ 23248 962
+ 25163 2120
+ 25164 497
+ 23281 933
+ 25166 2115
+ 25167 458
= 25165 25168
+ 23298 386
+ 24934 25170
+ 25171 2120
+ 25172 459
* 262 0
+ 25174 953
+ 24930 25175
+ 25176 2115
+ 25177 487
= 25173 25178
imp 25179 130
imp 25169 25180
imp 25181 130
imp 25182 130
all 25183
imp 25184 130
imp 25185 130
all 25186
imp 25187 130
imp 25188 130
all 25189
imp 25190 130
spec 24926 0 10019
+ 23281 23298
+ 25193 419
+ 25194 487
+ 23298 23281
+ 25196 436
+ 25197 497
= 25195 25198
* 253 0
+ 25174 25200
+ 945 25201
+ 25202 419
+ 25203 461
+ 25200 25174
+ 937 25205
+ 25206 436
+ 25207 459
= 25204 25208
imp 25209 130
imp 25199 25210
imp 25211 130
imp 25212 130
all 25213
imp 25214 130
imp 25215 130
all 25216
imp 25217 130
spec 25189 0 10019
+ 23298 25174
* 283 0
+ 25221 435
+ 25220 25222
+ 25223 459
+ 25174 23298
+ 25200 404
+ 25225 25226
+ 25227 487
= 25224 25228
+ 23298 418
+ 25200 25221
+ 25230 25231
+ 25232 25222
+ 25233 464
+ 25174 944
+ 25221 25200
+ 25235 25236
+ 25237 25226
+ 25238 461
= 25234 25239
imp 25240 130
imp 25229 25241
imp 25242 130
imp 25243 130
all 25244
imp 25245 130
spec 25216 0 10019
* 273 0
* 283 75
+ 25248 25249
+ 25201 25250
+ 25251 461
* 273 75
+ 25221 25253
+ 25205 25254
+ 25255 459
= 25252 25256
* 253 75
+ 25174 25258
+ 25221 25248
+ 25259 25260
+ 25261 25250
+ 25262 466
* 262 75
+ 25200 25264
+ 25248 25221
+ 25265 25266
+ 25267 25254
+ 25268 464
= 25263 25269
imp 25270 130
imp 25257 25271
imp 25272 130
spec 25244 75 10019
+ 25251 586
+ 25255 580
= 25275 25276
+ 25262 600
+ 25268 594
= 25278 25279
imp 25280 130
imp 25277 25281
imp 25282 130
+ 25221 25258
+ 25220 25284
+ 25285 18365
+ 25200 25249
+ 25225 25287
+ 25288 18362
= 25286 25289
+ 23298 25264
+ 25291 25231
+ 25292 25284
+ 25293 18373
* 540 75
+ 25174 25295
+ 25296 25236
+ 25297 25287
+ 25298 18370
= 25294 25299
imp 25300 130
imp 25290 25301
imp 25302 130
+ 18370 1
= 25304 18374
imp 25305 130
imp 18367 25306
imp 25307 130
+ 25285 459
+ 25288 487
= 25309 25310
+ 25293 1
+ 25298 461
= 25312 25313
imp 25314 130
imp 25311 25315
imp 25316 130
imp 25308 25317
imp 25303 25318
+ 25193 25265
+ 25320 18037
+ 25196 25259
+ 25322 18035
= 25321 25323
+ 23281 25295
+ 25325 25201
+ 25326 25265
+ 25327 18044
* 538 75
+ 23298 25329
+ 25330 25205
+ 25331 25259
+ 25332 18041
= 25328 25333
imp 25334 130
imp 25324 25335
imp 25336 130
+ 18041 1
+ 18044 5
= 25338 25339
imp 25340 130
imp 18039 25341
imp 25342 130
+ 25320 487
+ 25322 497
= 25344 25345
+ 25327 1
+ 25332 5
= 25347 25348
imp 25349 130
imp 25346 25350
imp 25351 130
imp 25343 25352
imp 25337 25353
all 25354
+ 23248 23281
+ 25356 25296
+ 25357 17697
+ 23281 23248
+ 25359 25291
+ 25360 17694
= 25358 25361
+ 23248 25329
+ 25363 25220
+ 25364 25296
+ 25365 17707
* 535 75
+ 23281 25367
+ 25368 25225
+ 25369 25291
+ 25370 17703
= 25366 25371
imp 25372 130
imp 25362 25373
imp 25374 130
+ 17694 17
= 25376 17698
+ 17703 1
+ 17707 5
= 25378 25379
imp 25380 130
imp 25377 25381
imp 25382 130
+ 25357 17
+ 25360 458
= 25384 25385
+ 25365 1
+ 25370 5
= 25387 25388
imp 25389 130
imp 25386 25390
imp 25391 130
imp 25383 25392
imp 25375 25393
all 25394
all 25395
+ 23219 23248
+ 25397 25330
+ 25398 17489
+ 23248 23219
+ 25400 25325
+ 25401 17485
= 25399 25402
+ 23219 25367
+ 25404 25193
+ 25405 25330
+ 25406 17499
* 533 75
+ 23248 25408
+ 25409 25196
+ 25410 25325
+ 25411 17495
= 25407 25412
imp 25413 130
imp 25403 25414
imp 25415 130
+ 17485 17
+ 17489 69
= 25417 25418
+ 17495 1
+ 17499 5
= 25420 25421
imp 25422 130
imp 25419 25423
imp 25424 130
+ 25398 17
+ 25401 69
= 25426 25427
+ 25406 1
+ 25411 5
= 25429 25430
imp 25431 130
imp 25428 25432
imp 25433 130
imp 25425 25434
imp 25416 25435
all 25436
all 25437
all 25438
+ 21888 23219
+ 25440 25368
+ 17114 17701
+ 25441 25442
+ 23219 21888
+ 25444 25363
+ 17114 17705
+ 25445 25446
= 25443 25447
+ 21888 25408
+ 25449 25356
+ 25450 25368
+ 25451 273
* 187 75
+ 23219 25453
+ 25454 25359
+ 25455 25363
+ 17692 17125
+ 25457 17705
+ 25456 25458
= 25452 25459
imp 25460 130
imp 25448 25461
imp 25462 130
+ 25446 17
+ 25442 69
= 25464 25465
+ 25458 1
= 25467 1378
imp 25468 130
imp 25466 25469
imp 25470 130
+ 25441 17
+ 25445 69
= 25472 25473
+ 25451 1
+ 25456 5
= 25475 25476
imp 25477 130
imp 25474 25478
imp 25479 130
imp 25471 25480
imp 25463 25481
all 25482
all 25483
all 25484
all 25485
+ 21871 21888
+ 25487 25409
+ 309 17493
+ 25488 25489
+ 21888 21871
+ 25491 25404
+ 309 17497
+ 25492 25493
= 25490 25494
+ 21871 25453
+ 25496 25397
+ 25497 25409
+ 25498 273
* 189 75
+ 21888 25500
+ 25501 25400
+ 25502 25404
+ 25503 283
= 25499 25504
imp 25505 130
imp 25495 25506
imp 25507 130
+ 25493 17
+ 25489 69
= 25509 25510
imp 25511 1400
imp 25512 130
+ 25488 17
+ 25492 69
= 25514 25515
+ 25498 1
+ 25503 5
= 25517 25518
imp 25519 130
imp 25516 25520
imp 25521 130
imp 25513 25522
imp 25508 25523
all 25524
all 25525
all 25526
all 25527
all 25528
+ 21838 21871
+ 25530 25454
+ 25531 253
+ 21871 21838
+ 25533 25449
+ 305 307
+ 25535 17129
+ 25534 25536
= 25532 25537
+ 21838 25500
+ 25539 25440
+ 25540 25454
+ 25541 273
* 182 75
+ 21871 25543
+ 25544 25444
+ 25545 25449
+ 25546 283
= 25542 25547
imp 25548 130
imp 25538 25549
imp 25550 130
+ 25536 17
= 25552 1398
imp 25553 1400
imp 25554 130
+ 25531 17
+ 25534 69
= 25556 25557
+ 25541 1
+ 25546 5
= 25559 25560
imp 25561 130
imp 25558 25562
imp 25563 130
imp 25555 25564
imp 25551 25565
all 25566
all 25567
all 25568
all 25569
all 25570
all 25571
+ 21805 21838
+ 25573 25501
+ 25574 253
+ 21838 21805
+ 25576 25496
+ 25577 262
= 25575 25578
+ 21805 25543
+ 25580 25487
+ 25581 25501
+ 25582 273
* 184 75
+ 21838 25584
+ 25585 25491
+ 25586 25496
+ 25587 283
= 25583 25588
imp 25589 130
imp 25579 25590
imp 25591 130
+ 25574 17
+ 25577 69
= 25593 25594
+ 25582 1
+ 25587 5
= 25596 25597
imp 25598 130
imp 25595 25599
imp 25600 130
imp 1402 25601
imp 25592 25602
all 25603
all 25604
all 25605
all 25606
all 25607
all 25608
all 25609
+ 21182 21805
+ 25611 25544
+ 25612 253
+ 21805 21182
+ 25614 25539
+ 25615 262
= 25613 25616
+ 21182 25584
+ 25618 25530
+ 25619 25544
+ 25620 273
= 25621 1392
imp 25622 130
imp 25617 25623
imp 25624 130
+ 25612 17
+ 25615 69
= 25626 25627
+ 25620 1
= 25629 1407
imp 25630 130
imp 25628 25631
imp 25632 130
imp 1402 25633
imp 25625 25634
all 25635
all 25636
all 25637
all 25638
all 25639
all 25640
all 25641
all 25642
+ 21154 21182
+ 25644 25585
+ 25645 253
+ 21182 21154
+ 25647 25580
+ 25648 262
= 25646 25649
imp 25650 1394
imp 25651 130
+ 25645 17
+ 25648 69
= 25653 25654
imp 25655 1409
imp 25656 130
imp 1402 25657
imp 25652 25658
all 25659
all 25660
all 25661
all 25662
all 25663
all 25664
all 25665
all 25666
all 25667
+ 21136 21154
* 87 75
+ 21805 25670
+ 25669 25671
+ 25672 253
= 25673 1389
imp 25674 1394
imp 25675 130
+ 25672 17
= 25677 1404
imp 25678 1409
imp 25679 130
imp 1402 25680
imp 25676 25681
all 25682
all 25683
all 25684
all 25685
all 25686
all 25687
all 25688
all 25689
all 25690
all 25691
spec 1424 25251 10019
spec 25692 25255 25693
spec 25668 25262 25694
spec 25643 25268 25695
spec 25610 580 25696
spec 25572 586 25697
spec 25529 594 25698
spec 25486 600 25699
spec 25439 459 25700
spec 25396 461 25701
spec 25355 464 25702
spec 25319 466 25703
+ 575 1437
+ 17700 25705
+ 25223 25706
+ 1456 583
+ 17700 25708
+ 25227 25709
= 25707 25710
+ 658 574
+ 18368 25712
+ 25713 25705
+ 25233 25714
+ 551 1446
+ 18368 25716
+ 25717 25708
+ 25238 25718
= 25715 25719
imp 25720 130
imp 25711 25721
imp 25722 130
+ 17492 1457
+ 25194 25724
+ 17492 1448
+ 25197 25726
= 25725 25727
+ 576 651
+ 25729 1457
+ 25203 25730
+ 576 659
+ 25732 1448
+ 25207 25733
= 25731 25734
imp 25735 130
imp 25728 25736
imp 25737 130
all 25738
+ 647 539
+ 650 1446
+ 25740 25741
+ 25164 25742
+ 548 672
+ 658 1455
+ 25744 25745
+ 25167 25746
= 25743 25747
+ 664 574
+ 25749 18401
+ 25750 25741
+ 25172 25751
+ 551 1426
+ 25753 18404
+ 25754 25745
+ 25177 25755
= 25752 25756
imp 25757 130
imp 25748 25758
imp 25759 130
all 25760
all 25761
+ 938 660
+ 946 652
= 25763 25764
+ 956 679
+ 965 670
= 25766 25767
imp 25768 130
imp 25765 25769
imp 25770 130
all 25771
all 25772
all 25773
+ 403 950
+ 24929 25775
+ 676 1430
+ 17748 25777
+ 25776 25778
+ 958 389
+ 24933 25780
+ 667 1438
+ 17744 25782
+ 25781 25783
= 25779 25784
+ 940 438
+ 4588 25786
+ 25787 25775
+ 647 1444
+ 25789 17737
+ 25790 25777
+ 25788 25791
+ 420 933
+ 4599 25793
+ 25794 25780
+ 655 1453
+ 25796 17740
+ 25797 25782
+ 25795 25798
= 25792 25799
imp 25800 130
imp 25785 25801
imp 25802 130
all 25803
all 25804
all 25805
all 25806
+ 2825 405
+ 277 1431
+ 25808 25809
+ 2834 390
+ 267 1439
+ 25811 25812
= 25810 25813
+ 2816 439
+ 25815 405
+ 1445 251
+ 25817 1431
+ 25816 25818
+ 2808 422
+ 25820 390
+ 1454 260
+ 25822 1439
+ 25821 25823
= 25819 25824
imp 25825 130
imp 25814 25826
imp 25827 130
all 25828
all 25829
all 25830
all 25831
all 25832
+ 2811 401
+ 25834 405
+ 247 1427
+ 25836 1431
+ 25835 25837
+ 385 2804
+ 25839 390
+ 256 1435
+ 25841 1439
+ 25840 25842
= 25838 25843
+ 2829 435
+ 25845 439
+ 25846 405
+ 269 1447
+ 1445 25848
+ 25849 1431
+ 25847 25850
+ 417 2821
+ 25852 422
+ 25853 390
+ 279 1456
+ 1454 25855
+ 25856 1439
+ 25854 25857
= 25851 25858
imp 25859 130
imp 25844 25860
imp 25861 130
all 25862
all 25863
all 25864
all 25865
all 25866
all 25867
spec 1471 262 10019
spec 25868 253 25869
spec 25833 283 25870
spec 25807 273 25871
spec 25774 0 25872
spec 25762 0 25873
spec 25739 0 25874
spec 25723 75 25875
mp 25283 25704 25876
mp 3342 25877 10019
mp 25273 25274 25878
intro 25879
mp 25246 25247 25880
intro 25881
mp 25218 25219 25882
intro 25883
mp 25191 25192 25884
intro 25885
mp 24928 25162 25886
mp 13487 25887 10019
mp 1547 24907 25888
mp 1557 24836 25889
+ 736 0
+ 755 0
= 25891 25892
+ 772 0
+ 789 0
= 25894 25895
imp 25896 130
imp 25893 25897
imp 25898 130
+ 3357 755
+ 3349 736
= 25900 25901
+ 3376 789
+ 3367 772
= 25903 25904
imp 25905 130
imp 25902 25906
imp 25907 130
+ 3364 3360
+ 18463 25909
+ 25910 18462
+ 3352 3346
+ 18452 25912
+ 25913 18451
= 25911 25914
+ 3860 3369
+ 25916 18491
+ 25917 25909
+ 25918 18489
+ 3344 3877
+ 25920 18478
+ 25921 25912
+ 25922 18475
= 25919 25923
imp 25924 130
imp 25915 25925
imp 25926 130
+ 18451 0
+ 18462 0
= 25928 25929
+ 18475 1
+ 18489 0
= 25931 25932
imp 25933 130
imp 25930 25934
imp 25935 130
+ 25910 0
+ 25913 0
= 25937 25938
+ 25918 1
+ 25922 0
= 25940 25941
imp 25942 130
imp 25939 25943
imp 25944 130
imp 25936 25945
imp 25927 25946
+ 18130 3345
+ 25948 18127
+ 18118 3353
+ 25950 18115
= 25949 25951
+ 4283 18158
+ 25953 3345
+ 25954 18155
+ 4279 18144
+ 25956 3353
+ 25957 18141
= 25955 25958
imp 25959 130
imp 25952 25960
imp 25961 130
+ 18115 0
+ 18127 0
= 25963 25964
+ 18141 1
+ 18155 5
= 25966 25967
imp 25968 130
imp 25965 25969
imp 25970 130
+ 25948 0
+ 25950 0
= 25972 25973
+ 25954 1
+ 25957 5
= 25975 25976
imp 25977 130
imp 25974 25978
imp 25979 130
imp 25971 25980
imp 25962 25981
all 25982
+ 17802 18128
+ 25984 18452
+ 25985 17801
* 461 283
+ 17791 25987
+ 25988 18463
+ 25989 17790
= 25986 25990
* 461 273
+ 25992 4282
+ 17828 18156
+ 25993 25994
+ 25995 18452
+ 25996 17827
+ 18117 4709
+ 17815 18116
+ 25998 25999
+ 26000 18463
+ 26001 17814
= 25997 26002
imp 26003 130
imp 25991 26004
imp 26005 130
+ 17790 17
+ 17801 0
= 26007 26008
+ 17814 1
+ 17827 5
= 26010 26011
imp 26012 130
imp 26009 26013
imp 26014 130
+ 25985 17
+ 25989 0
= 26016 26017
+ 25996 1
+ 26001 5
= 26019 26020
imp 26021 130
imp 26018 26022
imp 26023 130
imp 26015 26024
imp 26006 26025
all 26026
all 26027
* 459 262
+ 26029 17802
+ 26030 18118
+ 26031 17535
* 461 262
* 459 253
+ 26033 26034
+ 26035 18130
+ 26036 17527
= 26032 26037
* 459 283
+ 26039 25992
* 464 262
+ 26041 17828
+ 26040 26042
+ 26043 18118
+ 26044 17554
* 459 273
+ 25987 26046
* 466 262
+ 26048 17791
+ 26047 26049
+ 26050 18130
+ 26051 17545
= 26045 26052
imp 26053 130
imp 26038 26054
imp 26055 130
+ 17527 17
+ 17535 69
= 26057 26058
+ 17545 1
+ 17554 5
= 26060 26061
imp 26062 130
imp 26059 26063
imp 26064 130
+ 26031 17
+ 26036 69
= 26066 26067
+ 26044 1
+ 26051 5
= 26069 26070
imp 26071 130
imp 26068 26072
imp 26073 130
imp 26065 26074
imp 26056 26075
all 26076
all 26077
all 26078
* 487 540
+ 26080 26029
+ 26081 25988
+ 26082 17208
* 459 540
* 487 262
+ 26084 26085
+ 26086 25984
+ 26087 17200
= 26083 26088
* 487 253
+ 26090 26039
* 461 540
+ 26092 26041
+ 26091 26093
+ 26094 25988
+ 26095 273
* 487 283
+ 26034 26097
* 464 540
+ 26099 26033
+ 26098 26100
+ 26101 25984
+ 26102 17218
= 26096 26103
imp 26104 130
imp 26089 26105
imp 26106 130
+ 17200 17
+ 17208 69
= 26108 26109
+ 17218 1
= 26111 1378
imp 26112 130
imp 26110 26113
imp 26114 130
+ 26082 17
+ 26087 69
= 26116 26117
+ 26095 1
+ 26102 5
= 26119 26120
imp 26121 130
imp 26118 26122
imp 26123 130
imp 26115 26124
imp 26107 26125
all 26126
all 26127
all 26128
all 26129
* 497 538
+ 26131 26080
+ 26132 26035
+ 26133 16828
* 487 538
* 497 540
+ 26135 26136
+ 26137 26030
+ 26138 16820
= 26134 26139
* 497 262
+ 26141 26090
* 459 538
+ 26143 26092
+ 26142 26144
+ 26145 26035
+ 26146 273
* 497 253
+ 26085 26148
* 461 538
+ 26150 26084
+ 26149 26151
+ 26152 26030
+ 26153 283
= 26147 26154
imp 26155 130
imp 26140 26156
imp 26157 130
+ 16820 17
+ 16828 69
= 26159 26160
imp 26161 1400
imp 26162 130
+ 26133 17
+ 26138 69
= 26164 26165
+ 26146 1
+ 26153 5
= 26167 26168
imp 26169 130
imp 26166 26170
imp 26171 130
imp 26163 26172
imp 26158 26173
all 26174
all 26175
all 26176
all 26177
all 26178
* 458 535
+ 26180 26131
+ 26181 26086
+ 26182 253
* 497 535
* 458 538
+ 26184 26185
+ 26186 26081
+ 26187 16432
= 26183 26188
* 458 540
+ 26190 26141
* 487 535
+ 26192 26143
+ 26191 26193
+ 26194 26086
+ 26195 273
* 458 262
+ 26136 26197
* 459 535
+ 26199 26135
+ 26198 26200
+ 26201 26081
+ 26202 283
= 26196 26203
imp 26204 130
imp 26189 26205
imp 26206 130
+ 16432 17
= 26208 1398
imp 26209 1400
imp 26210 130
+ 26182 17
+ 26187 69
= 26212 26213
+ 26195 1
+ 26202 5
= 26215 26216
imp 26217 130
imp 26214 26218
imp 26219 130
imp 26211 26220
imp 26207 26221
all 26222
all 26223
all 26224
all 26225
all 26226
all 26227
* 477 533
+ 26229 26180
+ 26230 26137
+ 26231 253
* 458 533
* 477 535
+ 26233 26234
+ 26235 26132
+ 26236 262
= 26232 26237
* 477 538
+ 26239 26190
* 497 533
+ 26241 26192
+ 26240 26242
+ 26243 26137
+ 26244 273
* 477 540
+ 26185 26246
* 487 533
+ 26248 26184
+ 26247 26249
+ 26250 26132
+ 26251 283
= 26245 26252
imp 26253 130
imp 26238 26254
imp 26255 130
+ 26231 17
+ 26236 69
= 26257 26258
+ 26244 1
+ 26251 5
= 26260 26261
imp 26262 130
imp 26259 26263
imp 26264 130
imp 1402 26265
imp 26256 26266
all 26267
all 26268
all 26269
all 26270
all 26271
all 26272
all 26273
* 1735 187
+ 26275 26229
+ 26276 26186
+ 26277 253
* 477 187
* 1735 533
+ 26279 26280
+ 26281 26181
+ 26282 262
= 26278 26283
* 1735 535
+ 26285 26239
* 458 187
+ 26287 26241
+ 26286 26288
+ 26289 26186
+ 26290 273
= 26291 1392
imp 26292 130
imp 26284 26293
imp 26294 130
+ 26277 17
+ 26282 69
= 26296 26297
+ 26290 1
= 26299 1407
imp 26300 130
imp 26298 26301
imp 26302 130
imp 1402 26303
imp 26295 26304
all 26305
all 26306
all 26307
all 26308
all 26309
all 26310
all 26311
all 26312
* 3285 189
+ 26314 26275
+ 26315 26235
+ 26316 253
* 1735 189
* 3285 187
+ 26318 26319
+ 26320 26230
+ 26321 262
= 26317 26322
imp 26323 1394
imp 26324 130
+ 26316 17
+ 26321 69
= 26326 26327
imp 26328 1409
imp 26329 130
imp 1402 26330
imp 26325 26331
all 26332
all 26333
all 26334
all 26335
all 26336
all 26337
all 26338
all 26339
all 26340
* 3261 182
+ 26342 26314
+ 26343 26281
+ 26344 253
= 26345 1389
imp 26346 1394
imp 26347 130
+ 26344 17
= 26349 1404
imp 26350 1409
imp 26351 130
imp 1402 26352
imp 26348 26353
all 26354
all 26355
all 26356
all 26357
all 26358
all 26359
all 26360
all 26361
all 26362
all 26363
spec 1424 3357 10019
spec 26364 3349 26365
spec 26341 3376 26366
spec 26313 3367 26367
spec 26274 736 26368
spec 26228 755 26369
spec 26179 772 26370
spec 26130 789 26371
spec 26079 0 26372
spec 26028 0 26373
spec 25983 0 26374
spec 25947 0 26375
+ 18451 25913
+ 18462 25910
= 26377 26378
+ 18489 25918
= 25931 26380
imp 26381 130
imp 26379 26382
imp 26383 130
+ 1 18475
= 25919 26385
imp 26386 130
imp 25915 26387
imp 26388 130
imp 26384 26389
+ 18115 25950
+ 18127 25948
= 26391 26392
imp 26393 25969
imp 26394 130
+ 5 18155
+ 1 18141
= 26396 26397
imp 26398 130
imp 25952 26399
imp 26400 130
imp 26395 26401
all 26402
+ 17801 25985
= 26007 26404
imp 26405 26013
imp 26406 130
+ 17 17790
= 25986 26408
+ 5 17827
+ 1 17814
= 26410 26411
imp 26412 130
imp 26409 26413
imp 26414 130
imp 26407 26415
all 26416
all 26417
+ 69 17535
+ 17 17527
= 26419 26420
+ 5 17554
+ 1 17545
= 26422 26423
imp 26424 130
imp 26421 26425
imp 26426 130
imp 26065 26427
all 26428
all 26429
all 26430
+ 69 17208
+ 17 17200
= 26432 26433
+ 1 17218
= 2635 26435
imp 26436 130
imp 26434 26437
imp 26438 130
imp 26115 26439
all 26440
all 26441
all 26442
all 26443
+ 69 16828
+ 17 16820
= 26445 26446
imp 26447 2638
imp 26448 130
imp 26163 26449
all 26450
all 26451
all 26452
all 26453
all 26454
+ 17 16432
= 2632 26456
imp 26457 2638
imp 26458 130
imp 26211 26459
all 26460
all 26461
all 26462
all 26463
all 26464
all 26465
spec 2648 736 10019
spec 26466 755 26467
spec 26455 772 26468
spec 26444 789 26469
spec 26431 3357 26470
spec 26418 3349 26471
spec 26403 3376 26472
spec 26390 3367 26473
mp 3381 26474 10019
mp 25908 26376 26475
* 0 706
* 0 714
+ 26477 26478
* 0 724
* 0 733
+ 26480 26481
+ 26479 26482
+ 26483 0
= 26484 26484
+ 26482 26479
+ 26486 26482
+ 26487 0
= 26488 26488
imp 26489 130
imp 26485 26490
imp 26491 130
+ 736 26483
+ 755 26483
= 26493 26494
+ 772 26487
+ 789 26487
= 26496 26497
imp 26498 130
imp 26495 26499
imp 26500 130
* 0 18436
* 0 18439
+ 26502 26503
* 0 18444
* 0 18448
+ 26505 26506
+ 26504 26507
+ 18451 26508
+ 18462 26508
= 26509 26510
+ 26507 26504
+ 26512 26507
+ 18475 26513
+ 18489 26513
= 26514 26515
imp 26516 130
imp 26511 26517
imp 26518 130
+ 26508 0
= 26520 26520
+ 26513 1
+ 26513 0
= 26522 26523
imp 26524 130
imp 26521 26525
imp 26526 130
imp 26527 25936
imp 26519 26528
* 0 18099
* 0 18101
+ 26530 26531
* 0 18107
* 0 18112
+ 26533 26534
+ 26532 26535
+ 18115 26536
+ 18127 26536
= 26537 26538
+ 26535 26532
+ 26540 26535
+ 18141 26541
+ 18155 26541
= 26542 26543
imp 26544 130
imp 26539 26545
imp 26546 130
+ 26536 0
= 26548 26548
+ 26541 1
+ 26541 5
= 26550 26551
imp 26552 130
imp 26549 26553
imp 26554 130
imp 26555 25971
imp 26547 26556
all 26557
* 0 17773
* 0 17776
+ 26559 26560
* 0 17782
* 0 17787
+ 26562 26563
+ 26561 26564
+ 17790 26565
+ 17801 26565
= 26566 26567
+ 26564 26561
+ 26569 26564
+ 17814 26570
+ 17827 26570
= 26571 26572
imp 26573 130
imp 26568 26574
imp 26575 130
+ 26565 17
+ 26565 0
= 26577 26578
+ 26570 1
+ 26570 5
= 26580 26581
imp 26582 130
imp 26579 26583
imp 26584 130
imp 26585 26015
imp 26576 26586
all 26587
all 26588
* 0 17507
* 0 17511
+ 26590 26591
* 0 17518
* 0 17524
+ 26593 26594
+ 26592 26595
+ 17527 26596
+ 17535 26596
= 26597 26598
+ 26595 26592
+ 26600 26595
+ 17545 26601
+ 17554 26601
= 26602 26603
imp 26604 130
imp 26599 26605
imp 26606 130
+ 26596 17
+ 26596 69
= 26608 26609
+ 26601 1
+ 26601 5
= 26611 26612
imp 26613 130
imp 26610 26614
imp 26615 130
imp 26616 26065
imp 26607 26617
all 26618
all 26619
all 26620
* 0 1997
* 0 1982
+ 26622 26623
* 0 2032
* 0 2015
+ 26625 26626
+ 26624 26627
+ 17200 26628
+ 17208 26628
= 26629 26630
+ 17218 273
+ 26627 26624
+ 26633 26627
+ 17227 26634
= 26632 26635
imp 26636 130
imp 26631 26637
imp 26638 130
+ 26628 17
+ 26628 69
= 26640 26641
+ 26634 1
= 26643 1378
imp 26644 130
imp 26642 26645
imp 26646 130
+ 17227 5
= 26111 26648
imp 26649 130
imp 26110 26650
imp 26651 130
imp 26647 26652
imp 26639 26653
all 26654
all 26655
all 26656
all 26657
* 0 16804
* 0 16807
+ 26659 26660
* 0 16812
* 0 16817
+ 26662 26663
+ 26661 26664
+ 16820 26665
+ 16828 26665
= 26666 26667
+ 16838 273
+ 16847 283
= 26669 26670
imp 26671 130
imp 26668 26672
imp 26673 130
+ 26665 17
+ 26665 69
= 26675 26676
imp 26677 1400
imp 26678 130
+ 16838 1
+ 16847 5
= 26680 26681
imp 26682 130
imp 26161 26683
imp 26684 130
imp 26679 26685
imp 26674 26686
all 26687
all 26688
all 26689
all 26690
all 26691
+ 16432 253
* 0 16415
* 0 16418
+ 26694 26695
* 0 16424
* 0 16429
+ 26697 26698
+ 26696 26699
+ 16440 26700
= 26693 26701
+ 16450 273
+ 16459 283
= 26703 26704
imp 26705 130
imp 26702 26706
imp 26707 130
+ 26700 17
= 26709 1398
imp 26710 1400
imp 26711 130
+ 16440 69
= 26208 26713
+ 16450 1
+ 16459 5
= 26715 26716
imp 26717 130
imp 26714 26718
imp 26719 130
imp 26712 26720
imp 26708 26721
all 26722
all 26723
all 26724
all 26725
all 26726
all 26727
+ 16103 253
+ 16111 262
= 26729 26730
+ 16121 273
+ 16130 283
= 26732 26733
imp 26734 130
imp 26731 26735
imp 26736 130
+ 16103 17
+ 16111 69
= 26738 26739
+ 16121 1
+ 16130 5
= 26741 26742
imp 26743 130
imp 26740 26744
imp 26745 130
imp 1402 26746
imp 26737 26747
all 26748
all 26749
all 26750
all 26751
all 26752
all 26753
all 26754
+ 15738 16417
* 595 26756
+ 15743 16414
* 739 26758
+ 26757 26759
+ 15750 16090
+ 26761 4470
+ 26762 16417
* 742 26763
* 744 85
+ 15755 26765
+ 26766 4476
+ 26767 16414
* 737 26768
+ 26764 26769
+ 26760 26770
+ 26771 253
* 739 26756
* 595 26758
+ 26773 26774
* 737 26763
* 742 26768
+ 26776 26777
+ 26775 26778
+ 26779 262
= 26772 26780
* 595 26763
* 739 26768
+ 26782 26783
* 737 26756
* 742 26758
+ 26785 26786
+ 26784 26787
+ 26788 26770
+ 26789 273
= 26790 1392
imp 26791 130
imp 26781 26792
imp 26793 130
+ 26771 17
+ 26779 69
= 26795 26796
+ 26789 1
= 26798 1407
imp 26799 130
imp 26797 26800
imp 26801 130
imp 1402 26802
imp 26794 26803
all 26804
all 26805
all 26806
all 26807
all 26808
all 26809
all 26810
all 26811
+ 15397 16084
* 601 26813
+ 15403 16079
* 595 26815
+ 26814 26816
* 742 80
+ 26818 15750
+ 26819 2949
+ 26820 16084
* 737 26821
* 742 82
+ 15742 26823
+ 26824 2958
+ 26825 16079
* 739 26826
+ 26822 26827
+ 26817 26828
+ 26829 253
* 595 26813
* 601 26815
+ 26831 26832
* 739 26821
* 737 26826
+ 26834 26835
+ 26833 26836
+ 26837 262
= 26830 26838
imp 26839 1394
imp 26840 130
+ 26829 17
+ 26837 69
= 26842 26843
imp 26844 1409
imp 26845 130
imp 1402 26846
imp 26841 26847
all 26848
all 26849
all 26850
all 26851
all 26852
all 26853
all 26854
all 26855
all 26856
+ 1952 15743
* 581 26858
+ 1944 15738
* 601 26860
+ 26859 26861
* 737 110
+ 26863 26818
+ 26864 5274
+ 26865 15743
* 739 26866
* 737 80
+ 15402 26868
+ 26869 5281
+ 26870 15738
* 595 26871
+ 26867 26872
+ 26862 26873
+ 26874 253
= 26875 1389
imp 26876 1394
imp 26877 130
+ 26874 17
= 26879 1404
imp 26880 1409
imp 26881 130
imp 1402 26882
imp 26878 26883
all 26884
all 26885
all 26886
all 26887
all 26888
all 26889
all 26890
all 26891
all 26892
all 26893
spec 1424 736 10019
spec 26894 755 26895
spec 26857 772 26896
spec 26812 789 26897
spec 26755 26483 26898
spec 26728 26483 26899
spec 26692 26487 26900
spec 26658 26487 26901
spec 26621 0 26902
spec 26589 0 26903
spec 26558 0 26904
spec 26529 0 26905
+ 706 714
+ 714 706
= 26907 26908
+ 724 733
+ 733 724
= 26910 26911
imp 26912 130
imp 26909 26913
imp 26914 130
+ 18436 18439
+ 18439 18436
= 26916 26917
+ 18444 1
+ 18448 18444
= 26919 26920
imp 26921 130
imp 26918 26922
imp 26923 130
+ 26505 42
+ 26504 26925
+ 18451 26926
+ 18462 26926
= 26927 26928
+ 26925 26504
+ 26930 26925
+ 18475 26931
+ 18489 26931
= 26932 26933
imp 26934 130
imp 26929 26935
imp 26936 130
imp 26924 26937
imp 17384 26938
+ 18099 18101
+ 18101 18099
= 26940 26941
+ 18107 1
+ 18112 5
= 26943 26944
imp 26945 130
imp 26942 26946
imp 26947 130
+ 26532 105
+ 18115 26949
+ 18127 26949
= 26950 26951
+ 105 26532
+ 26953 105
+ 18141 26954
+ 18155 26954
= 26955 26956
imp 26957 130
imp 26952 26958
imp 26959 130
imp 26948 26960
imp 17000 26961
all 26962
+ 17773 17
+ 17776 17773
= 26964 26965
+ 17782 1
+ 17787 5
= 26967 26968
imp 26969 130
imp 26966 26970
imp 26971 130
+ 26559 71
+ 26973 105
+ 17790 26974
+ 17801 26974
= 26975 26976
+ 105 26973
+ 26978 105
+ 17814 26979
+ 17827 26979
= 26980 26981
imp 26982 130
imp 26977 26983
imp 26984 130
imp 26972 26985
imp 16616 26986
all 26987
all 26988
+ 17507 17
+ 17511 69
= 26990 26991
+ 17518 1
+ 17524 5
= 26993 26994
imp 26995 130
imp 26992 26996
imp 26997 130
+ 72 105
+ 17527 26999
+ 17535 26999
= 27000 27001
+ 105 72
+ 27003 105
+ 17545 27004
+ 17554 27004
= 27005 27006
imp 27007 130
imp 27002 27008
imp 27009 130
imp 26998 27010
imp 16218 27011
all 27012
all 27013
all 27014
+ 1997 17
+ 1982 69
= 27016 27017
+ 2032 1
= 27019 1378
imp 27020 130
imp 27018 27021
imp 27022 130
* 79 273
+ 17197 27024
+ 17196 27025
+ 27026 26999
* 122 273
+ 17205 27028
+ 17204 27029
+ 27030 26999
= 27027 27031
* 97 273
+ 17211 27033
+ 27034 17216
+ 27035 27025
+ 27036 27004
* 744 273
+ 17220 27038
+ 27039 17225
+ 27040 27029
+ 27041 27004
= 27037 27042
imp 27043 130
imp 27032 27044
imp 27045 130
imp 27023 27046
imp 1771 27047
all 27048
all 27049
all 27050
all 27051
+ 16804 17
+ 16807 69
= 27053 27054
imp 27055 1400
imp 27056 130
* 79 283
+ 27058 27033
+ 16809 27059
+ 27060 26999
* 97 283
+ 27062 27024
+ 16824 27063
+ 27064 26999
= 27061 27065
* 742 283
+ 27067 27038
+ 27068 16836
+ 27069 27059
+ 27070 27004
* 744 283
* 742 273
+ 27072 27073
+ 27074 16845
+ 27075 27063
+ 27076 27004
= 27071 27077
imp 27078 130
imp 27066 27079
imp 27080 130
imp 27057 27081
imp 15610 27082
all 27083
all 27084
all 27085
all 27086
all 27087
+ 16415 17
= 27089 1398
imp 27090 1400
imp 27091 130
* 742 253
+ 16416 27093
+ 27062 27038
+ 27094 27095
+ 27096 26999
* 737 253
+ 16434 27098
+ 27072 27033
+ 27099 27100
+ 27101 26999
= 27097 27102
* 737 283
+ 27104 27073
* 97 253
+ 16446 27106
+ 27105 27107
+ 27108 27095
+ 27109 27004
* 737 273
+ 27067 27111
* 744 253
+ 16455 27113
+ 27112 27114
+ 27115 27100
+ 27116 27004
= 27110 27117
imp 27118 130
imp 27103 27119
imp 27120 130
imp 27092 27121
imp 15269 27122
all 27123
all 27124
all 27125
all 27126
all 27127
all 27128
* 739 262
+ 27130 27098
+ 27131 27074
+ 27132 26999
* 737 262
* 739 253
+ 27134 27135
+ 27136 27068
+ 27137 26999
= 27133 27138
* 739 283
+ 27140 27111
* 742 262
+ 27142 27113
+ 27141 27143
+ 27144 27074
+ 27145 27004
* 739 273
+ 27104 27147
* 744 262
+ 27149 27093
+ 27148 27150
+ 27151 27068
+ 27152 27004
= 27146 27153
imp 27154 130
imp 27139 27155
imp 27156 130
imp 1402 27157
imp 14905 27158
all 27159
all 27160
all 27161
all 27162
all 27163
all 27164
all 27165
+ 737 540
= 27167 1757
imp 27168 130
imp 1755 27169
imp 27170 130
* 595 262
+ 27172 27135
+ 27173 27112
+ 93 944
+ 72 27175
+ 27174 27176
* 595 253
+ 27130 27178
+ 27179 27105
+ 935 42
+ 72 27181
+ 27180 27182
= 27177 27183
* 595 283
+ 27185 27147
+ 27134 27093
+ 27186 27187
+ 27188 27112
+ 961 71
+ 105 27190
+ 27191 27175
+ 27189 27192
* 595 273
+ 27140 27194
+ 27142 27098
+ 27195 27196
+ 27197 27105
+ 70 953
+ 105 27199
+ 27200 27181
+ 27198 27201
= 27193 27202
imp 27203 130
imp 27184 27204
imp 27205 130
imp 1402 27206
imp 27171 27207
all 27208
all 27209
all 27210
all 27211
all 27212
all 27213
all 27214
all 27215
+ 739 540
+ 737 538
= 27217 27218
imp 27219 130
imp 14191 27220
imp 27221 130
* 601 262
+ 27223 27178
+ 27224 27148
+ 72 945
+ 27225 27226
* 601 253
+ 27172 27228
+ 27229 27141
+ 72 937
+ 27230 27231
= 27227 27232
* 601 283
+ 27234 27194
+ 27235 27131
+ 27236 27148
+ 105 963
+ 27238 945
+ 27237 27239
+ 27185 18477
+ 27241 27136
+ 27242 27141
+ 105 954
+ 27244 937
+ 27243 27245
= 27240 27246
imp 27247 130
imp 27233 27248
imp 27249 130
imp 1402 27250
imp 27222 27251
all 27252
all 27253
all 27254
all 27255
all 27256
all 27257
all 27258
all 27259
all 27260
+ 581 535
= 27262 14190
+ 595 540
+ 739 538
= 27264 27265
imp 27266 130
imp 27263 27267
imp 27268 130
* 581 262
+ 27270 27228
+ 27271 27195
+ 940 71
+ 27273 945
+ 27272 27274
* 581 253
+ 27223 27276
+ 27277 27186
+ 70 933
+ 27279 937
+ 27278 27280
= 27275 27281
+ 18142 18477
+ 27283 27173
+ 27284 27195
+ 958 42
+ 27286 963
+ 27287 945
+ 27285 27288
+ 27234 18157
+ 27290 27179
+ 27291 27186
+ 93 950
+ 27293 954
+ 27294 937
+ 27292 27295
= 27289 27296
imp 27297 130
imp 27282 27298
imp 27299 130
imp 1402 27300
imp 27269 27301
all 27302
all 27303
all 27304
all 27305
all 27306
all 27307
all 27308
all 27309
all 27310
all 27311
+ 587 535
+ 581 533
= 27313 27314
+ 601 540
+ 595 538
= 27316 27317
imp 27318 130
imp 27315 27319
imp 27320 130
* 587 262
+ 27322 27276
+ 27323 27241
+ 27324 946
+ 27270 17815
+ 27326 27235
+ 27327 938
= 27325 27328
+ 18158 27224
+ 27330 27241
+ 27331 965
+ 18144 27229
+ 27333 27235
+ 27334 956
= 27332 27335
imp 27336 130
imp 27329 27337
imp 27338 130
imp 1402 27339
imp 27321 27340
all 27341
all 27342
all 27343
all 27344
all 27345
all 27346
all 27347
all 27348
all 27349
all 27350
all 27351
+ 466 535
+ 587 533
= 27353 27354
+ 581 540
= 27356 2704
imp 27357 130
imp 27355 27358
imp 27359 130
+ 26048 17815
+ 2712 18157
+ 27361 27362
+ 27363 946
+ 27322 17828
+ 18142 2721
+ 27365 27366
+ 27367 938
= 27364 27368
+ 18116 18143
+ 27270 2730
+ 27370 27371
+ 27372 27362
+ 27373 965
+ 18156 18129
+ 2738 27276
+ 27375 27376
+ 27377 27366
+ 27378 956
= 27374 27379
imp 27380 130
imp 27369 27381
imp 27382 130
imp 1402 27383
imp 27360 27384
all 27385
all 27386
all 27387
all 27388
all 27389
all 27390
all 27391
all 27392
all 27393
all 27394
all 27395
all 27396
+ 464 535
+ 466 533
= 27398 27399
imp 27400 2706
imp 27401 130
+ 26042 2714
+ 27403 946
+ 26049 2722
+ 27405 938
= 27404 27406
+ 18130 2731
+ 27408 2714
+ 27409 965
+ 18118 2740
+ 27411 2722
+ 27412 956
= 27410 27413
imp 27414 130
imp 27407 27415
imp 27416 130
imp 1402 27417
imp 27402 27418
all 27419
all 27420
all 27421
all 27422
all 27423
all 27424
all 27425
all 27426
all 27427
all 27428
all 27429
all 27430
all 27431
+ 461 535
= 27433 2701
imp 27434 2706
imp 27435 130
+ 26033 2710
+ 27437 2714
+ 27438 946
+ 2717 17802
+ 27440 2722
+ 27441 938
= 27439 27442
+ 25987 2727
+ 27444 2731
+ 27445 2714
+ 27446 965
+ 2735 25992
+ 27448 2740
+ 27449 2722
+ 27450 956
= 27447 27451
imp 27452 130
imp 27443 27453
imp 27454 130
imp 1402 27455
imp 27436 27456
all 27457
all 27458
all 27459
all 27460
all 27461
all 27462
all 27463
all 27464
all 27465
all 27466
all 27467
all 27468
all 27469
all 27470
spec 2764 80 10019
spec 27471 82 27472
spec 27432 85 27473
spec 27397 87 27474
spec 27352 0 27475
spec 27312 0 27476
spec 27261 0 27477
spec 27216 0 27478
spec 27166 706 27479
spec 27129 714 27480
spec 27088 724 27481
spec 27052 733 27482
spec 27015 706 27483
spec 26989 714 27484
spec 26963 724 27485
spec 26939 733 27486
mp 10124 27487 10019
+ 1 18444
= 26919 27489
imp 27490 130
imp 26918 27491
imp 27492 130
imp 26942 2769
imp 27494 130
all 27495
+ 17 17773
= 26964 27497
imp 27498 2769
imp 27499 130
all 27500
all 27501
spec 2774 706 10019
spec 27502 714 27503
spec 27496 724 27504
spec 27493 733 27505
mp 26915 27488 27506
mp 26501 26906 27507
* 706 0
* 714 0
+ 27509 27510
* 733 0
* 724 0
+ 27512 27513
+ 27511 27514
+ 27515 0
+ 27510 27509
+ 27513 27512
+ 27517 27518
+ 27519 0
= 27516 27520
+ 27511 27518
+ 27522 27514
+ 27523 0
+ 27517 27514
+ 27525 27518
+ 27526 0
= 27524 27527
imp 27528 130
imp 27521 27529
imp 27530 130
+ 26483 27519
+ 26483 27515
= 27532 27533
+ 26487 27526
+ 26487 27523
= 27535 27536
imp 27537 130
imp 27534 27538
imp 27539 130
* 18439 0
* 18436 0
+ 27541 27542
* 18444 0
* 18448 0
+ 27544 27545
+ 27543 27546
+ 26508 27547
+ 27542 27541
+ 27545 27544
+ 27549 27550
+ 26508 27551
= 27548 27552
+ 27543 27550
+ 27554 27546
+ 26513 27555
+ 27549 27546
+ 27557 27550
+ 26513 27558
= 27556 27559
imp 27560 130
imp 27553 27561
imp 27562 130
+ 27551 0
+ 27547 0
= 27564 27565
+ 27558 1
+ 27555 0
= 27567 27568
imp 27569 130
imp 27566 27570
imp 27571 130
imp 27572 26527
imp 27563 27573
* 18101 0
* 18099 0
+ 27575 27576
* 18107 0
* 18112 0
+ 27578 27579
+ 27577 27580
+ 26536 27581
+ 27576 27575
+ 27579 27578
+ 27583 27584
+ 26536 27585
= 27582 27586
+ 27577 27584
+ 27588 27580
+ 26541 27589
+ 27583 27580
+ 27591 27584
+ 26541 27592
= 27590 27593
imp 27594 130
imp 27587 27595
imp 27596 130
+ 27585 0
+ 27581 0
= 27598 27599
+ 27592 1
+ 27589 5
= 27601 27602
imp 27603 130
imp 27600 27604
imp 27605 130
imp 27606 26555
imp 27597 27607
all 27608
* 17776 0
* 17773 0
+ 27610 27611
* 17782 0
* 17787 0
+ 27613 27614
+ 27612 27615
+ 26565 27616
+ 27611 27610
+ 27614 27613
+ 27618 27619
+ 26565 27620
= 27617 27621
+ 27612 27619
+ 27623 27615
+ 26570 27624
+ 27618 27615
+ 27626 27619
+ 26570 27627
= 27625 27628
imp 27629 130
imp 27622 27630
imp 27631 130
+ 27620 17
+ 27616 0
= 27633 27634
+ 27627 1
+ 27624 5
= 27636 27637
imp 27638 130
imp 27635 27639
imp 27640 130
imp 27641 26585
imp 27632 27642
all 27643
all 27644
* 17511 0
* 17507 0
+ 27646 27647
* 17518 0
* 17524 0
+ 27649 27650
+ 27648 27651
+ 26596 27652
+ 27647 27646
+ 27650 27649
+ 27654 27655
+ 26596 27656
= 27653 27657
+ 27648 27655
+ 27659 27651
+ 26601 27660
+ 27654 27651
+ 27662 27655
+ 26601 27663
= 27661 27664
imp 27665 130
imp 27658 27666
imp 27667 130
+ 27656 17
+ 27652 69
= 27669 27670
+ 27663 1
+ 27660 5
= 27672 27673
imp 27674 130
imp 27671 27675
imp 27676 130
imp 27677 26616
imp 27668 27678
all 27679
all 27680
all 27681
* 1982 0
* 1997 0
+ 27683 27684
* 2032 0
* 2015 0
+ 27686 27687
+ 27685 27688
+ 26628 27689
+ 27684 27683
+ 27687 27686
+ 27691 27692
+ 26628 27693
= 27690 27694
+ 26634 273
+ 27691 27688
+ 27697 27692
+ 26634 27698
= 27696 27699
imp 27700 130
imp 27695 27701
imp 27702 130
+ 27693 17
+ 27689 69
= 27704 27705
+ 27698 1
= 27707 1378
imp 27708 130
imp 27706 27709
imp 27710 130
+ 26634 5
= 26643 27712
imp 27713 130
imp 26642 27714
imp 27715 130
imp 27711 27716
imp 27703 27717
all 27718
all 27719
all 27720
all 27721
* 16807 0
* 16804 0
+ 27723 27724
* 16812 0
* 16817 0
+ 27726 27727
+ 27725 27728
+ 26665 27729
+ 27724 27723
+ 27727 27726
+ 27731 27732
+ 26665 27733
= 27730 27734
+ 26664 26661
+ 27736 26664
+ 27737 273
+ 27737 283
= 27738 27739
imp 27740 130
imp 27735 27741
imp 27742 130
+ 27733 17
+ 27729 69
= 27744 27745
imp 27746 1400
imp 27747 130
+ 27737 1
+ 27737 5
= 27749 27750
imp 27751 130
imp 26677 27752
imp 27753 130
imp 27748 27754
imp 27743 27755
all 27756
all 27757
all 27758
all 27759
all 27760
+ 26700 253
* 16415 0
* 16418 0
+ 27763 27764
* 16429 0
* 16424 0
+ 27766 27767
+ 27765 27768
+ 26700 27769
= 27762 27770
+ 26699 26696
+ 27772 26699
+ 27773 273
+ 27773 283
= 27774 27775
imp 27776 130
imp 27771 27777
imp 27778 130
+ 27769 17
= 27780 1398
imp 27781 1400
imp 27782 130
+ 26700 69
= 26709 27784
+ 27773 1
+ 27773 5
= 27786 27787
imp 27788 130
imp 27785 27789
imp 27790 130
imp 27783 27791
imp 27779 27792
all 27793
all 27794
all 27795
all 27796
all 27797
all 27798
* 0 16082
* 0 16087
+ 27800 27801
* 0 16094
* 0 16100
+ 27803 27804
+ 27802 27805
+ 27806 253
+ 27806 262
= 27807 27808
+ 27805 27802
+ 27810 27805
+ 27811 273
+ 27811 283
= 27812 27813
imp 27814 130
imp 27809 27815
imp 27816 130
+ 27806 17
+ 27806 69
= 27818 27819
+ 27811 1
+ 27811 5
= 27821 27822
imp 27823 130
imp 27820 27824
imp 27825 130
imp 1402 27826
imp 27817 27827
all 27828
all 27829
all 27830
all 27831
all 27832
all 27833
all 27834
* 0 26756
* 0 26758
+ 27836 27837
* 0 26763
* 0 26768
+ 27839 27840
+ 27838 27841
+ 27842 253
+ 27842 262
= 27843 27844
+ 27841 27838
+ 27846 27841
+ 27847 273
= 27848 1392
imp 27849 130
imp 27845 27850
imp 27851 130
+ 27842 17
+ 27842 69
= 27853 27854
+ 27847 1
= 27856 1407
imp 27857 130
imp 27855 27858
imp 27859 130
imp 1402 27860
imp 27852 27861
all 27862
all 27863
all 27864
all 27865
all 27866
all 27867
all 27868
all 27869
* 0 26813
* 0 26815
+ 27871 27872
* 0 26821
* 0 26826
+ 27874 27875
+ 27873 27876
+ 27877 253
+ 27877 262
= 27878 27879
imp 27880 1394
imp 27881 130
+ 27877 17
+ 27877 69
= 27883 27884
imp 27885 1409
imp 27886 130
imp 1402 27887
imp 27882 27888
all 27889
all 27890
all 27891
all 27892
all 27893
all 27894
all 27895
all 27896
all 27897
* 0 26858
* 0 26860
+ 27899 27900
* 0 26866
* 0 26871
+ 27902 27903
+ 27901 27904
+ 27905 253
= 27906 1389
imp 27907 1394
imp 27908 130
+ 27905 17
= 27910 1404
imp 27911 1409
imp 27912 130
imp 1402 27913
imp 27909 27914
all 27915
all 27916
all 27917
all 27918
all 27919
all 27920
all 27921
all 27922
all 27923
all 27924
spec 1424 26483 10019
spec 27925 26483 27926
spec 27898 26487 27927
spec 27870 26487 27928
spec 27835 27515 27929
spec 27799 27519 27930
spec 27761 27523 27931
spec 27722 27526 27932
spec 27682 0 27933
spec 27645 0 27934
spec 27609 0 27935
spec 27574 0 27936
+ 27544 2779
+ 27543 27938
+ 26926 27939
+ 2779 27544
+ 27549 27941
+ 26926 27942
= 27940 27943
+ 27543 27941
+ 27945 27938
+ 26931 27946
+ 27549 27938
+ 27948 27941
+ 26931 27949
= 27947 27950
imp 27951 130
imp 27944 27952
imp 27953 130
+ 27577 2785
+ 26949 27955
+ 27583 2781
+ 26949 27957
= 27956 27958
+ 27577 2781
+ 27960 2785
+ 26954 27961
+ 27583 2785
+ 27963 2781
+ 26954 27964
= 27962 27965
imp 27966 130
imp 27959 27967
imp 27968 130
all 27969
+ 2777 27611
+ 27971 2785
+ 26974 27972
+ 27611 2777
+ 27974 2781
+ 26974 27975
= 27973 27976
+ 27971 2781
+ 27978 2785
+ 26979 27979
+ 27974 2785
+ 27981 2781
+ 26979 27982
= 27980 27983
imp 27984 130
imp 27977 27985
imp 27986 130
all 27987
all 27988
+ 26999 2786
+ 26999 2782
= 27990 27991
+ 27004 2793
+ 27004 2790
= 27993 27994
imp 27995 130
imp 27992 27996
imp 27997 130
all 27998
all 27999
all 28000
+ 403 42
+ 72 28002
+ 2780 1430
+ 2784 28004
+ 28003 28005
+ 93 389
+ 72 28007
+ 2779 1438
+ 2778 28009
+ 28008 28010
= 28006 28011
+ 70 438
+ 105 28013
+ 28014 28002
+ 2777 1444
+ 28016 2781
+ 28017 28004
+ 28015 28018
+ 420 71
+ 105 28020
+ 28021 28007
+ 2776 1453
+ 28023 2785
+ 28024 28009
+ 28022 28025
= 28019 28026
imp 28027 130
imp 28012 28028
imp 28029 130
all 28030
all 28031
all 28032
all 28033
+ 72 405
+ 2784 1431
+ 28035 28036
+ 72 390
+ 2778 1439
+ 28038 28039
= 28037 28040
+ 105 439
+ 28042 405
+ 1445 2781
+ 28044 1431
+ 28043 28045
+ 105 422
+ 28047 390
+ 1454 2785
+ 28049 1439
+ 28048 28050
= 28046 28051
imp 28052 130
imp 28041 28053
imp 28054 130
all 28055
all 28056
all 28057
all 28058
all 28059
+ 70 401
+ 28061 405
+ 2777 1427
+ 28063 1431
+ 28062 28064
+ 385 71
+ 28066 390
+ 2776 1435
+ 28068 1439
+ 28067 28069
= 28065 28070
+ 93 435
+ 28072 439
+ 28073 405
+ 2779 1447
+ 1445 28075
+ 28076 1431
+ 28074 28077
+ 417 42
+ 28079 422
+ 28080 390
+ 2780 1456
+ 1454 28082
+ 28083 1439
+ 28081 28084
= 28078 28085
imp 28086 130
imp 28071 28087
imp 28088 130
all 28089
all 28090
all 28091
all 28092
all 28093
all 28094
spec 1471 0 10019
spec 28095 0 28096
spec 28060 0 28097
spec 28034 0 28098
spec 28001 706 28099
spec 27989 714 28100
spec 27970 724 28101
spec 27954 733 28102
mp 27540 27937 28103
+ 27942 0
+ 27939 0
= 28105 28106
+ 27949 0
+ 27946 0
= 28108 28109
imp 28110 130
imp 28107 28111
imp 28112 130
+ 27957 0
+ 27955 0
= 28114 28115
+ 27964 0
+ 27961 0
= 28117 28118
imp 28119 130
imp 28116 28120
imp 28121 130
all 28122
+ 27975 0
+ 27972 0
= 28124 28125
+ 27982 0
+ 27979 0
= 28127 28128
imp 28129 130
imp 28126 28130
imp 28131 130
all 28132
all 28133
spec 2801 706 10019
spec 28134 714 28135
spec 28123 724 28136
spec 28113 733 28137
mp 27531 28104 28138
mp 26492 27508 28139
mp 25899 26476 28140
mp 24584 25890 28141
intro 28142
mp 10125 10019 28143
= 10127 1552
imp 28145 130
imp 16619 28146
imp 28147 130
imp 28148 130
imp 18990 28149
imp 10121 1554
imp 28151 130
imp 28152 130
imp 19175 28153
all 28154
= 10117 1549
imp 28156 1554
imp 28157 130
imp 28158 130
imp 19366 28159
all 28160
all 28161
spec 2907 184 10019
spec 28162 182 28163
spec 28155 189 28164
spec 28150 187 28165
mp 181 28166 10019
mp 10134 10019 28167
= 1476 1552
imp 28169 130
imp 1747 28170
imp 28171 130
imp 28172 130
imp 22544 28173
imp 10130 1554
imp 28175 130
imp 28176 130
imp 22631 28177
all 28178
= 10127 1549
imp 28180 1554
imp 28181 130
imp 28182 130
imp 22716 28183
all 28184
all 28185
spec 2907 533 10019
spec 28186 535 28187
spec 28179 538 28188
spec 28174 540 28189
mp 824 28190 10019
mp 1484 28168 28191
intro 28192
mp 10137 28144 28193
intro 28194
mp 10140 24575 28195
intro 28196
mp 10143 23769 28197
intro 28198
mp 10146 22485 28199
intro 28200
mp 10149 18673 28201
intro 28202
mp 10152 18672 28203
intro 28204
mp 10155 18671 28205
intro 28206
mp 18649 18670 28207
intro 28208
mp 18652 18669 28209
intro 28210
mp 18655 18668 28211
intro 28212
mp 18658 18667 28213
intro 28214
mp 18661 18666 28215
intro 28216
mp 18664 18665 28217
intro 28218
mp 18646 18647 28219
intro 28220
mp 18316 18317 28221
intro 28222
mp 17994 17995 28223
intro 28224
mp 17647 17648 28225
intro 28226
mp 17444 17445 28227
intro 28228
mp 17062 17063 28229
intro 28230
mp 16683 16684 28231
intro 28232
mp 16282 16283 28233
intro 28234
mp 16029 16030 28235
intro 28236
mp 15685 15686 28237
intro 28238
mp 15346 15347 28239
intro 28240
mp 14980 14981 28241
intro 28242
mp 14640 14641 28243
intro 28244
mp 14274 14275 28245
intro 28246
mp 13925 13926 28247
intro 28248
mp 13570 13571 28249
intro 28250
mp 13330 13331 28251
intro 28252
mp 13087 13088 28253
intro 28254
mp 12854 12855 28255
intro 28256
intro 28257
intro 18673
intro 28259
mp 826 10019 28260
intro 28261
dne 28262
mp 824 28258 28263
intro 28264
intro 18672
intro 28266
mp 826 10019 28267
intro 28268
dne 28269
mp 181 28265 28270
intro 28271
mp 827 10019 10019
intro 28273
intro 28274
mp 3382 10019 28275
intro 28276
dne 28277
mp 827 28272 28278
intro 28279
intro 18671
intro 28281
mp 3382 10019 28282
intro 28283
dne 28284
mp 3381 28280 28285
intro 28286
mp 3383 10019 10019
intro 28288
intro 28289
mp 3385 10019 28290
intro 28291
dne 28292
mp 3383 28287 28293
intro 28294
intro 18670
intro 28296
mp 3385 10019 28297
intro 28298
dne 28299
mp 699 28295 28300
intro 28301
mp 3386 10019 10019
intro 28303
intro 28304
mp 3388 10019 28305
intro 28306
dne 28307
mp 3386 28302 28308
intro 28309
intro 18669
intro 28311
mp 3388 10019 28312
intro 28313
dne 28314
mp 3342 28310 28315
intro 28316
mp 3389 10019 10019
intro 28318
intro 28319
mp 3391 10019 28320
intro 28321
dne 28322
mp 3389 28317 28323
intro 28324
intro 18668
intro 28326
mp 3391 10019 28327
intro 28328
dne 28329
mp 3333 28325 28330
intro 28331
mp 3392 10019 10019
intro 28333
intro 28334
mp 3394 10019 28335
intro 28336
dne 28337
mp 3392 28332 28338
intro 28339
intro 18667
intro 28341
mp 3394 10019 28342
intro 28343
dne 28344
mp 3314 28340 28345
intro 28346
mp 3395 10019 10019
intro 28348
intro 28349
mp 3397 10019 28350
intro 28351
dne 28352
mp 3395 28347 28353
intro 28354
intro 18666
intro 28356
mp 3397 10019 28357
intro 28358
dne 28359
mp 3295 28355 28360
intro 28361
mp 3398 28362 10019
mp 12629 10019 28363
intro 28364
gen 28365
mp 3400 10019 28366
intro 28367
dne 28368
mp 12457 10019 28369
intro 28370
gen 28371
mp 3403 10019 28372
intro 28373
dne 28374
mp 12286 10019 28375
intro 28376
gen 28377
mp 3406 10019 28378
intro 28379
dne 28380
mp 12115 10019 28381
intro 28382
gen 28383
mp 3409 10019 28384
intro 28385
dne 28386
mp 11944 10019 28387
intro 28388
gen 28389
mp 3412 10019 28390
intro 28391
dne 28392
mp 11773 10019 28393
intro 28394
gen 28395
mp 3415 10019 28396
intro 28397
dne 28398
mp 11604 10019 28399
intro 28400
gen 28401
mp 3418 10019 28402
intro 28403
dne 28404
mp 11438 10019 28405
intro 28406
gen 28407
mp 3421 10019 28408
intro 28409
dne 28410
mp 11272 10019 28411
intro 28412
gen 28413
mp 3424 10019 28414
intro 28415
dne 28416
mp 11163 10019 28417
intro 28418
gen 28419
mp 3427 10019 28420
intro 28421
dne 28422
mp 11055 10019 28423
intro 28424
gen 28425
mp 3430 10019 28426
intro 28427
dne 28428
mp 10949 10019 28429
intro 28430
gen 28431
mp 3433 10019 28432
intro 28433
dne 28434
mp 10844 10019 28435
intro 28436
gen 28437
mp 3436 10019 28438
intro 28439
dne 28440
mp 10744 10019 28441
intro 28442
gen 28443
mp 3439 10019 28444
intro 28445
dne 28446
mp 10648 10019 28447
intro 28448
gen 28449
mp 3442 10019 28450
intro 28451
dne 28452
mp 10556 10019 28453
intro 28454
gen 28455
mp 3445 10019 28456
intro 28457
dne 28458
mp 10464 10019 28459
intro 28460
gen 28461
mp 3448 10019 28462
intro 28463
dne 28464
mp 10387 10019 28465
intro 28466
gen 28467
mp 3451 10019 28468
intro 28469
dne 28470
mp 10310 10019 28471
intro 28472
gen 28473
mp 3454 10019 28474
intro 28475
dne 28476
mp 10233 10019 28477
intro 28478
gen 28479
mp 3457 10045 28480
intro 28481
dne 28482
intro 28483
mp 3245 10019 10019
intro 28485
intro 28486
mp 3247 10019 28487
intro 28488
dne 28489
mp 3245 28484 28490
intro 28491
mp 3156 10019 10019
intro 28493
intro 28494
mp 3247 10019 28495
intro 28496
dne 28497
mp 3156 28492 28498
intro 28499
mp 3248 10019 10019
intro 28501
intro 28502
mp 3250 10019 28503
intro 28504
dne 28505
mp 3248 28500 28506
intro 28507
mp 3111 10019 10019
intro 28509
intro 28510
mp 3250 10019 28511
intro 28512
dne 28513
mp 3111 28508 28514
intro 28515
mp 3251 10019 10019
intro 28517
intro 28518
mp 3253 10019 28519
intro 28520
dne 28521
mp 3251 28516 28522
intro 28523
mp 3089 10019 10019
intro 28525
intro 28526
mp 3253 10019 28527
intro 28528
dne 28529
mp 3089 28524 28530
intro 28531
mp 3254 10019 10019
intro 28533
intro 28534
mp 3256 10019 28535
intro 28536
dne 28537
mp 3254 28532 28538
intro 28539
mp 2992 10019 10019
intro 28541
intro 28542
mp 3256 10019 28543
intro 28544
dne 28545
mp 2992 28540 28546
intro 28547
mp 3257 10019 10019
intro 28549
intro 28550
mp 3259 10019 28551
intro 28552
dne 28553
mp 3257 28548 28554
intro 28555
mp 2929 10019 10019
intro 28557
intro 28558
mp 3259 10019 28559
intro 28560
dne 28561
mp 2929 28556 28562
intro 28563
mp 3260 28564 10019
intro 28565
intro 28566
intro 28567
intro 28568
gen 28569
gen 28570
gen 28571
gen 28572
gen 28573
gen 28574
gen 28575
gen 28576
gen 28577
gen 28578
gen 28579
gen 28580
gen 28581
gen 28582
gen 28583
gen 28584
gen 28585
gen 28586
gen 28587
gen 28588
gen 28589
gen 28590
gen 28591
gen 28592
intro 28593
intro 28594
intro 28595
intro 28596
intro 28597
intro 28598
+ 0 17
+ 0 69
= 28600 28601
+ 0 5
= 2 28603
imp 28604 130
imp 28602 28605
imp 28606 130
+ 150 0
+ 156 0
= 28608 28609
+ 160 0
+ 163 0
= 28611 28612
imp 28613 130
imp 28610 28614
imp 28615 130
imp 28616 130
all 28617
imp 28618 130
imp 28619 130
all 28620
imp 28621 130
imp 28622 130
all 28623
imp 28624 130
imp 28625 130
all 28626
imp 28627 130
+ 0 273
= 28601 28629
= 2 28600
imp 28631 130
imp 28630 28632
imp 28633 130
+ 150 262
+ 156 540
= 28635 28636
+ 163 253
= 1007 28638
imp 28639 130
imp 28637 28640
imp 28641 130
imp 28642 130
all 28643
imp 28644 130
imp 28645 130
all 28646
imp 28647 130
imp 28648 130
all 28649
imp 28650 130
imp 28651 130
all 28652
imp 28653 130
imp 28634 28654
imp 28628 28655
+ 0 283
= 28629 28657
imp 28658 28605
imp 28659 130
+ 150 540
+ 156 538
= 28661 28662
imp 28663 1010
imp 28664 130
imp 28665 130
all 28666
imp 28667 130
imp 28668 130
all 28669
imp 28670 130
imp 28671 130
all 28672
imp 28673 130
imp 28674 130
all 28675
imp 28676 130
imp 28660 28677
imp 28628 28678
all 28679
+ 0 253
= 28600 28681
imp 28682 28605
imp 28683 130
+ 156 535
= 1004 28685
imp 28686 1010
imp 28687 130
imp 28688 130
all 28689
imp 28690 130
imp 28691 130
all 28692
imp 28693 130
imp 28694 130
all 28695
imp 28696 130
imp 28697 130
all 28698
imp 28699 130
imp 28684 28700
imp 28628 28701
all 28702
all 28703
imp 28607 1024
imp 28628 28705
all 28706
all 28707
all 28708
+ 160 540
= 28710 28612
imp 28711 130
imp 28610 28712
imp 28713 130
imp 28714 130
all 28715
imp 28716 130
imp 28717 130
all 28718
imp 28719 130
imp 28720 130
all 28721
imp 28722 130
imp 28723 130
all 28724
imp 28725 130
= 2 1378
imp 28727 130
imp 28602 28728
imp 28729 130
imp 28730 1024
imp 28726 28731
all 28732
all 28733
all 28734
all 28735
+ 163 538
= 28710 28737
imp 28738 130
imp 28610 28739
imp 28740 130
imp 28741 130
all 28742
imp 28743 130
imp 28744 130
all 28745
imp 28746 130
imp 28747 130
all 28748
imp 28749 130
imp 28750 130
all 28751
imp 28752 130
imp 28602 1400
imp 28754 130
imp 28755 1024
imp 28753 28756
all 28757
all 28758
all 28759
all 28760
all 28761
+ 150 535
= 28763 28609
imp 28764 28739
imp 28765 130
imp 28766 130
all 28767
imp 28768 130
imp 28769 130
all 28770
imp 28771 130
imp 28772 130
all 28773
imp 28774 130
imp 28775 130
all 28776
imp 28777 130
= 28600 1398
imp 28779 1400
imp 28780 130
imp 28781 1024
imp 28778 28782
all 28783
all 28784
all 28785
all 28786
all 28787
all 28788
+ 156 533
= 28763 28790
imp 28791 28739
imp 28792 130
imp 28793 130
all 28794
imp 28795 130
imp 28796 130
all 28797
imp 28798 130
imp 28799 130
all 28800
imp 28801 130
imp 28802 130
all 28803
imp 28804 130
imp 1402 1024
imp 28805 28806
all 28807
all 28808
all 28809
all 28810
all 28811
all 28812
all 28813
+ 2806 148
+ 147 28815
+ 28816 535
+ 154 2815
+ 153 28818
+ 28819 533
= 28817 28820
+ 152 2824
+ 149 28822
+ 28823 28815
+ 28824 540
+ 2832 146
+ 155 28826
+ 28827 28818
+ 28828 538
= 28825 28829
imp 28830 130
imp 28821 28831
imp 28832 130
imp 28833 130
all 28834
imp 28835 130
imp 28836 130
all 28837
imp 28838 130
imp 28839 130
all 28840
imp 28841 130
imp 28842 130
all 28843
imp 28844 130
+ 28816 253
+ 28819 262
= 28846 28847
+ 28824 273
+ 28828 283
= 28849 28850
imp 28851 130
imp 28848 28852
imp 28853 130
imp 28854 130
all 28855
imp 28856 130
imp 28857 130
all 28858
imp 28859 130
imp 28860 130
all 28861
imp 28862 130
imp 28863 130
all 28864
imp 28865 130
imp 1402 28866
imp 28845 28867
all 28868
all 28869
all 28870
all 28871
all 28872
all 28873
all 28874
all 28875
+ 147 2808
+ 28877 535
+ 153 2816
+ 28879 533
= 28878 28880
+ 149 2825
+ 28882 2808
+ 28883 540
+ 155 2834
+ 28885 2816
+ 28886 538
= 28884 28887
imp 28888 130
imp 28881 28889
imp 28890 130
imp 28891 130
all 28892
imp 28893 130
imp 28894 130
all 28895
imp 28896 130
imp 28897 130
all 28898
imp 28899 130
imp 28900 130
all 28901
imp 28902 130
+ 28877 253
+ 28879 262
= 28904 28905
+ 28883 273
+ 28886 283
= 28907 28908
imp 28909 130
imp 28906 28910
imp 28911 130
imp 28912 130
all 28913
imp 28914 130
imp 28915 130
all 28916
imp 28917 130
imp 28918 130
all 28919
imp 28920 130
imp 28921 130
all 28922
imp 28923 130
imp 1402 28924
imp 28903 28925
all 28926
all 28927
all 28928
all 28929
all 28930
all 28931
all 28932
all 28933
all 28934
+ 70 2804
+ 28936 2808
+ 28937 535
+ 2811 71
+ 28939 2816
+ 28940 533
= 28938 28941
+ 93 2821
+ 28943 2825
+ 28944 2808
+ 28945 540
+ 2829 42
+ 28947 2834
+ 28948 2816
+ 28949 538
= 28946 28950
imp 28951 130
imp 28942 28952
imp 28953 130
imp 28954 130
all 28955
imp 28956 130
imp 28957 130
all 28958
imp 28959 130
imp 28960 130
all 28961
imp 28962 130
imp 28963 130
all 28964
imp 28965 130
+ 28937 253
+ 28940 262
= 28967 28968
+ 28945 273
+ 28949 283
= 28970 28971
imp 28972 130
imp 28969 28973
imp 28974 130
imp 28975 130
all 28976
imp 28977 130
imp 28978 130
all 28979
imp 28980 130
imp 28981 130
all 28982
imp 28983 130
imp 28984 130
all 28985
imp 28986 130
imp 1402 28987
imp 28966 28988
all 28989
all 28990
all 28991
all 28992
all 28993
all 28994
all 28995
all 28996
all 28997
all 28998
spec 2887 0 10019
spec 28999 73 29000
spec 28935 73 29001
spec 28876 0 29002
spec 28814 0 29003
spec 28789 0 29004
spec 28762 0 29005
spec 28736 0 29006
spec 28709 69 29007
spec 28704 17 29008
spec 28680 5 29009
spec 28656 1 29010
+ 403 148
+ 147 29012
+ 29013 0
+ 154 389
+ 153 29015
+ 29016 0
= 29014 29017
+ 152 438
+ 149 29019
+ 29020 29012
+ 29021 0
+ 420 146
+ 155 29023
+ 29024 29015
+ 29025 0
= 29022 29026
imp 29027 130
imp 29018 29028
imp 29029 130
imp 29030 130
all 29031
imp 29032 130
imp 29033 130
all 29034
imp 29035 130
imp 29036 130
all 29037
imp 29038 130
imp 29039 130
all 29040
imp 29041 130
+ 147 405
+ 29043 0
+ 153 390
+ 29045 0
= 29044 29046
+ 149 439
+ 29048 405
+ 29049 0
+ 155 422
+ 29051 390
+ 29052 0
= 29050 29053
imp 29054 130
imp 29047 29055
imp 29056 130
imp 29057 130
all 29058
imp 29059 130
imp 29060 130
all 29061
imp 29062 130
imp 29063 130
all 29064
imp 29065 130
imp 29066 130
all 29067
imp 29068 130
all 29069
+ 28062 0
+ 28067 0
= 29071 29072
+ 28074 0
+ 28081 0
= 29074 29075
imp 29076 130
imp 29073 29077
imp 29078 130
imp 29079 130
all 29080
imp 29081 130
imp 29082 130
all 29083
imp 29084 130
imp 29085 130
all 29086
imp 29087 130
imp 29088 130
all 29089
imp 29090 130
all 29091
all 29092
spec 2902 0 10019
spec 29093 73 29094
spec 29070 73 29095
spec 29042 0 29096
mp 28628 29011 29097
= 25 1551
imp 29099 130
imp 1708 29100
imp 29101 130
+ 1 17
= 28603 29103
imp 29104 130
imp 28630 29105
imp 29106 130
imp 29102 29107
imp 1376 130
imp 1543 29109
imp 29110 130
imp 2626 130
imp 28658 29112
imp 29113 130
imp 29111 29114
all 29115
= 2656 1541
+ 69 5
= 2654 29118
imp 29119 130
imp 29117 29120
imp 29121 130
+ 17 253
= 28657 29123
+ 5 69
+ 1 273
= 29125 29126
imp 29127 130
imp 29124 29128
imp 29129 130
imp 29122 29130
all 29131
all 29132
+ 540 17
= 29134 2653
+ 253 1
= 29136 1378
imp 29137 130
imp 29135 29138
imp 29139 130
+ 69 262
+ 17 540
= 29141 29142
+ 1 253
= 2635 29144
imp 29145 130
imp 29143 29146
imp 29147 130
imp 29140 29148
all 29149
all 29150
all 29151
all 29152
+ 538 17
+ 540 69
= 29154 29155
imp 29156 1400
imp 29157 130
+ 69 540
+ 17 538
= 29159 29160
imp 29161 2638
imp 29162 130
imp 29158 29163
all 29164
all 29165
all 29166
all 29167
all 29168
+ 535 17
= 29170 1398
imp 29171 1400
imp 29172 130
+ 17 535
= 2632 29174
imp 29175 2638
imp 29176 130
imp 29173 29177
all 29178
all 29179
all 29180
all 29181
all 29182
all 29183
spec 2648 69 10019
spec 29184 17 29185
spec 29169 5 29186
spec 29153 1 29187
spec 2644 0 29188
spec 29133 0 29189
spec 29116 0 29190
spec 29108 0 29191
mp 1556 29192 10019
mp 28607 29098 29193
mp 1024 10019 29194
intro 29195
intro 29196
gen 29197
gen 29198
gen 29199
gen 29200
mp 2908 28599 29201
intro 29202
+ 25200 421
+ 1700 389
+ 29204 29205
+ 29206 0
+ 25221 401
+ 403 2670
+ 29208 29209
+ 29210 0
= 29207 29211
+ 25248 1650
+ 2111 29213
+ 29214 29205
+ 29215 0
+ 2776 438
+ 2107 29217
+ 29218 29209
+ 29219 0
= 29216 29220
imp 29221 130
imp 29212 29222
imp 29223 130
imp 29224 130
all 29225
imp 29226 130
imp 29227 130
all 29228
imp 29229 130
imp 29230 130
all 29231
imp 29232 130
spec 2897 0 10019
+ 25260 2671
+ 29235 0
+ 25266 2673
+ 29237 0
= 29236 29238
+ 390 2778
+ 29240 2671
+ 29241 0
+ 405 2784
+ 29243 2673
+ 29244 0
= 29242 29245
imp 29246 130
imp 29239 29247
imp 29248 130
imp 29249 130
all 29250
imp 29251 130
imp 29252 130
all 29253
imp 29254 130
spec 29231 0 10019
+ 25248 2776
+ 2780 57
+ 29257 29258
+ 29259 0
+ 2776 25248
+ 2777 46
+ 29261 29262
+ 29263 0
= 29260 29264
+ 25248 2670
+ 2777 2780
+ 29266 29267
+ 29268 29258
+ 29269 0
+ 2776 389
+ 2780 2777
+ 29271 29272
+ 29273 29262
+ 29274 0
= 29270 29275
imp 29276 130
imp 29265 29277
imp 29278 130
imp 29279 130
all 29280
imp 29281 130
spec 29253 0 10019
spec 29280 0 10019
+ 29257 29272
+ 29285 0
= 29286 1
+ 29261 29267
+ 29288 0
= 1 29289
= 29289 1
+ 0 0
add0 0
law 29293
= 29289 1552
= 29288 1
+ 0 2785
+ 0 29267
= 29298 2
= 29267 1
+ 0 2779
+ 0 2780
= 29302 2
mul0 1
law 29304
refl 29301
law 29306
subst 29303 2779 0 29305 29307
+ 1 2780
= 29267 29309
mul0 5
law 29311
refl 2785
law 29313
subst 29310 2780 0 29312 29314
subst 29300 29301 29292 29308 29315
subst 29300 29292 0 29294 29316
refl 29297
law 29318
subst 29299 2785 0 29317 29319
+ 1 29267
= 29288 29321
= 29261 1
+ 0 2776
+ 0 25248
= 29325 2
mul0 69
law 29327
refl 29324
law 29329
subst 29326 2776 0 29328 29330
+ 1 25248
= 29261 29332
mul0 17
law 29334
refl 2784
law 29336
subst 29333 2777 0 29335 29337
subst 29323 29324 29292 29331 29338
subst 29323 29292 0 29294 29339
refl 2786
law 29341
subst 29322 2784 0 29340 29342
subst 29296 29297 29292 29320 29343
subst 29296 29292 0 29294 29344
refl 2787
law 29346
subst 29295 2786 0 29345 29347
subst 29291 29292 0 29294 29348
subst 29290 2787 0 29349 29347
= 29286 1552
= 29285 1
+ 0 2781
+ 0 29272
= 29354 2
= 29272 1
+ 0 2777
= 29357 2
refl 29302
law 29359
subst 29358 2780 0 29312 29360
+ 1 2777
= 29272 29362
refl 2781
law 29364
subst 29363 2779 0 29305 29365
subst 29356 29302 29292 29361 29366
subst 29356 29292 0 29294 29367
refl 29353
law 29369
subst 29355 2781 0 29368 29370
+ 1 29272
= 29285 29372
= 29257 1
= 29324 2
refl 29357
law 29376
subst 29375 2777 0 29335 29377
+ 1 2776
= 29257 29379
refl 2778
law 29381
subst 29380 2776 0 29328 29382
subst 29374 29357 29292 29378 29383
subst 29374 29292 0 29294 29384
refl 2782
law 29386
subst 29373 2778 0 29385 29387
subst 29352 29353 29292 29371 29388
subst 29352 29292 0 29294 29389
refl 2783
law 29391
subst 29351 2782 0 29390 29392
subst 29287 29292 0 29294 29393
subst 29287 0 2787 29350 29394
mp 2788 10019 29395
+ 29257 29267
+ 29397 29272
+ 29398 0
= 29399 1
+ 29261 29272
+ 29401 29267
+ 29402 0
= 1 29403
= 29403 1
= 29403 1552
= 29402 1
= 29402 29321
= 29401 1
= 29401 29372
refl 2792
law 29411
subst 29410 2784 0 29340 29412
subst 29409 29353 29292 29371 29413
subst 29409 29292 0 29294 29414
refl 2793
law 29416
subst 29408 2792 0 29415 29417
subst 29407 29297 29292 29320 29418
subst 29407 29292 0 29294 29419
refl 2794
law 29421
subst 29406 2793 0 29420 29422
subst 29405 29292 0 29294 29423
subst 29404 2794 0 29424 29422
= 29399 1552
= 29398 1
= 29398 29372
= 29397 1
= 29397 29321
refl 2789
law 29431
subst 29430 2778 0 29385 29432
subst 29429 29297 29292 29320 29433
subst 29429 29292 0 29294 29434
refl 2790
law 29436
subst 29428 2789 0 29435 29437
subst 29427 29353 29292 29371 29438
subst 29427 29292 0 29294 29439
refl 2791
law 29441
subst 29426 2790 0 29440 29442
subst 29400 29292 0 29294 29443
subst 29400 0 2794 29425 29444
mp 2795 29396 29445
intro 29446
mp 2798 29284 29447
intro 29448
mp 29282 29283 29449
intro 29450
mp 29255 29256 29451
intro 29452
mp 29233 29234 29453
intro 29454
gen 29455
gen 29456
gen 29457
gen 29458
mp 2903 29203 29459
intro 29460
+ 5395 4611
+ 29462 262
+ 5383 4624
+ 29464 540
= 29463 29465
+ 5423 25002
+ 29467 4611
+ 29468 283
+ 5409 25005
+ 29470 4624
+ 29471 253
= 29469 29472
imp 29473 130
imp 29466 29474
imp 29475 130
imp 29476 130
all 29477
imp 29478 130
imp 29479 130
all 29480
imp 29481 130
imp 29482 130
all 29483
imp 29484 130
imp 29485 130
all 29486
imp 29487 130
+ 5820 2831
+ 29489 540
+ 5809 2822
+ 29491 538
= 29490 29492
+ 5846 2805
+ 29494 2831
+ 29495 253
+ 5833 2813
+ 29497 2822
+ 29498 262
= 29496 29499
imp 29500 130
imp 29493 29501
imp 29502 130
imp 29503 130
all 29504
imp 29505 130
imp 29506 130
all 29507
imp 29508 130
imp 29509 130
all 29510
imp 29511 130
imp 29512 130
all 29513
imp 29514 130
+ 23775 5409
+ 29516 538
+ 23779 5423
+ 29518 535
= 29517 29519
+ 21799 5395
+ 29521 5409
+ 29522 262
+ 21804 5383
+ 29524 5423
+ 29525 540
= 29523 29526
imp 29527 130
imp 29520 29528
imp 29529 130
imp 29530 130
all 29531
imp 29532 130
imp 29533 130
all 29534
imp 29535 130
imp 29536 130
all 29537
imp 29538 130
imp 29539 130
all 29540
imp 29541 130
+ 18676 535
+ 18680 533
= 29543 29544
+ 18686 540
+ 18691 538
= 29546 29547
imp 29548 130
imp 29545 29549
imp 29550 130
imp 29551 130
all 29552
imp 29553 130
imp 29554 130
all 29555
imp 29556 130
imp 29557 130
all 29558
imp 29559 130
imp 29560 130
all 29561
imp 29562 130
* 82 253
+ 29564 5808
+ 29565 5409
+ 29566 538
* 85 253
+ 29568 6230
+ 29569 5423
+ 29570 535
= 29567 29571
* 87 253
+ 29573 2812
+ 21799 29574
+ 29575 5409
+ 29576 262
+ 2718 5382
+ 21804 29578
+ 29579 5423
+ 29580 540
= 29577 29581
imp 29582 130
imp 29572 29583
imp 29584 130
imp 29585 130
all 29586
imp 29587 130
imp 29588 130
all 29589
imp 29590 130
imp 29591 130
all 29592
imp 29593 130
spec 29561 69 10019
* 85 283
* 87 273
+ 29596 29597
+ 29598 2831
+ 29599 540
* 87 283
* 85 273
+ 29601 29602
+ 29603 2822
+ 29604 538
= 29600 29605
+ 5846 2728
+ 29607 2831
+ 29608 253
+ 5833 2737
+ 29610 2822
+ 29611 262
= 29609 29612
imp 29613 130
imp 29606 29614
imp 29615 130
imp 29616 130
all 29617
imp 29618 130
imp 29619 130
all 29620
imp 29621 130
spec 29592 17 10019
+ 29597 2803
+ 2833 2821
+ 29624 29625
+ 29626 262
+ 2736 5394
+ 2804 2807
+ 29628 29629
+ 29630 540
= 29627 29631
+ 5382 2830
+ 2727 2823
+ 29633 29634
+ 29635 29625
+ 29636 283
+ 2812 5408
+ 2713 2811
+ 29638 29639
+ 29640 29629
+ 29641 253
= 29637 29642
imp 29643 130
imp 29632 29644
imp 29645 130
imp 29646 130
all 29647
imp 29648 130
spec 29620 5 10019
spec 29647 1 10019
+ 2833 2829
+ 29624 29652
+ 29653 533
+ 2804 2814
+ 29628 29655
+ 29656 187
= 29654 29657
+ 5382 2820
+ 29659 29634
+ 29660 29652
+ 29661 538
+ 2812 5422
+ 29663 29639
+ 29664 29655
+ 29665 535
= 29662 29666
imp 29667 130
imp 29658 29668
imp 29669 130
+ 187 262
+ 533 540
= 29671 29672
+ 535 1
+ 538 253
= 29674 29675
imp 29676 130
imp 29673 29677
imp 29678 130
+ 29653 262
+ 29656 540
= 29680 29681
+ 29661 1
+ 29665 253
= 29683 29684
imp 29685 130
imp 29682 29686
imp 29687 130
imp 29679 29688
imp 29670 29689
+ 29598 2813
+ 29691 187
+ 29603 2805
+ 29693 189
= 29692 29694
+ 5820 2728
+ 29696 2813
+ 29697 535
+ 5809 2737
+ 29699 2805
+ 29700 533
= 29698 29701
imp 29702 130
imp 29695 29703
imp 29704 130
+ 533 1
+ 535 5
= 29706 29707
imp 29708 130
imp 2705 29709
imp 29710 130
+ 29691 540
+ 29693 538
= 29712 29713
+ 29697 1
+ 29700 5
= 29715 29716
imp 29717 130
imp 29714 29718
imp 29719 130
imp 29711 29720
imp 29705 29721
all 29722
+ 29564 29596
+ 29724 29628
+ 29725 189
* 82 283
+ 29568 29727
+ 29728 29624
+ 29729 182
= 29726 29730
* 82 273
+ 29732 5819
+ 29573 2726
+ 29733 29734
+ 29735 29628
+ 29736 533
+ 29602 6241
+ 2718 29601
+ 29738 29739
+ 29740 29624
+ 29741 187
= 29737 29742
imp 29743 130
imp 29731 29744
imp 29745 130
+ 182 17
+ 189 535
= 29747 29748
+ 187 1
+ 533 5
= 29750 29751
imp 29752 130
imp 29749 29753
imp 29754 130
+ 29725 17
+ 29729 535
= 29756 29757
+ 29736 1
+ 29741 5
= 29759 29760
imp 29761 130
imp 29758 29762
imp 29763 130
imp 29755 29764
imp 29746 29765
all 29766
all 29767
* 80 262
+ 29769 29564
+ 29770 29603
+ 29771 182
* 82 262
* 80 253
+ 29773 29774
+ 29775 29598
+ 29776 184
= 29772 29777
* 80 283
+ 29779 29732
* 85 262
+ 29781 29573
+ 29780 29782
+ 29783 29603
+ 29784 187
* 80 273
+ 29727 29786
* 87 262
+ 29788 29568
+ 29787 29789
+ 29790 29598
+ 29791 189
= 29785 29792
imp 29793 130
imp 29778 29794
imp 29795 130
+ 184 17
+ 182 69
= 29797 29798
+ 189 1
+ 187 5
= 29800 29801
imp 29802 130
imp 29799 29803
imp 29804 130
+ 29771 17
+ 29776 69
= 29806 29807
+ 29784 1
+ 29791 5
= 29809 29810
imp 29811 130
imp 29808 29812
imp 29813 130
imp 29805 29814
imp 29796 29815
all 29816
all 29817
all 29818
* 110 540
+ 29820 29769
+ 29821 29728
+ 29822 184
* 80 540
* 110 262
+ 29824 29825
+ 29826 29724
+ 29827 87
= 29823 29828
* 110 253
+ 29830 29779
+ 16369 29781
+ 29831 29832
+ 29833 29728
+ 29834 273
* 110 283
+ 29774 29836
+ 16761 29773
+ 29837 29838
+ 29839 29724
+ 29840 182
= 29835 29841
imp 29842 130
imp 29829 29843
imp 29844 130
+ 87 17
+ 184 69
= 29846 29847
+ 182 1
= 29849 1378
imp 29850 130
imp 29848 29851
imp 29852 130
+ 29822 17
+ 29827 69
= 29854 29855
+ 29834 1
+ 29840 5
= 29857 29858
imp 29859 130
imp 29856 29860
imp 29861 130
imp 29853 29862
imp 29845 29863
all 29864
all 29865
all 29866
all 29867
* 122 538
+ 29869 29820
+ 29870 29775
+ 29871 87
* 110 538
+ 29873 15745
+ 29874 29770
+ 29875 85
= 29872 29876
* 122 262
+ 29878 29830
* 80 538
+ 29880 16369
+ 29879 29881
+ 29882 29775
+ 29883 273
* 122 253
+ 29825 29885
+ 16362 29824
+ 29886 29887
+ 29888 29770
+ 29889 283
= 29884 29890
imp 29891 130
imp 29877 29892
imp 29893 130
+ 85 17
+ 87 69
= 29895 29896
imp 29897 1400
imp 29898 130
+ 29871 17
+ 29875 69
= 29900 29901
+ 29883 1
+ 29889 5
= 29903 29904
imp 29905 130
imp 29902 29906
imp 29907 130
imp 29899 29908
imp 29894 29909
all 29910
all 29911
all 29912
all 29913
all 29914
* 79 535
+ 29916 29869
+ 29917 29826
+ 29918 253
* 122 535
+ 29920 15398
+ 29921 29821
+ 29922 82
= 29919 29923
+ 15404 29878
* 110 535
+ 29926 29880
+ 29925 29927
+ 29928 29826
+ 29929 273
* 79 262
+ 15745 29931
* 80 535
+ 29933 29873
+ 29932 29934
+ 29935 29821
+ 29936 283
= 29930 29937
imp 29938 130
imp 29924 29939
imp 29940 130
+ 82 17
= 29942 1398
imp 29943 1400
imp 29944 130
+ 29918 17
+ 29922 69
= 29946 29947
+ 29929 1
+ 29936 5
= 29949 29950
imp 29951 130
imp 29948 29952
imp 29953 130
imp 29945 29954
imp 29941 29955
all 29956
all 29957
all 29958
all 29959
all 29960
all 29961
* 97 533
+ 29963 29916
+ 29964 29874
+ 29965 253
* 79 533
+ 29967 15044
+ 29968 29870
+ 29969 262
= 29966 29970
* 122 533
+ 29972 29926
+ 15405 29973
+ 29974 29874
+ 29975 273
* 110 533
+ 29977 29920
+ 15399 29978
+ 29979 29870
+ 29980 283
= 29976 29981
imp 29982 130
imp 29971 29983
imp 29984 130
+ 29965 17
+ 29969 69
= 29986 29987
+ 29975 1
+ 29980 5
= 29989 29990
imp 29991 130
imp 29988 29992
imp 29993 130
imp 1402 29994
imp 29985 29995
all 29996
all 29997
all 29998
all 29999
all 30000
all 30001
all 30002
* 744 187
+ 30004 29963
+ 30005 29921
+ 30006 253
* 97 187
+ 30008 14696
+ 30009 29917
+ 30010 262
= 30007 30011
+ 14690 15033
* 79 187
+ 30014 29972
+ 30013 30015
+ 30016 29921
+ 30017 273
= 30018 1392
imp 30019 130
imp 30012 30020
imp 30021 130
+ 30006 17
+ 30010 69
= 30023 30024
+ 30017 1
= 30026 1407
imp 30027 130
imp 30025 30028
imp 30029 130
imp 1402 30030
imp 30022 30031
all 30032
all 30033
all 30034
all 30035
all 30036
all 30037
all 30038
all 30039
* 742 189
+ 30041 30004
+ 30042 29968
+ 30043 253
* 744 189
* 742 187
+ 30045 30046
+ 30047 29964
+ 30048 262
= 30044 30049
imp 30050 1394
imp 30051 130
+ 30043 17
+ 30048 69
= 30053 30054
imp 30055 1409
imp 30056 130
imp 1402 30057
imp 30052 30058
all 30059
all 30060
all 30061
all 30062
all 30063
all 30064
all 30065
all 30066
all 30067
* 737 182
+ 30069 30041
+ 30070 30009
+ 30071 253
= 30072 1389
imp 30073 1394
imp 30074 130
+ 30071 17
= 30076 1404
imp 30077 1409
imp 30078 130
imp 1402 30079
imp 30075 30080
all 30081
all 30082
all 30083
all 30084
all 30085
all 30086
all 30087
all 30088
all 30089
all 30090
spec 1424 2809 10019
spec 30091 2817 30092
spec 30068 2827 30093
spec 30040 2836 30094
spec 30003 533 30095
spec 29962 535 30096
spec 29915 538 30097
spec 29868 540 30098
spec 29819 262 30099
spec 29768 253 30100
spec 29723 283 30101
spec 29690 273 30102
mp 2841 30103 10019
mp 1396 30104 10019
mp 2862 29651 30105
intro 30106
mp 29649 29650 30107
intro 30108
mp 29622 29623 30109
intro 30110
mp 29594 29595 30111
intro 30112
mp 29563 10019 30113
intro 30114
gen 30115
mp 2843 10019 30116
intro 30117
dne 30118
mp 29542 10019 30119
intro 30120
gen 30121
mp 2846 10019 30122
intro 30123
dne 30124
mp 29515 10019 30125
intro 30126
gen 30127
mp 2849 10019 30128
intro 30129
dne 30130
mp 29488 10019 30131
intro 30132
gen 30133
mp 2852 10019 30134
intro 30135
dne 30136
intro 30137
intro 30138
gen 30139
gen 30140
gen 30141
gen 30142
gen 30143
gen 30144
gen 30145
gen 30146
gen 30147
gen 30148
gen 30149
gen 30150
mp 2888 29461 30151
intro 30152
gen 29447
gen 30154
gen 30155
gen 30156
mp 2802 30153 30157
intro 30158
= 2654 29126
spec 15 69 10019
spec 30160 17 30161
mp 2768 10019 30162
= 25 29103
spec 15 5 10019
spec 30164 1 30165
mp 14 30163 30166
intro 30167
gen 30168
gen 30169
gen 30170
gen 30171
mp 2775 30159 30172
intro 30173
+ 2714 945
+ 2722 937
= 30175 30176
+ 2711 942
+ 2719 934
= 30178 30179
+ 16752 2709
+ 30181 3739
+ 727 29788
+ 30183 3750
= 30182 30184
+ 2739 2735
+ 30186 1
+ 2710 2720
+ 962 958
+ 30188 30189
= 30187 30190
+ 30181 30186
+ 3739 1
+ 30192 30193
+ 30183 30188
+ 3750 30189
+ 30195 30196
= 30194 30197
imp 30191 30198
imp 30185 30199
+ 16753 2714
+ 16762 2722
= 30201 30202
+ 2719 1
+ 2711 5
= 30204 30205
+ 16753 2719
+ 2714 1
+ 30207 30208
+ 16762 2711
+ 2722 5
+ 30210 30211
= 30209 30212
imp 30206 30213
imp 30203 30214
all 30215
+ 16357 16751
+ 30217 30186
+ 18109 16362
+ 30219 30188
= 30218 30220
+ 30183 1
= 30222 18
+ 30217 30183
+ 30224 30187
+ 30219 17
+ 30188 5
+ 30226 30227
= 30225 30228
imp 30223 30229
imp 30221 30230
all 30231
all 30232
* 80 533
+ 30234 16357
+ 30235 2719
+ 17784 29933
+ 30237 2711
= 30236 30238
+ 30235 69
+ 30240 30204
+ 30237 17
+ 30242 30205
= 30241 30243
imp 1376 30244
imp 30239 30245
all 30246
all 30247
all 30248
* 110 187
+ 30250 30234
+ 30251 273
+ 17520 29977
+ 30253 30181
= 30252 30254
+ 30251 69
+ 30256 2654
+ 30253 17
+ 30181 5
+ 30258 30259
= 30257 30260
imp 1376 30261
imp 30255 30262
all 30263
all 30264
all 30265
all 30266
* 122 189
+ 30268 30250
+ 30269 273
* 122 187
+ 2009 30271
+ 30272 283
= 30270 30273
+ 30269 69
+ 30275 2654
+ 30272 17
+ 30277 2657
= 30276 30278
imp 1376 30279
imp 30274 30280
all 30281
all 30282
all 30283
all 30284
all 30285
* 79 182
+ 30287 30268
+ 30288 273
= 30289 2651
+ 30288 69
+ 30291 2654
= 30292 2658
imp 1376 30293
imp 30290 30294
all 30295
all 30296
all 30297
all 30298
all 30299
all 30300
spec 2668 2711 10019
spec 30301 2719 30302
spec 30286 934 30303
spec 30267 942 30304
spec 30249 2714 30305
spec 30233 2722 30306
spec 30216 937 30307
spec 30200 945 30308
+ 87 533
+ 184 187
= 30310 30311
+ 540 1
= 30313 2650
+ 1512 2815
+ 30181 30315
+ 2721 959
+ 30183 30317
= 30316 30318
imp 30314 30319
imp 30312 30320
+ 85 187
+ 87 189
= 30322 30323
+ 16753 2808
+ 16762 2816
= 30325 30326
imp 1408 30327
imp 30324 30328
all 30329
+ 82 189
+ 85 182
= 30331 30332
= 29674 18
+ 16357 5808
+ 30335 4611
+ 18109 6230
+ 30337 4624
= 30336 30338
imp 30334 30339
imp 30333 30340
all 30341
all 30342
+ 80 182
+ 82 184
= 30344 30345
+ 18675 2831
+ 18679 2822
= 30347 30348
imp 1376 30349
imp 30346 30350
all 30351
all 30352
all 30353
+ 110 273
+ 80 87
= 30355 30356
+ 403 5408
+ 18939 30358
+ 5422 389
+ 18943 30360
= 30359 30361
imp 1376 30362
imp 30357 30363
all 30364
all 30365
all 30366
all 30367
+ 122 273
+ 110 283
= 30369 30370
= 19134 19136
imp 1376 30372
imp 30371 30373
all 30374
all 30375
all 30376
all 30377
all 30378
+ 79 273
= 30380 2651
= 19321 19324
imp 1376 30382
imp 30381 30383
all 30384
all 30385
all 30386
all 30387
all 30388
all 30389
spec 2692 184 10019
spec 30390 182 30391
spec 30379 533 30392
spec 30368 535 30393
spec 30354 262 30394
spec 30343 253 30395
spec 30330 69 30396
spec 30321 17 30397
mp 2702 30398 10019
mp 1399 30399 10019
mp 30180 30309 30400
= 30176 30175
+ 30188 1
+ 933 943
+ 30186 30404
= 30403 30405
= 30405 30403
imp 30406 30407
+ 2711 1
+ 2719 5
= 30409 30410
= 30410 30409
imp 30411 30412
all 30413
+ 30181 1
= 30415 18
= 18 30415
imp 30416 30417
all 30418
all 30419
spec 2698 2722 10019
spec 30420 2714 30421
spec 30414 945 30422
spec 30408 937 30423
+ 182 538
= 30425 29748
= 29136 1372
+ 30188 3751
+ 30186 3740
= 30428 30429
imp 30427 30430
imp 30426 30431
+ 262 1
+ 253 5
= 30433 30434
+ 2711 960
+ 2719 951
= 30436 30437
imp 30435 30438
imp 2702 30439
all 30440
= 30313 18
+ 16752 2812
+ 30443 4599
+ 727 5382
+ 30445 4588
= 30444 30446
imp 30442 30447
imp 30312 30448
all 30449
all 30450
+ 5820 2808
+ 5809 2816
= 30452 30453
imp 1376 30454
imp 30324 30455
all 30456
all 30457
all 30458
+ 82 273
= 30460 30332
+ 23775 5396
+ 23779 5384
= 30462 30463
imp 1376 30464
imp 30461 30465
all 30466
all 30467
all 30468
all 30469
+ 80 273
+ 82 283
= 30471 30472
+ 18675 405
+ 18679 390
= 30474 30475
imp 1376 30476
imp 30473 30477
all 30478
all 30479
all 30480
all 30481
all 30482
= 30355 2651
+ 18727 401
+ 30485 405
+ 385 18721
+ 30487 390
= 30486 30488
imp 1376 30489
imp 30484 30490
all 30491
all 30492
all 30493
all 30494
all 30495
all 30496
spec 2692 189 10019
spec 30497 187 30498
spec 30483 538 30499
spec 30470 540 30500
spec 30459 283 30501
spec 30451 273 30502
spec 30441 5 30503
spec 30432 1 30504
mp 2705 30505 10019
mp 1379 30506 10019
mp 30402 30424 30507
mp 30177 30401 30508
mp 2725 10019 30509
+ 2732 964
+ 2741 955
= 30511 30512
+ 718 2729
+ 29734 30514
+ 941 2806
+ 30516 3764
+ 30515 30517
+ 704 2717
+ 29739 30519
+ 2824 949
+ 30521 3777
+ 30520 30522
= 30518 30523
+ 30515 30186
+ 30517 1
+ 30525 30526
+ 30520 30188
+ 30522 30189
+ 30528 30529
= 30527 30530
imp 30191 30531
imp 30524 30532
+ 29782 719
+ 2834 1513
+ 30534 30535
+ 29789 728
+ 2825 1504
+ 30537 30538
= 30536 30539
+ 30534 2719
+ 30535 1
+ 30541 30542
+ 30537 2711
+ 30538 5
+ 30544 30545
= 30543 30546
imp 30206 30547
imp 30540 30548
all 30549
+ 29832 18442
+ 1494 2712
+ 29639 30552
+ 30551 30553
+ 29838 18446
+ 2730 1502
+ 29634 30556
+ 30555 30557
= 30554 30558
+ 30551 30183
+ 30553 1
+ 30560 30561
+ 30555 17
+ 30557 5
+ 30563 30564
= 30562 30565
imp 30223 30566
imp 30559 30567
all 30568
all 30569
+ 29881 18105
+ 30571 2741
+ 29887 18110
+ 30573 2732
= 30572 30574
+ 30571 69
+ 2741 1
+ 30576 30577
+ 30573 17
+ 2732 5
+ 30579 30580
= 30578 30581
imp 1376 30582
imp 30575 30583
all 30584
all 30585
all 30586
+ 29927 17780
+ 30588 273
+ 29934 17785
+ 30590 30515
= 30589 30591
+ 30588 69
+ 30593 2654
+ 30590 17
+ 30515 5
+ 30595 30596
= 30594 30597
imp 1376 30598
imp 30592 30599
all 30600
all 30601
all 30602
all 30603
+ 29973 17515
+ 30605 273
+ 29978 17521
+ 30607 283
= 30606 30608
+ 30605 69
+ 30610 2654
+ 30607 17
+ 30612 2657
= 30611 30613
imp 1376 30614
imp 30609 30615
all 30616
all 30617
all 30618
all 30619
all 30620
+ 30015 2027
+ 30622 273
= 30623 2651
+ 30622 69
+ 30625 2654
= 30626 2658
imp 1376 30627
imp 30624 30628
all 30629
all 30630
all 30631
all 30632
all 30633
all 30634
spec 2668 2732 10019
spec 30635 2741 30636
spec 30621 955 30637
spec 30604 964 30638
spec 30587 2714 30639
spec 30570 2722 30640
spec 30550 937 30641
spec 30533 945 30642
+ 2731 963
+ 2740 954
= 30644 30645
+ 2728 960
+ 2737 951
= 30647 30648
+ 29734 30516
+ 29739 30521
= 30650 30651
+ 30514 1
+ 30519 3777
= 30653 30654
+ 30516 1
+ 30515 30656
= 30657 30523
imp 30655 30658
imp 30652 30659
+ 29782 2834
+ 29789 2825
= 30661 30662
+ 719 1
+ 728 5
= 30664 30665
+ 2834 1
+ 30534 30667
+ 2825 5
+ 30537 30669
= 30668 30670
imp 30666 30671
imp 30663 30672
all 30673
+ 29832 29639
+ 29838 29634
= 30675 30676
+ 18442 1
= 30678 18
+ 29639 1
+ 30551 30680
+ 29838 17
+ 29634 5
+ 30682 30683
= 30681 30684
imp 30679 30685
imp 30677 30686
all 30687
all 30688
+ 29881 2737
+ 29887 2728
= 30690 30691
+ 29881 69
+ 2737 1
+ 30693 30694
+ 29887 17
+ 2728 5
+ 30696 30697
= 30695 30698
imp 1376 30699
imp 30692 30700
all 30701
all 30702
all 30703
+ 29927 273
+ 29934 29734
= 30705 30706
+ 29927 69
+ 30708 2654
+ 29934 17
+ 29734 5
+ 30710 30711
= 30709 30712
imp 1376 30713
imp 30707 30714
all 30715
all 30716
all 30717
all 30718
+ 29973 273
+ 29978 283
= 30720 30721
+ 29973 69
+ 30723 2654
+ 29978 17
+ 30725 2657
= 30724 30726
imp 1376 30727
imp 30722 30728
all 30729
all 30730
all 30731
all 30732
all 30733
+ 30015 273
= 30735 2651
+ 30015 69
+ 30737 2654
= 30738 2658
imp 1376 30739
imp 30736 30740
all 30741
all 30742
all 30743
all 30744
all 30745
all 30746
spec 2668 2728 10019
spec 30747 2737 30748
spec 30734 951 30749
spec 30719 960 30750
spec 30704 2731 30751
spec 30689 2740 30752
spec 30674 954 30753
spec 30660 963 30754
+ 29734 3763
+ 29739 3776
= 30756 30757
imp 30427 30758
imp 30312 30759
+ 29782 2808
+ 29789 2816
= 30761 30762
imp 30435 30763
imp 30324 30764
all 30765
+ 16369 5808
+ 30767 4611
+ 16761 6230
+ 30769 4624
= 30768 30770
imp 30442 30771
imp 30333 30772
all 30773
all 30774
spec 30354 283 30394
spec 30775 273 30776
spec 30766 5 30777
spec 30760 1 30778
mp 2702 30779 10019
mp 1379 30780 10019
mp 30649 30755 30781
+ 1489 950
+ 30514 30783
+ 1503 936
+ 30519 30785
= 30784 30786
imp 30314 30787
imp 30426 30788
+ 719 960
+ 728 951
= 30790 30791
imp 1408 30792
imp 2702 30793
all 30794
+ 18104 2812
+ 30796 4599
+ 709 5382
+ 30798 4588
= 30797 30799
imp 30334 30800
imp 30312 30801
all 30802
all 30803
spec 30459 262 30501
spec 30804 253 30805
spec 30795 69 30806
spec 30789 17 30807
mp 2705 30808 10019
mp 1399 30809 10019
mp 30646 30782 30810
mp 30513 30643 30811
mp 30177 30812 30508
mp 2744 30510 30813
intro 30814
intro 30815
mp 1379 10019 10019
intro 30817
intro 30818
mp 1401 10019 30819
intro 30820
dne 30821
mp 1379 30816 30822
intro 30823
mp 1399 10019 10019
intro 30825
intro 30826
mp 1401 10019 30827
intro 30828
dne 30829
mp 1399 30824 30830
intro 30831
mp 1402 30832 10019
intro 30833
mp 2705 10019 10019
intro 30835
intro 30836
mp 2707 10019 30837
intro 30838
dne 30839
mp 2705 30834 30840
intro 30841
mp 2702 10019 10019
intro 30843
intro 30844
mp 2707 10019 30845
intro 30846
dne 30847
mp 2702 30842 30848
intro 30849
mp 2708 30850 10019
intro 30851
intro 30852
gen 30853
gen 30854
gen 30855
gen 30856
gen 30857
gen 30858
gen 30859
gen 30860
gen 30861
gen 30862
gen 30863
gen 30864
gen 30865
gen 30866
gen 30867
gen 30868
mp 2765 30174 30869
intro 30870
= 2766 1
refl 1375
law 30873
= 1 1378
subst 30875 1375 18 10019 30874
subst 30872 1375 1375 30874 30876
refl 18
law 30878
subst 30872 18 1375 30877 30879
intro 30880
gen 30881
gen 30882
gen 30883
gen 30884
mp 2699 30871 30885
intro 30886
+ 439 405
+ 422 390
= 30888 30889
+ 402 422
+ 387 439
= 30891 30892
+ 2141 2159
+ 2146 2153
= 30894 30895
+ 2153 1
+ 2159 2147
= 30897 30898
+ 2141 1
= 30900 2148
imp 30899 30901
imp 30896 30902
* 253 283
+ 30904 2145
+ 1498 30905
* 262 283
+ 30907 2152
+ 1490 30908
= 30906 30909
+ 30908 1
+ 30905 5
= 30911 30912
+ 1498 1
+ 1490 5
= 30914 30915
imp 30913 30916
imp 30910 30917
all 30918
+ 1486 1496
+ 30920 17
+ 1515 1511
+ 1506 30907
+ 30922 30923
= 30921 30924
+ 30923 1
= 30926 18
+ 30920 1
+ 30922 5
= 30928 30929
imp 30927 30930
imp 30925 30931
all 30932
all 30933
+ 1487 17
+ 1495 69
= 30935 30936
+ 1487 1
+ 1495 5
= 30938 30939
imp 1376 30940
imp 30937 30941
all 30942
all 30943
all 30944
+ 712 1485
+ 30946 17
= 30947 1373
+ 30946 1
= 30949 1378
imp 1376 30950
imp 30948 30951
all 30952
all 30953
all 30954
all 30955
spec 1386 402 10019
spec 30956 387 30957
spec 30945 439 30958
spec 30934 422 30959
spec 30919 390 30960
spec 30903 405 30961
+ 262 253
= 1392 30963
+ 1497 418
+ 2158 435
+ 30965 30966
+ 2145 944
+ 2152 404
+ 30968 30969
= 30967 30970
imp 30964 30971
+ 540 262
= 29675 30973
+ 945 419
+ 937 436
= 30975 30976
imp 30974 30977
all 30978
+ 538 540
= 29170 30980
+ 56 944
+ 24934 30982
+ 935 57
+ 24930 30984
= 30983 30985
imp 30981 30986
all 30987
all 30988
+ 951 2671
+ 960 2673
= 30990 30991
imp 1405 30992
all 30993
all 30994
all 30995
+ 187 17
= 30997 1373
+ 2806 389
+ 30999 2671
+ 403 2815
+ 31001 2673
= 31000 31002
imp 30998 31003
all 31004
all 31005
all 31006
all 31007
spec 2681 262 10019
spec 31008 253 31009
spec 30996 283 31010
spec 30989 273 31011
spec 30979 69 31012
spec 30972 17 31013
mp 2652 31014 10019
mp 30893 30962 31015
+ 1454 405
+ 1445 390
= 31017 31018
+ 439 1445
+ 422 1454
= 31020 31021
* 273 283
+ 1427 31023
+ 2153 31024
* 273 253
+ 31026 1452
+ 2159 31027
= 31025 31028
+ 31027 1
+ 31024 2147
= 31030 31031
imp 31032 30899
imp 31029 31033
* 273 262
* 283 253
+ 31035 31036
+ 30908 31037
* 283 262
+ 31039 31026
+ 30905 31040
= 31038 31041
+ 31040 1
+ 31037 5
= 31043 31044
imp 31045 30913
imp 31042 31046
all 31047
+ 30923 17
* 262 253
+ 31050 1488
* 253 540
+ 31052 31039
+ 31051 31053
= 31049 31054
+ 31053 1
= 31056 18
+ 31051 5
= 30926 31058
imp 31057 31059
imp 31055 31060
all 31061
all 31062
+ 1507 17
+ 1516 69
= 31064 31065
+ 1507 1
+ 1516 5
= 31067 31068
imp 1376 31069
imp 31066 31070
all 31071
all 31072
all 31073
+ 625 1505
+ 31075 17
= 31076 1373
+ 31075 1
= 31078 1378
imp 1376 31079
imp 31077 31080
all 31081
all 31082
all 31083
all 31084
spec 1386 439 10019
spec 31085 422 31086
spec 31074 1454 31087
spec 31063 1445 31088
spec 31048 390 31089
spec 31034 405 31090
= 31025 1
+ 1444 1452
+ 1443 31093
+ 1453 31094
= 1 31028
= 31028 1
+ 1453 1452
+ 1445 31098
+ 1452 31026
+ 31024 31100
= 31101 1
+ 1453 31093
+ 1443 31103
+ 1452 1
+ 1427 31105
+ 1427 1
+ 1452 31107
= 31106 31108
+ 31035 8
+ 31035 1
+ 5 31111
= 31110 31112
all 31113
spec 34 1443 10019
spec 31114 1453 31115
spec 31109 31093 31116
+ 1444 31098
+ 1443 31118
+ 31023 31100
+ 1427 31120
= 31121 31107
+ 31023 31105
+ 31023 1
+ 1452 31124
= 31123 31125
+ 31036 8
+ 31036 1
+ 5 31128
= 31127 31129
all 31130
spec 34 1444 10019
spec 31131 1453 31132
spec 31126 1452 31133
refl 31119
law 31135
subst 31122 31118 31103 31134 31136
+ 31024 1
+ 1427 31124
= 31138 31139
+ 31035 5
+ 31141 1
= 31142 31110
all 31143
spec 23 1443 10019
spec 31144 1444 31145
spec 31140 31098 31146
subst 31102 31119 31104 31137 31147
subst 31102 31104 31095 31117 31148
+ 1445 1454
+ 31024 31027
= 31151 31138
+ 31026 1
+ 1 31026
= 31153 31154
spec 15 1452 10019
spec 31155 1453 31156
refl 31150
law 31158
subst 31152 1454 31098 31157 31159
+ 1 31027
= 31028 31161
= 2159 1
+ 1444 1443
+ 1 31023
= 31124 31165
spec 15 1444 10019
spec 31166 1443 31167
+ 1444 421
+ 31023 385
= 31170 31124
= 435 1456
spec 53 283 10019
spec 31172 17 31173
refl 31169
law 31175
subst 31171 421 1443 31174 31176
+ 1 385
= 2159 31178
= 404 1437
spec 53 273 10019
spec 31180 69 31181
refl 422
law 31183
subst 31179 420 1444 31182 31184
subst 31163 31169 31164 31177 31185
subst 31163 31164 1445 31168 31186
refl 31021
law 31188
subst 31162 422 1445 31187 31189
subst 31097 31150 31099 31160 31190
subst 31097 31099 31095 31149 31191
subst 31096 31021 31095 31192 31189
+ 31098 1445
+ 31100 31024
= 31195 1
+ 1452 1445
+ 1453 31197
+ 31026 31024
+ 1452 31199
= 31200 31105
= 31199 1
+ 1452 1444
+ 1443 31203
+ 31026 31023
+ 1427 31205
= 31206 31107
spec 31155 1444 31156
refl 31204
law 31209
subst 31207 31203 31093 31208 31210
+ 31026 31107
+ 1427 31153
= 31212 31213
+ 31039 8
+ 31039 1
+ 5 31216
= 31215 31217
all 31218
spec 34 1452 10019
spec 31219 1443 31220
spec 31214 1444 31221
subst 31202 31204 31094 31211 31222
refl 31198
law 31224
subst 31201 31197 31094 31223 31225
+ 31100 1
+ 1452 31153
= 31227 31228
+ 31026 5
+ 31230 1
+ 31026 8
= 31231 31232
all 31233
spec 23 1453 10019
spec 31234 1452 31235
spec 31229 1445 31236
subst 31196 31198 31095 31226 31237
+ 1 31024
= 31025 31239
= 2153 1
+ 1452 438
+ 31026 437
= 31243 31153
spec 31180 17 31181
refl 31242
law 31246
subst 31244 438 1453 31245 31247
+ 1 437
= 2153 31249
spec 31172 69 31173
refl 439
law 31252
subst 31250 437 1452 31251 31253
subst 31241 31242 1454 31248 31254
subst 31241 1454 31098 31157 31255
refl 31020
law 31257
subst 31240 439 31098 31256 31258
subst 31092 31194 31095 31238 31259
subst 31092 31095 31021 31193 31260
mp 31022 31091 31261
+ 1431 405
+ 1439 390
= 31263 31264
+ 1454 1439
+ 1445 1431
= 31266 31267
+ 1447 1443
+ 31027 31269
+ 1435 1429
+ 31024 31271
= 31270 31272
+ 31271 1
+ 31269 2147
= 31274 31275
imp 31276 31032
imp 31273 31277
+ 31040 1428
+ 31037 1436
= 31279 31280
+ 1436 1
+ 1428 5
= 31282 31283
imp 31284 31045
imp 31281 31285
all 31286
+ 31053 17
* 283 540
* 253 262
+ 31289 31290
* 273 540
+ 31292 1434
+ 31291 31293
= 31288 31294
+ 31293 1
= 31296 18
+ 31291 5
= 31056 31298
imp 31297 31299
imp 31295 31300
all 31301
all 31302
* 262 538
+ 31304 31052
+ 31305 17
* 253 538
* 262 540
+ 31307 31308
+ 31309 69
= 31306 31310
+ 31305 1
+ 31309 5
= 31312 31313
imp 1376 31314
imp 31311 31315
all 31316
all 31317
all 31318
+ 628 31304
+ 31320 17
= 31321 1373
+ 31320 1
= 31323 1378
imp 1376 31324
imp 31322 31325
all 31326
all 31327
all 31328
all 31329
spec 1386 1454 10019
spec 31330 1445 31331
spec 31319 1431 31332
spec 31303 1439 31333
spec 31287 390 31334
spec 31278 405 31335
= 1378 2766
+ 31026 2670
+ 1447 57
+ 31338 31339
+ 1427 389
+ 1435 46
+ 31341 31342
= 31340 31343
imp 31337 31344
+ 283 273
= 2656 31346
+ 56 389
+ 2111 31348
+ 403 57
+ 2107 31350
= 31349 31351
imp 31347 31352
all 31353
all 31354
+ 436 2671
+ 419 2673
= 31356 31357
imp 1399 31358
all 31359
all 31360
all 31361
= 29134 1373
+ 935 389
+ 31364 2671
+ 403 944
+ 31366 2673
= 31365 31367
imp 31363 31368
all 31369
all 31370
all 31371
all 31372
spec 2681 69 10019
spec 31373 17 31374
spec 31362 5 31375
spec 31355 1 31376
spec 2677 283 31377
spec 31345 273 31378
mp 1376 31379 10019
mp 31268 31336 31380
+ 31271 2142
= 31382 1
+ 1438 1429
+ 1437 31384
+ 1430 31385
= 1 31275
= 31275 1
+ 1430 1429
+ 1439 31389
+ 1429 1435
+ 31269 31391
= 31392 1
+ 1430 31384
+ 1437 31394
+ 1429 1
+ 1447 31396
+ 1447 1
+ 1429 31398
= 31397 31399
+ 1426 8
+ 1426 1
+ 5 31402
= 31401 31403
all 31404
spec 34 1437 10019
spec 31405 1430 31406
spec 31400 31384 31407
+ 1438 31389
+ 1437 31409
+ 1443 31391
+ 1447 31411
= 31412 31398
+ 1443 31396
+ 1443 1
+ 1429 31415
= 31414 31416
+ 1427 8
+ 5 31107
= 31418 31419
all 31420
spec 34 1438 10019
spec 31421 1430 31422
spec 31417 1429 31423
refl 31410
law 31425
subst 31413 31409 31394 31424 31426
+ 31269 1
+ 1447 31415
= 31428 31429
+ 1426 5
+ 31431 1
= 31432 31401
all 31433
spec 23 1437 10019
spec 31434 1438 31435
spec 31430 31389 31436
subst 31393 31410 31395 31427 31437
subst 31393 31395 31386 31408 31438
= 31275 31428
= 2147 1
+ 1435 1
+ 1 1435
= 31442 31443
spec 15 1429 10019
spec 31444 1430 31445
+ 1429 389
+ 1435 388
= 31448 31442
spec 31180 1 31181
refl 31447
law 31451
subst 31449 389 1430 31450 31452
+ 1 388
= 2147 31454
spec 31172 5 31173
refl 390
law 31457
subst 31455 388 1429 31456 31458
subst 31441 31447 1431 31453 31459
subst 31441 1431 31389 31446 31460
refl 31264
law 31462
subst 31440 390 31389 31461 31463
subst 31388 31390 31386 31439 31464
subst 31387 31264 31386 31465 31463
+ 31389 1439
+ 31391 31269
= 31468 1
+ 1429 1439
+ 1430 31470
+ 1435 31269
+ 1429 31472
= 31473 31396
= 31472 1
+ 1429 1438
+ 1437 31476
+ 1435 1443
+ 1447 31478
= 31479 31398
spec 31444 1438 31445
refl 31477
law 31482
subst 31480 31476 31384 31481 31483
+ 1435 31398
+ 1447 31442
= 31485 31486
+ 1434 8
+ 1434 1
+ 5 31489
= 31488 31490
all 31491
spec 34 1429 10019
spec 31492 1437 31493
spec 31487 1438 31494
subst 31475 31477 31385 31484 31495
refl 31471
law 31497
subst 31474 31470 31385 31496 31498
+ 31391 1
+ 1429 31442
= 31500 31501
+ 1435 5
+ 31503 1
+ 1435 8
= 31504 31505
all 31506
spec 23 1430 10019
spec 31507 1429 31508
spec 31502 1439 31509
subst 31469 31471 31386 31499 31510
+ 31389 405
+ 31391 2142
= 31513 31500
= 2142 1
+ 1438 1437
+ 1 1443
= 31415 31517
spec 15 1438 10019
spec 31518 1437 31519
+ 1438 404
+ 1443 417
= 31522 31415
spec 31172 1 31173
refl 31521
law 31525
subst 31523 404 1437 31524 31526
+ 1 417
= 2142 31528
spec 31180 5 31181
refl 405
law 31531
subst 31529 403 1438 31530 31532
subst 31515 31521 31516 31527 31533
subst 31515 31516 1439 31520 31534
refl 31512
law 31536
subst 31514 405 1439 31535 31537
+ 1 2142
= 31382 31539
refl 31263
law 31541
subst 31540 1431 31389 31446 31542
subst 31383 31512 31467 31538 31543
subst 31383 31467 31386 31511 31544
subst 31383 31386 31264 31466 31545
mp 31265 31381 31546
mp 31019 31262 31547
mp 30890 31016 31548
intro 31549
intro 31550
gen 31551
gen 31552
gen 31553
gen 31554
gen 31555
gen 31556
gen 31557
gen 31558
mp 2693 30887 31559
intro 31560
+ 2147 1692
= 31562 1
* 1372 5
* 1373 1
+ 31564 31565
* 1398 17
* 31346 5
+ 31567 31568
= 31569 1
* 1373 5
+ 31571 31565
* 31346 17
+ 31573 31568
= 31574 1
* 1372 1
+ 31571 31576
* 1398 5
+ 31573 31578
= 31579 1
* 1 17
* 5 69
+ 31582 1438
+ 1437 31583
+ 31581 31584
+ 2142 1701
= 1 31586
= 31586 1
+ 31581 31582
+ 1439 31589
+ 31582 1453
+ 31269 31591
= 31592 1
+ 31581 31583
+ 1437 31594
+ 31582 1
+ 1447 31596
+ 31582 31398
= 31597 31598
spec 31405 31581 31406
spec 31599 31583 31600
+ 1438 31589
+ 1437 31602
+ 1443 31591
+ 1447 31604
= 31605 31398
= 31604 1
+ 1438 31582
+ 31581 31608
+ 1443 1453
+ 31582 31610
= 31611 31596
spec 31518 31582 31519
refl 31609
law 31614
subst 31612 31608 31583 31613 31615
+ 1443 31596
+ 31582 31415
= 31617 31618
spec 31421 31581 31422
spec 31619 31582 31620
subst 31607 31609 31594 31616 31621
refl 31603
law 31623
subst 31606 31602 31594 31622 31624
spec 31430 31589 31436
subst 31593 31603 31595 31625 31626
subst 31593 31595 31585 31601 31627
+ 1439 2673
+ 31269 1701
= 31630 31428
= 1701 1
+ 31582 31581
+ 1453 1
+ 1 1453
= 31634 31635
spec 15 31582 10019
spec 31636 31581 31637
+ 31582 57
+ 1453 1700
= 31640 31634
* 1 69
= 2670 31642
spec 53 17 10019
spec 31643 1 31644
refl 31639
law 31646
subst 31641 57 31581 31645 31647
+ 1 1700
= 1701 31649
= 389 1430
spec 53 69 10019
spec 31651 5 31652
refl 2673
law 31654
subst 31650 1700 31582 31653 31655
subst 31632 31639 31633 31648 31656
subst 31632 31633 31589 31638 31657
refl 31629
law 31659
subst 31631 2673 31589 31658 31660
+ 1 1701
= 31586 31662
refl 2674
law 31664
subst 31663 405 1439 31535 31665
subst 31588 31629 31590 31661 31666
subst 31588 31590 31585 31628 31667
subst 31587 2674 31585 31668 31665
+ 31581 1437
+ 31583 31670
+ 1453 1443
+ 31582 1447
+ 31672 31673
= 31674 1
+ 31581 1439
+ 31582 31676
+ 31582 31269
+ 1453 31678
= 31679 1
+ 31582 1439
+ 31581 31681
+ 1453 31269
+ 31582 31683
= 31684 31596
+ 1453 31398
+ 1447 31634
= 31686 31687
+ 1452 8
+ 5 31105
= 31689 31690
all 31691
spec 34 31582 10019
spec 31692 1437 31693
spec 31688 1438 31694
refl 31682
law 31696
subst 31685 31681 31584 31695 31697
+ 1453 31596
+ 31582 31634
= 31699 31700
spec 31692 31581 31693
spec 31701 1439 31702
subst 31680 31682 31585 31698 31703
+ 1438 31670
+ 31582 31705
+ 1443 31673
+ 1453 31707
= 31708 31634
= 31707 1
+ 31581 31516
+ 1443 1447
+ 31582 31712
= 31713 31596
refl 31711
law 31715
subst 31714 31516 1439 31520 31716
spec 31619 1437 31620
subst 31710 31711 31676 31717 31718
refl 31706
law 31720
subst 31709 31705 31676 31719 31721
+ 31672 1
+ 1453 31415
= 31723 31724
+ 1452 5
+ 31726 1
= 31727 31689
all 31728
spec 23 31582 10019
spec 31729 1438 31730
spec 31725 31670 31731
subst 31675 31706 31677 31722 31732
subst 31675 31677 31585 31704 31733
+ 31583 31576
+ 31672 31578
= 31736 31723
= 31578 1
+ 17 283
* 31739 1
* 2632 5
= 31741 1
+ 57 404
+ 1700 417
= 31744 1
+ 31581 404
+ 31582 417
= 31747 31596
refl 31746
law 31749
subst 31748 404 1437 31524 31750
= 31744 31528
refl 31743
law 31753
subst 31752 57 31581 31645 31754
subst 31745 31746 31670 31751 31755
* 2632 1
+ 2670 435
= 31757 31758
* 1378 1
+ 389 46
= 31760 31761
all 31762
spec 67 17 10019
spec 31763 283 31764
spec 31759 1 31765
subst 31742 31743 31670 31756 31766
= 31578 51
= 29136 29144
spec 15 283 10019
spec 31769 17 31770
refl 31576
law 31772
subst 31768 1372 31739 31771 31773
subst 31738 31740 31670 31767 31774
refl 31735
law 31776
subst 31737 31576 31670 31775 31777
+ 1 31578
= 31579 31779
= 31573 1
+ 69 273
* 31782 5
+ 273 283
* 31784 17
= 31785 1
+ 1700 403
+ 438 421
= 31788 1
+ 31582 403
+ 1453 421
= 31791 31634
refl 31790
law 31793
subst 31792 403 1438 31530 31794
+ 1 421
= 31788 31796
refl 31787
law 31798
subst 31797 1700 31582 31653 31799
subst 31789 31790 31583 31795 31800
* 31784 1
+ 389 404
= 31802 31803
* 2657 1
+ 404 46
= 31805 31806
all 31807
spec 67 69 10019
spec 31808 273 31809
spec 31804 5 31810
subst 31786 31787 31583 31801 31811
= 31573 31581
= 1377 2636
spec 15 273 10019
spec 31814 69 31815
refl 31571
law 31817
subst 31813 1373 31782 31816 31818
subst 31781 31783 31583 31812 31819
refl 31577
law 31821
subst 31780 31571 31583 31820 31822
subst 31580 31735 31671 31778 31823
subst 31580 31671 31585 31734 31824
subst 31580 31585 2674 31669 31825
+ 31573 51
= 31574 31827
= 1 1398
refl 1372
law 31830
subst 31829 1372 1373 10019 31831
refl 31572
law 31833
subst 31828 1373 1372 31832 31834
subst 31575 31577 2674 31826 31835
+ 31581 31568
= 31569 31837
refl 31566
law 31839
subst 31838 1372 1373 10019 31840
subst 31570 31572 2674 31836 31841
+ 1703 1429
+ 1430 31843
+ 31642 31844
= 1 31569
+ 31642 1430
+ 31843 31847
* 17 69
+ 31849 1435
+ 31850 31384
= 31851 1
+ 31642 31389
+ 1703 31853
+ 1438 31391
+ 31849 31855
= 31856 1
+ 1703 31389
+ 31642 31858
+ 31849 31391
+ 1438 31860
+ 1438 1
= 31861 31862
+ 31849 31396
+ 31849 1
+ 1429 31865
= 31864 31866
+ 1444 8
+ 1444 1
+ 5 31869
= 31868 31870
all 31871
spec 34 1703 10019
spec 31872 1430 31873
spec 31867 1429 31874
refl 31859
law 31876
subst 31863 31858 31844 31875 31877
+ 31849 31862
+ 1438 31865
= 31879 31880
spec 31872 31642 31873
spec 31881 31389 31882
subst 31857 31859 31845 31878 31883
+ 1429 31847
+ 1703 31885
+ 1435 31384
+ 31849 31887
= 31888 31865
= 31887 1
+ 31642 1431
+ 1438 31271
= 31892 31862
refl 31891
law 31894
subst 31893 1431 31389 31446 31895
+ 1435 31862
+ 1438 31442
= 31897 31898
spec 31492 31642 31493
spec 31899 1430 31900
subst 31890 31891 31853 31896 31901
refl 31886
law 31903
subst 31889 31885 31853 31902 31904
+ 31850 1
+ 31849 31442
= 31906 31907
+ 1444 5
+ 31909 1
= 31910 31868
all 31911
spec 23 1703 10019
spec 31912 1429 31913
spec 31908 31847 31914
subst 31852 31886 31854 31905 31915
subst 31852 31854 31845 31884 31916
+ 31843 31565
+ 31850 31568
= 31919 31906
= 31568 1
* 31782 1
* 31784 5
= 31923 1
+ 2670 389
+ 403 388
= 31926 1
+ 31642 389
+ 1438 388
= 31929 31862
refl 31928
law 31931
subst 31930 389 1430 31450 31932
= 31926 31454
spec 31651 1 31652
refl 31925
law 31936
subst 31934 2670 31642 31935 31937
subst 31927 31928 31847 31933 31938
spec 31804 1 31810
subst 31924 31925 31847 31939 31940
= 31568 51
refl 31565
law 31943
subst 31942 1373 31782 31816 31944
subst 31921 31922 31847 31941 31945
refl 31918
law 31947
subst 31920 31565 31847 31946 31948
+ 1 31568
= 31569 31950
= 31567 1
* 31739 5
* 2632 17
= 31954 1
+ 56 388
+ 1650 401
= 31957 1
+ 1703 388
+ 31849 401
= 31960 31865
refl 31959
law 31962
subst 31961 388 1429 31456 31963
+ 1 401
= 31957 31965
spec 31643 5 31644
refl 31956
law 31968
subst 31966 56 1703 31967 31969
subst 31958 31959 31843 31964 31970
spec 31759 5 31765
subst 31955 31956 31843 31971 31972
= 31567 31581
refl 31564
law 31975
subst 31974 1372 31739 31771 31976
subst 31952 31953 31843 31973 31977
subst 31951 31564 31843 31978 31840
subst 31570 31918 31848 31949 31979
subst 31570 31848 31845 31917 31980
subst 31846 31566 31845 31981 31840
+ 31642 1703
+ 31389 31983
+ 1438 31849
+ 31391 31985
= 31986 1
+ 31642 31843
+ 1430 31988
+ 1429 31862
+ 1438 31396
= 31990 31991
+ 5 31442
= 31505 31993
all 31994
spec 34 1430 10019
spec 31995 31642 31996
spec 31992 31843 31997
+ 1429 31983
+ 1430 31999
+ 1435 31985
+ 1429 32001
= 32002 31396
= 32001 1
+ 1429 1703
+ 31642 32005
+ 1435 31849
+ 1438 32007
= 32008 31862
spec 31444 1703 31445
refl 32006
law 32011
subst 32009 32005 31843 32010 32012
spec 31899 1703 31900
subst 32004 32006 31988 32013 32014
refl 32000
law 32016
subst 32003 31999 31988 32015 32017
spec 31502 31983 31509
subst 31987 32000 31989 32018 32019
subst 31987 31989 31845 31998 32020
+ 31389 2671
+ 31391 1692
= 32023 31500
= 1692 1
+ 1703 31642
+ 1 31849
= 31865 32027
spec 15 1703 10019
spec 32028 31642 32029
+ 1703 2670
+ 31849 403
= 32032 31865
refl 32031
law 32034
subst 32033 2670 31642 31935 32035
+ 1 403
= 1692 32037
refl 2671
law 32039
subst 32038 56 1703 31967 32040
subst 32025 32031 32026 32036 32041
subst 32025 32026 31983 32030 32042
refl 32022
law 32044
subst 32024 2671 31983 32043 32045
+ 1 1692
= 31562 32047
refl 2672
law 32049
subst 32048 390 31389 31461 32050
subst 31563 32022 31984 32046 32051
subst 31563 31984 31845 32021 32052
subst 31563 31845 31566 31982 32053
subst 31563 31566 2674 31842 32054
intro 32055
gen 32056
gen 32057
gen 32058
gen 32059
gen 32060
gen 32061
mp 2682 31561 32062
intro 32063
+ 540 273
+ 32065 2657
= 32066 1
+ 2650 1375
+ 1392 1378
= 32069 1
+ 2651 1375
+ 30963 1378
= 32072 1
+ 2651 18
+ 30963 2766
= 32075 1
+ 283 253
+ 17 32077
+ 5 32078
+ 2653 2656
= 1 32080
= 32080 1
+ 5 283
+ 29123 32083
+ 29141 29123
= 32085 1
+ 5 32077
+ 17 32087
+ 69 25
+ 17 1375
= 32089 32090
+ 273 8
+ 5 2654
= 32092 32093
all 32094
spec 34 17 10019
spec 32095 5 32096
spec 32091 32077 32097
+ 253 32083
+ 17 32099
+ 262 29123
+ 69 32101
= 32102 1375
= 32101 1
+ 5 2651
+ 17 30963
= 32106 25
+ 1 262
= 30433 32108
spec 15 253 10019
spec 32109 283 32110
refl 32105
law 32112
subst 32107 2651 32077 32111 32113
+ 262 25
+ 17 30433
= 32115 32116
+ 540 8
+ 5 30313
= 32118 32119
all 32120
spec 34 253 10019
spec 32121 5 32122
spec 32117 283 32123
subst 32104 32105 32087 32114 32124
refl 32100
law 32126
subst 32103 32099 32087 32125 32127
+ 29141 1
+ 69 30433
= 32129 32130
+ 1378 1
= 32132 32092
all 32133
spec 23 17 10019
spec 32134 253 32135
spec 32131 32083 32136
subst 32086 32100 32088 32128 32137
subst 32086 32088 32079 32098 32138
+ 29123 2657
+ 29141 2656
= 32141 32129
spec 31769 5 31770
refl 32140
law 32144
subst 32142 2657 32083 32143 32145
+ 1 2656
= 32080 32147
spec 32109 17 32110
refl 2658
law 32150
subst 32148 2656 29123 32149 32151
subst 32082 32140 32084 32146 32152
subst 32082 32084 32079 32139 32153
subst 32081 2658 32079 32154 32151
+ 32077 2624
+ 253 262
+ 32157 2767
= 32158 1
+ 5 29123
+ 283 32160
+ 17 29141
+ 253 32162
= 32163 1
+ 283 29123
+ 5 32165
+ 253 29141
+ 17 32167
= 32168 25
+ 253 1375
+ 69 29136
= 32170 32171
+ 262 8
+ 5 30433
= 32173 32174
all 32175
spec 34 283 10019
spec 32176 17 32177
spec 32172 253 32178
refl 32166
law 32180
subst 32169 32165 32078 32179 32181
+ 253 25
+ 17 29136
= 32183 32184
spec 32176 5 32177
spec 32185 29123 32186
subst 32164 32166 32079 32182 32187
+ 253 2624
+ 283 32189
+ 262 2767
+ 253 32191
= 32192 29136
= 32191 1
+ 5 2656
+ 17 2653
= 32196 25
refl 32195
law 32198
subst 32197 2656 29123 32149 32199
spec 32117 17 32123
subst 32194 32195 32160 32200 32201
refl 32190
law 32203
subst 32193 32189 32160 32202 32204
+ 32157 1
+ 253 30433
= 32206 32207
+ 262 5
+ 32209 1
= 32210 32173
all 32211
spec 23 283 10019
spec 32212 253 32213
spec 32208 2624 32214
subst 32159 32190 32161 32205 32215
subst 32159 32161 32079 32188 32216
+ 32077 18
+ 32157 2766
= 32219 32206
= 1375 2625
spec 15 17 10019
spec 32221 5 32222
refl 32218
law 32224
subst 32220 18 2624 32223 32225
+ 1 2766
= 32075 32227
refl 32074
law 32229
subst 32228 2651 32077 32111 32230
subst 32076 32218 32156 32226 32231
subst 32076 32156 32079 32217 32232
subst 32076 32079 2658 32155 32233
+ 30963 1
= 32235 32075
subst 32236 18 1375 30876 32230
subst 32073 32074 2658 32234 32237
+ 1 1378
= 32239 32072
= 1 1392
refl 2650
law 32242
subst 32241 2650 2651 10019 32243
refl 32071
law 32245
subst 32240 2651 2650 32244 32246
subst 32070 32071 2658 32238 32247
+ 273 262
+ 69 32249
+ 1 32250
= 1 32069
+ 32249 2625
+ 283 540
+ 32254 2635
= 32255 1
+ 1 29141
+ 273 32257
+ 273 540
+ 5 32259
+ 283 32260
= 32261 1
+ 273 29141
+ 1 32263
+ 283 32259
+ 5 32265
= 32266 8
+ 283 2654
+ 273 1377
= 32268 32269
+ 253 8
+ 5 29136
= 32271 32272
all 32273
spec 34 273 10019
spec 32274 69 32275
spec 32270 262 32276
refl 32264
law 32278
subst 32267 32263 32250 32277 32279
+ 283 8
+ 5 1377
= 32281 32282
spec 32274 1 32275
spec 32283 29141 32284
subst 32262 32264 32251 32280 32285
+ 262 2625
+ 273 32287
+ 540 2635
+ 283 32289
= 32290 1377
= 32289 1
+ 1 2653
+ 5 32065
= 32294 8
+ 1 540
= 30313 32296
spec 15 262 10019
spec 32297 69 32298
refl 32293
law 32300
subst 32295 2653 29141 32299 32301
+ 538 8
+ 5 1406
= 32303 32304
all 32305
spec 34 262 10019
spec 32306 1 32307
spec 32120 69 32308
subst 32292 32293 32257 32302 32309
refl 32288
law 32311
subst 32291 32287 32257 32310 32312
+ 32254 1
+ 283 30313
= 32314 32315
+ 30434 1
= 32317 32271
all 32318
spec 23 273 10019
spec 32319 262 32320
spec 32316 2625 32321
subst 32256 32288 32258 32313 32322
subst 32256 32258 32251 32286 32323
+ 32249 1375
+ 32254 1378
= 32326 32314
spec 30160 1 30161
refl 32325
law 32329
subst 32327 1375 2625 32328 32330
= 32069 32239
spec 32297 273 32298
refl 32068
law 32334
subst 32332 2650 32249 32333 32335
subst 32070 32325 32253 32331 32336
subst 32070 32253 32251 32324 32337
subst 32252 32068 32251 32338 32335
+ 29141 29126
+ 32259 32083
= 32341 1
+ 1 32249
+ 69 32343
all 32283
spec 34 69 10019
spec 32345 1 32346
spec 32094 32249 32347
+ 262 29126
+ 69 32349
+ 540 32083
+ 273 32351
= 32352 2654
= 32351 1
+ 1 2650
+ 5 1392
= 32356 8
refl 32355
law 32358
subst 32357 2650 32249 32333 32359
spec 32120 273 32308
subst 32354 32355 32343 32360 32361
refl 32350
law 32363
subst 32353 32349 32343 32362 32364
+ 32259 1
+ 273 30313
= 32366 32367
+ 2657 1
= 32369 32281
all 32370
spec 23 69 10019
spec 32371 262 32372
spec 32368 29126 32373
subst 32342 32350 32344 32365 32374
subst 32342 32344 32251 32348 32375
+ 29141 2654
+ 32259 2657
= 32378 32366
spec 31814 1 31815
refl 32377
law 32381
subst 32379 2654 29126 32380 32382
+ 1 2657
= 32066 32384
refl 2655
law 32386
subst 32385 2653 29141 32299 32387
subst 32067 32377 32340 32383 32388
subst 32067 32340 32251 32376 32389
subst 32067 32251 32068 32339 32390
subst 32067 32068 2658 32248 32391
intro 32392
intro 32393
gen 32394
gen 32395
gen 32396
gen 32397
gen 32398
gen 32399
gen 32400
gen 32401
mp 2669 32064 32402
intro 32403
= 32249 32296
imp 30314 32405
+ 5 540
+ 1 538
= 32407 32408
imp 1408 32409
all 32410
+ 1 535
= 2624 32412
imp 30334 32413
all 32414
all 32415
spec 2630 262 10019
spec 32416 253 32417
spec 32411 69 32418
spec 32406 17 32419
mp 1399 32420 10019
mp 2634 10019 32421
= 31739 29144
imp 30427 32423
+ 5 253
= 32425 32108
imp 30435 32426
all 32427
= 2624 32296
imp 30442 32429
all 32430
all 32431
spec 2630 283 10019
spec 32432 273 32433
spec 32428 5 32434
spec 32424 1 32435
mp 1379 32436 10019
mp 2637 32422 32437
intro 32438
intro 32439
mp 1379 32440 30822
intro 32441
mp 1399 32442 30830
intro 32443
mp 1402 32444 10019
intro 32445
gen 32446
gen 32447
gen 32448
gen 32449
gen 32450
gen 32451
gen 32452
gen 32453
mp 2649 32404 32454
intro 32455
= 2767 1
subst 30872 1375 2625 32328 30876
= 1 2766
subst 32459 18 2624 32223 30879
subst 32457 18 2625 32458 32460
intro 32461
gen 32462
gen 32463
gen 32464
gen 32465
mp 2631 32456 32466
intro 32467
mp 2301 10019 10019
intro 32469
intro 32470
mp 2621 10019 32471
intro 32472
dne 32473
intro 32474
mp 2623 32468 32475
intro 32476
mp 2287 10019 10019
intro 32478
intro 32479
mp 2289 10019 32480
intro 32481
dne 32482
mp 2284 10019 10019
intro 32484
intro 32485
mp 2286 32483 32486
intro 32487
dne 32488
mp 1734 10019 10019
intro 32490
intro 32491
mp 2283 32489 32492
intro 32493
dne 32494
intro 32495
mp 2291 32477 32496
intro 32497
mp 1641 10019 10019
intro 32499
intro 32500
mp 1643 10019 32501
intro 32502
dne 32503
mp 1638 10019 10019
intro 32505
intro 32506
mp 1640 32504 32507
intro 32508
dne 32509
mp 1598 10019 10019
intro 32511
intro 32512
mp 1637 32510 32513
intro 32514
dne 32515
intro 32516
mp 1646 32498 32517
intro 32518
mp 1577 10019 10019
intro 32520
intro 32521
mp 1640 32504 32522
intro 32523
dne 32524
intro 32525
mp 1645 32519 32526
intro 32527
mp 1367 10019 10019
intro 32529
intro 32530
mp 1369 10019 32531
intro 32532
dne 32533
mp 1364 10019 10019
intro 32535
intro 32536
mp 1366 32534 32537
intro 32538
dne 32539
mp 1361 10019 10019
intro 32541
intro 32542
mp 1363 32540 32543
intro 32544
dne 32545
intro 32546
mp 1474 32528 32547
intro 32548
mp 1322 10019 10019
intro 32550
intro 32551
mp 1363 32540 32552
intro 32553
dne 32554
intro 32555
mp 1473 32549 32556
intro 32557
+ 673 31035
+ 32559 31271
+ 2143 32560
= 32561 1
+ 1427 1434
+ 1426 32563
+ 1435 32564
+ 1429 32565
+ 1438 32566
+ 1437 32567
+ 1430 32568
+ 31293 31269
+ 2148 32570
= 1 32571
= 32571 1
+ 1429 1428
+ 1430 32574
+ 1435 1434
+ 1438 32576
+ 1437 32577
+ 32575 32578
+ 1435 32559
+ 1429 32580
+ 1434 31292
+ 1443 32582
+ 1447 32583
+ 32581 32584
= 32585 1
+ 32574 32578
+ 1430 32587
+ 32580 32584
+ 1429 32589
= 32590 31396
= 32589 1
+ 1438 32565
+ 1437 32593
+ 1429 32594
+ 31035 31292
+ 673 32596
+ 1434 32597
+ 1443 32598
+ 1447 32599
+ 1435 32600
= 32601 1
+ 1429 32593
+ 1437 32603
+ 1435 32599
+ 1447 32605
= 32606 31398
+ 1435 31415
+ 1443 31442
= 32608 32609
spec 31492 1438 31493
spec 32610 32565 32611
refl 32604
law 32613
subst 32607 32603 32567 32612 32614
spec 31487 32593 31494
subst 32602 32604 32568 32615 32616
+ 1428 32578
+ 1429 32618
+ 32559 32584
+ 1435 32620
= 32621 31442
= 32620 1
+ 1435 32563
+ 1438 32624
+ 1437 32625
+ 1426 32626
+ 1434 32596
+ 1443 32628
+ 1447 32629
+ 673 32630
= 32631 1
+ 1426 32625
+ 1437 32633
+ 673 32629
+ 1447 32635
= 32636 31398
= 32635 1
+ 1426 32624
+ 1438 32639
+ 673 32628
+ 1443 32641
= 32642 31415
+ 673 31489
+ 673 1
+ 1434 32645
= 32644 32646
* 273 538
+ 32648 8
+ 32648 1
+ 5 32650
= 32649 32651
all 32652
spec 34 1426 10019
spec 32653 1435 32654
spec 32647 32563 32655
refl 32640
law 32657
subst 32643 32639 32565 32656 32658
+ 673 31415
+ 1443 32645
= 32660 32661
spec 32653 1438 32654
spec 32662 32624 32663
subst 32638 32640 32593 32659 32664
refl 32634
law 32666
subst 32637 32633 32593 32665 32667
+ 673 31398
+ 1447 32645
= 32669 32670
spec 32653 1437 32654
spec 32671 32625 32672
subst 32632 32634 32594 32668 32673
+ 1427 32578
+ 1426 32675
+ 31035 32584
+ 673 32677
= 32678 32645
= 32677 1
+ 1427 32577
+ 1437 32681
+ 31035 32583
+ 1447 32683
= 32684 31398
= 32683 1
+ 1427 32576
+ 1438 32687
+ 31035 32582
+ 1443 32689
= 32690 31415
+ 31035 31489
+ 1434 31111
= 32692 32693
+ 31289 8
+ 31289 1
+ 5 32696
= 32695 32697
all 32698
spec 34 1427 10019
spec 32699 1435 32700
spec 32694 1434 32701
refl 32688
law 32703
subst 32691 32687 32624 32702 32704
+ 31035 31415
+ 1443 31111
= 32706 32707
spec 32699 1438 32700
spec 32708 32576 32709
subst 32686 32688 32625 32705 32710
refl 32682
law 32712
subst 32685 32681 32625 32711 32713
+ 31035 31398
+ 1447 31111
= 32715 32716
spec 32699 1437 32700
spec 32717 32577 32718
subst 32680 32682 32626 32714 32719
refl 32676
law 32721
subst 32679 32675 32626 32720 32722
+ 32559 1
+ 673 31111
= 32724 32725
+ 32648 5
+ 32727 1
= 32728 32649
all 32729
spec 23 1426 10019
spec 32730 1427 32731
spec 32726 32578 32732
subst 32623 32676 32627 32723 32733
subst 32623 32627 32594 32674 32734
refl 32619
law 32736
subst 32622 32618 32594 32735 32737
+ 32580 1
+ 1435 32724
= 32739 32740
+ 1434 5
+ 32742 1
= 32743 31488
all 32744
spec 23 1429 10019
spec 32745 1428 32746
spec 32741 32578 32747
subst 32592 32619 32595 32738 32748
subst 32592 32595 32568 32617 32749
refl 32588
law 32751
subst 32591 32587 32568 32750 32752
+ 32581 1
+ 1429 32739
= 32754 32755
spec 31507 32574 31508
spec 32756 32578 32757
subst 32586 32588 32569 32753 32758
+ 32575 1440
+ 32581 32570
= 32761 32754
= 32570 1
+ 32576 1439
+ 32582 31269
= 32765 1
+ 1438 1434
+ 1437 32767
+ 1435 32768
+ 1443 31292
+ 1447 32770
+ 1434 32771
= 32772 1
+ 1435 32767
+ 1437 32774
+ 1434 32770
+ 1447 32776
= 32777 31398
+ 1434 31415
+ 1443 31489
= 32779 32780
+ 31292 8
+ 31292 1
+ 5 32783
= 32782 32784
all 32785
spec 34 1435 10019
spec 32786 1438 32787
spec 32781 1434 32788
refl 32775
law 32790
subst 32778 32774 32577 32789 32791
+ 1434 31398
+ 1447 31489
= 32793 32794
spec 32786 1437 32787
spec 32795 32767 32796
subst 32773 32775 32578 32792 32797
+ 1434 1439
+ 1435 32799
+ 31292 31269
+ 1434 32801
= 32802 31489
= 32801 1
+ 1434 1438
+ 1437 32805
+ 31292 1443
+ 1447 32807
= 32808 31398
+ 1 31292
= 32783 32810
spec 15 1434 10019
spec 32811 1438 32812
refl 32806
law 32814
subst 32809 32805 32767 32813 32815
+ 31292 31398
+ 1447 32783
= 32817 32818
* 283 538
+ 32820 8
+ 32820 1
+ 5 32822
= 32821 32823
all 32824
spec 34 1434 10019
spec 32825 1437 32826
spec 32819 1438 32827
subst 32804 32806 32768 32816 32828
refl 32800
law 32830
subst 32803 32799 32768 32829 32831
+ 32582 1
+ 1434 32783
= 32833 32834
+ 31292 5
+ 32836 1
= 32837 32782
all 32838
spec 23 1435 10019
spec 32839 1434 32840
spec 32835 1439 32841
subst 32766 32800 32769 32832 32842
subst 32766 32769 32578 32798 32843
+ 1 31269
= 32570 32845
spec 32811 1435 32812
refl 1440
law 32848
subst 32846 1436 32576 32847 32849
subst 32763 32764 32578 32844 32850
refl 32760
law 32852
subst 32762 1440 32578 32851 32853
+ 1 32570
= 32571 32855
= 2148 1
+ 1428 31389
+ 32559 31391
= 32859 1
+ 1429 1427
+ 1430 32861
+ 1426 32862
+ 1435 31035
+ 1429 32864
+ 673 32865
= 32866 1
+ 1426 32861
+ 1430 32868
+ 673 32864
+ 1429 32870
= 32871 31396
+ 673 31442
+ 1435 32645
= 32873 32874
spec 32653 1429 32654
spec 32875 1427 32876
refl 32869
law 32878
subst 32872 32868 32574 32877 32879
+ 673 31396
+ 1429 32645
= 32881 32882
spec 32653 1430 32654
spec 32883 32861 32884
subst 32867 32869 32575 32880 32885
+ 1427 31389
+ 1426 32887
+ 31035 31391
+ 673 32889
= 32890 32645
= 32889 1
+ 1427 1429
+ 1430 32893
+ 31035 1435
+ 1429 32895
= 32896 31396
+ 1 31035
= 31111 32898
spec 15 1427 10019
spec 32899 1429 32900
refl 32894
law 32902
subst 32897 32893 32861 32901 32903
+ 31035 31396
+ 1429 31111
= 32905 32906
spec 32699 1430 32700
spec 32907 1429 32908
subst 32892 32894 32862 32904 32909
refl 32888
law 32911
subst 32891 32887 32862 32910 32912
spec 32726 31389 32732
subst 32860 32888 32863 32913 32914
subst 32860 32863 32575 32886 32915
+ 1428 390
+ 32559 2147
= 32918 32724
refl 32917
law 32920
subst 32919 390 31389 31461 32921
+ 1 2147
= 2148 32923
= 2146 1
+ 1427 1426
spec 32899 1426 32900
+ 1427 386
+ 31035 961
= 32929 31111
= 944 658
spec 53 262 10019
spec 32931 17 32932
refl 32928
law 32934
subst 32930 386 1426 32933 32935
+ 1 961
= 2146 32937
= 418 1446
spec 53 253 10019
spec 32939 69 32940
refl 387
law 32942
subst 32938 385 1427 32941 32943
subst 32925 32928 32926 32936 32944
subst 32925 32926 1428 32927 32945
refl 391
law 32947
subst 32924 387 1428 32946 32948
subst 32857 32917 32858 32922 32949
subst 32857 32858 32575 32916 32950
refl 1441
law 32952
subst 32856 391 32575 32951 32953
subst 32573 32760 32579 32854 32954
subst 32573 32579 32569 32759 32955
subst 32572 1441 32569 32956 32953
+ 32578 32575
+ 32584 32581
= 32959 1
+ 1430 32567
+ 1437 32961
spec 31400 32567 31407
+ 32577 32575
+ 1437 32964
+ 32583 32581
+ 1447 32966
= 32967 31398
= 32966 1
+ 1430 32566
+ 1438 32970
spec 31417 32566 31423
+ 32576 32575
+ 1438 32973
+ 32582 32581
+ 1443 32975
= 32976 31415
= 32975 1
+ 1429 32564
+ 1430 32979
+ 1435 32980
+ 1435 32597
+ 1429 32982
+ 1434 32983
= 32984 1
+ 1435 32979
+ 1430 32986
+ 1434 32982
+ 1429 32988
= 32989 31396
+ 1434 31442
+ 1435 31489
= 32991 32992
spec 32786 1429 32787
spec 32993 32564 32994
refl 32987
law 32996
subst 32990 32986 32566 32995 32997
+ 1434 31396
+ 1429 31489
= 32999 33000
spec 32786 1430 32787
spec 33001 32979 33002
subst 32985 32987 32970 32998 33003
+ 1434 32575
+ 1435 33005
+ 31292 32581
+ 1434 33007
= 33008 31489
= 33007 1
+ 1434 32574
+ 1430 33011
+ 31292 32580
+ 1429 33013
= 33014 31396
= 33013 1
+ 1434 1428
+ 1429 33017
+ 31292 32559
+ 1435 33019
= 33020 31442
= 33019 1
+ 1434 1427
+ 1426 33023
+ 31292 31035
+ 673 33025
= 33026 32645
spec 32811 1427 32812
refl 33024
law 33029
subst 33027 33023 32563 33028 33030
+ 31292 32645
+ 673 32783
= 33032 33033
spec 32825 1426 32826
spec 33034 1427 33035
subst 33022 33024 32564 33031 33036
refl 33018
law 33038
subst 33021 33017 32564 33037 33039
+ 31292 31442
+ 1435 32783
= 33041 33042
spec 32825 1429 32826
spec 33043 1428 33044
subst 33016 33018 32979 33040 33045
refl 33012
law 33047
subst 33015 33011 32979 33046 33048
+ 31292 31396
+ 1429 32783
= 33050 33051
spec 32825 1430 32826
spec 33052 32574 33053
subst 33010 33012 32980 33049 33054
refl 33006
law 33056
subst 33009 33005 32980 33055 33057
spec 32835 32575 32841
subst 32978 33006 32981 33058 33059
subst 32978 32981 32970 33004 33060
refl 32974
law 33062
subst 32977 32973 32970 33061 33063
+ 32583 1
+ 1443 32833
= 33065 33066
+ 1427 5
+ 33068 1
= 33069 31418
all 33070
spec 23 1438 10019
spec 33071 32576 33072
spec 33067 32575 33073
subst 32969 32974 32971 33064 33074
subst 32969 32971 32961 32972 33075
refl 32965
law 33077
subst 32968 32964 32961 33076 33078
+ 32584 1
+ 1447 33065
= 33080 33081
spec 31434 32577 31435
spec 33082 32575 33083
subst 32960 32965 32962 33079 33084
subst 32960 32962 32569 32963 33085
+ 32578 1432
+ 32584 32560
= 33088 33080
= 32560 1
= 32560 32724
refl 1432
law 33092
subst 33091 1431 31389 31446 33093
subst 33090 32858 32575 32916 33094
refl 33087
law 33096
subst 33089 1432 32575 33095 33097
+ 1 32560
= 32561 33099
= 2143 1
+ 32576 405
+ 32582 2142
= 33103 32833
refl 33102
law 33105
subst 33104 405 1439 31535 33106
= 2143 31539
= 2141 1
+ 1434 401
+ 31292 400
= 33111 32783
spec 32939 17 32940
refl 33110
law 33114
subst 33112 401 1435 33113 33115
+ 1 400
= 2141 33117
spec 32931 69 32932
refl 402
law 33120
subst 33118 400 1434 33119 33121
subst 33109 33110 1436 33116 33122
subst 33109 1436 32576 32847 33123
refl 406
law 33125
subst 33108 402 32576 33124 33126
subst 33101 33102 32764 33107 33127
subst 33101 32764 32578 32844 33128
refl 1433
law 33130
subst 33100 406 32578 33129 33131
subst 32562 33087 32958 33098 33132
subst 32562 32958 32569 33086 33133
subst 32562 32569 1441 32957 33134
mp 1442 10019 33135
+ 650 1426
+ 31024 33137
+ 33138 31271
+ 2155 33139
= 33140 1
+ 1455 31095
+ 1447 33142
+ 1429 33143
+ 1438 33144
+ 1446 33145
+ 1456 33146
+ 1437 33147
+ 1430 33148
+ 664 1455
+ 31027 33150
+ 33151 31269
+ 2161 33152
= 1 33153
= 33153 1
+ 1447 1445
+ 1429 33156
+ 1446 33157
+ 1430 33158
+ 1455 31098
+ 1438 33160
+ 1456 33161
+ 1437 33162
+ 33159 33163
+ 1426 31024
+ 1435 33165
+ 650 33166
+ 1429 33167
+ 664 31100
+ 1443 33169
+ 1455 33170
+ 1447 33171
+ 33168 33172
= 33173 1
+ 33158 33163
+ 1430 33175
+ 33167 33172
+ 1429 33177
= 33178 31396
= 33177 1
+ 1456 33145
+ 1437 33181
+ 1446 33182
+ 31023 31026
+ 1427 33184
+ 1452 33185
+ 664 33186
+ 1426 33187
+ 1435 33188
+ 1443 33189
+ 1455 33190
+ 1447 33191
+ 650 33192
= 33193 1
+ 1446 33181
+ 1437 33195
+ 650 33191
+ 1447 33197
= 33198 31398
+ 1455 1
+ 650 33200
+ 650 1
+ 1455 33202
= 33201 33203
+ 672 8
+ 672 1
+ 5 33206
= 33205 33207
all 33208
spec 34 1446 10019
spec 33209 1456 33210
spec 33204 33145 33211
refl 33196
law 33213
subst 33199 33195 33147 33212 33214
+ 650 31398
+ 1447 33202
= 33216 33217
spec 33209 1437 33210
spec 33218 33181 33219
subst 33194 33196 33148 33215 33220
+ 33157 33163
+ 1446 33222
+ 33166 33172
+ 650 33224
= 33225 33202
= 33224 1
+ 1438 33143
+ 1456 33228
+ 1437 33229
+ 1429 33230
+ 1443 33188
+ 1455 33232
+ 1447 33233
+ 1435 33234
= 33235 1
+ 1429 33229
+ 1437 33237
+ 1435 33233
+ 1447 33239
= 33240 31398
= 33239 1
+ 1429 33228
+ 1456 33243
+ 1435 33232
+ 1455 33245
= 33246 33200
spec 32610 33143 32611
refl 33244
law 33249
subst 33247 33243 33145 33248 33250
+ 1435 33200
+ 1455 31442
= 33252 33253
spec 31492 1456 31493
spec 33254 33228 33255
subst 33242 33244 33181 33251 33256
refl 33238
law 33258
subst 33241 33237 33181 33257 33259
spec 31487 33229 31494
subst 33236 33238 33182 33260 33261
+ 33156 33163
+ 1429 33263
+ 33165 33172
+ 1435 33265
= 33266 31442
= 33265 1
+ 1438 33142
+ 1456 33269
+ 1437 33270
+ 1447 33271
+ 1443 33187
+ 1455 33273
+ 1447 33274
+ 1426 33275
= 33276 1
+ 1447 33270
+ 1437 33278
+ 1426 33274
+ 1447 33280
= 33281 31398
= 33280 1
+ 1447 33269
+ 1456 33284
+ 1426 33273
+ 1455 33286
= 33287 33200
+ 1426 31415
+ 1443 31402
= 33289 33290
+ 673 8
+ 5 32645
= 33292 33293
all 33294
spec 34 1447 10019
spec 33295 1438 33296
spec 33291 33142 33297
refl 33285
law 33299
subst 33288 33284 33228 33298 33300
+ 1426 33200
+ 1455 31402
= 33302 33303
spec 33295 1456 33296
spec 33304 33269 33305
subst 33283 33285 33229 33301 33306
refl 33279
law 33308
subst 33282 33278 33229 33307 33309
+ 1426 31398
+ 1447 31402
= 33311 33312
spec 33295 1437 33296
spec 33313 33270 33314
subst 33277 33279 33230 33310 33315
+ 1445 33163
+ 1447 33317
+ 31024 33172
+ 1426 33319
= 33320 31402
= 33319 1
+ 1455 31103
+ 1438 33323
+ 1456 33324
+ 1437 33325
+ 1443 33326
+ 1452 33184
+ 664 33328
+ 1443 33329
+ 1455 33330
+ 1447 33331
+ 1427 33332
= 33333 1
+ 1443 33325
+ 1437 33335
+ 1427 33331
+ 1447 33337
= 33338 31398
= 33337 1
+ 1443 33324
+ 1456 33341
+ 1427 33330
+ 1455 33343
= 33344 33200
= 33343 1
+ 1443 33323
+ 1438 33347
+ 1427 33329
+ 1443 33349
= 33350 31415
= 33349 1
+ 1455 31104
+ 1427 33328
+ 664 33354
+ 664 1
= 33355 33356
refl 33353
law 33358
subst 33357 31104 31095 31117 33359
+ 1427 33356
+ 664 31107
= 33361 33362
spec 31114 1455 31115
spec 33363 31103 33364
subst 33352 33353 33142 33360 33365
refl 33348
law 33367
subst 33351 33347 33142 33366 33368
+ 1427 31415
+ 1443 31107
= 33370 33371
spec 31114 1438 31115
spec 33372 33323 33373
subst 33346 33348 33269 33369 33374
refl 33342
law 33376
subst 33345 33341 33269 33375 33377
+ 1427 33200
+ 1455 31107
= 33379 33380
spec 31114 1456 31115
spec 33381 33324 33382
subst 33340 33342 33270 33378 33383
refl 33336
law 33385
subst 33339 33335 33270 33384 33386
+ 1427 31398
+ 1447 31107
= 33388 33389
spec 31114 1437 31115
spec 33390 33325 33391
subst 33334 33336 33271 33387 33392
+ 1444 33163
+ 1443 33394
+ 31023 33172
+ 1427 33396
= 33397 31107
= 33396 1
+ 1444 33162
+ 1437 33400
+ 31023 33171
+ 1447 33402
= 33403 31398
= 33402 1
+ 1444 33161
+ 1456 33406
+ 31023 33170
+ 1455 33408
= 33409 33200
= 33408 1
+ 1444 33160
+ 1438 33412
+ 31023 33169
+ 1443 33414
= 33415 31415
= 33414 1
+ 1455 31118
+ 664 31120
= 33419 33356
refl 33418
law 33421
subst 33420 31118 31103 31134 33422
+ 31023 33356
+ 664 31124
= 33424 33425
spec 31131 1455 31132
spec 33426 31098 33427
subst 33417 33418 33323 33423 33428
refl 33413
law 33430
subst 33416 33412 33323 33429 33431
+ 31023 31415
+ 1443 31124
= 33433 33434
spec 31131 1438 31132
spec 33435 33160 33436
subst 33411 33413 33324 33432 33437
refl 33407
law 33439
subst 33410 33406 33324 33438 33440
+ 31023 33200
+ 1455 31124
= 33442 33443
spec 31131 1456 31132
spec 33444 33161 33445
subst 33405 33407 33325 33441 33446
refl 33401
law 33448
subst 33404 33400 33325 33447 33449
+ 31023 31398
+ 1447 31124
= 33451 33452
spec 31131 1437 31132
spec 33453 33162 33454
subst 33399 33401 33326 33450 33455
refl 33395
law 33457
subst 33398 33394 33326 33456 33458
spec 31140 33163 31146
subst 33322 33395 33327 33459 33460
subst 33322 33327 33271 33393 33461
refl 33318
law 33463
subst 33321 33317 33271 33462 33464
+ 33165 1
+ 1426 31138
= 33466 33467
+ 673 5
+ 33469 1
= 33470 33292
all 33471
spec 23 1447 10019
spec 33472 1445 33473
spec 33468 33163 33474
subst 33268 33318 33272 33465 33475
subst 33268 33272 33230 33316 33476
refl 33264
law 33478
subst 33267 33263 33230 33477 33479
+ 33166 1
+ 1435 33466
= 33481 33482
spec 32745 33156 32746
spec 33483 33163 33484
subst 33227 33264 33231 33480 33485
subst 33227 33231 33182 33262 33486
refl 33223
law 33488
subst 33226 33222 33182 33487 33489
+ 33167 1
+ 650 33481
= 33491 33492
+ 672 5
+ 33494 1
= 33495 33205
all 33496
spec 23 1446 10019
spec 33497 33157 33498
spec 33493 33163 33499
subst 33180 33223 33183 33490 33500
subst 33180 33183 33148 33221 33501
refl 33176
law 33503
subst 33179 33175 33148 33502 33504
+ 33168 1
+ 1429 33491
= 33506 33507
spec 31507 33158 31508
spec 33508 33163 33509
subst 33174 33176 33149 33505 33510
+ 33159 1459
+ 33168 33152
= 33513 33506
= 33152 1
+ 1456 33160
+ 33516 1439
+ 1455 33169
+ 33518 31269
= 33519 1
+ 1437 33161
+ 1456 33521
+ 1455 31398
+ 1447 33200
= 33523 33524
+ 664 8
+ 5 33356
= 33526 33527
all 33528
spec 34 1456 10019
spec 33529 1437 33530
spec 33525 33161 33531
+ 33160 1439
+ 1456 33533
+ 33169 31269
+ 1455 33535
= 33536 33200
= 33535 1
+ 1438 31098
+ 1437 33539
+ 1455 33540
+ 1443 31100
+ 1447 33542
+ 664 33543
= 33544 1
+ 1455 33539
+ 1437 33546
+ 664 33542
+ 1447 33548
= 33549 31398
+ 664 31415
+ 1443 33356
= 33551 33552
+ 663 8
+ 663 1
+ 5 33555
= 33554 33556
all 33557
spec 34 1455 10019
spec 33558 1438 33559
spec 33553 31098 33560
refl 33547
law 33562
subst 33550 33546 33161 33561 33563
+ 664 31398
+ 1447 33356
= 33565 33566
spec 33558 1437 33559
spec 33567 33539 33568
subst 33545 33547 33521 33564 33569
+ 31098 1439
+ 1455 33571
+ 31100 31269
+ 664 33573
= 33574 33356
= 33573 1
+ 1438 1452
+ 1437 33577
+ 1453 33578
+ 1443 31026
+ 1447 33580
+ 1452 33581
= 33582 1
+ 1453 33577
+ 1437 33584
+ 1452 33580
+ 1447 33586
= 33587 31398
+ 1452 31415
+ 1443 31105
= 33589 33590
+ 5 31153
= 31232 33592
all 33593
spec 34 1453 10019
spec 33594 1438 33595
spec 33591 1452 33596
refl 33585
law 33598
subst 33588 33584 33539 33597 33599
+ 1452 31398
+ 1447 31105
= 33601 33602
spec 33594 1437 33595
spec 33603 33577 33604
subst 33583 33585 33540 33600 33605
+ 1452 1439
+ 1453 33607
+ 31026 31269
+ 1452 33609
= 33610 31105
= 33609 1
+ 1452 1438
+ 1437 33613
+ 31026 1443
+ 1447 33615
= 33616 31398
spec 31155 1438 31156
refl 33614
law 33619
subst 33617 33613 33577 33618 33620
+ 31026 31398
+ 1447 31153
= 33622 33623
spec 31219 1437 31220
spec 33624 1438 33625
subst 33612 33614 33578 33621 33626
refl 33608
law 33628
subst 33611 33607 33578 33627 33629
spec 31229 1439 31236
subst 33576 33608 33579 33630 33631
subst 33576 33579 33540 33606 33632
refl 33572
law 33634
subst 33575 33571 33540 33633 33635
+ 33169 1
+ 664 31227
= 33637 33638
+ 663 5
+ 33640 1
= 33641 33554
all 33642
spec 23 1455 10019
spec 33643 31098 33644
spec 33639 1439 33645
subst 33538 33572 33541 33636 33646
subst 33538 33541 33521 33570 33647
refl 33534
law 33649
subst 33537 33533 33521 33648 33650
+ 33518 1
+ 1455 33637
= 33652 33653
+ 664 5
+ 33655 1
= 33656 33526
all 33657
spec 23 1456 10019
spec 33658 33160 33659
spec 33654 1439 33660
subst 33520 33534 33522 33651 33661
subst 33520 33522 33163 33532 33662
= 33152 32845
= 33151 1
+ 1456 1455
+ 31098 33666
+ 1455 664
+ 31100 33668
= 33669 1
+ 1455 1452
+ 1456 33671
+ 1453 33672
+ 664 31026
+ 1455 33674
+ 1452 33675
= 33676 1
+ 1453 33671
+ 1456 33678
+ 1452 33674
+ 1455 33680
= 33681 33200
+ 1452 33356
+ 664 31105
= 33683 33684
spec 33594 1455 33595
spec 33685 1452 33686
refl 33679
law 33688
subst 33682 33678 33160 33687 33689
+ 1452 33200
+ 1455 31105
= 33691 33692
spec 33594 1456 33595
spec 33693 33671 33694
subst 33677 33679 33516 33690 33695
+ 1452 33666
+ 1453 33697
+ 31026 33668
+ 1452 33699
= 33700 31105
= 33699 1
+ 1452 1455
+ 1456 33703
+ 31026 664
+ 1455 33705
= 33706 33200
spec 31155 1455 31156
refl 33704
law 33709
subst 33707 33703 33671 33708 33710
+ 31026 33200
+ 1455 31153
= 33712 33713
spec 31219 1456 31220
spec 33714 1455 33715
subst 33702 33704 33672 33711 33716
refl 33698
law 33718
subst 33701 33697 33672 33717 33719
spec 31229 33666 31236
subst 33670 33698 33673 33720 33721
subst 33670 33673 33516 33696 33722
+ 31098 1457
+ 31100 33150
= 33725 31227
+ 1 664
= 33356 33727
spec 15 1455 10019
spec 33728 1456 33729
refl 33724
law 33731
subst 33726 1457 33666 33730 33732
+ 1 33150
= 33151 33734
refl 1458
law 33736
subst 33735 1454 31098 31157 33737
subst 33665 33724 33667 33733 33738
subst 33665 33667 33516 33723 33739
refl 1459
law 33741
subst 33664 1458 33516 33740 33742
subst 33515 33517 33163 33663 33743
refl 33512
law 33745
subst 33514 1459 33163 33744 33746
+ 1 33152
= 33153 33748
= 2161 1
+ 1446 33156
+ 33751 31389
+ 650 33165
+ 33753 31391
= 33754 1
+ 1430 33157
+ 1446 33756
+ 650 31396
+ 1429 33202
= 33758 33759
spec 33209 1430 33210
spec 33760 33157 33761
+ 33156 31389
+ 1446 33763
+ 33165 31391
+ 650 33765
= 33766 33202
= 33765 1
+ 1429 1445
+ 1430 33769
+ 1447 33770
+ 1435 31024
+ 1429 33772
+ 1426 33773
= 33774 1
+ 1447 33769
+ 1430 33776
+ 1426 33772
+ 1429 33778
= 33779 31396
+ 1426 31442
+ 1435 31402
= 33781 33782
spec 33295 1429 33296
spec 33783 1445 33784
refl 33777
law 33786
subst 33780 33776 33157 33785 33787
+ 1426 31396
+ 1429 31402
= 33789 33790
spec 33295 1430 33296
spec 33791 33769 33792
subst 33775 33777 33756 33788 33793
+ 1445 31389
+ 1447 33795
+ 31024 31391
+ 1426 33797
= 33798 31402
= 33797 1
+ 1429 1444
+ 1430 33801
+ 1443 33802
+ 1435 31023
+ 1429 33804
+ 1427 33805
= 33806 1
+ 1443 33801
+ 1430 33808
+ 1427 33804
+ 1429 33810
= 33811 31396
+ 1427 31442
+ 1435 31107
= 33813 33814
spec 31114 1429 31115
spec 33815 1444 33816
refl 33809
law 33818
subst 33812 33808 33769 33817 33819
+ 1427 31396
+ 1429 31107
= 33821 33822
spec 31114 1430 31115
spec 33823 33801 33824
subst 33807 33809 33770 33820 33825
+ 1444 31389
+ 1443 33827
+ 31023 31391
+ 1427 33829
= 33830 31107
= 33829 1
+ 1444 1429
+ 1430 33833
+ 31023 1435
+ 1429 33835
= 33836 31396
spec 31166 1429 31167
refl 33834
law 33839
subst 33837 33833 33801 33838 33840
+ 31023 31396
+ 1429 31124
= 33842 33843
spec 31131 1430 31132
spec 33844 1429 33845
subst 33832 33834 33802 33841 33846
refl 33828
law 33848
subst 33831 33827 33802 33847 33849
spec 31140 31389 31146
subst 33800 33828 33803 33850 33851
subst 33800 33803 33770 33826 33852
refl 33796
law 33854
subst 33799 33795 33770 33853 33855
spec 33468 31389 33474
subst 33768 33796 33771 33856 33857
subst 33768 33771 33756 33794 33858
refl 33764
law 33860
subst 33767 33763 33756 33859 33861
+ 33753 1
+ 650 33466
= 33863 33864
spec 33497 33156 33498
spec 33865 31389 33866
subst 33755 33764 33757 33862 33867
subst 33755 33757 33159 33762 33868
+ 33751 390
+ 33753 2147
= 33871 33863
refl 33870
law 33873
subst 33872 390 31389 31461 33874
= 2161 32923
= 2160 1
+ 1448 1445
+ 33137 1
+ 650 31402
= 33879 33880
spec 33497 1447 33498
spec 33881 1445 33882
+ 1448 422
+ 33137 2159
= 33885 33879
refl 33884
law 33887
subst 33886 422 1445 31187 33888
+ 1 2159
= 2160 33890
= 2157 1
+ 1447 1446
+ 1 1426
= 31402 33894
spec 15 1447 10019
spec 33895 1446 33896
+ 1447 418
+ 1426 935
= 33899 31402
spec 32931 1 32932
refl 33898
law 33902
subst 33900 418 1446 33901 33903
+ 1 935
= 2157 33905
spec 32939 5 32940
refl 419
law 33908
subst 33906 417 1447 33907 33909
subst 33892 33898 33893 33904 33910
subst 33892 33893 1448 33897 33911
refl 423
law 33913
subst 33891 419 1448 33912 33914
subst 33877 33884 33878 33889 33915
subst 33877 33878 33751 33883 33916
refl 424
law 33918
subst 33876 423 33751 33917 33919
subst 33750 33870 33752 33875 33920
subst 33750 33752 33159 33869 33921
refl 1460
law 33923
subst 33749 424 33159 33922 33924
subst 33155 33512 33164 33747 33925
subst 33155 33164 33149 33511 33926
subst 33154 1460 33149 33927 33924
+ 33163 33159
+ 33172 33168
= 33930 1
+ 1430 33147
+ 1437 33932
spec 31400 33147 31407
+ 33162 33159
+ 1437 33935
+ 33171 33168
+ 1447 33937
= 33938 31398
= 33937 1
+ 1430 33146
+ 1456 33941
+ 1455 31396
+ 1429 33200
= 33943 33944
spec 33529 1430 33530
spec 33945 33146 33946
+ 33161 33159
+ 1456 33948
+ 33170 33168
+ 1455 33950
= 33951 33200
= 33950 1
+ 1446 33144
+ 1430 33954
+ 1438 33955
+ 650 33189
+ 1429 33957
+ 1443 33958
= 33959 1
+ 1438 33954
+ 1430 33961
+ 1443 33957
+ 1429 33963
= 33964 31396
+ 1443 33202
+ 650 31415
= 33966 33967
spec 31421 1446 31422
spec 33968 33144 33969
refl 33962
law 33971
subst 33965 33961 33146 33970 33972
spec 31417 33954 31423
subst 33960 33962 33941 33973 33974
+ 33160 33159
+ 1438 33976
+ 33169 33168
+ 1443 33978
= 33979 31415
= 33978 1
+ 1447 31095
+ 1429 33982
+ 1446 33983
+ 1430 33984
+ 1455 33985
+ 1426 33186
+ 1435 33987
+ 650 33988
+ 1429 33989
+ 664 33990
= 33991 1
+ 1455 33984
+ 1430 33993
+ 664 33989
+ 1429 33995
= 33996 31396
= 33995 1
+ 1455 33983
+ 1446 33999
+ 664 33988
+ 650 34001
= 34002 33202
= 34001 1
+ 1455 33982
+ 1429 34005
+ 664 33987
+ 1435 34007
= 34008 31442
+ 664 31402
+ 1426 33356
= 34010 34011
spec 33558 1447 33559
spec 34012 31095 34013
refl 34006
law 34015
subst 34009 34005 33143 34014 34016
+ 664 31442
+ 1435 33356
= 34018 34019
spec 33558 1429 33559
spec 34020 33982 34021
subst 34004 34006 33144 34017 34022
refl 34000
law 34024
subst 34003 33999 33144 34023 34025
+ 664 33202
+ 650 33356
= 34027 34028
spec 33558 1446 33559
spec 34029 33983 34030
subst 33998 34000 33954 34026 34031
refl 33994
law 34033
subst 33997 33993 33954 34032 34034
+ 664 31396
+ 1429 33356
= 34036 34037
spec 33558 1430 33559
spec 34038 33984 34039
subst 33992 33994 33955 34035 34040
+ 31098 33159
+ 1455 34042
+ 31100 33168
+ 664 34044
= 34045 33356
= 34044 1
+ 1447 31094
+ 1429 34048
+ 1446 34049
+ 1430 34050
+ 1453 34051
+ 1426 33185
+ 1435 34053
+ 650 34054
+ 1429 34055
+ 1452 34056
= 34057 1
+ 1453 34050
+ 1430 34059
+ 1452 34055
+ 1429 34061
= 34062 31396
= 34061 1
+ 1453 34049
+ 1446 34065
+ 1452 34054
+ 650 34067
= 34068 33202
= 34067 1
+ 1453 34048
+ 1429 34071
+ 1452 34053
+ 1435 34073
= 34074 31442
+ 1452 31402
+ 1426 31105
= 34076 34077
spec 33594 1447 33595
spec 34078 31094 34079
refl 34072
law 34081
subst 34075 34071 33982 34080 34082
+ 1452 31442
+ 1435 31105
= 34084 34085
spec 33594 1429 33595
spec 34086 34048 34087
subst 34070 34072 33983 34083 34088
refl 34066
law 34090
subst 34069 34065 33983 34089 34091
+ 1452 33202
+ 650 31105
= 34093 34094
spec 33594 1446 33595
spec 34095 34049 34096
subst 34064 34066 33984 34092 34097
refl 34060
law 34099
subst 34063 34059 33984 34098 34100
+ 1452 31396
+ 1429 31105
= 34102 34103
spec 33594 1430 33595
spec 34104 34050 34105
subst 34058 34060 33985 34101 34106
+ 1452 33159
+ 1453 34108
+ 31026 33168
+ 1452 34110
= 34111 31105
= 34110 1
+ 1452 33158
+ 1430 34114
+ 31026 33167
+ 1429 34116
= 34117 31396
= 34116 1
+ 1452 33157
+ 1446 34120
+ 31026 33166
+ 650 34122
= 34123 33202
= 34122 1
+ 1452 33156
+ 1429 34126
+ 31026 33165
+ 1435 34128
= 34129 31442
= 34128 1
+ 1447 31197
+ 1426 31199
= 34133 31402
refl 34132
law 34135
subst 34134 31197 31094 31223 34136
+ 31026 31402
+ 1426 31153
= 34138 34139
spec 31219 1447 31220
spec 34140 1445 34141
subst 34131 34132 34048 34137 34142
refl 34127
law 34144
subst 34130 34126 34048 34143 34145
+ 31026 31442
+ 1435 31153
= 34147 34148
spec 31219 1429 31220
spec 34149 33156 34150
subst 34125 34127 34049 34146 34151
refl 34121
law 34153
subst 34124 34120 34049 34152 34154
+ 31026 33202
+ 650 31153
= 34156 34157
spec 31219 1446 31220
spec 34158 33157 34159
subst 34119 34121 34050 34155 34160
refl 34115
law 34162
subst 34118 34114 34050 34161 34163
+ 31026 31396
+ 1429 31153
= 34165 34166
spec 31219 1430 31220
spec 34167 33158 34168
subst 34113 34115 34051 34164 34169
refl 34109
law 34171
subst 34112 34108 34051 34170 34172
spec 31229 33159 31236
subst 34047 34109 34052 34173 34174
subst 34047 34052 33985 34107 34175
refl 34043
law 34177
subst 34046 34042 33985 34176 34178
spec 33639 33159 33645
subst 33981 34043 33986 34179 34180
subst 33981 33986 33955 34041 34181
refl 33977
law 34183
subst 33980 33976 33955 34182 34184
+ 33170 1
+ 1443 33637
= 34186 34187
spec 33071 33160 33072
spec 34188 33159 34189
subst 33953 33977 33956 34185 34190
subst 33953 33956 33941 33975 34191
refl 33949
law 34193
subst 33952 33948 33941 34192 34194
+ 33171 1
+ 1455 34186
= 34196 34197
spec 33658 33161 33659
spec 34198 33159 34199
subst 33940 33949 33942 34195 34200
subst 33940 33942 33932 33947 34201
refl 33936
law 34203
subst 33939 33935 33932 34202 34204
+ 33172 1
+ 1447 34196
= 34206 34207
spec 31434 33162 31435
spec 34208 33159 34209
subst 33931 33936 33933 34205 34210
subst 33931 33933 33149 33934 34211
+ 33163 1450
+ 33172 33139
= 34214 34206
= 33139 1
+ 33751 1431
+ 33753 31271
= 34218 33863
refl 34217
law 34220
subst 34219 1431 31389 31446 34221
+ 1 31271
= 33139 34223
= 33138 1
+ 1447 1444
+ 1446 34226
+ 1443 34227
+ 1426 31023
+ 650 34229
+ 1427 34230
= 34231 1
+ 1443 34226
+ 1446 34233
+ 1427 34229
+ 650 34235
= 34236 33202
+ 1427 31402
+ 1426 31107
= 34238 34239
spec 31114 1447 31115
spec 34240 1444 34241
refl 34234
law 34243
subst 34237 34233 33156 34242 34244
+ 1427 33202
+ 650 31107
= 34246 34247
spec 31114 1446 31115
spec 34248 34226 34249
subst 34232 34234 33751 34245 34250
+ 1444 1448
+ 1443 34252
+ 31023 33137
+ 1427 34254
= 34255 31107
= 34254 1
+ 1444 1447
+ 1446 34258
+ 31023 1426
+ 650 34260
= 34261 33202
spec 31166 1447 31167
refl 34259
law 34264
subst 34262 34258 34226 34263 34265
+ 31023 33202
+ 650 31124
= 34267 34268
spec 31131 1446 31132
spec 34269 1447 34270
subst 34257 34259 34227 34266 34271
refl 34253
law 34273
subst 34256 34252 34227 34272 34274
spec 31140 1448 31146
subst 34225 34253 34228 34275 34276
subst 34225 34228 33751 34251 34277
refl 1450
law 34279
subst 34224 1449 33751 34278 34280
subst 34216 34217 33752 34222 34281
subst 34216 33752 33159 33869 34282
refl 34213
law 34284
subst 34215 1450 33159 34283 34285
+ 1 33139
= 33140 34287
= 2155 1
+ 33516 405
+ 33518 2142
= 34291 33652
refl 34290
law 34293
subst 34292 405 1439 31535 34294
= 2155 31539
= 2154 1
+ 33666 31098
+ 33668 1
+ 1455 33356
= 34299 34300
spec 33658 1455 33659
spec 34301 31098 34302
+ 33666 439
+ 33668 2153
= 34305 34299
refl 34304
law 34307
subst 34306 439 31098 31256 34308
+ 1 2153
= 2154 34310
= 2151 1
+ 1455 435
+ 664 434
= 34314 33356
spec 32939 1 32940
refl 34313
law 34317
subst 34315 435 1456 34316 34318
+ 1 434
= 2151 34320
spec 32931 5 32932
refl 436
law 34323
subst 34321 434 1455 34322 34324
subst 34312 34313 1457 34319 34325
subst 34312 1457 33666 33730 34326
refl 440
law 34328
subst 34311 436 33666 34327 34329
subst 34297 34304 34298 34309 34330
subst 34297 34298 33516 34303 34331
refl 441
law 34333
subst 34296 440 33516 34332 34334
subst 34289 34290 33517 34295 34335
subst 34289 33517 33163 33663 34336
refl 1451
law 34338
subst 34288 441 33163 34337 34339
subst 33141 34213 33929 34286 34340
subst 33141 33929 33149 34212 34341
subst 33141 33149 1460 33928 34342
mp 1461 33136 34343
intro 34344
gen 34345
gen 34346
gen 34347
gen 34348
gen 34349
gen 34350
gen 34351
gen 34352
mp 1472 32558 34353
intro 34354
+ 533 273
= 29750 34356
imp 30314 34357
imp 29673 34358
imp 1408 29802
imp 2705 34360
all 34361
+ 189 5
= 29849 34363
imp 30334 34364
imp 29749 34365
all 34366
all 34367
+ 184 1
+ 182 5
= 34369 34370
imp 1376 34371
imp 29799 34372
all 34373
all 34374
all 34375
= 29846 1373
+ 87 1
= 34378 1378
imp 1376 34379
imp 34377 34380
all 34381
all 34382
all 34383
all 34384
spec 1386 533 10019
spec 34385 535 34386
spec 34376 262 34387
spec 34368 253 34388
spec 34362 69 34389
spec 34359 17 34390
mp 1390 34391 10019
mp 1399 34392 10019
mp 1405 10019 34393
+ 535 283
= 34395 29675
= 29674 29154
imp 30427 34397
imp 34396 34398
imp 30435 29708
imp 1390 34400
all 34401
= 30997 29672
imp 30442 29752
imp 34403 34404
all 34405
all 34406
+ 189 17
+ 187 69
= 34408 34409
imp 1376 29802
imp 34410 34411
all 34412
all 34413
all 34414
= 29747 1373
imp 1376 29850
imp 34416 34417
all 34418
all 34419
all 34420
all 34421
spec 1386 538 10019
spec 34422 540 34423
spec 34415 283 34424
spec 34407 273 34425
spec 34402 5 34426
spec 34399 1 34427
mp 1393 34428 10019
mp 1379 34429 10019
mp 1408 34394 34430
intro 34431
intro 34432
mp 1379 34433 30822
intro 34434
mp 1399 34435 30830
intro 34436
mp 1402 34437 10019
intro 34438
mp 1393 10019 10019
intro 34440
intro 34441
mp 1395 10019 34442
intro 34443
dne 34444
mp 1393 34439 34445
intro 34446
mp 1390 10019 10019
intro 34448
intro 34449
mp 1395 10019 34450
intro 34451
dne 34452
mp 1390 34447 34453
intro 34454
mp 1396 34455 10019
intro 34456
intro 34457
gen 34458
gen 34459
gen 34460
gen 34461
gen 34462
gen 34463
gen 34464
gen 34465
gen 34466
gen 34467
gen 34468
gen 34469
mp 1425 34355 34470
intro 34471
+ 1377 2766
+ 1378 2766
= 34473 34474
+ 1372 1
= 32317 34476
= 30434 1372
imp 34477 34478
+ 1397 1
= 34480 8
= 1397 5
imp 34481 34482
all 34483
spec 40 1377 10019
spec 34484 1378 34485
spec 34479 2766 34486
mp 34475 34487 10019
intro 34488
+ 30434 1373
= 34490 1
+ 1372 1375
+ 1398 1378
= 34493 1
+ 1373 18
+ 31346 2766
= 34496 1
+ 17 31782
+ 5 34498
+ 1372 1373
= 1 34500
= 34500 1
+ 2635 2767
+ 31739 31782
= 34504 1
+ 273 2767
+ 5 34506
+ 283 31782
+ 17 34508
= 34509 25
= 34508 1
+ 17 1373
+ 69 31346
= 34513 1375
refl 34512
law 34515
subst 34514 1373 31782 31816 34516
+ 283 1375
+ 69 1377
= 34518 34519
spec 32274 17 32275
spec 34520 69 34521
subst 34511 34512 34498 34517 34522
refl 34507
law 34524
subst 34510 34506 34498 34523 34525
+ 31739 1
+ 17 1377
= 34527 34528
+ 29118 1
+ 69 8
= 34530 34531
all 34532
spec 23 5 10019
spec 34533 273 34534
spec 34529 2767 34535
subst 34505 34507 34499 34526 34536
+ 2635 2766
+ 31739 1373
= 34539 34527
refl 34538
law 34541
subst 34540 2766 2767 30162 34542
+ 1 1373
= 34500 34544
spec 31814 5 31815
refl 34474
law 34547
subst 34545 1378 2635 34546 34548
subst 34502 34538 34503 34543 34549
subst 34502 34503 34499 34537 34550
subst 34501 34474 34499 34551 34548
+ 31782 2624
+ 31784 2767
= 34554 1
+ 17 273
+ 5 34556
+ 69 34557
+ 69 283
+ 17 34559
+ 273 34560
= 34561 1
+ 69 34556
+ 5 34563
+ 273 34559
+ 17 34565
= 34566 25
+ 273 1375
+ 69 2654
= 34568 34569
spec 32345 17 32346
spec 34570 273 34571
refl 34564
law 34573
subst 34567 34563 34498 34572 34574
+ 273 25
+ 17 2654
= 34576 34577
spec 32345 5 32346
spec 34578 34556 34579
subst 34562 34564 34499 34575 34580
+ 273 2624
+ 69 34582
+ 283 2767
+ 273 34584
= 34585 2654
= 34584 1
+ 273 17
+ 5 34588
+ 283 69
+ 17 34590
= 34591 25
spec 31814 17 31815
refl 34589
law 34594
subst 34592 34588 34556 34593 34595
+ 283 25
= 34597 34528
spec 32274 5 32275
spec 34598 17 34599
subst 34587 34589 34557 34596 34600
refl 34583
law 34602
subst 34586 34582 34557 34601 34603
+ 31784 1
= 34605 32269
spec 32371 273 32372
spec 34606 2624 34607
subst 34555 34583 34558 34604 34608
subst 34555 34558 34499 34581 34609
+ 31782 18
+ 31784 2766
= 34612 34605
refl 34611
law 34614
subst 34613 18 2624 32223 34615
= 34496 32227
refl 34495
law 34618
subst 34617 1373 31782 31816 34619
subst 34497 34611 34553 34616 34620
subst 34497 34553 34499 34610 34621
subst 34497 34499 34474 34552 34622
= 32239 34496
+ 31346 1
= 34625 34496
subst 34626 18 1375 30876 34619
subst 34624 1373 1372 31832 34627
subst 34494 34495 34474 34623 34628
+ 1 34560
= 1 34493
+ 31739 2625
+ 2632 2635
= 34633 1
+ 1 34559
+ 17 34635
+ 5 1375
= 34531 34637
spec 32095 1 32096
spec 34638 34559 34639
+ 283 2625
+ 17 34641
+ 253 2635
+ 69 34643
= 34644 1375
= 34643 1
+ 1 34590
+ 253 273
+ 5 34648
= 34649 8
spec 31769 69 31770
refl 34647
law 34652
subst 34650 34590 34559 34651 34653
spec 32176 1 32177
spec 32273 69 34655
subst 34646 34647 34635 34654 34656
refl 34642
law 34658
subst 34645 34641 34635 34657 34659
+ 2632 1
= 34661 32171
spec 32134 283 32135
spec 34662 2625 34663
subst 34634 34642 34636 34660 34664
subst 34634 34636 34630 34640 34665
+ 31739 1375
+ 2632 1378
= 34668 34661
refl 34667
law 34670
subst 34669 1375 2625 32328 34671
= 34493 32239
refl 34492
law 34674
subst 34673 1372 31739 31771 34675
subst 34494 34667 34632 34672 34676
subst 34494 34632 34630 34666 34677
subst 34631 34492 34630 34678 34675
+ 2636 2767
+ 32425 31782
= 34681 1
+ 1 34584
+ 253 31782
+ 5 34684
= 34685 8
= 34684 1
+ 69 34648
= 34688 1375
refl 34591
law 34690
subst 34689 34590 34559 34651 34691
spec 32172 69 32178
subst 34687 34591 34560 34692 34693
refl 34683
law 34695
subst 34686 34584 34560 34694 34696
+ 32425 1
= 34698 32272
spec 23 1 10019
spec 22 283 34700
spec 34699 2767 34701
subst 34682 34683 34630 34697 34702
+ 2636 2766
+ 32425 1373
= 34705 34698
refl 34704
law 34707
subst 34706 2766 2767 30162 34708
= 34490 34544
spec 31769 1 31770
refl 34473
law 34712
subst 34710 1377 2636 34711 34713
subst 34491 34704 34680 34709 34714
subst 34491 34680 34630 34703 34715
subst 34491 34630 34492 34679 34716
subst 34491 34492 34474 34629 34717
mp 34475 34489 34718
intro 34719
intro 34720
gen 34721
gen 34722
gen 34723
gen 34724
gen 34725
gen 34726
mp 1387 34472 34727
intro 34728
mp 1282 10019 10019
intro 34730
intro 34731
mp 1366 32534 34732
intro 34733
dne 34734
intro 34735
mp 1371 34729 34736
intro 34737
intro 10019
mp 931 34738 34739
intro 34740
* 2766 5
= 34742 1
* 1 18
* 5 2766
= 34745 1
+ 31581 51
+ 31582 1703
= 34748 1
+ 57 51
+ 1700 1703
+ 1700 1
= 34751 34752
spec 53 1 10019
spec 52 5 34754
refl 34750
law 34756
subst 34753 51 46 34755 34757
+ 1 1703
= 34748 34759
spec 52 17 34754
refl 34747
law 34762
subst 34760 31581 57 34761 34763
subst 34749 34750 64 34758 34764
* 5 1375
+ 31582 46
= 34766 34767
spec 61 1 10019
spec 60 17 34769
spec 34768 5 34770
subst 34746 34747 64 34765 34771
* 2766 1
* 1 2766
= 34773 34774
spec 53 18 10019
spec 34775 1 34776
subst 34743 34744 64 34772 34777
gen 34778
gen 34779
gen 34780
mp 68 34741 34781
intro 34782
s 1
+ 5 34784
* 17 34785
* 17 34784
+ 56 34787
= 34786 34788
imp 59 34789
all 34790
* 5 1552
+ 46 2780
= 34792 34793
ind 59
* 17 1551
= 34796 1
= 56 1
+ 46 0
+ 56 0
+ 56 1
= 34800 34801
= 1 2777
refl 2780
law 34804
subst 34803 2780 0 29312 34805
refl 34799
law 34807
subst 34802 0 2780 34806 34808
= 1 34800
add0 46
law 34811
subst 34810 34799 46 34812 34808
subst 34798 34799 34793 34809 34813
= 34796 57
add0 1
law 34816
refl 34792
law 34818
subst 34815 1552 1 34817 34819
subst 34797 46 34793 34814 34820
mp 34794 34795 34821
+ 17 6
* 69 34823
= 34824 1
* 17 9
s 18
* 69 34827
= 34828 1
+ 55 17
* 69 18
+ 34831 69
= 34832 1
+ 58 17
+ 1650 1700
+ 34835 69
= 34836 1
+ 57 17
+ 56 34838
+ 1700 69
+ 1650 34840
+ 1650 1
= 34841 34842
* 69 6
= 1 34844
mulS 17 1
law 34846
refl 34787
law 34848
subst 34845 34787 34838 34847 34849
refl 34839
law 34851
subst 34843 34838 34787 34850 34852
+ 34835 1
+ 1650 34752
= 34854 34855
+ 420 5
+ 34857 1
+ 420 8
= 34858 34859
all 34860
spec 23 56 10019
spec 34861 57 34862
spec 34856 17 34863
subst 34837 34839 34788 34853 34864
= 34832 2625
refl 34830
law 34867
subst 34866 55 58 10019 34868
subst 34833 34834 34788 34865 34869
mulS 17 8
law 34871
subst 34829 34830 34788 34870 34872
= 34824 2670
addS 5 1
law 34875
refl 34786
law 34877
subst 34874 34785 9 34876 34878
subst 34825 34826 34788 34873 34879
intro 34880
gen 34881
mp 34791 34822 34882
gen 34883
gen 34884
mp 62 34783 34885
intro 34886
* 5 34784
* 34784 5
= 34888 34889
imp 52 34890
all 34891
= 2779 42
ind 52
= 2780 1
= 1 93
spec 43 1 10019
refl 42
law 34898
subst 34896 42 0 34897 34899
subst 34895 0 42 34900 29305
mp 34893 34894 34901
* 17 6
= 34903 1
+ 46 5
+ 56 17
= 34906 1
+ 51 5
* 6 17
= 1 34909
spec 49 1 10019
spec 48 5 34911
refl 34889
law 34913
subst 34910 34889 34908 34912 34914
= 34906 29103
refl 34905
law 34917
subst 34916 46 51 10019 34918
subst 34907 34908 34889 34915 34919
mulS 5 1
law 34921
subst 34904 34905 34889 34920 34922
intro 34923
gen 34924
mp 34892 34902 34925
gen 34926
mp 54 34887 34927
intro 34928
* 6 34784
+ 34888 34784
= 34930 34931
imp 48 34932
all 34933
* 34784 0
+ 2779 0
= 34935 34936
ind 48
* 6 0
= 34939 1
= 0 1
+ 2780 0
= 1 34942
add0 2779
law 34944
refl 34936
law 34946
subst 34943 34936 2779 34945 34947
= 1 2780
refl 2779
law 34950
subst 34949 2779 0 29305 34951
subst 34941 2779 34936 34948 34952
mul0 34784
law 34954
subst 34940 0 34936 34953 34955
mp 34937 34938 34956
s 17
* 34958 6
= 34959 1
+ 45 6
* 34958 5
+ 34962 34958
= 34963 1
+ 47 6
+ 56 5
+ 34966 34958
= 34967 1
+ 47 5
s 34969
+ 34966 17
s 34971
= 34972 1
+ 34905 1
s 34974
+ 34906 5
s 34976
= 34977 1
+ 34905 34784
+ 34906 6
+ 1 6
= 34980 34981
= 1 34903
refl 34888
law 34984
subst 34983 34888 34905 34922 34985
refl 34979
law 34987
subst 34982 34905 34888 34986 34988
= 1 34980
addS 34905 1
law 34991
subst 34990 34979 34975 34992 34988
subst 34978 34979 34931 34989 34993
= 34972 34784
+ 34966 1
+ 34801 5
= 34996 34997
+ 1650 5
+ 34999 1
+ 34842 5
= 35000 35001
all 35002
spec 29 46 10019
spec 35003 1 35004
spec 34998 5 35005
refl 34970
law 35007
subst 34995 34969 34974 35006 35008
subst 34973 34975 34931 34994 35009
addS 47 5
law 35011
subst 34968 34970 34931 35010 35012
+ 1 34958
= 34963 35014
refl 34961
law 35016
subst 35015 45 47 10019 35017
subst 34964 34965 34931 35013 35018
mulS 6 1
law 35020
subst 34960 34961 34931 35019 35021
intro 35022
gen 35023
mp 34934 34957 35024
gen 35025
mp 50 34929 35026
intro 35027
* 0 34784
= 35029 0
imp 43 35030
all 35031
* 0 0
= 35033 0
ind 43
mul0 0
law 35036
mp 35034 35035 35037
* 0 6
= 35039 1
+ 42 0
+ 93 0
= 35042 1
add0 42
law 35044
subst 35043 42 0 10019 35045
mulS 0 1
law 35047
subst 35040 35041 0 35046 35048
intro 35049
gen 35050
mp 35032 35038 35051
mp 44 35028 35052
intro 35053
+ 17 34784
= 35055 34785
imp 35056 37
imp 38 35057
all 35058
= 5 1
imp 1553 35060
ind 38
= 17 1
= 1549 1
subst 35064 1552 1 34817 10019
= 1 1549
add0 5
law 35067
refl 1551
law 35069
subst 35066 1551 5 35068 35070
subst 35063 1551 1 35065 35071
intro 35072
mp 35061 35062 35073
s 25
= 35075 9
inj 25 8
law 35077
s 29118
= 35079 1
+ 69 6
= 35081 1
subst 35082 34785 9 34876 10019
= 1 35081
addS 17 1
law 35085
refl 35055
law 35087
subst 35084 35055 35075 35086 35088
subst 35080 35055 9 35083 35089
mp 35076 35078 35090
mp 36 10019 35091
intro 35092
intro 35093
gen 35094
mp 35059 35074 35095
gen 35096
gen 35097
mp 41 35054 35098
intro 35099
+ 69 18
= 35101 1
+ 2766 5
= 35103 1
+ 2624 1
+ 2767 1
= 35106 32090
spec 34533 17 34534
spec 35107 1 35108
= 35103 13
refl 19
law 35111
subst 35110 18 2624 32223 35112
subst 35104 35105 31 35109 35113
= 1 35103
+ 2766 1
= 35116 32089
spec 32134 5 32135
spec 35117 1 35118
subst 35115 19 20 35119 35112
subst 35102 19 31 35114 35120
gen 35121
gen 35122
gen 35123
mp 35 35100 35124
intro 35125
+ 17 13
+ 29118 17
= 1 35128
spec 32134 1 32135
spec 34532 5 35130
refl 26
law 35132
subst 35129 26 35127 35131 35133
= 35101 1375
refl 20
law 35136
subst 35135 8 13 30166 35137
subst 35102 35127 26 35134 35138
subst 35104 20 26 35139 35119
gen 35140
gen 35141
gen 35142
mp 30 35126 35143
intro 35144
+ 18 34784
+ 17 34785
= 35146 35147
imp 21 35148
all 35149
+ 8 0
+ 5 1552
= 35151 35152
ind 21
+ 18 0
= 35155 1
= 18 25
= 1 1551
refl 1552
law 35159
subst 35158 1552 1 34817 35160
refl 8
law 35162
subst 35157 1 1552 35161 35163
add0 8
law 35165
subst 35156 8 35152 35164 35166
mp 35153 35154 35167
+ 2766 6
= 35169 1
s 19
s 35103
= 35172 1
s 20
s 35101
= 35175 1
+ 17 9
+ 69 34827
= 35178 1375
= 1 34823
refl 34785
law 35181
subst 35180 34785 9 34876 35182
refl 35177
law 35184
subst 35179 9 34785 35183 35185
= 1 35178
addS 17 8
law 35188
subst 35187 35177 35174 35189 35185
subst 35176 35177 35147 35186 35190
= 35172 34784
refl 35171
law 35193
subst 35192 19 20 10019 35194
subst 35173 35174 35147 35191 35195
addS 18 1
law 35197
subst 35170 35171 35147 35196 35198
intro 35199
gen 35200
mp 35150 35168 35201
gen 35202
gen 35203
mp 24 35145 35204
intro 35205
+ 34784 5
= 34785 35207
imp 14 35208
all 35209
= 1552 2
ind 14
= 1551 1
= 1 28603
spec 3 1 10019
refl 2
law 35216
subst 35214 2 1 35215 35217
subst 35213 1 2 35218 34817
mp 35211 35212 35219
= 34823 1
= 34827 1
s 13
+ 6 17
= 1 35224
spec 11 1 10019
spec 10 5 35226
refl 35207
law 35228
subst 35225 35207 35223 35227 35229
= 34827 34784
refl 9
law 35232
subst 35231 8 13 10019 35233
subst 35222 35223 35207 35230 35234
subst 35221 9 35207 35235 34876
intro 35236
gen 35237
mp 35210 35220 35238
gen 35239
mp 16 35206 35240
intro 35241
+ 6 34784
s 34785
= 35243 35244
imp 10 35245
all 35246
+ 34784 0
s 1552
= 35248 35249
ind 10
+ 6 0
= 35252 1
= 6 34784
refl 34784
law 35255
subst 35254 1 1552 35161 35256
add0 34784
law 35258
subst 35253 34784 35249 35257 35259
mp 35250 35251 35260
+ 34958 6
= 35262 1
s 7
+ 34958 5
s 35265
= 35266 1
s 9
s 34827
= 35269 34784
refl 35268
law 35271
subst 35270 9 34785 35183 35272
= 35266 34784
refl 35264
law 35275
subst 35274 7 9 10019 35276
subst 35267 35268 35244 35273 35277
addS 6 1
law 35279
subst 35263 35264 35244 35278 35280
intro 35281
gen 35282
mp 35247 35261 35283
gen 35284
mp 12 35242 35285
intro 35286
+ 0 34784
= 35288 34784
imp 3 35289
all 35290
= 29292 0
ind 3
mp 35292 35293 29294
+ 0 6
= 35295 1
s 2
s 28603
= 35298 34784
refl 35297
law 35300
subst 35299 2 1 10019 35301
addS 0 1
law 35303
subst 35296 35297 34784 35302 35304
intro 35305
gen 35306
mp 35291 35294 35307
mp 4 35287 35308"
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
