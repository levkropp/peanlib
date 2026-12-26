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
+ 0 0
= 1 1
s 0
s 3
s 4
+ 5 0
= 1 6
bot
imp 7 8
imp 2 9
imp 10 8
imp 11 8
s 5
s 13
s 14
s 15
s 16
s 17
+ 18 0
= 1 19
imp 20 8
imp 20 21
imp 22 8
imp 23 8
v n15
* 0 25
v n14
* 3 27
+ 26 28
v n13
* 0 30
v n12
* 3 32
+ 31 33
+ 29 34
v n34
v n31
* 0 37
v n30
* 0 39
+ 38 40
v n29
* 3 42
v n28
* 0 44
+ 43 45
+ 41 46
+ 36 47
+ 35 48
* 3 25
* 0 27
+ 50 51
* 3 30
* 0 32
+ 53 54
+ 52 55
v n35
* 0 42
* 3 44
+ 58 59
+ 41 60
+ 57 61
+ 56 62
= 49 63
+ 34 52
+ 65 34
v n32
+ 58 45
* 3 39
+ 38 69
+ 68 70
+ 71 46
+ 67 72
+ 66 73
+ 55 29
+ 75 55
v n33
* 3 37
+ 78 40
+ 68 79
+ 80 60
+ 77 81
+ 76 82
= 74 83
imp 84 8
imp 64 85
imp 86 8
v n11
* 0 88
v n10
* 3 90
+ 89 91
v n9
* 0 93
v n8
* 3 95
+ 94 96
+ 92 97
+ 79 60
+ 36 99
+ 98 100
* 3 88
* 0 90
+ 102 103
* 3 93
* 0 95
+ 105 106
+ 104 107
+ 70 46
+ 57 109
+ 108 110
= 101 111
+ 97 104
+ 113 97
+ 46 79
+ 115 60
+ 67 116
+ 114 117
+ 107 92
+ 119 107
+ 60 70
+ 121 46
+ 77 122
+ 120 123
= 118 124
imp 125 8
imp 112 126
imp 127 8
v n7
* 0 129
v n6
* 0 131
+ 130 132
v n5
* 5 134
v n4
* 0 136
+ 135 137
+ 133 138
v n26
+ 139 140
* 0 134
* 5 136
+ 142 143
+ 133 144
v n27
+ 145 146
= 141 147
+ 142 137
* 5 131
+ 130 150
+ 149 151
+ 152 138
v n24
+ 153 154
* 5 129
+ 156 132
+ 149 157
+ 158 144
v n25
+ 159 160
= 155 161
imp 162 8
imp 148 163
imp 164 8
* 37 37
* 39 39
+ 166 167
* 44 42
* 42 44
+ 169 170
+ 168 171
v n2
+ 172 173
* 39 37
* 37 39
+ 175 176
* 42 42
* 44 44
+ 178 179
+ 177 180
v n3
+ 181 182
= 174 183
* 37 42
* 39 44
+ 185 186
* 42 37
* 44 39
+ 188 189
+ 187 190
+ 191 171
v n0
+ 192 193
* 39 42
* 37 44
+ 195 196
* 44 37
* 42 39
+ 198 199
+ 197 200
+ 201 180
v n1
+ 202 203
= 194 204
imp 205 8
imp 184 206
imp 207 8
* 182 37
* 173 39
+ 209 210
* 193 42
* 203 44
+ 212 213
+ 211 214
v n22
+ 215 216
* 173 37
* 182 39
+ 218 219
* 203 42
* 193 44
+ 221 222
+ 220 223
v n23
+ 224 225
= 217 226
* 182 42
* 173 44
+ 228 229
* 203 37
* 193 39
+ 231 232
+ 230 233
+ 234 214
v n20
+ 235 236
* 173 42
* 182 44
+ 238 239
* 193 37
* 203 39
+ 241 242
+ 240 243
+ 244 223
v n21
+ 245 246
= 237 247
imp 248 8
imp 227 249
imp 250 8
imp 251 8
imp 208 252
imp 253 8
imp 254 8
all 255
imp 256 8
imp 257 8
all 258
imp 259 8
imp 260 8
all 261
imp 262 8
imp 263 8
all 264
imp 265 8
* 88 88
* 90 90
+ 267 268
* 95 93
* 93 95
+ 270 271
+ 269 272
+ 273 173
* 90 88
* 88 90
+ 275 276
* 93 93
* 95 95
+ 278 279
+ 277 280
+ 281 182
= 274 282
* 88 93
* 90 95
+ 284 285
* 93 88
* 95 90
+ 287 288
+ 286 289
+ 290 272
+ 291 193
* 90 93
* 88 95
+ 293 294
* 95 88
* 93 90
+ 296 297
+ 295 298
+ 299 280
+ 300 203
= 292 301
imp 302 8
imp 283 303
imp 304 8
* 182 88
* 173 90
+ 306 307
* 193 93
* 203 95
+ 309 310
+ 308 311
+ 312 131
* 173 88
* 182 90
+ 314 315
* 203 93
* 193 95
+ 317 318
+ 316 319
+ 320 129
= 313 321
* 182 93
* 173 95
+ 323 324
* 203 88
* 193 90
+ 326 327
+ 325 328
+ 329 311
+ 330 136
* 173 93
* 182 95
+ 332 333
* 193 88
* 203 90
+ 335 336
+ 334 337
+ 338 319
+ 339 134
= 331 340
imp 341 8
imp 322 342
imp 343 8
imp 344 8
imp 305 345
imp 346 8
imp 347 8
all 348
imp 349 8
imp 350 8
all 351
imp 352 8
imp 353 8
all 354
imp 355 8
imp 356 8
all 357
imp 358 8
+ 79 68
+ 57 360
* 62 110
* 48 100
+ 362 363
* 73 123
* 82 117
+ 365 366
+ 364 367
* 361 368
+ 70 68
+ 36 370
* 48 110
* 62 100
+ 372 373
* 82 123
* 73 117
+ 375 376
+ 374 377
* 371 378
+ 369 379
+ 60 41
+ 381 68
+ 67 382
* 62 123
* 48 117
+ 384 385
* 82 110
* 73 100
+ 387 388
+ 386 389
+ 390 367
* 383 391
+ 46 41
+ 393 68
+ 77 394
* 48 123
* 62 117
+ 396 397
* 73 110
* 82 100
+ 399 400
+ 398 401
+ 402 377
* 395 403
+ 392 404
+ 380 405
v n19
* 216 407
v n18
* 225 409
+ 408 410
v n17
* 246 412
v n16
* 236 414
+ 413 415
+ 411 416
+ 406 417
* 371 368
* 361 378
+ 419 420
* 395 391
* 383 403
+ 422 423
+ 421 424
* 225 407
* 216 409
+ 426 427
* 236 412
* 246 414
+ 429 430
+ 428 431
+ 425 432
= 418 433
* 361 391
* 371 403
+ 435 436
* 395 368
* 383 378
+ 438 439
+ 437 440
+ 441 405
* 216 412
* 225 414
+ 443 444
* 236 407
* 246 409
+ 446 447
+ 445 448
+ 449 416
+ 442 450
* 371 391
* 361 403
+ 452 453
* 383 368
* 395 378
+ 455 456
+ 454 457
+ 458 424
* 225 412
* 216 414
+ 460 461
* 246 407
* 236 409
+ 463 464
+ 462 465
+ 466 431
+ 459 467
= 451 468
imp 469 8
imp 434 470
imp 471 8
* 25 88
* 27 90
+ 473 474
* 32 93
* 30 95
+ 476 477
+ 475 478
* 361 479
* 27 88
* 25 90
+ 481 482
* 30 93
* 32 95
+ 484 485
+ 483 486
* 371 487
+ 480 488
* 25 93
* 27 95
+ 490 491
* 30 88
* 32 90
+ 493 494
+ 492 495
+ 496 478
* 383 497
* 27 93
* 25 95
+ 499 500
* 32 88
* 30 90
+ 502 503
+ 501 504
+ 505 486
* 395 506
+ 498 507
+ 489 508
* 225 182
* 216 173
+ 510 511
* 236 203
* 246 193
+ 513 514
+ 512 515
* 18 516
* 216 182
* 225 173
+ 518 519
* 246 203
* 236 193
+ 521 522
+ 520 523
* 0 524
+ 517 525
* 225 203
* 216 193
+ 527 528
* 246 182
* 236 173
+ 530 531
+ 529 532
+ 533 515
* 0 534
* 216 203
* 225 193
+ 536 537
* 236 182
* 246 173
+ 539 540
+ 538 541
+ 542 523
* 18 543
+ 535 544
+ 526 545
+ 509 546
* 371 479
* 361 487
+ 548 549
* 395 497
* 383 506
+ 551 552
+ 550 553
* 0 516
* 18 524
+ 555 556
* 18 534
* 0 543
+ 558 559
+ 557 560
+ 554 561
= 547 562
* 361 497
* 371 506
+ 564 565
* 395 479
* 383 487
+ 567 568
+ 566 569
+ 570 508
+ 560 526
+ 572 545
+ 571 573
* 371 497
* 361 506
+ 575 576
* 383 479
* 395 487
+ 578 579
+ 577 580
+ 581 553
+ 545 557
+ 583 560
+ 582 584
= 574 585
imp 586 8
imp 563 587
imp 588 8
imp 472 589
imp 359 590
imp 266 591
imp 165 592
imp 128 593
imp 87 594
all 595
all 596
all 597
all 598
all 599
all 600
all 601
all 602
all 603
all 604
all 605
all 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
all 614
all 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
all 623
all 624
all 625
all 626
all 627
all 628
all 629
all 630
* 18 27
+ 26 632
* 18 30
+ 634 54
+ 633 635
* 0 225
* 3 216
+ 637 638
* 0 246
* 0 236
+ 640 641
+ 639 642
+ 140 643
+ 636 644
* 18 25
+ 646 51
* 18 32
+ 31 648
+ 647 649
* 3 225
* 0 216
+ 651 652
+ 653 642
+ 146 654
+ 650 655
= 645 656
+ 649 633
+ 658 635
* 3 236
+ 640 660
+ 637 652
+ 661 662
+ 663 642
+ 154 664
+ 659 665
+ 635 647
+ 667 649
* 3 246
+ 669 641
+ 670 662
+ 671 642
+ 160 672
+ 668 673
= 666 674
imp 675 8
imp 657 676
imp 677 8
* 88 129
* 90 131
+ 679 680
* 95 134
* 93 136
+ 682 683
+ 681 684
* 655 685
* 90 129
* 88 131
+ 687 688
* 93 134
* 95 136
+ 690 691
+ 689 692
* 644 693
+ 686 694
* 88 134
* 90 136
+ 696 697
* 93 129
* 95 131
+ 699 700
+ 698 701
+ 702 684
* 665 703
* 90 134
* 88 136
+ 705 706
* 95 129
* 93 131
+ 708 709
+ 707 710
+ 711 692
* 673 712
+ 704 713
+ 695 714
* 407 182
* 409 173
+ 716 717
* 414 203
* 412 193
+ 719 720
+ 718 721
* 18 722
* 409 182
* 407 173
+ 724 725
* 412 203
* 414 193
+ 727 728
+ 726 729
* 0 730
+ 723 731
* 407 203
* 409 193
+ 733 734
* 412 182
* 414 173
+ 736 737
+ 735 738
+ 739 721
* 0 740
* 409 203
* 407 193
+ 742 743
* 414 182
* 412 173
+ 745 746
+ 744 747
+ 748 729
* 18 749
+ 741 750
+ 732 751
+ 715 752
* 644 685
* 655 693
+ 754 755
* 673 703
* 665 712
+ 757 758
+ 756 759
* 0 722
* 18 730
+ 761 762
* 18 740
* 0 749
+ 764 765
+ 763 766
+ 760 767
= 753 768
* 655 703
* 644 712
+ 770 771
* 673 685
* 665 693
+ 773 774
+ 772 775
+ 776 714
+ 766 732
+ 778 751
+ 777 779
* 644 703
* 655 712
+ 781 782
* 665 685
* 673 693
+ 784 785
+ 783 786
+ 787 759
+ 751 763
+ 789 766
+ 788 790
= 780 791
imp 792 8
imp 769 793
imp 794 8
* 25 685
* 27 693
+ 796 797
* 32 703
* 30 712
+ 799 800
+ 798 801
+ 802 730
* 27 685
* 25 693
+ 804 805
* 30 703
* 32 712
+ 807 808
+ 806 809
+ 810 722
= 803 811
* 25 703
* 27 712
+ 813 814
* 30 685
* 32 693
+ 816 817
+ 815 818
+ 819 801
+ 820 749
* 27 703
* 25 712
+ 822 823
* 32 685
* 30 693
+ 825 826
+ 824 827
+ 828 809
+ 829 740
= 821 830
imp 831 8
imp 812 832
imp 833 8
imp 795 834
imp 678 835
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
imp 864 8
imp 631 865
imp 866 8
imp 867 8
imp 24 868
imp 869 8
imp 870 8
imp 12 871
imp 872 8
* 182 173
= 874 0
* 203 193
= 876 0
imp 877 8
imp 875 878
imp 879 8
imp 359 8
imp 880 881
imp 882 8
imp 883 8
all 884
imp 885 8
imp 886 8
all 887
imp 888 8
imp 889 8
all 890
imp 891 8
imp 892 8
all 893
imp 894 8
all 895
all 896
all 897
all 898
* 25 25
* 27 27
+ 900 901
* 32 30
* 30 32
+ 903 904
+ 902 905
+ 906 173
* 27 25
* 25 27
+ 908 909
* 30 30
* 32 32
+ 911 912
+ 910 913
+ 914 182
= 907 915
* 25 30
* 27 32
+ 917 918
* 30 25
* 32 27
+ 920 921
+ 919 922
+ 923 905
+ 924 193
* 27 30
* 25 32
+ 926 927
* 32 25
* 30 27
+ 929 930
+ 928 931
+ 932 913
+ 933 203
= 925 934
imp 935 8
imp 916 936
imp 937 8
* 182 25
* 173 27
+ 939 940
* 193 30
* 203 32
+ 942 943
+ 941 944
+ 945 90
* 173 25
* 182 27
+ 947 948
* 203 30
* 193 32
+ 950 951
+ 949 952
+ 953 88
= 946 954
* 182 30
* 173 32
+ 956 957
* 203 25
* 193 27
+ 959 960
+ 958 961
+ 962 944
+ 963 95
* 173 30
* 182 32
+ 965 966
* 193 25
* 203 27
+ 968 969
+ 967 970
+ 971 952
+ 972 93
= 964 973
imp 974 8
imp 955 975
imp 976 8
imp 977 8
imp 938 978
imp 979 8
imp 980 8
all 981
imp 982 8
imp 983 8
all 984
imp 985 8
imp 986 8
all 987
imp 988 8
imp 989 8
all 990
imp 991 8
+ 945 131
+ 953 129
= 993 994
+ 963 136
+ 972 134
= 996 997
imp 998 8
imp 995 999
imp 1000 8
imp 1001 8
imp 938 1002
imp 1003 8
imp 1004 8
all 1005
imp 1006 8
imp 1007 8
all 1008
imp 1009 8
imp 1010 8
all 1011
imp 1012 8
imp 1013 8
all 1014
imp 1015 8
+ 129 173
+ 131 182
= 1017 1018
+ 134 193
+ 136 203
= 1020 1021
imp 1022 8
imp 1019 1023
imp 1024 8
imp 1016 1025
imp 992 1026
all 1027
all 1028
all 1029
all 1030
all 1031
all 1032
all 1033
all 1034
all 1035
all 1036
all 1037
all 1038
+ 88 131
+ 90 129
= 1040 1041
+ 93 136
+ 95 134
= 1043 1044
imp 1045 8
imp 1042 1046
imp 1047 8
imp 1048 359
imp 1016 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
all 1059
all 1060
all 1061
+ 432 27
+ 417 25
= 1063 1064
+ 467 32
+ 450 30
= 1066 1067
imp 1068 8
imp 1065 1069
imp 1070 8
* 146 146
* 140 140
+ 1072 1073
* 154 160
* 160 154
+ 1075 1076
+ 1074 1077
+ 1078 173
* 140 146
* 146 140
+ 1080 1081
* 160 160
* 154 154
+ 1083 1084
+ 1082 1085
+ 1086 182
= 1079 1087
* 146 160
* 140 154
+ 1089 1090
* 160 146
* 154 140
+ 1092 1093
+ 1091 1094
+ 1095 1077
+ 1096 193
* 140 160
* 146 154
+ 1098 1099
* 154 146
* 160 140
+ 1101 1102
+ 1100 1103
+ 1104 1085
+ 1105 203
= 1097 1106
imp 1107 8
imp 1088 1108
imp 1109 8
* 182 146
* 173 140
+ 1111 1112
* 193 160
* 203 154
+ 1114 1115
+ 1113 1116
+ 1117 27
* 173 146
* 182 140
+ 1119 1120
* 203 160
* 193 154
+ 1122 1123
+ 1121 1124
+ 1125 25
= 1118 1126
* 182 160
* 173 154
+ 1128 1129
* 203 146
* 193 140
+ 1131 1132
+ 1130 1133
+ 1134 1116
+ 1135 32
* 173 160
* 182 154
+ 1137 1138
* 193 146
* 203 140
+ 1140 1141
+ 1139 1142
+ 1143 1124
+ 1144 30
= 1136 1145
imp 1146 8
imp 1127 1147
imp 1148 8
imp 1149 8
imp 1110 1150
imp 1151 8
imp 1152 8
all 1153
imp 1154 8
imp 1155 8
all 1156
imp 1157 8
imp 1158 8
all 1159
imp 1160 8
imp 1161 8
all 1162
imp 1163 8
* 225 225
* 216 216
+ 1165 1166
* 236 246
* 246 236
+ 1168 1169
+ 1167 1170
+ 1171 173
* 216 225
* 225 216
+ 1173 1174
* 246 246
* 236 236
+ 1176 1177
+ 1175 1178
+ 1179 182
= 1172 1180
* 225 246
* 216 236
+ 1182 1183
* 246 225
* 236 216
+ 1185 1186
+ 1184 1187
+ 1188 1170
+ 1189 193
* 216 246
* 225 236
+ 1191 1192
* 236 225
* 246 216
+ 1194 1195
+ 1193 1196
+ 1197 1178
+ 1198 203
= 1190 1199
imp 1200 8
imp 1181 1201
imp 1202 8
* 182 225
* 173 216
+ 1204 1205
* 193 246
* 203 236
+ 1207 1208
+ 1206 1209
+ 1210 90
* 173 225
* 182 216
+ 1212 1213
* 203 246
* 193 236
+ 1215 1216
+ 1214 1217
+ 1218 88
= 1211 1219
* 182 246
* 173 236
+ 1221 1222
* 203 225
* 193 216
+ 1224 1225
+ 1223 1226
+ 1227 1209
+ 1228 95
* 173 246
* 182 236
+ 1230 1231
* 193 225
* 203 216
+ 1233 1234
+ 1232 1235
+ 1236 1217
+ 1237 93
= 1229 1238
imp 1239 8
imp 1220 1240
imp 1241 8
imp 1242 8
imp 1203 1243
imp 1244 8
imp 1245 8
all 1246
imp 1247 8
imp 1248 8
all 1249
imp 1250 8
imp 1251 8
all 1252
imp 1253 8
imp 1254 8
all 1255
imp 1256 8
+ 685 173
+ 693 182
= 1258 1259
+ 703 193
+ 712 203
= 1261 1262
imp 1263 8
imp 1260 1264
imp 1265 8
* 407 407
* 409 409
+ 1267 1268
* 414 412
* 412 414
+ 1270 1271
+ 1269 1272
+ 1273 173
* 409 407
* 407 409
+ 1275 1276
* 412 412
* 414 414
+ 1278 1279
+ 1277 1280
+ 1281 182
= 1274 1282
* 407 412
* 409 414
+ 1284 1285
* 412 407
* 414 409
+ 1287 1288
+ 1286 1289
+ 1290 1272
+ 1291 193
* 409 412
* 407 414
+ 1293 1294
* 414 407
* 412 409
+ 1296 1297
+ 1295 1298
+ 1299 1280
+ 1300 203
= 1292 1301
imp 1302 8
imp 1283 1303
imp 1304 8
* 182 407
* 173 409
+ 1306 1307
* 193 412
* 203 414
+ 1309 1310
+ 1308 1311
+ 1312 131
* 173 407
* 182 409
+ 1314 1315
* 203 412
* 193 414
+ 1317 1318
+ 1316 1319
+ 1320 129
= 1313 1321
* 182 412
* 173 414
+ 1323 1324
* 203 407
* 193 409
+ 1326 1327
+ 1325 1328
+ 1329 1311
+ 1330 136
* 173 412
* 182 414
+ 1332 1333
* 193 407
* 203 409
+ 1335 1336
+ 1334 1337
+ 1338 1319
+ 1339 134
= 1331 1340
imp 1341 8
imp 1322 1342
imp 1343 8
imp 1344 8
imp 1305 1345
imp 1346 8
imp 1347 8
all 1348
imp 1349 8
imp 1350 8
all 1351
imp 1352 8
imp 1353 8
all 1354
imp 1355 8
imp 1356 8
all 1357
imp 1358 8
imp 1266 1359
imp 1257 1360
imp 1164 1361
imp 1071 1362
all 1363
all 1364
all 1365
all 1366
all 1367
all 1368
all 1369
all 1370
all 1371
all 1372
all 1373
all 1374
all 1375
all 1376
all 1377
all 1378
all 1379
all 1380
all 1381
all 1382
all 1383
all 1384
all 1385
all 1386
imp 1359 1266
imp 1257 1388
imp 1164 1389
imp 1071 1390
all 1391
all 1392
all 1393
all 1394
all 1395
all 1396
all 1397
all 1398
all 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
all 1406
all 1407
all 1408
all 1409
all 1410
all 1411
all 1412
all 1413
all 1414
+ 146 0
+ 140 0
= 1416 1417
+ 160 0
+ 154 0
= 1419 1420
imp 1421 8
imp 1418 1422
imp 1423 8
imp 1424 8
* 146 225
* 140 216
+ 1426 1427
* 154 246
* 160 236
+ 1429 1430
+ 1428 1431
v n38
+ 1432 1433
* 140 225
* 146 216
+ 1435 1436
* 160 246
* 154 236
+ 1438 1439
+ 1437 1440
v n39
+ 1441 1442
= 1434 1443
* 146 246
* 140 236
+ 1445 1446
* 160 225
* 154 216
+ 1448 1449
+ 1447 1450
+ 1451 1431
v n36
+ 1452 1453
* 140 246
* 146 236
+ 1455 1456
* 154 225
* 160 216
+ 1458 1459
+ 1457 1460
+ 1461 1440
v n37
+ 1462 1463
= 1454 1464
imp 1465 8
imp 1444 1466
imp 1467 8
* 146 407
* 140 409
+ 1469 1470
* 154 412
* 160 414
+ 1472 1473
+ 1471 1474
+ 1475 39
* 140 407
* 146 409
+ 1477 1478
* 160 412
* 154 414
+ 1480 1481
+ 1479 1482
+ 1483 37
= 1476 1484
* 146 412
* 140 414
+ 1486 1487
* 160 407
* 154 409
+ 1489 1490
+ 1488 1491
+ 1492 1474
+ 1493 44
* 140 412
* 146 414
+ 1495 1496
* 154 407
* 160 409
+ 1498 1499
+ 1497 1500
+ 1501 1482
+ 1502 42
= 1494 1503
imp 1504 8
imp 1485 1505
imp 1506 8
+ 1078 27
+ 1086 25
= 1508 1509
+ 1096 32
+ 1105 30
= 1511 1512
imp 1513 8
imp 1510 1514
imp 1515 8
* 25 146
* 27 140
+ 1517 1518
* 32 160
* 30 154
+ 1520 1521
+ 1519 1522
+ 1523 90
* 27 146
* 25 140
+ 1525 1526
* 30 160
* 32 154
+ 1528 1529
+ 1527 1530
+ 1531 88
= 1524 1532
* 25 160
* 27 154
+ 1534 1535
* 30 146
* 32 140
+ 1537 1538
+ 1536 1539
+ 1540 1522
+ 1541 95
* 27 160
* 25 154
+ 1543 1544
* 32 146
* 30 140
+ 1546 1547
+ 1545 1548
+ 1549 1530
+ 1550 93
= 1542 1551
imp 1552 8
imp 1533 1553
imp 1554 8
* 57 57
* 36 36
+ 1556 1557
* 67 77
* 77 67
+ 1559 1560
+ 1558 1561
+ 1562 173
* 36 57
* 57 36
+ 1564 1565
* 77 77
* 67 67
+ 1567 1568
+ 1566 1569
+ 1570 182
= 1563 1571
* 57 77
* 36 67
+ 1573 1574
* 77 57
* 67 36
+ 1576 1577
+ 1575 1578
+ 1579 1561
+ 1580 193
* 36 77
* 57 67
+ 1582 1583
* 67 57
* 77 36
+ 1585 1586
+ 1584 1587
+ 1588 1569
+ 1589 203
= 1581 1590
imp 1591 8
imp 1572 1592
imp 1593 8
* 182 57
* 173 36
+ 1595 1596
* 193 77
* 203 67
+ 1598 1599
+ 1597 1600
+ 1601 131
* 173 57
* 182 36
+ 1603 1604
* 203 77
* 193 67
+ 1606 1607
+ 1605 1608
+ 1609 129
= 1602 1610
* 182 77
* 173 67
+ 1612 1613
* 203 57
* 193 36
+ 1615 1616
+ 1614 1617
+ 1618 1600
+ 1619 136
* 173 77
* 182 67
+ 1621 1622
* 193 57
* 203 36
+ 1624 1625
+ 1623 1626
+ 1627 1608
+ 1628 134
= 1620 1629
imp 1630 8
imp 1611 1631
imp 1632 8
imp 1633 8
imp 1594 1634
imp 1635 8
imp 1636 8
all 1637
imp 1638 8
imp 1639 8
all 1640
imp 1641 8
imp 1642 8
all 1643
imp 1644 8
imp 1645 8
all 1646
imp 1647 8
* 1442 57
* 1433 36
+ 1649 1650
* 1453 77
* 1463 67
+ 1652 1653
+ 1651 1654
+ 1655 173
* 1433 57
* 1442 36
+ 1657 1658
* 1463 77
* 1453 67
+ 1660 1661
+ 1659 1662
+ 1663 182
= 1656 1664
* 1442 77
* 1433 67
+ 1666 1667
* 1463 57
* 1453 36
+ 1669 1670
+ 1668 1671
+ 1672 1654
+ 1673 193
* 1433 77
* 1442 67
+ 1675 1676
* 1453 57
* 1463 36
+ 1678 1679
+ 1677 1680
+ 1681 1662
+ 1682 203
= 1674 1683
imp 1684 8
imp 1665 1685
imp 1686 8
* 25 129
* 27 131
+ 1688 1689
* 32 134
* 30 136
+ 1691 1692
+ 1690 1693
* 216 57
* 225 36
+ 1695 1696
* 246 77
* 236 67
+ 1698 1699
+ 1697 1700
+ 1694 1701
* 27 129
* 25 131
+ 1703 1704
* 30 134
* 32 136
+ 1706 1707
+ 1705 1708
* 225 57
* 216 36
+ 1710 1711
* 236 77
* 246 67
+ 1713 1714
+ 1712 1715
+ 1709 1716
= 1702 1717
* 25 134
* 27 136
+ 1719 1720
* 30 129
* 32 131
+ 1722 1723
+ 1721 1724
+ 1725 1693
* 216 77
* 225 67
+ 1727 1728
* 236 57
* 246 36
+ 1730 1731
+ 1729 1732
+ 1733 1700
+ 1726 1734
* 27 134
* 25 136
+ 1736 1737
* 32 129
* 30 131
+ 1739 1740
+ 1738 1741
+ 1742 1708
* 225 77
* 216 67
+ 1744 1745
* 246 57
* 236 36
+ 1747 1748
+ 1746 1749
+ 1750 1715
+ 1743 1751
= 1735 1752
imp 1753 8
imp 1718 1754
imp 1755 8
imp 1687 1756
imp 1648 1757
imp 1257 1758
imp 1555 1759
imp 1516 1760
imp 1507 1761
imp 1468 1762
imp 1425 1763
all 1764
all 1765
all 1766
all 1767
all 1768
all 1769
all 1770
all 1771
all 1772
all 1773
all 1774
all 1775
all 1776
all 1777
all 1778
all 1779
all 1780
all 1781
all 1782
all 1783
all 1784
all 1785
all 1786
all 1787
all 1788
all 1789
all 1790
all 1791
all 1792
all 1793
all 1794
all 1795
all 1796
all 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
imp 1804 8
imp 1415 1805
imp 1806 8
imp 1807 8
imp 1387 1808
imp 1809 8
imp 1810 8
imp 1062 1811
imp 1812 8
imp 1813 8
imp 1039 1814
imp 1815 8
imp 1816 8
imp 899 1817
imp 1818 8
* 0 182
* 3 173
+ 1820 1821
* 0 203
* 3 193
+ 1823 1824
+ 1822 1825
+ 1826 90
* 3 182
* 0 173
+ 1828 1829
* 3 203
* 0 193
+ 1831 1832
+ 1830 1833
+ 1834 88
= 1827 1835
+ 1825 1830
+ 1837 1825
+ 1838 95
+ 1833 1822
+ 1840 1833
+ 1841 93
= 1839 1842
imp 1843 8
imp 1836 1844
imp 1845 8
imp 1846 8
all 1847
imp 1848 8
imp 1849 8
all 1850
imp 1851 8
imp 1852 8
all 1853
imp 1854 8
imp 1855 8
all 1856
imp 1857 8
imp 1858 8
+ 1826 131
+ 1834 129
= 1860 1861
+ 1838 136
+ 1841 134
= 1863 1864
imp 1865 8
imp 1862 1866
imp 1867 8
imp 1868 8
all 1869
imp 1870 8
imp 1871 8
all 1872
imp 1873 8
imp 1874 8
all 1875
imp 1876 8
imp 1877 8
all 1878
imp 1879 8
imp 1880 8
+ 1826 693
+ 1834 685
= 1882 1883
+ 1838 712
+ 1841 703
= 1885 1886
imp 1887 8
imp 1884 1888
imp 1889 8
imp 1890 8
all 1891
imp 1892 8
imp 1893 8
all 1894
imp 1895 8
imp 1896 8
all 1897
imp 1898 8
imp 1899 8
all 1900
imp 1901 8
imp 1902 8
imp 1881 1903
imp 1859 1904
all 1905
all 1906
all 1907
all 1908
all 1909
all 1910
all 1911
all 1912
imp 1881 1858
imp 1902 1914
all 1915
all 1916
all 1917
all 1918
all 1919
all 1920
all 1921
all 1922
+ 1820 1829
* 5 203
+ 1925 1832
+ 1924 1926
+ 1927 693
* 5 193
+ 1823 1929
+ 1924 1930
+ 1931 685
= 1928 1932
+ 1823 1832
* 5 173
+ 1820 1935
+ 1934 1936
+ 1937 1926
+ 1938 712
* 5 182
+ 1940 1829
+ 1934 1941
+ 1942 1930
+ 1943 703
= 1939 1944
imp 1945 8
imp 1933 1946
imp 1947 8
imp 1948 8
all 1949
imp 1950 8
imp 1951 8
all 1952
imp 1953 8
imp 1954 8
all 1955
imp 1956 8
imp 1957 8
all 1958
imp 1959 8
+ 1927 90
+ 1931 88
= 1961 1962
+ 1938 95
+ 1943 93
= 1964 1965
imp 1966 8
imp 1963 1967
imp 1968 8
imp 1969 8
all 1970
imp 1971 8
imp 1972 8
all 1973
imp 1974 8
imp 1975 8
all 1976
imp 1977 8
imp 1978 8
all 1979
imp 1980 8
imp 1881 1981
imp 1960 1982
all 1983
all 1984
all 1985
all 1986
all 1987
all 1988
all 1989
all 1990
* 15 193
+ 1823 1992
+ 1941 1993
+ 1994 693
* 15 203
+ 1996 1832
+ 1936 1997
+ 1998 685
= 1995 1999
* 15 182
+ 2001 1829
+ 1926 2002
+ 2003 1993
+ 2004 712
* 15 173
+ 1820 2006
+ 1930 2007
+ 2008 1997
+ 2009 703
= 2005 2010
imp 2011 8
imp 2000 2012
imp 2013 8
imp 2014 8
all 2015
imp 2016 8
imp 2017 8
all 2018
imp 2019 8
imp 2020 8
all 2021
imp 2022 8
imp 2023 8
all 2024
imp 2025 8
+ 1994 90
+ 1998 88
= 2027 2028
+ 2004 95
+ 2009 93
= 2030 2031
imp 2032 8
imp 2029 2033
imp 2034 8
imp 2035 8
all 2036
imp 2037 8
imp 2038 8
all 2039
imp 2040 8
imp 2041 8
all 2042
imp 2043 8
imp 2044 8
all 2045
imp 2046 8
imp 1881 2047
imp 2026 2048
all 2049
all 2050
all 2051
all 2052
all 2053
all 2054
all 2055
all 2056
* 18 173
+ 1820 2058
* 18 203
+ 2060 1832
+ 2059 2061
+ 2062 693
* 18 182
+ 2064 1829
* 18 193
+ 1823 2066
+ 2065 2067
+ 2068 685
= 2063 2069
+ 2067 2059
+ 2071 2061
+ 2072 712
+ 2061 2065
+ 2074 2067
+ 2075 703
= 2073 2076
imp 2077 8
imp 2070 2078
imp 2079 8
imp 2080 8
all 2081
imp 2082 8
imp 2083 8
all 2084
imp 2085 8
imp 2086 8
all 2087
imp 2088 8
imp 2089 8
all 2090
imp 2091 8
+ 2062 90
+ 2068 88
= 2093 2094
+ 2072 95
+ 2075 93
= 2096 2097
imp 2098 8
imp 2095 2099
imp 2100 8
imp 2101 8
all 2102
imp 2103 8
imp 2104 8
all 2105
imp 2106 8
imp 2107 8
all 2108
imp 2109 8
imp 2110 8
all 2111
imp 2112 8
imp 1881 2113
imp 2092 2114
all 2115
all 2116
all 2117
all 2118
all 2119
all 2120
all 2121
all 2122
* 3 129
+ 2124 132
* 3 134
+ 2126 137
+ 2125 2127
+ 1927 2128
* 3 131
+ 130 2130
* 3 136
+ 142 2132
+ 2131 2133
+ 1931 2134
= 2129 2135
+ 2127 2131
+ 2137 2127
+ 1938 2138
+ 2133 2125
+ 2140 2133
+ 1943 2141
= 2139 2142
imp 2143 8
imp 2136 2144
imp 2145 8
imp 2146 8
all 2147
imp 2148 8
imp 2149 8
all 2150
imp 2151 8
imp 2152 8
all 2153
imp 2154 8
imp 2155 8
all 2156
imp 2157 8
imp 2158 1880
all 2159
all 2160
all 2161
all 2162
+ 2131 149
+ 90 2164
+ 1927 2165
+ 2125 149
+ 88 2167
+ 1931 2168
= 2166 2169
+ 2133 133
+ 2171 149
+ 95 2172
+ 1938 2173
+ 2127 133
+ 2175 149
+ 93 2176
+ 1943 2177
= 2174 2178
imp 2179 8
imp 2170 2180
imp 2181 8
imp 2182 8
all 2183
imp 2184 8
imp 2185 8
all 2186
imp 2187 8
imp 2188 8
all 2189
imp 2190 8
imp 2191 8
all 2192
imp 2193 8
+ 133 2127
+ 90 2195
+ 1826 2196
+ 133 2133
+ 88 2198
+ 1834 2199
= 2197 2200
+ 149 2131
+ 2202 2127
+ 95 2203
+ 1838 2204
+ 149 2125
+ 2206 2133
+ 93 2207
+ 1841 2208
= 2205 2209
imp 2210 8
imp 2201 2211
imp 2212 8
imp 2213 8
all 2214
imp 2215 8
imp 2216 8
all 2217
imp 2218 8
imp 2219 8
all 2220
imp 2221 8
imp 2222 8
all 2223
imp 2224 8
imp 2194 2225
all 2226
all 2227
all 2228
all 2229
all 2230
all 2231
all 2232
all 2233
+ 2125 2133
+ 90 2235
+ 1826 2236
+ 2131 2127
+ 88 2238
+ 1834 2239
= 2237 2240
+ 2127 2125
+ 2242 2133
+ 95 2243
+ 1838 2244
+ 2133 2131
+ 2246 2127
+ 93 2247
+ 1841 2248
= 2245 2249
imp 2250 8
imp 2241 2251
imp 2252 8
imp 2253 8
all 2254
imp 2255 8
imp 2256 8
all 2257
imp 2258 8
imp 2259 8
all 2260
imp 2261 8
imp 2262 8
all 2263
imp 2264 8
imp 2194 2265
all 2266
all 2267
all 2268
all 2269
all 2270
all 2271
all 2272
all 2273
+ 94 106
+ 92 2275
+ 27 2276
+ 1927 2277
+ 104 2275
+ 25 2279
+ 1931 2280
= 2278 2281
+ 89 103
+ 97 2283
+ 2284 2275
+ 32 2285
+ 1938 2286
+ 107 2283
+ 2288 2275
+ 30 2289
+ 1943 2290
= 2287 2291
imp 2292 8
imp 2282 2293
imp 2294 8
imp 2295 8
all 2296
imp 2297 8
imp 2298 8
all 2299
imp 2300 8
imp 2301 8
all 2302
imp 2303 8
imp 2304 8
all 2305
imp 2306 8
imp 2213 1881
imp 1859 2308
imp 2307 2309
all 2310
all 2311
all 2312
all 2313
all 2314
all 2315
all 2316
all 2317
all 2318
all 2319
all 2320
all 2321
imp 2253 1881
imp 1859 2323
imp 2307 2324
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
imp 2337 8
imp 2322 2338
imp 2339 8
imp 2340 8
imp 2274 2341
imp 2342 8
imp 2343 8
imp 2234 2344
imp 2345 8
imp 2346 8
imp 2163 2347
imp 2348 8
imp 2349 8
imp 2123 2350
imp 2351 8
imp 2352 8
imp 2057 2353
imp 2354 8
imp 2355 8
imp 1991 2356
imp 2357 8
imp 2358 8
imp 1923 2359
imp 2360 8
imp 2361 8
imp 1913 2362
imp 2363 8
* 0 407
* 3 409
+ 2365 2366
* 0 412
* 0 414
+ 2368 2369
+ 2367 2370
+ 216 2371
+ 1927 2372
* 3 407
* 0 409
+ 2374 2375
+ 2376 2370
+ 225 2377
+ 1931 2378
= 2373 2379
* 3 414
+ 2368 2381
+ 2365 2375
+ 2382 2383
+ 2384 2370
+ 236 2385
+ 1938 2386
* 3 412
+ 2388 2369
+ 2389 2383
+ 2390 2370
+ 246 2391
+ 1943 2392
= 2387 2393
imp 2394 8
imp 2380 2395
imp 2396 8
imp 2397 8
all 2398
imp 2399 8
imp 2400 8
all 2401
imp 2402 8
imp 2403 8
all 2404
imp 2405 8
imp 2406 8
all 2407
imp 2408 8
+ 1826 409
+ 1834 407
= 2410 2411
+ 1838 414
+ 1841 412
= 2413 2414
imp 2415 8
imp 2412 2416
imp 2417 8
imp 2418 8
all 2419
imp 2420 8
imp 2421 8
all 2422
imp 2423 8
imp 2424 8
all 2425
imp 2426 8
imp 2427 8
all 2428
imp 2429 8
imp 2430 8
+ 1927 27
+ 1931 25
= 2432 2433
+ 1938 32
+ 1943 30
= 2435 2436
imp 2437 8
imp 2434 2438
imp 2439 8
imp 2440 8
all 2441
imp 2442 8
imp 2443 8
all 2444
imp 2445 8
imp 2446 8
all 2447
imp 2448 8
imp 2449 8
all 2450
imp 2451 8
+ 31 54
+ 52 2453
+ 407 2454
+ 26 51
+ 2456 34
+ 407 2457
+ 29 55
+ 407 2459
* 2458 2460
+ 2456 55
+ 409 2462
+ 52 34
+ 409 2464
* 2463 2465
+ 2461 2466
+ 2453 29
+ 2468 55
+ 414 2469
+ 34 29
+ 2471 55
+ 412 2472
* 2470 2473
+ 2453 52
+ 2475 34
+ 412 2476
+ 55 52
+ 2478 34
+ 414 2479
* 2477 2480
+ 2474 2481
+ 2467 2482
* 2455 2483
+ 29 2453
+ 409 2485
* 2463 2460
* 2458 2465
+ 2487 2488
* 2477 2473
* 2470 2480
+ 2490 2491
+ 2489 2492
* 2486 2493
+ 2484 2494
+ 34 2456
+ 2496 2453
+ 414 2497
* 2458 2473
* 2463 2480
+ 2499 2500
* 2477 2460
* 2470 2465
+ 2502 2503
+ 2501 2504
+ 2505 2482
* 2498 2506
+ 55 2456
+ 2508 2453
+ 412 2509
* 2463 2473
* 2458 2480
+ 2511 2512
* 2470 2460
* 2477 2465
+ 2514 2515
+ 2513 2516
+ 2517 2492
* 2510 2518
+ 2507 2519
+ 2495 2520
* 131 182
* 129 173
+ 2522 2523
* 134 203
* 136 193
+ 2525 2526
+ 2524 2527
+ 2521 2528
* 2486 2483
* 2455 2493
+ 2530 2531
* 2510 2506
* 2498 2518
+ 2533 2534
+ 2532 2535
* 129 182
* 131 173
+ 2537 2538
* 136 203
* 134 193
+ 2540 2541
+ 2539 2542
+ 2536 2543
= 2529 2544
* 2455 2506
* 2486 2518
+ 2546 2547
* 2510 2483
* 2498 2493
+ 2549 2550
+ 2548 2551
+ 2552 2520
* 131 203
* 129 193
+ 2554 2555
* 136 182
* 134 173
+ 2557 2558
+ 2556 2559
+ 2560 2527
+ 2553 2561
* 2486 2506
* 2455 2518
+ 2563 2564
* 2498 2483
* 2510 2493
+ 2566 2567
+ 2565 2568
+ 2569 2535
* 129 203
* 131 193
+ 2571 2572
* 134 182
* 136 173
+ 2574 2575
+ 2573 2576
+ 2577 2542
+ 2570 2578
= 2562 2579
imp 2580 8
imp 2545 2581
imp 2582 8
* 18 409
+ 2365 2584
* 18 412
+ 2586 2369
+ 2585 2587
* 0 57
* 3 36
+ 2589 2590
* 0 77
* 0 67
+ 2592 2593
+ 2591 2594
+ 1433 2595
+ 2588 2596
* 18 407
+ 2598 2375
* 18 414
+ 2368 2600
+ 2599 2601
* 3 57
* 0 36
+ 2603 2604
+ 2605 2594
+ 1442 2606
+ 2602 2607
= 2597 2608
+ 2601 2585
+ 2610 2587
* 3 67
+ 2592 2612
+ 2589 2604
+ 2613 2614
+ 2615 2594
+ 1453 2616
+ 2611 2617
+ 2587 2599
+ 2619 2601
* 3 77
+ 2621 2593
+ 2622 2614
+ 2623 2594
+ 1463 2624
+ 2620 2625
= 2618 2626
imp 2627 8
imp 2609 2628
imp 2629 8
+ 2614 2622
+ 1433 2631
+ 35 2632
+ 2614 2613
+ 1442 2634
+ 56 2635
= 2633 2636
+ 2594 2591
+ 2638 2622
+ 1453 2639
+ 66 2640
+ 2594 2605
+ 2642 2613
+ 1463 2643
+ 76 2644
= 2641 2645
imp 2646 8
imp 2637 2647
imp 2648 8
+ 2605 2613
+ 1433 2650
+ 98 2651
+ 2591 2622
+ 1442 2653
+ 108 2654
= 2652 2655
+ 2622 2605
+ 2657 2613
+ 1453 2658
+ 114 2659
+ 2613 2591
+ 2661 2622
+ 1463 2662
+ 120 2663
= 2660 2664
imp 2665 8
imp 2656 2666
imp 2667 8
+ 139 39
+ 145 37
= 2669 2670
+ 153 44
+ 159 42
= 2672 2673
imp 2674 8
imp 2671 2675
imp 2676 8
* 407 479
* 409 487
+ 2678 2679
* 414 497
* 412 506
+ 2681 2682
+ 2680 2683
* 140 182
* 146 173
+ 2685 2686
* 160 203
* 154 193
+ 2688 2689
+ 2687 2690
+ 2684 2691
* 409 479
* 407 487
+ 2693 2694
* 412 497
* 414 506
+ 2696 2697
+ 2695 2698
* 146 182
* 140 173
+ 2700 2701
* 154 203
* 160 193
+ 2703 2704
+ 2702 2705
+ 2699 2706
= 2692 2707
* 407 497
* 409 506
+ 2709 2710
* 412 479
* 414 487
+ 2712 2713
+ 2711 2714
+ 2715 2683
* 140 203
* 146 193
+ 2717 2718
* 154 182
* 160 173
+ 2720 2721
+ 2719 2722
+ 2723 2690
+ 2716 2724
* 409 497
* 407 506
+ 2726 2727
* 414 479
* 412 487
+ 2729 2730
+ 2728 2731
+ 2732 2698
* 146 203
* 140 193
+ 2734 2735
* 160 182
* 154 173
+ 2737 2738
+ 2736 2739
+ 2740 2705
+ 2733 2741
= 2725 2742
imp 2743 8
imp 2708 2744
imp 2745 8
+ 1826 27
+ 1834 25
= 2747 2748
+ 1838 32
+ 1841 30
= 2750 2751
imp 2752 8
imp 2749 2753
imp 2754 8
imp 2755 8
all 2756
imp 2757 8
imp 2758 8
all 2759
imp 2760 8
imp 2761 8
all 2762
imp 2763 8
imp 2764 8
all 2765
imp 2766 8
imp 2767 8
imp 2768 8
imp 2431 2769
imp 2770 8
imp 2771 8
imp 2746 2772
imp 2773 8
imp 2774 8
imp 359 2775
imp 2776 8
imp 2777 8
imp 2677 2778
imp 2779 8
imp 2780 8
imp 2668 2781
imp 2782 8
imp 2783 8
imp 2649 2784
imp 2785 8
imp 2786 8
imp 2630 2787
imp 2788 8
imp 2789 8
all 2790
imp 2791 8
imp 2792 8
all 2793
imp 2794 8
imp 2795 8
all 2796
imp 2797 8
imp 2798 8
all 2799
imp 2800 8
imp 2801 8
all 2802
imp 2803 8
imp 2804 8
all 2805
imp 2806 8
imp 2807 8
all 2808
imp 2809 8
imp 2810 8
all 2811
imp 2812 8
imp 2813 8
all 2814
imp 2815 8
imp 2816 8
all 2817
imp 2818 8
imp 2819 8
all 2820
imp 2821 8
imp 2822 8
all 2823
imp 2824 8
imp 2825 8
all 2826
imp 2827 8
imp 2828 8
all 2829
imp 2830 8
imp 2831 8
all 2832
imp 2833 8
imp 2834 8
all 2835
imp 2836 8
imp 2837 8
all 2838
imp 2839 8
imp 2840 8
all 2841
imp 2842 8
imp 2843 8
all 2844
imp 2845 8
imp 2846 8
all 2847
imp 2848 8
imp 2583 2849
imp 1016 2850
imp 2452 2851
imp 2431 2852
imp 2409 2853
all 2854
all 2855
all 2856
all 2857
all 2858
all 2859
all 2860
all 2861
all 2862
all 2863
all 2864
all 2865
all 2866
all 2867
all 2868
all 2869
all 2870
all 2871
all 2872
all 2873
imp 2364 2874
imp 1819 2875
imp 873 2876"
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
v n3
* 0 17
s 0
v n2
* 19 20
+ 18 21
* 0 5
* 19 1
+ 23 24
+ 22 25
v n10
+ 26 27
* 19 17
* 0 20
+ 29 30
* 19 5
* 0 1
+ 32 33
+ 31 34
v n11
+ 35 36
= 28 37
+ 25 31
+ 39 25
v n8
+ 40 41
+ 34 22
+ 43 34
v n9
+ 44 45
= 42 46
bot
imp 47 48
imp 38 49
imp 50 48
imp 51 48
all 52
imp 53 48
imp 54 48
all 55
imp 56 48
imp 57 48
all 58
imp 59 48
imp 60 48
all 61
imp 62 48
imp 63 48
v n6
+ 26 65
v n7
+ 35 67
= 66 68
v n4
+ 40 70
v n5
+ 44 72
= 71 73
imp 74 48
imp 69 75
imp 76 48
imp 77 48
all 78
imp 79 48
imp 80 48
all 81
imp 82 48
imp 83 48
all 84
imp 85 48
imp 86 48
all 87
imp 88 48
imp 89 48
* 27 67
* 36 65
+ 91 92
* 45 72
* 41 70
+ 94 95
+ 93 96
+ 26 97
* 36 67
* 27 65
+ 99 100
* 41 72
* 45 70
+ 102 103
+ 101 104
+ 35 105
= 98 106
* 27 72
* 36 70
+ 108 109
* 41 67
* 45 65
+ 111 112
+ 110 113
+ 114 96
+ 40 115
* 36 72
* 27 70
+ 117 118
* 45 67
* 41 65
+ 120 121
+ 119 122
+ 123 104
+ 44 124
= 116 125
imp 126 48
imp 107 127
imp 128 48
imp 129 48
all 130
imp 131 48
imp 132 48
all 133
imp 134 48
imp 135 48
all 136
imp 137 48
imp 138 48
all 139
imp 140 48
imp 141 48
imp 90 142
imp 64 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
imp 90 63
imp 141 153
all 154
all 155
all 156
all 157
all 158
all 159
all 160
all 161
+ 18 30
s 19
s 164
* 165 5
+ 166 33
+ 163 167
+ 168 97
* 165 1
+ 23 170
+ 163 171
+ 172 105
= 169 173
+ 23 33
* 165 20
+ 18 176
+ 175 177
+ 178 167
+ 179 115
* 165 17
+ 181 30
+ 175 182
+ 183 171
+ 184 124
= 180 185
imp 186 48
imp 174 187
imp 188 48
imp 189 48
all 190
imp 191 48
imp 192 48
all 193
imp 194 48
imp 195 48
all 196
imp 197 48
imp 198 48
all 199
imp 200 48
+ 168 27
+ 172 36
= 202 203
+ 179 41
+ 184 45
= 205 206
imp 207 48
imp 204 208
imp 209 48
imp 210 48
all 211
imp 212 48
imp 213 48
all 214
imp 215 48
imp 216 48
all 217
imp 218 48
imp 219 48
all 220
imp 221 48
imp 90 222
imp 201 223
all 224
all 225
all 226
all 227
all 228
all 229
all 230
all 231
s 165
s 233
s 234
* 235 1
+ 23 236
+ 182 237
+ 238 97
* 235 5
+ 240 33
+ 177 241
+ 242 105
= 239 243
* 235 17
+ 245 30
+ 167 246
+ 247 237
+ 248 115
* 235 20
+ 18 250
+ 171 251
+ 252 241
+ 253 124
= 249 254
imp 255 48
imp 244 256
imp 257 48
imp 258 48
all 259
imp 260 48
imp 261 48
all 262
imp 263 48
imp 264 48
all 265
imp 266 48
imp 267 48
all 268
imp 269 48
+ 238 27
+ 242 36
= 271 272
+ 248 41
+ 253 45
= 274 275
imp 276 48
imp 273 277
imp 278 48
imp 279 48
all 280
imp 281 48
imp 282 48
all 283
imp 284 48
imp 285 48
all 286
imp 287 48
imp 288 48
all 289
imp 290 48
imp 90 291
imp 270 292
all 293
all 294
all 295
all 296
all 297
all 298
all 299
all 300
s 235
s 302
s 303
* 304 20
+ 18 305
* 304 5
+ 307 33
+ 306 308
+ 309 97
* 304 17
+ 311 30
* 304 1
+ 23 313
+ 312 314
+ 315 105
= 310 316
+ 314 306
+ 318 308
+ 319 115
+ 308 312
+ 321 314
+ 322 124
= 320 323
imp 324 48
imp 317 325
imp 326 48
imp 327 48
all 328
imp 329 48
imp 330 48
all 331
imp 332 48
imp 333 48
all 334
imp 335 48
imp 336 48
all 337
imp 338 48
+ 309 27
+ 315 36
= 340 341
+ 319 41
+ 322 45
= 343 344
imp 345 48
imp 342 346
imp 347 48
imp 348 48
all 349
imp 350 48
imp 351 48
all 352
imp 353 48
imp 354 48
all 355
imp 356 48
imp 357 48
all 358
imp 359 48
imp 90 360
imp 339 361
all 362
all 363
all 364
all 365
all 366
all 367
all 368
all 369
* 19 67
* 0 65
+ 371 372
* 19 72
* 0 70
+ 374 375
+ 373 376
+ 168 377
* 0 67
* 19 65
+ 379 380
* 0 72
* 19 70
+ 382 383
+ 381 384
+ 172 385
= 378 386
+ 376 381
+ 388 376
+ 179 389
+ 384 373
+ 391 384
+ 184 392
= 390 393
imp 394 48
imp 387 395
imp 396 48
imp 397 48
all 398
imp 399 48
imp 400 48
all 401
imp 402 48
imp 403 48
all 404
imp 405 48
imp 406 48
all 407
imp 408 48
imp 409 89
all 410
all 411
all 412
all 413
+ 382 375
+ 381 415
+ 27 416
+ 168 417
+ 373 415
+ 36 419
+ 172 420
= 418 421
+ 379 372
+ 384 423
+ 424 415
+ 41 425
+ 179 426
+ 376 423
+ 428 415
+ 45 429
+ 184 430
= 427 431
imp 432 48
imp 422 433
imp 434 48
imp 435 48
all 436
imp 437 48
imp 438 48
all 439
imp 440 48
imp 441 48
all 442
imp 443 48
imp 444 48
all 445
imp 446 48
+ 423 376
+ 27 448
+ 26 449
+ 423 384
+ 36 451
+ 35 452
= 450 453
+ 415 381
+ 455 376
+ 41 456
+ 40 457
+ 415 373
+ 459 384
+ 45 460
+ 44 461
= 458 462
imp 463 48
imp 454 464
imp 465 48
imp 466 48
all 467
imp 468 48
imp 469 48
all 470
imp 471 48
imp 472 48
all 473
imp 474 48
imp 475 48
all 476
imp 477 48
imp 447 478
all 479
all 480
all 481
all 482
all 483
all 484
all 485
all 486
+ 373 384
+ 27 488
+ 26 489
+ 381 376
+ 36 491
+ 35 492
= 490 493
+ 376 373
+ 495 384
+ 41 496
+ 40 497
+ 384 381
+ 499 376
+ 45 500
+ 44 501
= 498 502
imp 503 48
imp 494 504
imp 505 48
imp 506 48
all 507
imp 508 48
imp 509 48
all 510
imp 511 48
imp 512 48
all 513
imp 514 48
imp 515 48
all 516
imp 517 48
imp 447 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
all 526
v n14
* 0 36
* 19 27
+ 529 530
* 0 45
* 0 41
+ 532 533
+ 531 534
+ 528 535
+ 168 536
v n15
* 19 36
* 0 27
+ 539 540
+ 541 534
+ 538 542
+ 172 543
= 537 544
v n12
* 19 41
+ 532 547
+ 529 540
+ 548 549
+ 550 534
+ 546 551
+ 179 552
v n13
* 19 45
+ 555 533
+ 556 549
+ 557 534
+ 554 558
+ 184 559
= 553 560
imp 561 48
imp 545 562
imp 563 48
imp 564 48
all 565
imp 566 48
imp 567 48
all 568
imp 569 48
imp 570 48
all 571
imp 572 48
imp 573 48
all 574
imp 575 48
imp 466 90
imp 64 577
imp 576 578
all 579
all 580
all 581
all 582
all 583
all 584
all 585
all 586
all 587
all 588
all 589
all 590
imp 506 90
imp 64 592
imp 576 593
all 594
all 595
all 596
all 597
all 598
all 599
all 600
all 601
all 602
all 603
all 604
all 605
imp 606 48
imp 591 607
imp 608 48
imp 609 48
imp 527 610
imp 611 48
imp 612 48
imp 487 613
imp 614 48
imp 615 48
imp 414 616
imp 617 48
imp 618 48
imp 370 619
imp 620 48
imp 621 48
imp 301 622
imp 623 48
imp 624 48
imp 232 625
imp 626 48
imp 627 48
imp 162 628
imp 629 48
imp 630 48
imp 152 631
imp 632 48
imp 633 487
imp 633 527
imp 633 591
imp 633 606
* 17 20
= 638 0
* 5 1
= 640 0
imp 641 48
imp 639 642
imp 643 48
* 36 36
* 27 27
+ 645 646
* 41 45
* 45 41
+ 648 649
+ 647 650
+ 651 20
* 27 36
* 36 27
+ 653 654
* 45 45
* 41 41
+ 656 657
+ 655 658
+ 659 17
= 652 660
* 36 45
* 27 41
+ 662 663
* 45 36
* 41 27
+ 665 666
+ 664 667
+ 668 650
+ 669 1
* 27 45
* 36 41
+ 671 672
* 41 36
* 45 27
+ 674 675
+ 673 676
+ 677 658
+ 678 5
= 670 679
imp 680 48
imp 661 681
imp 682 48
* 17 36
* 20 27
+ 684 685
* 1 45
* 5 41
+ 687 688
+ 686 689
+ 690 65
* 20 36
* 17 27
+ 692 693
* 5 45
* 1 41
+ 695 696
+ 694 697
+ 698 67
= 691 699
* 17 45
* 20 41
+ 701 702
* 5 36
* 1 27
+ 704 705
+ 703 706
+ 707 689
+ 708 70
* 20 45
* 17 41
+ 710 711
* 1 36
* 5 27
+ 713 714
+ 712 715
+ 716 697
+ 717 72
= 709 718
imp 719 48
imp 700 720
imp 721 48
imp 722 48
imp 683 723
imp 724 48
imp 725 48
all 726
imp 727 48
imp 728 48
all 729
imp 730 48
imp 731 48
all 732
imp 733 48
imp 734 48
all 735
imp 736 48
imp 737 48
imp 644 738
imp 739 48
imp 740 48
all 741
imp 742 48
imp 743 48
all 744
imp 745 48
imp 746 48
all 747
imp 748 48
imp 749 48
all 750
imp 751 48
all 752
all 753
all 754
all 755
* 538 538
* 528 528
+ 757 758
* 546 554
* 554 546
+ 760 761
+ 759 762
+ 763 20
* 528 538
* 538 528
+ 765 766
* 554 554
* 546 546
+ 768 769
+ 767 770
+ 771 17
= 764 772
* 538 554
* 528 546
+ 774 775
* 554 538
* 546 528
+ 777 778
+ 776 779
+ 780 762
+ 781 1
* 528 554
* 538 546
+ 783 784
* 546 538
* 554 528
+ 786 787
+ 785 788
+ 789 770
+ 790 5
= 782 791
imp 792 48
imp 773 793
imp 794 48
* 17 538
* 20 528
+ 796 797
* 1 554
* 5 546
+ 799 800
+ 798 801
+ 802 27
* 20 538
* 17 528
+ 804 805
* 5 554
* 1 546
+ 807 808
+ 806 809
+ 810 36
= 803 811
* 17 554
* 20 546
+ 813 814
* 5 538
* 1 528
+ 816 817
+ 815 818
+ 819 801
+ 820 41
* 20 554
* 17 546
+ 822 823
* 1 538
* 5 528
+ 825 826
+ 824 827
+ 828 809
+ 829 45
= 821 830
imp 831 48
imp 812 832
imp 833 48
imp 834 48
imp 795 835
imp 836 48
imp 837 48
all 838
imp 839 48
imp 840 48
all 841
imp 842 48
imp 843 48
all 844
imp 845 48
imp 846 48
all 847
imp 848 48
+ 802 65
+ 810 67
= 850 851
+ 820 70
+ 829 72
= 853 854
imp 855 48
imp 852 856
imp 857 48
imp 858 48
imp 795 859
imp 860 48
imp 861 48
all 862
imp 863 48
imp 864 48
all 865
imp 866 48
imp 867 48
all 868
imp 869 48
imp 870 48
all 871
imp 872 48
+ 67 20
+ 65 17
= 874 875
+ 72 1
+ 70 5
= 877 878
imp 879 48
imp 876 880
imp 881 48
imp 873 882
imp 849 883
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
+ 36 65
+ 27 67
= 897 898
+ 45 70
+ 41 72
= 900 901
imp 902 48
imp 899 903
imp 904 48
imp 905 737
imp 873 906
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
v n23
v n19
* 920 921
v n22
v n18
* 923 924
+ 922 925
v n20
v n17
* 927 928
v n21
v n16
* 930 931
+ 929 932
+ 926 933
+ 934 528
* 923 921
* 920 924
+ 936 937
* 930 928
* 927 931
+ 939 940
+ 938 941
+ 942 538
= 935 943
* 920 928
* 923 931
+ 945 946
* 930 921
* 927 924
+ 948 949
+ 947 950
+ 951 933
+ 952 546
* 923 928
* 920 931
+ 954 955
* 927 921
* 930 924
+ 957 958
+ 956 959
+ 960 941
+ 961 554
= 953 962
imp 963 48
imp 944 964
imp 965 48
v n27
* 967 967
v n26
* 969 969
+ 968 970
v n24
v n25
* 972 973
* 973 972
+ 974 975
+ 971 976
+ 977 20
* 969 967
* 967 969
+ 979 980
* 973 973
* 972 972
+ 982 983
+ 981 984
+ 985 17
= 978 986
* 967 973
* 969 972
+ 988 989
* 973 967
* 972 969
+ 991 992
+ 990 993
+ 994 976
+ 995 1
* 969 973
* 967 972
+ 997 998
* 972 967
* 973 969
+ 1000 1001
+ 999 1002
+ 1003 984
+ 1004 5
= 996 1005
imp 1006 48
imp 987 1007
imp 1008 48
* 17 967
* 20 969
+ 1010 1011
* 1 973
* 5 972
+ 1013 1014
+ 1012 1015
+ 1016 528
* 20 967
* 17 969
+ 1018 1019
* 5 973
* 1 972
+ 1021 1022
+ 1020 1023
+ 1024 538
= 1017 1025
* 17 973
* 20 972
+ 1027 1028
* 5 967
* 1 969
+ 1030 1031
+ 1029 1032
+ 1033 1015
+ 1034 546
* 20 973
* 17 972
+ 1036 1037
* 1 967
* 5 969
+ 1039 1040
+ 1038 1041
+ 1042 1023
+ 1043 554
= 1035 1044
imp 1045 48
imp 1026 1046
imp 1047 48
imp 1048 48
imp 1009 1049
imp 1050 48
imp 1051 48
all 1052
imp 1053 48
imp 1054 48
all 1055
imp 1056 48
imp 1057 48
all 1058
imp 1059 48
imp 1060 48
all 1061
imp 1062 48
* 920 920
* 923 923
+ 1064 1065
* 927 930
* 930 927
+ 1067 1068
+ 1066 1069
+ 1070 20
* 923 920
* 920 923
+ 1072 1073
* 930 930
* 927 927
+ 1075 1076
+ 1074 1077
+ 1078 17
= 1071 1079
* 920 930
* 923 927
+ 1081 1082
* 930 920
* 927 923
+ 1084 1085
+ 1083 1086
+ 1087 1069
+ 1088 1
* 923 930
* 920 927
+ 1090 1091
* 927 920
* 930 923
+ 1093 1094
+ 1092 1095
+ 1096 1077
+ 1097 5
= 1089 1098
imp 1099 48
imp 1080 1100
imp 1101 48
* 17 920
* 20 923
+ 1103 1104
* 1 930
* 5 927
+ 1106 1107
+ 1105 1108
+ 1109 27
* 20 920
* 17 923
+ 1111 1112
* 5 930
* 1 927
+ 1114 1115
+ 1113 1116
+ 1117 36
= 1110 1118
* 17 930
* 20 927
+ 1120 1121
* 5 920
* 1 923
+ 1123 1124
+ 1122 1125
+ 1126 1108
+ 1127 41
* 20 930
* 17 927
+ 1129 1130
* 1 920
* 5 923
+ 1132 1133
+ 1131 1134
+ 1135 1116
+ 1136 45
= 1128 1137
imp 1138 48
imp 1119 1139
imp 1140 48
imp 1141 48
imp 1102 1142
imp 1143 48
imp 1144 48
all 1145
imp 1146 48
imp 1147 48
all 1148
imp 1149 48
imp 1150 48
all 1151
imp 1152 48
imp 1153 48
all 1154
imp 1155 48
+ 105 20
+ 97 17
= 1157 1158
+ 124 1
+ 115 5
= 1160 1161
imp 1162 48
imp 1159 1163
imp 1164 48
* 921 921
* 924 924
+ 1166 1167
* 931 928
* 928 931
+ 1169 1170
+ 1168 1171
+ 1172 20
* 924 921
* 921 924
+ 1174 1175
* 928 928
* 931 931
+ 1177 1178
+ 1176 1179
+ 1180 17
= 1173 1181
* 921 928
* 924 931
+ 1183 1184
* 928 921
* 931 924
+ 1186 1187
+ 1185 1188
+ 1189 1171
+ 1190 1
* 924 928
* 921 931
+ 1192 1193
* 931 921
* 928 924
+ 1195 1196
+ 1194 1197
+ 1198 1179
+ 1199 5
= 1191 1200
imp 1201 48
imp 1182 1202
imp 1203 48
* 17 921
* 20 924
+ 1205 1206
* 1 928
* 5 931
+ 1208 1209
+ 1207 1210
+ 1211 65
* 20 921
* 17 924
+ 1213 1214
* 5 928
* 1 931
+ 1216 1217
+ 1215 1218
+ 1219 67
= 1212 1220
* 17 928
* 20 931
+ 1222 1223
* 5 921
* 1 924
+ 1225 1226
+ 1224 1227
+ 1228 1210
+ 1229 70
* 20 928
* 17 931
+ 1231 1232
* 1 921
* 5 924
+ 1234 1235
+ 1233 1236
+ 1237 1218
+ 1238 72
= 1230 1239
imp 1240 48
imp 1221 1241
imp 1242 48
imp 1243 48
imp 1204 1244
imp 1245 48
imp 1246 48
all 1247
imp 1248 48
imp 1249 48
all 1250
imp 1251 48
imp 1252 48
all 1253
imp 1254 48
imp 1255 48
all 1256
imp 1257 48
imp 1165 1258
imp 1156 1259
imp 1063 1260
imp 966 1261
all 1262
all 1263
all 1264
all 1265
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
all 1282
all 1283
all 1284
all 1285
imp 1258 1165
imp 1156 1287
imp 1063 1288
imp 966 1289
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
+ 967 0
+ 969 0
= 1315 1316
+ 973 0
+ 972 0
= 1318 1319
imp 1320 48
imp 1317 1321
imp 1322 48
imp 1323 48
* 967 920
* 969 923
+ 1325 1326
* 972 930
* 973 927
+ 1328 1329
+ 1327 1330
v n38
+ 1331 1332
* 969 920
* 967 923
+ 1334 1335
* 973 930
* 972 927
+ 1337 1338
+ 1336 1339
v n39
+ 1340 1341
= 1333 1342
* 967 930
* 969 927
+ 1344 1345
* 973 920
* 972 923
+ 1347 1348
+ 1346 1349
+ 1350 1330
v n36
+ 1351 1352
* 969 930
* 967 927
+ 1354 1355
* 972 920
* 973 923
+ 1357 1358
+ 1356 1359
+ 1360 1339
v n37
+ 1361 1362
= 1353 1363
imp 1364 48
imp 1343 1365
imp 1366 48
* 967 921
* 969 924
+ 1368 1369
* 972 928
* 973 931
+ 1371 1372
+ 1370 1373
v n30
+ 1374 1375
* 969 921
* 967 924
+ 1377 1378
* 973 928
* 972 931
+ 1380 1381
+ 1379 1382
v n31
+ 1383 1384
= 1376 1385
* 967 928
* 969 931
+ 1387 1388
* 973 921
* 972 924
+ 1390 1391
+ 1389 1392
+ 1393 1373
v n28
+ 1394 1395
* 969 928
* 967 931
+ 1397 1398
* 972 921
* 973 924
+ 1400 1401
+ 1399 1402
+ 1403 1382
v n29
+ 1404 1405
= 1396 1406
imp 1407 48
imp 1386 1408
imp 1409 48
+ 977 528
+ 985 538
= 1411 1412
+ 995 546
+ 1004 554
= 1414 1415
imp 1416 48
imp 1413 1417
imp 1418 48
* 538 967
* 528 969
+ 1420 1421
* 546 973
* 554 972
+ 1423 1424
+ 1422 1425
+ 1426 27
* 528 967
* 538 969
+ 1428 1429
* 554 973
* 546 972
+ 1431 1432
+ 1430 1433
+ 1434 36
= 1427 1435
* 538 973
* 528 972
+ 1437 1438
* 554 967
* 546 969
+ 1440 1441
+ 1439 1442
+ 1443 1425
+ 1444 41
* 528 973
* 538 972
+ 1446 1447
* 546 967
* 554 969
+ 1449 1450
+ 1448 1451
+ 1452 1433
+ 1453 45
= 1445 1454
imp 1455 48
imp 1436 1456
imp 1457 48
v n35
* 1459 1459
v n34
* 1461 1461
+ 1460 1462
v n32
v n33
* 1464 1465
* 1465 1464
+ 1466 1467
+ 1463 1468
+ 1469 20
* 1461 1459
* 1459 1461
+ 1471 1472
* 1465 1465
* 1464 1464
+ 1474 1475
+ 1473 1476
+ 1477 17
= 1470 1478
* 1459 1465
* 1461 1464
+ 1480 1481
* 1465 1459
* 1464 1461
+ 1483 1484
+ 1482 1485
+ 1486 1468
+ 1487 1
* 1461 1465
* 1459 1464
+ 1489 1490
* 1464 1459
* 1465 1461
+ 1492 1493
+ 1491 1494
+ 1495 1476
+ 1496 5
= 1488 1497
imp 1498 48
imp 1479 1499
imp 1500 48
* 17 1459
* 20 1461
+ 1502 1503
* 1 1465
* 5 1464
+ 1505 1506
+ 1504 1507
+ 1508 65
* 20 1459
* 17 1461
+ 1510 1511
* 5 1465
* 1 1464
+ 1513 1514
+ 1512 1515
+ 1516 67
= 1509 1517
* 17 1465
* 20 1464
+ 1519 1520
* 5 1459
* 1 1461
+ 1522 1523
+ 1521 1524
+ 1525 1507
+ 1526 70
* 20 1465
* 17 1464
+ 1528 1529
* 1 1459
* 5 1461
+ 1531 1532
+ 1530 1533
+ 1534 1515
+ 1535 72
= 1527 1536
imp 1537 48
imp 1518 1538
imp 1539 48
imp 1540 48
imp 1501 1541
imp 1542 48
imp 1543 48
all 1544
imp 1545 48
imp 1546 48
all 1547
imp 1548 48
imp 1549 48
all 1550
imp 1551 48
imp 1552 48
all 1553
imp 1554 48
* 1341 1459
* 1332 1461
+ 1556 1557
* 1352 1465
* 1362 1464
+ 1559 1560
+ 1558 1561
+ 1562 20
* 1332 1459
* 1341 1461
+ 1564 1565
* 1362 1465
* 1352 1464
+ 1567 1568
+ 1566 1569
+ 1570 17
= 1563 1571
* 1341 1465
* 1332 1464
+ 1573 1574
* 1362 1459
* 1352 1461
+ 1576 1577
+ 1575 1578
+ 1579 1561
+ 1580 1
* 1332 1465
* 1341 1464
+ 1582 1583
* 1352 1459
* 1362 1461
+ 1585 1586
+ 1584 1587
+ 1588 1569
+ 1589 5
= 1581 1590
imp 1591 48
imp 1572 1592
imp 1593 48
* 538 67
* 528 65
+ 1595 1596
* 546 72
* 554 70
+ 1598 1599
+ 1597 1600
* 923 1459
* 920 1461
+ 1602 1603
* 930 1465
* 927 1464
+ 1605 1606
+ 1604 1607
+ 1601 1608
* 528 67
* 538 65
+ 1610 1611
* 554 72
* 546 70
+ 1613 1614
+ 1612 1615
* 920 1459
* 923 1461
+ 1617 1618
* 927 1465
* 930 1464
+ 1620 1621
+ 1619 1622
+ 1616 1623
= 1609 1624
* 538 72
* 528 70
+ 1626 1627
* 554 67
* 546 65
+ 1629 1630
+ 1628 1631
+ 1632 1600
* 923 1465
* 920 1464
+ 1634 1635
* 927 1459
* 930 1461
+ 1637 1638
+ 1636 1639
+ 1640 1607
+ 1633 1641
* 528 72
* 538 70
+ 1643 1644
* 546 67
* 554 65
+ 1646 1647
+ 1645 1648
+ 1649 1615
* 920 1465
* 923 1464
+ 1651 1652
* 930 1459
* 927 1461
+ 1654 1655
+ 1653 1656
+ 1657 1622
+ 1650 1658
= 1642 1659
imp 1660 48
imp 1625 1661
imp 1662 48
imp 1594 1663
imp 1555 1664
imp 1156 1665
imp 1458 1666
imp 1419 1667
imp 1410 1668
imp 1367 1669
imp 1324 1670
all 1671
all 1672
all 1673
all 1674
all 1675
all 1676
all 1677
all 1678
all 1679
all 1680
all 1681
all 1682
all 1683
all 1684
all 1685
all 1686
all 1687
all 1688
all 1689
all 1690
all 1691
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
all 1708
all 1709
all 1710
imp 1711 48
imp 1314 1712
imp 1713 48
imp 1714 48
imp 1286 1715
imp 1716 48
imp 1717 48
imp 919 1718
imp 1719 48
imp 1720 48
imp 896 1721
imp 1722 48
imp 1723 48
imp 756 1724
imp 1725 48
imp 1726 756
+ 0 0
= 1728 1728
+ 165 0
= 1728 1730
imp 1731 48
imp 1729 1732
imp 1733 48
imp 1734 48
+ 304 0
= 1728 1736
imp 1737 48
imp 1737 1738
imp 1739 48
imp 1740 48
* 0 538
* 19 528
+ 1742 1743
* 0 554
* 19 546
+ 1745 1746
+ 1744 1747
* 0 1384
* 0 1375
+ 1749 1750
* 19 1405
* 0 1395
+ 1752 1753
+ 1751 1754
+ 1461 1755
+ 1748 1756
* 19 538
* 0 528
+ 1758 1759
* 19 554
* 0 546
+ 1761 1762
+ 1760 1763
* 0 1405
* 19 1395
+ 1765 1766
+ 1751 1767
+ 1459 1768
+ 1764 1769
= 1757 1770
+ 1747 1760
+ 1772 1747
+ 1765 1753
* 19 1375
+ 1749 1775
+ 1774 1776
+ 1777 1754
+ 1464 1778
+ 1773 1779
+ 1763 1744
+ 1781 1763
* 19 1384
+ 1783 1750
+ 1774 1784
+ 1785 1767
+ 1465 1786
+ 1782 1787
= 1780 1788
imp 1789 48
imp 1771 1790
imp 1791 48
+ 531 548
+ 1784 1767
+ 1461 1794
+ 1793 1795
+ 541 556
+ 1776 1754
+ 1459 1798
+ 1797 1799
= 1796 1800
+ 548 541
+ 1802 548
+ 1754 1784
+ 1804 1767
+ 1464 1805
+ 1803 1806
+ 556 531
+ 1808 556
+ 1767 1776
+ 1810 1754
+ 1465 1811
+ 1809 1812
= 1807 1813
imp 1814 48
imp 1801 1815
imp 1816 48
* 165 72
+ 1818 375
+ 423 1819
+ 1820 969
* 165 70
+ 382 1822
+ 423 1823
+ 1824 967
= 1821 1825
* 165 65
+ 379 1827
+ 415 1828
+ 1829 1819
+ 1830 972
* 165 67
+ 1832 372
+ 415 1833
+ 1834 1823
+ 1835 973
= 1831 1836
imp 1837 48
imp 1826 1838
imp 1839 48
* 1384 1384
* 1375 1375
+ 1841 1842
* 1395 1405
* 1405 1395
+ 1844 1845
+ 1843 1846
+ 1847 20
* 1375 1384
* 1384 1375
+ 1849 1850
* 1405 1405
* 1395 1395
+ 1852 1853
+ 1851 1854
+ 1855 17
= 1848 1856
* 1384 1405
* 1375 1395
+ 1858 1859
* 1405 1384
* 1395 1375
+ 1861 1862
+ 1860 1863
+ 1864 1846
+ 1865 1
* 1375 1405
* 1384 1395
+ 1867 1868
* 1395 1384
* 1405 1375
+ 1870 1871
+ 1869 1872
+ 1873 1854
+ 1874 5
= 1866 1875
imp 1876 48
imp 1857 1877
imp 1878 48
* 17 1384
* 20 1375
+ 1880 1881
* 1 1405
* 5 1395
+ 1883 1884
+ 1882 1885
+ 1886 923
* 20 1384
* 17 1375
+ 1888 1889
* 5 1405
* 1 1395
+ 1891 1892
+ 1890 1893
+ 1894 920
= 1887 1895
* 17 1405
* 20 1395
+ 1897 1898
* 5 1384
* 1 1375
+ 1900 1901
+ 1899 1902
+ 1903 1885
+ 1904 927
* 20 1405
* 17 1395
+ 1906 1907
* 1 1384
* 5 1375
+ 1909 1910
+ 1908 1911
+ 1912 1893
+ 1913 930
= 1905 1914
imp 1915 48
imp 1896 1916
imp 1917 48
imp 1918 48
imp 1879 1919
imp 1920 48
imp 1921 48
all 1922
imp 1923 48
imp 1924 48
all 1925
imp 1926 48
imp 1927 48
all 1928
imp 1929 48
imp 1930 48
all 1931
imp 1932 48
+ 1784 1774
+ 1459 1934
* 1769 1799
* 1756 1795
+ 1936 1937
* 1779 1812
* 1787 1806
+ 1939 1940
+ 1938 1941
* 1935 1942
+ 1776 1774
+ 1461 1944
* 1756 1799
* 1769 1795
+ 1946 1947
* 1787 1812
* 1779 1806
+ 1949 1950
+ 1948 1951
* 1945 1952
+ 1943 1953
+ 1767 1751
+ 1955 1774
+ 1464 1956
* 1769 1812
* 1756 1806
+ 1958 1959
* 1787 1799
* 1779 1795
+ 1961 1962
+ 1960 1963
+ 1964 1941
* 1957 1965
+ 1754 1751
+ 1967 1774
+ 1465 1968
* 1756 1812
* 1769 1806
+ 1970 1971
* 1779 1799
* 1787 1795
+ 1973 1974
+ 1972 1975
+ 1976 1951
* 1969 1977
+ 1966 1978
+ 1954 1979
+ 1980 942
* 1945 1942
* 1935 1952
+ 1982 1983
* 1969 1965
* 1957 1977
+ 1985 1986
+ 1984 1987
+ 1988 934
= 1981 1989
* 1935 1965
* 1945 1977
+ 1991 1992
* 1969 1942
* 1957 1952
+ 1994 1995
+ 1993 1996
+ 1997 1979
+ 1998 961
* 1945 1965
* 1935 1977
+ 2000 2001
* 1957 1942
* 1969 1952
+ 2003 2004
+ 2002 2005
+ 2006 1987
+ 2007 952
= 1999 2008
imp 2009 48
imp 1990 2010
imp 2011 48
* 538 36
* 528 27
+ 2013 2014
* 546 45
* 554 41
+ 2016 2017
+ 2015 2018
* 1935 2019
* 528 36
* 538 27
+ 2021 2022
* 554 45
* 546 41
+ 2024 2025
+ 2023 2026
* 1945 2027
+ 2020 2028
* 538 45
* 528 41
+ 2030 2031
* 554 36
* 546 27
+ 2033 2034
+ 2032 2035
+ 2036 2018
* 1957 2037
* 528 45
* 538 41
+ 2039 2040
* 546 36
* 554 27
+ 2042 2043
+ 2041 2044
+ 2045 2026
* 1969 2046
+ 2038 2047
+ 2029 2048
* 920 17
* 923 20
+ 2050 2051
* 927 5
* 930 1
+ 2053 2054
+ 2052 2055
* 304 2056
* 923 17
* 920 20
+ 2058 2059
* 930 5
* 927 1
+ 2061 2062
+ 2060 2063
* 0 2064
+ 2057 2065
* 920 5
* 923 1
+ 2067 2068
* 930 17
* 927 20
+ 2070 2071
+ 2069 2072
+ 2073 2055
* 0 2074
* 923 5
* 920 1
+ 2076 2077
* 927 17
* 930 20
+ 2079 2080
+ 2078 2081
+ 2082 2063
* 304 2083
+ 2075 2084
+ 2066 2085
+ 2049 2086
* 1945 2019
* 1935 2027
+ 2088 2089
* 1969 2037
* 1957 2046
+ 2091 2092
+ 2090 2093
* 0 2056
* 304 2064
+ 2095 2096
* 304 2074
* 0 2083
+ 2098 2099
+ 2097 2100
+ 2094 2101
= 2087 2102
* 1935 2037
* 1945 2046
+ 2104 2105
* 1969 2019
* 1957 2027
+ 2107 2108
+ 2106 2109
+ 2110 2048
+ 2100 2066
+ 2112 2085
+ 2111 2113
* 1945 2037
* 1935 2046
+ 2115 2116
* 1957 2019
* 1969 2027
+ 2118 2119
+ 2117 2120
+ 2121 2093
+ 2085 2097
+ 2123 2100
+ 2122 2124
= 2114 2125
imp 2126 48
imp 2103 2127
imp 2128 48
imp 2012 2129
imp 737 2130
imp 1933 2131
imp 1840 2132
imp 1817 2133
imp 1792 2134
all 2135
all 2136
all 2137
all 2138
all 2139
all 2140
all 2141
all 2142
all 2143
all 2144
all 2145
all 2146
all 2147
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
all 2164
all 2165
all 2166
all 2167
all 2168
all 2169
all 2170
* 304 528
+ 1742 2172
* 304 554
+ 2174 1762
+ 2173 2175
* 0 920
* 19 923
+ 2177 2178
* 0 930
* 0 927
+ 2180 2181
+ 2179 2182
+ 969 2183
+ 2176 2184
* 304 538
+ 2186 1759
* 304 546
+ 1745 2188
+ 2187 2189
* 19 920
* 0 923
+ 2191 2192
+ 2193 2182
+ 967 2194
+ 2190 2195
= 2185 2196
+ 2189 2173
+ 2198 2175
* 19 927
+ 2180 2200
+ 2177 2192
+ 2201 2202
+ 2203 2182
+ 972 2204
+ 2199 2205
+ 2175 2187
+ 2207 2189
* 19 930
+ 2209 2181
+ 2210 2202
+ 2211 2182
+ 973 2212
+ 2208 2213
= 2206 2214
imp 2215 48
imp 2197 2216
imp 2217 48
* 2195 105
* 2184 97
+ 2219 2220
* 2205 124
* 2213 115
+ 2222 2223
+ 2221 2224
* 921 17
* 924 20
+ 2226 2227
* 931 5
* 928 1
+ 2229 2230
+ 2228 2231
* 304 2232
* 924 17
* 921 20
+ 2234 2235
* 928 5
* 931 1
+ 2237 2238
+ 2236 2239
* 0 2240
+ 2233 2241
* 921 5
* 924 1
+ 2243 2244
* 928 17
* 931 20
+ 2246 2247
+ 2245 2248
+ 2249 2231
* 0 2250
* 924 5
* 921 1
+ 2252 2253
* 931 17
* 928 20
+ 2255 2256
+ 2254 2257
+ 2258 2239
* 304 2259
+ 2251 2260
+ 2242 2261
+ 2225 2262
* 2184 105
* 2195 97
+ 2264 2265
* 2213 124
* 2205 115
+ 2267 2268
+ 2266 2269
* 0 2232
* 304 2240
+ 2271 2272
* 304 2250
* 0 2259
+ 2274 2275
+ 2273 2276
+ 2270 2277
= 2263 2278
* 2195 124
* 2184 115
+ 2280 2281
* 2213 105
* 2205 97
+ 2283 2284
+ 2282 2285
+ 2286 2224
+ 2276 2242
+ 2288 2261
+ 2287 2289
* 2184 124
* 2195 115
+ 2291 2292
* 2205 105
* 2213 97
+ 2294 2295
+ 2293 2296
+ 2297 2269
+ 2261 2273
+ 2299 2276
+ 2298 2300
= 2290 2301
imp 2302 48
imp 2279 2303
imp 2304 48
* 538 105
* 528 97
+ 2306 2307
* 546 124
* 554 115
+ 2309 2310
+ 2308 2311
+ 2312 2240
* 528 105
* 538 97
+ 2314 2315
* 554 124
* 546 115
+ 2317 2318
+ 2316 2319
+ 2320 2232
= 2313 2321
* 538 124
* 528 115
+ 2323 2324
* 554 105
* 546 97
+ 2326 2327
+ 2325 2328
+ 2329 2311
+ 2330 2259
* 528 124
* 538 115
+ 2332 2333
* 546 105
* 554 97
+ 2335 2336
+ 2334 2337
+ 2338 2319
+ 2339 2250
= 2331 2340
imp 2341 48
imp 2322 2342
imp 2343 48
imp 2305 2344
imp 2218 2345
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
all 2356
all 2357
all 2358
all 2359
all 2360
all 2361
all 2362
all 2363
all 2364
all 2365
all 2366
all 2367
all 2368
all 2369
all 2370
all 2371
all 2372
all 2373
imp 2374 48
imp 2171 2375
imp 2376 48
imp 2377 48
imp 1741 2378
imp 2379 48
imp 2380 48
imp 1735 2381
imp 2382 48
imp 2383 2171
+ 17 1
+ 20 5
= 2385 2386
+ 5 20
+ 1 17
= 2388 2389
imp 2387 2390
all 2391
all 2392
all 2393
all 2394
+ 17 65
+ 20 67
= 2396 2397
+ 5 70
+ 1 72
= 2399 2400
imp 2401 48
imp 2398 2402
imp 2403 48
imp 882 2404
all 2405
all 2406
all 2407
all 2408
all 2409
all 2410
all 2411
all 2412
imp 633 152
imp 633 370
imp 2383 2374
* 0 921
* 0 924
+ 2417 2418
* 19 928
* 0 931
+ 2420 2421
+ 2419 2422
+ 923 2423
+ 26 2424
* 0 928
* 19 931
+ 2426 2427
+ 2419 2428
+ 920 2429
+ 35 2430
= 2425 2431
+ 2426 2421
* 19 924
+ 2417 2434
+ 2433 2435
+ 2436 2422
+ 927 2437
+ 40 2438
* 19 921
+ 2440 2418
+ 2433 2441
+ 2442 2428
+ 930 2443
+ 44 2444
= 2439 2445
imp 2446 48
imp 2432 2447
imp 2448 48
imp 2449 48
all 2450
imp 2451 48
imp 2452 48
all 2453
imp 2454 48
imp 2455 48
all 2456
imp 2457 48
imp 2458 48
all 2459
imp 2460 48
+ 2441 2428
+ 923 2462
+ 26 2463
+ 2435 2422
+ 920 2465
+ 35 2466
= 2464 2467
+ 2422 2441
+ 2469 2428
+ 927 2470
+ 40 2471
+ 2428 2435
+ 2473 2422
+ 930 2474
+ 44 2475
= 2472 2476
imp 2477 48
imp 2468 2478
imp 2479 48
imp 2480 48
all 2481
imp 2482 48
imp 2483 48
all 2484
imp 2485 48
imp 2486 48
all 2487
imp 2488 48
imp 2489 48
all 2490
imp 2491 48
hyp
* 304 924
+ 2417 2494
* 304 928
+ 2496 2421
+ 2495 2497
* 0 1352
* 19 1459
+ 2499 2500
* 0 1461
* 0 1465
+ 2502 2503
+ 2501 2504
+ 1341 2505
+ 2498 2506
* 304 921
+ 2508 2418
* 304 931
+ 2426 2510
+ 2509 2511
v n40
* 19 1352
* 0 1459
+ 2514 2515
+ 2516 2504
+ 2513 2517
+ 2512 2518
= 2507 2519
+ 2511 2495
+ 2521 2497
* 19 1465
+ 2502 2523
+ 2499 2515
+ 2524 2525
+ 2526 2504
+ 1362 2527
+ 2522 2528
+ 2497 2509
+ 2530 2511
* 19 1461
+ 2532 2503
+ 2533 2525
+ 2534 2504
+ 1332 2535
+ 2531 2536
= 2529 2537
imp 2538 48
imp 2520 2539
imp 2540 48
+ 2525 2533
+ 1341 2542
+ 1748 2543
+ 2525 2524
+ 2513 2545
+ 1764 2546
= 2544 2547
+ 2504 2501
+ 2549 2533
+ 1362 2550
+ 1773 2551
+ 2504 2516
+ 2553 2524
+ 1332 2554
+ 1782 2555
= 2552 2556
imp 2557 48
imp 2548 2558
imp 2559 48
+ 2516 2524
+ 1341 2561
+ 1793 2562
+ 2501 2533
+ 2513 2564
+ 1797 2565
= 2563 2566
+ 2533 2516
+ 2568 2524
+ 1362 2569
+ 1803 2570
+ 2524 2501
+ 2572 2533
+ 1332 2573
+ 1809 2574
= 2571 2575
imp 2576 48
imp 2567 2577
imp 2578 48
+ 1820 1384
+ 1824 1464
= 2580 2581
+ 1830 1405
+ 1835 1375
= 2583 2584
imp 2585 48
imp 2582 2586
imp 2587 48
* 921 2019
* 924 2027
+ 2589 2590
* 931 2037
* 928 2046
+ 2592 2593
+ 2591 2594
* 967 17
* 1395 20
+ 2596 2597
* 969 5
* 973 1
+ 2599 2600
+ 2598 2601
+ 2595 2602
* 924 2019
* 921 2027
+ 2604 2605
* 928 2037
* 931 2046
+ 2607 2608
+ 2606 2609
* 1395 17
* 967 20
+ 2611 2612
* 973 5
* 969 1
+ 2614 2615
+ 2613 2616
+ 2610 2617
= 2603 2618
* 921 2037
* 924 2046
+ 2620 2621
* 928 2019
* 931 2027
+ 2623 2624
+ 2622 2625
+ 2626 2594
* 967 5
* 1395 1
+ 2628 2629
* 973 17
* 969 20
+ 2631 2632
+ 2630 2633
+ 2634 2601
+ 2627 2635
* 924 2037
* 921 2046
+ 2637 2638
* 931 2019
* 928 2027
+ 2640 2641
+ 2639 2642
+ 2643 2609
* 1395 5
* 967 1
+ 2645 2646
* 969 17
* 973 20
+ 2648 2649
+ 2647 2650
+ 2651 2616
+ 2644 2652
= 2636 2653
imp 2654 48
imp 2619 2655
imp 2656 48
+ 26 924
+ 35 921
= 2658 2659
+ 40 931
+ 44 928
= 2661 2662
imp 2663 48
imp 2660 2664
imp 2665 48
imp 2666 48
all 2667
imp 2668 48
imp 2669 48
all 2670
imp 2671 48
imp 2672 48
all 2673
imp 2674 48
imp 2675 48
all 2676
imp 2677 48
imp 2678 48
+ 26 528
+ 35 538
= 2680 2681
+ 40 546
+ 44 554
= 2683 2684
imp 2685 48
imp 2682 2686
imp 2687 48
imp 2688 48
all 2689
imp 2690 48
imp 2691 48
all 2692
imp 2693 48
imp 2694 48
all 2695
imp 2696 48
imp 2697 48
all 2698
imp 2699 48
imp 2700 48
imp 2701 48
imp 2679 2702
imp 2703 48
imp 2704 48
imp 2657 2705
imp 2706 48
imp 2707 48
imp 737 2708
imp 2709 48
imp 2710 48
imp 2588 2711
imp 2712 48
imp 2713 48
imp 2579 2714
imp 2715 48
imp 2716 48
imp 2560 2717
imp 2718 48
imp 2719 48
imp 2541 2720
imp 2721 48
imp 2722 48
all 2723
imp 2724 48
imp 2725 48
all 2726
imp 2727 48
imp 2728 48
all 2729
imp 2730 48
imp 2731 48
all 2732
imp 2733 48
imp 2734 48
all 2735
imp 2736 48
imp 2737 48
all 2738
imp 2739 48
imp 2740 48
all 2741
imp 2742 48
imp 2743 48
all 2744
imp 2745 48
imp 2746 48
all 2747
imp 2748 48
imp 2749 48
all 2750
imp 2751 48
imp 2752 48
all 2753
imp 2754 48
imp 2755 48
all 2756
imp 2757 48
imp 2758 48
all 2759
imp 2760 48
imp 2761 48
all 2762
imp 2763 48
imp 2764 48
all 2765
imp 2766 48
imp 2767 48
all 2768
imp 2769 48
imp 2770 48
all 2771
imp 2772 48
imp 2773 48
all 2774
imp 2775 48
imp 2776 48
all 2777
imp 2778 48
imp 2779 48
all 2780
imp 2781 48
* 0 1362
+ 2783 2514
+ 2515 2502
+ 2784 2785
+ 2513 2786
+ 2498 2787
v n41
* 19 1362
+ 2790 2499
+ 2791 2785
+ 2789 2792
+ 2512 2793
= 2788 2794
+ 2515 2532
+ 2783 2499
+ 2796 2797
+ 2798 2785
+ 1332 2799
+ 2522 2800
+ 2500 2502
+ 2802 2797
+ 2803 2785
+ 1341 2804
+ 2531 2805
= 2801 2806
imp 2807 48
imp 2795 2808
imp 2809 48
+ 2797 2802
+ 2513 2811
+ 1748 2812
+ 2797 2796
+ 2789 2814
+ 1764 2815
= 2813 2816
+ 2785 2784
+ 2818 2802
+ 1332 2819
+ 1773 2820
+ 2785 2791
+ 2822 2796
+ 1341 2823
+ 1782 2824
= 2821 2825
imp 2826 48
imp 2817 2827
imp 2828 48
+ 2791 2796
+ 2513 2830
+ 1793 2831
+ 2784 2802
+ 2789 2833
+ 1797 2834
= 2832 2835
+ 2802 2791
+ 2837 2796
+ 1332 2838
+ 1803 2839
+ 2796 2784
+ 2841 2802
+ 1341 2842
+ 1809 2843
= 2840 2844
imp 2845 48
imp 2836 2846
imp 2847 48
+ 1820 1464
+ 1824 1465
= 2849 2850
+ 1830 1375
+ 1835 1384
= 2852 2853
imp 2854 48
imp 2851 2855
imp 2856 48
* 1405 20
+ 2611 2858
+ 2628 2615
+ 2859 2860
+ 2595 2861
* 1405 17
+ 2863 2597
+ 2599 2646
+ 2864 2865
+ 2610 2866
= 2862 2867
* 1405 1
+ 2645 2869
+ 2648 2612
+ 2870 2871
+ 2872 2860
+ 2627 2873
* 1405 5
+ 2875 2629
+ 2596 2632
+ 2876 2877
+ 2878 2865
+ 2644 2879
= 2874 2880
imp 2881 48
imp 2868 2882
imp 2883 48
imp 2884 2705
imp 2885 48
imp 2886 48
imp 737 2887
imp 2888 48
imp 2889 48
imp 2857 2890
imp 2891 48
imp 2892 48
imp 2848 2893
imp 2894 48
imp 2895 48
imp 2829 2896
imp 2897 48
imp 2898 48
imp 2810 2899
imp 2900 48
imp 2901 48
all 2902
imp 2903 48
imp 2904 48
all 2905
imp 2906 48
imp 2907 48
all 2908
imp 2909 48
imp 2910 48
all 2911
imp 2912 48
imp 2913 48
all 2914
imp 2915 48
imp 2916 48
all 2917
imp 2918 48
imp 2919 48
all 2920
imp 2921 48
imp 2922 48
all 2923
imp 2924 48
imp 2925 48
all 2926
imp 2927 48
imp 2928 48
all 2929
imp 2930 48
imp 2931 48
all 2932
imp 2933 48
imp 2934 48
all 2935
imp 2936 48
imp 2937 48
all 2938
imp 2939 48
imp 2940 48
all 2941
imp 2942 48
imp 2943 48
all 2944
imp 2945 48
imp 2946 48
all 2947
imp 2948 48
imp 2949 48
all 2950
imp 2951 48
imp 2952 48
all 2953
imp 2954 48
imp 2955 48
all 2956
imp 2957 48
imp 2958 48
all 2959
imp 2960 48
* 0 1332
+ 2962 2790
+ 2963 2525
+ 2789 2964
+ 2498 2965
v n42
* 19 1332
+ 2968 2783
+ 2969 2525
+ 2967 2970
+ 2512 2971
= 2966 2972
+ 2962 2783
+ 2501 2974
+ 2975 2525
+ 1341 2976
+ 2522 2977
+ 2516 2974
+ 2979 2525
+ 2513 2980
+ 2531 2981
= 2978 2982
imp 2983 48
imp 2973 2984
imp 2985 48
+ 2974 2516
+ 2789 2987
+ 1748 2988
+ 2974 2501
+ 2967 2990
+ 1764 2991
= 2989 2992
+ 2525 2963
+ 2994 2516
+ 1341 2995
+ 1773 2996
+ 2525 2969
+ 2998 2501
+ 2513 2999
+ 1782 3000
= 2997 3001
imp 3002 48
imp 2993 3003
imp 3004 48
+ 2969 2501
+ 2789 3006
+ 1793 3007
+ 2963 2516
+ 2967 3009
+ 1797 3010
= 3008 3011
+ 2516 2969
+ 3013 2501
+ 1341 3014
+ 1803 3015
+ 2501 2963
+ 3017 2516
+ 2513 3018
+ 1809 3019
= 3016 3020
imp 3021 48
imp 3012 3022
imp 3023 48
+ 1820 1465
+ 1824 1461
= 3025 3026
+ 1830 1384
+ 1835 1464
= 3028 3029
imp 3030 48
imp 3027 3031
imp 3032 48
* 1375 20
+ 2863 3034
+ 3035 2647
+ 2595 3036
* 1375 17
+ 3038 2858
+ 3039 2630
+ 2610 3040
= 3037 3041
* 1375 1
+ 2875 3043
+ 3044 2598
+ 3045 2647
+ 2627 3046
* 1375 5
+ 3048 2869
+ 3049 2613
+ 3050 2630
+ 2644 3051
= 3047 3052
imp 3053 48
imp 3042 3054
imp 3055 48
imp 3056 2705
imp 3057 48
imp 3058 48
imp 737 3059
imp 3060 48
imp 3061 48
imp 3033 3062
imp 3063 48
imp 3064 48
imp 3024 3065
imp 3066 48
imp 3067 48
imp 3005 3068
imp 3069 48
imp 3070 48
imp 2986 3071
imp 3072 48
imp 3073 48
all 3074
imp 3075 48
imp 3076 48
all 3077
imp 3078 48
imp 3079 48
all 3080
imp 3081 48
imp 3082 48
all 3083
imp 3084 48
imp 3085 48
all 3086
imp 3087 48
imp 3088 48
all 3089
imp 3090 48
imp 3091 48
all 3092
imp 3093 48
imp 3094 48
all 3095
imp 3096 48
imp 3097 48
all 3098
imp 3099 48
imp 3100 48
all 3101
imp 3102 48
imp 3103 48
all 3104
imp 3105 48
imp 3106 48
all 3107
imp 3108 48
imp 3109 48
all 3110
imp 3111 48
imp 3112 48
all 3113
imp 3114 48
imp 3115 48
all 3116
imp 3117 48
imp 3118 48
all 3119
imp 3120 48
imp 3121 48
all 3122
imp 3123 48
imp 3124 48
all 3125
imp 3126 48
imp 3127 48
all 3128
imp 3129 48
imp 3130 48
all 3131
imp 3132 48
* 0 1341
+ 3134 2968
+ 3135 2797
+ 2967 3136
+ 2498 3137
v n43
* 19 1341
+ 3140 2962
+ 3141 2797
+ 3139 3142
+ 2512 3143
= 3138 3144
+ 3134 2962
+ 2784 3146
+ 3147 2797
+ 2513 3148
+ 2522 3149
+ 2791 3146
+ 3151 2797
+ 2789 3152
+ 2531 3153
= 3150 3154
imp 3155 48
imp 3145 3156
imp 3157 48
+ 3146 2791
+ 2967 3159
+ 1748 3160
+ 3146 2784
+ 3139 3162
+ 1764 3163
= 3161 3164
+ 2797 3135
+ 3166 2791
+ 2513 3167
+ 1773 3168
+ 2797 3141
+ 3170 2784
+ 2789 3171
+ 1782 3172
= 3169 3173
imp 3174 48
imp 3165 3175
imp 3176 48
+ 3141 2784
+ 2967 3178
+ 1793 3179
+ 3135 2791
+ 3139 3181
+ 1797 3182
= 3180 3183
+ 2791 3141
+ 3185 2784
+ 2513 3186
+ 1803 3187
+ 2784 3135
+ 3189 2791
+ 2789 3190
+ 1809 3191
= 3188 3192
imp 3193 48
imp 3184 3194
imp 3195 48
+ 1820 1461
+ 1824 1459
= 3197 3198
+ 1830 1464
+ 1835 1465
= 3200 3201
imp 3202 48
imp 3199 3203
imp 3204 48
* 1384 20
+ 3038 3206
+ 3207 2876
+ 2595 3208
* 1384 17
+ 3210 3034
+ 3211 2870
+ 2610 3212
= 3209 3213
* 1384 1
+ 3048 3215
+ 3216 2859
+ 3217 2876
+ 2627 3218
* 1384 5
+ 3220 3043
+ 3221 2864
+ 3222 2870
+ 2644 3223
= 3219 3224
imp 3225 48
imp 3214 3226
imp 3227 48
imp 3228 2705
imp 3229 48
imp 3230 48
imp 737 3231
imp 3232 48
imp 3233 48
imp 3205 3234
imp 3235 48
imp 3236 48
imp 3196 3237
imp 3238 48
imp 3239 48
imp 3177 3240
imp 3241 48
imp 3242 48
imp 3158 3243
imp 3244 48
imp 3245 48
all 3246
imp 3247 48
imp 3248 48
all 3249
imp 3250 48
imp 3251 48
all 3252
imp 3253 48
imp 3254 48
all 3255
imp 3256 48
imp 3257 48
all 3258
imp 3259 48
imp 3260 48
all 3261
imp 3262 48
imp 3263 48
all 3264
imp 3265 48
imp 3266 48
all 3267
imp 3268 48
imp 3269 48
all 3270
imp 3271 48
imp 3272 48
all 3273
imp 3274 48
imp 3275 48
all 3276
imp 3277 48
imp 3278 48
all 3279
imp 3280 48
imp 3281 48
all 3282
imp 3283 48
imp 3284 48
all 3285
imp 3286 48
imp 3287 48
all 3288
imp 3289 48
imp 3290 48
all 3291
imp 3292 48
imp 3293 48
all 3294
imp 3295 48
imp 3296 48
all 3297
imp 3298 48
imp 3299 48
all 3300
imp 3301 48
imp 3302 48
all 3303
imp 3304 48
+ 2193 2201
+ 969 3306
+ 26 3307
+ 2179 2210
+ 967 3309
+ 35 3310
= 3308 3311
+ 2210 2193
+ 3313 2201
+ 972 3314
+ 40 3315
+ 2201 2179
+ 3317 2210
+ 973 3318
+ 44 3319
= 3316 3320
imp 3321 48
imp 3312 3322
imp 3323 48
imp 3324 48
all 3325
imp 3326 48
imp 3327 48
all 3328
imp 3329 48
imp 3330 48
all 3331
imp 3332 48
imp 3333 48
all 3334
* 0 2513
+ 3336 3140
+ 3337 2974
+ 3139 3338
+ 2498 3339
v n44
* 19 2513
+ 3342 3134
+ 3343 2974
+ 3341 3344
+ 2512 3345
= 3340 3346
+ 3336 3134
+ 2963 3348
+ 3349 2974
+ 2789 3350
+ 2522 3351
+ 2969 3348
+ 3353 2974
+ 2967 3354
+ 2531 3355
= 3352 3356
imp 3357 48
imp 3347 3358
imp 3359 48
+ 3348 2969
+ 3139 3361
+ 1748 3362
+ 3348 2963
+ 3341 3364
+ 1764 3365
= 3363 3366
+ 2974 3337
+ 3368 2969
+ 2789 3369
+ 1773 3370
+ 2974 3343
+ 3372 2963
+ 2967 3373
+ 1782 3374
= 3371 3375
imp 3376 48
imp 3367 3377
imp 3378 48
+ 3343 2963
+ 3139 3380
+ 1793 3381
+ 3337 2969
+ 3341 3383
+ 1797 3384
= 3382 3385
+ 2969 3343
+ 3387 2963
+ 2789 3388
+ 1803 3389
+ 2963 3337
+ 3391 2969
+ 2967 3392
+ 1809 3393
= 3390 3394
imp 3395 48
imp 3386 3396
imp 3397 48
+ 1820 1459
+ 1824 1352
= 3399 3400
+ 1830 1465
+ 1835 1461
= 3402 3403
imp 3404 48
imp 3401 3405
imp 3406 48
* 1464 20
+ 3210 3408
+ 3409 3049
+ 2595 3410
* 1464 17
+ 3412 3206
+ 3413 3044
+ 2610 3414
= 3411 3415
* 1464 1
+ 3220 3417
+ 3418 3035
+ 3419 3049
+ 2627 3420
* 1464 5
+ 3422 3215
+ 3423 3039
+ 3424 3044
+ 2644 3425
= 3421 3426
imp 3427 48
imp 3416 3428
imp 3429 48
imp 3430 2705
imp 3431 48
imp 3432 48
imp 737 3433
imp 3434 48
imp 3435 48
imp 3407 3436
imp 3437 48
imp 3438 48
imp 3398 3439
imp 3440 48
imp 3441 48
imp 3379 3442
imp 3443 48
imp 3444 48
imp 3360 3445
imp 3446 48
imp 3447 48
all 3448
imp 3449 48
imp 3450 48
all 3451
imp 3452 48
imp 3453 48
all 3454
imp 3455 48
imp 3456 48
all 3457
imp 3458 48
imp 3459 48
all 3460
imp 3461 48
imp 3462 48
all 3463
imp 3464 48
imp 3465 48
all 3466
imp 3467 48
imp 3468 48
all 3469
imp 3470 48
imp 3471 48
all 3472
imp 3473 48
imp 3474 48
all 3475
imp 3476 48
imp 3477 48
all 3478
imp 3479 48
imp 3480 48
all 3481
imp 3482 48
imp 3483 48
all 3484
imp 3485 48
imp 3486 48
all 3487
imp 3488 48
imp 3489 48
all 3490
imp 3491 48
imp 3492 48
all 3493
imp 3494 48
imp 3495 48
all 3496
imp 3497 48
imp 3498 48
all 3499
imp 3500 48
imp 3501 48
all 3502
imp 3503 48
imp 3504 48
all 3505
imp 3506 48
* 0 2789
+ 3508 3342
+ 3509 3146
+ 3341 3510
+ 2498 3511
v n45
* 19 2789
+ 3514 3336
+ 3515 3146
+ 3513 3516
+ 2512 3517
= 3512 3518
+ 3508 3336
+ 3135 3520
+ 3521 3146
+ 2967 3522
+ 2522 3523
+ 3141 3520
+ 3525 3146
+ 3139 3526
+ 2531 3527
= 3524 3528
imp 3529 48
imp 3519 3530
imp 3531 48
+ 3520 3141
+ 3341 3533
+ 1748 3534
+ 3520 3135
+ 3513 3536
+ 1764 3537
= 3535 3538
+ 3146 3509
+ 3540 3141
+ 2967 3541
+ 1773 3542
+ 3146 3515
+ 3544 3135
+ 3139 3545
+ 1782 3546
= 3543 3547
imp 3548 48
imp 3539 3549
imp 3550 48
+ 3515 3135
+ 3341 3552
+ 1793 3553
+ 3509 3141
+ 3513 3555
+ 1797 3556
= 3554 3557
+ 3141 3515
+ 3559 3135
+ 2967 3560
+ 1803 3561
+ 3135 3509
+ 3563 3141
+ 3139 3564
+ 1809 3565
= 3562 3566
imp 3567 48
imp 3558 3568
imp 3569 48
+ 1820 1352
+ 1824 1362
= 3571 3572
+ 1830 1461
+ 1835 1459
= 3574 3575
imp 3576 48
imp 3573 3577
imp 3578 48
* 1465 20
+ 3412 3580
+ 3581 3221
+ 2595 3582
* 1465 17
+ 3584 3408
+ 3585 3216
+ 2610 3586
= 3583 3587
* 1465 1
+ 3422 3589
+ 3590 3207
+ 3591 3221
+ 2627 3592
* 1465 5
+ 3594 3417
+ 3595 3211
+ 3596 3216
+ 2644 3597
= 3593 3598
imp 3599 48
imp 3588 3600
imp 3601 48
imp 3602 2705
imp 3603 48
imp 3604 48
imp 737 3605
imp 3606 48
imp 3607 48
imp 3579 3608
imp 3609 48
imp 3610 48
imp 3570 3611
imp 3612 48
imp 3613 48
imp 3551 3614
imp 3615 48
imp 3616 48
imp 3532 3617
imp 3618 48
imp 3619 48
all 3620
imp 3621 48
imp 3622 48
all 3623
imp 3624 48
imp 3625 48
all 3626
imp 3627 48
imp 3628 48
all 3629
imp 3630 48
imp 3631 48
all 3632
imp 3633 48
imp 3634 48
all 3635
imp 3636 48
imp 3637 48
all 3638
imp 3639 48
imp 3640 48
all 3641
imp 3642 48
imp 3643 48
all 3644
imp 3645 48
imp 3646 48
all 3647
imp 3648 48
imp 3649 48
all 3650
imp 3651 48
imp 3652 48
all 3653
imp 3654 48
imp 3655 48
all 3656
imp 3657 48
imp 3658 48
all 3659
imp 3660 48
imp 3661 48
all 3662
imp 3663 48
imp 3664 48
all 3665
imp 3666 48
imp 3667 48
all 3668
imp 3669 48
imp 3670 48
all 3671
imp 3672 48
imp 3673 48
all 3674
imp 3675 48
imp 3676 48
all 3677
imp 3678 48
* 0 2967
+ 3680 3514
+ 3681 3348
+ 3513 3682
+ 2498 3683
v n46
* 19 2967
+ 3686 3508
+ 3687 3348
+ 3685 3688
+ 2512 3689
= 3684 3690
+ 3680 3508
+ 3337 3692
+ 3693 3348
+ 3139 3694
+ 2522 3695
+ 3343 3692
+ 3697 3348
+ 3341 3698
+ 2531 3699
= 3696 3700
imp 3701 48
imp 3691 3702
imp 3703 48
+ 3692 3343
+ 3513 3705
+ 1748 3706
+ 3692 3337
+ 3685 3708
+ 1764 3709
= 3707 3710
+ 3348 3681
+ 3712 3343
+ 3139 3713
+ 1773 3714
+ 3348 3687
+ 3716 3337
+ 3341 3717
+ 1782 3718
= 3715 3719
imp 3720 48
imp 3711 3721
imp 3722 48
+ 3687 3337
+ 3513 3724
+ 1793 3725
+ 3681 3343
+ 3685 3727
+ 1797 3728
= 3726 3729
+ 3343 3687
+ 3731 3337
+ 3139 3732
+ 1803 3733
+ 3337 3681
+ 3735 3343
+ 3341 3736
+ 1809 3737
= 3734 3738
imp 3739 48
imp 3730 3740
imp 3741 48
+ 1820 1362
+ 1824 1332
= 3743 3744
+ 1830 1459
+ 1835 1352
= 3746 3747
imp 3748 48
imp 3745 3749
imp 3750 48
* 1461 20
+ 3584 3752
+ 3753 3423
+ 2595 3754
* 1461 17
+ 3756 3580
+ 3757 3418
+ 2610 3758
= 3755 3759
* 1461 1
+ 3594 3761
+ 3762 3409
+ 3763 3423
+ 2627 3764
* 1461 5
+ 3766 3589
+ 3767 3413
+ 3768 3418
+ 2644 3769
= 3765 3770
imp 3771 48
imp 3760 3772
imp 3773 48
imp 3774 2705
imp 3775 48
imp 3776 48
imp 737 3777
imp 3778 48
imp 3779 48
imp 3751 3780
imp 3781 48
imp 3782 48
imp 3742 3783
imp 3784 48
imp 3785 48
imp 3723 3786
imp 3787 48
imp 3788 48
imp 3704 3789
imp 3790 48
imp 3791 48
all 3792
imp 3793 48
imp 3794 48
all 3795
imp 3796 48
imp 3797 48
all 3798
imp 3799 48
imp 3800 48
all 3801
imp 3802 48
imp 3803 48
all 3804
imp 3805 48
imp 3806 48
all 3807
imp 3808 48
imp 3809 48
all 3810
imp 3811 48
imp 3812 48
all 3813
imp 3814 48
imp 3815 48
all 3816
imp 3817 48
imp 3818 48
all 3819
imp 3820 48
imp 3821 48
all 3822
imp 3823 48
imp 3824 48
all 3825
imp 3826 48
imp 3827 48
all 3828
imp 3829 48
imp 3830 48
all 3831
imp 3832 48
imp 3833 48
all 3834
imp 3835 48
imp 3836 48
all 3837
imp 3838 48
imp 3839 48
all 3840
imp 3841 48
imp 3842 48
all 3843
imp 3844 48
imp 3845 48
all 3846
imp 3847 48
imp 3848 48
all 3849
imp 3850 48
* 0 3139
+ 3852 3686
+ 3853 3520
+ 3685 3854
+ 2498 3855
v n47
* 19 3139
+ 3858 3680
+ 3859 3520
+ 3857 3860
+ 2512 3861
= 3856 3862
+ 3852 3680
+ 3509 3864
+ 3865 3520
+ 3341 3866
+ 2522 3867
+ 3515 3864
+ 3869 3520
+ 3513 3870
+ 2531 3871
= 3868 3872
imp 3873 48
imp 3863 3874
imp 3875 48
+ 3864 3515
+ 3685 3877
+ 1748 3878
+ 3864 3509
+ 3857 3880
+ 1764 3881
= 3879 3882
+ 3520 3853
+ 3884 3515
+ 3341 3885
+ 1773 3886
+ 3520 3859
+ 3888 3509
+ 3513 3889
+ 1782 3890
= 3887 3891
imp 3892 48
imp 3883 3893
imp 3894 48
+ 3859 3509
+ 3685 3896
+ 1793 3897
+ 3853 3515
+ 3857 3899
+ 1797 3900
= 3898 3901
+ 3515 3859
+ 3903 3509
+ 3341 3904
+ 1803 3905
+ 3509 3853
+ 3907 3515
+ 3513 3908
+ 1809 3909
= 3906 3910
imp 3911 48
imp 3902 3912
imp 3913 48
+ 1820 1332
+ 1824 1341
= 3915 3916
+ 1830 1352
+ 1835 1362
= 3918 3919
imp 3920 48
imp 3917 3921
imp 3922 48
* 1459 20
+ 3756 3924
+ 3925 3595
+ 2595 3926
* 1459 17
+ 3928 3752
+ 3929 3590
+ 2610 3930
= 3927 3931
* 1459 1
+ 3766 3933
+ 3934 3581
+ 3935 3595
+ 2627 3936
* 1459 5
+ 3938 3761
+ 3939 3585
+ 3940 3590
+ 2644 3941
= 3937 3942
imp 3943 48
imp 3932 3944
imp 3945 48
imp 3946 2705
imp 3947 48
imp 3948 48
imp 737 3949
imp 3950 48
imp 3951 48
imp 3923 3952
imp 3953 48
imp 3954 48
imp 3914 3955
imp 3956 48
imp 3957 48
imp 3895 3958
imp 3959 48
imp 3960 48
imp 3876 3961
imp 3962 48
imp 3963 48
all 3964
imp 3965 48
imp 3966 48
all 3967
imp 3968 48
imp 3969 48
all 3970
imp 3971 48
imp 3972 48
all 3973
imp 3974 48
imp 3975 48
all 3976
imp 3977 48
imp 3978 48
all 3979
imp 3980 48
imp 3981 48
all 3982
imp 3983 48
imp 3984 48
all 3985
imp 3986 48
imp 3987 48
all 3988
imp 3989 48
imp 3990 48
all 3991
imp 3992 48
imp 3993 48
all 3994
imp 3995 48
imp 3996 48
all 3997
imp 3998 48
imp 3999 48
all 4000
imp 4001 48
imp 4002 48
all 4003
imp 4004 48
imp 4005 48
all 4006
imp 4007 48
imp 4008 48
all 4009
imp 4010 48
imp 4011 48
all 4012
imp 4013 48
imp 4014 48
all 4015
imp 4016 48
imp 4017 48
all 4018
imp 4019 48
imp 4020 48
all 4021
imp 4022 48
+ 168 923
+ 172 920
= 4024 4025
+ 179 927
+ 184 930
= 4027 4028
imp 4029 48
imp 4026 4030
imp 4031 48
imp 4032 48
all 4033
imp 4034 48
imp 4035 48
all 4036
imp 4037 48
imp 4038 48
all 4039
imp 4040 48
imp 4041 48
all 4042
* 0 3341
+ 4044 3858
+ 4045 3692
+ 3857 4046
+ 2498 4047
v n48
* 19 3341
+ 4050 3852
+ 4051 3692
+ 4049 4052
+ 2512 4053
= 4048 4054
+ 4044 3852
+ 3681 4056
+ 4057 3692
+ 3513 4058
+ 2522 4059
+ 3687 4056
+ 4061 3692
+ 3685 4062
+ 2531 4063
= 4060 4064
imp 4065 48
imp 4055 4066
imp 4067 48
+ 4056 3687
+ 3857 4069
+ 1748 4070
+ 4056 3681
+ 4049 4072
+ 1764 4073
= 4071 4074
+ 3692 4045
+ 4076 3687
+ 3513 4077
+ 1773 4078
+ 3692 4051
+ 4080 3681
+ 3685 4081
+ 1782 4082
= 4079 4083
imp 4084 48
imp 4075 4085
imp 4086 48
+ 4051 3681
+ 3857 4088
+ 1793 4089
+ 4045 3687
+ 4049 4091
+ 1797 4092
= 4090 4093
+ 3687 4051
+ 4095 3681
+ 3513 4096
+ 1803 4097
+ 3681 4045
+ 4099 3687
+ 3685 4100
+ 1809 4101
= 4098 4102
imp 4103 48
imp 4094 4104
imp 4105 48
+ 1820 1341
+ 1824 2513
= 4107 4108
+ 1830 1362
+ 1835 1332
= 4110 4111
imp 4112 48
imp 4109 4113
imp 4114 48
* 1352 20
+ 3928 4116
+ 4117 3767
+ 2595 4118
* 1352 17
+ 4120 3924
+ 4121 3762
+ 2610 4122
= 4119 4123
* 1352 1
+ 3938 4125
+ 4126 3753
+ 4127 3767
+ 2627 4128
* 1352 5
+ 4130 3933
+ 4131 3757
+ 4132 3762
+ 2644 4133
= 4129 4134
imp 4135 48
imp 4124 4136
imp 4137 48
imp 4138 2705
imp 4139 48
imp 4140 48
imp 737 4141
imp 4142 48
imp 4143 48
imp 4115 4144
imp 4145 48
imp 4146 48
imp 4106 4147
imp 4148 48
imp 4149 48
imp 4087 4150
imp 4151 48
imp 4152 48
imp 4068 4153
imp 4154 48
imp 4155 48
all 4156
imp 4157 48
imp 4158 48
all 4159
imp 4160 48
imp 4161 48
all 4162
imp 4163 48
imp 4164 48
all 4165
imp 4166 48
imp 4167 48
all 4168
imp 4169 48
imp 4170 48
all 4171
imp 4172 48
imp 4173 48
all 4174
imp 4175 48
imp 4176 48
all 4177
imp 4178 48
imp 4179 48
all 4180
imp 4181 48
imp 4182 48
all 4183
imp 4184 48
imp 4185 48
all 4186
imp 4187 48
imp 4188 48
all 4189
imp 4190 48
imp 4191 48
all 4192
imp 4193 48
imp 4194 48
all 4195
imp 4196 48
imp 4197 48
all 4198
imp 4199 48
imp 4200 48
all 4201
imp 4202 48
imp 4203 48
all 4204
imp 4205 48
imp 4206 48
all 4207
imp 4208 48
imp 4209 48
all 4210
imp 4211 48
imp 4212 48
all 4213
imp 4214 48
* 0 3513
+ 4216 4050
+ 4217 3864
+ 4049 4218
+ 2498 4219
v n49
* 19 3513
+ 4222 4044
+ 4223 3864
+ 4221 4224
+ 2512 4225
= 4220 4226
+ 4216 4044
+ 3853 4228
+ 4229 3864
+ 3685 4230
+ 2522 4231
+ 3859 4228
+ 4233 3864
+ 3857 4234
+ 2531 4235
= 4232 4236
imp 4237 48
imp 4227 4238
imp 4239 48
+ 4228 3859
+ 4049 4241
+ 1748 4242
+ 4228 3853
+ 4221 4244
+ 1764 4245
= 4243 4246
+ 3864 4217
+ 4248 3859
+ 3685 4249
+ 1773 4250
+ 3864 4223
+ 4252 3853
+ 3857 4253
+ 1782 4254
= 4251 4255
imp 4256 48
imp 4247 4257
imp 4258 48
+ 4223 3853
+ 4049 4260
+ 1793 4261
+ 4217 3859
+ 4221 4263
+ 1797 4264
= 4262 4265
+ 3859 4223
+ 4267 3853
+ 3685 4268
+ 1803 4269
+ 3853 4217
+ 4271 3859
+ 3857 4272
+ 1809 4273
= 4270 4274
imp 4275 48
imp 4266 4276
imp 4277 48
+ 1820 2513
+ 1824 2789
= 4279 4280
+ 1830 1332
+ 1835 1341
= 4282 4283
imp 4284 48
imp 4281 4285
imp 4286 48
* 1362 20
+ 4120 4288
+ 4289 3939
+ 2595 4290
* 1362 17
+ 4292 4116
+ 4293 3934
+ 2610 4294
= 4291 4295
* 1362 1
+ 4130 4297
+ 4298 3925
+ 4299 3939
+ 2627 4300
* 1362 5
+ 4302 4125
+ 4303 3929
+ 4304 3934
+ 2644 4305
= 4301 4306
imp 4307 48
imp 4296 4308
imp 4309 48
imp 4310 2705
imp 4311 48
imp 4312 48
imp 737 4313
imp 4314 48
imp 4315 48
imp 4287 4316
imp 4317 48
imp 4318 48
imp 4278 4319
imp 4320 48
imp 4321 48
imp 4259 4322
imp 4323 48
imp 4324 48
imp 4240 4325
imp 4326 48
imp 4327 48
all 4328
imp 4329 48
imp 4330 48
all 4331
imp 4332 48
imp 4333 48
all 4334
imp 4335 48
imp 4336 48
all 4337
imp 4338 48
imp 4339 48
all 4340
imp 4341 48
imp 4342 48
all 4343
imp 4344 48
imp 4345 48
all 4346
imp 4347 48
imp 4348 48
all 4349
imp 4350 48
imp 4351 48
all 4352
imp 4353 48
imp 4354 48
all 4355
imp 4356 48
imp 4357 48
all 4358
imp 4359 48
imp 4360 48
all 4361
imp 4362 48
imp 4363 48
all 4364
imp 4365 48
imp 4366 48
all 4367
imp 4368 48
imp 4369 48
all 4370
imp 4371 48
imp 4372 48
all 4373
imp 4374 48
imp 4375 48
all 4376
imp 4377 48
imp 4378 48
all 4379
imp 4380 48
imp 4381 48
all 4382
imp 4383 48
imp 4384 48
all 4385
imp 4386 48
* 0 3685
+ 4388 4222
+ 4389 4056
+ 4221 4390
+ 2498 4391
v n50
* 19 3685
+ 4394 4216
+ 4395 4056
+ 4393 4396
+ 2512 4397
= 4392 4398
+ 4388 4216
+ 4045 4400
+ 4401 4056
+ 3857 4402
+ 2522 4403
+ 4051 4400
+ 4405 4056
+ 4049 4406
+ 2531 4407
= 4404 4408
imp 4409 48
imp 4399 4410
imp 4411 48
+ 4400 4051
+ 4221 4413
+ 1748 4414
+ 4400 4045
+ 4393 4416
+ 1764 4417
= 4415 4418
+ 4056 4389
+ 4420 4051
+ 3857 4421
+ 1773 4422
+ 4056 4395
+ 4424 4045
+ 4049 4425
+ 1782 4426
= 4423 4427
imp 4428 48
imp 4419 4429
imp 4430 48
+ 4395 4045
+ 4221 4432
+ 1793 4433
+ 4389 4051
+ 4393 4435
+ 1797 4436
= 4434 4437
+ 4051 4395
+ 4439 4045
+ 3857 4440
+ 1803 4441
+ 4045 4389
+ 4443 4051
+ 4049 4444
+ 1809 4445
= 4442 4446
imp 4447 48
imp 4438 4448
imp 4449 48
+ 1820 2789
+ 1824 2967
= 4451 4452
+ 1830 1341
+ 1835 2513
= 4454 4455
imp 4456 48
imp 4453 4457
imp 4458 48
* 1332 20
+ 4292 4460
+ 4461 4131
+ 2595 4462
* 1332 17
+ 4464 4288
+ 4465 4126
+ 2610 4466
= 4463 4467
* 1332 1
+ 4302 4469
+ 4470 4117
+ 4471 4131
+ 2627 4472
* 1332 5
+ 4474 4297
+ 4475 4121
+ 4476 4126
+ 2644 4477
= 4473 4478
imp 4479 48
imp 4468 4480
imp 4481 48
imp 4482 2705
imp 4483 48
imp 4484 48
imp 737 4485
imp 4486 48
imp 4487 48
imp 4459 4488
imp 4489 48
imp 4490 48
imp 4450 4491
imp 4492 48
imp 4493 48
imp 4431 4494
imp 4495 48
imp 4496 48
imp 4412 4497
imp 4498 48
imp 4499 48
all 4500
imp 4501 48
imp 4502 48
all 4503
imp 4504 48
imp 4505 48
all 4506
imp 4507 48
imp 4508 48
all 4509
imp 4510 48
imp 4511 48
all 4512
imp 4513 48
imp 4514 48
all 4515
imp 4516 48
imp 4517 48
all 4518
imp 4519 48
imp 4520 48
all 4521
imp 4522 48
imp 4523 48
all 4524
imp 4525 48
imp 4526 48
all 4527
imp 4528 48
imp 4529 48
all 4530
imp 4531 48
imp 4532 48
all 4533
imp 4534 48
imp 4535 48
all 4536
imp 4537 48
imp 4538 48
all 4539
imp 4540 48
imp 4541 48
all 4542
imp 4543 48
imp 4544 48
all 4545
imp 4546 48
imp 4547 48
all 4548
imp 4549 48
imp 4550 48
all 4551
imp 4552 48
imp 4553 48
all 4554
imp 4555 48
imp 4556 48
all 4557
imp 4558 48
* 0 3857
+ 4560 4394
+ 4561 4228
+ 4393 4562
+ 2498 4563
v n51
* 19 3857
+ 4566 4388
+ 4567 4228
+ 4565 4568
+ 2512 4569
= 4564 4570
+ 4560 4388
+ 4217 4572
+ 4573 4228
+ 4049 4574
+ 2522 4575
+ 4223 4572
+ 4577 4228
+ 4221 4578
+ 2531 4579
= 4576 4580
imp 4581 48
imp 4571 4582
imp 4583 48
+ 4572 4223
+ 4393 4585
+ 1748 4586
+ 4572 4217
+ 4565 4588
+ 1764 4589
= 4587 4590
+ 4228 4561
+ 4592 4223
+ 4049 4593
+ 1773 4594
+ 4228 4567
+ 4596 4217
+ 4221 4597
+ 1782 4598
= 4595 4599
imp 4600 48
imp 4591 4601
imp 4602 48
+ 4567 4217
+ 4393 4604
+ 1793 4605
+ 4561 4223
+ 4565 4607
+ 1797 4608
= 4606 4609
+ 4223 4567
+ 4611 4217
+ 4049 4612
+ 1803 4613
+ 4217 4561
+ 4615 4223
+ 4221 4616
+ 1809 4617
= 4614 4618
imp 4619 48
imp 4610 4620
imp 4621 48
+ 1820 2967
+ 1824 3139
= 4623 4624
+ 1830 2513
+ 1835 2789
= 4626 4627
imp 4628 48
imp 4625 4629
imp 4630 48
* 1341 20
+ 4464 4632
+ 4633 4303
+ 2595 4634
* 1341 17
+ 4636 4460
+ 4637 4298
+ 2610 4638
= 4635 4639
* 1341 1
+ 4474 4641
+ 4642 4289
+ 4643 4303
+ 2627 4644
* 1341 5
+ 4646 4469
+ 4647 4293
+ 4648 4298
+ 2644 4649
= 4645 4650
imp 4651 48
imp 4640 4652
imp 4653 48
imp 4654 2705
imp 4655 48
imp 4656 48
imp 737 4657
imp 4658 48
imp 4659 48
imp 4631 4660
imp 4661 48
imp 4662 48
imp 4622 4663
imp 4664 48
imp 4665 48
imp 4603 4666
imp 4667 48
imp 4668 48
imp 4584 4669
imp 4670 48
imp 4671 48
all 4672
imp 4673 48
imp 4674 48
all 4675
imp 4676 48
imp 4677 48
all 4678
imp 4679 48
imp 4680 48
all 4681
imp 4682 48
imp 4683 48
all 4684
imp 4685 48
imp 4686 48
all 4687
imp 4688 48
imp 4689 48
all 4690
imp 4691 48
imp 4692 48
all 4693
imp 4694 48
imp 4695 48
all 4696
imp 4697 48
imp 4698 48
all 4699
imp 4700 48
imp 4701 48
all 4702
imp 4703 48
imp 4704 48
all 4705
imp 4706 48
imp 4707 48
all 4708
imp 4709 48
imp 4710 48
all 4711
imp 4712 48
imp 4713 48
all 4714
imp 4715 48
imp 4716 48
all 4717
imp 4718 48
imp 4719 48
all 4720
imp 4721 48
imp 4722 48
all 4723
imp 4724 48
imp 4725 48
all 4726
imp 4727 48
imp 4728 48
all 4729
imp 4730 48
+ 769 645
+ 666 663
+ 4732 4733
+ 4734 20
* 36 546
+ 4736 2042
+ 646 657
+ 4737 4738
+ 4739 17
= 4735 4740
+ 2034 672
* 27 546
+ 4743 674
+ 4742 4744
+ 4745 4733
+ 4746 1
+ 654 2025
* 41 546
+ 4749 653
+ 4748 4750
+ 4751 4738
+ 4752 5
= 4747 4753
imp 4754 48
imp 4741 4755
imp 4756 48
+ 823 692
+ 705 688
+ 4758 4759
+ 4760 65
+ 814 684
+ 714 696
+ 4762 4763
+ 4764 67
= 4761 4765
+ 693 702
+ 800 713
+ 4767 4768
+ 4769 4759
+ 4770 70
+ 685 711
+ 808 704
+ 4772 4773
+ 4774 4763
+ 4775 72
= 4771 4776
imp 4777 48
imp 4766 4778
imp 4779 48
imp 4780 48
imp 4757 4781
imp 4782 48
imp 4783 48
all 4784
imp 4785 48
imp 4786 48
all 4787
imp 4788 48
imp 4789 48
all 4790
imp 4791 48
imp 4792 48
all 4793
imp 4794 48
imp 4795 48
imp 644 4796
imp 4797 48
imp 4798 48
all 4799
imp 4800 48
imp 4801 48
all 4802
imp 4803 48
imp 4804 48
all 4805
imp 4806 48
imp 4807 48
all 4808
imp 4809 48
+ 770 650
+ 4811 20
+ 762 658
+ 4813 17
= 4812 4814
* 45 554
+ 4816 4749
+ 2026 4817
+ 4818 650
+ 4819 1
* 41 554
* 45 546
+ 4821 4822
+ 2018 4823
+ 4824 658
+ 4825 5
= 4820 4826
imp 4827 48
imp 4815 4828
imp 4829 48
+ 815 689
+ 4831 65
+ 824 697
+ 4833 67
= 4832 4834
+ 703 809
+ 4836 689
+ 4837 70
+ 712 801
+ 4839 697
+ 4840 72
= 4838 4841
imp 4842 48
imp 4835 4843
imp 4844 48
imp 4845 48
imp 4830 4846
imp 4847 48
imp 4848 48
all 4849
imp 4850 48
imp 4851 48
all 4852
imp 4853 48
imp 4854 48
all 4855
imp 4856 48
imp 4857 48
all 4858
imp 4859 48
imp 4860 48
imp 644 4861
imp 4862 48
imp 4863 48
all 4864
imp 4865 48
imp 4866 48
all 4867
imp 4868 48
imp 4869 48
all 4870
imp 4871 48
imp 4872 48
all 4873
imp 4874 48
all 4875
+ 758 646
+ 4877 650
+ 4878 20
* 27 528
+ 4880 2014
+ 4881 658
+ 4882 17
= 4879 4883
+ 2039 663
* 45 528
+ 4886 666
+ 4885 4887
+ 4888 650
+ 4889 1
+ 671 2031
* 41 528
+ 4892 675
+ 4891 4893
+ 4894 658
+ 4895 5
= 4890 4896
imp 4897 48
imp 4884 4898
imp 4899 48
+ 805 685
+ 4901 689
+ 4902 65
+ 797 693
+ 4904 697
+ 4905 67
= 4903 4906
+ 826 705
+ 703 4908
+ 4909 689
+ 4910 70
+ 817 714
+ 712 4912
+ 4913 697
+ 4914 72
= 4911 4915
imp 4916 48
imp 4907 4917
imp 4918 48
imp 4919 48
imp 4900 4920
imp 4921 48
imp 4922 48
all 4923
imp 4924 48
imp 4925 48
all 4926
imp 4927 48
imp 4928 48
all 4929
imp 4930 48
imp 4931 48
all 4932
imp 4933 48
imp 4934 48
imp 644 4935
imp 4936 48
imp 4937 48
all 4938
imp 4939 48
imp 4940 48
all 4941
imp 4942 48
imp 4943 48
all 4944
imp 4945 48
imp 4946 48
all 4947
imp 4948 48
all 4949
all 4950
mp 1726 2493 2493
spec 755 17 4952
spec 4951 20 4953
spec 4876 5 4954
spec 4810 1 4955
* 0 4049
+ 4957 4566
+ 4958 4400
+ 4565 4959
+ 2498 4960
v n52
* 19 4049
+ 4963 4560
+ 4964 4400
+ 4962 4965
+ 2512 4966
= 4961 4967
+ 4957 4560
+ 4389 4969
+ 4970 4400
+ 4221 4971
+ 2522 4972
+ 4395 4969
+ 4974 4400
+ 4393 4975
+ 2531 4976
= 4973 4977
imp 4978 48
imp 4968 4979
imp 4980 48
+ 4969 4395
+ 4565 4982
+ 1748 4983
+ 4969 4389
+ 4962 4985
+ 1764 4986
= 4984 4987
+ 4400 4958
+ 4989 4395
+ 4221 4990
+ 1773 4991
+ 4400 4964
+ 4993 4389
+ 4393 4994
+ 1782 4995
= 4992 4996
imp 4997 48
imp 4988 4998
imp 4999 48
+ 4964 4389
+ 4565 5001
+ 1793 5002
+ 4958 4395
+ 4962 5004
+ 1797 5005
= 5003 5006
+ 4395 4964
+ 5008 4389
+ 4221 5009
+ 1803 5010
+ 4389 4958
+ 5012 4395
+ 4393 5013
+ 1809 5014
= 5011 5015
imp 5016 48
imp 5007 5017
imp 5018 48
+ 1820 3139
+ 1824 3341
= 5020 5021
+ 1830 2789
+ 1835 2967
= 5023 5024
imp 5025 48
imp 5022 5026
imp 5027 48
* 2513 20
+ 4636 5029
+ 5030 4475
+ 2595 5031
* 2513 17
+ 5033 4632
+ 5034 4470
+ 2610 5035
= 5032 5036
* 2513 1
+ 4646 5038
+ 5039 4461
+ 5040 4475
+ 2627 5041
* 2513 5
+ 5043 4641
+ 5044 4465
+ 5045 4470
+ 2644 5046
= 5042 5047
imp 5048 48
imp 5037 5049
imp 5050 48
imp 5051 2705
imp 5052 48
imp 5053 48
imp 737 5054
imp 5055 48
imp 5056 48
imp 5028 5057
imp 5058 48
imp 5059 48
imp 5019 5060
imp 5061 48
imp 5062 48
imp 5000 5063
imp 5064 48
imp 5065 48
imp 4981 5066
imp 5067 48
imp 5068 48
all 5069
imp 5070 48
imp 5071 48
all 5072
imp 5073 48
imp 5074 48
all 5075
imp 5076 48
imp 5077 48
all 5078
imp 5079 48
imp 5080 48
all 5081
imp 5082 48
imp 5083 48
all 5084
imp 5085 48
imp 5086 48
all 5087
imp 5088 48
imp 5089 48
all 5090
imp 5091 48
imp 5092 48
all 5093
imp 5094 48
imp 5095 48
all 5096
imp 5097 48
imp 5098 48
all 5099
imp 5100 48
imp 5101 48
all 5102
imp 5103 48
imp 5104 48
all 5105
imp 5106 48
imp 5107 48
all 5108
imp 5109 48
imp 5110 48
all 5111
imp 5112 48
imp 5113 48
all 5114
imp 5115 48
imp 5116 48
all 5117
imp 5118 48
imp 5119 48
all 5120
imp 5121 48
imp 5122 48
all 5123
imp 5124 48
imp 5125 48
all 5126
imp 5127 48
* 0 4221
+ 5129 4963
+ 5130 4572
+ 4962 5131
+ 2498 5132
v n53
* 19 4221
+ 5135 4957
+ 5136 4572
+ 5134 5137
+ 2512 5138
= 5133 5139
+ 5129 4957
+ 4561 5141
+ 5142 4572
+ 4393 5143
+ 2522 5144
+ 4567 5141
+ 5146 4572
+ 4565 5147
+ 2531 5148
= 5145 5149
imp 5150 48
imp 5140 5151
imp 5152 48
+ 5141 4567
+ 4962 5154
+ 1748 5155
+ 5141 4561
+ 5134 5157
+ 1764 5158
= 5156 5159
+ 4572 5130
+ 5161 4567
+ 4393 5162
+ 1773 5163
+ 4572 5136
+ 5165 4561
+ 4565 5166
+ 1782 5167
= 5164 5168
imp 5169 48
imp 5160 5170
imp 5171 48
+ 5136 4561
+ 4962 5173
+ 1793 5174
+ 5130 4567
+ 5134 5176
+ 1797 5177
= 5175 5178
+ 4567 5136
+ 5180 4561
+ 4393 5181
+ 1803 5182
+ 4561 5130
+ 5184 4567
+ 4565 5185
+ 1809 5186
= 5183 5187
imp 5188 48
imp 5179 5189
imp 5190 48
+ 1820 3341
+ 1824 3513
= 5192 5193
+ 1830 2967
+ 1835 3139
= 5195 5196
imp 5197 48
imp 5194 5198
imp 5199 48
* 2789 20
+ 5033 5201
+ 5202 4647
+ 2595 5203
* 2789 17
+ 5205 5029
+ 5206 4642
+ 2610 5207
= 5204 5208
* 2789 1
+ 5043 5210
+ 5211 4633
+ 5212 4647
+ 2627 5213
* 2789 5
+ 5215 5038
+ 5216 4637
+ 5217 4642
+ 2644 5218
= 5214 5219
imp 5220 48
imp 5209 5221
imp 5222 48
imp 5223 2705
imp 5224 48
imp 5225 48
imp 737 5226
imp 5227 48
imp 5228 48
imp 5200 5229
imp 5230 48
imp 5231 48
imp 5191 5232
imp 5233 48
imp 5234 48
imp 5172 5235
imp 5236 48
imp 5237 48
imp 5153 5238
imp 5239 48
imp 5240 48
all 5241
imp 5242 48
imp 5243 48
all 5244
imp 5245 48
imp 5246 48
all 5247
imp 5248 48
imp 5249 48
all 5250
imp 5251 48
imp 5252 48
all 5253
imp 5254 48
imp 5255 48
all 5256
imp 5257 48
imp 5258 48
all 5259
imp 5260 48
imp 5261 48
all 5262
imp 5263 48
imp 5264 48
all 5265
imp 5266 48
imp 5267 48
all 5268
imp 5269 48
imp 5270 48
all 5271
imp 5272 48
imp 5273 48
all 5274
imp 5275 48
imp 5276 48
all 5277
imp 5278 48
imp 5279 48
all 5280
imp 5281 48
imp 5282 48
all 5283
imp 5284 48
imp 5285 48
all 5286
imp 5287 48
imp 5288 48
all 5289
imp 5290 48
imp 5291 48
all 5292
imp 5293 48
imp 5294 48
all 5295
imp 5296 48
imp 5297 48
all 5298
imp 5299 48
* 0 4393
+ 5301 5135
+ 5302 4969
+ 5134 5303
+ 2498 5304
v n54
* 19 4393
+ 5307 5129
+ 5308 4969
+ 5306 5309
+ 2512 5310
= 5305 5311
+ 5301 5129
+ 4958 5313
+ 5314 4969
+ 4565 5315
+ 2522 5316
+ 4964 5313
+ 5318 4969
+ 4962 5319
+ 2531 5320
= 5317 5321
imp 5322 48
imp 5312 5323
imp 5324 48
+ 5313 4964
+ 5134 5326
+ 1748 5327
+ 5313 4958
+ 5306 5329
+ 1764 5330
= 5328 5331
+ 4969 5302
+ 5333 4964
+ 4565 5334
+ 1773 5335
+ 4969 5308
+ 5337 4958
+ 4962 5338
+ 1782 5339
= 5336 5340
imp 5341 48
imp 5332 5342
imp 5343 48
+ 5308 4958
+ 5134 5345
+ 1793 5346
+ 5302 4964
+ 5306 5348
+ 1797 5349
= 5347 5350
+ 4964 5308
+ 5352 4958
+ 4565 5353
+ 1803 5354
+ 4958 5302
+ 5356 4964
+ 4962 5357
+ 1809 5358
= 5355 5359
imp 5360 48
imp 5351 5361
imp 5362 48
+ 1820 3513
+ 1824 3685
= 5364 5365
+ 1830 3139
+ 1835 3341
= 5367 5368
imp 5369 48
imp 5366 5370
imp 5371 48
* 2967 20
+ 5205 5373
+ 5374 5044
+ 2595 5375
* 2967 17
+ 5377 5201
+ 5378 5039
+ 2610 5379
= 5376 5380
* 2967 1
+ 5215 5382
+ 5383 5030
+ 5384 5044
+ 2627 5385
* 2967 5
+ 5387 5210
+ 5388 5034
+ 5389 5039
+ 2644 5390
= 5386 5391
imp 5392 48
imp 5381 5393
imp 5394 48
imp 5395 2705
imp 5396 48
imp 5397 48
imp 737 5398
imp 5399 48
imp 5400 48
imp 5372 5401
imp 5402 48
imp 5403 48
imp 5363 5404
imp 5405 48
imp 5406 48
imp 5344 5407
imp 5408 48
imp 5409 48
imp 5325 5410
imp 5411 48
imp 5412 48
all 5413
imp 5414 48
imp 5415 48
all 5416
imp 5417 48
imp 5418 48
all 5419
imp 5420 48
imp 5421 48
all 5422
imp 5423 48
imp 5424 48
all 5425
imp 5426 48
imp 5427 48
all 5428
imp 5429 48
imp 5430 48
all 5431
imp 5432 48
imp 5433 48
all 5434
imp 5435 48
imp 5436 48
all 5437
imp 5438 48
imp 5439 48
all 5440
imp 5441 48
imp 5442 48
all 5443
imp 5444 48
imp 5445 48
all 5446
imp 5447 48
imp 5448 48
all 5449
imp 5450 48
imp 5451 48
all 5452
imp 5453 48
imp 5454 48
all 5455
imp 5456 48
imp 5457 48
all 5458
imp 5459 48
imp 5460 48
all 5461
imp 5462 48
imp 5463 48
all 5464
imp 5465 48
imp 5466 48
all 5467
imp 5468 48
imp 5469 48
all 5470
imp 5471 48
* 0 4565
+ 5473 5307
+ 5474 5141
+ 5306 5475
+ 2498 5476
v n55
* 19 4565
+ 5479 5301
+ 5480 5141
+ 5478 5481
+ 2512 5482
= 5477 5483
+ 5473 5301
+ 5130 5485
+ 5486 5141
+ 4962 5487
+ 2522 5488
+ 5136 5485
+ 5490 5141
+ 5134 5491
+ 2531 5492
= 5489 5493
imp 5494 48
imp 5484 5495
imp 5496 48
+ 5485 5136
+ 5306 5498
+ 1748 5499
+ 5485 5130
+ 5478 5501
+ 1764 5502
= 5500 5503
+ 5141 5474
+ 5505 5136
+ 4962 5506
+ 1773 5507
+ 5141 5480
+ 5509 5130
+ 5134 5510
+ 1782 5511
= 5508 5512
imp 5513 48
imp 5504 5514
imp 5515 48
+ 5480 5130
+ 5306 5517
+ 1793 5518
+ 5474 5136
+ 5478 5520
+ 1797 5521
= 5519 5522
+ 5136 5480
+ 5524 5130
+ 4962 5525
+ 1803 5526
+ 5130 5474
+ 5528 5136
+ 5134 5529
+ 1809 5530
= 5527 5531
imp 5532 48
imp 5523 5533
imp 5534 48
+ 1820 3685
+ 1824 3857
= 5536 5537
+ 1830 3341
+ 1835 3513
= 5539 5540
imp 5541 48
imp 5538 5542
imp 5543 48
* 3139 20
+ 5377 5545
+ 5546 5216
+ 2595 5547
* 3139 17
+ 5549 5373
+ 5550 5211
+ 2610 5551
= 5548 5552
* 3139 1
+ 5387 5554
+ 5555 5202
+ 5556 5216
+ 2627 5557
* 3139 5
+ 5559 5382
+ 5560 5206
+ 5561 5211
+ 2644 5562
= 5558 5563
imp 5564 48
imp 5553 5565
imp 5566 48
imp 5567 2705
imp 5568 48
imp 5569 48
imp 737 5570
imp 5571 48
imp 5572 48
imp 5544 5573
imp 5574 48
imp 5575 48
imp 5535 5576
imp 5577 48
imp 5578 48
imp 5516 5579
imp 5580 48
imp 5581 48
imp 5497 5582
imp 5583 48
imp 5584 48
all 5585
imp 5586 48
imp 5587 48
all 5588
imp 5589 48
imp 5590 48
all 5591
imp 5592 48
imp 5593 48
all 5594
imp 5595 48
imp 5596 48
all 5597
imp 5598 48
imp 5599 48
all 5600
imp 5601 48
imp 5602 48
all 5603
imp 5604 48
imp 5605 48
all 5606
imp 5607 48
imp 5608 48
all 5609
imp 5610 48
imp 5611 48
all 5612
imp 5613 48
imp 5614 48
all 5615
imp 5616 48
imp 5617 48
all 5618
imp 5619 48
imp 5620 48
all 5621
imp 5622 48
imp 5623 48
all 5624
imp 5625 48
imp 5626 48
all 5627
imp 5628 48
imp 5629 48
all 5630
imp 5631 48
imp 5632 48
all 5633
imp 5634 48
imp 5635 48
all 5636
imp 5637 48
imp 5638 48
all 5639
imp 5640 48
imp 5641 48
all 5642
imp 5643 48
* 0 1464
+ 2503 5645
+ 2796 5646
+ 1332 5647
* 921 538
* 924 528
+ 5649 5650
* 931 554
* 928 546
+ 5652 5653
+ 5651 5654
* 5648 5655
+ 2802 5646
+ 1341 5657
* 924 538
* 921 528
+ 5659 5660
* 928 554
* 931 546
+ 5662 5663
+ 5661 5664
* 5658 5665
+ 5656 5666
+ 2523 5645
+ 5668 2785
+ 5669 5646
+ 1362 5670
* 921 554
* 924 546
+ 5672 5673
* 928 538
* 931 528
+ 5675 5676
+ 5674 5677
+ 5678 5654
* 5671 5679
* 19 1464
+ 2503 5681
+ 5682 2785
+ 5683 5646
+ 1352 5684
* 924 554
* 921 546
+ 5686 5687
* 931 538
* 928 528
+ 5689 5690
+ 5688 5691
+ 5692 5664
* 5685 5693
+ 5680 5694
+ 5667 5695
+ 309 5696
* 5658 5655
* 5648 5665
+ 5698 5699
* 5685 5679
* 5671 5693
+ 5701 5702
+ 5700 5703
+ 315 5704
= 5697 5705
* 5648 5679
* 5658 5693
+ 5707 5708
* 5685 5655
* 5671 5665
+ 5710 5711
+ 5709 5712
+ 5713 5695
+ 319 5714
* 5658 5679
* 5648 5693
+ 5716 5717
* 5671 5655
* 5685 5665
+ 5719 5720
+ 5718 5721
+ 5722 5703
+ 322 5723
= 5715 5724
imp 5725 48
imp 5706 5726
imp 5727 48
imp 5728 48
all 5729
imp 5730 48
imp 5731 48
all 5732
imp 5733 48
imp 5734 48
all 5735
imp 5736 48
imp 5737 48
all 5738
imp 5739 48
+ 26 5665
+ 35 5655
= 5741 5742
+ 40 5693
+ 44 5679
= 5744 5745
imp 5746 48
imp 5743 5747
imp 5748 48
imp 5749 48
all 5750
imp 5751 48
imp 5752 48
all 5753
imp 5754 48
imp 5755 48
all 5756
imp 5757 48
imp 5758 48
all 5759
imp 5760 48
imp 5761 48
+ 309 5648
+ 315 5658
= 5763 5764
+ 319 5685
+ 322 5671
= 5766 5767
imp 5768 48
imp 5765 5769
imp 5770 48
imp 5771 48
all 5772
imp 5773 48
imp 5774 48
all 5775
imp 5776 48
imp 5777 48
all 5778
imp 5779 48
imp 5780 48
all 5781
imp 5782 48
* 0 4962
+ 5784 5479
+ 5785 5313
+ 5478 5786
+ 2498 5787
v n56
* 19 4962
+ 5790 5473
+ 5791 5313
+ 5789 5792
+ 2512 5793
= 5788 5794
+ 5784 5473
+ 5302 5796
+ 5797 5313
+ 5134 5798
+ 2522 5799
+ 5308 5796
+ 5801 5313
+ 5306 5802
+ 2531 5803
= 5800 5804
imp 5805 48
imp 5795 5806
imp 5807 48
+ 5796 5308
+ 5478 5809
+ 1748 5810
+ 5796 5302
+ 5789 5812
+ 1764 5813
= 5811 5814
+ 5313 5785
+ 5816 5308
+ 5134 5817
+ 1773 5818
+ 5313 5791
+ 5820 5302
+ 5306 5821
+ 1782 5822
= 5819 5823
imp 5824 48
imp 5815 5825
imp 5826 48
+ 5791 5302
+ 5478 5828
+ 1793 5829
+ 5785 5308
+ 5789 5831
+ 1797 5832
= 5830 5833
+ 5308 5791
+ 5835 5302
+ 5134 5836
+ 1803 5837
+ 5302 5785
+ 5839 5308
+ 5306 5840
+ 1809 5841
= 5838 5842
imp 5843 48
imp 5834 5844
imp 5845 48
+ 1820 3857
+ 1824 4049
= 5847 5848
+ 1830 3513
+ 1835 3685
= 5850 5851
imp 5852 48
imp 5849 5853
imp 5854 48
* 3341 20
+ 5549 5856
+ 5857 5388
+ 2595 5858
* 3341 17
+ 5860 5545
+ 5861 5383
+ 2610 5862
= 5859 5863
* 3341 1
+ 5559 5865
+ 5866 5374
+ 5867 5388
+ 2627 5868
* 3341 5
+ 5870 5554
+ 5871 5378
+ 5872 5383
+ 2644 5873
= 5869 5874
imp 5875 48
imp 5864 5876
imp 5877 48
imp 5878 2705
imp 5879 48
imp 5880 48
imp 737 5881
imp 5882 48
imp 5883 48
imp 5855 5884
imp 5885 48
imp 5886 48
imp 5846 5887
imp 5888 48
imp 5889 48
imp 5827 5890
imp 5891 48
imp 5892 48
imp 5808 5893
imp 5894 48
imp 5895 48
all 5896
imp 5897 48
imp 5898 48
all 5899
imp 5900 48
imp 5901 48
all 5902
imp 5903 48
imp 5904 48
all 5905
imp 5906 48
imp 5907 48
all 5908
imp 5909 48
imp 5910 48
all 5911
imp 5912 48
imp 5913 48
all 5914
imp 5915 48
imp 5916 48
all 5917
imp 5918 48
imp 5919 48
all 5920
imp 5921 48
imp 5922 48
all 5923
imp 5924 48
imp 5925 48
all 5926
imp 5927 48
imp 5928 48
all 5929
imp 5930 48
imp 5931 48
all 5932
imp 5933 48
imp 5934 48
all 5935
imp 5936 48
imp 5937 48
all 5938
imp 5939 48
imp 5940 48
all 5941
imp 5942 48
imp 5943 48
all 5944
imp 5945 48
imp 5946 48
all 5947
imp 5948 48
imp 5949 48
all 5950
imp 5951 48
imp 5952 48
all 5953
imp 5954 48
* 0 5134
+ 5956 5790
+ 5957 5485
+ 5789 5958
+ 2498 5959
v n57
* 19 5134
+ 5962 5784
+ 5963 5485
+ 5961 5964
+ 2512 5965
= 5960 5966
+ 5956 5784
+ 5474 5968
+ 5969 5485
+ 5306 5970
+ 2522 5971
+ 5480 5968
+ 5973 5485
+ 5478 5974
+ 2531 5975
= 5972 5976
imp 5977 48
imp 5967 5978
imp 5979 48
+ 5968 5480
+ 5789 5981
+ 1748 5982
+ 5968 5474
+ 5961 5984
+ 1764 5985
= 5983 5986
+ 5485 5957
+ 5988 5480
+ 5306 5989
+ 1773 5990
+ 5485 5963
+ 5992 5474
+ 5478 5993
+ 1782 5994
= 5991 5995
imp 5996 48
imp 5987 5997
imp 5998 48
+ 5963 5474
+ 5789 6000
+ 1793 6001
+ 5957 5480
+ 5961 6003
+ 1797 6004
= 6002 6005
+ 5480 5963
+ 6007 5474
+ 5306 6008
+ 1803 6009
+ 5474 5957
+ 6011 5480
+ 5478 6012
+ 1809 6013
= 6010 6014
imp 6015 48
imp 6006 6016
imp 6017 48
+ 1820 4049
+ 1824 4221
= 6019 6020
+ 1830 3685
+ 1835 3857
= 6022 6023
imp 6024 48
imp 6021 6025
imp 6026 48
* 3513 20
+ 5860 6028
+ 6029 5560
+ 2595 6030
* 3513 17
+ 6032 5856
+ 6033 5555
+ 2610 6034
= 6031 6035
* 3513 1
+ 5870 6037
+ 6038 5546
+ 6039 5560
+ 2627 6040
* 3513 5
+ 6042 5865
+ 6043 5550
+ 6044 5555
+ 2644 6045
= 6041 6046
imp 6047 48
imp 6036 6048
imp 6049 48
imp 6050 2705
imp 6051 48
imp 6052 48
imp 737 6053
imp 6054 48
imp 6055 48
imp 6027 6056
imp 6057 48
imp 6058 48
imp 6018 6059
imp 6060 48
imp 6061 48
imp 5999 6062
imp 6063 48
imp 6064 48
imp 5980 6065
imp 6066 48
imp 6067 48
all 6068
imp 6069 48
imp 6070 48
all 6071
imp 6072 48
imp 6073 48
all 6074
imp 6075 48
imp 6076 48
all 6077
imp 6078 48
imp 6079 48
all 6080
imp 6081 48
imp 6082 48
all 6083
imp 6084 48
imp 6085 48
all 6086
imp 6087 48
imp 6088 48
all 6089
imp 6090 48
imp 6091 48
all 6092
imp 6093 48
imp 6094 48
all 6095
imp 6096 48
imp 6097 48
all 6098
imp 6099 48
imp 6100 48
all 6101
imp 6102 48
imp 6103 48
all 6104
imp 6105 48
imp 6106 48
all 6107
imp 6108 48
imp 6109 48
all 6110
imp 6111 48
imp 6112 48
all 6113
imp 6114 48
imp 6115 48
all 6116
imp 6117 48
imp 6118 48
all 6119
imp 6120 48
imp 6121 48
all 6122
imp 6123 48
imp 6124 48
all 6125
imp 6126 48
* 0 5306
+ 6128 5962
+ 6129 5796
+ 5961 6130
+ 2498 6131
v n58
* 19 5306
+ 6134 5956
+ 6135 5796
+ 6133 6136
+ 2512 6137
= 6132 6138
+ 6128 5956
+ 5785 6140
+ 6141 5796
+ 5478 6142
+ 2522 6143
+ 5791 6140
+ 6145 5796
+ 5789 6146
+ 2531 6147
= 6144 6148
imp 6149 48
imp 6139 6150
imp 6151 48
+ 6140 5791
+ 5961 6153
+ 1748 6154
+ 6140 5785
+ 6133 6156
+ 1764 6157
= 6155 6158
+ 5796 6129
+ 6160 5791
+ 5478 6161
+ 1773 6162
+ 5796 6135
+ 6164 5785
+ 5789 6165
+ 1782 6166
= 6163 6167
imp 6168 48
imp 6159 6169
imp 6170 48
+ 6135 5785
+ 5961 6172
+ 1793 6173
+ 6129 5791
+ 6133 6175
+ 1797 6176
= 6174 6177
+ 5791 6135
+ 6179 5785
+ 5478 6180
+ 1803 6181
+ 5785 6129
+ 6183 5791
+ 5789 6184
+ 1809 6185
= 6182 6186
imp 6187 48
imp 6178 6188
imp 6189 48
+ 1820 4221
+ 1824 4393
= 6191 6192
+ 1830 3857
+ 1835 4049
= 6194 6195
imp 6196 48
imp 6193 6197
imp 6198 48
* 3685 20
+ 6032 6200
+ 6201 5871
+ 2595 6202
* 3685 17
+ 6204 6028
+ 6205 5866
+ 2610 6206
= 6203 6207
* 3685 1
+ 6042 6209
+ 6210 5857
+ 6211 5871
+ 2627 6212
* 3685 5
+ 6214 6037
+ 6215 5861
+ 6216 5866
+ 2644 6217
= 6213 6218
imp 6219 48
imp 6208 6220
imp 6221 48
imp 6222 2705
imp 6223 48
imp 6224 48
imp 737 6225
imp 6226 48
imp 6227 48
imp 6199 6228
imp 6229 48
imp 6230 48
imp 6190 6231
imp 6232 48
imp 6233 48
imp 6171 6234
imp 6235 48
imp 6236 48
imp 6152 6237
imp 6238 48
imp 6239 48
all 6240
imp 6241 48
imp 6242 48
all 6243
imp 6244 48
imp 6245 48
all 6246
imp 6247 48
imp 6248 48
all 6249
imp 6250 48
imp 6251 48
all 6252
imp 6253 48
imp 6254 48
all 6255
imp 6256 48
imp 6257 48
all 6258
imp 6259 48
imp 6260 48
all 6261
imp 6262 48
imp 6263 48
all 6264
imp 6265 48
imp 6266 48
all 6267
imp 6268 48
imp 6269 48
all 6270
imp 6271 48
imp 6272 48
all 6273
imp 6274 48
imp 6275 48
all 6276
imp 6277 48
imp 6278 48
all 6279
imp 6280 48
imp 6281 48
all 6282
imp 6283 48
imp 6284 48
all 6285
imp 6286 48
imp 6287 48
all 6288
imp 6289 48
imp 6290 48
all 6291
imp 6292 48
imp 6293 48
all 6294
imp 6295 48
imp 6296 48
all 6297
imp 6298 48
* 0 5478
+ 6300 6134
+ 6301 5968
+ 6133 6302
+ 2498 6303
v n59
* 19 5478
+ 6306 6128
+ 6307 5968
+ 6305 6308
+ 2512 6309
= 6304 6310
+ 6300 6128
+ 5957 6312
+ 6313 5968
+ 5789 6314
+ 2522 6315
+ 5963 6312
+ 6317 5968
+ 5961 6318
+ 2531 6319
= 6316 6320
imp 6321 48
imp 6311 6322
imp 6323 48
+ 6312 5963
+ 6133 6325
+ 1748 6326
+ 6312 5957
+ 6305 6328
+ 1764 6329
= 6327 6330
+ 5968 6301
+ 6332 5963
+ 5789 6333
+ 1773 6334
+ 5968 6307
+ 6336 5957
+ 5961 6337
+ 1782 6338
= 6335 6339
imp 6340 48
imp 6331 6341
imp 6342 48
+ 6307 5957
+ 6133 6344
+ 1793 6345
+ 6301 5963
+ 6305 6347
+ 1797 6348
= 6346 6349
+ 5963 6307
+ 6351 5957
+ 5789 6352
+ 1803 6353
+ 5957 6301
+ 6355 5963
+ 5961 6356
+ 1809 6357
= 6354 6358
imp 6359 48
imp 6350 6360
imp 6361 48
+ 1820 4393
+ 1824 4565
= 6363 6364
+ 1830 4049
+ 1835 4221
= 6366 6367
imp 6368 48
imp 6365 6369
imp 6370 48
* 3857 20
+ 6204 6372
+ 6373 6043
+ 2595 6374
* 3857 17
+ 6376 6200
+ 6377 6038
+ 2610 6378
= 6375 6379
* 3857 1
+ 6214 6381
+ 6382 6029
+ 6383 6043
+ 2627 6384
* 3857 5
+ 6386 6209
+ 6387 6033
+ 6388 6038
+ 2644 6389
= 6385 6390
imp 6391 48
imp 6380 6392
imp 6393 48
imp 6394 2705
imp 6395 48
imp 6396 48
imp 737 6397
imp 6398 48
imp 6399 48
imp 6371 6400
imp 6401 48
imp 6402 48
imp 6362 6403
imp 6404 48
imp 6405 48
imp 6343 6406
imp 6407 48
imp 6408 48
imp 6324 6409
imp 6410 48
imp 6411 48
all 6412
imp 6413 48
imp 6414 48
all 6415
imp 6416 48
imp 6417 48
all 6418
imp 6419 48
imp 6420 48
all 6421
imp 6422 48
imp 6423 48
all 6424
imp 6425 48
imp 6426 48
all 6427
imp 6428 48
imp 6429 48
all 6430
imp 6431 48
imp 6432 48
all 6433
imp 6434 48
imp 6435 48
all 6436
imp 6437 48
imp 6438 48
all 6439
imp 6440 48
imp 6441 48
all 6442
imp 6443 48
imp 6444 48
all 6445
imp 6446 48
imp 6447 48
all 6448
imp 6449 48
imp 6450 48
all 6451
imp 6452 48
imp 6453 48
all 6454
imp 6455 48
imp 6456 48
all 6457
imp 6458 48
imp 6459 48
all 6460
imp 6461 48
imp 6462 48
all 6463
imp 6464 48
imp 6465 48
all 6466
imp 6467 48
imp 6468 48
all 6469
imp 6470 48
+ 2192 2494
+ 6472 2497
+ 6473 6131
* 304 923
+ 6475 2418
+ 6476 2511
+ 6477 6137
= 6474 6478
+ 2511 6472
+ 6480 2497
+ 6481 6143
+ 2497 6476
+ 6483 2511
+ 6484 6147
= 6482 6485
imp 6486 48
imp 6479 6487
imp 6488 48
* 923 2019
+ 6490 2590
+ 6491 2594
+ 6492 6202
* 923 2027
+ 2604 6494
+ 6495 2609
+ 6496 6206
= 6493 6497
* 923 2037
+ 6499 2621
+ 6500 2625
+ 6501 2594
+ 6502 6212
* 923 2046
+ 2637 6504
+ 6505 2642
+ 6506 2609
+ 6507 6217
= 6503 6508
imp 6509 48
imp 6498 6510
imp 6511 48
imp 6512 2705
imp 6513 48
imp 6514 48
imp 737 6515
imp 6516 48
imp 6517 48
imp 6199 6518
imp 6519 48
imp 6520 48
imp 6190 6521
imp 6522 48
imp 6523 48
imp 6171 6524
imp 6525 48
imp 6526 48
imp 6489 6527
imp 6528 48
imp 6529 48
all 6530
imp 6531 48
imp 6532 48
all 6533
imp 6534 48
imp 6535 48
all 6536
imp 6537 48
imp 6538 48
all 6539
imp 6540 48
imp 6541 48
all 6542
imp 6543 48
imp 6544 48
all 6545
imp 6546 48
imp 6547 48
all 6548
imp 6549 48
imp 6550 48
all 6551
imp 6552 48
imp 6553 48
all 6554
imp 6555 48
imp 6556 48
all 6557
imp 6558 48
imp 6559 48
all 6560
imp 6561 48
imp 6562 48
all 6563
imp 6564 48
imp 6565 48
all 6566
imp 6567 48
imp 6568 48
all 6569
imp 6570 48
imp 6571 48
all 6572
imp 6573 48
imp 6574 48
all 6575
imp 6576 48
imp 6577 48
all 6578
imp 6579 48
imp 6580 48
all 6581
imp 6582 48
imp 6583 48
all 6584
imp 6585 48
spec 6469 17 2493
* 304 927
+ 2180 6588
+ 6589 2497
+ 6590 5959
* 304 930
+ 6592 2181
+ 6593 2511
+ 6594 5965
= 6591 6595
+ 2511 6589
+ 6597 2497
+ 6598 5971
+ 2497 6593
+ 6600 2511
+ 6601 5975
= 6599 6602
imp 6603 48
imp 6596 6604
imp 6605 48
* 930 2019
* 927 2027
+ 6607 6608
+ 6609 2594
+ 6610 6030
* 927 2019
* 930 2027
+ 6612 6613
+ 6614 2609
+ 6615 6034
= 6611 6616
* 930 2037
* 927 2046
+ 6618 6619
+ 6620 2625
+ 6621 2594
+ 6622 6040
* 927 2037
* 930 2046
+ 6624 6625
+ 6626 2642
+ 6627 2609
+ 6628 6045
= 6623 6629
imp 6630 48
imp 6617 6631
imp 6632 48
imp 6633 2705
imp 6634 48
imp 6635 48
imp 737 6636
imp 6637 48
imp 6638 48
imp 6027 6639
imp 6640 48
imp 6641 48
imp 6018 6642
imp 6643 48
imp 6644 48
imp 5999 6645
imp 6646 48
imp 6647 48
imp 6606 6648
imp 6649 48
imp 6650 48
all 6651
imp 6652 48
imp 6653 48
all 6654
imp 6655 48
imp 6656 48
all 6657
imp 6658 48
imp 6659 48
all 6660
imp 6661 48
imp 6662 48
all 6663
imp 6664 48
imp 6665 48
all 6666
imp 6667 48
imp 6668 48
all 6669
imp 6670 48
imp 6671 48
all 6672
imp 6673 48
imp 6674 48
all 6675
imp 6676 48
imp 6677 48
all 6678
imp 6679 48
imp 6680 48
all 6681
imp 6682 48
imp 6683 48
all 6684
imp 6685 48
imp 6686 48
all 6687
imp 6688 48
imp 6689 48
all 6690
imp 6691 48
imp 6692 48
all 6693
imp 6694 48
imp 6695 48
all 6696
imp 6697 48
imp 6698 48
all 6699
imp 6700 48
imp 6701 48
all 6702
imp 6703 48
spec 6584 20 2493
+ 2181 2508
+ 2494 2421
+ 6706 6707
+ 6708 5787
+ 6588 2417
+ 2418 2510
+ 6710 6711
+ 6712 5793
= 6709 6713
+ 6711 6706
+ 6715 6707
+ 6716 5799
+ 6707 6710
+ 6718 6711
+ 6719 5803
= 6717 6720
imp 6721 48
imp 6714 6722
imp 6723 48
+ 6612 2605
+ 2592 2621
+ 6725 6726
+ 6727 5858
+ 2589 6608
+ 2637 2608
+ 6729 6730
+ 6731 5862
= 6728 6732
+ 6624 2638
+ 2604 2624
+ 6734 6735
+ 6736 6726
+ 6737 5868
+ 2620 6619
+ 2640 2590
+ 6739 6740
+ 6741 6730
+ 6742 5873
= 6738 6743
imp 6744 48
imp 6733 6745
imp 6746 48
imp 6747 2705
imp 6748 48
imp 6749 48
imp 737 6750
imp 6751 48
imp 6752 48
imp 5855 6753
imp 6754 48
imp 6755 48
imp 5846 6756
imp 6757 48
imp 6758 48
imp 5827 6759
imp 6760 48
imp 6761 48
imp 6724 6762
imp 6763 48
imp 6764 48
all 6765
imp 6766 48
imp 6767 48
all 6768
imp 6769 48
imp 6770 48
all 6771
imp 6772 48
imp 6773 48
all 6774
imp 6775 48
imp 6776 48
all 6777
imp 6778 48
imp 6779 48
all 6780
imp 6781 48
imp 6782 48
all 6783
imp 6784 48
imp 6785 48
all 6786
imp 6787 48
imp 6788 48
all 6789
imp 6790 48
imp 6791 48
all 6792
imp 6793 48
imp 6794 48
all 6795
imp 6796 48
imp 6797 48
all 6798
imp 6799 48
imp 6800 48
all 6801
imp 6802 48
imp 6803 48
all 6804
imp 6805 48
imp 6806 48
all 6807
imp 6808 48
imp 6809 48
all 6810
imp 6811 48
imp 6812 48
all 6813
imp 6814 48
spec 6702 5 2493
spec 6813 1 2493
+ 2418 2496
+ 2510 1742
+ 6818 6819
+ 6820 5304
+ 2494 2426
+ 2421 2186
+ 6822 6823
+ 6824 5310
= 6821 6825
+ 6823 6818
+ 6827 6819
+ 6828 5316
+ 6819 6822
+ 6830 6823
+ 6831 5320
= 6829 6832
imp 6833 48
imp 6826 6834
imp 6835 48
+ 2502 1743
+ 6837 1747
+ 6838 5327
+ 2532 1759
+ 6840 1763
+ 6841 5330
= 6839 6842
+ 1747 6840
+ 6844 1747
+ 6845 5335
+ 1763 6837
+ 6847 1763
+ 6848 5339
= 6846 6849
imp 6850 48
imp 6843 6851
imp 6852 48
* 1461 36
+ 6854 2014
+ 6855 2018
* 924 6856
* 1461 27
+ 2021 6858
+ 6859 2026
* 928 6860
+ 6857 6861
* 1461 45
+ 6863 2031
+ 6864 2035
+ 6865 2018
* 538 6866
* 1461 41
+ 2039 6868
+ 6869 2044
+ 6870 2026
* 931 6871
+ 6867 6872
+ 6862 6873
+ 6874 5375
* 928 6856
* 924 6860
+ 6876 6877
* 931 6866
* 538 6871
+ 6879 6880
+ 6878 6881
+ 6882 5379
= 6875 6883
* 924 6866
* 928 6871
+ 6885 6886
* 931 6856
* 538 6860
+ 6888 6889
+ 6887 6890
+ 6891 6873
+ 6892 5385
* 928 6866
* 924 6871
+ 6894 6895
* 538 6856
* 931 6860
+ 6897 6898
+ 6896 6899
+ 6900 6881
+ 6901 5390
= 6893 6902
imp 6903 48
imp 6884 6904
imp 6905 48
+ 35 1332
= 2658 6907
imp 6908 2664
imp 6909 48
imp 6910 48
all 6911
imp 6912 48
imp 6913 48
all 6914
imp 6915 48
imp 6916 48
all 6917
imp 6918 48
imp 6919 48
all 6920
imp 6921 48
imp 6922 48
imp 6923 2702
imp 6924 48
imp 6925 48
imp 6906 6926
imp 6927 48
imp 6928 48
imp 737 6929
imp 6930 48
imp 6931 48
imp 5372 6932
imp 6933 48
imp 6934 48
imp 5363 6935
imp 6936 48
imp 6937 48
imp 6853 6938
imp 6939 48
imp 6940 48
imp 6836 6941
imp 6942 48
imp 6943 48
all 6944
imp 6945 48
imp 6946 48
all 6947
imp 6948 48
imp 6949 48
all 6950
imp 6951 48
imp 6952 48
all 6953
imp 6954 48
imp 6955 48
all 6956
imp 6957 48
imp 6958 48
all 6959
imp 6960 48
imp 6961 48
all 6962
imp 6963 48
imp 6964 48
all 6965
imp 6966 48
imp 6967 48
all 6968
imp 6969 48
imp 6970 48
all 6971
imp 6972 48
imp 6973 48
all 6974
imp 6975 48
imp 6976 48
all 6977
imp 6978 48
imp 6979 48
all 6980
imp 6981 48
imp 6982 48
all 6983
imp 6984 48
imp 6985 48
all 6986
imp 6987 48
spec 5630 921 2493
+ 2511 2187
+ 6990 5132
+ 2497 2173
+ 6992 5138
= 6991 6993
+ 2173 2511
+ 6995 2187
+ 6996 5144
+ 2187 2497
+ 6998 2173
+ 6999 5148
= 6997 7000
imp 7001 48
imp 6994 7002
imp 7003 48
+ 5682 1747
+ 7005 5155
+ 5668 1763
+ 7007 5158
= 7006 7008
+ 1747 5668
+ 7010 1747
+ 7011 5163
+ 1763 5682
+ 7013 1763
+ 7014 5167
= 7012 7015
imp 7016 48
imp 7009 7017
imp 7018 48
* 1465 36
* 1464 27
+ 7020 7021
+ 7022 2018
* 928 7023
* 1464 36
* 1465 27
+ 7025 7026
+ 7027 2026
* 931 7028
+ 7024 7029
* 1465 45
* 1464 41
+ 7031 7032
+ 7033 2035
+ 7034 2018
* 528 7035
* 1464 45
* 1465 41
+ 7037 7038
+ 7039 2044
+ 7040 2026
* 538 7041
+ 7036 7042
+ 7030 7043
+ 7044 5203
* 931 7023
* 928 7028
+ 7046 7047
* 538 7035
* 528 7041
+ 7049 7050
+ 7048 7051
+ 7052 5207
= 7045 7053
* 928 7035
* 931 7041
+ 7055 7056
* 538 7023
* 528 7028
+ 7058 7059
+ 7057 7060
+ 7061 7043
+ 7062 5213
* 931 7035
* 928 7041
+ 7064 7065
* 528 7023
* 538 7028
+ 7067 7068
+ 7066 7069
+ 7070 7051
+ 7071 5218
= 7063 7072
imp 7073 48
imp 7054 7074
imp 7075 48
+ 26 1352
+ 35 1362
= 7077 7078
imp 7079 2664
imp 7080 48
imp 7081 48
all 7082
imp 7083 48
imp 7084 48
all 7085
imp 7086 48
imp 7087 48
all 7088
imp 7089 48
imp 7090 48
all 7091
imp 7092 48
imp 7093 48
imp 7094 2702
imp 7095 48
imp 7096 48
imp 7076 7097
imp 7098 48
imp 7099 48
imp 737 7100
imp 7101 48
imp 7102 48
imp 5200 7103
imp 7104 48
imp 7105 48
imp 5191 7106
imp 7107 48
imp 7108 48
imp 7019 7109
imp 7110 48
imp 7111 48
imp 7004 7112
imp 7113 48
imp 7114 48
all 7115
imp 7116 48
imp 7117 48
all 7118
imp 7119 48
imp 7120 48
all 7121
imp 7122 48
imp 7123 48
all 7124
imp 7125 48
imp 7126 48
all 7127
imp 7128 48
imp 7129 48
all 7130
imp 7131 48
imp 7132 48
all 7133
imp 7134 48
imp 7135 48
all 7136
imp 7137 48
imp 7138 48
all 7139
imp 7140 48
imp 7141 48
all 7142
imp 7143 48
imp 7144 48
all 7145
imp 7146 48
imp 7147 48
all 7148
imp 7149 48
imp 7150 48
all 7151
imp 7152 48
imp 7153 48
all 7154
imp 7155 48
spec 6986 924 2493
+ 2172 1745
+ 6823 7158
+ 7159 4960
+ 1759 2174
+ 6819 7161
+ 7162 4966
= 7160 7163
+ 7161 6823
+ 7165 7158
+ 7166 4972
+ 7158 6819
+ 7168 7161
+ 7169 4976
= 7167 7170
imp 7171 48
imp 7164 7172
imp 7173 48
+ 5645 1783
+ 1750 1746
+ 7175 7176
+ 7177 4983
+ 5681 1749
+ 1775 1762
+ 7179 7180
+ 7181 4986
= 7178 7182
+ 7176 7179
+ 7184 7176
+ 7185 4991
+ 7180 7175
+ 7187 7180
+ 7188 4995
= 7186 7189
imp 7190 48
imp 7183 7191
imp 7192 48
* 1384 27
+ 7025 7194
* 1375 41
+ 2016 7196
+ 7195 7197
* 931 7198
* 1384 36
+ 7200 7021
* 1375 45
+ 7202 2025
+ 7201 7203
* 538 7204
+ 7199 7205
* 1384 41
+ 7037 7207
* 1375 36
+ 7209 2034
+ 7208 7210
+ 7211 7197
* 554 7212
* 1384 45
+ 7214 7032
* 1375 27
+ 2042 7216
+ 7215 7217
+ 7218 7203
* 528 7219
+ 7213 7220
+ 7206 7221
+ 7222 5031
* 538 7198
* 931 7204
+ 7224 7225
* 528 7212
* 554 7219
+ 7227 7228
+ 7226 7229
+ 7230 5035
= 7223 7231
* 931 7212
* 538 7219
+ 7233 7234
* 528 7198
* 554 7204
+ 7236 7237
+ 7235 7238
+ 7239 7221
+ 7240 5041
* 538 7212
* 931 7219
+ 7242 7243
* 554 7198
* 528 7204
+ 7245 7246
+ 7244 7247
+ 7248 7229
+ 7249 5046
= 7241 7250
imp 7251 48
imp 7232 7252
imp 7253 48
+ 26 1459
+ 35 1352
= 7255 7256
+ 44 1461
= 2661 7258
imp 7259 48
imp 7257 7260
imp 7261 48
imp 7262 48
all 7263
imp 7264 48
imp 7265 48
all 7266
imp 7267 48
imp 7268 48
all 7269
imp 7270 48
imp 7271 48
all 7272
imp 7273 48
imp 7274 48
imp 7275 2702
imp 7276 48
imp 7277 48
imp 7254 7278
imp 7279 48
imp 7280 48
imp 737 7281
imp 7282 48
imp 7283 48
imp 5028 7284
imp 7285 48
imp 7286 48
imp 5019 7287
imp 7288 48
imp 7289 48
imp 7193 7290
imp 7291 48
imp 7292 48
imp 7174 7293
imp 7294 48
imp 7295 48
all 7296
imp 7297 48
imp 7298 48
all 7299
imp 7300 48
imp 7301 48
all 7302
imp 7303 48
imp 7304 48
all 7305
imp 7306 48
imp 7307 48
all 7308
imp 7309 48
imp 7310 48
all 7311
imp 7312 48
imp 7313 48
all 7314
imp 7315 48
imp 7316 48
all 7317
imp 7318 48
imp 7319 48
all 7320
imp 7321 48
imp 7322 48
all 7323
imp 7324 48
imp 7325 48
all 7326
imp 7327 48
imp 7328 48
all 7329
imp 7330 48
imp 7331 48
all 7332
imp 7333 48
spec 7154 928 2493
+ 2176 4563
+ 2190 4569
= 7336 7337
+ 2199 4575
+ 2208 4579
= 7339 7340
imp 7341 48
imp 7338 7342
imp 7343 48
+ 1776 1767
+ 7345 4586
+ 1784 1754
+ 7347 4589
= 7346 7348
+ 1767 1784
+ 7350 1767
+ 7351 4594
+ 1754 1776
+ 7353 1754
+ 7354 4598
= 7352 7355
imp 7356 48
imp 7349 7357
imp 7358 48
+ 7200 7216
* 1395 45
* 1405 41
+ 7361 7362
+ 7360 7363
* 538 7364
+ 7209 7194
* 1405 45
* 1395 41
+ 7367 7368
+ 7366 7369
* 528 7370
+ 7365 7371
+ 7214 7196
* 1405 36
* 1395 27
+ 7374 7375
+ 7373 7376
+ 7377 7363
* 546 7378
+ 7202 7207
* 1395 36
* 1405 27
+ 7381 7382
+ 7380 7383
+ 7384 7369
* 554 7385
+ 7379 7386
+ 7372 7387
+ 7388 4634
* 528 7364
* 538 7370
+ 7390 7391
* 554 7378
* 546 7385
+ 7393 7394
+ 7392 7395
+ 7396 4638
= 7389 7397
* 538 7378
* 528 7385
+ 7399 7400
* 554 7364
* 546 7370
+ 7402 7403
+ 7401 7404
+ 7405 7387
+ 7406 4644
* 528 7378
* 538 7385
+ 7408 7409
* 546 7364
* 554 7370
+ 7411 7412
+ 7410 7413
+ 7414 7395
+ 7415 4649
= 7407 7416
imp 7417 48
imp 7398 7418
imp 7419 48
+ 26 1461
+ 35 1459
= 7421 7422
+ 40 1464
+ 44 1465
= 7424 7425
imp 7426 48
imp 7423 7427
imp 7428 48
imp 7429 48
all 7430
imp 7431 48
imp 7432 48
all 7433
imp 7434 48
imp 7435 48
all 7436
imp 7437 48
imp 7438 48
all 7439
imp 7440 48
imp 7441 48
imp 7442 2702
imp 7443 48
imp 7444 48
imp 7420 7445
imp 7446 48
imp 7447 48
imp 737 7448
imp 7449 48
imp 7450 48
imp 4631 7451
imp 7452 48
imp 7453 48
imp 4622 7454
imp 7455 48
imp 7456 48
imp 7359 7457
imp 7458 48
imp 7459 48
imp 7344 7460
imp 7461 48
imp 7462 48
all 7463
imp 7464 48
imp 7465 48
all 7466
imp 7467 48
imp 7468 48
all 7469
imp 7470 48
imp 7471 48
all 7472
imp 7473 48
imp 7474 48
all 7475
imp 7476 48
imp 7477 48
all 7478
imp 7479 48
imp 7480 48
all 7481
imp 7482 48
imp 7483 48
all 7484
imp 7485 48
imp 7486 48
all 7487
imp 7488 48
imp 7489 48
all 7490
imp 7491 48
imp 7492 48
all 7493
imp 7494 48
imp 7495 48
all 7496
imp 7497 48
spec 7332 931 2493
+ 2188 529
+ 7161 7500
+ 7501 4391
* 304 36
+ 1762 7503
+ 7158 7504
+ 7505 4397
= 7502 7506
+ 7504 7161
+ 7508 7500
+ 7509 4403
+ 7500 7158
+ 7511 7504
+ 7512 4407
= 7510 7513
imp 7514 48
imp 7507 7515
imp 7516 48
+ 1750 1752
* 19 967
+ 1753 7519
+ 7518 7520
+ 7521 4414
+ 1775 1765
* 0 967
+ 1766 7524
+ 7523 7525
+ 7526 4417
= 7522 7527
+ 7520 7523
+ 7529 7520
+ 7530 4422
+ 7525 7518
+ 7532 7525
+ 7533 4426
= 7531 7534
imp 7535 48
imp 7528 7536
imp 7537 48
* 0 969
+ 7539 530
+ 7540 548
+ 7541 4433
* 19 969
+ 7543 540
+ 7544 556
+ 7545 4436
= 7542 7546
+ 548 7544
+ 7548 548
+ 7549 4441
+ 556 7540
+ 7551 556
+ 7552 4445
= 7550 7553
imp 7554 48
imp 7547 7555
imp 7556 48
* 1375 969
+ 7558 7382
* 967 45
+ 7560 7368
+ 7559 7561
* 528 7562
* 1405 969
+ 7564 7216
* 967 41
+ 7361 7566
+ 7565 7567
* 554 7568
+ 7563 7569
+ 7202 7362
* 1395 969
* 967 27
+ 7572 7573
+ 7571 7574
+ 7575 7561
* 36 7576
+ 7367 7196
+ 980 7375
+ 7578 7579
+ 7580 7567
* 546 7581
+ 7577 7582
+ 7570 7583
+ 7584 4462
* 554 7562
* 528 7568
+ 7586 7587
* 546 7576
* 36 7581
+ 7589 7590
+ 7588 7591
+ 7592 4466
= 7585 7593
* 528 7576
* 554 7581
+ 7595 7596
* 546 7562
* 36 7568
+ 7598 7599
+ 7597 7600
+ 7601 7583
+ 7602 4472
* 554 7576
* 528 7581
+ 7604 7605
* 36 7562
* 546 7568
+ 7607 7608
+ 7606 7609
+ 7610 7591
+ 7611 4477
= 7603 7612
imp 7613 48
imp 7594 7614
imp 7615 48
+ 26 1465
+ 35 1461
= 7617 7618
+ 40 1384
+ 44 1464
= 7620 7621
imp 7622 48
imp 7619 7623
imp 7624 48
imp 7625 48
all 7626
imp 7627 48
imp 7628 48
all 7629
imp 7630 48
imp 7631 48
all 7632
imp 7633 48
imp 7634 48
all 7635
imp 7636 48
imp 7637 48
+ 35 1375
= 2680 7639
imp 7640 2686
imp 7641 48
imp 7642 48
all 7643
imp 7644 48
imp 7645 48
all 7646
imp 7647 48
imp 7648 48
all 7649
imp 7650 48
imp 7651 48
all 7652
imp 7653 48
imp 7654 48
imp 7655 48
imp 7638 7656
imp 7657 48
imp 7658 48
imp 7616 7659
imp 7660 48
imp 7661 48
imp 737 7662
imp 7663 48
imp 7664 48
imp 4459 7665
imp 7666 48
imp 7667 48
imp 7557 7668
imp 7669 48
imp 7670 48
imp 7538 7671
imp 7672 48
imp 7673 48
imp 7517 7674
imp 7675 48
imp 7676 48
all 7677
imp 7678 48
imp 7679 48
all 7680
imp 7681 48
imp 7682 48
all 7683
imp 7684 48
imp 7685 48
all 7686
imp 7687 48
imp 7688 48
all 7689
imp 7690 48
imp 7691 48
all 7692
imp 7693 48
imp 7694 48
all 7695
imp 7696 48
imp 7697 48
all 7698
imp 7699 48
imp 7700 48
all 7701
imp 7702 48
imp 7703 48
all 7704
imp 7705 48
imp 7706 48
all 7707
imp 7708 48
spec 7496 538 2493
+ 7503 540
+ 2189 7711
+ 7712 4219
* 304 27
+ 529 7714
+ 2175 7715
+ 7716 4225
= 7713 7717
+ 7715 2189
+ 7719 7711
+ 7720 4231
+ 7711 2175
+ 7722 7715
+ 7723 4235
= 7721 7724
imp 7725 48
imp 7718 7726
imp 7727 48
+ 7524 7543
+ 1767 7729
+ 7730 4242
+ 7519 7539
+ 1754 7732
+ 7733 4245
= 7731 7734
+ 7729 1754
+ 7736 7729
+ 7737 4250
+ 7732 1767
+ 7739 7732
+ 7740 4254
= 7738 7741
imp 7742 48
imp 7735 7743
imp 7744 48
* 0 973
* 19 972
+ 7746 7747
+ 7748 548
+ 7749 4261
* 19 973
* 0 972
+ 7751 7752
+ 7753 556
+ 7754 4264
= 7750 7755
+ 548 7753
+ 7757 548
+ 7758 4269
+ 556 7748
+ 7760 556
+ 7761 4273
= 7759 7762
imp 7763 48
imp 7756 7764
imp 7765 48
* 1405 973
* 1395 972
+ 7767 7768
* 969 45
+ 7770 7566
+ 7769 7771
* 554 7772
* 1395 973
* 1405 972
+ 7774 7775
* 969 41
+ 7560 7777
+ 7776 7778
* 546 7779
+ 7773 7780
+ 7369 990
+ 7782 7771
* 27 7783
+ 7363 999
+ 7785 7778
* 36 7786
+ 7784 7787
+ 7781 7788
+ 7789 4290
* 546 7772
* 554 7779
+ 7791 7792
* 36 7783
* 27 7786
+ 7794 7795
+ 7793 7796
+ 7797 4294
= 7790 7798
* 554 7783
* 546 7786
+ 7800 7801
* 36 7772
* 27 7779
+ 7803 7804
+ 7802 7805
+ 7806 7788
+ 7807 4300
* 546 7783
* 554 7786
+ 7809 7810
* 27 7772
* 36 7779
+ 7812 7813
+ 7811 7814
+ 7815 7796
+ 7816 4305
= 7808 7817
imp 7818 48
imp 7799 7819
imp 7820 48
+ 26 1464
+ 35 1465
= 7822 7823
+ 40 1375
+ 44 1384
= 7825 7826
imp 7827 48
imp 7824 7828
imp 7829 48
imp 7830 48
all 7831
imp 7832 48
imp 7833 48
all 7834
imp 7835 48
imp 7836 48
all 7837
imp 7838 48
imp 7839 48
all 7840
imp 7841 48
imp 7842 48
+ 26 1395
+ 35 1405
= 7844 7845
imp 7846 2686
imp 7847 48
imp 7848 48
all 7849
imp 7850 48
imp 7851 48
all 7852
imp 7853 48
imp 7854 48
all 7855
imp 7856 48
imp 7857 48
all 7858
imp 7859 48
imp 7860 48
imp 7861 48
imp 7843 7862
imp 7863 48
imp 7864 48
imp 7821 7865
imp 7866 48
imp 7867 48
imp 737 7868
imp 7869 48
imp 7870 48
imp 4287 7871
imp 7872 48
imp 7873 48
imp 7766 7874
imp 7875 48
imp 7876 48
imp 7745 7877
imp 7878 48
imp 7879 48
imp 7728 7880
imp 7881 48
imp 7882 48
all 7883
imp 7884 48
imp 7885 48
all 7886
imp 7887 48
imp 7888 48
all 7889
imp 7890 48
imp 7891 48
all 7892
imp 7893 48
imp 7894 48
all 7895
imp 7896 48
imp 7897 48
all 7898
imp 7899 48
imp 7900 48
all 7901
imp 7902 48
imp 7903 48
all 7904
imp 7905 48
imp 7906 48
all 7907
imp 7908 48
imp 7909 48
all 7910
imp 7911 48
spec 7707 528 2493
+ 7714 532
+ 7504 7914
+ 7915 4047
* 304 45
+ 540 7917
+ 7500 7918
+ 7919 4053
= 7916 7920
+ 7918 7504
+ 7922 7914
+ 7923 4059
+ 7914 7500
+ 7925 7918
+ 7926 4063
= 7924 7927
imp 7928 48
imp 7921 7929
imp 7930 48
+ 7539 7751
+ 7520 7932
+ 7933 4070
+ 7543 7746
+ 7525 7935
+ 7936 4073
= 7934 7937
+ 7932 7525
+ 7939 7932
+ 7940 4078
+ 7935 7520
+ 7942 7935
+ 7943 4082
= 7941 7944
imp 7945 48
imp 7938 7946
imp 7947 48
+ 7752 2191
+ 2192 547
+ 7949 7950
+ 7951 4089
+ 7747 2177
+ 2178 533
+ 7953 7954
+ 7955 4092
= 7952 7956
+ 7950 7953
+ 7958 7950
+ 7959 4097
+ 7954 7949
+ 7961 7954
+ 7962 4101
= 7960 7963
imp 7964 48
imp 7957 7965
imp 7966 48
+ 7768 1325
+ 1358 7777
+ 7968 7969
* 546 7970
* 1395 920
+ 998 7972
* 973 41
+ 1326 7974
+ 7973 7975
* 36 7976
+ 7971 7977
* 1395 923
+ 7979 7566
+ 989 1347
+ 7980 7981
+ 7982 7969
* 45 7983
+ 1335 7368
+ 975 1334
+ 7985 7986
+ 7987 7975
* 27 7988
+ 7984 7989
+ 7978 7990
+ 7991 4118
* 36 7970
* 546 7976
+ 7993 7994
* 27 7983
* 45 7988
+ 7996 7997
+ 7995 7998
+ 7999 4122
= 7992 8000
* 546 7983
* 36 7988
+ 8002 8003
* 27 7970
* 45 7976
+ 8005 8006
+ 8004 8007
+ 8008 7990
+ 8009 4128
* 36 7983
* 546 7988
+ 8011 8012
* 45 7970
* 27 7976
+ 8014 8015
+ 8013 8016
+ 8017 7998
+ 8018 4133
= 8010 8019
imp 8020 48
imp 8001 8021
imp 8022 48
+ 26 1384
+ 35 1464
= 8024 8025
+ 40 1405
+ 44 1375
= 8027 8028
imp 8029 48
imp 8026 8030
imp 8031 48
imp 8032 48
all 8033
imp 8034 48
imp 8035 48
all 8036
imp 8037 48
imp 8038 48
all 8039
imp 8040 48
imp 8041 48
all 8042
imp 8043 48
imp 8044 48
+ 26 967
+ 35 1395
= 8046 8047
+ 44 969
= 2683 8049
imp 8050 48
imp 8048 8051
imp 8052 48
imp 8053 48
all 8054
imp 8055 48
imp 8056 48
all 8057
imp 8058 48
imp 8059 48
all 8060
imp 8061 48
imp 8062 48
all 8063
imp 8064 48
imp 8065 48
imp 8066 48
imp 8045 8067
imp 8068 48
imp 8069 48
imp 8023 8070
imp 8071 48
imp 8072 48
imp 737 8073
imp 8074 48
imp 8075 48
imp 4115 8076
imp 8077 48
imp 8078 48
imp 7967 8079
imp 8080 48
imp 8081 48
imp 7948 8082
imp 8083 48
imp 8084 48
imp 7931 8085
imp 8086 48
imp 8087 48
all 8088
imp 8089 48
imp 8090 48
all 8091
imp 8092 48
imp 8093 48
all 8094
imp 8095 48
imp 8096 48
all 8097
imp 8098 48
imp 8099 48
all 8100
imp 8101 48
imp 8102 48
all 8103
imp 8104 48
imp 8105 48
all 8106
imp 8107 48
imp 8108 48
all 8109
imp 8110 48
imp 8111 48
all 8112
imp 8113 48
spec 7910 554 2493
+ 7917 533
+ 7715 8116
+ 8117 3855
* 304 41
+ 532 8119
+ 7711 8120
+ 8121 3861
= 8118 8122
+ 8120 7715
+ 8124 8116
+ 8125 3867
+ 8116 7711
+ 8127 8120
+ 8128 3871
= 8126 8129
imp 8130 48
imp 8123 8131
imp 8132 48
+ 7729 7748
+ 8134 3878
+ 7732 7753
+ 8136 3881
= 8135 8137
+ 7748 7732
+ 8139 7748
+ 8140 3886
+ 7753 7729
+ 8142 7753
+ 8143 3890
= 8141 8144
imp 8145 48
imp 8138 8146
imp 8147 48
+ 2179 2201
+ 8149 3897
+ 2193 2210
+ 8151 3900
= 8150 8152
+ 2201 2193
+ 8154 2201
+ 8155 3905
+ 2210 2179
+ 8157 2210
+ 8158 3909
= 8156 8159
imp 8160 48
imp 8153 8161
imp 8162 48
* 36 1331
* 27 1340
+ 8164 8165
* 41 1351
* 45 1361
+ 8167 8168
+ 8166 8169
+ 8170 3926
* 27 1331
* 36 1340
+ 8172 8173
* 45 1351
* 41 1361
+ 8175 8176
+ 8174 8177
+ 8178 3930
= 8171 8179
* 36 1351
* 27 1361
+ 8181 8182
* 45 1331
* 41 1340
+ 8184 8185
+ 8183 8186
+ 8187 8169
+ 8188 3936
* 27 1351
* 36 1361
+ 8190 8191
* 41 1331
* 45 1340
+ 8193 8194
+ 8192 8195
+ 8196 8177
+ 8197 3941
= 8189 8198
imp 8199 48
imp 8180 8200
imp 8201 48
+ 26 1375
+ 35 1384
= 8203 8204
+ 40 1395
+ 44 1405
= 8206 8207
imp 8208 48
imp 8205 8209
imp 8210 48
imp 8211 48
all 8212
imp 8213 48
imp 8214 48
all 8215
imp 8216 48
imp 8217 48
all 8218
imp 8219 48
imp 8220 48
all 8221
imp 8222 48
imp 8223 48
+ 26 969
+ 35 967
= 8225 8226
+ 40 972
+ 44 973
= 8228 8229
imp 8230 48
imp 8227 8231
imp 8232 48
imp 8233 48
all 8234
imp 8235 48
imp 8236 48
all 8237
imp 8238 48
imp 8239 48
all 8240
imp 8241 48
imp 8242 48
all 8243
imp 8244 48
imp 8245 48
imp 8246 48
imp 8224 8247
imp 8248 48
imp 8249 48
imp 8202 8250
imp 8251 48
imp 8252 48
imp 737 8253
imp 8254 48
imp 8255 48
imp 3923 8256
imp 8257 48
imp 8258 48
imp 8163 8259
imp 8260 48
imp 8261 48
imp 8148 8262
imp 8263 48
imp 8264 48
imp 8133 8265
imp 8266 48
imp 8267 48
all 8268
imp 8269 48
imp 8270 48
all 8271
imp 8272 48
imp 8273 48
all 8274
imp 8275 48
imp 8276 48
all 8277
imp 8278 48
imp 8279 48
all 8280
imp 8281 48
imp 8282 48
all 8283
imp 8284 48
imp 8285 48
all 8286
imp 8287 48
imp 8288 48
all 8289
imp 8290 48
spec 8112 546 2493
+ 8119 379
+ 7918 8293
+ 8294 3683
* 304 67
+ 533 8296
+ 7914 8297
+ 8298 3689
= 8295 8299
+ 8297 7918
+ 8301 8293
+ 8302 3695
+ 8293 7914
+ 8304 8297
+ 8305 3699
= 8303 8306
imp 8307 48
imp 8300 8308
imp 8309 48
+ 7932 7949
+ 8311 3706
+ 7935 7953
+ 8313 3709
= 8312 8314
+ 7949 7935
+ 8316 7949
+ 8317 3714
+ 7953 7932
+ 8319 7953
+ 8320 3718
= 8318 8321
imp 8322 48
imp 8315 8323
imp 8324 48
+ 2192 2209
+ 2181 2440
+ 8326 8327
+ 8328 3725
+ 2178 2180
+ 2200 2417
+ 8330 8331
+ 8332 3728
= 8329 8333
+ 8327 8330
+ 8335 8327
+ 8336 3733
+ 8331 8326
+ 8338 8331
+ 8339 3737
= 8337 8340
imp 8341 48
imp 8334 8342
imp 8343 48
+ 2418 372
+ 8345 1819
+ 8346 1362
+ 8345 1823
+ 8348 1332
= 8347 8349
+ 2418 1827
+ 415 8351
+ 8352 1819
+ 8353 1459
* 165 924
+ 8355 372
+ 415 8356
+ 8357 1823
+ 8358 1352
= 8354 8359
imp 8360 48
imp 8350 8361
imp 8362 48
+ 1065 646
+ 8364 650
+ 8365 20
* 27 923
* 923 27
+ 8367 8368
+ 8369 658
+ 8370 17
= 8366 8371
* 923 45
+ 8373 663
* 45 923
+ 8375 666
+ 8374 8376
+ 8377 650
+ 8378 1
* 923 41
+ 671 8380
* 41 923
+ 8382 675
+ 8381 8383
+ 8384 658
+ 8385 5
= 8379 8386
imp 8387 48
imp 8372 8388
imp 8389 48
+ 1112 685
+ 8391 689
+ 8392 65
+ 1104 693
+ 8394 697
+ 8395 67
= 8393 8396
+ 1133 705
+ 703 8398
+ 8399 689
+ 8400 70
+ 1124 714
+ 712 8402
+ 8403 697
+ 8404 72
= 8401 8405
imp 8406 48
imp 8397 8407
imp 8408 48
imp 8409 48
imp 8390 8410
imp 8411 48
imp 8412 48
all 8413
imp 8414 48
imp 8415 48
all 8416
imp 8417 48
imp 8418 48
all 8419
imp 8420 48
imp 8421 48
all 8422
imp 8423 48
+ 1326 1337
+ 1091 1400
+ 8425 8426
* 27 8427
+ 1358 1354
+ 1338 922
+ 8429 8430
* 45 8431
+ 8428 8432
+ 1345 1390
+ 1348 1081
+ 8434 8435
+ 8436 8426
* 67 8437
+ 1329 1377
+ 1073 1328
+ 8439 8440
+ 8441 8430
* 41 8442
+ 8438 8443
+ 8433 8444
+ 8445 3754
* 45 8427
* 27 8431
+ 8447 8448
* 41 8437
* 67 8442
+ 8450 8451
+ 8449 8452
+ 8453 3758
= 8446 8454
* 27 8437
* 45 8442
+ 8456 8457
* 41 8427
* 67 8431
+ 8459 8460
+ 8458 8461
+ 8462 8444
+ 8463 3764
* 45 8437
* 27 8442
+ 8465 8466
* 67 8427
* 41 8431
+ 8468 8469
+ 8467 8470
+ 8471 8452
+ 8472 3769
= 8464 8473
imp 8474 48
imp 8455 8475
imp 8476 48
+ 26 1405
= 8478 7639
+ 40 967
+ 44 1395
= 8480 8481
imp 8482 48
imp 8479 8483
imp 8484 48
imp 8485 48
all 8486
imp 8487 48
imp 8488 48
all 8489
imp 8490 48
imp 8491 48
all 8492
imp 8493 48
imp 8494 48
all 8495
imp 8496 48
imp 8497 48
+ 26 973
+ 35 969
= 8499 8500
+ 40 920
+ 44 972
= 8502 8503
imp 8504 48
imp 8501 8505
imp 8506 48
imp 8507 48
all 8508
imp 8509 48
imp 8510 48
all 8511
imp 8512 48
imp 8513 48
all 8514
imp 8515 48
imp 8516 48
all 8517
imp 8518 48
imp 8519 48
imp 8520 48
imp 8498 8521
imp 8522 48
imp 8523 48
imp 8477 8524
imp 8525 48
imp 8526 48
imp 8424 8527
imp 8528 48
imp 8529 48
imp 8363 8530
imp 8531 48
imp 8532 48
imp 8344 8533
imp 8534 48
imp 8535 48
imp 8325 8536
imp 8537 48
imp 8538 48
imp 8310 8539
imp 8540 48
imp 8541 48
all 8542
imp 8543 48
imp 8544 48
all 8545
imp 8546 48
imp 8547 48
all 8548
imp 8549 48
imp 8550 48
all 8551
imp 8552 48
imp 8553 48
all 8554
imp 8555 48
imp 8556 48
all 8557
imp 8558 48
imp 8559 48
all 8560
imp 8561 48
spec 8289 36 2493
+ 8296 372
+ 8120 8564
+ 8565 3511
* 304 65
+ 379 8567
+ 8116 8568
+ 8569 3517
= 8566 8570
+ 8568 8120
+ 8572 8564
+ 8573 3523
+ 8564 8116
+ 8575 8568
+ 8576 3527
= 8574 8577
imp 8578 48
imp 8571 8579
imp 8580 48
+ 7748 2179
+ 8582 3534
+ 7753 2193
+ 8584 3537
= 8583 8585
+ 2179 7753
+ 8587 2179
+ 8588 3542
+ 2193 7748
+ 8590 2193
+ 8591 3546
= 8589 8592
imp 8593 48
imp 8586 8594
imp 8595 48
+ 2201 2435
+ 8597 3553
+ 2210 2441
+ 8599 3556
= 8598 8600
+ 2435 2210
+ 8602 2435
+ 8603 3561
+ 2441 2201
+ 8605 2441
+ 8606 3565
= 8604 8607
imp 8608 48
imp 8601 8609
imp 8610 48
+ 2433 1819
+ 8612 1352
+ 2433 1823
+ 8614 1362
= 8613 8615
* 165 931
+ 2426 8617
+ 415 8618
+ 8619 1819
+ 8620 1461
* 165 928
+ 8622 2421
+ 415 8623
+ 8624 1823
+ 8625 1459
= 8621 8626
imp 8627 48
imp 8616 8628
imp 8629 48
+ 1077 650
+ 8631 20
+ 1069 658
+ 8633 17
= 8632 8634
* 930 45
* 927 41
+ 8636 8637
* 45 930
* 41 927
+ 8639 8640
+ 8638 8641
+ 8642 650
+ 8643 1
* 927 45
* 930 41
+ 8645 8646
* 41 930
* 45 927
+ 8648 8649
+ 8647 8650
+ 8651 658
+ 8652 5
= 8644 8653
imp 8654 48
imp 8635 8655
imp 8656 48
+ 1122 689
+ 8658 65
+ 1131 697
+ 8660 67
= 8659 8661
+ 703 1116
+ 8663 689
+ 8664 70
+ 712 1108
+ 8666 697
+ 8667 72
= 8665 8668
imp 8669 48
imp 8662 8670
imp 8671 48
imp 8672 48
imp 8657 8673
imp 8674 48
imp 8675 48
all 8676
imp 8677 48
imp 8678 48
all 8679
imp 8680 48
imp 8681 48
all 8682
imp 8683 48
imp 8684 48
all 8685
imp 8686 48
+ 1339 938
* 45 8688
+ 1330 926
* 41 8690
+ 8689 8691
+ 1392 1083
+ 8693 938
* 65 8694
+ 1402 1092
+ 8696 926
* 67 8697
+ 8695 8698
+ 8692 8699
+ 8700 3582
* 41 8688
* 45 8690
+ 8702 8703
* 67 8694
* 65 8697
+ 8705 8706
+ 8704 8707
+ 8708 3586
= 8701 8709
* 45 8694
* 41 8697
+ 8711 8712
* 67 8688
* 65 8690
+ 8714 8715
+ 8713 8716
+ 8717 8699
+ 8718 3592
* 41 8694
* 45 8697
+ 8720 8721
* 65 8688
* 67 8690
+ 8723 8724
+ 8722 8725
+ 8726 8707
+ 8727 3597
= 8719 8728
imp 8729 48
imp 8710 8730
imp 8731 48
+ 40 969
+ 44 967
= 8733 8734
imp 8735 48
imp 7846 8736
imp 8737 48
imp 8738 48
all 8739
imp 8740 48
imp 8741 48
all 8742
imp 8743 48
imp 8744 48
all 8745
imp 8746 48
imp 8747 48
all 8748
imp 8749 48
imp 8750 48
+ 26 972
+ 35 973
= 8752 8753
+ 40 923
+ 44 920
= 8755 8756
imp 8757 48
imp 8754 8758
imp 8759 48
imp 8760 48
all 8761
imp 8762 48
imp 8763 48
all 8764
imp 8765 48
imp 8766 48
all 8767
imp 8768 48
imp 8769 48
all 8770
imp 8771 48
imp 8772 48
imp 8773 48
imp 8751 8774
imp 8775 48
imp 8776 48
imp 8732 8777
imp 8778 48
imp 8779 48
imp 8687 8780
imp 8781 48
imp 8782 48
imp 8630 8783
imp 8784 48
imp 8785 48
imp 8611 8786
imp 8787 48
imp 8788 48
imp 8596 8789
imp 8790 48
imp 8791 48
imp 8581 8792
imp 8793 48
imp 8794 48
all 8795
imp 8796 48
imp 8797 48
all 8798
imp 8799 48
imp 8800 48
all 8801
imp 8802 48
imp 8803 48
all 8804
imp 8805 48
imp 8806 48
all 8807
imp 8808 48
imp 8809 48
all 8810
imp 8811 48
spec 8560 27 2493
+ 8567 382
+ 8297 8814
+ 8815 3339
* 304 72
+ 372 8817
+ 8293 8818
+ 8819 3345
= 8816 8820
+ 8818 8297
+ 8822 8814
+ 8823 3351
+ 8814 8293
+ 8825 8818
+ 8826 3355
= 8824 8827
imp 8828 48
imp 8821 8829
imp 8830 48
+ 7949 8326
+ 8832 3362
+ 7953 8330
+ 8834 3365
= 8833 8835
+ 8326 7953
+ 8837 8326
+ 8838 3370
+ 8330 7949
+ 8840 8330
+ 8841 3374
= 8839 8842
imp 8843 48
imp 8836 8844
imp 8845 48
+ 2418 2420
+ 8327 8847
+ 8848 3381
+ 2434 2426
+ 8331 8850
+ 8851 3384
= 8849 8852
+ 8847 8331
+ 8854 8847
+ 8855 3389
+ 8850 8327
+ 8857 8850
+ 8858 3393
= 8856 8859
imp 8860 48
imp 8853 8861
imp 8862 48
+ 2421 1742
* 165 528
+ 8865 375
+ 8864 8866
+ 8867 1459
+ 1759 1822
+ 8864 8869
+ 8870 1352
= 8868 8871
+ 1759 375
* 165 538
+ 2421 8874
+ 8873 8875
+ 8876 8866
+ 8877 1465
+ 8617 1742
+ 8873 8879
+ 8880 8869
+ 8881 1461
= 8878 8882
imp 8883 48
imp 8872 8884
imp 8885 48
+ 1076 1166
* 41 924
* 924 41
+ 8888 8889
+ 8887 8890
+ 8891 20
* 921 927
+ 8893 957
+ 1167 657
+ 8894 8895
+ 8896 17
= 8892 8897
* 921 41
+ 949 8899
* 924 927
* 41 921
+ 8901 8902
+ 8900 8903
+ 8904 8890
+ 8905 1
+ 1175 8637
+ 8640 1174
+ 8907 8908
+ 8909 8895
+ 8910 5
= 8906 8911
imp 8912 48
imp 8898 8913
imp 8914 48
+ 1130 1213
+ 1226 688
+ 8916 8917
+ 8918 65
+ 1121 1205
+ 1235 696
+ 8920 8921
+ 8922 67
= 8919 8923
+ 1214 702
+ 1107 1234
+ 8925 8926
+ 8927 8917
+ 8928 70
+ 1206 711
+ 1115 1225
+ 8930 8931
+ 8932 8921
+ 8933 72
= 8929 8934
imp 8935 48
imp 8924 8936
imp 8937 48
imp 8938 48
imp 8915 8939
imp 8940 48
imp 8941 48
all 8942
imp 8943 48
imp 8944 48
all 8945
imp 8946 48
imp 8947 48
all 8948
imp 8949 48
imp 8950 48
all 8951
imp 8952 48
+ 958 954
+ 8430 8954
* 41 8955
+ 925 939
+ 8426 8957
* 67 8958
+ 8956 8959
+ 1391 945
+ 1082 948
+ 8961 8962
+ 8963 8954
* 72 8964
+ 937 1371
+ 1068 936
+ 8966 8967
+ 8968 8957
* 65 8969
+ 8965 8970
+ 8960 8971
+ 8972 3410
* 67 8955
* 41 8958
+ 8974 8975
* 65 8964
* 72 8969
+ 8977 8978
+ 8976 8979
+ 8980 3414
= 8973 8981
* 41 8964
* 67 8969
+ 8983 8984
* 65 8955
* 72 8958
+ 8986 8987
+ 8985 8988
+ 8989 8971
+ 8990 3420
* 67 8964
* 41 8969
+ 8992 8993
* 72 8955
* 65 8958
+ 8995 8996
+ 8994 8997
+ 8998 8979
+ 8999 3425
= 8991 9000
imp 9001 48
imp 8982 9002
imp 9003 48
+ 40 973
= 9005 8049
imp 9006 48
imp 8048 9007
imp 9008 48
imp 9009 48
all 9010
imp 9011 48
imp 9012 48
all 9013
imp 9014 48
imp 9015 48
all 9016
imp 9017 48
imp 9018 48
all 9019
imp 9020 48
imp 9021 48
+ 26 920
+ 35 972
= 9023 9024
+ 40 930
+ 44 923
= 9026 9027
imp 9028 48
imp 9025 9029
imp 9030 48
imp 9031 48
all 9032
imp 9033 48
imp 9034 48
all 9035
imp 9036 48
imp 9037 48
all 9038
imp 9039 48
imp 9040 48
all 9041
imp 9042 48
imp 9043 48
imp 9044 48
imp 9022 9045
imp 9046 48
imp 9047 48
imp 9004 9048
imp 9049 48
imp 9050 48
imp 8953 9051
imp 9052 48
imp 9053 48
imp 8886 9054
imp 9055 48
imp 9056 48
imp 8863 9057
imp 9058 48
imp 9059 48
imp 8846 9060
imp 9061 48
imp 9062 48
imp 8831 9063
imp 9064 48
imp 9065 48
all 9066
imp 9067 48
imp 9068 48
all 9069
imp 9070 48
imp 9071 48
all 9072
imp 9073 48
imp 9074 48
all 9075
imp 9076 48
imp 9077 48
all 9078
imp 9079 48
spec 8810 45 2493
+ 8817 375
+ 8568 9082
+ 9083 3137
* 304 70
+ 382 9085
+ 8564 9086
+ 9087 3143
= 9084 9088
+ 9086 8568
+ 9090 9082
+ 9091 3149
+ 9082 8564
+ 9093 9086
+ 9094 3153
= 9092 9095
imp 9096 48
imp 9089 9097
imp 9098 48
+ 8149 3160
+ 8151 3163
= 9100 9101
+ 8155 3168
+ 8158 3172
= 9103 9104
imp 9105 48
imp 9102 9106
imp 9107 48
+ 2435 2428
+ 9109 3179
+ 2441 2422
+ 9111 3182
= 9110 9112
+ 2428 2441
+ 9114 2428
+ 9115 3187
+ 2422 2435
+ 9117 2422
+ 9118 3191
= 9116 9119
imp 9120 48
imp 9113 9121
imp 9122 48
+ 1742 1759
* 165 554
+ 9125 1762
+ 9124 9126
+ 9127 1461
* 165 546
+ 1745 9129
+ 9124 9130
+ 9131 1459
= 9128 9132
+ 1745 1762
+ 1742 8865
+ 9134 9135
+ 9136 9126
+ 9137 1464
+ 8874 1759
+ 9134 9139
+ 9140 9130
+ 9141 1465
= 9138 9142
imp 9143 48
imp 9133 9144
imp 9145 48
* 67 934
* 65 942
+ 9147 9148
* 70 952
* 72 961
+ 9150 9151
+ 9149 9152
+ 9153 3208
* 65 934
* 67 942
+ 9155 9156
* 72 952
* 70 961
+ 9158 9159
+ 9157 9160
+ 9161 3212
= 9154 9162
* 67 952
* 65 961
+ 9164 9165
* 72 934
* 70 942
+ 9167 9168
+ 9166 9169
+ 9170 9152
+ 9171 3218
* 65 952
* 67 961
+ 9173 9174
* 70 934
* 72 942
+ 9176 9177
+ 9175 9178
+ 9179 9160
+ 9180 3223
= 9172 9181
imp 9182 48
imp 9163 9183
imp 9184 48
+ 26 923
+ 35 920
= 9186 9187
+ 40 927
+ 44 930
= 9189 9190
imp 9191 48
imp 9188 9192
imp 9193 48
imp 9194 48
all 9195
imp 9196 48
imp 9197 48
all 9198
imp 9199 48
imp 9200 48
all 9201
imp 9202 48
imp 9203 48
all 9204
imp 9205 48
imp 9206 48
imp 9207 48
imp 8246 9208
imp 9209 48
imp 9210 48
imp 9185 9211
imp 9212 48
imp 9213 48
imp 1258 9214
imp 9215 48
imp 9216 48
imp 9146 9217
imp 9218 48
imp 9219 48
imp 9123 9220
imp 9221 48
imp 9222 48
imp 9108 9223
imp 9224 48
imp 9225 48
imp 9099 9226
imp 9227 48
imp 9228 48
all 9229
imp 9230 48
imp 9231 48
all 9232
imp 9233 48
imp 9234 48
all 9235
imp 9236 48
imp 9237 48
all 9238
imp 9239 48
spec 9078 41 2493
+ 9085 18
+ 8818 9242
+ 9243 2965
+ 375 311
+ 8814 9245
+ 9246 2971
= 9244 9247
+ 9245 8818
+ 9249 9242
+ 9250 2977
+ 9242 8814
+ 9252 9245
+ 9253 2981
= 9251 9254
imp 9255 48
imp 9248 9256
imp 9257 48
+ 8328 2988
+ 8332 2991
= 9259 9260
+ 8336 2996
+ 8339 3000
= 9262 9263
imp 9264 48
imp 9261 9265
imp 9266 48
+ 2421 1758
+ 8847 9268
+ 9269 3007
+ 2427 1742
+ 8850 9271
+ 9272 3010
= 9270 9273
+ 9268 8850
+ 9275 9268
+ 9276 3015
+ 9271 8847
+ 9278 9271
+ 9279 3019
= 9277 9280
imp 9281 48
imp 9274 9282
imp 9283 48
+ 1759 1745
+ 9129 529
+ 9285 9286
+ 9287 1465
* 165 36
+ 1762 9289
+ 9285 9290
+ 9291 1461
= 9288 9292
+ 1762 529
+ 1759 9125
+ 9294 9295
+ 9296 9286
+ 9297 1384
+ 8865 1745
+ 9294 9299
+ 9300 9290
+ 9301 1464
= 9298 9302
imp 9303 48
imp 9293 9304
imp 9305 48
+ 1167 1177
* 538 931
+ 9308 5689
+ 9307 9309
+ 9310 20
+ 1196 1192
+ 1178 757
+ 9312 9313
+ 9314 17
= 9311 9315
+ 1184 5675
* 538 928
+ 1187 9318
+ 9317 9319
+ 9320 9309
+ 9321 1
+ 1170 5659
* 538 924
+ 9324 1169
+ 9323 9325
+ 9326 9313
+ 9327 5
= 9322 9328
imp 9329 48
imp 9316 9330
imp 9331 48
+ 1214 1231
+ 1217 816
+ 9333 9334
+ 9335 65
+ 1206 1222
+ 1209 825
+ 9337 9338
+ 9339 528
= 9336 9340
+ 1232 804
+ 1235 1208
+ 9342 9343
+ 9344 9334
+ 9345 70
+ 1223 796
+ 1226 1216
+ 9347 9348
+ 9349 9338
+ 9350 72
= 9346 9351
imp 9352 48
imp 9341 9353
imp 9354 48
imp 9355 48
imp 9332 9356
imp 9357 48
imp 9358 48
all 9359
imp 9360 48
imp 9361 48
all 9362
imp 9363 48
imp 9364 48
all 9365
imp 9366 48
imp 9367 48
all 9368
imp 9369 48
* 927 538
+ 1193 9371
+ 8957 9372
* 65 9373
+ 940 5649
+ 8954 9375
* 72 9376
+ 9374 9377
* 930 538
+ 946 9379
+ 949 1183
+ 9380 9381
+ 9382 9372
* 17 9383
* 923 538
+ 932 9385
+ 1175 929
+ 9386 9387
+ 9388 9375
* 70 9389
+ 9384 9390
+ 9378 9391
+ 7382 3034
+ 9393 2647
+ 9392 9394
* 72 9373
* 65 9376
+ 9396 9397
* 70 9383
* 17 9389
+ 9399 9400
+ 9398 9401
+ 7216 2858
+ 9403 2630
+ 9402 9404
= 9395 9405
* 65 9383
* 72 9389
+ 9407 9408
* 70 9373
* 17 9376
+ 9410 9411
+ 9409 9412
+ 9413 9391
+ 7573 2597
+ 3044 9415
+ 9416 2647
+ 9414 9417
* 72 9383
* 65 9389
+ 9419 9420
* 17 9373
* 70 9376
+ 9422 9423
+ 9421 9424
+ 9425 9401
+ 7375 2612
+ 3049 9427
+ 9428 2630
+ 9426 9429
= 9418 9430
imp 9431 48
imp 9406 9432
imp 9433 48
+ 26 930
+ 35 923
= 9435 9436
+ 40 921
+ 44 927
= 9438 9439
imp 9440 48
imp 9437 9441
imp 9442 48
imp 9443 48
all 9444
imp 9445 48
imp 9446 48
all 9447
imp 9448 48
imp 9449 48
all 9450
imp 9451 48
imp 9452 48
all 9453
imp 9454 48
imp 9455 48
imp 9456 48
imp 8520 9457
imp 9458 48
imp 9459 48
imp 9434 9460
imp 9461 48
imp 9462 48
imp 9370 9463
imp 9464 48
imp 9465 48
imp 9306 9466
imp 9467 48
imp 9468 48
imp 9284 9469
imp 9470 48
imp 9471 48
imp 9267 9472
imp 9473 48
imp 9474 48
imp 9258 9475
imp 9476 48
imp 9477 48
all 9478
imp 9479 48
imp 9480 48
all 9481
imp 9482 48
imp 9483 48
all 9484
imp 9485 48
spec 9238 67 2493
+ 9086 312
+ 9488 2787
+ 9082 306
+ 9490 2793
= 9489 9491
+ 306 9086
+ 9493 312
+ 9494 2800
+ 312 9082
+ 9496 306
+ 9497 2805
= 9495 9498
imp 9499 48
imp 9492 9500
imp 9501 48
+ 8597 2812
+ 8599 2815
= 9503 9504
+ 8603 2820
+ 8606 2824
= 9506 9507
imp 9508 48
imp 9505 9509
imp 9510 48
+ 2428 1744
+ 9512 2831
+ 2422 1760
+ 9514 2834
= 9513 9515
+ 1744 2422
+ 9517 1744
+ 9518 2839
+ 1760 2428
+ 9520 1760
+ 9521 2843
= 9519 9522
imp 9523 48
imp 9516 9524
imp 9525 48
+ 9289 540
+ 9134 9527
+ 9528 1464
* 165 27
+ 529 9530
+ 9134 9531
+ 9532 1465
= 9529 9533
+ 549 9130
+ 9535 9527
+ 9536 1375
+ 549 9126
+ 9538 9531
+ 9539 1384
= 9537 9540
imp 9541 48
imp 9534 9542
imp 9543 48
+ 1179 767
+ 9545 20
+ 1171 759
+ 9547 17
= 9546 9548
* 528 931
+ 9318 9550
+ 5677 9551
+ 9552 767
+ 9553 1
* 528 928
+ 9555 9308
+ 5691 9556
+ 9557 759
+ 9558 5
= 9554 9559
imp 9560 48
imp 9549 9561
imp 9562 48
+ 1224 827
+ 9564 546
+ 1233 818
+ 9566 554
= 9565 9567
+ 798 1218
+ 9569 827
+ 9570 70
+ 806 1210
+ 9572 818
+ 9573 72
= 9571 9574
imp 9575 48
imp 9568 9576
imp 9577 48
imp 9578 48
imp 9563 9579
imp 9580 48
imp 9581 48
all 9582
imp 9583 48
imp 9584 48
all 9585
imp 9586 48
imp 9587 48
all 9588
imp 9589 48
imp 9590 48
all 9591
imp 9592 48
+ 941 5661
* 72 9594
+ 933 5651
* 70 9596
+ 9595 9597
* 927 528
+ 9379 9599
+ 9600 1185
+ 9601 5661
* 20 9602
* 930 528
+ 9371 9604
+ 9605 1194
+ 9606 5651
* 17 9607
+ 9603 9608
+ 9598 9609
+ 7363 2860
+ 9610 9611
* 70 9594
* 72 9596
+ 9613 9614
* 17 9602
* 20 9607
+ 9616 9617
+ 9615 9618
+ 7369 2865
+ 9619 9620
= 9612 9621
* 72 9602
* 70 9607
+ 9623 9624
* 17 9594
* 20 9596
+ 9626 9627
+ 9625 9628
+ 9629 9609
+ 2870 7771
+ 9631 2860
+ 9630 9632
* 70 9602
* 72 9607
+ 9634 9635
* 20 9594
* 17 9596
+ 9637 9638
+ 9636 9639
+ 9640 9618
+ 2876 7778
+ 9642 2865
+ 9641 9643
= 9633 9644
imp 9645 48
imp 9622 9646
imp 9647 48
+ 26 927
+ 35 930
= 9649 9650
+ 40 924
+ 44 921
= 9652 9653
imp 9654 48
imp 9651 9655
imp 9656 48
imp 9657 48
all 9658
imp 9659 48
imp 9660 48
all 9661
imp 9662 48
imp 9663 48
all 9664
imp 9665 48
imp 9666 48
all 9667
imp 9668 48
imp 9669 48
imp 9670 48
imp 8773 9671
imp 9672 48
imp 9673 48
imp 9648 9674
imp 9675 48
imp 9676 48
imp 9593 9677
imp 9678 48
imp 9679 48
imp 9544 9680
imp 9681 48
imp 9682 48
imp 9526 9683
imp 9684 48
imp 9685 48
imp 9511 9686
imp 9687 48
imp 9688 48
imp 9502 9689
imp 9690 48
imp 9691 48
all 9692
imp 9693 48
imp 9694 48
all 9695
imp 9696 48
spec 9484 65 2493
+ 305 23
+ 9245 9699
+ 9700 2506
+ 30 307
+ 9242 9702
+ 9703 2518
= 9701 9704
+ 9702 9245
+ 9706 9699
+ 9707 2528
+ 9699 9242
+ 9709 9702
+ 9710 2536
= 9708 9711
imp 9712 48
imp 9705 9713
imp 9714 48
+ 8848 2543
+ 8851 2546
= 9716 9717
+ 8855 2551
+ 8858 2555
= 9719 9720
imp 9721 48
imp 9718 9722
imp 9723 48
+ 1759 1761
+ 9268 9725
+ 9726 2562
+ 1743 1745
+ 9271 9728
+ 9729 2565
= 9727 9730
+ 9725 9271
+ 9732 9725
+ 9733 2570
+ 9728 9268
+ 9735 9728
+ 9736 2574
= 9734 9737
imp 9738 48
imp 9731 9739
imp 9740 48
+ 9530 532
+ 9294 9742
+ 9743 1384
* 165 45
+ 540 9745
+ 9294 9746
+ 9747 1464
= 9744 9748
+ 540 532
+ 9750 9290
+ 9751 9742
+ 9752 1405
+ 9750 9286
+ 9754 9746
+ 9755 1375
= 9753 9756
imp 9757 48
imp 9749 9758
imp 9759 48
+ 787 783
+ 9313 9761
+ 9762 20
+ 758 768
+ 9309 9764
+ 9765 17
= 9763 9766
+ 5676 774
+ 9550 777
+ 9768 9769
+ 9770 9761
+ 9771 1
+ 766 5652
* 554 931
+ 9774 765
+ 9773 9775
+ 9776 9764
+ 9777 5
= 9772 9778
imp 9779 48
imp 9767 9780
imp 9781 48
+ 817 807
+ 9342 9783
+ 9784 36
+ 826 799
+ 9347 9786
+ 9787 546
= 9785 9788
+ 805 822
+ 9790 9338
+ 9791 9783
+ 9792 70
+ 797 813
+ 9794 9334
+ 9795 9786
+ 9796 27
= 9793 9797
imp 9798 48
imp 9789 9799
imp 9800 48
imp 9801 48
imp 9782 9802
imp 9803 48
imp 9804 48
all 9805
imp 9806 48
imp 9807 48
all 9808
imp 9809 48
imp 9810 48
all 9811
imp 9812 48
imp 9813 48
all 9814
imp 9815 48
+ 5690 5686
+ 9375 9817
* 70 9818
+ 5650 5662
+ 9372 9820
* 17 9821
+ 9819 9822
+ 9599 5672
+ 9824 9317
+ 9825 9817
* 5 9826
* 927 554
+ 5660 9828
+ 9829 9323
+ 9830 9820
* 20 9831
+ 9827 9832
+ 9823 9833
* 1395 67
+ 7566 9835
* 969 65
+ 9837 2600
+ 9836 9838
+ 9834 9839
* 17 9818
* 70 9821
+ 9841 9842
* 20 9826
* 5 9831
+ 9844 9845
+ 9843 9846
* 967 67
+ 7368 9848
* 973 65
+ 9850 2615
+ 9849 9851
+ 9847 9852
= 9840 9853
* 70 9826
* 17 9831
+ 9855 9856
* 20 9818
* 5 9821
+ 9858 9859
+ 9857 9860
+ 9861 9833
* 967 65
+ 9863 2629
* 969 67
+ 7974 9865
+ 9864 9866
+ 9867 9838
+ 9862 9868
* 17 9826
* 70 9831
+ 9870 9871
* 5 9818
* 20 9821
+ 9873 9874
+ 9872 9875
+ 9876 9846
* 1395 65
+ 9878 2646
* 973 67
+ 7777 9880
+ 9879 9881
+ 9882 9851
+ 9877 9883
= 9869 9884
imp 9885 48
imp 9854 9886
imp 9887 48
+ 26 921
+ 35 927
= 9889 9890
+ 40 928
+ 44 924
= 9892 9893
imp 9894 48
imp 9891 9895
imp 9896 48
imp 9897 48
all 9898
imp 9899 48
imp 9900 48
all 9901
imp 9902 48
imp 9903 48
all 9904
imp 9905 48
imp 9906 48
all 9907
imp 9908 48
imp 9909 48
imp 9910 48
imp 9044 9911
imp 9912 48
imp 9913 48
imp 9888 9914
imp 9915 48
imp 9916 48
imp 9816 9917
imp 9918 48
imp 9919 48
imp 9760 9920
imp 9921 48
imp 9922 48
imp 9741 9923
imp 9924 48
imp 9925 48
imp 9724 9926
imp 9927 48
imp 9928 48
imp 9715 9929
imp 9930 48
imp 9931 48
all 9932
imp 9933 48
spec 9695 72 2493
+ 2785 5668
+ 1332 9936
+ 9109 9937
+ 2785 5682
+ 1341 9939
+ 9111 9940
= 9938 9941
+ 5646 2796
+ 9943 5668
+ 1352 9944
+ 9115 9945
+ 5646 2802
+ 9947 5682
+ 1362 9948
+ 9118 9949
= 9946 9950
imp 9951 48
imp 9942 9952
imp 9953 48
+ 2802 5682
+ 1332 9955
+ 1748 9956
+ 2796 5668
+ 1341 9958
+ 1764 9959
= 9957 9960
+ 5668 2802
+ 9962 5682
+ 1352 9963
+ 1773 9964
+ 5682 2796
+ 9966 5668
+ 1362 9967
+ 1782 9968
= 9965 9969
imp 9970 48
imp 9961 9971
imp 9972 48
+ 9745 533
+ 549 9974
+ 9975 1375
* 165 41
+ 532 9977
+ 549 9978
+ 9979 1384
= 9976 9980
+ 534 9531
+ 9982 9974
+ 9983 1395
+ 534 9527
+ 9985 9978
+ 9986 1405
= 9984 9987
imp 9988 48
imp 9981 9989
imp 9990 48
* 17 5655
* 20 5665
+ 9992 9993
* 1 5679
* 5 5693
+ 9995 9996
+ 9994 9997
+ 9865 9863
* 973 72
* 972 70
+ 10000 10001
+ 9999 10002
+ 9998 10003
* 20 5655
* 17 5665
+ 10005 10006
* 5 5679
* 1 5693
+ 10008 10009
+ 10007 10010
+ 9848 9837
* 972 72
* 973 70
+ 10013 10014
+ 10012 10015
+ 10011 10016
= 10004 10017
* 17 5679
* 20 5693
+ 10019 10020
* 5 5655
* 1 5665
+ 10022 10023
+ 10021 10024
+ 10025 9997
* 969 72
* 967 70
+ 10027 10028
* 972 67
+ 10030 9850
+ 10029 10031
+ 10032 10002
+ 10026 10033
* 20 5679
* 17 5693
+ 10035 10036
* 1 5655
* 5 5665
+ 10038 10039
+ 10037 10040
+ 10041 10010
* 967 72
* 969 70
+ 10043 10044
* 972 65
+ 9880 10046
+ 10045 10047
+ 10048 10015
+ 10042 10049
= 10034 10050
imp 10051 48
imp 10018 10052
imp 10053 48
imp 2679 48
imp 9207 10055
imp 10056 48
imp 10057 48
imp 10054 10058
imp 10059 48
imp 10060 48
imp 849 10061
imp 10062 48
imp 10063 48
imp 9991 10064
imp 10065 48
imp 10066 48
imp 9973 10067
imp 10068 48
imp 10069 48
imp 9954 10070
imp 10071 48
imp 10072 48
imp 5771 10073
imp 10074 48
spec 9932 70 2493
mp 5771 2493 2493
mp 9954 2493 2493
mp 9973 2493 2493
mp 9991 2493 2493
mp 849 2493 2493
* 304 10016
* 0 10003
+ 10082 10083
* 0 10049
* 304 10033
+ 10085 10086
+ 10084 10087
+ 5704 10088
* 0 10016
* 304 10003
+ 10090 10091
* 304 10049
* 0 10033
+ 10093 10094
+ 10092 10095
+ 5696 10096
= 10089 10097
+ 10095 10084
+ 10099 10087
+ 5723 10100
+ 10087 10092
+ 10102 10095
+ 5714 10103
= 10101 10104
imp 10105 48
imp 10098 10106
imp 10107 48
* 2518 9818
* 2506 9821
+ 10109 10110
* 2528 9826
* 2536 9831
+ 10112 10113
+ 10111 10114
* 304 9852
* 0 9839
+ 10116 10117
* 0 9883
* 304 9868
+ 10119 10120
+ 10118 10121
+ 10115 10122
* 2506 9818
* 2518 9821
+ 10124 10125
* 2536 9826
* 2528 9831
+ 10127 10128
+ 10126 10129
* 0 9852
* 304 9839
+ 10131 10132
* 304 9883
* 0 9868
+ 10134 10135
+ 10133 10136
+ 10130 10137
= 10123 10138
* 2518 9826
* 2506 9831
+ 10140 10141
* 2536 9818
* 2528 9821
+ 10143 10144
+ 10142 10145
+ 10146 10114
+ 10136 10118
+ 10148 10121
+ 10147 10149
* 2506 9826
* 2518 9831
+ 10151 10152
* 2528 9818
* 2536 9821
+ 10154 10155
+ 10153 10156
+ 10157 10129
+ 10121 10133
+ 10159 10136
+ 10158 10160
= 10150 10161
imp 10162 48
imp 10139 10163
imp 10164 48
imp 10165 9888
imp 9715 10166
* 2793 9594
* 2787 9596
+ 10168 10169
* 2800 9602
* 2805 9607
+ 10171 10172
+ 10170 10173
* 304 9620
* 0 9611
+ 10175 10176
* 0 9643
* 304 9632
+ 10178 10179
+ 10177 10180
+ 10174 10181
* 2787 9594
* 2793 9596
+ 10183 10184
* 2805 9602
* 2800 9607
+ 10186 10187
+ 10185 10188
* 0 9620
* 304 9611
+ 10190 10191
* 304 9643
* 0 9632
+ 10193 10194
+ 10192 10195
+ 10189 10196
= 10182 10197
* 2793 9602
* 2787 9607
+ 10199 10200
* 2805 9594
* 2800 9596
+ 10202 10203
+ 10201 10204
+ 10205 10173
+ 10195 10177
+ 10207 10180
+ 10206 10208
* 2787 9602
* 2793 9607
+ 10210 10211
* 2800 9594
* 2805 9596
+ 10213 10214
+ 10212 10215
+ 10216 10188
+ 10180 10192
+ 10218 10195
+ 10217 10219
= 10209 10220
imp 10221 48
imp 10198 10222
imp 10223 48
imp 10224 9648
imp 9502 10225
all 10226
* 2971 9373
* 2965 9376
+ 10228 10229
* 2977 9383
* 2981 9389
+ 10231 10232
+ 10230 10233
* 304 9404
* 0 9394
+ 10235 10236
* 0 9429
* 304 9417
+ 10238 10239
+ 10237 10240
+ 10234 10241
* 2965 9373
* 2971 9376
+ 10243 10244
* 2981 9383
* 2977 9389
+ 10246 10247
+ 10245 10248
* 0 9404
* 304 9394
+ 10250 10251
* 304 9429
* 0 9417
+ 10253 10254
+ 10252 10255
+ 10249 10256
= 10242 10257
* 2971 9383
* 2965 9389
+ 10259 10260
* 2981 9373
* 2977 9376
+ 10262 10263
+ 10261 10264
+ 10265 10233
+ 10255 10237
+ 10267 10240
+ 10266 10268
* 2965 9383
* 2971 9389
+ 10270 10271
* 2977 9373
* 2981 9376
+ 10273 10274
+ 10272 10275
+ 10276 10248
+ 10240 10252
+ 10278 10255
+ 10277 10279
= 10269 10280
imp 10281 48
imp 10258 10282
imp 10283 48
imp 10284 9434
imp 9258 10285
all 10286
all 10287
* 3143 934
* 3137 942
+ 10289 10290
* 3149 952
* 3153 961
+ 10292 10293
+ 10291 10294
* 304 3212
* 0 3208
+ 10296 10297
* 0 3223
* 304 3218
+ 10299 10300
+ 10298 10301
+ 10295 10302
* 3137 934
* 3143 942
+ 10304 10305
* 3153 952
* 3149 961
+ 10307 10308
+ 10306 10309
* 0 3212
* 304 3208
+ 10311 10312
* 304 3223
* 0 3218
+ 10314 10315
+ 10313 10316
+ 10310 10317
= 10303 10318
* 3143 952
* 3137 961
+ 10320 10321
* 3153 934
* 3149 942
+ 10323 10324
+ 10322 10325
+ 10326 10294
+ 10316 10298
+ 10328 10301
+ 10327 10329
* 3137 952
* 3143 961
+ 10331 10332
* 3149 934
* 3153 942
+ 10334 10335
+ 10333 10336
+ 10337 10309
+ 10301 10313
+ 10339 10316
+ 10338 10340
= 10330 10341
imp 10342 48
imp 10319 10343
imp 10344 48
imp 10345 9185
imp 9099 10346
all 10347
all 10348
all 10349
* 923 70
+ 958 10351
+ 8430 10352
* 3345 10353
* 930 70
+ 925 10355
+ 8426 10356
* 3339 10357
+ 10354 10358
* 920 70
+ 1391 10360
+ 10361 8962
+ 10362 10352
* 3351 10363
+ 937 10001
+ 10365 8967
+ 10366 10356
* 3355 10367
+ 10364 10368
+ 10359 10369
* 304 3414
* 0 3410
+ 10371 10372
* 0 3425
* 304 3420
+ 10374 10375
+ 10373 10376
+ 10370 10377
* 3339 10353
* 3345 10357
+ 10379 10380
* 3355 10363
* 3351 10367
+ 10382 10383
+ 10381 10384
* 0 3414
* 304 3410
+ 10386 10387
* 304 3425
* 0 3420
+ 10389 10390
+ 10388 10391
+ 10385 10392
= 10378 10393
* 3345 10363
* 3339 10367
+ 10395 10396
* 3355 10353
* 3351 10357
+ 10398 10399
+ 10397 10400
+ 10401 10369
+ 10391 10373
+ 10403 10376
+ 10402 10404
* 3339 10363
* 3345 10367
+ 10406 10407
* 3351 10353
* 3355 10357
+ 10409 10410
+ 10408 10411
+ 10412 10384
+ 10376 10388
+ 10414 10391
+ 10413 10415
= 10405 10416
imp 10417 48
imp 10394 10418
imp 10419 48
* 41 10353
* 67 10357
+ 10421 10422
* 72 10363
* 65 10367
+ 10424 10425
+ 10423 10426
+ 10427 3410
* 67 10353
* 41 10357
+ 10429 10430
* 65 10363
* 72 10367
+ 10432 10433
+ 10431 10434
+ 10435 3414
= 10428 10436
* 41 10363
* 67 10367
+ 10438 10439
* 65 10353
* 72 10357
+ 10441 10442
+ 10440 10443
+ 10444 10426
+ 10445 3420
* 67 10363
* 41 10367
+ 10447 10448
* 72 10353
* 65 10357
+ 10450 10451
+ 10449 10452
+ 10453 10434
+ 10454 3425
= 10446 10455
imp 10456 48
imp 10437 10457
imp 10458 48
imp 10420 10459
imp 8831 10460
all 10461
all 10462
all 10463
all 10464
* 923 72
+ 10466 10360
+ 1339 10467
* 3517 10468
* 920 72
+ 10470 10351
+ 1330 10471
* 3511 10472
+ 10469 10473
+ 10002 1083
+ 10475 10467
* 3523 10476
+ 10015 1092
+ 10478 10471
* 3527 10479
+ 10477 10480
+ 10474 10481
* 304 3586
* 0 3582
+ 10483 10484
* 0 3597
* 304 3592
+ 10486 10487
+ 10485 10488
+ 10482 10489
* 3511 10468
* 3517 10472
+ 10491 10492
* 3527 10476
* 3523 10479
+ 10494 10495
+ 10493 10496
* 0 3586
* 304 3582
+ 10498 10499
* 304 3597
* 0 3592
+ 10501 10502
+ 10500 10503
+ 10497 10504
= 10490 10505
* 3517 10476
* 3511 10479
+ 10507 10508
* 3527 10468
* 3523 10472
+ 10510 10511
+ 10509 10512
+ 10513 10481
+ 10503 10485
+ 10515 10488
+ 10514 10516
* 3511 10476
* 3517 10479
+ 10518 10519
* 3523 10468
* 3527 10472
+ 10521 10522
+ 10520 10523
+ 10524 10496
+ 10488 10500
+ 10526 10503
+ 10525 10527
= 10517 10528
imp 10529 48
imp 10506 10530
imp 10531 48
* 45 10468
* 41 10472
+ 10533 10534
* 65 10476
* 67 10479
+ 10536 10537
+ 10535 10538
+ 10539 3582
* 41 10468
* 45 10472
+ 10541 10542
* 67 10476
* 65 10479
+ 10544 10545
+ 10543 10546
+ 10547 3586
= 10540 10548
* 45 10476
* 41 10479
+ 10550 10551
* 67 10468
* 65 10472
+ 10553 10554
+ 10552 10555
+ 10556 10538
+ 10557 3592
* 41 10476
* 45 10479
+ 10559 10560
* 65 10468
* 67 10472
+ 10562 10563
+ 10561 10564
+ 10565 10546
+ 10566 3597
= 10558 10567
imp 10568 48
imp 10549 10569
imp 10570 48
imp 10532 10571
imp 8581 10572
all 10573
all 10574
all 10575
all 10576
all 10577
+ 1326 9850
+ 10470 10001
+ 10579 10580
* 3689 10581
+ 1358 9837
+ 10013 10360
+ 10583 10584
* 3683 10585
+ 10582 10586
+ 10027 10014
* 920 65
+ 1348 10589
+ 10588 10590
+ 10591 10580
* 3695 10592
+ 10000 10044
+ 1073 10046
+ 10594 10595
+ 10596 10584
* 3699 10597
+ 10593 10598
+ 10587 10599
* 304 3758
* 0 3754
+ 10601 10602
* 0 3769
* 304 3764
+ 10604 10605
+ 10603 10606
+ 10600 10607
* 3683 10581
* 3689 10585
+ 10609 10610
* 3699 10592
* 3695 10597
+ 10612 10613
+ 10611 10614
* 0 3758
* 304 3754
+ 10616 10617
* 304 3769
* 0 3764
+ 10619 10620
+ 10618 10621
+ 10615 10622
= 10608 10623
* 3689 10592
* 3683 10597
+ 10625 10626
* 3699 10581
* 3695 10585
+ 10628 10629
+ 10627 10630
+ 10631 10599
+ 10621 10603
+ 10633 10606
+ 10632 10634
* 3683 10592
* 3689 10597
+ 10636 10637
* 3695 10581
* 3699 10585
+ 10639 10640
+ 10638 10641
+ 10642 10614
+ 10606 10618
+ 10644 10621
+ 10643 10645
= 10635 10646
imp 10647 48
imp 10624 10648
imp 10649 48
* 27 10581
* 45 10585
+ 10651 10652
* 67 10592
* 41 10597
+ 10654 10655
+ 10653 10656
+ 10657 3754
* 45 10581
* 27 10585
+ 10659 10660
* 41 10592
* 67 10597
+ 10662 10663
+ 10661 10664
+ 10665 3758
= 10658 10666
* 27 10592
* 45 10597
+ 10668 10669
* 41 10581
* 67 10585
+ 10671 10672
+ 10670 10673
+ 10674 10656
+ 10675 3764
* 45 10592
* 27 10597
+ 10677 10678
* 67 10581
* 41 10585
+ 10680 10681
+ 10679 10682
+ 10683 10664
+ 10684 3769
= 10676 10685
imp 10686 48
imp 10667 10687
imp 10688 48
imp 10650 10689
imp 8310 10690
all 10691
all 10692
all 10693
all 10694
all 10695
all 10696
* 3861 10016
* 3855 10003
+ 10698 10699
* 3867 10049
* 3871 10033
+ 10701 10702
+ 10700 10703
* 304 3930
* 0 3926
+ 10705 10706
* 0 3941
* 304 3936
+ 10708 10709
+ 10707 10710
+ 10704 10711
* 3855 10016
* 3861 10003
+ 10713 10714
* 3871 10049
* 3867 10033
+ 10716 10717
+ 10715 10718
* 0 3930
* 304 3926
+ 10720 10721
* 304 3941
* 0 3936
+ 10723 10724
+ 10722 10725
+ 10719 10726
= 10712 10727
* 3861 10049
* 3855 10033
+ 10729 10730
* 3871 10016
* 3867 10003
+ 10732 10733
+ 10731 10734
+ 10735 10703
+ 10725 10707
+ 10737 10710
+ 10736 10738
* 3855 10049
* 3861 10033
+ 10740 10741
* 3867 10016
* 3871 10003
+ 10743 10744
+ 10742 10745
+ 10746 10718
+ 10710 10722
+ 10748 10725
+ 10747 10749
= 10739 10750
imp 10751 48
imp 10728 10752
imp 10753 48
* 36 10016
* 27 10003
+ 10755 10756
* 41 10049
* 45 10033
+ 10758 10759
+ 10757 10760
+ 10761 3926
* 27 10016
* 36 10003
+ 10763 10764
* 45 10049
* 41 10033
+ 10766 10767
+ 10765 10768
+ 10769 3930
= 10762 10770
* 36 10049
* 27 10033
+ 10772 10773
* 45 10016
* 41 10003
+ 10775 10776
+ 10774 10777
+ 10778 10760
+ 10779 3936
* 27 10049
* 36 10033
+ 10781 10782
* 41 10016
* 45 10003
+ 10784 10785
+ 10783 10786
+ 10787 10768
+ 10788 3941
= 10780 10789
imp 10790 48
imp 10771 10791
imp 10792 48
imp 10754 10793
imp 8133 10794
all 10795
all 10796
all 10797
all 10798
all 10799
all 10800
all 10801
+ 9835 9863
+ 102 10044
+ 10803 10804
* 4053 10805
+ 9848 9878
+ 10027 95
+ 10807 10808
* 4047 10809
+ 10806 10810
* 1395 72
+ 10812 10028
+ 9865 121
+ 10813 10814
+ 10815 10804
* 4059 10816
* 1395 70
+ 10043 10818
+ 111 9837
+ 10819 10820
+ 10821 10808
* 4063 10822
+ 10817 10823
+ 10811 10824
* 304 4122
* 0 4118
+ 10826 10827
* 0 4133
* 304 4128
+ 10829 10830
+ 10828 10831
+ 10825 10832
* 4047 10805
* 4053 10809
+ 10834 10835
* 4063 10816
* 4059 10822
+ 10837 10838
+ 10836 10839
* 0 4122
* 304 4118
+ 10841 10842
* 304 4133
* 0 4128
+ 10844 10845
+ 10843 10846
+ 10840 10847
= 10833 10848
* 4053 10816
* 4047 10822
+ 10850 10851
* 4063 10805
* 4059 10809
+ 10853 10854
+ 10852 10855
+ 10856 10824
+ 10846 10828
+ 10858 10831
+ 10857 10859
* 4047 10816
* 4053 10822
+ 10861 10862
* 4059 10805
* 4063 10809
+ 10864 10865
+ 10863 10866
+ 10867 10839
+ 10831 10843
+ 10869 10846
+ 10868 10870
= 10860 10871
imp 10872 48
imp 10849 10873
imp 10874 48
* 546 10805
* 36 10809
+ 10876 10877
* 45 10816
* 27 10822
+ 10879 10880
+ 10878 10881
+ 10882 4118
* 36 10805
* 546 10809
+ 10884 10885
* 27 10816
* 45 10822
+ 10887 10888
+ 10886 10889
+ 10890 4122
= 10883 10891
* 546 10816
* 36 10822
+ 10893 10894
* 27 10805
* 45 10809
+ 10896 10897
+ 10895 10898
+ 10899 10881
+ 10900 4128
* 36 10816
* 546 10822
+ 10902 10903
* 45 10805
* 27 10809
+ 10905 10906
+ 10904 10907
+ 10908 10889
+ 10909 4133
= 10901 10910
imp 10911 48
imp 10892 10912
imp 10913 48
imp 10875 10914
imp 7931 10915
all 10916
all 10917
all 10918
all 10919
all 10920
all 10921
all 10922
all 10923
* 1405 67
+ 10925 9878
+ 10926 104
* 4225 10927
* 1405 65
+ 9835 10929
+ 10930 96
* 4219 10931
+ 10928 10932
* 1405 72
+ 10934 10818
+ 10935 122
+ 10936 104
* 4231 10937
* 1405 70
+ 10812 10939
+ 10940 113
+ 10941 96
* 4235 10942
+ 10938 10943
+ 10933 10944
* 304 4294
* 0 4290
+ 10946 10947
* 0 4305
* 304 4300
+ 10949 10950
+ 10948 10951
+ 10945 10952
* 4219 10927
* 4225 10931
+ 10954 10955
* 4235 10937
* 4231 10942
+ 10957 10958
+ 10956 10959
* 0 4294
* 304 4290
+ 10961 10962
* 304 4305
* 0 4300
+ 10964 10965
+ 10963 10966
+ 10960 10967
= 10953 10968
* 4225 10937
* 4219 10942
+ 10970 10971
* 4235 10927
* 4231 10931
+ 10973 10974
+ 10972 10975
+ 10976 10944
+ 10966 10948
+ 10978 10951
+ 10977 10979
* 4219 10937
* 4225 10942
+ 10981 10982
* 4231 10927
* 4235 10931
+ 10984 10985
+ 10983 10986
+ 10987 10959
+ 10951 10963
+ 10989 10966
+ 10988 10990
= 10980 10991
imp 10992 48
imp 10969 10993
imp 10994 48
* 554 10927
* 546 10931
+ 10996 10997
* 27 10937
* 36 10942
+ 10999 11000
+ 10998 11001
+ 11002 4290
* 546 10927
* 554 10931
+ 11004 11005
* 36 10937
* 27 10942
+ 11007 11008
+ 11006 11009
+ 11010 4294
= 11003 11011
* 554 10937
* 546 10942
+ 11013 11014
* 36 10927
* 27 10931
+ 11016 11017
+ 11015 11018
+ 11019 11001
+ 11020 4300
* 546 10937
* 554 10942
+ 11022 11023
* 27 10927
* 36 10931
+ 11025 11026
+ 11024 11027
+ 11028 11009
+ 11029 4305
= 11021 11030
imp 11031 48
imp 11012 11032
imp 11033 48
imp 10995 11034
imp 7728 11035
all 11036
all 11037
all 11038
all 11039
all 11040
all 11041
all 11042
all 11043
all 11044
* 1375 67
+ 11046 100
+ 11047 104
* 4397 11048
* 1375 65
+ 91 11050
+ 11051 96
* 4391 11052
+ 11049 11053
* 1375 72
+ 11055 118
+ 11056 122
+ 11057 104
* 4403 11058
* 1375 70
+ 108 11060
+ 11061 113
+ 11062 96
* 4407 11063
+ 11059 11064
+ 11054 11065
* 304 4466
* 0 4462
+ 11067 11068
* 0 4477
* 304 4472
+ 11070 11071
+ 11069 11072
+ 11066 11073
* 4391 11048
* 4397 11052
+ 11075 11076
* 4407 11058
* 4403 11063
+ 11078 11079
+ 11077 11080
* 0 4466
* 304 4462
+ 11082 11083
* 304 4477
* 0 4472
+ 11085 11086
+ 11084 11087
+ 11081 11088
= 11074 11089
* 4397 11058
* 4391 11063
+ 11091 11092
* 4407 11048
* 4403 11052
+ 11094 11095
+ 11093 11096
+ 11097 11065
+ 11087 11069
+ 11099 11072
+ 11098 11100
* 4391 11058
* 4397 11063
+ 11102 11103
* 4403 11048
* 4407 11052
+ 11105 11106
+ 11104 11107
+ 11108 11080
+ 11072 11084
+ 11110 11087
+ 11109 11111
= 11101 11112
imp 11113 48
imp 11090 11114
imp 11115 48
* 528 11048
* 554 11052
+ 11117 11118
* 36 11058
* 546 11063
+ 11120 11121
+ 11119 11122
+ 11123 4462
* 554 11048
* 528 11052
+ 11125 11126
* 546 11058
* 36 11063
+ 11128 11129
+ 11127 11130
+ 11131 4466
= 11124 11132
* 528 11058
* 554 11063
+ 11134 11135
* 546 11048
* 36 11052
+ 11137 11138
+ 11136 11139
+ 11140 11122
+ 11141 4472
* 554 11058
* 528 11063
+ 11143 11144
* 36 11048
* 546 11052
+ 11146 11147
+ 11145 11148
+ 11149 11130
+ 11150 4477
= 11142 11151
imp 11152 48
imp 11133 11153
imp 11154 48
imp 11116 11155
imp 7517 11156
all 11157
all 11158
all 11159
all 11160
all 11161
all 11162
all 11163
all 11164
all 11165
all 11166
* 4569 105
* 4563 97
+ 11168 11169
* 4575 124
* 4579 115
+ 11171 11172
+ 11170 11173
* 304 4638
* 0 4634
+ 11175 11176
* 0 4649
* 304 4644
+ 11178 11179
+ 11177 11180
+ 11174 11181
* 4563 105
* 4569 97
+ 11183 11184
* 4579 124
* 4575 115
+ 11186 11187
+ 11185 11188
* 0 4638
* 304 4634
+ 11190 11191
* 304 4649
* 0 4644
+ 11193 11194
+ 11192 11195
+ 11189 11196
= 11182 11197
* 4569 124
* 4563 115
+ 11199 11200
* 4579 105
* 4575 97
+ 11202 11203
+ 11201 11204
+ 11205 11173
+ 11195 11177
+ 11207 11180
+ 11206 11208
* 4563 124
* 4569 115
+ 11210 11211
* 4575 105
* 4579 97
+ 11213 11214
+ 11212 11215
+ 11216 11188
+ 11180 11192
+ 11218 11195
+ 11217 11219
= 11209 11220
imp 11221 48
imp 11198 11222
imp 11223 48
+ 2312 4634
+ 2320 4638
= 11225 11226
+ 2330 4644
+ 2339 4649
= 11228 11229
imp 11230 48
imp 11227 11231
imp 11232 48
imp 11224 11233
imp 7344 11234
all 11235
all 11236
all 11237
all 11238
all 11239
all 11240
all 11241
all 11242
all 11243
all 11244
all 11245
+ 2172 1762
+ 6823 11247
+ 11248 4960
+ 1759 2188
+ 6819 11250
+ 11251 4966
= 11249 11252
+ 11250 6823
+ 11254 11247
+ 11255 4972
+ 11247 6819
+ 11257 11250
+ 11258 4976
= 11256 11259
imp 11260 48
imp 11253 11261
imp 11262 48
* 4966 105
* 4960 97
+ 11264 11265
* 4972 124
* 4976 115
+ 11267 11268
+ 11266 11269
* 304 5035
* 0 5031
+ 11271 11272
* 0 5046
* 304 5041
+ 11274 11275
+ 11273 11276
+ 11270 11277
* 4960 105
* 4966 97
+ 11279 11280
* 4976 124
* 4972 115
+ 11282 11283
+ 11281 11284
* 0 5035
* 304 5031
+ 11286 11287
* 304 5046
* 0 5041
+ 11289 11290
+ 11288 11291
+ 11285 11292
= 11278 11293
* 4966 124
* 4960 115
+ 11295 11296
* 4976 105
* 4972 97
+ 11298 11299
+ 11297 11300
+ 11301 11269
+ 11291 11273
+ 11303 11276
+ 11302 11304
* 4960 124
* 4966 115
+ 11306 11307
* 4972 105
* 4976 97
+ 11309 11310
+ 11308 11311
+ 11312 11284
+ 11276 11288
+ 11314 11291
+ 11313 11315
= 11305 11316
imp 11317 48
imp 11294 11318
imp 11319 48
* 931 105
+ 11321 2315
+ 2309 2324
+ 11322 11323
+ 11324 5031
* 931 97
+ 2306 11326
+ 2332 2318
+ 11327 11328
+ 11329 5035
= 11325 11330
* 931 124
+ 11332 2333
+ 2314 2327
+ 11333 11334
+ 11335 11323
+ 11336 5041
* 931 115
+ 2323 11338
+ 2335 2307
+ 11339 11340
+ 11341 11328
+ 11342 5046
= 11337 11343
imp 11344 48
imp 11331 11345
imp 11346 48
imp 11320 11347
imp 11263 11348
all 11349
all 11350
all 11351
all 11352
all 11353
all 11354
all 11355
all 11356
all 11357
all 11358
all 11359
all 11360
+ 2511 2175
+ 11362 5132
+ 2497 2189
+ 11364 5138
= 11363 11365
+ 2189 2511
+ 11367 2175
+ 11368 5144
+ 2175 2497
+ 11370 2189
+ 11371 5148
= 11369 11372
imp 11373 48
imp 11366 11374
imp 11375 48
* 5138 105
* 5132 97
+ 11377 11378
* 5144 124
* 5148 115
+ 11380 11381
+ 11379 11382
* 304 5207
* 0 5203
+ 11384 11385
* 0 5218
* 304 5213
+ 11387 11388
+ 11386 11389
+ 11383 11390
* 5132 105
* 5138 97
+ 11392 11393
* 5148 124
* 5144 115
+ 11395 11396
+ 11394 11397
* 0 5207
* 304 5203
+ 11399 11400
* 304 5218
* 0 5213
+ 11402 11403
+ 11401 11404
+ 11398 11405
= 11391 11406
* 5138 124
* 5132 115
+ 11408 11409
* 5148 105
* 5144 97
+ 11411 11412
+ 11410 11413
+ 11414 11382
+ 11404 11386
+ 11416 11389
+ 11415 11417
* 5132 124
* 5138 115
+ 11419 11420
* 5144 105
* 5148 97
+ 11422 11423
+ 11421 11424
+ 11425 11397
+ 11389 11401
+ 11427 11404
+ 11426 11428
= 11418 11429
imp 11430 48
imp 11407 11431
imp 11432 48
* 928 105
+ 11434 11326
+ 11435 2311
+ 11436 5203
* 928 97
+ 11321 11438
+ 11439 2319
+ 11440 5207
= 11437 11441
* 928 124
+ 11443 11338
+ 11444 2328
+ 11445 2311
+ 11446 5213
* 928 115
+ 11332 11448
+ 11449 2337
+ 11450 2319
+ 11451 5218
= 11447 11452
imp 11453 48
imp 11442 11454
imp 11455 48
imp 11433 11456
imp 11376 11457
all 11458
all 11459
all 11460
all 11461
all 11462
all 11463
all 11464
all 11465
all 11466
all 11467
all 11468
all 11469
all 11470
+ 2418 2172
+ 11472 2175
+ 11473 5304
+ 2494 1759
+ 11475 2189
+ 11476 5310
= 11474 11477
+ 2189 11472
+ 11479 2175
+ 11480 5316
+ 2175 11475
+ 11482 2189
+ 11483 5320
= 11481 11484
imp 11485 48
imp 11478 11486
imp 11487 48
* 5310 105
* 5304 97
+ 11489 11490
* 5316 124
* 5320 115
+ 11492 11493
+ 11491 11494
* 304 5379
* 0 5375
+ 11496 11497
* 0 5390
* 304 5385
+ 11499 11500
+ 11498 11501
+ 11495 11502
* 5304 105
* 5310 97
+ 11504 11505
* 5320 124
* 5316 115
+ 11507 11508
+ 11506 11509
* 0 5379
* 304 5375
+ 11511 11512
* 304 5390
* 0 5385
+ 11514 11515
+ 11513 11516
+ 11510 11517
= 11503 11518
* 5310 124
* 5304 115
+ 11520 11521
* 5320 105
* 5316 97
+ 11523 11524
+ 11522 11525
+ 11526 11494
+ 11516 11498
+ 11528 11501
+ 11527 11529
* 5304 124
* 5310 115
+ 11531 11532
* 5316 105
* 5320 97
+ 11534 11535
+ 11533 11536
+ 11537 11509
+ 11501 11513
+ 11539 11516
+ 11538 11540
= 11530 11541
imp 11542 48
imp 11519 11543
imp 11544 48
* 924 105
+ 11546 2307
+ 11547 2311
+ 11548 5375
* 924 97
+ 2314 11550
+ 11551 2319
+ 11552 5379
= 11549 11553
* 924 124
+ 11555 2324
+ 11556 2328
+ 11557 2311
+ 11558 5385
* 924 115
+ 2332 11560
+ 11561 2337
+ 11562 2319
+ 11563 5390
= 11559 11564
imp 11565 48
imp 11554 11566
imp 11567 48
imp 11545 11568
imp 11488 11569
all 11570
all 11571
all 11572
all 11573
all 11574
all 11575
all 11576
all 11577
all 11578
all 11579
all 11580
all 11581
all 11582
all 11583
+ 2176 5476
+ 2190 5482
= 11585 11586
+ 2199 5488
+ 2208 5492
= 11588 11589
imp 11590 48
imp 11587 11591
imp 11592 48
* 5482 105
* 5476 97
+ 11594 11595
* 5488 124
* 5492 115
+ 11597 11598
+ 11596 11599
* 304 5551
* 0 5547
+ 11601 11602
* 0 5562
* 304 5557
+ 11604 11605
+ 11603 11606
+ 11600 11607
* 5476 105
* 5482 97
+ 11609 11610
* 5492 124
* 5488 115
+ 11612 11613
+ 11611 11614
* 0 5551
* 304 5547
+ 11616 11617
* 304 5562
* 0 5557
+ 11619 11620
+ 11618 11621
+ 11615 11622
= 11608 11623
* 5482 124
* 5476 115
+ 11625 11626
* 5492 105
* 5488 97
+ 11628 11629
+ 11627 11630
+ 11631 11599
+ 11621 11603
+ 11633 11606
+ 11632 11634
* 5476 124
* 5482 115
+ 11636 11637
* 5488 105
* 5492 97
+ 11639 11640
+ 11638 11641
+ 11642 11614
+ 11606 11618
+ 11644 11621
+ 11643 11645
= 11635 11646
imp 11647 48
imp 11624 11648
imp 11649 48
+ 2312 5547
+ 2320 5551
= 11651 11652
+ 2330 5557
+ 2339 5562
= 11654 11655
imp 11656 48
imp 11653 11657
imp 11658 48
imp 11650 11659
imp 11593 11660
all 11661
all 11662
all 11663
all 11664
all 11665
all 11666
all 11667
all 11668
all 11669
all 11670
all 11671
all 11672
all 11673
all 11674
all 11675
+ 2176 5787
+ 2190 5793
= 11677 11678
+ 2199 5799
+ 2208 5803
= 11680 11681
imp 11682 48
imp 11679 11683
imp 11684 48
* 5793 105
* 5787 97
+ 11686 11687
* 5799 124
* 5803 115
+ 11689 11690
+ 11688 11691
+ 2229 5382
+ 5861 11693
* 304 11694
+ 5387 2238
+ 5857 11696
* 0 11697
+ 11695 11698
+ 5377 2247
+ 5871 11700
+ 11701 11693
* 0 11702
+ 2255 5373
+ 5866 11704
+ 11705 11696
* 304 11706
+ 11703 11707
+ 11699 11708
+ 11692 11709
* 5787 105
* 5793 97
+ 11711 11712
* 5803 124
* 5799 115
+ 11714 11715
+ 11713 11716
* 0 11694
* 304 11697
+ 11718 11719
* 304 11702
* 0 11706
+ 11721 11722
+ 11720 11723
+ 11717 11724
= 11710 11725
* 5793 124
* 5787 115
+ 11727 11728
* 5803 105
* 5799 97
+ 11730 11731
+ 11729 11732
+ 11733 11691
+ 11723 11699
+ 11735 11708
+ 11734 11736
* 5787 124
* 5793 115
+ 11738 11739
* 5799 105
* 5803 97
+ 11741 11742
+ 11740 11743
+ 11744 11716
+ 11708 11720
+ 11746 11723
+ 11745 11747
= 11737 11748
imp 11749 48
imp 11726 11750
imp 11751 48
+ 2312 11697
+ 2320 11694
= 11753 11754
+ 2330 11706
+ 2339 11702
= 11756 11757
imp 11758 48
imp 11755 11759
imp 11760 48
imp 11752 11761
imp 11685 11762
all 11763
all 11764
all 11765
all 11766
all 11767
all 11768
all 11769
all 11770
all 11771
all 11772
all 11773
all 11774
all 11775
all 11776
all 11777
all 11778
+ 2176 5959
+ 2190 5965
= 11780 11781
+ 2199 5971
+ 2208 5975
= 11783 11784
imp 11785 48
imp 11782 11786
imp 11787 48
* 5965 105
* 5959 97
+ 11789 11790
* 5971 124
* 5975 115
+ 11792 11793
+ 11791 11794
+ 6033 2231
* 304 11796
+ 6029 2239
* 0 11798
+ 11797 11799
+ 6043 2248
+ 11801 2231
* 0 11802
+ 6038 2257
+ 11804 2239
* 304 11805
+ 11803 11806
+ 11800 11807
+ 11795 11808
* 5959 105
* 5965 97
+ 11810 11811
* 5975 124
* 5971 115
+ 11813 11814
+ 11812 11815
* 0 11796
* 304 11798
+ 11817 11818
* 304 11802
* 0 11805
+ 11820 11821
+ 11819 11822
+ 11816 11823
= 11809 11824
* 5965 124
* 5959 115
+ 11826 11827
* 5975 105
* 5971 97
+ 11829 11830
+ 11828 11831
+ 11832 11794
+ 11822 11800
+ 11834 11807
+ 11833 11835
* 5959 124
* 5965 115
+ 11837 11838
* 5971 105
* 5975 97
+ 11840 11841
+ 11839 11842
+ 11843 11815
+ 11807 11819
+ 11845 11822
+ 11844 11846
= 11836 11847
imp 11848 48
imp 11825 11849
imp 11850 48
+ 2312 11798
+ 2320 11796
= 11852 11853
+ 2330 11805
+ 2339 11802
= 11855 11856
imp 11857 48
imp 11854 11858
imp 11859 48
imp 11851 11860
imp 11788 11861
all 11862
all 11863
all 11864
all 11865
all 11866
all 11867
all 11868
all 11869
all 11870
all 11871
all 11872
all 11873
all 11874
all 11875
all 11876
all 11877
all 11878
+ 2176 6131
+ 2190 6137
= 11880 11881
+ 2199 6143
+ 2208 6147
= 11883 11884
imp 11885 48
imp 11882 11886
imp 11887 48
* 6137 105
* 6131 97
+ 11889 11890
* 6143 124
* 6147 115
+ 11892 11893
+ 11891 11894
+ 6204 2227
+ 11896 2231
* 304 11897
+ 2234 6200
+ 11899 2239
* 0 11900
+ 11898 11901
+ 6214 2244
+ 11903 2248
+ 11904 2231
* 0 11905
+ 2252 6209
+ 11907 2257
+ 11908 2239
* 304 11909
+ 11906 11910
+ 11902 11911
+ 11895 11912
* 6131 105
* 6137 97
+ 11914 11915
* 6147 124
* 6143 115
+ 11917 11918
+ 11916 11919
* 0 11897
* 304 11900
+ 11921 11922
* 304 11905
* 0 11909
+ 11924 11925
+ 11923 11926
+ 11920 11927
= 11913 11928
* 6137 124
* 6131 115
+ 11930 11931
* 6147 105
* 6143 97
+ 11933 11934
+ 11932 11935
+ 11936 11894
+ 11926 11902
+ 11938 11911
+ 11937 11939
* 6131 124
* 6137 115
+ 11941 11942
* 6143 105
* 6147 97
+ 11944 11945
+ 11943 11946
+ 11947 11919
+ 11911 11923
+ 11949 11926
+ 11948 11950
= 11940 11951
imp 11952 48
imp 11929 11953
imp 11954 48
+ 2312 11900
+ 2320 11897
= 11956 11957
+ 2330 11909
+ 2339 11905
= 11959 11960
imp 11961 48
imp 11958 11962
imp 11963 48
imp 11955 11964
imp 11888 11965
all 11966
all 11967
all 11968
all 11969
all 11970
all 11971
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
+ 2176 6303
+ 2190 6309
= 11985 11986
+ 2199 6315
+ 2208 6319
= 11988 11989
imp 11990 48
imp 11987 11991
imp 11992 48
* 6309 105
* 6303 97
+ 11994 11995
* 6315 124
* 6319 115
+ 11997 11998
+ 11996 11999
+ 12000 2262
* 6303 105
* 6309 97
+ 12002 12003
* 6319 124
* 6315 115
+ 12005 12006
+ 12004 12007
+ 12008 2277
= 12001 12009
* 6309 124
* 6303 115
+ 12011 12012
* 6319 105
* 6315 97
+ 12014 12015
+ 12013 12016
+ 12017 11999
+ 12018 2289
* 6303 124
* 6309 115
+ 12020 12021
* 6315 105
* 6319 97
+ 12023 12024
+ 12022 12025
+ 12026 12007
+ 12027 2300
= 12019 12028
imp 12029 48
imp 12010 12030
imp 12031 48
imp 12032 2344
imp 11993 12033
all 12034
all 12035
all 12036
all 12037
all 12038
all 12039
all 12040
all 12041
all 12042
all 12043
all 12044
all 12045
all 12046
all 12047
all 12048
all 12049
all 12050
all 12051
all 12052
* 0 5789
+ 12054 6306
+ 6128 2181
+ 12055 12056
+ 6305 12057
+ 2176 12058
v n60
* 19 5789
+ 12061 6300
+ 12062 12056
+ 12060 12063
+ 2190 12064
= 12059 12065
+ 6128 2200
+ 12054 6300
+ 12067 12068
+ 12069 12056
+ 5961 12070
+ 2199 12071
+ 6134 2181
+ 12073 12068
+ 12074 12056
+ 6133 12075
+ 2208 12076
= 12072 12077
imp 12078 48
imp 12066 12079
imp 12080 48
* 12064 105
* 12058 97
+ 12082 12083
* 12071 124
* 12076 115
+ 12085 12086
+ 12084 12087
+ 12088 2262
* 12058 105
* 12064 97
+ 12090 12091
* 12076 124
* 12071 115
+ 12093 12094
+ 12092 12095
+ 12096 2277
= 12089 12097
* 12064 124
* 12058 115
+ 12099 12100
* 12076 105
* 12071 97
+ 12102 12103
+ 12101 12104
+ 12105 12087
+ 12106 2289
* 12058 124
* 12064 115
+ 12108 12109
* 12071 105
* 12076 97
+ 12111 12112
+ 12110 12113
+ 12114 12095
+ 12115 2300
= 12107 12116
imp 12117 48
imp 12098 12118
imp 12119 48
imp 12120 2344
imp 12081 12121
all 12122
all 12123
all 12124
all 12125
all 12126
all 12127
all 12128
all 12129
all 12130
all 12131
all 12132
all 12133
all 12134
all 12135
all 12136
all 12137
all 12138
all 12139
all 12140
all 12141
* 0 5961
+ 12143 12061
+ 12144 2182
+ 12060 12145
+ 2176 12146
v n61
* 19 5961
+ 12149 12054
+ 12150 2182
+ 12148 12151
+ 2190 12152
= 12147 12153
+ 12143 12054
+ 2201 12155
+ 12156 2182
+ 6133 12157
+ 2199 12158
+ 2210 12155
+ 12160 2182
+ 6305 12161
+ 2208 12162
= 12159 12163
imp 12164 48
imp 12154 12165
imp 12166 48
* 12152 105
* 12146 97
+ 12168 12169
* 12158 124
* 12162 115
+ 12171 12172
+ 12170 12173
+ 12174 2262
* 12146 105
* 12152 97
+ 12176 12177
* 12162 124
* 12158 115
+ 12179 12180
+ 12178 12181
+ 12182 2277
= 12175 12183
* 12152 124
* 12146 115
+ 12185 12186
* 12162 105
* 12158 97
+ 12188 12189
+ 12187 12190
+ 12191 12173
+ 12192 2289
* 12146 124
* 12152 115
+ 12194 12195
* 12158 105
* 12162 97
+ 12197 12198
+ 12196 12199
+ 12200 12181
+ 12201 2300
= 12193 12202
imp 12203 48
imp 12184 12204
imp 12205 48
imp 12206 2344
imp 12167 12207
all 12208
all 12209
all 12210
all 12211
all 12212
all 12213
all 12214
all 12215
all 12216
all 12217
all 12218
all 12219
all 12220
all 12221
all 12222
all 12223
all 12224
all 12225
all 12226
all 12227
all 12228
* 0 6133
+ 12230 2178
+ 12231 2182
+ 12148 12232
+ 2176 12233
v n62
* 19 6133
+ 12236 2192
+ 12237 2182
+ 12235 12238
+ 2190 12239
= 12234 12240
+ 12230 2192
+ 2201 12242
+ 12243 2182
+ 6305 12244
+ 2199 12245
+ 2210 12242
+ 12247 2182
+ 12060 12248
+ 2208 12249
= 12246 12250
imp 12251 48
imp 12241 12252
imp 12253 48
* 12239 105
* 12233 97
+ 12255 12256
* 12245 124
* 12249 115
+ 12258 12259
+ 12257 12260
+ 12261 2262
* 12233 105
* 12239 97
+ 12263 12264
* 12249 124
* 12245 115
+ 12266 12267
+ 12265 12268
+ 12269 2277
= 12262 12270
* 12239 124
* 12233 115
+ 12272 12273
* 12249 105
* 12245 97
+ 12275 12276
+ 12274 12277
+ 12278 12260
+ 12279 2289
* 12233 124
* 12239 115
+ 12281 12282
* 12245 105
* 12249 97
+ 12284 12285
+ 12283 12286
+ 12287 12268
+ 12288 2300
= 12280 12289
imp 12290 48
imp 12271 12291
imp 12292 48
imp 12293 2344
imp 12254 12294
all 12295
all 12296
all 12297
all 12298
all 12299
all 12300
all 12301
all 12302
all 12303
all 12304
all 12305
all 12306
all 12307
all 12308
all 12309
all 12310
all 12311
all 12312
all 12313
all 12314
all 12315
all 12316
+ 12235 2183
+ 2176 12318
v n63
+ 12320 2194
+ 2190 12321
= 12319 12322
+ 12060 2204
+ 2199 12324
+ 12148 2212
+ 2208 12326
= 12325 12327
imp 12328 48
imp 12323 12329
imp 12330 48
* 12321 105
* 12318 97
+ 12332 12333
* 12324 124
* 12326 115
+ 12335 12336
+ 12334 12337
+ 12338 2262
* 12318 105
* 12321 97
+ 12340 12341
* 12326 124
* 12324 115
+ 12343 12344
+ 12342 12345
+ 12346 2277
= 12339 12347
* 12321 124
* 12318 115
+ 12349 12350
* 12326 105
* 12324 97
+ 12352 12353
+ 12351 12354
+ 12355 12337
+ 12356 2289
* 12318 124
* 12321 115
+ 12358 12359
* 12324 105
* 12326 97
+ 12361 12362
+ 12360 12363
+ 12364 12345
+ 12365 2300
= 12357 12366
imp 12367 48
imp 12348 12368
imp 12369 48
imp 12370 2344
imp 12331 12371
all 12372
all 12373
all 12374
all 12375
all 12376
all 12377
all 12378
all 12379
all 12380
all 12381
all 12382
all 12383
all 12384
all 12385
all 12386
all 12387
all 12388
all 12389
all 12390
all 12391
all 12392
all 12393
all 12394
+ 12320 2183
+ 2176 12396
v n64
+ 12398 2194
+ 2190 12399
= 12397 12400
+ 12235 2212
+ 2208 12402
= 2206 12403
imp 12404 48
imp 12401 12405
imp 12406 48
* 12399 105
* 12396 97
+ 12408 12409
* 12402 115
+ 2222 12411
+ 12410 12412
+ 12413 2262
* 12396 105
* 12399 97
+ 12415 12416
* 12402 124
+ 12418 2268
+ 12417 12419
+ 12420 2277
= 12414 12421
* 12399 124
* 12396 115
+ 12423 12424
* 12402 105
+ 12426 2284
+ 12425 12427
+ 12428 12412
+ 12429 2289
* 12396 124
* 12399 115
+ 12431 12432
* 12402 97
+ 2294 12434
+ 12433 12435
+ 12436 12419
+ 12437 2300
= 12430 12438
imp 12439 48
imp 12422 12440
imp 12441 48
imp 12442 2344
imp 12407 12443
all 12444
all 12445
all 12446
all 12447
all 12448
all 12449
all 12450
all 12451
all 12452
all 12453
all 12454
all 12455
all 12456
all 12457
all 12458
all 12459
all 12460
all 12461
all 12462
all 12463
all 12464
all 12465
all 12466
all 12467
+ 12398 2183
+ 2176 12469
v n65
+ 12471 2194
+ 2190 12472
= 12470 12473
imp 12474 2216
imp 12475 48
* 12472 105
* 12469 97
+ 12477 12478
+ 12479 2224
+ 12480 2262
* 12469 105
* 12472 97
+ 12482 12483
+ 12484 2269
+ 12485 2277
= 12481 12486
* 12472 124
* 12469 115
+ 12488 12489
+ 12490 2285
+ 12491 2224
+ 12492 2289
* 12469 124
* 12472 115
+ 12494 12495
+ 12496 2296
+ 12497 2269
+ 12498 2300
= 12493 12499
imp 12500 48
imp 12487 12501
imp 12502 48
imp 12503 2344
imp 12476 12504
all 12505
all 12506
all 12507
all 12508
all 12509
all 12510
all 12511
all 12512
all 12513
all 12514
all 12515
all 12516
all 12517
all 12518
all 12519
all 12520
all 12521
all 12522
all 12523
all 12524
all 12525
all 12526
all 12527
all 12528
all 12529
v n66
+ 12531 2194
+ 2190 12532
= 2185 12533
imp 12534 2216
imp 12535 48
* 12532 105
+ 12537 2220
+ 12538 2224
+ 12539 2262
* 12532 97
+ 2264 12541
+ 12542 2269
+ 12543 2277
= 12540 12544
* 12532 124
+ 12546 2281
+ 12547 2285
+ 12548 2224
+ 12549 2289
* 12532 115
+ 2291 12551
+ 12552 2296
+ 12553 2269
+ 12554 2300
= 12550 12555
imp 12556 48
imp 12545 12557
imp 12558 48
imp 12559 2344
imp 12536 12560
all 12561
all 12562
all 12563
all 12564
all 12565
all 12566
all 12567
all 12568
all 12569
all 12570
all 12571
all 12572
all 12573
all 12574
all 12575
all 12576
all 12577
all 12578
all 12579
all 12580
all 12581
all 12582
all 12583
all 12584
all 12585
all 12586
mp 2383 2493 2493
spec 2373 1341 12588
spec 12587 1332 12589
spec 12530 1362 12590
spec 12468 1352 12591
spec 12395 1459 12592
spec 12317 1461 12593
spec 12229 1465 12594
spec 12142 1464 12595
spec 12053 967 12596
spec 11984 969 12597
spec 11879 973 12598
spec 11779 972 12599
spec 11676 17 12600
spec 11584 20 12601
spec 11471 5 12602
spec 11361 1 12603
spec 11246 921 12604
spec 11167 924 12605
spec 11045 928 12606
spec 10924 931 12607
spec 10802 538 12608
spec 10697 528 12609
spec 10578 554 12610
spec 10465 546 12611
spec 10350 67 12612
spec 10288 65 12613
spec 10227 72 12614
spec 10167 70 12615
mp 5771 12616 2493
mp 10108 12617 2493
mp 10054 2493 12618
mp 9207 2493 2493
mp 2679 12620 2493
intro 12621
mp 10057 12619 12622
intro 12623
mp 10060 10081 12624
intro 12625
mp 10063 10080 12626
intro 12627
mp 10066 10079 12628
intro 12629
mp 10069 10078 12630
intro 12631
mp 10072 10077 12632
intro 12633
mp 10075 10076 12634
intro 12635
mp 9934 9935 12636
intro 12637
mp 9697 9698 12638
intro 12639
mp 9486 9487 12640
intro 12641
mp 9240 9241 12642
intro 12643
mp 9080 9081 12644
intro 12645
mp 8812 8813 12646
intro 12647
mp 8562 8563 12648
intro 12649
mp 8291 8292 12650
intro 12651
mp 8114 8115 12652
intro 12653
mp 7912 7913 12654
intro 12655
mp 7709 7710 12656
intro 12657
mp 7498 7499 12658
intro 12659
mp 7334 7335 12660
intro 12661
mp 7156 7157 12662
intro 12663
mp 6988 6989 12664
intro 12665
mp 5632 6817 12666
intro 12667
mp 6815 6816 12668
intro 12669
mp 6704 6705 12670
intro 12671
mp 6586 6587 12672
intro 12673
mp 6471 2493 12674
intro 12675
gen 12676
mp 5773 2493 12677
intro 12678
dne 12679
mp 6299 2493 12680
intro 12681
gen 12682
mp 5776 2493 12683
intro 12684
dne 12685
mp 6127 2493 12686
intro 12687
gen 12688
mp 5779 2493 12689
intro 12690
dne 12691
mp 5955 2493 12692
intro 12693
gen 12694
mp 5782 2493 12695
intro 12696
dne 12697
intro 12698
* 2528 70
+ 10127 12700
+ 10126 12701
+ 309 12702
* 2536 70
+ 10112 12704
+ 10111 12705
+ 315 12706
= 12703 12707
* 2518 70
+ 10151 12709
+ 12710 10156
+ 12711 12701
+ 319 12712
* 2506 70
+ 10140 12714
+ 12715 10145
+ 12716 12705
+ 322 12717
= 12713 12718
imp 12719 48
imp 12708 12720
imp 12721 48
imp 12722 48
all 12723
imp 12724 48
imp 12725 48
all 12726
imp 12727 48
imp 12728 48
all 12729
imp 12730 48
imp 12731 48
all 12732
imp 12733 48
+ 26 9821
+ 35 9818
= 12735 12736
+ 44 9826
= 71 12738
imp 12739 48
imp 12737 12740
imp 12741 48
imp 12742 48
all 12743
imp 12744 48
imp 12745 48
all 12746
imp 12747 48
imp 12748 48
all 12749
imp 12750 48
imp 12751 48
all 12752
imp 12753 48
imp 12754 48
+ 309 2506
+ 315 2518
= 12756 12757
+ 319 2528
+ 322 2536
= 12759 12760
imp 12761 48
imp 12758 12762
imp 12763 48
imp 12764 48
all 12765
imp 12766 48
imp 12767 48
all 12768
imp 12769 48
imp 12770 48
all 12771
imp 12772 48
imp 12773 48
all 12774
imp 12775 48
imp 12755 12776
imp 12734 12777
* 2805 72
* 2800 70
+ 12779 12780
+ 10185 12781
+ 309 12782
* 2800 72
* 2805 70
+ 12784 12785
+ 10170 12786
+ 315 12787
= 12783 12788
* 2787 72
* 2793 70
+ 12790 12791
+ 12792 10215
+ 12793 12781
+ 319 12794
* 2793 72
* 2787 70
+ 12796 12797
+ 12798 10204
+ 12799 12786
+ 322 12800
= 12795 12801
imp 12802 48
imp 12789 12803
imp 12804 48
imp 12805 48
all 12806
imp 12807 48
imp 12808 48
all 12809
imp 12810 48
imp 12811 48
all 12812
imp 12813 48
imp 12814 48
all 12815
imp 12816 48
+ 26 9596
+ 35 9594
= 12818 12819
imp 12820 75
imp 12821 48
imp 12822 48
all 12823
imp 12824 48
imp 12825 48
all 12826
imp 12827 48
imp 12828 48
all 12829
imp 12830 48
imp 12831 48
all 12832
imp 12833 48
imp 12834 48
+ 309 2787
+ 315 2793
= 12836 12837
+ 319 2800
+ 322 2805
= 12839 12840
imp 12841 48
imp 12838 12842
imp 12843 48
imp 12844 48
all 12845
imp 12846 48
imp 12847 48
all 12848
imp 12849 48
imp 12850 48
all 12851
imp 12852 48
imp 12853 48
all 12854
imp 12855 48
imp 12835 12856
imp 12817 12857
all 12858
* 2971 65
+ 10243 12860
* 2981 72
* 2977 70
+ 12862 12863
+ 12861 12864
+ 309 12865
* 2965 65
+ 10228 12867
* 2977 72
* 2981 70
+ 12869 12870
+ 12868 12871
+ 315 12872
= 12866 12873
* 2965 72
* 2971 70
+ 12875 12876
* 2981 65
+ 10273 12878
+ 12877 12879
+ 12880 12864
+ 319 12881
* 2971 72
* 2965 70
+ 12883 12884
* 2977 65
+ 10262 12886
+ 12885 12887
+ 12888 12871
+ 322 12889
= 12882 12890
imp 12891 48
imp 12874 12892
imp 12893 48
imp 12894 48
all 12895
imp 12896 48
imp 12897 48
all 12898
imp 12899 48
imp 12900 48
all 12901
imp 12902 48
imp 12903 48
all 12904
imp 12905 48
+ 35 9373
= 66 12907
imp 12908 75
imp 12909 48
imp 12910 48
all 12911
imp 12912 48
imp 12913 48
all 12914
imp 12915 48
imp 12916 48
all 12917
imp 12918 48
imp 12919 48
all 12920
imp 12921 48
imp 12922 48
+ 309 2965
+ 315 2971
= 12924 12925
+ 319 2977
+ 322 2981
= 12927 12928
imp 12929 48
imp 12926 12930
imp 12931 48
imp 12932 48
all 12933
imp 12934 48
imp 12935 48
all 12936
imp 12937 48
imp 12938 48
all 12939
imp 12940 48
imp 12941 48
all 12942
imp 12943 48
imp 12923 12944
imp 12906 12945
all 12946
all 12947
* 3137 67
* 3143 65
+ 12949 12950
* 3153 72
* 3149 70
+ 12952 12953
+ 12951 12954
+ 309 12955
* 3143 67
* 3137 65
+ 12957 12958
* 3149 72
* 3153 70
+ 12960 12961
+ 12959 12962
+ 315 12963
= 12956 12964
* 3137 72
* 3143 70
+ 12966 12967
* 3149 67
* 3153 65
+ 12969 12970
+ 12968 12971
+ 12972 12954
+ 319 12973
* 3143 72
* 3137 70
+ 12975 12976
* 3153 67
* 3149 65
+ 12978 12979
+ 12977 12980
+ 12981 12962
+ 322 12982
= 12974 12983
imp 12984 48
imp 12965 12985
imp 12986 48
imp 12987 48
all 12988
imp 12989 48
imp 12990 48
all 12991
imp 12992 48
imp 12993 48
all 12994
imp 12995 48
imp 12996 48
all 12997
imp 12998 48
+ 309 3137
+ 315 3143
= 13000 13001
+ 319 3149
+ 322 3153
= 13003 13004
imp 13005 48
imp 13002 13006
imp 13007 48
imp 13008 48
all 13009
imp 13010 48
imp 13011 48
all 13012
imp 13013 48
imp 13014 48
all 13015
imp 13016 48
imp 13017 48
all 13018
imp 13019 48
imp 90 13020
imp 12999 13021
all 13022
all 13023
all 13024
* 3339 67
* 3345 65
+ 13026 13027
* 3355 72
+ 13029 95
+ 13028 13030
+ 309 13031
* 3345 67
* 3339 65
+ 13033 13034
* 3355 70
+ 102 13036
+ 13035 13037
+ 315 13038
= 13032 13039
* 3339 72
* 3345 70
+ 13041 13042
* 3355 65
+ 111 13044
+ 13043 13045
+ 13046 13030
+ 319 13047
* 3345 72
* 3339 70
+ 13049 13050
* 3355 67
+ 13052 121
+ 13051 13053
+ 13054 13037
+ 322 13055
= 13048 13056
imp 13057 48
imp 13040 13058
imp 13059 48
imp 13060 48
all 13061
imp 13062 48
imp 13063 48
all 13064
imp 13065 48
imp 13066 48
all 13067
imp 13068 48
imp 13069 48
all 13070
imp 13071 48
+ 309 3339
+ 315 3345
= 13073 13074
+ 322 3355
= 343 13076
imp 13077 48
imp 13075 13078
imp 13079 48
imp 13080 48
all 13081
imp 13082 48
imp 13083 48
all 13084
imp 13085 48
imp 13086 48
all 13087
imp 13088 48
imp 13089 48
all 13090
imp 13091 48
imp 90 13092
imp 13072 13093
all 13094
all 13095
all 13096
all 13097
* 3511 67
* 3517 65
+ 13099 13100
+ 13101 96
+ 309 13102
* 3517 67
* 3511 65
+ 13104 13105
+ 13106 104
+ 315 13107
= 13103 13108
* 3511 72
* 3517 70
+ 13110 13111
+ 13112 113
+ 13113 96
+ 319 13114
* 3517 72
* 3511 70
+ 13116 13117
+ 13118 122
+ 13119 104
+ 322 13120
= 13115 13121
imp 13122 48
imp 13109 13123
imp 13124 48
imp 13125 48
all 13126
imp 13127 48
imp 13128 48
all 13129
imp 13130 48
imp 13131 48
all 13132
imp 13133 48
imp 13134 48
all 13135
imp 13136 48
+ 309 3511
+ 315 3517
= 13138 13139
imp 13140 346
imp 13141 48
imp 13142 48
all 13143
imp 13144 48
imp 13145 48
all 13146
imp 13147 48
imp 13148 48
all 13149
imp 13150 48
imp 13151 48
all 13152
imp 13153 48
imp 90 13154
imp 13137 13155
all 13156
all 13157
all 13158
all 13159
all 13160
* 3689 65
+ 91 13162
+ 13163 96
+ 309 13164
* 3689 67
+ 13166 100
+ 13167 104
+ 315 13168
= 13165 13169
* 3689 70
+ 108 13171
+ 13172 113
+ 13173 96
+ 319 13174
* 3689 72
+ 13176 118
+ 13177 122
+ 13178 104
+ 322 13179
= 13175 13180
imp 13181 48
imp 13170 13182
imp 13183 48
imp 13184 48
all 13185
imp 13186 48
imp 13187 48
all 13188
imp 13189 48
imp 13190 48
all 13191
imp 13192 48
imp 13193 48
all 13194
imp 13195 48
+ 315 3689
= 340 13197
imp 13198 346
imp 13199 48
imp 13200 48
all 13201
imp 13202 48
imp 13203 48
all 13204
imp 13205 48
imp 13206 48
all 13207
imp 13208 48
imp 13209 48
all 13210
imp 13211 48
imp 90 13212
imp 13196 13213
all 13214
all 13215
all 13216
all 13217
all 13218
all 13219
mp 633 2493 2493
spec 369 1935 13221
spec 13220 1945 13222
spec 13161 1969 13223
spec 13098 1957 13224
spec 13025 2019 13225
spec 12948 2027 13226
spec 12859 2037 13227
spec 12778 2046 13228
mp 5740 13229 2493
mp 5762 13230 2493
mp 5783 12699 13231
intro 13232
+ 26 538
+ 35 931
= 13234 13235
+ 44 528
= 71 13237
imp 13238 48
imp 13236 13239
imp 13240 48
imp 13241 48
all 13242
imp 13243 48
imp 13244 48
all 13245
imp 13246 48
imp 13247 48
all 13248
imp 13249 48
imp 13250 48
all 13251
imp 13252 48
imp 13253 48
* 928 70
+ 5650 13255
+ 9372 13256
+ 26 13257
* 924 70
+ 5690 13259
+ 9375 13260
+ 35 13261
= 13258 13262
* 927 70
+ 5660 13264
+ 13265 9323
+ 13266 13256
+ 40 13267
* 921 70
+ 9599 13269
+ 13270 9317
+ 13271 13260
+ 44 13272
= 13268 13273
imp 13274 48
imp 13263 13275
imp 13276 48
imp 13277 48
all 13278
imp 13279 48
imp 13280 48
all 13281
imp 13282 48
imp 13283 48
all 13284
imp 13285 48
imp 13286 48
all 13287
imp 13288 48
imp 13289 48
imp 13254 13290
imp 9910 13291
+ 26 931
+ 35 928
= 13293 13294
imp 13295 75
imp 13296 48
imp 13297 48
all 13298
imp 13299 48
imp 13300 48
all 13301
imp 13302 48
imp 13303 48
all 13304
imp 13305 48
imp 13306 48
all 13307
imp 13308 48
imp 13309 48
* 921 72
+ 13311 13259
+ 933 13312
+ 26 13313
* 924 72
+ 13315 13269
+ 941 13316
+ 35 13317
= 13314 13318
* 927 72
+ 13320 10355
+ 13321 1194
+ 13322 13312
+ 40 13323
* 930 72
+ 13325 13264
+ 13326 1185
+ 13327 13316
+ 44 13328
= 13324 13329
imp 13330 48
imp 13319 13331
imp 13332 48
imp 13333 48
all 13334
imp 13335 48
imp 13336 48
all 13337
imp 13338 48
imp 13339 48
all 13340
imp 13341 48
imp 13342 48
all 13343
imp 13344 48
imp 13345 48
imp 13310 13346
imp 9670 13347
all 13348
+ 35 924
= 66 13350
imp 13351 75
imp 13352 48
imp 13353 48
all 13354
imp 13355 48
imp 13356 48
all 13357
imp 13358 48
imp 13359 48
all 13360
imp 13361 48
imp 13362 48
all 13363
imp 13364 48
imp 13365 48
* 923 65
+ 958 13367
+ 13320 13269
+ 13368 13369
+ 26 13370
* 930 65
+ 925 13372
+ 13311 13264
+ 13373 13374
+ 35 13375
= 13371 13376
+ 13325 10351
* 927 65
+ 1175 13379
+ 13378 13380
+ 13381 13369
+ 40 13382
+ 10466 10355
* 921 65
+ 949 13385
+ 13384 13386
+ 13387 13374
+ 44 13388
= 13383 13389
imp 13390 48
imp 13377 13391
imp 13392 48
imp 13393 48
all 13394
imp 13395 48
imp 13396 48
all 13397
imp 13398 48
imp 13399 48
all 13400
imp 13401 48
imp 13402 48
all 13403
imp 13404 48
imp 13405 48
imp 13366 13406
imp 9456 13407
all 13408
all 13409
* 923 67
+ 13411 10589
+ 13412 13326
+ 26 13413
* 920 67
+ 13415 13367
+ 13416 13321
+ 35 13417
= 13414 13418
* 927 67
+ 13420 13372
+ 10467 13421
+ 13422 13326
+ 40 13423
* 930 67
+ 13425 13379
+ 10471 13426
+ 13427 13321
+ 44 13428
= 13424 13429
imp 13430 48
imp 13419 13431
imp 13432 48
imp 13433 48
all 13434
imp 13435 48
imp 13436 48
all 13437
imp 13438 48
imp 13439 48
all 13440
imp 13441 48
imp 13442 48
all 13443
imp 13444 48
imp 13445 48
imp 90 13446
imp 9207 13447
all 13448
all 13449
all 13450
= 42 9027
imp 13452 48
imp 9025 13453
imp 13454 48
imp 13455 48
all 13456
imp 13457 48
imp 13458 48
all 13459
imp 13460 48
imp 13461 48
all 13462
imp 13463 48
imp 13464 48
all 13465
imp 13466 48
imp 13467 48
+ 13415 10046
+ 10466 95
+ 13469 13470
+ 26 13471
+ 10030 10589
+ 102 10351
+ 13473 13474
+ 35 13475
= 13472 13476
+ 111 13367
+ 10580 13478
+ 13479 13470
+ 40 13480
+ 13411 121
+ 10584 13482
+ 13483 13474
+ 44 13484
= 13481 13485
imp 13486 48
imp 13477 13487
imp 13488 48
imp 13489 48
all 13490
imp 13491 48
imp 13492 48
all 13493
imp 13494 48
imp 13495 48
all 13496
imp 13497 48
imp 13498 48
all 13499
imp 13500 48
imp 13501 48
imp 90 13502
imp 13468 13503
all 13504
all 13505
all 13506
all 13507
imp 8754 49
imp 13509 48
imp 13510 48
all 13511
imp 13512 48
imp 13513 48
all 13514
imp 13515 48
imp 13516 48
all 13517
imp 13518 48
imp 13519 48
all 13520
imp 13521 48
imp 13522 48
+ 10031 96
+ 26 13524
+ 10047 104
+ 35 13526
= 13525 13527
+ 10015 113
+ 13529 96
+ 40 13530
+ 10002 122
+ 13532 104
+ 44 13533
= 13531 13534
imp 13535 48
imp 13528 13536
imp 13537 48
imp 13538 48
all 13539
imp 13540 48
imp 13541 48
all 13542
imp 13543 48
imp 13544 48
all 13545
imp 13546 48
imp 13547 48
all 13548
imp 13549 48
imp 13550 48
imp 90 13551
imp 13523 13552
all 13553
all 13554
all 13555
all 13556
all 13557
= 28 8500
imp 13559 49
imp 13560 48
imp 13561 48
all 13562
imp 13563 48
imp 13564 48
all 13565
imp 13566 48
imp 13567 48
all 13568
imp 13569 48
imp 13570 48
all 13571
imp 13572 48
imp 13573 48
+ 91 9837
+ 13575 96
+ 26 13576
+ 9865 100
+ 13578 104
+ 35 13579
= 13577 13580
+ 108 10044
+ 13582 113
+ 13583 96
+ 40 13584
+ 10027 118
+ 13586 122
+ 13587 104
+ 44 13588
= 13585 13589
imp 13590 48
imp 13581 13591
imp 13592 48
imp 13593 48
all 13594
imp 13595 48
imp 13596 48
all 13597
imp 13598 48
imp 13599 48
all 13600
imp 13601 48
imp 13602 48
all 13603
imp 13604 48
imp 13605 48
imp 90 13606
imp 13574 13607
all 13608
all 13609
all 13610
all 13611
all 13612
all 13613
spec 151 538 13221
spec 13614 528 13615
spec 13558 554 13616
spec 13508 546 13617
spec 13451 36 13618
spec 13410 27 13619
spec 13349 45 13620
spec 13292 41 13621
mp 2679 13622 2493
mp 2701 13623 2493
mp 5762 13233 13624
intro 13625
+ 9837 10000
* 972 17
+ 10360 13628
+ 13627 13629
* 0 13630
+ 13631 305
+ 13632 308
+ 5645 1749
+ 2524 13634
+ 1362 13635
* 931 36
+ 784 13637
+ 9820 13638
* 13636 13639
+ 2533 13634
+ 1332 13641
+ 5663 2013
+ 9817 13643
* 13642 13644
+ 13640 13645
+ 7179 2504
+ 13647 13634
+ 1352 13648
* 928 36
+ 5673 13650
+ 13651 9768
+ 13652 13638
* 13649 13653
+ 7175 2504
+ 13655 13634
+ 1459 13656
* 924 36
+ 5653 13658
+ 13659 9773
+ 13660 13643
* 13657 13661
+ 13654 13662
+ 13646 13663
+ 13633 13664
* 304 13630
+ 13666 30
+ 13667 314
* 13642 13639
* 13636 13644
+ 13669 13670
* 13657 13653
* 13649 13661
+ 13672 13673
+ 13671 13674
+ 13668 13675
= 13665 13676
+ 314 13632
+ 13678 308
* 13636 13653
* 13642 13661
+ 13680 13681
* 13657 13639
* 13649 13644
+ 13683 13684
+ 13682 13685
+ 13686 13663
+ 13679 13687
+ 308 13667
+ 13689 314
* 13642 13653
* 13636 13661
+ 13691 13692
* 13649 13639
* 13657 13644
+ 13694 13695
+ 13693 13696
+ 13697 13674
+ 13690 13698
= 13688 13699
imp 13700 48
imp 13677 13701
imp 13702 48
imp 13703 48
all 13704
imp 13705 48
imp 13706 48
all 13707
imp 13708 48
imp 13709 48
all 13710
imp 13711 48
spec 5738 2056 2493
+ 10002 2060
* 0 13714
+ 10015 2052
* 304 13716
+ 13715 13717
+ 13718 308
+ 5682 1751
+ 1352 13720
+ 5664 2023
* 13721 13722
+ 5668 1751
+ 1362 13724
+ 5654 2015
* 13725 13726
+ 13723 13727
+ 1784 5646
+ 13729 1751
+ 1459 13730
* 931 27
+ 13650 13732
+ 13733 776
+ 13734 2023
* 13731 13735
+ 1776 5646
+ 13737 1751
+ 1461 13738
* 928 27
+ 13637 13740
+ 13741 785
+ 13742 2015
* 13739 13743
+ 13736 13744
+ 13728 13745
+ 13719 13746
* 304 13714
* 0 13716
+ 13748 13749
+ 13750 314
* 13725 13722
* 13721 13726
+ 13752 13753
* 13739 13735
* 13731 13743
+ 13755 13756
+ 13754 13757
+ 13751 13758
= 13747 13759
+ 314 13718
+ 13761 308
* 13721 13735
* 13725 13743
+ 13763 13764
* 13739 13722
* 13731 13726
+ 13766 13767
+ 13765 13768
+ 13769 13745
+ 13762 13770
+ 308 13750
+ 13772 314
* 13725 13735
* 13721 13743
+ 13774 13775
* 13731 13722
* 13739 13726
+ 13777 13778
+ 13776 13779
+ 13780 13757
+ 13773 13781
= 13771 13782
imp 13783 48
imp 13760 13784
imp 13785 48
imp 13786 48
all 13787
imp 13788 48
imp 13789 48
all 13790
imp 13791 48
spec 13710 2064 2493
+ 10001 2050
+ 2080 2076
+ 13794 13795
* 0 13796
+ 2051 2061
+ 13629 13798
* 304 13799
+ 13797 13800
* 972 20
+ 13802 2067
+ 10351 2070
+ 13803 13804
+ 13805 13795
* 304 13806
+ 13807 33
+ 13801 13808
+ 1750 1765
+ 7175 13810
+ 1459 13811
+ 2043 2039
+ 13643 13813
* 13812 13814
+ 7179 13810
+ 1352 13816
+ 2014 2024
+ 13638 13818
* 13817 13819
+ 13815 13820
+ 7523 13634
+ 13822 13810
+ 1461 13823
+ 13732 2030
+ 775 2033
+ 13825 13826
+ 13827 13813
* 13824 13828
+ 7518 13634
+ 13830 13810
+ 1465 13831
* 931 45
+ 2022 13833
+ 761 2021
+ 13834 13835
+ 13836 13818
* 13832 13837
+ 13829 13838
+ 13821 13839
+ 13809 13840
* 304 13796
* 0 13799
+ 13842 13843
* 0 13806
+ 13845 313
+ 13844 13846
* 13817 13814
* 13812 13819
+ 13848 13849
* 13832 13828
* 13824 13837
+ 13851 13852
+ 13850 13853
+ 13847 13854
= 13841 13855
+ 13846 13801
+ 13857 13808
* 13812 13828
* 13817 13837
+ 13859 13860
* 13832 13814
* 13824 13819
+ 13862 13863
+ 13861 13864
+ 13865 13839
+ 13858 13866
+ 13808 13844
+ 13868 13846
* 13817 13828
* 13812 13837
+ 13870 13871
* 13824 13814
* 13832 13819
+ 13873 13874
+ 13872 13875
+ 13876 13853
+ 13869 13877
= 13867 13878
imp 13879 48
imp 13856 13880
imp 13881 48
imp 13882 48
all 13883
imp 13884 48
spec 13790 2074 2493
+ 2101 2094
+ 2086 2049
= 13887 13888
+ 2124 2122
+ 2113 2111
= 13890 13891
imp 13892 48
imp 13889 13893
imp 13894 48
spec 13883 2083 2493
* 972 5
+ 2059 13897
+ 10355 2058
+ 13898 13899
+ 13900 13798
* 304 13901
+ 13845 13902
+ 13844 13903
+ 13854 13904
* 0 13901
+ 13807 13906
+ 13801 13907
+ 13840 13908
= 13905 13909
+ 13877 1
+ 13903 13801
+ 13912 13907
+ 13866 13913
= 13911 13914
imp 13915 48
imp 13910 13916
imp 13917 48
+ 13908 13840
+ 13904 13854
= 13919 13920
+ 13913 13866
+ 1 13877
= 13922 13923
imp 13924 48
imp 13921 13925
imp 13926 48
imp 13918 13927
+ 2631 13802
+ 13929 10471
+ 13930 2060
* 0 13931
+ 13628 2649
+ 13933 10467
+ 13934 2052
* 304 13935
+ 13932 13936
+ 13750 13937
+ 13758 13938
* 304 13931
* 0 13935
+ 13940 13941
+ 13718 13942
+ 13746 13943
= 13939 13944
+ 13781 1
+ 13770 5
= 13946 13947
imp 13948 48
imp 13945 13949
imp 13950 48
+ 13943 13746
+ 13938 13758
= 13952 13953
+ 5 13770
+ 1 13781
= 13955 13956
imp 13957 48
imp 13954 13958
imp 13959 48
imp 13951 13960
all 13961
+ 13675 20
+ 9850 10027
+ 13964 13794
* 304 13965
+ 13631 13966
+ 10044 2631
+ 10046 10470
+ 13968 13969
+ 13970 13629
* 304 13971
+ 10014 2648
+ 10589 10013
+ 13973 13974
+ 13975 13794
* 0 13976
+ 13972 13977
+ 13967 13978
+ 13664 13979
= 13963 13980
+ 13698 1
+ 13687 5
= 13982 13983
imp 13984 48
imp 13981 13985
imp 13986 48
+ 13979 13664
+ 20 13675
= 13988 13989
+ 5 13687
+ 1 13698
= 13991 13992
imp 13993 48
imp 13990 13994
imp 13995 48
imp 13987 13996
all 13997
all 13998
+ 5704 20
+ 5696 17
= 14000 14001
+ 5723 1
+ 5714 5
= 14003 14004
imp 14005 48
imp 14002 14006
imp 14007 48
+ 17 5696
+ 20 5704
= 14009 14010
+ 5 5714
+ 1 5723
= 14012 14013
imp 14014 48
imp 14011 14015
imp 14016 48
imp 14008 14017
all 14018
all 14019
all 14020
+ 10115 20
+ 10130 17
= 14022 14023
+ 10147 1
= 14025 878
imp 14026 48
imp 14024 14027
imp 14028 48
+ 17 10130
+ 20 10115
= 14030 14031
+ 1 10147
= 2399 14033
imp 14034 48
imp 14032 14035
imp 14036 48
imp 14029 14037
all 14038
all 14039
all 14040
all 14041
+ 10174 20
+ 10189 17
= 14043 14044
imp 14045 880
imp 14046 48
+ 17 10189
+ 20 10174
= 14048 14049
imp 14050 2402
imp 14051 48
imp 14047 14052
all 14053
all 14054
all 14055
all 14056
all 14057
+ 10234 20
= 14059 875
imp 14060 880
imp 14061 48
+ 20 10234
= 2396 14063
imp 14064 2402
imp 14065 48
imp 14062 14066
all 14067
all 14068
all 14069
all 14070
all 14071
all 14072
spec 2412 2049 2493
spec 14073 2094 14074
spec 14058 2111 14075
spec 14042 2122 14076
spec 14021 2101 14077
spec 13999 2086 14078
spec 13962 2124 14079
spec 13928 2113 14080
mp 2129 14081 2493
mp 13895 13896 14082
intro 14083
mp 13885 13886 14084
intro 14085
mp 13792 13793 14086
intro 14087
mp 13712 13713 14088
intro 14089
mp 5740 13626 14090
intro 14091
+ 13634 7523
+ 1459 14093
+ 9726 14094
+ 13634 7518
+ 1352 14096
+ 9729 14097
= 14095 14098
+ 13810 7175
+ 14100 7523
+ 1465 14101
+ 9733 14102
+ 13810 7179
+ 14104 7518
+ 1461 14105
+ 9736 14106
= 14103 14107
imp 14108 48
imp 14099 14109
imp 14110 48
+ 1762 539
+ 540 555
+ 14112 14113
+ 7179 7518
+ 1459 14115
+ 14114 14116
+ 1746 529
+ 530 532
+ 14118 14119
+ 7175 7523
+ 1352 14121
+ 14120 14122
= 14117 14123
+ 14113 14118
+ 14125 14113
+ 7523 7179
+ 14127 7518
+ 1465 14128
+ 14126 14129
+ 14119 14112
+ 14131 14119
+ 7518 7175
+ 14133 7523
+ 1461 14134
+ 14132 14135
= 14130 14136
imp 14137 48
imp 14124 14138
imp 14139 48
+ 533 379
+ 1827 382
+ 14141 14142
+ 14143 967
+ 372 1818
+ 14141 14145
+ 14146 1395
= 14144 14147
+ 372 382
+ 533 1832
+ 14149 14150
+ 14151 14142
+ 14152 973
+ 9977 379
+ 14149 14154
+ 14155 14145
+ 14156 969
= 14153 14157
imp 14158 48
imp 14148 14159
imp 14160 48
+ 1475 1841
+ 1871 1867
+ 14162 14163
+ 14164 20
* 1384 1464
* 1464 1384
+ 14166 14167
+ 1842 1852
+ 14168 14169
+ 14170 17
= 14165 14171
* 1464 1375
+ 14173 1858
* 1375 1464
+ 14175 1861
+ 14174 14176
+ 14177 14163
+ 14178 1
* 1464 1405
+ 1850 14180
* 1405 1464
+ 14182 1849
+ 14181 14183
+ 14184 14169
+ 14185 5
= 14179 14186
imp 14187 48
imp 14172 14188
imp 14189 48
+ 1529 1888
+ 1901 1891
+ 14191 14192
+ 14193 920
+ 1520 1880
+ 1910 1883
+ 14195 14196
+ 14197 972
= 14194 14198
+ 1889 1906
+ 1506 1909
+ 14200 14201
+ 14202 14192
+ 14203 930
+ 1881 1897
+ 1514 1900
+ 14205 14206
+ 14207 14196
+ 14208 923
= 14204 14209
imp 14210 48
imp 14199 14211
imp 14212 48
imp 14213 48
imp 14190 14214
imp 14215 48
imp 14216 48
all 14217
imp 14218 48
imp 14219 48
all 14220
imp 14221 48
imp 14222 48
all 14223
imp 14224 48
imp 14225 48
all 14226
imp 14227 48
+ 675 671
+ 4732 14229
+ 14230 20
+ 646 656
+ 4737 14232
+ 14233 17
= 14231 14234
+ 2034 662
+ 4743 665
+ 14236 14237
+ 14238 14229
+ 14239 1
+ 654 2016
+ 4822 653
+ 14241 14242
+ 14243 14232
+ 14244 5
= 14240 14245
imp 14246 48
imp 14235 14247
imp 14248 48
+ 705 695
+ 4758 14250
+ 14251 67
+ 714 687
+ 4762 14253
+ 14254 41
= 14252 14255
+ 693 710
+ 14257 4768
+ 14258 14250
+ 14259 70
+ 685 701
+ 14261 4773
+ 14262 14253
+ 14263 65
= 14260 14264
imp 14265 48
imp 14256 14266
imp 14267 48
imp 14268 48
imp 14249 14269
imp 14270 48
imp 14271 48
all 14272
imp 14273 48
imp 14274 48
all 14275
imp 14276 48
imp 14277 48
all 14278
imp 14279 48
imp 14280 48
all 14281
imp 14282 48
* 14097 14122
* 14094 14116
+ 14284 14285
* 14102 14135
* 14106 14129
+ 14287 14288
+ 14286 14289
* 13817 14290
* 14094 14122
* 14097 14116
+ 14292 14293
* 14106 14135
* 14102 14129
+ 14295 14296
+ 14294 14297
* 13812 14298
+ 14291 14299
* 14097 14135
* 14094 14129
+ 14301 14302
* 14106 14122
* 14102 14116
+ 14304 14305
+ 14303 14306
+ 14307 14289
* 13832 14308
* 14094 14135
* 14097 14129
+ 14310 14311
* 14102 14122
* 14106 14116
+ 14313 14314
+ 14312 14315
+ 14316 14297
* 13824 14317
+ 14309 14318
+ 14300 14319
+ 14320 8958
* 13812 14290
* 13817 14298
+ 14322 14323
* 13824 14308
* 13832 14317
+ 14325 14326
+ 14324 14327
+ 14328 8955
= 14321 14329
* 13817 14308
* 13812 14317
+ 14331 14332
* 13824 14290
* 13832 14298
+ 14334 14335
+ 14333 14336
+ 14337 14319
+ 14338 8969
* 13812 14308
* 13817 14317
+ 14340 14341
* 13832 14290
* 13824 14298
+ 14343 14344
+ 14342 14345
+ 14346 14327
+ 14347 8964
= 14339 14348
imp 14349 48
imp 14330 14350
imp 14351 48
+ 2080 2068
+ 13794 14353
* 304 14354
+ 2051 2054
+ 13629 14356
* 0 14357
+ 14355 14358
+ 13802 2077
+ 14360 13804
+ 14361 14353
* 0 14362
* 972 1
+ 2059 14364
+ 14365 13899
+ 14366 14356
* 304 14367
+ 14363 14368
+ 14359 14369
+ 13854 14370
* 0 14354
* 304 14357
+ 14372 14373
* 304 14362
* 0 14367
+ 14375 14376
+ 14374 14377
+ 13840 14378
= 14371 14379
+ 14377 14359
+ 14381 14369
+ 13877 14382
+ 14369 14374
+ 14384 14377
+ 13866 14385
= 14383 14386
imp 14387 48
imp 14380 14388
imp 14389 48
imp 14352 14390
imp 14283 14391
imp 14228 14392
imp 14161 14393
imp 14140 14394
imp 14111 14395
+ 5646 1784
+ 1352 14397
+ 9512 14398
+ 5646 1776
+ 1362 14400
+ 9514 14401
= 14399 14402
+ 1751 5682
+ 14404 1784
+ 1461 14405
+ 9518 14406
+ 1751 5668
+ 14408 1776
+ 1459 14409
+ 9521 14410
= 14407 14411
imp 14412 48
imp 14403 14413
imp 14414 48
+ 1747 531
+ 5668 1776
+ 1352 14417
+ 14416 14418
+ 1763 541
+ 5682 1784
+ 1362 14421
+ 14420 14422
= 14419 14423
+ 531 1763
+ 14425 531
+ 1784 5668
+ 14427 1776
+ 1461 14428
+ 14426 14429
+ 541 1747
+ 14431 541
+ 1776 5682
+ 14433 1784
+ 1459 14434
+ 14432 14435
= 14430 14436
imp 14437 48
imp 14424 14438
imp 14439 48
+ 534 1833
+ 14441 1395
+ 534 1828
+ 14443 1405
= 14442 14444
+ 423 9978
+ 14446 1833
+ 14447 969
+ 423 9974
+ 14449 1828
+ 14450 967
= 14448 14451
imp 14452 48
imp 14445 14453
imp 14454 48
+ 1476 1851
+ 14456 20
+ 1468 1843
+ 14458 17
= 14457 14459
* 1465 1384
+ 14461 14173
* 1384 1465
+ 14463 14175
+ 14462 14464
+ 14465 1851
+ 14466 1
* 1465 1375
+ 14167 14468
* 1375 1465
+ 14470 14166
+ 14469 14471
+ 14472 1843
+ 14473 5
= 14467 14474
imp 14475 48
imp 14460 14476
imp 14477 48
+ 1521 1911
+ 14479 972
+ 1530 1902
+ 14481 973
= 14480 14482
+ 1882 1515
+ 14484 1911
+ 14485 923
+ 1890 1507
+ 14487 1902
+ 14488 920
= 14486 14489
imp 14490 48
imp 14483 14491
imp 14492 48
imp 14493 48
imp 14478 14494
imp 14495 48
imp 14496 48
all 14497
imp 14498 48
imp 14499 48
all 14500
imp 14501 48
imp 14502 48
all 14503
imp 14504 48
imp 14505 48
all 14506
imp 14507 48
+ 770 655
+ 14509 20
+ 762 647
+ 14511 17
= 14510 14512
* 36 554
+ 14514 4743
+ 2035 14515
+ 14516 655
+ 14517 1
* 27 554
+ 14519 4736
+ 2044 14520
+ 14521 647
+ 14522 5
= 14518 14523
imp 14524 48
imp 14513 14525
imp 14526 48
+ 815 715
+ 14528 41
+ 824 706
+ 14530 45
= 14529 14531
+ 686 809
+ 14533 715
+ 14534 70
+ 694 801
+ 14536 706
+ 14537 72
= 14535 14538
imp 14539 48
imp 14532 14540
imp 14541 48
imp 14542 48
imp 14527 14543
imp 14544 48
imp 14545 48
all 14546
imp 14547 48
imp 14548 48
all 14549
imp 14550 48
imp 14551 48
all 14552
imp 14553 48
imp 14554 48
all 14555
imp 14556 48
* 14401 14422
* 14398 14418
+ 14558 14559
* 14406 14435
* 14410 14429
+ 14561 14562
+ 14560 14563
* 13725 14564
* 14398 14422
* 14401 14418
+ 14566 14567
* 14410 14435
* 14406 14429
+ 14569 14570
+ 14568 14571
* 13721 14572
+ 14565 14573
* 14401 14435
* 14398 14429
+ 14575 14576
* 14410 14422
* 14406 14418
+ 14578 14579
+ 14577 14580
+ 14581 14563
* 13739 14582
* 14398 14435
* 14401 14429
+ 14584 14585
* 14406 14422
* 14410 14418
+ 14587 14588
+ 14586 14589
+ 14590 14571
* 13731 14591
+ 14583 14592
+ 14574 14593
+ 14594 8690
* 13721 14564
* 13725 14572
+ 14596 14597
* 13731 14582
* 13739 14591
+ 14599 14600
+ 14598 14601
+ 14602 8688
= 14595 14603
* 13725 14582
* 13721 14591
+ 14605 14606
* 13731 14564
* 13739 14572
+ 14608 14609
+ 14607 14610
+ 14611 14593
+ 14612 8697
* 13721 14582
* 13725 14591
+ 14614 14615
* 13739 14564
* 13731 14572
+ 14617 14618
+ 14616 14619
+ 14620 14601
+ 14621 8694
= 14613 14622
imp 14623 48
imp 14604 14624
imp 14625 48
+ 10002 2078
* 304 14627
+ 10015 2069
* 0 14629
+ 14628 14630
+ 2614 14364
+ 14632 10471
+ 14633 2078
* 0 14634
+ 13897 2600
+ 14636 10467
+ 14637 2069
* 304 14638
+ 14635 14639
+ 14631 14640
+ 13758 14641
* 0 14627
* 304 14629
+ 14643 14644
* 304 14634
* 0 14638
+ 14646 14647
+ 14645 14648
+ 13746 14649
= 14642 14650
+ 14648 14631
+ 14652 14640
+ 13781 14653
+ 14640 14645
+ 14655 14648
+ 13770 14656
= 14654 14657
imp 14658 48
imp 14651 14659
imp 14660 48
imp 14626 14661
imp 14557 14662
imp 14508 14663
imp 14455 14664
imp 14440 14665
imp 14415 14666
all 14667
+ 2504 7179
+ 1362 14669
+ 9269 14670
+ 2504 7175
+ 1332 14672
+ 9272 14673
= 14671 14674
+ 13634 2524
+ 14676 7179
+ 1459 14677
+ 9276 14678
+ 13634 2533
+ 14680 7175
+ 1352 14681
+ 9279 14682
= 14679 14683
imp 14684 48
imp 14675 14685
imp 14686 48
+ 9725 14112
+ 2533 7175
+ 1362 14689
+ 14688 14690
+ 9728 14118
+ 2524 7179
+ 1332 14693
+ 14692 14694
= 14691 14695
+ 14112 9728
+ 14697 14112
+ 7179 2533
+ 14699 7175
+ 1459 14700
+ 14698 14701
+ 14118 9725
+ 14703 14118
+ 7175 2524
+ 14705 7179
+ 1352 14706
+ 14704 14707
= 14702 14708
imp 14709 48
imp 14696 14710
imp 14711 48
+ 9750 14154
+ 14713 1405
+ 9750 14150
+ 14715 1375
= 14714 14716
+ 14141 9746
+ 14718 14154
+ 14719 967
+ 14141 9742
+ 14721 14150
+ 14722 1395
= 14720 14723
imp 14724 48
imp 14717 14725
imp 14726 48
+ 1462 1474
+ 14728 14168
+ 14729 20
+ 1493 1489
+ 14731 14162
+ 14732 17
= 14730 14733
+ 1481 14461
+ 1484 14463
+ 14735 14736
+ 14737 14168
+ 14738 1
* 1461 1384
+ 1467 14740
* 1384 1461
+ 14742 1466
+ 14741 14743
+ 14744 14162
+ 14745 5
= 14739 14746
imp 14747 48
imp 14734 14748
imp 14749 48
+ 1511 1528
+ 14751 14206
+ 14752 973
+ 1503 1519
+ 14754 14201
+ 14755 969
= 14753 14756
+ 1532 1505
+ 14191 14758
+ 14759 14206
+ 14760 920
+ 1523 1513
+ 14195 14762
+ 14763 14201
+ 14764 972
= 14761 14765
imp 14766 48
imp 14757 14767
imp 14768 48
imp 14769 48
imp 14750 14770
imp 14771 48
imp 14772 48
all 14773
imp 14774 48
imp 14775 48
all 14776
imp 14777 48
imp 14778 48
all 14779
imp 14780 48
imp 14781 48
all 14782
imp 14783 48
+ 9764 4737
+ 14785 20
+ 9761 4732
+ 14787 17
= 14786 14788
+ 778 14514
+ 13826 14790
+ 14791 4737
+ 14792 1
* 36 528
+ 14794 760
+ 13835 14795
+ 14796 4732
+ 14797 5
= 14793 14798
imp 14799 48
imp 14789 14800
imp 14801 48
+ 9790 4773
+ 14803 65
+ 9794 4768
+ 14805 27
= 14804 14806
+ 4758 9786
+ 14808 4773
+ 14809 70
+ 4762 9783
+ 14811 4768
+ 14812 72
= 14810 14813
imp 14814 48
imp 14807 14815
imp 14816 48
imp 14817 48
imp 14802 14818
imp 14819 48
imp 14820 48
all 14821
imp 14822 48
imp 14823 48
all 14824
imp 14825 48
imp 14826 48
all 14827
imp 14828 48
imp 14829 48
all 14830
imp 14831 48
* 14673 14694
* 14670 14690
+ 14833 14834
* 14678 14707
* 14682 14701
+ 14836 14837
+ 14835 14838
* 13642 14839
* 14670 14694
* 14673 14690
+ 14841 14842
* 14682 14707
* 14678 14701
+ 14844 14845
+ 14843 14846
* 13636 14847
+ 14840 14848
* 14673 14707
* 14670 14701
+ 14850 14851
* 14682 14694
* 14678 14690
+ 14853 14854
+ 14852 14855
+ 14856 14838
* 13657 14857
* 14670 14707
* 14673 14701
+ 14859 14860
* 14678 14694
* 14682 14690
+ 14862 14863
+ 14861 14864
+ 14865 14846
* 13649 14866
+ 14858 14867
+ 14849 14868
+ 14869 8431
* 13636 14839
* 13642 14847
+ 14871 14872
* 13649 14857
* 13657 14866
+ 14874 14875
+ 14873 14876
+ 14877 8427
= 14870 14878
* 13642 14857
* 13636 14866
+ 14880 14881
* 13649 14839
* 13657 14847
+ 14883 14884
+ 14882 14885
+ 14886 14868
+ 14887 8442
* 13636 14857
* 13642 14866
+ 14889 14890
* 13657 14839
* 13649 14847
+ 14892 14893
+ 14891 14894
+ 14895 14876
+ 14896 8437
= 14888 14897
imp 14898 48
imp 14879 14899
imp 14900 48
+ 9837 2649
+ 2067 14364
+ 14902 14903
* 304 14904
+ 9850 2632
+ 13897 2077
+ 14906 14907
* 0 14908
+ 14905 14909
+ 10046 2059
+ 2601 14911
+ 14912 14903
* 0 14913
+ 10589 13802
+ 2616 14915
+ 14916 14907
* 304 14917
+ 14914 14918
+ 14910 14919
+ 13675 14920
* 0 14904
* 304 14908
+ 14922 14923
* 304 14913
* 0 14917
+ 14925 14926
+ 14924 14927
+ 13664 14928
= 14921 14929
+ 14927 14910
+ 14931 14919
+ 13698 14932
+ 14919 14924
+ 14934 14927
+ 13687 14935
= 14933 14936
imp 14937 48
imp 14930 14938
imp 14939 48
imp 14901 14940
imp 14832 14941
imp 14784 14942
imp 14727 14943
imp 14712 14944
imp 14687 14945
all 14946
all 14947
+ 1508 969
+ 1516 967
= 14949 14950
+ 1526 972
+ 1535 973
= 14952 14953
imp 14954 48
imp 14951 14955
imp 14956 48
imp 14957 48
imp 1501 14958
imp 14959 48
imp 14960 48
all 14961
imp 14962 48
imp 14963 48
all 14964
imp 14965 48
imp 14966 48
all 14967
imp 14968 48
imp 14969 48
all 14970
imp 14971 48
* 9940 9959
* 9937 9956
+ 14973 14974
* 9945 9968
* 9949 9964
+ 14976 14977
+ 14975 14978
* 5658 14979
* 9937 9959
* 9940 9956
+ 14981 14982
* 9949 9968
* 9945 9964
+ 14984 14985
+ 14983 14986
* 5648 14987
+ 14980 14988
* 9940 9968
* 9937 9964
+ 14990 14991
* 9949 9959
* 9945 9956
+ 14993 14994
+ 14992 14995
+ 14996 14978
* 5685 14997
* 9937 9968
* 9940 9964
+ 14999 15000
* 9945 9959
* 9949 9956
+ 15002 15003
+ 15001 15004
+ 15005 14986
* 5671 15006
+ 14998 15007
+ 14989 15008
+ 15009 1340
* 5648 14979
* 5658 14987
+ 15011 15012
* 5671 14997
* 5685 15006
+ 15014 15015
+ 15013 15016
+ 15017 1331
= 15010 15018
* 5658 14997
* 5648 15006
+ 15020 15021
* 5671 14979
* 5685 14987
+ 15023 15024
+ 15022 15025
+ 15026 15008
+ 15027 1361
* 5648 14997
* 5658 15006
+ 15029 15030
* 5685 14979
* 5671 14987
+ 15032 15033
+ 15031 15034
+ 15035 15016
+ 15036 1351
= 15028 15037
imp 15038 48
imp 15019 15039
imp 15040 48
+ 2877 14636
* 304 15042
+ 2871 14632
* 0 15044
+ 15043 15045
+ 2860 13929
+ 15047 14636
* 0 15048
+ 2865 13933
+ 15050 14632
* 304 15051
+ 15049 15052
+ 15046 15053
+ 5704 15054
* 0 15042
* 304 15044
+ 15056 15057
* 304 15048
* 0 15051
+ 15059 15060
+ 15058 15061
+ 5696 15062
= 15055 15063
+ 15061 15046
+ 15065 15053
+ 5723 15066
+ 15053 15058
+ 15068 15061
+ 5714 15069
= 15067 15070
imp 15071 48
imp 15064 15072
imp 15073 48
imp 15041 15074
imp 873 15075
imp 14972 15076
imp 9991 15077
imp 9973 15078
imp 9954 15079
all 15080
all 15081
all 15082
+ 9530 375
+ 9294 15084
+ 15085 1384
+ 540 1822
+ 9294 15087
+ 15088 1464
= 15086 15089
+ 540 375
+ 15091 9290
+ 15092 15084
+ 15093 1405
+ 15091 9286
+ 15095 15087
+ 15096 1375
= 15094 15097
imp 15098 48
imp 15090 15099
imp 15100 48
* 1352 1352
+ 15102 1460
+ 15103 14731
+ 15104 20
* 1459 1352
+ 15106 1585
+ 15107 14728
+ 15108 17
= 15105 15109
+ 1577 1480
* 1461 1352
+ 15112 1483
+ 15111 15113
+ 15114 14731
+ 15115 1
+ 1472 1559
* 1465 1352
+ 15118 1471
+ 15117 15119
+ 15120 14728
+ 15121 5
= 15116 15122
imp 15123 48
imp 15110 15124
imp 15125 48
* 17 1352
+ 15127 1510
+ 15128 14762
+ 15129 967
* 20 1352
+ 15131 1502
+ 15132 14758
+ 15133 1395
= 15130 15134
* 5 1352
+ 15136 1531
+ 14751 15137
+ 15138 14762
+ 15139 973
* 1 1352
+ 15141 1522
+ 14754 15142
+ 15143 14758
+ 15144 969
= 15140 15145
imp 15146 48
imp 15135 15147
imp 15148 48
imp 15149 48
imp 15126 15150
imp 15151 48
imp 15152 48
all 15153
imp 15154 48
imp 15155 48
all 15156
imp 15157 48
imp 15158 48
all 15159
imp 15160 48
imp 15161 48
all 15162
imp 15163 48
+ 4892 2031
+ 9313 15165
+ 15166 20
+ 758 657
+ 9309 15168
+ 15169 17
= 15167 15170
+ 5676 2040
* 41 538
+ 9550 15173
+ 15172 15174
+ 15175 15165
+ 15176 1
* 931 41
+ 766 15178
* 41 931
+ 15180 765
+ 15179 15181
+ 15182 15168
+ 15183 5
= 15177 15184
imp 15185 48
imp 15171 15186
imp 15187 48
+ 817 688
+ 9342 15189
+ 15190 65
+ 826 696
+ 9347 15192
+ 15193 67
= 15191 15194
+ 805 702
+ 15196 9338
+ 15197 15189
+ 15198 70
+ 797 711
+ 15200 9334
+ 15201 15192
+ 15202 72
= 15199 15203
imp 15204 48
imp 15195 15205
imp 15206 48
imp 15207 48
imp 15188 15208
imp 15209 48
imp 15210 48
all 15211
imp 15212 48
imp 15213 48
all 15214
imp 15215 48
imp 15216 48
all 15217
imp 15218 48
imp 15219 48
all 15220
imp 15221 48
* 2546 2565
* 2543 2562
+ 15223 15224
* 2551 2574
* 2555 2570
+ 15226 15227
+ 15225 15228
* 2518 15229
* 2543 2565
* 2546 2562
+ 15231 15232
* 2555 2574
* 2551 2570
+ 15234 15235
+ 15233 15236
* 2506 15237
+ 15230 15238
* 2546 2574
* 2543 2570
+ 15240 15241
* 2555 2565
* 2551 2562
+ 15243 15244
+ 15242 15245
+ 15246 15228
* 2528 15247
* 2543 2574
* 2546 2570
+ 15249 15250
* 2551 2565
* 2555 2562
+ 15252 15253
+ 15251 15254
+ 15255 15236
* 2536 15256
+ 15248 15257
+ 15239 15258
+ 7973 8425
+ 15259 15260
* 2506 15229
* 2518 15237
+ 15262 15263
* 2536 15247
* 2528 15256
+ 15265 15266
+ 15264 15267
+ 7968 8429
+ 15268 15269
= 15261 15270
* 2518 15247
* 2506 15256
+ 15272 15273
* 2536 15229
* 2528 15237
+ 15275 15276
+ 15274 15277
+ 15278 15258
* 1395 930
+ 1335 15280
+ 15281 7986
+ 15282 8425
+ 15279 15283
* 2506 15247
* 2518 15256
+ 15285 15286
* 2528 15229
* 2536 15237
+ 15288 15289
+ 15287 15290
+ 15291 15267
+ 7979 1344
+ 15293 7981
+ 15294 8429
+ 15292 15295
= 15284 15296
imp 15297 48
imp 15271 15298
imp 15299 48
* 304 2617
* 0 2602
+ 15301 15302
* 0 2652
* 304 2635
+ 15304 15305
+ 15303 15306
+ 10115 15307
* 0 2617
* 304 2602
+ 15309 15310
* 304 2652
* 0 2635
+ 15312 15313
+ 15311 15314
+ 10130 15315
= 15308 15316
+ 15314 15303
+ 15318 15306
+ 10147 15319
+ 15306 15311
+ 15321 15314
+ 10158 15322
= 15320 15323
imp 15324 48
imp 15317 15325
imp 15326 48
imp 15300 15327
imp 15222 15328
imp 15164 15329
imp 15101 15330
imp 9741 15331
imp 9724 15332
all 15333
all 15334
all 15335
all 15336
+ 9134 1819
+ 15338 1464
+ 9134 1823
+ 15340 1465
= 15339 15341
+ 415 9130
+ 15343 1819
+ 15344 1375
+ 415 9126
+ 15346 1823
+ 15347 1384
= 15345 15348
imp 15349 48
imp 15342 15350
imp 15351 48
* 1362 1362
+ 15353 15102
+ 15354 1473
+ 15355 20
* 1352 1362
* 1362 1352
+ 15357 15358
+ 15359 1463
+ 15360 17
= 15356 15361
* 1459 1362
+ 15363 15112
+ 1578 15364
+ 15365 1473
+ 15366 1
* 1461 1362
+ 15368 15106
+ 1587 15369
+ 15370 1463
+ 15371 5
= 15367 15372
imp 15373 48
imp 15362 15374
imp 15375 48
* 17 1362
+ 15377 15131
+ 15378 1533
+ 15379 1395
* 20 1362
+ 15381 15127
+ 15382 1524
+ 15383 1405
= 15380 15384
* 5 1362
+ 15386 15141
+ 1504 15387
+ 15388 1533
+ 15389 969
* 1 1362
+ 15391 15136
+ 1512 15392
+ 15393 1524
+ 15394 967
= 15390 15395
imp 15396 48
imp 15385 15397
imp 15398 48
imp 15399 48
imp 15376 15400
imp 15401 48
imp 15402 48
all 15403
imp 15404 48
imp 15405 48
all 15406
imp 15407 48
imp 15408 48
all 15409
imp 15410 48
imp 15411 48
all 15412
imp 15413 48
+ 1179 650
+ 15415 20
+ 1171 658
+ 15417 17
= 15416 15418
* 928 45
+ 15420 15178
* 45 928
+ 15422 15180
+ 15421 15423
+ 15424 650
+ 15425 1
* 928 41
+ 13833 15427
* 41 928
* 45 931
+ 15429 15430
+ 15428 15431
+ 15432 658
+ 15433 5
= 15426 15434
imp 15435 48
imp 15419 15436
imp 15437 48
+ 1224 689
+ 15439 65
+ 1233 697
+ 15441 67
= 15440 15442
+ 703 1218
+ 15444 689
+ 15445 70
+ 712 1210
+ 15447 697
+ 15448 72
= 15446 15449
imp 15450 48
imp 15443 15451
imp 15452 48
imp 15453 48
imp 15438 15454
imp 15455 48
imp 15456 48
all 15457
imp 15458 48
imp 15459 48
all 15460
imp 15461 48
imp 15462 48
all 15463
imp 15464 48
imp 15465 48
all 15466
imp 15467 48
* 2815 2834
* 2812 2831
+ 15469 15470
* 2820 2843
* 2824 2839
+ 15472 15473
+ 15471 15474
* 2793 15475
* 2812 2834
* 2815 2831
+ 15477 15478
* 2824 2843
* 2820 2839
+ 15480 15481
+ 15479 15482
* 2787 15483
+ 15476 15484
* 2815 2843
* 2812 2839
+ 15486 15487
* 2824 2834
* 2820 2831
+ 15489 15490
+ 15488 15491
+ 15492 15474
* 2800 15493
* 2812 2843
* 2815 2839
+ 15495 15496
* 2820 2834
* 2824 2831
+ 15498 15499
+ 15497 15500
+ 15501 15482
* 2805 15502
+ 15494 15503
+ 15485 15504
+ 7776 1327
+ 15505 15506
* 2787 15475
* 2793 15483
+ 15508 15509
* 2805 15493
* 2800 15502
+ 15511 15512
+ 15510 15513
+ 7769 1336
+ 15514 15515
= 15507 15516
* 2793 15493
* 2787 15502
+ 15518 15519
* 2805 15475
* 2800 15483
+ 15521 15522
+ 15520 15523
+ 15524 15504
* 1405 923
+ 7972 15526
+ 15527 999
+ 15528 1327
+ 15525 15529
* 2787 15493
* 2793 15502
+ 15531 15532
* 2800 15475
* 2805 15483
+ 15534 15535
+ 15533 15536
+ 15537 15513
* 1405 920
+ 15539 7979
+ 15540 990
+ 15541 1336
+ 15538 15542
= 15530 15543
imp 15544 48
imp 15517 15545
imp 15546 48
* 304 2866
* 0 2861
+ 15548 15549
* 0 2879
* 304 2873
+ 15551 15552
+ 15550 15553
+ 10174 15554
* 0 2866
* 304 2861
+ 15556 15557
* 304 2879
* 0 2873
+ 15559 15560
+ 15558 15561
+ 10189 15562
= 15555 15563
+ 15561 15550
+ 15565 15553
+ 10206 15566
+ 15553 15558
+ 15568 15561
+ 10217 15569
= 15567 15570
imp 15571 48
imp 15564 15572
imp 15573 48
imp 15547 15574
imp 15468 15575
imp 15414 15576
imp 15352 15577
imp 9526 15578
imp 9511 15579
all 15580
all 15581
all 15582
all 15583
all 15584
+ 1759 372
+ 15586 1819
+ 15587 1465
+ 15586 1823
+ 15589 1461
= 15588 15590
+ 1759 1827
+ 415 15592
+ 15593 1819
+ 15594 1384
+ 8865 372
+ 415 15596
+ 15597 1823
+ 15598 1464
= 15595 15599
imp 15600 48
imp 15591 15601
imp 15602 48
* 1332 1332
+ 15604 15353
+ 15605 15107
+ 15606 20
* 1362 1332
* 1332 1362
+ 15608 15609
+ 15610 15103
+ 15611 17
= 15607 15612
* 1332 1352
+ 15614 1576
* 1352 1332
+ 15616 15363
+ 15615 15617
+ 15618 15107
+ 15619 1
+ 15358 1564
* 1459 1332
+ 15622 15357
+ 15621 15623
+ 15624 15103
+ 15625 5
= 15620 15626
imp 15627 48
imp 15613 15628
imp 15629 48
* 17 1332
+ 15631 15381
+ 15632 15142
+ 15633 1405
* 20 1332
+ 15635 15377
+ 15636 15137
+ 15637 1375
= 15634 15638
* 5 1332
+ 15640 15391
+ 15128 15641
+ 15642 15142
+ 15643 967
* 1 1332
+ 15645 15386
+ 15132 15646
+ 15647 15137
+ 15648 1395
= 15644 15649
imp 15650 48
imp 15639 15651
imp 15652 48
imp 15653 48
imp 15630 15654
imp 15655 48
imp 15656 48
all 15657
imp 15658 48
imp 15659 48
all 15660
imp 15661 48
imp 15662 48
all 15663
imp 15664 48
imp 15665 48
all 15666
imp 15667 48
+ 1167 646
+ 15669 650
+ 15670 20
* 27 924
* 924 27
+ 15672 15673
+ 15674 658
+ 15675 17
= 15671 15676
* 924 45
+ 15678 663
* 45 924
+ 15680 666
+ 15679 15681
+ 15682 650
+ 15683 1
+ 671 8889
+ 8888 675
+ 15685 15686
+ 15687 658
+ 15688 5
= 15684 15689
imp 15690 48
imp 15677 15691
imp 15692 48
+ 1214 685
+ 15694 689
+ 15695 65
+ 1206 693
+ 15697 697
+ 15698 67
= 15696 15699
+ 1235 705
+ 703 15701
+ 15702 689
+ 15703 70
+ 1226 714
+ 712 15705
+ 15706 697
+ 15707 72
= 15704 15708
imp 15709 48
imp 15700 15710
imp 15711 48
imp 15712 48
imp 15693 15713
imp 15714 48
imp 15715 48
all 15716
imp 15717 48
imp 15718 48
all 15719
imp 15720 48
imp 15721 48
all 15722
imp 15723 48
imp 15724 48
all 15725
imp 15726 48
* 2991 3010
* 2988 3007
+ 15728 15729
* 2996 3019
* 3000 3015
+ 15731 15732
+ 15730 15733
* 2971 15734
* 2988 3010
* 2991 3007
+ 15736 15737
* 3000 3019
* 2996 3015
+ 15739 15740
+ 15738 15741
* 2965 15742
+ 15735 15743
* 2991 3019
* 2988 3015
+ 15745 15746
* 3000 3010
* 2996 3007
+ 15748 15749
+ 15747 15750
+ 15751 15733
* 2977 15752
* 2988 3019
* 2991 3015
+ 15754 15755
* 2996 3010
* 3000 3007
+ 15757 15758
+ 15756 15759
+ 15760 15741
* 2981 15761
+ 15753 15762
+ 15744 15763
* 1375 973
+ 7564 15765
+ 15766 7968
+ 15764 15767
* 2965 15734
* 2971 15742
+ 15769 15770
* 2981 15752
* 2977 15761
+ 15772 15773
+ 15771 15774
+ 7558 7767
+ 15776 7973
+ 15775 15777
= 15768 15778
* 2971 15752
* 2965 15761
+ 15780 15781
* 2981 15734
* 2977 15742
+ 15783 15784
+ 15782 15785
+ 15786 15763
* 1375 920
+ 7775 15788
+ 980 7774
+ 15789 15790
+ 15791 7968
+ 15787 15792
* 2965 15752
* 2971 15761
+ 15794 15795
* 2977 15734
* 2981 15742
+ 15797 15798
+ 15796 15799
+ 15800 15774
* 1375 972
+ 15802 15539
+ 7572 988
+ 15803 15804
+ 15805 7973
+ 15801 15806
= 15793 15807
imp 15808 48
imp 15779 15809
imp 15810 48
* 304 3040
* 0 3036
+ 15812 15813
* 0 3051
* 304 3046
+ 15815 15816
+ 15814 15817
+ 10234 15818
* 0 3040
* 304 3036
+ 15820 15821
* 304 3051
* 0 3046
+ 15823 15824
+ 15822 15825
+ 10249 15826
= 15819 15827
+ 15825 15814
+ 15829 15817
+ 10266 15830
+ 15817 15822
+ 15832 15825
+ 10277 15833
= 15831 15834
imp 15835 48
imp 15828 15836
imp 15837 48
imp 15811 15838
imp 15727 15839
imp 15668 15840
imp 15603 15841
imp 9284 15842
imp 9267 15843
all 15844
all 15845
all 15846
all 15847
all 15848
all 15849
* 1341 1341
+ 15851 15604
+ 15852 15359
+ 15853 20
* 1332 1341
* 1341 1332
+ 15855 15856
+ 15857 15354
+ 15858 17
= 15854 15859
* 1341 1362
+ 15861 15614
* 1362 1341
+ 15863 15616
+ 15862 15864
+ 15865 15359
+ 15866 1
* 1341 1352
+ 15609 15868
* 1352 1341
+ 15870 15608
+ 15869 15871
+ 15872 15354
+ 15873 5
= 15867 15874
imp 15875 48
imp 15860 15876
imp 15877 48
* 17 1341
+ 15879 15635
+ 15880 15392
+ 15881 1375
* 20 1341
+ 15883 15631
+ 15884 15387
+ 15885 1384
= 15882 15886
* 5 1341
+ 15888 15645
+ 15378 15889
+ 15890 15392
+ 15891 1395
* 1 1341
+ 15893 15640
+ 15382 15894
+ 15895 15387
+ 15896 1405
= 15892 15897
imp 15898 48
imp 15887 15899
imp 15900 48
imp 15901 48
imp 15878 15902
imp 15903 48
imp 15904 48
all 15905
imp 15906 48
imp 15907 48
all 15908
imp 15909 48
imp 15910 48
all 15911
imp 15912 48
imp 15913 48
all 15914
imp 15915 48
* 3163 3182
* 3160 3179
+ 15917 15918
* 3168 3191
* 3172 3187
+ 15920 15921
+ 15919 15922
* 3143 15923
* 3160 3182
* 3163 3179
+ 15925 15926
* 3172 3191
* 3168 3187
+ 15928 15929
+ 15927 15930
* 3137 15931
+ 15924 15932
* 3163 3191
* 3160 3187
+ 15934 15935
* 3172 3182
* 3168 3179
+ 15937 15938
+ 15936 15939
+ 15940 15922
* 3149 15941
* 3160 3191
* 3163 3187
+ 15943 15944
* 3168 3182
* 3172 3179
+ 15946 15947
+ 15945 15948
+ 15949 15930
* 3153 15950
+ 15942 15951
+ 15933 15952
* 1375 967
* 1384 969
+ 15954 15955
+ 15956 7769
+ 15953 15957
* 3137 15923
* 3143 15931
+ 15959 15960
* 3153 15941
* 3149 15950
+ 15962 15963
+ 15961 15964
* 1384 967
+ 15966 7558
+ 15967 7776
+ 15965 15968
= 15958 15969
* 3143 15941
* 3137 15950
+ 15971 15972
* 3153 15923
* 3149 15931
+ 15974 15975
+ 15973 15976
+ 15977 15952
* 1384 972
+ 15765 15979
* 1395 967
+ 15981 7564
+ 15980 15982
+ 15983 7769
+ 15978 15984
* 3137 15941
* 3143 15950
+ 15986 15987
* 3149 15923
* 3153 15931
+ 15989 15990
+ 15988 15991
+ 15992 15964
* 1384 973
+ 15994 15802
* 1405 967
+ 15996 7572
+ 15995 15997
+ 15998 7776
+ 15993 15999
= 15985 16000
imp 16001 48
imp 15970 16002
imp 16003 48
imp 16004 10345
imp 737 16005
imp 15916 16006
imp 3205 16007
imp 9123 16008
imp 9108 16009
all 16010
all 16011
all 16012
all 16013
all 16014
all 16015
all 16016
+ 2418 547
+ 8327 16018
+ 16019 3381
+ 2434 533
+ 8331 16021
+ 16022 3384
= 16020 16023
+ 16018 8331
+ 16025 16018
+ 16026 3389
+ 16021 8327
+ 16028 16021
+ 16029 3393
= 16027 16030
imp 16031 48
imp 16024 16032
imp 16033 48
* 2513 2513
+ 16035 15851
+ 16036 15610
+ 16037 20
* 1341 2513
* 2513 1341
+ 16039 16040
+ 16041 15605
+ 16042 17
= 16038 16043
* 2513 1332
+ 16045 15861
* 1332 2513
+ 16047 15863
+ 16046 16048
+ 16049 15610
+ 16050 1
* 2513 1362
+ 15856 16052
* 1362 2513
+ 16054 15855
+ 16053 16055
+ 16056 15605
+ 16057 5
= 16051 16058
imp 16059 48
imp 16044 16060
imp 16061 48
* 17 2513
+ 16063 15883
+ 16064 15646
+ 16065 1384
* 20 2513
+ 16067 15879
+ 16068 15641
+ 16069 1464
= 16066 16070
* 5 2513
+ 16072 15893
+ 15632 16073
+ 16074 15646
+ 16075 1405
* 1 2513
+ 16077 15888
+ 15636 16078
+ 16079 15641
+ 16080 1375
= 16076 16081
imp 16082 48
imp 16071 16083
imp 16084 48
imp 16085 48
imp 16062 16086
imp 16087 48
imp 16088 48
all 16089
imp 16090 48
imp 16091 48
all 16092
imp 16093 48
imp 16094 48
all 16095
imp 16096 48
imp 16097 48
all 16098
imp 16099 48
* 3365 3384
* 3362 3381
+ 16101 16102
* 3370 3393
* 3374 3389
+ 16104 16105
+ 16103 16106
* 3345 16107
* 3362 3384
* 3365 3381
+ 16109 16110
* 3374 3393
* 3370 3389
+ 16112 16113
+ 16111 16114
* 3339 16115
+ 16108 16116
* 3365 3393
* 3362 3389
+ 16118 16119
* 3374 3384
* 3370 3381
+ 16121 16122
+ 16120 16123
+ 16124 16106
* 3351 16125
* 3362 3393
* 3365 3389
+ 16127 16128
* 3370 3384
* 3374 3381
+ 16130 16131
+ 16129 16132
+ 16133 16114
* 3355 16134
+ 16126 16135
+ 16117 16136
* 1464 967
+ 1868 16138
+ 16139 15776
+ 16137 16140
* 3339 16107
* 3345 16115
+ 16142 16143
* 3355 16125
* 3351 16134
+ 16145 16146
+ 16144 16147
* 1464 1395
+ 16149 15966
+ 16150 15766
+ 16148 16151
= 16141 16152
* 3345 16125
* 3339 16134
+ 16154 16155
* 3355 16107
* 3351 16115
+ 16157 16158
+ 16156 16159
+ 16160 16136
* 1464 973
+ 15955 16162
+ 1845 15954
+ 16163 16164
+ 16165 15776
+ 16161 16166
* 3339 16125
* 3345 16134
+ 16168 16169
* 3351 16107
* 3355 16115
+ 16171 16172
+ 16170 16173
+ 16174 16147
* 1464 969
+ 16176 15994
+ 1859 15996
+ 16177 16178
+ 16179 15766
+ 16175 16180
= 16167 16181
imp 16182 48
imp 16153 16183
imp 16184 48
+ 958 8380
+ 8430 16186
* 3345 16187
+ 925 8646
+ 8426 16189
* 3339 16190
+ 16188 16191
* 920 41
+ 1391 16193
+ 16194 8962
+ 16195 16186
* 3351 16196
* 972 41
+ 937 16198
+ 16199 8967
+ 16200 16189
* 3355 16201
+ 16197 16202
+ 16192 16203
+ 16204 10377
* 3339 16187
* 3345 16190
+ 16206 16207
* 3355 16196
* 3351 16201
+ 16209 16210
+ 16208 16211
+ 16212 10392
= 16205 16213
* 3345 16196
* 3339 16201
+ 16215 16216
* 3355 16187
* 3351 16190
+ 16218 16219
+ 16217 16220
+ 16221 16203
+ 16222 10404
* 3339 16196
* 3345 16201
+ 16224 16225
* 3351 16187
* 3355 16190
+ 16227 16228
+ 16226 16229
+ 16230 16211
+ 16231 10415
= 16223 16232
imp 16233 48
imp 16214 16234
imp 16235 48
imp 16185 16236
imp 737 16237
imp 16100 16238
imp 3407 16239
imp 16034 16240
imp 8846 16241
all 16242
all 16243
all 16244
all 16245
all 16246
all 16247
all 16248
all 16249
+ 2201 548
+ 16251 3553
+ 2210 556
+ 16253 3556
= 16252 16254
+ 548 2210
+ 16256 548
+ 16257 3561
+ 556 2201
+ 16259 556
+ 16260 3565
= 16258 16261
imp 16262 48
imp 16255 16263
imp 16264 48
* 2789 2789
+ 16266 16035
+ 16267 15857
+ 16268 20
* 2513 2789
* 2789 2513
+ 16270 16271
+ 16272 15852
+ 16273 17
= 16269 16274
* 2789 1341
+ 16276 16045
* 1341 2789
+ 16278 16047
+ 16277 16279
+ 16280 15857
+ 16281 1
* 2789 1332
+ 16040 16283
* 1332 2789
+ 16285 16039
+ 16284 16286
+ 16287 15852
+ 16288 5
= 16282 16289
imp 16290 48
imp 16275 16291
imp 16292 48
* 17 2789
+ 16294 16067
+ 16295 15894
+ 16296 1464
* 20 2789
+ 16298 16063
+ 16299 15889
+ 16300 1465
= 16297 16301
* 5 2789
+ 16303 16077
+ 15880 16304
+ 16305 15894
+ 16306 1375
* 1 2789
+ 16308 16072
+ 15884 16309
+ 16310 15889
+ 16311 1384
= 16307 16312
imp 16313 48
imp 16302 16314
imp 16315 48
imp 16316 48
imp 16293 16317
imp 16318 48
imp 16319 48
all 16320
imp 16321 48
imp 16322 48
all 16323
imp 16324 48
imp 16325 48
all 16326
imp 16327 48
imp 16328 48
all 16329
imp 16330 48
* 3537 3556
* 3534 3553
+ 16332 16333
* 3542 3565
* 3546 3561
+ 16335 16336
+ 16334 16337
* 3517 16338
* 3534 3556
* 3537 3553
+ 16340 16341
* 3546 3565
* 3542 3561
+ 16343 16344
+ 16342 16345
* 3511 16346
+ 16339 16347
* 3537 3565
* 3534 3561
+ 16349 16350
* 3546 3556
* 3542 3553
+ 16352 16353
+ 16351 16354
+ 16355 16337
* 3523 16356
* 3534 3565
* 3537 3561
+ 16358 16359
* 3542 3556
* 3546 3553
+ 16361 16362
+ 16360 16363
+ 16364 16345
* 3527 16365
+ 16357 16366
+ 16348 16367
* 1465 1395
+ 14180 16369
+ 16370 15967
+ 16368 16371
* 3511 16338
* 3517 16346
+ 16373 16374
* 3527 16356
* 3523 16365
+ 16376 16377
+ 16375 16378
* 1465 1405
+ 16380 16149
+ 16381 15956
+ 16379 16382
= 16372 16383
* 3517 16356
* 3511 16365
+ 16385 16386
* 3527 16338
* 3523 16346
+ 16388 16389
+ 16387 16390
+ 16391 16367
* 1465 969
+ 16138 16393
+ 16394 1869
+ 16395 15967
+ 16392 16396
* 3511 16356
* 3517 16365
+ 16398 16399
* 3523 16338
* 3527 16346
+ 16401 16402
+ 16400 16403
+ 16404 16378
* 1465 967
+ 16406 16176
+ 16407 1860
+ 16408 15956
+ 16405 16409
= 16397 16410
imp 16411 48
imp 16384 16412
imp 16413 48
+ 8373 16193
+ 1339 16415
* 3517 16416
* 920 45
+ 16418 8380
+ 1330 16419
* 3511 16420
+ 16417 16421
* 973 45
+ 16423 16198
+ 16424 1083
+ 16425 16415
* 3523 16426
* 972 45
+ 16428 7974
+ 16429 1092
+ 16430 16419
* 3527 16431
+ 16427 16432
+ 16422 16433
+ 16434 10489
* 3511 16416
* 3517 16420
+ 16436 16437
* 3527 16426
* 3523 16431
+ 16439 16440
+ 16438 16441
+ 16442 10504
= 16435 16443
* 3517 16426
* 3511 16431
+ 16445 16446
* 3527 16416
* 3523 16420
+ 16448 16449
+ 16447 16450
+ 16451 16433
+ 16452 10516
* 3511 16426
* 3517 16431
+ 16454 16455
* 3523 16416
* 3527 16420
+ 16457 16458
+ 16456 16459
+ 16460 16441
+ 16461 10527
= 16453 16462
imp 16463 48
imp 16444 16464
imp 16465 48
imp 16414 16466
imp 737 16467
imp 16331 16468
imp 3579 16469
imp 16265 16470
imp 8596 16471
all 16472
all 16473
all 16474
all 16475
all 16476
all 16477
all 16478
all 16479
all 16480
+ 2192 530
+ 16482 548
+ 16483 3725
+ 2178 540
+ 16485 556
+ 16486 3728
= 16484 16487
+ 548 16485
+ 16489 548
+ 16490 3733
+ 556 16482
+ 16492 556
+ 16493 3737
= 16491 16494
imp 16495 48
imp 16488 16496
imp 16497 48
* 2967 2967
+ 16499 16266
+ 16500 16041
+ 16501 20
* 2789 2967
* 2967 2789
+ 16503 16504
+ 16505 16036
+ 16506 17
= 16502 16507
* 2967 2513
+ 16509 16276
* 2513 2967
+ 16511 16278
+ 16510 16512
+ 16513 16041
+ 16514 1
* 2967 1341
+ 16271 16516
* 1341 2967
+ 16518 16270
+ 16517 16519
+ 16520 16036
+ 16521 5
= 16515 16522
imp 16523 48
imp 16508 16524
imp 16525 48
* 17 2967
+ 16527 16298
+ 16528 16078
+ 16529 1465
* 20 2967
+ 16531 16294
+ 16532 16073
+ 16533 1461
= 16530 16534
* 5 2967
+ 16536 16308
+ 16064 16537
+ 16538 16078
+ 16539 1384
* 1 2967
+ 16541 16303
+ 16068 16542
+ 16543 16073
+ 16544 1464
= 16540 16545
imp 16546 48
imp 16535 16547
imp 16548 48
imp 16549 48
imp 16526 16550
imp 16551 48
imp 16552 48
all 16553
imp 16554 48
imp 16555 48
all 16556
imp 16557 48
imp 16558 48
all 16559
imp 16560 48
imp 16561 48
all 16562
imp 16563 48
* 3709 3728
* 3706 3725
+ 16565 16566
* 3714 3737
* 3718 3733
+ 16568 16569
+ 16567 16570
* 3689 16571
* 3706 3728
* 3709 3725
+ 16573 16574
* 3718 3737
* 3714 3733
+ 16576 16577
+ 16575 16578
* 3683 16579
+ 16572 16580
* 3709 3737
* 3706 3733
+ 16582 16583
* 3718 3728
* 3714 3725
+ 16585 16586
+ 16584 16587
+ 16588 16570
* 3695 16589
* 3706 3737
* 3709 3733
+ 16591 16592
* 3714 3728
* 3718 3725
+ 16594 16595
+ 16593 16596
+ 16597 16578
* 3699 16598
+ 16590 16599
+ 16581 16600
* 1461 1405
+ 14468 16602
+ 16603 16150
+ 16601 16604
* 3683 16571
* 3689 16579
+ 16606 16607
* 3699 16589
* 3695 16598
+ 16609 16610
+ 16608 16611
* 1461 1375
+ 16613 16380
+ 16614 16139
+ 16612 16615
= 16605 16616
* 3689 16589
* 3683 16598
+ 16618 16619
* 3699 16571
* 3695 16579
+ 16621 16622
+ 16620 16623
+ 16624 16600
* 1461 967
+ 16369 16626
+ 16627 14181
+ 16628 16150
+ 16625 16629
* 3683 16589
* 3689 16598
+ 16631 16632
* 3695 16571
* 3699 16579
+ 16634 16635
+ 16633 16636
+ 16637 16611
* 1461 1395
+ 16639 16406
+ 16640 14174
+ 16641 16139
+ 16638 16642
= 16630 16643
imp 16644 48
imp 16617 16645
imp 16646 48
* 973 27
+ 1326 16648
+ 16418 16198
+ 16649 16650
* 3689 16651
* 969 27
+ 1358 16653
+ 16428 16193
+ 16654 16655
* 3683 16656
+ 16652 16657
+ 7770 7974
* 920 27
+ 1348 16660
+ 16659 16661
+ 16662 16650
* 3695 16663
+ 16423 7777
* 972 27
+ 1073 16666
+ 16665 16667
+ 16668 16655
* 3699 16669
+ 16664 16670
+ 16658 16671
+ 16672 10607
* 3683 16651
* 3689 16656
+ 16674 16675
* 3699 16663
* 3695 16669
+ 16677 16678
+ 16676 16679
+ 16680 10622
= 16673 16681
* 3689 16663
* 3683 16669
+ 16683 16684
* 3699 16651
* 3695 16656
+ 16686 16687
+ 16685 16688
+ 16689 16671
+ 16690 10634
* 3683 16663
* 3689 16669
+ 16692 16693
* 3695 16651
* 3699 16656
+ 16695 16696
+ 16694 16697
+ 16698 16679
+ 16699 10645
= 16691 16700
imp 16701 48
imp 16682 16702
imp 16703 48
imp 16647 16704
imp 737 16705
imp 16564 16706
imp 3751 16707
imp 16498 16708
imp 8325 16709
all 16710
all 16711
all 16712
all 16713
all 16714
all 16715
all 16716
all 16717
all 16718
all 16719
* 3139 3139
+ 16721 16499
+ 16722 16272
+ 16723 20
* 2967 3139
* 3139 2967
+ 16725 16726
+ 16727 16267
+ 16728 17
= 16724 16729
* 3139 2789
+ 16731 16509
* 2789 3139
+ 16733 16511
+ 16732 16734
+ 16735 16272
+ 16736 1
* 3139 2513
+ 16504 16738
* 2513 3139
+ 16740 16503
+ 16739 16741
+ 16742 16267
+ 16743 5
= 16737 16744
imp 16745 48
imp 16730 16746
imp 16747 48
* 17 3139
+ 16749 16531
+ 16750 16309
+ 16751 1461
* 20 3139
+ 16753 16527
+ 16754 16304
+ 16755 1459
= 16752 16756
* 5 3139
+ 16758 16541
+ 16295 16759
+ 16760 16309
+ 16761 1464
* 1 3139
+ 16763 16536
+ 16299 16764
+ 16765 16304
+ 16766 1465
= 16762 16767
imp 16768 48
imp 16757 16769
imp 16770 48
imp 16771 48
imp 16748 16772
imp 16773 48
imp 16774 48
all 16775
imp 16776 48
imp 16777 48
all 16778
imp 16779 48
imp 16780 48
all 16781
imp 16782 48
imp 16783 48
all 16784
imp 16785 48
* 3881 3900
* 3878 3897
+ 16787 16788
* 3886 3909
* 3890 3905
+ 16790 16791
+ 16789 16792
* 3861 16793
* 3878 3900
* 3881 3897
+ 16795 16796
* 3890 3909
* 3886 3905
+ 16798 16799
+ 16797 16800
* 3855 16801
+ 16794 16802
* 3881 3909
* 3878 3905
+ 16804 16805
* 3890 3900
* 3886 3897
+ 16807 16808
+ 16806 16809
+ 16810 16792
* 3867 16811
* 3878 3909
* 3881 3905
+ 16813 16814
* 3886 3900
* 3890 3897
+ 16816 16817
+ 16815 16818
+ 16819 16800
* 3871 16820
+ 16812 16821
+ 16803 16822
* 1459 1375
+ 14740 16824
+ 16825 16381
+ 16823 16826
* 3855 16793
* 3861 16801
+ 16828 16829
* 3871 16811
* 3867 16820
+ 16831 16832
+ 16830 16833
* 1459 1384
+ 16835 16613
+ 16836 16370
+ 16834 16837
= 16827 16838
* 3861 16811
* 3855 16820
+ 16840 16841
* 3871 16793
* 3867 16801
+ 16843 16844
+ 16842 16845
+ 16846 16822
* 1459 1395
+ 16602 16848
+ 16849 14469
+ 16850 16381
+ 16847 16851
* 3855 16811
* 3861 16820
+ 16853 16854
* 3867 16793
* 3871 16801
+ 16856 16857
+ 16855 16858
+ 16859 16833
* 1459 1405
+ 16861 16639
+ 16862 14462
+ 16863 16370
+ 16860 16864
= 16852 16865
imp 16866 48
imp 16839 16867
imp 16868 48
* 967 36
+ 16870 16653
+ 16871 16429
* 3861 16872
* 969 36
+ 16874 7573
+ 16875 16424
* 3855 16876
+ 16873 16877
* 973 36
+ 16879 16666
+ 7778 16880
+ 16881 16429
* 3867 16882
* 972 36
+ 16884 16648
+ 7771 16885
+ 16886 16424
* 3871 16887
+ 16883 16888
+ 16878 16889
+ 16890 10711
* 3855 16872
* 3861 16876
+ 16892 16893
* 3871 16882
* 3867 16887
+ 16895 16896
+ 16894 16897
+ 16898 10726
= 16891 16899
* 3861 16882
* 3855 16887
+ 16901 16902
* 3871 16872
* 3867 16876
+ 16904 16905
+ 16903 16906
+ 16907 16889
+ 16908 10738
* 3855 16882
* 3861 16887
+ 16910 16911
* 3867 16872
* 3871 16876
+ 16913 16914
+ 16912 16915
+ 16916 16897
+ 16917 10749
= 16909 16918
imp 16919 48
imp 16900 16920
imp 16921 48
imp 16869 16922
imp 737 16923
imp 16786 16924
imp 3923 16925
imp 3914 16926
imp 8148 16927
all 16928
all 16929
all 16930
all 16931
all 16932
all 16933
all 16934
all 16935
all 16936
all 16937
all 16938
+ 7539 1746
+ 7520 16940
+ 16941 4070
+ 7543 1762
+ 7525 16943
+ 16944 4073
= 16942 16945
+ 16940 7525
+ 16947 16940
+ 16948 4078
+ 16943 7520
+ 16950 16943
+ 16951 4082
= 16949 16952
imp 16953 48
imp 16946 16954
imp 16955 48
* 3341 3341
+ 16957 16721
+ 16958 16505
+ 16959 20
* 3139 3341
* 3341 3139
+ 16961 16962
+ 16963 16500
+ 16964 17
= 16960 16965
* 3341 2967
+ 16967 16731
* 2967 3341
+ 16969 16733
+ 16968 16970
+ 16971 16505
+ 16972 1
* 3341 2789
+ 16726 16974
* 2789 3341
+ 16976 16725
+ 16975 16977
+ 16978 16500
+ 16979 5
= 16973 16980
imp 16981 48
imp 16966 16982
imp 16983 48
* 17 3341
+ 16985 16753
+ 16986 16542
+ 16987 1459
* 20 3341
+ 16989 16749
+ 16990 16537
+ 16991 1352
= 16988 16992
* 5 3341
+ 16994 16763
+ 16528 16995
+ 16996 16542
+ 16997 1465
* 1 3341
+ 16999 16758
+ 16532 17000
+ 17001 16537
+ 17002 1461
= 16998 17003
imp 17004 48
imp 16993 17005
imp 17006 48
imp 17007 48
imp 16984 17008
imp 17009 48
imp 17010 48
all 17011
imp 17012 48
imp 17013 48
all 17014
imp 17015 48
imp 17016 48
all 17017
imp 17018 48
imp 17019 48
all 17020
imp 17021 48
* 4073 4092
* 4070 4089
+ 17023 17024
* 4078 4101
* 4082 4097
+ 17026 17027
+ 17025 17028
* 4053 17029
* 4070 4092
* 4073 4089
+ 17031 17032
* 4082 4101
* 4078 4097
+ 17034 17035
+ 17033 17036
* 4047 17037
+ 17030 17038
* 4073 4101
* 4070 4097
+ 17040 17041
* 4082 4092
* 4078 4089
+ 17043 17044
+ 17042 17045
+ 17046 17028
* 4059 17047
* 4070 4101
* 4073 4097
+ 17049 17050
* 4078 4092
* 4082 4089
+ 17052 17053
+ 17051 17054
+ 17055 17036
* 4063 17056
+ 17048 17057
+ 17039 17058
* 1352 1384
+ 1490 17060
+ 17061 16614
+ 17059 17062
* 4047 17029
* 4053 17037
+ 17064 17065
* 4063 17047
* 4059 17056
+ 17067 17068
+ 17066 17069
+ 1568 16835
+ 17071 16603
+ 17070 17072
= 17063 17073
* 4053 17047
* 4047 17056
+ 17075 17076
* 4063 17029
* 4059 17037
+ 17078 17079
+ 17077 17080
+ 17081 17058
* 1352 1405
+ 16824 17083
+ 17084 14741
+ 17085 16614
+ 17082 17086
* 4047 17047
* 4053 17056
+ 17088 17089
* 4059 17029
* 4063 17037
+ 17091 17092
+ 17090 17093
+ 17094 17069
* 1352 1375
+ 17096 16861
+ 17097 14735
+ 17098 16603
+ 17095 17099
= 17087 17100
imp 17101 48
imp 17074 17102
imp 17103 48
+ 7381 7573
+ 2016 7777
+ 17105 17106
* 4053 17107
+ 16870 7375
+ 7770 2025
+ 17109 17110
* 4047 17111
+ 17108 17112
+ 16874 2034
+ 7567 17114
+ 17115 17106
* 4059 17116
+ 2042 16653
+ 7561 17118
+ 17119 17110
* 4063 17120
+ 17117 17121
+ 17113 17122
+ 17123 10832
* 4047 17107
* 4053 17111
+ 17125 17126
* 4063 17116
* 4059 17120
+ 17128 17129
+ 17127 17130
+ 17131 10847
= 17124 17132
* 4053 17116
* 4047 17120
+ 17134 17135
* 4063 17107
* 4059 17111
+ 17137 17138
+ 17136 17139
+ 17140 17122
+ 17141 10859
* 4047 17116
* 4053 17120
+ 17143 17144
* 4059 17107
* 4063 17111
+ 17146 17147
+ 17145 17148
+ 17149 17130
+ 17150 10870
= 17142 17151
imp 17152 48
imp 17133 17153
imp 17154 48
imp 17104 17155
imp 737 17156
imp 17022 17157
imp 4115 17158
imp 4106 17159
imp 16956 17160
all 17161
all 17162
all 17163
all 17164
all 17165
all 17166
all 17167
all 17168
all 17169
all 17170
all 17171
all 17172
+ 1767 1747
+ 17174 4242
+ 1754 1763
+ 17176 4245
= 17175 17177
+ 1747 1754
+ 17179 1747
+ 17180 4250
+ 1763 1767
+ 17182 1763
+ 17183 4254
= 17181 17184
imp 17185 48
imp 17178 17186
imp 17187 48
* 3513 3513
+ 17189 16957
+ 17190 16727
+ 17191 20
* 3341 3513
* 3513 3341
+ 17193 17194
+ 17195 16722
+ 17196 17
= 17192 17197
* 3513 3139
+ 17199 16967
* 3139 3513
+ 17201 16969
+ 17200 17202
+ 17203 16727
+ 17204 1
* 3513 2967
+ 16962 17206
* 2967 3513
+ 17208 16961
+ 17207 17209
+ 17210 16722
+ 17211 5
= 17205 17212
imp 17213 48
imp 17198 17214
imp 17215 48
* 17 3513
+ 17217 16989
+ 17218 16764
+ 17219 1352
* 20 3513
+ 17221 16985
+ 17222 16759
+ 17223 1362
= 17220 17224
* 5 3513
+ 17226 16999
+ 16750 17227
+ 17228 16764
+ 17229 1461
* 1 3513
+ 17231 16994
+ 16754 17232
+ 17233 16759
+ 17234 1459
= 17230 17235
imp 17236 48
imp 17225 17237
imp 17238 48
imp 17239 48
imp 17216 17240
imp 17241 48
imp 17242 48
all 17243
imp 17244 48
imp 17245 48
all 17246
imp 17247 48
imp 17248 48
all 17249
imp 17250 48
imp 17251 48
all 17252
imp 17253 48
* 4245 4264
* 4242 4261
+ 17255 17256
* 4250 4273
* 4254 4269
+ 17258 17259
+ 17257 17260
* 4225 17261
* 4242 4264
* 4245 4261
+ 17263 17264
* 4254 4273
* 4250 4269
+ 17266 17267
+ 17265 17268
* 4219 17269
+ 17262 17270
* 4245 4273
* 4242 4269
+ 17272 17273
* 4254 4264
* 4250 4261
+ 17275 17276
+ 17274 17277
+ 17278 17260
* 4231 17279
* 4242 4273
* 4245 4269
+ 17281 17282
* 4250 4264
* 4254 4261
+ 17284 17285
+ 17283 17286
+ 17287 17268
* 4235 17288
+ 17280 17289
+ 17271 17290
+ 1561 16836
+ 17291 17292
* 4219 17261
* 4225 17269
+ 17294 17295
* 4235 17279
* 4231 17288
+ 17297 17298
+ 17296 17299
+ 1569 16825
+ 17300 17301
= 17293 17302
* 4225 17279
* 4219 17288
+ 17304 17305
* 4235 17261
* 4231 17269
+ 17307 17308
+ 17306 17309
+ 17310 17290
* 1362 1375
+ 17060 17312
+ 17313 1491
+ 17314 16836
+ 17311 17315
* 4219 17279
* 4225 17288
+ 17317 17318
* 4231 17261
* 4235 17269
+ 17320 17321
+ 17319 17322
+ 17323 17299
* 1362 1384
+ 17325 17096
+ 17326 1482
+ 17327 16825
+ 17324 17328
= 17316 17329
imp 17330 48
imp 17303 17331
imp 17332 48
+ 7376 2018
* 4225 17334
+ 7383 2026
* 4219 17336
+ 17335 17337
+ 7369 2035
+ 17339 2018
* 4231 17340
+ 7363 2044
+ 17342 2026
* 4235 17343
+ 17341 17344
+ 17338 17345
+ 17346 10952
* 4219 17334
* 4225 17336
+ 17348 17349
* 4235 17340
* 4231 17343
+ 17351 17352
+ 17350 17353
+ 17354 10967
= 17347 17355
* 4225 17340
* 4219 17343
+ 17357 17358
* 4235 17334
* 4231 17336
+ 17360 17361
+ 17359 17362
+ 17363 17345
+ 17364 10979
* 4219 17340
* 4225 17343
+ 17366 17367
* 4231 17334
* 4235 17336
+ 17369 17370
+ 17368 17371
+ 17372 17353
+ 17373 10990
= 17365 17374
imp 17375 48
imp 17356 17376
imp 17377 48
imp 17333 17378
imp 737 17379
imp 17254 17380
imp 4287 17381
imp 4278 17382
imp 17188 17383
all 17384
all 17385
all 17386
all 17387
all 17388
all 17389
all 17390
all 17391
all 17392
all 17393
all 17394
all 17395
all 17396
+ 1750 1743
+ 17398 1747
+ 17399 4414
+ 1775 1759
+ 17401 1763
+ 17402 4417
= 17400 17403
+ 1747 17401
+ 17405 1747
+ 17406 4422
+ 1763 17398
+ 17408 1763
+ 17409 4426
= 17407 17410
imp 17411 48
imp 17404 17412
imp 17413 48
* 3685 3685
+ 17415 17189
+ 17416 16963
+ 17417 20
* 3513 3685
* 3685 3513
+ 17419 17420
+ 17421 16958
+ 17422 17
= 17418 17423
* 3685 3341
+ 17425 17199
* 3341 3685
+ 17427 17201
+ 17426 17428
+ 17429 16963
+ 17430 1
* 3685 3139
+ 17194 17432
* 3139 3685
+ 17434 17193
+ 17433 17435
+ 17436 16958
+ 17437 5
= 17431 17438
imp 17439 48
imp 17424 17440
imp 17441 48
* 17 3685
+ 17443 17221
+ 17444 17000
+ 17445 1362
* 20 3685
+ 17447 17217
+ 17448 16995
+ 17449 1332
= 17446 17450
* 5 3685
+ 17452 17231
+ 16986 17453
+ 17454 17000
+ 17455 1459
* 1 3685
+ 17457 17226
+ 16990 17458
+ 17459 16995
+ 17460 1352
= 17456 17461
imp 17462 48
imp 17451 17463
imp 17464 48
imp 17465 48
imp 17442 17466
imp 17467 48
imp 17468 48
all 17469
imp 17470 48
imp 17471 48
all 17472
imp 17473 48
imp 17474 48
all 17475
imp 17476 48
imp 17477 48
all 17478
imp 17479 48
* 4417 4436
* 4414 4433
+ 17481 17482
* 4422 4445
* 4426 4441
+ 17484 17485
+ 17483 17486
* 4397 17487
* 4414 4436
* 4417 4433
+ 17489 17490
* 4426 4445
* 4422 4441
+ 17492 17493
+ 17491 17494
* 4391 17495
+ 17488 17496
* 4417 4445
* 4414 4441
+ 17498 17499
* 4426 4436
* 4422 4433
+ 17501 17502
+ 17500 17503
+ 17504 17486
* 4403 17505
* 4414 4445
* 4417 4441
+ 17507 17508
* 4422 4436
* 4426 4433
+ 17510 17511
+ 17509 17512
+ 17513 17494
* 4407 17514
+ 17506 17515
+ 17497 17516
+ 1586 1582
+ 17518 17071
+ 17517 17519
* 4391 17487
* 4397 17495
+ 17521 17522
* 4407 17505
* 4403 17514
+ 17524 17525
+ 17523 17526
+ 1557 1567
+ 17528 17061
+ 17527 17529
= 17520 17530
* 4397 17505
* 4391 17514
+ 17532 17533
* 4407 17487
* 4403 17495
+ 17535 17536
+ 17534 17537
+ 17538 17516
* 1332 1384
+ 1560 17540
+ 17541 15117
+ 17542 17071
+ 17539 17543
* 4391 17505
* 4397 17514
+ 17545 17546
* 4403 17487
* 4407 17495
+ 17548 17549
+ 17547 17550
+ 17551 17526
+ 1574 17325
+ 17553 15111
+ 17554 17061
+ 17552 17555
= 17544 17556
imp 17557 48
imp 17531 17558
imp 17559 48
+ 7209 2014
+ 17561 2018
* 4397 17562
+ 2021 7216
+ 17564 2026
* 4391 17565
+ 17563 17566
+ 7202 2031
+ 17568 2035
+ 17569 2018
* 4403 17570
+ 2039 7196
+ 17572 2044
+ 17573 2026
* 4407 17574
+ 17571 17575
+ 17567 17576
+ 17577 11073
* 4391 17562
* 4397 17565
+ 17579 17580
* 4407 17570
* 4403 17574
+ 17582 17583
+ 17581 17584
+ 17585 11088
= 17578 17586
* 4397 17570
* 4391 17574
+ 17588 17589
* 4407 17562
* 4403 17565
+ 17591 17592
+ 17590 17593
+ 17594 17576
+ 17595 11100
* 4391 17570
* 4397 17574
+ 17597 17598
* 4403 17562
* 4407 17565
+ 17600 17601
+ 17599 17602
+ 17603 17584
+ 17604 11111
= 17596 17605
imp 17606 48
imp 17587 17607
imp 17608 48
imp 17560 17609
imp 737 17610
imp 17480 17611
imp 4459 17612
imp 4450 17613
imp 17414 17614
all 17615
all 17616
all 17617
all 17618
all 17619
all 17620
all 17621
all 17622
all 17623
all 17624
all 17625
all 17626
all 17627
all 17628
* 3857 3857
+ 17630 17415
+ 17631 17195
+ 17632 20
* 3685 3857
* 3857 3685
+ 17634 17635
+ 17636 17190
+ 17637 17
= 17633 17638
* 3857 3513
+ 17640 17425
* 3513 3857
+ 17642 17427
+ 17641 17643
+ 17644 17195
+ 17645 1
* 3857 3341
+ 17420 17647
* 3341 3857
+ 17649 17419
+ 17648 17650
+ 17651 17190
+ 17652 5
= 17646 17653
imp 17654 48
imp 17639 17655
imp 17656 48
* 17 3857
+ 17658 17447
+ 17659 17232
+ 17660 1332
* 20 3857
+ 17662 17443
+ 17663 17227
+ 17664 1341
= 17661 17665
* 5 3857
+ 17667 17457
+ 17218 17668
+ 17669 17232
+ 17670 1352
* 1 3857
+ 17672 17452
+ 17222 17673
+ 17674 17227
+ 17675 1362
= 17671 17676
imp 17677 48
imp 17666 17678
imp 17679 48
imp 17680 48
imp 17657 17681
imp 17682 48
imp 17683 48
all 17684
imp 17685 48
imp 17686 48
all 17687
imp 17688 48
imp 17689 48
all 17690
imp 17691 48
imp 17692 48
all 17693
imp 17694 48
* 4589 4608
* 4586 4605
+ 17696 17697
* 4594 4617
* 4598 4613
+ 17699 17700
+ 17698 17701
* 4569 17702
* 4586 4608
* 4589 4605
+ 17704 17705
* 4598 4617
* 4594 4613
+ 17707 17708
+ 17706 17709
* 4563 17710
+ 17703 17711
* 4589 4617
* 4586 4613
+ 17713 17714
* 4598 4608
* 4594 4605
+ 17716 17717
+ 17715 17718
+ 17719 17701
* 4575 17720
* 4586 4617
* 4589 4613
+ 17722 17723
* 4594 4608
* 4598 4605
+ 17725 17726
+ 17724 17727
+ 17728 17709
* 4579 17729
+ 17721 17730
+ 17712 17731
+ 17732 1570
* 4563 17702
* 4569 17710
+ 17734 17735
* 4579 17720
* 4575 17729
+ 17737 17738
+ 17736 17739
+ 17740 1562
= 17733 17741
* 4569 17720
* 4563 17729
+ 17743 17744
* 4579 17702
* 4575 17710
+ 17746 17747
+ 17745 17748
+ 17749 17731
+ 17750 1589
* 4563 17720
* 4569 17729
+ 17752 17753
* 4575 17702
* 4579 17710
+ 17755 17756
+ 17754 17757
+ 17758 17739
+ 17759 1580
= 17751 17760
imp 17761 48
imp 17742 17762
imp 17763 48
* 4569 2019
* 4563 2027
+ 17765 17766
* 4575 2037
* 4579 2046
+ 17768 17769
+ 17767 17770
+ 17771 11181
* 4563 2019
* 4569 2027
+ 17773 17774
* 4579 2037
* 4575 2046
+ 17776 17777
+ 17775 17778
+ 17779 11196
= 17772 17780
* 4569 2037
* 4563 2046
+ 17782 17783
* 4579 2019
* 4575 2027
+ 17785 17786
+ 17784 17787
+ 17788 17770
+ 17789 11208
* 4563 2037
* 4569 2046
+ 17791 17792
* 4575 2019
* 4579 2027
+ 17794 17795
+ 17793 17796
+ 17797 17778
+ 17798 11219
= 17790 17799
imp 17800 48
imp 17781 17801
imp 17802 48
imp 17764 17803
imp 737 17804
imp 17695 17805
imp 4631 17806
imp 4622 17807
imp 4603 17808
all 17809
all 17810
all 17811
all 17812
all 17813
all 17814
all 17815
all 17816
all 17817
all 17818
all 17819
all 17820
all 17821
all 17822
all 17823
* 4049 4049
+ 17825 17630
+ 17826 17421
+ 17827 20
* 3857 4049
* 4049 3857
+ 17829 17830
+ 17831 17416
+ 17832 17
= 17828 17833
* 4049 3685
+ 17835 17640
* 3685 4049
+ 17837 17642
+ 17836 17838
+ 17839 17421
+ 17840 1
* 4049 3513
+ 17635 17842
* 3513 4049
+ 17844 17634
+ 17843 17845
+ 17846 17416
+ 17847 5
= 17841 17848
imp 17849 48
imp 17834 17850
imp 17851 48
* 17 4049
+ 17853 17662
+ 17854 17458
+ 17855 1341
* 20 4049
+ 17857 17658
+ 17858 17453
+ 17859 2513
= 17856 17860
* 5 4049
+ 17862 17672
+ 17444 17863
+ 17864 17458
+ 17865 927
* 1 4049
+ 17867 17667
+ 17448 17868
+ 17869 17453
+ 17870 1332
= 17866 17871
imp 17872 48
imp 17861 17873
imp 17874 48
imp 17875 48
imp 17852 17876
imp 17877 48
imp 17878 48
all 17879
imp 17880 48
imp 17881 48
all 17882
imp 17883 48
imp 17884 48
all 17885
imp 17886 48
imp 17887 48
all 17888
imp 17889 48
* 4986 5005
* 4983 5002
+ 17891 17892
* 4991 5014
* 4995 5010
+ 17894 17895
+ 17893 17896
* 4966 17897
* 4983 5005
* 4986 5002
+ 17899 17900
* 4995 5014
* 4991 5010
+ 17902 17903
+ 17901 17904
* 4960 17905
+ 17898 17906
* 4986 5014
* 4983 5010
+ 17908 17909
* 4995 5005
* 4991 5002
+ 17911 17912
+ 17910 17913
+ 17914 17896
* 4972 17915
* 4983 5014
* 4986 5010
+ 17917 17918
* 4991 5005
* 4995 5002
+ 17920 17921
+ 17919 17922
+ 17923 17904
* 4976 17924
+ 17916 17925
+ 17907 17926
* 2513 1459
+ 15868 17928
* 1362 931
+ 1557 17930
+ 17929 17931
+ 17927 17932
* 4960 17897
* 4966 17905
+ 17934 17935
* 4976 17915
* 4972 17924
+ 17937 17938
+ 17936 17939
* 2513 1352
+ 17941 1556
* 1332 931
+ 1586 17943
+ 17942 17944
+ 17940 17945
= 17933 17946
* 4966 17915
* 4960 17924
+ 17948 17949
* 4976 17897
* 4972 17905
+ 17951 17952
+ 17950 17953
+ 17954 17926
* 2513 931
+ 1565 17956
+ 17957 15621
+ 17958 17931
+ 17955 17959
* 4960 17915
* 4966 17924
+ 17961 17962
* 4972 17897
* 4976 17905
+ 17964 17965
+ 17963 17966
+ 17967 17939
* 2513 1461
* 1341 931
+ 17969 17970
+ 17971 15615
+ 17972 17944
+ 17968 17973
= 17960 17974
imp 17975 48
imp 17947 17976
imp 17977 48
* 4966 2019
* 4960 2027
+ 17979 17980
* 4972 2037
* 4976 2046
+ 17982 17983
+ 17981 17984
+ 17985 11277
* 4960 2019
* 4966 2027
+ 17987 17988
* 4976 2037
* 4972 2046
+ 17990 17991
+ 17989 17992
+ 17993 11292
= 17986 17994
* 4966 2037
* 4960 2046
+ 17996 17997
* 4976 2019
* 4972 2027
+ 17999 18000
+ 17998 18001
+ 18002 17984
+ 18003 11304
* 4960 2037
* 4966 2046
+ 18005 18006
* 4972 2019
* 4976 2027
+ 18008 18009
+ 18007 18010
+ 18011 17992
+ 18012 11315
= 18004 18013
imp 18014 48
imp 17995 18015
imp 18016 48
imp 17978 18017
imp 737 18018
imp 17890 18019
imp 5028 18020
imp 5019 18021
imp 5000 18022
all 18023
all 18024
all 18025
all 18026
all 18027
all 18028
all 18029
all 18030
all 18031
all 18032
all 18033
all 18034
all 18035
all 18036
all 18037
all 18038
* 4221 4221
+ 18040 17825
+ 18041 17636
+ 18042 20
* 4049 4221
* 4221 4049
+ 18044 18045
+ 18046 17631
+ 18047 17
= 18043 18048
* 4221 3857
+ 18050 17835
* 3857 4221
+ 18052 17837
+ 18051 18053
+ 18054 17636
+ 18055 1
* 4221 3685
+ 17830 18057
* 3685 4221
+ 18059 17829
+ 18058 18060
+ 18061 17631
+ 18062 5
= 18056 18063
imp 18064 48
imp 18049 18065
imp 18066 48
* 17 4221
+ 18068 17857
+ 18069 17673
+ 18070 2513
* 20 4221
+ 18072 17853
+ 18073 17668
+ 18074 2789
= 18071 18075
* 5 4221
+ 18077 17867
+ 17659 18078
+ 18079 17673
+ 18080 927
* 1 4221
+ 18082 17862
+ 17663 18083
+ 18084 17668
+ 18085 930
= 18081 18086
imp 18087 48
imp 18076 18088
imp 18089 48
imp 18090 48
imp 18067 18091
imp 18092 48
imp 18093 48
all 18094
imp 18095 48
imp 18096 48
all 18097
imp 18098 48
imp 18099 48
all 18100
imp 18101 48
imp 18102 48
all 18103
imp 18104 48
* 5158 5177
* 5155 5174
+ 18106 18107
* 5163 5186
* 5167 5182
+ 18109 18110
+ 18108 18111
* 5138 18112
* 5155 5177
* 5158 5174
+ 18114 18115
* 5167 5186
* 5163 5182
+ 18117 18118
+ 18116 18119
* 5132 18120
+ 18113 18121
* 5158 5186
* 5155 5182
+ 18123 18124
* 5167 5177
* 5163 5174
+ 18126 18127
+ 18125 18128
+ 18129 18111
* 5144 18130
* 5155 5186
* 5158 5182
+ 18132 18133
* 5163 5177
* 5167 5174
+ 18135 18136
+ 18134 18137
+ 18138 18119
* 5148 18139
+ 18131 18140
+ 18122 18141
* 2789 1352
+ 16052 18143
* 1341 928
+ 18145 17943
+ 18144 18146
+ 18142 18147
* 5132 18112
* 5138 18120
+ 18149 18150
* 5148 18130
* 5144 18139
+ 18152 18153
+ 18151 18154
* 2789 1362
+ 18156 17941
* 1332 928
+ 18158 17970
+ 18157 18159
+ 18155 18160
= 18148 18161
* 5138 18130
* 5132 18139
+ 18163 18164
* 5148 18112
* 5144 18120
+ 18166 18167
+ 18165 18168
+ 18169 18141
* 2513 928
* 2789 931
+ 18171 18172
+ 18173 15869
+ 18174 18146
+ 18170 18175
* 5132 18130
* 5138 18139
+ 18177 18178
* 5144 18112
* 5148 18120
+ 18180 18181
+ 18179 18182
+ 18183 18154
* 2789 928
+ 18185 17956
+ 18186 15862
+ 18187 18159
+ 18184 18188
= 18176 18189
imp 18190 48
imp 18162 18191
imp 18192 48
* 5138 2019
* 5132 2027
+ 18194 18195
* 5144 2037
* 5148 2046
+ 18197 18198
+ 18196 18199
+ 18200 11390
* 5132 2019
* 5138 2027
+ 18202 18203
* 5148 2037
* 5144 2046
+ 18205 18206
+ 18204 18207
+ 18208 11405
= 18201 18209
* 5138 2037
* 5132 2046
+ 18211 18212
* 5148 2019
* 5144 2027
+ 18214 18215
+ 18213 18216
+ 18217 18199
+ 18218 11417
* 5132 2037
* 5138 2046
+ 18220 18221
* 5144 2019
* 5148 2027
+ 18223 18224
+ 18222 18225
+ 18226 18207
+ 18227 11428
= 18219 18228
imp 18229 48
imp 18210 18230
imp 18231 48
imp 18193 18232
imp 737 18233
imp 18105 18234
imp 5200 18235
imp 5191 18236
imp 5172 18237
all 18238
all 18239
all 18240
all 18241
all 18242
all 18243
all 18244
all 18245
all 18246
all 18247
all 18248
all 18249
all 18250
all 18251
all 18252
all 18253
all 18254
* 4393 4393
+ 18256 18040
+ 18257 17831
+ 18258 20
* 4221 4393
* 4393 4221
+ 18260 18261
+ 18262 17826
+ 18263 17
= 18259 18264
* 4393 4049
+ 18266 18050
* 4049 4393
+ 18268 18052
+ 18267 18269
+ 18270 17831
+ 18271 1
* 4393 3857
+ 18045 18273
* 3857 4393
+ 18275 18044
+ 18274 18276
+ 18277 17826
+ 18278 5
= 18272 18279
imp 18280 48
imp 18265 18281
imp 18282 48
* 17 4393
+ 18284 18072
+ 18285 17868
+ 18286 923
* 20 4393
+ 18288 18068
+ 18289 17863
+ 18290 2967
= 18287 18291
* 5 4393
+ 18293 18082
+ 17854 18294
+ 18295 17868
+ 18296 927
* 1 4393
+ 18298 18077
+ 17858 18299
+ 18300 17863
+ 18301 930
= 18297 18302
imp 18303 48
imp 18292 18304
imp 18305 48
imp 18306 48
imp 18283 18307
imp 18308 48
imp 18309 48
all 18310
imp 18311 48
imp 18312 48
all 18313
imp 18314 48
imp 18315 48
all 18316
imp 18317 48
imp 18318 48
all 18319
imp 18320 48
* 5330 5349
* 5327 5346
+ 18322 18323
* 5335 5358
* 5339 5354
+ 18325 18326
+ 18324 18327
* 5310 18328
* 5327 5349
* 5330 5346
+ 18330 18331
* 5339 5358
* 5335 5354
+ 18333 18334
+ 18332 18335
* 5304 18336
+ 18329 18337
* 5330 5358
* 5327 5354
+ 18339 18340
* 5339 5349
* 5335 5346
+ 18342 18343
+ 18341 18344
+ 18345 18327
* 5316 18346
* 5327 5358
* 5330 5354
+ 18348 18349
* 5335 5349
* 5339 5346
+ 18351 18352
+ 18350 18353
+ 18354 18335
* 5320 18355
+ 18347 18356
+ 18338 18357
* 2967 924
+ 16283 18359
+ 18171 17970
+ 18360 18361
+ 18358 18362
* 5304 18328
* 5310 18336
+ 18364 18365
* 5320 18346
* 5316 18355
+ 18367 18368
+ 18366 18369
* 2967 1332
* 2789 924
+ 18371 18372
+ 18145 17956
+ 18373 18374
+ 18370 18375
= 18363 18376
* 5310 18346
* 5304 18355
+ 18378 18379
* 5320 18328
* 5316 18336
+ 18381 18382
+ 18380 18383
+ 18384 18357
* 2967 931
+ 18185 18386
* 2513 924
+ 15856 18388
+ 18387 18389
+ 18390 18361
+ 18385 18391
* 5304 18346
* 5310 18355
+ 18393 18394
* 5316 18328
* 5320 18336
+ 18396 18397
+ 18395 18398
+ 18399 18369
* 2967 928
+ 18401 18172
* 1341 924
+ 16045 18403
+ 18402 18404
+ 18405 18374
+ 18400 18406
= 18392 18407
imp 18408 48
imp 18377 18409
imp 18410 48
* 5310 2019
* 5304 2027
+ 18412 18413
* 5316 2037
* 5320 2046
+ 18415 18416
+ 18414 18417
+ 18418 11502
* 5304 2019
* 5310 2027
+ 18420 18421
* 5320 2037
* 5316 2046
+ 18423 18424
+ 18422 18425
+ 18426 11517
= 18419 18427
* 5310 2037
* 5304 2046
+ 18429 18430
* 5320 2019
* 5316 2027
+ 18432 18433
+ 18431 18434
+ 18435 18417
+ 18436 11529
* 5304 2037
* 5310 2046
+ 18438 18439
* 5316 2019
* 5320 2027
+ 18441 18442
+ 18440 18443
+ 18444 18425
+ 18445 11540
= 18437 18446
imp 18447 48
imp 18428 18448
imp 18449 48
imp 18411 18450
imp 737 18451
imp 18321 18452
imp 5372 18453
imp 5363 18454
imp 5344 18455
all 18456
all 18457
all 18458
all 18459
all 18460
all 18461
all 18462
all 18463
all 18464
all 18465
all 18466
all 18467
all 18468
all 18469
all 18470
all 18471
all 18472
all 18473
* 4565 4565
+ 18475 18256
+ 18476 18046
+ 18477 20
* 4393 4565
* 4565 4393
+ 18479 18480
+ 18481 18041
+ 18482 17
= 18478 18483
* 4565 4221
+ 18485 18266
* 4221 4565
+ 18487 18268
+ 18486 18488
+ 18489 18046
+ 18490 1
* 4565 4049
+ 18261 18492
* 4049 4565
+ 18494 18260
+ 18493 18495
+ 18496 18041
+ 18497 5
= 18491 18498
imp 18499 48
imp 18484 18500
imp 18501 48
* 17 4565
+ 18503 18288
+ 18504 18083
+ 18505 923
* 20 4565
+ 18507 18284
+ 18508 18078
+ 18509 920
= 18506 18510
* 5 4565
+ 18512 18298
+ 18069 18513
+ 18514 18083
+ 18515 927
* 1 4565
+ 18517 18293
+ 18073 18518
+ 18519 18078
+ 18520 930
= 18516 18521
imp 18522 48
imp 18511 18523
imp 18524 48
imp 18525 48
imp 18502 18526
imp 18527 48
imp 18528 48
all 18529
imp 18530 48
imp 18531 48
all 18532
imp 18533 48
imp 18534 48
all 18535
imp 18536 48
imp 18537 48
all 18538
imp 18539 48
* 5502 5521
* 5499 5518
+ 18541 18542
* 5507 5530
* 5511 5526
+ 18544 18545
+ 18543 18546
* 5482 18547
* 5499 5521
* 5502 5518
+ 18549 18550
* 5511 5530
* 5507 5526
+ 18552 18553
+ 18551 18554
* 5476 18555
+ 18548 18556
* 5502 5530
* 5499 5526
+ 18558 18559
* 5511 5521
* 5507 5518
+ 18561 18562
+ 18560 18563
+ 18564 18546
* 5488 18565
* 5499 5530
* 5502 5526
+ 18567 18568
* 5507 5521
* 5511 5518
+ 18570 18571
+ 18569 18572
+ 18573 18554
* 5492 18574
+ 18566 18575
+ 18557 18576
* 2967 921
* 3139 924
+ 18578 18579
+ 18580 18186
+ 18577 18581
* 5476 18547
* 5482 18555
+ 18583 18584
* 5492 18565
* 5488 18574
+ 18586 18587
+ 18585 18588
* 3139 921
+ 18590 18359
+ 18591 18173
+ 18589 18592
= 18582 18593
* 5482 18565
* 5476 18574
+ 18595 18596
* 5492 18547
* 5488 18555
+ 18598 18599
+ 18597 18600
+ 18601 18576
* 3139 931
+ 18401 18603
* 2513 921
+ 18605 18372
+ 18604 18606
+ 18607 18186
+ 18602 18608
* 5476 18565
* 5482 18574
+ 18610 18611
* 5488 18547
* 5492 18555
+ 18613 18614
+ 18612 18615
+ 18616 18588
* 3139 928
+ 18618 18386
* 2789 921
+ 18620 18388
+ 18619 18621
+ 18622 18173
+ 18617 18623
= 18609 18624
imp 18625 48
imp 18594 18626
imp 18627 48
* 5482 2019
* 5476 2027
+ 18629 18630
* 5488 2037
* 5492 2046
+ 18632 18633
+ 18631 18634
+ 18635 11607
* 5476 2019
* 5482 2027
+ 18637 18638
* 5492 2037
* 5488 2046
+ 18640 18641
+ 18639 18642
+ 18643 11622
= 18636 18644
* 5482 2037
* 5476 2046
+ 18646 18647
* 5492 2019
* 5488 2027
+ 18649 18650
+ 18648 18651
+ 18652 18634
+ 18653 11634
* 5476 2037
* 5482 2046
+ 18655 18656
* 5488 2019
* 5492 2027
+ 18658 18659
+ 18657 18660
+ 18661 18642
+ 18662 11645
= 18654 18663
imp 18664 48
imp 18645 18665
imp 18666 48
imp 18628 18667
imp 737 18668
imp 18540 18669
imp 5544 18670
imp 5535 18671
imp 5516 18672
all 18673
all 18674
all 18675
all 18676
all 18677
all 18678
all 18679
all 18680
all 18681
all 18682
all 18683
all 18684
all 18685
all 18686
all 18687
all 18688
all 18689
all 18690
all 18691
* 4962 4962
+ 18693 18475
+ 18694 18262
+ 18695 20
* 4565 4962
* 4962 4565
+ 18697 18698
+ 18699 18257
+ 18700 17
= 18696 18701
* 4962 4393
+ 18703 18485
* 4393 4962
+ 18705 18487
+ 18704 18706
+ 18707 18262
+ 18708 1
* 4962 4221
+ 18480 18710
* 4221 4962
+ 18712 18479
+ 18711 18713
+ 18714 18257
+ 18715 5
= 18709 18716
imp 18717 48
imp 18702 18718
imp 18719 48
* 17 4962
+ 18721 18507
+ 18722 18299
+ 18723 923
* 20 4962
+ 18725 18503
+ 18726 18294
+ 18727 920
= 18724 18728
* 5 4962
+ 18730 18517
+ 18285 18731
+ 18732 18299
+ 18733 927
* 1 4962
+ 18735 18512
+ 18289 18736
+ 18737 18294
+ 18738 930
= 18734 18739
imp 18740 48
imp 18729 18741
imp 18742 48
imp 18743 48
imp 18720 18744
imp 18745 48
imp 18746 48
all 18747
imp 18748 48
imp 18749 48
all 18750
imp 18751 48
imp 18752 48
all 18753
imp 18754 48
imp 18755 48
all 18756
imp 18757 48
* 5813 5832
* 5810 5829
+ 18759 18760
* 5818 5841
* 5822 5837
+ 18762 18763
+ 18761 18764
* 5793 18765
* 5810 5832
* 5813 5829
+ 18767 18768
* 5822 5841
* 5818 5837
+ 18770 18771
+ 18769 18772
* 5787 18773
+ 18766 18774
* 5813 5841
* 5810 5837
+ 18776 18777
* 5822 5832
* 5818 5829
+ 18779 18780
+ 18778 18781
+ 18782 18764
* 5799 18783
* 5810 5841
* 5813 5837
+ 18785 18786
* 5818 5832
* 5822 5829
+ 18788 18789
+ 18787 18790
+ 18791 18772
* 5803 18792
+ 18784 18793
+ 18775 18794
* 3341 924
+ 18590 18796
+ 18401 940
+ 18797 18798
+ 18795 18799
* 5787 18765
* 5793 18773
+ 18801 18802
* 5803 18783
* 5799 18792
+ 18804 18805
+ 18803 18806
* 3341 921
+ 18808 18579
+ 929 18386
+ 18809 18810
+ 18807 18811
= 18800 18812
* 5793 18783
* 5787 18792
+ 18814 18815
* 5803 18765
* 5799 18773
+ 18817 18818
+ 18816 18819
+ 18820 18794
* 3341 931
+ 18618 18822
+ 957 18359
+ 18823 18824
+ 18825 18798
+ 18821 18826
* 5787 18783
* 5793 18792
+ 18828 18829
* 5799 18765
* 5803 18773
+ 18831 18832
+ 18830 18833
+ 18834 18806
* 3341 928
+ 18836 18603
+ 18578 949
+ 18837 18838
+ 18839 18810
+ 18835 18840
= 18827 18841
imp 18842 48
imp 18813 18843
imp 18844 48
* 5793 2019
* 5787 2027
+ 18846 18847
* 5799 2037
* 5803 2046
+ 18849 18850
+ 18848 18851
+ 2053 5382
+ 5861 18853
* 304 18854
+ 5387 2062
+ 5857 18856
* 0 18857
+ 18855 18858
+ 5377 2071
+ 5871 18860
+ 18861 18853
* 0 18862
+ 2079 5373
+ 5866 18864
+ 18865 18856
* 304 18866
+ 18863 18867
+ 18859 18868
+ 18852 18869
* 5787 2019
* 5793 2027
+ 18871 18872
* 5803 2037
* 5799 2046
+ 18874 18875
+ 18873 18876
* 0 18854
* 304 18857
+ 18878 18879
* 304 18862
* 0 18866
+ 18881 18882
+ 18880 18883
+ 18877 18884
= 18870 18885
* 5793 2037
* 5787 2046
+ 18887 18888
* 5803 2019
* 5799 2027
+ 18890 18891
+ 18889 18892
+ 18893 18851
+ 18883 18859
+ 18895 18868
+ 18894 18896
* 5787 2037
* 5793 2046
+ 18898 18899
* 5799 2019
* 5803 2027
+ 18901 18902
+ 18900 18903
+ 18904 18876
+ 18868 18880
+ 18906 18883
+ 18905 18907
= 18897 18908
imp 18909 48
imp 18886 18910
imp 18911 48
imp 18845 18912
imp 737 18913
imp 18758 18914
imp 5855 18915
imp 5846 18916
imp 5827 18917
all 18918
all 18919
all 18920
all 18921
all 18922
all 18923
all 18924
all 18925
all 18926
all 18927
all 18928
all 18929
all 18930
all 18931
all 18932
all 18933
all 18934
all 18935
all 18936
all 18937
* 5134 5134
+ 18939 18693
+ 18940 18481
+ 18941 20
* 4962 5134
* 5134 4962
+ 18943 18944
+ 18945 18476
+ 18946 17
= 18942 18947
* 5134 4565
+ 18949 18703
* 4565 5134
+ 18951 18705
+ 18950 18952
+ 18953 18481
+ 18954 1
* 5134 4393
+ 18698 18956
* 4393 5134
+ 18958 18697
+ 18957 18959
+ 18960 18476
+ 18961 5
= 18955 18962
imp 18963 48
imp 18948 18964
imp 18965 48
* 17 5134
+ 18967 18725
+ 18968 18518
+ 18969 923
* 20 5134
+ 18971 18721
+ 18972 18513
+ 18973 920
= 18970 18974
* 5 5134
+ 18976 18735
+ 18504 18977
+ 18978 18518
+ 18979 927
* 1 5134
+ 18981 18730
+ 18508 18982
+ 18983 18513
+ 18984 930
= 18980 18985
imp 18986 48
imp 18975 18987
imp 18988 48
imp 18989 48
imp 18966 18990
imp 18991 48
imp 18992 48
all 18993
imp 18994 48
imp 18995 48
all 18996
imp 18997 48
imp 18998 48
all 18999
imp 19000 48
imp 19001 48
all 19002
imp 19003 48
* 5985 6004
* 5982 6001
+ 19005 19006
* 5990 6013
* 5994 6009
+ 19008 19009
+ 19007 19010
* 5965 19011
* 5982 6004
* 5985 6001
+ 19013 19014
* 5994 6013
* 5990 6009
+ 19016 19017
+ 19015 19018
* 5959 19019
+ 19012 19020
* 5985 6013
* 5982 6009
+ 19022 19023
* 5994 6004
* 5990 6001
+ 19025 19026
+ 19024 19027
+ 19028 19010
* 5971 19029
* 5982 6013
* 5985 6009
+ 19031 19032
* 5990 6004
* 5994 6001
+ 19034 19035
+ 19033 19036
+ 19037 19018
* 5975 19038
+ 19030 19039
+ 19021 19040
* 3513 924
+ 18808 19042
+ 19043 941
+ 19041 19044
* 5959 19011
* 5965 19019
+ 19046 19047
* 5975 19029
* 5971 19038
+ 19049 19050
+ 19048 19051
* 3513 921
+ 19053 18796
+ 19054 933
+ 19052 19055
= 19045 19056
* 5965 19029
* 5959 19038
+ 19058 19059
* 5975 19011
* 5971 19019
+ 19061 19062
+ 19060 19063
+ 19064 19040
* 3513 931
+ 18836 19066
+ 19067 959
+ 19068 941
+ 19065 19069
* 5959 19029
* 5965 19038
+ 19071 19072
* 5971 19011
* 5975 19019
+ 19074 19075
+ 19073 19076
+ 19077 19051
* 3513 928
+ 19079 18822
+ 19080 950
+ 19081 933
+ 19078 19082
= 19070 19083
imp 19084 48
imp 19057 19085
imp 19086 48
* 5965 2019
* 5959 2027
+ 19088 19089
* 5971 2037
* 5975 2046
+ 19091 19092
+ 19090 19093
+ 6033 2055
* 304 19095
+ 6029 2063
* 0 19097
+ 19096 19098
+ 6043 2072
+ 19100 2055
* 0 19101
+ 6038 2081
+ 19103 2063
* 304 19104
+ 19102 19105
+ 19099 19106
+ 19094 19107
* 5959 2019
* 5965 2027
+ 19109 19110
* 5975 2037
* 5971 2046
+ 19112 19113
+ 19111 19114
* 0 19095
* 304 19097
+ 19116 19117
* 304 19101
* 0 19104
+ 19119 19120
+ 19118 19121
+ 19115 19122
= 19108 19123
* 5965 2037
* 5959 2046
+ 19125 19126
* 5975 2019
* 5971 2027
+ 19128 19129
+ 19127 19130
+ 19131 19093
+ 19121 19099
+ 19133 19106
+ 19132 19134
* 5959 2037
* 5965 2046
+ 19136 19137
* 5971 2019
* 5975 2027
+ 19139 19140
+ 19138 19141
+ 19142 19114
+ 19106 19118
+ 19144 19121
+ 19143 19145
= 19135 19146
imp 19147 48
imp 19124 19148
imp 19149 48
imp 19087 19150
imp 737 19151
imp 19004 19152
imp 6027 19153
imp 6018 19154
imp 5999 19155
all 19156
all 19157
all 19158
all 19159
all 19160
all 19161
all 19162
all 19163
all 19164
all 19165
all 19166
all 19167
all 19168
all 19169
all 19170
all 19171
all 19172
all 19173
all 19174
all 19175
all 19176
* 5306 5306
+ 19178 18939
+ 19179 18699
+ 19180 20
* 5134 5306
* 5306 5134
+ 19182 19183
+ 19184 18694
+ 19185 17
= 19181 19186
* 5306 4962
+ 19188 18949
* 4962 5306
+ 19190 18951
+ 19189 19191
+ 19192 18699
+ 19193 1
* 5306 4565
+ 18944 19195
* 4565 5306
+ 19197 18943
+ 19196 19198
+ 19199 18694
+ 19200 5
= 19194 19201
imp 19202 48
imp 19187 19203
imp 19204 48
* 17 5306
+ 19206 18971
+ 19207 18736
+ 19208 923
* 20 5306
+ 19210 18967
+ 19211 18731
+ 19212 920
= 19209 19213
* 5 5306
+ 19215 18981
+ 18722 19216
+ 19217 18736
+ 19218 927
* 1 5306
+ 19220 18976
+ 18726 19221
+ 19222 18731
+ 19223 930
= 19219 19224
imp 19225 48
imp 19214 19226
imp 19227 48
imp 19228 48
imp 19205 19229
imp 19230 48
imp 19231 48
all 19232
imp 19233 48
imp 19234 48
all 19235
imp 19236 48
imp 19237 48
all 19238
imp 19239 48
imp 19240 48
all 19241
imp 19242 48
* 6157 6176
* 6154 6173
+ 19244 19245
* 6162 6185
* 6166 6181
+ 19247 19248
+ 19246 19249
* 6137 19250
* 6154 6176
* 6157 6173
+ 19252 19253
* 6166 6185
* 6162 6181
+ 19255 19256
+ 19254 19257
* 6131 19258
+ 19251 19259
* 6157 6185
* 6154 6181
+ 19261 19262
* 6166 6176
* 6162 6173
+ 19264 19265
+ 19263 19266
+ 19267 19249
* 6143 19268
* 6154 6185
* 6157 6181
+ 19270 19271
* 6162 6176
* 6166 6173
+ 19273 19274
+ 19272 19275
+ 19276 19257
* 6147 19277
+ 19269 19278
+ 19260 19279
* 3685 924
+ 936 19281
+ 19282 941
+ 19280 19283
* 6131 19250
* 6137 19258
+ 19285 19286
* 6147 19268
* 6143 19277
+ 19288 19289
+ 19287 19290
* 3685 921
+ 19292 925
+ 19293 933
+ 19291 19294
= 19284 19295
* 6137 19268
* 6131 19277
+ 19297 19298
* 6147 19250
* 6143 19258
+ 19300 19301
+ 19299 19302
+ 19303 19279
* 3685 931
+ 954 19305
+ 19306 959
+ 19307 941
+ 19304 19308
* 6131 19268
* 6137 19277
+ 19310 19311
* 6143 19250
* 6147 19258
+ 19313 19314
+ 19312 19315
+ 19316 19290
* 3685 928
+ 19318 946
+ 19319 950
+ 19320 933
+ 19317 19321
= 19309 19322
imp 19323 48
imp 19296 19324
imp 19325 48
* 6137 2019
* 6131 2027
+ 19327 19328
* 6143 2037
* 6147 2046
+ 19330 19331
+ 19329 19332
+ 6204 2051
+ 19334 2055
* 304 19335
+ 2058 6200
+ 19337 2063
* 0 19338
+ 19336 19339
+ 6214 2068
+ 19341 2072
+ 19342 2055
* 0 19343
+ 2076 6209
+ 19345 2081
+ 19346 2063
* 304 19347
+ 19344 19348
+ 19340 19349
+ 19333 19350
* 6131 2019
* 6137 2027
+ 19352 19353
* 6147 2037
* 6143 2046
+ 19355 19356
+ 19354 19357
* 0 19335
* 304 19338
+ 19359 19360
* 304 19343
* 0 19347
+ 19362 19363
+ 19361 19364
+ 19358 19365
= 19351 19366
* 6137 2037
* 6131 2046
+ 19368 19369
* 6147 2019
* 6143 2027
+ 19371 19372
+ 19370 19373
+ 19374 19332
+ 19364 19340
+ 19376 19349
+ 19375 19377
* 6131 2037
* 6137 2046
+ 19379 19380
* 6143 2019
* 6147 2027
+ 19382 19383
+ 19381 19384
+ 19385 19357
+ 19349 19361
+ 19387 19364
+ 19386 19388
= 19378 19389
imp 19390 48
imp 19367 19391
imp 19392 48
imp 19326 19393
imp 737 19394
imp 19243 19395
imp 6199 19396
imp 6190 19397
imp 6171 19398
all 19399
all 19400
all 19401
all 19402
all 19403
all 19404
all 19405
all 19406
all 19407
all 19408
all 19409
all 19410
all 19411
all 19412
all 19413
all 19414
all 19415
all 19416
all 19417
all 19418
all 19419
all 19420
* 5478 5478
+ 19422 19178
+ 19423 18945
+ 19424 20
* 5306 5478
* 5478 5306
+ 19426 19427
+ 19428 18940
+ 19429 17
= 19425 19430
* 5478 5134
+ 19432 19188
* 5134 5478
+ 19434 19190
+ 19433 19435
+ 19436 18945
+ 19437 1
* 5478 4962
+ 19183 19439
* 4962 5478
+ 19441 19182
+ 19440 19442
+ 19443 18940
+ 19444 5
= 19438 19445
imp 19446 48
imp 19431 19447
imp 19448 48
* 17 5478
+ 19450 19210
+ 19451 18982
+ 19452 923
* 20 5478
+ 19454 19206
+ 19455 18977
+ 19456 920
= 19453 19457
* 5 5478
+ 19459 19220
+ 18968 19460
+ 19461 18982
+ 19462 927
* 1 5478
+ 19464 19215
+ 18972 19465
+ 19466 18977
+ 19467 930
= 19463 19468
imp 19469 48
imp 19458 19470
imp 19471 48
imp 19472 48
imp 19449 19473
imp 19474 48
imp 19475 48
all 19476
imp 19477 48
imp 19478 48
all 19479
imp 19480 48
imp 19481 48
all 19482
imp 19483 48
imp 19484 48
all 19485
imp 19486 48
* 6329 6348
* 6326 6345
+ 19488 19489
* 6334 6357
* 6338 6353
+ 19491 19492
+ 19490 19493
* 6309 19494
* 6326 6348
* 6329 6345
+ 19496 19497
* 6338 6357
* 6334 6353
+ 19499 19500
+ 19498 19501
* 6303 19502
+ 19495 19503
* 6329 6357
* 6326 6353
+ 19505 19506
* 6338 6348
* 6334 6345
+ 19508 19509
+ 19507 19510
+ 19511 19493
* 6315 19512
* 6326 6357
* 6329 6353
+ 19514 19515
* 6334 6348
* 6338 6345
+ 19517 19518
+ 19516 19519
+ 19520 19501
* 6319 19521
+ 19513 19522
+ 19504 19523
+ 19524 942
* 6303 19494
* 6309 19502
+ 19526 19527
* 6319 19512
* 6315 19521
+ 19529 19530
+ 19528 19531
+ 19532 934
= 19525 19533
* 6309 19512
* 6303 19521
+ 19535 19536
* 6319 19494
* 6315 19502
+ 19538 19539
+ 19537 19540
+ 19541 19523
+ 19542 961
* 6303 19512
* 6309 19521
+ 19544 19545
* 6315 19494
* 6319 19502
+ 19547 19548
+ 19546 19549
+ 19550 19531
+ 19551 952
= 19543 19552
imp 19553 48
imp 19534 19554
imp 19555 48
* 6309 2019
* 6303 2027
+ 19557 19558
* 6315 2037
* 6319 2046
+ 19560 19561
+ 19559 19562
+ 19563 2086
* 6303 2019
* 6309 2027
+ 19565 19566
* 6319 2037
* 6315 2046
+ 19568 19569
+ 19567 19570
+ 19571 2101
= 19564 19572
* 6309 2037
* 6303 2046
+ 19574 19575
* 6319 2019
* 6315 2027
+ 19577 19578
+ 19576 19579
+ 19580 19562
+ 19581 2113
* 6303 2037
* 6309 2046
+ 19583 19584
* 6315 2019
* 6319 2027
+ 19586 19587
+ 19585 19588
+ 19589 19570
+ 19590 2124
= 19582 19591
imp 19592 48
imp 19573 19593
imp 19594 48
imp 19556 19595
imp 737 19596
imp 19487 19597
imp 6371 19598
imp 6362 19599
imp 6343 19600
all 19601
all 19602
all 19603
all 19604
all 19605
all 19606
all 19607
all 19608
all 19609
all 19610
all 19611
all 19612
all 19613
all 19614
all 19615
all 19616
all 19617
all 19618
all 19619
all 19620
all 19621
all 19622
all 19623
+ 12068 6135
+ 6305 19625
+ 1748 19626
+ 12068 6129
+ 12060 19628
+ 1764 19629
= 19627 19630
+ 6140 12055
+ 19632 6135
+ 5961 19633
+ 1773 19634
+ 6140 12062
+ 19636 6129
+ 6133 19637
+ 1782 19638
= 19635 19639
imp 19640 48
imp 19631 19641
imp 19642 48
+ 12062 6129
+ 6305 19644
+ 1793 19645
+ 12055 6135
+ 12060 19647
+ 1797 19648
= 19646 19649
+ 6135 12062
+ 19651 6129
+ 5961 19652
+ 1803 19653
+ 6129 12055
+ 19655 6135
+ 6133 19656
+ 1809 19657
= 19654 19658
imp 19659 48
imp 19650 19660
imp 19661 48
+ 1820 4565
+ 1824 4962
= 19663 19664
+ 1835 4393
= 1831 19666
imp 19667 48
imp 19665 19668
imp 19669 48
* 5789 5789
+ 19671 19422
* 1395 5306
* 5306 1395
+ 19673 19674
+ 19672 19675
+ 19676 20
* 5478 5789
* 5789 5478
+ 19678 19679
+ 19178 1853
+ 19680 19681
+ 19682 17
= 19677 19683
* 5789 5306
* 5478 1395
+ 19685 19686
* 5306 5789
* 1395 5478
+ 19688 19689
+ 19687 19690
+ 19691 19675
+ 19692 1
* 5789 1395
+ 19427 19694
* 1395 5789
+ 19696 19426
+ 19695 19697
+ 19698 19681
+ 19699 5
= 19693 19700
imp 19701 48
imp 19684 19702
imp 19703 48
* 17 5789
+ 19705 19454
+ 19220 1884
+ 19706 19707
+ 19708 923
* 20 5789
+ 19710 19450
+ 19215 1892
+ 19711 19712
+ 19713 920
= 19709 19714
+ 19206 1898
* 5 5789
+ 19717 19464
+ 19716 19718
+ 19719 19707
+ 19720 927
+ 19210 1907
* 1 5789
+ 19723 19459
+ 19722 19724
+ 19725 19712
+ 19726 930
= 19721 19727
imp 19728 48
imp 19715 19729
imp 19730 48
imp 19731 48
imp 19704 19732
imp 19733 48
imp 19734 48
all 19735
imp 19736 48
imp 19737 48
all 19738
imp 19739 48
imp 19740 48
all 19741
imp 19742 48
imp 19743 48
all 19744
imp 19745 48
+ 12062 6140
+ 12060 19747
* 19629 19648
* 19626 19645
+ 19749 19750
* 19634 19657
* 19638 19653
+ 19752 19753
+ 19751 19754
* 19748 19755
+ 12055 6140
+ 6305 19757
* 19626 19648
* 19629 19645
+ 19759 19760
* 19638 19657
* 19634 19653
+ 19762 19763
+ 19761 19764
* 19758 19765
+ 19756 19766
+ 6129 12068
+ 19768 6140
+ 5961 19769
* 19629 19657
* 19626 19653
+ 19771 19772
* 19638 19648
* 19634 19645
+ 19774 19775
+ 19773 19776
+ 19777 19754
* 19770 19778
+ 6135 12068
+ 19780 6140
+ 6133 19781
* 19626 19657
* 19629 19653
+ 19783 19784
* 19634 19648
* 19638 19645
+ 19786 19787
+ 19785 19788
+ 19789 19764
* 19782 19790
+ 19779 19791
+ 19767 19792
+ 19793 942
* 19758 19755
* 19748 19765
+ 19795 19796
* 19782 19778
* 19770 19790
+ 19798 19799
+ 19797 19800
+ 19801 934
= 19794 19802
* 19748 19778
* 19758 19790
+ 19804 19805
* 19782 19755
* 19770 19765
+ 19807 19808
+ 19806 19809
+ 19810 19792
+ 19811 961
* 19758 19778
* 19748 19790
+ 19813 19814
* 19770 19755
* 19782 19765
+ 19816 19817
+ 19815 19818
+ 19819 19800
+ 19820 952
= 19812 19821
imp 19822 48
imp 19803 19823
imp 19824 48
* 19748 2019
* 19758 2027
+ 19826 19827
* 19770 2037
* 19782 2046
+ 19829 19830
+ 19828 19831
+ 19832 2086
* 19758 2019
* 19748 2027
+ 19834 19835
* 19782 2037
* 19770 2046
+ 19837 19838
+ 19836 19839
+ 19840 2101
= 19833 19841
* 19748 2037
* 19758 2046
+ 19843 19844
* 19782 2019
* 19770 2027
+ 19846 19847
+ 19845 19848
+ 19849 19831
+ 19850 2113
* 19758 2037
* 19748 2046
+ 19852 19853
* 19770 2019
* 19782 2027
+ 19855 19856
+ 19854 19857
+ 19858 19839
+ 19859 2124
= 19851 19860
imp 19861 48
imp 19842 19862
imp 19863 48
imp 19825 19864
imp 737 19865
imp 19746 19866
imp 19670 19867
imp 19662 19868
imp 19643 19869
all 19870
all 19871
all 19872
all 19873
all 19874
all 19875
all 19876
all 19877
all 19878
all 19879
all 19880
all 19881
all 19882
all 19883
all 19884
all 19885
all 19886
all 19887
all 19888
all 19889
all 19890
all 19891
all 19892
all 19893
+ 12155 6307
+ 12060 19895
+ 1748 19896
+ 12155 6301
+ 12148 19898
+ 1764 19899
= 19897 19900
+ 6312 12144
+ 19902 6307
+ 6133 19903
+ 1773 19904
+ 6312 12150
+ 19906 6301
+ 6305 19907
+ 1782 19908
= 19905 19909
imp 19910 48
imp 19901 19911
imp 19912 48
+ 12150 6301
+ 12060 19914
+ 1793 19915
+ 12144 6307
+ 12148 19917
+ 1797 19918
= 19916 19919
+ 6307 12150
+ 19921 6301
+ 6133 19922
+ 1803 19923
+ 6301 12144
+ 19925 6307
+ 6305 19926
+ 1809 19927
= 19924 19928
imp 19929 48
imp 19920 19930
imp 19931 48
+ 1820 4962
+ 1824 5134
= 19933 19934
imp 19935 1838
imp 19936 48
* 5961 5961
+ 19938 19671
+ 19939 1846
+ 19940 20
* 5789 5961
* 5961 5789
+ 19942 19943
+ 19944 1854
+ 19945 17
= 19941 19946
* 5961 1405
+ 19948 19694
* 1405 5961
+ 19950 19696
+ 19949 19951
+ 19952 1846
+ 19953 1
* 5789 1405
* 5961 1395
+ 19955 19956
* 1395 5961
* 1405 5789
+ 19958 19959
+ 19957 19960
+ 19961 1854
+ 19962 5
= 19954 19963
imp 19964 48
imp 19947 19965
imp 19966 48
* 17 5961
+ 19968 19710
+ 19969 1885
+ 19970 923
* 20 5961
+ 19972 19705
+ 19973 1893
+ 19974 920
= 19971 19975
* 5 5961
+ 19977 19723
+ 1899 19978
+ 19979 1885
+ 19980 927
* 1 5961
+ 19982 19717
+ 1908 19983
+ 19984 1893
+ 19985 930
= 19981 19986
imp 19987 48
imp 19976 19988
imp 19989 48
imp 19990 48
imp 19967 19991
imp 19992 48
imp 19993 48
all 19994
imp 19995 48
imp 19996 48
all 19997
imp 19998 48
imp 19999 48
all 20000
imp 20001 48
imp 20002 48
all 20003
imp 20004 48
+ 12150 6312
+ 12148 20006
* 19899 19918
* 19896 19915
+ 20008 20009
* 19904 19927
* 19908 19923
+ 20011 20012
+ 20010 20013
* 20007 20014
+ 12144 6312
+ 12060 20016
* 19896 19918
* 19899 19915
+ 20018 20019
* 19908 19927
* 19904 19923
+ 20021 20022
+ 20020 20023
* 20017 20024
+ 20015 20025
+ 6301 12155
+ 20027 6312
+ 6133 20028
* 19899 19927
* 19896 19923
+ 20030 20031
* 19908 19918
* 19904 19915
+ 20033 20034
+ 20032 20035
+ 20036 20013
* 20029 20037
+ 6307 12155
+ 20039 6312
+ 6305 20040
* 19896 19927
* 19899 19923
+ 20042 20043
* 19904 19918
* 19908 19915
+ 20045 20046
+ 20044 20047
+ 20048 20023
* 20041 20049
+ 20038 20050
+ 20026 20051
+ 20052 942
* 20017 20014
* 20007 20024
+ 20054 20055
* 20041 20037
* 20029 20049
+ 20057 20058
+ 20056 20059
+ 20060 934
= 20053 20061
* 20007 20037
* 20017 20049
+ 20063 20064
* 20041 20014
* 20029 20024
+ 20066 20067
+ 20065 20068
+ 20069 20051
+ 20070 961
* 20017 20037
* 20007 20049
+ 20072 20073
* 20029 20014
* 20041 20024
+ 20075 20076
+ 20074 20077
+ 20078 20059
+ 20079 952
= 20071 20080
imp 20081 48
imp 20062 20082
imp 20083 48
* 20007 2019
* 20017 2027
+ 20085 20086
* 20029 2037
* 20041 2046
+ 20088 20089
+ 20087 20090
+ 20091 2086
* 20017 2019
* 20007 2027
+ 20093 20094
* 20041 2037
* 20029 2046
+ 20096 20097
+ 20095 20098
+ 20099 2101
= 20092 20100
* 20007 2037
* 20017 2046
+ 20102 20103
* 20041 2019
* 20029 2027
+ 20105 20106
+ 20104 20107
+ 20108 20090
+ 20109 2113
* 20017 2037
* 20007 2046
+ 20111 20112
* 20029 2019
* 20041 2027
+ 20114 20115
+ 20113 20116
+ 20117 20098
+ 20118 2124
= 20110 20119
imp 20120 48
imp 20101 20121
imp 20122 48
imp 20084 20123
imp 737 20124
imp 20005 20125
imp 19937 20126
imp 19932 20127
imp 19913 20128
all 20129
all 20130
all 20131
all 20132
all 20133
all 20134
all 20135
all 20136
all 20137
all 20138
all 20139
all 20140
all 20141
all 20142
all 20143
all 20144
all 20145
all 20146
all 20147
all 20148
all 20149
all 20150
all 20151
all 20152
all 20153
+ 12230 12143
+ 20155 12062
+ 12148 20156
+ 1748 20157
+ 20155 12055
+ 12235 20159
+ 1764 20160
= 20158 20161
+ 12230 12149
+ 12068 20163
+ 20164 12062
+ 6305 20165
+ 1773 20166
+ 12236 12143
+ 12068 20168
+ 20169 12055
+ 12060 20170
+ 1782 20171
= 20167 20172
imp 20173 48
imp 20162 20174
imp 20175 48
+ 20168 12055
+ 12148 20177
+ 1793 20178
+ 20163 12062
+ 12235 20180
+ 1797 20181
= 20179 20182
+ 12062 20168
+ 20184 12055
+ 6305 20185
+ 1803 20186
+ 12055 20163
+ 20188 12062
+ 12060 20189
+ 1809 20190
= 20187 20191
imp 20192 48
imp 20183 20193
imp 20194 48
+ 1824 5306
= 1821 20196
imp 20197 1838
imp 20198 48
* 6133 6133
+ 20200 1842
+ 20201 1846
+ 20202 20
* 1375 6133
* 6133 1375
+ 20204 20205
+ 20206 1854
+ 20207 17
= 20203 20208
* 6133 1405
+ 20210 1859
* 1405 6133
+ 20212 1862
+ 20211 20213
+ 20214 1846
+ 20215 1
* 6133 1395
+ 1867 20217
* 1395 6133
+ 20219 1871
+ 20218 20220
+ 20221 1854
+ 20222 5
= 20216 20223
imp 20224 48
imp 20209 20225
imp 20226 48
* 17 6133
+ 20228 1881
+ 20229 1885
+ 20230 923
* 20 6133
+ 20232 1889
+ 20233 1893
+ 20234 920
= 20231 20235
* 5 6133
+ 20237 1901
+ 1899 20238
+ 20239 1885
+ 20240 927
* 1 6133
+ 20242 1910
+ 1908 20243
+ 20244 1893
+ 20245 930
= 20241 20246
imp 20247 48
imp 20236 20248
imp 20249 48
imp 20250 48
imp 20227 20251
imp 20252 48
imp 20253 48
all 20254
imp 20255 48
imp 20256 48
all 20257
imp 20258 48
imp 20259 48
all 20260
imp 20261 48
imp 20262 48
all 20263
imp 20264 48
+ 20168 12068
+ 12235 20266
* 20160 20181
* 20157 20178
+ 20268 20269
* 20166 20190
* 20171 20186
+ 20271 20272
+ 20270 20273
* 20267 20274
+ 20163 12068
+ 12148 20276
* 20157 20181
* 20160 20178
+ 20278 20279
* 20171 20190
* 20166 20186
+ 20281 20282
+ 20280 20283
* 20277 20284
+ 20275 20285
+ 12055 20155
+ 20287 12068
+ 6305 20288
* 20160 20190
* 20157 20186
+ 20290 20291
* 20171 20181
* 20166 20178
+ 20293 20294
+ 20292 20295
+ 20296 20273
* 20289 20297
+ 12062 20155
+ 20299 12068
+ 12060 20300
* 20157 20190
* 20160 20186
+ 20302 20303
* 20166 20181
* 20171 20178
+ 20305 20306
+ 20304 20307
+ 20308 20283
* 20301 20309
+ 20298 20310
+ 20286 20311
+ 20312 942
* 20277 20274
* 20267 20284
+ 20314 20315
* 20301 20297
* 20289 20309
+ 20317 20318
+ 20316 20319
+ 20320 934
= 20313 20321
* 20267 20297
* 20277 20309
+ 20323 20324
* 20301 20274
* 20289 20284
+ 20326 20327
+ 20325 20328
+ 20329 20311
+ 20330 961
* 20277 20297
* 20267 20309
+ 20332 20333
* 20289 20274
* 20301 20284
+ 20335 20336
+ 20334 20337
+ 20338 20319
+ 20339 952
= 20331 20340
imp 20341 48
imp 20322 20342
imp 20343 48
* 20267 2019
* 20277 2027
+ 20345 20346
* 20289 2037
* 20301 2046
+ 20348 20349
+ 20347 20350
+ 20351 2086
* 20277 2019
* 20267 2027
+ 20353 20354
* 20301 2037
* 20289 2046
+ 20356 20357
+ 20355 20358
+ 20359 2101
= 20352 20360
* 20267 2037
* 20277 2046
+ 20362 20363
* 20301 2019
* 20289 2027
+ 20365 20366
+ 20364 20367
+ 20368 20350
+ 20369 2113
* 20277 2037
* 20267 2046
+ 20371 20372
* 20289 2019
* 20301 2027
+ 20374 20375
+ 20373 20376
+ 20377 20358
+ 20378 2124
= 20370 20379
imp 20380 48
imp 20361 20381
imp 20382 48
imp 20344 20383
imp 737 20384
imp 20265 20385
imp 20199 20386
imp 20195 20387
imp 20176 20388
all 20389
all 20390
all 20391
all 20392
all 20393
all 20394
all 20395
all 20396
all 20397
all 20398
all 20399
all 20400
all 20401
all 20402
all 20403
all 20404
all 20405
all 20406
all 20407
all 20408
all 20409
all 20410
all 20411
all 20412
all 20413
all 20414
* 0 6305
+ 20416 12230
+ 20417 12150
+ 12235 20418
+ 1748 20419
+ 20417 12144
+ 12320 20421
+ 1764 20422
= 20420 20423
+ 20416 12236
+ 12155 20425
+ 20426 12150
+ 12060 20427
+ 1773 20428
* 19 6305
+ 20430 12230
+ 12155 20431
+ 20432 12144
+ 12148 20433
+ 1782 20434
= 20429 20435
imp 20436 48
imp 20424 20437
imp 20438 48
+ 20431 12144
+ 12235 20440
+ 1793 20441
+ 20425 12150
+ 12320 20443
+ 1797 20444
= 20442 20445
+ 12150 20431
+ 20447 12144
+ 12060 20448
+ 1803 20449
+ 12144 20425
+ 20451 12150
+ 12148 20452
+ 1809 20453
= 20450 20454
imp 20455 48
imp 20446 20456
imp 20457 48
+ 20431 12155
+ 12320 20459
* 20422 20444
* 20419 20441
+ 20461 20462
* 20428 20453
* 20434 20449
+ 20464 20465
+ 20463 20466
* 20460 20467
+ 20425 12155
+ 12235 20469
* 20419 20444
* 20422 20441
+ 20471 20472
* 20434 20453
* 20428 20449
+ 20474 20475
+ 20473 20476
* 20470 20477
+ 20468 20478
+ 12144 20417
+ 20480 12155
+ 12060 20481
* 20422 20453
* 20419 20449
+ 20483 20484
* 20434 20444
* 20428 20441
+ 20486 20487
+ 20485 20488
+ 20489 20466
* 20482 20490
+ 12150 20417
+ 20492 12155
+ 12148 20493
* 20419 20453
* 20422 20449
+ 20495 20496
* 20428 20444
* 20434 20441
+ 20498 20499
+ 20497 20500
+ 20501 20476
* 20494 20502
+ 20491 20503
+ 20479 20504
+ 20505 942
* 20470 20467
* 20460 20477
+ 20507 20508
* 20494 20490
* 20482 20502
+ 20510 20511
+ 20509 20512
+ 20513 934
= 20506 20514
* 20460 20490
* 20470 20502
+ 20516 20517
* 20494 20467
* 20482 20477
+ 20519 20520
+ 20518 20521
+ 20522 20504
+ 20523 961
* 20470 20490
* 20460 20502
+ 20525 20526
* 20482 20467
* 20494 20477
+ 20528 20529
+ 20527 20530
+ 20531 20512
+ 20532 952
= 20524 20533
imp 20534 48
imp 20515 20535
imp 20536 48
* 20460 2019
* 20470 2027
+ 20538 20539
* 20482 2037
* 20494 2046
+ 20541 20542
+ 20540 20543
+ 20544 2086
* 20470 2019
* 20460 2027
+ 20546 20547
* 20494 2037
* 20482 2046
+ 20549 20550
+ 20548 20551
+ 20552 2101
= 20545 20553
* 20460 2037
* 20470 2046
+ 20555 20556
* 20494 2019
* 20482 2027
+ 20558 20559
+ 20557 20560
+ 20561 20543
+ 20562 2113
* 20470 2037
* 20460 2046
+ 20564 20565
* 20482 2019
* 20494 2027
+ 20567 20568
+ 20566 20569
+ 20570 20551
+ 20571 2124
= 20563 20572
imp 20573 48
imp 20554 20574
imp 20575 48
imp 20537 20576
imp 737 20577
imp 1933 20578
imp 1840 20579
imp 20458 20580
imp 20439 20581
all 20582
all 20583
all 20584
all 20585
all 20586
all 20587
all 20588
all 20589
all 20590
all 20591
all 20592
all 20593
all 20594
all 20595
all 20596
all 20597
all 20598
all 20599
all 20600
all 20601
all 20602
all 20603
all 20604
all 20605
all 20606
all 20607
all 20608
* 0 12060
+ 20610 20416
+ 12236 1753
+ 20611 20612
+ 12320 20613
+ 1748 20614
+ 12230 1766
+ 20611 20616
+ 12398 20617
+ 1764 20618
= 20615 20619
+ 12230 1753
+ 20610 20430
+ 20621 20622
+ 20623 20612
+ 12148 20624
+ 1773 20625
* 19 12060
+ 20627 20416
+ 20621 20628
+ 20629 20616
+ 12235 20630
+ 1782 20631
= 20626 20632
imp 20633 48
imp 20620 20634
imp 20635 48
+ 20628 20616
+ 12320 20637
+ 1793 20638
+ 20622 20612
+ 12398 20640
+ 1797 20641
= 20639 20642
+ 20612 20628
+ 20644 20616
+ 12148 20645
+ 1803 20646
+ 20616 20622
+ 20648 20612
+ 12235 20649
+ 1809 20650
= 20647 20651
imp 20652 48
imp 20643 20653
imp 20654 48
+ 20628 20621
+ 12398 20656
* 20618 20641
* 20614 20638
+ 20658 20659
* 20625 20650
* 20631 20646
+ 20661 20662
+ 20660 20663
* 20657 20664
+ 20622 20621
+ 12320 20666
* 20614 20641
* 20618 20638
+ 20668 20669
* 20631 20650
* 20625 20646
+ 20671 20672
+ 20670 20673
* 20667 20674
+ 20665 20675
+ 20616 20611
+ 20677 20621
+ 12148 20678
* 20618 20650
* 20614 20646
+ 20680 20681
* 20631 20641
* 20625 20638
+ 20683 20684
+ 20682 20685
+ 20686 20663
* 20679 20687
+ 20612 20611
+ 20689 20621
+ 12235 20690
* 20614 20650
* 20618 20646
+ 20692 20693
* 20625 20641
* 20631 20638
+ 20695 20696
+ 20694 20697
+ 20698 20673
* 20691 20699
+ 20688 20700
+ 20676 20701
+ 20702 942
* 20667 20664
* 20657 20674
+ 20704 20705
* 20691 20687
* 20679 20699
+ 20707 20708
+ 20706 20709
+ 20710 934
= 20703 20711
* 20657 20687
* 20667 20699
+ 20713 20714
* 20691 20664
* 20679 20674
+ 20716 20717
+ 20715 20718
+ 20719 20701
+ 20720 961
* 20667 20687
* 20657 20699
+ 20722 20723
* 20679 20664
* 20691 20674
+ 20725 20726
+ 20724 20727
+ 20728 20709
+ 20729 952
= 20721 20730
imp 20731 48
imp 20712 20732
imp 20733 48
* 20657 2019
* 20667 2027
+ 20735 20736
* 20679 2037
* 20691 2046
+ 20738 20739
+ 20737 20740
+ 20741 2086
* 20667 2019
* 20657 2027
+ 20743 20744
* 20691 2037
* 20679 2046
+ 20746 20747
+ 20745 20748
+ 20749 2101
= 20742 20750
* 20657 2037
* 20667 2046
+ 20752 20753
* 20691 2019
* 20679 2027
+ 20755 20756
+ 20754 20757
+ 20758 20740
+ 20759 2113
* 20667 2037
* 20657 2046
+ 20761 20762
* 20679 2019
* 20691 2027
+ 20764 20765
+ 20763 20766
+ 20767 20748
+ 20768 2124
= 20760 20769
imp 20770 48
imp 20751 20771
imp 20772 48
imp 20734 20773
imp 737 20774
imp 1933 20775
imp 1840 20776
imp 20655 20777
imp 20636 20778
all 20779
all 20780
all 20781
all 20782
all 20783
all 20784
all 20785
all 20786
all 20787
all 20788
all 20789
all 20790
all 20791
all 20792
all 20793
all 20794
all 20795
all 20796
all 20797
all 20798
all 20799
all 20800
all 20801
all 20802
all 20803
all 20804
all 20805
all 20806
* 0 12148
+ 20808 20610
+ 20809 1754
+ 12398 20810
+ 1748 20811
+ 20809 1767
+ 12471 20813
+ 1764 20814
= 20812 20815
+ 20808 20627
+ 1774 20817
+ 20818 1754
+ 12235 20819
+ 1773 20820
* 19 12148
+ 20822 20610
+ 1774 20823
+ 20824 1767
+ 12320 20825
+ 1782 20826
= 20821 20827
imp 20828 48
imp 20816 20829
imp 20830 48
+ 20823 1767
+ 12398 20832
+ 1793 20833
+ 20817 1754
+ 12471 20835
+ 1797 20836
= 20834 20837
+ 1754 20823
+ 20839 1767
+ 12235 20840
+ 1803 20841
+ 1767 20817
+ 20843 1754
+ 12320 20844
+ 1809 20845
= 20842 20846
imp 20847 48
imp 20838 20848
imp 20849 48
+ 20823 1774
+ 12471 20851
* 20814 20836
* 20811 20833
+ 20853 20854
* 20820 20845
* 20826 20841
+ 20856 20857
+ 20855 20858
* 20852 20859
+ 20817 1774
+ 12398 20861
* 20811 20836
* 20814 20833
+ 20863 20864
* 20826 20845
* 20820 20841
+ 20866 20867
+ 20865 20868
* 20862 20869
+ 20860 20870
+ 1767 20809
+ 20872 1774
+ 12235 20873
* 20814 20845
* 20811 20841
+ 20875 20876
* 20826 20836
* 20820 20833
+ 20878 20879
+ 20877 20880
+ 20881 20858
* 20874 20882
+ 1754 20809
+ 20884 1774
+ 12320 20885
* 20811 20845
* 20814 20841
+ 20887 20888
* 20820 20836
* 20826 20833
+ 20890 20891
+ 20889 20892
+ 20893 20868
* 20886 20894
+ 20883 20895
+ 20871 20896
+ 20897 942
* 20862 20859
* 20852 20869
+ 20899 20900
* 20886 20882
* 20874 20894
+ 20902 20903
+ 20901 20904
+ 20905 934
= 20898 20906
* 20852 20882
* 20862 20894
+ 20908 20909
* 20886 20859
* 20874 20869
+ 20911 20912
+ 20910 20913
+ 20914 20896
+ 20915 961
* 20862 20882
* 20852 20894
+ 20917 20918
* 20874 20859
* 20886 20869
+ 20920 20921
+ 20919 20922
+ 20923 20904
+ 20924 952
= 20916 20925
imp 20926 48
imp 20907 20927
imp 20928 48
* 20852 2019
* 20862 2027
+ 20930 20931
* 20874 2037
* 20886 2046
+ 20933 20934
+ 20932 20935
+ 20936 2086
* 20862 2019
* 20852 2027
+ 20938 20939
* 20886 2037
* 20874 2046
+ 20941 20942
+ 20940 20943
+ 20944 2101
= 20937 20945
* 20852 2037
* 20862 2046
+ 20947 20948
* 20886 2019
* 20874 2027
+ 20950 20951
+ 20949 20952
+ 20953 20935
+ 20954 2113
* 20862 2037
* 20852 2046
+ 20956 20957
* 20874 2019
* 20886 2027
+ 20959 20960
+ 20958 20961
+ 20962 20943
+ 20963 2124
= 20955 20964
imp 20965 48
imp 20946 20966
imp 20967 48
imp 20929 20968
imp 737 20969
imp 1933 20970
imp 1840 20971
imp 20850 20972
imp 20831 20973
all 20974
all 20975
all 20976
all 20977
all 20978
all 20979
all 20980
all 20981
all 20982
all 20983
all 20984
all 20985
all 20986
all 20987
all 20988
all 20989
all 20990
all 20991
all 20992
all 20993
all 20994
all 20995
all 20996
all 20997
all 20998
all 20999
all 21000
all 21001
all 21002
* 0 12235
+ 21004 1750
+ 21005 1754
+ 12471 21006
+ 1748 21007
+ 21005 1767
+ 12531 21009
+ 1764 21010
= 21008 21011
+ 21004 1775
+ 1774 21013
+ 21014 1754
+ 12320 21015
+ 1773 21016
* 19 12235
+ 21018 1750
+ 1774 21019
+ 21020 1767
+ 12398 21021
+ 1782 21022
= 21017 21023
imp 21024 48
imp 21012 21025
imp 21026 48
+ 21019 1767
+ 12471 21028
+ 1793 21029
+ 21013 1754
+ 12531 21031
+ 1797 21032
= 21030 21033
+ 1754 21019
+ 21035 1767
+ 12320 21036
+ 1803 21037
+ 1767 21013
+ 21039 1754
+ 12398 21040
+ 1809 21041
= 21038 21042
imp 21043 48
imp 21034 21044
imp 21045 48
+ 21019 1774
+ 12531 21047
* 21010 21032
* 21007 21029
+ 21049 21050
* 21016 21041
* 21022 21037
+ 21052 21053
+ 21051 21054
* 21048 21055
+ 21013 1774
+ 12471 21057
* 21007 21032
* 21010 21029
+ 21059 21060
* 21022 21041
* 21016 21037
+ 21062 21063
+ 21061 21064
* 21058 21065
+ 21056 21066
+ 1767 21005
+ 21068 1774
+ 12320 21069
* 21010 21041
* 21007 21037
+ 21071 21072
* 21022 21032
* 21016 21029
+ 21074 21075
+ 21073 21076
+ 21077 21054
* 21070 21078
+ 1754 21005
+ 21080 1774
+ 12398 21081
* 21007 21041
* 21010 21037
+ 21083 21084
* 21016 21032
* 21022 21029
+ 21086 21087
+ 21085 21088
+ 21089 21064
* 21082 21090
+ 21079 21091
+ 21067 21092
+ 21093 942
* 21058 21055
* 21048 21065
+ 21095 21096
* 21082 21078
* 21070 21090
+ 21098 21099
+ 21097 21100
+ 21101 934
= 21094 21102
* 21048 21078
* 21058 21090
+ 21104 21105
* 21082 21055
* 21070 21065
+ 21107 21108
+ 21106 21109
+ 21110 21092
+ 21111 961
* 21058 21078
* 21048 21090
+ 21113 21114
* 21070 21055
* 21082 21065
+ 21116 21117
+ 21115 21118
+ 21119 21100
+ 21120 952
= 21112 21121
imp 21122 48
imp 21103 21123
imp 21124 48
* 21048 2019
* 21058 2027
+ 21126 21127
* 21070 2037
* 21082 2046
+ 21129 21130
+ 21128 21131
+ 21132 2086
* 21058 2019
* 21048 2027
+ 21134 21135
* 21082 2037
* 21070 2046
+ 21137 21138
+ 21136 21139
+ 21140 2101
= 21133 21141
* 21048 2037
* 21058 2046
+ 21143 21144
* 21082 2019
* 21070 2027
+ 21146 21147
+ 21145 21148
+ 21149 21131
+ 21150 2113
* 21058 2037
* 21048 2046
+ 21152 21153
* 21070 2019
* 21082 2027
+ 21155 21156
+ 21154 21157
+ 21158 21139
+ 21159 2124
= 21151 21160
imp 21161 48
imp 21142 21162
imp 21163 48
imp 21125 21164
imp 737 21165
imp 1933 21166
imp 1840 21167
imp 21046 21168
imp 21027 21169
all 21170
all 21171
all 21172
all 21173
all 21174
all 21175
all 21176
all 21177
all 21178
all 21179
all 21180
all 21181
all 21182
all 21183
all 21184
all 21185
all 21186
all 21187
all 21188
all 21189
all 21190
all 21191
all 21192
all 21193
all 21194
all 21195
all 21196
all 21197
all 21198
all 21199
+ 12531 1755
+ 1748 21201
v n67
+ 21203 1768
+ 1764 21204
= 21202 21205
+ 12398 1778
+ 1773 21207
+ 12471 1786
+ 1782 21209
= 21208 21210
imp 21211 48
imp 21206 21212
imp 21213 48
+ 12531 1794
+ 1793 21215
+ 21203 1798
+ 1797 21217
= 21216 21218
+ 12398 1805
+ 1803 21220
+ 12471 1811
+ 1809 21222
= 21221 21223
imp 21224 48
imp 21219 21225
imp 21226 48
+ 21203 1934
* 21204 21217
* 21201 21215
+ 21229 21230
* 21207 21222
* 21209 21220
+ 21232 21233
+ 21231 21234
* 21228 21235
+ 12531 1944
* 21201 21217
* 21204 21215
+ 21238 21239
* 21209 21222
* 21207 21220
+ 21241 21242
+ 21240 21243
* 21237 21244
+ 21236 21245
+ 12398 1956
* 21204 21222
* 21201 21220
+ 21248 21249
* 21209 21217
* 21207 21215
+ 21251 21252
+ 21250 21253
+ 21254 21234
* 21247 21255
+ 12471 1968
* 21201 21222
* 21204 21220
+ 21258 21259
* 21207 21217
* 21209 21215
+ 21261 21262
+ 21260 21263
+ 21264 21243
* 21257 21265
+ 21256 21266
+ 21246 21267
+ 21268 942
* 21237 21235
* 21228 21244
+ 21270 21271
* 21257 21255
* 21247 21265
+ 21273 21274
+ 21272 21275
+ 21276 934
= 21269 21277
* 21228 21255
* 21237 21265
+ 21279 21280
* 21257 21235
* 21247 21244
+ 21282 21283
+ 21281 21284
+ 21285 21267
+ 21286 961
* 21237 21255
* 21228 21265
+ 21288 21289
* 21247 21235
* 21257 21244
+ 21291 21292
+ 21290 21293
+ 21294 21275
+ 21295 952
= 21287 21296
imp 21297 48
imp 21278 21298
imp 21299 48
* 21228 2019
* 21237 2027
+ 21301 21302
* 21247 2037
* 21257 2046
+ 21304 21305
+ 21303 21306
+ 21307 2086
* 21237 2019
* 21228 2027
+ 21309 21310
* 21257 2037
* 21247 2046
+ 21312 21313
+ 21311 21314
+ 21315 2101
= 21308 21316
* 21228 2037
* 21237 2046
+ 21318 21319
* 21257 2019
* 21247 2027
+ 21321 21322
+ 21320 21323
+ 21324 21306
+ 21325 2113
* 21237 2037
* 21228 2046
+ 21327 21328
* 21247 2019
* 21257 2027
+ 21330 21331
+ 21329 21332
+ 21333 21314
+ 21334 2124
= 21326 21335
imp 21336 48
imp 21317 21337
imp 21338 48
imp 21300 21339
imp 737 21340
imp 1933 21341
imp 1840 21342
imp 21227 21343
imp 21214 21344
all 21345
all 21346
all 21347
all 21348
all 21349
all 21350
all 21351
all 21352
all 21353
all 21354
all 21355
all 21356
all 21357
all 21358
all 21359
all 21360
all 21361
all 21362
all 21363
all 21364
all 21365
all 21366
all 21367
all 21368
all 21369
all 21370
all 21371
all 21372
all 21373
all 21374
all 21375
+ 21203 1755
+ 1748 21377
v n68
+ 21379 1768
+ 1764 21380
= 21378 21381
+ 12531 1786
+ 1782 21383
= 1780 21384
imp 21385 48
imp 21382 21386
imp 21387 48
+ 21203 1794
+ 1793 21389
+ 21379 1798
+ 1797 21391
= 21390 21392
+ 12531 1811
+ 1809 21394
= 1807 21395
imp 21396 48
imp 21393 21397
imp 21398 48
+ 21379 1934
* 21380 21391
* 21377 21389
+ 21401 21402
* 1779 21394
* 21383 1806
+ 21404 21405
+ 21403 21406
* 21400 21407
+ 21203 1944
* 21377 21391
* 21380 21389
+ 21410 21411
* 21383 21394
+ 21413 1950
+ 21412 21414
* 21409 21415
+ 21408 21416
* 21380 21394
* 21377 1806
+ 21418 21419
* 21383 21391
* 1779 21389
+ 21421 21422
+ 21420 21423
+ 21424 21406
* 1957 21425
+ 12531 1968
* 21377 21394
* 21380 1806
+ 21428 21429
* 1779 21391
* 21383 21389
+ 21431 21432
+ 21430 21433
+ 21434 21414
* 21427 21435
+ 21426 21436
+ 21417 21437
+ 21438 942
* 21409 21407
* 21400 21415
+ 21440 21441
* 21427 21425
* 1957 21435
+ 21443 21444
+ 21442 21445
+ 21446 934
= 21439 21447
* 21400 21425
* 21409 21435
+ 21449 21450
* 21427 21407
* 1957 21415
+ 21452 21453
+ 21451 21454
+ 21455 21437
+ 21456 961
* 21409 21425
* 21400 21435
+ 21458 21459
* 1957 21407
* 21427 21415
+ 21461 21462
+ 21460 21463
+ 21464 21445
+ 21465 952
= 21457 21466
imp 21467 48
imp 21448 21468
imp 21469 48
* 21400 2019
* 21409 2027
+ 21471 21472
* 21427 2046
+ 2038 21474
+ 21473 21475
+ 21476 2086
* 21409 2019
* 21400 2027
+ 21478 21479
* 21427 2037
+ 21481 2092
+ 21480 21482
+ 21483 2101
= 21477 21484
* 21400 2037
* 21409 2046
+ 21486 21487
* 21427 2019
+ 21489 2108
+ 21488 21490
+ 21491 21475
+ 21492 2113
* 21409 2037
* 21400 2046
+ 21494 21495
* 21427 2027
+ 2118 21497
+ 21496 21498
+ 21499 21482
+ 21500 2124
= 21493 21501
imp 21502 48
imp 21485 21503
imp 21504 48
imp 21470 21505
imp 737 21506
imp 1933 21507
imp 1840 21508
imp 21399 21509
imp 21388 21510
all 21511
all 21512
all 21513
all 21514
all 21515
all 21516
all 21517
all 21518
all 21519
all 21520
all 21521
all 21522
all 21523
all 21524
all 21525
all 21526
all 21527
all 21528
all 21529
all 21530
all 21531
all 21532
all 21533
all 21534
all 21535
all 21536
all 21537
all 21538
all 21539
all 21540
all 21541
all 21542
+ 21379 1755
+ 1748 21544
v n69
+ 21546 1768
+ 1764 21547
= 21545 21548
imp 21549 1790
imp 21550 48
+ 21379 1794
+ 1793 21552
+ 21546 1798
+ 1797 21554
= 21553 21555
imp 21556 1815
imp 21557 48
+ 21546 1934
* 21547 21554
* 21544 21552
+ 21560 21561
+ 21562 1941
* 21559 21563
+ 21379 1944
* 21544 21554
* 21547 21552
+ 21566 21567
+ 21568 1951
* 21565 21569
+ 21564 21570
* 21547 1812
* 21544 1806
+ 21572 21573
* 1787 21554
* 1779 21552
+ 21575 21576
+ 21574 21577
+ 21578 1941
* 1957 21579
* 21544 1812
* 21547 1806
+ 21581 21582
* 1779 21554
* 1787 21552
+ 21584 21585
+ 21583 21586
+ 21587 1951
* 1969 21588
+ 21580 21589
+ 21571 21590
+ 21591 942
* 21565 21563
* 21559 21569
+ 21593 21594
* 1969 21579
* 1957 21588
+ 21596 21597
+ 21595 21598
+ 21599 934
= 21592 21600
* 21559 21579
* 21565 21588
+ 21602 21603
* 1969 21563
* 1957 21569
+ 21605 21606
+ 21604 21607
+ 21608 21590
+ 21609 961
* 21565 21579
* 21559 21588
+ 21611 21612
* 1957 21563
* 1969 21569
+ 21614 21615
+ 21613 21616
+ 21617 21598
+ 21618 952
= 21610 21619
imp 21620 48
imp 21601 21621
imp 21622 48
* 21559 2019
* 21565 2027
+ 21624 21625
+ 21626 2048
+ 21627 2086
* 21565 2019
* 21559 2027
+ 21629 21630
+ 21631 2093
+ 21632 2101
= 21628 21633
* 21559 2037
* 21565 2046
+ 21635 21636
+ 21637 2109
+ 21638 2048
+ 21639 2113
* 21565 2037
* 21559 2046
+ 21641 21642
+ 21643 2120
+ 21644 2093
+ 21645 2124
= 21640 21646
imp 21647 48
imp 21634 21648
imp 21649 48
imp 21623 21650
imp 737 21651
imp 1933 21652
imp 1840 21653
imp 21558 21654
imp 21551 21655
all 21656
all 21657
all 21658
all 21659
all 21660
all 21661
all 21662
all 21663
all 21664
all 21665
all 21666
all 21667
all 21668
all 21669
all 21670
all 21671
all 21672
all 21673
all 21674
all 21675
all 21676
all 21677
all 21678
all 21679
all 21680
all 21681
all 21682
all 21683
all 21684
all 21685
all 21686
all 21687
all 21688
v n70
+ 21690 1768
+ 1764 21691
= 1757 21692
imp 21693 1790
imp 21694 48
+ 21690 1798
+ 1797 21696
= 1796 21697
imp 21698 1815
imp 21699 48
+ 21690 1934
* 21691 21696
+ 21702 1937
+ 21703 1941
* 21701 21704
* 1756 21696
* 21691 1795
+ 21706 21707
+ 21708 1951
* 1945 21709
+ 21705 21710
* 21691 1812
+ 21712 1959
* 1787 21696
+ 21714 1962
+ 21713 21715
+ 21716 1941
* 1957 21717
* 21691 1806
+ 1970 21719
* 1779 21696
+ 21721 1974
+ 21720 21722
+ 21723 1951
* 1969 21724
+ 21718 21725
+ 21711 21726
+ 21727 942
* 1945 21704
* 21701 21709
+ 21729 21730
* 1969 21717
* 1957 21724
+ 21732 21733
+ 21731 21734
+ 21735 934
= 21728 21736
* 21701 21717
* 1945 21724
+ 21738 21739
* 1969 21704
* 1957 21709
+ 21741 21742
+ 21740 21743
+ 21744 21726
+ 21745 961
* 1945 21717
* 21701 21724
+ 21747 21748
* 1957 21704
* 1969 21709
+ 21750 21751
+ 21749 21752
+ 21753 21734
+ 21754 952
= 21746 21755
imp 21756 48
imp 21737 21757
imp 21758 48
* 21701 2019
+ 21760 2028
+ 21761 2048
+ 21762 2086
* 21701 2027
+ 2088 21764
+ 21765 2093
+ 21766 2101
= 21763 21767
* 21701 2037
+ 21769 2105
+ 21770 2109
+ 21771 2048
+ 21772 2113
* 21701 2046
+ 2115 21774
+ 21775 2120
+ 21776 2093
+ 21777 2124
= 21773 21778
imp 21779 48
imp 21768 21780
imp 21781 48
imp 21759 21782
imp 737 21783
imp 1933 21784
imp 1840 21785
imp 21700 21786
imp 21695 21787
all 21788
all 21789
all 21790
all 21791
all 21792
all 21793
all 21794
all 21795
all 21796
all 21797
all 21798
all 21799
all 21800
all 21801
all 21802
all 21803
all 21804
all 21805
all 21806
all 21807
all 21808
all 21809
all 21810
all 21811
all 21812
all 21813
all 21814
all 21815
all 21816
all 21817
all 21818
all 21819
all 21820
all 21821
spec 2170 1459 12588
spec 21822 1461 21823
spec 21689 1465 21824
spec 21543 1464 21825
spec 21376 1384 21826
spec 21200 1375 21827
spec 21003 1405 21828
spec 20807 1395 21829
spec 20609 967 21830
spec 20415 969 21831
spec 20154 973 21832
spec 19894 972 21833
spec 19624 920 21834
spec 19421 923 21835
spec 19177 930 21836
spec 18938 927 21837
spec 18692 921 21838
spec 18474 924 21839
spec 18255 928 21840
spec 18039 931 21841
spec 17824 538 21842
spec 17629 528 21843
spec 17397 554 21844
spec 17173 546 21845
spec 16939 36 21846
spec 16720 27 21847
spec 16481 45 21848
spec 16250 41 21849
spec 16017 67 21850
spec 15850 65 21851
spec 15585 72 21852
spec 15337 70 21853
spec 15083 17 21854
spec 14948 20 21855
spec 14668 5 21856
spec 14396 1 21857
mp 1792 21858 2493
mp 1817 21859 2493
mp 1840 21860 2493
mp 1933 21861 2493
mp 737 21862 2493
mp 2012 21863 2493
mp 2129 14092 21864
intro 21865
mp 737 2493 2493
intro 21867
intro 21868
mp 739 2493 21869
intro 21870
dne 21871
mp 737 21866 21872
intro 21873
mp 644 2493 2493
intro 21875
intro 21876
mp 739 2493 21877
intro 21878
dne 21879
mp 644 21874 21880
intro 21881
mp 740 21882 2493
mp 5644 2493 21883
intro 21884
gen 21885
mp 742 2493 21886
intro 21887
dne 21888
mp 5472 2493 21889
intro 21890
gen 21891
mp 745 2493 21892
intro 21893
dne 21894
mp 5300 2493 21895
intro 21896
gen 21897
mp 748 2493 21898
intro 21899
dne 21900
mp 5128 2493 21901
intro 21902
gen 21903
mp 751 4956 21904
intro 21905
dne 21906
intro 21907
+ 7732 7748
+ 1375 21909
+ 385 21910
+ 7729 7753
+ 1384 21912
+ 377 21913
= 21911 21914
+ 7753 7732
+ 21916 7748
+ 1395 21917
+ 392 21918
+ 7748 7729
+ 21920 7753
+ 1405 21921
+ 389 21922
= 21919 21923
imp 21924 48
imp 21915 21925
imp 21926 48
+ 168 1945
+ 172 1935
= 21928 21929
+ 179 1957
+ 184 1969
= 21931 21932
imp 21933 48
imp 21930 21934
imp 21935 48
imp 21936 48
all 21937
imp 21938 48
imp 21939 48
all 21940
imp 21941 48
imp 21942 48
all 21943
imp 21944 48
imp 21945 48
all 21946
imp 21947 48
+ 168 13812
+ 172 13817
= 21949 21950
+ 179 13832
+ 184 13824
= 21952 21953
imp 21954 48
imp 21951 21955
imp 21956 48
imp 21957 48
all 21958
imp 21959 48
imp 21960 48
all 21961
imp 21962 48
imp 21963 48
all 21964
imp 21965 48
imp 21966 48
all 21967
imp 21968 48
+ 533 371
+ 372 24
+ 21970 21971
+ 7525 7932
+ 1384 21973
+ 21972 21974
+ 547 379
+ 380 33
+ 21976 21977
+ 7520 7935
+ 1464 21979
+ 21978 21980
= 21975 21981
+ 21971 21976
+ 21983 21971
+ 7935 7525
+ 21985 7932
+ 1405 21986
+ 21984 21987
+ 21977 21970
+ 21989 21977
+ 7932 7520
+ 21991 7935
+ 1375 21992
+ 21990 21993
= 21988 21994
imp 21995 48
imp 21982 21996
imp 21997 48
+ 26 36
+ 35 546
= 21999 22000
+ 44 27
= 71 22002
imp 22003 48
imp 22001 22004
imp 22005 48
imp 22006 48
all 22007
imp 22008 48
imp 22009 48
all 22010
imp 22011 48
imp 22012 48
all 22013
imp 22014 48
imp 22015 48
all 22016
imp 22017 48
imp 22018 48
imp 21998 22019
imp 8045 22020
imp 21969 22021
+ 168 13721
+ 172 13725
= 22023 22024
+ 179 13739
+ 184 13731
= 22026 22027
imp 22028 48
imp 22025 22029
imp 22030 48
imp 22031 48
all 22032
imp 22033 48
imp 22034 48
all 22035
imp 22036 48
imp 22037 48
all 22038
imp 22039 48
imp 22040 48
all 22041
imp 22042 48
+ 548 25
+ 1754 7729
+ 1464 22045
+ 22044 22046
+ 556 34
+ 1767 7732
+ 1465 22049
+ 22048 22050
= 22047 22051
+ 25 556
+ 22053 25
+ 7732 1754
+ 22055 7729
+ 1375 22056
+ 22054 22057
+ 34 548
+ 22059 34
+ 7729 1767
+ 22061 7732
+ 1384 22062
+ 22060 22063
= 22058 22064
imp 22065 48
imp 22052 22066
imp 22067 48
+ 26 546
+ 35 554
= 22069 22070
imp 22071 75
imp 22072 48
imp 22073 48
all 22074
imp 22075 48
imp 22076 48
all 22077
imp 22078 48
imp 22079 48
all 22080
imp 22081 48
imp 22082 48
all 22083
imp 22084 48
imp 22085 48
imp 22068 22086
imp 7843 22087
imp 22043 22088
all 22089
+ 168 13636
+ 172 13642
= 22091 22092
+ 179 13657
+ 184 13649
= 22094 22095
imp 22096 48
imp 22093 22097
imp 22098 48
imp 22099 48
all 22100
imp 22101 48
imp 22102 48
all 22103
imp 22104 48
imp 22105 48
all 22106
imp 22107 48
imp 22108 48
all 22109
imp 22110 48
+ 540 21
+ 22112 25
+ 7523 7520
+ 1465 22114
+ 22113 22115
+ 530 30
+ 22117 34
+ 7518 7525
+ 1461 22119
+ 22118 22120
= 22116 22121
+ 25 22117
+ 22123 25
+ 7525 7523
+ 22125 7520
+ 1384 22126
+ 22124 22127
+ 34 22112
+ 22129 34
+ 7520 7518
+ 22131 7525
+ 1464 22132
+ 22130 22133
= 22128 22134
imp 22135 48
imp 22122 22136
imp 22137 48
+ 35 528
= 66 22139
imp 22140 75
imp 22141 48
imp 22142 48
all 22143
imp 22144 48
imp 22145 48
all 22146
imp 22147 48
imp 22148 48
all 22149
imp 22150 48
imp 22151 48
all 22152
imp 22153 48
imp 22154 48
imp 22138 22155
imp 7638 22156
imp 22111 22157
all 22158
all 22159
+ 168 5648
+ 172 5658
= 22161 22162
+ 179 5685
+ 184 5671
= 22164 22165
imp 22166 48
imp 22163 22167
imp 22168 48
imp 22169 48
all 22170
imp 22171 48
imp 22172 48
all 22173
imp 22174 48
imp 22175 48
all 22176
imp 22177 48
imp 22178 48
all 22179
imp 22180 48
+ 26 1795
+ 35 1799
= 22182 22183
+ 40 1806
+ 44 1812
= 22185 22186
imp 22187 48
imp 22184 22188
imp 22189 48
imp 22190 90
imp 7442 22191
imp 22181 22192
all 22193
all 22194
all 22195
+ 2502 533
+ 2501 22197
+ 1341 22198
+ 168 22199
+ 2516 22197
+ 2513 22201
+ 172 22202
= 22200 22203
+ 2502 547
+ 22205 2525
+ 22206 22197
+ 1362 22207
+ 179 22208
+ 2532 533
+ 22210 2525
+ 22211 22197
+ 1332 22212
+ 184 22213
= 22209 22214
imp 22215 48
imp 22204 22216
imp 22217 48
imp 22218 48
all 22219
imp 22220 48
imp 22221 48
all 22222
imp 22223 48
imp 22224 48
all 22225
imp 22226 48
imp 22227 48
all 22228
imp 22229 48
= 42 7258
imp 22231 48
imp 7257 22232
imp 22233 48
imp 22234 48
all 22235
imp 22236 48
imp 22237 48
all 22238
imp 22239 48
imp 22240 48
all 22241
imp 22242 48
imp 22243 48
all 22244
imp 22245 48
imp 22246 48
+ 1750 383
+ 7179 22248
+ 1459 22249
+ 26 22250
+ 1775 375
+ 7175 22252
+ 1352 22253
+ 35 22254
= 22251 22255
+ 22252 7179
+ 22257 22248
+ 1465 22258
+ 40 22259
+ 22248 7175
+ 22261 22252
+ 1461 22262
+ 44 22263
= 22260 22264
imp 22265 48
imp 22256 22266
imp 22267 48
imp 22268 90
imp 22247 22269
imp 22230 22270
all 22271
all 22272
all 22273
all 22274
+ 2784 534
+ 2513 22276
+ 168 22277
+ 2791 534
+ 2789 22279
+ 172 22280
= 22278 22281
+ 548 2797
+ 22283 534
+ 1332 22284
+ 179 22285
+ 556 2797
+ 22287 534
+ 1341 22288
+ 184 22289
= 22286 22290
imp 22291 48
imp 22282 22292
imp 22293 48
imp 22294 48
all 22295
imp 22296 48
imp 22297 48
all 22298
imp 22299 48
imp 22300 48
all 22301
imp 22302 48
imp 22303 48
all 22304
imp 22305 48
imp 7079 49
imp 22307 48
imp 22308 48
all 22309
imp 22310 48
imp 22311 48
all 22312
imp 22313 48
imp 22314 48
all 22315
imp 22316 48
imp 22317 48
all 22318
imp 22319 48
imp 22320 48
+ 5668 384
+ 1352 22322
+ 26 22323
+ 5682 376
+ 1362 22325
+ 35 22326
= 22324 22327
+ 376 5668
+ 22329 384
+ 1461 22330
+ 40 22331
+ 384 5682
+ 22333 376
+ 1459 22334
+ 44 22335
= 22332 22336
imp 22337 48
imp 22328 22338
imp 22339 48
imp 22340 90
imp 22321 22341
imp 22306 22342
all 22343
all 22344
all 22345
all 22346
all 22347
+ 2962 530
+ 22349 534
+ 2789 22350
+ 168 22351
+ 2968 540
+ 22353 534
+ 2967 22354
+ 172 22355
= 22352 22356
+ 2962 540
+ 548 22358
+ 22359 534
+ 1341 22360
+ 179 22361
+ 556 22358
+ 22363 534
+ 2513 22364
+ 184 22365
= 22362 22366
imp 22367 48
imp 22357 22368
imp 22369 48
imp 22370 48
all 22371
imp 22372 48
imp 22373 48
all 22374
imp 22375 48
imp 22376 48
all 22377
imp 22378 48
imp 22379 48
all 22380
imp 22381 48
= 28 6907
imp 22383 49
imp 22384 48
imp 22385 48
all 22386
imp 22387 48
imp 22388 48
all 22389
imp 22390 48
imp 22391 48
all 22392
imp 22393 48
imp 22394 48
all 22395
imp 22396 48
imp 22397 48
+ 2532 372
+ 22399 384
+ 1362 22400
+ 26 22401
+ 2502 380
+ 22403 376
+ 1332 22404
+ 35 22405
= 22402 22406
+ 376 22399
+ 22408 384
+ 1459 22409
+ 40 22410
+ 384 22403
+ 22412 376
+ 1352 22413
+ 44 22414
= 22411 22415
imp 22416 48
imp 22407 22417
imp 22418 48
imp 22419 90
imp 22398 22420
imp 22382 22421
all 22422
all 22423
all 22424
all 22425
all 22426
all 22427
+ 2967 535
+ 168 22429
+ 3139 542
+ 172 22431
= 22430 22432
+ 2513 551
+ 179 22434
+ 2789 558
+ 184 22436
= 22435 22437
imp 22438 48
imp 22433 22439
imp 22440 48
imp 22441 48
all 22442
imp 22443 48
imp 22444 48
all 22445
imp 22446 48
imp 22447 48
all 22448
imp 22449 48
imp 22450 48
all 22451
imp 22452 48
+ 1332 488
+ 26 22454
+ 1341 491
+ 35 22456
= 22455 22457
+ 1352 496
+ 40 22459
+ 1362 500
+ 44 22461
= 22460 22462
imp 22463 48
imp 22458 22464
imp 22465 48
imp 22466 90
imp 64 22467
imp 22453 22468
all 22469
all 22470
all 22471
all 22472
all 22473
all 22474
all 22475
+ 3139 535
+ 168 22477
+ 3341 542
+ 172 22479
= 22478 22480
+ 2967 558
+ 184 22482
= 553 22483
imp 22484 48
imp 22481 22485
imp 22486 48
imp 22487 48
all 22488
imp 22489 48
imp 22490 48
all 22491
imp 22492 48
imp 22493 48
all 22494
imp 22495 48
imp 22496 48
all 22497
imp 22498 48
+ 1341 488
+ 26 22500
+ 2513 491
+ 35 22502
= 22501 22503
+ 1332 500
+ 44 22505
= 498 22506
imp 22507 48
imp 22504 22508
imp 22509 48
imp 22510 90
imp 64 22511
imp 22499 22512
all 22513
all 22514
all 22515
all 22516
all 22517
all 22518
all 22519
all 22520
+ 3341 535
+ 168 22522
+ 3513 542
+ 172 22524
= 22523 22525
imp 22526 562
imp 22527 48
imp 22528 48
all 22529
imp 22530 48
imp 22531 48
all 22532
imp 22533 48
imp 22534 48
all 22535
imp 22536 48
imp 22537 48
all 22538
imp 22539 48
+ 2513 488
+ 26 22541
+ 2789 491
+ 35 22543
= 22542 22544
imp 22545 504
imp 22546 48
imp 22547 90
imp 64 22548
imp 22540 22549
all 22550
all 22551
all 22552
all 22553
all 22554
all 22555
all 22556
all 22557
all 22558
+ 3685 542
+ 172 22560
= 537 22561
imp 22562 562
imp 22563 48
imp 22564 48
all 22565
imp 22566 48
imp 22567 48
all 22568
imp 22569 48
imp 22570 48
all 22571
imp 22572 48
imp 22573 48
all 22574
imp 22575 48
+ 2967 491
+ 35 22577
= 490 22578
imp 22579 504
imp 22580 48
imp 22581 90
imp 64 22582
imp 22576 22583
all 22584
all 22585
all 22586
all 22587
all 22588
all 22589
all 22590
all 22591
all 22592
all 22593
spec 605 1384 13221
spec 22594 1375 22595
spec 22559 1405 22596
spec 22521 1395 22597
spec 22476 967 22598
spec 22428 969 22599
spec 22348 973 22600
spec 22275 972 22601
spec 22196 67 22602
spec 22160 65 22603
spec 22090 72 22604
spec 22022 70 22605
mp 21948 22606 2493
mp 8224 22607 2493
mp 21927 22608 2493
mp 64 21908 22609
intro 22610
+ 7524 7539
+ 22612 7753
+ 1375 22613
+ 1793 22614
+ 22612 7748
+ 1384 22616
+ 1797 22617
= 22615 22618
+ 7746 7752
+ 22620 7729
+ 22621 7753
+ 1395 22622
+ 1803 22623
+ 22620 7732
+ 22625 7748
+ 1405 22626
+ 1809 22627
= 22624 22628
imp 22629 48
imp 22619 22630
imp 22631 48
+ 540 24
+ 14112 22633
+ 1753 7524
+ 22635 7935
+ 1384 22636
+ 22634 22637
+ 530 33
+ 14118 22639
+ 22635 7932
+ 1464 22641
+ 22640 22642
= 22638 22643
+ 22633 14118
+ 22645 22633
+ 7539 7746
+ 22647 7520
+ 22648 7935
+ 1405 22649
+ 22646 22650
+ 22639 14112
+ 22652 22639
+ 22647 7525
+ 22654 7932
+ 1375 22655
+ 22653 22656
= 22651 22657
imp 22658 48
imp 22644 22659
imp 22660 48
imp 22661 13254
imp 8045 22662
imp 21969 22663
+ 1747 25
+ 1774 7732
+ 1464 22666
+ 22665 22667
+ 1763 34
+ 1774 7729
+ 1465 22670
+ 22669 22671
= 22668 22672
+ 25 1763
+ 22674 25
+ 22612 1767
+ 22676 7732
+ 1375 22677
+ 22675 22678
+ 34 1747
+ 22680 34
+ 22612 1754
+ 22682 7729
+ 1384 22683
+ 22681 22684
= 22679 22685
imp 22686 48
imp 22673 22687
imp 22688 48
imp 22689 13310
imp 7843 22690
imp 22043 22691
all 22692
+ 1759 21
+ 22694 25
+ 13810 7525
+ 1465 22696
+ 22695 22697
+ 1743 30
+ 22699 34
+ 13810 7520
+ 1461 22701
+ 22700 22702
= 22698 22703
+ 25 22699
+ 22705 25
+ 22635 7518
+ 22707 7525
+ 1384 22708
+ 22706 22709
+ 34 22694
+ 22711 34
+ 22635 7523
+ 22713 7520
+ 1464 22714
+ 22712 22715
= 22710 22716
imp 22717 48
imp 22704 22718
imp 22719 48
imp 22720 13366
imp 7638 22721
imp 22111 22722
all 22723
all 22724
+ 26 1756
+ 35 1769
= 22726 22727
+ 40 1779
+ 44 1787
= 22729 22730
imp 22731 48
imp 22728 22732
imp 22733 48
imp 22734 90
imp 7442 22735
imp 22181 22736
all 22737
all 22738
all 22739
+ 13634 22252
+ 1459 22741
+ 26 22742
+ 13634 22248
+ 1352 22744
+ 35 22745
= 22743 22746
+ 1750 375
+ 22748 7175
+ 22749 22252
+ 1465 22750
+ 40 22751
+ 22748 7179
+ 22753 22248
+ 1461 22754
+ 44 22755
= 22752 22756
imp 22757 48
imp 22747 22758
imp 22759 48
imp 22760 90
imp 22247 22761
imp 22230 22762
all 22763
all 22764
all 22765
all 22766
+ 5646 376
+ 1352 22768
+ 26 22769
+ 5646 384
+ 1362 22771
+ 35 22772
= 22770 22773
+ 415 5682
+ 22775 376
+ 1461 22776
+ 40 22777
+ 415 5668
+ 22779 384
+ 1459 22780
+ 44 22781
= 22778 22782
imp 22783 48
imp 22774 22784
imp 22785 48
imp 22786 90
imp 22321 22787
imp 22306 22788
all 22789
all 22790
all 22791
all 22792
all 22793
+ 2502 372
+ 22795 376
+ 1362 22796
+ 26 22797
+ 22795 384
+ 1332 22799
+ 35 22800
= 22798 22801
+ 415 22403
+ 22803 376
+ 1459 22804
+ 40 22805
+ 415 22399
+ 22807 384
+ 1352 22808
+ 44 22809
= 22806 22810
imp 22811 48
imp 22802 22812
imp 22813 48
imp 22814 90
imp 22398 22815
imp 22382 22816
all 22817
all 22818
all 22819
all 22820
all 22821
all 22822
+ 1332 448
+ 26 22824
+ 1341 451
+ 35 22826
= 22825 22827
+ 1352 456
+ 40 22829
+ 1362 460
+ 44 22831
= 22830 22832
imp 22833 48
imp 22828 22834
imp 22835 48
imp 22836 90
imp 64 22837
imp 22453 22838
all 22839
all 22840
all 22841
all 22842
all 22843
all 22844
all 22845
+ 1341 448
+ 26 22847
+ 2513 451
+ 35 22849
= 22848 22850
+ 1332 460
+ 44 22852
= 458 22853
imp 22854 48
imp 22851 22855
imp 22856 48
imp 22857 90
imp 64 22858
imp 22499 22859
all 22860
all 22861
all 22862
all 22863
all 22864
all 22865
all 22866
all 22867
+ 2513 448
+ 26 22869
+ 2789 451
+ 35 22871
= 22870 22872
imp 22873 464
imp 22874 48
imp 22875 90
imp 64 22876
imp 22540 22877
all 22878
all 22879
all 22880
all 22881
all 22882
all 22883
all 22884
all 22885
all 22886
+ 2967 451
+ 35 22888
= 450 22889
imp 22890 464
imp 22891 48
imp 22892 90
imp 64 22893
imp 22576 22894
all 22895
all 22896
all 22897
all 22898
all 22899
all 22900
all 22901
all 22902
all 22903
all 22904
spec 590 1384 13221
spec 22905 1375 22906
spec 22887 1405 22907
spec 22868 1395 22908
spec 22846 967 22909
spec 22823 969 22910
spec 22794 973 22911
spec 22767 972 22912
spec 22740 36 22913
spec 22725 27 22914
spec 22693 45 22915
spec 22664 41 22916
mp 21948 22917 2493
mp 8224 22918 2493
mp 22632 22919 2493
mp 2701 22611 22920
mp 4731 2493 22921
intro 22922
gen 22923
mp 4034 2493 22924
intro 22925
dne 22926
mp 4559 2493 22927
intro 22928
gen 22929
mp 4037 2493 22930
intro 22931
dne 22932
mp 4387 2493 22933
intro 22934
gen 22935
mp 4040 2493 22936
intro 22937
dne 22938
mp 4215 2493 22939
intro 22940
gen 22941
mp 4043 2493 22942
intro 22943
dne 22944
mp 4023 2493 22945
intro 22946
gen 22947
mp 3326 2493 22948
intro 22949
dne 22950
mp 3851 2493 22951
intro 22952
gen 22953
mp 3329 2493 22954
intro 22955
dne 22956
mp 3679 2493 22957
intro 22958
gen 22959
mp 3332 2493 22960
intro 22961
dne 22962
mp 3507 2493 22963
intro 22964
gen 22965
mp 3335 2493 22966
intro 22967
dne 22968
mp 3305 2493 22969
intro 22970
gen 22971
mp 2451 2493 22972
intro 22973
dne 22974
mp 3133 2493 22975
intro 22976
gen 22977
mp 2454 2493 22978
intro 22979
dne 22980
mp 2961 2493 22981
intro 22982
gen 22983
mp 2457 2493 22984
intro 22985
dne 22986
mp 2782 2493 22987
intro 22988
gen 22989
mp 2460 2493 22990
intro 22991
dne 22992
intro 22993
+ 2435 2433
+ 923 22995
+ 168 22996
+ 2441 2433
+ 920 22998
+ 172 22999
= 22997 23000
+ 2428 2419
+ 23002 2433
+ 927 23003
+ 179 23004
+ 2422 2419
+ 23006 2433
+ 930 23007
+ 184 23008
= 23005 23009
imp 23010 48
imp 23001 23011
imp 23012 48
imp 23013 48
all 23014
imp 23015 48
imp 23016 48
all 23017
imp 23018 48
imp 23019 48
all 23020
imp 23021 48
imp 23022 48
all 23023
imp 23024 48
+ 2418 375
+ 8327 23026
+ 920 23027
+ 168 23028
+ 8331 23026
+ 972 23030
+ 172 23031
= 23029 23032
+ 2418 383
+ 2181 2417
+ 23034 23035
+ 23036 23026
+ 930 23037
+ 179 23038
+ 2434 375
+ 23040 23035
+ 23041 23026
+ 923 23042
+ 184 23043
= 23039 23044
imp 23045 48
imp 23033 23046
imp 23047 48
imp 23048 48
all 23049
imp 23050 48
imp 23051 48
all 23052
imp 23053 48
imp 23054 48
all 23055
imp 23056 48
imp 23057 48
all 23058
imp 23059 48
+ 8331 23034
+ 920 23061
+ 26 23062
+ 8327 23040
+ 972 23064
+ 35 23065
= 23063 23066
+ 23040 8331
+ 23068 23034
+ 930 23069
+ 40 23070
+ 23034 8327
+ 23072 23040
+ 923 23073
+ 44 23074
= 23071 23075
imp 23076 48
imp 23067 23077
imp 23078 48
imp 23079 48
all 23080
imp 23081 48
imp 23082 48
all 23083
imp 23084 48
imp 23085 48
all 23086
imp 23087 48
imp 23088 48
all 23089
imp 23090 48
imp 23060 23091
+ 2201 415
+ 972 23093
+ 168 23094
+ 2210 415
+ 973 23096
+ 172 23097
= 23095 23098
+ 384 2182
+ 23100 415
+ 923 23101
+ 179 23102
+ 376 2182
+ 23104 415
+ 920 23105
+ 184 23106
= 23103 23107
imp 23108 48
imp 23099 23109
imp 23110 48
imp 23111 48
all 23112
imp 23113 48
imp 23114 48
all 23115
imp 23116 48
imp 23117 48
all 23118
imp 23119 48
imp 23120 48
all 23121
imp 23122 48
+ 2210 384
+ 972 23124
+ 26 23125
+ 2201 376
+ 973 23127
+ 35 23128
= 23126 23129
+ 376 2210
+ 23131 384
+ 923 23132
+ 40 23133
+ 384 2201
+ 23135 376
+ 920 23136
+ 44 23137
= 23134 23138
imp 23139 48
imp 23130 23140
imp 23141 48
imp 23142 48
all 23143
imp 23144 48
imp 23145 48
all 23146
imp 23147 48
imp 23148 48
all 23149
imp 23150 48
imp 23151 48
all 23152
imp 23153 48
imp 23123 23154
all 23155
+ 2192 380
+ 23157 415
+ 973 23158
+ 168 23159
+ 2178 372
+ 23161 415
+ 969 23162
+ 172 23163
= 23160 23164
+ 2192 372
+ 384 23166
+ 23167 415
+ 920 23168
+ 179 23169
+ 376 23166
+ 23171 415
+ 972 23172
+ 184 23173
= 23170 23174
imp 23175 48
imp 23165 23176
imp 23177 48
imp 23178 48
all 23179
imp 23180 48
imp 23181 48
all 23182
imp 23183 48
imp 23184 48
all 23185
imp 23186 48
imp 23187 48
all 23188
imp 23189 48
+ 23161 384
+ 973 23191
+ 26 23192
+ 23157 376
+ 969 23194
+ 35 23195
= 23193 23196
+ 376 23161
+ 23198 384
+ 920 23199
+ 40 23200
+ 384 23157
+ 23202 376
+ 972 23203
+ 44 23204
= 23201 23205
imp 23206 48
imp 23197 23207
imp 23208 48
imp 23209 48
all 23210
imp 23211 48
imp 23212 48
all 23213
imp 23214 48
imp 23215 48
all 23216
imp 23217 48
imp 23218 48
all 23219
imp 23220 48
imp 23190 23221
all 23222
all 23223
+ 969 416
+ 168 23225
+ 967 419
+ 172 23227
= 23226 23228
+ 972 425
+ 179 23230
+ 973 429
+ 184 23232
= 23231 23233
imp 23234 48
imp 23229 23235
imp 23236 48
imp 23237 48
all 23238
imp 23239 48
imp 23240 48
all 23241
imp 23242 48
imp 23243 48
all 23244
imp 23245 48
imp 23246 48
all 23247
imp 23248 48
+ 969 488
+ 26 23250
+ 967 491
+ 35 23252
= 23251 23253
+ 972 496
+ 40 23255
+ 973 500
+ 44 23257
= 23256 23258
imp 23259 48
imp 23254 23260
imp 23261 48
imp 23262 48
all 23263
imp 23264 48
imp 23265 48
all 23266
imp 23267 48
imp 23268 48
all 23269
imp 23270 48
imp 23271 48
all 23272
imp 23273 48
imp 23249 23274
all 23275
all 23276
all 23277
+ 967 416
+ 168 23279
+ 1395 419
+ 172 23281
= 23280 23282
+ 969 429
+ 184 23284
= 427 23285
imp 23286 48
imp 23283 23287
imp 23288 48
imp 23289 48
all 23290
imp 23291 48
imp 23292 48
all 23293
imp 23294 48
imp 23295 48
all 23296
imp 23297 48
imp 23298 48
all 23299
imp 23300 48
+ 967 488
+ 26 23302
+ 1395 491
+ 35 23304
= 23303 23305
+ 969 500
+ 44 23307
= 498 23308
imp 23309 48
imp 23306 23310
imp 23311 48
imp 23312 48
all 23313
imp 23314 48
imp 23315 48
all 23316
imp 23317 48
imp 23318 48
all 23319
imp 23320 48
imp 23321 48
all 23322
imp 23323 48
imp 23301 23324
all 23325
all 23326
all 23327
all 23328
+ 1395 416
+ 168 23330
+ 1405 419
+ 172 23332
= 23331 23333
imp 23334 433
imp 23335 48
imp 23336 48
all 23337
imp 23338 48
imp 23339 48
all 23340
imp 23341 48
imp 23342 48
all 23343
imp 23344 48
imp 23345 48
all 23346
imp 23347 48
+ 1395 488
+ 26 23349
+ 1405 491
+ 35 23351
= 23350 23352
imp 23353 504
imp 23354 48
imp 23355 48
all 23356
imp 23357 48
imp 23358 48
all 23359
imp 23360 48
imp 23361 48
all 23362
imp 23363 48
imp 23364 48
all 23365
imp 23366 48
imp 23348 23367
all 23368
all 23369
all 23370
all 23371
all 23372
+ 1375 419
+ 172 23374
= 418 23375
imp 23376 433
imp 23377 48
imp 23378 48
all 23379
imp 23380 48
imp 23381 48
all 23382
imp 23383 48
imp 23384 48
all 23385
imp 23386 48
imp 23387 48
all 23388
imp 23389 48
+ 1375 491
+ 35 23391
= 490 23392
imp 23393 504
imp 23394 48
imp 23395 48
all 23396
imp 23397 48
imp 23398 48
all 23399
imp 23400 48
imp 23401 48
all 23402
imp 23403 48
imp 23404 48
all 23405
imp 23406 48
imp 23390 23407
all 23408
all 23409
all 23410
all 23411
all 23412
all 23413
spec 526 921 13221
spec 23414 924 23415
spec 23373 928 23416
spec 23329 931 23417
spec 23278 538 23418
spec 23224 528 23419
spec 23156 554 23420
spec 23092 546 23421
mp 23025 23422 2493
mp 2492 22994 23423
intro 23424
+ 23035 23040
+ 920 23426
+ 26 23427
+ 23035 23034
+ 972 23429
+ 35 23430
= 23428 23431
+ 23026 8327
+ 23433 23040
+ 930 23434
+ 40 23435
+ 23026 8331
+ 23437 23034
+ 923 23438
+ 44 23439
= 23436 23440
imp 23441 48
imp 23432 23442
imp 23443 48
imp 23444 48
all 23445
imp 23446 48
imp 23447 48
all 23448
imp 23449 48
imp 23450 48
all 23451
imp 23452 48
imp 23453 48
all 23454
imp 23455 48
imp 23060 23456
+ 2182 376
+ 972 23458
+ 26 23459
+ 2182 384
+ 973 23461
+ 35 23462
= 23460 23463
+ 415 2201
+ 23465 376
+ 923 23466
+ 40 23467
+ 415 2210
+ 23469 384
+ 920 23470
+ 44 23471
= 23468 23472
imp 23473 48
imp 23464 23474
imp 23475 48
imp 23476 48
all 23477
imp 23478 48
imp 23479 48
all 23480
imp 23481 48
imp 23482 48
all 23483
imp 23484 48
imp 23485 48
all 23486
imp 23487 48
imp 23123 23488
all 23489
+ 23166 376
+ 973 23491
+ 26 23492
+ 23166 384
+ 969 23494
+ 35 23495
= 23493 23496
+ 415 23157
+ 23498 376
+ 920 23499
+ 40 23500
+ 415 23161
+ 23502 384
+ 972 23503
+ 44 23504
= 23501 23505
imp 23506 48
imp 23497 23507
imp 23508 48
imp 23509 48
all 23510
imp 23511 48
imp 23512 48
all 23513
imp 23514 48
imp 23515 48
all 23516
imp 23517 48
imp 23518 48
all 23519
imp 23520 48
imp 23190 23521
all 23522
all 23523
+ 969 448
+ 26 23525
+ 967 451
+ 35 23527
= 23526 23528
+ 972 456
+ 40 23530
+ 973 460
+ 44 23532
= 23531 23533
imp 23534 48
imp 23529 23535
imp 23536 48
imp 23537 48
all 23538
imp 23539 48
imp 23540 48
all 23541
imp 23542 48
imp 23543 48
all 23544
imp 23545 48
imp 23546 48
all 23547
imp 23548 48
imp 23249 23549
all 23550
all 23551
all 23552
+ 967 448
+ 26 23554
+ 1395 451
+ 35 23556
= 23555 23557
+ 969 460
+ 44 23559
= 458 23560
imp 23561 48
imp 23558 23562
imp 23563 48
imp 23564 48
all 23565
imp 23566 48
imp 23567 48
all 23568
imp 23569 48
imp 23570 48
all 23571
imp 23572 48
imp 23573 48
all 23574
imp 23575 48
imp 23301 23576
all 23577
all 23578
all 23579
all 23580
+ 1395 448
+ 26 23582
+ 1405 451
+ 35 23584
= 23583 23585
imp 23586 464
imp 23587 48
imp 23588 48
all 23589
imp 23590 48
imp 23591 48
all 23592
imp 23593 48
imp 23594 48
all 23595
imp 23596 48
imp 23597 48
all 23598
imp 23599 48
imp 23348 23600
all 23601
all 23602
all 23603
all 23604
all 23605
+ 1375 451
+ 35 23607
= 450 23608
imp 23609 464
imp 23610 48
imp 23611 48
all 23612
imp 23613 48
imp 23614 48
all 23615
imp 23616 48
imp 23617 48
all 23618
imp 23619 48
imp 23620 48
all 23621
imp 23622 48
imp 23390 23623
all 23624
all 23625
all 23626
all 23627
all 23628
all 23629
spec 486 921 13221
spec 23630 924 23631
spec 23606 928 23632
spec 23581 931 23633
spec 23553 538 23634
spec 23524 528 23635
spec 23490 554 23636
spec 23457 546 23637
mp 23025 23638 2493
mp 2461 23425 23639
intro 23640
intro 23641
intro 23642
intro 23643
intro 23644
gen 23645
gen 23646
gen 23647
gen 23648
gen 23649
gen 23650
gen 23651
gen 23652
gen 23653
gen 23654
gen 23655
gen 23656
gen 23657
gen 23658
gen 23659
gen 23660
gen 23661
gen 23662
gen 23663
gen 23664
intro 23665
intro 23666
intro 23667
intro 23668
mp 2380 2493 2493
intro 23670
intro 23671
mp 2382 2493 23672
intro 23673
dne 23674
mp 2377 2493 2493
intro 23676
intro 23677
mp 2379 23675 23678
intro 23679
dne 23680
mp 2374 2493 2493
intro 23682
intro 23683
mp 2376 23681 23684
intro 23685
dne 23686
intro 23687
mp 2416 23669 23688
intro 23689
mp 630 2493 2493
intro 23691
intro 23692
mp 632 2493 23693
intro 23694
dne 23695
mp 627 2493 2493
intro 23697
intro 23698
mp 629 23696 23699
intro 23700
dne 23701
mp 624 2493 2493
intro 23703
intro 23704
mp 626 23702 23705
intro 23706
dne 23707
mp 621 2493 2493
intro 23709
intro 23710
mp 623 23708 23711
intro 23712
dne 23713
mp 370 2493 2493
intro 23715
intro 23716
mp 620 23714 23717
intro 23718
dne 23719
intro 23720
mp 2415 23690 23721
intro 23722
mp 152 2493 2493
intro 23724
intro 23725
mp 632 2493 23726
intro 23727
dne 23728
intro 23729
mp 2414 23723 23730
intro 23731
+ 41 1
+ 67 70
= 23733 23734
+ 70 67
+ 1 41
= 23736 23737
imp 23735 23738
+ 45 1
+ 41 5
= 23740 23741
+ 5 41
+ 1 45
= 23743 23744
imp 23742 23745
all 23746
+ 27 1
= 23748 2386
+ 1 27
= 2388 23750
imp 23749 23751
all 23752
all 23753
spec 2394 67 2493
spec 23754 65 23755
spec 23747 17 23756
spec 23739 20 23757
mp 876 23758 2493
mp 2398 2493 23759
+ 65 1
+ 72 20
= 23761 23762
+ 20 72
+ 1 65
= 23764 23765
imp 23763 23766
+ 67 1
+ 65 5
= 23768 23769
+ 5 65
+ 1 67
= 23771 23772
imp 23770 23773
all 23774
= 23733 2386
= 2388 23737
imp 23776 23777
all 23778
all 23779
spec 2394 72 2493
spec 23780 70 23781
spec 23775 5 23782
spec 23767 1 23783
mp 879 23784 2493
mp 2401 23760 23785
intro 23786
intro 23787
mp 879 2493 2493
intro 23789
intro 23790
mp 881 2493 23791
intro 23792
dne 23793
mp 879 23788 23794
intro 23795
mp 876 2493 2493
intro 23797
intro 23798
mp 881 2493 23799
intro 23800
dne 23801
mp 876 23796 23802
intro 23803
mp 882 23804 2493
intro 23805
gen 23806
gen 23807
gen 23808
gen 23809
gen 23810
gen 23811
gen 23812
gen 23813
mp 2413 23732 23814
intro 23815
+ 20 17
= 23817 1
+ 17 20
= 23819 1
+ 70 1
+ 1 70
= 23821 23822
spec 15 17 2493
spec 23823 1 23824
= 1 878
refl 2385
law 23827
subst 23826 2385 2386 2493 23828
subst 23820 2385 2389 23825 23829
= 1 23819
= 2385 2389
spec 15 20 2493
spec 23832 5 23833
refl 2386
law 23835
subst 23831 2386 2388 23834 23836
subst 23818 2386 2389 23830 23837
intro 23838
gen 23839
gen 23840
gen 23841
gen 23842
mp 2395 23816 23843
intro 23844
mp 2171 2493 2493
intro 23846
intro 23847
mp 2376 23681 23848
intro 23849
dne 23850
intro 23851
mp 2384 23845 23852
intro 23853
mp 756 2493 2493
intro 23855
intro 23856
mp 1725 2493 23857
intro 23858
dne 23859
intro 23860
mp 1727 23854 23861
intro 23862
mp 618 2493 2493
intro 23864
intro 23865
mp 620 23714 23866
intro 23867
dne 23868
mp 615 2493 2493
intro 23870
intro 23871
mp 617 23869 23872
intro 23873
dne 23874
mp 612 2493 2493
intro 23876
intro 23877
mp 614 23875 23878
intro 23879
dne 23880
mp 609 2493 2493
intro 23882
intro 23883
mp 611 23881 23884
intro 23885
dne 23886
mp 606 2493 2493
intro 23888
intro 23889
mp 608 23887 23890
intro 23891
dne 23892
intro 23893
mp 637 23863 23894
intro 23895
mp 591 2493 2493
intro 23897
intro 23898
mp 608 23887 23899
intro 23900
dne 23901
intro 23902
mp 636 23896 23903
intro 23904
mp 527 2493 2493
intro 23906
intro 23907
mp 611 23881 23908
intro 23909
dne 23910
intro 23911
mp 635 23905 23912
intro 23913
mp 487 2493 2493
intro 23915
intro 23916
mp 614 23875 23917
intro 23918
dne 23919
intro 23920
mp 634 23914 23921
intro 23922
s 1
+ 5 23924
+ 23924 5
= 23925 23926
imp 14 23927
all 23928
+ 1 0
= 23930 2
ind 14
+ 5 0
= 23933 1
+ 0 5
= 1 23935
spec 3 1 2493
refl 2
law 23938
subst 23936 2 1 23937 23939
add0 1
law 23941
subst 23934 1 2 23940 23942
mp 23931 23932 23943
+ 20 6
= 23945 1
s 2386
= 23947 1
s 13
+ 6 20
= 1 23950
spec 11 1 2493
spec 10 5 23952
refl 23926
law 23954
subst 23951 23926 23949 23953 23955
= 23947 23924
refl 9
law 23958
subst 23957 8 13 2493 23959
subst 23948 23949 23926 23956 23960
addS 5 1
law 23962
subst 23946 9 23926 23961 23963
intro 23964
gen 23965
mp 23929 23944 23966
gen 23967
mp 16 23923 23968
intro 23969
+ 6 23924
s 23925
= 23971 23972
imp 10 23973
all 23974
+ 23924 0
s 23930
= 23976 23977
ind 10
+ 6 0
= 23980 1
= 6 23924
= 1 23933
refl 23930
law 23984
subst 23983 23930 1 23942 23985
refl 23924
law 23987
subst 23982 1 23930 23986 23988
add0 23924
law 23990
subst 23981 23924 23977 23989 23991
mp 23978 23979 23992
s 20
+ 23994 6
= 23995 1
s 7
+ 23994 5
s 23998
= 23999 1
s 9
s 23947
= 24002 23924
= 1 23945
refl 23925
law 24005
subst 24004 23925 9 23963 24006
refl 24001
law 24008
subst 24003 9 23925 24007 24009
= 23999 23924
refl 23997
law 24012
subst 24011 7 9 2493 24013
subst 24000 24001 23972 24010 24014
addS 6 1
law 24016
subst 23996 23997 23972 24015 24017
intro 24018
gen 24019
mp 23975 23993 24020
gen 24021
mp 12 23970 24022
intro 24023
+ 0 23924
= 24025 23924
imp 3 24026
all 24027
= 1728 0
ind 3
add0 0
law 24031
mp 24029 24030 24032
+ 0 6
= 24034 1
s 2
s 23935
= 24037 23924
refl 24036
law 24039
subst 24038 2 1 2493 24040
addS 0 1
law 24042
subst 24035 24036 23924 24041 24043
intro 24044
gen 24045
mp 24028 24033 24046
mp 4 24024 24047"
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
